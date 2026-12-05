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

public import Papers.arxiv_2602_04984.ForestDualLP

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Single-Level Reformulation and Continuous-Cluster Theorem

Formalizes Sections 2.1.1–2.1.3 and Appendix A of Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`):

- **Nonlinear single-level model (`\eqref{eq:singlelevelNonlin}`):** `IsSingleLevelNonlinSol`,
  `singleLevelNonlin_iff_isKVertexCut`, and `singleLevelNonlin_equiv_kVCP`.
- **Structural optimality of binary dual variables:**
  `propertiesSolEF_of_sol` and `thm_propertiesSolEF`.
- **Strengthening without loss of optimality:**
  `cor_strengtheningZIG_feasible` and `strengtheningZIG_equiv`.
- **Linearized single-level model (`\eqref{eq:singlelevel}`) and redundancy (Section 2.1.3):**
  `IsSingleLevelSol`, `singleLevel_linking_redundant`, `singleLevel_dual_redundant`, and
  `singleLevel_iff_zigBaseCont`.
- **Theorem 1:** `zigBaseCont_iff_isKVertexCut` and
  `zigBaseCont_equiv_kVCP`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section ExtendedFormulationProof

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma sum_nonemptySubsets_card_sub_one_eq (alpha : Finset V → ℝ) :
    ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alpha S =
      ∑ S ∈ (nonemptySubsets V).filter (fun S ↦ 2 ≤ S.card), ((S.card : ℝ) - 1) * alpha S := by
  rw [← Finset.sum_filter_add_sum_filter_not (nonemptySubsets V) (fun S ↦ 2 ≤ S.card)]
  have hzero : ∑ S ∈ (nonemptySubsets V).filter (fun S ↦ ¬ 2 ≤ S.card),
      ((S.card : ℝ) - 1) * alpha S = 0 := by
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨hSne, hlt2⟩ := Finset.mem_filter.mp hS
    have hpos : 1 ≤ S.card := (mem_nonemptySubsets_iff.mp hSne).card_pos
    have hcard1 : S.card = 1 := by omega
    simp [hcard1]
  linarith

private lemma sum_vertexSubsets_eq_sum_card (f : Finset V → ℝ) :
    ∑ v : V, ∑ S ∈ vertexSubsets v, f S = ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * f S := by
  calc ∑ v : V, ∑ S ∈ vertexSubsets v, f S
      = ∑ v : V, ∑ S ∈ nonemptySubsets V, if v ∈ S then f S else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [vertexSubsets_def, Finset.sum_filter]
    _ = ∑ S ∈ nonemptySubsets V, ∑ v : V, if v ∈ S then f S else 0 := Finset.sum_comm
    _ = ∑ S ∈ nonemptySubsets V, ∑ _v ∈ S, f S := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter]
        exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
    _ = ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * f S := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq V] in
private lemma cutCost_eq_sum_mul (c : V → ℝ) {x : V → ℝ} (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v := by
  classical
  rw [cutCost_def]
  have hite : ∀ v : V, c v * x v =
      if v ∈ Finset.univ.filter (fun w ↦ x w = 1) then c v else 0 := fun v ↦ by
    rcases hx01 v with h | h <;> simp [h]
  simp_rw [hite]
  rw [← Finset.sum_filter]
  exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl

/-! ### Single-level nonlinear model (`\eqref{eq:singlelevelNonlin}`) -/

/-- Feasibility predicate for the single-level nonlinear reformulation
(`\eqref{eq:singlelevelNonlin}`). -/
def IsSingleLevelNonlinSol (G : SimpleGraph V) (k : ℕ)
    (x : V → ℝ) (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ) : Prop :=
  alpha ∅ = 0 ∧
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  (∀ S ∈ nonemptySubsets V, 0 ≤ alpha S) ∧
  (∀ e ∈ graphEdges G, ∀ w ∈ e, 0 ≤ beta e w) ∧
  ((∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alpha S) +
      ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w ≤
    (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ)) ∧
  (∀ e ∈ graphEdges G,
    1 ≤ ∑ S ∈ edgeSupersetSubsets e, alpha S + ∑ w ∈ e.toFinset, beta e w)

/-- Feasibility equivalence between `\eqref{eq:singlelevelNonlin}` and `k`-vertex cuts. -/
theorem singleLevelNonlin_iff_isKVertexCut {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} :
    (∃ alpha beta, IsSingleLevelNonlinSol G k x alpha beta) ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) := by
  constructor
  · rintro ⟨alpha, beta, _, hx01, ha, hb, hlink, hdual⟩
    refine ⟨hx01, (bilevel_iff_isKVertexCut hx01).mp ⟨hx01, ?_⟩⟩
    have hd : IsDualLPFeasible G alpha beta := ⟨fun S hS _ ↦ ha S hS, hb, hdual⟩
    have hphi_le : (phi G x : ℝ) ≤ dualLPObj G x alpha beta := by
      have hsInf := (dualLP_sInf_eq_phi (G := G) hx01)
      have hmem : dualLPObj G x alpha beta ∈
          (fun p : (Finset V → ℝ) × (Sym2 V → V → ℝ) ↦ dualLPObj G x p.1 p.2) ''
            {p | IsDualLPFeasible G p.1 p.2} := ⟨(alpha, beta), hd, rfl⟩
      rw [← hsInf.2.2.1]
      exact csInf_le hsInf.2.1 hmem
    rw [dualLPObj_def, ← sum_nonemptySubsets_card_sub_one_eq] at hphi_le
    linarith
  · rintro ⟨hx01, hcut⟩
    have hbi := (bilevel_iff_isKVertexCut hx01).mpr hcut
    obtain ⟨alpha, beta, hdual, hobj⟩ := dualLP_canonical_opt (G := G) hx01
    let alpha' : Finset V → ℝ := fun S ↦ if S ∈ nonemptySubsets V ∧ 2 ≤ S.card then alpha S else 0
    have ha0 : alpha' ∅ = 0 := by simp [alpha']
    have ha_nn : ∀ S ∈ nonemptySubsets V, 0 ≤ alpha' S := fun S hS ↦ by
      dsimp [alpha']; split_ifs with h
      · exact hdual.1 S h.1 h.2
      · exact le_rfl
    have hdual_eq : ∀ e ∈ graphEdges G,
        ∑ S ∈ edgeSupersetSubsets e, alpha' S = ∑ S ∈ edgeSupersetSubsets e, alpha S :=
      fun e he ↦ Finset.sum_congr rfl fun S hS ↦ by
        have hSne := mem_nonemptySubsets_iff.mpr (mem_edgeSupersetSubsets_iff.mp hS).1
        have h2 := two_le_card_of_mem_edgeSupersetSubsets he hS
        simp only [alpha', hSne, h2, and_self, ↓reduceIte]
    have hobj_eq :
        (∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alpha' S) +
            ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w =
          dualLPObj G x alpha beta := by
      rw [sum_nonemptySubsets_card_sub_one_eq, dualLPObj_def]
      congr 1
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      obtain ⟨hSne, h2⟩ := Finset.mem_filter.mp hS
      simp only [alpha', hSne, h2, and_self, ↓reduceIte]
    refine ⟨alpha', beta, ha0, hx01, ha_nn, hdual.2.1, ?_, fun e he ↦ ?_⟩
    · rw [hobj_eq, hobj]
      linarith [hbi.2]
    · rw [hdual_eq e he]
      exact hdual.2.2 e he

/-- Equivalence of `\eqref{eq:singlelevelNonlin}` and the `k`-VCP for any `c : V → ℝ`. -/
theorem singleLevelNonlin_equiv_kVCP {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} :
    (∀ x alpha beta, IsSingleLevelNonlinSol G k x alpha beta →
      IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) ∧
        cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v) ∧
    (∀ V₀, IsKVertexCut G k V₀ →
      let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ alpha beta, IsSingleLevelNonlinSol G k x alpha beta ∧
        cutCost c V₀ = ∑ v : V, c v * x v) ∧
    (∀ x alpha beta, IsSingleLevelNonlinSol G k x alpha beta →
      ((∀ x' a' b', IsSingleLevelNonlinSol G k x' a' b' →
          ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1))) := by
  have h1 : ∀ x alpha beta, IsSingleLevelNonlinSol G k x alpha beta →
      IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) ∧
        cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v :=
    fun x alpha beta hsol ↦ ⟨(singleLevelNonlin_iff_isKVertexCut.mp ⟨alpha, beta, hsol⟩).2,
      cutCost_eq_sum_mul c hsol.2.1⟩
  have h2 : ∀ V₀, IsKVertexCut G k V₀ →
      let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ alpha beta, IsSingleLevelNonlinSol G k x alpha beta ∧
        cutCost c V₀ = ∑ v : V, c v * x v := by
    intro V₀ hcut x
    have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
    have hV₀ : Finset.univ.filter (fun v ↦ x v = 1) = V₀ := by ext v; simp [x]
    obtain ⟨alpha, beta, hsol⟩ := singleLevelNonlin_iff_isKVertexCut.mpr ⟨hx01, hV₀ ▸ hcut⟩
    have hcost := cutCost_eq_sum_mul c hx01
    rw [hV₀] at hcost
    exact ⟨alpha, beta, hsol, hcost⟩
  refine ⟨h1, h2, fun x alpha beta hsol ↦ ?_⟩
  obtain ⟨hcut, hcost⟩ := h1 x alpha beta hsol
  constructor
  · intro hmin
    refine ⟨hcut, fun V₀' hcut' ↦ ?_⟩
    obtain ⟨a', b', hsol', hcost'⟩ := h2 V₀' hcut'
    linarith [hmin _ a' b' hsol']
  · rintro ⟨_, hmin⟩ x' a' b' hsol'
    obtain ⟨hcut', hcost'⟩ := h1 x' a' b' hsol'
    linarith [hmin _ hcut']

/-! ### Theorem 2 & Corollary 1 -/

/-- Family of vertex sets of the connected components of the reduced graph `G(x)`. -/
noncomputable def compVertices (G : SimpleGraph V) (x : V → ℝ) : Finset (Finset V) :=
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let H := graphOfX G x
  have _ : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  Finset.univ.image fun C : H.ConnectedComponent ↦
    @Finset.filter V (fun v ↦ ∃ hv : v ∈ (V₀ : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C)
      (Classical.decPred _) Finset.univ

/-- Explicit construction in the proof of Theorem 2: given any
feasible `(x, alpha', beta')` for `\eqref{eq:singlelevelNonlin}`, replacing `alpha'` by the
indicator of the connected components of `G(x)` and `beta'` by `fun _ w ↦ x w` preserves
feasibility. -/
theorem propertiesSolEF_of_sol {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} {a' : Finset V → ℝ}
    {b' : Sym2 V → V → ℝ} (hsol : IsSingleLevelNonlinSol G k x a' b') :
    let K := compVertices G x
    let alphaBar : Finset V → ℝ := fun S ↦ if S ∈ K then 1 else 0
    let betaBar : Sym2 V → V → ℝ := fun _ w ↦ x w
    IsSingleLevelNonlinSol G k x alphaBar betaBar ∧
      ∀ S ∈ nonemptySubsets V, alphaBar S = 0 ∨ alphaBar S = 1 := by
  classical
  intro K alphaBar betaBar
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let H := graphOfX G x
  have hx01 := hsol.2.1
  have hcut : IsKVertexCut G k V₀ := (singleLevelNonlin_iff_isKVertexCut.mp ⟨a', b', hsol⟩).2
  have hH_fin : Finite H.ConnectedComponent :=
    Finite.of_surjective H.connectedComponentMk fun C ↦ C.exists_rep
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite H.ConnectedComponent
  let compVerts : H.ConnectedComponent → Finset V :=
    fun C ↦ Finset.univ.filter fun v ↦
      ∃ hv : v ∈ (V₀ : Set V)ᶜ, H.connectedComponentMk ⟨v, hv⟩ = C
  have hK_eq : K = Finset.univ.image compVerts := by
    dsimp only [K, compVertices, compVerts]
    convert rfl
  have ha0 : alphaBar ∅ = 0 := by
    dsimp only [alphaBar]
    split_ifs with h
    · exfalso
      rw [hK_eq] at h
      obtain ⟨C, _, hC⟩ := Finset.mem_image.mp h
      obtain ⟨p, hp⟩ := C.exists_rep
      have hp_mem : p.1 ∈ compVerts C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hp⟩
      rw [hC] at hp_mem
      exact Finset.notMem_empty p.1 hp_mem
    · rfl
  have ha01 : ∀ S ∈ nonemptySubsets V, alphaBar S = 0 ∨ alphaBar S = 1 := fun S _ ↦ by
    dsimp [alphaBar]; split_ifs <;> simp
  have ha_nn : ∀ S ∈ nonemptySubsets V, 0 ≤ alphaBar S := fun S hS ↦ by
    rcases ha01 S hS with h | h <;> linarith
  have hb_nn : ∀ e ∈ graphEdges G, ∀ w ∈ e, 0 ≤ betaBar e w := fun e _ w _ ↦ by
    rcases hx01 w with h | h <;> simp [betaBar, h]
  have hbeta0 : ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * betaBar e w = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    rcases hx01 w with h | h <;> simp [betaBar, h]
  have hK_sub : K ⊆ nonemptySubsets V := fun S hS ↦ by
    rw [hK_eq] at hS
    obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨p, hp⟩ := C.exists_rep
    exact mem_nonemptySubsets_iff.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2, hp⟩⟩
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
  have hsum_x : ∑ v : V, x v = (V₀.card : ℝ) := by
    have hxV₀ : ∀ v : V, x v = if v ∈ V₀ then 1 else 0 := fun v ↦ by
      by_cases hv : v ∈ V₀
      · simp [(Finset.mem_filter.mp hv).2, hv]
      · have hne : x v ≠ 1 := by simpa [V₀] using hv
        simp [hv, (hx01 v).resolve_right hne]
    calc ∑ v : V, x v = ∑ v : V, if v ∈ V₀ then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun v _ ↦ hxV₀ v
      _ = (V₀.card : ℝ) := by simp
  have halpha_sum : ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alphaBar S =
      (Fintype.card V : ℝ) - ∑ v : V, x v - (remainingComponents G V₀ : ℝ) := by
    calc ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alphaBar S
        = ∑ S ∈ K, ((S.card : ℝ) - 1) * alphaBar S := by
          refine (Finset.sum_subset hK_sub fun S _ hnK ↦ ?_).symm
          simp [alphaBar, hnK]
      _ = ∑ S ∈ K, ((S.card : ℝ) - 1) := by
          refine Finset.sum_congr rfl fun S hS ↦ by simp [alphaBar, hS]
      _ = ∑ C : H.ConnectedComponent, (((compVerts C).card : ℝ) - 1) := by
          rw [hK_eq]
          exact Finset.sum_image fun C₁ _ C₂ _ hEq ↦ hcomp_inj hEq
      _ = (∑ C : H.ConnectedComponent, ((compVerts C).card : ℝ)) -
            (Fintype.card H.ConnectedComponent : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      _ = (Fintype.card V : ℝ) - ∑ v : V, x v - (remainingComponents G V₀ : ℝ) := by
          have h1 : (∑ C : H.ConnectedComponent, (compVerts C).card : ℝ) = (V₀ᶜ.card : ℝ) := by
            exact_mod_cast hsum_card
          have h2 : (V₀ᶜ.card : ℝ) + (V₀.card : ℝ) = (Fintype.card V : ℝ) := by
            exact_mod_cast Finset.card_compl_add_card V₀
          have hrem : remainingComponents G V₀ = Fintype.card H.ConnectedComponent := by
            rw [remainingComponents_def, Nat.card_eq_fintype_card]
          have h3 : (remainingComponents G V₀ : ℝ) = (Fintype.card H.ConnectedComponent : ℝ) := by
            exact_mod_cast hrem
          linarith
  have hlink : (∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alphaBar S) +
      ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * betaBar e w ≤
      (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ) := by
    have hk_le : (k : ℝ) ≤ (remainingComponents G V₀ : ℝ) := by exact_mod_cast hcut
    linarith
  have hdual : ∀ e ∈ graphEdges G,
      1 ≤ ∑ S ∈ edgeSupersetSubsets e, alphaBar S + ∑ w ∈ e.toFinset, betaBar e w := by
    intro e he
    by_cases hex : ∃ w ∈ e, x w = 1
    · obtain ⟨w₀, hw₀e, hxw₀⟩ := hex
      have hpos : ∀ w ∈ e.toFinset, 0 ≤ betaBar e w := fun w hw ↦
        hb_nn e he w (Sym2.mem_toFinset.mp hw)
      have h1 : (1 : ℝ) ≤ ∑ w ∈ e.toFinset, betaBar e w := by
        simpa [betaBar, hxw₀] using Finset.single_le_sum hpos (Sym2.mem_toFinset.mpr hw₀e)
      have ha_pos : 0 ≤ ∑ S ∈ edgeSupersetSubsets e, alphaBar S :=
        Finset.sum_nonneg fun S _ ↦ by dsimp [alphaBar]; split_ifs <;> norm_num
      linarith
    · push Not at hex
      have heG : e ∈ G.edgeSet := mem_graphEdges_iff.mp he
      induction e using Sym2.inductionOn with | _ u v =>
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
        have hS_K : compVerts C ∈ K := by
          rw [hK_eq]; exact Finset.mem_image.mpr ⟨C, Finset.mem_univ _, rfl⟩
        have hS_mem : compVerts C ∈ edgeSupersetSubsets s(u, v) :=
          mem_edgeSupersetSubsets_iff.mpr ⟨⟨u, huS⟩, fun w hw ↦ by
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
        have ha1 : alphaBar (compVerts C) = 1 := by simp [alphaBar, hS_K]
        have h1 : (1 : ℝ) ≤ ∑ S ∈ edgeSupersetSubsets s(u, v), alphaBar S := by
          rw [← ha1]
          exact Finset.single_le_sum (fun S _ ↦ by dsimp [alphaBar]; split_ifs <;> norm_num) hS_mem
        have hb_pos : 0 ≤ ∑ w ∈ s(u, v).toFinset, betaBar s(u, v) w :=
          Finset.sum_nonneg fun w hw ↦ hb_nn _ he w (Sym2.mem_toFinset.mp hw)
        linarith
  exact ⟨⟨ha0, hx01, ha_nn, hb_nn, hlink, hdual⟩, ha01⟩

/-- **Theorem 2:** whenever the `k`-VCP is feasible, there exists an
optimal solution `(xBar, alphaBar, betaBar)` of `\eqref{eq:singlelevelNonlin}` such that
`alphaBar` is the `{0, 1}` indicator of the connected components of `G(xBar)` and
`betaBar e w = xBar w` for all edges `e` and endpoints `w ∈ e`. -/
theorem thm_propertiesSolEF {G : SimpleGraph V} (c : V → ℝ) {k : ℕ}
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    ∃ (xBar : V → ℝ) (alphaBar : Finset V → ℝ) (betaBar : Sym2 V → V → ℝ),
      IsSingleLevelNonlinSol G k xBar alphaBar betaBar ∧
      (∀ x' a' b', IsSingleLevelNonlinSol G k x' a' b' →
        ∑ v : V, c v * xBar v ≤ ∑ v : V, c v * x' v) ∧
      (∀ S ∈ nonemptySubsets V, alphaBar S = 0 ∨ alphaBar S = 1) ∧
      (∀ S : Finset V, alphaBar S = if S ∈ compVertices G xBar then 1 else 0) ∧
      (∀ e ∈ graphEdges G, ∀ w ∈ e, betaBar e w = xBar w) := by
  classical
  let cuts := Finset.univ.filter fun V₀ : Finset V ↦ IsKVertexCut G k V₀
  have hcuts_ne : cuts.Nonempty :=
    let ⟨V₀, hV₀⟩ := hfeas
    ⟨V₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV₀⟩⟩
  obtain ⟨V₀, hV₀mem, hV₀min⟩ := cuts.exists_min_image (cutCost c) hcuts_ne
  have hV₀cut : IsKVertexCut G k V₀ := (Finset.mem_filter.mp hV₀mem).2
  let xBar : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
  have hx01 : ∀ v, xBar v = 0 ∨ xBar v = 1 := fun v ↦ by dsimp [xBar]; split_ifs <;> simp
  have hV₀eq : Finset.univ.filter (fun v ↦ xBar v = 1) = V₀ := by ext v; simp [xBar]
  obtain ⟨a', b', hsol'⟩ := singleLevelNonlin_iff_isKVertexCut.mpr ⟨hx01, hV₀eq ▸ hV₀cut⟩
  obtain ⟨hsolBar, ha01⟩ := propertiesSolEF_of_sol hsol'
  have hopt_cut : IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ xBar v = 1) := by
    rw [hV₀eq]
    refine ⟨hV₀cut, fun V₀' hcut' ↦ ?_⟩
    exact hV₀min V₀' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcut'⟩)
  have hopt_sol := ((singleLevelNonlin_equiv_kVCP c).2.2 xBar _ _ hsolBar).mpr hopt_cut
  exact ⟨xBar, _, _, hsolBar, hopt_sol, ha01, fun _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩

/-- **Corollary 1:** for `1 ≤ k`, every optimal `x` of
`\eqref{eq:singlelevelNonlin}` extends to a solution satisfying the cluster-partitioning,
vertex-covering, and clique-partitioning constraints. -/
theorem cor_strengtheningZIG_feasible {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ}
    (hx : ∃ alpha beta, IsSingleLevelNonlinSol G k x alpha beta) :
    ∃ (alpha : Finset V → ℝ) (beta : Sym2 V → V → ℝ),
      IsSingleLevelNonlinSol G k x alpha beta ∧
      (∑ S ∈ nonemptySubsets V, alpha S = k) ∧
      (∀ v : V, ∑ S ∈ vertexSubsets v, alpha S + x v = 1) ∧
      (∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, alpha S ≤ 1) := by
  classical
  obtain ⟨hx01, hcut⟩ := singleLevelNonlin_iff_isKVertexCut.mp hx
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  obtain ⟨P, hPcard, hPne, hPdisj, hPunion, hPadj⟩ :=
    (isKVertexCut_iff_exists_clusterFamily hk).mp hcut
  let alpha : Finset V → ℝ := fun S ↦ if S ∈ P then 1 else 0
  let beta : Sym2 V → V → ℝ := fun _ w ↦ x w
  have ha0 : alpha ∅ = 0 := by
    dsimp [alpha]; split_ifs with h
    · exact absurd (hPne ∅ h) (by simp)
    · rfl
  have ha_nn : ∀ S ∈ nonemptySubsets V, 0 ≤ alpha S := fun S _ ↦ by
    dsimp [alpha]; split_ifs <;> norm_num
  have hb_nn : ∀ e ∈ graphEdges G, ∀ w ∈ e, 0 ≤ beta e w := fun e _ w _ ↦ by
    rcases hx01 w with h | h <;> simp [beta, h]
  have hPsub : P ⊆ nonemptySubsets V := fun S hS ↦ mem_nonemptySubsets_iff.mpr (hPne S hS)
  have hcard_sum : ∑ S ∈ nonemptySubsets V, alpha S = k := by
    rw [← Finset.sum_subset hPsub fun S _ hS ↦ by simp [alpha, hS]]
    simp [alpha, hPcard]
  have hv_sum : ∀ v : V, ∑ S ∈ vertexSubsets v, alpha S + x v = 1 := fun v ↦ by
    by_cases hv : v ∈ V₀
    · have hxv : x v = 1 := (Finset.mem_filter.mp hv).2
      have hv_zero : ∑ S ∈ vertexSubsets v, alpha S = 0 := Finset.sum_eq_zero fun S hSv ↦ by
        have hnot : S ∉ P := fun hSP ↦ by
          have hv_compl : v ∈ V₀ᶜ := hPunion ▸ Finset.mem_biUnion.mpr
            ⟨S, hSP, mem_vertexSubsets_iff.mp hSv⟩
          exact (Finset.mem_compl.mp hv_compl) hv
        simp [alpha, hnot]
      linarith
    · have hxv : x v = 0 :=
        (hx01 v).resolve_right fun h1 ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      have hv_compl : v ∈ V₀ᶜ := Finset.mem_compl.mpr hv
      rw [← hPunion] at hv_compl
      obtain ⟨S₀, hS₀, hvS₀⟩ := Finset.mem_biUnion.mp hv_compl
      have hS₀v : S₀ ∈ vertexSubsets v := mem_vertexSubsets_iff.mpr hvS₀
      rw [Finset.sum_eq_single S₀]
      · simp [alpha, hS₀, hxv]
      · intro S hSv hSne
        have hnot : S ∉ P := fun hSP ↦
          Finset.disjoint_left.mp (hPdisj hSP hS₀ hSne) (mem_vertexSubsets_iff.mp hSv) hvS₀
        simp [alpha, hnot]
      · intro h; exact absurd hS₀v h
  have hC_sum : ∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, alpha S ≤ 1 := fun C hC ↦ by
    have hClique : G.IsClique (C : Set V) := mem_allCliques_iff.mp hC
    by_cases hhit : ∃ S₀ ∈ P, (S₀ ∩ C).Nonempty
    · obtain ⟨S₀, hS₀, u, hu⟩ := hhit
      obtain ⟨huS₀, huC⟩ := Finset.mem_inter.mp hu
      have hS₀C : S₀ ∈ intersectingSubsets C :=
        mem_intersectingSubsets_iff.mpr ⟨hPne S₀ hS₀, ⟨u, hu⟩⟩
      rw [Finset.sum_eq_single S₀]
      · simp [alpha, hS₀]
      · intro S hSC hSne
        by_contra hlam
        have hSP : S ∈ P := by by_contra hnot; simp [alpha, hnot] at hlam
        obtain ⟨v, hv⟩ := (mem_intersectingSubsets_iff.mp hSC).2
        obtain ⟨hvS, hvC⟩ := Finset.mem_inter.mp hv
        have huv : u ≠ v := fun heq ↦
          Finset.disjoint_left.mp (hPdisj hSP hS₀ hSne) hvS (heq ▸ huS₀)
        exact hPadj S hSP S₀ hS₀ hSne v hvS u huS₀ (hClique hvC huC huv.symm)
      · intro h; exact absurd hS₀C h
    · push Not at hhit
      exact (Finset.sum_eq_zero fun S hSC ↦ by
        simp [alpha, show S ∉ P from fun hSP ↦
          (mem_intersectingSubsets_iff.mp hSC).2.ne_empty (hhit S hSP)]).le.trans zero_le_one
  have hlink : (∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alpha S) +
      ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w ≤
      (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ) := by
    have hbeta0 : ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * beta e w = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      rcases hx01 w with h | h <;> simp [beta, h]
    have hsum_v :
        ∑ v : V, ∑ S ∈ vertexSubsets v, alpha S = (Fintype.card V : ℝ) - ∑ v : V, x v := by
      have h1 := Finset.sum_congr rfl fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ hv_sum v
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
      linarith
    have hS_sum : ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * alpha S =
        ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * alpha S - ∑ S ∈ nonemptySubsets V, alpha S := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
    rw [← sum_vertexSubsets_eq_sum_card] at hS_sum
    linarith
  have hdual : ∀ e ∈ graphEdges G,
      1 ≤ ∑ S ∈ edgeSupersetSubsets e, alpha S + ∑ w ∈ e.toFinset, beta e w := fun e he ↦ by
    have heG : e ∈ G.edgeSet := mem_graphEdges_iff.mp he
    induction e using Sym2.inductionOn with | _ u v =>
      have hadj : G.Adj u v := heG
      have hsub1 := hv_sum u
      have hsub2 := hv_sum v
      have hcl : ({u, v} : Finset V) ∈ allCliques G := by
        rw [mem_allCliques_iff]
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hadj
        · exact hadj.symm
        · exact (hab rfl).elim
      have hC := hC_sum {u, v} hcl
      rw [← edgeSubsets_symm_eq u v] at hC
      have hid := vertexSubsets_union_inter_identity u v alpha
      have hpair : ∑ w ∈ s(u, v).toFinset, beta s(u, v) w = x u + x v := by
        rw [Sym2.toFinset_mk_eq, Finset.sum_pair hadj.ne]
      linarith
  exact ⟨alpha, beta, ⟨ha0, hx01, ha_nn, hb_nn, hlink, hdual⟩, hcard_sum, hv_sum, hC_sum⟩

/-- Corollary 1 in value-equivalence form: adding the cluster
cardinality, vertex-covering, and clique-partitioning constraints preserves both the feasible-cost
set infimum and infeasibility for all `c : V → ℝ` and `1 ≤ k`. -/
theorem strengtheningZIG_equiv {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    let objSet₁ := (fun x : V → ℝ ↦ ∑ v : V, c v * x v) ''
      {x | ∃ alpha beta, IsSingleLevelNonlinSol G k x alpha beta}
    let objSet₂ := (fun x : V → ℝ ↦ ∑ v : V, c v * x v) ''
      {x | ∃ alpha beta, IsSingleLevelNonlinSol G k x alpha beta ∧
        (∑ S ∈ nonemptySubsets V, alpha S = k) ∧
        (∀ v : V, ∑ S ∈ vertexSubsets v, alpha S + x v = 1) ∧
        (∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, alpha S ≤ 1)}
    objSet₁ = objSet₂ ∧ sInf objSet₁ = sInf objSet₂ := by
  intro objSet₁ objSet₂
  have hset : objSet₁ = objSet₂ := by
    ext r; constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨alpha, beta, hsol, h1, h2, h3⟩ := cor_strengtheningZIG_feasible hk hx
      exact ⟨x, ⟨alpha, beta, hsol, h1, h2, h3⟩, rfl⟩
    · rintro ⟨x, ⟨alpha, beta, hsol, _⟩, rfl⟩
      exact ⟨x, ⟨alpha, beta, hsol⟩, rfl⟩
  exact ⟨hset, congrArg sInf hset⟩

/-! ### Linearized single-level model (`\eqref{eq:singlelevel}`) and
Theorem 1 -/

/-- Feasibility predicate for the linearized single-level model `\eqref{eq:singlelevel}`. -/
def IsSingleLevelSol (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  (∀ S ∈ nonemptySubsets V, 0 ≤ lam S) ∧
  (∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * lam S ≤
    (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ)) ∧
  (∀ e ∈ graphEdges G, 1 ≤ ∑ S ∈ edgeSupersetSubsets e, lam S + ∑ w ∈ e.toFinset, x w) ∧
  (∑ S ∈ nonemptySubsets V, lam S = k) ∧
  (∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1) ∧
  (∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

/-- Redundancy of `\eqref{eq:singlelevel:linking}` (Section 2.1.3): valid whenever
`k ≤ ∑_{S ∈ 𝒮} lam S` and `∀ v, ∑_{S ∈ 𝒮(v)} lam S + x v = 1`. -/
lemma singleLevel_linking_redundant {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ}
    (hcard : (k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S)
    (hv : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1) :
    ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * lam S ≤
      (Fintype.card V : ℝ) - ∑ v : V, x v - (k : ℝ) := by
  have hsum_v :
      ∑ v : V, ∑ S ∈ vertexSubsets v, lam S = (Fintype.card V : ℝ) - ∑ v : V, x v := by
    have h1 := Finset.sum_congr rfl fun v (_ : v ∈ (Finset.univ : Finset V)) ↦ hv v
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h1
    linarith
  have hS_sum : ∑ S ∈ nonemptySubsets V, ((S.card : ℝ) - 1) * lam S =
      ∑ S ∈ nonemptySubsets V, (S.card : ℝ) * lam S - ∑ S ∈ nonemptySubsets V, lam S := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
  rw [← sum_vertexSubsets_eq_sum_card] at hS_sum
  linarith

/-- Redundancy of `\eqref{eq:singlelevel:dual}` (Section 2.1.3): implied by the vertex-cover
equalities and edge-clique constraints. -/
lemma singleLevel_dual_redundant {G : SimpleGraph V} {x : V → ℝ} {lam : Finset V → ℝ}
    (hv : ∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1)
    (hE : ∀ ⦃u v : V⦄, G.Adj u v → ∑ S ∈ edgeSubsets s(u, v), lam S ≤ 1) :
    ∀ e ∈ graphEdges G, 1 ≤ ∑ S ∈ edgeSupersetSubsets e, lam S + ∑ w ∈ e.toFinset, x w := by
  intro e he
  have heG : e ∈ G.edgeSet := mem_graphEdges_iff.mp he
  induction e using Sym2.inductionOn with | _ u v =>
    have hadj : G.Adj u v := heG
    have hsub1 := hv u
    have hsub2 := hv v
    have hcl := hE hadj
    have hid := vertexSubsets_union_inter_identity u v lam
    have hpair : ∑ w ∈ s(u, v).toFinset, x w = x u + x v := by
      rw [Sym2.toFinset_mk_eq, Finset.sum_pair hadj.ne]
    linarith

/-- Exact equivalence between `\eqref{eq:singlelevel}` and `\eqref{eq:zig-basecont}`
(Section 2.1.3). -/
theorem singleLevel_iff_zigBaseCont {G : SimpleGraph V} {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ} :
    IsSingleLevelSol G k x lam ↔ IsZigBaseContSol G k x lam := by
  constructor
  · rintro ⟨hsupp, hx01, hnn, _, _, hcard, hv, hC⟩
    exact ⟨hsupp, hx01, hnn, hcard, hv, hC⟩
  · rintro ⟨hsupp, hx01, hnn, hcard, hv, hC⟩
    refine ⟨hsupp, hx01, hnn, ?_, ?_, hcard, hv, hC⟩
    · exact singleLevel_linking_redundant (le_of_eq hcard.symm) hv
    · refine singleLevel_dual_redundant hv fun u v huv ↦ ?_
      have hcl : ({u, v} : Finset V) ∈ allCliques G := by
        rw [mem_allCliques_iff]
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact huv
        · exact huv.symm
        · exact (hab rfl).elim
      simpa [edgeSubsets_symm_eq] using hC {u, v} hcl

/-- Feasibility characterization for **Theorem 1**: for `1 ≤ k`,
`\eqref{eq:zig-basecont}` admits a continuous `λ ≥ 0` if and only if `x` is a binary indicator of a
`k`-vertex cut. -/
theorem zigBaseCont_iff_isKVertexCut {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ} :
    (∃ lam, IsZigBaseContSol G k x lam) ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) := by
  constructor
  · rintro ⟨lam, hzig⟩
    obtain ⟨hsupp, hx01, hnn, hlink, hdual, _, _, _⟩ := singleLevel_iff_zigBaseCont.mpr hzig
    have hbeta0 : ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * x w = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
      rcases hx01 w with h | h <;> simp [h]
    have hnonlin : IsSingleLevelNonlinSol G k x lam (fun _ w ↦ x w) :=
      ⟨hsupp, hx01, hnn, fun e _ w _ ↦ by rcases hx01 w with h | h <;> simp [h],
        by linarith, hdual⟩
    exact singleLevelNonlin_iff_isKVertexCut.mp ⟨lam, fun _ w ↦ x w, hnonlin⟩
  · intro hx
    obtain ⟨lam, hbin⟩ := (zigBase_binary_equiv_kVCP hk).mpr hx
    exact ⟨lam, hbin.1, hbin.2.1, fun S hS ↦ by
      rcases hbin.2.2.1 S hS with h | h <;> linarith, hbin.2.2.2⟩

/-- **Theorem 1:** for arbitrary costs `c : V → ℝ` and `1 ≤ k`,
`\eqref{eq:zig-basecont}` is an exact formulation of the `k`-VCP. -/
theorem zigBaseCont_equiv_kVCP {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∀ x lam, IsZigBaseContSol G k x lam →
      IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) ∧
        cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v) ∧
    (∀ V₀, IsKVertexCut G k V₀ →
      let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ lam, IsZigBaseContSol G k x lam ∧ cutCost c V₀ = ∑ v : V, c v * x v) ∧
    (∀ x lam, IsZigBaseContSol G k x lam →
      ((∀ x' lam', IsZigBaseContSol G k x' lam' →
          ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1))) := by
  have h1 : ∀ x lam, IsZigBaseContSol G k x lam →
      IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) ∧
        cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v := fun x lam hzig ↦
    ⟨((zigBaseCont_iff_isKVertexCut hk).mp ⟨lam, hzig⟩).2, cutCost_eq_sum_mul c hzig.2.1⟩
  have h2 : ∀ V₀, IsKVertexCut G k V₀ →
      let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ lam, IsZigBaseContSol G k x lam ∧ cutCost c V₀ = ∑ v : V, c v * x v := by
    intro V₀ hcut x
    have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
    have hV₀ : Finset.univ.filter (fun v ↦ x v = 1) = V₀ := by ext v; simp [x]
    obtain ⟨lam, hzig⟩ := (zigBaseCont_iff_isKVertexCut hk).mpr ⟨hx01, hV₀ ▸ hcut⟩
    have hcost := cutCost_eq_sum_mul c hx01
    rw [hV₀] at hcost
    exact ⟨lam, hzig, hcost⟩
  refine ⟨h1, h2, fun x lam hzig ↦ ?_⟩
  obtain ⟨hcut, hcost⟩ := h1 x lam hzig
  constructor
  · intro hmin
    refine ⟨hcut, fun V₀' hcut' ↦ ?_⟩
    obtain ⟨lam', hzig', hcost'⟩ := h2 V₀' hcut'
    linarith [hmin _ lam' hzig']
  · rintro ⟨_, hmin⟩ x' lam' hzig'
    obtain ⟨hcut', hcost'⟩ := h1 x' lam' hzig'
    linarith [hmin _ hcut']

end ExtendedFormulationProof

end Papers.arxiv_2602_04984
