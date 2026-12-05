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

public import Papers.arxiv_2602_04984.ExtendedFormulation

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Relaxed Master Problem and Greedy Maximal Clique Cover for the $k$-VCP

Formalizes Sections 3.1 and 3.1.1 of Ciccarelli, Furini, Hojny, and Lübbecke
(`arXiv:2602.04984v2`):

## Main declarations

- **Repaired `\zigbases` models:** `IsZigBaseStarEqVertexSol`,
  `zigBaseStarEqVertex_iff_isKVertexCut`, `zigBaseStarEqVertex_equiv_kVCP`,
  `IsZigBaseStarBinarySol`, `zigBaseStarBinary_lamCut_isKVertexCut`,
  `zigBaseStarBinary_equiv_kVCP`, and `zigBaseStarBinary_opt_exists_of_nonneg`.
- **Initial restricted master problem (`\label{sec:initRMP}`, Proposition 4):** `initSubsets`,
  `IsRMPLPFeasible`, `rmp_opt_x_le_one_of_pos`, `rmp_opt_x_le_one`, and
  `initRMP_feasible_of_feasible`.
- **Greedy maximal edge-covering cliques:** `expandClique`,
  `isMaximalClique_expandClique`, `findUncoveredEdge`, `greedyCliqueCoverAux`, `graphEdgeFinset`,
  `greedyCliqueCover`, and `greedyCliqueCover_spec`.

## Source correspondence

- Section 3.1, Proposition 3 (`\label{prop:zigbases}`, `\eqref{eq:zig-bases}`).
- Section 3.1.1, Proposition 4, and greedy maximal clique algorithm.

## Formalization Notes

Proposition 3 simultaneously relaxes `= k` to `≥ k`, vertex equalities
to `≥ 1`, and `allCliques` to edge-covering `C'` with continuous `λ ≥ 0` and binary `x`. Finite
counterexamples appear in `Counterexamples.lean` and `README.md#formalization-notes`; both sharp
repaired formulations
(`IsZigBaseStarEqVertexSol` and `IsZigBaseStarBinarySol`) are proved here.
-/

@[expose] public section

namespace Papers.arxiv_2602_04984

open scoped BigOperators

section RepairedZigBaseStar
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma cutCost_eq_sum_mul (c : V → ℝ) {x : V → ℝ} (hx01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v := by
  classical
  rw [cutCost_def, Finset.sum_filter]
  exact Finset.sum_congr rfl fun v _ ↦ by rcases hx01 v with h | h <;> simp [h]

private lemma indicator_cut_props (c : V → ℝ) (V₀ : Finset V) :
    let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
    (∀ v, x v = 0 ∨ x v = 1) ∧ (Finset.univ.filter fun v ↦ x v = 1) = V₀ ∧
      cutCost c V₀ = ∑ v : V, c v * x v := by
  classical
  intro x; have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
  have hV₀ : (Finset.univ.filter fun v ↦ x v = 1) = V₀ := by ext v; simp [x]
  exact ⟨hx01, hV₀, hV₀ ▸ cutCost_eq_sum_mul c hx01⟩

/-- Repaired `\zigbases` keeping vertex equalities `∑ S ∈ S(v), lam S + x v = 1` with `≥ k`
and edge-covering cliques `C'`. -/
def IsZigBaseStarEqVertexSol (C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧ (∀ v : V, x v = 0 ∨ x v = 1) ∧ (∀ S ∈ nonemptySubsets V, 0 ≤ lam S) ∧
  ((k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S) ∧ (∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1) ∧
  (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)
lemma isZigBaseStarEqVertexSol_def (C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) : IsZigBaseStarEqVertexSol C' k x lam = (lam ∅ = 0 ∧
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ (∀ S ∈ nonemptySubsets V, 0 ≤ lam S) ∧
      ((k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S) ∧ (∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1)
      ∧ (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)) := rfl

/-- Feasibility equivalence for `IsZigBaseStarEqVertexSol` with edge-covering cliques `C'` and
`1 ≤ k`. -/
theorem zigBaseStarEqVertex_iff_isKVertexCut {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ} :
    (∃ lam, IsZigBaseStarEqVertexSol C' k x lam) ↔
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) := by
  constructor
  · rintro ⟨lam, hsupp, hx01, hnn, hcard, hv, hC⟩
    have hq : ∑ e ∈ graphEdges G, ∑ w ∈ e.toFinset, (1 - x w) * x w = 0 := Finset.sum_eq_zero
      fun _ _ ↦ Finset.sum_eq_zero fun w _ ↦ by rcases hx01 w with h | h <;> simp [h]
    refine singleLevelNonlin_iff_isKVertexCut.mp ⟨lam, fun _ w ↦ x w, ⟨hsupp, hx01, hnn,
      fun _ _ w _ ↦ by rcases hx01 w with h | h <;> linarith,
      by linarith [singleLevel_linking_redundant hcard hv], singleLevel_dual_redundant hv
        fun u v huv ↦ let ⟨C, hCC', huC, hvC⟩ := hC'.2 huv; (Finset.sum_le_sum_of_subset_of_nonneg
          (fun S hS ↦ let ⟨hSne, w, hw, hwS⟩ := mem_edgeSubsets_iff.mp hS
            mem_intersectingSubsets_iff.mpr ⟨hSne, w, Finset.mem_inter.mpr ⟨hwS,
              by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩⟩) fun S hSC _ ↦ hnn S
            (mem_nonemptySubsets_iff.mpr
              (mem_intersectingSubsets_iff.mp hSC).1)).trans (hC C hCC')⟩⟩
  · intro hx; obtain ⟨lam, h⟩ := (zigBaseCont_iff_isKVertexCut hk).mpr hx
    exact ⟨lam, h.1, h.2.1, h.2.2.1, h.2.2.2.1.ge, h.2.2.2.2.1,
      fun C hCC' ↦ h.2.2.2.2.2 C (mem_allCliques_iff.mpr (hC'.1 C hCC'))⟩

/-- Exact equivalence between `IsZigBaseStarEqVertexSol` and `k`-VCP for arbitrary `c`,
edge-covering cliques `C'`, and `1 ≤ k`. -/
theorem zigBaseStarEqVertex_equiv_kVCP {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    (∀ x lam, IsZigBaseStarEqVertexSol C' k x lam →
      IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) ∧
        cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v) ∧
    (∀ V₀, IsKVertexCut G k V₀ → let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ lam, IsZigBaseStarEqVertexSol C' k x lam ∧ cutCost c V₀ = ∑ v : V, c v * x v) ∧
    (∀ x lam, IsZigBaseStarEqVertexSol C' k x lam →
      ((∀ x' lam', IsZigBaseStarEqVertexSol C' k x' lam' →
          ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1))) := by
  have h1 x lam (h : IsZigBaseStarEqVertexSol C' k x lam) := And.intro
    ((zigBaseStarEqVertex_iff_isKVertexCut hC' hk).mp ⟨lam, h⟩).2 (cutCost_eq_sum_mul c h.2.1)
  have h2 V₀ (hcut : IsKVertexCut G k V₀) : let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ lam, IsZigBaseStarEqVertexSol C' k x lam ∧ cutCost c V₀ = ∑ v : V, c v * x v :=
    let ⟨hx01, hV₀, hcost⟩ := indicator_cut_props c V₀
    let ⟨lam, hsol⟩ := (zigBaseStarEqVertex_iff_isKVertexCut hC' hk).mpr ⟨hx01, hV₀.symm ▸ hcut⟩
    ⟨lam, hsol, hcost⟩
  refine ⟨h1, h2, fun x lam hs ↦ ⟨fun hm ↦ ⟨(h1 x lam hs).1, fun V₀' h' ↦ by
      obtain ⟨l', hs', _⟩ := h2 V₀' h'; linarith [(h1 x lam hs).2, hm _ l' hs']⟩,
    fun ⟨_, hm⟩ x' l' hs' ↦ by
      linarith [(h1 x lam hs).2, (h1 x' l' hs').2, hm _ (h1 x' l' hs').1]⟩⟩

/-- Repaired `\zigbases` keeping inequalities `≥ k` and `≥ 1` with binary `lam S ∈ {0, 1}`. -/
def IsZigBaseStarBinarySol (C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧ (∀ v : V, x v = 0 ∨ x v = 1) ∧ (∀ S ∈ nonemptySubsets V, lam S = 0 ∨ lam S = 1) ∧
  ((k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S) ∧ (∀ v : V, 1 ≤ ∑ S ∈ vertexSubsets v, lam S + x v) ∧
  (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)
lemma isZigBaseStarBinarySol_def (C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) : IsZigBaseStarBinarySol C' k x lam = (lam ∅ = 0 ∧
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ (∀ S ∈ nonemptySubsets V, lam S = 0 ∨ lam S = 1) ∧
      ((k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S) ∧ (∀ v : V, 1 ≤ ∑ S ∈ vertexSubsets v, lam S + x v)
      ∧ (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)) := rfl

private lemma zigBaseStarBinary_from_lam {C' : Finset (Finset V)} {k : ℕ} {V₀ : Finset V}
    {lam : Finset V → ℝ} (h0 : lam ∅ = 0) (hl01 : ∀ S ∈ nonemptySubsets V, lam S = 0 ∨ lam S = 1)
    (hcard : (k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S)
    (hC : ∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)
    (hV₀ : V₀ = Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0) :
    IsZigBaseStarBinarySol C' k (fun v ↦ if v ∈ V₀ then 1 else 0) lam := by
  refine ⟨h0, fun v ↦ by dsimp only; split_ifs <;> simp, hl01, hcard, fun v ↦ ?_, hC⟩
  have hnn S (hSv : S ∈ vertexSubsets v) : 0 ≤ lam S := (hl01 S
    (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩)).elim (·.ge) (· ▸ zero_le_one)
  by_cases hv : v ∈ V₀
  · simp [hv, Finset.sum_nonneg hnn]
  · obtain ⟨S₀, hS₀v, hS₀ne⟩ : ∃ S ∈ vertexSubsets v, lam S ≠ 0 := by
      by_contra! h; exact hv (hV₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.sum_eq_zero h⟩)
    simp [hv]; linarith [Finset.single_le_sum (f := lam) hnn hS₀v, (hl01 S₀
      (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hS₀v⟩)).resolve_left hS₀ne]
private lemma zigBaseStarBinary_of_cut {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} (hk : 1 ≤ k) {V₀ : Finset V}
    (hcut : IsKVertexCut G k V₀) : let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
    ∃ lam, IsZigBaseStarBinarySol C' k x lam ∧ cutCost c V₀ = ∑ v : V, c v * x v :=
  let ⟨lam, h, hV₀eq⟩ := (extendedE1_feasible_iff hC' hk V₀).mp hcut
  ⟨lam, zigBaseStarBinary_from_lam h.1 h.2.1 h.2.2.1.ge h.2.2.2.2 hV₀eq,
    (indicator_cut_props c V₀).2.2⟩

/-- For any `(x, lam)` satisfying `IsZigBaseStarBinarySol` under vertex-and-edge-covering cliques
`C'`, `V₀_lam := {v | ∑ S ∈ S(v), lam S = 0}` is a `k`-vertex cut with `cutCost c V₀_lam ≤ c · x`
whenever `c ≥ 0`. -/
theorem zigBaseStarBinary_lamCut_isKVertexCut {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsVertexAndEdgeCoveringCliques G C') (c : V → ℝ) {k : ℕ} {x : V → ℝ}
    {lam : Finset V → ℝ} (hsol : IsZigBaseStarBinarySol C' k x lam) :
    let V₀_lam := Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0
    IsKVertexCut G k V₀_lam ∧ ((∀ v : V, 0 ≤ c v) → cutCost c V₀_lam ≤ ∑ v : V, c v * x v) := by
  classical
  intro V₀_lam; obtain ⟨_, hx01, hl01, hcard, hv_ge, hC⟩ := hsol
  have hl_nn S (hS : S ∈ nonemptySubsets V) : 0 ≤ lam S :=
    (hl01 S hS).elim (·.ge) (· ▸ zero_le_one)
  let P : Finset (Finset V) := (nonemptySubsets V).filter fun S ↦ lam S = 1
  have hPcard : k ≤ P.card := Nat.cast_le.mp <| hcard.trans_eq <| by
    rw [← Finset.sum_subset (Finset.filter_subset _ _) fun S hS hn ↦ (hl01 S hS).resolve_right
      fun h1 ↦ hn (Finset.mem_filter.mpr ⟨hS, h1⟩),
      Finset.sum_congr rfl fun _ hS ↦ (Finset.mem_filter.mp hS).2]; simp [P]
  have hnot_both {C S₁ S₂} (hCC' : C ∈ C') (hS₁ : S₁ ∈ P) (hS₂ : S₂ ∈ P) (hne : S₁ ≠ S₂) {u v}
      (hu : u ∈ S₁) (huC : u ∈ C) (hv : v ∈ S₂) (hvC : v ∈ C) : False := by
    have hm {S w} (hwS : w ∈ S) (hwC : w ∈ C) :=
      mem_intersectingSubsets_iff.mpr ⟨⟨w, hwS⟩, w, Finset.mem_inter.mpr ⟨hwS, hwC⟩⟩
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg (f := lam) (Finset.insert_subset (hm hu huC)
      (Finset.singleton_subset_iff.mpr (hm hv hvC))) fun S hSC _ ↦ hl_nn S
        (mem_nonemptySubsets_iff.mpr (mem_intersectingSubsets_iff.mp hSC).1)).trans (hC C hCC')
    rw [Finset.sum_pair hne] at hle
    linarith [(Finset.mem_filter.mp hS₁).2, (Finset.mem_filter.mp hS₂).2]
  have hmemP {v} (hv : v ∉ V₀_lam) : ∃ S ∈ P, v ∈ S := by
    obtain ⟨S, hSv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun h0 ↦
      hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
    have hSne := mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨hSne, (hl01 S hSne).resolve_left hne⟩,
      mem_vertexSubsets_iff.mp hSv⟩
  refine ⟨?_, fun hc ↦ ?_⟩
  · let H := remainingGraph G V₀_lam
    have : Finite H.ConnectedComponent := Finite.of_surjective _ fun C ↦ C.exists_rep
    rw [isKVertexCut_iff, remainingComponents_def]
    have hex (S : P) : ∃ w : ↑((V₀_lam : Set V)ᶜ), w.1 ∈ S.1 := by
      obtain ⟨w, hw⟩ := mem_nonemptySubsets_iff.mp (Finset.mem_filter.mp S.2).1
      refine ⟨⟨w, fun hw0 ↦ ?_⟩, hw⟩
      have hge := Finset.single_le_sum (f := lam) (fun T hT ↦ hl_nn T (mem_nonemptySubsets_iff.mpr
        ⟨w, mem_vertexSubsets_iff.mp hT⟩)) (mem_vertexSubsets_iff.mpr hw)
      linarith [(Finset.mem_filter.mp hw0).2, (Finset.mem_filter.mp S.2).2]
    have hstep {a b : ↑((V₀_lam : Set V)ᶜ)} (w : H.Walk a b) : ∀ S ∈ P, a.1 ∈ S → b.1 ∈ S := by
      induction w with
      | nil => exact fun _ _ ↦ id
      | @cons a b _ hadj _ ih =>
        intro S hS ha; obtain ⟨S', hS', hbS'⟩ := hmemP b.2
        exact ih S hS ((Classical.byContradiction fun hne ↦ by
          obtain ⟨_, hCC', huC, hvC⟩ := hC'.1.2 hadj
          exact hnot_both hCC' hS hS' hne ha huC hbS' hvC : S = S') ▸ hbS')
    have hinj : Function.Injective (fun S : P ↦ H.connectedComponentMk (hex S).choose) :=
      fun S₁ S₂ hφ ↦ by
        obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact hφ; by_contra hne
        obtain ⟨_, hCC', hwC⟩ := hC'.2 (hex S₂).choose.1
        exact hnot_both hCC' S₁.2 S₂.2 (fun h ↦ hne (Subtype.ext h))
          (hstep wk S₁.1 S₁.2 (hex S₁).choose_spec) hwC (hex S₂).choose_spec hwC
    exact hPcard.trans
      (by simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective _ hinj)
  · rw [← cutCost_eq_sum_mul c hx01, cutCost_def, cutCost_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hx01 v).resolve_left fun h0 ↦ by
        have := hv_ge v; rw [(Finset.mem_filter.mp hv).2, zero_add] at this; linarith⟩)
      fun v _ _ ↦ hc v

/-- Exact optimality equivalence between `IsZigBaseStarBinarySol` and `IsOptKVertexCut` when
`C'` is vertex-and-edge-covering, `∀ v, 0 < c v`, and `1 ≤ k`. -/
theorem zigBaseStarBinary_equiv_kVCP {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsVertexAndEdgeCoveringCliques G C') {c : V → ℝ} (hc : ∀ v : V, 0 < c v)
    {k : ℕ} (hk : 1 ≤ k) :
    (∀ x lam, IsZigBaseStarBinarySol C' k x lam →
      let V₀_lam := Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0
      IsKVertexCut G k V₀_lam ∧ cutCost c V₀_lam ≤ ∑ v : V, c v * x v) ∧
    (∀ V₀, IsKVertexCut G k V₀ → let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      ∃ lam, IsZigBaseStarBinarySol C' k x lam ∧ cutCost c V₀ = ∑ v : V, c v * x v) ∧
    (∀ x lam, IsZigBaseStarBinarySol C' k x lam →
      ((∀ x' lam', IsZigBaseStarBinarySol C' k x' lam' →
          ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1))) := by
  refine ⟨fun x lam hs ↦ let r := zigBaseStarBinary_lamCut_isKVertexCut hC' c hs
      ⟨r.1, r.2 fun v ↦ (hc v).le⟩, fun V₀ hcut ↦ zigBaseStarBinary_of_cut hC'.1 c hk hcut,
    fun x lam hs ↦ ⟨fun hm ↦ ?_, fun ⟨_, hm⟩ x' l' hs' ↦ by
      have r := zigBaseStarBinary_lamCut_isKVertexCut hC' c hs'
      linarith [cutCost_eq_sum_mul c hs.2.1, hm _ r.1, r.2 fun v ↦ (hc v).le]⟩⟩
  let V₀ := Finset.univ.filter fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0
  let x' : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
  have hx'_le v : x' v ≤ x v := by
    by_cases hv : v ∈ V₀
    · have hge := hs.2.2.2.2.1 v; rw [(Finset.mem_filter.mp hv).2, zero_add] at hge
      simp [x', hv, (hs.2.1 v).resolve_left fun h0 ↦ by linarith]
    · simp only [x', hv, ↓reduceIte]; rcases hs.2.1 v with h0 | h1 <;> linarith
  have hx_eq : x = x' := funext fun v ↦ by_contra fun hne ↦ by
    linarith [hm x' lam (zigBaseStarBinary_from_lam hs.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2.2 rfl),
      Finset.sum_lt_sum (fun w _ ↦ mul_le_mul_of_nonneg_left (hx'_le w) (hc w).le) ⟨v,
        Finset.mem_univ v, mul_lt_mul_of_pos_left (lt_of_le_of_ne (hx'_le v) (Ne.symm hne)) (hc v)⟩]
  refine ⟨?_, fun _ h' ↦ let ⟨_, hs'', _⟩ := zigBaseStarBinary_of_cut hC'.1 c hk h'
      by linarith [cutCost_eq_sum_mul c hs.2.1, hm _ _ hs'']⟩
  rw [hx_eq, (indicator_cut_props c V₀).2.1]
  exact (zigBaseStarBinary_lamCut_isKVertexCut hC' c hs).1

/-- When `∀ v, 0 ≤ c v` and `k`-VCP is feasible under vertex-and-edge-covering cliques `C'` and
`1 ≤ k`, there exists an optimal `(x, lam)` of `IsZigBaseStarBinarySol` whose vertex cut
`{v | x v = 1}` is `IsOptKVertexCut G c k`. -/
theorem zigBaseStarBinary_opt_exists_of_nonneg {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : IsVertexAndEdgeCoveringCliques G C') {c : V → ℝ} (hc : ∀ v : V, 0 ≤ c v)
    {k : ℕ} (hk : 1 ≤ k) (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    ∃ x lam, IsZigBaseStarBinarySol C' k x lam ∧ (∀ x' lam', IsZigBaseStarBinarySol C' k x' lam' →
        ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ∧
      IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1) := by
  classical
  obtain ⟨V₀, hV₀m, hV₀min⟩ := (Finset.univ.filter fun V₀ : Finset V ↦ IsKVertexCut G k V₀
    ).exists_min_image (cutCost c)
      (let ⟨V₀, hV₀⟩ := hfeas; ⟨V₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hV₀⟩⟩)
  have hopt : IsOptKVertexCut G c k V₀ := ⟨(Finset.mem_filter.mp hV₀m).2,
    fun _ hc' ↦ hV₀min _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'⟩)⟩
  obtain ⟨lam, hsol, _⟩ := zigBaseStarBinary_of_cut hC'.1 c hk hopt.1
  exact ⟨fun v ↦ if v ∈ V₀ then 1 else 0, lam, hsol, fun _ _ hs' ↦ by
    obtain ⟨hc', hcost'⟩ := zigBaseStarBinary_lamCut_isKVertexCut hC' c hs'
    linarith [hopt.2 _ hc', hcost' hc], by rw [(indicator_cut_props c V₀).2.1]; exact hopt⟩
end RepairedZigBaseStar

section InitialRMP
/-- Initial RMP column family `{{v} : v ∈ V}` (Section 3.1.1). -/
def initSubsets (V : Type*) [Fintype V] : Finset (Finset V) :=
  Finset.univ.map ⟨fun v : V ↦ ({v} : Finset V), Finset.singleton_injective⟩
lemma initSubsets_def (V : Type*) [Fintype V] : initSubsets V =
    Finset.univ.map ⟨fun v : V ↦ ({v} : Finset V), Finset.singleton_injective⟩ := rfl
@[simp, grind =] lemma mem_initSubsets_iff {V : Type*} [Fintype V] {S : Finset V} :
    S ∈ initSubsets V ↔ ∃ v : V, S = {v} := by simp [initSubsets_def, eq_comm]
lemma initSubsets_subset_nonemptySubsets {V : Type*} [Fintype V] :
    initSubsets V ⊆ nonemptySubsets V := fun _ hS ↦
  let ⟨v, hv⟩ := mem_initSubsets_iff.mp hS; mem_nonemptySubsets_iff.mpr ⟨v, hv ▸ by simp⟩

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- RMP LP relaxation feasibility on column subset `Sbar` and cliques `C'` without `x_v ≤ 1`. -/
def IsRMPLPFeasible (Sbar C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) : Prop :=
  (∀ S, S ∉ Sbar → lam S = 0) ∧ (∀ v : V, 0 ≤ x v) ∧ (∀ S ∈ Sbar, 0 ≤ lam S) ∧
  ((k : ℝ) ≤ ∑ S ∈ Sbar, lam S) ∧ (∀ v : V, 1 ≤ ∑ S ∈ Sbar ∩ vertexSubsets v, lam S + x v) ∧
  (∀ C ∈ C', ∑ S ∈ Sbar ∩ intersectingSubsets C, lam S ≤ 1)
lemma isRMPLPFeasible_def (Sbar C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ)
    (lam : Finset V → ℝ) : IsRMPLPFeasible Sbar C' k x lam = ((∀ S, S ∉ Sbar → lam S = 0) ∧
      (∀ v : V, 0 ≤ x v) ∧ (∀ S ∈ Sbar, 0 ≤ lam S) ∧ ((k : ℝ) ≤ ∑ S ∈ Sbar, lam S) ∧
      (∀ v : V, 1 ≤ ∑ S ∈ Sbar ∩ vertexSubsets v, lam S + x v) ∧
      (∀ C ∈ C', ∑ S ∈ Sbar ∩ intersectingSubsets C, lam S ≤ 1)) := rfl

/-- Clamping `x' v := min (x v) 1` preserves `IsRMPLPFeasible`, never increases objective for
`c ≥ 0`, and strictly improves objective whenever `1 < x v` and `∀ v, 0 < c v`. -/
theorem rmp_opt_x_le_one_of_pos {Sbar C' : Finset (Finset V)} {k : ℕ} {x : V → ℝ}
    {lam : Finset V → ℝ} (hfeas : IsRMPLPFeasible Sbar C' k x lam) (c : V → ℝ) :
    let x' : V → ℝ := fun v ↦ min (x v) 1
    IsRMPLPFeasible Sbar C' k x' lam ∧ (∀ v : V, 0 ≤ x' v ∧ x' v ≤ 1) ∧
    ((∀ v : V, 0 ≤ c v) → ∑ v : V, c v * x' v ≤ ∑ v : V, c v * x v) ∧
    ((∀ v : V, 0 < c v) → (∃ v : V, 1 < x v) → ∑ v : V, c v * x' v < ∑ v : V, c v * x v) := by
  intro x'; obtain ⟨hsupp, hx_nn, hl_nn, hcard, hv_ge, hC⟩ := hfeas
  refine ⟨⟨hsupp, fun v ↦ le_min (hx_nn v) zero_le_one, hl_nn, hcard, fun v ↦ ?_, hC⟩,
    fun v ↦ ⟨le_min (hx_nn v) zero_le_one, min_le_right _ _⟩,
    fun hc ↦ Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _) (hc v),
    fun hc ⟨v₀, hv₀⟩ ↦ Finset.sum_lt_sum (fun v _ ↦ mul_le_mul_of_nonneg_left (min_le_left _ _)
      (hc v).le) ⟨v₀, Finset.mem_univ _, mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (min_le_right _ _) hv₀) (hc v₀)⟩⟩
  rcases le_or_gt (x v) 1 with hv | hv
  · simpa [x', min_eq_left hv] using hv_ge v
  · linarith [show x' v = 1 from min_eq_right hv.le,
      Finset.sum_nonneg (s := Sbar ∩ vertexSubsets v) fun S hS ↦ hl_nn S (Finset.mem_inter.mp hS).1]

/-- When `∀ v, 0 < c v`, every optimal RMP LP solution automatically satisfies `∀ v, x v ≤ 1`. -/
theorem rmp_opt_x_le_one {Sbar C' : Finset (Finset V)} {k : ℕ} {x : V → ℝ} {lam : Finset V → ℝ}
    (hfeas : IsRMPLPFeasible Sbar C' k x lam) {c : V → ℝ} (hc : ∀ v : V, 0 < c v)
    (hopt : ∀ x' lam', IsRMPLPFeasible Sbar C' k x' lam' →
      ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) : ∀ v : V, x v ≤ 1 := by
  by_contra! hgt; linarith [hopt _ lam (rmp_opt_x_le_one_of_pos hfeas c).1,
    (rmp_opt_x_le_one_of_pos hfeas c).2.2.2 hc hgt]

/-- **Proposition 4:** whenever `G` admits a `k`-vertex cut and every
member of `C'` is a clique of `G`, the initial RMP (`Sbar = initSubsets V`) admits a binary
feasible solution `(x, lam)` also satisfying `IsZigBaseStarEqVertexSol C' k x lam`. -/
theorem initRMP_feasible_of_feasible {G : SimpleGraph V} {C' : Finset (Finset V)}
    (hC' : ∀ C ∈ C', G.IsClique (C : Set V)) {k : ℕ}
    (hfeas : ∃ V₀ : Finset V, IsKVertexCut G k V₀) :
    ∃ x lam, IsRMPLPFeasible (initSubsets V) C' k x lam ∧ IsZigBaseStarEqVertexSol C' k x lam ∧
      (∀ v : V, x v = 0 ∨ x v = 1) ∧ (∀ S ∈ initSubsets V, lam S = 0 ∨ lam S = 1) := by
  classical
  obtain ⟨I, hI_indep, hI_card⟩ := exists_isKVertexCut_iff_exists_isNIndepSet.mp hfeas
  let I_sing := I.image fun v ↦ ({v} : Finset V)
  let x : V → ℝ := fun v ↦ if v ∈ I then 0 else 1
  let lam : Finset V → ℝ := fun S ↦ if S ∈ I_sing then 1 else 0
  have hI_sub : I_sing ⊆ initSubsets V := fun _ hS ↦
    let ⟨v, _, hv⟩ := Finset.mem_image.mp hS; mem_initSubsets_iff.mpr ⟨v, hv.symm⟩
  have hsum T : ∑ S ∈ T, lam S = ((T ∩ I_sing).card : ℝ) := by
    simp only [lam, Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsupp S (hS : S ∉ initSubsets V) : lam S = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (hI_sub h) hS
  have hinter T : ∑ S ∈ initSubsets V ∩ T, lam S = ∑ S ∈ T, lam S := Finset.sum_subset
    Finset.inter_subset_right fun S _ hn ↦ hsupp S fun hS ↦ hn (Finset.mem_inter.mpr ⟨hS, ‹_›⟩)
  have hx01 v : x v = 0 ∨ x v = 1 := by dsimp [x]; split_ifs <;> simp
  have hl_nn S : 0 ≤ lam S := by dsimp [lam]; split_ifs <;> norm_num
  have hv_eq v : ∑ S ∈ vertexSubsets v, lam S + x v = 1 := by
    rw [Finset.sum_eq_single_of_mem {v} (mem_vertexSubsets_iff.mpr (by simp)) fun S hSv hne ↦
      ite_eq_right_iff.mpr fun hS ↦ let ⟨w, _, hw⟩ := Finset.mem_image.mp hS
        absurd (hw.symm.trans (congrArg singleton (Finset.mem_singleton.mp
          (hw ▸ mem_vertexSubsets_iff.mp hSv)).symm)) hne]
    simp only [x, Finset.mem_image, Finset.singleton_inj, exists_eq_right]
    split_ifs <;> norm_num
  have hC_all C (hC : C ∈ C') : ∑ S ∈ intersectingSubsets C, lam S ≤ 1 := by
    rw [hsum]; exact_mod_cast Finset.card_le_one.mpr fun S₁ hS₁ S₂ hS₂ ↦ by
      obtain ⟨u, huI, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hS₁).2
      obtain ⟨v, hvI, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hS₂).2
      obtain ⟨_, a, ha⟩ := mem_intersectingSubsets_iff.mp (Finset.mem_inter.mp hS₁).1
      obtain ⟨_, b, hb⟩ := mem_intersectingSubsets_iff.mp (Finset.mem_inter.mp hS₂).1
      simp only [Finset.mem_inter, Finset.mem_singleton] at ha hb; by_contra hne
      exact hI_indep huI hvI (fun h ↦ hne (congrArg singleton h))
        (hC' C hC (ha.1 ▸ ha.2) (hb.1 ▸ hb.2) fun h ↦ hne (congrArg singleton h))
  have hcard : (I_sing.card : ℝ) = k := by
    rw [Finset.card_image_of_injective _ Finset.singleton_injective]; exact_mod_cast hI_card
  refine ⟨x, lam, ⟨hsupp, fun v ↦ (hx01 v).elim (·.ge) (· ▸ zero_le_one), fun S _ ↦ hl_nn S,
    by rw [hsum, Finset.inter_eq_right.mpr hI_sub, hcard], fun v ↦ (hinter _).symm ▸ (hv_eq v).ge,
    fun C hC ↦ (hinter _).symm ▸ hC_all C hC⟩, ⟨hsupp ∅ (by simp), hx01, fun S _ ↦ hl_nn S,
    by rw [hsum, Finset.inter_eq_right.mpr
      (hI_sub.trans initSubsets_subset_nonemptySubsets), hcard],
    hv_eq, hC_all⟩, hx01, fun S _ ↦ by dsimp [lam]; split_ifs <;> simp⟩
end InitialRMP

section GreedyCliqueCover
variable {V : Type*}

/-- Greedily enlarges a clique `C` by scanning vertices in `LinearOrder V` (Section 3.1.1). -/
def expandClique (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (C : Finset V) : Finset V := ((Finset.univ : Finset V).sort (· ≤ ·)).foldl
  (fun acc w ↦ if w ∉ acc ∧ ∀ u ∈ acc, G.Adj w u then insert w acc else acc) C
lemma expandClique_def (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (C : Finset V) : expandClique G C = ((Finset.univ : Finset V).sort (· ≤ ·)).foldl
      (fun acc w ↦ if w ∉ acc ∧ ∀ u ∈ acc, G.Adj w u then insert w acc else acc) C := rfl

private lemma foldl_expand_inv (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (ws : List V) (C : Finset V) : let step := fun (acc : Finset V) (w : V) ↦
      if w ∉ acc ∧ ∀ u ∈ acc, G.Adj w u then insert w acc else acc
    C ⊆ ws.foldl step C ∧ (G.IsClique (C : Set V) → G.IsClique (↑(ws.foldl step C) : Set V)) ∧
      ∀ w ∈ ws, w ∈ ws.foldl step C ∨ ∃ u ∈ ws.foldl step C, ¬ G.Adj w u := by
  induction ws generalizing C with
  | nil => exact ⟨Finset.Subset.rfl, id, fun _ hw ↦ by simp at hw⟩
  | cons w₀ ws ih =>
    intro step; dsimp only [List.foldl_cons]
    have hsub : C ⊆ step C w₀ := by
      dsimp only [step]; split_ifs <;> [exact Finset.subset_insert _ _; exact Finset.Subset.rfl]
    obtain ⟨is, ic, im⟩ := ih (step C w₀)
    refine ⟨hsub.trans is, fun hC ↦ ic (by
      dsimp only [step]; split_ifs with h
      · exact Finset.coe_insert w₀ C ▸
          (G.isClique_insert_of_notMem (Finset.mem_coe.not.mpr h.1)).mpr ⟨hC, h.2⟩
      · exact hC), fun w hw ↦ (List.mem_cons.mp hw).elim (by
        rintro rfl; by_cases hc : ∀ u ∈ C, G.Adj w u
        · exact Or.inl (is (by dsimp only [step]; split_ifs <;> simp_all))
        · push Not at hc; obtain ⟨u, hu, hn⟩ := hc; exact Or.inr ⟨u, is (hsub hu), hn⟩) (im w)⟩

lemma subset_expandClique (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (C : Finset V) : C ⊆ expandClique G C :=
  expandClique_def G C ▸ (foldl_expand_inv G ((Finset.univ : Finset V).sort (· ≤ ·)) C).1
lemma isClique_expandClique (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    {C : Finset V} (hC : G.IsClique (C : Set V)) : G.IsClique (expandClique G C : Set V) :=
  expandClique_def G C ▸ (foldl_expand_inv G ((Finset.univ : Finset V).sort (· ≤ ·)) C).2.1 hC
/-- `expandClique G C` produces an inclusion-wise maximal clique when `C` is a clique. -/
theorem isMaximalClique_expandClique (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] {C : Finset V} (hC : G.IsClique (C : Set V)) :
    Maximal G.IsClique (expandClique G C : Set V) := by
  rw [SimpleGraph.isMaximalClique_iff]
  refine ⟨isClique_expandClique G hC, fun t ht hsub w hwt ↦ by_contra fun hwnot ↦ ?_⟩
  have hinv := (foldl_expand_inv G ((Finset.univ : Finset V).sort (· ≤ ·)) C).2.2 w
    ((Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ w))
  exact (expandClique_def G C ▸ hinv).elim hwnot
    fun ⟨u, hu, hn⟩ ↦ hn (ht hwt (hsub hu) fun h ↦ hwnot (h ▸ hu))
private lemma pair_toFinset_subset_expandClique (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (u v : V) : s(u, v).toFinset ⊆ expandClique G {u, v} := fun w hw ↦ by
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hw) with rfl | rfl <;>
    exact subset_expandClique G _ (by simp)

/-- Scans `(us, ws)` in order for the first `(u, v)` with `u < v` and `s(u, v) ∈ uncovered`. -/
def findUncoveredEdge [DecidableEq V] [LT V] [DecidableLT V]
    (us ws : List V) (uncovered : Finset (Sym2 V)) : Option (V × V) :=
  us.findSome? fun u ↦ (ws.find? fun v ↦ u < v ∧ s(u, v) ∈ uncovered).map fun v ↦ (u, v)
lemma findUncoveredEdge_def [DecidableEq V] [LT V] [DecidableLT V] (us ws : List V)
    (uncovered : Finset (Sym2 V)) : findUncoveredEdge us ws uncovered = us.findSome? fun u ↦
      (ws.find? fun v ↦ u < v ∧ s(u, v) ∈ uncovered).map fun v ↦ (u, v) := rfl
private lemma findUncoveredEdge_some [DecidableEq V] [LT V] [DecidableLT V] {us ws : List V}
    {uncovered : Finset (Sym2 V)} {u v : V} (h : findUncoveredEdge us ws uncovered = some (u, v)) :
    u ∈ us ∧ v ∈ ws ∧ u < v ∧ s(u, v) ∈ uncovered := by
  induction us with
  | nil => simp [findUncoveredEdge_def] at h
  | cons u₀ us ih =>
    rw [findUncoveredEdge_def, List.findSome?_cons] at h
    cases hf : ws.find? (fun v ↦ decide (u₀ < v ∧ s(u₀, v) ∈ uncovered)) with
    | some w =>
      rw [hf] at h; obtain ⟨rfl, rfl⟩ := by simpa using h
      exact ⟨.head _, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    | none => rw [hf, Option.map_none] at h; exact ⟨.tail _ (ih h).1, (ih h).2⟩
private lemma findUncoveredEdge_none [DecidableEq V] [LT V] [DecidableLT V] {us ws : List V}
    {uncovered : Finset (Sym2 V)} (h : findUncoveredEdge us ws uncovered = none) :
    ∀ u ∈ us, ∀ v ∈ ws, u < v → s(u, v) ∉ uncovered := by
  rw [findUncoveredEdge_def, List.findSome?_eq_none_iff] at h; intro u hu v hv huv
  simpa [huv] using List.find?_eq_none.mp (Option.map_eq_none_iff.mp (h u hu)) v hv

/-- Iterative greedy maximal edge-covering clique builder terminating via `uncovered.card`. -/
def greedyCliqueCoverAux (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    (uncovered : Finset (Sym2 V)) : Finset (Finset V) :=
  let vs := (Finset.univ : Finset V).sort (· ≤ ·)
  match _hfind : findUncoveredEdge vs vs uncovered with
  | none => ∅
  | some (u, v) => let C := expandClique G {u, v}
    insert C (greedyCliqueCoverAux G (uncovered.filter fun e : Sym2 V ↦ ¬ e.toFinset ⊆ C))
termination_by uncovered.card
decreasing_by exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ (Finset.mem_filter.mp
  (hsub (findUncoveredEdge_some _hfind).2.2.2)).2 (pair_toFinset_subset_expandClique G u v)⟩
lemma greedyCliqueCoverAux_def (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (uncovered : Finset (Sym2 V)) : greedyCliqueCoverAux G uncovered =
      match findUncoveredEdge ((Finset.univ : Finset V).sort (· ≤ ·))
          ((Finset.univ : Finset V).sort (· ≤ ·)) uncovered with
      | none => ∅
      | some (u, v) => insert (expandClique G {u, v}) (greedyCliqueCoverAux G
          (uncovered.filter fun e : Sym2 V ↦ ¬ e.toFinset ⊆ expandClique G {u, v})) := by
  conv_lhs => rw [greedyCliqueCoverAux]
  cases findUncoveredEdge ((Finset.univ : Finset V).sort (· ≤ ·)) _ uncovered <;> simp

/-- Computable `Finset` of edges of `G` under `[Fintype V] [LinearOrder V] [DecidableRel G.Adj]`. -/
def graphEdgeFinset (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] :
    Finset (Sym2 V) := ((Finset.univ : Finset (V × V)).filter
      (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)).image fun p ↦ s(p.1, p.2)
lemma graphEdgeFinset_def (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] :
    graphEdgeFinset G = ((Finset.univ : Finset (V × V)).filter
      (fun p ↦ p.1 < p.2 ∧ G.Adj p.1 p.2)).image fun p ↦ s(p.1, p.2) := rfl
lemma mem_graphEdgeFinset_iff (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj]
    {e : Sym2 V} : e ∈ graphEdgeFinset G ↔ e ∈ G.edgeSet := by
  simp only [graphEdgeFinset_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, h⟩, he⟩ ↦ he ▸ h, fun he ↦ ?_⟩
  induction e using Sym2.inductionOn with | _ u v =>
    rcases lt_trichotomy u v with h | h | h
    exacts [⟨(u, v), ⟨h, he⟩, rfl⟩, ((he : G.Adj u v).ne h).elim, ⟨(v, u), ⟨h, he.symm⟩,
      Sym2.eq_swap⟩]

/-- Greedy maximal edge-covering clique cover `C'` of `G` (Section 3.1.1). -/
def greedyCliqueCover (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] :
    Finset (Finset V) := greedyCliqueCoverAux G (graphEdgeFinset G)
lemma greedyCliqueCover_def (G : SimpleGraph V) [Fintype V] [LinearOrder V] [DecidableRel G.Adj] :
    greedyCliqueCover G = greedyCliqueCoverAux G (graphEdgeFinset G) := rfl
private lemma greedyCliqueCoverAux_spec (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] (uncovered : Finset (Sym2 V)) (hsub : ∀ e ∈ uncovered, e ∈ G.edgeSet) :
    (∀ C ∈ greedyCliqueCoverAux G uncovered, Maximal G.IsClique (C : Set V)) ∧
      ∀ e ∈ uncovered, ∃ C ∈ greedyCliqueCoverAux G uncovered, e.toFinset ⊆ C := by
  let vs := (Finset.univ : Finset V).sort (· ≤ ·); rw [greedyCliqueCoverAux_def]
  cases hfind : findUncoveredEdge vs vs uncovered with
  | none =>
    refine ⟨by simp, fun e he ↦ False.elim ?_⟩
    induction e using Sym2.inductionOn with
    | _ a b =>
      have hm x : x ∈ vs := (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_univ x)
      rcases lt_trichotomy a b with h | h | h
      exacts [findUncoveredEdge_none hfind a (hm a) b (hm b) h he,
        G.not_isDiag_of_mem_edgeSet (hsub _ he) (Sym2.mk_isDiag_iff.mpr h),
        findUncoveredEdge_none hfind b (hm b) a (hm a) h (Sym2.eq_swap ▸ he)]
  | some p =>
    rcases p with ⟨u, v⟩; have huv := (findUncoveredEdge_some hfind).2.2.2
    let C := expandClique G {u, v}
    obtain ⟨ih_cl, ih_cov⟩ := greedyCliqueCoverAux_spec G (uncovered.filter fun e : Sym2 V ↦
      ¬ e.toFinset ⊆ C) fun e he ↦ hsub e (Finset.mem_filter.mp he).1
    refine ⟨fun C' hC' ↦ (Finset.mem_insert.mp hC').elim (fun h ↦ h ▸ isMaximalClique_expandClique
        G (by simpa [SimpleGraph.isClique_pair] using fun _ ↦ hsub _ huv)) (ih_cl C'),
      fun e he ↦ if heC : e.toFinset ⊆ C then ⟨C, Finset.mem_insert_self C _, heC⟩
        else let ⟨C', hm, hc⟩ := ih_cov e (Finset.mem_filter.mpr ⟨he, heC⟩)
          ⟨C', Finset.mem_insert_of_mem hm, hc⟩⟩
termination_by uncovered.card
decreasing_by exact Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub' ↦
  (Finset.mem_filter.mp (hsub' huv)).2 (pair_toFinset_subset_expandClique G u v)⟩

/-- Correctness of `greedyCliqueCover`: it produces an edge-covering family of inclusion-wise
maximal cliques of `G`. -/
theorem greedyCliqueCover_spec (G : SimpleGraph V) [Fintype V] [LinearOrder V]
    [DecidableRel G.Adj] : IsEdgeCoveringCliques G (greedyCliqueCover G) ∧
      ∀ C ∈ greedyCliqueCover G, Maximal G.IsClique (C : Set V) := by
  rw [greedyCliqueCover_def]
  obtain ⟨hcl, hcov⟩ := greedyCliqueCoverAux_spec G (graphEdgeFinset G)
    fun e he ↦ (mem_graphEdgeFinset_iff G).mp he
  refine ⟨⟨fun C hC ↦ (hcl C hC).1, fun u v huv ↦ ?_⟩, hcl⟩
  obtain ⟨C, hCmem, hCsub⟩ := hcov s(u, v) ((mem_graphEdgeFinset_iff G).mpr huv)
  exact ⟨C, hCmem, hCsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)),
    hCsub (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v))⟩
end GreedyCliqueCover

end Papers.arxiv_2602_04984
