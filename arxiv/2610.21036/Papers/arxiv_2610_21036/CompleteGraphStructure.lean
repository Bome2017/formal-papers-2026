module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangxu Kong, "Linear bounds for
   rich-neighbor edge-colorings", arXiv:2610.21036, https://arxiv.org/abs/2610.21036. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21036.Defs

import PaperLib.Combinatorics.EdgeColoring.Factorization
import PaperLib.Combinatorics.EdgeColoring.Vizing
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Card

/-!
# Complete Graph Bounds, Optimal Structure, and Constructions for `arXiv:2610.21036`

Formalization of Section 3.2 of Jiangxu Kong, "Linear bounds for rich-neighbor edge-colorings"
(`arXiv:2610.21036`), under standard Lean axioms:

1. **Lower bound and one-star construction (`\label{c-one-star}`)**:
   `two_mul_sub_three_le_richNeighborChromaticIndex_completeGraph`,
   `exists_richNeighbor_oneStar_of_odd`, `richNeighborChromaticIndex_completeGraph_le_of_odd`,
   `richNeighborChromaticIndex_completeGraph_of_odd`,
   `richNeighborChromaticIndex_completeGraph_le_of_even`.
2. **Star-forest structure (`\label{c-structure}`)**: `richEdgeSubgraph_completeGraph_*`
   (`triangle_free`, `p4_free`, `isAcyclic`, `component_isStar`, `three_le_ncard_supp_*`,
   `three_le_encard_supp_*`, `not_adj_*_unique`, `eq_of_degree_zero_*`, and `_of_card` forms).
3. **Component lower bounds (`\label{c-component-lower}`)**:
   `two_le_nontrivialComponentCount_richEdgeSubgraph` and
   `three_le_nontrivialComponentCount_richEdgeSubgraph_of_mod_four_eq_two`.
4. **Small cases (`\label{c-small}`)**: `richNeighborChromaticIndex_completeGraph_four` (`6`) and
   `richNeighborChromaticIndex_completeGraph_six` (`10`).
-/

public section

namespace Papers.arxiv_2610_21036

open Set
open SimpleGraph (completeGraph)

/-! ### 1. Basic Palette, Rich-Edge, and Matching Helpers -/

section Helpers

private lemma ncard_incidentColorSet_eq_degree {V C : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling C} (hφ : G.IsProperEdgeColoring φ) (v : V)
    [Fintype (G.neighborSet v)] :
    (φ.incidentColorSet v).Finite ∧ (φ.incidentColorSet v).ncard = G.degree v := by
  have hbij : φ.incidentColorSet v = (fun w : G.neighborSet v ↦ φ.get v w.1 w.2) '' univ := by
    ext k; simp only [SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff, mem_image, mem_univ,
      true_and, Subtype.exists]; rfl
  have hinj : Function.Injective (fun w : G.neighborSet v ↦ φ.get v w.1 w.2) := fun w₁ w₂ h ↦
    Subtype.ext ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ)
      v w₁.1 w₂.1 w₁.2 w₂.2 h)
  refine ⟨hbij ▸ (Set.toFinite _).image _, ?_⟩
  rw [hbij, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_eq_fintype_card,
    SimpleGraph.card_neighborSet_eq_degree]

private lemma ncard_incidentColorSet_completeGraph {V C : Type*} [Fintype V]
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    (v : V) :
    (φ.incidentColorSet v).Finite ∧ (φ.incidentColorSet v).ncard = Fintype.card V - 1 := by
  classical
  obtain ⟨hfin, hdeg⟩ := ncard_incidentColorSet_eq_degree hφ v
  rw [SimpleGraph.complete_graph_degree] at hdeg
  exact ⟨hfin, hdeg⟩

private lemma exists_properEdgeColoring_completeGraph_of_even_card {V : Type*} [Fintype V]
    (heven : Even (Fintype.card V)) :
    ∃ ψ : (completeGraph V).EdgeLabeling (Fin (Fintype.card V - 1)),
      (completeGraph V).IsProperEdgeColoring ψ := by
  obtain ⟨H, hH⟩ := SimpleGraph.exists_isKFactorization_top_of_even_card heven
  let ψ := ((⊤ : SimpleGraph V).equivLineGraphColoring (Fin (Fintype.card V - 1))).symm
    hH.lineGraphColoring
  exact ⟨ψ.1, ψ.2⟩

private lemma two_mul_card_colorClass_le {W K : Type*} [Fintype W] {G : SimpleGraph W}
    {ψ : G.EdgeLabeling K} (hψ : G.IsProperEdgeColoring ψ) {Ec : Finset G.edgeSet} {c : K}
    (hEc : ∀ e ∈ Ec, ψ e = c) : 2 * Ec.card ≤ Fintype.card W := by
  classical
  let Vset : G.edgeSet → Finset W := fun e ↦ Finset.univ.filter fun w : W ↦ w ∈ (e : Sym2 W)
  have hdisj : (Ec : Set G.edgeSet).PairwiseDisjoint Vset := fun e₁ he₁ e₂ he₂ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
    exact hψ (SimpleGraph.lineGraph_adj_iff_exists.mpr
      ⟨hne, w, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2⟩)
      ((hEc e₁ he₁).trans (hEc e₂ he₂).symm)
  have hcard2 : ∀ e ∈ Ec, (Vset e).card = 2 := by
    intro ⟨s, hs⟩ _; induction s using Sym2.inductionOn with
    | hf u v =>
      have heq : Vset ⟨s(u, v), hs⟩ = {u, v} := by ext w; simp [Vset, Sym2.mem_iff]
      rw [heq, Finset.card_pair (G.ne_of_adj ((G.mem_edgeSet).mp hs))]
  calc 2 * Ec.card = ∑ e ∈ Ec, (Vset e).card := by
        rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = (Ec.biUnion Vset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ Fintype.card W := (Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ

private lemma card_edgeSubset_le_of_color_subset {W K : Type*} [Fintype W] {G : SimpleGraph W}
    {ψ : G.EdgeLabeling K} (hψ : G.IsProperEdgeColoring ψ) {Esub : Finset G.edgeSet}
    {S : Finset K} (hS : ∀ e ∈ Esub, ψ e ∈ S) :
    Esub.card ≤ S.card * (Fintype.card W / 2) := by
  classical
  let fib : K → Finset G.edgeSet := fun c ↦ Esub.filter fun e ↦ ψ e = c
  have hfib : Esub = S.biUnion fib := by
    ext e; simp only [Finset.mem_biUnion, Finset.mem_filter, fib]
    exact ⟨fun he ↦ ⟨ψ e, hS e he, he, rfl⟩, fun ⟨_, _, he, _⟩ ↦ he⟩
  have hdisj : (S : Set K).PairwiseDisjoint fib := fun c₁ _ c₂ _ hne ↦ by
    rw [Function.onFun, Finset.disjoint_left]; intro e he₁ he₂
    exact hne ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
  rw [hfib, Finset.card_biUnion hdisj]
  have hle : ∑ c ∈ S, (fib c).card ≤ ∑ _ ∈ S, (Fintype.card W / 2) := by
    refine Finset.sum_le_sum fun c _ ↦ (Nat.le_div_iff_mul_le (by decide)).mpr ?_
    simpa [mul_comm] using
      two_mul_card_colorClass_le hψ (fun e he ↦ (Finset.mem_filter.mp he).2)
  exact hle.trans_eq (by rw [Finset.sum_const, smul_eq_mul])

private lemma card_univ_edgeSet_completeGraph {W : Type*} [Fintype W] [DecidableEq W] :
    (Finset.univ : Finset (completeGraph W).edgeSet).card =
      Fintype.card W * (Fintype.card W - 1) / 2 := by
  have hsum := (completeGraph W).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : W, (completeGraph W).degree v = Fintype.card W * (Fintype.card W - 1) := by
    simp
  have hbij : (Finset.univ : Finset (completeGraph W).edgeSet).card =
      (completeGraph W).edgeFinset.card :=
    Finset.card_bij (fun e _ ↦ e.1) (fun e _ ↦ SimpleGraph.mem_edgeFinset.mpr e.2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun s hs ↦ ⟨⟨s, SimpleGraph.mem_edgeFinset.mp hs⟩, Finset.mem_univ _, rfl⟩)
  rw [hdeg, ← hbij] at hsum; omega

private lemma isRichEdge_of_disjoint_colors {V C : Type*} {G : SimpleGraph V}
    {φ : G.EdgeLabeling C} (hφ : G.IsProperEdgeColoring φ) {u v : V} (huv : G.Adj u v)
    (hdisj : ∀ (x y : V) (hux : G.Adj u x) (hvy : G.Adj v y),
      x ≠ v → y ≠ u → φ.get u x hux ≠ φ.get v y hvy) :
    G.IsRichEdge φ ⟨s(u, v), huv⟩ := by
  rw [SimpleGraph.isRichEdge_iff_incidentColorSet_inter hφ
    (rfl : (⟨s(u, v), huv⟩ : G.edgeSet).1 = s(u, v))]
  ext γ
  simp only [Set.mem_inter_iff, SimpleGraph.EdgeLabeling.mem_incidentColorSet_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨x, hux, hx⟩, ⟨y, hvy, hy⟩⟩
    by_cases hxv : x = v
    · subst hxv; rw [← hx]; rfl
    · by_cases hyu : y = u
      · subst hyu; exact hy.symm.trans (congrArg φ (Subtype.ext Sym2.eq_swap))
      · exact (hdisj x y hux hvy hxv hyu (hx.trans hy.symm)).elim
  · rintro rfl
    exact ⟨⟨v, huv, rfl⟩, ⟨u, huv.symm, φ.get_comm _ _ huv.symm⟩⟩

end Helpers

/-! ### 2. Lower Bound and One-Star Construction (Lemma `c-one-star`) -/

section OneStar

/-- Lower bound `2 * n - 3 ≤ rn(K_n)` for `n ≥ 3`. -/
theorem two_mul_sub_three_le_richNeighborChromaticIndex_completeGraph {n : ℕ} (hn : 3 ≤ n) :
    ((2 * n - 3 : ℕ) : ℕ∞) ≤ (completeGraph (Fin n)).richNeighborChromaticIndex := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hdeg : (completeGraph (Fin n)).minDegree = n - 1 := by
    simp only [SimpleGraph.minDegree_top, Fintype.card_fin]
  have hbound := two_mul_minDegree_sub_one_le_richNeighborChromaticIndex
    (completeGraph (Fin n)) (by rw [hdeg]; omega)
  rw [hdeg] at hbound; rwa [show 2 * (n - 1) - 1 = 2 * n - 3 by omega] at hbound

private lemma exists_richNeighbor_star_extension_option {m k : ℕ} (hm : 2 ≤ m)
    (ψ : (completeGraph (Fin m)).EdgeLabeling (Fin k))
    (hψ : (completeGraph (Fin m)).IsProperEdgeColoring ψ) :
    ∃ φ : (completeGraph (Option (Fin m))).EdgeLabeling (Fin (m + k)),
      (completeGraph (Option (Fin m))).IsRichNeighborEdgeColoring φ ∧
        ∀ i : Fin m, ((completeGraph (Option (Fin m))).richEdgeSubgraph φ).Adj none (some i) := by
  let raw : ∀ u v : Option (Fin m), (completeGraph (Option (Fin m))).Adj u v → Fin m ⊕ Fin k :=
    fun u v huv ↦ match u, v with
      | none, none => (huv rfl).elim
      | none, some i | some i, none => Sum.inl i
      | some i, some j => Sum.inr (ψ.get i j fun h ↦ huv (by cases h; rfl))
  have hsymm : ∀ u v (huv : (completeGraph (Option (Fin m))).Adj u v),
      raw v u huv.symm = raw u v huv := fun u v huv ↦ by
    rcases u with _ | i <;> rcases v with _ | j
    · exact (huv rfl).elim
    · rfl
    · rfl
    · exact congrArg Sum.inr (ψ.get_comm _ _ _)
  let φ₀ := SimpleGraph.EdgeLabeling.mk raw hsymm
  have hψ_inj := SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hψ
  have hprop₀ : (completeGraph (Option (Fin m))).IsProperEdgeColoring φ₀ := by
    rw [SimpleGraph.isProperEdgeColoring_iff_forall_adj]
    intro x w₁ w₂ h₁ h₂ hcol
    change raw x w₁ h₁ = raw x w₂ h₂ at hcol
    rcases x with _ | i <;> rcases w₁ with _ | i₁ <;> rcases w₂ with _ | i₂ <;>
      dsimp [raw] at hcol
    all_goals first
      | rfl | exact (h₁ rfl).elim | exact (h₂ rfl).elim
      | exact congrArg some (Sum.inl.inj hcol)
      | exact congrArg some (hψ_inj i i₁ i₂ _ _ (Sum.inr.inj hcol))
      | (cases hcol)
  have hrich₀ : ∀ i : Fin m,
      (completeGraph (Option (Fin m))).IsRichEdge φ₀ ⟨s(none, some i), by simp⟩ := fun i ↦
    isRichEdge_of_disjoint_colors hprop₀ (by simp) fun x y h₁ h₂ _ hy heq ↦ by
      rcases x with _ | j; · exact (h₁ rfl).elim
      rcases y with _ | k; · exact (hy rfl).elim
      change raw none (some j) h₁ = raw (some i) (some k) h₂ at heq; cases heq
  have hrn₀ : (completeGraph (Option (Fin m))).IsRichNeighborEdgeColoring φ₀ := by
    rw [SimpleGraph.isRichNeighborEdgeColoring_iff]
    refine ⟨hprop₀, fun ⟨s, hs⟩ _ ↦ ?_⟩
    have lg_of : ∀ {a b c d : Option (Fin m)} (hab : a ≠ b) (hcd : c ≠ d) (z : Option (Fin m)),
        z ∈ s(a, b) → z ∈ s(c, d) → s(a, b) ≠ s(c, d) →
        (completeGraph (Option (Fin m))).lineGraph.Adj ⟨s(a, b), hab⟩ ⟨s(c, d), hcd⟩ :=
      fun _ _ z h1 h2 hne ↦ SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨fun h ↦ hne (congrArg Subtype.val h), z, h1, h2⟩
    have step : ∀ (i : Fin m) (b : Option (Fin m)) (hab : some i ≠ b),
        ∃ f, (completeGraph (Option (Fin m))).lineGraph.Adj ⟨s(some i, b), hab⟩ f ∧
          (completeGraph (Option (Fin m))).IsRichEdge φ₀ f := fun i b hab ↦ by
      rcases b with _ | j
      · let i' : Fin m := if i = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        have hi' : i' ≠ i := by
          dsimp [i']; split_ifs with h
          · rw [h]; intro heq; cases congrArg Fin.val heq
          · exact Ne.symm h
        refine ⟨_, lg_of hab (by simp) none (by simp) (by simp) ?_, hrich₀ i'⟩
        intro h; rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · cases h1
        · exact hi' (Option.some.inj h1).symm
      · exact ⟨_, lg_of hab (by simp) (some i) (by simp) (by simp) (by simp), hrich₀ i⟩
    induction s using Sym2.inductionOn with
    | hf u v =>
      have huv : u ≠ v := (completeGraph (Option (Fin m))).mem_edgeSet.mp hs
      rcases u with _ | i
      · rcases v with _ | j
        · exact (huv rfl).elim
        · obtain ⟨f, hf1, hf2⟩ := step j none huv.symm
          exact ⟨f, by simpa [Sym2.eq_swap] using hf1, hf2⟩
      · exact step i v huv
  let eC : Fin m ⊕ Fin k ≃ Fin (m + k) := finSumFinEquiv
  exact ⟨φ₀.compRight eC, hrn₀.comp_of_injective eC.injective, fun i ↦
    SimpleGraph.richEdgeSubgraph_adj.mpr ⟨by simp, (hrich₀ i).comp_of_injective eC.injective⟩⟩

private def finEquivOptionPred (n : ℕ) (hn : 1 ≤ n) : Fin n ≃ Option (Fin (n - 1)) where
  toFun u := if h : u.val = 0 then none else some ⟨u.val - 1, by omega⟩
  invFun := fun | none => ⟨0, by omega⟩ | some j => ⟨j.val + 1, by omega⟩
  left_inv u := by
    by_cases h : u.val = 0
    · simp [h, Fin.ext_iff]
    · simp [h, Fin.ext_iff]; omega
  right_inv x := by rcases x with _ | j <;> simp

private lemma exists_richNeighbor_oneStar_from_coloring {n k : ℕ} (hn : 3 ≤ n)
    (ψ : (completeGraph (Fin (n - 1))).EdgeLabeling (Fin k))
    (hψ : (completeGraph (Fin (n - 1))).IsProperEdgeColoring ψ) :
    ∃ φ : (completeGraph (Fin n)).EdgeLabeling (Fin (n - 1 + k)),
      (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
        (∀ v : Fin n, v ≠ ⟨0, by omega⟩ →
          ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj ⟨0, by omega⟩ v) := by
  obtain ⟨φ₀, hφ₀, hstar₀⟩ := exists_richNeighbor_star_extension_option (by omega : 2 ≤ n - 1) ψ hψ
  let fV := finEquivOptionPred n (by omega)
  let eV : completeGraph (Fin n) ≃g completeGraph (Option (Fin (n - 1))) :=
    SimpleGraph.Iso.completeGraph fV
  have h0 : eV ⟨0, by omega⟩ = none := by
    change fV ⟨0, by omega⟩ = none; simp [fV, finEquivOptionPred]
  refine ⟨φ₀.pullback eV.toHom, (SimpleGraph.Iso.isRichNeighborEdgeColoring_iff eV φ₀).mpr hφ₀,
    fun v hv ↦ ?_⟩
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.mp (fun h ↦ hv (eV.injective (h.trans h0.symm)))
  rw [SimpleGraph.richEdgeSubgraph_adj]
  refine ⟨fun h ↦ hv h.symm, (SimpleGraph.Iso.isRichEdge_iff eV φ₀ _).mpr ?_⟩
  have he_eq : eV.lineGraph ⟨s(⟨0, by omega⟩, v), fun h ↦ hv h.symm⟩ =
      ⟨s(none, some i), by simp⟩ :=
    Subtype.ext (by change Sym2.map eV s(⟨0, by omega⟩, v) = s(none, some i); simp [h0, hi])
  rw [he_eq]; exact (SimpleGraph.richEdgeSubgraph_adj.mp (hstar₀ i)).2

/-- For odd `n ≥ 3`, `K_n` admits a rich-neighbor `(2 * n - 3)`-edge-coloring whose rich edges
include a spanning star centered at `0` (hence at most one nontrivial rich component). -/
theorem exists_richNeighbor_oneStar_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ∃ φ : (completeGraph (Fin n)).EdgeLabeling (Fin (2 * n - 3)),
      (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ ∧
        (∀ v : Fin n, v ≠ ⟨0, by omega⟩ →
          ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj ⟨0, by omega⟩ v) ∧
        nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) ≤ 1 := by
  have heven : Even (Fintype.card (Fin (n - 1))) := by
    rw [Fintype.card_fin]; obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by omega⟩
  obtain ⟨ψ, hψ⟩ := exists_properEdgeColoring_completeGraph_of_even_card heven
  obtain ⟨φ₀, hφ₀, hstar₀⟩ := exists_richNeighbor_oneStar_from_coloring hn ψ hψ
  have hdim : n - 1 + (Fintype.card (Fin (n - 1)) - 1) = 2 * n - 3 := by
    rw [Fintype.card_fin]; omega
  let eC := (Fin.castOrderIso hdim).toEquiv
  let φ := φ₀.compRight eC
  have hstar : ∀ v : Fin n, v ≠ ⟨0, by omega⟩ →
      ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj ⟨0, by omega⟩ v := fun v hv ↦ by
    have hmem := hstar₀ v hv; rw [SimpleGraph.richEdgeSubgraph_adj] at hmem ⊢
    exact ⟨hmem.1, hmem.2.comp_of_injective eC.injective⟩
  refine ⟨φ, hφ₀.comp_of_injective eC.injective, hstar, ?_⟩
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  have hreach : ∀ v : Fin n, R.Reachable ⟨0, by omega⟩ v := fun v ↦
    if hv : v = ⟨0, by omega⟩ then hv ▸ SimpleGraph.Reachable.refl _
    else (hstar v hv).reachable
  have hsub : Subsingleton R.ConnectedComponent := ⟨fun C₁ C₂ ↦ by
    induction C₁ using SimpleGraph.ConnectedComponent.ind with | _ u =>
    induction C₂ using SimpleGraph.ConnectedComponent.ind with | _ v =>
    exact (SimpleGraph.ConnectedComponent.sound (hreach u).symm).trans
      (SimpleGraph.ConnectedComponent.sound (hreach v))⟩
  refine (nontrivialComponentCount_le_card R).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]; exact hsub

/-- Upper bound `rn(K_n) ≤ 2 * n - 3` for odd `n ≥ 3`. -/
theorem richNeighborChromaticIndex_completeGraph_le_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (completeGraph (Fin n)).richNeighborChromaticIndex ≤ ((2 * n - 3 : ℕ) : ℕ∞) := by
  obtain ⟨φ, hφ, _, _⟩ := exists_richNeighbor_oneStar_of_odd hn hodd
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists ⟨φ, hφ⟩

/-- Exact rich-neighbor chromatic index `rn(K_n) = 2 * n - 3` for odd `n ≥ 3`. -/
theorem richNeighborChromaticIndex_completeGraph_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 3 : ℕ) : ℕ∞) :=
  le_antisymm (richNeighborChromaticIndex_completeGraph_le_of_odd hn hodd)
    (two_mul_sub_three_le_richNeighborChromaticIndex_completeGraph hn)

/-- Upper bound `rn(K_n) ≤ 2 * n - 2` for even `n ≥ 3`. -/
theorem richNeighborChromaticIndex_completeGraph_le_of_even {n : ℕ} (hn : 3 ≤ n)
    (heven : Even n) :
    (completeGraph (Fin n)).richNeighborChromaticIndex ≤ ((2 * n - 2 : ℕ) : ℕ∞) := by
  obtain ⟨ψ_top, hψ_top⟩ := exists_properEdgeColoring_completeGraph_of_even_card
    (V := Fin n) (by simpa using heven)
  let hemb : completeGraph (Fin (n - 1)) →g completeGraph (Fin n) :=
    ⟨Fin.castLE (by omega), fun {_ _} h heq ↦ h (Fin.ext (by simpa using congrArg Fin.val heq))⟩
  have hψ : (completeGraph (Fin (n - 1))).IsProperEdgeColoring (ψ_top.pullback hemb) :=
    hψ_top.pullback_of_injective hemb fun _ _ h ↦ Fin.ext (by simpa [hemb] using congrArg Fin.val h)
  obtain ⟨φ₀, hφ₀, _⟩ := exists_richNeighbor_oneStar_from_coloring hn _ hψ
  have hdim : n - 1 + (Fintype.card (Fin n) - 1) = 2 * n - 2 := by rw [Fintype.card_fin]; omega
  let eC := (Fin.castOrderIso hdim).toEquiv
  exact SimpleGraph.richNeighborChromaticIndex_le_of_exists
    ⟨φ₀.compRight eC, hφ₀.comp_of_injective eC.injective⟩

end OneStar

/-! ### 3. Structure of Optimal Rich-Edge Subgraphs (Lemma `c-structure`) -/

section Structure

private lemma richEdgeSubgraph_palette_iff {V C : Type*} [Fintype V] [Finite C]
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    (hcard : Nat.card C = 2 * Fintype.card V - 3)
    {u v : V} (huv : ((completeGraph V).richEdgeSubgraph φ).Adj u v) (c : C) :
    c ∈ φ.incidentColorSet u ↔
      c ∉ φ.incidentColorSet v ∨ c = φ.get u v (SimpleGraph.richEdgeSubgraph_le _ _ huv) := by
  obtain ⟨hadj, hrich⟩ := SimpleGraph.richEdgeSubgraph_adj.mp huv
  obtain ⟨hfin_u, hcard_u⟩ := ncard_incidentColorSet_completeGraph hφ u
  obtain ⟨hfin_v, hcard_v⟩ := ncard_incidentColorSet_completeGraph hφ v
  have hinter : φ.incidentColorSet u ∩ φ.incidentColorSet v = {φ ⟨s(u, v), hadj⟩} :=
    (SimpleGraph.isRichEdge_iff_incidentColorSet_inter hφ rfl).mp hrich
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hunion : φ.incidentColorSet u ∪ φ.incidentColorSet v = Set.univ := by
    have hsum := Set.ncard_union_add_ncard_inter (φ.incidentColorSet u) (φ.incidentColorSet v)
      hfin_u hfin_v
    rw [hcard_u, hcard_v, hinter, Set.ncard_singleton] at hsum
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ Set.finite_univ
    rw [Set.ncard_univ]; omega
  refine ⟨fun hcu ↦ ?_, ?_⟩
  · by_cases hcv : c ∈ φ.incidentColorSet v
    · right; have hmem : c ∈ φ.incidentColorSet u ∩ φ.incidentColorSet v := ⟨hcu, hcv⟩
      rwa [hinter, Set.mem_singleton_iff] at hmem
    · exact Or.inl hcv
  · rintro (hncv | rfl)
    · have hmem : c ∈ φ.incidentColorSet u ∪ φ.incidentColorSet v := by rw [hunion]; trivial
      exact hmem.resolve_right hncv
    · exact (hinter.symm.subset (Set.mem_singleton _)).1

private lemma color_notMem_incidentColorSet_of_richAdj {V C : Type*} [Fintype V] [Finite C]
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    (hcard : Nat.card C = 2 * Fintype.card V - 3)
    {c x y : V} (hcx : ((completeGraph V).richEdgeSubgraph φ).Adj c x)
    (hxy : x ≠ y) (hyc : y ≠ c) : φ.get x y hxy ∉ φ.incidentColorSet c := by
  intro hmem
  have hcx_ne : c ≠ x := SimpleGraph.richEdgeSubgraph_le _ _ hcx
  rcases (richEdgeSubgraph_palette_iff hφ hcard hcx _).mp hmem with hnx | heq
  · exact hnx (SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hxy)
  · exact hyc ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ)
      x y c hxy hcx_ne.symm (heq.trans (φ.get_comm _ _ _)))

/-- For `[Fintype V]` with `4 ≤ Fintype.card V` and a proper `(2 * |V| - 3)`-edge-coloring of
`K_V`, the rich-edge subgraph is triangle-free. -/
theorem richEdgeSubgraph_completeGraph_triangle_free_of_card {V C : Type*} [Fintype V] [Finite C]
    (hn : 4 ≤ Fintype.card V) (hcard : Nat.card C = 2 * Fintype.card V - 3)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ) :
    ∀ u v w : V,
      ¬ (((completeGraph V).richEdgeSubgraph φ).Adj u v ∧
        ((completeGraph V).richEdgeSubgraph φ).Adj v w ∧
        ((completeGraph V).richEdgeSubgraph φ).Adj u w) := by
  intro u v w ⟨huv, hvw, huw⟩
  have huv_ne : u ≠ v := SimpleGraph.richEdgeSubgraph_le _ _ huv
  have hvw_ne : v ≠ w := SimpleGraph.richEdgeSubgraph_le _ _ hvw
  have huw_ne : u ≠ w := SimpleGraph.richEdgeSubgraph_le _ _ huw
  have hαβ : φ.get u v huv_ne ≠ φ.get w v hvw_ne.symm := fun heq ↦
    huw_ne ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ)
      v u w huv_ne.symm hvw_ne ((φ.get_comm _ _ _).trans (heq.trans (φ.get_comm _ _ _))))
  have hPu := richEdgeSubgraph_palette_iff hφ hcard huv
  have hPw := richEdgeSubgraph_palette_iff hφ hcard hvw.symm
  have hinter : φ.incidentColorSet u ∩ φ.incidentColorSet w = (φ.incidentColorSet v)ᶜ := by
    ext c; simp only [Set.mem_inter_iff, Set.mem_compl_iff, hPu c, hPw c]
    exact ⟨by rintro ⟨h1 | rfl, h2 | h2'⟩; exacts [h1, h1, h2, (hαβ h2').elim],
      fun hnc ↦ ⟨Or.inl hnc, Or.inl hnc⟩⟩
  obtain ⟨_, hrich_uw⟩ := SimpleGraph.richEdgeSubgraph_adj.mp huw
  have hcard_uw : (φ.incidentColorSet u ∩ φ.incidentColorSet w).ncard = 1 := by
    rw [(SimpleGraph.isRichEdge_iff_incidentColorSet_inter hφ rfl).mp hrich_uw, Set.ncard_singleton]
  have hcompl_card : (φ.incidentColorSet v)ᶜ.ncard = Fintype.card V - 2 := by
    obtain ⟨_, hcard_v⟩ := ncard_incidentColorSet_completeGraph hφ v
    have := Fintype.ofFinite C
    have hs := Set.ncard_add_ncard_compl (φ.incidentColorSet v)
    rw [hcard_v, Nat.card_eq_fintype_card] at hs
    have hC : Nat.card C = Fintype.card C := Nat.card_eq_fintype_card
    omega
  rw [hinter, hcompl_card] at hcard_uw; omega

/-- For `[Fintype V]` with `4 ≤ Fintype.card V` and a proper `(2 * |V| - 3)`-edge-coloring of
`K_V`, the rich-edge subgraph contains no `P_4`. -/
theorem richEdgeSubgraph_completeGraph_p4_free_of_card {V C : Type*} [Fintype V] [Finite C]
    (hcard : Nat.card C = 2 * Fintype.card V - 3)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ) :
    ∀ u v w z : V,
      ¬ (((completeGraph V).richEdgeSubgraph φ).Adj u v ∧
        ((completeGraph V).richEdgeSubgraph φ).Adj v w ∧
        ((completeGraph V).richEdgeSubgraph φ).Adj w z ∧
        u ≠ w ∧ u ≠ z ∧ v ≠ z) := by
  intro u v w z ⟨huv, hvw, hwz, huw, huz, hvz⟩
  have huv_ne : u ≠ v := SimpleGraph.richEdgeSubgraph_le _ _ huv
  have hwz_ne : w ≠ z := SimpleGraph.richEdgeSubgraph_le _ _ hwz
  let δ := φ.get u z huz
  have hδu : δ ∈ φ.incidentColorSet u := SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj huz
  have hδz : δ ∈ φ.incidentColorSet z := by
    change φ.get u z huz ∈ φ.incidentColorSet z
    rw [φ.get_comm z u huz]; exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj huz.symm
  rcases (richEdgeSubgraph_palette_iff hφ hcard huv δ).mp hδu with hnv | hδα
  · have hδw : δ ∈ φ.incidentColorSet w :=
      (richEdgeSubgraph_palette_iff hφ hcard hvw.symm δ).mpr (Or.inl hnv)
    rcases (richEdgeSubgraph_palette_iff hφ hcard hwz.symm δ).mp hδz with hnw | hδγ
    · exact hnw hδw
    · exact huw ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ)
        z u w huz.symm hwz_ne.symm ((φ.get_comm _ _ _).trans hδγ))
  · exact hvz.symm ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hφ)
      u z v huz huv_ne hδα)

private lemma isAcyclic_of_triangle_free_of_p4_free {V : Type*} {R : SimpleGraph V}
    (htri : ∀ u v w : V, ¬ (R.Adj u v ∧ R.Adj v w ∧ R.Adj u w))
    (hp4 : ∀ u v w z : V, ¬ (R.Adj u v ∧ R.Adj v w ∧ R.Adj w z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ z)) :
    R.IsAcyclic := by
  intro v p hp
  have hlen := hp.three_le_length
  cases p with
  | nil => simp at hlen
  | @cons _ v₁ _ h₁ q =>
    cases q with
    | nil => simp at hlen
    | @cons _ v₂ _ h₂ r =>
      cases r with
      | nil => simp at hlen
      | @cons _ v₃ _ h₃ s =>
        cases s with
        | nil => exact htri v v₁ v₂ ⟨h₁, h₂, h₃.symm⟩
        | @cons _ v₄ _ h₄ t =>
          have hnd := ((SimpleGraph.Walk.cons_isCycle_iff _ _).mp hp).1.support_nodup
          have hv_mem := t.end_mem_support
          simp only [SimpleGraph.Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd
          refine hp4 v v₁ v₂ v₃ ⟨h₁, h₂, h₃, ?_, ?_, ?_⟩ <;> intro h <;> subst h <;> tauto

/-- For `[Fintype V]` with `4 ≤ Fintype.card V` and a proper `(2 * |V| - 3)`-edge-coloring of
`K_V`, the rich-edge subgraph is acyclic. -/
theorem richEdgeSubgraph_completeGraph_isAcyclic_of_card {V C : Type*} [Fintype V] [Finite C]
    (hn : 4 ≤ Fintype.card V) (hcard : Nat.card C = 2 * Fintype.card V - 3)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ) :
    ((completeGraph V).richEdgeSubgraph φ).IsAcyclic :=
  isAcyclic_of_triangle_free_of_p4_free
    (richEdgeSubgraph_completeGraph_triangle_free_of_card hn hcard hφ)
    (richEdgeSubgraph_completeGraph_p4_free_of_card hcard hφ)

private lemma reachable_eq_or_adj_of_two_neighbors {V : Type*} {R : SimpleGraph V}
    (htri : ∀ u v w : V, ¬ (R.Adj u v ∧ R.Adj v w ∧ R.Adj u w))
    (hp4 : ∀ u v w z : V, ¬ (R.Adj u v ∧ R.Adj v w ∧ R.Adj w z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ z))
    {v u w : V} (hvu : R.Adj v u) (hvw : R.Adj v w) (huw : u ≠ w) {z : V}
    (hreach : R.Reachable v z) : z = v ∨ R.Adj v z := by
  classical
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  cases p with
  | nil => exact Or.inl rfl
  | @cons _ a _ hva q =>
    cases q with
    | nil => exact Or.inr hva
    | @cons _ b _ hab r =>
      exfalso
      have hnd := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
      have hvb : v ≠ b := fun h ↦
        (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem a (h ▸ r.start_mem_support))
      let x : V := if a = u then w else u
      have hx : R.Adj x v := by dsimp [x]; split_ifs; exacts [hvw.symm, hvu.symm]
      have hxa : x ≠ a := by
        dsimp [x]; split_ifs with hau
        · exact fun h ↦ huw (hau ▸ h).symm
        · exact hau ∘ Eq.symm
      have hxb : x ≠ b := fun h ↦ by subst h; exact htri x v a ⟨hx, hva, hab.symm⟩
      exact hp4 x v a b ⟨hx, hva, hab, hxa, hxb, hvb⟩

private lemma component_isStar_of_triangle_free_of_p4_free {V : Type*} {R : SimpleGraph V}
    (htri : ∀ u v w : V, ¬ (R.Adj u v ∧ R.Adj v w ∧ R.Adj u w))
    (hp4 : ∀ u v w z : V, ¬ (R.Adj u v ∧ R.Adj v w ∧ R.Adj w z ∧ u ≠ w ∧ u ≠ z ∧ v ≠ z))
    (K : R.ConnectedComponent) (hK : K.IsNontrivial) :
    ∃ c ∈ K.supp, ∀ x ∈ K.supp, ∀ y ∈ K.supp, R.Adj x y → x = c ∨ y = c := by
  obtain ⟨u, v, huK, hvK, huv⟩ :=
    (SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj K).mp hK
  have star_of_center : ∀ c ∈ K.supp, (∀ z ∈ K.supp, z ≠ c → R.Adj c z) →
      ∃ c ∈ K.supp, ∀ x ∈ K.supp, ∀ y ∈ K.supp, R.Adj x y → x = c ∨ y = c := by
    intro c hcK hcadj; refine ⟨c, hcK, fun x hxK y hyK hxy ↦ ?_⟩
    by_contra hnone; push Not at hnone
    exact htri c x y ⟨hcadj x hxK hnone.1, hxy, hcadj y hyK hnone.2⟩
  by_cases hv2 : ∃ w : V, R.Adj v w ∧ w ≠ u
  · obtain ⟨w, hvw, hwu⟩ := hv2
    refine star_of_center v hvK fun z hzK hzv ↦ ?_
    rcases reachable_eq_or_adj_of_two_neighbors htri hp4 huv.symm hvw hwu.symm
      (SimpleGraph.ConnectedComponent.exact (hvK.trans hzK.symm)) with rfl | hvz
    · exact (hzv rfl).elim
    · exact hvz
  · push Not at hv2
    by_cases hu2 : ∃ w : V, R.Adj u w ∧ w ≠ v
    · obtain ⟨w, huw, hwv⟩ := hu2
      refine star_of_center u huK fun z hzK hzu ↦ ?_
      rcases reachable_eq_or_adj_of_two_neighbors htri hp4 huv huw hwv.symm
        (SimpleGraph.ConnectedComponent.exact (huK.trans hzK.symm)) with rfl | huz
      · exact (hzu rfl).elim
      · exact huz
    · push Not at hu2
      refine star_of_center u huK fun z hzK hzu ↦ ?_
      obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact (huK.trans hzK.symm)).exists_isPath
      cases p with
      | nil => exact (hzu rfl).elim
      | @cons _ w _ huw q =>
        have hwv : w = v := hu2 w huw; subst hwv
        cases q with
        | nil => exact huv
        | @cons _ y _ hwy r =>
          exfalso
          have hnd := hp.support_nodup
          rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons] at hnd
          exact (List.nodup_cons.mp hnd).1
            (List.mem_cons_of_mem w ((hv2 y hwy) ▸ r.start_mem_support))

/-- For `[Fintype V]` with `4 ≤ Fintype.card V` and a proper `(2 * |V| - 3)`-edge-coloring of
`K_V`, every nontrivial component of the rich-edge subgraph is a star. -/
theorem richEdgeSubgraph_completeGraph_component_isStar_of_card {V C : Type*} [Fintype V]
    [Finite C] (hn : 4 ≤ Fintype.card V) (hcard : Nat.card C = 2 * Fintype.card V - 3)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    (K : ((completeGraph V).richEdgeSubgraph φ).ConnectedComponent) (hK : K.IsNontrivial) :
    ∃ c ∈ K.supp, ∀ x ∈ K.supp, ∀ y ∈ K.supp,
      ((completeGraph V).richEdgeSubgraph φ).Adj x y → x = c ∨ y = c :=
  component_isStar_of_triangle_free_of_p4_free
    (richEdgeSubgraph_completeGraph_triangle_free_of_card hn hcard hφ)
    (richEdgeSubgraph_completeGraph_p4_free_of_card hcard hφ) K hK

/-- In any star component `K`, every other vertex in `K` is adjacent to the center. -/
theorem adj_center_of_star_component {V : Type*} {R : SimpleGraph V} {K : R.ConnectedComponent}
    {c : V} (hcK : c ∈ K.supp) (hstar : ∀ x ∈ K.supp, ∀ y ∈ K.supp, R.Adj x y → x = c ∨ y = c)
    {x : V} (hxK : x ∈ K.supp) (hxc : x ≠ c) : R.Adj c x := by
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hxK.trans hcK.symm)
  cases p with
  | nil => exact (hxc rfl).elim
  | @cons _ w _ hxw q =>
    have hwK : w ∈ K.supp := (SimpleGraph.ConnectedComponent.eq.mpr hxw.symm.reachable).trans hxK
    rcases hstar x hxK w hwK hxw with rfl | rfl
    · exact (hxc rfl).elim
    · exact hxw.symm

private lemma exists_richEdge_incident_pair {V C : Type*} [Fintype V]
    (hn : 4 ≤ Fintype.card V)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsRichNeighborEdgeColoring φ)
    {u v : V} (huv : u ≠ v) :
    ∃ a z : V, (a = u ∨ a = v) ∧ ((completeGraph V).richEdgeSubgraph φ).Adj a z ∧
      z ≠ u ∧ z ≠ v := by
  classical
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, w₀ ≠ u ∧ w₀ ≠ v := by
    by_contra hnone; push Not at hnone
    have huniv : Finset.univ ⊆ ({u, v} : Finset V) := fun z _ ↦ by
      by_cases hzu : z = u
      · simp [hzu]
      · simp [hnone z hzu]
    have hle := (Finset.card_le_card huniv).trans (Finset.card_insert_le u {v})
    rw [Finset.card_univ, Finset.card_singleton] at hle; omega
  let e : (completeGraph V).edgeSet := ⟨s(u, v), huv⟩
  let e₀ : (completeGraph V).edgeSet := ⟨s(u, w₀), hw₀.1.symm⟩
  have he_ne : e ≠ e₀ := fun heq ↦ by
    rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, hvw⟩ | ⟨huw, _⟩
    exacts [hw₀.2 hvw.symm, hw₀.1 huw.symm]
  have hlg : (completeGraph V).lineGraph.Adj e e₀ :=
    SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨he_ne, u, by simp [e], by simp [e₀]⟩
  obtain ⟨⟨s, hs⟩, hfe, hfrich⟩ := (SimpleGraph.isRichNeighborEdgeColoring_iff.mp hφ).2 e ⟨e₀, hlg⟩
  obtain ⟨hfne, a, hae, haf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hfe
  induction s using Sym2.inductionOn with
  | hf x y =>
    have hxy : x ≠ y := (completeGraph V).mem_edgeSet.mp hs
    have hRadj : ((completeGraph V).richEdgeSubgraph φ).Adj x y :=
      SimpleGraph.richEdgeSubgraph_adj.mpr ⟨hxy, hfrich⟩
    have ha_uv : a = u ∨ a = v := by simpa [e] using hae
    have finish : ∀ z : V, ((completeGraph V).richEdgeSubgraph φ).Adj a z →
        s(a, z) = s(x, y) → z ≠ u ∧ z ≠ v := fun z haz heq ↦
      ⟨fun hzu ↦ by subst hzu; rcases ha_uv with rfl | rfl <;>
          [exact haz.ne rfl; exact hfne (Subtype.ext (Sym2.eq_swap.trans heq))],
       fun hzv ↦ by subst hzv; rcases ha_uv with rfl | rfl <;>
          [exact hfne (Subtype.ext heq); exact haz.ne rfl]⟩
    rcases (by simpa using haf : a = x ∨ a = y) with rfl | rfl
    · exact ⟨a, y, ha_uv, hRadj, finish y hRadj rfl⟩
    · exact ⟨a, x, ha_uv, hRadj.symm, finish x hRadj.symm Sym2.eq_swap⟩

/-- When `φ` is rich-neighbor on `K_V` with `4 ≤ |V|`, every nontrivial rich component has at
least `3` vertices (no isolated edges). -/
theorem three_le_ncard_supp_richEdgeSubgraph_of_card {V C : Type*} [Fintype V]
    (hn : 4 ≤ Fintype.card V)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsRichNeighborEdgeColoring φ)
    (K : ((completeGraph V).richEdgeSubgraph φ).ConnectedComponent) (hK : K.IsNontrivial) :
    3 ≤ Nat.card K.supp := by
  classical
  obtain ⟨u, v, huK, hvK, huv⟩ :=
    (SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj K).mp hK
  have huv_ne : u ≠ v := SimpleGraph.richEdgeSubgraph_le _ _ huv
  obtain ⟨a, z, ha_uv, haz, hzu, hzv⟩ := exists_richEdge_incident_pair hn hφ huv_ne
  have haK : a ∈ K.supp := by rcases ha_uv with rfl | rfl <;> assumption
  have hzK : z ∈ K.supp := (SimpleGraph.ConnectedComponent.eq.mpr haz.symm.reachable).trans haK
  have hsub : ({u, v, z} : Finset V) ⊆ K.supp.toFinset := by
    intro t ht; simp only [Set.mem_toFinset, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl <;> assumption
  have hcard3 : ({u, v, z} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hzv.symm]; simp [huv_ne, hzu.symm]
  have hle := Finset.card_le_card hsub
  rw [hcard3, Set.toFinset_card] at hle; rwa [Nat.card_eq_fintype_card]

/-- `encard` version of `three_le_ncard_supp_richEdgeSubgraph_of_card`. -/
theorem three_le_encard_supp_richEdgeSubgraph_of_card {V C : Type*} [Fintype V]
    (hn : 4 ≤ Fintype.card V)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsRichNeighborEdgeColoring φ)
    (K : ((completeGraph V).richEdgeSubgraph φ).ConnectedComponent) (hK : K.IsNontrivial) :
    3 ≤ K.supp.encard := by
  rw [← (Set.toFinite K.supp).cast_ncard_eq, Nat.ofNat_le_cast, ← Nat.card_coe_set_eq]
  exact three_le_ncard_supp_richEdgeSubgraph_of_card hn hφ K hK

/-- When `φ` is rich-neighbor on `K_V` with `4 ≤ |V|`, the rich-edge subgraph has at most one
isolated vertex. -/
theorem not_adj_richEdgeSubgraph_unique_of_card {V C : Type*} [Fintype V]
    (hn : 4 ≤ Fintype.card V)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsRichNeighborEdgeColoring φ) :
    ∀ u v : V,
      (∀ w : V, ¬ ((completeGraph V).richEdgeSubgraph φ).Adj u w) →
      (∀ w : V, ¬ ((completeGraph V).richEdgeSubgraph φ).Adj v w) → u = v := by
  intro u v hu hv; by_contra huv
  obtain ⟨a, z, ha_uv, haz, _, _⟩ := exists_richEdge_incident_pair hn hφ huv
  rcases ha_uv with rfl | rfl <;> [exact hu z haz; exact hv z haz]

/-- Degree formulation of `not_adj_richEdgeSubgraph_unique_of_card`. -/
theorem eq_of_degree_zero_richEdgeSubgraph_of_card {V C : Type*} [Fintype V]
    (hn : 4 ≤ Fintype.card V)
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsRichNeighborEdgeColoring φ)
    (u v : V)
    [Fintype (((completeGraph V).richEdgeSubgraph φ).neighborSet u)]
    [Fintype (((completeGraph V).richEdgeSubgraph φ).neighborSet v)]
    (hu : ((completeGraph V).richEdgeSubgraph φ).degree u = 0)
    (hv : ((completeGraph V).richEdgeSubgraph φ).degree v = 0) : u = v := by
  rw [SimpleGraph.degree_eq_zero] at hu hv
  exact not_adj_richEdgeSubgraph_unique_of_card hn hφ u v hu hv

/-- Triangle-freeness of the rich-edge subgraph of `K_n` for `n ≥ 4` and `|C| = 2 * n - 3`. -/
theorem richEdgeSubgraph_completeGraph_triangle_free {n : ℕ} {C : Type*} [Finite C]
    (hn : 4 ≤ n) (hcard : Nat.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsProperEdgeColoring φ) :
    ∀ u v w : Fin n,
      ¬ (((completeGraph (Fin n)).richEdgeSubgraph φ).Adj u v ∧
        ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj v w ∧
        ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj u w) :=
  richEdgeSubgraph_completeGraph_triangle_free_of_card (by simpa using hn) (by simpa using hcard) hφ

/-- `P_4`-freeness of the rich-edge subgraph of `K_n` for `n ≥ 4` and `|C| = 2 * n - 3`. -/
theorem richEdgeSubgraph_completeGraph_p4_free {n : ℕ} {C : Type*} [Finite C]
    (_hn : 4 ≤ n) (hcard : Nat.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsProperEdgeColoring φ) :
    ∀ u v w z : Fin n,
      ¬ (((completeGraph (Fin n)).richEdgeSubgraph φ).Adj u v ∧
        ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj v w ∧
        ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj w z ∧
        u ≠ w ∧ u ≠ z ∧ v ≠ z) :=
  richEdgeSubgraph_completeGraph_p4_free_of_card (by simpa using hcard) hφ

/-- Acyclicity of the rich-edge subgraph of `K_n` for `n ≥ 4` and `|C| = 2 * n - 3`. -/
theorem richEdgeSubgraph_completeGraph_isAcyclic {n : ℕ} {C : Type*} [Finite C]
    (hn : 4 ≤ n) (hcard : Nat.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsProperEdgeColoring φ) :
    ((completeGraph (Fin n)).richEdgeSubgraph φ).IsAcyclic :=
  richEdgeSubgraph_completeGraph_isAcyclic_of_card (by simpa using hn) (by simpa using hcard) hφ

/-- Star structure of every nontrivial component of the rich-edge subgraph of `K_n` (`n ≥ 4`,
`|C| = 2 * n - 3`). -/
theorem richEdgeSubgraph_completeGraph_component_isStar {n : ℕ} {C : Type*} [Finite C]
    (hn : 4 ≤ n) (hcard : Nat.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsProperEdgeColoring φ)
    (K : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent) (hK : K.IsNontrivial) :
    ∃ c ∈ K.supp, ∀ x ∈ K.supp, ∀ y ∈ K.supp,
      ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj x y → x = c ∨ y = c :=
  richEdgeSubgraph_completeGraph_component_isStar_of_card
    (by simpa using hn) (by simpa using hcard) hφ K hK

/-- For a rich-neighbor `(2 * n - 3)`-edge-coloring of `K_n` (`n ≥ 4`), every nontrivial
component of the rich-edge subgraph has at least `3` vertices. -/
theorem three_le_ncard_supp_richEdgeSubgraph {n : ℕ} {C : Type*}
    (hn : 4 ≤ n) {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ)
    (K : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent) (hK : K.IsNontrivial) :
    3 ≤ Nat.card K.supp :=
  three_le_ncard_supp_richEdgeSubgraph_of_card (by simpa using hn) hφ K hK

/-- `encard` version of `three_le_ncard_supp_richEdgeSubgraph`. -/
theorem three_le_encard_supp_richEdgeSubgraph {n : ℕ} {C : Type*}
    (hn : 4 ≤ n) {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ)
    (K : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent) (hK : K.IsNontrivial) :
    3 ≤ K.supp.encard :=
  three_le_encard_supp_richEdgeSubgraph_of_card (by simpa using hn) hφ K hK

/-- For a rich-neighbor edge coloring of `K_n` (`n ≥ 4`), the rich-edge subgraph has at most one
isolated vertex (adjacency form). -/
theorem not_adj_richEdgeSubgraph_unique {n : ℕ} {C : Type*}
    (hn : 4 ≤ n) {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    ∀ u v : Fin n,
      (∀ w : Fin n, ¬ ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj u w) →
      (∀ w : Fin n, ¬ ((completeGraph (Fin n)).richEdgeSubgraph φ).Adj v w) → u = v :=
  not_adj_richEdgeSubgraph_unique_of_card (by simpa using hn) hφ

/-- For a rich-neighbor edge coloring of `K_n` (`n ≥ 4`), the rich-edge subgraph has at most one
isolated vertex (degree form). -/
theorem eq_of_degree_zero_richEdgeSubgraph {n : ℕ} {C : Type*}
    (hn : 4 ≤ n) {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) (u v : Fin n)
    [Fintype (((completeGraph (Fin n)).richEdgeSubgraph φ).neighborSet u)]
    [Fintype (((completeGraph (Fin n)).richEdgeSubgraph φ).neighborSet v)]
    (hu : ((completeGraph (Fin n)).richEdgeSubgraph φ).degree u = 0)
    (hv : ((completeGraph (Fin n)).richEdgeSubgraph φ).degree v = 0) : u = v :=
  eq_of_degree_zero_richEdgeSubgraph_of_card (by simpa using hn) hφ u v hu hv

end Structure

/-! ### 4. Component Lower Bounds (Lemma `c-component-lower`) -/

section ComponentLower

private lemma card_incidentColorSet_toFinset {V C : Type*} [Fintype V]
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    (v : V) [Fintype (φ.incidentColorSet v)] :
    (φ.incidentColorSet v).toFinset.card = Fintype.card V - 1 := by
  obtain ⟨_, hc⟩ := ncard_incidentColorSet_completeGraph hφ v
  rwa [Set.toFinset_card, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

private lemma card_induced_edgeSubset_le {V C : Type*}
    {φ : (completeGraph V).EdgeLabeling C} (hφ : (completeGraph V).IsProperEdgeColoring φ)
    {W : Finset V} {Esub : Finset (completeGraph {z : V // z ∈ W}).edgeSet} {S : Finset C}
    (hS : ∀ (u v : {z : V // z ∈ W}) (huv : u ≠ v),
      ⟨s(u, v), huv⟩ ∈ Esub → φ.get u.1 v.1 (Subtype.coe_ne_coe.mpr huv) ∈ S) :
    Esub.card ≤ S.card * (W.card / 2) := by
  let hemb : completeGraph {z : V // z ∈ W} →g completeGraph V :=
    ⟨Subtype.val, fun {_ _} h ↦ Subtype.coe_ne_coe.mpr h⟩
  have hψ := hφ.pullback_of_injective hemb fun _ _ h ↦ Subtype.val_injective h
  have hle := card_edgeSubset_le_of_color_subset hψ (Esub := Esub) (S := S) fun ⟨s, hs⟩ he ↦ by
    induction s using Sym2.inductionOn with
    | hf u v => exact hS u v ((completeGraph _).mem_edgeSet.mp hs) he
  simpa [Fintype.card_coe] using hle

private lemma richEdgeSubgraph_not_isolated_outside {V C : Type*}
    {φ : (completeGraph V).EdgeLabeling C}
    (K₁ K₂ : ((completeGraph V).richEdgeSubgraph φ).ConnectedComponent)
    {z : V} (hz1 : z ∉ K₁.supp) (hz2 : z ∉ K₂.supp)
    (honly : ∀ K : ((completeGraph V).richEdgeSubgraph φ).ConnectedComponent,
      K.IsNontrivial → K = K₁ ∨ K = K₂) :
    ∀ w : V, ¬ ((completeGraph V).richEdgeSubgraph φ).Adj z w := fun w hzw ↦ by
  let Kz := ((completeGraph V).richEdgeSubgraph φ).connectedComponentMk z
  have hKz : Kz.IsNontrivial :=
    (SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj Kz).mpr
      ⟨z, w, rfl, SimpleGraph.ConnectedComponent.eq.mpr hzw.symm.reachable, hzw⟩
  rcases honly Kz hKz with h1 | h2 <;> [exact hz1 (h1 ▸ rfl); exact hz2 (h2 ▸ rfl)]

private lemma two_nontrivial_case_contradiction {n r : ℕ} {C : Type*} [Fintype C]
    (hn : n = 2 * r) (hr3 : 3 ≤ r) (hrodd : Odd r)
    (hcard : Fintype.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ)
    (K₁ K₂ : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent)
    (hK12 : K₁ ≠ K₂) (hK1 : K₁.IsNontrivial) (hK2 : K₂.IsNontrivial)
    (honly : ∀ K : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent,
      K.IsNontrivial → K = K₁ ∨ K = K₂)
    (hsize : Nat.card K₁.supp ≤ Nat.card K₂.supp) : False := by
  classical
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  have hcard_n : Nat.card C = 2 * n - 3 := by rw [Nat.card_eq_fintype_card, hcard]
  have hcard_V : Nat.card C = 2 * Fintype.card (Fin n) - 3 := by simpa using hcard_n
  have hprop := hφ.isProperEdgeColoring
  obtain ⟨a, haK, hstar_a⟩ := richEdgeSubgraph_completeGraph_component_isStar (by omega) hcard_n
    hprop K₁ hK1
  obtain ⟨b, hbK, hstar_b⟩ := richEdgeSubgraph_completeGraph_component_isStar (by omega) hcard_n
    hprop K₂ hK2
  have ha_adj : ∀ x ∈ K₁.supp, x ≠ a → R.Adj a x :=
    fun x hx hxa ↦ adj_center_of_star_component haK hstar_a hx hxa
  have hb_adj : ∀ y ∈ K₂.supp, y ≠ b → R.Adj b y :=
    fun y hy hyb ↦ adj_center_of_star_component hbK hstar_b hy hyb
  let A := K₁.supp.toFinset.erase a; let B := K₂.supp.toFinset.erase b
  let I : Finset (Fin n) := Finset.univ.filter fun z ↦ z ∉ K₁.supp ∧ z ∉ K₂.supp
  have ha_in : a ∈ K₁.supp.toFinset := Set.mem_toFinset.mpr haK
  have hb_in : b ∈ K₂.supp.toFinset := Set.mem_toFinset.mpr hbK
  let p := A.card; let q := B.card; let s := I.card
  have hK1_c : K₁.supp.toFinset.card = Nat.card K₁.supp := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hK2_c : K₂.supp.toFinset.card = Nat.card K₂.supp := by
    rw [Set.toFinset_card, Nat.card_eq_fintype_card]
  have hp3 := three_le_ncard_supp_richEdgeSubgraph (by omega) hφ K₁ hK1
  have hq3 := three_le_ncard_supp_richEdgeSubgraph (by omega) hφ K₂ hK2
  have hpA : p + 1 = K₁.supp.toFinset.card := by
    dsimp [p, A]; rw [Finset.card_erase_of_mem ha_in]; omega
  have hqB : q + 1 = K₂.supp.toFinset.card := by
    dsimp [q, B]; rw [Finset.card_erase_of_mem hb_in]; omega
  have hp_ge2 : 2 ≤ p := by omega
  have hp_le_q : p ≤ q := by omega
  have hdisj_K : Disjoint K₁.supp.toFinset K₂.supp.toFinset := Finset.disjoint_left.mpr
    fun _ h1 h2 ↦ hK12 ((Set.mem_toFinset.mp h1).symm.trans (Set.mem_toFinset.mp h2))
  have hab : a ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj_K ha_in (h ▸ hb_in)
  have hdisj_AB : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    Finset.disjoint_left.mp hdisj_K (Finset.erase_subset _ _ h1) (Finset.erase_subset _ _ h2)
  have hI_le1 : s ≤ 1 := Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, I] at hz₁ hz₂
    exact not_adj_richEdgeSubgraph_unique (by omega) hφ z₁ z₂
      (richEdgeSubgraph_not_isolated_outside K₁ K₂ hz₁.1 hz₁.2 honly)
      (richEdgeSubgraph_not_isolated_outside K₁ K₂ hz₂.1 hz₂.2 honly)
  have hsum_n : p + q + s + 2 = n := by
    have hpart : K₁.supp.toFinset ∪ K₂.supp.toFinset ∪ I = Finset.univ := by
      ext z; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
        true_and, I]; tauto
    have hdisj_KI : Disjoint (K₁.supp.toFinset ∪ K₂.supp.toFinset) I :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦ by
        simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_filter, Finset.mem_univ,
          true_and, I] at h1 h2; tauto
    have hu := Finset.card_union_of_disjoint hdisj_KI
    rw [hpart, Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisj_K] at hu
    omega
  let Φ : Fin n → Finset C := fun v ↦ (φ.incidentColorSet v).toFinset
  have hΦ_card : ∀ v : Fin n, (Φ v).card = 2 * r - 1 := fun v ↦ by
    simpa [Φ, Fintype.card_fin, hn] using card_incidentColorSet_toFinset hprop v
  let t := (Φ a ∩ Φ b).card
  let T : Finset C := Finset.univ \ (Φ a ∪ Φ b)
  have ht_pos : 1 ≤ t := Finset.card_pos.mpr ⟨φ.get a b hab, by
    simp only [Finset.mem_inter, Φ, Set.mem_toFinset]
    exact ⟨SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hab, by
      rw [φ.get_comm b a hab]; exact SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj hab.symm⟩⟩
  have hT_card : T.card = t - 1 := by
    have hu := Finset.card_union_add_card_inter (Φ a) (Φ b)
    rw [hΦ_card a, hΦ_card b] at hu
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ (Φ a ∪ Φ b))
    dsimp [T]; rw [hsd, Finset.card_univ, hcard]; omega
  have hAB_in_T : ∀ x ∈ A, ∀ y ∈ B, ∀ hxy : x ≠ y, φ.get x y hxy ∈ T := fun x hxA y hyB hxy ↦ by
    have hya : y ≠ a := fun h ↦
      Finset.disjoint_left.mp hdisj_K ha_in (h ▸ Finset.erase_subset _ _ hyB)
    have hxb : x ≠ b := fun h ↦
      Finset.disjoint_left.mp hdisj_K (Finset.erase_subset _ _ hxA) (h ▸ hb_in)
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, Φ, Set.mem_toFinset, true_and,
      not_or, T]
    refine ⟨color_notMem_incidentColorSet_of_richAdj hprop hcard_V
      (ha_adj x (Set.mem_toFinset.mp (Finset.erase_subset _ _ hxA)) (Finset.mem_erase.mp hxA).1)
      hxy hya, ?_⟩
    rw [φ.get_comm y x hxy]
    exact color_notMem_incidentColorSet_of_richAdj hprop hcard_V
      (hb_adj y (Set.mem_toFinset.mp (Finset.erase_subset _ _ hyB)) (Finset.mem_erase.mp hyB).1)
      hxy.symm hxb
  have hinj_B : ∀ u : Fin n, (hu : ∀ y ∈ B, u ≠ y) →
      Function.Injective fun y : {y : Fin n // y ∈ B} ↦ φ.get u y.1 (hu y.1 y.2) :=
    fun u hu _ _ h ↦ Subtype.ext
      ((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop) u _ _ _ _ h)
  have hq_le_T : q ≤ T.card := by
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    have hx₀_ne : ∀ y ∈ B, x₀ ≠ y := fun y hy h ↦ Finset.disjoint_left.mp hdisj_AB hx₀ (h ▸ hy)
    let f : {y : Fin n // y ∈ B} → ↥T := fun y ↦
      ⟨φ.get x₀ y.1 (hx₀_ne y.1 y.2), hAB_in_T x₀ hx₀ y.1 y.2 (hx₀_ne y.1 y.2)⟩
    simpa [q] using Fintype.card_le_of_injective f
      fun _ _ h ↦ hinj_B x₀ hx₀_ne (congrArg Subtype.val h)
  let D := Φ a \ Φ b
  have hq_le_ab : q ≤ D.card := by
    have ha_ne : ∀ y ∈ B, a ≠ y := fun y hy h ↦
      Finset.disjoint_left.mp hdisj_K ha_in (h ▸ Finset.erase_subset _ _ hy)
    let f : {y : Fin n // y ∈ B} → ↥D := fun y ↦ ⟨φ.get a y.1 (ha_ne y.1 y.2), by
      simp only [D, Finset.mem_sdiff, Φ, Set.mem_toFinset]
      refine ⟨SimpleGraph.EdgeLabeling.mem_incidentColorSet_of_adj (ha_ne y.1 y.2), ?_⟩
      rw [φ.get_comm y.1 a (ha_ne y.1 y.2)]
      exact color_notMem_incidentColorSet_of_richAdj hprop hcard_V
        (hb_adj y.1 (Set.mem_toFinset.mp (Finset.erase_subset _ _ y.2))
          (Finset.mem_erase.mp y.2).1) (ha_ne y.1 y.2).symm hab⟩
    simpa [q] using Fintype.card_le_of_injective f
      fun _ _ h ↦ hinj_B a ha_ne (congrArg Subtype.val h)
  have hD_card : D.card = 2 * r - 1 - t := by
    have hsd := Finset.card_sdiff_add_card_inter (Φ a) (Φ b)
    have := hΦ_card a; change D.card + t = (Φ a).card at hsd; omega
  have hq_val : q = r - 1 := by omega
  have hp_val : p = r - 1 - s := by omega
  have ht_val : t = r := by omega
  have hT_eq : T.card = r - 1 := by omega
  let Q : Finset C := Φ b \ Φ a
  have hQ_card : Q.card = r - 1 := by
    have hsd := Finset.card_sdiff_add_card_inter (Φ b) (Φ a)
    have := hΦ_card b; rw [Finset.inter_comm] at hsd; change Q.card + t = (Φ b).card at hsd; omega
  have hT_all : ∀ x ∈ A, ∀ c ∈ T, ∃ y ∈ B, ∃ hxy : x ≠ y, φ.get x y hxy = c := by
    intro x hxA c hcT
    have hx_ne : ∀ y ∈ B, x ≠ y := fun y hy h ↦ Finset.disjoint_left.mp hdisj_AB hxA (h ▸ hy)
    let f : {y : Fin n // y ∈ B} → ↥T := fun y ↦
      ⟨φ.get x y.1 (hx_ne y.1 y.2), hAB_in_T x hxA y.1 y.2 (hx_ne y.1 y.2)⟩
    have hbij := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ h ↦ hinj_B x hx_ne (congrArg Subtype.val h), by simp only [Fintype.card_coe]; omega⟩
    obtain ⟨⟨y, hyB⟩, hyf⟩ := hbij.surjective ⟨c, hcT⟩
    exact ⟨y, hyB, hx_ne y hyB, congrArg Subtype.val hyf⟩
  let W : Finset (Fin n) := insert b (A ∪ I)
  have hb_not_AI : b ∉ A ∪ I := by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or, I]
    exact ⟨fun h ↦ Finset.disjoint_left.mp hdisj_K (Finset.erase_subset _ _ h) hb_in,
      fun h ↦ h.2 hbK⟩
  have hdisj_AI : Disjoint A I := Finset.disjoint_left.mpr fun x hxA hxI ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, I] at hxI
    exact hxI.1 (Set.mem_toFinset.mp (Finset.erase_subset _ _ hxA))
  have hW_card : W.card = r := by
    dsimp [W]
    rw [Finset.card_insert_of_notMem hb_not_AI, Finset.card_union_of_disjoint hdisj_AI]; omega
  have ha_not_W : a ∉ W := by
    simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or, I]
    exact ⟨hab, fun h ↦ (Finset.mem_erase.mp h).1 rfl, fun h ↦ h.1 haK⟩
  have hdisj_WB : Disjoint W B := Finset.disjoint_left.mpr fun z hzW hzB ↦ by
    simp only [W, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, I] at hzW
    rcases hzW with rfl | hzA | hzI
    exacts [(Finset.mem_erase.mp hzB).1 rfl, Finset.disjoint_left.mp hdisj_AB hzA hzB,
      hzI.2 (Set.mem_toFinset.mp (Finset.erase_subset _ _ hzB))]
  let EJ : Finset (completeGraph {z : Fin n // z ∈ W}).edgeSet :=
    Finset.univ.filter fun e ↦ ∃ z ∈ (e : Sym2 {z : Fin n // z ∈ W}), z.1 ∈ A
  have get_Q : ∀ x y : {z : Fin n // z ∈ W}, x.1 ∈ A → (hxy : x ≠ y) →
      φ.get x.1 y.1 (Subtype.coe_ne_coe.mpr hxy) ∈ Q := fun x y hxA hxy ↦ by
    have hxy_v : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
    have hc_not_a : φ.get x.1 y.1 hxy_v ∉ Φ a := by
      simp only [Φ, Set.mem_toFinset]
      exact color_notMem_incidentColorSet_of_richAdj hprop hcard_V
        (ha_adj x.1 (Set.mem_toFinset.mp (Finset.erase_subset _ _ hxA))
          (Finset.mem_erase.mp hxA).1) hxy_v (fun h ↦ ha_not_W (h ▸ y.2))
    have hc_not_T : φ.get x.1 y.1 hxy_v ∉ T := fun hcT ↦ by
      obtain ⟨y', hy'B, hxy', hy'_eq⟩ := hT_all x.1 hxA _ hcT
      exact Finset.disjoint_left.mp hdisj_WB y.2
        (((SimpleGraph.isProperEdgeColoring_iff_forall_adj.mp hprop)
          x.1 y.1 y' hxy_v hxy' hy'_eq.symm) ▸ hy'B)
    have hc_in_b : φ.get x.1 y.1 hxy_v ∈ Φ b := by
      by_contra hnb
      exact hc_not_T (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hc_not_a, hnb]⟩)
    exact Finset.mem_sdiff.mpr ⟨hc_in_b, hc_not_a⟩
  have hEJ_upper := card_induced_edgeSubset_le hprop (W := W) (Esub := EJ) (S := Q)
    fun u' v' huv' heJ ↦ by
      obtain ⟨_, z₁, hz₁_mem, hz₁A⟩ := Finset.mem_filter.mp heJ
      by_cases h1 : z₁ = u'
      · exact get_Q u' v' (h1 ▸ hz₁A) huv'
      · have h2 : z₁ = v' := (Sym2.mem_iff.mp hz₁_mem).resolve_left h1
        rw [φ.get_comm v'.1 u'.1 _]
        exact get_Q v' u' (h2 ▸ hz₁A) huv'.symm
  have hcomp_le : (Finset.univ \ EJ).card ≤ s := by
    let eB : {z : Fin n // z ∈ I} → (completeGraph {z : Fin n // z ∈ W}).edgeSet := fun z ↦
      ⟨s(⟨b, Finset.mem_insert_self _ _⟩, ⟨z.1, Finset.mem_insert_of_mem
        (Finset.mem_union_right _ z.2)⟩), fun h ↦ by
        dsimp only at h
        have hbz : b = z.1 := by simpa using congrArg Subtype.val h
        exact hb_not_AI (Finset.mem_union_right _ (hbz ▸ z.2))⟩
    refine (Finset.card_le_card (t := Finset.univ.image eB) ?_).trans
      ((Finset.card_image_le).trans_eq (by rw [Finset.card_univ, Fintype.card_coe]))
    rintro ⟨es, hes⟩ he
    induction es using Sym2.inductionOn with
    | hf u' v' =>
      have huv' : u' ≠ v' := (completeGraph {z : Fin n // z ∈ W}).mem_edgeSet.mp hes
      have h2 := (Finset.mem_sdiff.mp he).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and, EJ] at h2
      have hcases : ∀ z : {z : Fin n // z ∈ W}, z.1 ∉ A → z.1 = b ∨ z.1 ∈ I := fun z hzA ↦ by
        have hzW := z.2
        simp only [W, Finset.mem_insert, Finset.mem_union, hzA, false_or] at hzW
        exact hzW
      rw [Finset.mem_image]
      rcases hcases u' (h2 u' (Sym2.mem_mk_left _ _)) with hub | huI <;>
        rcases hcases v' (h2 v' (Sym2.mem_mk_right _ _)) with hvb | hvI
      · exact (huv' (Subtype.ext (hub.trans hvb.symm))).elim
      · exact ⟨⟨v'.1, hvI⟩, Finset.mem_univ _,
          Subtype.ext (congrArg (fun t ↦ s(t, v')) (Subtype.ext hub.symm))⟩
      · exact ⟨⟨u'.1, huI⟩, Finset.mem_univ _,
          Subtype.ext (Sym2.eq_swap.trans (congrArg (fun t ↦ s(u', t)) (Subtype.ext hvb.symm)))⟩
      · exact (huv' (Subtype.ext ((Finset.card_le_one.mp hI_le1) _ huI _ hvI))).elim
  have hEJ_card : r * (r - 1) / 2 - s ≤ EJ.card := by
    have htot := card_univ_edgeSet_completeGraph (W := {z : Fin n // z ∈ W})
    rw [Fintype.card_coe, hW_card] at htot
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ EJ)
    have hle := Finset.card_le_card (Finset.subset_univ EJ); omega
  rw [hQ_card, hW_card] at hEJ_upper
  obtain ⟨k, rfl⟩ := hrodd
  have hk_ge1 : 1 ≤ k := by omega
  have hks : s < k := by
    have hp_val' : p = 2 * k - s := by omega
    by_cases hk1 : k = 1 <;> [subst hk1; skip] <;> omega
  have hsub1 : 2 * k + 1 - 1 = 2 * k := by omega
  have hdiv1 : (2 * k + 1) * (2 * k + 1 - 1) / 2 = (2 * k + 1) * k := by
    rw [hsub1, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
      Nat.mul_div_right _ (by decide)]
  have hdiv2 : (2 * k + 1) / 2 = k := by omega
  have hadd : (2 * k + 1) * k ≤ 2 * k * k + s := by
    have h1 := hEJ_card.trans hEJ_upper; rw [hdiv1, hdiv2, hsub1] at h1; omega
  nlinarith

/-- For even `n ≥ 4`, any rich-neighbor `(2 * n - 3)`-edge-coloring of `K_n` has at least two
nontrivial rich components. -/
theorem two_le_nontrivialComponentCount_richEdgeSubgraph {n : ℕ} {C : Type*} [Finite C]
    (hn : 4 ≤ n) (heven : Even n) (hcard : Nat.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    2 ≤ nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) := by
  classical
  have := Fintype.ofFinite C
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  have hcard_V : Nat.card C = 2 * Fintype.card (Fin n) - 3 := by simpa using hcard
  have hpos : 0 < nontrivialComponentCount R := by
    let e : (completeGraph (Fin n)).edgeSet :=
      ⟨s(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.ext_iff]⟩
    let e₀ : (completeGraph (Fin n)).edgeSet :=
      ⟨s(⟨0, by omega⟩, ⟨2, by omega⟩), by simp [Fin.ext_iff]⟩
    have he_ne : e ≠ e₀ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, h⟩ | ⟨h, _⟩ <;>
        have := congrArg Fin.val h <;> simp at this
    have hlg : (completeGraph (Fin n)).lineGraph.Adj e e₀ :=
      SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨he_ne, ⟨0, by omega⟩, by simp [e], by simp [e₀]⟩
    obtain ⟨⟨s, hs⟩, _, hfrich⟩ := (SimpleGraph.isRichNeighborEdgeColoring_iff.mp hφ).2 e ⟨e₀, hlg⟩
    induction s using Sym2.inductionOn with
    | hf u v =>
      exact nontrivialComponentCount_pos_of_adj (R := R)
        (SimpleGraph.richEdgeSubgraph_adj.mpr ⟨(completeGraph (Fin n)).mem_edgeSet.mp hs, hfrich⟩)
  by_contra hlt; push Not at hlt
  have heq1 : nontrivialComponentCount R = 1 := by
    change nontrivialComponentCount R < 2 at hlt; omega
  rw [nontrivialComponentCount_def, Nat.card_eq_fintype_card, Fintype.card_eq_one_iff] at heq1
  obtain ⟨⟨K₀, hK₀⟩, huniq⟩ := heq1
  have hprop := hφ.isProperEdgeColoring
  obtain ⟨a, haK, hstar_a⟩ := richEdgeSubgraph_completeGraph_component_isStar hn hcard hprop K₀ hK₀
  have ha_adj : ∀ x ∈ K₀.supp, x ≠ a → R.Adj a x :=
    fun x hx hxa ↦ adj_center_of_star_component haK hstar_a hx hxa
  have hisol_out : ∀ z : Fin n, z ∉ K₀.supp → ∀ w : Fin n, ¬ R.Adj z w := fun z hz w hzw ↦ by
    let Kz := R.connectedComponentMk z
    have hKz : Kz.IsNontrivial :=
      (SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj Kz).mpr
        ⟨z, w, rfl, SimpleGraph.ConnectedComponent.eq.mpr hzw.symm.reachable, hzw⟩
    have heq : Kz = K₀ := congrArg Subtype.val (huniq ⟨Kz, hKz⟩)
    exact hz (heq ▸ (rfl : z ∈ Kz.supp))
  let W : Finset (Fin n) := Finset.univ.erase a
  have hW_card : W.card = n - 1 := by
    dsimp [W]; rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
  let S : Finset C := Finset.univ.filter fun c ↦ c ∉ φ.incidentColorSet a
  have hS_card : S.card = n - 2 := by
    have hS_eq : S = Finset.univ \ (φ.incidentColorSet a).toFinset := by ext c; simp [S]
    have ha_card := card_incidentColorSet_toFinset hprop a
    have hsd := Finset.card_sdiff_of_subset (Finset.subset_univ (φ.incidentColorSet a).toFinset)
    rw [hS_eq, hsd, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
    rw [Fintype.card_fin] at ha_card; omega
  have hupper := card_induced_edgeSubset_le hprop (W := W) (Esub := Finset.univ) (S := S)
    fun u' v' huv' _ ↦ by
      have huv_val : u'.1 ≠ v'.1 := Subtype.coe_ne_coe.mpr huv'
      have hor : u'.1 ∈ K₀.supp ∨ v'.1 ∈ K₀.supp := by
        by_contra hnot; push Not at hnot
        exact huv_val (not_adj_richEdgeSubgraph_unique hn hφ u'.1 v'.1
          (hisol_out u'.1 hnot.1) (hisol_out v'.1 hnot.2))
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rcases hor with huK | hvK
      · exact color_notMem_incidentColorSet_of_richAdj hprop hcard_V
          (ha_adj u'.1 huK (Finset.mem_erase.mp u'.2).1) huv_val (Finset.mem_erase.mp v'.2).1
      · rw [φ.get_comm v'.1 u'.1 huv_val]
        exact color_notMem_incidentColorSet_of_richAdj hprop hcard_V
          (ha_adj v'.1 hvK (Finset.mem_erase.mp v'.2).1) huv_val.symm (Finset.mem_erase.mp u'.2).1
  rw [card_univ_edgeSet_completeGraph, Fintype.card_coe, hW_card, hS_card] at hupper
  obtain ⟨r, rfl⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have h1 : r + r - 1 = 2 * r - 1 := by omega
  have h2 : 2 * r - 1 - 1 = 2 * (r - 1) := by omega
  have h3 : r + r - 2 = 2 * (r - 1) := by omega
  have hdiv1 : (r + r - 1) * (r + r - 1 - 1) / 2 = (2 * r - 1) * (r - 1) := by
    rw [h1, h2, show (2 * r - 1) * (2 * (r - 1)) = 2 * ((2 * r - 1) * (r - 1)) by ring,
      Nat.mul_div_right _ (by decide)]
  have hdiv2 : (r + r - 1) / 2 = r - 1 := by omega
  rw [hdiv1, hdiv2, h3] at hupper
  have := Nat.le_of_mul_le_mul_right hupper (by omega); omega

/-- If `n ≥ 4` and `n % 4 = 2`, any rich-neighbor `(2 * n - 3)`-edge-coloring of `K_n` has at
least three nontrivial rich components. -/
theorem three_le_nontrivialComponentCount_richEdgeSubgraph_of_mod_four_eq_two {n : ℕ} {C : Type*}
    [Finite C] (hn : 4 ≤ n) (hmod : n % 4 = 2) (hcard : Nat.card C = 2 * n - 3)
    {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    3 ≤ nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) := by
  classical
  have := Fintype.ofFinite C
  have htwo := two_le_nontrivialComponentCount_richEdgeSubgraph hn ⟨n / 2, by omega⟩ hcard hφ
  by_contra hlt; push Not at hlt
  have heq2 : nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) = 2 := by omega
  rw [nontrivialComponentCount_def, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_two] at heq2
  obtain ⟨⟨K₁, hK1⟩, ⟨K₂, hK2⟩, hne, htwo_eq⟩ := heq2
  have honly : ∀ K : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent,
      K.IsNontrivial → K = K₁ ∨ K = K₂ := fun K hK ↦ by
    have hmem : (⟨K, hK⟩ : {C₁ : ((completeGraph (Fin n)).richEdgeSubgraph φ).ConnectedComponent //
        C₁.IsNontrivial}) ∈ Finset.univ := Finset.mem_univ _
    rw [htwo_eq] at hmem
    rcases Finset.mem_insert.mp hmem with h1 | h2
    exacts [Or.inl (congrArg Subtype.val h1),
      Or.inr (congrArg Subtype.val (Finset.mem_singleton.mp h2))]
  have hrodd : Odd (n / 2) := ⟨(n / 2 - 1) / 2, by omega⟩
  have hcard_f : Fintype.card C = 2 * n - 3 := by rwa [← Nat.card_eq_fintype_card]
  rcases le_total (Nat.card K₁.supp) (Nat.card K₂.supp) with hle | hle
  · exact two_nontrivial_case_contradiction (r := n / 2) (by omega) (by omega) hrodd hcard_f hφ
      K₁ K₂ (fun h ↦ hne (Subtype.ext h)) hK1 hK2 honly hle
  · exact two_nontrivial_case_contradiction (r := n / 2) (by omega) (by omega) hrodd hcard_f hφ
      K₂ K₁ (fun h ↦ hne (Subtype.ext h.symm)) hK2 hK1 (fun K hK ↦ (honly K hK).symm) hle

end ComponentLower

/-! ### 5. Small Complete Graphs `K_4` and `K_6` (Proposition `c-small`) -/

section SmallCases

private lemma three_mul_nontrivialComponentCount_le_card {n : ℕ} {C : Type*}
    (hn : 4 ≤ n) {φ : (completeGraph (Fin n)).EdgeLabeling C}
    (hφ : (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ) :
    3 * nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ) ≤ n := by
  classical
  let R := (completeGraph (Fin n)).richEdgeSubgraph φ
  let S : Finset R.ConnectedComponent := Finset.univ.filter fun K ↦ K.IsNontrivial
  have hS_card : S.card = nontrivialComponentCount R := by
    rw [nontrivialComponentCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hdisj : (S : Set R.ConnectedComponent).PairwiseDisjoint fun K ↦ K.supp.toFinset := by
    intro K₁ _ K₂ _ hK12; rw [Function.onFun, Finset.disjoint_left]; intro x hx1 hx2
    rw [Set.mem_toFinset] at hx1 hx2; exact hK12 (hx1.symm.trans hx2)
  have hle_univ := Finset.card_le_card (Finset.subset_univ (S.biUnion fun K ↦ K.supp.toFinset))
  rw [Finset.card_biUnion hdisj, Finset.card_univ, Fintype.card_fin] at hle_univ
  have hsum_ge : 3 * S.card ≤ ∑ K ∈ S, K.supp.toFinset.card := by
    calc 3 * S.card = ∑ _ ∈ S, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ K ∈ S, K.supp.toFinset.card := Finset.sum_le_sum fun K hK ↦ by
        have h3 := three_le_ncard_supp_richEdgeSubgraph hn hφ K (Finset.mem_filter.mp hK).2
        rwa [Nat.card_eq_fintype_card, ← Set.toFinset_card] at h3
  rw [hS_card] at hsum_ge; exact hsum_ge.trans hle_univ

private lemma richNeighborChromaticIndex_completeGraph_eq_two_mul_sub_two {n : ℕ}
    (hn : 4 ≤ n) (heven : Even n)
    (hmin : ∀ φ : (completeGraph (Fin n)).EdgeLabeling (Fin (2 * n - 3)),
      (completeGraph (Fin n)).IsRichNeighborEdgeColoring φ →
      n < 3 * nontrivialComponentCount ((completeGraph (Fin n)).richEdgeSubgraph φ)) :
    (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 2 : ℕ) : ℕ∞) := by
  refine le_antisymm (richNeighborChromaticIndex_completeGraph_le_of_even (by omega) heven) ?_
  by_contra hlt; push Not at hlt
  have heq : (completeGraph (Fin n)).richNeighborChromaticIndex = ((2 * n - 3 : ℕ) : ℕ∞) :=
    le_antisymm
      (Order.le_of_lt_add_one (lt_of_lt_of_eq hlt (by
        rw [← Nat.cast_add_one, show 2 * n - 3 + 1 = 2 * n - 2 by omega])))
      (two_mul_sub_three_le_richNeighborChromaticIndex_completeGraph (by omega))
  obtain ⟨φ, hφ⟩ := (completeGraph (Fin n)).exists_isRichNeighborEdgeColoring_card_eq
  have hdim : (completeGraph (Fin n)).richNeighborChromaticIndex.toNat = 2 * n - 3 := by
    rw [heq, ENat.toNat_natCast]
  have hφ' := hφ.comp_of_injective (Fin.castOrderIso hdim).toEquiv.injective
  have h1 := hmin _ hφ'
  have h2 := three_mul_nontrivialComponentCount_le_card hn hφ'
  omega

/-- Exact rich-neighbor chromatic index of `K_4`: `rn(K_4) = 6`. -/
theorem richNeighborChromaticIndex_completeGraph_four :
    (completeGraph (Fin 4)).richNeighborChromaticIndex = 6 :=
  richNeighborChromaticIndex_completeGraph_eq_two_mul_sub_two (n := 4) (by decide)
    (by decide : Even 4) fun φ hφ ↦ by
      have := two_le_nontrivialComponentCount_richEdgeSubgraph (by decide) (by decide : Even 4)
        (by simp : Nat.card (Fin (2 * 4 - 3)) = 2 * 4 - 3) hφ
      omega

/-- Exact rich-neighbor chromatic index of `K_6`: `rn(K_6) = 10`. -/
theorem richNeighborChromaticIndex_completeGraph_six :
    (completeGraph (Fin 6)).richNeighborChromaticIndex = 10 :=
  richNeighborChromaticIndex_completeGraph_eq_two_mul_sub_two (n := 6) (by decide)
    (by decide : Even 6) fun φ hφ ↦ by
      have := three_le_nontrivialComponentCount_richEdgeSubgraph_of_mod_four_eq_two
        (by decide) (by decide) (by simp : Nat.card (Fin (2 * 6 - 3)) = 2 * 6 - 3) hφ
      omega

end SmallCases

end Papers.arxiv_2610_21036

