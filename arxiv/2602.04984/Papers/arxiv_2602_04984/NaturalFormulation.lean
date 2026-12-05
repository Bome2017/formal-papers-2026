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

public import PaperLib.Optimization.Combinatorial.SpanningTree
public import Papers.arxiv_2602_04984.Formulations

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Natural ILP Model and Unified Extended Formulations for the $k$-VCP

Formalizes the natural forest-degree ILP model `\ILPnat` (Section 1.1.3) and the unified
extended formulations `\zigbase`, `\eqref{eq:zig-basecont}`, and `\zigbases` (Sections 2 and 3.1)
from Ciccarelli, Furini, Hojny, and Lübbecke (`arXiv:2602.04984v2`):

- **Natural ILP model `\ILPnat`** (Section 1.1.3): `spanningForests`, `forestDeg`,
  `sum_forestDeg_mul`, `IsNaturalSol`, `naturalSol_iff_isKVertexCut`, and `naturalSol_equiv_kVCP`.
- **Unified extended models** (Sections 2 and 3.1): `IsZigBaseSol` (`\zigbase`),
  `IsZigBaseContSol`, `IsZigBaseStarSol` (`\zigbases`), and `zigBase_binary_equiv_kVCP`.

## Formalization Notes

Proposition 3 claims that `IsZigBaseStarSol` is an exact formulation for
arbitrary real costs `c : V → ℝ`, edge-covering clique families `C'`, and continuous `λ ≥ 0`.
Counterexamples appear in `Counterexamples.lean` and repaired formulations in
`MasterProblem.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2602_04984

section NaturalAndUnifiedModels

/-! ### Natural ILP model `\ILPnat` (Equations 3a–3c) -/

/-- Family `ℱ_G` of spanning cycle-free subgraphs (acyclic edge subsets) of `G`. -/
noncomputable def spanningForests {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Finset (Finset (Sym2 V)) :=
  @Finset.filter (Finset (Sym2 V))
    (fun F ↦ (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
      (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic)
    (Classical.decPred _) Finset.univ

lemma spanningForests_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    spanningForests G = @Finset.filter (Finset (Sym2 V))
      (fun F ↦ (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
        (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =]
lemma mem_spanningForests_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {F : Finset (Sym2 V)} :
    F ∈ spanningForests G ↔
      (F : Set (Sym2 V)) ⊆ G.edgeSet ∧ (SimpleGraph.fromEdgeSet (F : Set (Sym2 V))).IsAcyclic := by
  classical simp [spanningForests_def]

/-- Degree `deg_ℱ(v)` of vertex `v` in edge set `F`. -/
def forestDeg {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (v : V) : ℕ :=
  (F.filter fun e ↦ v ∈ e).card

lemma forestDeg_def {V : Type*} [DecidableEq V] (F : Finset (Sym2 V)) (v : V) :
    forestDeg F v = (F.filter fun e ↦ v ∈ e).card := rfl

/-- Sum of `forestDeg F v * f v` expressed as a sum over edges `{u, v} ∈ F`. -/
lemma sum_forestDeg_mul {V R : Type*} [Fintype V] [DecidableEq V] [CommRing R]
    (F : Finset (Sym2 V)) (hdj : Disjoint (F : Set (Sym2 V)) Sym2.diagSet) (f : V → R) :
    ∑ v : V, (forestDeg F v : R) * f v = ∑ e ∈ F, ∑ v ∈ e.toFinset, f v := by
  classical
  have hL : ∑ v : V, (forestDeg F v : R) * f v =
      ∑ v : V, ∑ e ∈ F, (if v ∈ e then f v else 0) := by
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [forestDeg, Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [hL, Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hn : ¬ e.IsDiag := fun hd ↦ (Set.disjoint_left.mp hdj he) hd
  induction e using Sym2.inductionOn with | _ u v =>
    have huv : u ≠ v := fun h ↦ hn (Sym2.mk_isDiag_iff.mpr h)
    rw [Sym2.toFinset_mk_eq, Finset.sum_pair huv]
    have hsplit : ∑ w : V, (if w ∈ s(u, v) then f w else 0) =
        ∑ w ∈ ({u, v} : Finset V), f w := by
      rw [← Finset.sum_filter]
      have hf : (Finset.univ.filter fun w : V ↦ w ∈ s(u, v)) = {u, v} := by
        ext w; simp [Sym2.mem_iff]
      rw [hf]
    rw [hsplit, Finset.sum_pair huv]

private lemma isAcyclic_fromEdgeSet_image_subtype {V : Type*} {S : Set V} {B : Set (Sym2 ↑S)}
    (hB : (SimpleGraph.fromEdgeSet B).IsAcyclic) :
    (SimpleGraph.fromEdgeSet (Sym2.map Subtype.val '' B)).IsAcyclic := by
  intro v c hc
  let H' : SimpleGraph V := SimpleGraph.fromEdgeSet (Sym2.map Subtype.val '' B)
  have hvert : ∀ {a b : V}, H'.Adj a b → a ∈ S ∧ b ∈ S := fun hab ↦ by
    rw [SimpleGraph.fromEdgeSet_adj] at hab
    obtain ⟨e', _, heEq⟩ := hab.1
    induction e' using Sym2.inductionOn with | _ p q =>
      rw [Sym2.map_mk] at heEq
      rcases Sym2.eq_iff.mp heEq.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨p.2, q.2⟩
      · exact ⟨q.2, p.2⟩
  have hsupp : ∀ w ∈ c.support, w ∈ S := by
    have hv_mem : v ∈ S := (hvert (c.adj_snd hc.not_nil)).1
    have hwalk : ∀ {a b : V} (p : H'.Walk a b), a ∈ S → ∀ w ∈ p.support, w ∈ S := by
      intro a b p ha w hw
      induction p with
      | nil => simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ ha
      | @cons a b d hab p ih =>
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · exact ha
        · exact ih (hvert hab).2 hw'
    exact hwalk c hv_mem
  let cS : (H'.induce S).Walk ⟨v, hsupp v c.start_mem_support⟩
      ⟨v, hsupp v c.end_mem_support⟩ := c.induce S hsupp
  have hcS_cycle : cS.IsCycle := by
    apply SimpleGraph.Walk.IsCycle.of_map (f := (SimpleGraph.Embedding.induce _).toHom)
    simpa [cS] using hc
  have hle : H'.induce S ≤ SimpleGraph.fromEdgeSet B := fun a b hab ↦ by
    rw [SimpleGraph.induce_adj, SimpleGraph.fromEdgeSet_adj] at hab
    rw [SimpleGraph.fromEdgeSet_adj]
    obtain ⟨⟨e', he'B, heEq⟩, hne⟩ := hab
    refine ⟨?_, fun h ↦ hne (congrArg Subtype.val h)⟩
    have hEq' : Sym2.map Subtype.val e' = Sym2.map Subtype.val s(a, b) := heEq
    rw [Sym2.map.injective Subtype.coe_injective hEq'] at he'B
    exact he'B
  exact hB (cS.mapLe hle) ((SimpleGraph.Walk.isCycle_mapLe hle).mpr hcS_cycle)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for `\ILPnat` (`\label{BILEVEL}`: Equations 3b–3c). -/
def IsNaturalSol (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) : Prop :=
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  ∀ F ∈ spanningForests G,
    (k : ℝ) - (Fintype.card V : ℝ) + (F.card : ℝ) ≤
      ∑ v : V, ((forestDeg F v : ℝ) - 1) * x v

/-- Exact equivalence between `\ILPnat` feasibility and `k`-vertex cuts (Section 1.1.3). -/
theorem naturalSol_iff_isKVertexCut {G : SimpleGraph V} {k : ℕ} {x : V → ℝ}
    (h01 : ∀ v : V, x v = 0 ∨ x v = 1) :
    IsNaturalSol G k x ↔ IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) := by
  classical
  let V₀ : Finset V := Finset.univ.filter fun v ↦ x v = 1
  let H := remainingGraph G V₀
  have hxV₀ : ∀ v : V, x v = if v ∈ V₀ then 1 else 0 := fun v ↦ by
    by_cases hv : v ∈ V₀
    · simp [(Finset.mem_filter.mp hv).2, hv]
    · have hv' : x v ≠ 1 := by simpa [V₀] using hv
      simp [hv, (h01 v).resolve_right hv']
  have hsum_x : ∑ v : V, x v = (V₀.card : ℝ) := by
    calc ∑ v : V, x v
        = ∑ v : V, if v ∈ V₀ then (1 : ℝ) else 0 := Finset.sum_congr rfl fun v _ ↦ hxV₀ v
      _ = (V₀.card : ℝ) := by simp
  have hcard_compl : Nat.card ↑((V₀ : Set V)ᶜ) + V₀.card = Fintype.card V := by
    have hc : Fintype.card ↑((V₀ : Set V)ᶜ) = V₀ᶜ.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦
        Finset.mem_compl.symm)).trans (Fintype.card_coe V₀ᶜ)
    rw [Nat.card_eq_fintype_card, hc, Finset.card_compl,
      Nat.sub_add_cancel (Finset.card_le_univ V₀)]
  constructor
  · rintro ⟨_, hnat⟩
    obtain ⟨B, hB⟩ := H.graphicMatroid.exists_isBase
    have hBH := (H.graphicMatroid_isBase_iff).mp hB
    have hBfin : B.Finite := Set.toFinite B
    let f : Sym2 ↑((V₀ : Set V)ᶜ) → Sym2 V := Sym2.map Subtype.val
    let FB : Finset (Sym2 V) := hBfin.toFinset.image f
    have hfinj : Function.Injective f := Sym2.map.injective Subtype.coe_injective
    have hFB_card : FB.card = hBfin.toFinset.card := Finset.card_image_of_injective _ hfinj
    have hFB_sub : (FB : Set (Sym2 V)) ⊆ G.edgeSet := by
      rintro e he
      rw [Finset.mem_coe, Finset.mem_image] at he
      obtain ⟨e', he', rfl⟩ := he
      have he'B : e' ∈ H.edgeSet := hBH.1 (hBfin.mem_toFinset.mp he')
      induction e' using Sym2.inductionOn with | _ a b =>
        simpa [f, H] using he'B
    have hFB_acyc : (SimpleGraph.fromEdgeSet (FB : Set (Sym2 V))).IsAcyclic := by
      have hcoe : (FB : Set (Sym2 V)) =
          Sym2.map Subtype.val '' (hBfin.toFinset : Set (Sym2 ↑((V₀ : Set V)ᶜ))) := by
        simp [FB, f]
      rw [hcoe]
      exact isAcyclic_fromEdgeSet_image_subtype (S := (V₀ : Set V)ᶜ)
        (by simpa [hBfin.coe_toFinset] using hBH.2.1)
    have hFB_mem : FB ∈ spanningForests G := mem_spanningForests_iff.mpr ⟨hFB_sub, hFB_acyc⟩
    have hdj : Disjoint (FB : Set (Sym2 V)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he ↦ G.not_isDiag_of_mem_edgeSet (hFB_sub he)
    have hdeg_zero : ∑ v : V, (forestDeg FB v : ℝ) * x v = 0 := by
      rw [sum_forestDeg_mul FB hdj x]
      refine Finset.sum_eq_zero fun e he ↦ ?_
      rw [Finset.mem_image] at he
      obtain ⟨e', _, rfl⟩ := he
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Sym2.mem_toFinset, Sym2.mem_map] at hv
      obtain ⟨w, _, rfl⟩ := hv
      have hnot : w.1 ∉ V₀ := w.2
      simp [hxV₀, hnot]
    have hineq := hnat FB hFB_mem
    have hsum_split : ∑ v : V, ((forestDeg FB v : ℝ) - 1) * x v = - (V₀.card : ℝ) := by
      have hsplit : ∑ v : V, ((forestDeg FB v : ℝ) - 1) * x v =
          (∑ v : V, (forestDeg FB v : ℝ) * x v) - ∑ v : V, x v := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul]
      linarith
    have hbase : hBfin.toFinset.card + remainingComponents G V₀ = Nat.card ↑((V₀ : Set V)ᶜ) := by
      rw [remainingComponents_def]
      exact H.card_add_card_connectedComponent_of_graphicMatroid_isBase
        (T := hBfin.toFinset) (by simpa [hBfin.coe_toFinset] using hB)
    have hcomp_real : (k : ℝ) ≤ (remainingComponents G V₀ : ℝ) := by
      have h1 : (hBfin.toFinset.card : ℝ) + (remainingComponents G V₀ : ℝ) + (V₀.card : ℝ) =
          (Fintype.card V : ℝ) := by
        exact_mod_cast (by omega : hBfin.toFinset.card + remainingComponents G V₀ + V₀.card =
          Fintype.card V)
      have h2 : (FB.card : ℝ) = (hBfin.toFinset.card : ℝ) := by exact_mod_cast hFB_card
      linarith
    exact_mod_cast hcomp_real
  · intro hcut
    refine ⟨h01, fun F hF ↦ ?_⟩
    obtain ⟨hFG, hFA⟩ := mem_spanningForests_iff.mp hF
    have hdj : Disjoint (F : Set (Sym2 V)) Sym2.diagSet :=
      Set.disjoint_left.mpr fun e he ↦ G.not_isDiag_of_mem_edgeSet (hFG he)
    let F₀ : Finset (Sym2 V) := F.filter fun e ↦ ∀ v ∈ e, v ∉ V₀
    let f : Sym2 ↑((V₀ : Set V)ᶜ) → Sym2 V := Sym2.map Subtype.val
    let F₀' : Finset (Sym2 ↑((V₀ : Set V)ᶜ)) := Finset.univ.filter fun e' ↦ f e' ∈ F₀
    have hF₀'_image : F₀'.image f = F₀ := by
      ext e
      simp only [Finset.mem_image, F₀', Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e', he', rfl⟩; exact he'
      · intro he
        have he_cond : ∀ v ∈ e, v ∉ V₀ := (Finset.mem_filter.mp he).2
        induction e using Sym2.inductionOn with | _ u v =>
          have hu : u ∈ (V₀ : Set V)ᶜ := by simpa using he_cond u (Sym2.mem_mk_left u v)
          have hv : v ∈ (V₀ : Set V)ᶜ := by simpa using he_cond v (Sym2.mem_mk_right u v)
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), by simpa [f] using he, by simp [f]⟩
    have hF₀'_card : F₀'.card = F₀.card := by
      rw [← hF₀'_image, Finset.card_image_of_injective _ (Sym2.map.injective Subtype.coe_injective)]
    have hF₀'_sub : (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ))) ⊆ H.edgeSet := by
      intro e' he'
      have hf_mem : f e' ∈ F₀ := (Finset.mem_filter.mp he').2
      have hG_mem : f e' ∈ G.edgeSet := hFG (Finset.mem_filter.mp hf_mem).1
      induction e' using Sym2.inductionOn with | _ a b =>
        simpa [f, H] using hG_mem
    have hF₀'_acyc : (SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ)))).IsAcyclic := by
      let hom : SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ))) →g
          SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) :=
        ⟨Subtype.val, fun {a b} hab ↦ by
          rw [SimpleGraph.fromEdgeSet_adj] at hab ⊢
          have hf_mem : f s(a, b) ∈ F₀ := (Finset.mem_filter.mp hab.1).2
          exact ⟨(Finset.mem_filter.mp hf_mem).1, fun heq ↦ hab.2 (Subtype.ext heq)⟩⟩
      exact hFA.comap hom Subtype.coe_injective
    have hrank : F₀'.card +
        Nat.card (SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ)))).ConnectedComponent =
        Nat.card ↑((V₀ : Set V)ᶜ) :=
      H.card_add_card_connectedComponent_of_subset_edgeSet hF₀'_sub hF₀'_acyc
    have hcomp_le : remainingComponents G V₀ ≤
        Nat.card
          (SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ)))).ConnectedComponent := by
      rw [remainingComponents_def]
      have hle : SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ))) ≤ H :=
        H.fromEdgeSet_le.mpr (Set.sdiff_subset.trans hF₀'_sub)
      let φ := SimpleGraph.ConnectedComponent.map (SimpleGraph.Hom.ofLE hle)
      have hsurj : Function.Surjective φ := fun c ↦ by
        obtain ⟨x, rfl⟩ := c.exists_rep
        exact ⟨_, SimpleGraph.ConnectedComponent.map_mk _ x⟩
      have hfin1 : Finite H.ConnectedComponent := Finite.of_surjective _ fun c ↦ c.exists_rep
      have hfin2 : Finite
          (SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ)))).ConnectedComponent :=
        Finite.of_surjective _ fun c ↦ c.exists_rep
      let _ := Fintype.ofFinite H.ConnectedComponent
      let _ := Fintype.ofFinite
        (SimpleGraph.fromEdgeSet (F₀' : Set (Sym2 ↑((V₀ : Set V)ᶜ)))).ConnectedComponent
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_surjective φ hsurj
    have hF₀_bound : (F₀.card : ℝ) ≤ (Fintype.card V : ℝ) - (V₀.card : ℝ) - (k : ℝ) := by
      have hk_nat : k ≤ remainingComponents G V₀ := hcut
      have hle_nat : F₀.card + k + V₀.card ≤ Fintype.card V := by omega
      have hle_real : (F₀.card : ℝ) + (k : ℝ) + (V₀.card : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast hle_nat
      linarith
    have hedge_bound : (F.card : ℝ) - ∑ e ∈ F, ∑ v ∈ e.toFinset, x v ≤ (F₀.card : ℝ) := by
      have hdiff : (F.card : ℝ) - ∑ e ∈ F, ∑ v ∈ e.toFinset, x v =
          ∑ e ∈ F, ((1 : ℝ) - ∑ v ∈ e.toFinset, x v) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hdiff, ← Finset.sum_filter_add_sum_filter_not F (fun e ↦ ∀ v ∈ e, v ∉ V₀)]
      have hpart1 : ∑ e ∈ F.filter (fun e ↦ ∀ v ∈ e, v ∉ V₀), ((1 : ℝ) - ∑ v ∈ e.toFinset, x v) =
          (F₀.card : ℝ) := by
        calc ∑ e ∈ F.filter (fun e ↦ ∀ v ∈ e, v ∉ V₀), ((1 : ℝ) - ∑ v ∈ e.toFinset, x v)
            = ∑ _ ∈ F.filter (fun e ↦ ∀ v ∈ e, v ∉ V₀), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun e he ↦ ?_
              have hzero : ∑ v ∈ e.toFinset, x v = 0 := Finset.sum_eq_zero fun v hv ↦ by
                simp [hxV₀, (Finset.mem_filter.mp he).2 v (Sym2.mem_toFinset.mp hv)]
              linarith
          _ = (F₀.card : ℝ) := by simp [F₀]
      have hpart2 : ∑ e ∈ F.filter (fun e ↦ ¬ ∀ v ∈ e, v ∉ V₀),
          ((1 : ℝ) - ∑ v ∈ e.toFinset, x v) ≤ 0 := by
        refine Finset.sum_nonpos fun e he ↦ ?_
        have hex : ∃ v ∈ e, v ∈ V₀ := by
          have := (Finset.mem_filter.mp he).2
          push Not at this
          exact this
        obtain ⟨v₀, hv₀e, hv₀V⟩ := hex
        have hle1 : (1 : ℝ) ≤ ∑ v ∈ e.toFinset, x v := by
          have hxv : x v₀ = 1 := by simp [hxV₀, hv₀V]
          have hpos : ∀ v ∈ e.toFinset, 0 ≤ x v := fun v _ ↦ by
            rcases h01 v with h | h <;> linarith
          exact hxv ▸ Finset.single_le_sum hpos (Sym2.mem_toFinset.mpr hv₀e)
        linarith
      linarith
    have hsplit : ∑ v : V, ((forestDeg F v : ℝ) - 1) * x v =
        (∑ e ∈ F, ∑ v ∈ e.toFinset, x v) - (V₀.card : ℝ) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, one_mul, sum_forestDeg_mul F hdj x, hsum_x]
    linarith

/-- Optimality equivalence for `\ILPnat` (`Section 1.1.3`). -/
theorem naturalSol_equiv_kVCP {G : SimpleGraph V} (c : V → ℝ) {k : ℕ} :
    (∀ x, IsNaturalSol G k x → IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1)) ∧
    (∀ V₀, IsKVertexCut G k V₀ →
      let x : V → ℝ := fun v ↦ if v ∈ V₀ then 1 else 0
      IsNaturalSol G k x ∧ cutCost c V₀ = ∑ v : V, c v * x v) ∧
    (∀ x, IsNaturalSol G k x →
      ((∀ x', IsNaturalSol G k x' → ∑ v : V, c v * x v ≤ ∑ v : V, c v * x' v) ↔
        IsOptKVertexCut G c k (Finset.univ.filter fun v ↦ x v = 1))) := by
  have hobj : ∀ x : V → ℝ, (∀ v, x v = 0 ∨ x v = 1) →
      cutCost c (Finset.univ.filter fun v ↦ x v = 1) = ∑ v : V, c v * x v := fun x hx01 ↦ by
    rw [cutCost_def]
    have hite : ∀ v : V, c v * x v =
        if v ∈ Finset.univ.filter (fun w ↦ x w = 1) then c v else 0 := fun v ↦ by
      rcases hx01 v with h0 | h1
      · simp [h0]
      · simp [h1]
    simp_rw [hite]
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext v; simp) fun _ _ ↦ rfl
  have hV₀_eq : ∀ V₀ : Finset V,
      (Finset.univ.filter fun v ↦ (if v ∈ V₀ then (1 : ℝ) else 0) = 1) = V₀ := fun V₀ ↦ by
    ext v; simp
  refine ⟨fun x hx ↦ (naturalSol_iff_isKVertexCut hx.1).mp hx, ?_, fun x hx ↦ ?_⟩
  · intro V₀ hcut x
    have hx01 : ∀ v, x v = 0 ∨ x v = 1 := fun v ↦ by dsimp [x]; split_ifs <;> simp
    have hnat : IsNaturalSol G k x := (naturalSol_iff_isKVertexCut hx01).mpr (by rwa [hV₀_eq V₀])
    have hcost := hobj x hx01
    rw [hV₀_eq] at hcost
    exact ⟨hnat, hcost⟩
  · have hcut : IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) :=
      (naturalSol_iff_isKVertexCut hx.1).mp hx
    have hcostx := hobj x hx.1
    constructor
    · intro hmin
      refine ⟨hcut, fun V₀' hcut' ↦ ?_⟩
      let x' : V → ℝ := fun v ↦ if v ∈ V₀' then 1 else 0
      have hx'01 : ∀ v, x' v = 0 ∨ x' v = 1 := fun v ↦ by dsimp [x']; split_ifs <;> simp
      have hnat' : IsNaturalSol G k x' :=
        (naturalSol_iff_isKVertexCut hx'01).mpr (by rwa [hV₀_eq V₀'])
      have hcostx' := hobj x' hx'01
      rw [hV₀_eq] at hcostx'
      linarith [hmin x' hnat']
    · rintro ⟨_, hmin⟩ x' hx'
      have hcut' := (naturalSol_iff_isKVertexCut hx'.1).mp hx'
      have hcostx' := hobj x' hx'.1
      linarith [hmin _ hcut']

/-! ### Unified extended formulation `\zigbase` and `\zigbases` (Equations 4 & 12) -/

/-- Feasibility for `\zigbase` with binary `λ`. -/
def IsZigBaseSol (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  (∀ S ∈ nonemptySubsets V, lam S = 0 ∨ lam S = 1) ∧
  (∑ S ∈ nonemptySubsets V, lam S = k) ∧
  (∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1) ∧
  (∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

/-- Feasibility for partially relaxed `\zigbase`: `x ∈ {0,1}^V` and
`λ ∈ ℝ_+^𝒮`. -/
def IsZigBaseContSol (G : SimpleGraph V) (k : ℕ) (x : V → ℝ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  (∀ S ∈ nonemptySubsets V, 0 ≤ lam S) ∧
  (∑ S ∈ nonemptySubsets V, lam S = k) ∧
  (∀ v : V, ∑ S ∈ vertexSubsets v, lam S + x v = 1) ∧
  (∀ C ∈ allCliques G, ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

/-- Feasibility for relaxed inequality model `\zigbases` with
edge-covering clique family `C'`. -/
def IsZigBaseStarSol (C' : Finset (Finset V)) (k : ℕ) (x : V → ℝ) (lam : Finset V → ℝ) : Prop :=
  lam ∅ = 0 ∧
  (∀ v : V, x v = 0 ∨ x v = 1) ∧
  (∀ S ∈ nonemptySubsets V, 0 ≤ lam S) ∧
  ((k : ℝ) ≤ ∑ S ∈ nonemptySubsets V, lam S) ∧
  (∀ v : V, 1 ≤ ∑ S ∈ vertexSubsets v, lam S + x v) ∧
  (∀ C ∈ C', ∑ S ∈ intersectingSubsets C, lam S ≤ 1)

/-- Correctness of binary `\zigbase` (Section 2, directly from `extendedE1_feasible_iff`). -/
theorem zigBase_binary_equiv_kVCP {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k) {x : V → ℝ} :
    (∃ lam, IsZigBaseSol G k x lam) ↔
      (∀ v, x v = 0 ∨ x v = 1) ∧ IsKVertexCut G k (Finset.univ.filter fun v ↦ x v = 1) := by
  classical
  constructor
  · rintro ⟨lam, hsupp, hx01, hl01, hcard, hv, hC⟩
    have hE1 : IsExtendedE1Sol (allCliques G) k lam :=
      ⟨hsupp, hl01, hcard,
        fun v ↦ by linarith [hv v, show 0 ≤ x v from by rcases hx01 v with h | h <;> linarith], hC⟩
    have hV₀ : Finset.univ.filter (fun v ↦ x v = 1) =
        Finset.univ.filter (fun v ↦ ∑ S ∈ vertexSubsets v, lam S = 0) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hvv := hv v
      rcases hx01 v with h0 | h1 <;> constructor <;> intro h <;> linarith
    refine ⟨hx01, hV₀ ▸ (extendedE1_feasible_iff (isEdgeCoveringCliques_allCliques G) hk _).mpr
      ⟨lam, hE1, rfl⟩⟩
  · rintro ⟨hx01, hcut⟩
    obtain ⟨lam, ⟨hsupp, hl01, hcard, hvle, hC⟩, hV₀⟩ :=
      (extendedE1_feasible_iff (isEdgeCoveringCliques_allCliques G) hk
        (Finset.univ.filter fun v ↦ x v = 1)).mp hcut
    refine ⟨lam, hsupp, hx01, hl01, hcard, fun v ↦ ?_, hC⟩
    have hmem : v ∈ Finset.univ.filter (fun w ↦ x w = 1) ↔
        v ∈ Finset.univ.filter (fun w ↦ ∑ S ∈ vertexSubsets w, lam S = 0) := by
      rw [← hV₀]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hx01 v with h0 | h1
    · have hne0 : ∑ S ∈ vertexSubsets v, lam S ≠ 0 := fun hz ↦ by
        have : x v = 1 := hmem.mpr hz
        linarith
      obtain ⟨S₀, hS₀v, hS₀ne⟩ : ∃ S ∈ vertexSubsets v, lam S ≠ 0 := by
        by_contra hall; push Not at hall; exact hne0 (Finset.sum_eq_zero hall)
      have hS₀_sub : S₀ ∈ nonemptySubsets V :=
        mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hS₀v⟩
      have hS₀1 : lam S₀ = 1 := (hl01 S₀ hS₀_sub).resolve_left hS₀ne
      have hle : lam S₀ ≤ ∑ S ∈ vertexSubsets v, lam S :=
        Finset.single_le_sum (f := fun S ↦ lam S) (fun S hSv ↦ by
          rcases hl01 S (mem_nonemptySubsets_iff.mpr ⟨v, mem_vertexSubsets_iff.mp hSv⟩)
            with h | h <;> linarith) hS₀v
      linarith [hvle v]
    · have hs0 : ∑ S ∈ vertexSubsets v, lam S = 0 := hmem.mp h1
      linarith

end NaturalAndUnifiedModels

end Papers.arxiv_2602_04984
