module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiang-Chao Wan, Yi Wang, "Perturbation of
   the largest matching root of hypergraphs", arXiv:2605.14882,
   https://arxiv.org/abs/2605.14882. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14882.WalkTreeSpectrum
public import Papers.arxiv_2605_14882.StarAndPendant

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matching Polynomial Ordering and Shifting Perturbation of the Largest Matching Root

Formalization of Section 3 and Section 1.3 of `arXiv:2605.14882v1` under standard Lean axioms.

## Source correspondence

- `arXiv:2605.14882v1`, Section 1.3 (lines 670–743, 808–835) and Section 3 (lines 1112–1339):
  Theorem 1.2 (`\label{KelmTransgraph}`), Theorem 1.4 (`\label{KelmTranshypergraph}`),
  Remark 1.5(a), Corollary 1.6 (`\label{KelmTransHGCor}`), Lemma 3.2 (`\label{succrelation}`),
  Lemma 3.4 (`\label{spanningsucclemma}`), Corollary 3.5 (`\label{spanningsucclemma22}`),
  Lemma 3.6 (`\label{Kelmanstprelma}`), and Theorem 3.7 (`\label{Kelmansttheorem11}`).
- Strict shifting theorems (`matchingLt_shiftHypergraph`, `largestMatchingRoot_lt_shiftHypergraph`,
  `largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges`) carry the sharp partner-edge guard
  `(e \ {u}) ∪ {v} ∉ E(H)` needed for `𝕊_{uv}(H \ e) = 𝕊_{uv}(H) \ e`; see
  `Papers/arxiv-2605.14882/README.md`.
-/

public section

open scoped Finset Topology
open Hypergraph Polynomial Filter

namespace Papers.arxiv_2605_14882

variable {V : Type*}

/-! ### Component-splitting helpers and general largest-root properties -/

section ComponentHelpers

private lemma isConnected_induce_componentOf {G : Hypergraph V} {x : V} (hx : x ∈ V(G)) :
    (G.induce (G.componentOf x)).IsConnected := by
  let C := G.componentOf x
  have hxC : x ∈ V(G.induce C) := ⟨hx, G.mem_componentOf_self hx⟩
  have hreach : ∀ {y : V}, y ∈ V(G.induce C) → (G.induce C).VertReachable x y := by
    intro y hy; have hrel := (mem_componentOf_iff.mp hy.2).2.2; clear hy
    induction hrel with
    | refl => exact VertReachable.refl hxC
    | @tail a b _ hadj ih =>
      obtain ⟨f, hf, ha, hb⟩ := hadj
      have haC : G.VertReachable x a := mem_componentOf_iff.mp ih.mem_right.2
      exact ih.trans (VertReachable.of_mem_edgeSet (H := G.induce C)
        ⟨hf, fun _ hz ↦ mem_componentOf_iff.mpr (haC.trans (VertReachable.of_mem_edgeSet hf ha hz))⟩
        ha hb)
  exact ⟨⟨x, hxC⟩, fun _ hu _ hv ↦ (hreach hu).symm.trans (hreach hv)⟩

private lemma split_subhypergraph_component_unionDisjoint {G H : Hypergraph V}
    (hsub : G.IsSubhypergraph H) (x : V) :
    G = unionDisjoint (G.induce (H.componentOf x)) (G.induce (V(G) \ H.componentOf x)) := by
  let C := H.componentOf x
  ext y
  · simp only [unionDisjoint_vertexSet, induce_vertexSet, Set.mem_union, Set.mem_inter_iff,
      Set.mem_sdiff]
    exact ⟨fun hy ↦ (em (y ∈ C)).elim (fun h ↦ Or.inl ⟨hy, h⟩) (fun h ↦ Or.inr ⟨hy, ⟨hy, h⟩⟩),
      fun h ↦ h.elim And.left And.left⟩
  · simp only [unionDisjoint_edgeSet, mem_induce_edgeSet_iff, Set.mem_union, Set.subset_sdiff]
    refine ⟨fun hy ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    by_cases hmeet : (y ∩ C).Nonempty
    · obtain ⟨a, ha, haC⟩ := hmeet
      exact Or.inl ⟨hy, fun _ hb ↦ mem_componentOf_iff.mpr
        ((mem_componentOf_iff.mp haC).trans (VertReachable.of_mem_edgeSet (hsub.2 hy) ha hb))⟩
    · exact Or.inr ⟨hy, G.subset_vertexSet_of_mem_edgeSet hy,
        Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)⟩

private lemma disjoint_induce_sdiff (G : Hypergraph V) (C : Set V) :
    Disjoint V(G.induce C) V(G.induce (V(G) \ C)) :=
  Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦ hz₂.2.2 hz₁.2

private lemma matchingPoly_split_component {k : ℕ} (hk : 1 ≤ k) {G H : Hypergraph V}
    (hG : IsKGraph k G) (hsub : G.IsSubhypergraph H) (x : V) :
    matchingPoly k G = matchingPoly k (G.induce (H.componentOf x)) *
      matchingPoly k (G.induce (V(G) \ H.componentOf x)) := by
  conv_lhs => rw [split_subhypergraph_component_unionDisjoint hsub x]
  exact matchingPoly_unionDisjoint hk (hG.of_isSubhypergraph (G.isSubhypergraph_induce _))
    (hG.of_isSubhypergraph (G.isSubhypergraph_induce _)) (disjoint_induce_sdiff G _)

private lemma largestMatchingRoot_split_component {k : ℕ} (hk : 1 ≤ k) {G H : Hypergraph V}
    (hG : IsKGraph k G) (hsub : G.IsSubhypergraph H) (x : V) :
    largestMatchingRoot k G = max (largestMatchingRoot k (G.induce (H.componentOf x)))
      (largestMatchingRoot k (G.induce (V(G) \ H.componentOf x))) := by
  conv_lhs => rw [split_subhypergraph_component_unionDisjoint hsub x]
  exact largestMatchingRoot_unionDisjoint hk (hG.of_isSubhypergraph (G.isSubhypergraph_induce _))
    (hG.of_isSubhypergraph (G.isSubhypergraph_induce _)) (disjoint_induce_sdiff G _)

private lemma order_induce_sdiff_lt {H : Hypergraph V} (hfin : V(H).Finite) {S : Set V}
    {u : V} (huV : u ∈ V(H)) (huS : u ∈ S) : (H.induce (V(H) \ S)).order < H.order := by
  rw [order_def, order_def, induce_vertexSet]
  exact Set.ncard_lt_ncard ⟨Set.inter_subset_left, fun hsub ↦ (hsub huV).2.2 huS⟩ hfin

private lemma isSubhypergraph_induce_mono {G H : Hypergraph V} (hsub : G.IsSubhypergraph H)
    {S T : Set V} (hST : S ⊆ T) : (G.induce S).IsSubhypergraph (H.induce T) :=
  ⟨fun _ ⟨hxG, hxS⟩ ↦ ⟨hsub.1 hxG, hST hxS⟩, fun _ ⟨heG, heS⟩ ↦ ⟨hsub.2 heG, heS.trans hST⟩⟩

private lemma exists_ne_of_two_le_ncard {s : Set V} (h : 2 ≤ s.ncard) (u : V) :
    ∃ z ∈ s, z ≠ u := by
  by_contra hall; push Not at hall
  have := (Set.ncard_le_ncard (fun y hy ↦ Set.mem_singleton_iff.mpr (hall y hy))
    (Set.finite_singleton u)).trans_eq (Set.ncard_singleton u); omega

private lemma largestMatchingRoot_eq_zero_of_edgeless' {k : ℕ} {H : Hypergraph V}
    (hE : E(H) = ∅) : largestMatchingRoot k H = 0 := by
  refine le_antisymm ?_ (largestMatchingRoot_nonneg k H)
  rw [largestMatchingRoot_def]; refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨z, hz, rfl⟩
  by_cases h0 : H.order = 0
  · rw [matchingPoly_of_order_eq_zero k h0, map_one] at hz; simp at hz
  · rw [matchingPoly_edgeless k hE, map_pow, aeval_X, pow_eq_zero_iff h0] at hz; simp [hz]

/-- For `2 ≤ k`, `largestMatchingRoot k H` is a real root of `matchingPoly k H` for every finite
`k`-graph `H` with `V(H).Nonempty`. -/
theorem eval_matchingPoly_largestMatchingRoot {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) (hne : V(H).Nonempty) :
    (matchingPoly k H).eval (largestMatchingRoot k H) = 0 := by
  suffices ∀ n : ℕ, ∀ H : Hypergraph V, IsKGraph k H → H.order = n → V(H).Nonempty →
      (matchingPoly k H).eval (largestMatchingRoot k H) = 0 from this H.order H hH rfl hne
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH hsz ⟨x, hx⟩
    let H₁ := H.induce (H.componentOf x); let H₂ := H.induce (V(H) \ H.componentOf x)
    have hH₂ : IsKGraph k H₂ := hH.of_isSubhypergraph (H.isSubhypergraph_induce _)
    have hroot₁ := IsConnected.eval_matchingPoly_largestMatchingRoot hk
      (hH.of_isSubhypergraph (H.isSubhypergraph_induce _)) (isConnected_induce_componentOf hx)
    rw [matchingPoly_split_component (by omega) hH ⟨Set.Subset.rfl, Set.Subset.rfl⟩ x, eval_mul,
      largestMatchingRoot_split_component (by omega) hH ⟨Set.Subset.rfl, Set.Subset.rfl⟩ x]
    rcases le_total (largestMatchingRoot k H₂) (largestMatchingRoot k H₁) with hle | hle
    · rw [max_eq_left hle, hroot₁, zero_mul]
    · by_cases hne₂ : V(H₂).Nonempty
      · rw [max_eq_right hle, ih H₂.order
          (hsz ▸ order_induce_sdiff_lt hH.finite_vertexSet hx (H.mem_componentOf_self hx))
          H₂ hH₂ rfl hne₂, mul_zero]
      · have h0 : H₂.order = 0 :=
          (Set.ncard_eq_zero hH₂.finite_vertexSet).mpr (Set.not_nonempty_iff_eq_empty.mp hne₂)
        have heq := le_antisymm hle
          (largestMatchingRoot_of_order_eq_zero k h0 ▸ largestMatchingRoot_nonneg k H₁)
        rw [max_eq_right hle, ← heq, hroot₁, zero_mul]

/-- For `2 ≤ k` and a finite `k`-graph `H`, `matchingPoly k H` is nonnegative at every
`x ≥ largestMatchingRoot k H`. -/
theorem eval_matchingPoly_nonneg_of_ge_largestMatchingRoot {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) {x : ℝ} (hx : largestMatchingRoot k H ≤ x) :
    0 ≤ (matchingPoly k H).eval x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact (eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega) hlt).le
  · by_cases hne : V(H).Nonempty
    · rw [eval_matchingPoly_largestMatchingRoot hk hH hne]
    · rw [matchingPoly_of_order_eq_zero k ((Set.ncard_eq_zero hH.finite_vertexSet).mpr
        (Set.not_nonempty_iff_eq_empty.mp hne)), eval_one]; exact zero_le_one

/-- General (possibly disconnected) subhypergraph monotonicity: if `2 ≤ k`, `H` is a finite
`k`-graph, and `G` is a subhypergraph of `H`, then
`largestMatchingRoot k G ≤ largestMatchingRoot k H`. -/
theorem largestMatchingRoot_le_of_isSubhypergraph {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hH : IsKGraph k H) (hsub : G.IsSubhypergraph H) :
    largestMatchingRoot k G ≤ largestMatchingRoot k H := by
  suffices ∀ n : ℕ, ∀ G H : Hypergraph V, IsKGraph k H → H.order = n → G.IsSubhypergraph H →
      largestMatchingRoot k G ≤ largestMatchingRoot k H from this H.order G H hH rfl hsub
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H hH hsz hsub
    by_cases hne : V(H).Nonempty
    · obtain ⟨x, hx⟩ := hne
      rw [largestMatchingRoot_split_component (by omega) (hH.of_isSubhypergraph hsub) hsub x,
        largestMatchingRoot_split_component (by omega) hH ⟨Set.Subset.rfl, Set.Subset.rfl⟩ x]
      refine max_le_max (IsConnected.largestMatchingRoot_le_of_isSubhypergraph hk
          (hH.of_isSubhypergraph (H.isSubhypergraph_induce _)) (isConnected_induce_componentOf hx)
          (isSubhypergraph_induce_mono hsub Set.Subset.rfl))
        (ih _ (hsz ▸ order_induce_sdiff_lt hH.finite_vertexSet hx (H.mem_componentOf_self hx)) _ _
          (hH.of_isSubhypergraph (H.isSubhypergraph_induce _)) rfl
          (isSubhypergraph_induce_mono hsub (Set.sdiff_subset_sdiff_left hsub.1)))
    · have h0H : H.order = 0 :=
        (Set.ncard_eq_zero hH.finite_vertexSet).mpr (Set.not_nonempty_iff_eq_empty.mp hne)
      have h0G : G.order = 0 :=
        (Set.ncard_eq_zero (hH.of_isSubhypergraph hsub).finite_vertexSet).mpr
          (Set.subset_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp hne ▸ hsub.1))
      rw [largestMatchingRoot_of_order_eq_zero k h0G, largestMatchingRoot_of_order_eq_zero k h0H]

end ComponentHelpers

/-! ### Section 3.1: Matching polynomial order and Lemma 3.2 (`\label{succrelation}`) -/

section MatchingOrder

/-- The non-strict matching polynomial order `G ≼ H`:
`μ(H, x) ≤ μ(G, x)` for every `x ≥ λ(H)`. -/
def matchingLe (k : ℕ) (G H : Hypergraph V) : Prop :=
  ∀ x : ℝ, largestMatchingRoot k H ≤ x → (matchingPoly k H).eval x ≤ (matchingPoly k G).eval x

lemma matchingLe_def (k : ℕ) (G H : Hypergraph V) :
    matchingLe k G H ↔ ∀ x : ℝ, largestMatchingRoot k H ≤ x →
      (matchingPoly k H).eval x ≤ (matchingPoly k G).eval x := Iff.rfl

@[simp, grind =] theorem matchingLe_iff {k : ℕ} {G H : Hypergraph V} :
    matchingLe k G H ↔ ∀ x : ℝ, largestMatchingRoot k H ≤ x →
      (matchingPoly k H).eval x ≤ (matchingPoly k G).eval x := Iff.rfl

/-- The strict matching polynomial order `G ≺ H`:
`μ(H, x) < μ(G, x)` for every `x ≥ λ(H)`. -/
def matchingLt (k : ℕ) (G H : Hypergraph V) : Prop :=
  ∀ x : ℝ, largestMatchingRoot k H ≤ x → (matchingPoly k H).eval x < (matchingPoly k G).eval x

lemma matchingLt_def (k : ℕ) (G H : Hypergraph V) :
    matchingLt k G H ↔ ∀ x : ℝ, largestMatchingRoot k H ≤ x →
      (matchingPoly k H).eval x < (matchingPoly k G).eval x := Iff.rfl

@[simp, grind =] theorem matchingLt_iff {k : ℕ} {G H : Hypergraph V} :
    matchingLt k G H ↔ ∀ x : ℝ, largestMatchingRoot k H ≤ x →
      (matchingPoly k H).eval x < (matchingPoly k G).eval x := Iff.rfl

/-- Reflexivity of the matching polynomial order. -/
theorem matchingLe_refl (k : ℕ) (H : Hypergraph V) : matchingLe k H H := fun _ _ ↦ le_rfl

/-- Isomorphic hypergraphs are comparable in the matching polynomial order. -/
theorem matchingLe_of_iso {k : ℕ} {G H : Hypergraph V} (φ : G.Iso H) : matchingLe k G H :=
  fun _ _ ↦ (congrArg (Polynomial.eval _) (Iso.matchingPoly_eq φ)).symm.le

/-- Strict matching polynomial order implies non-strict matching polynomial order. -/
theorem matchingLt.le {k : ℕ} {G H : Hypergraph V} (h : matchingLt k G H) : matchingLe k G H :=
  fun x hx ↦ (h x hx).le

/-- Non-strict comparison of largest matching roots from the matching polynomial order. -/
theorem largestMatchingRoot_le_of_matchingLe {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hG : IsKGraph k G) (hle : matchingLe k G H) :
    largestMatchingRoot k G ≤ largestMatchingRoot k H := by
  by_contra hlt; push Not at hlt
  have hneG : V(G).Nonempty := by
    by_contra hemp
    linarith [largestMatchingRoot_of_order_eq_zero k ((Set.ncard_eq_zero hG.finite_vertexSet).mpr
      (Set.not_nonempty_iff_eq_empty.mp hemp)), largestMatchingRoot_nonneg k H]
  linarith [eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega : 1 ≤ k) hlt,
    hle (largestMatchingRoot k G) hlt.le, eval_matchingPoly_largestMatchingRoot hk hG hneG]

/-- Strict comparison of largest matching roots from the strict matching polynomial order. -/
theorem largestMatchingRoot_lt_of_matchingLt {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hG : IsKGraph k G) (hH : IsKGraph k H) (hlt : matchingLt k G H) :
    largestMatchingRoot k G < largestMatchingRoot k H := by
  by_contra hle; push Not at hle
  by_cases hneG : V(G).Nonempty
  · linarith [eval_matchingPoly_nonneg_of_ge_largestMatchingRoot hk hH hle,
      hlt (largestMatchingRoot k G) hle, eval_matchingPoly_largestMatchingRoot hk hG hneG]
  · have hpolyG : matchingPoly k G = 1 := matchingPoly_of_order_eq_zero k
      ((Set.ncard_eq_zero hG.finite_vertexSet).mpr (Set.not_nonempty_iff_eq_empty.mp hneG))
    by_cases hneH : V(H).Nonempty
    · have hdeg : 0 < (matchingPoly k H).degree := by
        rw [degree_eq_natDegree (matchingPoly_ne_zero (by omega) H),
          natDegree_matchingPoly (by omega) H]
        exact_mod_cast (Set.ncard_pos hH.finite_vertexSet).mpr hneH
      have hlc : 0 ≤ (matchingPoly k H).leadingCoeff := by
        rw [(monic_matchingPoly (by omega) H).leadingCoeff]; exact zero_le_one
      obtain ⟨x, hx1, hxlim⟩ :=
        ((((matchingPoly k H).tendsto_atTop_of_leadingCoeff_nonneg hdeg hlc).eventually_gt_atTop 1)
          |>.and (Filter.eventually_ge_atTop (largestMatchingRoot k H))).exists
      have hlt' := hlt x hxlim; rw [hpolyG, eval_one] at hlt'; exact not_lt_of_gt hx1 hlt'
    · have hlt' := hlt (largestMatchingRoot k H) le_rfl
      rw [hpolyG, matchingPoly_of_order_eq_zero k ((Set.ncard_eq_zero hH.finite_vertexSet).mpr
        (Set.not_nonempty_iff_eq_empty.mp hneH)), eval_one] at hlt'; exact lt_irrefl _ hlt'

end MatchingOrder

/-! ### Section 3.4: Spanning subhypergraphs (Lemma 3.4 & Corollary 3.5) -/

section SpanningSubhypergraphs

private lemma spanning_connected_aux {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    (hConn : H.IsConnected) :
    ∀ n : ℕ, ∀ G : Hypergraph V, G.IsSubhypergraph H → V(G) = V(H) → (E(H) \ E(G)).ncard = n →
      matchingLe k G H ∧ (E(G) ≠ E(H) → matchingLt k G H) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G hsub hV hcard
    by_cases hEeq : E(G) = E(H)
    · exact ⟨Hypergraph.ext hV hEeq ▸ matchingLe_refl k H, fun hne ↦ (hne hEeq).elim⟩
    · obtain ⟨e, heH, heG⟩ := Set.exists_of_ssubset (ssubset_iff_subset_ne.mpr ⟨hsub.2, hEeq⟩)
      let G' : Hypergraph V :=
        { vertexSet := V(H), edgeSet := insert e E(G),
          subset_vertexSet_of_mem_edgeSet' := fun f hf ↦ hf.elim
            (fun hfe ↦ hfe ▸ H.subset_vertexSet_of_mem_edgeSet heH)
            (fun hfG ↦ hV ▸ G.subset_vertexSet_of_mem_edgeSet hfG) }
      have hG'_sub : G'.IsSubhypergraph H := ⟨Set.Subset.rfl, Set.insert_subset heH hsub.2⟩
      have hG' : IsKGraph k G' := hH.of_isSubhypergraph hG'_sub
      have hdel_eq : G'.deleteEdge e = G := by
        ext x; · simp [G', hV]
        · simp only [mem_deleteEdge_edgeSet_iff, G', Set.mem_insert_iff]
          exact ⟨fun ⟨hx, hne⟩ ↦ hx.resolve_left hne, fun hx ↦ ⟨Or.inr hx, fun h ↦ heG (h ▸ hx)⟩⟩
      have hdiff_lt : (E(H) \ E(G')).ncard < (E(H) \ E(G)).ncard :=
        Set.ncard_lt_ncard ⟨Set.sdiff_subset_sdiff_right (Set.subset_insert e E(G)),
          fun hsub' ↦ (hsub' ⟨heH, heG⟩).2 (Set.mem_insert e E(G))⟩ hH.finite_edgeSet.sdiff
      have hih := (ih _ (hcard ▸ hdiff_lt) G' hG'_sub rfl rfl).1
      have hdelV_ne : deleteEdgeVerts G' e ≠ H := fun heq ↦ by
        obtain ⟨z, hze⟩ := hH.hasNonemptyEdges (by omega) e heH
        exact (deleteEdgeVerts_vertexSet G' e ▸
          (heq.symm ▸ H.mem_vertexSet_of_mem_edgeSet heH hze)).2 hze
      have hroot_lt := IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph hk hH hConn
        ⟨e, heH⟩ ((isSubhypergraph_deleteEdgeVerts G' e).trans hG'_sub) hdelV_ne
      have hlt : matchingLt k G H := fun x hx ↦ by
        have hrec := congrArg (Polynomial.eval x)
          (matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts (by omega) hG' (Set.mem_insert e E(G)))
        simp only [hdel_eq, eval_sub] at hrec
        linarith [hih x hx, eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega)
          (hroot_lt.trans_le hx)]
      exact ⟨hlt.le, fun _ ↦ hlt⟩

/-- A proper spanning subhypergraph of a connected `k`-graph (`2 ≤ k`) is strictly smaller in the
matching polynomial order. -/
theorem matchingLt_of_proper_spanning_subhypergraph {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hH : IsKGraph k H) (hConn : H.IsConnected) (hsub : G.IsSubhypergraph H)
    (hV : V(G) = V(H)) (hE : E(G) ≠ E(H)) : matchingLt k G H :=
  (spanning_connected_aux hk hH hConn _ G hsub hV rfl).2 hE

private lemma spanning_general_aux {k : ℕ} (hk : 2 ≤ k) :
    ∀ n : ℕ, ∀ G H : Hypergraph V, IsKGraph k H → H.order = n → G.IsSubhypergraph H →
      V(G) = V(H) → ∀ x : ℝ, largestMatchingRoot k H < x →
        (matchingPoly k H).eval x ≤ (matchingPoly k G).eval x ∧
        (E(G) ≠ E(H) → (matchingPoly k H).eval x < (matchingPoly k G).eval x) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G H hH hsz hsub hV x hx
    by_cases hne : V(H).Nonempty
    · obtain ⟨v, hv⟩ := hne
      let C := H.componentOf v
      let H₁ := H.induce C; let H₂ := H.induce (V(H) \ C)
      let G₁ := G.induce C; let G₂ := G.induce (V(G) \ C)
      have hmaxH :=
        largestMatchingRoot_split_component (by omega) hH ⟨Set.Subset.rfl, Set.Subset.rfl⟩ v
      have hx₁ : largestMatchingRoot k H₁ < x := (le_max_left _ _).trans_lt (hmaxH ▸ hx)
      have hx₂ : largestMatchingRoot k H₂ < x := (le_max_right _ _).trans_lt (hmaxH ▸ hx)
      have hpos₁ := eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega) hx₁
      have hpos₂ := eval_matchingPoly_pos_of_gt_largestMatchingRoot (by omega) hx₂
      have h1 := spanning_connected_aux hk (hH.of_isSubhypergraph (H.isSubhypergraph_induce C))
        (isConnected_induce_componentOf hv) _ G₁ (isSubhypergraph_induce_mono hsub Set.Subset.rfl)
        (by rw [induce_vertexSet, induce_vertexSet, hV]) rfl
      have h2 := ih H₂.order
        (hsz ▸ order_induce_sdiff_lt hH.finite_vertexSet hv (H.mem_componentOf_self hv)) G₂ H₂
        (hH.of_isSubhypergraph (H.isSubhypergraph_induce _)) rfl
        (isSubhypergraph_induce_mono hsub (hV ▸ Set.Subset.rfl))
        (by rw [induce_vertexSet, induce_vertexSet, hV]) x hx₂
      rw [matchingPoly_split_component (by omega) hH ⟨Set.Subset.rfl, Set.Subset.rfl⟩ v,
        matchingPoly_split_component (by omega) (hH.of_isSubhypergraph hsub) hsub v,
        eval_mul, eval_mul]
      refine ⟨by nlinarith [h1.1 x hx₁.le, h2.1], fun hEne ↦ ?_⟩
      have hor : E(G₁) ≠ E(H₁) ∨ E(G₂) ≠ E(H₂) := by
        by_contra hboth; push Not at hboth
        have hEH_eq : E(H) = E(H₁) ∪ E(H₂) := by
          conv_lhs =>
            rw [split_subhypergraph_component_unionDisjoint
              (G := H) (H := H) ⟨Set.Subset.rfl, Set.Subset.rfl⟩ v]
          rw [unionDisjoint_edgeSet]
        have hEG_eq : E(G) = E(G₁) ∪ E(G₂) := by
          conv_lhs => rw [split_subhypergraph_component_unionDisjoint hsub v]
          rw [unionDisjoint_edgeSet]
        exact hEne (by rw [hEG_eq, hEH_eq, hboth.1, hboth.2])
      rcases hor with hE₁ | hE₂
      · nlinarith [h1.2 hE₁ x hx₁.le, h2.1]
      · nlinarith [h1.1 x hx₁.le, h2.2 hE₂]
    · have hVH : V(H) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      have hEH : E(H) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ by
        obtain ⟨z, hz⟩ := hH.hasNonemptyEdges (by omega) e he
        have hzV := H.mem_vertexSet_of_mem_edgeSet he hz
        rw [hVH] at hzV; exact hzV
      have hEG : E(G) = ∅ := Set.subset_empty_iff.mp (hEH ▸ hsub.2)
      exact ⟨Hypergraph.ext hV (hEG.trans hEH.symm) ▸ le_rfl,
        fun hne' ↦ (hne' (hEG.trans hEH.symm)).elim⟩

/-- For a proper spanning subhypergraph `G` of a finite `k`-graph `H` (`2 ≤ k`),
`μ(H, x) < μ(G, x)` for every `x > λ(H)`. -/
theorem eval_matchingPoly_gt_of_proper_spanning_subhypergraph {k : ℕ} (hk : 2 ≤ k)
    {G H : Hypergraph V} (hH : IsKGraph k H) (hsub : G.IsSubhypergraph H)
    (hV : V(G) = V(H)) (hE : E(G) ≠ E(H)) {x : ℝ} (hx : largestMatchingRoot k H < x) :
    (matchingPoly k H).eval x < (matchingPoly k G).eval x :=
  (spanning_general_aux hk H.order G H hH rfl hsub hV x hx).2 hE

/-- Every spanning subhypergraph `G` of a finite `k`-graph `H` (`2 ≤ k`) satisfies `G ≼ H`. -/
theorem matchingLe_of_spanning_subhypergraph {k : ℕ} (hk : 2 ≤ k) {G H : Hypergraph V}
    (hH : IsKGraph k H) (hsub : G.IsSubhypergraph H) (hV : V(G) = V(H)) :
    matchingLe k G H := by
  intro x hx
  rcases lt_or_eq_of_le hx with hlt | rfl
  · exact (spanning_general_aux hk H.order G H hH rfl hsub hV x hlt).1
  · have : (nhdsWithin (largestMatchingRoot k H) (Set.Ioi (largestMatchingRoot k H))).NeBot :=
      nhdsWithin_Ioi_neBot le_rfl
    exact le_of_tendsto_of_tendsto
      ((matchingPoly k H).continuous.continuousWithinAt (s := Set.Ioi _)).tendsto
      ((matchingPoly k G).continuous.continuousWithinAt (s := Set.Ioi _)).tendsto
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (spanning_general_aux hk H.order G H hH rfl hsub hV t ht).1)

end SpanningSubhypergraphs

/-! ### Section 3.6: Shifting root bounds (Lemma 3.6) and Theorem 3.7 -/

section ShiftingRootsAndOrder

private lemma injOn_coalesceMap_sdiff {H : Hypergraph V} {u v : V} {e : Set V} (hu : u ∈ e) :
    Set.InjOn (coalesceMap u v) V(deleteEdgeVerts H e) := by
  intro x hx y hy heq
  have hxu : x ≠ u := fun h ↦ (deleteEdgeVerts_vertexSet H e ▸ hx).2 (h ▸ hu)
  have hyu : y ≠ u := fun h ↦ (deleteEdgeVerts_vertexSet H e ▸ hy).2 (h ▸ hu)
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact hxv.trans hyv.symm
  · rw [hxv, coalesceMap_self, coalesceMap_of_ne hyv] at heq; exact (hyu heq.symm).elim
  · rw [coalesceMap_of_ne hxv, hyv, coalesceMap_self] at heq; exact (hxu heq).elim
  · rwa [coalesceMap_of_ne hxv, coalesceMap_of_ne hyv] at heq

private noncomputable def isoImageOfInjOn' (G : Hypergraph V) (f : V → V)
    (hf : Set.InjOn f V(G)) : G.Iso (G.image f) := by
  let g : V(G) → V(G.image f) := fun x ↦ ⟨f x.1, Set.mem_image_of_mem f x.2⟩
  let eqv := Equiv.ofBijective g ⟨fun x y h ↦ Subtype.ext (hf x.2 y.2 (congrArg Subtype.val h)),
    fun ⟨_, x, hx, hxy⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have hmap : ∀ s ⊆ V(G), Hypergraph.mapSet eqv s = f '' s := fun s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, hxy⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, hxy⟩⟩
  refine Iso.ofBijectiveEdges eqv (fun e he ↦ ?_) (fun e' he' ↦ ?_)
  · rw [hmap e (G.subset_vertexSet_of_mem_edgeSet he)]; exact Set.mem_image_of_mem _ he
  · rcases he' with ⟨e, he, rfl⟩
    have hsub := G.subset_vertexSet_of_mem_edgeSet he
    rw [← hmap e hsub, Hypergraph.mapSet_symm_mapSet eqv hsub]; exact he

private lemma shiftEdge_eq_of_cond {H : Hypergraph V} {u v : V} {g : Set V}
    (huV : u ∈ V(H)) (hgv : v ∈ g) (hgu : u ∉ g) (hnot : (g \ {v}) ∪ {u} ∉ E(H)) :
    shiftEdge H u v g = (g \ {v}) ∪ {u} := by
  classical rw [shiftEdge_def]; exact ite_eq_left_iff.mpr fun h ↦ (h ⟨huV, hgv, hgu, hnot⟩).elim

private lemma coalesceMap_image_edge_mem_shift {H : Hypergraph V} {u v : V} (huV : u ∈ V(H))
    {g : Set V} (hg : g ∈ E(H)) (hgu : u ∉ g) :
    coalesceMap u v '' g ∈ E(shiftHypergraph H u v) := by
  by_cases hgv : v ∈ g
  · have himg : coalesceMap u v '' g = (g \ {v}) ∪ {u} := by
      ext x; simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ h.elim (fun ⟨hxg, hxv⟩ ↦ ⟨x, hxg, coalesceMap_of_ne hxv⟩)
        (fun hxu ↦ ⟨v, hgv, (coalesceMap_self u v).trans hxu.symm⟩)⟩
      rintro ⟨y, hyg, rfl⟩
      by_cases hyv : y = v
      · subst hyv; simp
      · rw [coalesceMap_of_ne hyv]; exact Or.inl ⟨hyg, hyv⟩
    rw [himg, mem_shiftHypergraph_edgeSet]
    by_cases hmem : (g \ {v}) ∪ {u} ∈ E(H)
    · exact ⟨(g \ {v}) ∪ {u}, hmem, shiftEdge_of_mem_left (Set.mem_union_right _ rfl)⟩
    · exact ⟨g, hg, shiftEdge_eq_of_cond huV hgv hgu hmem⟩
  · have himg : coalesceMap u v '' g = g := by
      ext x; simp only [Set.mem_image]
      refine ⟨fun ⟨y, hyg, hyx⟩ ↦ ?_,
        fun hxg ↦ ⟨x, hxg, coalesceMap_of_ne fun (h : x = v) ↦ hgv (h ▸ hxg)⟩⟩
      rw [coalesceMap_of_ne (fun (h : y = v) ↦ hgv (h ▸ hyg))] at hyx; exact hyx ▸ hyg
    rw [himg, mem_shiftHypergraph_edgeSet]; exact ⟨g, hg, shiftEdge_of_notMem_right hgv⟩

private lemma isSubhypergraph_image_deleteEdgeVerts_shift {H : Hypergraph V} {u v : V}
    (huV : u ∈ V(H)) {e : Set V} (he : e ∈ H.incEdges u) :
    ((deleteEdgeVerts H e).image (coalesceMap u v)).IsSubhypergraph (shiftHypergraph H u v) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩; rw [shiftHypergraph_vertexSet]
    by_cases hwv : w = v
    · subst hwv; simpa using huV
    · rw [coalesceMap_of_ne hwv]; exact (deleteEdgeVerts_vertexSet H e ▸ hw).1
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hgE, hdisj⟩ := mem_deleteEdgeVerts_edgeSet_iff.mp hg
    exact coalesceMap_image_edge_mem_shift huV hgE (Set.disjoint_left.mp hdisj.symm he.2)

private lemma shiftHypergraph_vertReachable_coalesceMap {H : Hypergraph V} {u : V} (v : V)
    (huV : u ∈ V(H)) {x y : V} (h : H.VertReachable x y) :
    (shiftHypergraph H u v).VertReachable (coalesceMap u v x) (coalesceMap u v y) := by
  have hmem : ∀ {z : V}, z ∈ V(H) → coalesceMap u v z ∈ V(shiftHypergraph H u v) := fun {z} hz ↦ by
    rw [shiftHypergraph_vertexSet]; by_cases hzv : z = v
    · subst hzv; simpa using huV
    · rwa [coalesceMap_of_ne hzv]
  have hrel := h.2.2; have hxV := h.1; clear h
  induction hrel with
  | refl => exact VertReachable.refl (hmem hxV)
  | @tail a b _ hadj ih =>
    obtain ⟨g, hg, ha, hb⟩ := hadj
    by_cases hgu : u ∈ g
    · have hcov : ∀ z ∈ g, coalesceMap u v z ∈ g := fun z hz ↦ by
        by_cases hzv : z = v
        · subst hzv; simpa using hgu
        · rwa [coalesceMap_of_ne hzv]
      exact ih.trans (VertReachable.of_mem_edgeSet
        (mem_shiftHypergraph_edgeSet.mpr ⟨g, hg, shiftEdge_of_mem_left hgu⟩)
        (hcov a ha) (hcov b hb))
    · exact ih.trans (VertReachable.of_mem_edgeSet (coalesceMap_image_edge_mem_shift huV hg hgu)
        (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))

/-- Non-strict bound on the largest matching root of a shifted `k`-graph (`2 ≤ k`) relative to
edge deletion and edge-vertex deletion. -/
theorem largestMatchingRoot_shiftHypergraph_ge_max {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) {u : V} (v : V) (hu : u ∈ V(H)) {e : Set V} (he : e ∈ H.incEdges u) :
    max (largestMatchingRoot k ((shiftHypergraph H u v).deleteEdge e))
        (largestMatchingRoot k (deleteEdgeVerts H e)) ≤
      largestMatchingRoot k (shiftHypergraph H u v) := by
  let S := shiftHypergraph H u v
  have hS : IsKGraph k S := hH.shiftHypergraph u v
  refine max_le (largestMatchingRoot_le_of_isSubhypergraph hk hS (S.isSubhypergraph_deleteEdge e))
    ?_
  rw [Iso.largestMatchingRoot_eq (isoImageOfInjOn' (deleteEdgeVerts H e) (coalesceMap u v)
    (injOn_coalesceMap_sdiff he.2))]
  exact largestMatchingRoot_le_of_isSubhypergraph hk hS
    (isSubhypergraph_image_deleteEdgeVerts_shift hu he)

/-- Strict bound on the largest matching root of a shifted connected `k`-graph (`2 ≤ k`) relative
to edge deletion and edge-vertex deletion. -/
theorem largestMatchingRoot_shiftHypergraph_gt_max {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) (hConn : H.IsConnected) {u v : V} (hu : u ∈ V(H)) {e : Set V}
    (he : e ∈ H.incEdges u) (hv_not : v ∉ e) :
    max (largestMatchingRoot k ((shiftHypergraph H u v).deleteEdge e))
        (largestMatchingRoot k (deleteEdgeVerts H e)) <
      largestMatchingRoot k (shiftHypergraph H u v) := by
  let S := shiftHypergraph H u v
  have hS : IsKGraph k S := hH.shiftHypergraph u v
  have huv : u ≠ v := fun h ↦ hv_not (h ▸ he.2)
  have huS : u ∈ V(S) := by simpa [S] using hu
  let C := S.componentOf u; let S₁ := S.induce C; let S₂ := S.induce (V(S) \ C)
  have hS₁ : IsKGraph k S₁ := hS.of_isSubhypergraph (S.isSubhypergraph_induce C)
  have hS₂ : IsKGraph k S₂ := hS.of_isSubhypergraph (S.isSubhypergraph_induce _)
  have hS₁_conn : S₁.IsConnected := isConnected_induce_componentOf huS
  have hsdiff_sub_C : V(H) \ {v} ⊆ C := fun w ⟨hwV, hwv⟩ ↦ by
    have hreach := shiftHypergraph_vertReachable_coalesceMap v hu (hConn.2 hu hwV)
    rw [coalesceMap_of_ne huv, coalesceMap_of_ne hwv] at hreach
    exact mem_componentOf_iff.mpr hreach
  have hES₂ : E(S₂) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf ↦ by
    have hsub_sing : f ⊆ {v} := fun x hx ↦ by
      have hxV := S₂.mem_vertexSet_of_mem_edgeSet hf hx
      by_contra hxv; exact hxV.2.2 (hsdiff_sub_C ⟨by simpa [S] using hxV.1, hxv⟩)
    have hcard := (Set.ncard_le_ncard hsub_sing (Set.finite_singleton v)).trans_eq
      (Set.ncard_singleton v)
    rw [hS₂.isUniform.ncard_eq hf] at hcard; omega
  have hlamS₂ : largestMatchingRoot k S₂ = 0 := largestMatchingRoot_eq_zero_of_edgeless' hES₂
  have hS_eq : S = unionDisjoint S₁ S₂ :=
    split_subhypergraph_component_unionDisjoint ⟨Set.Subset.rfl, Set.Subset.rfl⟩ u
  have hlamS_eq : largestMatchingRoot k S = largestMatchingRoot k S₁ := by
    rw [largestMatchingRoot_split_component (by omega) hS ⟨Set.Subset.rfl, Set.Subset.rfl⟩ u,
      hlamS₂, max_eq_left (largestMatchingRoot_nonneg k S₁)]
  have hES_eq : E(S) = E(S₁) := by
    conv_lhs => rw [hS_eq]; rw [unionDisjoint_edgeSet, hES₂, Set.union_empty]
  have heS₁ : e ∈ E(S₁) :=
    hES_eq ▸ mem_shiftHypergraph_edgeSet.mpr ⟨e, he.1, shiftEdge_of_mem_left he.2⟩
  have hdel_eq : S.deleteEdge e = unionDisjoint (S₁.deleteEdge e) S₂ := by
    ext x
    · simp only [deleteEdge_vertexSet, unionDisjoint_vertexSet]
      conv_lhs => rw [hS_eq]; rw [unionDisjoint_vertexSet]
    · simp only [mem_deleteEdge_edgeSet_iff, unionDisjoint_edgeSet, Set.mem_union, hES₂,
        Set.mem_empty_iff_false, or_false, hES_eq]
  have hlt1 : largestMatchingRoot k (S.deleteEdge e) < largestMatchingRoot k S := by
    have hmax : largestMatchingRoot k (S.deleteEdge e) =
        max (largestMatchingRoot k (S₁.deleteEdge e)) (largestMatchingRoot k S₂) := by
      rw [hdel_eq]
      exact largestMatchingRoot_unionDisjoint (by omega)
        (hS₁.of_isSubhypergraph (S₁.isSubhypergraph_deleteEdge e)) hS₂ (disjoint_induce_sdiff S C)
    rw [hmax, hlamS₂, max_eq_left (largestMatchingRoot_nonneg k _), hlamS_eq]
    exact IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph hk hS₁ hS₁_conn ⟨e, heS₁⟩
      (S₁.isSubhypergraph_deleteEdge e)
      (isProperSpanningSubhypergraph_iff.mp (isProperSpanningSubhypergraph_deleteEdge heS₁)).2
  have hlt2 : largestMatchingRoot k (deleteEdgeVerts H e) < largestMatchingRoot k S := by
    let G := (deleteEdgeVerts H e).image (coalesceMap u v)
    have hG_sub_S := isSubhypergraph_image_deleteEdgeVerts_shift (v := v) hu he
    have hVG_sub : V(G) ⊆ V(H) \ {v} := by
      rintro _ ⟨w, hw, rfl⟩; by_cases hwv : w = v
      · subst hwv; rw [coalesceMap_self]; exact ⟨hu, huv⟩
      · rw [coalesceMap_of_ne hwv]; exact ⟨(deleteEdgeVerts_vertexSet H e ▸ hw).1, hwv⟩
    have hG_sub_S₁ : G.IsSubhypergraph S₁ :=
      ⟨fun x hx ↦ ⟨hG_sub_S.1 hx, hsdiff_sub_C (hVG_sub hx)⟩, fun f hf ↦ hES_eq ▸ hG_sub_S.2 hf⟩
    obtain ⟨z, hze, hzu⟩ :=
      exists_ne_of_two_le_ncard (hH.isUniform.ncard_eq he.1 ▸ hk : 2 ≤ e.ncard) u
    have hzH := H.mem_vertexSet_of_mem_edgeSet he.1 hze
    have hz_S₁ : z ∈ V(S₁) :=
      ⟨by simpa [S] using hzH, hsdiff_sub_C ⟨hzH, fun h ↦ hv_not (h ▸ hze)⟩⟩
    have hz_notG : z ∉ V(G) := by
      rintro ⟨w, hw, hwz⟩; by_cases hwv : w = v
      · rw [hwv, coalesceMap_self] at hwz; exact hzu hwz.symm
      · rw [coalesceMap_of_ne hwv] at hwz
        exact (deleteEdgeVerts_vertexSet H e ▸ hw).2 (hwz ▸ hze)
    rw [Iso.largestMatchingRoot_eq (isoImageOfInjOn' (deleteEdgeVerts H e) (coalesceMap u v)
      (injOn_coalesceMap_sdiff he.2)), hlamS_eq]
    exact IsConnected.largestMatchingRoot_lt_of_isProperSubhypergraph hk hS₁ hS₁_conn ⟨e, heS₁⟩
      hG_sub_S₁ fun heq ↦ hz_notG (congrArg Hypergraph.vertexSet heq ▸ hz_S₁)
  exact max_lt hlt1 hlt2

private lemma swap_image_eq_sdiff_union [DecidableEq V] {u v : V} {g : Set V}
    (hu : u ∈ g) (hv : v ∉ g) : Equiv.swap u v '' g = (g \ {u}) ∪ {v} := by
  ext x; simp only [Set.mem_image, Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun ⟨hxg, hxu⟩ ↦
      ⟨x, hxg, Equiv.swap_apply_of_ne_of_ne hxu fun (h' : x = v) ↦ hv (h' ▸ hxg)⟩)
    (fun hxv ↦ ⟨u, hu, (Equiv.swap_apply_left u v).trans hxv.symm⟩)⟩
  rintro ⟨y, hyg, rfl⟩; by_cases hyu : y = u
  · exact Or.inr (by rw [hyu, Equiv.swap_apply_left])
  · rw [Equiv.swap_apply_of_ne_of_ne hyu fun (h : y = v) ↦ hv (h ▸ hyg)]; exact Or.inl ⟨hyg, hyu⟩

private lemma swap_image_eq_self [DecidableEq V] {u v : V} {g : Set V}
    (h : (u ∈ g ∧ v ∈ g) ∨ (u ∉ g ∧ v ∉ g)) : Equiv.swap u v '' g = g := by
  ext x; rw [Set.mem_image_equiv]; simp only [Equiv.symm_swap]
  by_cases hxu : x = u
  · subst hxu; rw [Equiv.swap_apply_left]; tauto
  · by_cases hxv : x = v
    · subst hxv; rw [Equiv.swap_apply_right]; tauto
    · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]

private lemma swap_sdiff_union_inv {u v : V} (huv : u ≠ v) {g : Set V}
    (hu : u ∈ g) (hv : v ∉ g) : (((g \ {u}) ∪ {v}) \ {v}) ∪ {u} = g := by
  ext x; by_cases hxu : x = u
  · subst hxu; simp [hu]
  · by_cases hxv : x = v
    · subst hxv; simp [hv, huv.symm]
    · simp [hxu, hxv]

/-- If `H` is not isomorphic to `shiftHypergraph H u v` (`u, v ∈ V(H)`), then there exists an
edge `e ∈ H.incEdges u` with `v ∉ e` and `(e \ {u}) ∪ {v} ∉ E(H)`. -/
theorem exists_unmatched_incEdge_of_not_iso_shiftHypergraph {H : Hypergraph V} {u v : V}
    (hu : u ∈ V(H)) (hv : v ∈ V(H)) (hnotiso : ¬ Nonempty (H.Iso (shiftHypergraph H u v))) :
    ∃ e ∈ H.incEdges u, v ∉ e ∧ (e \ {u}) ∪ {v} ∉ E(H) := by
  classical
  have huv : u ≠ v := fun h ↦ by
    subst h
    have hfix : ∀ g : Set V, shiftEdge H u u g = g := fun g ↦
      (em (u ∈ g)).elim shiftEdge_of_mem_left shiftEdge_of_notMem_right
    have heq : shiftHypergraph H u u = H := by
      ext x
      · simp [shiftHypergraph_vertexSet]
      · simp only [mem_shiftHypergraph_edgeSet]
        exact ⟨fun ⟨g, hg, hsg⟩ ↦ (hfix g ▸ hsg) ▸ hg, fun hx ↦ ⟨x, hx, hfix x⟩⟩
    exact hnotiso (by rw [heq]; exact ⟨Iso.refl H⟩)
  by_contra hall; push Not at hall
  let σ : V ≃ V := Equiv.swap u v
  have hmemσ : ∀ x, x ∈ V(H) → σ x ∈ V(H) := fun x hx ↦ by
    by_cases hxu : x = u
    · subst hxu; simpa [σ] using hv
    · by_cases hxv : x = v
      · subst hxv; simpa [σ] using hu
      · rwa [Equiv.swap_apply_of_ne_of_ne hxu hxv]
  let eqv : V(H) ≃ V(shiftHypergraph H u v) :=
    { toFun := fun x ↦ ⟨σ x.1, by simpa [shiftHypergraph_vertexSet] using hmemσ x.1 x.2⟩
      invFun := fun y ↦ ⟨σ y.1, hmemσ y.1 (by simpa [shiftHypergraph_vertexSet] using y.2)⟩
      left_inv := fun x ↦ Subtype.ext (Equiv.swap_apply_self u v x.1)
      right_inv := fun y ↦ Subtype.ext (Equiv.swap_apply_self u v y.1) }
  have hmap_gen : ∀ {G₁ G₂ : Hypergraph V} (e : V(G₁) ≃ V(G₂)) (_ : ∀ a, (e a).1 = σ a.1)
      {s : Set V}, s ⊆ V(G₁) → Hypergraph.mapSet e s = σ '' s := fun e he s hs ↦ Set.ext fun y ↦ by
    simp only [Hypergraph.mem_mapSet_iff, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x.1, hx, (he x).symm.trans hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨⟨x, hs hx⟩, hx, (he ⟨x, hs hx⟩).trans hxy⟩⟩
  have hswap_vu : ∀ {g : Set V}, v ∈ g → u ∉ g → σ '' g = (g \ {v}) ∪ {u} := fun hgv hgu ↦ by
    simpa [σ, Equiv.swap_comm] using swap_image_eq_sdiff_union hgv hgu
  refine hnotiso ⟨Iso.ofBijectiveEdges eqv (fun g hg ↦ ?_) (fun f hf ↦ ?_)⟩
  · rw [hmap_gen eqv (fun _ ↦ rfl) (H.subset_vertexSet_of_mem_edgeSet hg),
      mem_shiftHypergraph_edgeSet]
    by_cases hgu : u ∈ g <;> by_cases hgv : v ∈ g
    · rw [swap_image_eq_self (Or.inl ⟨hgu, hgv⟩)]; exact ⟨g, hg, shiftEdge_of_mem_left hgu⟩
    · rw [swap_image_eq_sdiff_union hgu hgv]
      refine ⟨(g \ {u}) ∪ {v}, hall g ⟨hg, hgu⟩ hgv, ?_⟩
      rw [shiftEdge_def]; split_ifs with h
      exacts [(h.2.2.2 (by rwa [swap_sdiff_union_inv huv hgu hgv])).elim, rfl]
    · rw [hswap_vu hgv hgu]
      by_cases hmem : (g \ {v}) ∪ {u} ∈ E(H)
      · exact ⟨(g \ {v}) ∪ {u}, hmem, shiftEdge_of_mem_left (Set.mem_union_right _ rfl)⟩
      · exact ⟨g, hg, shiftEdge_eq_of_cond hu hgv hgu hmem⟩
    · rw [swap_image_eq_self (Or.inr ⟨hgu, hgv⟩)]; exact ⟨g, hg, shiftEdge_of_notMem_right hgv⟩
  · rw [hmap_gen eqv.symm (fun _ ↦ rfl)
      ((shiftHypergraph H u v).subset_vertexSet_of_mem_edgeSet hf)]
    obtain ⟨g, hg, rfl⟩ := mem_shiftHypergraph_edgeSet.mp hf
    rw [shiftEdge_def]; split_ifs with h
    · rw [← hswap_vu h.2.1 h.2.2.1, ← Set.image_comp]; simpa [σ, Function.comp_def] using hg
    · by_cases hgu : u ∈ g <;> by_cases hgv : v ∈ g
      · rwa [swap_image_eq_self (Or.inl ⟨hgu, hgv⟩)]
      · rw [swap_image_eq_sdiff_union hgu hgv]; exact hall g ⟨hg, hgu⟩ hgv
      · rw [hswap_vu hgv hgu]; by_contra hnot; exact h ⟨hu, hgv, hgu, hnot⟩
      · rwa [swap_image_eq_self (Or.inr ⟨hgu, hgv⟩)]

/-- If `H` is not isomorphic to `shiftHypergraph H u v`, then there exists an edge
`f ∈ H.incEdges v` with `u ∉ f` and `(f \ {v}) ∪ {u} ∉ E(H)`. -/
theorem exists_shifted_incEdge_of_not_iso_shiftHypergraph {H : Hypergraph V} {u v : V}
    (hnotiso : ¬ Nonempty (H.Iso (shiftHypergraph H u v))) :
    ∃ f ∈ H.incEdges v, u ∉ f ∧ (f \ {v}) ∪ {u} ∉ E(H) := by
  classical
  by_contra hall; push Not at hall
  have hfix : ∀ g ∈ E(H), shiftEdge H u v g = g := fun g hg ↦ by
    rw [shiftEdge_def]; split_ifs with h
    exacts [(h.2.2.2 (hall g ⟨hg, h.2.1⟩ h.2.2.1)).elim, rfl]
  have heq : shiftHypergraph H u v = H := by
    ext x
    · simp [shiftHypergraph_vertexSet]
    · simp only [mem_shiftHypergraph_edgeSet]
      exact ⟨fun ⟨g, hg, hsg⟩ ↦ (hfix g hg ▸ hsg) ▸ hg, fun hx ↦ ⟨x, hx, hfix x hx⟩⟩
  exact hnotiso (by rw [heq]; exact ⟨Iso.refl H⟩)

/-- Non-strict shifting monotonicity in the matching polynomial order: for every finite `k`-graph
`H` (`2 ≤ k`) and `u, v ∈ V(H)`, `H ≼ 𝕊_{uv}(H)`. -/
theorem matchingLe_shiftHypergraph {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) :
    matchingLe k H (shiftHypergraph H u v) := by
  suffices ∀ n : ℕ, ∀ H : Hypergraph V, IsKGraph k H → H.size = n → u ∈ V(H) → v ∈ V(H) →
      matchingLe k H (shiftHypergraph H u v) from this H.size H hH rfl hu hv
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro H hH hsz hu hv
    by_cases hiso : Nonempty (H.Iso (shiftHypergraph H u v))
    · obtain ⟨φ⟩ := hiso; exact matchingLe_of_iso φ
    · obtain ⟨e, he, hv_not, hpartner⟩ :=
        exists_unmatched_incEdge_of_not_iso_shiftHypergraph hu hv hiso
      let S := shiftHypergraph H u v
      have hS : IsKGraph k S := hH.shiftHypergraph u v
      have heS : e ∈ E(S) := mem_shiftHypergraph_edgeSet.mpr ⟨e, he.1, shiftEdge_of_mem_left he.2⟩
      have hsz_lt : (H.deleteEdge e).size < H.size := by
        rw [size_def, size_def, deleteEdge_edgeSet]
        exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h ↦ (h he.1).2 rfl⟩ hH.finite_edgeSet
      have hih : matchingLe k (H.deleteEdge e) (S.deleteEdge e) :=
        shiftHypergraph_deleteEdge he.2 hv_not hpartner ▸
          ih _ (hsz ▸ hsz_lt) (H.deleteEdge e)
            (hH.of_isSubhypergraph (H.isSubhypergraph_deleteEdge e)) rfl hu hv
      have hspan := isSpanningSubhypergraph_deleteEdgeVerts_shiftHypergraph (H := H) (u := u)
        (v := v) he.2
      have hdelV_le := matchingLe_of_spanning_subhypergraph hk (hH.deleteEdgeVerts e)
        hspan.isSubhypergraph (isSpanningSubhypergraph_iff.mp hspan).1
      have hmax := largestMatchingRoot_shiftHypergraph_ge_max hk hH v hu he
      intro x hx
      have hrecH := congrArg (Polynomial.eval x)
        (matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts (by omega) hH he.1)
      have hrecS := congrArg (Polynomial.eval x)
        (matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts (by omega) hS heS)
      simp only [eval_sub] at hrecH hrecS
      linarith [hih x ((le_max_left _ _).trans (hmax.trans hx)),
        hdelV_le x ((le_max_right _ _).trans (hmax.trans hx))]

/-- Sharp strict shifting monotonicity in the matching polynomial order: for a connected finite
`k`-graph `H` (`2 ≤ k`), `u, v ∈ V(H)`, and an edge `e ∈ E_H(u) \ E_H(v)` with
`(e \ {u}) ∪ {v} ∉ E(H)` and `E(𝕊_{uv}(H) - e) ≠ E(H - e)`, we have `H ≺ 𝕊_{uv}(H)`. -/
theorem matchingLt_shiftHypergraph {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V} (hH : IsKGraph k H)
    (hConn : H.IsConnected) {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) {e : Set V}
    (he : e ∈ H.incEdges u) (hv_not : v ∉ e) (hpartner : (e \ {u}) ∪ {v} ∉ E(H))
    (hproper : E(deleteEdgeVerts (shiftHypergraph H u v) e) ≠ E(deleteEdgeVerts H e)) :
    matchingLt k H (shiftHypergraph H u v) := by
  let S := shiftHypergraph H u v
  have heS : e ∈ E(S) := mem_shiftHypergraph_edgeSet.mpr ⟨e, he.1, shiftEdge_of_mem_left he.2⟩
  have hdel_le : matchingLe k (H.deleteEdge e) (S.deleteEdge e) :=
    shiftHypergraph_deleteEdge he.2 hv_not hpartner ▸
      matchingLe_shiftHypergraph hk (hH.of_isSubhypergraph (H.isSubhypergraph_deleteEdge e)) hu hv
  have hspan := isSpanningSubhypergraph_deleteEdgeVerts_shiftHypergraph (H := H) (u := u) (v := v)
    he.2
  have hmax := largestMatchingRoot_shiftHypergraph_gt_max hk hH hConn hu he hv_not
  intro x hx
  have hrecH := congrArg (Polynomial.eval x)
    (matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts (by omega) hH he.1)
  have hrecS := congrArg (Polynomial.eval x)
    (matchingPoly_eq_deleteEdge_sub_deleteEdgeVerts (by omega) (hH.shiftHypergraph u v) heS)
  simp only [eval_sub] at hrecH hrecS
  linarith [hdel_le x ((le_max_left _ _).trans (hmax.le.trans hx)),
    eval_matchingPoly_gt_of_proper_spanning_subhypergraph hk (hH.deleteEdgeVerts e)
      hspan.isSubhypergraph (isSpanningSubhypergraph_iff.mp hspan).1 hproper
      ((le_max_right _ _).trans_lt (hmax.trans_le hx))]

end ShiftingRootsAndOrder

/-! ### Section 1.3: Shifting and Kelmans theorems on the largest matching root -/

section MainShiftingTheorems

/-- Non-strict shifting monotonicity of the largest matching root: for every finite `k`-graph `H`
(`2 ≤ k`) and `u, v ∈ V(H)`, `λ(H) ≤ λ(𝕊_{uv}(H))`. -/
theorem largestMatchingRoot_le_shiftHypergraph {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) :
    largestMatchingRoot k H ≤ largestMatchingRoot k (shiftHypergraph H u v) :=
  largestMatchingRoot_le_of_matchingLe hk hH (matchingLe_shiftHypergraph hk hH hu hv)

/-- Sharp strict shifting monotonicity of the largest matching root: for a connected finite
`k`-graph `H` (`2 ≤ k`), `u, v ∈ V(H)`, and an edge `e ∈ E_H(u) \ E_H(v)` with
`(e \ {u}) ∪ {v} ∉ E(H)` and `E(𝕊_{uv}(H) - e) ≠ E(H - e)`, we have `λ(H) < λ(𝕊_{uv}(H))`. -/
theorem largestMatchingRoot_lt_shiftHypergraph {k : ℕ} (hk : 2 ≤ k) {H : Hypergraph V}
    (hH : IsKGraph k H) (hConn : H.IsConnected) {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H))
    {e : Set V} (he : e ∈ H.incEdges u) (hv_not : v ∉ e) (hpartner : (e \ {u}) ∪ {v} ∉ E(H))
    (hproper : E(deleteEdgeVerts (shiftHypergraph H u v) e) ≠ E(deleteEdgeVerts H e)) :
    largestMatchingRoot k H < largestMatchingRoot k (shiftHypergraph H u v) :=
  largestMatchingRoot_lt_of_matchingLt hk hH (hH.shiftHypergraph u v)
    (matchingLt_shiftHypergraph hk hH hConn hu hv he hv_not hpartner hproper)

/-- Sharp two-edge criterion for strict increase of the largest matching root under shifting:
if `e ∈ E_H(u)` and `f ∈ E_H(v)` are disjoint and neither partner `(e \ {u}) ∪ {v}`,
`(f \ {v}) ∪ {u}` lies in `E(H)`, then `λ(H) < λ(𝕊_{uv}(H))`. -/
theorem largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges {k : ℕ} (hk : 2 ≤ k)
    {H : Hypergraph V} (hH : IsKGraph k H) (hConn : H.IsConnected) {u v : V}
    (hu : u ∈ V(H)) (hv : v ∈ V(H)) {e f : Set V} (he : e ∈ H.incEdges u)
    (hf : f ∈ H.incEdges v) (hdisj : Disjoint e f) (he_partner : (e \ {u}) ∪ {v} ∉ E(H))
    (hf_partner : (f \ {v}) ∪ {u} ∉ E(H)) :
    largestMatchingRoot k H < largestMatchingRoot k (shiftHypergraph H u v) := by
  classical
  have hv_not : v ∉ e := Set.disjoint_left.mp hdisj.symm hf.2
  have hu_not : u ∉ f := Set.disjoint_left.mp hdisj he.2
  have hf_in : f ∈ E(deleteEdgeVerts H e) := mem_deleteEdgeVerts_edgeSet_iff.mpr ⟨hf.1, hdisj.symm⟩
  have hf_not : f ∉ E(deleteEdgeVerts (shiftHypergraph H u v) e) := fun hmem ↦ by
    obtain ⟨g, _, hsg⟩ := mem_shiftHypergraph_edgeSet.mp (mem_deleteEdgeVerts_edgeSet_iff.mp hmem).1
    rw [shiftEdge_def] at hsg; split_ifs at hsg with h
    · exact hu_not (hsg ▸ Set.mem_union_right _ (Set.mem_singleton u))
    · subst hsg; exact h ⟨hu, hf.2, hu_not, hf_partner⟩
  exact largestMatchingRoot_lt_shiftHypergraph hk hH hConn hu hv he hv_not he_partner
    fun heq ↦ hf_not (heq ▸ hf_in)

/-- Strict Kelmans transformation monotonicity for connected `2`-graphs: if `G` is not isomorphic
to `shiftHypergraph G u v`, then `λ(G) < λ(𝕊_{uv}(G))`. -/
theorem kelmans_largestMatchingRoot_lt {G : Hypergraph V} (hG : IsKGraph 2 G)
    (hConn : G.IsConnected) {u v : V} (hu : u ∈ V(G)) (hv : v ∈ V(G))
    (hnotiso : ¬ Nonempty (G.Iso (shiftHypergraph G u v))) :
    largestMatchingRoot 2 G < largestMatchingRoot 2 (shiftHypergraph G u v) := by
  obtain ⟨e, he, hv_not, he_partner⟩ :=
    exists_unmatched_incEdge_of_not_iso_shiftHypergraph hu hv hnotiso
  obtain ⟨f, hf, hu_not, hf_partner⟩ := exists_shifted_incEdge_of_not_iso_shiftHypergraph hnotiso
  have huv : u ≠ v := fun h ↦ hv_not (h ▸ he.2)
  obtain ⟨x, hxe, hxu⟩ := exists_ne_of_two_le_ncard (hG.isUniform.ncard_eq he.1).ge u
  obtain ⟨y, hyf, hyv⟩ := exists_ne_of_two_le_ncard (hG.isUniform.ncard_eq hf.1).ge v
  have he_eq : e = {u, x} := eq_pair_of_isUniform_two hG.isUniform he.1 he.2 hxe hxu.symm
  have hf_eq : f = {v, y} := eq_pair_of_isUniform_two hG.isUniform hf.1 hf.2 hyf hyv.symm
  have hxv : x ≠ v := fun h ↦ hv_not (h ▸ hxe)
  have hyu : y ≠ u := fun h ↦ hu_not (h ▸ hyf)
  have hxy : x ≠ y := by
    rintro rfl
    have heq : (f \ {v}) ∪ {u} = e := by
      rw [hf_eq, he_eq]; ext z
      simp only [Set.mem_union, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨?_, fun h ↦ h.elim Or.inr fun hzx ↦ Or.inl ⟨Or.inr hzx, hzx ▸ hxv⟩⟩
      rintro (⟨rfl | rfl, hzne⟩ | rfl)
      exacts [(hzne rfl).elim, Or.inr rfl, Or.inl rfl]
    exact hf_partner (heq ▸ he.1)
  have hdisj : Disjoint e f := by
    rw [he_eq, hf_eq, Set.disjoint_left]
    rintro z (rfl | rfl) (hzv | hzy)
    exacts [huv hzv, hyu hzy.symm, hxv hzv, hxy hzy]
  exact largestMatchingRoot_lt_shiftHypergraph_of_disjoint_edges le_rfl hG hConn hu hv he hf hdisj
    he_partner hf_partner

/-- Equality characterization for the Kelmans transformation on connected `2`-graphs:
`λ(G) = λ(𝕊_{uv}(G))` if and only if `G` is isomorphic to `𝕊_{uv}(G)`. -/
theorem kelmans_largestMatchingRoot_eq_iff {G : Hypergraph V} (hG : IsKGraph 2 G)
    (hConn : G.IsConnected) {u v : V} (hu : u ∈ V(G)) (hv : v ∈ V(G)) :
    largestMatchingRoot 2 G = largestMatchingRoot 2 (shiftHypergraph G u v) ↔
      Nonempty (G.Iso (shiftHypergraph G u v)) :=
  ⟨fun heq ↦ by_contra fun hnotiso ↦ (kelmans_largestMatchingRoot_lt hG hConn hu hv hnotiso).ne heq,
    fun ⟨φ⟩ ↦ Iso.largestMatchingRoot_eq φ⟩

/-- Degree-square-sum non-isomorphism criterion for shifting: if `H` is a finite hypergraph with
distinct vertices `u, v ∈ V(H)`, an unmatched edge `e ∈ E_H(u) \ E_H(v)` with
`(e \ {u}) ∪ {v} ∉ E(H)`, and an unmatched edge `f ∈ E_H(v) \ E_H(u)` with
`(f \ {v}) ∪ {u} ∉ E(H)`, then `H` is not isomorphic to `shiftHypergraph H u v`. -/
theorem not_iso_shiftHypergraph_of_exists_unmatched_edges {H : Hypergraph V}
    (hfin : V(H).Finite) {u v : V} (hu : u ∈ V(H)) (hv : v ∈ V(H)) (huv : u ≠ v)
    (hA : ∃ e ∈ H.incEdges u, v ∉ e ∧ (e \ {u}) ∪ {v} ∉ E(H))
    (hB : ∃ f ∈ H.incEdges v, u ∉ f ∧ (f \ {v}) ∪ {u} ∉ E(H)) :
    ¬ Nonempty (H.Iso (shiftHypergraph H u v)) := by
  classical
  let S := shiftHypergraph H u v; let σ : V ≃ V := Equiv.swap u v
  have hfinE : E(H).Finite := H.finite_edgeSet_of_finite_vertexSet hfin
  let A : Set (Set V) := {e ∈ H.incEdges u | v ∉ e ∧ (e \ {u}) ∪ {v} ∉ E(H)}
  let B : Set (Set V) := {f ∈ H.incEdges v | u ∉ f ∧ (f \ {v}) ∪ {u} ∉ E(H)}
  let Mu := H.incEdges u \ A; let Mv := H.incEdges v \ B
  have hfinA : A.Finite := hfinE.subset fun _ h ↦ h.1.1
  have hfinB : B.Finite := hfinE.subset fun _ h ↦ h.1.1
  have hfinMu : Mu.Finite := hfinE.subset fun _ h ↦ h.1.1
  have hfinMv : Mv.Finite := hfinE.subset fun _ h ↦ h.1.1
  have hMu_eq_Mv : Mu.ncard = Mv.ncard := by
    have himg : (σ '' ·) '' Mu = Mv := by
      ext f; simp only [Set.mem_image, Mu, Mv, A, B, Set.mem_sdiff, Set.mem_ofPred_eq,
        mem_incEdges_iff, not_and, not_not]
      have hstep : ∀ {a b : V} {g : Set V}, a ∈ g → (b ∉ g → (g \ {a}) ∪ {b} ∈ E(H)) →
          g ∈ E(H) → (Equiv.swap a b '' g ∈ E(H) ∧ b ∈ Equiv.swap a b '' g) ∧
            (a ∉ Equiv.swap a b '' g → ((Equiv.swap a b '' g \ {b}) ∪ {a}) ∈ E(H)) := by
        intro a b g ha hpart hg
        by_cases hb : b ∈ g
        · rw [swap_image_eq_self (Or.inl ⟨ha, hb⟩)]
          exact ⟨⟨hg, hb⟩, fun h ↦ (h ha).elim⟩
        · have hab : a ≠ b := fun h ↦ hb (h ▸ ha)
          rw [swap_image_eq_sdiff_union ha hb]
          exact ⟨⟨hpart hb, Set.mem_union_right _ rfl⟩,
            fun _ ↦ by rwa [swap_sdiff_union_inv hab ha hb]⟩
      refine ⟨fun ⟨e, ⟨⟨heE, heu⟩, hpart⟩, heq⟩ ↦ ?_,
        fun ⟨⟨hfE, hfv⟩, hpart⟩ ↦ ⟨σ '' f, ?_, by rw [← Set.image_comp]; simp [σ]⟩⟩
      · have h := hstep heu (fun hve ↦ hpart ⟨heE, heu⟩ hve) heE
        exact heq ▸ ⟨h.1, fun _ ↦ h.2⟩
      · have h := hstep hfv (fun hfu ↦ hpart ⟨hfE, hfv⟩ hfu) hfE
        rw [Equiv.swap_comm] at h; exact ⟨h.1, fun _ hve ↦ h.2 hve⟩
    have hinj : Set.InjOn (σ '' ·) Mu := fun _ _ _ _ heq ↦ Set.image_injective.mpr σ.injective heq
    rw [← himg, hinj.ncard_image]
  have hdeg_Hu : H.degree u = Mu.ncard + A.ncard := by
    rw [degree_def, ← Set.sdiff_union_of_subset (fun _ (h : _ ∈ A) ↦ h.1),
      Set.ncard_union_eq Set.disjoint_sdiff_left hfinMu hfinA]
  have hdeg_Hv : H.degree v = Mu.ncard + B.ncard := by
    rw [degree_def, ← Set.sdiff_union_of_subset (fun _ (h : _ ∈ B) ↦ h.1),
      Set.ncard_union_eq Set.disjoint_sdiff_left hfinMv hfinB, hMu_eq_Mv]
  have hdeg_Su : S.degree u = Mu.ncard + A.ncard + B.ncard := by
    have heq : S.incEdges u = shiftEdge H u v '' (H.incEdges u ∪ B) := by
      ext f; simp only [S, mem_incEdges_iff, mem_shiftHypergraph_edgeSet, Set.mem_image,
        Set.mem_union, B, Set.mem_ofPred_eq]
      refine ⟨fun ⟨⟨e, heE, hse⟩, hue⟩ ↦ ⟨e, ?_, hse⟩, ?_⟩
      · subst hse; rw [shiftEdge_def] at hue; split_ifs at hue with h
        exacts [Or.inr ⟨⟨heE, h.2.1⟩, h.2.2.1, h.2.2.2⟩, Or.inl ⟨heE, hue⟩]
      · rintro ⟨e, (⟨heE, hue⟩ | ⟨⟨heE, hve⟩, hfu, hpart⟩), rfl⟩
        · exact ⟨⟨e, heE, rfl⟩, by rw [shiftEdge_of_mem_left hue]; exact hue⟩
        · exact ⟨⟨e, heE, rfl⟩, by
            rw [shiftEdge_eq_of_cond hu hve hfu hpart]; exact Set.mem_union_right _ rfl⟩
    have hd : Disjoint (H.incEdges u) B := Set.disjoint_left.mpr fun _ h₁ h₂ ↦ h₂.2.1 h₁.2
    have hsubE : H.incEdges u ∪ B ⊆ E(H) := Set.union_subset (fun _ h ↦ h.1) (fun _ h ↦ h.1.1)
    rw [degree_def, heq, ((injOn_shiftEdge H u v).mono hsubE).ncard_image,
      Set.ncard_union_eq hd (H.finite_incEdges hfin u) hfinB, ← degree_def, hdeg_Hu]
  have hdeg_Sv : S.degree v = Mu.ncard := by
    have heq : S.incEdges v = shiftEdge H u v '' Mv := by
      ext f; simp only [S, mem_incEdges_iff, mem_shiftHypergraph_edgeSet, Set.mem_image, Mv, B,
        Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not]
      refine ⟨fun ⟨⟨e, heE, hse⟩, hve⟩ ↦ ⟨e, ?_, hse⟩, ?_⟩
      · subst hse; rw [shiftEdge_def] at hve; split_ifs at hve with h
        · exact (hve.elim (fun h' ↦ h'.2 rfl) (fun h' ↦ huv h'.symm)).elim
        · exact ⟨⟨heE, hve⟩, fun _ heu ↦ by by_contra hnot; exact h ⟨hu, hve, heu, hnot⟩⟩
      · rintro ⟨e, ⟨⟨heE, hve⟩, hpart⟩, rfl⟩; refine ⟨⟨e, heE, rfl⟩, ?_⟩
        rw [shiftEdge_def]; split_ifs with h
        exacts [(h.2.2.2 (hpart ⟨heE, hve⟩ h.2.2.1)).elim, hve]
    have hsubE : Mv ⊆ E(H) := fun _ h ↦ h.1.1
    rw [degree_def, heq, ((injOn_shiftEdge H u v).mono hsubE).ncard_image, hMu_eq_Mv]
  have hdeg_other : ∀ x, x ≠ u → x ≠ v → S.degree x = H.degree x := fun x hxu hxv ↦ by
    have heq : S.incEdges x = shiftEdge H u v '' H.incEdges x := by
      ext f; simp only [S, mem_incEdges_iff, mem_shiftHypergraph_edgeSet, Set.mem_image]
      refine ⟨fun ⟨⟨e, heE, hse⟩, hxf⟩ ↦ ⟨e, ⟨heE, ?_⟩, hse⟩,
        fun ⟨e, ⟨heE, hxe⟩, hse⟩ ↦ ⟨⟨e, heE, hse⟩, ?_⟩⟩
      · subst hse; rw [shiftEdge_def] at hxf; split_ifs at hxf
        exacts [hxf.elim And.left fun h ↦ (hxu h).elim, hxf]
      · subst hse; rw [shiftEdge_def]; split_ifs; exacts [Or.inl ⟨hxe, hxv⟩, hxe]
    rw [degree_def, degree_def, heq,
      ((injOn_shiftEdge H u v).mono (fun _ (h : _ ∈ H.incEdges x) ↦ h.1)).ncard_image]
  rintro ⟨φ⟩
  let V₀ := hfin.toFinset
  have hsum_eq : ∑ x ∈ V₀, (H.degree x) ^ 2 = ∑ x ∈ V₀, (S.degree x) ^ 2 := by
    refine Finset.sum_bij (fun x hx ↦ (φ.toEquiv ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩).1)
      (fun x hx ↦ (Set.Finite.mem_toFinset _).mpr
        (by simpa [S] using (φ.toEquiv ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩).2))
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext heq)))
      (fun y hy ↦ ⟨(φ.toEquiv.symm ⟨y, by simpa [S] using (Set.Finite.mem_toFinset _).mp hy⟩).1,
        (Set.Finite.mem_toFinset _).mpr
          (φ.toEquiv.symm ⟨y, by simpa [S] using (Set.Finite.mem_toFinset _).mp hy⟩).2,
        congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)⟩)
      fun x hx ↦ congrArg (· ^ 2) (Iso.degree_eq φ ⟨x, (Set.Finite.mem_toFinset _).mp hx⟩).symm
  have hsplit : ∀ f : V → ℕ, ∑ x ∈ V₀, f x = f u + f v + ∑ x ∈ (V₀.erase u).erase v, f x :=
    fun f ↦ by
      rw [← Finset.add_sum_erase _ _ ((Set.Finite.mem_toFinset _).mpr hu),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨huv.symm, (Set.Finite.mem_toFinset _).mpr hv⟩), add_assoc]
  have hrest : ∑ x ∈ (V₀.erase u).erase v, (H.degree x) ^ 2 =
      ∑ x ∈ (V₀.erase u).erase v, (S.degree x) ^ 2 := Finset.sum_congr rfl fun x hx ↦ by
    rw [hdeg_other x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1]
  rw [hsplit (fun x ↦ (H.degree x) ^ 2), hsplit (fun x ↦ (S.degree x) ^ 2), hrest,
    hdeg_Hu, hdeg_Hv, hdeg_Su, hdeg_Sv] at hsum_eq
  have hprod_pos : 0 < A.ncard * B.ncard :=
    Nat.mul_pos ((Set.ncard_pos hfinA).mpr hA) ((Set.ncard_pos hfinB).mpr hB)
  have hdiff : (Mu.ncard + A.ncard + B.ncard) ^ 2 + Mu.ncard ^ 2 =
      (Mu.ncard + A.ncard) ^ 2 + (Mu.ncard + B.ncard) ^ 2 + 2 * (A.ncard * B.ncard) := by ring
  omega

end MainShiftingTheorems

end Papers.arxiv_2605_14882
