module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Yang, "On the maximal anti-Ramsey
   problem of Burr, Erdős, Graham, and Sós for $P_4$", arXiv:2607.05896 (v1),
   https://arxiv.org/abs/2607.05896v1. Original paper copyright (c) 2026 Zixuan Yang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.Ramsey.AntiRamsey
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dense-Core Definitions, Induced-Matching Characterization, and Dense-Core Edge Lower Bound

This module formalizes the graph-theoretic setup, problem formulation, dense-core vertex extraction,
and Claim 1 edge-count lower bound from Sections 1 and 2 of Zixuan Yang, *On the maximal anti-Ramsey
problem of Burr, Erdős, Graham, and Sós for $P_4$* (`arXiv:2607.05896v1`):

1. **Induced-matching characterization and `P₃` counterexample**: sharp equivalence between
   `SimpleGraph.IsInducedMatching` and `SimpleGraph.IsMatchingSet` whose induced subgraph on
   `SimpleGraph.matchingSupport` recovers `M`, together with the `pathGraph 3` counterexample
   showing that requiring `M` to be a matching cannot be omitted from the prose phrasing in
   Section 1 (lines 145–149).
2. **Burr–Erdős–Graham–Sós quadratic lower-bound regime**:
   `Papers.arxiv_2607_05896.HasQuadraticP4AntiRamseyBound` formalizing the exponent-`ε` quadratic
   lower-bound property for `χ_S(n, n.choose 2 - ⌊n ^ (2 - ε)⌋₊, P₄)`.
3. **Dense-core vertex sets and induced subgraph (`\label{lem:dense-core}` setup)**:
   `denseCoreBadSet` (`B = {v | 8 √n < d_H(v)}`), `denseCoreVerts` (`U = V \ B`), and
   `denseCoreGraph` (`F = G[U]`), together with complement-degree identities and `\overline{F} =
   H[U]`.
4. **Dense-core vertex and edge lower bounds**: `|B| < n / 4`,
   `|U| > 3 n / 4`, `|E(F)| ≥ (|U|).choose 2 - |E(H)|`, and `|E(F)| > n ^ 2 / 4` for `1089 ≤ n`.

## Main declarations

- **Induced-matching characterization & counterexample**:
  `Papers.arxiv_2607_05896.isInducedMatching_iff_isMatchingSet_and_induce`,
  `Papers.arxiv_2607_05896.pathGraph_three_induce_not_matching_counterexample`.
- **Burr–Erdős–Graham–Sós problem predicate**:
  `Papers.arxiv_2607_05896.HasQuadraticP4AntiRamseyBound`,
  `Papers.arxiv_2607_05896.hasQuadraticP4AntiRamseyBound_def`,
  `Papers.arxiv_2607_05896.hasQuadraticP4AntiRamseyBound_iff`.
- **Dense-core vertex sets and induced subgraph**:
  `Papers.arxiv_2607_05896.denseCoreBadSet`, `Papers.arxiv_2607_05896.denseCoreBadSet_def`,
  `Papers.arxiv_2607_05896.mem_denseCoreBadSet_iff`, `Papers.arxiv_2607_05896.denseCoreVerts`,
  `Papers.arxiv_2607_05896.denseCoreVerts_def`,
  `Papers.arxiv_2607_05896.mem_denseCoreVerts_iff`, `Papers.arxiv_2607_05896.denseCoreGraph`,
  `Papers.arxiv_2607_05896.denseCoreGraph_def`, `Papers.arxiv_2607_05896.denseCoreGraph_adj`,
  `Papers.arxiv_2607_05896.compl_denseCoreGraph_eq_induce_compl`,
  `Papers.arxiv_2607_05896.instFintypeDenseCoreVerts`,
  `Papers.arxiv_2607_05896.instDecidableRelDenseCoreGraphAdj`.
- **Dense-core size bounds**:
  `Papers.arxiv_2607_05896.ncard_denseCoreBadSet_lt_div_four`,
  `Papers.arxiv_2607_05896.three_mul_div_four_lt_ncard_denseCoreVerts`,
  `Papers.arxiv_2607_05896.ncard_denseCoreVerts_choose_two_sub_le_ncard_edgeSet_denseCoreGraph`,
  `Papers.arxiv_2607_05896.sq_div_four_lt_ncard_edgeSet_denseCoreGraph`.

## Source correspondence

Corresponds to `p4_quadratic_lower_bound.tex` (`arXiv:2607.05896v1`):
- Section 1, lines 145–149 (matching and induced-matching definitions):
  `Papers.arxiv_2607_05896.isInducedMatching_iff_isMatchingSet_and_induce`,
  `Papers.arxiv_2607_05896.pathGraph_three_induce_not_matching_counterexample`.
- Section 1, `\label{prob:1.3}` (lines 186–189):
  `Papers.arxiv_2607_05896.HasQuadraticP4AntiRamseyBound`.
- Section 2, `\label{lem:dense-core}` setup (lines 220–223) and `\overline{F} = H[U]` (line 250):
  `Papers.arxiv_2607_05896.denseCoreBadSet`, `Papers.arxiv_2607_05896.denseCoreVerts`,
  `Papers.arxiv_2607_05896.denseCoreGraph`,
  `Papers.arxiv_2607_05896.compl_denseCoreGraph_eq_induce_compl`.
- Section 2, `\label{c4}` and `\label{eq1}` (Claim 1, lines 235–266):
  `Papers.arxiv_2607_05896.ncard_denseCoreBadSet_lt_div_four`,
  `Papers.arxiv_2607_05896.three_mul_div_four_lt_ncard_denseCoreVerts`,
  `Papers.arxiv_2607_05896.ncard_denseCoreVerts_choose_two_sub_le_ncard_edgeSet_denseCoreGraph`,
  `Papers.arxiv_2607_05896.sq_div_four_lt_ncard_edgeSet_denseCoreGraph`.

## Formalization Notes

In Section 1 (lines 146–149 of `p4_quadratic_lower_bound.tex`, `arXiv:2607.05896v1`), the prose
defines an induced matching on an arbitrary edge set `M ⊆ E(G)` by requiring `E(G[V(M)]) = M` and
immediately concludes "In particular, no two edges of `M` are adjacent". Without requiring `M` to be
a matching (`SimpleGraph.IsMatchingSet`), `M = E(P₃)` on `P₃` satisfies `E(P₃[V(M)]) = M` yet has
two adjacent edges sharing vertex `1` (`pathGraph_three_induce_not_matching_counterexample`); adding
`G.IsMatchingSet M` recovers the standard definition used throughout Section 2
(`isInducedMatching_iff_isMatchingSet_and_induce`). See `README.md#formalization-notes`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2607_05896

/-! ### 1. Induced-Matching Characterization and Burr–Erdős–Graham–Sós Regime Predicate -/

section IntroDefinitions

/-- Repaired induced-subgraph characterization of `SimpleGraph.IsInducedMatching`: an edge set `M`
is an induced matching of `G` if and only if `M` is a matching (`G.IsMatchingSet M`) and the induced
subgraph `G.induce (matchingSupport M)` has edge set mapping back onto `M`. -/
theorem isInducedMatching_iff_isMatchingSet_and_induce {V : Type*} {G : SimpleGraph V}
    {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔
      G.IsMatchingSet M ∧
        Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet = M := by
  rw [isInducedMatching_iff_induce_matchingSupport, isMatchingSet_iff, and_assoc]
  rfl

/-- Counterexample on `pathGraph 3` showing that in Section 1 (lines 146–149), requiring
`E(G[V(M)]) = M` on an edge set `M ⊆ E(G)` without requiring `M` to be a matching does not prevent
two distinct edges of `M` from sharing an endpoint: `M = (pathGraph 3).edgeSet` satisfies
`M ⊆ (pathGraph 3).edgeSet` and `Sym2.map Subtype.val '' ((pathGraph 3).induce (matchingSupport
M)).edgeSet = M`, yet `{0, 1}` and `{1, 2}` share vertex `1`, so `M` is neither a matching nor an
induced matching. -/
theorem pathGraph_three_induce_not_matching_counterexample :
    let G := pathGraph 3
    let M := G.edgeSet
    M ⊆ G.edgeSet ∧
      Sym2.map Subtype.val '' (G.induce (matchingSupport M)).edgeSet = M ∧
      (∃ e₁ ∈ M, ∃ e₂ ∈ M, e₁ ≠ e₂ ∧ ¬ Disjoint (e₁ : Set (Fin 3)) (e₂ : Set (Fin 3))) ∧
      ¬ G.IsMatchingSet M ∧
      ¬ G.IsInducedMatching M := by
  obtain ⟨hsub, himg, hnotIM⟩ := not_isInducedMatching_edgeSet_pathGraph_three
  refine ⟨hsub, himg, ?_, ?_, hnotIM⟩
  · refine ⟨s(0, 1), by decide, s(1, 2), by decide, by decide, ?_⟩
    rw [Set.not_disjoint_iff]
    exact ⟨1, Sym2.mem_mk_right 0 1, Sym2.mem_mk_left 1 2⟩
  · intro hM
    exact hnotIM (isInducedMatching_iff_isMatchingSet_and_induce.mpr ⟨hM, himg⟩)

/-- The quadratic lower-bound property at exponent `ε : ℝ` from Problem 1 of
Burr, Erdős, Graham, and Sós for `P₄`: there exist `c > 0` and `n₀ : ℕ` such that for all `n ≥ n₀`,
`χ_S(n, n.choose 2 - ⌊n ^ (2 - ε)⌋₊, P₄) > c * n ^ 2`. -/
def HasQuadraticP4AntiRamseyBound (ε : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
    c * (n : ℝ) ^ 2 <
      (maxAntiRamseyNumber n (n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊) (pathGraph 4) : ℝ)

lemma hasQuadraticP4AntiRamseyBound_def (ε : ℝ) :
    HasQuadraticP4AntiRamseyBound ε =
      (∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        c * (n : ℝ) ^ 2 <
          (maxAntiRamseyNumber n (n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊) (pathGraph 4) : ℝ)) := by
  rfl

@[simp, grind =]
theorem hasQuadraticP4AntiRamseyBound_iff {ε : ℝ} :
    HasQuadraticP4AntiRamseyBound ε ↔
      ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ ⦃n : ℕ⦄, n₀ ≤ n →
        c * (n : ℝ) ^ 2 <
          (maxAntiRamseyNumber n (n.choose 2 - ⌊(n : ℝ) ^ (2 - ε)⌋₊) (pathGraph 4) : ℝ) := by
  rfl

end IntroDefinitions

/-! ### 2. Dense-Core Vertex Sets and Induced Subgraph -/

section DenseCoreDefs

/-- The high-complement-degree vertex set `B = {v : V | 8 √n < d_{Gᶜ}(v)}` of a finite simple graph
`G` on `V`, where `n = Fintype.card V` and `d_{Gᶜ}(v) = (Gᶜ.neighborSet v).ncard`. -/
def denseCoreBadSet {V : Type*} [Fintype V] (G : SimpleGraph V) : Set V :=
  {v : V | 8 * Real.sqrt (Fintype.card V : ℝ) < (Gᶜ.neighborSet v).ncard}

lemma denseCoreBadSet_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    denseCoreBadSet G =
      {v : V | 8 * Real.sqrt (Fintype.card V : ℝ) < (Gᶜ.neighborSet v).ncard} := by
  rfl

@[simp, grind =]
theorem mem_denseCoreBadSet_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ denseCoreBadSet G ↔
      8 * Real.sqrt (Fintype.card V : ℝ) < ((Gᶜ.neighborSet v).ncard : ℝ) := by
  rfl

/-- The dense-core vertex set `U = V \ B` consisting of vertices whose complement degree in `Gᶜ` is
at most `8 √n`. -/
def denseCoreVerts {V : Type*} [Fintype V] (G : SimpleGraph V) : Set V :=
  (denseCoreBadSet G)ᶜ

lemma denseCoreVerts_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    denseCoreVerts G = (denseCoreBadSet G)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_denseCoreVerts_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V} :
    v ∈ denseCoreVerts G ↔
      ((Gᶜ.neighborSet v).ncard : ℝ) ≤ 8 * Real.sqrt (Fintype.card V : ℝ) := by
  rw [denseCoreVerts_def, Set.mem_compl_iff, mem_denseCoreBadSet_iff, not_lt]

/-- The dense-core induced subgraph `F = G[U]` on `denseCoreVerts G`. -/
def denseCoreGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : SimpleGraph (denseCoreVerts G) :=
  G.induce (denseCoreVerts G)

lemma denseCoreGraph_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    denseCoreGraph G = G.induce (denseCoreVerts G) := by
  rfl

@[simp, grind =]
theorem denseCoreGraph_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {u v : denseCoreVerts G} :
    (denseCoreGraph G).Adj u v ↔ G.Adj u.1 v.1 := by
  rfl

/-- The complement of the dense-core subgraph `denseCoreGraph G` coincides with the subgraph of
`Gᶜ` induced on `denseCoreVerts G` (`\overline{F} = H[U]`). -/
theorem compl_denseCoreGraph_eq_induce_compl {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (denseCoreGraph G)ᶜ = Gᶜ.induce (denseCoreVerts G) := by
  ext u v
  simp [compl_adj, Subtype.ext_iff]

/-- Finite-type instance on the dense-core vertex subtype `denseCoreVerts G`. -/
noncomputable instance instFintypeDenseCoreVerts {V : Type*} [Fintype V] (G : SimpleGraph V) :
    Fintype (denseCoreVerts G) :=
  Fintype.ofFinite (denseCoreVerts G)

/-- Decidable adjacency instance on `denseCoreGraph G` inherited from `G`. -/
instance instDecidableRelDenseCoreGraphAdj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : DecidableRel (denseCoreGraph G).Adj :=
  fun u v ↦ by
    rw [denseCoreGraph_adj]
    exact inferInstance

end DenseCoreDefs

/-! ### 3. Dense-Core Vertex and Edge Lower Bounds -/

section DenseCoreSize

private lemma rpow_three_div_two_eq_mul_sqrt {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp
  · rw [(by norm_num : ((3 : ℝ) / 2) = 1 + 1 / 2), Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma cast_choose_two (d : ℕ) : (d.choose 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  rcases d with _ | k
  · simp
  · have h2 : 2 * (k + 1).choose 2 = (k + 1) * k := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (k + 1)).two_dvd
    have h2r : (2 : ℝ) * ((k + 1).choose 2 : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r ⊢
    linarith

private lemma sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet {W : Type*} [Fintype W]
    (H : SimpleGraph W) :
    ∑ w : W, (H.neighborSet w).ncard = 2 * H.edgeSet.ncard := by
  classical
  have hdeg : ∀ w : W, (H.neighborSet w).ncard = H.degree w := fun w ↦ H.ncard_neighborSet w
  have hedge : H.edgeSet.ncard = #H.edgeFinset := by
    rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  simp_rw [hdeg, hedge]
  exact H.sum_degrees_eq_twice_card_edges

private lemma ncard_edgeSet_induce_le {V : Type*} [Finite V] (H : SimpleGraph V) (s : Set V) :
    (H.induce s).edgeSet.ncard ≤ H.edgeSet.ncard := by
  refine Set.ncard_le_ncard_of_injOn (Sym2.map Subtype.val) ?_
    (Sym2.map.injective Subtype.coe_injective).injOn
  intro e he
  induction e using Sym2.ind with
  | _ u v => exact he

private lemma ncard_edgeSet_add_ncard_edgeSet_compl {W : Type*} [Fintype W] (H : SimpleGraph W) :
    H.edgeSet.ncard + Hᶜ.edgeSet.ncard = (Fintype.card W).choose 2 := by
  classical
  have hunion : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph W).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [mem_union, mem_edgeFinset, mem_edgeSet, compl_adj, top_adj]
      exact ⟨fun h ↦ h.elim H.ne_of_adj And.left,
        fun hne ↦ if h : H.Adj u v then .inl h else .inr ⟨hne, h⟩⟩
  rw [← H.coe_edgeFinset, ← Hᶜ.coe_edgeFinset, Set.ncard_coe_finset, Set.ncard_coe_finset,
    ← Finset.card_union_of_disjoint (disjoint_edgeFinset.mpr disjoint_compl_right),
    hunion, card_edgeFinset_top_eq_card_choose_two]

/-- If `1 ≤ Fintype.card V` and `Gᶜ` has at most `n ^ (3 / 2)` edges, then the
high-complement-degree set `denseCoreBadSet G` has strictly fewer than `n / 4` vertices. -/
theorem ncard_denseCoreBadSet_lt_div_four {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 1 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    ((denseCoreBadSet G).ncard : ℝ) < (Fintype.card V : ℝ) / 4 := by
  classical
  have hn1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by linarith)
  rcases (denseCoreBadSet G).eq_empty_or_nonempty with hB | hB
  · rw [hB, Set.ncard_empty]
    push_cast
    linarith
  · let B : Finset V := (denseCoreBadSet G).toFinset
    have hB_ne : B.Nonempty := by
      obtain ⟨v, hv⟩ := hB
      exact ⟨v, Set.mem_toFinset.mpr hv⟩
    have hB_card : ((denseCoreBadSet G).ncard : ℝ) = (#B : ℝ) := by
      rw [Set.ncard_eq_toFinset_card']
    have hlt_sum : ∑ _v ∈ B, (8 * Real.sqrt n) < ∑ v ∈ B, ((Gᶜ.neighborSet v).ncard : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty hB_ne fun v hv ↦ ?_
      exact mem_denseCoreBadSet_iff.mp (Set.mem_toFinset.mp hv)
    have hsub_sum : ∑ v ∈ B, ((Gᶜ.neighborSet v).ncard : ℝ) ≤
        ∑ v : V, ((Gᶜ.neighborSet v).ncard : ℝ) :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hhand : (∑ v : V, ((Gᶜ.neighborSet v).ncard : ℝ)) = 2 * (Gᶜ.edgeSet.ncard : ℝ) := by
      exact_mod_cast sum_ncard_neighborSet_eq_two_mul_ncard_edgeSet Gᶜ
    have hpow : n ^ ((3 : ℝ) / 2) = n * Real.sqrt n :=
      rpow_three_div_two_eq_mul_sqrt (by positivity)
    rw [Finset.sum_const, nsmul_eq_mul, ← hB_card] at hlt_sum
    have hcomb : ((denseCoreBadSet G).ncard : ℝ) * (8 * Real.sqrt n) < 2 * n * Real.sqrt n := by
      linarith
    nlinarith

/-- If `1 ≤ Fintype.card V` and `Gᶜ` has at most `n ^ (3 / 2)` edges, then the dense core
`denseCoreVerts G` contains strictly more than `3 n / 4` vertices. -/
theorem three_mul_div_four_lt_ncard_denseCoreVerts {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 1 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    3 * (Fintype.card V : ℝ) / 4 < ((denseCoreVerts G).ncard : ℝ) := by
  have hbad := ncard_denseCoreBadSet_lt_div_four hn hH
  have hpart : (denseCoreBadSet G).ncard + (denseCoreVerts G).ncard = Fintype.card V := by
    rw [denseCoreVerts_def, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]
  have hpart_r :
      ((denseCoreBadSet G).ncard : ℝ) + ((denseCoreVerts G).ncard : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast hpart
  linarith

/-- Inequality `\label{eq1}`: the number of edges in the dense-core subgraph `denseCoreGraph G` is
at least `(|U|).choose 2 - |E(Gᶜ)|`. -/
theorem ncard_denseCoreVerts_choose_two_sub_le_ncard_edgeSet_denseCoreGraph {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    (((denseCoreVerts G).ncard).choose 2 : ℝ) - (Gᶜ.edgeSet.ncard : ℝ) ≤
      ((denseCoreGraph G).edgeSet.ncard : ℝ) := by
  have hsum := ncard_edgeSet_add_ncard_edgeSet_compl (denseCoreGraph G)
  rw [Set.fintypeCard_eq_ncard] at hsum
  have hle : (denseCoreGraph G)ᶜ.edgeSet.ncard ≤ Gᶜ.edgeSet.ncard := by
    rw [compl_denseCoreGraph_eq_induce_compl]
    exact ncard_edgeSet_induce_le Gᶜ (denseCoreVerts G)
  have hsum_r : ((denseCoreGraph G).edgeSet.ncard : ℝ) +
      ((denseCoreGraph G)ᶜ.edgeSet.ncard : ℝ) = (((denseCoreVerts G).ncard).choose 2 : ℝ) := by
    exact_mod_cast hsum
  have hle_r : (((denseCoreGraph G)ᶜ.edgeSet.ncard : ℝ)) ≤ (Gᶜ.edgeSet.ncard : ℝ) := by
    exact_mod_cast hle
  linarith

/-- Claim 1: for `1089 ≤ Fintype.card V` and `|E(Gᶜ)| ≤ n ^ (3 / 2)`, the dense-core
subgraph `denseCoreGraph G` has strictly more than `n ^ 2 / 4` edges. -/
theorem sq_div_four_lt_ncard_edgeSet_denseCoreGraph {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 1089 ≤ Fintype.card V)
    (hH : (Gᶜ.edgeSet.ncard : ℝ) ≤ (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) :
    (Fintype.card V : ℝ) ^ 2 / 4 < ((denseCoreGraph G).edgeSet.ncard : ℝ) := by
  have hn_r : (1089 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  set n : ℝ := (Fintype.card V : ℝ)
  set u : ℝ := ((denseCoreVerts G).ncard : ℝ)
  have hu : 3 * n / 4 < u := three_mul_div_four_lt_ncard_denseCoreVerts (by omega) hH
  have hedge := ncard_denseCoreVerts_choose_two_sub_le_ncard_edgeSet_denseCoreGraph G
  rw [cast_choose_two] at hedge
  have hchoose_gt : 9 * n ^ 2 / 32 - 3 * n / 8 < u * (u - 1) / 2 := by
    have hdiff : u * (u - 1) / 2 - (9 * n ^ 2 / 32 - 3 * n / 8) =
        (u - 3 * n / 4) * (u + 3 * n / 4 - 1) / 2 := by ring
    have hpos : 0 < (u - 3 * n / 4) * (u + 3 * n / 4 - 1) / 2 := by nlinarith
    linarith
  set s : ℝ := Real.sqrt n
  have hs33 : 33 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hs_sq : s ^ 2 = n := Real.sq_sqrt (by linarith)
  have hpow : n ^ ((3 : ℝ) / 2) = s ^ 3 := by
    have hmul : n ^ ((3 : ℝ) / 2) = n * s := rpow_three_div_two_eq_mul_sqrt (by linarith)
    rw [hmul, ← hs_sq]
    ring
  have htail : 0 ≤ n ^ 2 / 32 - n ^ ((3 : ℝ) / 2) - 3 * n / 8 := by
    have hfac : n ^ 2 / 32 - n ^ ((3 : ℝ) / 2) - 3 * n / 8 =
        s ^ 2 * ((s - 33) * (s + 1) + 21) / 32 := by
      rw [hpow, ← hs_sq]
      ring
    rw [hfac]
    nlinarith
  linarith

end DenseCoreSize

end Papers.arxiv_2607_05896
