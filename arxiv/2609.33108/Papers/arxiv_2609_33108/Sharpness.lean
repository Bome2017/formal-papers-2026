module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: You Lu, Jingru Zhao, Li Zhang, "Vizing's
   theorem for signed multigraphs", arXiv:2609.33108, https://arxiv.org/abs/2609.33108. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33108.MainTheorem

/-!
# Sharpness Family and Intended-Domain Non-Vacuity Witnesses

This module formalizes:

1. **The infinite `K₅^{(m)}` sharpness family (Section 1)**:
   For every multiplicity `m ≥ 1`, let `k5Multigraph m` be the loopless multigraph on `Fin 5`
   obtained from `K₅` by replacing each of the `10` unordered pairs `{u, v}` (`u < v`) with `m`
   parallel edges, and let `k5MultiSigned m` assign `.pos` to the single edge `((0, 1), 0)` and
   `.neg` to all remaining `10m - 1` edges:
   * `k5MultiSigned_pos_and_neg`: `k5MultiSigned m` contains both positive (`1`) and negative
     (`10m - 1`) edges.
   * `k5Multigraph_maxIncidenceCount` and `k5Multigraph_maxMultiplicity`:
     `Δ(k5Multigraph m) = 4m` and `μ(k5Multigraph m) = m`.
   * `chromaticIndex_k5MultiSigned`: `χ'(k5MultiSigned m) = 5m = Δ + μ`, proved via the paper's
     exact negative-matching double-counting lower bound (`10m - 1 ≤ 2k`) combined with
     `vizing_signed_multigraph`.
   * `chromaticIndex_allNeg_eq_chromaticNumber_lineGraph`: for any all-negative finite loopless
     signed multigraph, `(chromaticIndex Sg : ℕ∞) = Sg.graph.lineGraph.chromaticNumber`.

2. **Intended-domain non-vacuity witnesses**:
   Concrete signed multigraphs with parallel edges of both signs simultaneously inhabiting the
   hypotheses of `independent_maxDegree_coloring`, `extension_corollary`, `extension_lemma_one`,
   and `extension_lemma_two`.
-/

@[expose] public section

open Finset Set
open scoped Graph

namespace Papers.arxiv_2609_33108

/-! ### All-negative chromatic index identity -/

section AllNegChromaticIndex

/-- On any finite all-negative signed multigraph `Sg`, the signed chromatic index
`chromaticIndex Sg` coincides with `Sg.graph.lineGraph.chromaticNumber` in `ℕ∞`. -/
theorem chromaticIndex_allNeg_eq_chromaticNumber_lineGraph {α β : Type*}
    (Sg : SignedGraph α β) [Sg.graph.Loopless] [Finite V(Sg.graph)] [Finite E(Sg.graph)]
    (hall : ∀ e ∈ E(Sg.graph), Sg.sign e = .neg) :
    (chromaticIndex Sg : ℕ∞) = Sg.graph.lineGraph.chromaticNumber := by
  have hne_set : {k : ℕ | ∃ γ, IsSignedEdgeColoring Sg k γ}.Nonempty := by
    obtain ⟨γ, hγ⟩ := even_bound_coloring Sg
    exact ⟨ceilEvenBound Sg.graph, γ, hγ.coloring⟩
  obtain ⟨γ_min, hγ_min⟩ := exists_isSignedEdgeColoring_chromaticIndex hne_set
  have hc_min : Sg.graph.lineGraph.Colorable (chromaticIndex Sg) :=
    (exists_isSignedEdgeColoring_iff_nonempty_edgeColoring_of_all_neg Sg hall
      (chromaticIndex Sg)).mp ⟨γ_min, hγ_min⟩
  refine le_antisymm ?_ hc_min.chromaticNumber_le
  have _ : Fintype E(Sg.graph) := Fintype.ofFinite E(Sg.graph)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = Sg.graph.lineGraph.chromaticNumber :=
    ENat.ne_top_iff_exists.mp (ne_of_lt (lt_of_le_of_lt Sg.graph.lineGraph.chromaticNumber_le_card
      (ENat.natCast_lt_top _)))
  rw [← hn]
  have hcol_n : Sg.graph.lineGraph.Colorable n := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, ← hn]
  obtain ⟨γ_n, hγ_n⟩ :=
    (exists_isSignedEdgeColoring_iff_nonempty_edgeColoring_of_all_neg Sg hall n).mpr hcol_n
  exact Nat.cast_le.mpr (chromaticIndex_le_of_isSignedEdgeColoring hγ_n)

end AllNegChromaticIndex

/-! ### Sharpness family `K₅^{(m)}` with one positive edge and `10m - 1` negative edges -/

section SharpnessK5

/-- Edge index type for `K₅^{(m)}`: an ordered pair `(u, v)` in `Fin 5 × Fin 5` with `u < v`
together with a parallel-edge copy index `i : Fin m`. -/
abbrev K5Edge (m : ℕ) : Type := {p : Fin 5 × Fin 5 // p.1 < p.2} × Fin m

/-- The multigraph `K₅^{(m)}` on `Fin 5` obtained from `K₅` by replacing each edge with `m`
parallel edges. -/
def k5Multigraph (m : ℕ) : Graph (Fin 5) (K5Edge m) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y := (x = e.1.1.1 ∧ y = e.1.1.2) ∨ (x = e.1.1.2 ∧ y = e.1.1.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    exact ⟨e.1.1.1, e.1.1.2, Or.inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem k5Multigraph_vertexSet (m : ℕ) : V(k5Multigraph m) = Set.univ := (rfl)

@[simp]
theorem k5Multigraph_edgeSet (m : ℕ) : E(k5Multigraph m) = Set.univ := (rfl)

@[simp]
theorem k5Multigraph_isLink (m : ℕ) (e : K5Edge m) (x y : Fin 5) :
    (k5Multigraph m).IsLink e x y ↔
      (x = e.1.1.1 ∧ y = e.1.1.2) ∨ (x = e.1.1.2 ∧ y = e.1.1.1) := (Iff.rfl)

theorem k5Multigraph_inc (m : ℕ) (e : K5Edge m) (x : Fin 5) :
    (k5Multigraph m).Inc e x ↔ x = e.1.1.1 ∨ x = e.1.1.2 := by
  constructor
  · rintro ⟨y, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨e.1.1.2, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨e.1.1.1, Or.inr ⟨rfl, rfl⟩⟩

private instance instLooplessK5Multigraph (m : ℕ) : (k5Multigraph m).Loopless where
  not_isLoopAt e x h := by
    have hlt := e.1.2
    rcases h with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> omega

/-- The signed multigraph `Σ_m = (K₅^{(m)}, σ)` from Section 1 (`m ≥ 1`), with exactly one
positive edge `((0, 1), 0)` and `10m - 1` negative edges. -/
def k5MultiSigned (m : ℕ) : SignedGraph (Fin 5) (K5Edge m) where
  graph := k5Multigraph m
  sign e := if e.1.1 = ((0 : Fin 5), (1 : Fin 5)) ∧ e.2.val = 0 then .pos else .neg

@[simp]
theorem k5MultiSigned_graph (m : ℕ) : (k5MultiSigned m).graph = k5Multigraph m := (rfl)

private instance instLooplessK5MultiSigned (m : ℕ) : (k5MultiSigned m).graph.Loopless :=
  instLooplessK5Multigraph m

private lemma card_k5Pairs : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide

private lemma card_k5Pairs_inc (x : Fin 5) :
    (Finset.univ.filter fun p : {p : Fin 5 × Fin 5 // p.1 < p.2} ↦
      x = p.1.1 ∨ x = p.1.2).card = 4 := by
  fin_cases x <;> decide

/-- `k5MultiSigned m` (`m ≥ 1`) has `1` positive edge and `10m - 1` negative edges; in particular,
both positive and negative edges are present whenever `m ≥ 1`. -/
theorem k5MultiSigned_pos_and_neg {m : ℕ} (hm : 1 ≤ m) :
    (k5MultiSigned m).posEdgeSet.ncard = 1 ∧
      (k5MultiSigned m).negEdgeSet.ncard = 10 * m - 1 := by
  have hp0 : ((0 : Fin 5), (1 : Fin 5)).1 < ((0 : Fin 5), (1 : Fin 5)).2 := by decide
  let e_pos : K5Edge m := (⟨(0, 1), hp0⟩, ⟨0, by omega⟩)
  have hpos_eq : (k5MultiSigned m).posEdgeSet = {e_pos} := by
    ext e
    simp only [SignedGraph.mem_posEdgeSet_iff, k5MultiSigned, k5Multigraph_edgeSet,
      Set.mem_univ, true_and, Set.mem_singleton_iff]
    split_ifs with h
    · simp only [true_iff]
      rcases e with ⟨⟨p, hp⟩, ⟨i, hi⟩⟩
      rcases h with ⟨hp_eq, hi_eq⟩
      subst hp_eq
      subst hi_eq
      rfl
    · simp only [false_iff]
      rintro rfl
      exact h ⟨rfl, rfl⟩
  have hneg_eq : (k5MultiSigned m).negEdgeSet = Set.univ \ {e_pos} := by
    ext e
    simp only [SignedGraph.mem_negEdgeSet_iff, k5MultiSigned, k5Multigraph_edgeSet,
      Set.mem_univ, true_and, Set.mem_sdiff, Set.mem_singleton_iff]
    split_ifs with h
    · simp only [false_iff, not_not]
      rcases e with ⟨⟨p, hp⟩, ⟨i, hi⟩⟩
      rcases h with ⟨hp_eq, hi_eq⟩
      subst hp_eq
      subst hi_eq
      rfl
    · simp only [true_iff]
      rintro rfl
      exact h ⟨rfl, rfl⟩
  have huniv : (Set.univ : Set (K5Edge m)).ncard = 10 * m := by
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, card_k5Pairs, Fintype.card_fin]
  refine ⟨by rw [hpos_eq, Set.ncard_singleton], ?_⟩
  rw [hneg_eq, Set.ncard_sdiff (Set.subset_univ {e_pos}) (Set.toFinite _),
    huniv, Set.ncard_singleton]

/-- Every vertex of `k5Multigraph m` has degree `4 * m`. -/
theorem k5Multigraph_incidenceCount (m : ℕ) (x : Fin 5) :
    (k5Multigraph m).incidenceCount x = 4 * m := by
  rw [Graph.incidenceCount_def]
  have hEq : (k5Multigraph m).incidenceSet x =
      (↑((Finset.univ.filter fun p : {p : Fin 5 × Fin 5 // p.1 < p.2} ↦
          x = p.1.1 ∨ x = p.1.2) ×ˢ (Finset.univ : Finset (Fin m))) : Set (K5Edge m)) := by
    ext ⟨p, i⟩
    simp [Graph.mem_incidenceSet, k5Multigraph_inc]
  rw [hEq, Set.ncard_coe_finset, Finset.card_product, card_k5Pairs_inc x, Finset.card_fin]

/-- `Δ(k5Multigraph m) = 4 * m`. -/
theorem k5Multigraph_maxIncidenceCount (m : ℕ) :
    (k5Multigraph m).maxIncidenceCount = 4 * m := by
  refine le_antisymm ?_ ?_
  · rw [(k5Multigraph m).maxIncidenceCount_le_iff]
    intro x _
    exact (k5Multigraph_incidenceCount m x).le
  · have h := (k5Multigraph m).incidenceCount_le_maxIncidenceCount 0
    rwa [k5Multigraph_incidenceCount] at h

/-- Every distinct pair of vertices in `k5Multigraph m` has multiplicity `m`. -/
theorem k5Multigraph_edgeMultiplicity {m : ℕ} {x y : Fin 5} (hxy : x ≠ y) :
    (k5Multigraph m).edgeMultiplicity x y = m := by
  wlog hlt : x < y generalizing x y
  · rw [Graph.edgeMultiplicity_symm]
    exact this hxy.symm (lt_of_le_of_ne (not_lt.mp hlt) hxy.symm)
  rw [Graph.edgeMultiplicity_def]
  let p₀ : {p : Fin 5 × Fin 5 // p.1 < p.2} := ⟨(x, y), hlt⟩
  have hEq : (k5Multigraph m).linkEdgeSet x y =
      (↑(({p₀} : Finset _) ×ˢ (Finset.univ : Finset (Fin m))) : Set (K5Edge m)) := by
    ext ⟨⟨⟨a, b⟩, hab⟩, i⟩
    simp only [Graph.mem_linkEdgeSet_iff, k5Multigraph_isLink, Finset.coe_product,
      Finset.coe_singleton, Finset.coe_univ, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ,
      and_true, Subtype.mk.injEq, Prod.mk.injEq, p₀]
    constructor
    · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
      · exact ⟨hx.symm, hy.symm⟩
      · exfalso
        exact lt_asymm hlt (hx ▸ hy ▸ hab)
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨rfl, rfl⟩
  rw [hEq, Set.ncard_coe_finset, Finset.card_product, Finset.card_singleton, Finset.card_fin,
    one_mul]

/-- `μ(k5Multigraph m) = m`. -/
theorem k5Multigraph_maxMultiplicity (m : ℕ) :
    (k5Multigraph m).maxMultiplicity = m := by
  refine le_antisymm ?_ ?_
  · rw [(k5Multigraph m).maxMultiplicity_le_iff]
    intro x _ y _
    by_cases hxy : x = y
    · subst hxy
      rw [(k5Multigraph m).edgeMultiplicity_self_eq_zero]
      exact Nat.zero_le m
    · exact (k5Multigraph_edgeMultiplicity hxy).le
  · have h := (k5Multigraph m).edgeMultiplicity_le_maxMultiplicity 0 1
    rwa [k5Multigraph_edgeMultiplicity (by decide)] at h

/-- Any matching on a loopless multigraph over `Fin 5` has at most `2` edges (`2 * |M| ≤ 5`). -/
private lemma card_matching_fin5_le_two {β : Type*} {G : Graph (Fin 5) β}
    {S : Finset E(G)} (hM : G.IsMatching (S : Set E(G))) :
    S.card ≤ 2 := by
  classical
  have hsum : ∑ v : Fin 5, (S.filter fun e ↦ G.Inc e.1 v).card =
      ∑ e ∈ S, (Finset.univ.filter fun v : Fin 5 ↦ G.Inc e.1 v).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have h_le_one : ∀ v : Fin 5, (S.filter fun e ↦ G.Inc e.1 v).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.mpr fun e₁ he₁ e₂ he₂ ↦ ?_
    rw [Finset.mem_filter] at he₁ he₂
    exact hM.eq_of_inc he₁.1 he₂.1 he₁.2 he₂.2
  have h_eq_two : ∀ e ∈ S, (Finset.univ.filter fun v : Fin 5 ↦ G.Inc e.1 v).card = 2 := by
    intro e heS
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hxy_ne : x ≠ y := fun heq ↦ by
      subst heq
      exact hM.not_isLoopAt heS x hxy
    have hfilt : (Finset.univ.filter fun v : Fin 5 ↦ G.Inc e.1 v) = {x, y} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun hv ↦ by obtain ⟨z, hvz⟩ := hv; exact Graph.IsLink.left_eq_or_eq hvz hxy,
        fun hv ↦ hv.elim (fun h ↦ h ▸ hxy.inc_left) (fun h ↦ h ▸ hxy.inc_right)⟩
    rw [hfilt, Finset.card_pair hxy_ne]
  have h_lhs : ∑ v : Fin 5, (S.filter fun e ↦ G.Inc e.1 v).card ≤ 5 := by
    calc ∑ v : Fin 5, (S.filter fun e ↦ G.Inc e.1 v).card
        ≤ ∑ _v : Fin 5, 1 := Finset.sum_le_sum fun v _ ↦ h_le_one v
      _ = 5 := by simp
  have h_rhs : ∑ e ∈ S, (Finset.univ.filter fun v : Fin 5 ↦ G.Inc e.1 v).card = 2 * S.card := by
    rw [Finset.sum_congr rfl h_eq_two, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Sharpness theorem (Section 1): for every `m ≥ 1`, the signed multigraph `k5MultiSigned m`
(which has both positive and negative edges, `Δ = 4m`, and `μ = m`) has exact chromatic index
`χ'(k5MultiSigned m) = 5m = Δ + μ`. -/
theorem chromaticIndex_k5MultiSigned {m : ℕ} (hm : 1 ≤ m) :
    chromaticIndex (k5MultiSigned m) = 5 * m := by
  have h_upper : chromaticIndex (k5MultiSigned m) ≤ 5 * m := by
    have hv := vizing_signed_multigraph (k5MultiSigned m)
    rw [k5MultiSigned_graph, k5Multigraph_maxIncidenceCount, k5Multigraph_maxMultiplicity] at hv
    omega
  refine le_antisymm h_upper ?_
  have hne_set : {k : ℕ | ∃ γ, IsSignedEdgeColoring (k5MultiSigned m) k γ}.Nonempty := by
    obtain ⟨γ, hγ⟩ := even_bound_coloring (k5MultiSigned m)
    exact ⟨ceilEvenBound (k5MultiSigned m).graph, γ, hγ.coloring⟩
  obtain ⟨γ, hγ⟩ := exists_isSignedEdgeColoring_chromaticIndex hne_set
  set k := chromaticIndex (k5MultiSigned m)
  classical
  let negFin : Finset E((k5MultiSigned m).graph) :=
    Finset.univ.filter fun e ↦ (k5MultiSigned m).sign e.1 = .neg
  have hneg_card : negFin.card = 10 * m - 1 := by
    have hneg_ncard := (k5MultiSigned_pos_and_neg hm).2
    rw [← hneg_ncard, ← Set.ncard_coe_finset]
    have hbij : ((Subtype.val '' (negFin : Set E((k5MultiSigned m).graph)))).ncard =
        (negFin : Set E((k5MultiSigned m).graph)).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    rw [← hbij]
    congr 1
    ext e
    simp [negFin, SignedGraph.mem_negEdgeSet_iff]
  have hconst : ∀ e ∈ negFin, ∀ x y : Fin 5,
      (k5Multigraph m).Inc e.1 x → (k5Multigraph m).Inc e.1 y → γ e.1 x = γ e.1 y := by
    intro e he x y hx hy
    have hsgn : (k5MultiSigned m).sign e.1 = .neg := (Finset.mem_filter.mp he).2
    obtain ⟨z, hlx⟩ := hx
    obtain ⟨w, hly⟩ := hy
    have hrel := hγ.sign_compat hlx
    rw [hsgn, signToInt_neg] at hrel
    simp only [neg_neg, one_mul] at hrel
    rcases Graph.IsLink.left_eq_or_eq hly hlx with rfl | rfl
    · rfl
    · exact hrel
  let negCol : E((k5MultiSigned m).graph) → ℤ := fun e ↦ γ e.1 e.1.1.1.1
  have hmem_col : ∀ e ∈ negFin, negCol e ∈ colorSet k := by
    intro e _
    exact hγ.mem_colorSet ((k5Multigraph_inc m e.1 e.1.1.1.1).mpr (Or.inl rfl))
  have hfiber_le : ∀ c ∈ colorSet k, (negFin.filter fun e ↦ negCol e = c).card ≤ 2 := by
    intro c _
    refine card_matching_fin5_le_two (Graph.isMatching_def.mpr ⟨?_, ?_⟩)
    · intro e _ x hloop
      exact (instLooplessK5Multigraph m).not_isLoopAt e.1 x hloop
    · intro e₁ he₁ e₂ he₂ hne x ⟨hx₁, hx₂⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
      have hc₁ : γ e₁.1 x = c :=
        (hconst e₁ he₁.1 e₁.1.1.1.1 x
          ((k5Multigraph_inc m e₁.1 _).mpr (Or.inl rfl)) hx₁).symm.trans he₁.2
      have hc₂ : γ e₂.1 x = c :=
        (hconst e₂ he₂.1 e₂.1.1.1.1 x
          ((k5Multigraph_inc m e₂.1 _).mpr (Or.inl rfl)) hx₂).symm.trans he₂.2
      exact hne (Subtype.ext (hγ.inj_at_vertex hx₁ hx₂ (hc₁.trans hc₂.symm)))
  have hsum_fib := Finset.card_eq_sum_card_fiberwise (f := negCol) (s := negFin)
    (t := colorSet k) hmem_col
  have h2k : negFin.card ≤ 2 * k := by
    calc negFin.card
        = ∑ c ∈ colorSet k, (negFin.filter fun e ↦ negCol e = c).card := hsum_fib
      _ ≤ ∑ _c ∈ colorSet k, 2 := Finset.sum_le_sum hfiber_le
      _ = 2 * k := by rw [Finset.sum_const, card_colorSet, smul_eq_mul, mul_comm]
  rw [hneg_card] at h2k
  omega

end SharpnessK5

/-! ### Non-vacuity witnesses on concrete parallel-edge signed multigraphs -/

section NonVacuity

/-- A loopless 3-vertex signed multigraph with parallel edges of opposite signs on `{0, 1}` and a
third edge on `{0, 2}`:
* `e = 0`: positive edge between `0` and `1`
* `e = 1`: negative parallel edge between `0` and `1`
* `e = 2`: positive edge between `0` and `2`

Here `d(0) = 3 = Δ`, `d(1) = 2`, `d(2) = 1`, `V_Δ = {0}` (an independent set), and `μ = 2`, so
`Δ + μ = 5` is odd and `Δ + μ - 1 = 4` is even. -/
def parallelStarGraph : Graph (Fin 3) (Fin 3) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e x y :=
    if e.val < 2 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
    else (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)
  isLink_symm _ _ := ⟨fun _ _ h ↦ by
    split_ifs at h ⊢ <;> tauto⟩
  eq_or_eq_of_isLink_of_isLink e _ _ _ _ h₁ h₂ := by
    split_ifs at h₁ h₂ <;> omega
  edge_mem_iff_exists_isLink e := by
    simp only [Set.mem_univ, true_iff]
    by_cases h : e.val < 2
    · exact ⟨0, 1, by simp [h]⟩
    · exact ⟨0, 2, by simp [h]⟩
  left_mem_of_isLink _ _ _ _ := Set.mem_univ _

@[simp]
theorem parallelStarGraph_isLink (e x y : Fin 3) :
    parallelStarGraph.IsLink e x y ↔
      (if e.val < 2 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
       else (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)) := (Iff.rfl)

private instance instLooplessParallelStarGraph : parallelStarGraph.Loopless where
  not_isLoopAt e x h := by
    have hl : parallelStarGraph.IsLink e x x := h
    rw [parallelStarGraph_isLink] at hl
    split_ifs at hl <;> omega

/-- Mixed-sign signature on `parallelStarGraph`: edge `1` is negative and edges `0, 2` are
positive. -/
def parallelStarSigned : SignedGraph (Fin 3) (Fin 3) where
  graph := parallelStarGraph
  sign e := if e = 1 then .neg else .pos

@[simp]
theorem parallelStarSigned_graph : parallelStarSigned.graph = parallelStarGraph := (rfl)

private instance instLooplessParallelStarSigned : parallelStarSigned.graph.Loopless :=
  instLooplessParallelStarGraph

private lemma parallelStarGraph_inc (e x : Fin 3) :
    parallelStarGraph.Inc e x ↔
      (if e.val < 2 then x = 0 ∨ x = 1 else x = 0 ∨ x = 2) := by
  constructor
  · rintro ⟨y, hl⟩
    rw [parallelStarGraph_isLink] at hl
    split_ifs at hl ⊢ <;> omega
  · intro hx
    fin_cases e <;> fin_cases x <;> simp at hx
    · exact ⟨1, parallelStarGraph_isLink _ _ _ |>.mpr (by decide)⟩
    · exact ⟨0, parallelStarGraph_isLink _ _ _ |>.mpr (by decide)⟩
    · exact ⟨1, parallelStarGraph_isLink _ _ _ |>.mpr (by decide)⟩
    · exact ⟨0, parallelStarGraph_isLink _ _ _ |>.mpr (by decide)⟩
    · exact ⟨2, parallelStarGraph_isLink _ _ _ |>.mpr (by decide)⟩
    · exact ⟨0, parallelStarGraph_isLink _ _ _ |>.mpr (by decide)⟩

private lemma parallelStarGraph_incidenceCount (x : Fin 3) :
    parallelStarGraph.incidenceCount x = if x = 0 then 3 else if x = 1 then 2 else 1 := by
  rw [Graph.incidenceCount_def]
  have hEq : parallelStarGraph.incidenceSet x =
      (↑(Finset.univ.filter fun e : Fin 3 ↦
        if e.val < 2 then x = 0 ∨ x = 1 else x = 0 ∨ x = 2) : Set (Fin 3)) := by
    ext e
    simp [Graph.mem_incidenceSet, parallelStarGraph_inc]
  rw [hEq, Set.ncard_coe_finset]
  fin_cases x <;> decide

private lemma parallelStarGraph_maxIncidenceCount :
    parallelStarGraph.maxIncidenceCount = 3 := by
  refine le_antisymm ?_ ?_
  · rw [parallelStarGraph.maxIncidenceCount_le_iff]
    intro x _
    rw [parallelStarGraph_incidenceCount]
    fin_cases x <;> decide
  · have h := parallelStarGraph.incidenceCount_le_maxIncidenceCount 0
    rwa [parallelStarGraph_incidenceCount] at h

private lemma parallelStarGraph_edgeMultiplicity (x y : Fin 3) :
    parallelStarGraph.edgeMultiplicity x y ≤ 2 := by
  rw [Graph.edgeMultiplicity_def]
  have hEq : parallelStarGraph.linkEdgeSet x y =
      (↑(Finset.univ.filter fun e : Fin 3 ↦
        if e.val < 2 then (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
        else (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)) : Set (Fin 3)) := by
    ext e
    simp [Graph.mem_linkEdgeSet_iff]
  rw [hEq, Set.ncard_coe_finset]
  fin_cases x <;> fin_cases y <;> decide

private lemma parallelStarGraph_maxMultiplicity :
    parallelStarGraph.maxMultiplicity = 2 := by
  refine le_antisymm ?_ ?_
  · rw [parallelStarGraph.maxMultiplicity_le_iff]
    intro x _ y _
    exact parallelStarGraph_edgeMultiplicity x y
  · have h := parallelStarGraph.edgeMultiplicity_le_maxMultiplicity 0 1
    have h01 : parallelStarGraph.edgeMultiplicity 0 1 = 2 := by
      rw [Graph.edgeMultiplicity_def]
      have hEq : parallelStarGraph.linkEdgeSet 0 1 = ({0, 1} : Finset (Fin 3)) := by
        ext e
        fin_cases e <;> simp [Graph.mem_linkEdgeSet_iff]
      rw [hEq, Set.ncard_coe_finset]
      decide
    rwa [h01] at h

/-- Non-vacuity witness for `independent_maxDegree_coloring`:
`parallelStarSigned` is a mixed-sign multigraph with parallel edges (`Δ = 3`, `μ = 2`,
`V_Δ = {0}` independent, `Δ + μ - 1 = 4` even) satisfying all hypotheses of Lemma 3.2 and
admitting a zero-free `4`-edge-coloring. -/
theorem witness_independent_maxDegree_coloring :
    E(parallelStarSigned.graph).Nonempty ∧
      IsIndependentVertexSet parallelStarSigned.graph
        (maxDegreeVertices parallelStarSigned.graph) ∧
      Even (parallelStarSigned.graph.maxIncidenceCount +
        parallelStarSigned.graph.maxMultiplicity - 1) ∧
      ∃ γ, IsZeroFreeSignedEdgeColoring parallelStarSigned 4 γ := by
  have hne : E(parallelStarSigned.graph).Nonempty := ⟨0, Set.mem_univ 0⟩
  have hindep : IsIndependentVertexSet parallelStarSigned.graph
      (maxDegreeVertices parallelStarSigned.graph) := by
    rw [isIndependentVertexSet_def]
    intro e x y hl hx hy
    have hx0 : x = 0 := by
      have hdeg := (mem_maxDegreeVertices_iff.mp hx).2
      rw [parallelStarSigned_graph, parallelStarGraph_incidenceCount,
        parallelStarGraph_maxIncidenceCount] at hdeg
      fin_cases x <;> simp at hdeg ⊢
    have hy0 : y = 0 := by
      have hdeg := (mem_maxDegreeVertices_iff.mp hy).2
      rw [parallelStarSigned_graph, parallelStarGraph_incidenceCount,
        parallelStarGraph_maxIncidenceCount] at hdeg
      fin_cases y <;> simp at hdeg ⊢
    subst hx0
    subst hy0
    exact instLooplessParallelStarGraph.not_isLoopAt e 0 hl
  have hsum : parallelStarSigned.graph.maxIncidenceCount +
      parallelStarSigned.graph.maxMultiplicity - 1 = 4 := by
    rw [parallelStarSigned_graph, parallelStarGraph_maxIncidenceCount,
      parallelStarGraph_maxMultiplicity]
  have heven : Even (parallelStarSigned.graph.maxIncidenceCount +
      parallelStarSigned.graph.maxMultiplicity - 1) := by
    rw [hsum]; exact ⟨2, rfl⟩
  obtain ⟨γ, hγ⟩ := independent_maxDegree_coloring parallelStarSigned hne hindep heven
  rw [hsum] at hγ
  exact ⟨hne, hindep, heven, γ, hγ⟩

/-- Non-vacuity witness for `extension_corollary`,
`extension_lemma_two`, and `extension_lemma_one` on the
mixed-sign multigraph `parallelStarSigned` with `e₀ = 0` (`0` linked to `1`) and `k = 4`:
all local degree bounds and neighborhood missing-color conditions hold simultaneously and yield a
zero-free `4`-edge-coloring of `parallelStarSigned`. -/
theorem witness_extension_lemmas :
    parallelStarSigned.graph.IsLink 0 0 1 ∧
      parallelStarSigned.graph.incidenceCount 0 ≤ 4 ∧
      (∀ v, parallelStarSigned.graph.Adj 0 v →
        parallelStarSigned.graph.incidenceCount v +
          parallelStarSigned.graph.edgeMultiplicity 0 v ≤ 4) ∧
      ∃ γ, IsZeroFreeSignedEdgeColoring parallelStarSigned 4 γ := by
  have hlink : parallelStarSigned.graph.IsLink 0 0 1 := by
    simp [parallelStarSigned]
  have hdeg0 : parallelStarSigned.graph.incidenceCount 0 ≤ 4 := by
    rw [parallelStarSigned_graph, parallelStarGraph_incidenceCount]
    decide
  have hnbhd : ∀ v, parallelStarSigned.graph.Adj 0 v →
      parallelStarSigned.graph.incidenceCount v +
        parallelStarSigned.graph.edgeMultiplicity 0 v ≤ 4 := by
    intro v ⟨e, hl⟩
    rw [parallelStarSigned_graph]
    have hv_ne : v ≠ 0 := fun h ↦ by
      subst h
      exact instLooplessParallelStarGraph.not_isLoopAt e 0 hl
    rw [parallelStarGraph_incidenceCount]
    fin_cases v
    · exact (hv_ne rfl).elim
    · have hc : (if (1 : Fin 3) = 0 then 3 else if (1 : Fin 3) = 1 then 2 else 1) = 2 := by
        decide
      have hμ := parallelStarGraph_edgeMultiplicity 0 1
      change (if (1 : Fin 3) = 0 then 3 else if (1 : Fin 3) = 1 then 2 else 1) +
        parallelStarGraph.edgeMultiplicity 0 1 ≤ 4
      rw [hc]
      omega
    · have hc : (if (2 : Fin 3) = 0 then 3 else if (2 : Fin 3) = 1 then 2 else 1) = 1 := by
        decide
      have hμ := parallelStarGraph_edgeMultiplicity 0 2
      change (if (2 : Fin 3) = 0 then 3 else if (2 : Fin 3) = 1 then 2 else 1) +
        parallelStarGraph.edgeMultiplicity 0 2 ≤ 4
      rw [hc]
      omega
  obtain ⟨γ_full, hγ_full⟩ := witness_independent_maxDegree_coloring.2.2.2
  have hcol₀ : ∃ γ₀, IsZeroFreeSignedEdgeColoring (parallelStarSigned.deleteEdges {0}) 4 γ₀ :=
    ⟨γ_full, hγ_full.deleteEdges {0}⟩
  exact ⟨hlink, hdeg0, hnbhd,
    extension_corollary (by decide) ⟨2, rfl⟩ hlink hcol₀ hdeg0 hnbhd⟩

end NonVacuity

end Papers.arxiv_2609_33108
