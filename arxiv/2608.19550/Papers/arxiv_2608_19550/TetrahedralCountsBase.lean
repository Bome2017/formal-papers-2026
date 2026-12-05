module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Geertrui Van de Voorde, Ferdinando Zullo,
   "Weak arcs and applications to the DNA-based storage access problem", arXiv:2608.19550 (v1),
   https://arxiv.org/abs/2608.19550. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19550.TetrahedralFormulas

/-!
# Shared Subspace Counts, Plane and Line Parametrizations for Tetrahedral Multisets

This module collects the foundational subset, subspace, point, plane, and line counting
infrastructure for `weightedQuasiArcMultiset` in $\mathrm{PG}(3, F)$ for Van de Voorde and Zullo
(`arXiv:2608.19550v1`), including the $s = 1, 2$ non-spanning counts
$\beta_{P_0}(\mathscr{G}, 1) = 9a$ and $\beta_{P_0}(\mathscr{G}, 2) = 3a(12a - 1)$, point sums
avoiding $P_0$, the affine parametrization `planeOfVec` of all $q^3$ planes avoiding $P_0$, and
the Schubert-cell parametrization `finsum_lines_eq_sum_cells` of all lines avoiding $P_0$,
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2608_19550.multisetSubspaceCount_weightedQuasiArcMultiset`,
  `Papers.arxiv_2608_19550.fundamentalPoint_mem_span_weightedQuasiArcMultiset`,
  `Papers.arxiv_2608_19550.multisetSubspaceCount_joinLine_fundamentalPoint`: subspace
  multiplicity decomposition and vertex-span properties of `weightedQuasiArcMultiset a S`.
* `Papers.arxiv_2608_19550.betaCount_one_weightedQuasiArcMultiset`,
  `Papers.arxiv_2608_19550.betaCount_two_weightedQuasiArcMultiset`,
  `Papers.arxiv_2608_19550.finsum_points_weightedQuasiArcMultiset`: non-spanning $s = 1, 2$
  counts and point-multiplicity sum avoiding $P_0$.
* `Papers.arxiv_2608_19550.planeOfVec`,
  `Papers.arxiv_2608_19550.finrank_and_notMem_planeOfVec`,
  `Papers.arxiv_2608_19550.finsum_planes_eq_sum_planeOfVec`: affine coordinate parametrization of
  projective planes in $\mathrm{PG}(3, F)$ avoiding $P_0$.
* `Papers.arxiv_2608_19550.sum_univ_zero_add_units`,
  `Papers.arxiv_2608_19550.lineSpan`,
  `Papers.arxiv_2608_19550.cell3Equiv`,
  `Papers.arxiv_2608_19550.cell2Equiv`,
  `Papers.arxiv_2608_19550.cell1Equiv`,
  `Papers.arxiv_2608_19550.finsum_lines_eq_sum_cells`,
  `Papers.arxiv_2608_19550.card_cell3_one`,
  `Papers.arxiv_2608_19550.card_cell2_one`,
  `Papers.arxiv_2608_19550.card_cell1_one`: Schubert-cell decomposition and chart
  parametrization of projective lines in $\mathrm{PG}(3, F)$ avoiding $P_0$.

## Source correspondence

Citing `arxivversion19Aug.tex` (`arXiv:2608.19550v1`):
Sections 4.1 and 4.2, non-spanning counts
$\beta_{P_0}(\mathscr{G}, 1)$, $\beta_{P_0}(\mathscr{G}, 2)$, point sum, plane parametrization,
and line Schubert-cell parametrization.
-/

public section

namespace Papers.arxiv_2608_19550

/-! ### Shared Subset and Subspace Counts for Balanced Tetrahedral Multisets -/

section SharedSubspaceCounts

/-- Decomposition of `multisetSubspaceCount (weightedQuasiArcMultiset a S) W` into fundamental-point
multiplicities and non-fundamental points of $S$ in $W$. -/
theorem multisetSubspaceCount_weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F]
    (a : ℕ) (S : Set (PG 3 F)) (W : Projectivization.Subspace F (Fin 4 → F)) :
    multisetSubspaceCount (weightedQuasiArcMultiset a S) W =
      a * Set.ncard {i : Fin 4 | fundamentalPoint 3 F i ∈ W} +
        Set.ncard ((W : Set (PG 3 F)) ∩ (S \ Set.range (fundamentalPoint 3 F))) := by
  classical
  rw [multisetSubspaceCount_def, weightedQuasiArcMultiset_def, Multiset.filter_add,
    Multiset.filter_nsmul, Multiset.card_add, Multiset.card_nsmul,
    supportStratum_three_one_eq_map, Finset.map_val, Multiset.filter_map, Multiset.card_map]
  congr 1
  · congr 1; rw [← Finset.filter_val, Finset.card_val, ← Set.ncard_coe_finset]
    congr 1; ext i; simp
  · rw [← Finset.filter_val, Finset.card_val, ← Set.ncard_coe_finset]
    congr 1; ext Q; rw [Finset.mem_coe]
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff, SetLike.mem_coe]
    exact and_comm

/-- When $a \ge 1$, every standard fundamental point $P_i$ lies in the projective span of
`weightedQuasiArcMultiset a S`. -/
theorem fundamentalPoint_mem_span_weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F]
    {a : ℕ} (ha : 1 ≤ a) (S : Set (PG 3 F)) (i : Fin 4) :
    fundamentalPoint 3 F i ∈
      Projectivization.Subspace.span {Q | Q ∈ weightedQuasiArcMultiset a S} := by
  classical
  refine Projectivization.Subspace.subset_span _ ?_
  rw [Set.mem_ofPred_eq, ← Multiset.count_pos, count_weightedQuasiArcMultiset_fundamentalPoint]
  omega

/-- For any edge-balanced subset $S$ of parameter $a$,
$\beta_{P_0}(\mathrm{weightedQuasiArcMultiset}\, a\, S, 1) = 9a$. -/
theorem betaCount_one_weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) :
    betaCount (fundamentalPoint 3 F 0) (weightedQuasiArcMultiset a S) 1 = 9 * a := by
  classical
  rw [betaCount_one, card_weightedQuasiArcMultiset_of_balanced hB,
    count_weightedQuasiArcMultiset_fundamentalPoint]
  omega

/-- Projective span of a pair $\{p, q\}$ coincides with `Projectivization.joinLine p q`. -/
theorem span_pair_eq_joinLine {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (p q : Projectivization F V) :
    Projectivization.Subspace.span ({p, q} : Set (Projectivization F V)) =
      Projectivization.joinLine p q := by
  apply le_antisymm
  · rw [Projectivization.Subspace.span_le_subspace_iff, Set.pair_subset_iff]
    exact ⟨Projectivization.mem_joinLine_left p q, Projectivization.mem_joinLine_right p q⟩
  · rw [Projectivization.joinLine_le_iff]
    exact ⟨Projectivization.Subspace.subset_span _ (Or.inl rfl),
      Projectivization.Subspace.subset_span _ (Or.inr rfl)⟩

/-- Any two distinct points $p \ne q$ lying on `joinLine r s` ($r \ne s$) span `joinLine r s`. -/
theorem joinLine_eq_of_mem_ne {F : Type*} [Field F] {p q r s : PG 3 F}
    (hpq : p ≠ q) (hrs : r ≠ s) (hp : p ∈ Projectivization.joinLine r s)
    (hq : q ∈ Projectivization.joinLine r s) :
    Projectivization.joinLine p q = Projectivization.joinLine r s :=
  Projectivization.Subspace.submodule.injective
    (Submodule.eq_of_le_of_finrank_eq
      (Projectivization.Subspace.submodule.monotone (Projectivization.joinLine_le_iff.mpr ⟨hp, hq⟩))
      (((Projectivization.finrank_submodule_joinLine_eq_two_iff (K := F)).mpr hpq).trans
        ((Projectivization.finrank_submodule_joinLine_eq_two_iff (K := F)).mpr hrs).symm))

private lemma p0_mem_span_pair_simplexEdges_iff {F : Type*} [Field F]
    {x y : PG 3 F} (hxE : x ∈ simplexEdges (fundamentalPoint 3 F))
    (hyE : y ∈ simplexEdges (fundamentalPoint 3 F))
    (hx0 : x ≠ fundamentalPoint 3 F 0) (hy0 : y ≠ fundamentalPoint 3 F 0) :
    fundamentalPoint 3 F 0 ∈ Projectivization.Subspace.span ({x, y} : Set (PG 3 F)) ↔
      x ≠ y ∧ ∃ j : Fin 4, j ≠ 0 ∧
        x ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j) ∧
        y ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j) := by
  rw [span_pair_eq_joinLine]
  refine ⟨fun hspan ↦ ?_, fun ⟨hxy, j, hj0, hxj, hyj⟩ ↦ ?_⟩
  · have hxy : x ≠ y := fun heq ↦ by
      subst heq; rw [Projectivization.joinLine_self] at hspan
      have hsub := Projectivization.Subspace.submodule_span_singleton x ▸
        (Projectivization.Subspace.mem_submodule_iff _
          (fundamentalPoint 3 F 0).rep_ne_zero).mpr (by rwa [(fundamentalPoint 3 F 0).mk_rep])
      rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hsub
      obtain ⟨c, hc⟩ := hsub
      exact hx0 (by
        rw [← (fundamentalPoint 3 F 0).mk_rep, ← x.mk_rep, eq_comm,
          Projectivization.mk_eq_mk_iff']
        exact ⟨c, hc⟩)
    refine ⟨hxy, ?_⟩
    have hcase : ∀ {u v : PG 3 F}, u ∈ simplexEdges (fundamentalPoint 3 F) →
        u ≠ fundamentalPoint 3 F 0 → u ≠ v →
        fundamentalPoint 3 F 0 ∈ Projectivization.joinLine u v → 0 ∈ pointSupport u →
        ∃ j : Fin 4, j ≠ 0 ∧
          u ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j) ∧
          v ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j) := by
      intro u v huE hu0 huv hp0 h0u
      obtain ⟨i₁, i₂, hi12, hu_line⟩ := mem_simplexEdges_iff.mp huE
      have h0_pair : (0 : Fin 4) = i₁ ∨ (0 : Fin 4) = i₂ := by
        simpa [eq_comm] using pointSupport_subset_of_mem_joinLine hu_line h0u
      obtain ⟨j, hj0, hu0j⟩ : ∃ j : Fin 4, j ≠ 0 ∧
          u ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j) := by
        rcases h0_pair with rfl | rfl
        · exact ⟨i₂, hi12.symm, hu_line⟩
        · exact ⟨i₁, hi12, by rwa [Projectivization.joinLine_comm]⟩
      have heq := (joinLine_eq_of_mem_ne hu0.symm huv hp0
        (Projectivization.mem_joinLine_left u v)).symm.trans
        (joinLine_eq_of_mem_ne hu0.symm ((injective_fundamentalPoint 3 F).ne hj0.symm)
          (Projectivization.mem_joinLine_left _ _) hu0j)
      exact ⟨j, hj0, hu0j, heq ▸ Projectivization.mem_joinLine_right u v⟩
    by_cases h0x : (0 : Fin 4) ∈ pointSupport x
    · exact hcase hxE hx0 hxy hspan h0x
    · by_cases h0y : (0 : Fin 4) ∈ pointSupport y
      · obtain ⟨j, hj0, hyj, hxj⟩ :=
          hcase hyE hy0 hxy.symm (by rwa [Projectivization.joinLine_comm]) h0y
        exact ⟨j, hj0, hxj, hyj⟩
      · exfalso
        have hmemH : ∀ {z : PG 3 F}, (0 : Fin 4) ∉ pointSupport z →
            z ∈ coordHyperplane (Pi.single 0 (1 : F)) := fun {z} hz ↦ by
          rw [mem_coordHyperplane_iff_sum_pointSupport]
          exact Finset.sum_eq_zero fun k hk ↦ by
            rw [Pi.single_eq_of_ne (fun h : k = 0 ↦ hz (h ▸ hk)), zero_mul]
        have hp0H : fundamentalPoint 3 F 0 ∈ coordHyperplane (Pi.single 0 (1 : F)) :=
          (Projectivization.joinLine_le_iff.mpr ⟨hmemH h0x, hmemH h0y⟩) hspan
        rw [fundamentalPoint_mem_coordHyperplane_iff, Pi.single_eq_same] at hp0H
        exact one_ne_zero hp0H
  · rw [joinLine_eq_of_mem_ne hxy ((injective_fundamentalPoint 3 F).ne hj0.symm) hxj hyj]
    exact Projectivization.mem_joinLine_left _ _

private lemma disjoint_joinLine_p0_sdiff {F : Type*} [Field F] {j₁ j₂ : Fin 4}
    (hj₁ : j₁ ≠ 0) (hj₂ : j₂ ≠ 0) (hne : j₁ ≠ j₂) {Q : PG 3 F} (hQ0 : Q ≠ fundamentalPoint 3 F 0)
    (h1 : Q ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j₁))
    (h2 : Q ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j₂)) :
    False := by
  have heq := (joinLine_eq_of_mem_ne hQ0.symm ((injective_fundamentalPoint 3 F).ne hj₁.symm)
    (Projectivization.mem_joinLine_left _ _) h1).symm.trans
    (joinLine_eq_of_mem_ne hQ0.symm ((injective_fundamentalPoint 3 F).ne hj₂.symm)
      (Projectivization.mem_joinLine_left _ _) h2)
  have hj1_supp := pointSupport_subset_of_mem_joinLine
    (heq ▸ Projectivization.mem_joinLine_right (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j₁))
    ((mem_pointSupport_iff (Q := fundamentalPoint 3 F j₁)).mpr
      (rep_fundamentalPoint_self_ne_zero j₁))
  rw [Finset.mem_insert, Finset.mem_singleton] at hj1_supp
  exact hj1_supp.elim hj₁ hne

private lemma card_univ_filter_eq_count {α ι : Type*} [Fintype ι] [DecidableEq α]
    {g : ι → α} {M : Multiset α} (hg : Multiset.map g (Finset.univ : Finset ι).val = M)
    (x : α) : (Finset.univ.filter (fun k ↦ g k = x)).card = M.count x := by
  rw [← hg, Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map,
    ← Finset.card_val, Finset.filter_val]
  exact congr_arg Multiset.card (Multiset.filter_congr fun _ _ ↦ eq_comm)

/-- For any enumeration `g` of a projective multiset `G`, the number of indices `k` with
`g k ∈ W` equals `multisetSubspaceCount G W`. -/
theorem card_univ_filter_mem_eq_subspaceCount {F V ι : Type*} [Field F] [AddCommGroup V]
    [Module F V] [Fintype ι] {g : ι → Projectivization F V} {G : Multiset (Projectivization F V)}
    (hg : Multiset.map g (Finset.univ : Finset ι).val = G)
    (W : Projectivization.Subspace F V) [DecidablePred (· ∈ W)] :
    (Finset.univ.filter (fun k ↦ g k ∈ W)).card = multisetSubspaceCount G W := by
  classical
  rw [Finset.filter_congr_decidable, multisetSubspaceCount_def, ← hg, Multiset.filter_map,
    Multiset.card_map, ← Finset.card_val, Finset.filter_val]
  convert rfl
  exact Iff.rfl

/-- For any edge-balanced subset $S$ of parameter $a$ and distinct indices $i \ne j$, the
fundamental edge line $P_i \vee P_j$ meets `weightedQuasiArcMultiset a S` in multiplicity $3a$. -/
theorem multisetSubspaceCount_joinLine_fundamentalPoint {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) {i j : Fin 4} (hij : i ≠ j) :
    multisetSubspaceCount (weightedQuasiArcMultiset a S)
        (Projectivization.joinLine (fundamentalPoint 3 F i) (fundamentalPoint 3 F j)) = 3 * a := by
  rcases isBalancedTetraEdgeSet_iff.mp hB with ⟨_, _, hbal⟩
  rw [multisetSubspaceCount_weightedQuasiArcMultiset]
  have hverts : {k : Fin 4 | fundamentalPoint 3 F k ∈
      Projectivization.joinLine (fundamentalPoint 3 F i) (fundamentalPoint 3 F j)} = {i, j} := by
    ext k; rw [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, fun h ↦ h.elim
      (fun hki ↦ hki ▸ Projectivization.mem_joinLine_left _ _)
      (fun hkj ↦ hkj ▸ Projectivization.mem_joinLine_right _ _)⟩
    simpa using pointSupport_subset_of_mem_joinLine hk
      ((mem_pointSupport_iff (Q := fundamentalPoint 3 F k)).mpr
        (rep_fundamentalPoint_self_ne_zero k))
  have hedges : ((Projectivization.joinLine (fundamentalPoint 3 F i)
      (fundamentalPoint 3 F j) : Set (PG 3 F)) ∩ (S \ Set.range (fundamentalPoint 3 F))) =
      S ∩ edgeInterior (fundamentalPoint 3 F) i j := by
    ext Q; simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_sdiff, mem_edgeInterior_iff]
    exact ⟨fun ⟨hL, hS, hnotP⟩ ↦ ⟨hS, hL, fun h ↦ hnotP ⟨i, h.symm⟩, fun h ↦ hnotP ⟨j, h.symm⟩⟩,
      fun ⟨hS, hL, _, _⟩ ↦ ⟨hL, hS, fun hP ↦
        Set.disjoint_left.mp (disjoint_edgeInterior_range (independent_fundamentalPoint 3 F))
          (mem_edgeInterior_iff.mpr ⟨hL, ‹_›, ‹_›⟩) hP⟩⟩
  rw [hverts, Set.ncard_pair hij, hedges, (hbal i j hij).2]; ring

/-- For any edge-balanced subset $S$ of parameter $a$,
$\beta_{P_0}(\mathrm{weightedQuasiArcMultiset}\, a\, S, 2) = 3a(12a - 1)$. -/
theorem betaCount_two_weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F]
    {a : ℕ} {S : Set (PG 3 F)} (hB : IsBalancedTetraEdgeSet a S) :
    betaCount (fundamentalPoint 3 F 0) (weightedQuasiArcMultiset a S) 2 =
      3 * a * (12 * a - 1) := by
  classical
  rcases isBalancedTetraEdgeSet_iff.mp hB with ⟨hBP, hBE, _⟩
  let G := weightedQuasiArcMultiset a S
  obtain ⟨g, hg⟩ := exists_enumeration_fin G
  rw [betaCount_eq_card_powersetCard_univ g (fundamentalPoint 3 F 0) hg 2]
  let U₀ : Finset (Fin G.card) := Finset.univ.filter (fun k ↦ g k ≠ fundamentalPoint 3 F 0)
  have hP0_card : (Finset.univ.filter (fun k ↦ g k = fundamentalPoint 3 F 0)).card = a :=
    (card_univ_filter_eq_count hg _).trans (count_weightedQuasiArcMultiset_fundamentalPoint a S 0)
  have hU₀_card : U₀.card = 9 * a := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin G.card)))
      (p := fun k ↦ g k ≠ fundamentalPoint 3 F 0)
    simp only [not_not] at hcomp
    have hG_card : Fintype.card (Fin G.card) = 10 * a := by
      rw [Fintype.card_fin]; exact card_weightedQuasiArcMultiset_of_balanced hB
    rw [Finset.card_univ, hG_card, hP0_card] at hcomp; dsimp only [U₀]; omega
  have hfilter_U₀ : ((Finset.univ : Finset (Fin G.card)).powersetCard 2).filter
      (fun I : Finset (Fin G.card) ↦
        fundamentalPoint 3 F 0 ∉ Projectivization.Subspace.span (g '' (I : Set _))) =
      (U₀.powersetCard 2).filter
        (fun I : Finset (Fin G.card) ↦
          fundamentalPoint 3 F 0 ∉ Projectivization.Subspace.span (g '' (I : Set _))) := by
    ext I; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_powersetCard_univ,
      Finset.mem_powersetCard]
    exact ⟨fun ⟨hc, hnot⟩ ↦ ⟨⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun hgk ↦
      hnot (hgk ▸ Projectivization.Subspace.subset_span _ ⟨k, hk, rfl⟩)⟩, hc⟩, hnot⟩,
      fun ⟨⟨_, hc⟩, hnot⟩ ↦ ⟨hc, hnot⟩⟩
  rw [hfilter_U₀]
  let bad : Finset (Finset (Fin G.card)) := (U₀.powersetCard 2).filter
    (fun I : Finset (Fin G.card) ↦
      fundamentalPoint 3 F 0 ∈ Projectivization.Subspace.span (g '' (I : Set _)))
  have hgood_add_bad : ((U₀.powersetCard 2).filter (fun I : Finset (Fin G.card) ↦
      fundamentalPoint 3 F 0 ∉ Projectivization.Subspace.span (g '' (I : Set _)))).card +
        bad.card = (9 * a).choose 2 := by
    have h := Finset.card_filter_add_card_filter_not (s := U₀.powersetCard 2)
      (p := fun I : Finset (Fin G.card) ↦
        fundamentalPoint 3 F 0 ∈ Projectivization.Subspace.span (g '' (I : Set _)))
    rw [Finset.card_powersetCard, hU₀_card] at h; simpa only [bad, add_comm] using h
  let Ej (j : Fin 4) := U₀.filter
    (fun k ↦ g k ∈ Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j))
  let Vj (j : Fin 4) := U₀.filter (fun k ↦ g k = fundamentalPoint 3 F j)
  let J3 : Finset (Fin 4) := {1, 2, 3}
  have hJ3_ne0 : ∀ {j : Fin 4}, j ∈ J3 → j ≠ 0 := by decide
  have hmem_J3 : ∀ {j : Fin 4}, j ≠ 0 → j ∈ J3 := by decide
  have hg_mem_edges : ∀ k : Fin G.card, g k ∈ simplexEdges (fundamentalPoint 3 F) := fun k ↦ by
    have hpos : 0 < G.count (g k) := by
      rw [← card_univ_filter_eq_count hg, Finset.card_pos]
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, rfl⟩⟩
    by_contra hnotE
    have h0 : G.count (g k) = 0 := by
      convert count_weightedQuasiArcMultiset_of_notMem a (S := S) (Q := g k) (by
        rintro (hS | ⟨i, hPi⟩)
        · exact hnotE (hBE hS)
        · exact hnotE (hPi ▸ hBE (hBP i)))
    omega
  have hg_eq_iff : ∀ {k₁ k₂ : Fin G.card}, k₁ ∈ U₀ → k₂ ∈ U₀ → k₁ ≠ k₂ →
      (g k₁ = g k₂ ↔ ∃ j ∈ J3, k₁ ∈ Vj j ∧ k₂ ∈ Vj j) := by
    intro k₁ k₂ hk₁ hk₂ hne
    refine ⟨fun heq ↦ ?_, fun ⟨_, _, h1, h2⟩ ↦
      (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm⟩
    have hcnt2 : 2 ≤ G.count (g k₁) := by
      rw [← card_univ_filter_eq_count hg]
      have hsub : ({k₁, k₂} : Finset _) ⊆ Finset.univ.filter (fun k ↦ g k = g k₁) := fun k hk ↦ by
        rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_singleton.mp hk' ▸ heq).symm⟩
      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_card hsub)
    have hmemP : g k₁ ∈ Set.range (fundamentalPoint 3 F) := by
      by_contra hnotP
      by_cases hS : g k₁ ∈ S
      · have h1 : G.count (g k₁) = 1 := by
          convert count_weightedQuasiArcMultiset_of_mem_sdiff a ⟨hS, hnotP⟩
        omega
      · have h0 : G.count (g k₁) = 0 := by
          convert count_weightedQuasiArcMultiset_of_notMem a (fun h ↦ h.elim hS hnotP)
        omega
    obtain ⟨j, hj_eq⟩ := hmemP
    have hj0 : j ≠ 0 := fun h ↦ (Finset.mem_filter.mp hk₁).2 (h ▸ hj_eq.symm)
    exact ⟨j, hmem_J3 hj0, Finset.mem_filter.mpr ⟨hk₁, hj_eq.symm⟩,
      Finset.mem_filter.mpr ⟨hk₂, heq.symm.trans hj_eq.symm⟩⟩
  have hbad_eq : bad = J3.biUnion (fun j ↦ (Ej j).powersetCard 2 \ (Vj j).powersetCard 2) := by
    ext I; simp only [bad, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_sdiff,
      Finset.mem_powersetCard]
    refine ⟨fun ⟨⟨hIU, hIc⟩, hspan⟩ ↦ ?_, fun ⟨j, hjJ, ⟨hIE, hIc⟩, hnotV⟩ ↦ ?_⟩
    · obtain ⟨k₁, k₂, hk12, rfl⟩ := Finset.card_eq_two.mp hIc
      have hk₁ : k₁ ∈ U₀ := hIU (Finset.mem_insert_self _ _)
      have hk₂ : k₂ ∈ U₀ := hIU (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      rw [show g '' (({k₁, k₂} : Finset _) : Set _) = {g k₁, g k₂} by simp] at hspan
      obtain ⟨hgk_ne, j, hj0, hj₁, hj₂⟩ :=
        (p0_mem_span_pair_simplexEdges_iff (hg_mem_edges k₁) (hg_mem_edges k₂)
          (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2).mp hspan
      refine ⟨j, hmem_J3 hj0, ⟨?_, Finset.card_pair hk12⟩, fun ⟨hsubV, _⟩ ↦ ?_⟩
      · intro k hk; rcases Finset.mem_insert.mp hk with rfl | hk'
        · exact Finset.mem_filter.mpr ⟨hk₁, hj₁⟩
        · exact Finset.mem_singleton.mp hk' ▸ Finset.mem_filter.mpr ⟨hk₂, hj₂⟩
      · exact hgk_ne ((Finset.mem_filter.mp (hsubV (Finset.mem_insert_self _ _))).2.trans
          (Finset.mem_filter.mp
            (hsubV (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))).2.symm)
    · refine ⟨⟨hIE.trans (Finset.filter_subset _ _), hIc⟩, ?_⟩
      obtain ⟨k₁, k₂, hk12, rfl⟩ := Finset.card_eq_two.mp hIc
      have hk₁E := hIE (Finset.mem_insert_self _ _)
      have hk₂E := hIE (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hk₁U := (Finset.mem_filter.mp hk₁E).1
      have hk₂U := (Finset.mem_filter.mp hk₂E).1
      have hj0 : j ≠ 0 := hJ3_ne0 hjJ
      have hgk_ne : g k₁ ≠ g k₂ := fun heq ↦ by
        obtain ⟨j', hj'J, hv1, hv2⟩ := (hg_eq_iff hk₁U hk₂U hk12).mp heq
        have hjj' : j = j' := by
          by_contra hne
          exact disjoint_joinLine_p0_sdiff hj0 (hJ3_ne0 hj'J) hne
            (Finset.mem_filter.mp hk₁U).2 (Finset.mem_filter.mp hk₁E).2
            ((Finset.mem_filter.mp hv1).2 ▸ Projectivization.mem_joinLine_right _ _)
        subst hjj'
        exact hnotV ⟨fun k hk ↦ by
          rcases Finset.mem_insert.mp hk with rfl | hk'
          · exact hv1
          · exact Finset.mem_singleton.mp hk' ▸ hv2, Finset.card_pair hk12⟩
      rw [show g '' (({k₁, k₂} : Finset _) : Set _) = {g k₁, g k₂} by simp,
        p0_mem_span_pair_simplexEdges_iff (hg_mem_edges k₁) (hg_mem_edges k₂)
          (Finset.mem_filter.mp hk₁U).2 (Finset.mem_filter.mp hk₂U).2]
      exact ⟨hgk_ne, j, hj0, (Finset.mem_filter.mp hk₁E).2, (Finset.mem_filter.mp hk₂E).2⟩
  have hdisj_J3 : (J3 : Set (Fin 4)).PairwiseDisjoint
      (fun j ↦ (Ej j).powersetCard 2 \ (Vj j).powersetCard 2) := by
    intro j₁ hj₁ j₂ hj₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro I hI₁ hI₂
    rw [Finset.mem_sdiff, Finset.mem_powersetCard] at hI₁ hI₂
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have h1 := Finset.mem_filter.mp (hI₁.1.1 hk); have h2 := Finset.mem_filter.mp (hI₂.1.1 hk)
    exact disjoint_joinLine_p0_sdiff (hJ3_ne0 hj₁) (hJ3_ne0 hj₂) hne
      (Finset.mem_filter.mp h1.1).2 h1.2 h2.2
  have hVj_sub : ∀ j ∈ J3, Vj j ⊆ Ej j := fun j _ k hk ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
      (Finset.mem_filter.mp hk).2 ▸ Projectivization.mem_joinLine_right _ _⟩
  have hVj_card : ∀ j ∈ J3, (Vj j).card = a := fun j hj ↦ by
    have heq_f : Vj j = Finset.univ.filter (fun k ↦ g k = fundamentalPoint 3 F j) := by
      ext k; simp only [Vj, U₀, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (injective_fundamentalPoint 3 F).ne (hJ3_ne0 hj), h⟩⟩
    rw [heq_f, card_univ_filter_eq_count hg, count_weightedQuasiArcMultiset_fundamentalPoint]
  have hEj_card : ∀ j ∈ J3, (Ej j).card = 2 * a := fun j hj ↦ by
    let L0j := Projectivization.joinLine (fundamentalPoint 3 F 0) (fundamentalPoint 3 F j)
    have hsplit : Finset.univ.filter (fun k ↦ g k ∈ L0j) =
        Ej j ∪ Finset.univ.filter (fun k ↦ g k = fundamentalPoint 3 F 0) := by
      ext k; simp only [Ej, U₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun hk ↦ ?_,
        fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h0 ↦ h0 ▸ Projectivization.mem_joinLine_left _ _)⟩
      by_cases h0 : g k = fundamentalPoint 3 F 0
      · exact Or.inr h0
      · exact Or.inl ⟨h0, hk⟩
    have hdisj : Disjoint (Ej j) (Finset.univ.filter (fun k ↦ g k = fundamentalPoint 3 F 0)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).2
    have htot : (Finset.univ.filter (fun k ↦ g k ∈ L0j)).card = 3 * a :=
      (card_univ_filter_mem_eq_subspaceCount hg L0j).trans
        (multisetSubspaceCount_joinLine_fundamentalPoint hB (hJ3_ne0 hj).symm)
    rw [hsplit, Finset.card_union_of_disjoint hdisj, hP0_card] at htot; omega
  have hbad_card : bad.card = 3 * ((2 * a).choose 2 - a.choose 2) := by
    rw [hbad_eq, Finset.card_biUnion hdisj_J3,
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.card_sdiff_of_subset (Finset.powersetCard_mono (hVj_sub j hj)),
          Finset.card_powersetCard, Finset.card_powersetCard, hEj_card j hj, hVj_card j hj],
      Finset.sum_const, smul_eq_mul, show J3.card = 3 by decide]
  rw [hbad_card] at hgood_add_bad
  rcases a with _ | a
  · have hc0 : (9 * 0).choose 2 = 0 := rfl; rw [hc0] at hgood_add_bad; omega
  · have hcast : (((U₀.powersetCard 2).filter
        (fun I : Finset (Fin G.card) ↦ fundamentalPoint 3 F 0 ∉
          Projectivization.Subspace.span (g '' (I : Set _)))).card : ℝ) =
        ((3 * (a + 1) * (12 * (a + 1) - 1) : ℕ) : ℝ) := by
      have hle : (a + 1).choose 2 ≤ (2 * (a + 1)).choose 2 := Nat.choose_le_choose 2 (by omega)
      have hr := congr_arg (Nat.cast (R := ℝ)) hgood_add_bad
      push_cast [Nat.cast_sub hle] at hr
      rw [nat_choose_two_cast, nat_choose_two_cast, nat_choose_two_cast] at hr
      have h12 : ((12 * (a + 1) - 1 : ℕ) : ℝ) = 12 * ((a : ℝ) + 1) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 12 * (a + 1))]; push_cast; rfl
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, h12] at hr ⊢
      linarith
    exact Nat.cast_injective hcast

/-- Point binomial-ratio sum $\sum_{Q \ne P_0} T_{10a}(c_Q) = 3 T_{10a}(a)$ for
`weightedQuasiArcMultiset a S`. -/
theorem finsum_points_weightedQuasiArcMultiset {F : Type*} [Field F] [Fintype F]
    [DecidableEq (PG 3 F)] {a : ℕ} {S : Set (PG 3 F)} :
    (∑ᶠ Q ∈ {Q : PG 3 F | Q ≠ fundamentalPoint 3 F 0},
        binomialRatioSum (10 * a) ((weightedQuasiArcMultiset a S).count Q)) =
      3 * binomialRatioSum (10 * a) a := by
  classical
  let T3 : Finset (PG 3 F) := ({1, 2, 3} : Finset (Fin 4)).map
    ⟨fundamentalPoint 3 F, injective_fundamentalPoint 3 F⟩
  have hfin : ({Q : PG 3 F | Q ≠ fundamentalPoint 3 F 0} : Set (PG 3 F)).Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : T3 ⊆ hfin.toFinset := fun Q hQ ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hQ
    exact (injective_fundamentalPoint 3 F).ne (by rintro rfl; simp at hj)
  rw [← Finset.sum_subset hsub]
  · have hterm : ∀ Q ∈ T3,
        binomialRatioSum (10 * a) ((weightedQuasiArcMultiset a S).count Q) =
          binomialRatioSum (10 * a) a := fun Q hQ ↦ by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hQ
      convert congr_arg (binomialRatioSum (10 * a))
        (count_weightedQuasiArcMultiset_fundamentalPoint a S j)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      show T3.card = 3 by rw [Finset.card_map]; decide, Nat.cast_ofNat]
  · intro Q hQ hnotT3
    have hnotP : Q ∉ Set.range (fundamentalPoint 3 F) := by
      rintro ⟨j, rfl⟩; apply hnotT3; rw [Finset.mem_map]
      have hj0 : j ≠ 0 := fun h ↦ (Set.Finite.mem_toFinset _).mp hQ (h ▸ rfl)
      exact ⟨j, by fin_cases j <;> simp_all, rfl⟩
    have hle1 : (weightedQuasiArcMultiset a S).count Q ≤ 1 := by
      by_cases hQS : Q ∈ S
      · have hc : (weightedQuasiArcMultiset a S).count Q = 1 := by
          convert count_weightedQuasiArcMultiset_of_mem_sdiff a ⟨hQS, hnotP⟩
        omega
      · have hc : (weightedQuasiArcMultiset a S).count Q = 0 := by
          convert count_weightedQuasiArcMultiset_of_notMem a (fun h ↦ h.elim hQS hnotP)
        omega
    exact binomialRatioSum_eq_zero_of_le_two (hm := by omega)

/-- Affine coordinate plane `coordHyperplane ![1, b 0, b 1, b 2]` in $\mathrm{PG}(3, F)$ avoiding
the fundamental point $P_0$. -/
@[expose] def planeOfVec {F : Type*} [Field F] (b : Fin 3 → F) :
    Projectivization.Subspace F (Fin 4 → F) :=
  coordHyperplane ![(1 : F), b 0, b 1, b 2]

/-- Explicit unfolding of `planeOfVec`. -/
theorem planeOfVec_def {F : Type*} [Field F] (b : Fin 3 → F) :
    planeOfVec b = coordHyperplane ![(1 : F), b 0, b 1, b 2] :=
  rfl

/-- Every `planeOfVec b` is a projective plane ($\dim = 3$) avoiding $P_0$. -/
theorem finrank_and_notMem_planeOfVec {F : Type*} [Field F] (b : Fin 3 → F) :
    Module.finrank F (planeOfVec b).submodule = 3 ∧
      fundamentalPoint 3 F 0 ∉ planeOfVec b := by
  have hhyp : IsHyperplane (planeOfVec b) := isHyperplane_coordHyperplane_iff.mpr fun h ↦
    one_ne_zero (α := F) (by simpa [planeOfVec_def] using congr_fun h 0)
  rw [isHyperplane_iff, Module.finrank_fin_fun] at hhyp
  refine ⟨by omega, ?_⟩
  rw [planeOfVec_def, fundamentalPoint_mem_coordHyperplane_iff]; simp

private lemma planeOfVec_injective (F : Type*) [Field F] :
    Function.Injective (planeOfVec (F := F)) := by
  intro b₁ b₂ heq
  rw [planeOfVec_def, planeOfVec_def] at heq
  obtain ⟨u, hu⟩ := coordHyperplane_eq_coordHyperplane_iff.mp heq
  have hu0 : (u : F) = 1 := by simpa [Units.smul_def] using congr_fun hu 0
  ext r; fin_cases r
  · simpa [Units.smul_def, hu0] using congr_fun hu 1
  · simpa [Units.smul_def, hu0] using congr_fun hu 2
  · simpa [Units.smul_def, hu0] using congr_fun hu 3

/-- Sum over all projective planes avoiding $P_0$ rewritten via `planeOfVec`. -/
theorem finsum_planes_eq_sum_planeOfVec {F : Type*} [Field F] [Fintype F]
    (f : Projectivization.Subspace F (Fin 4 → F) → ℝ) :
    (∑ᶠ W ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W}, f W) =
      ∑ b : Fin 3 → F, f (planeOfVec b) := by
  classical
  let S_pl := {W : Projectivization.Subspace F (Fin 4 → F) |
    Module.finrank F W.submodule = 3 ∧ fundamentalPoint 3 F 0 ∉ W}
  have hfin : S_pl.Finite := Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have himg : hfin.toFinset = Finset.univ.map ⟨planeOfVec, planeOfVec_injective F⟩ := by
    ext W; simp only [Set.Finite.mem_toFinset, Finset.mem_map, Finset.mem_univ, true_and, S_pl,
      Set.mem_ofPred_eq]
    refine ⟨fun ⟨hdim, hp0⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ hb ▸ finrank_and_notMem_planeOfVec b⟩
    have hhyp : IsHyperplane W := by rw [isHyperplane_iff, Module.finrank_fin_fun]; omega
    obtain ⟨c, _, rfl⟩ := exists_coordHyperplane_of_isHyperplane hhyp
    have hc0 : c 0 ≠ 0 := by rwa [fundamentalPoint_mem_coordHyperplane_iff] at hp0
    let u : Fˣ := Units.mk0 (c 0) hc0
    let b : Fin 3 → F := fun r ↦ (c 0)⁻¹ * c r.succ
    refine ⟨b, ?_⟩
    have hsmul : u⁻¹ • c = ![(1 : F), b 0, b 1, b 2] := by
      ext i; fin_cases i <;> simp [u, b, Units.smul_def, inv_mul_cancel₀ hc0]
    change planeOfVec b = coordHyperplane c
    rw [planeOfVec_def]
    exact coordHyperplane_eq_coordHyperplane_iff.mpr ⟨u, by rw [← hsmul, smul_inv_smul]⟩
  rw [himg, Finset.sum_map]; rfl

end SharedSubspaceCounts

/-! ### Schubert-Cell Parametrization of Projective Lines Avoiding $P_0$ -/

section LineCells

private lemma card_filter_ne_zero' {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    (Finset.univ.filter (fun x : F ↦ x ≠ 0)).card = Fintype.card F - 1 := by
  rw [show Finset.univ.filter (fun x : F ↦ x ≠ 0) = Finset.univ.erase 0 by
    ext x; simp [and_comm], Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]

private lemma sum_univ_zero_add_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : F → ℝ) :
    (∑ x : F, h x) = h 0 + ∑ x ∈ Finset.univ.filter (· ≠ (0 : F)), h x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
  congr 2; ext x; simp [and_comm]

/-- Split a sum over a finite field $F$ into the value at $0$ and $q - 1$ copies of the nonzero
value. -/
theorem sum_univ_eq_zero_add_nz {F : Type*} [Field F] [Fintype F]
    {h : F → ℝ} {a b : ℝ} (h0 : h 0 = a) (hnz : ∀ x : F, x ≠ 0 → h x = b) :
    (∑ x : F, h x) = a + ((Fintype.card F - 1 : ℕ) : ℝ) * b := by
  classical
  rw [sum_univ_zero_add_ne, h0,
    Finset.sum_congr rfl fun x hx ↦ hnz x (Finset.mem_filter.mp hx).2,
    Finset.sum_const, nsmul_eq_mul, card_filter_ne_zero']

private lemma sum_nz_eq_sum_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (g : F → ℝ) :
    (∑ x ∈ Finset.univ.filter (· ≠ (0 : F)), g x) = ∑ u : Fˣ, g (u : F) :=
  Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.mem_filter.mp hx).2)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congr_arg Units.val h)
    (fun u _ ↦ ⟨(u : F), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.ne_zero⟩, Units.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Split a sum over a finite field $F$ into the value at $0$ and the sum over units $F^\times$. -/
theorem sum_univ_zero_add_units {F : Type*} [Field F] [Fintype F] [DecidableEq F] (g : F → ℝ) :
    (∑ x : F, g x) = g 0 + ∑ u : Fˣ, g (u : F) := by
  rw [sum_univ_zero_add_ne, sum_nz_eq_sum_units]

/-- Cardinality of `{t : F | t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0}` over a finite field $F$. -/
theorem card_filter_two_lin_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a₁ a₂ u v : F) :
    (Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0)).card =
      if a₂ = 0 then
        if a₁ = 0 then (if v = 0 then (if u = 0 then Fintype.card F - 1 else 0)
          else if u = 0 then 0 else 1) else 0
      else if a₁ = 0 then 0 else if a₁ * v = a₂ * u then 1 else 0 := by
  by_cases ha2 : a₂ = 0
  · subst ha2
    by_cases ha1 : a₁ = 0
    · subst ha1
      by_cases hv : v = 0
      · subst hv
        by_cases hu : u = 0 <;> simp [hu, card_filter_ne_zero']
      · simp only [ite_true, hv, ite_false]
        by_cases hu : u = 0
        · subst hu
          simp only [ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro t _ ⟨ht, _, hvt⟩; simp [hv, ht] at hvt
        · have hr : -u / v ≠ 0 := div_ne_zero (neg_ne_zero.mpr hu) hv
          simp only [hu, ite_false]
          rw [show Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ (0 : F) + t * 0 = 0 ∧ u + t * v = 0) =
                {-u / v} by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                mul_zero, add_zero]
              refine ⟨fun ⟨_, h⟩ ↦ mul_right_cancel₀ hv ?_, fun h ↦ ⟨h ▸ hr, ?_⟩⟩
              · rw [div_mul_cancel₀ _ hv]; exact eq_neg_of_add_eq_zero_right h
              · rw [h, div_mul_cancel₀ _ hv]; ring,
            Finset.card_singleton]
    · simp only [ite_true, ha1, ite_false, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ⟨_, h, _⟩; simp [ha1] at h
  · simp only [ha2, ite_false]
    by_cases ha1 : a₁ = 0
    · subst ha1
      simp only [ite_true, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ ⟨ht, h, _⟩; simp [ht, ha2] at h
    · simp only [ha1, ite_false]
      let r : F := -a₁ / a₂
      have hr : r ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha1) ha2
      have h1 : ∀ t : F, a₁ + t * a₂ = 0 ↔ t = r := fun t ↦
        ⟨fun h ↦ mul_right_cancel₀ ha2 (by
          rw [div_mul_cancel₀ _ ha2]; exact eq_neg_of_add_eq_zero_right h),
         fun h ↦ by rw [h, div_mul_cancel₀ _ ha2]; ring⟩
      have h2 : u + r * v = 0 ↔ a₁ * v = a₂ * u := by
        have hmul : (u + r * v) * a₂ = a₂ * u - a₁ * v := by
          dsimp only [r]; rw [add_mul, mul_right_comm, div_mul_cancel₀ _ ha2]; ring
        rw [← mul_eq_zero_iff_right ha2, hmul, sub_eq_zero, eq_comm]
      by_cases hdet : a₁ * v = a₂ * u
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hdet).elim,
          show Finset.univ.filter (fun t : F ↦ t ≠ 0 ∧ a₁ + t * a₂ = 0 ∧ u + t * v = 0) = {r} by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, h1, Finset.mem_singleton]
            exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦ ⟨h ▸ hr, h, h ▸ h2.mpr hdet⟩⟩,
          Finset.card_singleton]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hdet h).elim, Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro t _ ⟨_, ht1, ht2⟩
        exact hdet (h2.mp (((h1 t).mp ht1) ▸ ht2))

/-- Split the cardinality of a filtered `Option α` into the `none` indicator and the `some`
filter cardinality. -/
theorem card_filter_option_split {α : Type*} [Fintype α] (p : Option α → Prop)
    [DecidablePred p] [Decidable (p none)] [DecidablePred (fun a : α ↦ p (some a))] :
    (Finset.univ.filter p).card =
      (if p none then 1 else 0) + (Finset.univ.filter (fun a : α ↦ p (some a))).card := by
  rw [Finset.card_filter, Fintype.sum_option, Finset.card_filter]
  congr 1
  · exact congrArg (fun d ↦ @ite ℕ _ d 1 0) (Subsingleton.elim _ _)
  · exact Finset.sum_congr rfl fun a _ ↦
      congrArg (fun d ↦ @ite ℕ _ d 1 0) (Subsingleton.elim _ _)

private lemma supportSize_mk_fin4 {F : Type*} [Field F] [DecidableEq F]
    {v : Fin 4 → F} (hv : v ≠ 0) :
    supportSize (Projectivization.mk F v hv) =
      (if v 0 = 0 then 0 else 1) + (if v 1 = 0 then 0 else 1) +
        (if v 2 = 0 then 0 else 1) + (if v 3 = 0 then 0 else 1) := by
  rw [supportSize_def, show pointSupport (Projectivization.mk F v hv) =
      Finset.univ.filter (fun k : Fin 4 ↦ v k ≠ 0) from Finset.ext fun k ↦ by
    rw [Finset.mem_filter, mem_pointSupport_mk_iff]; simp, Finset.card_filter, Fin.sum_univ_four]
  have hf : ∀ k : Fin 4, (if v k ≠ 0 then 1 else 0) = if v k = 0 then 0 else 1 := fun k ↦ by
    by_cases h : v k = 0 <;> simp [h]
  simp only [hf]

/-- Projective subspace spanned by two vectors `v₁, v₂ : Fin 4 → F`. -/
@[expose] def lineSpan {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) :
    Projectivization.Subspace F (Fin 4 → F) :=
  (Submodule.span F ({v₁, v₂} : Set (Fin 4 → F))).projectivization

/-- Explicit unfolding of `lineSpan`. -/
theorem lineSpan_def {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) :
    lineSpan v₁ v₂ = (Submodule.span F ({v₁, v₂} : Set (Fin 4 → F))).projectivization :=
  rfl

private lemma submodule_lineSpan {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) :
    (lineSpan v₁ v₂).submodule = Submodule.span F ({v₁, v₂} : Set (Fin 4 → F)) :=
  Projectivization.Subspace.submodule.apply_symm_apply _

private lemma mem_lineSpan_mk_iff {F : Type*} [Field F] {v₁ v₂ w : Fin 4 → F} (hw : w ≠ 0) :
    Projectivization.mk F w hw ∈ lineSpan v₁ v₂ ↔
      ∃ c₁ c₂ : F, c₁ • v₁ + c₂ • v₂ = w := by
  rw [lineSpan_def, Submodule.mk_mem_projectivization_iff, Submodule.mem_span_pair]

/-- Every normalized pair `v₁, v₂` supported away from coordinate `0` and biorthogonal at
coordinates `i, j ≠ 0` spans a projective line avoiding $P_0$. -/
theorem lineSpan_finrank_and_notMem {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (hi0 : i ≠ 0) (hj0 : j ≠ 0)
    (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1) :
    Module.finrank F (lineSpan v₁ v₂).submodule = 2 ∧
      fundamentalPoint 3 F 0 ∉ lineSpan v₁ v₂ := by
  have hli : LinearIndependent F ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have hi := congr_fun hg i
    have hj := congr_fun hg j
    simp only [Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, h1i, h1j, h2i, h2j, mul_one, mul_zero,
      add_zero, zero_add] at hi hj
    fin_cases k
    · exact hi
    · exact hj
  refine ⟨?_, ?_⟩
  · rw [submodule_lineSpan, show ({v₁, v₂} : Set (Fin 4 → F)) = Set.range ![v₁, v₂] by
      ext x; simp [eq_comm, or_comm], finrank_span_eq_card hli, Fintype.card_fin]
  · rw [fundamentalPoint_def, mem_lineSpan_mk_iff]
    rintro ⟨c₁, c₂, hc⟩
    have hi := congr_fun hc i
    have hj := congr_fun hc j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1i, h1j, h2i, h2j, mul_one, mul_zero,
      add_zero, zero_add, Pi.single_eq_of_ne hi0, Pi.single_eq_of_ne hj0] at hi hj
    have h0 := congr_fun hc 0
    simp [hi, hj] at h0

private def lineChartVec {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) : Option F → (Fin 4 → F)
  | none => v₂
  | some t => v₁ + t • v₂

private lemma lineChartVec_none {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) :
    lineChartVec v₁ v₂ none = v₂ :=
  rfl

private lemma lineChartVec_some {F : Type*} [Field F] (v₁ v₂ : Fin 4 → F) (t : F) :
    lineChartVec v₁ v₂ (some t) = v₁ + t • v₂ :=
  rfl

private lemma lineChartVec_ne_zero {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (h1i : v₁ i = 1) (h2i : v₂ i = 0) (h2j : v₂ j = 1) (x : Option F) :
    lineChartVec v₁ v₂ x ≠ 0 := by
  cases x with
  | none => intro h; have := congr_fun h j; simp [lineChartVec_none, h2j] at this
  | some t => intro h; have := congr_fun h i; simp [lineChartVec_some, h1i, h2i] at this

private noncomputable def lineChartEquiv {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1) :
    Option F ≃ {Q : PG 3 F // Q ∈ lineSpan v₁ v₂} := by
  let fwd : Option F → {Q : PG 3 F // Q ∈ lineSpan v₁ v₂} := fun x ↦
    ⟨Projectivization.mk F (lineChartVec v₁ v₂ x) (lineChartVec_ne_zero h1i h2i h2j x), by
      rw [mem_lineSpan_mk_iff]
      cases x with
      | none => exact ⟨0, 1, by simp [lineChartVec_none]⟩
      | some t => exact ⟨1, t, by simp [lineChartVec_some]⟩⟩
  refine Equiv.ofBijective fwd ⟨fun x₁ x₂ h ↦ ?_, fun ⟨Q, hQ⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp (congr_arg Subtype.val h)
    have hi := congr_fun hc i
    have hj := congr_fun hc j
    cases x₁ with
    | none =>
      cases x₂ with
      | none => rfl
      | some t₂ =>
        have hc0 : c = 0 := by simpa [lineChartVec_none, lineChartVec_some, h1i, h2i] using hi
        simp [lineChartVec_none, lineChartVec_some, h1j, h2j, hc0] at hj
    | some t₁ =>
      cases x₂ with
      | none => simp [lineChartVec_none, lineChartVec_some, h1i, h2i] at hi
      | some t₂ =>
        have hc1 : c = 1 := by simpa [lineChartVec_some, h1i, h2i] using hi
        have ht : t₂ = t₁ := by simpa [lineChartVec_some, h1j, h2j, hc1] using hj
        rw [ht]
  · rw [← Q.mk_rep, mem_lineSpan_mk_iff] at hQ
    obtain ⟨c₁, c₂, hc⟩ := hQ
    by_cases hc1 : c₁ = 0
    · subst hc1
      have hc2 : c₂ ≠ 0 := fun h0 ↦ Q.rep_ne_zero (by simpa [h0] using hc.symm)
      refine ⟨none, Subtype.ext ?_⟩
      change Projectivization.mk F (lineChartVec v₁ v₂ none) _ = Q
      conv_rhs => rw [← Q.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨c₂⁻¹, by
        simp only [lineChartVec_none]
        rw [← hc, zero_smul, zero_add, inv_smul_smul₀ hc2]⟩
    · refine ⟨some (c₁⁻¹ * c₂), Subtype.ext ?_⟩
      change Projectivization.mk F (lineChartVec v₁ v₂ (some (c₁⁻¹ * c₂))) _ = Q
      conv_rhs => rw [← Q.mk_rep]
      rw [Projectivization.mk_eq_mk_iff']
      refine ⟨c₁⁻¹, ?_⟩
      simp only [lineChartVec_some]
      rw [← hc, smul_add, inv_smul_smul₀ hc1, smul_smul]

private lemma lineChartEquiv_apply_val_priv {F : Type*} [Field F] {v₁ v₂ : Fin 4 → F}
    {i j : Fin 4} (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1)
    (x : Option F) :
    (lineChartEquiv h1i h1j h2i h2j x).1 =
      Projectivization.mk F (lineChartVec v₁ v₂ x) (lineChartVec_ne_zero h1i h2i h2j x) :=
  rfl

private abbrev LineCellType (F : Type*) := (F × F × F × F) ⊕ (F × F × F) ⊕ (F × F)

private def lineOfCell {F : Type*} [Field F] :
    LineCellType F → Projectivization.Subspace F (Fin 4 → F)
  | Sum.inl (a₁, a₂, u, v) => lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]
  | Sum.inr (Sum.inl (a₁, a₂, u)) => lineSpan ![a₁, 1, u, 0] ![a₂, 0, 0, 1]
  | Sum.inr (Sum.inr (a₁, a₂)) => lineSpan ![a₁, 0, 1, 0] ![a₂, 0, 0, 1]

private lemma lineOfCell_mem {F : Type*} [Field F] (x : LineCellType F) :
    Module.finrank F (lineOfCell x).submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ lineOfCell x := by
  rcases x with ⟨a₁, a₂, u, v⟩ | ⟨a₁, a₂, u⟩ | ⟨a₁, a₂⟩
  · exact lineSpan_finrank_and_notMem (i := 1) (j := 2) (by decide) (by decide) rfl rfl rfl rfl
  · exact lineSpan_finrank_and_notMem (i := 1) (j := 3) (by decide) (by decide) rfl rfl rfl rfl
  · exact lineSpan_finrank_and_notMem (i := 2) (j := 3) (by decide) (by decide) rfl rfl rfl rfl

private lemma mem_span_pair_of_lineSpan_eq {F : Type*} [Field F] {v₁ v₂ w₁ w₂ : Fin 4 → F}
    (h : lineSpan v₁ v₂ = lineSpan w₁ w₂) :
    (∃ c₁ c₂ : F, c₁ • w₁ + c₂ • w₂ = v₁) ∧ (∃ d₁ d₂ : F, d₁ • w₁ + d₂ • w₂ = v₂) := by
  have hsub := congr_arg Projectivization.Subspace.submodule h
  simp only [submodule_lineSpan] at hsub
  exact ⟨Submodule.mem_span_pair.mp (hsub ▸ Submodule.subset_span (Or.inl rfl)),
    Submodule.mem_span_pair.mp (hsub ▸ Submodule.subset_span (Or.inr rfl))⟩

private lemma lineOfCell_injective {F : Type*} [Field F] :
    Function.Injective (lineOfCell (F := F)) := by
  intro x y hxy
  rcases x with ⟨a₁, a₂, u, v⟩ | ⟨a₁, a₂, u⟩ | ⟨a₁, a₂⟩ <;>
    rcases y with ⟨b₁, b₂, u', v'⟩ | ⟨b₁, b₂, u'⟩ | ⟨b₁, b₂⟩
  · obtain ⟨⟨c₁, c₂, hc⟩, ⟨d₁, d₂, hd⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 1 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 2
    have hd1 : d₁ = 0 := by simpa using congr_fun hd 1
    have hd2 : d₂ = 1 := by simpa using congr_fun hd 2
    have ha1 : b₁ = a₁ := by simpa [hc1, hc2] using congr_fun hc 0
    have hu : u' = u := by simpa [hc1, hc2] using congr_fun hc 3
    have ha2 : b₂ = a₂ := by simpa [hd1, hd2] using congr_fun hd 0
    have hv : v' = v := by simpa [hd1, hd2] using congr_fun hd 3
    subst ha1 ha2 hu hv; rfl
  · obtain ⟨_, ⟨c₁, c₂, hc⟩⟩ := mem_span_pair_of_lineSpan_eq hxy.symm
    have hc1 : c₁ = 0 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 2
    have h3 := congr_fun hc 3; simp [hc1, hc2] at h3
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨_, ⟨c₁, c₂, hc⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 0 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 2
    have h3 := congr_fun hc 3; simp [hc1, hc2] at h3
  · obtain ⟨⟨c₁, c₂, hc⟩, ⟨d₁, d₂, hd⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 1 := by simpa using congr_fun hc 1
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 3
    have hd1 : d₁ = 0 := by simpa using congr_fun hd 1
    have hd2 : d₂ = 1 := by simpa using congr_fun hd 3
    have ha1 : b₁ = a₁ := by simpa [hc1, hc2] using congr_fun hc 0
    have hu : u' = u := by simpa [hc1, hc2] using congr_fun hc 2
    have ha2 : b₂ = a₂ := by simpa [hd1, hd2] using congr_fun hd 0
    subst ha1 ha2 hu; rfl
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy.symm
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨⟨c₁, c₂, hc⟩, _⟩ := mem_span_pair_of_lineSpan_eq hxy.symm
    have h1 := congr_fun hc 1; simp at h1
  · obtain ⟨⟨c₁, c₂, hc⟩, ⟨d₁, d₂, hd⟩⟩ := mem_span_pair_of_lineSpan_eq hxy
    have hc1 : c₁ = 1 := by simpa using congr_fun hc 2
    have hc2 : c₂ = 0 := by simpa using congr_fun hc 3
    have hd1 : d₁ = 0 := by simpa using congr_fun hd 2
    have hd2 : d₂ = 1 := by simpa using congr_fun hd 3
    have ha1 : b₁ = a₁ := by simpa [hc1, hc2] using congr_fun hc 0
    have ha2 : b₂ = a₂ := by simpa [hd1, hd2] using congr_fun hd 0
    subst ha1 ha2; rfl

private lemma exists_lineOfCell {F : Type*} [Field F]
    {L : Projectivization.Subspace F (Fin 4 → F)} (hdim : Module.finrank F L.submodule = 2)
    (hP0 : fundamentalPoint 3 F 0 ∉ L) :
    ∃ x : LineCellType F, lineOfCell x = L := by
  have he0 : (Pi.single 0 (1 : F) : Fin 4 → F) ∉ L.submodule := fun hmem ↦
    hP0 ((Projectivization.Subspace.mem_submodule_iff L (pi_single_one_ne_zero 0)).mp hmem)
  have htail_inj : ∀ w ∈ L.submodule, w 1 = 0 → w 2 = 0 → w 3 = 0 → w = 0 := by
    intro w hw h1 h2 h3
    by_contra hw0
    have hw_eq : w = w 0 • (Pi.single 0 (1 : F) : Fin 4 → F) := by
      ext k; fin_cases k <;> simp [h1, h2, h3]
    have hw0_ne : w 0 ≠ 0 := fun h0 ↦ hw0 (by simpa [h0] using hw_eq)
    have hmem : (Pi.single 0 (1 : F) : Fin 4 → F) ∈ L.submodule := by
      have hsmul : (w 0)⁻¹ • w ∈ L.submodule := L.submodule.smul_mem (w 0)⁻¹ hw
      have heq : (w 0)⁻¹ • w = (Pi.single 0 (1 : F) : Fin 4 → F) := by
        ext k; fin_cases k
        · exact inv_mul_cancel₀ hw0_ne
        · simp [h1]
        · simp [h2]
        · simp [h3]
      rwa [heq] at hsmul
    exact he0 hmem
  have hspan_eq : ∀ {v₁ v₂ : Fin 4 → F}, v₁ ∈ L.submodule → v₂ ∈ L.submodule →
      Module.finrank F (lineSpan v₁ v₂).submodule = 2 → lineSpan v₁ v₂ = L := by
    intro v₁ v₂ hv₁ hv₂ h2
    apply Projectivization.Subspace.submodule.injective
    refine Submodule.eq_of_le_of_finrank_eq ?_ (h2.trans hdim.symm)
    rw [submodule_lineSpan, Submodule.span_le, Set.pair_subset_iff]
    exact ⟨hv₁, hv₂⟩
  by_cases hex1 : ∃ w ∈ L.submodule, w 1 ≠ 0
  · obtain ⟨w₁, hw₁, hw₁1⟩ := hex1
    let u₁ : Fin 4 → F := (w₁ 1)⁻¹ • w₁
    have hu₁_mem : u₁ ∈ L.submodule := L.submodule.smul_mem _ hw₁
    have hu₁1 : u₁ 1 = 1 := by simp [u₁, inv_mul_cancel₀ hw₁1]
    have hex_ind : ∃ w ∈ L.submodule, w 1 = 0 ∧ w ≠ 0 := by
      let f : L.submodule →ₗ[F] F :=
        { toFun := fun x ↦ x.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hker : 1 ≤ Module.finrank F (LinearMap.ker f) := by
        have hrn := LinearMap.finrank_range_add_finrank_ker f
        have hle : Module.finrank F (LinearMap.range f) ≤ 1 := by
          simpa using Submodule.finrank_le (LinearMap.range f)
        omega
      have hker_ne : LinearMap.ker f ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker; omega
      obtain ⟨⟨w, hw⟩, hwf, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
      exact ⟨w, hw, LinearMap.mem_ker.mp hwf, fun h ↦ hw0 (Subtype.ext h)⟩
    obtain ⟨w₂, hw₂, hw₂1, hw₂0⟩ := hex_ind
    by_cases hw₂2 : w₂ 2 ≠ 0
    · let v₂ : Fin 4 → F := (w₂ 2)⁻¹ • w₂
      have hv₂_mem : v₂ ∈ L.submodule := L.submodule.smul_mem _ hw₂
      have hv₂1 : v₂ 1 = 0 := by simp [v₂, hw₂1]
      have hv₂2 : v₂ 2 = 1 := by simp [v₂, inv_mul_cancel₀ hw₂2]
      let v₁ : Fin 4 → F := u₁ - u₁ 2 • v₂
      have hv₁_mem : v₁ ∈ L.submodule :=
        L.submodule.sub_mem hu₁_mem (L.submodule.smul_mem _ hv₂_mem)
      have hv₁_eq : v₁ = ![v₁ 0, 1, 0, v₁ 3] := by
        ext k; fin_cases k <;> simp [v₁, hu₁1, hv₂1, hv₂2]
      have hv₂_eq : v₂ = ![v₂ 0, 0, 1, v₂ 3] := by
        ext k; fin_cases k <;> simp [hv₂1, hv₂2]
      refine ⟨Sum.inl (v₁ 0, v₂ 0, v₁ 3, v₂ 3), ?_⟩
      exact hspan_eq (hv₁_eq ▸ hv₁_mem) (hv₂_eq ▸ hv₂_mem)
        (lineSpan_finrank_and_notMem (i := 1) (j := 2) (by decide) (by decide) rfl rfl rfl rfl).1
    · push Not at hw₂2
      have hw₂3 : w₂ 3 ≠ 0 := fun h3 ↦ hw₂0 (htail_inj w₂ hw₂ hw₂1 hw₂2 h3)
      let v₂ : Fin 4 → F := (w₂ 3)⁻¹ • w₂
      have hv₂_mem : v₂ ∈ L.submodule := L.submodule.smul_mem _ hw₂
      have hv₂1 : v₂ 1 = 0 := by simp [v₂, hw₂1]
      have hv₂2 : v₂ 2 = 0 := by simp [v₂, hw₂2]
      have hv₂3 : v₂ 3 = 1 := by simp [v₂, inv_mul_cancel₀ hw₂3]
      let v₁ : Fin 4 → F := u₁ - u₁ 3 • v₂
      have hv₁_mem : v₁ ∈ L.submodule :=
        L.submodule.sub_mem hu₁_mem (L.submodule.smul_mem _ hv₂_mem)
      have hv₁_eq : v₁ = ![v₁ 0, 1, v₁ 2, 0] := by
        ext k; fin_cases k <;> simp [v₁, hu₁1, hv₂1, hv₂2, hv₂3]
      have hv₂_eq : v₂ = ![v₂ 0, 0, 0, 1] := by
        ext k; fin_cases k <;> simp [hv₂1, hv₂2, hv₂3]
      refine ⟨Sum.inr (Sum.inl (v₁ 0, v₂ 0, v₁ 2)), ?_⟩
      exact hspan_eq (hv₁_eq ▸ hv₁_mem) (hv₂_eq ▸ hv₂_mem)
        (lineSpan_finrank_and_notMem (i := 1) (j := 3) (by decide) (by decide) rfl rfl rfl rfl).1
  · push Not at hex1
    let g : L.submodule →ₗ[F] (Fin 2 → F) :=
      { toFun := fun x ↦ ![x.1 2, x.1 3]
        map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
        map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
    have hg_inj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨w, hw⟩ hgw
      rw [LinearMap.mem_ker] at hgw
      exact Subtype.ext (htail_inj w hw (hex1 w hw)
        (by simpa [g] using congr_fun hgw 0) (by simpa [g] using congr_fun hgw 1))
    have hg_surj : Function.Surjective g := by
      rw [← LinearMap.range_eq_top]
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [LinearMap.finrank_range_of_inj hg_inj, hdim, Module.finrank_fin_fun]
    obtain ⟨⟨v₁, hv₁⟩, hv₁g⟩ := hg_surj ![1, 0]
    obtain ⟨⟨v₂, hv₂⟩, hv₂g⟩ := hg_surj ![0, 1]
    have hv₁_eq : v₁ = ![v₁ 0, 0, 1, 0] := by
      ext k; fin_cases k
      · rfl
      · exact hex1 v₁ hv₁
      · simpa [g] using congr_fun hv₁g 0
      · simpa [g] using congr_fun hv₁g 1
    have hv₂_eq : v₂ = ![v₂ 0, 0, 0, 1] := by
      ext k; fin_cases k
      · rfl
      · exact hex1 v₂ hv₂
      · simpa [g] using congr_fun hv₂g 0
      · simpa [g] using congr_fun hv₂g 1
    refine ⟨Sum.inr (Sum.inr (v₁ 0, v₂ 0)), ?_⟩
    exact hspan_eq (hv₁_eq ▸ hv₁) (hv₂_eq ▸ hv₂)
      (lineSpan_finrank_and_notMem (i := 2) (j := 3) (by decide) (by decide) rfl rfl rfl rfl).1

/-- Sum over all projective lines avoiding $P_0$ decomposed into the three Schubert cells. -/
theorem finsum_lines_eq_sum_cells {F : Type*} [Field F] [Fintype F]
    (g : Projectivization.Subspace F (Fin 4 → F) → ℝ) :
    (∑ᶠ L ∈ {W : Projectivization.Subspace F (Fin 4 → F) |
        Module.finrank F W.submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ W}, g L) =
      (∑ x : F × F × F × F, g (lineSpan ![x.1, 1, 0, x.2.2.1] ![x.2.1, 0, 1, x.2.2.2])) +
      ((∑ x : F × F × F, g (lineSpan ![x.1, 1, x.2.2, 0] ![x.2.1, 0, 0, 1])) +
       (∑ x : F × F, g (lineSpan ![x.1, 0, 1, 0] ![x.2, 0, 0, 1]))) := by
  classical
  have _ : Finite (Fin 4 → F) := Module.finite_of_finite F
  have _ : Finite (Projectivization.Subspace F (Fin 4 → F)) :=
    Finite.of_injective
      (fun W : Projectivization.Subspace F (Fin 4 → F) ↦ (W.submodule : Set (Fin 4 → F)))
      (SetLike.coe_injective.comp Projectivization.Subspace.submodule.injective)
  have hfin : ({W : Projectivization.Subspace F (Fin 4 → F) |
      Module.finrank F W.submodule = 2 ∧ fundamentalPoint 3 F 0 ∉ W} : Set _).Finite :=
    Set.toFinite _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have himg : hfin.toFinset = Finset.univ.map ⟨lineOfCell, lineOfCell_injective⟩ := by
    ext L; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_map, Finset.mem_univ,
      true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h2, hP0⟩ ↦ exists_lineOfCell h2 hP0, fun ⟨x, hx⟩ ↦ hx ▸ lineOfCell_mem x⟩
  rw [himg, Finset.sum_map]
  change ∑ x : LineCellType F, g (lineOfCell x) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]; rfl

private lemma supportSize_lineChartEquiv_none {F : Type*} [Field F] [DecidableEq F]
    {v₁ v₂ : Fin 4 → F} {i j : Fin 4}
    (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1) :
    supportSize (lineChartEquiv h1i h1j h2i h2j none).1 =
      (if v₂ 0 = 0 then 0 else 1) + (if v₂ 1 = 0 then 0 else 1) +
        (if v₂ 2 = 0 then 0 else 1) + (if v₂ 3 = 0 then 0 else 1) := by
  rw [lineChartEquiv_apply_val_priv, supportSize_mk_fin4]; rfl

private lemma supportSize_lineChartEquiv_some {F : Type*} [Field F] [DecidableEq F]
    {v₁ v₂ : Fin 4 → F} {i j : Fin 4}
    (h1i : v₁ i = 1) (h1j : v₁ j = 0) (h2i : v₂ i = 0) (h2j : v₂ j = 1) (t : F) :
    supportSize (lineChartEquiv h1i h1j h2i h2j (some t)).1 =
      (if v₁ 0 + t * v₂ 0 = 0 then 0 else 1) + (if v₁ 1 + t * v₂ 1 = 0 then 0 else 1) +
        (if v₁ 2 + t * v₂ 2 = 0 then 0 else 1) +
        (if v₁ 3 + t * v₂ 3 = 0 then 0 else 1) := by
  rw [lineChartEquiv_apply_val_priv, supportSize_mk_fin4]; rfl

/-- Projective point equivalence `Option F ≃ L` on a cell-3 line avoiding $P_0$. -/
noncomputable def cell3Equiv {F : Type*} [Field F] (a₁ a₂ : F) :
    Option F ≃ {Q : PG 3 F // Q ∈ lineSpan ![a₁, 0, 1, 0] ![a₂, 0, 0, 1]} :=
  lineChartEquiv (i := 2) (j := 3) rfl rfl rfl rfl

/-- Projective point equivalence `Option F ≃ L` on a cell-2 line avoiding $P_0$. -/
noncomputable def cell2Equiv {F : Type*} [Field F] (a₁ a₂ u : F) :
    Option F ≃ {Q : PG 3 F // Q ∈ lineSpan ![a₁, 1, u, 0] ![a₂, 0, 0, 1]} :=
  lineChartEquiv (i := 1) (j := 3) rfl rfl rfl rfl

/-- Projective point equivalence `Option F ≃ L` on a cell-1 line avoiding $P_0$. -/
noncomputable def cell1Equiv {F : Type*} [Field F] (a₁ a₂ u v : F) :
    Option F ≃ {Q : PG 3 F // Q ∈ lineSpan ![a₁, 1, 0, u] ![a₂, 0, 1, v]} :=
  lineChartEquiv (i := 1) (j := 2) rfl rfl rfl rfl

private lemma cell3Equiv_apply {F : Type*} [Field F] (a₁ a₂ : F) (x : Option F) :
    cell3Equiv a₁ a₂ x = lineChartEquiv (i := 2) (j := 3) rfl rfl rfl rfl x :=
  rfl

private lemma cell2Equiv_apply {F : Type*} [Field F] (a₁ a₂ u : F) (x : Option F) :
    cell2Equiv a₁ a₂ u x = lineChartEquiv (i := 1) (j := 3) rfl rfl rfl rfl x :=
  rfl

private lemma cell1Equiv_apply {F : Type*} [Field F] (a₁ a₂ u v : F) (x : Option F) :
    cell1Equiv a₁ a₂ u v x = lineChartEquiv (i := 1) (j := 2) rfl rfl rfl rfl x :=
  rfl

/-- Infinity point (`none`) of `cell3Equiv a₁ a₂`. -/
theorem cell3Equiv_none_eq_mk {F : Type*} [Field F] (a₁ a₂ : F)
    (hv : (![a₂, 0, 0, 1] : Fin 4 → F) ≠ 0) :
    (cell3Equiv a₁ a₂ none).1 = Projectivization.mk F ![a₂, 0, 0, 1] hv := by
  rw [cell3Equiv_apply]
  exact (lineChartEquiv_apply_val_priv (i := 2) (j := 3)
    (v₁ := ![a₁, 0, 1, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl none)

/-- Origin point (`some 0`) of `cell3Equiv a₁ a₂`. -/
theorem cell3Equiv_some_zero_eq_mk {F : Type*} [Field F] (a₁ a₂ : F)
    (hv : (![a₁, 0, 1, 0] : Fin 4 → F) ≠ 0) :
    (cell3Equiv a₁ a₂ (some 0)).1 = Projectivization.mk F ![a₁, 0, 1, 0] hv := by
  rw [cell3Equiv_apply]
  refine (lineChartEquiv_apply_val_priv (i := 2) (j := 3)
    (v₁ := ![a₁, 0, 1, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl (some 0)).trans ?_
  simp only [lineChartVec_some, zero_smul, add_zero]

/-- Infinity point (`none`) of `cell2Equiv a₁ a₂ u`. -/
theorem cell2Equiv_none_eq_mk {F : Type*} [Field F] (a₁ a₂ u : F)
    (hv : (![a₂, 0, 0, 1] : Fin 4 → F) ≠ 0) :
    (cell2Equiv a₁ a₂ u none).1 = Projectivization.mk F ![a₂, 0, 0, 1] hv := by
  rw [cell2Equiv_apply]
  exact (lineChartEquiv_apply_val_priv (i := 1) (j := 3)
    (v₁ := ![a₁, 1, u, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl none)

/-- Origin point (`some 0`) of `cell2Equiv a₁ a₂ u`. -/
theorem cell2Equiv_some_zero_eq_mk {F : Type*} [Field F] (a₁ a₂ u : F)
    (hv : (![a₁, 1, u, 0] : Fin 4 → F) ≠ 0) :
    (cell2Equiv a₁ a₂ u (some 0)).1 = Projectivization.mk F ![a₁, 1, u, 0] hv := by
  rw [cell2Equiv_apply]
  refine (lineChartEquiv_apply_val_priv (i := 1) (j := 3)
    (v₁ := ![a₁, 1, u, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl (some 0)).trans ?_
  simp only [lineChartVec_some, zero_smul, add_zero]

/-- Infinity point (`none`) of `cell1Equiv a₁ a₂ u v`. -/
theorem cell1Equiv_none_eq_mk {F : Type*} [Field F] (a₁ a₂ u v : F)
    (hv : (![a₂, 0, 1, v] : Fin 4 → F) ≠ 0) :
    (cell1Equiv a₁ a₂ u v none).1 = Projectivization.mk F ![a₂, 0, 1, v] hv := by
  rw [cell1Equiv_apply]
  exact (lineChartEquiv_apply_val_priv (i := 1) (j := 2)
    (v₁ := ![a₁, 1, 0, u]) (v₂ := ![a₂, 0, 1, v]) rfl rfl rfl rfl none)

/-- Origin point (`some 0`) of `cell1Equiv a₁ a₂ u v`. -/
theorem cell1Equiv_some_zero_eq_mk {F : Type*} [Field F] (a₁ a₂ u v : F)
    (hv : (![a₁, 1, 0, u] : Fin 4 → F) ≠ 0) :
    (cell1Equiv a₁ a₂ u v (some 0)).1 = Projectivization.mk F ![a₁, 1, 0, u] hv := by
  rw [cell1Equiv_apply]
  refine (lineChartEquiv_apply_val_priv (i := 1) (j := 2)
    (v₁ := ![a₁, 1, 0, u]) (v₂ := ![a₂, 0, 1, v]) rfl rfl rfl rfl (some 0)).trans ?_
  simp only [lineChartVec_some, zero_smul, add_zero]

/-- Support size of the infinity point (`none`) in the cell-3 line chart. -/
theorem supportSize_cell3_none {F : Type*} [Field F] [DecidableEq F] (a₁ a₂ : F) :
    supportSize (cell3Equiv a₁ a₂ none).1 = (if a₂ = 0 then 0 else 1) + 1 := by
  rw [cell3Equiv_apply]
  refine (supportSize_lineChartEquiv_none (i := 2) (j := 3)
    (v₁ := ![a₁, 0, 1, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl).trans ?_
  by_cases ha2 : a₂ = 0 <;> simp [ha2]

/-- Support size of an affine point (`some t`) in the cell-3 line chart. -/
theorem supportSize_cell3_some {F : Type*} [Field F] [DecidableEq F] (a₁ a₂ t : F) :
    supportSize (cell3Equiv a₁ a₂ (some t)).1 =
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) := by
  rw [cell3Equiv_apply]
  refine (supportSize_lineChartEquiv_some (i := 2) (j := 3)
    (v₁ := ![a₁, 0, 1, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl t).trans ?_
  by_cases h1 : a₁ + t * a₂ = 0 <;> by_cases h2 : t = 0 <;> simp [h1, h2]

/-- Support size of the infinity point (`none`) in the cell-2 line chart. -/
theorem supportSize_cell2_none {F : Type*} [Field F] [DecidableEq F] (a₁ a₂ u : F) :
    supportSize (cell2Equiv a₁ a₂ u none).1 = (if a₂ = 0 then 0 else 1) + 1 := by
  rw [cell2Equiv_apply]
  refine (supportSize_lineChartEquiv_none (i := 1) (j := 3)
    (v₁ := ![a₁, 1, u, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl).trans ?_
  by_cases ha2 : a₂ = 0 <;> simp [ha2]

/-- Support size of an affine point (`some t`) in the cell-2 line chart. -/
theorem supportSize_cell2_some {F : Type*} [Field F] [DecidableEq F] (a₁ a₂ u t : F) :
    supportSize (cell2Equiv a₁ a₂ u (some t)).1 =
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
        (if t = 0 then 0 else 1) := by
  rw [cell2Equiv_apply]
  refine (supportSize_lineChartEquiv_some (i := 1) (j := 3)
    (v₁ := ![a₁, 1, u, 0]) (v₂ := ![a₂, 0, 0, 1]) rfl rfl rfl rfl t).trans ?_
  by_cases h1 : a₁ + t * a₂ = 0 <;> by_cases h2 : u = 0 <;> by_cases h3 : t = 0 <;>
    simp [h1, h2, h3]

/-- Support size of the infinity point (`none`) in the cell-1 line chart. -/
theorem supportSize_cell1_none {F : Type*} [Field F] [DecidableEq F] (a₁ a₂ u v : F) :
    supportSize (cell1Equiv a₁ a₂ u v none).1 =
      (if a₂ = 0 then 0 else 1) + 1 + (if v = 0 then 0 else 1) := by
  rw [cell1Equiv_apply]
  refine (supportSize_lineChartEquiv_none (i := 1) (j := 2)
    (v₁ := ![a₁, 1, 0, u]) (v₂ := ![a₂, 0, 1, v]) rfl rfl rfl rfl).trans ?_
  by_cases ha2 : a₂ = 0 <;> by_cases hv : v = 0 <;> simp [ha2, hv]

/-- Support size of an affine point (`some t`) in the cell-1 line chart. -/
theorem supportSize_cell1_some {F : Type*} [Field F] [DecidableEq F] (a₁ a₂ u v t : F) :
    supportSize (cell1Equiv a₁ a₂ u v (some t)).1 =
      (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
        (if u + t * v = 0 then 0 else 1) := by
  rw [cell1Equiv_apply]
  refine (supportSize_lineChartEquiv_some (i := 1) (j := 2)
    (v₁ := ![a₁, 1, 0, u]) (v₂ := ![a₂, 0, 1, v]) rfl rfl rfl rfl t).trans ?_
  by_cases h1 : a₁ + t * a₂ = 0 <;> by_cases h2 : t = 0 <;> by_cases h3 : u + t * v = 0 <;>
    simp [h1, h2, h3]

/-- Number of fundamental points on a cell-3 projective line. -/
theorem card_cell3_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a₁ a₂ : F) :
    (Finset.univ.filter (fun x : Option F ↦ supportSize (cell3Equiv a₁ a₂ x).1 = 1)).card =
      (if a₂ = 0 then 1 else 0) + (if a₁ = 0 then 1 else 0) := by
  rw [card_filter_option_split]
  simp only [supportSize_cell3_none, supportSize_cell3_some]
  congr 1
  · by_cases ha2 : a₂ = 0 <;> simp [ha2]
  · rw [show Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) = 1) =
        if a₁ = 0 then {0} else ∅ by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> simp [ht, ha1]]
    by_cases ha1 : a₁ = 0 <;> simp [ha1]

/-- Number of fundamental points on a cell-2 projective line. -/
theorem card_cell2_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a₁ a₂ u : F) :
    (Finset.univ.filter (fun x : Option F ↦ supportSize (cell2Equiv a₁ a₂ u x).1 = 1)).card =
      (if a₂ = 0 then 1 else 0) + (if a₁ = 0 ∧ u = 0 then 1 else 0) := by
  rw [card_filter_option_split]
  simp only [supportSize_cell2_none, supportSize_cell2_some]
  congr 1
  · by_cases ha2 : a₂ = 0 <;> simp [ha2]
  · rw [show Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if u = 0 then 0 else 1) +
          (if t = 0 then 0 else 1) = 1) =
        if a₁ = 0 ∧ u = 0 then {0} else ∅ by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;>
        simp [ht, ha1, hu]]
    by_cases h : a₁ = 0 ∧ u = 0 <;> simp [h]

/-- Number of fundamental points on a cell-1 projective line. -/
theorem card_cell1_one {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a₁ a₂ u v : F) :
    (Finset.univ.filter (fun x : Option F ↦
      supportSize (cell1Equiv a₁ a₂ u v x).1 = 1)).card =
      (if a₂ = 0 ∧ v = 0 then 1 else 0) + (if a₁ = 0 ∧ u = 0 then 1 else 0) := by
  rw [card_filter_option_split]
  simp only [supportSize_cell1_none, supportSize_cell1_some]
  congr 1
  · by_cases ha2 : a₂ = 0 <;> by_cases hv : v = 0 <;> simp [ha2, hv]
  · rw [show Finset.univ.filter (fun t : F ↦
        (if a₁ + t * a₂ = 0 then 0 else 1) + 1 + (if t = 0 then 0 else 1) +
          (if u + t * v = 0 then 0 else 1) = 1) =
        if a₁ = 0 ∧ u = 0 then {0} else ∅ by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases ht : t = 0 <;> by_cases ha1 : a₁ = 0 <;> by_cases hu : u = 0 <;>
        simp [ht, ha1, hu] <;> omega]
    by_cases h : a₁ = 0 ∧ u = 0 <;> simp [h]

end LineCells

end Papers.arxiv_2608_19550
