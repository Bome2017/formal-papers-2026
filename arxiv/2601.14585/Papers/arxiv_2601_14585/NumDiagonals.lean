module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakamigawa, "Star Decompositions of
   a Cyclic Polygon", arXiv:2601.14585, https://arxiv.org/abs/2601.14585. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_14585.StarSubdivision

/-!
# Number of Diagonals in a Maximal Star Decomposition

Formalization of Theorem `thm_num_diagonals` and supporting star-decomposition linkable-pair
partition and maximality criteria from Tomoki Nakamigawa, *Star Decompositions of a Cyclic
Polygon* (`arXiv:2601.14585`).

## Main declarations

- `CyclicPolygon.IsStarDecomp.exists_unique_star_splitting_angle`:
  every non-diagonal chord splitting the interior angle of `P` at `u` splits the interior angle
  of a unique star of the decomposition at `u`.
- `CyclicPolygon.IsStarDecomp.exists_unique_stars_of_mem_directedDiags_sdiff`:
  every directed unused linkable pair `(u, v)` of `P` belongs to a unique ordered pair of
  distinct stars `(S₁, S₂)` in the decomposition.
- `CyclicPolygon.IsStarDecomp.two_mul_card_linkablePairs_sdiff`:
  exact partition identity counting `2 * (P.linkablePairs \ D).card` as the sum of
  `(linkableBetweenPairs S₁ S₂).card` over all ordered pairs of distinct stars.
- `CyclicPolygon.IsMaximalStarDecomp.card_linkableBetweenPairs_eq_one`:
  in a maximal star decomposition, every pair of distinct stars has exactly one linkable pair.
- `CyclicPolygon.IsStarDecomp.card_le_num_diagonals`,
  `CyclicPolygon.isMaximalStarDecomp_iff_card_linkableBetweenPairs_eq_one`,
  `CyclicPolygon.isMaximalStarDecomp_iff_card_eq`:
  global upper bound on the number of diagonals in any star decomposition and equivalent
  characterizations of maximality.
- `CyclicPolygon.thm_num_diagonals_add`, `CyclicPolygon.thm_num_diagonals`:
  exact diagonal count `p - (n - 2 * r) * (n - 2 * r - 1) / 2` for every maximal star
  decomposition.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Sections 1 and 2):
  - Theorem \ref{thm_num_diagonals}: `CyclicPolygon.thm_num_diagonals`,
    `CyclicPolygon.thm_num_diagonals_add`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set

namespace CyclicPolygon

section NumDiagonalsSection

private lemma fNext_mem_star_edges {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S : CyclicPolygon} (hS : S ∈ P.starDecompStars D)
    {e : Circle × Circle} (he : e ∈ S.edges) : P.fNext D e ∈ S.edges := by
  obtain ⟨e₀, _, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
  exact fNext_mem_orbit hD.1 he

/-- For any star decomposition `D` of `P`, any vertex `u ∈ P.vertices`, and any point `v`
splitting the interior angle of `P` at `u` such that `s(u, v) ∉ D`, there is a unique star
`S ∈ P.starDecompStars D` containing `u` whose interior angle at `u` is split by `v`. -/
theorem IsStarDecomp.exists_unique_star_splitting_angle {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D) {u v : Circle}
    (hu : u ∈ P.vertices) (huv : Circle.IsStrictCyclicTriple (P.next u) v (P.prev u))
    (hnotD : s(u, v) ∉ D) :
    ∃! S : CyclicPolygon, S ∈ P.starDecompStars D ∧ u ∈ S.vertices ∧
      Circle.IsStrictCyclicTriple (S.next u) v (S.prev u) := by
  classical
  have htrP : 0 < Circle.angleDiff u (P.next u) ∧
      Circle.angleDiff u (P.next u) < Circle.angleDiff u (P.prev u) :=
    Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
      (P.prev_vertex_next_isStrictCyclicTriple hu).rotate
  have hv_ang : Circle.angleDiff u (P.next u) < Circle.angleDiff u v ∧
      Circle.angleDiff u v < Circle.angleDiff u (P.prev u) :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htrP.2).mp huv
  let cands : Finset Circle :=
    P.vertices.filter fun w ↦ (w, u) ∈ P.allEdges D ∧ Circle.angleDiff u v < Circle.angleDiff u w
  have hcands_ne : cands.Nonempty := by
    refine ⟨P.prev u, Finset.mem_filter.mpr ⟨P.prev_mem hu, ?_, hv_ang.2⟩⟩
    exact mem_allEdges_iff.mpr (Or.inl (P.prev_edge_mem hu))
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ := Finset.exists_min_image cands (Circle.angleDiff u) hcands_ne
  obtain ⟨_, hw₀_edge, hw₀_gt⟩ := Finset.mem_filter.mp hw₀_mem
  have hfn := fNext_spec hD.1 hw₀_edge
  set w₁ := (P.fNext D (w₀, u)).2
  have hfn_eq : P.fNext D (w₀, u) = (u, w₁) := Prod.ext hfn.1 rfl
  have hw₁_edge : (u, w₁) ∈ P.allEdges D := hfn_eq ▸ hfn.2.1
  have hw₁_ang : 0 < Circle.angleDiff u w₁ ∧
      Circle.angleDiff u w₁ < Circle.angleDiff u w₀ :=
    Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hfn.2.2.1.rotate
  have hw₁_ne_v : w₁ ≠ v := by
    intro heq
    rw [heq] at hw₁_edge
    rcases mem_allEdges_iff.mp hw₁_edge with hP | hdiag
    · have hv_eq : v = P.next u := eq_next_of_edge_mem hP
      rw [hv_eq] at hv_ang
      exact lt_irrefl _ hv_ang.1
    · exact hnotD ((mem_directedDiags_of_subset hD.1).mp hdiag)
  have hw₁_lt_v : Circle.angleDiff u w₁ < Circle.angleDiff u v := by
    by_contra hnot_lt
    have hv_lt_w₁ : Circle.angleDiff u v < Circle.angleDiff u w₁ :=
      lt_of_le_of_ne (not_lt.mp hnot_lt) (Circle.angleDiff_ne_of_ne hw₁_ne_v).symm
    have hw₁_not_P : (u, w₁) ∉ P.edges := by
      intro hP
      have hw₁_next : w₁ = P.next u := eq_next_of_edge_mem hP
      rw [hw₁_next] at hv_lt_w₁
      exact (hv_ang.1.trans hv_lt_w₁).false
    have hw₁_diag : (u, w₁) ∈ directedDiags D :=
      (mem_allEdges_iff.mp hw₁_edge).resolve_left hw₁_not_P
    have hw₁_in : (w₁, u) ∈ P.allEdges D :=
      mem_allEdges_iff.mpr (Or.inr (mem_directedDiags_symm hw₁_diag))
    have hw₁_v : w₁ ∈ P.vertices := (mem_vertices_of_mem_allEdges hD.1 hw₁_edge).2
    have hw₁_cand : w₁ ∈ cands := Finset.mem_filter.mpr ⟨hw₁_v, hw₁_in, hv_lt_w₁⟩
    exact (hw₁_ang.2.trans_le (hw₀_min w₁ hw₁_cand)).false
  obtain ⟨S, hS_mem, hw₀_S⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ hw₀_edge)
  have huS : u ∈ S.vertices := (S.edges_subset _ hw₀_S).2
  have hS_prev : S.prev u = w₀ := (eq_prev_of_edge_mem hw₀_S).symm
  have hw₁_S : (u, w₁) ∈ S.edges := hfn_eq ▸ fNext_mem_star_edges hD hS_mem hw₀_S
  have hS_next : S.next u = w₁ := (eq_next_of_edge_mem hw₁_S).symm
  have hS_split : Circle.IsStrictCyclicTriple (S.next u) v (S.prev u) := by
    rw [hS_next, hS_prev]
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hw₁_ang.2).mpr ⟨hw₁_lt_v, hw₀_gt⟩
  refine ⟨S, ⟨hS_mem, huS, hS_split⟩, ?_⟩
  rintro T ⟨hT_mem, huT, hT_split⟩
  by_contra hTS
  have hov : AreOverlapped (T.prev u) u (T.next u) (S.prev u) u (S.next u) :=
    ⟨rfl, v, Or.inr hT_split, Or.inr hS_split⟩
  exact hD.areIndependent T hT_mem S hS_mem hTS u huT huS hov

/-- Every directed unused linkable pair `(u, v) ∈ directedDiags (P.linkablePairs \ D)` links a
unique ordered pair of distinct stars `(S₁, S₂)` in `P.starDecompStars D`. -/
theorem IsStarDecomp.exists_unique_stars_of_mem_directedDiags_sdiff {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)] (hD : P.IsStarDecomp D) {u v : Circle}
    (huv : (u, v) ∈ directedDiags (P.linkablePairs \ D)) :
    ∃! p : CyclicPolygon × CyclicPolygon,
      p.1 ∈ P.starDecompStars D ∧ p.2 ∈ P.starDecompStars D ∧ p.1 ≠ p.2 ∧
        IsLinkableBetween p.1 p.2 u v := by
  have hs_sdiff : s(u, v) ∈ P.linkablePairs \ D :=
    (mem_directedDiags_of_subset Finset.sdiff_subset).mp huv
  obtain ⟨hs_link, hs_notD⟩ := Finset.mem_sdiff.mp hs_sdiff
  have hlink : P.IsLinkable u v := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp hs_link)
  have hs_notD_vu : s(v, u) ∉ D := by
    rwa [Sym2.eq_swap]
  obtain ⟨S₁, ⟨hS₁_mem, hu₁, hsplit₁⟩, hS₁_uniq⟩ :=
    hD.exists_unique_star_splitting_angle hlink.1 hlink.2.2.1 hs_notD
  obtain ⟨S₂, ⟨hS₂_mem, hv₂, hsplit₂⟩, hS₂_uniq⟩ :=
    hD.exists_unique_star_splitting_angle hlink.2.1 hlink.2.2.2 hs_notD_vu
  have hne : S₁ ≠ S₂ := by
    rintro rfl
    exact (hD.star_of_mem hS₁_mem).not_isLinkable u v ⟨hu₁, hv₂, hsplit₁, hsplit₂⟩
  refine ⟨(S₁, S₂), ⟨hS₁_mem, hS₂_mem, hne, hu₁, hv₂, hsplit₁, hsplit₂⟩, ?_⟩
  rintro ⟨T₁, T₂⟩ ⟨hT₁_mem, hT₂_mem, _, hT_link⟩
  exact Prod.ext
    (hS₁_uniq T₁ ⟨hT₁_mem, hT_link.1, hT_link.2.2.1⟩)
    (hS₂_uniq T₂ ⟨hT₂_mem, hT_link.2.1, hT_link.2.2.2⟩)

/-- Exact partition identity: twice the number of unused linkable pairs `P.linkablePairs \ D`
equals the sum of `(linkableBetweenPairs S₁ S₂).card` over all ordered pairs of distinct stars
`S₁, S₂ ∈ P.starDecompStars D`. -/
theorem IsStarDecomp.two_mul_card_linkablePairs_sdiff {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} [DecidableEq (Sym2 Circle)] [DecidableEq CyclicPolygon]
    (hD : P.IsStarDecomp D) :
    2 * (P.linkablePairs \ D).card =
      ∑ S₁ ∈ P.starDecompStars D, ∑ S₂ ∈ (P.starDecompStars D).erase S₁,
        (linkableBetweenPairs S₁ S₂).card := by
  classical
  set stars := P.starDecompStars D
  have hcard_dir : 2 * (P.linkablePairs \ D).card =
      (directedDiags (P.linkablePairs \ D)).card :=
    (card_directedDiags_of_subset Finset.sdiff_subset).symm
  have hmem_sdiff : ∀ {S₁ S₂ : CyclicPolygon} {e : Circle × Circle},
      S₁ ∈ stars → S₂ ∈ stars → e ∈ linkableBetweenPairs S₁ S₂ →
        e ∈ directedDiags (P.linkablePairs \ D) := by
    intro S₁ S₂ ⟨u, v⟩ hS₁ hS₂ he
    have hlink : IsLinkableBetween S₁ S₂ u v := mem_linkableBetweenPairs_iff.mp he
    obtain ⟨hlinkP, hnotD⟩ := isLinkableBetween_mem_sdiff hD hS₁ hS₂ hlink
    exact (mem_directedDiags_of_subset Finset.sdiff_subset).mpr
      (Finset.mem_sdiff.mpr ⟨hlinkP, hnotD⟩)
  have hpart : directedDiags (P.linkablePairs \ D) =
      stars.biUnion fun S₁ ↦ (stars.erase S₁).biUnion fun S₂ ↦ linkableBetweenPairs S₁ S₂ := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_erase]
    constructor
    · intro huv
      obtain ⟨⟨S₁, S₂⟩, ⟨hS₁, hS₂, hne, hlink⟩, _⟩ :=
        hD.exists_unique_stars_of_mem_directedDiags_sdiff huv
      exact ⟨S₁, hS₁, S₂, ⟨hne.symm, hS₂⟩, mem_linkableBetweenPairs_iff.mpr hlink⟩
    · rintro ⟨S₁, hS₁, S₂, ⟨_, hS₂⟩, huv⟩
      exact hmem_sdiff hS₁ hS₂ huv
  have hdisj_outer : Set.Pairwise (stars : Set CyclicPolygon) fun S₁ S₁' ↦
      Disjoint ((stars.erase S₁).biUnion fun S₂ ↦ linkableBetweenPairs S₁ S₂)
        ((stars.erase S₁').biUnion fun S₂' ↦ linkableBetweenPairs S₁' S₂') := by
    intro S₁ hS₁ S₁' hS₁' hne
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ he₁ he₁'
    simp only [Finset.mem_biUnion, Finset.mem_erase] at he₁ he₁'
    obtain ⟨S₂, ⟨h21, hS₂⟩, huv₁⟩ := he₁
    obtain ⟨S₂', ⟨h21', hS₂'⟩, huv₁'⟩ := he₁'
    have hdir := hmem_sdiff hS₁ hS₂ huv₁
    have huniq := hD.exists_unique_stars_of_mem_directedDiags_sdiff hdir
    have heq : (S₁, S₂) = (S₁', S₂') := huniq.unique
      ⟨hS₁, hS₂, h21.symm, mem_linkableBetweenPairs_iff.mp huv₁⟩
      ⟨hS₁', hS₂', h21'.symm, mem_linkableBetweenPairs_iff.mp huv₁'⟩
    exact hne (Prod.ext_iff.mp heq).1
  have hdisj_inner : ∀ S₁ ∈ stars,
      Set.Pairwise ((stars.erase S₁) : Set CyclicPolygon) fun S₂ S₂' ↦
        Disjoint (linkableBetweenPairs S₁ S₂) (linkableBetweenPairs S₁ S₂') := by
    intro S₁ hS₁ S₂ hS₂ S₂' hS₂' hne
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ he he'
    obtain ⟨h21, hS₂_mem⟩ := Finset.mem_erase.mp hS₂
    obtain ⟨h21', hS₂'_mem⟩ := Finset.mem_erase.mp hS₂'
    have hdir := hmem_sdiff hS₁ hS₂_mem he
    have huniq := hD.exists_unique_stars_of_mem_directedDiags_sdiff hdir
    have heq : (S₁, S₂) = (S₁, S₂') := huniq.unique
      ⟨hS₁, hS₂_mem, h21.symm, mem_linkableBetweenPairs_iff.mp he⟩
      ⟨hS₁, hS₂'_mem, h21'.symm, mem_linkableBetweenPairs_iff.mp he'⟩
    exact hne (Prod.ext_iff.mp heq).2
  rw [hcard_dir, hpart, Finset.card_biUnion hdisj_outer]
  exact Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.card_biUnion (hdisj_inner S₁ hS₁)

/-- In a maximal star decomposition `D`, every pair of distinct stars `S₁, S₂` has exactly one
linkable pair between them. -/
theorem IsMaximalStarDecomp.card_linkableBetweenPairs_eq_one {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D) (hne : S₁ ≠ S₂) :
    (linkableBetweenPairs S₁ S₂).card = 1 := by
  classical
  have hodd : Odd (linkableBetweenPairs S₁ S₂).card :=
    (la_linkable_pairs_of_two_stars (hD.1.star_of_mem hS₁) (hD.1.star_of_mem hS₂)
      (hD.1.areIndependent.mutuallyIndependent hS₁ hS₂ hne)).1
  have hpos : 1 ≤ (linkableBetweenPairs S₁ S₂).card := by
    obtain ⟨k, hk⟩ := hodd
    omega
  by_contra hne1
  have hgt : 1 < (linkableBetweenPairs S₁ S₂).card := lt_of_le_of_ne hpos (Ne.symm hne1)
  obtain ⟨⟨u₁, u₂⟩, hu_mem, ⟨v₁, v₂⟩, hv_mem, huv_ne⟩ := Finset.one_lt_card.mp hgt
  have hu : IsLinkableBetween S₁ S₂ u₁ u₂ := mem_linkableBetweenPairs_iff.mp hu_mem
  have hv : IsLinkableBetween S₁ S₂ v₁ v₂ := mem_linkableBetweenPairs_iff.mp hv_mem
  obtain ⟨hD'_decomp, _, hu_notD, _, _⟩ :=
    hD.1.starSubdivision hS₁ hS₂ hne hu hv huv_ne
  set D' : Finset (Sym2 Circle) := insert s(u₁, u₂) (insert s(v₁, v₂) D)
  have hssub : D ⊂ D' := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨(Finset.subset_insert _ _).trans (Finset.subset_insert _ _), ?_⟩
    intro heq
    exact hu_notD (heq ▸ Finset.mem_insert_self s(u₁, u₂) _)
  exact hD.2 D' hssub hD'_decomp

private lemma sum_ones_offDiag_stars {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    [DecidableEq CyclicPolygon] (hD : P.IsStarDecomp D) :
    ∑ S₁ ∈ P.starDecompStars D, ∑ _S₂ ∈ (P.starDecompStars D).erase S₁, (1 : ℕ) =
      (P.vertices.card - 2 * P.rotationNumber) *
        (P.vertices.card - 2 * P.rotationNumber - 1) := by
  set stars := P.starDecompStars D
  calc
    ∑ S₁ ∈ stars, ∑ _S₂ ∈ stars.erase S₁, (1 : ℕ)
        = ∑ S₁ ∈ stars, (stars.erase S₁).card := by
          refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
    _ = ∑ _S₁ ∈ stars, (stars.card - 1) :=
          Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.card_erase_of_mem hS₁
    _ = stars.card * (stars.card - 1) := by
          simp only [Finset.sum_const, smul_eq_mul]
    _ = (P.vertices.card - 2 * P.rotationNumber) *
          (P.vertices.card - 2 * P.rotationNumber - 1) := by
          rw [la_num_stars hD]

private lemma two_mul_choose_two (s : ℕ) : 2 * (s * (s - 1) / 2) = s * (s - 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self s))

/-- Every star decomposition `D` of `P` has at most
`P.linkablePairs.card - (n - 2 * r) * (n - 2 * r - 1) / 2` diagonals, expressed in additive form
without natural-number subtraction truncation. -/
theorem IsStarDecomp.card_le_num_diagonals {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) :
    D.card + (P.vertices.card - 2 * P.rotationNumber) *
      (P.vertices.card - 2 * P.rotationNumber - 1) / 2 ≤ P.linkablePairs.card := by
  classical
  set s := P.vertices.card - 2 * P.rotationNumber
  have hle_sum : s * (s - 1) ≤ 2 * (P.linkablePairs \ D).card := by
    rw [hD.two_mul_card_linkablePairs_sdiff, ← sum_ones_offDiag_stars hD]
    refine Finset.sum_le_sum fun S₁ hS₁ ↦ Finset.sum_le_sum fun S₂ hS₂ ↦ ?_
    obtain ⟨hne, hS₂_mem⟩ := Finset.mem_erase.mp hS₂
    have hodd : Odd (linkableBetweenPairs S₁ S₂).card :=
      (la_linkable_pairs_of_two_stars (hD.star_of_mem hS₁) (hD.star_of_mem hS₂_mem)
        (hD.areIndependent.mutuallyIndependent hS₁ hS₂_mem hne.symm)).1
    obtain ⟨k, hk⟩ := hodd
    omega
  have htwo := two_mul_choose_two s
  have hle_sdiff : s * (s - 1) / 2 ≤ (P.linkablePairs \ D).card := by omega
  have hcard_sdiff : (P.linkablePairs \ D).card + D.card = P.linkablePairs.card :=
    Finset.card_sdiff_add_card_eq_card hD.1
  omega

/-- A star decomposition `D` of `P` is maximal if and only if its diagonal count attains the
upper bound `D.card + (n - 2 * r) * (n - 2 * r - 1) / 2 = P.linkablePairs.card`. -/
theorem isMaximalStarDecomp_iff_card_eq {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) :
    P.IsMaximalStarDecomp D ↔
      D.card + (P.vertices.card - 2 * P.rotationNumber) *
        (P.vertices.card - 2 * P.rotationNumber - 1) / 2 = P.linkablePairs.card := by
  classical
  set s := P.vertices.card - 2 * P.rotationNumber
  constructor
  · intro hmax
    have hsum_eq : 2 * (P.linkablePairs \ D).card = s * (s - 1) := by
      rw [hD.two_mul_card_linkablePairs_sdiff, ← sum_ones_offDiag_stars hD]
      refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
      obtain ⟨hne, hS₂_mem⟩ := Finset.mem_erase.mp hS₂
      exact hmax.card_linkableBetweenPairs_eq_one hS₁ hS₂_mem hne.symm
    have htwo := two_mul_choose_two s
    have hcard_sdiff : (P.linkablePairs \ D).card + D.card = P.linkablePairs.card :=
      Finset.card_sdiff_add_card_eq_card hD.1
    omega
  · intro hcard
    refine ⟨hD, fun D' hssub hD' ↦ ?_⟩
    have hlt : D.card < D'.card := Finset.card_lt_card hssub
    have hle : D'.card + s * (s - 1) / 2 ≤ P.linkablePairs.card := hD'.card_le_num_diagonals
    omega

/-- A star decomposition `D` of `P` is maximal if and only if every pair of distinct stars in
`P.starDecompStars D` has exactly one linkable pair between them. -/
theorem isMaximalStarDecomp_iff_card_linkableBetweenPairs_eq_one {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D) :
    P.IsMaximalStarDecomp D ↔
      ∀ S₁ ∈ P.starDecompStars D, ∀ S₂ ∈ P.starDecompStars D, S₁ ≠ S₂ →
        (linkableBetweenPairs S₁ S₂).card = 1 := by
  classical
  constructor
  · intro hmax S₁ hS₁ S₂ hS₂ hne
    exact hmax.card_linkableBetweenPairs_eq_one hS₁ hS₂ hne
  · intro hall
    rw [isMaximalStarDecomp_iff_card_eq hD]
    set s := P.vertices.card - 2 * P.rotationNumber
    have hsum_eq : 2 * (P.linkablePairs \ D).card = s * (s - 1) := by
      rw [hD.two_mul_card_linkablePairs_sdiff, ← sum_ones_offDiag_stars hD]
      refine Finset.sum_congr rfl fun S₁ hS₁ ↦ Finset.sum_congr rfl fun S₂ hS₂ ↦ ?_
      obtain ⟨hne, hS₂_mem⟩ := Finset.mem_erase.mp hS₂
      exact hall S₁ hS₁ S₂ hS₂_mem hne.symm
    have htwo := two_mul_choose_two s
    have hcard_sdiff : (P.linkablePairs \ D).card + D.card = P.linkablePairs.card :=
      Finset.card_sdiff_add_card_eq_card hD.1
    omega

/-- **Theorem (`thm_num_diagonals`, additive form)**: Every maximal star decomposition `D` of a
cyclic polygon `P` with `n` vertices, `p` linkable pairs, and rotation number `r` satisfies
`D.card + (n - 2 * r) * (n - 2 * r - 1) / 2 = p`. -/
theorem thm_num_diagonals_add {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) :
    D.card + (P.vertices.card - 2 * P.rotationNumber) *
      (P.vertices.card - 2 * P.rotationNumber - 1) / 2 = P.linkablePairs.card :=
  (isMaximalStarDecomp_iff_card_eq hD.1).mp hD

/-- **Theorem (`thm_num_diagonals`)**: Every maximal star decomposition `D` of a cyclic polygon
`P` with `n` vertices, `p` linkable pairs, and rotation number `r` contains exactly
`p - (n - 2 * r) * (n - 2 * r - 1) / 2` diagonals. -/
theorem thm_num_diagonals {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) :
    D.card = P.linkablePairs.card -
      (P.vertices.card - 2 * P.rotationNumber) *
        (P.vertices.card - 2 * P.rotationNumber - 1) / 2 := by
  have hadd := thm_num_diagonals_add hD
  omega

end NumDiagonalsSection

end CyclicPolygon

end Papers.arxiv_2601_14585
