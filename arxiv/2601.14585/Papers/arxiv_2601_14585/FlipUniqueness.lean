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

public import Papers.arxiv_2601_14585.NumDiagonals
public import Papers.arxiv_2601_14585.DiagonalFlip

/-!
# Uniqueness of Diagonal Flips in Maximal Star Decompositions

Formalization of Theorem `thm_flip_uniqueness` from Sections 1 and 2 of Tomoki Nakamigawa,
*Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`): for any maximal star decomposition
`D` of a cyclic polygon `P` and any diagonal `e ∈ D`, there uniquely exists a diagonal `f ∉ D`
such that `flipDiags D e f = (D \ {e}) ∪ {f}` is a (maximal) star decomposition of `P`.

## Main declarations

- `CyclicPolygon.IsStarDecomp.exists_unique_doubleStar_of_mem`:
  every diagonal `s(u₁, u₂) ∈ D` of a star decomposition is shared by a unique double star
  `(S₁, S₂)` in `P.starDecompStars D`.
- `CyclicPolygon.IsMaximalStarDecomp.diagonalFlip_maximal`:
  replacing a shared diagonal `s(u₁, u₂) ∈ D` of a maximal star decomposition with a linkable
  pair between its two incident stars preserves maximality and yields a maximal diagonal flip.
- `CyclicPolygon.IsStarDecomp.eq_of_isStarDecomp_flipDiags`,
  `CyclicPolygon.IsMaximalStarDecomp.eq_of_isStarDecomp_flipDiags`:
  any diagonal `f ∉ D` such that `flipDiags D s(u₁, u₂) f` is a star decomposition must be a
  linkable pair between the two stars incident to `s(u₁, u₂)`.
- `CyclicPolygon.thm_flip_uniqueness_starDecomp`, `CyclicPolygon.thm_flip_uniqueness`:
  Theorem `thm_flip_uniqueness`, proving existence and uniqueness of the flipped diagonal `f ∉ D`
  for both `IsStarDecomp` and `IsMaximalStarDecomp`.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Sections 1 and 2):
  - Theorem \ref{thm_flip_uniqueness}: `CyclicPolygon.thm_flip_uniqueness`,
    `CyclicPolygon.thm_flip_uniqueness_starDecomp`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set

namespace CyclicPolygon

section PrivateHelpers

private lemma fNext_iterate_mem_allEdges {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {e : Circle × Circle} (he : e ∈ P.allEdges D) (n : ℕ) :
    (P.fNext D)^[n] e ∈ P.allEdges D := by
  induction n with
  | zero => exact he
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (fNext_bijOn hD).mapsTo ih

private lemma fNext_of_star_edge {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S : CyclicPolygon} (hS : S ∈ P.starDecompStars D)
    {u v : Circle} (huv : (u, v) ∈ S.edges) :
    P.fNext D (u, v) = (v, S.next v) := by
  obtain ⟨e₀, _, hC, rfl⟩ := mem_starDecompStars_iff.mp hS
  set Sc := cycleOfEdges (P.orbit D e₀) hC
  have hv : v ∈ Sc.vertices := (Sc.edges_subset _ huv).2
  have hfn := fNext_mem_orbit hD.1 huv
  have hfn_all := fNext_spec hD.1 (mem_orbit_iff.mp huv).1
  have hpair : P.fNext D (u, v) = (v, (P.fNext D (u, v)).2) := Prod.ext hfn_all.1 rfl
  have hfn_in : (v, (P.fNext D (u, v)).2) ∈ Sc.edges := hpair ▸ hfn
  rw [hpair]
  exact congrArg (v, ·) ((Sc.outdeg_eq_one v hv).unique hfn_in (Sc.next_edge_mem hv))

private lemma angleDiff_le_prev_of_mem_allEdges {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {a v : Circle} (hav : (a, v) ∈ P.allEdges D) :
    Circle.angleDiff v a ≤ Circle.angleDiff v (P.prev v) := by
  have hv : v ∈ P.vertices := (mem_vertices_of_mem_allEdges hD hav).2
  have htr := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp
    (P.prev_vertex_next_isStrictCyclicTriple hv).rotate
  rcases mem_allEdges_iff.mp hav with h | h
  · rw [eq_prev_of_edge_mem h]
  · have hlink := isDiag_mk_iff.mp (mem_linkablePairs_iff.mp
      (hD ((mem_directedDiags_of_subset hD).mp h)))
    exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo htr.2).mp hlink.symm.2.2.1).2.le

private lemma eq_of_split_fNext_angle {P : CyclicPolygon} {D₀ : Finset (Sym2 Circle)}
    (hD₀ : D₀ ⊆ P.linkablePairs) {a a' v y : Circle}
    (hav : (a, v) ∈ P.allEdges D₀) (hav' : (a', v) ∈ P.allEdges D₀)
    (hsp : Circle.IsStrictCyclicTriple (P.fNext D₀ (a, v)).2 y a)
    (hsp' : Circle.IsStrictCyclicTriple (P.fNext D₀ (a', v)).2 y a') :
    a = a' := by
  by_contra hne
  have hs := fNext_spec hD₀ hav
  have hs' := fNext_spec hD₀ hav'
  have hlt : Circle.angleDiff v (P.fNext D₀ (a, v)).2 < Circle.angleDiff v a :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hs.2.2.1.rotate).2
  have hlt' : Circle.angleDiff v (P.fNext D₀ (a', v)).2 < Circle.angleDiff v a' :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hs'.2.2.1.rotate).2
  have hy := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt).mp hsp
  have hy' := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt').mp hsp'
  rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hne) with ha_lt | ha'_lt
  · have htr : Circle.IsStrictCyclicTriple (P.fNext D₀ (a', v)).2 a a' :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt').mpr ⟨hy'.1.trans hy.2, ha_lt⟩
    have hdiag : s(v, a) ∈ D₀ := by
      rcases mem_allEdges_iff.mp hav with hP | hd
      · have hle := angleDiff_le_prev_of_mem_allEdges hD₀ hav'
        rw [eq_prev_of_edge_mem hP] at ha_lt
        linarith
      · rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD₀).mp hd
    exact hs'.2.2.2 a hdiag htr
  · have htr : Circle.IsStrictCyclicTriple (P.fNext D₀ (a, v)).2 a' a :=
      (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt).mpr ⟨hy.1.trans hy'.2, ha'_lt⟩
    have hdiag : s(v, a') ∈ D₀ := by
      rcases mem_allEdges_iff.mp hav' with hP | hd
      · have hle := angleDiff_le_prev_of_mem_allEdges hD₀ hav
        rw [eq_prev_of_edge_mem hP] at ha'_lt
        linarith
      · rw [Sym2.eq_swap]; exact (mem_directedDiags_of_subset hD₀).mp hd
    exact hs.2.2.2 a' hdiag htr

private lemma allEdges_subset_of_subset {P : CyclicPolygon} {D₁ D₂ : Finset (Sym2 Circle)}
    (hsub : D₁ ⊆ D₂) : P.allEdges D₁ ⊆ P.allEdges D₂ := by
  intro e he
  rw [mem_allEdges_iff] at he ⊢
  rcases he with hP | hd
  · exact Or.inl hP
  · rw [mem_directedDiags_iff] at hd ⊢
    exact Or.inr ⟨hsub hd.1, hd.2⟩

variable [DecidableEq Circle]

private lemma fNext_insert_split {P : CyclicPolygon} {D₀ : Finset (Sym2 Circle)}
    (hD₀ : D₀ ⊆ P.linkablePairs) {x y a : Circle}
    (hf : s(x, y) ∈ P.linkablePairs) (ha : (a, x) ∈ P.allEdges D₀)
    (hsp : Circle.IsStrictCyclicTriple (P.fNext D₀ (a, x)).2 y a) :
    P.fNext (insert s(x, y) D₀) (a, x) = (x, y) ∧
      P.fNext (insert s(x, y) D₀) (y, x) = P.fNext D₀ (a, x) := by
  set D' := insert s(x, y) D₀
  have hD' : D' ⊆ P.linkablePairs := Finset.insert_subset_iff.mpr ⟨hf, hD₀⟩
  have hsub : D₀ ⊆ D' := Finset.subset_insert _ _
  have hxy_ne : x ≠ y := (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp hf)).ne
  have hs := fNext_spec hD₀ ha
  set c := (P.fNext D₀ (a, x)).2
  have hfn_eq : P.fNext D₀ (a, x) = (x, c) := Prod.ext hs.1 rfl
  have hc_edge : (x, c) ∈ P.allEdges D' := allEdges_subset_of_subset hsub (hfn_eq ▸ hs.2.1)
  have hxy_edge : (x, y) ∈ P.allEdges D' :=
    mem_allEdges_iff.mpr (Or.inr
      ((mem_directedDiags_of_subset hD').mpr (Finset.mem_insert_self _ _)))
  have hyx_edge : (y, x) ∈ P.allEdges D' :=
    mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD').mpr (by
      rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)))
  have ha' : (a, x) ∈ P.allEdges D' := allEdges_subset_of_subset hsub ha
  have hca : 0 < Circle.angleDiff x c ∧ Circle.angleDiff x c < Circle.angleDiff x a :=
    Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hs.2.2.1.rotate
  have hy_ang : Circle.angleDiff x c < Circle.angleDiff x y ∧
      Circle.angleDiff x y < Circle.angleDiff x a :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hca.2).mp hsp
  have htr₁ : Circle.IsStrictCyclicTriple a x y :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
      ⟨hca.1.trans hy_ang.1, hy_ang.2⟩).rotate.rotate
  have htr₂ : Circle.IsStrictCyclicTriple y x c :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hca.1, hy_ang.1⟩).rotate.rotate
  constructor
  · refine (fNext_eq_iff hD' ha').mpr ⟨hxy_edge, htr₁, fun z hz htr ↦ ?_⟩
    have hz_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hy_ang.2).mp htr
    have hzy : z ≠ y := htr.ne_one_two.symm
    have hz_in : s(x, z) ∈ D₀ := by
      rcases Finset.mem_insert.mp hz with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hzy h2).elim
        · exact (hxy_ne h1).elim
      · exact hmem
    exact hs.2.2.2 z hz_in
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hca.2).mpr
        ⟨hy_ang.1.trans hz_ang.1, hz_ang.2⟩)
  · rw [hfn_eq]
    refine (fNext_eq_iff hD' hyx_edge).mpr ⟨hc_edge, htr₂, fun z hz htr ↦ ?_⟩
    have hz_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hy_ang.1).mp htr
    have hzy : z ≠ y := htr.ne_two_three
    have hz_in : s(x, z) ∈ D₀ := by
      rcases Finset.mem_insert.mp hz with heq | hmem
      · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (hzy h2).elim
        · exact (hxy_ne h1).elim
      · exact hmem
    exact hs.2.2.2 z hz_in
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hca.2).mpr
        ⟨hz_ang.1, hz_ang.2.trans hy_ang.2⟩)

private lemma fNext_insert_eq_of_ne {P : CyclicPolygon} {D₀ : Finset (Sym2 Circle)}
    (hD₀ : D₀ ⊆ P.linkablePairs) {x y a₁ a₂ : Circle}
    (hf : s(x, y) ∈ P.linkablePairs)
    (he₁ : (a₁, x) ∈ P.allEdges D₀)
    (hsp₁ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₁, x)).2 y a₁)
    (he₂ : (a₂, y) ∈ P.allEdges D₀)
    (hsp₂ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₂, y)).2 x a₂)
    {e : Circle × Circle} (he : e ∈ P.allEdges D₀) (hne₁ : e ≠ (a₁, x)) (hne₂ : e ≠ (a₂, y)) :
    P.fNext (insert s(x, y) D₀) e = P.fNext D₀ e := by
  rcases e with ⟨a, b⟩
  set D' := insert s(x, y) D₀
  have hD' : D' ⊆ P.linkablePairs := Finset.insert_subset_iff.mpr ⟨hf, hD₀⟩
  have hsub : D₀ ⊆ D' := Finset.subset_insert _ _
  have hs := fNext_spec hD₀ he
  set c := (P.fNext D₀ (a, b)).2
  have hfn_eq : P.fNext D₀ (a, b) = (b, c) := Prod.ext hs.1 rfl
  rw [hfn_eq]
  refine (fNext_eq_iff hD' (allEdges_subset_of_subset hsub he)).mpr
    ⟨allEdges_subset_of_subset hsub (hfn_eq ▸ hs.2.1), hs.2.2.1, fun z hz htr ↦ ?_⟩
  rcases Finset.mem_insert.mp hz with heq | hmem
  · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne₁ (Prod.ext (eq_of_split_fNext_angle hD₀ he he₁ htr hsp₁) rfl)
    · exact hne₂ (Prod.ext (eq_of_split_fNext_angle hD₀ he he₂ htr hsp₂) rfl)
  · exact hs.2.2.2 z hmem htr

private lemma orbit_insert_eq_of_notMem {P : CyclicPolygon} {D₀ : Finset (Sym2 Circle)}
    (hD₀ : D₀ ⊆ P.linkablePairs) {x y a₁ a₂ : Circle}
    (hf : s(x, y) ∈ P.linkablePairs)
    (he₁ : (a₁, x) ∈ P.allEdges D₀)
    (hsp₁ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₁, x)).2 y a₁)
    (he₂ : (a₂, y) ∈ P.allEdges D₀)
    (hsp₂ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₂, y)).2 x a₂)
    {e : Circle × Circle} (he : e ∈ P.allEdges D₀)
    (hnot₁ : e ∉ P.orbit D₀ (a₁, x)) (hnot₂ : e ∉ P.orbit D₀ (a₂, y)) :
    P.orbit (insert s(x, y) D₀) e = P.orbit D₀ e := by
  set D' := insert s(x, y) D₀
  have hsub : D₀ ⊆ D' := Finset.subset_insert _ _
  have hdisj₁ : Disjoint (P.orbit D₀ e) (P.orbit D₀ (a₁, x)) :=
    (orbit_disjoint_or_eq hD₀ he he₁).resolve_left fun heq ↦
      hnot₁ (heq ▸ mem_orbit_self he)
  have hdisj₂ : Disjoint (P.orbit D₀ e) (P.orbit D₀ (a₂, y)) :=
    (orbit_disjoint_or_eq hD₀ he he₂).resolve_left fun heq ↦
      hnot₂ (heq ▸ mem_orbit_self he)
  have hiter : ∀ n : ℕ, (P.fNext D')^[n] e = (P.fNext D₀)^[n] e := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      have hk_all : (P.fNext D₀)^[k] e ∈ P.allEdges D₀ := fNext_iterate_mem_allEdges hD₀ he k
      have hk_mem : (P.fNext D₀)^[k] e ∈ P.orbit D₀ e := mem_orbit_iff.mpr ⟨hk_all, k, rfl⟩
      have hne₁ : (P.fNext D₀)^[k] e ≠ (a₁, x) := fun h ↦
        Finset.disjoint_left.mp hdisj₁ hk_mem (by rw [h]; exact mem_orbit_self he₁)
      have hne₂ : (P.fNext D₀)^[k] e ≠ (a₂, y) := fun h ↦
        Finset.disjoint_left.mp hdisj₂ hk_mem (by rw [h]; exact mem_orbit_self he₂)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact fNext_insert_eq_of_ne hD₀ hf he₁ hsp₁ he₂ hsp₂ hk_all hne₁ hne₂
  ext w
  simp only [mem_orbit_iff]
  constructor
  · rintro ⟨_, n, rfl⟩
    rw [hiter n]
    exact ⟨fNext_iterate_mem_allEdges hD₀ he n, n, rfl⟩
  · rintro ⟨hw, n, rfl⟩
    exact ⟨allEdges_subset_of_subset hsub hw, n, hiter n⟩

private lemma orbit_subset_insert_of_disjoint {P : CyclicPolygon} {D₀ : Finset (Sym2 Circle)}
    (hD₀ : D₀ ⊆ P.linkablePairs) {x y a₁ a₂ : Circle}
    (hf : s(x, y) ∈ P.linkablePairs)
    (he₁ : (a₁, x) ∈ P.allEdges D₀)
    (hsp₁ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₁, x)).2 y a₁)
    (he₂ : (a₂, y) ∈ P.allEdges D₀)
    (hsp₂ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₂, y)).2 x a₂)
    (hdisj : Disjoint (P.orbit D₀ (a₁, x)) (P.orbit D₀ (a₂, y))) :
    P.orbit D₀ (a₂, y) ⊆ P.orbit (insert s(x, y) D₀) (x, y) ∧
      (y, x) ∈ P.orbit (insert s(x, y) D₀) (x, y) := by
  set D' := insert s(x, y) D₀
  have hD' : D' ⊆ P.linkablePairs := Finset.insert_subset_iff.mpr ⟨hf, hD₀⟩
  have hsub : D₀ ⊆ D' := Finset.subset_insert _ _
  have hper := orbit_periodic hD₀ he₂
  let p := Nat.find hper
  have hp : 0 < p ∧ (P.fNext D₀)^[p] (a₂, y) = (a₂, y) := Nat.find_spec hper
  have hmin : ∀ k : ℕ, 0 < k → k < p → (P.fNext D₀)^[k] (a₂, y) ≠ (a₂, y) :=
    fun k hk0 hkp heq ↦ Nat.find_min hper hkp ⟨hk0, heq⟩
  have hfyx : P.fNext D' (a₂, y) = (y, x) ∧ P.fNext D' (x, y) = P.fNext D₀ (a₂, y) := by
    have hsw : s(y, x) = s(x, y) := Sym2.eq_swap
    simpa [D', hsw] using fNext_insert_split hD₀ (hsw ▸ hf) he₂ hsp₂
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ p → (P.fNext D')^[k] (x, y) = (P.fNext D₀)^[k] (a₂, y) := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm0
      · simp only [Nat.zero_add, Function.iterate_one]
        exact hfyx.2
      · have hm_all : (P.fNext D₀)^[m] (a₂, y) ∈ P.allEdges D₀ :=
          fNext_iterate_mem_allEdges hD₀ he₂ m
        have hm_mem : (P.fNext D₀)^[m] (a₂, y) ∈ P.orbit D₀ (a₂, y) :=
          mem_orbit_iff.mpr ⟨hm_all, m, rfl⟩
        have hne₁ : (P.fNext D₀)^[m] (a₂, y) ≠ (a₁, x) := fun h ↦
          Finset.disjoint_right.mp hdisj hm_mem (by rw [h]; exact mem_orbit_self he₁)
        have hne₂ : (P.fNext D₀)^[m] (a₂, y) ≠ (a₂, y) := hmin m hm0 (by omega)
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih hm0 (by omega)]
        exact fNext_insert_eq_of_ne hD₀ hf he₁ hsp₁ he₂ hsp₂ hm_all hne₁ hne₂
  have hmod : ∀ m : ℕ, (P.fNext D₀)^[m] (a₂, y) = (P.fNext D₀)^[m % p] (a₂, y) := by
    intro m
    have hmult : ∀ q : ℕ, (P.fNext D₀)^[p * q + m % p] (a₂, y) = (P.fNext D₀)^[m % p] (a₂, y) := by
      intro q
      induction q with
      | zero => simp
      | succ t ih =>
        rw [show p * (t + 1) + m % p = (p * t + m % p) + p by ring,
          Function.iterate_add_apply, hp.2, ih]
    conv_lhs => rw [← Nat.div_add_mod m p]
    exact hmult (m / p)
  constructor
  · intro w hw
    obtain ⟨hw_all, m, rfl⟩ := mem_orbit_iff.mp hw
    refine mem_orbit_iff.mpr ⟨allEdges_subset_of_subset hsub hw_all, ?_⟩
    rw [hmod m]
    rcases Nat.eq_zero_or_pos (m % p) with h0 | hpos
    · refine ⟨p, ?_⟩
      rw [hstep p hp.1 le_rfl, hp.2, h0, Function.iterate_zero, id_eq]
    · exact ⟨m % p, hstep (m % p) hpos (Nat.mod_lt m hp.1).le⟩
  · have hyx_all : (y, x) ∈ P.allEdges D' :=
      mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD').mpr (by
        rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _)))
    refine mem_orbit_iff.mpr ⟨hyx_all, p + 1, ?_⟩
    rw [Function.iterate_succ_apply', hstep p hp.1 le_rfl, hp.2, hfyx.1]

private lemma orbit_insert_merged {P : CyclicPolygon} {D₀ : Finset (Sym2 Circle)}
    (hD₀ : D₀ ⊆ P.linkablePairs) {x y a₁ a₂ : Circle}
    (hf : s(x, y) ∈ P.linkablePairs)
    (he₁ : (a₁, x) ∈ P.allEdges D₀)
    (hsp₁ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₁, x)).2 y a₁)
    (he₂ : (a₂, y) ∈ P.allEdges D₀)
    (hsp₂ : Circle.IsStrictCyclicTriple (P.fNext D₀ (a₂, y)).2 x a₂)
    (hdisj : Disjoint (P.orbit D₀ (a₁, x)) (P.orbit D₀ (a₂, y))) :
    P.orbit (insert s(x, y) D₀) (x, y) =
      insert (x, y) (insert (y, x) (P.orbit D₀ (a₁, x) ∪ P.orbit D₀ (a₂, y))) := by
  set D' := insert s(x, y) D₀
  have hD' : D' ⊆ P.linkablePairs := Finset.insert_subset_iff.mpr ⟨hf, hD₀⟩
  have hxy_all : (x, y) ∈ P.allEdges D' :=
    mem_allEdges_iff.mpr (Or.inr
      ((mem_directedDiags_of_subset hD').mpr (Finset.mem_insert_self _ _)))
  have hsw : s(y, x) = s(x, y) := Sym2.eq_swap
  have h1 := fNext_insert_split hD₀ hf he₁ hsp₁
  have h2 : P.fNext D' (a₂, y) = (y, x) ∧ P.fNext D' (x, y) = P.fNext D₀ (a₂, y) := by
    simpa [D', hsw] using fNext_insert_split hD₀ (hsw ▸ hf) he₂ hsp₂
  set M := insert (x, y) (insert (y, x) (P.orbit D₀ (a₁, x) ∪ P.orbit D₀ (a₂, y)))
  have hclosed : ∀ w ∈ M, P.fNext D' w ∈ M := by
    intro w hw
    simp only [M, Finset.mem_insert, Finset.mem_union] at hw ⊢
    rcases hw with rfl | rfl | hw1 | hw2
    · exact Or.inr (Or.inr (Or.inr (h2.2 ▸ fNext_mem_orbit hD₀ (mem_orbit_self he₂))))
    · exact Or.inr (Or.inr (Or.inl (h1.2 ▸ fNext_mem_orbit hD₀ (mem_orbit_self he₁))))
    · by_cases hwe₁ : w = (a₁, x)
      · exact Or.inl (hwe₁ ▸ h1.1)
      · have hwe₂ : w ≠ (a₂, y) := fun h ↦
          Finset.disjoint_left.mp hdisj hw1 (by rw [h]; exact mem_orbit_self he₂)
        rw [fNext_insert_eq_of_ne hD₀ hf he₁ hsp₁ he₂ hsp₂ (mem_orbit_iff.mp hw1).1 hwe₁ hwe₂]
        exact Or.inr (Or.inr (Or.inl (fNext_mem_orbit hD₀ hw1)))
    · by_cases hwe₂ : w = (a₂, y)
      · exact Or.inr (Or.inl (hwe₂ ▸ h2.1))
      · have hwe₁ : w ≠ (a₁, x) := fun h ↦
          Finset.disjoint_right.mp hdisj hw2 (by rw [h]; exact mem_orbit_self he₁)
        rw [fNext_insert_eq_of_ne hD₀ hf he₁ hsp₁ he₂ hsp₂ (mem_orbit_iff.mp hw2).1 hwe₁ hwe₂]
        exact Or.inr (Or.inr (Or.inr (fNext_mem_orbit hD₀ hw2)))
  obtain ⟨hO₂_sub, hyx_in⟩ := orbit_subset_insert_of_disjoint hD₀ hf he₁ hsp₁ he₂ hsp₂ hdisj
  have hO₁_sub : P.orbit D₀ (a₁, x) ⊆ P.orbit D' (y, x) := by
    have hsub' :=
      (orbit_subset_insert_of_disjoint hD₀ (hsw ▸ hf) he₂ hsp₂ he₁ hsp₁ hdisj.symm).1
    rwa [hsw] at hsub'
  have horb_eq : P.orbit D' (y, x) = P.orbit D' (x, y) := orbit_eq_of_mem hD' hxy_all hyx_in
  apply Finset.Subset.antisymm
  · intro w hw
    obtain ⟨hw_all, n, rfl⟩ := mem_orbit_iff.mp hw
    clear hw hw_all
    induction n with
    | zero => exact Finset.mem_insert_self _ _
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  · intro w hw
    simp only [M, Finset.mem_insert, Finset.mem_union] at hw
    rcases hw with rfl | rfl | hw1 | hw2
    · exact mem_orbit_self hxy_all
    · exact hyx_in
    · exact horb_eq ▸ hO₁_sub hw1
    · exact hO₂_sub hw2

private lemma allEdges_erase_eq {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {u₁ u₂ : Circle} (he : s(u₁, u₂) ∈ D) :
    ∀ e : Circle × Circle,
      e ∈ P.allEdges (D.erase s(u₁, u₂)) ↔
        e ∈ P.allEdges D ∧ e ≠ (u₁, u₂) ∧ e ≠ (u₂, u₁) := by
  intro ⟨a, b⟩
  have hnotP₁ : (u₁, u₂) ∉ P.edges :=
    (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD he))).not_edge_mem
  have hnotP₂ : (u₂, u₁) ∉ P.edges :=
    (isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD he))).symm.not_edge_mem
  simp only [mem_allEdges_iff, mem_directedDiags_iff, Finset.mem_erase]
  constructor
  · rintro (hP | ⟨⟨hne, hd⟩, hab⟩)
    · exact ⟨Or.inl hP, fun h ↦ hnotP₁ (h ▸ hP), fun h ↦ hnotP₂ (h ▸ hP)⟩
    · exact ⟨Or.inr ⟨hd, hab⟩, fun h ↦ hne (by cases h; rfl),
        fun h ↦ hne (by cases h; exact Sym2.eq_swap)⟩
  · rintro ⟨hP | ⟨hd, hab⟩, h1, h2⟩
    · exact Or.inl hP
    · refine Or.inr ⟨⟨?_, hd⟩, hab⟩
      intro hEq
      rcases Sym2.eq_iff.mp hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h1 rfl
      · exact h2 rfl

private lemma fNext_erase_merge_at {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ : Circle} (he : s(u₁, u₂) ∈ D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges) :
    P.fNext (D.erase s(u₁, u₂)) (S₁.prev u₁, u₁) = (u₁, S₂.next u₁) := by
  set D₀ := D.erase s(u₁, u₂)
  have hD₀ : D₀ ⊆ P.linkablePairs := (Finset.erase_subset _ _).trans hD.1
  have hu₁_1 : u₁ ∈ S₁.vertices := (S₁.edges_subset _ h12).1
  have hu₁_2 : u₁ ∈ S₂.vertices := (S₂.edges_subset _ h21).2
  have hne_u : u₁ ≠ u₂ := S₁.ne_of_edge_mem h12
  have hne_S : S₁ ≠ S₂ := by
    rintro rfl
    have hp : S₁.prev u₁ = u₂ := (eq_prev_of_edge_mem h21).symm
    have hn : S₁.next u₁ = u₂ := (eq_next_of_edge_mem h12).symm
    exact (S₁.prev_vertex_next_isStrictCyclicTriple hu₁_1).ne_three_one (hn.trans hp.symm)
  have hS₁_next : S₁.next u₁ = u₂ := (eq_next_of_edge_mem h12).symm
  have hS₂_prev : S₂.prev u₁ = u₂ := (eq_prev_of_edge_mem h21).symm
  have hdisj := hD.pairwiseDisjoint_edges hS₁ hS₂ hne_S
  have hin_D : (S₁.prev u₁, u₁) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁, S₁.prev_edge_mem hu₁_1⟩
  have hout_D : (u₁, S₂.next u₁) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₂, hS₂, S₂.next_edge_mem hu₁_2⟩
  have h21_D : (u₂, u₁) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₂, hS₂, h21⟩
  have hin_D₀ : (S₁.prev u₁, u₁) ∈ P.allEdges D₀ :=
    (allEdges_erase_eq hD.1 he _).mpr ⟨hin_D, fun h ↦ hne_u (Prod.ext_iff.mp h).2,
      fun h ↦ Finset.disjoint_left.mp hdisj (S₁.prev_edge_mem hu₁_1) (h ▸ h21)⟩
  have hout_D₀ : (u₁, S₂.next u₁) ∈ P.allEdges D₀ :=
    (allEdges_erase_eq hD.1 he _).mpr ⟨hout_D,
      fun h ↦ Finset.disjoint_left.mp hdisj h12 (h ▸ S₂.next_edge_mem hu₁_2),
      fun h ↦ hne_u (Prod.ext_iff.mp h).1⟩
  have hang₁ : 0 < Circle.angleDiff u₁ u₂ ∧
      Circle.angleDiff u₁ u₂ < Circle.angleDiff u₁ (S₁.prev u₁) := by
    have htr := S₁.prev_vertex_next_isStrictCyclicTriple hu₁_1
    rw [hS₁_next] at htr
    exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate
  have hang₂ : 0 < Circle.angleDiff u₁ (S₂.next u₁) ∧
      Circle.angleDiff u₁ (S₂.next u₁) < Circle.angleDiff u₁ u₂ := by
    have htr := S₂.prev_vertex_next_isStrictCyclicTriple hu₁_2
    rw [hS₂_prev] at htr
    exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate
  have hlt_tot : Circle.angleDiff u₁ (S₂.next u₁) < Circle.angleDiff u₁ (S₁.prev u₁) :=
    hang₂.2.trans hang₁.2
  have htr_tot : Circle.IsStrictCyclicTriple (S₁.prev u₁) u₁ (S₂.next u₁) :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hang₂.1, hlt_tot⟩).rotate.rotate
  have hspec₁ := (fNext_eq_iff hD.1 hin_D).mp
    (by rw [fNext_of_star_edge hD hS₁ (S₁.prev_edge_mem hu₁_1), hS₁_next])
  have hspec₂ := (fNext_eq_iff hD.1 h21_D).mp (fNext_of_star_edge hD hS₂ h21)
  refine (fNext_eq_iff hD₀ hin_D₀).mpr ⟨hout_D₀, htr_tot, fun z hz htr ↦ ?_⟩
  obtain ⟨hz_ne_e, hz_D⟩ := Finset.mem_erase.mp hz
  have hzu₂ : z ≠ u₂ := fun h ↦ hz_ne_e (h ▸ rfl)
  have hz_ang := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt_tot).mp htr
  rcases lt_or_gt_of_ne (Circle.angleDiff_ne_of_ne hzu₂) with hz_lt | hz_gt
  · exact hspec₂.2.2 z hz_D
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang₂.2).mpr ⟨hz_ang.1, hz_lt⟩)
  · exact hspec₁.2.2 z hz_D
      ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang₁.2).mpr ⟨hz_gt, hz_ang.2⟩)

private lemma orbit_erase_star_eq {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ U : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    (hU : U ∈ P.starDecompStars D) (hU1 : U ≠ S₁) (hU2 : U ≠ S₂)
    {u₁ u₂ : Circle} (he : s(u₁, u₂) ∈ D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    {a : Circle × Circle} (ha : a ∈ U.edges) :
    P.orbit (D.erase s(u₁, u₂)) a = U.edges ∧
      P.fNext (D.erase s(u₁, u₂)) a = (a.2, U.next a.2) := by
  set D₀ := D.erase s(u₁, u₂)
  have hD₀ : D₀ ⊆ P.linkablePairs := (Finset.erase_subset _ _).trans hD.1
  have hU_all₀ : ∀ e ∈ U.edges, e ∈ P.allEdges D₀ := by
    intro e heU
    refine (allEdges_erase_eq hD.1 he e).mpr
      ⟨hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨U, hU, heU⟩,
        fun h ↦ Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hU hS₁ hU1) heU (h ▸ h12),
        fun h ↦ Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hU hS₂ hU2) heU (h ▸ h21)⟩
  have hfn_U : ∀ {w : Circle × Circle}, w ∈ U.edges → P.fNext D₀ w = (w.2, U.next w.2) := by
    intro ⟨w₁, w₂⟩ hw
    have hw_allD : (w₁, w₂) ∈ P.allEdges D :=
      hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨U, hU, hw⟩
    have hsp := (fNext_eq_iff hD.1 hw_allD).mp (fNext_of_star_edge hD hU hw)
    have hnext_mem : (w₂, U.next w₂) ∈ U.edges := U.next_edge_mem (U.edges_subset _ hw).2
    exact (fNext_eq_iff hD₀ (hU_all₀ _ hw)).mpr
      ⟨hU_all₀ _ hnext_mem, hsp.2.1, fun z hz ↦ hsp.2.2 z (Finset.erase_subset _ _ hz)⟩
  refine ⟨?_, hfn_U ha⟩
  ext e'
  rw [mem_orbit_iff]
  constructor
  · rintro ⟨h_all, n, rfl⟩
    clear h_all
    induction n with
    | zero => exact ha
    | succ k ih =>
      rw [Function.iterate_succ_apply', hfn_U ih]
      exact U.next_edge_mem (U.edges_subset _ ih).2
  · intro he'
    refine ⟨hU_all₀ e' he', ?_⟩
    obtain ⟨k, hk⟩ := hD.star_of_mem hU
    obtain ⟨n, hn⟩ := hk.transitive_next (U.edges_subset _ ha).1 (U.edges_subset _ he').1
    have hstep : ∀ m : ℕ, (P.fNext D₀)^[m] a = (U.next^[m] a.1, U.next^[m + 1] a.1) := by
      intro m
      induction m with
      | zero => exact Prod.ext rfl (eq_next_of_edge_mem ha)
      | succ t iht =>
        have ht_v : U.next^[t] a.1 ∈ U.vertices := by
          clear iht
          induction t with
          | zero => exact (U.edges_subset _ ha).1
          | succ j ihj => rw [Function.iterate_succ_apply']; exact U.next_mem ihj
        have ht_e : (U.next^[t] a.1, U.next^[t + 1] a.1) ∈ U.edges := by
          rw [Function.iterate_succ_apply']; exact U.next_edge_mem ht_v
        rw [Function.iterate_succ_apply', iht, hfn_U ht_e,
          Function.iterate_succ_apply' U.next (t + 1)]
    refine ⟨n, ?_⟩
    rw [hstep n, Function.iterate_succ_apply', hn]
    exact Prod.ext rfl (eq_next_of_edge_mem he').symm

private lemma fNext_erase_star_nonEndpoint {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ : Circle} (he : s(u₁, u₂) ∈ D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    {a b : Circle} (hab : (a, b) ∈ S₁.edges) (hne12 : (a, b) ≠ (u₁, u₂)) (hbu₁ : b ≠ u₁) :
    P.fNext (D.erase s(u₁, u₂)) (a, b) = (b, S₁.next b) := by
  set D₀ := D.erase s(u₁, u₂)
  have hD₀ : D₀ ⊆ P.linkablePairs := (Finset.erase_subset _ _).trans hD.1
  have hne_S : S₁ ≠ S₂ := by
    rintro rfl
    have hu₁ : u₁ ∈ S₁.vertices := (S₁.edges_subset _ h12).1
    exact (S₁.prev_vertex_next_isStrictCyclicTriple hu₁).ne_three_one
      ((eq_next_of_edge_mem h12).symm.trans (eq_prev_of_edge_mem h21))
  have hdisj := hD.pairwiseDisjoint_edges hS₁ hS₂ hne_S
  have hab_allD : (a, b) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁, hab⟩
  have hnext_S₁ : (b, S₁.next b) ∈ S₁.edges := S₁.next_edge_mem (S₁.edges_subset _ hab).2
  have hnext_allD : (b, S₁.next b) ∈ P.allEdges D :=
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁, hnext_S₁⟩
  have hab_D₀ : (a, b) ∈ P.allEdges D₀ :=
    (allEdges_erase_eq hD.1 he _).mpr
      ⟨hab_allD, hne12, fun h ↦ Finset.disjoint_left.mp hdisj hab (h ▸ h21)⟩
  have hnext_D₀ : (b, S₁.next b) ∈ P.allEdges D₀ :=
    (allEdges_erase_eq hD.1 he _).mpr
      ⟨hnext_allD, fun h ↦ hbu₁ (Prod.ext_iff.mp h).1,
        fun h ↦ Finset.disjoint_left.mp hdisj hnext_S₁ (h ▸ h21)⟩
  have hsp := (fNext_eq_iff hD.1 hab_allD).mp (fNext_of_star_edge hD hS₁ hab)
  exact (fNext_eq_iff hD₀ hab_D₀).mpr
    ⟨hnext_D₀, hsp.2.1, fun z hz ↦ hsp.2.2 z (Finset.erase_subset _ _ hz)⟩

private lemma star_erase_subset_orbit_merge {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ : Circle} (he : s(u₁, u₂) ∈ D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges) :
    S₁.edges.erase (u₁, u₂) ⊆ P.orbit (D.erase s(u₁, u₂)) (u₂, S₁.next u₂) ∧
      (u₁, S₂.next u₁) ∈ P.orbit (D.erase s(u₁, u₂)) (u₂, S₁.next u₂) := by
  set D₀ := D.erase s(u₁, u₂)
  have hstar₁ : S₁.IsStar := hD.star_of_mem hS₁
  have hu₁ : u₁ ∈ S₁.vertices := (S₁.edges_subset _ h12).1
  have hu₂ : u₂ ∈ S₁.vertices := (S₁.edges_subset _ h12).2
  have hu₁_2 : u₁ ∈ S₂.vertices := (S₂.edges_subset _ h21).2
  have hne_u : u₁ ≠ u₂ := S₁.ne_of_edge_mem h12
  have hne_S : S₁ ≠ S₂ := by
    rintro rfl
    exact (S₁.prev_vertex_next_isStrictCyclicTriple hu₁).ne_three_one
      ((eq_next_of_edge_mem h12).symm.trans (eq_prev_of_edge_mem h21))
  have hS₁_next : S₁.next u₁ = u₂ := (eq_next_of_edge_mem h12).symm
  have hper := hstar₁.next_iterate_card hu₁
  set n := S₁.vertices.card
  have hn3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ := hstar₁
    have := hk.1; have := hk.2.1; omega
  have hiter_v : ∀ m : ℕ, S₁.next^[m] u₂ ∈ S₁.vertices := by
    intro m
    induction m with
    | zero => exact hu₂
    | succ t iht => rw [Function.iterate_succ_apply']; exact S₁.next_mem iht
  have hshift : ∀ m : ℕ, S₁.next^[m] u₂ = S₁.next^[m + 1] u₁ := by
    intro m
    rw [← hS₁_next, Function.iterate_succ_apply]
  have hstep : ∀ m : ℕ, m ≤ n - 2 →
      (P.fNext D₀)^[m] (u₂, S₁.next u₂) = (S₁.next^[m] u₂, S₁.next^[m + 1] u₂) := by
    intro m hm
    induction m with
    | zero => rfl
    | succ t iht =>
      have ht_e : (S₁.next^[t] u₂, S₁.next^[t + 1] u₂) ∈ S₁.edges := by
        rw [Function.iterate_succ_apply']; exact S₁.next_edge_mem (hiter_v t)
      have ht_ne1 : S₁.next^[t] u₂ ≠ u₁ := by
        rw [hshift t]; exact hper.2 (t + 1) (by omega) (by omega)
      have ht_ne2 : S₁.next^[t + 1] u₂ ≠ u₁ := by
        rw [hshift (t + 1)]; exact hper.2 (t + 2) (by omega) (by omega)
      rw [Function.iterate_succ_apply', iht (by omega)]
      rw [fNext_erase_star_nonEndpoint hD hS₁ hS₂ he h12 h21 ht_e
        (fun h ↦ ht_ne1 (Prod.ext_iff.mp h).1) ht_ne2, Function.iterate_succ_apply' S₁.next (t + 1)]
  have hdisj := hD.pairwiseDisjoint_edges hS₁ hS₂ hne_S
  have hmem_D₀_S₁ : ∀ e ∈ S₁.edges.erase (u₁, u₂), e ∈ P.allEdges D₀ := by
    intro e he_er
    obtain ⟨hne_e, heS₁⟩ := Finset.mem_erase.mp he_er
    exact (allEdges_erase_eq hD.1 he e).mpr
      ⟨hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁, heS₁⟩, hne_e,
        fun h ↦ Finset.disjoint_left.mp hdisj heS₁ (h ▸ h21)⟩
  have hlast : (P.fNext D₀)^[n - 2] (u₂, S₁.next u₂) = (S₁.prev u₁, u₁) := by
    rw [hstep (n - 2) le_rfl]
    have h2 : S₁.next^[n - 2 + 1] u₂ = u₁ := by
      rw [hshift (n - 2 + 1), show n - 2 + 1 + 1 = n by omega, hper.1]
    have he_last : (S₁.next^[n - 2] u₂, u₁) ∈ S₁.edges := by
      rw [← h2, Function.iterate_succ_apply']
      exact S₁.next_edge_mem (hiter_v (n - 2))
    exact Prod.ext (eq_prev_of_edge_mem he_last) h2
  constructor
  · intro ⟨a, b⟩ hab
    obtain ⟨hne_ab, hab_S₁⟩ := Finset.mem_erase.mp hab
    have ha_S₁ : a ∈ S₁.vertices := (S₁.edges_subset _ hab_S₁).1
    have ha_ne : a ≠ u₁ := fun h ↦ hne_ab (Prod.ext h ((eq_next_of_edge_mem hab_S₁).trans
      (h ▸ hS₁_next)))
    obtain ⟨k, hk⟩ := hstar₁
    obtain ⟨m, hm⟩ := hk.transitive_next hu₁ ha_S₁
    have hmod : S₁.next^[m] u₁ = S₁.next^[m % n] u₁ := by
      have hmult : ∀ q : ℕ, S₁.next^[n * q + m % n] u₁ = S₁.next^[m % n] u₁ := by
        intro q
        induction q with
        | zero => simp
        | succ t iht =>
          rw [show n * (t + 1) + m % n = (n * t + m % n) + n by ring,
            Function.iterate_add_apply, hper.1, iht]
      conv_lhs => rw [← Nat.div_add_mod m n]
      exact hmult (m / n)
    set r := m % n
    have hr_lt : r < n := Nat.mod_lt m (by omega)
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hmod, hr0, Function.iterate_zero, id_eq] at hm
      exact ha_ne hm.symm
    refine mem_orbit_iff.mpr ⟨hmem_D₀_S₁ _ hab, r - 1, ?_⟩
    rw [hstep (r - 1) (by omega), hshift (r - 1), show r - 1 + 1 = r by omega]
    have ha_eq : S₁.next^[r] u₁ = a := hmod ▸ hm
    have hb_eq : S₁.next^[r] u₂ = b := by
      rw [hshift r, Function.iterate_succ_apply', ha_eq]
      exact (eq_next_of_edge_mem hab_S₁).symm
    exact Prod.ext ha_eq hb_eq
  · have hout_D₀ : (u₁, S₂.next u₁) ∈ P.allEdges D₀ :=
      (allEdges_erase_eq hD.1 he _).mpr
        ⟨hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₂, hS₂, S₂.next_edge_mem hu₁_2⟩,
          fun h ↦ Finset.disjoint_left.mp hdisj h12 (h ▸ S₂.next_edge_mem hu₁_2),
          fun h ↦ hne_u (Prod.ext_iff.mp h).1⟩
    refine mem_orbit_iff.mpr ⟨hout_D₀, n - 1, ?_⟩
    rw [show n - 1 = (n - 2) + 1 by omega, Function.iterate_succ_apply', hlast]
    exact fNext_erase_merge_at hD hS₁ hS₂ he h12 h21

private lemma orbit_erase_merged_eq {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    {u₁ u₂ : Circle} (he : s(u₁, u₂) ∈ D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    {a : Circle × Circle} (ha : a ∈ S₁.edges.erase (u₁, u₂) ∪ S₂.edges.erase (u₂, u₁)) :
    P.orbit (D.erase s(u₁, u₂)) a = S₁.edges.erase (u₁, u₂) ∪ S₂.edges.erase (u₂, u₁) := by
  set D₀ := D.erase s(u₁, u₂)
  have hD₀ : D₀ ⊆ P.linkablePairs := (Finset.erase_subset _ _).trans hD.1
  have hsw : s(u₂, u₁) = s(u₁, u₂) := Sym2.eq_swap
  set C := S₁.edges.erase (u₁, u₂) ∪ S₂.edges.erase (u₂, u₁)
  obtain ⟨hsub1, hu1_in⟩ := star_erase_subset_orbit_merge hD hS₁ hS₂ he h12 h21
  have hsub2' := (star_erase_subset_orbit_merge hD hS₂ hS₁ (hsw ▸ he) h21 h12).1
  rw [hsw] at hsub2'
  have hstart_in : (u₂, S₁.next u₂) ∈ S₁.edges.erase (u₁, u₂) :=
    Finset.mem_erase.mpr ⟨fun h ↦ (S₁.ne_of_edge_mem h12).symm (Prod.ext_iff.mp h).1,
      S₁.next_edge_mem (S₁.edges_subset _ h12).2⟩
  have hstart_all : (u₂, S₁.next u₂) ∈ P.allEdges D₀ := (mem_orbit_iff.mp (hsub1 hstart_in)).1
  have horb_eq : P.orbit D₀ (u₁, S₂.next u₁) = P.orbit D₀ (u₂, S₁.next u₂) :=
    orbit_eq_of_mem hD₀ hstart_all hu1_in
  have hC_sub : C ⊆ P.orbit D₀ (u₂, S₁.next u₂) :=
    Finset.union_subset hsub1 (horb_eq ▸ hsub2')
  have hclosed : ∀ w ∈ C, P.fNext D₀ w ∈ C := by
    intro ⟨w₁, w₂⟩ hw
    rcases Finset.mem_union.mp hw with hw1 | hw2
    · obtain ⟨hne, hwS₁⟩ := Finset.mem_erase.mp hw1
      by_cases hwu₁ : w₂ = u₁
      · subst hwu₁
        have hprev : w₁ = S₁.prev w₂ := eq_prev_of_edge_mem hwS₁
        rw [hprev, fNext_erase_merge_at hD hS₁ hS₂ he h12 h21]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun h ↦ (S₁.ne_of_edge_mem h12) (Prod.ext_iff.mp h).1,
            S₂.next_edge_mem (S₂.edges_subset _ h21).2⟩)
      · rw [fNext_erase_star_nonEndpoint hD hS₁ hS₂ he h12 h21 hwS₁ hne hwu₁]
        exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hwu₁ (Prod.ext_iff.mp h).1, S₁.next_edge_mem (S₁.edges_subset _ hwS₁).2⟩)
    · obtain ⟨hne, hwS₂⟩ := Finset.mem_erase.mp hw2
      by_cases hwu₂ : w₂ = u₂
      · subst hwu₂
        have hprev : w₁ = S₂.prev w₂ := eq_prev_of_edge_mem hwS₂
        have hfn := fNext_erase_merge_at hD hS₂ hS₁ (hsw ▸ he) h21 h12
        rw [hsw] at hfn
        rw [hprev, hfn]
        exact Finset.mem_union_left _ hstart_in
      · have hfn := fNext_erase_star_nonEndpoint hD hS₂ hS₁ (hsw ▸ he) h21 h12 hwS₂ hne hwu₂
        rw [hsw] at hfn
        rw [hfn]
        exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hwu₂ (Prod.ext_iff.mp h).1, S₂.next_edge_mem (S₂.edges_subset _ hwS₂).2⟩)
  have horb_start : P.orbit D₀ (u₂, S₁.next u₂) = C := by
    apply Finset.Subset.antisymm _ hC_sub
    intro w hw
    obtain ⟨hw_all, n, rfl⟩ := mem_orbit_iff.mp hw
    clear hw hw_all
    induction n with
    | zero => exact Finset.mem_union_left _ hstart_in
    | succ k ih => rw [Function.iterate_succ_apply']; exact hclosed _ ih
  rw [← horb_start]
  exact orbit_eq_of_mem hD₀ hstart_all (hC_sub ha)

private lemma exists_erase_split_edge {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S₁ S₂ T : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    (hT : T ∈ P.starDecompStars D) {u₁ u₂ x y : Circle} (he : s(u₁, u₂) ∈ D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    (hx : x ∈ T.vertices) (hsp : Circle.IsStrictCyclicTriple (T.next x) y (T.prev x)) :
    ∃ a : Circle, (a, x) ∈ P.allEdges (D.erase s(u₁, u₂)) ∧
      Circle.IsStrictCyclicTriple (P.fNext (D.erase s(u₁, u₂)) (a, x)).2 y a ∧
      ((T = S₁ ∨ T = S₂) →
        P.orbit (D.erase s(u₁, u₂)) (a, x) =
          S₁.edges.erase (u₁, u₂) ∪ S₂.edges.erase (u₂, u₁)) ∧
      (T ≠ S₁ → T ≠ S₂ → P.orbit (D.erase s(u₁, u₂)) (a, x) = T.edges) := by
  set D₀ := D.erase s(u₁, u₂)
  set C := S₁.edges.erase (u₁, u₂) ∪ S₂.edges.erase (u₂, u₁)
  have hsw : s(u₂, u₁) = s(u₁, u₂) := Sym2.eq_swap
  have hC_all : ∀ e ∈ C, e ∈ P.allEdges D₀ := by
    intro e heC
    have hne_S : S₁ ≠ S₂ := by
      rintro rfl
      exact (S₁.prev_vertex_next_isStrictCyclicTriple (S₁.edges_subset _ h12).1).ne_three_one
        ((eq_next_of_edge_mem h12).symm.trans (eq_prev_of_edge_mem h21))
    have hdisj := hD.pairwiseDisjoint_edges hS₁ hS₂ hne_S
    rcases Finset.mem_union.mp heC with he1 | he2
    · obtain ⟨hne, heS₁⟩ := Finset.mem_erase.mp he1
      exact (allEdges_erase_eq hD.1 he e).mpr
        ⟨hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₁, hS₁, heS₁⟩, hne,
          fun h ↦ Finset.disjoint_left.mp hdisj heS₁ (h ▸ h21)⟩
    · obtain ⟨hne, heS₂⟩ := Finset.mem_erase.mp he2
      exact (allEdges_erase_eq hD.1 he e).mpr
        ⟨hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S₂, hS₂, heS₂⟩,
          fun h ↦ Finset.disjoint_right.mp hdisj heS₂ (h ▸ h12), hne⟩
  have hcase_S₁ : ∀ {S₁' S₂' : CyclicPolygon} {u₁' u₂' : Circle}
      (hS₁' : S₁' ∈ P.starDecompStars D) (hS₂' : S₂' ∈ P.starDecompStars D)
      (he' : s(u₁', u₂') ∈ D) (h12' : (u₁', u₂') ∈ S₁'.edges) (h21' : (u₂', u₁') ∈ S₂'.edges)
      (hx' : x ∈ S₁'.vertices) (hsp' : Circle.IsStrictCyclicTriple (S₁'.next x) y (S₁'.prev x)),
      ∃ a : Circle, (a, x) ∈ S₁'.edges.erase (u₁', u₂') ∪ S₂'.edges.erase (u₂', u₁') ∧
        Circle.IsStrictCyclicTriple (P.fNext (D.erase s(u₁', u₂')) (a, x)).2 y a := by
    intro S₁' S₂' u₁' u₂' hS₁' hS₂' he' h12' h21' hx' hsp'
    have hne_u' : u₁' ≠ u₂' := S₁'.ne_of_edge_mem h12'
    by_cases hxu₁ : x = u₁'
    · have hfn := fNext_erase_merge_at hD hS₁' hS₂' he' h12' h21'
      rw [← hxu₁] at hfn h12' h21' hne_u' he' ⊢
      refine ⟨S₁'.prev x, Finset.mem_union_left _ (Finset.mem_erase.mpr
        ⟨fun h ↦ hne_u' (Prod.ext_iff.mp h).2, S₁'.prev_edge_mem hx'⟩), ?_⟩
      rw [hfn]
      have hnext1 : S₁'.next x = u₂' := (eq_next_of_edge_mem h12').symm
      have hprev2 : S₂'.prev x = u₂' := (eq_prev_of_edge_mem h21').symm
      have hang₁ : Circle.angleDiff x u₂' < Circle.angleDiff x (S₁'.prev x) := by
        have htr := S₁'.prev_vertex_next_isStrictCyclicTriple hx'
        rw [hnext1] at htr
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
      have hang₂ : Circle.angleDiff x (S₂'.next x) < Circle.angleDiff x u₂' := by
        have htr := S₂'.prev_vertex_next_isStrictCyclicTriple (S₂'.edges_subset _ h21').2
        rw [hprev2] at htr
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
      rw [hnext1] at hsp'
      have hy := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang₁).mp hsp'
      exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hang₂.trans hang₁)).mpr
        ⟨hang₂.trans hy.1, hy.2⟩
    · by_cases hxu₂ : x = u₂'
      · have hsw' : s(u₂', u₁') = s(u₁', u₂') := Sym2.eq_swap
        have hfn := fNext_erase_merge_at hD hS₂' hS₁' (hsw' ▸ he') h21' h12'
        rw [hsw'] at hfn
        rw [← hxu₂] at hfn h12' h21' hne_u' he' ⊢
        refine ⟨S₂'.prev x, Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hne_u'.symm (Prod.ext_iff.mp h).2,
            S₂'.prev_edge_mem (S₂'.edges_subset _ h21').1⟩), ?_⟩
        rw [hfn]
        have hprev1 : S₁'.prev x = u₁' := (eq_prev_of_edge_mem h12').symm
        have hnext2 : S₂'.next x = u₁' := (eq_next_of_edge_mem h21').symm
        have hang₁ : Circle.angleDiff x (S₁'.next x) < Circle.angleDiff x u₁' := by
          have htr := S₁'.prev_vertex_next_isStrictCyclicTriple hx'
          rw [hprev1] at htr
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
        have hang₂ : Circle.angleDiff x u₁' < Circle.angleDiff x (S₂'.prev x) := by
          have htr := S₂'.prev_vertex_next_isStrictCyclicTriple (S₂'.edges_subset _ h21').1
          rw [hnext2] at htr
          exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr.rotate).2
        rw [hprev1] at hsp'
        have hy := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hang₁).mp hsp'
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hang₁.trans hang₂)).mpr
          ⟨hy.1, hy.2.trans hang₂⟩
      · have hne_e : (S₁'.prev x, x) ≠ (u₁', u₂') := fun h ↦ hxu₂ (Prod.ext_iff.mp h).2
        refine ⟨S₁'.prev x, Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨hne_e, S₁'.prev_edge_mem hx'⟩), ?_⟩
        rw [fNext_erase_star_nonEndpoint hD hS₁' hS₂' he' h12' h21' (S₁'.prev_edge_mem hx')
          hne_e hxu₁]
        exact hsp'
  by_cases hT12 : T = S₁ ∨ T = S₂
  · rcases hT12 with rfl | rfl
    · obtain ⟨a, haC, ha_sp⟩ := hcase_S₁ hS₁ hS₂ he h12 h21 hx hsp
      exact ⟨a, hC_all _ haC, ha_sp,
        fun _ ↦ orbit_erase_merged_eq hD hS₁ hS₂ he h12 h21 haC,
        fun hne _ ↦ (hne rfl).elim⟩
    · obtain ⟨a, haC', ha_sp⟩ := hcase_S₁ hS₂ hS₁ (hsw ▸ he) h21 h12 hx hsp
      rw [hsw] at ha_sp
      have haC : (a, x) ∈ C := by
        rw [Finset.union_comm] at haC'; exact haC'
      exact ⟨a, hC_all _ haC, ha_sp,
        fun _ ↦ orbit_erase_merged_eq hD hS₁ hS₂ he h12 h21 haC,
        fun _ hne ↦ (hne rfl).elim⟩
  · push Not at hT12
    obtain ⟨horb, hfn⟩ := orbit_erase_star_eq hD hS₁ hS₂ hT hT12.1 hT12.2 he h12 h21
      (T.prev_edge_mem hx)
    have ha_all : (T.prev x, x) ∈ P.allEdges D₀ :=
      (mem_orbit_iff.mp (horb ▸ T.prev_edge_mem hx)).1
    refine ⟨T.prev x, ha_all, ?_, fun h ↦ (h.elim hT12.1 hT12.2).elim, fun _ _ ↦ horb⟩
    rw [hfn]
    exact hsp

end PrivateHelpers

section FlipUniquenessSection

/-- Every diagonal `s(u₁, u₂) ∈ D` of a star decomposition `D` of `P` is shared by a unique
double star `(S₁, S₂)` in `P.starDecompStars D` with `(u₁, u₂) ∈ S₁.edges` and
`(u₂, u₁) ∈ S₂.edges`. -/
theorem IsStarDecomp.exists_unique_doubleStar_of_mem {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D) {u₁ u₂ : Circle}
    (he : s(u₁, u₂) ∈ D) :
    ∃! p : CyclicPolygon × CyclicPolygon,
      p.1 ∈ P.starDecompStars D ∧ p.2 ∈ P.starDecompStars D ∧
        p.1 ≠ p.2 ∧ IsDoubleStar p.1 p.2 u₁ u₂ := by
  have h12_all : (u₁, u₂) ∈ P.allEdges D :=
    mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD.1).mpr he))
  have h21_all : (u₂, u₁) ∈ P.allEdges D :=
    mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD.1).mpr (by
      rw [Sym2.eq_swap]; exact he)))
  obtain ⟨S₁, hS₁, h12⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ h12_all)
  obtain ⟨S₂, hS₂, h21⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ h21_all)
  have hne : S₁ ≠ S₂ := by
    rintro rfl
    have hu₁ : u₁ ∈ S₁.vertices := (S₁.edges_subset _ h12).1
    have hper := (hD.star_of_mem hS₁).next_iterate_card hu₁
    have hcard : 3 ≤ S₁.vertices.card := by
      obtain ⟨k, hk⟩ := hD.star_of_mem hS₁
      have := hk.1; have := hk.2.1; omega
    have h2 : S₁.next^[2] u₁ = u₁ := by
      rw [Function.iterate_succ_apply', Function.iterate_one,
        (eq_next_of_edge_mem h12).symm, (eq_next_of_edge_mem h21).symm]
    exact hper.2 2 (by omega) (by omega) h2
  have hDS : IsDoubleStar S₁ S₂ u₁ u₂ := isDoubleStar_iff.mpr
    ⟨hD.star_of_mem hS₁, hD.star_of_mem hS₂,
      hD.areIndependent.mutuallyIndependent hS₁ hS₂ hne, h12, h21⟩
  refine ⟨(S₁, S₂), ⟨hS₁, hS₂, hne, hDS⟩, ?_⟩
  rintro ⟨T₁, T₂⟩ ⟨hT₁, hT₂, _, hTDS⟩
  have ⟨_, _, _, hT12, hT21⟩ := isDoubleStar_iff.mp hTDS
  have heq₁ : T₁ = S₁ := by
    by_contra h
    exact Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hT₁ hS₁ h) hT12 h12
  have heq₂ : T₂ = S₂ := by
    by_contra h
    exact Finset.disjoint_left.mp (hD.pairwiseDisjoint_edges hT₂ hS₂ h) hT21 h21
  exact Prod.ext heq₁ heq₂

/-- Replacing a diagonal `s(u₁, u₂) ∈ D` of a maximal star decomposition `D` with a linkable pair
`s(v₁, v₂)` between its two incident stars `S₁, S₂` yields a maximal star decomposition and a
maximal diagonal flip. -/
theorem IsMaximalStarDecomp.diagonalFlip_maximal {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) {u₁ u₂ v₁ v₂ : Circle}
    (he : s(u₁, u₂) ∈ D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    (hv : IsLinkableBetween S₁ S₂ v₁ v₂) :
    P.IsMaximalStarDecomp (flipDiags D s(u₁, u₂) s(v₁, v₂)) ∧
      P.IsMaximalDiagFlip D (flipDiags D s(u₁, u₂) s(v₁, v₂)) := by
  obtain ⟨hD'_decomp, _, hv_notD, _, _⟩ := hD.1.diagonalFlip hS₁ hS₂ h12 h21 he hv
  have hD'_max : P.IsMaximalStarDecomp (flipDiags D s(u₁, u₂) s(v₁, v₂)) := by
    rw [isMaximalStarDecomp_iff_card_eq hD'_decomp, card_flipDiags he hv_notD]
    exact thm_num_diagonals_add hD
  exact ⟨hD'_max, ⟨hD, hD'_max, s(u₁, u₂), he, s(v₁, v₂), hv_notD, rfl⟩⟩

/-- For any star decomposition `D` of `P`, if replacing a diagonal `s(u₁, u₂) ∈ D` (shared by stars
`S₁, S₂`) by a diagonal `f ∉ D` yields a star decomposition `flipDiags D s(u₁, u₂) f`, then `f`
must be a linkable pair between `S₁` and `S₂`. -/
theorem IsStarDecomp.eq_of_isStarDecomp_flipDiags {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsStarDecomp D) {u₁ u₂ : Circle}
    (he : s(u₁, u₂) ∈ D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    {f : Sym2 Circle} (hf : f ∉ D)
    (hD' : P.IsStarDecomp (flipDiags D s(u₁, u₂) f)) :
    ∃ v₁ v₂ : Circle, f = s(v₁, v₂) ∧ IsLinkableBetween S₁ S₂ v₁ v₂ := by
  classical
  set e := s(u₁, u₂)
  set D₀ := D.erase e
  set D' := flipDiags D e f
  have hD'_eq : D' = insert f D₀ := rfl
  have hD₀_sub : D₀ ⊆ P.linkablePairs := (Finset.erase_subset _ _).trans hD.1
  have hf_link : f ∈ P.linkablePairs := hD'.1 (mem_flipDiags_iff.mpr (Or.inl rfl))
  have hf_sdiff : f ∈ P.linkablePairs \ D := Finset.mem_sdiff.mpr ⟨hf_link, hf⟩
  set x := f.out.1
  set y := f.out.2
  have hf_xy : s(x, y) = f := Quot.out_eq f
  have hxy_dir : (x, y) ∈ directedDiags (P.linkablePairs \ D) :=
    (mem_directedDiags_of_subset Finset.sdiff_subset).mpr (hf_xy.symm ▸ hf_sdiff)
  obtain ⟨⟨T₁, T₂⟩, ⟨hT₁, hT₂, hTne, hlink⟩, _⟩ :=
    hD.exists_unique_stars_of_mem_directedDiags_sdiff hxy_dir
  by_cases hmatch : (T₁ = S₁ ∧ T₂ = S₂) ∨ (T₁ = S₂ ∧ T₂ = S₁)
  · rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨x, y, hf_xy.symm, hlink⟩
    · exact ⟨y, x, by rw [Sym2.eq_swap]; exact hf_xy.symm, hlink.symm⟩
  exfalso
  have hS_ne : S₁ ≠ S₂ := by
    rintro rfl
    exact (S₁.prev_vertex_next_isStrictCyclicTriple (S₁.edges_subset _ h12).1).ne_three_one
      ((eq_next_of_edge_mem h12).symm.trans (eq_prev_of_edge_mem h21))
  set C := S₁.edges.erase (u₁, u₂) ∪ S₂.edges.erase (u₂, u₁)
  set R₀ := ((P.starDecompStars D).erase S₁).erase S₂
  obtain ⟨a₁, ha₁, hsp₁, horb₁_in, horb₁_out⟩ := exists_erase_split_edge hD hS₁ hS₂ hT₁ he h12 h21
    hlink.1 hlink.2.2.1
  obtain ⟨a₂, ha₂, hsp₂, horb₂_in, horb₂_out⟩ := exists_erase_split_edge hD hS₁ hS₂ hT₂ he h12 h21
    hlink.2.1 hlink.2.2.2
  set O₁ := P.orbit D₀ (a₁, x)
  set O₂ := P.orbit D₀ (a₂, y)
  have hO_disj : Disjoint O₁ O₂ := by
    by_cases h1 : T₁ = S₁ ∨ T₁ = S₂ <;> by_cases h2 : T₂ = S₁ ∨ T₂ = S₂
    · exfalso
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hTne rfl
      · exact hmatch (Or.inl ⟨rfl, rfl⟩)
      · exact hmatch (Or.inr ⟨rfl, rfl⟩)
      · exact hTne rfl
    · push Not at h2
      rw [show O₁ = C from horb₁_in h1, show O₂ = T₂.edges from horb₂_out h2.1 h2.2]
      refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (hD.pairwiseDisjoint_edges hS₁ hT₂ h2.1.symm).mono_left (Finset.erase_subset _ _)
      · exact (hD.pairwiseDisjoint_edges hS₂ hT₂ h2.2.symm).mono_left (Finset.erase_subset _ _)
    · push Not at h1
      rw [show O₁ = T₁.edges from horb₁_out h1.1 h1.2, show O₂ = C from horb₂_in h2]
      refine Finset.disjoint_union_right.mpr ⟨?_, ?_⟩
      · exact (hD.pairwiseDisjoint_edges hT₁ hS₁ h1.1).mono_right (Finset.erase_subset _ _)
      · exact (hD.pairwiseDisjoint_edges hT₁ hS₂ h1.2).mono_right (Finset.erase_subset _ _)
    · push Not at h1 h2
      rw [show O₁ = T₁.edges from horb₁_out h1.1 h1.2,
        show O₂ = T₂.edges from horb₂_out h2.1 h2.2]
      exact hD.pairwiseDisjoint_edges hT₁ hT₂ hTne
  have hO_ne : O₁ ≠ O₂ := by
    intro heq
    have hmem : (a₁, x) ∈ O₁ := mem_orbit_self ha₁
    exact Finset.disjoint_left.mp hO_disj hmem (heq ▸ hmem)
  set M := insert (x, y) (insert (y, x) (O₁ ∪ O₂))
  have hD'_ins : D' = insert s(x, y) D₀ := by rw [hD'_eq, hf_xy]
  have horb_M : P.orbit D' (x, y) = M := by
    rw [hD'_ins]
    exact orbit_insert_merged hD₀_sub (hf_xy.symm ▸ hf_link) ha₁ hsp₁ ha₂ hsp₂ hO_disj
  have hxy_all' : (x, y) ∈ P.allEdges D' :=
    mem_allEdges_iff.mpr (Or.inr ((mem_directedDiags_of_subset hD'.1).mpr
      (by rw [hD'_ins]; exact Finset.mem_insert_self _ _)))
  set F₀ : Finset (Finset (Circle × Circle)) := insert C (R₀.image CyclicPolygon.edges)
  have hO₁_F₀ : O₁ ∈ F₀ := by
    by_cases h1 : T₁ = S₁ ∨ T₁ = S₂
    · rw [show O₁ = C from horb₁_in h1]; exact Finset.mem_insert_self _ _
    · push Not at h1
      rw [show O₁ = T₁.edges from horb₁_out h1.1 h1.2]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨T₁, Finset.mem_erase.mpr ⟨h1.2, Finset.mem_erase.mpr ⟨h1.1, hT₁⟩⟩, rfl⟩)
  have hO₂_F₀ : O₂ ∈ F₀ := by
    by_cases h2 : T₂ = S₁ ∨ T₂ = S₂
    · rw [show O₂ = C from horb₂_in h2]; exact Finset.mem_insert_self _ _
    · push Not at h2
      rw [show O₂ = T₂.edges from horb₂_out h2.1 h2.2]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨T₂, Finset.mem_erase.mpr ⟨h2.2, Finset.mem_erase.mpr ⟨h2.1, hT₂⟩⟩, rfl⟩)
  set F' : Finset (Finset (Circle × Circle)) := insert M ((F₀.erase O₁).erase O₂)
  have himg_sub : (P.starDecompStars D').image CyclicPolygon.edges ⊆ F' := by
    intro E hE
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hE
    obtain ⟨a, ha_all', hCW, rfl⟩ := mem_starDecompStars_iff.mp hW
    simp only [cycleOfEdges_edges]
    by_cases haM : a ∈ M
    · have ha_orb : a ∈ P.orbit D' (x, y) := horb_M.symm ▸ haM
      rw [orbit_eq_of_mem hD'.1 hxy_all' ha_orb, horb_M]
      exact Finset.mem_insert_self _ _
    · have ha_not : a ≠ (x, y) ∧ a ≠ (y, x) ∧ a ∉ O₁ ∧ a ∉ O₂ := by
        simpa only [M, Finset.mem_insert, Finset.mem_union, not_or] using haM
      have ha_all₀ : a ∈ P.allEdges D₀ := by
        rcases mem_allEdges_iff.mp ha_all' with hP | hd
        · exact mem_allEdges_iff.mpr (Or.inl hP)
        · rw [mem_directedDiags_iff] at hd
          rw [hD'_ins, Finset.mem_insert] at hd
          rcases hd.1 with hEq | hD₀_a
          · rcases Sym2.eq_iff.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact (ha_not.1 (Prod.ext h1 h2)).elim
            · exact (ha_not.2.1 (Prod.ext h1 h2)).elim
          · exact mem_allEdges_iff.mpr (Or.inr (mem_directedDiags_iff.mpr ⟨hD₀_a, hd.2⟩))
      have horb_same : P.orbit D' a = P.orbit D₀ a := by
        rw [hD'_ins]
        exact orbit_insert_eq_of_notMem hD₀_sub (hf_xy.symm ▸ hf_link) ha₁ hsp₁ ha₂ hsp₂
          ha_all₀ ha_not.2.2.1 ha_not.2.2.2
      rw [horb_same]
      have hneO₁ : P.orbit D₀ a ≠ O₁ := fun h ↦ ha_not.2.2.1 (h ▸ mem_orbit_self ha_all₀)
      have hneO₂ : P.orbit D₀ a ≠ O₂ := fun h ↦ ha_not.2.2.2 (h ▸ mem_orbit_self ha_all₀)
      refine Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hneO₂, Finset.mem_erase.mpr ⟨hneO₁, ?_⟩⟩)
      obtain ⟨ha_D, ha_ne1, ha_ne2⟩ := (allEdges_erase_eq hD.1 he a).mp ha_all₀
      obtain ⟨U, hU, haU⟩ := mem_familyEdges_iff.mp (hD.biUnion_edges.symm ▸ ha_D)
      by_cases hUS₁ : U = S₁
      · subst hUS₁
        have haC : a ∈ C := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨ha_ne1, haU⟩)
        rw [orbit_erase_merged_eq hD hS₁ hS₂ he h12 h21 haC]
        exact Finset.mem_insert_self _ _
      · by_cases hUS₂ : U = S₂
        · subst hUS₂
          have haC : a ∈ C := Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ha_ne2, haU⟩)
          rw [orbit_erase_merged_eq hD hS₁ hS₂ he h12 h21 haC]
          exact Finset.mem_insert_self _ _
        · rw [(orbit_erase_star_eq hD hS₁ hS₂ hU hUS₁ hUS₂ he h12 h21 haU).1]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
            ⟨U, Finset.mem_erase.mpr ⟨hUS₂, Finset.mem_erase.mpr ⟨hUS₁, hU⟩⟩, rfl⟩)
  have hinj_edges : Function.Injective CyclicPolygon.edges := by
    intro A B hAB
    ext1
    · rw [← edgeVertices_edges_eq A, ← edgeVertices_edges_eq B, hAB]
    · exact hAB
  have hcard_eq : (P.starDecompStars D').card = (P.starDecompStars D).card := by
    rw [la_num_stars hD', la_num_stars hD]
  have hle_F' : (P.starDecompStars D').card ≤ F'.card := by
    rw [← Finset.card_image_of_injective (P.starDecompStars D') hinj_edges]
    exact Finset.card_le_card himg_sub
  have hR₀_card : R₀.card = (P.starDecompStars D).card - 2 := by
    have hS₂_in : S₂ ∈ (P.starDecompStars D).erase S₁ := Finset.mem_erase.mpr ⟨hS_ne.symm, hS₂⟩
    rw [Finset.card_erase_of_mem hS₂_in, Finset.card_erase_of_mem hS₁]
    omega
  have hF₀_le : F₀.card ≤ R₀.card + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_image_le 1)
  have hO₂_in : O₂ ∈ F₀.erase O₁ := Finset.mem_erase.mpr ⟨hO_ne.symm, hO₂_F₀⟩
  have hF'_le : F'.card ≤ ((F₀.erase O₁).erase O₂).card + 1 := Finset.card_insert_le _ _
  have hF₀_ge2 : 2 ≤ F₀.card := by
    have hsub2 : ({O₁, O₂} : Finset (Finset (Circle × Circle))) ⊆ F₀ := by
      intro Z hZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption
    calc
      2 = ({O₁, O₂} : Finset (Finset (Circle × Circle))).card := (Finset.card_pair hO_ne).symm
      _ ≤ F₀.card := Finset.card_le_card hsub2
  have herase_card : ((F₀.erase O₁).erase O₂).card = F₀.card - 2 := by
    rw [Finset.card_erase_of_mem hO₂_in, Finset.card_erase_of_mem hO₁_F₀]
    omega
  have hs_ge2 : 2 ≤ (P.starDecompStars D).card := by
    have hsub2 : ({S₁, S₂} : Finset CyclicPolygon) ⊆ P.starDecompStars D := by
      intro Z hZ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption
    calc
      2 = ({S₁, S₂} : Finset CyclicPolygon).card := (Finset.card_pair hS_ne).symm
      _ ≤ (P.starDecompStars D).card := Finset.card_le_card hsub2
  omega

/-- For any maximal star decomposition `D` of `P`, if replacing `s(u₁, u₂) ∈ D` (shared by stars
`S₁, S₂`) by `f ∉ D` yields a star decomposition `flipDiags D s(u₁, u₂) f`, then `f` must be a
linkable pair between `S₁` and `S₂`. -/
theorem IsMaximalStarDecomp.eq_of_isStarDecomp_flipDiags {P : CyclicPolygon}
    {D : Finset (Sym2 Circle)} (hD : P.IsMaximalStarDecomp D) {u₁ u₂ : Circle}
    (he : s(u₁, u₂) ∈ D) {S₁ S₂ : CyclicPolygon}
    (hS₁ : S₁ ∈ P.starDecompStars D) (hS₂ : S₂ ∈ P.starDecompStars D)
    (h12 : (u₁, u₂) ∈ S₁.edges) (h21 : (u₂, u₁) ∈ S₂.edges)
    {f : Sym2 Circle} (hf : f ∉ D)
    (hD' : P.IsStarDecomp (flipDiags D s(u₁, u₂) f)) :
    ∃ v₁ v₂ : Circle, f = s(v₁, v₂) ∧ IsLinkableBetween S₁ S₂ v₁ v₂ :=
  hD.1.eq_of_isStarDecomp_flipDiags he hS₁ hS₂ h12 h21 hf hD'

/-- **Theorem (`thm_flip_uniqueness`, star-decomposition form)**: For any maximal star
decomposition `D` of a cyclic polygon `P` and any diagonal `e ∈ D`, there uniquely exists a
diagonal `f ∉ D` such that `flipDiags D e f` is a star decomposition of `P`. -/
theorem thm_flip_uniqueness_starDecomp {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) {e : Sym2 Circle} (he : e ∈ D) :
    ∃! f : Sym2 Circle, f ∉ D ∧ P.IsStarDecomp (flipDiags D e f) := by
  set u₁ := e.out.1
  set u₂ := e.out.2
  have he_eq : s(u₁, u₂) = e := Quot.out_eq e
  rw [← he_eq] at he ⊢
  obtain ⟨⟨S₁, S₂⟩, ⟨hS₁, hS₂, hne, hDS⟩, _⟩ := hD.1.exists_unique_doubleStar_of_mem he
  have ⟨_, _, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  have hcard1 : (linkableBetweenPairs S₁ S₂).card = 1 :=
    hD.card_linkableBetweenPairs_eq_one hS₁ hS₂ hne
  obtain ⟨⟨v₁, v₂⟩, hpair⟩ := Finset.card_eq_one.mp hcard1
  have hv : IsLinkableBetween S₁ S₂ v₁ v₂ :=
    mem_linkableBetweenPairs_iff.mp (hpair.symm ▸ Finset.mem_singleton_self (v₁, v₂))
  obtain ⟨hD'_decomp, _, hv_notD, _, _⟩ := hD.1.diagonalFlip hS₁ hS₂ h12 h21 he hv
  refine ⟨s(v₁, v₂), ⟨hv_notD, hD'_decomp⟩, ?_⟩
  rintro f ⟨hf_notD, hf_decomp⟩
  obtain ⟨w₁, w₂, rfl, hw⟩ :=
    hD.eq_of_isStarDecomp_flipDiags he hS₁ hS₂ h12 h21 hf_notD hf_decomp
  have hw_mem : (w₁, w₂) ∈ ({(v₁, v₂)} : Finset (Circle × Circle)) :=
    hpair ▸ mem_linkableBetweenPairs_iff.mpr hw
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Finset.mem_singleton.mp hw_mem)
  rfl

/-- **Theorem (`thm_flip_uniqueness`)**: For any maximal star decomposition `D` of a cyclic
polygon `P` and any diagonal `e ∈ D`, there uniquely exists a diagonal `f ∉ D` such that
`flipDiags D e f` is a maximal star decomposition of `P`. -/
theorem thm_flip_uniqueness {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsMaximalStarDecomp D) {e : Sym2 Circle} (he : e ∈ D) :
    ∃! f : Sym2 Circle, f ∉ D ∧ P.IsMaximalStarDecomp (flipDiags D e f) := by
  set u₁ := e.out.1
  set u₂ := e.out.2
  have he_eq : s(u₁, u₂) = e := Quot.out_eq e
  rw [← he_eq] at he ⊢
  obtain ⟨⟨S₁, S₂⟩, ⟨hS₁, hS₂, hne, hDS⟩, _⟩ := hD.1.exists_unique_doubleStar_of_mem he
  have ⟨_, _, _, h12, h21⟩ := isDoubleStar_iff.mp hDS
  have hcard1 : (linkableBetweenPairs S₁ S₂).card = 1 :=
    hD.card_linkableBetweenPairs_eq_one hS₁ hS₂ hne
  obtain ⟨⟨v₁, v₂⟩, hpair⟩ := Finset.card_eq_one.mp hcard1
  have hv : IsLinkableBetween S₁ S₂ v₁ v₂ :=
    mem_linkableBetweenPairs_iff.mp (hpair.symm ▸ Finset.mem_singleton_self (v₁, v₂))
  obtain ⟨hD'_max, _⟩ := hD.diagonalFlip_maximal he hS₁ hS₂ h12 h21 hv
  have hv_notD : s(v₁, v₂) ∉ D := (isLinkableBetween_mem_sdiff hD.1 hS₁ hS₂ hv).2
  refine ⟨s(v₁, v₂), ⟨hv_notD, hD'_max⟩, ?_⟩
  rintro f ⟨hf_notD, hf_max⟩
  obtain ⟨w₁, w₂, rfl, hw⟩ :=
    hD.eq_of_isStarDecomp_flipDiags he hS₁ hS₂ h12 h21 hf_notD hf_max.1
  have hw_mem : (w₁, w₂) ∈ ({(v₁, v₂)} : Finset (Circle × Circle)) :=
    hpair ▸ mem_linkableBetweenPairs_iff.mpr hw
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Finset.mem_singleton.mp hw_mem)
  rfl

end FlipUniquenessSection

end CyclicPolygon

end Papers.arxiv_2601_14585
