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
# Minimal Edges and Finding a Linkable Pair Between Two Stars

Formalization of minimal edges, the inductive slot claim, and Lemma `la_find_linkable_pair` from
Section 3 of Tomoki Nakamigawa, *Star Decompositions of a Cyclic Polygon* (`arXiv:2601.14585`),
proved unconditionally under standard Lean axioms.

## Main declarations

- `CyclicPolygon.IsMinimalEdge`, `CyclicPolygon.exists_minimalEdge`:
  minimal edges of a cyclic polygon and existence of a minimal edge.
- `CyclicPolygon.IsMinimalEdge.no_allEdges_inside`,
  `CyclicPolygon.not_allEdges_from_start_in_openArc`,
  `CyclicPolygon.not_allEdges_to_end_in_openArc`:
  no polygon edge or linkable diagonal lies inside or enters the open arc of a minimal edge.
- `CyclicPolygon.la_find_linkable_pair_claim`:
  the inductive claim tracking alternating vertices of `S_A` inside alternating arcs of `S_B`.
- `CyclicPolygon.la_find_linkable_pair`:
  Lemma `la_find_linkable_pair` guaranteeing a linkable pair `(a, b)` between distinct stars
  `S_A, S_B` with `a ∈ ⟦x a₁⟧`.

## Source correspondence

- `scr2512.tex` (`arXiv:2601.14585`, Section 3):
  - Minimal edge definition: `CyclicPolygon.IsMinimalEdge`.
  - Claim in proof of Lemma \ref{la_find_linkable_pair}:
    `CyclicPolygon.la_find_linkable_pair_claim`.
  - Lemma \ref{la_find_linkable_pair}: `CyclicPolygon.la_find_linkable_pair`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_14585

open Real Set

namespace CyclicPolygon

section MinimalEdge

/-- An edge `(u, v)` of a cyclic polygon `P` is *minimal* if there is no edge `(x, y)` of `P`
whose closed counterclockwise arc `⟦xy⟧` is strictly contained in `⸨uv⸩`. -/
def IsMinimalEdge (P : CyclicPolygon) (u v : Circle) : Prop :=
  (u, v) ∈ P.edges ∧ ∀ x y : Circle, (x, y) ∈ P.edges →
    ¬ (Circle.IsStrictCyclicTriple u x v ∧ Circle.IsStrictCyclicTriple u y v ∧
      Circle.IsStrictCyclicTriple u x y)

/-- Definitional equation for `CyclicPolygon.IsMinimalEdge`. -/
lemma isMinimalEdge_def (P : CyclicPolygon) (u v : Circle) :
    P.IsMinimalEdge u v = ((u, v) ∈ P.edges ∧ ∀ x y : Circle, (x, y) ∈ P.edges →
      ¬ (Circle.IsStrictCyclicTriple u x v ∧ Circle.IsStrictCyclicTriple u y v ∧
        Circle.IsStrictCyclicTriple u x y)) := by
  unfold IsMinimalEdge
  rfl

/-- Characterization of `CyclicPolygon.IsMinimalEdge`. -/
@[simp, grind =]
lemma isMinimalEdge_iff {P : CyclicPolygon} {u v : Circle} :
    P.IsMinimalEdge u v ↔ (u, v) ∈ P.edges ∧ ∀ x y : Circle, (x, y) ∈ P.edges →
      ¬ (Circle.IsStrictCyclicTriple u x v ∧ Circle.IsStrictCyclicTriple u y v ∧
        Circle.IsStrictCyclicTriple u x y) := by
  rw [isMinimalEdge_def]

/-- A minimal edge of `P` belongs to `P.edges`. -/
lemma IsMinimalEdge.edge_mem {P : CyclicPolygon} {u v : Circle} (h : P.IsMinimalEdge u v) :
    (u, v) ∈ P.edges := (isMinimalEdge_iff.mp h).1

/-- Every cyclic polygon has at least one minimal edge. -/
theorem exists_minimalEdge (P : CyclicPolygon) : ∃ u v : Circle, P.IsMinimalEdge u v := by
  obtain ⟨w, hw⟩ := P.nonempty
  have hne : P.edges.Nonempty := ⟨(w, P.next w), P.next_edge_mem hw⟩
  obtain ⟨⟨u, v⟩, huv, hmin⟩ :=
    Finset.exists_min_image P.edges (fun e ↦ Circle.angleDiff e.1 e.2) hne
  refine ⟨u, v, huv, ?_⟩
  rintro x y hxy ⟨huxv, huyv, huxy⟩
  have h1 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp huxv
  have h2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp huyv
  have h3 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp huxy
  have hsub := Circle.angleDiff_eq_sub_of_le (u := u) (a := x) (b := y) h3.2.le
  have hle : Circle.angleDiff u v ≤ Circle.angleDiff x y := hmin (x, y) hxy
  linarith

/-- No edge or linkable diagonal starting at `x` can end strictly inside the open arc `⸨xy⸩` of a
polygon edge `(x, y)`. -/
lemma not_allEdges_from_start_in_openArc {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {x y v : Circle}
    (hxy : (x, y) ∈ P.edges) (hxv : (x, v) ∈ P.allEdges D) :
    ¬ Circle.IsStrictCyclicTriple x v y := by
  intro hxvy
  have hx : x ∈ P.vertices := (P.edges_subset _ hxy).1
  have hny : P.next x = y := (eq_next_of_edge_mem hxy).symm
  rcases mem_allEdges_iff.mp hxv with hxv_e | hxv_d
  · exact hxvy.ne_two_three ((eq_next_of_edge_mem hxv_e).trans hny)
  · have hlink : P.IsLinkable x v :=
      isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD ((mem_directedDiags_of_subset hD).mp hxv_d)))
    have htr1 : Circle.IsStrictCyclicTriple y v (P.prev x) := hny ▸ hlink.2.2.1
    have htr2 : Circle.IsStrictCyclicTriple x y (P.prev x) :=
      (hny ▸ P.prev_vertex_next_isStrictCyclicTriple hx).rotate
    have hlt2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr2
    have hlt1 := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt2.2).mp htr1
    have hltv := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxvy
    linarith

/-- No edge or linkable diagonal ending at `y` can start strictly inside the open arc `⸨xy⸩` of a
polygon edge `(x, y)`. -/
lemma not_allEdges_to_end_in_openArc {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : D ⊆ P.linkablePairs) {x y u : Circle}
    (hxy : (x, y) ∈ P.edges) (huy : (u, y) ∈ P.allEdges D) :
    ¬ Circle.IsStrictCyclicTriple x u y := by
  intro hxuy
  have hy : y ∈ P.vertices := (P.edges_subset _ hxy).2
  have hpx : P.prev y = x := (eq_prev_of_edge_mem hxy).symm
  rcases mem_allEdges_iff.mp huy with huy_e | huy_d
  · exact hxuy.ne_one_two ((eq_prev_of_edge_mem huy_e).trans hpx).symm
  · have hlink : P.IsLinkable u y :=
      isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD ((mem_directedDiags_of_subset hD).mp huy_d)))
    have htr1 : Circle.IsStrictCyclicTriple (P.next y) u x := hpx ▸ hlink.2.2.2
    have htr2 : Circle.IsStrictCyclicTriple y (P.next y) x :=
      (hpx ▸ P.prev_vertex_next_isStrictCyclicTriple hy).rotate
    have hlt2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr2
    have hlt1 := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt2.2).mp htr1
    have hltu := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxuy.rotate.rotate
    linarith

/-- No edge or linkable diagonal of `P` has its closed arc `⟦uv⟧` strictly inside the open arc
`⸨xy⸩` of a minimal edge `(x, y)`. -/
theorem IsMinimalEdge.no_allEdges_inside {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    {x y u v : Circle} (hmin : P.IsMinimalEdge x y) (hD : D ⊆ P.linkablePairs)
    (huv : (u, v) ∈ P.allEdges D) :
    ¬ (Circle.IsStrictCyclicTriple x u y ∧ Circle.IsStrictCyclicTriple x v y ∧
      Circle.IsStrictCyclicTriple x u v) := by
  rintro ⟨hxuy, hxvy, hxuv⟩
  rcases mem_allEdges_iff.mp huv with huv_e | huv_d
  · exact hmin.2 u v huv_e ⟨hxuy, hxvy, hxuv⟩
  · have hlink : P.IsLinkable u v :=
      isDiag_mk_iff.mp (mem_linkablePairs_iff.mp (hD ((mem_directedDiags_of_subset hD).mp huv_d)))
    have hu : u ∈ P.vertices := hlink.1
    have htr_u : Circle.IsStrictCyclicTriple u (P.next u) (P.prev u) :=
      (P.prev_vertex_next_isStrictCyclicTriple hu).rotate
    have hlt_u := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp htr_u
    have hlt_v := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt_u.2).mp hlink.2.2.1
    have hunv : Circle.IsStrictCyclicTriple u (P.next u) v :=
      Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hlt_u.1, hlt_v.1⟩
    have h1 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxuy
    have h2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxvy
    have h3 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxuv
    have h4 := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo h3.2).mp hunv
    have hxny : Circle.IsStrictCyclicTriple x (P.next u) y :=
      Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨by linarith, by linarith⟩
    have hxun : Circle.IsStrictCyclicTriple x u (P.next u) :=
      Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨h1.1, h4.1⟩
    exact hmin.2 u (P.next u) (P.next_edge_mem hu) ⟨hxuy, hxny, hxun⟩

end MinimalEdge

section AngleOrderHelpers

private lemma angleDiff_eq_of_exp_mul {x y : Circle} {θ : ℝ} (h₀ : 0 ≤ θ) (h₂ : θ < 2 * Real.pi)
    (hexp : Circle.exp θ * x = y) : Circle.angleDiff x y = θ := by
  have heq : Circle.exp (Circle.angleDiff x y) = Circle.exp θ :=
    mul_right_cancel ((Circle.exp_angleDiff_mul (x := x) (y := y)).trans hexp.symm)
  exact Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by simp)
    ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩ ⟨h₀, h₂⟩ heq

private lemma angleDiff_eq_zero_iff {x v : Circle} : Circle.angleDiff x v = 0 ↔ v = x := by
  constructor
  · intro h
    by_contra hne
    exact Circle.angleDiff_ne_of_ne hne (h.trans (Circle.angleDiff_self' x).symm)
  · rintro rfl
    exact Circle.angleDiff_self' v

private lemma angleDiff_pos_of_ne {x v : Circle} (hne : v ≠ x) : 0 < Circle.angleDiff x v :=
  lt_of_le_of_ne (Circle.angleDiff_nonneg x v) (Ne.symm (mt angleDiff_eq_zero_iff.mp hne))

private lemma isStrictCyclicTriple_iff_angleDiff_lt_or_gt {x u v w : Circle}
    (hwu : Circle.angleDiff x w < Circle.angleDiff x u) :
    Circle.IsStrictCyclicTriple u v w ↔
      Circle.angleDiff x u < Circle.angleDiff x v ∨
      Circle.angleDiff x v < Circle.angleDiff x w := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    obtain ⟨hvu, hwv⟩ := hnot
    rcases eq_or_lt_of_le hwv with h1 | h1
    · exact h.ne_two_three (by by_contra hne; exact Circle.angleDiff_ne_of_ne hne h1.symm)
    · rcases eq_or_lt_of_le hvu with h2 | h2
      · exact h.ne_one_two (by by_contra hne; exact Circle.angleDiff_ne_of_ne hne h2.symm)
      · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hwu).mpr ⟨h1, h2⟩).asymm h
  · rintro (huv | hvw)
    · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hwu.trans huv)).mpr
        ⟨hwu, huv⟩).rotate
    · exact ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hvw.trans hwu)).mpr
        ⟨hvw, hwu⟩).rotate.rotate

private lemma areOverlapped_of_triple_next {x₁ v z₁ x₂ z₂ : Circle}
    (h : Circle.IsStrictCyclicTriple z₁ z₂ x₁) (hne : x₂ ≠ z₂) :
    AreOverlapped x₁ v z₁ x₂ v z₂ := by
  rw [areOverlapped_iff_endpoints]
  refine ⟨rfl, ?_⟩
  rcases eq_or_ne x₁ x₂ with rfl | hx₁₂
  · exact Or.inl rfl
  · rcases Circle.isStrictCyclicTriple_or_swap_of_ne h.ne_two_three hx₁₂ hne with h1 | h1
    · exact Or.inr (Or.inl h1)
    · have hlt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h
      have h2 := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hlt.2).mp h1
      exact Or.inr (Or.inr (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨by linarith, h2.2⟩))

private lemma next_iterate_mem_vertices (S : CyclicPolygon) {v : Circle} (hv : v ∈ S.vertices)
    (m : ℕ) : S.next^[m] v ∈ S.vertices := by
  induction m with
  | zero => exact hv
  | succ t ih => rw [Function.iterate_succ_apply']; exact S.next_mem ih

private lemma prev_next_iterate (S : CyclicPolygon) {v : Circle} (hv : v ∈ S.vertices) (m : ℕ) :
    S.prev (S.next^[m + 1] v) = S.next^[m] v := by
  rw [Function.iterate_succ_apply']
  exact S.prev_next (next_iterate_mem_vertices S hv m)

private lemma next_iterate_edge_mem (S : CyclicPolygon) {v : Circle} (hv : v ∈ S.vertices)
    (m : ℕ) : (S.next^[m] v, S.next^[m + 1] v) ∈ S.edges := by
  rw [Function.iterate_succ_apply']
  exact S.next_edge_mem (next_iterate_mem_vertices S hv m)

private lemma card_fin_filter_Ioo {N a b : ℕ} (hb : b ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter fun r ↦ a < r.1 ∧ r.1 < b).card = b - a - 1 := by
  have hbij : ((Finset.univ : Finset (Fin N)).filter fun r ↦ a < r.1 ∧ r.1 < b).card =
      (Finset.Ioo a b).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_Ioo.mpr hr
    · intro n hn
      rw [Finset.mem_Ioo] at hn
      exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn,
        rfl⟩
  rw [hbij, Nat.card_Ioo]

private lemma card_fin_filter_lt {N b : ℕ} (hb : b ≤ N) :
    ((Finset.univ : Finset (Fin N)).filter fun r ↦ r.1 < b).card = b := by
  have hbij : ((Finset.univ : Finset (Fin N)).filter fun r ↦ r.1 < b).card =
      (Finset.range b).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      exact Finset.mem_range.mpr hr
    · intro n hn
      rw [Finset.mem_range] at hn
      exact ⟨⟨n, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hn,
        rfl⟩
  rw [hbij, Finset.card_range]

end AngleOrderHelpers

section KStarEnumeration

/-- Enumerate the vertices of an `m`-star in counterclockwise order by `Circle.angleDiff x`. -/
private lemma exists_ccw_enum {S : CyclicPolygon} {m : ℕ} (hS : S.IsKStar m) (x : Circle) :
    ∃ w : Fin (2 * m + 1) → Circle,
      (∀ i, w i ∈ S.vertices) ∧
      Function.Injective w ∧
      (∀ v ∈ S.vertices, ∃ i, w i = v) ∧
      StrictMono (fun i ↦ Circle.angleDiff x (w i)) ∧
      (∀ i : Fin (2 * m + 1),
        S.next (w i) = w ⟨(i.1 + m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩) := by
  classical
  have hcard : S.vertices.card = 2 * m + 1 := hS.2.1
  let angSet : Finset ℝ := S.vertices.image (Circle.angleDiff x)
  have hang_inj : Set.InjOn (Circle.angleDiff x) S.vertices := fun a _ b _ h ↦ by
    by_contra hne; exact Circle.angleDiff_ne_of_ne hne h
  have hang_card : angSet.card = 2 * m + 1 := by rw [Finset.card_image_of_injOn hang_inj, hcard]
  let iso := angSet.orderIsoOfFin hang_card
  let θ : Fin (2 * m + 1) → ℝ := fun i ↦ (iso i).1
  let w : Fin (2 * m + 1) → Circle := fun i ↦ Circle.exp (θ i) * x
  have hw_mem : ∀ i, w i ∈ S.vertices := by
    intro i
    obtain ⟨y, hyS, hy_eq⟩ := Finset.mem_image.mp (iso i).2
    have hwy : w i = y := by dsimp only [w, θ]; rw [← hy_eq, Circle.exp_angleDiff_mul]
    exact hwy ▸ hyS
  have hθ_range : ∀ i, 0 ≤ θ i ∧ θ i < 2 * Real.pi := by
    intro i
    obtain ⟨y, _, hy_eq⟩ := Finset.mem_image.mp (iso i).2
    rw [show θ i = Circle.angleDiff x y from hy_eq.symm]
    exact ⟨Circle.angleDiff_nonneg x y, Circle.angleDiff_lt_two_pi x y⟩
  have hθ_eq : ∀ i, Circle.angleDiff x (w i) = θ i := fun i ↦
    angleDiff_eq_of_exp_mul (hθ_range i).1 (hθ_range i).2 rfl
  have hw_inj : Function.Injective w := fun i j hij ↦ by
    have heq : θ i = θ j := by rw [← hθ_eq i, ← hθ_eq j, hij]
    exact iso.injective (Subtype.ext heq)
  have hw_surj : ∀ v ∈ S.vertices, ∃ i, w i = v := by
    intro v hv
    obtain ⟨i, hi⟩ := iso.surjective ⟨Circle.angleDiff x v, Finset.mem_image_of_mem _ hv⟩
    exact ⟨i, by dsimp only [w, θ]; rw [congrArg Subtype.val hi, Circle.exp_angleDiff_mul]⟩
  have hw_strictMono : StrictMono (fun i ↦ Circle.angleDiff x (w i)) := by
    intro i j hij; dsimp only; rw [hθ_eq, hθ_eq]; exact iso.strictMono hij
  have hcard_arc_lt : ∀ {i j : Fin (2 * m + 1)}, i < j →
      (openArc S.vertices (w i) (w j)).card = j.1 - i.1 - 1 := by
    intro i j hij
    have himg : openArc S.vertices (w i) (w j) =
        ((Finset.univ : Finset (Fin (2 * m + 1))).filter
          (fun r ↦ i.1 < r.1 ∧ r.1 < j.1)).image w := by
      ext z
      simp only [mem_openArc_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzS, hz⟩
        obtain ⟨r, rfl⟩ := hw_surj z hzS
        have hlt := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hw_strictMono hij)).mp hz
        exact ⟨r, ⟨hw_strictMono.lt_iff_lt.mp hlt.1, hw_strictMono.lt_iff_lt.mp hlt.2⟩, rfl⟩
      · rintro ⟨r, ⟨hir, hrj⟩, rfl⟩
        exact ⟨hw_mem r, (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
          (hw_strictMono hij)).mpr ⟨hw_strictMono hir, hw_strictMono hrj⟩⟩
    rw [himg, Finset.card_image_of_injective _ hw_inj, card_fin_filter_Ioo (le_of_lt j.2)]
  have hw_next : ∀ i : Fin (2 * m + 1),
      S.next (w i) = w ⟨(i.1 + m) % (2 * m + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro i
    obtain ⟨j, hj⟩ := hw_surj (S.next (w i)) (S.next_mem (hw_mem i))
    have hne : i ≠ j := fun h ↦ S.next_ne (hw_mem i) (by rw [← hj, h])
    have hlen : (openArc S.vertices (w i) (w j)).card = m - 1 := by
      rw [hj]; exact hS.card_openArc_next (hw_mem i)
    have hval : j.1 = (i.1 + m) % (2 * m + 1) := by
      have hm1 : 1 ≤ m := hS.1
      rcases lt_or_gt_of_ne hne with hij | hji
      · rw [hcard_arc_lt hij] at hlen
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have htot := card_openArc_add_card_openArc (hw_mem i) (hw_mem j) (fun h ↦ hne (hw_inj h))
        rw [hcard_arc_lt hji, hlen, hcard] at htot
        have hdecomp : i.1 + m = (2 * m + 1) + j.1 := by omega
        rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt j.2]
    rw [← hj]
    exact congrArg w (Fin.ext hval)
  exact ⟨w, hw_mem, hw_inj, hw_surj, hw_strictMono, hw_next⟩

/-- Enumerate the vertices of a `q`-star in counterclockwise order from `x`, placing `x` at the
last index `2 * q` if `x ∈ S.vertices`. -/
private lemma exists_ccw_enum_last {S : CyclicPolygon} {q : ℕ} (hS : S.IsKStar q) (x y : Circle) :
    ∃ u : Fin (2 * q + 1) → Circle,
      (∀ i, u i ∈ S.vertices) ∧
      Function.Injective u ∧
      (∀ v ∈ S.vertices, ∃ i, u i = v) ∧
      (∀ i : Fin (2 * q + 1),
        S.next (u i) = u ⟨(i.1 + q) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩) ∧
      (∀ i : Fin (2 * q + 1), i.1 < 2 * q → u i ≠ x) ∧
      (∀ {i j : Fin (2 * q + 1)}, i < j → u j ≠ x →
        0 < Circle.angleDiff x (u i) ∧ Circle.angleDiff x (u i) < Circle.angleDiff x (u j)) ∧
      (∀ i : Fin (2 * q + 1),
        u i ∈ openArc S.vertices x y ↔ i.1 < (openArc S.vertices x y).card) := by
  classical
  obtain ⟨w, hw_mem, hw_inj, hw_surj, hw_mono, hw_next⟩ := exists_ccw_enum hS x
  let shift : ℕ := if x ∈ S.vertices then 1 else 0
  let u : Fin (2 * q + 1) → Circle :=
    fun i ↦ w ⟨(i.1 + shift) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩
  have hw0 : x ∈ S.vertices → w ⟨0, by omega⟩ = x := by
    intro hxS
    obtain ⟨i₀, hi₀⟩ := hw_surj x hxS
    have h0 : i₀ = ⟨0, by omega⟩ := by
      by_contra hne
      have hpos : (⟨0, by omega⟩ : Fin (2 * q + 1)) < i₀ :=
        Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
      have hlt := hw_mono hpos
      dsimp only at hlt
      rw [hi₀, Circle.angleDiff_self'] at hlt
      linarith [Circle.angleDiff_nonneg x (w ⟨0, by omega⟩)]
    exact h0 ▸ hi₀
  have hu_mem : ∀ i, u i ∈ S.vertices := fun i ↦ hw_mem _
  have hu_inj : Function.Injective u := by
    intro i j hij
    have hfin := Fin.ext_iff.mp (hw_inj hij)
    dsimp only [shift] at hfin
    split_ifs at hfin
    · by_cases hi : i.1 < 2 * q <;> by_cases hj : j.1 < 2 * q
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hfin
        exact Fin.ext (by omega)
      · have hj' : j.1 = 2 * q := by omega
        rw [Nat.mod_eq_of_lt (by omega), hj', Nat.mod_self] at hfin; omega
      · have hi' : i.1 = 2 * q := by omega
        rw [hi', Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hfin; omega
      · exact Fin.ext (by omega)
    · rw [add_zero, add_zero, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hfin
      exact Fin.ext hfin
  have hu_surj : ∀ v ∈ S.vertices, ∃ i, u i = v := by
    intro v hv
    obtain ⟨r, rfl⟩ := hw_surj v hv
    by_cases hxS : x ∈ S.vertices
    · by_cases hr0 : r.1 = 0
      · refine ⟨⟨2 * q, by omega⟩, congrArg w (Fin.ext ?_)⟩
        dsimp only [shift]; split_ifs
        rw [Nat.mod_self, hr0]
      · refine ⟨⟨r.1 - 1, by omega⟩, congrArg w (Fin.ext ?_)⟩
        dsimp only [shift]; split_ifs
        rw [show r.1 - 1 + 1 = r.1 by omega, Nat.mod_eq_of_lt r.2]
    · refine ⟨r, congrArg w (Fin.ext ?_)⟩
      dsimp only [shift]; split_ifs
      rw [add_zero, Nat.mod_eq_of_lt r.2]
  have hu_next : ∀ i : Fin (2 * q + 1),
      S.next (u i) = u ⟨(i.1 + q) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ := by
    intro i
    dsimp only [u]
    rw [hw_next]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show i.1 + shift + q = i.1 + q + shift by omega]
  have hu_ne_x : ∀ i : Fin (2 * q + 1), i.1 < 2 * q → u i ≠ x := by
    intro i hi hux
    have hxS : x ∈ S.vertices := hux ▸ hu_mem i
    have h1 : w ⟨(i.1 + 1) % (2 * q + 1), Nat.mod_lt _ (by omega)⟩ = w ⟨0, by omega⟩ := by
      rw [hw0 hxS]
      simpa only [u, shift, hxS, ↓reduceIte] using hux
    have h2 := Fin.ext_iff.mp (hw_inj h1)
    dsimp only at h2
    rw [Nat.mod_eq_of_lt (by omega)] at h2
    omega
  have hu_mono : ∀ {i j : Fin (2 * q + 1)}, i < j → u j ≠ x →
      0 < Circle.angleDiff x (u i) ∧ Circle.angleDiff x (u i) < Circle.angleDiff x (u j) := by
    intro i j hij hjx
    refine ⟨angleDiff_pos_of_ne (hu_ne_x i (by omega)), ?_⟩
    dsimp only [u, shift]
    split_ifs with hxS
    · have hjlt : j.1 < 2 * q := by
        by_contra hge
        apply hjx
        refine (congrArg w (Fin.ext ?_)).trans (hw0 hxS)
        dsimp only [shift]; split_ifs
        rw [show j.1 = 2 * q by omega, Nat.mod_self]
      exact hw_mono (Fin.mk_lt_mk.mpr (by
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega))
    · exact hw_mono (Fin.mk_lt_mk.mpr (by
        rw [add_zero, add_zero, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2]; exact hij))
  have hu_arc : ∀ i : Fin (2 * q + 1),
      u i ∈ openArc S.vertices x y ↔ i.1 < (openArc S.vertices x y).card := by
    let I : Finset (Fin (2 * q + 1)) :=
      (Finset.univ : Finset (Fin (2 * q + 1))).filter (fun i ↦ u i ∈ openArc S.vertices x y)
    have hI_down : ∀ {i j : Fin (2 * q + 1)}, i < j → j ∈ I → i ∈ I := by
      intro i j hij hjI
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, mem_openArc_iff] at hjI ⊢
      have hlt := hu_mono hij hjI.2.ne_one_two.symm
      have hj_ang := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hjI.2
      exact ⟨hu_mem i, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
        ⟨hlt.1, hlt.2.trans hj_ang.2⟩⟩
    have hI_card : I.card = (openArc S.vertices x y).card := by
      have himg : I.image u = openArc S.vertices x y := by
        ext z
        simp only [I, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ hi, fun hz ↦
          let ⟨i, hi⟩ := hu_surj z (openArc_subset S.vertices x y hz)
          ⟨i, hi.symm ▸ hz, hi⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hu_inj]
    intro i
    have hmemI : i ∈ I ↔ u i ∈ openArc S.vertices x y := by simp [I]
    rw [← hmemI, ← hI_card]
    constructor
    · intro hiI
      by_contra hge; push Not at hge
      have hsub : (Finset.univ : Finset (Fin (2 * q + 1))).filter (fun r ↦ r.1 < i.1 + 1) ⊆ I := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hr) with heq | hlt
        · exact (Fin.ext heq) ▸ hiI
        · exact hI_down hlt hiI
      have hle := Finset.card_le_card hsub
      rw [card_fin_filter_lt i.2] at hle; omega
    · intro hi_lt
      by_contra hi_not
      have hsub : I ⊆ (Finset.univ : Finset (Fin (2 * q + 1))).filter (fun r ↦ r.1 < i.1) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact hi_not ((Fin.ext heq) ▸ hr)
        · exact hi_not (hI_down hlt hr)
      have hle := Finset.card_le_card hsub
      rw [card_fin_filter_lt (le_of_lt i.2)] at hle; omega
  exact ⟨u, hu_mem, hu_inj, hu_surj, hu_next, hu_ne_x, hu_mono, hu_arc⟩

/-- Properties of the alternating walk `a_m = S_A.next^[m] a₀` in `S_A`. -/
private lemma star_seq_A {S_A : CyclicPolygon} (hA : S_A.IsStar)
    {x y a₀ a₁ : Circle} (ha : (a₀, a₁) ∈ S_A.edges) (hxy : (x, y) ∈ S_A.edges)
    (hyax : Circle.IsStrictCyclicTriple y a₀ x) :
    let k := (openArc S_A.vertices y a₀).card + 1
    let a := fun m : ℕ ↦ S_A.next^[m] a₀
    a 0 = a₀ ∧ a 1 = a₁ ∧ a (2 * k - 1) = x ∧ a (2 * k) = y ∧
    (∀ i, i + 1 < k →
      Circle.angleDiff x (a (2 * (i + 1) + 1)) < Circle.angleDiff x (a (2 * i + 1))) ∧
    (∀ i < k, a (2 * i + 1) = x → i = k - 1) ∧
    (∀ i < k, a (2 * i + 1) = x ∨ a (2 * i + 1) = a₁ ∨
      Circle.IsStrictCyclicTriple x (a (2 * i + 1)) a₁) := by
  classical
  obtain ⟨p, hAp⟩ := hA
  obtain ⟨w, hw_mem, hw_inj, hw_surj, hw_mono, hw_next⟩ := exists_ccw_enum hAp x
  have hxA : x ∈ S_A.vertices := (S_A.edges_subset _ hxy).1
  have ha₀A : a₀ ∈ S_A.vertices := (S_A.edges_subset _ ha).1
  have hw0 : w ⟨0, by omega⟩ = x := by
    obtain ⟨i₀, hi₀⟩ := hw_surj x hxA
    have h0 : i₀ = ⟨0, by omega⟩ := by
      by_contra hne
      have hpos : (⟨0, by omega⟩ : Fin (2 * p + 1)) < i₀ :=
        Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h))
      have hlt := hw_mono hpos
      dsimp only at hlt
      rw [hi₀, Circle.angleDiff_self'] at hlt
      linarith [Circle.angleDiff_nonneg x (w ⟨0, by omega⟩)]
    exact h0 ▸ hi₀
  have hwp : w ⟨p, by omega⟩ = y := by
    have hnext := hw_next ⟨0, by omega⟩
    rw [hw0, (eq_next_of_edge_mem hxy).symm] at hnext
    simpa [Nat.mod_eq_of_lt (show p < 2 * p + 1 by omega)] using hnext.symm
  obtain ⟨ia, hia⟩ := hw_surj a₀ ha₀A
  have hya_ang : Circle.angleDiff x y < Circle.angleDiff x a₀ :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hyax.rotate.rotate).2
  have hp_lt_ia : p < ia.1 :=
    hw_mono.lt_iff_lt.mp (show Circle.angleDiff x (w ⟨p, by omega⟩) < Circle.angleDiff x (w ia) by
      rw [hwp, hia]; exact hya_ang)
  let r : ℕ := ia.1 - p
  have hr_pos : 1 ≤ r := by omega
  have hr_le : r ≤ p := by omega
  have hr_eq : (openArc S_A.vertices y a₀).card = r - 1 := by
    have himg : openArc S_A.vertices y a₀ =
        ((Finset.univ : Finset (Fin (2 * p + 1))).filter
          (fun t ↦ p < t.1 ∧ t.1 < ia.1)).image w := by
      ext z
      simp only [mem_openArc_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzA, hz⟩
        obtain ⟨t, rfl⟩ := hw_surj z hzA
        have hlt := (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hya_ang).mp hz
        rw [← hwp, ← hia] at hlt
        exact ⟨t, ⟨hw_mono.lt_iff_lt.mp hlt.1, hw_mono.lt_iff_lt.mp hlt.2⟩, rfl⟩
      · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
        refine ⟨hw_mem t, (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo hya_ang).mpr ?_⟩
        rw [← hwp, ← hia]; exact ⟨hw_mono h1, hw_mono h2⟩
    rw [himg, Finset.card_image_of_injective _ hw_inj, card_fin_filter_Ioo (le_of_lt ia.2)]
  have hk_eq : (openArc S_A.vertices y a₀).card + 1 = r := by omega
  have heven : ∀ i ≤ r, S_A.next^[2 * i] a₀ = w ⟨p + r - i, by omega⟩ := by
    intro i
    induction i with
    | zero =>
      intro _
      simp only [mul_zero, Function.iterate_zero, id_eq, Nat.sub_zero]
      exact hia.symm.trans (congrArg w (Fin.ext (by dsimp; omega)))
    | succ i ih =>
      intro hi
      have h1 : S_A.next^[2 * i + 1] a₀ = w ⟨r - 1 - i, by omega⟩ := by
        rw [Function.iterate_succ_apply', ih (by omega), hw_next]
        congr 1; apply Fin.ext; dsimp only
        have hdecomp : p + r - i + p = (2 * p + 1) + (r - 1 - i) := by omega
        rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, Function.iterate_succ_apply', h1, hw_next]
      congr 1; apply Fin.ext; dsimp only
      rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hodd : ∀ i < r, S_A.next^[2 * i + 1] a₀ = w ⟨r - 1 - i, by omega⟩ := by
    intro i hi
    rw [Function.iterate_succ_apply', heven i (by omega), hw_next]
    congr 1; apply Fin.ext; dsimp only
    have hdecomp : p + r - i + p = (2 * p + 1) + (r - 1 - i) := by omega
    rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  rw [hk_eq]
  have ha1_eq : S_A.next^[1] a₀ = a₁ := by
    rw [Function.iterate_one]; exact (eq_next_of_edge_mem ha).symm
  refine ⟨rfl, ha1_eq, ?_, ?_, ?_, ?_, ?_⟩
  · have h2r : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
    rw [h2r, hodd (r - 1) (by omega)]
    exact (congrArg w (Fin.ext (by dsimp; omega))).trans hw0
  · rw [heven r le_rfl]
    exact (congrArg w (Fin.ext (by dsimp; omega))).trans hwp
  · intro i hi
    rw [hodd (i + 1) hi, hodd i (by omega)]
    exact hw_mono (Fin.mk_lt_mk.mpr (by omega))
  · intro i hi hax
    rw [hodd i hi, ← hw0] at hax
    have hfin := Fin.ext_iff.mp (hw_inj hax)
    dsimp only at hfin; omega
  · intro i hi
    rcases eq_or_ne i 0 with rfl | hi0
    · exact Or.inr (Or.inl ha1_eq)
    · rcases eq_or_ne i (r - 1) with rfl | hir
      · left
        rw [hodd (r - 1) (by omega)]
        exact (congrArg w (Fin.ext (by dsimp; omega))).trans hw0
      · right; right
        have ha1_w : a₁ = w ⟨r - 1, by omega⟩ := by
          rw [← ha1_eq]; simpa using hodd 0 (by omega)
        rw [hodd i hi, ha1_w]
        have hpos : 0 < Circle.angleDiff x (w ⟨r - 1 - i, by omega⟩) := by
          have h := hw_mono (a := ⟨0, by omega⟩) (b := ⟨r - 1 - i, by omega⟩)
            (Fin.mk_lt_mk.mpr (by omega))
          dsimp only at h
          rwa [hw0, Circle.angleDiff_self'] at h
        have hlt : Circle.angleDiff x (w ⟨r - 1 - i, by omega⟩) <
            Circle.angleDiff x (w ⟨r - 1, by omega⟩) :=
          hw_mono (Fin.mk_lt_mk.mpr (by omega))
        exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨hpos, hlt⟩

/-- Properties of the alternating walk `b_m = S_B.next^[m] b₀` in `S_B`. -/
private lemma star_seq_B {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S_B : CyclicPolygon} (hB_mem : S_B ∈ P.starDecompStars D)
    {x y b₀ b₁ : Circle} (hmin : P.IsMinimalEdge x y)
    (hb : (b₀, b₁) ∈ S_B.edges) (hxb₀y : Circle.IsStrictCyclicTriple x b₀ y) :
    let ℓ := (openArc S_B.vertices x b₀).card + 1
    let b := fun m : ℕ ↦ S_B.next^[m] b₀
    b 0 = b₀ ∧ b 1 = b₁ ∧
    (∀ j < ℓ, 0 < Circle.angleDiff x (b (2 * j)) ∧
      Circle.angleDiff x (b (2 * j)) < Circle.angleDiff x y) ∧
    (∀ j < ℓ, Circle.angleDiff x y < Circle.angleDiff x (b (2 * j + 1))) ∧
    (∀ j, j + 1 < ℓ →
      Circle.angleDiff x (b (2 * (j + 1) + 1)) < Circle.angleDiff x (b (2 * j + 1))) ∧
    (b (2 * ℓ) = x ∨ Circle.angleDiff x y ≤ Circle.angleDiff x (b (2 * ℓ))) := by
  classical
  obtain ⟨q, hBq⟩ := hD.star_of_mem hB_mem
  obtain ⟨u, hu_mem, hu_inj, hu_surj, hu_next, hu_ne_x, hu_mono, hu_arc⟩ :=
    exists_ccw_enum_last hBq x y
  have hB_edges_sub : S_B.edges ⊆ P.allEdges D := fun e he ↦
    hD.biUnion_edges ▸ mem_familyEdges_iff.mpr ⟨S_B, hB_mem, he⟩
  have hq_pos : 0 < q := hBq.1
  set c := (openArc S_B.vertices x y).card
  have hc_le_q : c ≤ q := by
    by_contra hgt; push Not at hgt
    have hu0_arc : u ⟨0, by omega⟩ ∈ openArc S_B.vertices x y := (hu_arc _).mpr (by dsimp; omega)
    have huq_arc : u ⟨q, by omega⟩ ∈ openArc S_B.vertices x y := (hu_arc _).mpr (by dsimp; omega)
    have hedge : (u ⟨0, by omega⟩, u ⟨q, by omega⟩) ∈ P.allEdges D := by
      apply hB_edges_sub
      have hnq : S_B.next (u ⟨0, by omega⟩) = u ⟨q, by omega⟩ := by
        rw [hu_next]; congr 1; apply Fin.ext; dsimp only
        rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      rw [← hnq]; exact S_B.next_edge_mem (hu_mem _)
    have hlt := hu_mono (i := ⟨0, by omega⟩) (j := ⟨q, by omega⟩)
      (Fin.mk_lt_mk.mpr hq_pos) (hu_ne_x ⟨q, by omega⟩ (by dsimp; omega))
    exact hmin.no_allEdges_inside hD.1 hedge
      ⟨(mem_openArc_iff.mp hu0_arc).2, (mem_openArc_iff.mp huq_arc).2,
        Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr hlt⟩
  have hb₀_arc : b₀ ∈ openArc S_B.vertices x y :=
    mem_openArc_iff.mpr ⟨(S_B.edges_subset _ hb).1, hxb₀y⟩
  obtain ⟨ib, hib⟩ := hu_surj b₀ (S_B.edges_subset _ hb).1
  set s : ℕ := ib.1
  have hs_lt_c : s < c := (hu_arc ib).mp (hib.symm ▸ hb₀_arc)
  have hs_lt_q : s < q := lt_of_lt_of_le hs_lt_c hc_le_q
  have hs_eq : (openArc S_B.vertices x b₀).card = s := by
    have himg : openArc S_B.vertices x b₀ =
        ((Finset.univ : Finset (Fin (2 * q + 1))).filter (fun r ↦ r.1 < s)).image u := by
      ext z
      simp only [mem_openArc_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hzB, hz⟩
        obtain ⟨r, rfl⟩ := hu_surj z hzB
        refine ⟨r, ?_, rfl⟩
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · exact hz.ne_two_three (by rw [show r = ib from Fin.ext heq.symm, hib])
        · by_cases hrx : u r = x
          · exact hz.ne_one_two hrx.symm
          · have hmono := hu_mono hlt hrx
            have hzlt := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hz
            rw [← hib] at hzlt; linarith
      · rintro ⟨r, hrs, rfl⟩
        have hlt := hu_mono (show r < ib from hrs) (hu_ne_x ib (by omega))
        rw [hib] at hlt
        exact ⟨hu_mem r, Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr hlt⟩
    rw [himg, Finset.card_image_of_injective _ hu_inj, card_fin_filter_lt (by omega)]
  have heven : ∀ j ≤ s, S_B.next^[2 * j] b₀ = u ⟨s - j, by omega⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [mul_zero, Function.iterate_zero, id_eq, Nat.sub_zero]
      exact hib.symm
    | succ j ih =>
      intro hj
      have h1 : S_B.next^[2 * j + 1] b₀ = u ⟨s - j + q, by omega⟩ := by
        rw [Function.iterate_succ_apply', ih (by omega), hu_next]
        congr 1; apply Fin.ext; dsimp only
        rw [Nat.mod_eq_of_lt (by omega)]
      rw [show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Function.iterate_succ_apply', h1, hu_next]
      congr 1; apply Fin.ext; dsimp only
      have hdecomp : s - j + q + q = (2 * q + 1) + (s - (j + 1)) := by omega
      rw [hdecomp, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hodd : ∀ j ≤ s, S_B.next^[2 * j + 1] b₀ = u ⟨s - j + q, by omega⟩ := by
    intro j hj
    rw [Function.iterate_succ_apply', heven j hj, hu_next]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
  have h2l : S_B.next^[2 * (s + 1)] b₀ = u ⟨2 * q, by omega⟩ := by
    rw [show 2 * (s + 1) = (2 * s + 1) + 1 by omega, Function.iterate_succ_apply',
      hodd s le_rfl, hu_next]
    congr 1; apply Fin.ext; dsimp only
    rw [Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  dsimp only
  rw [hs_eq]
  have hb1_eq : S_B.next^[1] b₀ = b₁ := by
    rw [Function.iterate_one]; exact (eq_next_of_edge_mem hb).symm
  have hb_even_arc : ∀ j < s + 1,
      0 < Circle.angleDiff x (S_B.next^[2 * j] b₀) ∧
      Circle.angleDiff x (S_B.next^[2 * j] b₀) < Circle.angleDiff x y := by
    intro j hj
    rw [heven j (by omega)]
    have hmem : u ⟨s - j, by omega⟩ ∈ openArc S_B.vertices x y := (hu_arc _).mpr (by dsimp; omega)
    exact Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp (mem_openArc_iff.mp hmem).2
  refine ⟨rfl, hb1_eq, hb_even_arc, ?_, ?_, ?_⟩
  · intro j hj
    have hnot_arc : S_B.next^[2 * j + 1] b₀ ∉ openArc S_B.vertices x y := by
      rw [hodd j (by omega), hu_arc]; dsimp; omega
    have hne_x : S_B.next^[2 * j + 1] b₀ ≠ x := by
      rw [hodd j (by omega)]; exact hu_ne_x ⟨s - j + q, by omega⟩ (by dsimp; omega)
    have hge : Circle.angleDiff x y ≤ Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) := by
      by_contra hlt; push Not at hlt
      exact hnot_arc (mem_openArc_iff.mpr
        ⟨next_iterate_mem_vertices S_B (S_B.edges_subset _ hb).1 _,
          Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨angleDiff_pos_of_ne hne_x, hlt⟩⟩)
    have hne_y : S_B.next^[2 * j + 1] b₀ ≠ y := by
      intro heqy
      have hedge : (S_B.next^[2 * j] b₀, y) ∈ P.allEdges D :=
        heqy ▸ hB_edges_sub (next_iterate_edge_mem S_B (S_B.edges_subset _ hb).1 (2 * j))
      exact not_allEdges_to_end_in_openArc hD.1 hmin.1 hedge
        (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr (hb_even_arc j hj))
    exact lt_of_le_of_ne hge (Circle.angleDiff_ne_of_ne hne_y.symm)
  · intro j hj
    rw [hodd (j + 1) (by omega), hodd j (by omega)]
    exact (hu_mono (Fin.mk_lt_mk.mpr (by omega))
      (hu_ne_x ⟨s - j + q, by omega⟩ (by dsimp; omega))).2
  · rw [h2l]
    by_cases hux : u ⟨2 * q, by omega⟩ = x
    · exact Or.inl hux
    · right
      by_contra hlt; push Not at hlt
      have hmem : u ⟨2 * q, by omega⟩ ∈ openArc S_B.vertices x y :=
        mem_openArc_iff.mpr ⟨hu_mem _,
          Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨angleDiff_pos_of_ne hux, hlt⟩⟩
      have h2q_lt := (hu_arc ⟨2 * q, by omega⟩).mp hmem
      dsimp only at h2q_lt; omega

end KStarEnumeration

section FindLinkablePair

/-- Extract the counterclockwise angle chain `0 < θ b₀ < θ y < θ b₁ < θ a₀` relative to `x` from
the five-point ordering `b₀, y, b₁, a₀, x`. -/
private lemma five_point_angles {x y a₀ b₀ b₁ : Circle}
    (hord1 : Circle.IsStrictCyclicTriple b₀ y b₁)
    (hord2 : Circle.IsStrictCyclicTriple b₀ b₁ a₀)
    (hord3 : Circle.IsStrictCyclicTriple b₀ a₀ x) :
    Circle.IsStrictCyclicTriple x b₀ y ∧
    Circle.IsStrictCyclicTriple y a₀ x ∧
    Circle.angleDiff x b₀ < Circle.angleDiff x y ∧
    Circle.angleDiff x y < Circle.angleDiff x b₁ ∧
    Circle.angleDiff x b₁ < Circle.angleDiff x a₀ := by
  have h1 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hord1
  have h2 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hord2
  have h3 := Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hord3
  have hxb₀y : Circle.IsStrictCyclicTriple x b₀ y :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr ⟨h1.1, by linarith⟩).rotate.rotate
  have hxyb₁ : Circle.IsStrictCyclicTriple x y b₁ :=
    ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (by linarith)).mpr
      ⟨h1.2, by linarith⟩).rotate.rotate
  have hxb₁a₀ : Circle.IsStrictCyclicTriple x b₁ a₀ :=
    ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (h2.2.trans h3.2)).mpr
      ⟨h2.2, h3.2⟩).rotate.rotate
  have hyax : Circle.IsStrictCyclicTriple y a₀ x :=
    (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (by linarith)).mpr ⟨by linarith, h3.2⟩
  exact ⟨hxb₀y, hyax,
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxb₀y).2,
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxyb₁).2,
    (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp hxb₁a₀).2⟩

/-- Core step at a maximal index `α < k` in slot `j`: assuming no linkable pair from
`a (2 * α + 1)`, the next even vertex `b (2 * j + 2)` must lie in `⟦a (2 * α + 1), b (2 * j)⸩`. -/
private lemma step_next_b_angle {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S_A S_B : CyclicPolygon}
    (hA_mem : S_A ∈ P.starDecompStars D) (hB_mem : S_B ∈ P.starDecompStars D)
    (hne : S_A ≠ S_B) {x y a₀ b₀ : Circle}
    (ha₀A : a₀ ∈ S_A.vertices) (hb₀B : b₀ ∈ S_B.vertices)
    {k α j : ℕ} (hα : α < k)
    (ha2k1 : S_A.next^[2 * k - 1] a₀ = x)
    (ha2k : S_A.next^[2 * k] a₀ = y)
    (ha_odd_dec : ∀ i, i + 1 < k →
      Circle.angleDiff x (S_A.next^[2 * (i + 1) + 1] a₀) <
        Circle.angleDiff x (S_A.next^[2 * i + 1] a₀))
    (hb_even_pos : 0 < Circle.angleDiff x (S_B.next^[2 * j] b₀))
    (hb_odd_gt_y : Circle.angleDiff x y < Circle.angleDiff x (S_B.next^[2 * j + 1] b₀))
    (hslot : Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) <
        Circle.angleDiff x (S_A.next^[2 * α] a₀) ∧
      Circle.angleDiff x (S_A.next^[2 * α + 1] a₀) ≤
        Circle.angleDiff x (S_B.next^[2 * j] b₀))
    (hmax : ∀ i < k, α < i →
      ¬ (Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) <
          Circle.angleDiff x (S_A.next^[2 * i] a₀) ∧
        Circle.angleDiff x (S_A.next^[2 * i + 1] a₀) ≤
          Circle.angleDiff x (S_B.next^[2 * j] b₀)))
    (hno : ∀ w : Circle, ¬ IsLinkableBetween S_A S_B (S_A.next^[2 * α + 1] a₀) w) :
    Circle.angleDiff x (S_A.next^[2 * α + 1] a₀) ≤
      Circle.angleDiff x (S_B.next^[2 * j + 2] b₀) ∧
    Circle.angleDiff x (S_B.next^[2 * j + 2] b₀) <
      Circle.angleDiff x (S_B.next^[2 * j] b₀) := by
  have hindep : MutuallyIndependent S_A S_B :=
    hD.areIndependent.mutuallyIndependent hA_mem hB_mem hne
  have hdisj : Disjoint S_A.edges S_B.edges :=
    hD.pairwiseDisjoint_edges hA_mem hB_mem hne
  let a := fun m : ℕ ↦ S_A.next^[m] a₀
  let b := fun m : ℕ ↦ S_B.next^[m] b₀
  have ha_lt_b : Circle.angleDiff x (a (2 * α + 1)) < Circle.angleDiff x (b (2 * j)) := by
    refine lt_of_le_of_ne hslot.2 ?_
    intro heq_ang
    have heq_pt : a (2 * α + 1) = b (2 * j) := by
      by_contra hne_pt; exact Circle.angleDiff_ne_of_ne hne_pt heq_ang
    have hα_lt : α + 1 < k := by
      by_contra hge
      have h2α : 2 * α + 1 = 2 * k - 1 := by omega
      have hbx : S_B.next^[2 * j] b₀ = x :=
        heq_pt.symm.trans (by dsimp only [a]; rw [h2α]; exact ha2k1)
      rw [hbx, Circle.angleDiff_self'] at hb_even_pos
      exact lt_irrefl 0 hb_even_pos
    have hvA : a (2 * α + 1) ∈ S_A.vertices := next_iterate_mem_vertices S_A ha₀A _
    have hvB : a (2 * α + 1) ∈ S_B.vertices := heq_pt ▸ next_iterate_mem_vertices S_B hb₀B _
    have hnext_gt : Circle.angleDiff x (b (2 * j + 1)) < Circle.angleDiff x (a (2 * (α + 1))) := by
      by_contra hle; push Not at hle
      have hne_end : a (2 * (α + 1)) ≠ b (2 * j + 1) := by
        intro heq_n
        have heA : (a (2 * α + 1), b (2 * j + 1)) ∈ S_A.edges := by
          rw [← heq_n, show 2 * (α + 1) = (2 * α + 1) + 1 by omega]
          exact next_iterate_edge_mem S_A ha₀A (2 * α + 1)
        have heB : (a (2 * α + 1), b (2 * j + 1)) ∈ S_B.edges := by
          rw [heq_pt]; exact next_iterate_edge_mem S_B hb₀B (2 * j)
        exact Finset.disjoint_left.mp hdisj heA heB
      have hlt_n := lt_of_le_of_ne hle (Circle.angleDiff_ne_of_ne hne_end)
      have htr : Circle.IsStrictCyclicTriple (S_A.next (a (2 * α + 1)))
          (S_B.next (a (2 * α + 1))) (S_A.prev (a (2 * α + 1))) := by
        have h1 : S_A.next (a (2 * α + 1)) = a (2 * (α + 1)) := by
          rw [show 2 * (α + 1) = (2 * α + 1) + 1 by omega]
          exact (Function.iterate_succ_apply' S_A.next (2 * α + 1) a₀).symm
        have h2 : S_B.next (a (2 * α + 1)) = b (2 * j + 1) := by
          rw [heq_pt]
          exact (Function.iterate_succ_apply' S_B.next (2 * j) b₀).symm
        rw [h1, h2, prev_next_iterate S_A ha₀A (2 * α)]
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hlt_n.trans hslot.1)).mpr
          ⟨hlt_n, hslot.1⟩
      exact hindep (a (2 * α + 1)) hvA hvB
        (areOverlapped_of_triple_next htr (S_B.prev_ne_next hvB))
    exact hmax (α + 1) hα_lt (by omega) ⟨hnext_gt, le_trans (ha_odd_dec α hα_lt).le hslot.2⟩
  have ha_next_le : Circle.angleDiff x (a (2 * α + 2)) ≤ Circle.angleDiff x (b (2 * j + 1)) := by
    by_cases hα_last : α + 1 < k
    · by_contra hgt; push Not at hgt
      have h2 : 2 * (α + 1) = 2 * α + 2 := by omega
      exact hmax (α + 1) hα_last (by omega)
        ⟨by rw [h2]; exact hgt, le_trans (ha_odd_dec α hα_last).le hslot.2⟩
    · have h2α2 : 2 * α + 2 = 2 * k := by omega
      have hay : a (2 * α + 2) = y := by dsimp only [a]; rw [h2α2]; exact ha2k
      rw [hay]; exact hb_odd_gt_y.le
  have hnot_tr : ¬ Circle.IsStrictCyclicTriple (b (2 * j + 2)) (a (2 * α + 1)) (b (2 * j)) := by
    intro htr_B
    rcases eq_or_lt_of_le ha_next_le with heq_ang | hlt_ang
    · have heq_w : a (2 * α + 2) = b (2 * j + 1) := by
        by_contra hne_w; exact Circle.angleDiff_ne_of_ne hne_w heq_ang
      have hwA : b (2 * j + 1) ∈ S_A.vertices := heq_w ▸ next_iterate_mem_vertices S_A ha₀A _
      have hwB : b (2 * j + 1) ∈ S_B.vertices := next_iterate_mem_vertices S_B hb₀B _
      apply hindep (b (2 * j + 1)) hwA hwB
      rw [areOverlapped_iff_endpoints,
        show S_A.prev (b (2 * j + 1)) = a (2 * α + 1) from
          heq_w ▸ prev_next_iterate S_A ha₀A (2 * α + 1),
        prev_next_iterate S_B hb₀B (2 * j),
        (Function.iterate_succ_apply' S_B.next (2 * j + 1) b₀).symm]
      exact ⟨rfl, Or.inr (Or.inl htr_B)⟩
    · have htr_A : Circle.IsStrictCyclicTriple (S_A.next (a (2 * α + 1))) (b (2 * j + 1))
          (S_A.prev (a (2 * α + 1))) := by
        rw [prev_next_iterate S_A ha₀A (2 * α),
          (Function.iterate_succ_apply' S_A.next (2 * α + 1) a₀).symm]
        exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hlt_ang.trans hslot.1)).mpr
          ⟨hlt_ang, hslot.1⟩
      have htr_B' : Circle.IsStrictCyclicTriple (S_B.next (b (2 * j + 1))) (a (2 * α + 1))
          (S_B.prev (b (2 * j + 1))) := by
        rw [prev_next_iterate S_B hb₀B (2 * j),
          (Function.iterate_succ_apply' S_B.next (2 * j + 1) b₀).symm]
        exact htr_B
      exact hno (b (2 * j + 1)) ⟨next_iterate_mem_vertices S_A ha₀A _,
        next_iterate_mem_vertices S_B hb₀B _, htr_A, htr_B'⟩
  have hne_b : b (2 * j + 2) ≠ b (2 * j) := by
    have h1 : S_B.next (b (2 * j + 1)) = b (2 * j + 2) :=
      (Function.iterate_succ_apply' S_B.next (2 * j + 1) b₀).symm
    have h2 : S_B.prev (b (2 * j + 1)) = b (2 * j) := prev_next_iterate S_B hb₀B (2 * j)
    rw [← h1, ← h2]
    exact (S_B.prev_ne_next (next_iterate_mem_vertices S_B hb₀B _)).symm
  constructor
  · by_contra hlt; push Not at hlt
    exact hnot_tr ((Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo (hlt.trans ha_lt_b)).mpr
      ⟨hlt, ha_lt_b⟩)
  · by_contra hge; push Not at hge
    have hgt := lt_of_le_of_ne hge (Circle.angleDiff_ne_of_ne hne_b.symm)
    exact hnot_tr ((isStrictCyclicTriple_iff_angleDiff_lt_or_gt hgt).mpr (Or.inr ha_lt_b))

private lemma inSlot_iff_angleDiff {x u v w z : Circle}
    (hu_pos : 0 < Circle.angleDiff x u) (hw_pos : 0 < Circle.angleDiff x w) :
    (Circle.IsStrictCyclicTriple u v x ∧
      (z = x ∨ z = w ∨ Circle.IsStrictCyclicTriple x z w)) ↔
    (Circle.angleDiff x u < Circle.angleDiff x v ∧
      Circle.angleDiff x z ≤ Circle.angleDiff x w) := by
  have h1 : Circle.IsStrictCyclicTriple u v x ↔ Circle.angleDiff x u < Circle.angleDiff x v := by
    have hxu : Circle.angleDiff x x < Circle.angleDiff x u := by rwa [Circle.angleDiff_self']
    rw [isStrictCyclicTriple_iff_angleDiff_lt_or_gt hxu, Circle.angleDiff_self']
    exact ⟨fun h ↦ h.resolve_right (not_lt.mpr (Circle.angleDiff_nonneg x v)), Or.inl⟩
  have h2 : (z = x ∨ z = w ∨ Circle.IsStrictCyclicTriple x z w) ↔
      Circle.angleDiff x z ≤ Circle.angleDiff x w := by
    constructor
    · rintro (rfl | rfl | h)
      · rw [Circle.angleDiff_self']; exact hw_pos.le
      · exact le_rfl
      · exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h).2.le
    · intro hle
      by_cases hzx : z = x
      · exact Or.inl hzx
      · rcases eq_or_lt_of_le hle with heq | hlt
        · right; left; by_contra hzw; exact Circle.angleDiff_ne_of_ne hzw heq
        · exact Or.inr (Or.inr (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mpr
            ⟨angleDiff_pos_of_ne hzx, hlt⟩))
  exact and_congr h1 h2

/-- Inductive Claim in the proof of Lemma `la_find_linkable_pair`: assuming no linkable pair
starts at any odd iterate `S_A.next^[2 * i + 1] a₀` (`0 ≤ i ≤ k - 1`), every alternating arc
between `b_{2j+1}` and `b_{2j}` (`0 ≤ j ≤ ℓ - 1`) contains a consecutive pair
`(a_{2i}, a_{2i+1})`. -/
theorem la_find_linkable_pair_claim {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S_A S_B : CyclicPolygon}
    (hA_mem : S_A ∈ P.starDecompStars D) (hB_mem : S_B ∈ P.starDecompStars D)
    (hne : S_A ≠ S_B) {x y a₀ a₁ b₀ b₁ : Circle}
    (hmin : P.IsMinimalEdge x y)
    (ha : (a₀, a₁) ∈ S_A.edges) (hxy : (x, y) ∈ S_A.edges)
    (hb : (b₀, b₁) ∈ S_B.edges)
    (hord1 : Circle.IsStrictCyclicTriple b₀ y b₁)
    (hord2 : Circle.IsStrictCyclicTriple b₀ b₁ a₀)
    (hord3 : Circle.IsStrictCyclicTriple b₀ a₀ x)
    (ha₁ : a₁ = x ∨ a₁ = b₀ ∨ Circle.IsStrictCyclicTriple x a₁ b₀)
    (hno : ∀ i ≤ (openArc S_A.vertices y a₀).card, ∀ w : Circle,
      ¬ IsLinkableBetween S_A S_B (S_A.next^[2 * i + 1] a₀) w) :
    ∀ j ≤ (openArc S_B.vertices x b₀).card,
      ∃ i ≤ (openArc S_A.vertices y a₀).card,
        Circle.IsStrictCyclicTriple (S_B.next^[2 * j + 1] b₀) (S_A.next^[2 * i] a₀) x ∧
        (S_A.next^[2 * i + 1] a₀ = x ∨
          S_A.next^[2 * i + 1] a₀ = S_B.next^[2 * j] b₀ ∨
          Circle.IsStrictCyclicTriple x (S_A.next^[2 * i + 1] a₀) (S_B.next^[2 * j] b₀)) := by
  classical
  have hA : S_A.IsStar := hD.star_of_mem hA_mem
  have ha₀A : a₀ ∈ S_A.vertices := (S_A.edges_subset _ ha).1
  have hb₀B : b₀ ∈ S_B.vertices := (S_B.edges_subset _ hb).1
  obtain ⟨hxb₀y, hyax, _, _, hb₁_lt_a₀⟩ := five_point_angles hord1 hord2 hord3
  set k := (openArc S_A.vertices y a₀).card + 1
  set ℓ := (openArc S_B.vertices x b₀).card + 1
  obtain ⟨ha0, ha1, ha2k1, ha2k, ha_odd_dec, _, _⟩ := star_seq_A hA ha hxy hyax
  obtain ⟨hb0, hb1, hb_even, hb_odd_gt_y, hb_odd_dec, _⟩ := star_seq_B hD hB_mem hmin hb hxb₀y
  have hy_pos : 0 < Circle.angleDiff x y :=
    lt_trans (hb_even 0 (by omega)).1 (hb_even 0 (by omega)).2
  have hstep : ∀ j < ℓ, ∃ i < k,
      Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) < Circle.angleDiff x (S_A.next^[2 * i] a₀) ∧
      Circle.angleDiff x (S_A.next^[2 * i + 1] a₀) ≤ Circle.angleDiff x (S_B.next^[2 * j] b₀) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, by omega, ?_, ?_⟩
      · simpa only [mul_zero, zero_add, ha0, hb1] using hb₁_lt_a₀
      · simp only [mul_zero, zero_add, ha1, hb0]
        rcases ha₁ with h | h | h
        · rw [h, Circle.angleDiff_self']; exact Circle.angleDiff_nonneg x b₀
        · rw [h]
        · exact (Circle.isStrictCyclicTriple_iff_angleDiff_lt.mp h).2.le
    | succ j ih =>
      intro hj
      obtain ⟨i₀, hi₀, hslot₀⟩ := ih (by omega)
      let S_j : Finset ℕ := (Finset.range k).filter fun i ↦
        Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) < Circle.angleDiff x (S_A.next^[2 * i] a₀) ∧
        Circle.angleDiff x (S_A.next^[2 * i + 1] a₀) ≤ Circle.angleDiff x (S_B.next^[2 * j] b₀)
      have hSj_ne : S_j.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₀, hslot₀⟩⟩
      let α := S_j.max' hSj_ne
      have hα_mem := Finset.mem_filter.mp (Finset.max'_mem S_j hSj_ne)
      have hα_lt : α < k := Finset.mem_range.mp hα_mem.1
      have hα_max : ∀ i < k, α < i →
          ¬ (Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) <
              Circle.angleDiff x (S_A.next^[2 * i] a₀) ∧
            Circle.angleDiff x (S_A.next^[2 * i + 1] a₀) ≤
              Circle.angleDiff x (S_B.next^[2 * j] b₀)) := by
        intro i hi hαi hsi
        have hle := Finset.le_max' S_j i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hsi⟩)
        omega
      have hnext := step_next_b_angle hD hA_mem hB_mem hne ha₀A hb₀B hα_lt ha2k1 ha2k ha_odd_dec
        (hb_even j (by omega)).1 (hb_odd_gt_y j (by omega)) hα_mem.2 hα_max (hno α (by omega))
      refine ⟨α, hα_lt, (hb_odd_dec j hj).trans hα_mem.2.1, ?_⟩
      have h2j : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [h2j]; exact hnext.1
  intro j hj
  obtain ⟨i, hi, hslot⟩ := hstep j (by omega)
  exact ⟨i, by omega, (inSlot_iff_angleDiff (hy_pos.trans (hb_odd_gt_y j (by omega)))
    (hb_even j (by omega)).1).mpr hslot⟩

/-- If `S_A` and `S_B` are distinct stars in a star decomposition of `P` with a minimal edge
`(x, y)` belonging to `S_A`, `(a₀, a₁) ∈ S_A.edges`, `(b₀, b₁) ∈ S_B.edges`, `b₀, y, b₁, a₀, x`
are strictly counterclockwise, and `a₁ ∈ ⟦x b₀⟧`, then there exists a linkable pair `(a, b)`
between `S_A` and `S_B` with `a ∈ ⟦x a₁⟧`. -/
theorem la_find_linkable_pair {P : CyclicPolygon} {D : Finset (Sym2 Circle)}
    (hD : P.IsStarDecomp D) {S_A S_B : CyclicPolygon}
    (hA_mem : S_A ∈ P.starDecompStars D) (hB_mem : S_B ∈ P.starDecompStars D)
    (hne : S_A ≠ S_B) {x y a₀ a₁ b₀ b₁ : Circle}
    (hmin : P.IsMinimalEdge x y)
    (ha : (a₀, a₁) ∈ S_A.edges) (hxy : (x, y) ∈ S_A.edges)
    (hb : (b₀, b₁) ∈ S_B.edges)
    (hord1 : Circle.IsStrictCyclicTriple b₀ y b₁)
    (hord2 : Circle.IsStrictCyclicTriple b₀ b₁ a₀)
    (hord3 : Circle.IsStrictCyclicTriple b₀ a₀ x)
    (ha₁ : a₁ = x ∨ a₁ = b₀ ∨ Circle.IsStrictCyclicTriple x a₁ b₀) :
    ∃ a b : Circle, IsLinkableBetween S_A S_B a b ∧
      (a = x ∨ a = a₁ ∨ Circle.IsStrictCyclicTriple x a a₁) := by
  classical
  have hA : S_A.IsStar := hD.star_of_mem hA_mem
  have ha₀A : a₀ ∈ S_A.vertices := (S_A.edges_subset _ ha).1
  have hb₀B : b₀ ∈ S_B.vertices := (S_B.edges_subset _ hb).1
  obtain ⟨hxb₀y, hyax, _, _, _⟩ := five_point_angles hord1 hord2 hord3
  set k := (openArc S_A.vertices y a₀).card + 1
  set ℓ := (openArc S_B.vertices x b₀).card + 1
  obtain ⟨_, _, ha2k1, ha2k, ha_odd_dec, _, ha_in_arc⟩ := star_seq_A hA ha hxy hyax
  obtain ⟨_, _, hb_even, hb_odd_gt_y, _, hb_2l⟩ := star_seq_B hD hB_mem hmin hb hxb₀y
  by_contra hcontra
  have hno : ∀ i ≤ (openArc S_A.vertices y a₀).card, ∀ w : Circle,
      ¬ IsLinkableBetween S_A S_B (S_A.next^[2 * i + 1] a₀) w := fun i hi w hlink ↦
    hcontra ⟨S_A.next^[2 * i + 1] a₀, w, hlink, ha_in_arc i (by omega)⟩
  let j := ℓ - 1
  have hj_lt : j < ℓ := by omega
  obtain ⟨i₀, hi₀, hslot₀_tr⟩ := la_find_linkable_pair_claim hD hA_mem hB_mem hne hmin ha hxy hb
    hord1 hord2 hord3 ha₁ hno j (by omega)
  have hy_pos : 0 < Circle.angleDiff x y :=
    lt_trans (hb_even 0 (by omega)).1 (hb_even 0 (by omega)).2
  have hslot₀ := (inSlot_iff_angleDiff (hy_pos.trans (hb_odd_gt_y j hj_lt))
    (hb_even j hj_lt).1).mp hslot₀_tr
  let S_j : Finset ℕ := (Finset.range k).filter fun i ↦
    Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) < Circle.angleDiff x (S_A.next^[2 * i] a₀) ∧
    Circle.angleDiff x (S_A.next^[2 * i + 1] a₀) ≤ Circle.angleDiff x (S_B.next^[2 * j] b₀)
  have hSj_ne : S_j.Nonempty :=
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hslot₀⟩⟩
  let β := S_j.max' hSj_ne
  have hβ_mem := Finset.mem_filter.mp (Finset.max'_mem S_j hSj_ne)
  have hβ_lt : β < k := Finset.mem_range.mp hβ_mem.1
  have hβ_max : ∀ i < k, β < i →
      ¬ (Circle.angleDiff x (S_B.next^[2 * j + 1] b₀) <
          Circle.angleDiff x (S_A.next^[2 * i] a₀) ∧
        Circle.angleDiff x (S_A.next^[2 * i + 1] a₀) ≤
          Circle.angleDiff x (S_B.next^[2 * j] b₀)) := by
    intro i hi hβi hsi
    have hle := Finset.le_max' S_j i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hsi⟩)
    omega
  have hnext := step_next_b_angle hD hA_mem hB_mem hne ha₀A hb₀B hβ_lt ha2k1 ha2k ha_odd_dec
    (hb_even j hj_lt).1 (hb_odd_gt_y j hj_lt) hβ_mem.2 hβ_max (hno β (by omega))
  have h2l_eq : 2 * j + 2 = 2 * ℓ := by omega
  rw [h2l_eq] at hnext
  have hb2l_x : S_B.next^[2 * ℓ] b₀ = x := by
    rcases hb_2l with hx | hge
    · exact hx
    · exact absurd (lt_of_le_of_lt hge (hnext.2.trans (hb_even j hj_lt).2)) (lt_irrefl _)
  have ha_x : S_A.next^[2 * β + 1] a₀ = x := by
    have hle0 : Circle.angleDiff x (S_A.next^[2 * β + 1] a₀) ≤ 0 := by
      simpa [hb2l_x, Circle.angleDiff_self'] using hnext.1
    exact angleDiff_eq_zero_iff.mp (le_antisymm hle0 (Circle.angleDiff_nonneg x _))
  have hxA : x ∈ S_A.vertices := (S_A.edges_subset _ hxy).1
  have hxB : x ∈ S_B.vertices := hb2l_x ▸ next_iterate_mem_vertices S_B hb₀B (2 * ℓ)
  have hSA_prev : S_A.prev x = S_A.next^[2 * β] a₀ := ha_x ▸ prev_next_iterate S_A ha₀A (2 * β)
  have hSA_next : S_A.next x = y := (eq_next_of_edge_mem hxy).symm
  have hSB_prev : S_B.prev x = S_B.next^[2 * j + 1] b₀ := by
    rw [← hb2l_x, ← h2l_eq]
    exact prev_next_iterate S_B hb₀B (2 * j + 1)
  have htr : Circle.IsStrictCyclicTriple (S_A.next x) (S_B.prev x) (S_A.prev x) := by
    rw [hSA_next, hSB_prev, hSA_prev]
    exact (Circle.isStrictCyclicTriple_iff_angleDiff_mem_Ioo
      ((hb_odd_gt_y j hj_lt).trans hβ_mem.2.1)).mpr ⟨hb_odd_gt_y j hj_lt, hβ_mem.2.1⟩
  apply hD.areIndependent.mutuallyIndependent hA_mem hB_mem hne x hxA hxB
  rw [areOverlapped_iff_endpoints]
  exact ⟨rfl, Or.inr (Or.inr htr)⟩

end FindLinkablePair

end CyclicPolygon

end Papers.arxiv_2601_14585
