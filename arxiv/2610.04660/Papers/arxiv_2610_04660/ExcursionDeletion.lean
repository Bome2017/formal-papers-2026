module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Yaokun Feng, Hui Lei, Zijian
   Ren, "The asymptotic maximum oriented diameter of graphs", arXiv:2610.04660,
   https://arxiv.org/abs/2610.04660. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04660.Defs

/-!
# Single-Boundary and Two-Boundary Excursion Deletion

Reusable excursion-deletion and distance-splitting lemmas for undirected graphs (`SimpleGraph`) and
directed orientations (`Digraph`) across single-boundary vertex subsets `S` and two-boundary
intersections `S₁ ∩ S₂`, together with the embedding-pullback interface `comapDigraph`.

## Main declarations

- `Papers.arxiv_2610_04660.excursion_delete_simple_walk`,
  `Papers.arxiv_2610_04660.dist_induce_eq_of_single_boundary`,
  `Papers.arxiv_2610_04660.dist_eq_add_of_mem_not_mem`: undirected excursion deletion and
  distance splitting across a single boundary vertex.
- `Papers.arxiv_2610_04660.excursion_delete_walk`,
  `Papers.arxiv_2610_04660.digraph_dist_induce_eq_of_single_boundary`,
  `Papers.arxiv_2610_04660.digraph_dist_eq_add_of_mem_not_mem`: directed excursion deletion and
  distance splitting across a single boundary vertex.
- `Papers.arxiv_2610_04660.excursion_delete_walk_inter`,
  `Papers.arxiv_2610_04660.isStronglyConnected_induce_inter_of_two_boundaries`: two-boundary
  excursion deletion and distance preservation.
- `Papers.arxiv_2610_04660.comapDigraph`,
  `Papers.arxiv_2610_04660.isStronglyConnected_and_dist_comapDigraph_of_single_boundary`,
  `Papers.arxiv_2610_04660.isStronglyConnected_and_dist_comapDigraph_of_two_boundaries`:
  digraph pullback along graph embeddings.

## Source correspondence

Formalizes the single-boundary and two-boundary restriction arguments used in Lemma
`lem:cactus-root` (`new4__2_.tex:547-554`) and Proposition
`prop:lower` (`new4__2_.tex:581-614`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_04660

open SimpleGraph Relation

section SingleBoundaryExcursion

variable {V W : Type*}

/-! ### Undirected Single-Boundary Excursion Deletion and Crossing -/

/-- Any walk from `u ∈ S` to `w ∉ S` visits the unique boundary vertex `z` of `S`. -/
theorem mem_support_of_mem_not_mem {G : SimpleGraph V} {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u w : V} (hu : u ∈ S) (hw : w ∉ S)
    (p : G.Walk u w) : z ∈ p.support := by
  induction p with
  | nil => exact absurd hu hw
  | @cons a b _ hab q ih =>
    by_cases hb : b ∈ S
    · exact List.mem_cons_of_mem _ (ih hb hw)
    · obtain rfl := hbdy a hu b hb hab; exact Walk.start_mem_support _

private lemma excursion_delete_simple_walk_aux {G : SimpleGraph V} {S : Set V} {z : V}
    (hz : z ∈ S) (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) :
    ∀ (n : ℕ) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : G.Walk u v),
      p.length ≤ n → ∃ q : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length ≤ p.length := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hu hv p hlen
    by_cases hp : ∀ x ∈ p.support, x ∈ S
    · exact ⟨p.induce S hp,
        le_of_eq (by rw [← Walk.length_map (Embedding.induce S).toHom, Walk.map_induce]; rfl)⟩
    · push Not at hp; obtain ⟨y, hy_supp, hy_not⟩ := hp
      let p₁ := p.takeUntil y hy_supp; let p₂ := p.dropUntil y hy_supp
      have hlen_split : p₁.length + p₂.length = p.length := by
        rw [← Walk.length_append, p.take_spec hy_supp]
      have hz₁ : z ∈ p₁.support := mem_support_of_mem_not_mem hbdy hu hy_not p₁
      have hz₂ : z ∈ p₂.support := by
        simpa [Walk.support_reverse] using mem_support_of_mem_not_mem hbdy hv hy_not p₂.reverse
      let p₁' := p₁.takeUntil z hz₁; let p₂' := p₂.dropUntil z hz₂
      have hne : z ≠ y := fun h ↦ hy_not (h ▸ hz)
      have h1 : 1 ≤ (p₁.dropUntil z hz₁).length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne)
      have h2 : 1 ≤ (p₂.takeUntil z hz₂).length :=
        Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hne.symm)
      have hl1 : p₁'.length + (p₁.dropUntil z hz₁).length = p₁.length := by
        rw [← Walk.length_append, p₁.take_spec hz₁]
      have hl2 : (p₂.takeUntil z hz₂).length + p₂'.length = p₂.length := by
        rw [← Walk.length_append, p₂.take_spec hz₂]
      obtain ⟨q₁, hq₁⟩ := ih p₁'.length (by omega) hu hz p₁' le_rfl
      obtain ⟨q₂, hq₂⟩ := ih p₂'.length (by omega) hz hv p₂' le_rfl
      exact ⟨q₁.append q₂, by rw [Walk.length_append]; omega⟩

/-- **Undirected excursion deletion**: every walk between vertices of a single-boundary set `S`
yields a walk in `G.induce S` of no greater length. -/
theorem excursion_delete_simple_walk {G : SimpleGraph V} {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (p : G.Walk u v) : ∃ q : (G.induce S).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length ≤ p.length :=
  excursion_delete_simple_walk_aux hz hbdy p.length hu hv p le_rfl

/-- Single-boundary induced subgraphs of connected graphs are connected. -/
theorem connected_induce_of_single_boundary {G : SimpleGraph V} {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) (hG : G.Connected) :
    (G.induce S).Connected := by
  have : Nonempty S := ⟨⟨z, hz⟩⟩
  refine Connected.mk fun u v ↦ ?_
  obtain ⟨p⟩ := hG u.1 v.1
  obtain ⟨q, _⟩ := excursion_delete_simple_walk hz hbdy u.2 v.2 p
  exact ⟨q⟩

/-- Single-boundary subsets preserve undirected extended distances. -/
theorem edist_induce_eq_of_single_boundary {G : SimpleGraph V} {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) (u v : S) :
    (G.induce S).edist u v = G.edist u.1 v.1 := by
  refine le_antisymm ?_ (Hom.edist_le (Embedding.induce S).toHom u v)
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := excursion_delete_simple_walk hz hbdy u.2 v.2 p
  exact q.edist_le.trans (Nat.cast_le.mpr hq)

/-- Single-boundary subsets preserve undirected `ℕ`-valued distances. -/
theorem dist_induce_eq_of_single_boundary {G : SimpleGraph V} {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) (u v : S) :
    (G.induce S).dist u v = G.dist u.1 v.1 := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_induce_eq_of_single_boundary hz hbdy u v]

/-- Extended distance from `u ∈ S` to `w ∉ S` splits at the unique boundary `z`. -/
theorem edist_eq_add_of_mem_not_mem {G : SimpleGraph V} {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u w : V} (hu : u ∈ S) (hw : w ∉ S) :
    G.edist u w = G.edist u z + G.edist z w := by
  classical
  refine le_antisymm G.edist_triangle ?_
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  have hz : z ∈ p.support := mem_support_of_mem_not_mem hbdy hu hw p
  have hlen : (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
    rw [← Walk.length_append, p.take_spec hz]
  exact (add_le_add (p.takeUntil z hz).edist_le (p.dropUntil z hz).edist_le).trans_eq
    (by dsimp only; rw [← Nat.cast_add, hlen])

/-- Extended distance from `w ∉ S` to `u ∈ S` splits at the unique boundary `z`. -/
theorem edist_eq_add_of_not_mem_mem {G : SimpleGraph V} {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {w u : V} (hw : w ∉ S) (hu : u ∈ S) :
    G.edist w u = G.edist w z + G.edist z u := by
  rw [SimpleGraph.edist_comm, edist_eq_add_of_mem_not_mem hbdy hu hw, add_comm]
  congr 1 <;> exact SimpleGraph.edist_comm

/-- `ℕ`-valued distance from `u ∈ S` to `w ∉ S` splits at the unique boundary `z`. -/
theorem dist_eq_add_of_mem_not_mem {G : SimpleGraph V} {S : Set V} {z : V} (hG : G.Connected)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u w : V} (hu : u ∈ S) (hw : w ∉ S) :
    G.dist u w = G.dist u z + G.dist z w := by
  have heq := edist_eq_add_of_mem_not_mem hbdy hu hw
  rw [← (hG u w).coe_dist_eq_edist, ← (hG u z).coe_dist_eq_edist,
    ← (hG z w).coe_dist_eq_edist, ← Nat.cast_add] at heq
  exact Nat.cast_injective heq

/-- `ℕ`-valued distance from `w ∉ S` to `u ∈ S` splits at the unique boundary `z`. -/
theorem dist_eq_add_of_not_mem_mem {G : SimpleGraph V} {S : Set V} {z : V} (hG : G.Connected)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {w u : V} (hw : w ∉ S) (hu : u ∈ S) :
    G.dist w u = G.dist w z + G.dist z u := by
  rw [G.dist_comm, dist_eq_add_of_mem_not_mem hG hbdy hu hw, add_comm]
  congr 1 <;> exact G.dist_comm

/-- Two-boundary undirected excursion deletion on `S₁ ∩ S₂`. -/
theorem excursion_delete_simple_walk_inter {G : SimpleGraph V} {S₁ S₂ : Set V} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ S₁) (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁)
    (hz₂ : z₂ ∈ S₁ ∩ S₂) (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = z₂)
    {u v : V} (hu : u ∈ S₁ ∩ S₂) (hv : v ∈ S₁ ∩ S₂) (p : G.Walk u v) :
    ∃ q : (G.induce (S₁ ∩ S₂)).Walk ⟨u, hu⟩ ⟨v, hv⟩, q.length ≤ p.length := by
  obtain ⟨q₁, hq₁⟩ := excursion_delete_simple_walk hz₁ hbdy₁ hu.1 hv.1 p
  let T : Set S₁ := {x : S₁ | x.1 ∈ S₂}
  have hbdyT : ∀ x ∈ T, ∀ y ∉ T, (G.induce S₁).Adj x y → x = ⟨z₂, hz₂.1⟩ := fun x hx y hy hxy ↦
    Subtype.ext (hbdy₂ x.1 hx y.1 hy hxy)
  obtain ⟨q₂, hq₂⟩ := excursion_delete_simple_walk (G := G.induce S₁) (S := T)
    (z := ⟨z₂, hz₂.1⟩) hz₂.2 hbdyT hu.2 hv.2 q₁
  let f : (G.induce S₁).induce T →g G.induce (S₁ ∩ S₂) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, map_rel' := fun h ↦ h }
  refine ⟨(q₂.map f).copy rfl rfl, ?_⟩
  rw [Walk.length_copy, Walk.length_map]; exact hq₂.trans hq₁

/-- Two-boundary intersections preserve undirected extended distances. -/
theorem edist_induce_inter_eq {G : SimpleGraph V} {S₁ S₂ : Set V} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ S₁) (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁)
    (hz₂ : z₂ ∈ S₁ ∩ S₂) (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = z₂)
    (u v : ↥(S₁ ∩ S₂)) : (G.induce (S₁ ∩ S₂)).edist u v = G.edist u.1 v.1 := by
  refine le_antisymm ?_ (Hom.edist_le (Embedding.induce (S₁ ∩ S₂)).toHom u v)
  rw [edist_eq_sInf]; refine le_sInf ?_; rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq⟩ := excursion_delete_simple_walk_inter hz₁ hbdy₁ hz₂ hbdy₂ u.2 v.2 p
  exact q.edist_le.trans (Nat.cast_le.mpr hq)

/-! ### Directed Single-Boundary Excursion Deletion and Crossing -/

private lemma arrowWalk_length_comp {Q : V → V → Type*} {u v w : V}
    (p : TauCeti.ArrowWalk Q u v) (q : TauCeti.ArrowWalk Q v w) :
    TauCeti.ArrowWalk.length (TauCeti.ArrowWalk.comp p q) =
      TauCeti.ArrowWalk.length p + TauCeti.ArrowWalk.length q :=
  @Quiver.Path.length_comp V ⟨Q⟩ _ _ p _ q

private lemma arrowWalk_exists_eq_comp_of_mem_vertices {Q : V → V → Type*} {u v : V}
    (p : TauCeti.ArrowWalk Q u v) {y : V} (hy : y ∈ TauCeti.ArrowWalk.vertices p) :
    ∃ (p₁ : TauCeti.ArrowWalk Q u y) (p₂ : TauCeti.ArrowWalk Q y v),
      p = TauCeti.ArrowWalk.comp p₁ p₂ :=
  @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ u v p y hy

private lemma bdy_adj_of_orientation {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z)
    {u w : V} (hu : u ∈ S) (hw : w ∉ S) (h : D.Adj u w ∨ D.Adj w u) : u = z :=
  h.elim (fun huw ↦ hbdy u hu w hw (hor.adj_of_adj huw))
    (fun hwu ↦ hbdy u hu w hw (hor.adj_of_adj hwu).symm)

/-- Every directed walk in `D` from `u ∈ S` to `w ∉ S` visits the unique boundary `z`. -/
theorem mem_vertices_of_mem_not_mem {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u w : V} (hu : u ∈ S) (hw : w ∉ S)
    (p : TauCeti.ArrowWalk D.AdjHom u w) : z ∈ p.vertices := by
  obtain ⟨x, y, e, he, hx, hy⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem p hu hw
  have hxz : x = z := bdy_adj_of_orientation hor hbdy hx hy (.inl e.down)
  exact hxz ▸ TauCeti.ArrowWalk.source_mem_vertices_of_mem_arrows p he

/-- Every directed walk in `D` from `w ∉ S` to `u ∈ S` visits the unique boundary `z`. -/
theorem mem_vertices_of_not_mem_mem {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {w u : V} (hw : w ∉ S) (hu : u ∈ S)
    (p : TauCeti.ArrowWalk D.AdjHom w u) : z ∈ p.vertices := by
  obtain ⟨x, y, e, he, hx, hy⟩ :=
    TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := Sᶜ) p hw (not_not.mpr hu)
  have hyz : y = z := bdy_adj_of_orientation hor hbdy (not_not.mp hy) hx (.inr e.down)
  refine hyz ▸ List.mem_of_mem_tail ?_
  rw [← TauCeti.ArrowWalk.map_target_arrows p, List.mem_map]
  exact ⟨⟨x, y, e⟩, he, rfl⟩

private lemma liftArrowWalkInduce {D : Digraph V} {S : Set V} {u v : V}
    (hu : u ∈ S) (p : TauCeti.ArrowWalk D.AdjHom u v) (hv : v ∈ S)
    (hp : ∀ x ∈ p.vertices, x ∈ S) :
    ∃ q : TauCeti.ArrowWalk (D.induce S).AdjHom ⟨u, hu⟩ ⟨v, hv⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨TauCeti.ArrowWalk.nil _, rfl⟩
  | @cons b c q e ih =>
    have hb : b ∈ S := hp b (by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
      exact .inl (@Quiver.Path.end_mem_vertices V ⟨D.AdjHom⟩ u b q))
    have hq : ∀ x ∈ TauCeti.ArrowWalk.vertices (Q := D.AdjHom) q, x ∈ S := fun x hx ↦ hp x (by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl hx)
    obtain ⟨q', hq'⟩ := ih hb hq
    exact ⟨q'.cons ⟨Digraph.induce_adj.mpr e.down⟩, by simp [hq']⟩

private lemma excursion_delete_walk_aux {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) :
    ∀ (n : ℕ) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : TauCeti.ArrowWalk D.AdjHom u v),
      p.length ≤ n →
      ∃ q : TauCeti.ArrowWalk (D.induce S).AdjHom ⟨u, hu⟩ ⟨v, hv⟩, q.length ≤ p.length := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v hu hv p hlen
    by_cases hp : ∀ x ∈ p.vertices, x ∈ S
    · obtain ⟨q, hq⟩ := liftArrowWalkInduce hu p hv hp; exact ⟨q, hq.le⟩
    · push Not at hp; obtain ⟨y, hy_vert, hy_not⟩ := hp
      obtain ⟨p₁, p₂, rfl⟩ := arrowWalk_exists_eq_comp_of_mem_vertices p hy_vert
      have hcomp_len : p₁.length + p₂.length = (p₁.comp p₂).length :=
        (arrowWalk_length_comp p₁ p₂).symm
      obtain ⟨x₁, y₁, e₁, he₁, hx₁, hy₁⟩ :=
        TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem p₁ hu hy_not
      have hx₁z : x₁ = z := bdy_adj_of_orientation hor hbdy hx₁ hy₁ (.inl e₁.down)
      subst x₁
      obtain ⟨r₁, r₁', hr₁⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he₁
      obtain ⟨x₂, y₂, e₂, he₂, hx₂, hy₂⟩ :=
        TauCeti.ArrowWalk.exists_mem_arrows_source_mem_target_notMem (C := Sᶜ) p₂ hy_not
          (not_not.mpr hv)
      have hy₂z : y₂ = z := bdy_adj_of_orientation hor hbdy (not_not.mp hy₂) hx₂ (.inr e₂.down)
      subst y₂
      obtain ⟨r₂', r₂, hr₂⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he₂
      have hr₁_len : r₁.length + (1 + r₁'.length) = p₁.length := by
        have h := congrArg (TauCeti.ArrowWalk.length (Q := D.AdjHom)) hr₁
        rw [arrowWalk_length_comp, arrowWalk_length_comp] at h
        simpa using h.symm
      have hr₂_len : r₂'.length + (1 + r₂.length) = p₂.length := by
        have h := congrArg (TauCeti.ArrowWalk.length (Q := D.AdjHom)) hr₂
        rw [arrowWalk_length_comp, arrowWalk_length_comp] at h
        simpa using h.symm
      obtain ⟨q₁, hq₁⟩ := ih r₁.length (by omega) hu hz r₁ le_rfl
      obtain ⟨q₂, hq₂⟩ := ih r₂.length (by omega) hz hv r₂ le_rfl
      exact ⟨q₁.comp q₂, by rw [arrowWalk_length_comp q₁ q₂]; omega⟩

/-- **Directed excursion deletion**: every directed walk in `D` between vertices of `S` yields a
directed walk in `D.induce S` of no greater length. -/
theorem excursion_delete_walk {G : SimpleGraph V} {D : Digraph V} (hor : D.IsOrientationOf G)
    {S : Set V} {z : V} (hz : z ∈ S) (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ q : TauCeti.ArrowWalk (D.induce S).AdjHom ⟨u, hu⟩ ⟨v, hv⟩, q.length ≤ p.length :=
  excursion_delete_walk_aux hor hz hbdy p.length hu hv p le_rfl

/-- Restricting a strong orientation to a single-boundary subset is strongly connected. -/
theorem isStronglyConnected_induce_of_single_boundary {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) : (D.induce S).IsStronglyConnected := by
  intro u v
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc u.1 v.1)
  obtain ⟨q, _⟩ := excursion_delete_walk hor hz hbdy u.2 v.2 p
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩

/-- Single-boundary subsets preserve extended directed distances. -/
theorem digraph_edist_induce_eq_of_single_boundary {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) (u v : S) :
    (D.induce S).edist u v = D.edist u.1 v.1 := by
  refine le_antisymm ?_ (Digraph.Hom.edist_le ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩ u v)
  rw [Digraph.edist_def]; refine le_iInf fun p ↦ ?_
  obtain ⟨q, hq⟩ := excursion_delete_walk hor hz hbdy u.2 v.2 p
  exact (Digraph.edist_le_length q).trans (Nat.cast_le.mpr hq)

/-- Single-boundary subsets preserve `ℕ`-valued directed distances. -/
theorem digraph_dist_induce_eq_of_single_boundary {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V} (hz : z ∈ S)
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) (u v : S) :
    (D.induce S).dist u v = D.dist u.1 v.1 := by
  rw [Digraph.dist_def, Digraph.dist_def,
    digraph_edist_induce_eq_of_single_boundary hor hz hbdy u v]

/-- Extended directed distance from `u ∈ S` to `w ∉ S` splits at the unique boundary `z`. -/
theorem digraph_edist_eq_add_of_mem_not_mem {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u w : V} (hu : u ∈ S) (hw : w ∉ S) :
    D.edist u w = D.edist u z + D.edist z w := by
  refine le_antisymm (D.edist_triangle u z w) ?_
  rw [Digraph.edist_def]; refine le_iInf fun p ↦ ?_
  have hz : z ∈ p.vertices := mem_vertices_of_mem_not_mem hor hbdy hu hw p
  obtain ⟨p₁, p₂, rfl⟩ := arrowWalk_exists_eq_comp_of_mem_vertices p hz
  have hlen : p₁.length + p₂.length = (p₁.comp p₂).length := (arrowWalk_length_comp p₁ p₂).symm
  exact (add_le_add (Digraph.edist_le_length p₁) (Digraph.edist_le_length p₂)).trans_eq
    (by rw [← Nat.cast_add, hlen])

/-- Extended directed distance from `w ∉ S` to `u ∈ S` splits at the unique boundary `z`. -/
theorem digraph_edist_eq_add_of_not_mem_mem {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {w u : V} (hw : w ∉ S) (hu : u ∈ S) :
    D.edist w u = D.edist w z + D.edist z u := by
  rw [← D.edist_reverse u w,
    digraph_edist_eq_add_of_mem_not_mem (Digraph.isOrientationOf_reverse_iff.mpr hor) hbdy hu hw,
    add_comm]
  congr 1 <;> exact D.edist_reverse _ _

/-- `ℕ`-valued directed distance from `u ∈ S` to `w ∉ S` splits at `z`. -/
theorem digraph_dist_eq_add_of_mem_not_mem {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {u w : V} (hu : u ∈ S) (hw : w ∉ S) :
    D.dist u w = D.dist u z + D.dist z w := by
  have heq := digraph_edist_eq_add_of_mem_not_mem hor hbdy hu hw
  rw [← hsc.natCast_dist_eq_edist, ← hsc.natCast_dist_eq_edist, ← hsc.natCast_dist_eq_edist,
    ← Nat.cast_add] at heq
  exact Nat.cast_injective heq

/-- `ℕ`-valued directed distance from `w ∉ S` to `u ∈ S` splits at `z`. -/
theorem digraph_dist_eq_add_of_not_mem_mem {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) {S : Set V} {z : V}
    (hbdy : ∀ u ∈ S, ∀ w ∉ S, G.Adj u w → u = z) {w u : V} (hw : w ∉ S) (hu : u ∈ S) :
    D.dist w u = D.dist w z + D.dist z u := by
  have hsc_rev : D.reverse.IsStronglyConnected := fun a b ↦
    Digraph.reflTransGen_reverse_iff.mpr (hsc b a)
  rw [← D.dist_reverse u w, digraph_dist_eq_add_of_mem_not_mem
    (Digraph.isOrientationOf_reverse_iff.mpr hor) hsc_rev hbdy hu hw, add_comm]
  congr 1 <;> exact D.dist_reverse _ _

private lemma mapArrowWalk_induce_inter {D : Digraph V} {S₁ S₂ : Set V} {T : Set S₁}
    (hT : T = {x : S₁ | x.1 ∈ S₂}) {u v : T}
    (q : TauCeti.ArrowWalk ((D.induce S₁).induce T).AdjHom u v) :
    ∃ q' : TauCeti.ArrowWalk (D.induce (S₁ ∩ S₂)).AdjHom
      ⟨u.1.1, u.1.2, hT ▸ u.2⟩ ⟨v.1.1, v.1.2, hT ▸ v.2⟩, q'.length = q.length := by
  induction q with
  | nil => exact ⟨TauCeti.ArrowWalk.nil _, rfl⟩
  | @cons b c q e ih =>
    obtain ⟨q', hq'⟩ := ih
    have he2 : D.Adj b.1.1 c.1.1 := Digraph.induce_adj.mp (Digraph.induce_adj.mp e.down)
    exact ⟨q'.cons ⟨Digraph.induce_adj.mpr he2⟩, by simp [hq']⟩

/-- Two-boundary directed excursion deletion on `S₁ ∩ S₂`. -/
theorem excursion_delete_walk_inter {G : SimpleGraph V} {D : Digraph V} (hor : D.IsOrientationOf G)
    {S₁ S₂ : Set V} {z₁ z₂ : V} (hz₁ : z₁ ∈ S₁)
    (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁)
    (hz₂ : z₂ ∈ S₁ ∩ S₂) (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = z₂)
    {u v : V} (hu : u ∈ S₁ ∩ S₂) (hv : v ∈ S₁ ∩ S₂) (p : TauCeti.ArrowWalk D.AdjHom u v) :
    ∃ q : TauCeti.ArrowWalk (D.induce (S₁ ∩ S₂)).AdjHom ⟨u, hu⟩ ⟨v, hv⟩,
      q.length ≤ p.length := by
  obtain ⟨q₁, hq₁⟩ := excursion_delete_walk hor hz₁ hbdy₁ hu.1 hv.1 p
  let T : Set S₁ := {x : S₁ | x.1 ∈ S₂}
  have hbdyT : ∀ x ∈ T, ∀ y ∉ T, (G.induce S₁).Adj x y → x = ⟨z₂, hz₂.1⟩ := fun x hx y hy hxy ↦
    Subtype.ext (hbdy₂ x.1 hx y.1 hy hxy)
  obtain ⟨q₂, hq₂⟩ :=
    excursion_delete_walk (hor.induce S₁) (S := T) (z := ⟨z₂, hz₂.1⟩) hz₂.2 hbdyT hu.2 hv.2 q₁
  obtain ⟨q', hq'⟩ := mapArrowWalk_induce_inter (D := D) rfl q₂
  exact ⟨q', hq'.symm ▸ hq₂.trans hq₁⟩

/-- Restricting a strong orientation to a two-boundary intersection `S₁ ∩ S₂` is strongly
connected. -/
theorem isStronglyConnected_induce_inter_of_two_boundaries {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) (hsc : D.IsStronglyConnected) {S₁ S₂ : Set V} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ S₁) (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁)
    (hz₂ : z₂ ∈ S₁ ∩ S₂) (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = z₂) :
    (D.induce (S₁ ∩ S₂)).IsStronglyConnected := by
  intro u v
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (hsc u.1 v.1)
  obtain ⟨q, _⟩ := excursion_delete_walk_inter hor hz₁ hbdy₁ hz₂ hbdy₂ u.2 v.2 p
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩

/-- Two-boundary intersections preserve extended directed distances. -/
theorem digraph_edist_induce_inter_eq_of_two_boundaries {G : SimpleGraph V} {D : Digraph V}
    (hor : D.IsOrientationOf G) {S₁ S₂ : Set V} {z₁ z₂ : V}
    (hz₁ : z₁ ∈ S₁) (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁)
    (hz₂ : z₂ ∈ S₁ ∩ S₂) (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = z₂)
    (u v : ↥(S₁ ∩ S₂)) : (D.induce (S₁ ∩ S₂)).edist u v = D.edist u.1 v.1 := by
  refine le_antisymm ?_ (Digraph.Hom.edist_le ⟨Subtype.val, fun h ↦ Digraph.induce_adj.mp h⟩ u v)
  rw [Digraph.edist_def]; refine le_iInf fun p ↦ ?_
  obtain ⟨q, hq⟩ := excursion_delete_walk_inter hor hz₁ hbdy₁ hz₂ hbdy₂ u.2 v.2 p
  exact (Digraph.edist_le_length q).trans (Nat.cast_le.mpr hq)

/-! ### Graph Embedding Pullback Interface -/

/-- Pullback of a digraph `D` along a map `f : W → V`. -/
def comapDigraph (D : Digraph V) (f : W → V) : Digraph W where
  Adj x y := D.Adj (f x) (f y)

/-- Definitional unfolding of `comapDigraph`. -/
theorem comapDigraph_def (D : Digraph V) (f : W → V) :
    comapDigraph D f = ⟨fun x y ↦ D.Adj (f x) (f y)⟩ := by rw [comapDigraph]

/-- Adjacency characterization for `comapDigraph`. -/
@[simp, grind =]
theorem comapDigraph_adj (D : Digraph V) (f : W → V) (x y : W) :
    (comapDigraph D f).Adj x y ↔ D.Adj (f x) (f y) := by rw [comapDigraph_def]

/-- Pulling back an orientation of `G` along `f : G₀ ↪g G` yields an orientation of `G₀`. -/
theorem isOrientationOf_comapDigraph {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (f : G₀ ↪g G) {D : Digraph V} (hor : D.IsOrientationOf G) :
    (comapDigraph D f).IsOrientationOf G₀ := by
  rw [Digraph.isOrientationOf_iff]
  refine ⟨fun x y hxy hyx ↦ hor.isOriented.not_adj_symm hxy hyx, ?_⟩
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, comapDigraph_adj]
  refine ⟨fun ⟨_, h⟩ ↦ h.elim (fun h ↦ f.map_rel_iff.mp (hor.adj_of_adj h))
      (fun h ↦ f.map_rel_iff.mp (hor.adj_of_adj h).symm),
    fun hxy ↦ ⟨fun h ↦ (f.map_rel_iff.mpr hxy).ne (congrArg f h),
      hor.adj_or_adj_of_adj (f.map_rel_iff.mpr hxy)⟩⟩

private noncomputable def rangeEquiv {f : W → V} (hf : Function.Injective f)
    {S : Set V} (hS : Set.range f = S) : W ≃ ↥S where
  toFun a := ⟨f a, hS ▸ ⟨a, rfl⟩⟩
  invFun b := Classical.choose ((Set.ext_iff.mp hS b.1).mpr b.2)
  left_inv a := hf (Classical.choose_spec ((Set.ext_iff.mp hS (f a)).mpr (hS ▸ ⟨a, rfl⟩)))
  right_inv b := Subtype.ext (Classical.choose_spec ((Set.ext_iff.mp hS b.1).mpr b.2))

private lemma rangeEquiv_coe {f : W → V} (hf : Function.Injective f) {S : Set V}
    (hS : Set.range f = S) (a : W) : (rangeEquiv hf hS a).1 = f a := rfl

private noncomputable def rangeIso {G₀ : SimpleGraph W} {G : SimpleGraph V} (f : G₀ ↪g G)
    {S : Set V} (hS : Set.range f = S) : G₀ ≃g G.induce S where
  toEquiv := rangeEquiv f.injective hS
  map_rel_iff' {a b} := by simp [rangeEquiv_coe, f.map_rel_iff]

private noncomputable def comapRangeIso (D : Digraph V) {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (f : G₀ ↪g G) {S : Set V} (hS : Set.range f = S) : (comapDigraph D f).Iso (D.induce S) where
  toEquiv := rangeEquiv f.injective hS
  map_rel_iff' {a b} := by simp [rangeEquiv_coe, comapDigraph_adj]

private lemma isStronglyConnected_of_iso {D₁ : Digraph W} {D₂ : Digraph V}
    (φ : D₁.Iso D₂) (h : D₂.IsStronglyConnected) : D₁.IsStronglyConnected := by
  intro x y; have hxy := h (φ x) (φ y)
  generalize ha : φ x = a at hxy; generalize hb : φ y = b at hxy
  induction hxy generalizing y with
  | refl => exact (φ.injective (ha.trans hb.symm)) ▸ .refl
  | @tail b c _ hbc ih =>
    subst hb
    exact (ih (φ.symm b) (φ.apply_symm_apply b)).tail
      (φ.map_rel_iff.mp (by simpa [φ.apply_symm_apply] using hbc))

/-- Undirected extended distance preservation for single-boundary embeddings. -/
theorem edist_emb_eq_of_single_boundary {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (f : G₀ ↪g G) (z₀ : W)
    (hbdy : ∀ u ∈ Set.range f, ∀ w ∉ Set.range f, G.Adj u w → u = f z₀) (x y : W) :
    G.edist (f x) (f y) = G₀.edist x y := by
  let φ := rangeIso f rfl
  have h1 := edist_induce_eq_of_single_boundary (⟨z₀, rfl⟩ : f z₀ ∈ Set.range f) hbdy (φ x) (φ y)
  exact h1.symm.trans (φ.edist_eq x y)

/-- Undirected `ℕ`-valued distance preservation for single-boundary embeddings. -/
theorem dist_emb_eq_of_single_boundary {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (f : G₀ ↪g G) (z₀ : W)
    (hbdy : ∀ u ∈ Set.range f, ∀ w ∉ Set.range f, G.Adj u w → u = f z₀) (x y : W) :
    G.dist (f x) (f y) = G₀.dist x y := by
  rw [SimpleGraph.dist, SimpleGraph.dist, edist_emb_eq_of_single_boundary f z₀ hbdy x y]

/-- Undirected extended distance preservation for two-boundary embeddings. -/
theorem edist_emb_eq_of_two_boundaries {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (f : G₀ ↪g G) {S₁ S₂ : Set V} (hS : Set.range f = S₁ ∩ S₂) {z₁ : V} (hz₁ : z₁ ∈ S₁)
    (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁) (z₂ : W)
    (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = f z₂) (x y : W) :
    G.edist (f x) (f y) = G₀.edist x y := by
  let φ := rangeIso f hS
  have h1 := edist_induce_inter_eq hz₁ hbdy₁ (hS ▸ ⟨z₂, rfl⟩) hbdy₂ (φ x) (φ y)
  exact h1.symm.trans (φ.edist_eq x y)

/-- Undirected `ℕ`-valued distance preservation for two-boundary embeddings. -/
theorem dist_emb_eq_of_two_boundaries {G₀ : SimpleGraph W} {G : SimpleGraph V}
    (f : G₀ ↪g G) {S₁ S₂ : Set V} (hS : Set.range f = S₁ ∩ S₂) {z₁ : V} (hz₁ : z₁ ∈ S₁)
    (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁) (z₂ : W)
    (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = f z₂) (x y : W) :
    G.dist (f x) (f y) = G₀.dist x y := by
  rw [SimpleGraph.dist, SimpleGraph.dist,
    edist_emb_eq_of_two_boundaries f hS hz₁ hbdy₁ z₂ hbdy₂ x y]

/-- Strong connectivity and distance preservation for single-boundary graph embeddings. -/
theorem isStronglyConnected_and_dist_comapDigraph_of_single_boundary {G₀ : SimpleGraph W}
    {G : SimpleGraph V} (f : G₀ ↪g G) {D : Digraph V} (hor : D.IsOrientationOf G)
    (hsc : D.IsStronglyConnected) (z₀ : W)
    (hbdy : ∀ u ∈ Set.range f, ∀ w ∉ Set.range f, G.Adj u w → u = f z₀) :
    (comapDigraph D f).IsStronglyConnected ∧
      ∀ x y : W, D.dist (f x) (f y) = (comapDigraph D f).dist x y := by
  let φ := comapRangeIso D f rfl
  refine ⟨isStronglyConnected_of_iso φ
    (isStronglyConnected_induce_of_single_boundary hor hsc (⟨z₀, rfl⟩ : f z₀ ∈ Set.range f) hbdy),
    fun x y ↦ ?_⟩
  have h1 := digraph_dist_induce_eq_of_single_boundary hor
    (⟨z₀, rfl⟩ : f z₀ ∈ Set.range f) hbdy (φ x) (φ y)
  exact h1.symm.trans (φ.dist_eq x y)

/-- Strong connectivity and distance preservation for two-boundary graph embeddings. -/
theorem isStronglyConnected_and_dist_comapDigraph_of_two_boundaries {G₀ : SimpleGraph W}
    {G : SimpleGraph V} (f : G₀ ↪g G) {D : Digraph V} (hor : D.IsOrientationOf G)
    (hsc : D.IsStronglyConnected) {S₁ S₂ : Set V} (hS : Set.range f = S₁ ∩ S₂) {z₁ : V}
    (hz₁ : z₁ ∈ S₁) (hbdy₁ : ∀ u ∈ S₁, ∀ w ∉ S₁, G.Adj u w → u = z₁) (z₂ : W)
    (hbdy₂ : ∀ u ∈ S₂, ∀ w ∉ S₂, G.Adj u w → u = f z₂) :
    (comapDigraph D f).IsStronglyConnected ∧
      ∀ x y : W, D.dist (f x) (f y) = (comapDigraph D f).dist x y := by
  let φ := comapRangeIso D f hS
  refine ⟨isStronglyConnected_of_iso φ
    (isStronglyConnected_induce_inter_of_two_boundaries hor hsc hz₁ hbdy₁ (hS ▸ ⟨z₂, rfl⟩) hbdy₂),
    fun x y ↦ ?_⟩
  have h1 := digraph_edist_induce_inter_eq_of_two_boundaries hor hz₁ hbdy₁
    (hS ▸ ⟨z₂, rfl⟩) hbdy₂ (φ x) (φ y)
  rw [← φ.dist_eq x y, Digraph.dist_def, Digraph.dist_def]
  exact (congrArg ENat.toNat h1).symm

end SingleBoundaryExcursion

end Papers.arxiv_2610_04660

end
