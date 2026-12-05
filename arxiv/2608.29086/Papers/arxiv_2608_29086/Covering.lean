module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29086.Flow
public import Mathlib.Basic.Denumerable

/-!
# Open Coverings and Collective Flows

Formalizes open coverings of submeshes (`def_covering`), the canonical hole-free vertex-star
covering `vertexStarCover` of any submesh `M ⊆ H₀`, consistency of local flow families
(`def_consistancy21`), gluing into collective flows (`lem_colletiveflows`), and equivalence of
global and local regularity (`cor_colletiveflows`).

## Main declarations

* `OpenCovering`, `OpenCovering.exists_mem`, `OpenCovering.exists_both_mem`,
  `OpenCovering.edgeSet_eq`: open coverings of submeshes by hole-free patches indexed by
  `I ⊆ ℤ`.
* `vertexStarCover`: every submesh `M ⊆ H₀` admits an open covering by its vertex stars
  `vertexStar M v`.
* `IsConsistentFlowFamily`, `collectiveFlow`, `collectiveFlow_restrict`,
  `collectiveFlow_unique`, `collectiveFlow_isRegular_iff`: gluing and uniqueness of consistent
  local flows and local-to-global regularity.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 3.2.2 (`def_covering`, `def_consistancy21`, `lem_colletiveflows`,
    `cor_colletiveflows`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Open Coverings -/

/-- An open covering $V = \{S_i \subset M \mid i \in I\}$ ($I \subset \mathbb{Z}$) of a submesh
$M \subset H_0$ (`def_covering`). -/
structure OpenCovering (M : Submesh) where
  /-- Index set $I \subset \mathbb{Z}$. -/
  I : Set ℤ
  /-- Family of submeshes $S_i \subset M$. -/
  S : I → Submesh
  /-- Every patch is a submesh of `M`. -/
  subset : ∀ i, S i ⊆ M
  /-- The interiors of the patches cover $\mathrm{Int}(M)$. -/
  cover_int : geomInt M = ⋃ i, geomInt (S i)
  /-- Each patch has no holes inside. -/
  holeFree : ∀ i, IsHoleFree (S i)

lemma OpenCovering.exists_mem {M : Submesh} (V : OpenCovering M) {t : FlatTriangle} (ht : t ∈ M) :
    ∃ i : V.I, t ∈ V.S i := by
  have hb : t.barycenter ∈ geomInt M := barycenter_mem_geomInt ht
  rw [V.cover_int] at hb
  rcases Set.mem_iUnion.mp hb with ⟨i, hi⟩
  exact ⟨i, mem_of_barycenter_mem_geomInt hi⟩

lemma OpenCovering.exists_both_mem {M : Submesh} (V : OpenCovering M)
    {t₁ t₂ : FlatTriangle} {e : FlatEdge}
    (hne : t₁ ≠ t₂) (h1 : t₁ ∈ M) (h2 : t₂ ∈ M) (he1 : e ∈ t₁.edges) (he2 : e ∈ t₂.edges) :
    ∃ i : V.I, t₁ ∈ V.S i ∧ t₂ ∈ V.S i := by
  have hm : e.midpoint ∈ geomInt M := midpoint_mem_geomInt hne h1 h2 he1 he2
  rw [V.cover_int] at hm
  rcases Set.mem_iUnion.mp hm with ⟨i, hi⟩
  exact ⟨i, both_mem_of_midpoint_mem_geomInt hne he1 he2 hi⟩

lemma OpenCovering.edgeSet_eq {M : Submesh} (V : OpenCovering M) :
    edgeSet M = ⋃ i : V.I, edgeSet (V.S i) := by
  ext e
  constructor
  · rintro ⟨t, ht, hte⟩
    rcases V.exists_mem ht with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, t, hi, hte⟩
  · intro he
    rcases Set.mem_iUnion.mp he with ⟨i, t, ht, hte⟩
    exact ⟨t, V.subset i ht, hte⟩

/-! ### Geometric Interior Helpers and Vertex-Star Open Covering -/

private lemma mem_hyperplaneH_of_mem_geom {t : FlatTriangle} {p : Space3} (hpt : p ∈ t.geom) :
    p ∈ HyperplaneH := by
  have hconv : Convex ℝ HyperplaneH := by
    intro x hx y hy c d _ _ _
    simp only [mem_hyperplaneH_iff, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    calc c * x 0 + d * y 0 + (c * x 1 + d * y 1) + (c * x 2 + d * y 2)
        = c * (x 0 + x 1 + x 2) + d * (y 0 + y 1 + y 2) := by ring
      _ = 0 := by rw [hx, hy]; ring
  have hsubH : FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex) ⊆ HyperplaneH := by
    rintro _ ⟨z, _, rfl⟩; exact z.toSpace3_mem_H
  exact convexHull_min hsubH hconv hpt

private lemma eq_toSpace3_of_toGrid2 {p : Space3} (hpH : p ∈ HyperplaneH) {w : FlatVertex}
    (h1 : (toGrid2 p).1 = w.x) (h2 : (toGrid2 p).2 = w.y) : p = w.toSpace3 := by
  have hwH := w.toSpace3_mem_H
  have hgw := toGrid2_toSpace3 w
  have hw0 := congrArg Prod.fst hgw
  have hw1 := congrArg Prod.snd hgw
  simp only [toGrid2_apply] at h1 h2 hw0 hw1
  simp only [mem_hyperplaneH_iff] at hpH hwH
  apply space3_ext <;> linarith

private lemma mem_edge_geom_grid2 {u v : FlatVertex} {huv : IsMeshEdge u v} {p : Space3}
    (hpe : p ∈ (mkFlatEdge huv).geom) :
    ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧
      (toGrid2 p).1 = (u.x : ℝ) + b * ((v.x : ℝ) - u.x) ∧
      (toGrid2 p).2 = (u.y : ℝ) + b * ((v.y : ℝ) - u.y) := by
  have himg : toGrid2 p ∈ convexHull ℝ (toGrid2 '' (FlatVertex.toSpace3 ''
      (mkFlatEdge huv).vertexSet)) := by
    rw [← LinearMap.image_convexHull]
    exact Set.mem_image_of_mem _ hpe
  have hsub : toGrid2 '' (FlatVertex.toSpace3 '' (mkFlatEdge huv).vertexSet) =
      {((u.x : ℝ), (u.y : ℝ)), ((v.x : ℝ), (v.y : ℝ))} := by
    ext q
    simp only [Set.mem_image, Finset.mem_coe, FlatEdge.mem_vertexSet_mk, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, ⟨z, rfl | rfl, rfl⟩, rfl⟩
      · exact Or.inl (toGrid2_toSpace3 z)
      · exact Or.inr (toGrid2_toSpace3 z)
    · rintro (hq | hq)
      · rw [hq]; exact ⟨u.toSpace3, ⟨u, Or.inl rfl, rfl⟩, toGrid2_toSpace3 u⟩
      · rw [hq]; exact ⟨v.toSpace3, ⟨v, Or.inr rfl, rfl⟩, toGrid2_toSpace3 v⟩
  rw [hsub, convexHull_pair] at himg
  rcases himg with ⟨a, b, ha, hb, hab, heq⟩
  have hx := congrArg Prod.fst heq
  have hy := congrArg Prod.snd heq
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy
  have ha1 : a = 1 - b := by linarith
  exact ⟨b, hb, by linarith, by rw [← hx, ha1]; ring, by rw [← hy, ha1]; ring⟩

private lemma exists_boundaryEdge_at_vertex {S : Submesh} {w : FlatVertex} {t s₀ : FlatTriangle}
    (hw_t : w ∈ t.vertexSet) (htS : t ∈ S) (hs₀hex : s₀ ∈ hexAround w) (hs₀notS : s₀ ∉ S) :
    ∃ e' ∈ boundaryEdges S, w ∈ e'.vertexSet := by
  let c : Fin 6 → FlatTriangle := ![⟨w.x, w.y, true⟩, ⟨w.x, w.y, false⟩,
    ⟨w.x - 1, w.y, true⟩, ⟨w.x - 1, w.y - 1, false⟩,
    ⟨w.x - 1, w.y - 1, true⟩, ⟨w.x, w.y - 1, false⟩]
  have hc_adj : ∀ k : Fin 6, ∃ e' : FlatEdge,
      e' ∈ (c k).edges ∧ e' ∈ (c ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩).edges ∧
      w ∈ e'.vertexSet := by
    intro k
    fin_cases k
    · exact ⟨mkFlatEdge (u := w) (v := ⟨w.x + 1, w.y + 1⟩) (by simp [isMeshEdge_iff]),
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        by simp [FlatEdge.mem_vertexSet_mk]⟩
    · exact ⟨mkFlatEdge (u := w) (v := ⟨w.x, w.y + 1⟩) (by simp [isMeshEdge_iff]),
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        by simp [FlatEdge.mem_vertexSet_mk]⟩
    · exact ⟨mkFlatEdge (u := w) (v := ⟨w.x - 1, w.y⟩) (by simp [isMeshEdge_iff]),
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        by simp [FlatEdge.mem_vertexSet_mk]⟩
    · exact ⟨mkFlatEdge (u := w) (v := ⟨w.x - 1, w.y - 1⟩) (by simp [isMeshEdge_iff]),
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        by simp [FlatEdge.mem_vertexSet_mk]⟩
    · exact ⟨mkFlatEdge (u := w) (v := ⟨w.x, w.y - 1⟩) (by simp [isMeshEdge_iff]),
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        by simp [FlatEdge.mem_vertexSet_mk]⟩
    · exact ⟨mkFlatEdge (u := w) (v := ⟨w.x + 1, w.y⟩) (by simp [isMeshEdge_iff]),
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        (FlatTriangle.mem_edges_mk_iff _).mpr ⟨by simp [c, FlatTriangle.mem_vertexSet_iff],
          by simp [c, FlatTriangle.mem_vertexSet_iff]⟩,
        by simp [FlatEdge.mem_vertexSet_mk]⟩
  have hex_k : ∃ k : Fin 6, c k ∈ S ∧ c ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ ∉ S := by
    by_contra hall
    push Not at hall
    have find_k : ∀ s ∈ hexAround w, ∃ k : Fin 6, c k = s := by
      intro s hs
      simp only [hexAround_def, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
    rcases find_k t (mem_hexAround_iff.mpr hw_t) with ⟨k₁, hk₁⟩
    rcases find_k s₀ hs₀hex with ⟨k₂, hk₂⟩
    have hstep : ∀ n : ℕ, c ⟨(k₁.1 + n) % 6, Nat.mod_lt _ (by omega)⟩ ∈ S := by
      intro n
      induction n with
      | zero =>
        have : (⟨k₁.1 % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = k₁ :=
          Fin.ext (Nat.mod_eq_of_lt k₁.2)
        simpa [this, hk₁] using htS
      | succ m ih =>
        have := hall ⟨(k₁.1 + m) % 6, Nat.mod_lt _ (by omega)⟩ ih
        have heq : ((k₁.1 + m) % 6 + 1) % 6 = (k₁.1 + (m + 1)) % 6 := by omega
        simpa [heq] using this
    have hk2_in := hstep ((k₂.1 + 6 - k₁.1) % 6)
    have hmod : (k₁.1 + (k₂.1 + 6 - k₁.1) % 6) % 6 = k₂.1 := by omega
    have : (⟨(k₁.1 + (k₂.1 + 6 - k₁.1) % 6) % 6, Nat.mod_lt _ (by omega)⟩ : Fin 6) = k₂ :=
      Fin.ext hmod
    rw [this, hk₂] at hk2_in
    exact hs₀notS hk2_in
  rcases hex_k with ⟨k, hkin, hkout⟩
  rcases hc_adj k with ⟨e', he1, he2, hwe'⟩
  exact ⟨e', ⟨⟨c k, hkin, he1⟩, _, hkout, he2⟩, hwe'⟩

/-- Geometric interior is monotone with respect to submesh inclusion. -/
lemma geomInt_mono {S M : Submesh} (hSM : S ⊆ M) : geomInt S ⊆ geomInt M := by
  intro p hp
  refine ⟨geomRegion_mono hSM hp.1, fun hbd => hp.2 ?_⟩
  rcases Set.mem_iUnion₂.mp hbd with ⟨e, ⟨_, t', ht'notM, het'⟩, hpe⟩
  rcases Set.mem_iUnion₂.mp hp.1 with ⟨t, htS, hpt⟩
  by_cases heS : e ∈ edgeSet S
  · exact Set.mem_iUnion₂.mpr ⟨e, ⟨heS, t', fun h => ht'notM (hSM h), het'⟩, hpe⟩
  · rcases e with ⟨⟨u, v⟩, huv⟩
    rw [Sym2.fromRel_prop] at huv
    have hgrid := toGrid2_mem_geom_bounds hpt
    have hpH := mem_hyperplaneH_of_mem_geom hpt
    rcases mem_edge_geom_grid2 (huv := huv) hpe with ⟨b, hb0, hb1, hpx, hpy⟩
    have vertex_bd : ∀ w, w ∈ ({u, v} : Finset FlatVertex) →
        (toGrid2 p).1 = w.x → (toGrid2 p).2 = w.y → p ∈ geomBd S := by
      intro w hw hwx hwy
      have hpv : p = w.toSpace3 := eq_toSpace3_of_toGrid2 hpH hwx hwy
      have hw_t : w ∈ t.vertexSet := by
        rw [hpv, toGrid2_toSpace3] at hgrid
        rcases t with ⟨tx, ty, (_ | _)⟩
        · simp only [Bool.false_eq_true, ↓reduceIte] at hgrid
          rcases hgrid with ⟨h1, h2, h3, h4, h5⟩
          have : tx ≤ w.x := by exact_mod_cast h1
          have : w.x ≤ tx + 1 := by exact_mod_cast h2
          have : ty ≤ w.y := by exact_mod_cast h3
          have : w.y ≤ ty + 1 := by exact_mod_cast h4
          have : w.x - tx ≤ w.y - ty := by exact_mod_cast h5
          simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
            FlatVertex.ext_iff]
          omega
        · simp only [↓reduceIte] at hgrid
          rcases hgrid with ⟨h1, h2, h3, h4, h5⟩
          have : tx ≤ w.x := by exact_mod_cast h1
          have : w.x ≤ tx + 1 := by exact_mod_cast h2
          have : ty ≤ w.y := by exact_mod_cast h3
          have : w.y ≤ ty + 1 := by exact_mod_cast h4
          have : w.y - ty ≤ w.x - tx := by exact_mod_cast h5
          simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, FlatVertex.ext_iff]
          omega
      have hw_t' : w ∈ t'.vertexSet :=
        (FlatTriangle.mem_edges_iff.mp het') (by simpa [FlatEdge.vertexSet_def] using hw)
      have hs₀notS : t' ∉ S := fun h => ht'notM (hSM h)
      rcases exists_boundaryEdge_at_vertex hw_t htS (mem_hexAround_iff.mpr hw_t') hs₀notS with
        ⟨e', he'bd, hwe'⟩
      exact Set.mem_iUnion₂.mpr ⟨e', he'bd, hpv ▸ subset_convexHull ℝ _ ⟨w, hwe', rfl⟩⟩
    by_cases hbz : b = 0
    · exact vertex_bd u (by simp) (by simp [hpx, hbz]) (by simp [hpy, hbz])
    · by_cases hbo : b = 1
      · exact vertex_bd v (by simp) (by simp [hpx, hbo]) (by simp [hpy, hbo])
      · exfalso
        have hbpos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hbz)
        have hblt : b < 1 := lt_of_le_of_ne hb1 hbo
        have hboth : u ∈ t.vertexSet ∧ v ∈ t.vertexSet := by
          simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
          rcases t with ⟨tx, ty, (_ | _)⟩ <;>
          · simp only [Bool.false_eq_true, ↓reduceIte] at hgrid
            rcases hgrid with ⟨hx1, hx2, hy1, hy2, hdiag⟩
            rw [hpx] at hx1 hx2 hdiag
            rw [hpy] at hy1 hy2 hdiag
            rcases huv with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ |
                ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;>
            · have hdxr := congrArg (Int.cast (R := ℝ)) hdx
              have hdyr := congrArg (Int.cast (R := ℝ)) hdy
              push_cast at hdxr hdyr
              rw [hdxr] at hx1 hx2 hdiag
              rw [hdyr] at hy1 hy2 hdiag
              simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
                FlatVertex.ext_iff]
              have hux1 : tx ≤ u.x := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (tx : ℝ) < (u.x : ℝ) + 1))
              have hux2 : u.x ≤ tx + 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (u.x : ℝ) < (tx : ℝ) + 1 + 1))
              have huy1 : ty ≤ u.y := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (ty : ℝ) < (u.y : ℝ) + 1))
              have huy2 : u.y ≤ ty + 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (u.y : ℝ) < (ty : ℝ) + 1 + 1))
              have hvx1 : tx ≤ v.x := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (tx : ℝ) < (v.x : ℝ) + 1))
              have hvx2 : v.x ≤ tx + 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (v.x : ℝ) < (tx : ℝ) + 1 + 1))
              have hvy1 : ty ≤ v.y := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (ty : ℝ) < (v.y : ℝ) + 1))
              have hvy2 : v.y ≤ ty + 1 := Int.lt_add_one_iff.mp (by exact_mod_cast (by linarith :
                (v.y : ℝ) < (ty : ℝ) + 1 + 1))
              first
              | (have hdu : u.x - tx ≤ u.y - ty := Int.lt_add_one_iff.mp (by exact_mod_cast
                   (by linarith : ((u.x : ℝ) - tx) < ((u.y : ℝ) - ty) + 1))
                 have hdv : v.x - tx ≤ v.y - ty := Int.lt_add_one_iff.mp (by exact_mod_cast
                   (by linarith : ((v.x : ℝ) - tx) < ((v.y : ℝ) - ty) + 1))
                 omega)
              | (have hdu : u.y - ty ≤ u.x - tx := Int.lt_add_one_iff.mp (by exact_mod_cast
                   (by linarith : ((u.y : ℝ) - ty) < ((u.x : ℝ) - tx) + 1))
                 have hdv : v.y - ty ≤ v.x - tx := Int.lt_add_one_iff.mp (by exact_mod_cast
                   (by linarith : ((v.y : ℝ) - ty) < ((v.x : ℝ) - tx) + 1))
                 omega)
        exact heS ⟨t, htS, (FlatTriangle.mem_edges_mk_iff huv).mpr hboth⟩

private lemma vertex_mem_edge_of_toSpace3_mem_geom {v : FlatVertex} {e : FlatEdge}
    (hpe : v.toSpace3 ∈ e.geom) : v ∈ e.vertexSet := by
  by_contra hve
  rcases e with ⟨⟨u, w⟩, huw⟩
  rw [Sym2.fromRel_prop] at huw
  rcases mem_edge_geom_grid2 (huv := huw) hpe with ⟨b, hb0, hb1, hbx, hby⟩
  rw [toGrid2_toSpace3] at hbx hby
  dsimp only at hbx hby
  have hne_u : v ≠ u := fun h => hve (by simp [FlatEdge.vertexSet_def, h])
  have hne_w : v ≠ w := fun h => hve (by simp [FlatEdge.vertexSet_def, h])
  have hbpos : 0 < b := by
    by_contra h0
    have hbz : b = 0 := by linarith
    rw [hbz] at hbx hby
    have : v.x = u.x := by exact_mod_cast (by linarith : (v.x : ℝ) = u.x)
    have : v.y = u.y := by exact_mod_cast (by linarith : (v.y : ℝ) = u.y)
    exact hne_u (FlatVertex.ext ‹_› ‹_›)
  have hblt : b < 1 := by
    by_contra h1
    have hbo : b = 1 := by linarith
    rw [hbo] at hbx hby
    have : v.x = w.x := by exact_mod_cast (by linarith : (v.x : ℝ) = w.x)
    have : v.y = w.y := by exact_mod_cast (by linarith : (v.y : ℝ) = w.y)
    exact hne_w (FlatVertex.ext ‹_› ‹_›)
  simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huw
  rcases huw with ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ | ⟨hdx, hdy⟩ <;>
  · have hdxr := congrArg (Int.cast (R := ℝ)) hdx
    have hdyr := congrArg (Int.cast (R := ℝ)) hdy
    push_cast at hdxr hdyr
    rw [hdxr] at hbx; rw [hdyr] at hby
    first
    | (have h1 : u.x < v.x := by exact_mod_cast (by linarith : (u.x : ℝ) < v.x)
       have h2 : v.x < u.x + 1 := by exact_mod_cast (by linarith : (v.x : ℝ) < u.x + 1)
       omega)
    | (have h1 : u.x - 1 < v.x := by exact_mod_cast (by linarith : (u.x : ℝ) - 1 < v.x)
       have h2 : v.x < u.x := by exact_mod_cast (by linarith : (v.x : ℝ) < u.x)
       omega)
    | (have h1 : u.y < v.y := by exact_mod_cast (by linarith : (u.y : ℝ) < v.y)
       have h2 : v.y < u.y + 1 := by exact_mod_cast (by linarith : (v.y : ℝ) < u.y + 1)
       omega)
    | (have h1 : u.y - 1 < v.y := by exact_mod_cast (by linarith : (u.y : ℝ) - 1 < v.y)
       have h2 : v.y < u.y := by exact_mod_cast (by linarith : (v.y : ℝ) < u.y)
       omega)

private lemma int_not_between {k m : ℤ} {r : ℝ} (h1 : (k : ℝ) < r) (h2 : r < (k : ℝ) + 1)
    (heq : r = m) : False := by
  have hk1 : k < m := by exact_mod_cast (heq ▸ h1)
  have hk2 : m < k + 1 := by exact_mod_cast (heq ▸ h2)
  omega

private lemma eq_of_open_interval_overlap {k₁ k₂ : ℤ} {r : ℝ}
    (h1 : (k₁ : ℝ) < r) (h2 : r < (k₁ : ℝ) + 1)
    (h3 : (k₂ : ℝ) ≤ r) (h4 : r ≤ (k₂ : ℝ) + 1) : k₁ = k₂ := by
  have a : k₁ < k₂ + 1 := by exact_mod_cast (lt_of_lt_of_le h1 h4)
  have b : k₂ < k₁ + 1 := by exact_mod_cast (lt_of_le_of_lt h3 h2)
  omega

private lemma edge_eq_of_open_interior_mem {e₀ e : FlatEdge} {p : Space3}
    (hpH : p ∈ HyperplaneH) (hpe₀ : p ∈ e₀.geom) (hpe : p ∈ e.geom)
    (hnotv : ∀ w ∈ e₀.vertexSet, p ≠ w.toSpace3) : e = e₀ := by
  rcases e₀ with ⟨⟨u₀, w₀⟩, huw₀⟩
  rcases e with ⟨⟨u, w⟩, huw⟩
  rw [Sym2.fromRel_prop] at huw₀ huw
  rcases mem_edge_geom_grid2 (huv := huw₀) hpe₀ with ⟨b₀, hb₀0, hb₀1, hx₀, hy₀⟩
  rcases mem_edge_geom_grid2 (huv := huw) hpe with ⟨b, hb0, hb1, hx, hy⟩
  have hb₀_pos : 0 < b₀ := by
    by_contra h0
    have hbz : b₀ = 0 := by linarith
    rw [hbz] at hx₀ hy₀
    exact hnotv u₀ (by simp [FlatEdge.vertexSet_def])
      (eq_toSpace3_of_toGrid2 hpH (by linarith) (by linarith))
  have hb₀_lt : b₀ < 1 := by
    by_contra h1
    have hbo : b₀ = 1 := by linarith
    rw [hbo] at hx₀ hy₀
    exact hnotv w₀ (by simp [FlatEdge.vertexSet_def])
      (eq_toSpace3_of_toGrid2 hpH (by linarith) (by linarith))
  have classify : ∀ {a c : FlatVertex} (hac : IsMeshEdge a c) {t : ℝ},
      0 ≤ t → t ≤ 1 →
      (toGrid2 p).1 = (a.x : ℝ) + t * ((c.x : ℝ) - a.x) →
      (toGrid2 p).2 = (a.y : ℝ) + t * ((c.y : ℝ) - a.y) →
      (∃ k y : ℤ, (toGrid2 p).2 = y ∧ (k : ℝ) ≤ (toGrid2 p).1 ∧ (toGrid2 p).1 ≤ (k : ℝ) + 1 ∧
        (0 < t → t < 1 → (k : ℝ) < (toGrid2 p).1 ∧ (toGrid2 p).1 < (k : ℝ) + 1) ∧
        s(a, c) = s(⟨k, y⟩, ⟨k + 1, y⟩)) ∨
      (∃ x k : ℤ, (toGrid2 p).1 = x ∧ (k : ℝ) ≤ (toGrid2 p).2 ∧ (toGrid2 p).2 ≤ (k : ℝ) + 1 ∧
        (0 < t → t < 1 → (k : ℝ) < (toGrid2 p).2 ∧ (toGrid2 p).2 < (k : ℝ) + 1) ∧
        s(a, c) = s(⟨x, k⟩, ⟨x, k + 1⟩)) ∨
      (∃ kx ky : ℤ, (toGrid2 p).1 - (toGrid2 p).2 = (kx - ky : ℤ) ∧
        (kx : ℝ) ≤ (toGrid2 p).1 ∧ (toGrid2 p).1 ≤ (kx : ℝ) + 1 ∧
        (ky : ℝ) ≤ (toGrid2 p).2 ∧ (toGrid2 p).2 ≤ (ky : ℝ) + 1 ∧
        (0 < t → t < 1 → (kx : ℝ) < (toGrid2 p).1 ∧ (toGrid2 p).1 < (kx : ℝ) + 1 ∧
          (ky : ℝ) < (toGrid2 p).2 ∧ (toGrid2 p).2 < (ky : ℝ) + 1) ∧
        s(a, c) = s(⟨kx, ky⟩, ⟨kx + 1, ky + 1⟩)) := by
    intro a c hac t ht0 ht1 htx hty
    simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hac
    rcases hac with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1r := congrArg (Int.cast (R := ℝ)) h1; have h2r := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h1r h2r; rw [h1r] at htx; rw [h2r] at hty
      left; refine ⟨a.x, a.y, by linarith, by linarith, by linarith,
        fun hp hl => ⟨by linarith, by linarith⟩, ?_⟩
      rw [Sym2.eq_iff]; left; constructor <;> (ext <;> dsimp <;> omega)
    · have h1r := congrArg (Int.cast (R := ℝ)) h1; have h2r := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h1r h2r; rw [h1r] at htx; rw [h2r] at hty
      left; refine ⟨c.x, c.y, by linarith, by linarith, by linarith,
        fun hp hl => ⟨by linarith, by linarith⟩, ?_⟩
      rw [Sym2.eq_iff]; right; constructor <;> (ext <;> dsimp <;> omega)
    · have h1r := congrArg (Int.cast (R := ℝ)) h1; have h2r := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h1r h2r; rw [h1r] at htx; rw [h2r] at hty
      right; left; refine ⟨a.x, a.y, by linarith, by linarith, by linarith,
        fun hp hl => ⟨by linarith, by linarith⟩, ?_⟩
      rw [Sym2.eq_iff]; left; constructor <;> (ext <;> dsimp <;> omega)
    · have h1r := congrArg (Int.cast (R := ℝ)) h1; have h2r := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h1r h2r; rw [h1r] at htx; rw [h2r] at hty
      right; left; refine ⟨c.x, c.y, by linarith, by linarith, by linarith,
        fun hp hl => ⟨by linarith, by linarith⟩, ?_⟩
      rw [Sym2.eq_iff]; right; constructor <;> (ext <;> dsimp <;> omega)
    · have h1r := congrArg (Int.cast (R := ℝ)) h1; have h2r := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h1r h2r; rw [h1r] at htx; rw [h2r] at hty
      right; right; refine ⟨a.x, a.y, by push_cast; linarith, by linarith, by linarith,
        by linarith, by linarith, fun hp hl => ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ?_⟩
      rw [Sym2.eq_iff]; left; constructor <;> (ext <;> dsimp <;> omega)
    · have h1r := congrArg (Int.cast (R := ℝ)) h1; have h2r := congrArg (Int.cast (R := ℝ)) h2
      push_cast at h1r h2r; rw [h1r] at htx; rw [h2r] at hty
      right; right; refine ⟨c.x, c.y, by push_cast; linarith, by linarith, by linarith,
        by linarith, by linarith, fun hp hl => ⟨by linarith, by linarith, by linarith, by linarith⟩,
        ?_⟩
      rw [Sym2.eq_iff]; right; constructor <;> (ext <;> dsimp <;> omega)
  apply FlatEdge.ext
  change s(u, w) = s(u₀, w₀)
  rcases classify huw₀ hb₀0 hb₀1 hx₀ hy₀ with
    ⟨k₀, y₀, hy0, _, _, hstr0, hs0⟩ | ⟨x₀, k₀, hx0, _, _, hstr0, hs0⟩ |
    ⟨kx₀, ky₀, hd0, _, _, _, _, hstr0, hs0⟩ <;>
  rcases classify huw hb0 hb1 hx hy with
    ⟨k, y, hy1, hk1, hk2, _, hs1⟩ | ⟨x, k, hx1, hk1, hk2, _, hs1⟩ |
    ⟨kx, ky, hd1, hkx1, hkx2, hky1, hky2, _, hs1⟩
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨hl, hr⟩
    have hy_eq : y = y₀ := by exact_mod_cast hy1.symm.trans hy0
    have hk_eq : k₀ = k := eq_of_open_interval_overlap hl hr hk1 hk2
    rw [hs1, hs0, hy_eq, hk_eq]
  · exact absurd hx1 (fun h => int_not_between (hstr0 hb₀_pos hb₀_lt).1 (hstr0 hb₀_pos hb₀_lt).2 h)
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨hl, hr⟩
    exact absurd (by push_cast at hd1 ⊢; linarith : (toGrid2 p).1 = ((kx - ky + y₀ : ℤ) : ℝ))
      (fun h => int_not_between hl hr h)
  · exact absurd hy1 (fun h => int_not_between (hstr0 hb₀_pos hb₀_lt).1 (hstr0 hb₀_pos hb₀_lt).2 h)
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨hl, hr⟩
    have hx_eq : x = x₀ := by exact_mod_cast hx1.symm.trans hx0
    have hk_eq : k₀ = k := eq_of_open_interval_overlap hl hr hk1 hk2
    rw [hs1, hs0, hx_eq, hk_eq]
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨hl, hr⟩
    exact absurd (by push_cast at hd1 ⊢; linarith : (toGrid2 p).2 = ((x₀ - (kx - ky) : ℤ) : ℝ))
      (fun h => int_not_between hl hr h)
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨_, _, hl, hr⟩
    exact absurd hy1 (fun h => int_not_between hl hr h)
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨hl, hr, _, _⟩
    exact absurd hx1 (fun h => int_not_between hl hr h)
  · rcases hstr0 hb₀_pos hb₀_lt with ⟨hxl, hxr, hyl, hyr⟩
    have hkx : kx₀ = kx := eq_of_open_interval_overlap hxl hxr hkx1 hkx2
    have hky : ky₀ = ky := eq_of_open_interval_overlap hyl hyr hky1 hky2
    rw [hs1, hs0, hkx, hky]

private lemma not_mem_any_edge_of_open_tri_interior {t : FlatTriangle} {p : Space3}
    (hpt : p ∈ t.geom) (hnoedge : ∀ e ∈ t.edges, p ∉ e.geom) (e : FlatEdge) : p ∉ e.geom := by
  intro hpe
  have hgrid := toGrid2_mem_geom_bounds hpt
  have hpH := mem_hyperplaneH_of_mem_geom hpt
  have on_seg : ∀ (v₁ v₂ : FlatVertex) (h12 : IsMeshEdge v₁ v₂),
      mkFlatEdge h12 ∈ t.edges →
      (∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
        (toGrid2 p).1 = (1 - s) * v₁.x + s * v₂.x ∧
        (toGrid2 p).2 = (1 - s) * v₁.y + s * v₂.y) → False := by
    intro v₁ v₂ h12 he12 ⟨s, hs0, hs1, hsx, hsy⟩
    apply hnoedge (mkFlatEdge h12) he12
    have hp_eq : p = (1 - s) • v₁.toSpace3 + s • v₂.toSpace3 := by
      have hH1 := v₁.toSpace3_mem_H
      have hH2 := v₂.toSpace3_mem_H
      have hg1 := toGrid2_toSpace3 v₁
      have hg2 := toGrid2_toSpace3 v₂
      have hg10 := congrArg Prod.fst hg1
      have hg11 := congrArg Prod.snd hg1
      have hg20 := congrArg Prod.fst hg2
      have hg21 := congrArg Prod.snd hg2
      simp only [toGrid2_apply] at hsx hsy hg10 hg11 hg20 hg21
      simp only [mem_hyperplaneH_iff] at hpH hH1 hH2
      apply space3_ext <;>
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> nlinarith
    rw [hp_eq]
    have hv1 : v₁.toSpace3 ∈ FlatVertex.toSpace3 '' ((mkFlatEdge h12).vertexSet : Set FlatVertex) :=
      ⟨v₁, by simp [FlatEdge.mem_vertexSet_mk], rfl⟩
    have hv2 : v₂.toSpace3 ∈ FlatVertex.toSpace3 '' ((mkFlatEdge h12).vertexSet : Set FlatVertex) :=
      ⟨v₂, by simp [FlatEdge.mem_vertexSet_mk], rfl⟩
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ hv1) (subset_convexHull ℝ _ hv2)
      (by linarith) hs0 (by linarith)
  have hstrict : (t.x : ℝ) < (toGrid2 p).1 ∧ (toGrid2 p).1 < (t.x : ℝ) + 1 ∧
      (t.y : ℝ) < (toGrid2 p).2 ∧ (toGrid2 p).2 < (t.y : ℝ) + 1 ∧
      (toGrid2 p).1 - t.x ≠ (toGrid2 p).2 - t.y := by
    rcases t with ⟨tx, ty, (_ | _)⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at hgrid
      rcases hgrid with ⟨hx1, hx2, hy1, hy2, hdiag⟩
      refine ⟨lt_of_le_of_ne hx1 fun h => on_seg ⟨tx, ty + 1⟩ ⟨tx, ty⟩
          (by simp [isMeshEdge_iff]) (by simp [FlatTriangle.edges_down])
          ⟨ty + 1 - (toGrid2 p).2, by linarith, by linarith, by linarith, by push_cast; ring⟩,
        lt_of_le_of_ne hx2 fun h => by
          have : (toGrid2 p).2 = ty + 1 := by linarith
          exact on_seg ⟨tx + 1, ty + 1⟩ ⟨tx, ty + 1⟩ (by simp [isMeshEdge_iff])
            (by simp [FlatTriangle.edges_down])
            ⟨0, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith⟩,
        lt_of_le_of_ne hy1 fun h => by
          have : (toGrid2 p).1 = tx := by linarith
          exact on_seg ⟨tx, ty + 1⟩ ⟨tx, ty⟩ (by simp [isMeshEdge_iff])
            (by simp [FlatTriangle.edges_down])
            ⟨1, by norm_num, by norm_num, by linarith, by linarith⟩,
        lt_of_le_of_ne hy2 fun h => on_seg ⟨tx + 1, ty + 1⟩ ⟨tx, ty + 1⟩
          (by simp [isMeshEdge_iff]) (by simp [FlatTriangle.edges_down])
          ⟨tx + 1 - (toGrid2 p).1, by linarith, by linarith, by push_cast; ring,
            by push_cast; linarith⟩,
        fun h => on_seg ⟨tx, ty⟩ ⟨tx + 1, ty + 1⟩ (by simp [isMeshEdge_iff])
          (by simp [FlatTriangle.edges_down])
          ⟨(toGrid2 p).1 - tx, by linarith, by linarith, by push_cast; ring,
            by push_cast; linarith⟩⟩
    · simp only [↓reduceIte] at hgrid
      rcases hgrid with ⟨hx1, hx2, hy1, hy2, hdiag⟩
      refine ⟨lt_of_le_of_ne hx1 fun h => by
          have : (toGrid2 p).2 = ty := by linarith
          exact on_seg ⟨tx, ty⟩ ⟨tx + 1, ty⟩ (by simp [isMeshEdge_iff])
            (by simp [FlatTriangle.edges_up])
            ⟨0, by norm_num, by norm_num, by linarith, by linarith⟩,
        lt_of_le_of_ne hx2 fun h => on_seg ⟨tx + 1, ty⟩ ⟨tx + 1, ty + 1⟩
          (by simp [isMeshEdge_iff]) (by simp [FlatTriangle.edges_up])
          ⟨(toGrid2 p).2 - ty, by linarith, by linarith, by push_cast; linarith,
            by push_cast; ring⟩,
        lt_of_le_of_ne hy1 fun h => on_seg ⟨tx, ty⟩ ⟨tx + 1, ty⟩
          (by simp [isMeshEdge_iff]) (by simp [FlatTriangle.edges_up])
          ⟨(toGrid2 p).1 - tx, by linarith, by linarith, by push_cast; ring,
            by linarith⟩,
        lt_of_le_of_ne hy2 fun h => by
          have : (toGrid2 p).1 = tx + 1 := by linarith
          exact on_seg ⟨tx + 1, ty⟩ ⟨tx + 1, ty + 1⟩ (by simp [isMeshEdge_iff])
            (by simp [FlatTriangle.edges_up])
            ⟨1, by norm_num, by norm_num, by push_cast; linarith, by push_cast; linarith⟩,
        fun h => on_seg ⟨tx + 1, ty + 1⟩ ⟨tx, ty⟩ (by simp [isMeshEdge_iff])
          (by simp [FlatTriangle.edges_up])
          ⟨tx + 1 - (toGrid2 p).1, by linarith, by linarith, by push_cast; ring,
            by push_cast; linarith⟩⟩
  rcases e with ⟨⟨u, w⟩, huw⟩
  rw [Sym2.fromRel_prop] at huw
  rcases mem_edge_geom_grid2 (huv := huw) hpe with ⟨b, hb0, hb1, hx, hy⟩
  rcases hstrict with ⟨hx1, hx2, hy1, hy2, hdiag⟩
  simp only [isMeshEdge_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huw
  rcases huw with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · have h1r := congrArg (Int.cast (R := ℝ)) h1
    have h2r := congrArg (Int.cast (R := ℝ)) h2
    push_cast at h1r h2r
    rw [h1r] at hx; rw [h2r] at hy
    first
    | (have : t.y < u.y := by exact_mod_cast (by linarith : (t.y : ℝ) < u.y)
       have : u.y < t.y + 1 := by exact_mod_cast (by linarith : (u.y : ℝ) < t.y + 1)
       omega)
    | (have : t.x < u.x := by exact_mod_cast (by linarith : (t.x : ℝ) < u.x)
       have : u.x < t.x + 1 := by exact_mod_cast (by linarith : (u.x : ℝ) < t.x + 1)
       omega)
    | (have hi1 : t.x - t.y - 1 < u.x - u.y := by
         exact_mod_cast (by linarith : (t.x : ℝ) - t.y - 1 < (u.x : ℝ) - u.y)
       have hi2 : u.x - u.y < t.x - t.y + 1 := by
         exact_mod_cast (by linarith : (u.x : ℝ) - u.y < (t.x : ℝ) - t.y + 1)
       have heq_d : (u.x : ℝ) - u.y = (t.x : ℝ) - t.y := by
         exact_mod_cast (by omega : u.x - u.y = t.x - t.y)
       exact hdiag (by linarith))

/-- Equivalence between `FlatVertex` and `ℤ` for indexing open coverings by subsets of `ℤ`. -/
noncomputable def flatVertexEquivInt : FlatVertex ≃ ℤ :=
  let e1 : FlatVertex ≃ ℤ × ℤ :=
    { toFun := fun v => (v.x, v.y)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  (e1.trans (Denumerable.eqv (ℤ × ℤ))).trans (Denumerable.eqv ℤ).symm

/-- The canonical vertex-star open covering of any submesh `M ⊆ H₀`, indexed by `I ⊆ ℤ`. -/
noncomputable def vertexStarCover (M : Submesh) : OpenCovering M where
  I := flatVertexEquivInt '' vertexSet M
  S := fun i => vertexStar M (flatVertexEquivInt.symm i.1)
  subset := fun _ _ h => h.1
  holeFree := fun i => isHoleFree_vertexStar M (flatVertexEquivInt.symm i.1)
  cover_int := by
    apply Set.Subset.antisymm
    · intro p hp
      rcases Set.mem_iUnion₂.mp hp.1 with ⟨t, htM, hpt⟩
      have hpH := mem_hyperplaneH_of_mem_geom hpt
      have pick_v : ∃ v ∈ t.vertexSet, ∀ e : FlatEdge, p ∈ e.geom → v ∈ e.vertexSet := by
        by_cases hv : ∃ v ∈ t.vertexSet, p = v.toSpace3
        · rcases hv with ⟨v, hv, rfl⟩
          exact ⟨v, hv, fun _ hpe => vertex_mem_edge_of_toSpace3_mem_geom hpe⟩
        · by_cases hedge : ∃ e ∈ t.edges, p ∈ e.geom
          · rcases hedge with ⟨e₀, he₀t, hpe₀⟩
            rcases e₀ with ⟨⟨u₀, w₀⟩, huw₀⟩
            rw [Sym2.fromRel_prop] at huw₀
            have hu₀t : u₀ ∈ t.vertexSet :=
              (FlatTriangle.mem_edges_iff.mp he₀t) (by simp [FlatEdge.vertexSet_def])
            refine ⟨u₀, hu₀t, fun e hpe => ?_⟩
            have hnotv : ∀ w ∈ (mkFlatEdge huw₀).vertexSet, p ≠ w.toSpace3 := by
              intro w hw hp_eq
              exact hv ⟨w, (FlatTriangle.mem_edges_iff.mp he₀t) hw, hp_eq⟩
            rw [edge_eq_of_open_interior_mem hpH hpe₀ hpe hnotv]
            simp [FlatEdge.vertexSet_def]
          · push Not at hedge
            exact ⟨t.vertices 0, by simp [FlatTriangle.vertexSet_def],
              fun e hpe => absurd hpe (not_mem_any_edge_of_open_tri_interior hpt hedge e)⟩
      rcases pick_v with ⟨v, hv, hve_all⟩
      have hvM : v ∈ vertexSet M := ⟨t, htM, hv⟩
      refine Set.mem_iUnion.mpr ⟨⟨flatVertexEquivInt v, ⟨v, hvM, rfl⟩⟩, ?_⟩
      simp only [Equiv.symm_apply_apply]
      refine ⟨Set.mem_iUnion₂.mpr ⟨t, ⟨htM, hv⟩, hpt⟩, fun hbd => hp.2 ?_⟩
      rcases Set.mem_iUnion₂.mp hbd with ⟨e, ⟨⟨s, hsStar, hes⟩, s', hs'notStar, hes'⟩, hpe⟩
      have hvs' : v ∈ s'.vertexSet := (FlatTriangle.mem_edges_iff.mp hes') (hve_all e hpe)
      have hs'notM : s' ∉ M := fun h => hs'notStar ⟨h, hvs'⟩
      exact Set.mem_iUnion₂.mpr ⟨e, ⟨⟨s, hsStar.1, hes⟩, s', hs'notM, hes'⟩, hpe⟩
    · intro p hp
      rcases Set.mem_iUnion.mp hp with ⟨i, hi⟩
      exact geomInt_mono (S := vertexStar M (flatVertexEquivInt.symm i.1)) (fun _ h => h.1) hi

/-! ### Consistent Local Flow Families and Collective Flows -/

/-- A family of locally defined flows on an open covering $V = \{S_i\}$ is consistent if they
agree on every pairwise intersection $S_i \cap S_j$ (`def_consistancy21`). -/
def IsConsistentFlowFamily {M : Submesh} (V : OpenCovering M)
    (Ψ : ∀ i : V.I, Flow (V.S i)) : Prop :=
  ∀ i j : V.I, (Ψ i).restrict (V.S i ∩ V.S j) = (Ψ j).restrict (V.S i ∩ V.S j)

/-- **Lemma (`lem_colletiveflows`)**: Glues a family of local flows on an open covering into
a global collective flow on `M`. When the family is consistent, its restrictions recover the
local flows (`collectiveFlow_restrict`). -/
def collectiveFlow {M : Submesh} (V : OpenCovering M) (Ψ : ∀ i : V.I, Flow (V.S i)) :
    Flow M where
  normalEdges := ⋃ i : V.I, (Ψ i).normalEdges
  normalEdges_subset := by
    intro e he
    rcases Set.mem_iUnion.mp he with ⟨i, hei⟩
    rcases (Ψ i).normalEdges_subset hei with ⟨t, ht, hte⟩
    exact ⟨t, V.subset i ht, hte⟩

/-- Consistency guarantees that the collective flow restricts to `Ψ i` on each patch `S i`. -/
lemma collectiveFlow_restrict {M : Submesh} (V : OpenCovering M)
    (Ψ : ∀ i : V.I, Flow (V.S i)) (hcons : IsConsistentFlowFamily V Ψ) (i : V.I) :
    (collectiveFlow V Ψ).restrict (V.S i) = Ψ i := by
  ext e
  simp only [Flow.mem_restrict_normalEdges, collectiveFlow, Set.mem_iUnion]
  constructor
  · rintro ⟨⟨j, hej⟩, ⟨t₁, ht₁i, het₁⟩⟩
    rcases (Ψ j).normalEdges_subset hej with ⟨t₂, ht₂j, het₂⟩
    by_cases h12 : t₁ = t₂
    · subst h12
      have hagree := congrArg Flow.normalEdges (hcons i j)
      have he_inter : e ∈ edgeSet (V.S i ∩ V.S j) := ⟨t₁, ⟨ht₁i, ht₂j⟩, het₁⟩
      have he_rhs : e ∈ ((Ψ j).restrict (V.S i ∩ V.S j)).normalEdges := ⟨hej, he_inter⟩
      rw [← hagree] at he_rhs
      exact he_rhs.1
    · rcases V.exists_both_mem h12 (V.subset i ht₁i) (V.subset j ht₂j) het₁ het₂ with
        ⟨k, ht₁k, ht₂k⟩
      have hkj := congrArg Flow.normalEdges (hcons k j)
      have he_kj : e ∈ edgeSet (V.S k ∩ V.S j) := ⟨t₂, ⟨ht₂k, ht₂j⟩, het₂⟩
      have hek : e ∈ (Ψ k).normalEdges := by
        have h : e ∈ ((Ψ j).restrict (V.S k ∩ V.S j)).normalEdges := ⟨hej, he_kj⟩
        rw [← hkj] at h
        exact h.1
      have hik := congrArg Flow.normalEdges (hcons i k)
      have he_ik : e ∈ edgeSet (V.S i ∩ V.S k) := ⟨t₁, ⟨ht₁i, ht₁k⟩, het₁⟩
      have h : e ∈ ((Ψ k).restrict (V.S i ∩ V.S k)).normalEdges := ⟨hek, he_ik⟩
      rw [← hik] at h
      exact h.1
  · intro hei
    exact ⟨⟨i, hei⟩, (Ψ i).normalEdges_subset hei⟩

/-- Uniqueness of the collective flow glued from a consistent family on an open covering. -/
lemma collectiveFlow_unique {M : Submesh} (V : OpenCovering M)
    (Ψ : ∀ i : V.I, Flow (V.S i))
    {Φ : Flow M} (hΦ : ∀ i : V.I, Φ.restrict (V.S i) = Ψ i) :
    Φ = collectiveFlow V Ψ := by
  ext e
  simp only [collectiveFlow, Set.mem_iUnion]
  constructor
  · intro he
    rcases Φ.normalEdges_subset he with ⟨t, htM, het⟩
    rcases V.exists_mem htM with ⟨i, hti⟩
    refine ⟨i, ?_⟩
    rw [← hΦ i]
    exact ⟨he, ⟨t, hti, het⟩⟩
  · rintro ⟨i, hei⟩
    rw [← hΦ i] at hei
    exact hei.1

/-- **Corollary (`cor_colletiveflows`)**: The collective flow is regular on `M` if and only if
every local flow `Ψ i` is regular on `S i`. -/
lemma collectiveFlow_isRegular_iff {M : Submesh} (V : OpenCovering M)
    (Ψ : ∀ i : V.I, Flow (V.S i)) (hcons : IsConsistentFlowFamily V Ψ) :
    (collectiveFlow V Ψ).IsRegular ↔ ∀ i : V.I, (Ψ i).IsRegular := by
  constructor
  · intro hreg i
    rw [← collectiveFlow_restrict V Ψ hcons i]
    exact Flow.restrict_isRegular (V.subset i) hreg
  · intro hreg t htM
    rcases V.exists_mem htM with ⟨i, hti⟩
    have hlocal : ((collectiveFlow V Ψ).restrict (V.S i)).IsRegularTri t := by
      rw [collectiveFlow_restrict V Ψ hcons]
      exact hreg i t hti
    exact (Flow.restrict_isRegularTri hti).mp hlocal

end Papers.arxiv_2608_29086
