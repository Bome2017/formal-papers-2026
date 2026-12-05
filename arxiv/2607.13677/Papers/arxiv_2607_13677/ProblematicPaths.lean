module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.RadialPlanar
import Mathlib.Tactic.IntervalCases

/-!
# Bounding Problematic Faces and Subpaths (Section 4.3)

Formalizes Section 4.3 of Chang–Lee–Tsai (`arXiv:2607.13677`):

* `lem_two_vertices_two_faces` (`clm:two-vertices-two-faces_v2`): in a `3`-vertex-connected planar
  map `M`, any two distinct vertices lie on the boundaries of at most `2` faces.
* `unique_shared_edge_of_faces`: any two distinct faces of a `3`-vertex-connected planar map share
  at most one edge.
* `lem_badfaces` (`lem:badfaces`): at most `3` faces `g` witness a `G`-facial cycle containing a
  fixed path `P` of length `≥ 1`.
* `lem_badpaths` (`lem:badpaths`): at most `36` paths `P'` of fixed length `ℓ ≥ 1` between fixed
  distinct endpoints `u ≠ v` share a `G`-facial cycle of length `≤ 10` with a fixed path `P`.
* `StepCand`: locally computable `≤ 2`-element candidate face set characterizing `G`-faciality of
  radial cycles in `3`-connected planar maps.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section ProblematicPaths

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- **Claim 9 (`clm:two-vertices-two-faces_v2`, `main.tex:547-568`)**: in a `3`-vertex-connected
planar map `M`, any two distinct vertices `a ≠ b` lie simultaneously on the boundaries of at most
`2` faces. -/
theorem lem_two_vertices_two_faces (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {a b : V} (hab : a ≠ b) :
    ({f : Face M | VertexIncidentFace M a f ∧ VertexIncidentFace M b f}).ncard ≤ 2 := by
  have _ : Finite (Face M) := finite_face M
  let S : Set (Face M) := {f : Face M | VertexIncidentFace M a f ∧ VertexIncidentFace M b f}
  by_cases htwo : ∃ f₁ ∈ S, ∃ f₂ ∈ S, f₁ ≠ f₂
  · obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := htwo
    have hsh := shared_edge_of_two_vertices_two_faces h3 M hab hne hf₁.1 hf₁.2 hf₂.1 hf₂.2
    obtain ⟨d, _, hd_edge⟩ := (edgeIncidentFace_iff M).mp hsh.2.1
    have hS_sub : S ⊆ {faceOf M d, faceOf M d.symm} := by
      intro f hf
      have hed : EdgeIncidentFace M s(a, b) f := by
        by_cases hff₁ : f = f₁
        · subst hff₁; exact hsh.2.1
        · exact (shared_edge_of_two_vertices_two_faces h3 M hab hff₁ hf.1 hf.2 hf₁.1 hf₁.2).2.1
      rcases (edgeIncidentFace_iff_eq_faceOf_or_symm M d f).mp (hd_edge ▸ hed) with h1 | h2
      · exact Set.mem_insert_iff.mpr (Or.inl h1)
      · exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h2)
    have hpair : ({faceOf M d, faceOf M d.symm} : Set (Face M)).ncard ≤ 2 := by
      calc ({faceOf M d, faceOf M d.symm} : Set (Face M)).ncard
          ≤ ({faceOf M d.symm} : Set (Face M)).ncard + 1 := Set.ncard_insert_le _ _
        _ = 2 := by simp
    exact le_trans (Set.ncard_le_ncard hS_sub (Set.toFinite _)) hpair
  · push Not at htwo
    by_cases hemp : S = ∅
    · change S.ncard ≤ 2; simp [hemp]
    · obtain ⟨f₀, hf₀⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hsub : S ⊆ {f₀} := fun f hf ↦ Set.mem_singleton_iff.mpr (htwo f hf f₀ hf₀)
      exact le_trans (Set.ncard_le_ncard hsub (Set.toFinite _)) (by simp)

omit [Finite V] in
/-- Helper: every vertex incident to an edge on `∂f` is incident to `f`. -/
private lemma vertexIncidentFace_of_edgeIncidentFace_left {M : PlanarMap G} {a b : V}
    {f : Face M} (h : EdgeIncidentFace M s(a, b) f) :
    VertexIncidentFace M a f ∧ VertexIncidentFace M b f := by
  obtain ⟨d, rfl, hedge⟩ := (edgeIncidentFace_iff M).mp h
  rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1 ▸ vertexIncidentFace_fst M d, h2 ▸ vertexIncidentFace_snd M d⟩
  · exact ⟨h2 ▸ vertexIncidentFace_snd M d, h1 ▸ vertexIncidentFace_fst M d⟩

/-- **Unique shared edge of two faces** (`main.tex:654-657`): in a `3`-vertex-connected planar
map `M`, any two distinct faces `f ≠ g` share at most one edge. -/
theorem unique_shared_edge_of_faces (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {f g : Face M} (hfg : f ≠ g) {e₁ e₂ : Sym2 V}
    (h₁f : EdgeIncidentFace M e₁ f) (h₁g : EdgeIncidentFace M e₁ g)
    (h₂f : EdgeIncidentFace M e₂ f) (h₂g : EdgeIncidentFace M e₂ g) :
    e₁ = e₂ := by
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  by_contra hne
  obtain ⟨d₁, _, hd₁⟩ := (edgeIncidentFace_iff M).mp h₁f
  obtain ⟨d₂, _, hd₂⟩ := (edgeIncidentFace_iff M).mp h₂f
  have hab₁ : d₁.fst ≠ d₁.snd := d₁.adj.ne
  have hab₂ : d₂.fst ≠ d₂.snd := d₂.adj.ne
  have h₁_inc_f := vertexIncidentFace_of_edgeIncidentFace_left (hd₁ ▸ h₁f)
  have h₁_inc_g := vertexIncidentFace_of_edgeIncidentFace_left (hd₁ ▸ h₁g)
  have h₂_inc_f := vertexIncidentFace_of_edgeIncidentFace_left (hd₂ ▸ h₂f)
  have h₂_inc_g := vertexIncidentFace_of_edgeIncidentFace_left (hd₂ ▸ h₂g)
  -- Since `e₁ ≠ e₂`, `{d₁.fst, d₁.snd, d₂.fst, d₂.snd}` contains 3 pairwise distinct vertices
  -- `x, y, z` all lying on both `∂f` and `∂g`.
  have htriple : ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      VertexIncidentFace M x f ∧ VertexIncidentFace M y f ∧ VertexIncidentFace M z f ∧
      VertexIncidentFace M x g ∧ VertexIncidentFace M y g ∧ VertexIncidentFace M z g := by
    by_cases hc1 : d₂.fst = d₁.fst ∨ d₂.fst = d₁.snd
    · have hc2 : d₂.snd ≠ d₁.fst ∧ d₂.snd ≠ d₁.snd := by
        rcases hc1 with h | h
        · refine ⟨fun h' ↦ hab₂ (h.trans h'.symm), fun h' ↦ hne ?_⟩
          rw [← hd₁, ← hd₂]; change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd); rw [h, h']
        · refine ⟨fun h' ↦ hne ?_, fun h' ↦ hab₂ (h.trans h'.symm)⟩
          rw [← hd₁, ← hd₂]; change s(d₁.fst, d₁.snd) = s(d₂.fst, d₂.snd)
          rw [h, h', Sym2.eq_swap]
      exact ⟨d₁.fst, d₁.snd, d₂.snd, hab₁, hc2.1.symm, hc2.2.symm,
        h₁_inc_f.1, h₁_inc_f.2, h₂_inc_f.2, h₁_inc_g.1, h₁_inc_g.2, h₂_inc_g.2⟩
    · push Not at hc1
      exact ⟨d₁.fst, d₁.snd, d₂.fst, hab₁, hc1.1.symm, hc1.2.symm,
        h₁_inc_f.1, h₁_inc_f.2, h₂_inc_f.1, h₁_inc_g.1, h₁_inc_g.2, h₂_inc_g.1⟩
  obtain ⟨x, y, z, hxy, hxz, hyz, hxf, hyf, hzf, hxg, hyg, hzg⟩ := htriple
  have h1 := shared_edge_of_two_vertices_two_faces h3 M hxy hfg hxf hyf hxg hyg
  have h2' := shared_edge_of_two_vertices_two_faces h3 M hxz hfg hxf hzf hxg hzg
  let dxy : G.Dart := ⟨(x, y), h1.1⟩
  let dxz : G.Dart := ⟨(x, z), h2'.1⟩
  have hdxy_ne : dxy ≠ dxz := fun h ↦ hyz (congrArg (fun q : G.Dart ↦ q.snd) h)
  -- Each of `dxy` and `dxz` has `{faceOf d, faceOf d.symm} = {f, g}`.
  have hfaces_xy : (faceOf M dxy = f ∧ faceOf M dxy.symm = g) ∨
      (faceOf M dxy = g ∧ faceOf M dxy.symm = f) := by
    have hf := (edgeIncidentFace_iff_eq_faceOf_or_symm M dxy f).mp h1.2.1
    have hg := (edgeIncidentFace_iff_eq_faceOf_or_symm M dxy g).mp h1.2.2
    have hns := not_sameFace_symm_of_twoConnected h2 M dxy
    have hneq_d : faceOf M dxy ≠ faceOf M dxy.symm := fun h ↦ hns ((faceOf_eq_iff M).mp h)
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact (hfg (hf.trans hg.symm)).elim
    · exact Or.inl ⟨hf.symm, hg.symm⟩
    · exact Or.inr ⟨hg.symm, hf.symm⟩
    · exact (hfg (hf.trans hg.symm)).elim
  have hfaces_xz : (faceOf M dxz = f ∧ faceOf M dxz.symm = g) ∨
      (faceOf M dxz = g ∧ faceOf M dxz.symm = f) := by
    have hf := (edgeIncidentFace_iff_eq_faceOf_or_symm M dxz f).mp h2'.2.1
    have hg := (edgeIncidentFace_iff_eq_faceOf_or_symm M dxz g).mp h2'.2.2
    have hns := not_sameFace_symm_of_twoConnected h2 M dxz
    have hneq_d : faceOf M dxz ≠ faceOf M dxz.symm := fun h ↦ hns ((faceOf_eq_iff M).mp h)
    rcases hf with hf | hf <;> rcases hg with hg | hg
    · exact (hfg (hf.trans hg.symm)).elim
    · exact Or.inl ⟨hf.symm, hg.symm⟩
    · exact Or.inr ⟨hg.symm, hf.symm⟩
    · exact (hfg (hf.trans hg.symm)).elim
  -- Since `dxy ≠ dxz` both leave `x`, `faceOf M dxy ≠ faceOf M dxz`.
  have hface_ne : faceOf M dxy ≠ faceOf M dxz := fun h ↦
    hdxy_ne (M.eq_of_sameFace_of_fst_eq h2 ((faceOf_eq_iff M).mp h) rfl)
  have hswap : faceOf M dxy.symm = faceOf M dxz ∧ faceOf M dxz.symm = faceOf M dxy := by
    rcases hfaces_xy with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
      rcases hfaces_xz with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
    · exact (hface_ne (h1a.trans h2a.symm)).elim
    · exact ⟨h1b.trans h2a.symm, h2b.trans h1a.symm⟩
    · exact ⟨h1b.trans h2a.symm, h2b.trans h1a.symm⟩
    · exact (hface_ne (h1a.trans h2a.symm)).elim
  -- Consequently `M.rot` swaps `dxy` and `dxz`, forcing `deg_G(x) = 2`!
  have hrot_xy : M.rot dxy = dxz := by
    apply M.eq_of_sameFace_of_fst_eq h2
    · rw [← faceOf_eq_iff]
      have hfp : M.facePerm dxy.symm = M.rot dxy := by
        simp [PlanarMap.facePerm_apply]
      rw [← hfp, faceOf_facePerm, hswap.1]
    · exact M.rot_fst dxy
  have hrot_xz : M.rot dxz = dxy := by
    apply M.eq_of_sameFace_of_fst_eq h2
    · rw [← faceOf_eq_iff]
      have hfp : M.facePerm dxz.symm = M.rot dxz := by
        simp [PlanarMap.facePerm_apply]
      rw [← hfp, faceOf_facePerm, hswap.2]
    · exact M.rot_fst dxz
  have hpow : ∀ n : ℕ, (M.rot ^ n) dxy = dxy ∨ (M.rot ^ n) dxy = dxz := by
    intro n; induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · rw [h, hrot_xy]; exact Or.inr rfl
      · rw [h, hrot_xz]; exact Or.inl rfl
  have hnbr_x : ∀ w : V, G.Adj x w → w = y ∨ w = z := by
    intro w hxw
    let dw : G.Dart := ⟨(x, w), hxw⟩
    have hsc := M.sameCycle_of_fst_eq dxy dw rfl
    have _ : Finite G.Dart :=
      Finite.of_injective (fun d : G.Dart ↦ d.toProd) (fun d₁ d₂ h ↦ SimpleGraph.Dart.ext d₁ d₂ h)
    obtain ⟨n, hn⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
    rcases hpow n with h | h
    · left; exact (congrArg (fun q : G.Dart ↦ q.snd) (hn.symm.trans h))
    · right; exact (congrArg (fun q : G.Dart ↦ q.snd) (hn.symm.trans h))
  -- Since `G` is `3`-vertex-connected, `|V| ≥ 4`, so there exists `w ∉ {x, y, z}`.
  -- Then `{y, z}` separates `x` from `w`, contradicting `h3`!
  have h4 : 4 ≤ Nat.card V := h3.add_one_le_natCard
  have hex_w : ∃ w : V, w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    by_contra hall; push Not at hall
    have hsub : (Set.univ : Set V) ⊆ {x, y, z} := by
      intro w _
      by_cases hwx : w = x
      · exact Set.mem_insert_iff.mpr (Or.inl hwx)
      · by_cases hwy : w = y
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl hwy))
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_singleton_iff.mpr (hall w hwx hwy)))
    have hle : (Set.univ : Set V).ncard ≤ ({x, y, z} : Set V).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    have h3le : ({x, y, z} : Set V).ncard ≤ 3 := by
      calc ({x, y, z} : Set V).ncard ≤ ({y, z} : Set V).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ ({z} : Set V).ncard + 1 + 1 := Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
        _ = 3 := by simp
    rw [Set.ncard_univ] at hle; omega
  obtain ⟨w, hwx, hwy, hwz⟩ := hex_w
  have hcard : ({y, z} : Set V).encard < 3 := by
    have : ({y, z} : Set V).encard ≤ 2 := by
      calc ({y, z} : Set V).encard ≤ ({z} : Set V).encard + 1 := Set.encard_insert_le {z} y
        _ = 2 := by simp [one_add_one_eq_two]
    exact lt_of_le_of_lt this (by decide)
  have hpre := (isVertexConnected_iff.mp h3).2 hcard
  have hx_mem : x ∈ ({y, z} : Set V)ᶜ := by simp [hxy, hxz]
  have hw_mem : w ∈ ({y, z} : Set V)ᶜ := by simp [hwy, hwz]
  obtain ⟨p⟩ := hpre ⟨x, hx_mem⟩ ⟨w, hw_mem⟩
  cases p with
  | nil => exact hwx rfl
  | @cons _ b _ hxb _ =>
    rcases hnbr_x b.1 hxb with hby | hbz
    · exact b.2 (Set.mem_insert_iff.mpr (Or.inl hby))
    · exact b.2 (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hbz))

/-- In a `3`-vertex-connected planar map `M`, for any two distinct faces `f ≠ g`, there is at most
one dart `d` with `faceOf M d = g` and `faceOf M d.symm = f`. -/
theorem unique_shared_dart_of_faces (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {f g : Face M} (hfg : f ≠ g) {d₁ d₂ : G.Dart}
    (h₁g : faceOf M d₁ = g) (h₁f : faceOf M d₁.symm = f)
    (h₂g : faceOf M d₂ = g) (h₂f : faceOf M d₂.symm = f) :
    d₁ = d₂ := by
  have heq_edge : d₁.edge = d₂.edge :=
    unique_shared_edge_of_faces h3 M hfg
      ((edgeIncidentFace_iff M).mpr ⟨d₁.symm, h₁f, Dart.edge_symm d₁⟩)
      ((edgeIncidentFace_iff M).mpr ⟨d₁, h₁g, rfl⟩)
      ((edgeIncidentFace_iff M).mpr ⟨d₂.symm, h₂f, Dart.edge_symm d₂⟩)
      ((edgeIncidentFace_iff M).mpr ⟨d₂, h₂g, rfl⟩)
  rcases Sym2.eq_iff.mp heq_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · apply Dart.ext; exact Prod.ext h1 h2
  · have hsym : d₁ = d₂.symm := by
      apply Dart.ext; exact Prod.ext h1 h2
    exact (hfg (h₂f.symm.trans (by rw [← hsym, h₁g]))).elim

/-- **Lemma 10 (`lem:badfaces`, `main.tex:571-624`)**: in a `3`-vertex-connected planar map `M`,
for any simple path `P` in `Λ(G)` of length at least `1` (`2 ≤ P.length`), there are at most `3`
faces `g : Face M` witnessing a `G`-facial cycle `C` containing `P` as a cyclic subpath with
`radialVerts C ⊆ ∂g`. -/
theorem lem_badfaces (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {P : List (V ⊕ Face M)} (hP : IsSimplePathList (radialGraph M) P) (hlen : 2 ≤ P.length) :
    ({g : Face M | ∃ C : List (V ⊕ Face M),
      IsSimpleCycleList (radialGraph M) C ∧ IsCyclicSubpath P C ∧
      ∀ v ∈ radialVerts C, VertexIncidentFace M v g}).ncard ≤ 3 := by
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have _ : Finite (Face M) := finite_face M
  let W : Set (Face M) := {g : Face M | ∃ C : List (V ⊕ Face M),
    IsSimpleCycleList (radialGraph M) C ∧ IsCyclicSubpath P C ∧
    ∀ v ∈ radialVerts C, VertexIncidentFace M v g}
  by_cases htwo : ∃ a b : V, a ≠ b ∧ a ∈ radialVerts P ∧ b ∈ radialVerts P
  · obtain ⟨a, b, hab, haP, hbP⟩ := htwo
    have hW_sub : W ⊆ {g : Face M | VertexIncidentFace M a g ∧ VertexIncidentFace M b g} := by
      rintro g ⟨C, _, hsub, hinc⟩
      exact ⟨hinc a (hsub.subset (.inl a) haP), hinc b (hsub.subset (.inl b) hbP)⟩
    exact le_trans (Set.ncard_le_ncard hW_sub (Set.toFinite _))
      (le_trans (lem_two_vertices_two_faces h3 M hab) (by decide))
  · -- At most one `G`-vertex on `P`; the first edge `(P[0], P[1])` yields a vertex `a` and face `f`
    -- both in `P` with `VertexIncidentFace M a f`.
    have h01 : (radialGraph M).Adj (P[0]'(by omega)) (P[1]'(by omega)) :=
      List.isChain_iff_getElem.mp (isSimplePathList_iff.mp hP).2.2 0 (by omega)
    have hpair : ∃ (a : V) (f : Face M),
        (.inl a : V ⊕ Face M) ∈ P ∧ (.inr f : V ⊕ Face M) ∈ P ∧ VertexIncidentFace M a f := by
      cases h0 : P[0]'(by omega) with
      | inl a =>
        cases h1 : P[1]'(by omega) with
        | inl b => exact (radialGraph_adj_inl_inl M a b (by rwa [h0, h1] at h01)).elim
        | inr f =>
          exact ⟨a, f, h0 ▸ List.getElem_mem _, h1 ▸ List.getElem_mem _, by rwa [h0, h1] at h01⟩
      | inr f =>
        cases h1 : P[1]'(by omega) with
        | inl a =>
          exact ⟨a, f, h1 ▸ List.getElem_mem _, h0 ▸ List.getElem_mem _, by rwa [h0, h1] at h01⟩
        | inr g => exact (radialGraph_adj_inr_inr M f g (by rwa [h0, h1] at h01)).elim
    obtain ⟨a, f, haP, hfP, haf⟩ := hpair
    obtain ⟨d, ⟨hd_fst, hd_f⟩, hd_uniq⟩ := existsUnique_dart_of_vertexIncidentFace h2 M haf
    have hW_sub : W ⊆ {f, faceOf M d.symm, faceOf M (M.facePerm⁻¹ d).symm} := by
      rintro g ⟨C, hC, hsub, hinc⟩
      by_cases hgf : g = f
      · exact Set.mem_insert_iff.mpr (Or.inl hgf)
      · have haC : (.inl a : V ⊕ Face M) ∈ C := hsub.subset _ haP
        have hfC : (.inr f : V ⊕ Face M) ∈ C := hsub.subset _ hfP
        have hC' := isSimpleCycleList_iff.mp hC
        obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hfC
        -- The two neighbors of `.inr f` along `C` are distinct `G`-vertices, so one is `b ≠ a`.
        have hlen4 : 4 ≤ C.length := hC.even_length_radial.2
        let k₁ : ℕ := (k + 1) % C.length
        let k₂ : ℕ := (k + C.length - 1) % C.length
        have hk₁ : k₁ < C.length := Nat.mod_lt _ (by omega)
        have hk₂ : k₂ < C.length := Nat.mod_lt _ (by omega)
        have hne_k : k₁ ≠ k₂ := by
          dsimp only [k₁, k₂]
          by_cases hk0 : k = 0
          · subst hk0
            rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < C.length),
              Nat.mod_eq_of_lt (by omega : 0 + C.length - 1 < C.length)]
            omega
          · by_cases hklast : k + 1 = C.length
            · rw [hklast, Nat.mod_self,
                show k + C.length - 1 = (k - 1) + C.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
              omega
            · rw [Nat.mod_eq_of_lt (by omega : k + 1 < C.length),
                show k + C.length - 1 = (k - 1) + C.length by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
              omega
        have hadj₁ : (radialGraph M).Adj (.inr f) (C[k₁]'hk₁) := by
          rw [← hCk]; exact hC'.2.2 k hk
        have hadj₂ : (radialGraph M).Adj (C[k₂]'hk₂) (.inr f) := by
          have hstep := hC'.2.2 k₂ hk₂
          have hmod : (k₂ + 1) % C.length = k := by
            dsimp only [k₂]
            rw [Nat.add_mod ((k + C.length - 1) % C.length) 1, Nat.mod_mod, ← Nat.add_mod,
              show k + C.length - 1 + 1 = k + C.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt hk]
          simp only [hmod, hCk] at hstep
          exact hstep
        have hne_el : C[k₁]'hk₁ ≠ C[k₂]'hk₂ := fun heq ↦
          hne_k ((List.Nodup.getElem_inj_iff hC'.2.1).mp heq)
        have hex_b : ∃ b : V, b ≠ a ∧ VertexIncidentFace M b f ∧ b ∈ radialVerts C := by
          cases h1 : C[k₁]'hk₁ with
          | inr f₁ => exact (radialGraph_adj_inr_inr M f f₁ (by rwa [h1] at hadj₁)).elim
          | inl b₁ =>
            by_cases hb1a : b₁ = a
            · cases h2' : C[k₂]'hk₂ with
              | inr f₂ => exact (radialGraph_adj_inr_inr M f₂ f (by rwa [h2'] at hadj₂)).elim
              | inl b₂ =>
                have hb2a : b₂ ≠ a := fun h ↦
                  hne_el (by rw [h1, h2', hb1a, h])
                exact ⟨b₂, hb2a, by rwa [h2'] at hadj₂,
                  by rw [mem_radialVerts, ← h2']; exact List.getElem_mem _⟩
            · exact ⟨b₁, hb1a, by rwa [h1] at hadj₁,
                by rw [mem_radialVerts, ← h1]; exact List.getElem_mem _⟩
        obtain ⟨b, hba, hbf, hbC⟩ := hex_b
        have hsh := shared_edge_of_two_vertices_two_faces h3 M hba.symm (Ne.symm hgf)
          haf hbf (hinc a haC) (hinc b hbC)
        obtain ⟨e, hef, hedge⟩ := (edgeIncidentFace_iff M).mp hsh.2.1
        rcases Sym2.eq_iff.mp hedge with ⟨he1, _⟩ | ⟨_, he2⟩
        · have hed_eq : e = d := hd_uniq e ⟨hef, he1⟩
          have hg_or := (edgeIncidentFace_iff_eq_faceOf_or_symm M d g).mp
            (by rw [← hed_eq, hedge]; exact hsh.2.2)
          rcases hg_or with h1 | h2'
          · exact (hgf (h1.trans hd_fst)).elim
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_iff.mpr (Or.inl h2'))
        · have hfp_eq : M.facePerm e = d :=
            hd_uniq (M.facePerm e) ⟨(faceOf_facePerm M e).trans hef, (M.facePerm_fst e).trans he2⟩
          have he_eq : e = M.facePerm⁻¹ d := by
            rw [← hfp_eq, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
          have hg_or := (edgeIncidentFace_iff_eq_faceOf_or_symm M (M.facePerm⁻¹ d) g).mp
            (by rw [← he_eq, hedge]; exact hsh.2.2)
          rcases hg_or with h1 | h2'
          · have hff : faceOf M (M.facePerm⁻¹ d) = f := by
              rw [← he_eq]; exact hef
            exact (hgf (h1.trans hff)).elim
          · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
              (Set.mem_singleton_iff.mpr h2'))
    have hcard3 : ({f, faceOf M d.symm, faceOf M (M.facePerm⁻¹ d).symm} : Set (Face M)).ncard ≤ 3 :=
      by
        calc ({f, faceOf M d.symm, faceOf M (M.facePerm⁻¹ d).symm} : Set (Face M)).ncard
            ≤ ({faceOf M d.symm, faceOf M (M.facePerm⁻¹ d).symm} : Set (Face M)).ncard + 1 :=
              Set.ncard_insert_le _ _
          _ ≤ ({faceOf M (M.facePerm⁻¹ d).symm} : Set (Face M)).ncard + 1 + 1 :=
              Nat.add_le_add_right (Set.ncard_insert_le _ _) 1
          _ = 3 := by simp
    exact le_trans (Set.ncard_le_ncard hW_sub (Set.toFinite _)) hcard3

section StandardMoves

/-- Deterministic standard step along `∂g` in orientation `dir : Bool` (`true` follows `M.facePerm`,
`false` follows `M.facePerm⁻¹`): moves between vertices on `∂g` and faces sharing an edge with `g`
across `∂g`. -/
noncomputable def stdStep (M : PlanarMap G) (g : Face M) (dir : Bool) :
    V ⊕ Face M → Option (V ⊕ Face M)
  | .inl a =>
    @dite _ (∃ d : G.Dart, d.fst = a ∧ faceOf M d = g) (Classical.propDecidable _)
      (fun h ↦
        let d := h.choose
        if dir then some (.inr (faceOf M d.symm))
        else some (.inr (faceOf M (M.facePerm⁻¹ d).symm)))
      (fun _ ↦ none)
  | .inr f =>
    @dite _ (f ≠ g ∧ ∃ d : G.Dart, faceOf M d = g ∧ faceOf M d.symm = f)
      (Classical.propDecidable _)
      (fun h ↦
        let d := h.2.choose
        if dir then some (.inl d.snd) else some (.inl d.fst))
      (fun _ ↦ none)

/-- Every forward standard move `(d.fst, faceOf M d.symm, d.snd)` along a dart `d` of `∂g` matches
`stdStep M g true` and its reverse matches `stdStep M g false`. -/
private lemma stdStep_of_dart (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {g : Face M} (d : G.Dart) (hdg : faceOf M d = g) :
    stdStep M g true (.inl d.fst) = some (.inr (faceOf M d.symm)) ∧
    stdStep M g true (.inr (faceOf M d.symm)) = some (.inl d.snd) ∧
    stdStep M g false (.inl d.snd) = some (.inr (faceOf M d.symm)) ∧
    stdStep M g false (.inr (faceOf M d.symm)) = some (.inl d.fst) := by
  classical
  have h2 : G.IsVertexConnected 2 := h3.anti (by decide)
  have hne : faceOf M d.symm ≠ g := fun h ↦
    not_sameFace_symm_of_twoConnected h2 M d ((faceOf_eq_iff M).mp (hdg.trans h.symm))
  have huniq_fst : ∀ d' : G.Dart, d'.fst = d.fst → faceOf M d' = g → d' = d := fun d' h1 h2' ↦
    M.eq_of_sameFace_of_fst_eq h2 ((faceOf_eq_iff M).mp (h2'.trans hdg.symm)) h1
  have huniq_snd : ∀ d' : G.Dart, d'.fst = d.snd → faceOf M d' = g → d' = M.facePerm d := by
    intro d' h1 h2'
    exact M.eq_of_sameFace_of_fst_eq h2
      ((faceOf_eq_iff M).mp (h2'.trans (hdg.symm.trans (faceOf_facePerm M d).symm)))
      (h1.trans (M.facePerm_fst d).symm)
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [stdStep]
    have hex : ∃ d' : G.Dart, d'.fst = d.fst ∧ faceOf M d' = g := ⟨d, rfl, hdg⟩
    simp only [hex, ↓reduceDIte, ↓reduceIte]
    congr 2
    rw [huniq_fst hex.choose hex.choose_spec.1 hex.choose_spec.2]
  · dsimp only [stdStep]
    have hex : faceOf M d.symm ≠ g ∧ ∃ d' : G.Dart, faceOf M d' = g ∧
        faceOf M d'.symm = faceOf M d.symm := ⟨hne, d, hdg, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ite_eq_left rfl]
    have heq := unique_shared_dart_of_faces h3 M hne hex.2.choose_spec.1 hex.2.choose_spec.2
      hdg rfl
    rw [heq]
  · dsimp only [stdStep]
    have hex : ∃ d' : G.Dart, d'.fst = d.snd ∧ faceOf M d' = g :=
      ⟨M.facePerm d, M.facePerm_fst d, (faceOf_facePerm M d).trans hdg⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ite_eq_right Bool.false_ne_true]
    have hch : hex.choose = M.facePerm d :=
      huniq_snd hex.choose hex.choose_spec.1 hex.choose_spec.2
    rw [hch, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  · dsimp only [stdStep]
    have hex : faceOf M d.symm ≠ g ∧ ∃ d' : G.Dart, faceOf M d' = g ∧
        faceOf M d'.symm = faceOf M d.symm := ⟨hne, d, hdg, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hex), ite_eq_right Bool.false_ne_true]
    have heq := unique_shared_dart_of_faces h3 M hne hex.2.choose_spec.1 hex.2.choose_spec.2
      hdg rfl
    rw [heq]

/-- Reversing `stdStep` flips the orientation `dir`: if `stdStep M g dir x = some y`, then
`stdStep M g (!dir) y = some x`. -/
private lemma stdStep_rev (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {g : Face M} {dir : Bool} {x y : V ⊕ Face M}
    (h : stdStep M g dir x = some y) :
    stdStep M g (!dir) y = some x := by
  cases x with
  | inl a =>
    dsimp only [stdStep] at h
    split_ifs at h with hex hdir
    · subst hdir
      have hy := Option.some.inj h
      subst hy
      have hst := stdStep_of_dart h3 M hex.choose hex.choose_spec.2
      rw [hex.choose_spec.1] at hst
      exact hst.2.2.2
    · have hd1 : dir = false := Bool.eq_false_iff.mpr hdir
      subst hd1
      have hy := Option.some.inj h
      subst hy
      let d' := M.facePerm⁻¹ hex.choose
      have hd'_g : faceOf M d' = g := by
        have hfp := faceOf_facePerm M d'
        rw [show M.facePerm d' = hex.choose from Equiv.apply_symm_apply _ _] at hfp
        exact hfp.symm.trans hex.choose_spec.2
      have hd'_snd : d'.snd = a := by
        have hfp := M.facePerm_fst d'
        rw [show M.facePerm d' = hex.choose from Equiv.apply_symm_apply _ _] at hfp
        exact hfp.symm.trans hex.choose_spec.1
      have hst := stdStep_of_dart h3 M d' hd'_g
      rw [hd'_snd] at hst
      exact hst.2.1
  | inr f =>
    dsimp only [stdStep] at h
    split_ifs at h with hex hdir
    · subst hdir
      have hy := Option.some.inj h
      subst hy
      have hst := stdStep_of_dart h3 M hex.2.choose hex.2.choose_spec.1
      rw [hex.2.choose_spec.2] at hst
      exact hst.2.2.1
    · have hd1 : dir = false := Bool.eq_false_iff.mpr hdir
      subst hd1
      have hy := Option.some.inj h
      subst hy
      have hst := stdStep_of_dart h3 M hex.2.choose hex.2.choose_spec.1
      rw [hex.2.choose_spec.2] at hst
      exact hst.1

/-- Any length-2 standard move `(.inl a, .inr f, .inl b)` with `a ≠ b`, `f ≠ g`, `a, b ∈ ∂f ∩ ∂g`
is traversed by `stdStep M g dir` for a unique orientation `dir : Bool`. -/
private lemma stdStep_triple_of_ne_face (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {g f : Face M} {a b : V} (hab : a ≠ b) (hfg : f ≠ g)
    (haf : VertexIncidentFace M a f) (hbf : VertexIncidentFace M b f)
    (hag : VertexIncidentFace M a g) (hbg : VertexIncidentFace M b g) :
    ∃ dir : Bool,
      stdStep M g dir (.inl a) = some (.inr f) ∧
      stdStep M g dir (.inr f) = some (.inl b) := by
  have hsh := shared_edge_of_two_vertices_two_faces h3 M hab hfg haf hbf hag hbg
  obtain ⟨d, hdg, hd_edge⟩ := (edgeIncidentFace_iff M).mp hsh.2.2
  have hdf : faceOf M d.symm = f := by
    rcases (edgeIncidentFace_iff_eq_faceOf_or_symm M d f).mp (hd_edge ▸ hsh.2.1) with h1 | h2'
    · exact (hfg (h1.trans hdg)).elim
    · exact h2'.symm
  have hst := stdStep_of_dart h3 M d hdg
  rw [hdf] at hst
  rcases Sym2.eq_iff.mp hd_edge with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
  · exact ⟨true, h1 ▸ hst.1, h2' ▸ hst.2.1⟩
  · exact ⟨false, h2' ▸ hst.2.2.1, h1 ▸ hst.2.2.2⟩

/-- **Consistency of orientation along a standard chain**: if a nodup list `Q` in `radialGraph M`
contains NO `.inr g`, has all its `G`-vertices on `∂g`, and has length `≥ 2`, then there exists a
single orientation `dir : Bool` such that every step `Q[k] → Q[k + 1]` is `stdStep M g dir`!
Moreover, if `Q` is a cyclic subpath of a simple cycle `C` with `radialVerts C ⊆ ∂g` and
`Q` avoids `.inr g`, then EVERY step of `Q` follows the SAME orientation `dir`! -/
private lemma stdStep_chain_same_dir (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {g : Face M} {C : List (V ⊕ Face M)}
    (hC : IsSimpleCycleList (radialGraph M) C)
    (hinc : ∀ v ∈ radialVerts C, VertexIncidentFace M v g) :
    ∃ dir : Bool, ∀ (i : ℕ) (hi : i < C.length),
      C[i]'hi ≠ .inr g →
      C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) ≠ .inr g →
      stdStep M g dir (C[i]'hi) = some (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
  classical
  have hC' := isSimpleCycleList_iff.mp hC
  have hlen4 : 4 ≤ C.length := hC.even_length_radial.2
  -- Rotate `C` so that either `.inr g ∉ C` or `C₀[0] = .inr g`.
  let p0 : ℕ :=
    if h : ∃ k : ℕ, ∃ hk : k < C.length, C[k]'hk = .inr g then h.choose else 0
  have hp0 : p0 < C.length := by
    dsimp only [p0]; split_ifs with h
    · exact h.choose_spec.choose
    · omega
  let C₀ := C.rotate p0
  have hC₀ : IsSimpleCycleList (radialGraph M) C₀ := hC.rotate p0
  have hC₀' := isSimpleCycleList_iff.mp hC₀
  have hC₀_len : C₀.length = C.length := List.length_rotate C p0
  have hinc₀ : ∀ v ∈ radialVerts C₀, VertexIncidentFace M v g := fun v hv ↦
    hinc v ((List.mem_rotate).mp hv)
  -- Key property of `C₀`: for every `i` with `1 ≤ i < C₀.length`, `C₀[i] ≠ .inr g`!
  have hne_g_pos : ∀ (i : ℕ) (hi : i < C₀.length), 0 < i → C₀[i]'hi ≠ .inr g := by
    intro i hi hpos heq
    have hex : ∃ k : ℕ, ∃ hk : k < C.length, C[k]'hk = .inr g :=
      ⟨(i + p0) % C.length, Nat.mod_lt _ (by omega), by
        simpa [C₀, List.getElem_rotate] using heq⟩
    have h0 : C₀[0]'(by omega) = .inr g := by
      simp only [C₀, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hp0]
      dsimp only [p0]; simp only [hex, ↓reduceDIte]
      exact hex.choose_spec.choose_spec
    have hidx := (List.Nodup.getElem_inj_iff hC₀'.2.1).mp (heq.trans h0.symm)
    omega
  -- Helper: any step `(C₀[i], C₀[i+1])` with `C₀[i] ≠ .inr g` and `C₀[i+1] ≠ .inr g` has SOME
  -- `dir : Bool` with `stdStep M g dir C₀[i] = some C₀[i+1]`.
  have hstep_ex : ∀ (i : ℕ) (hi : i < C₀.length),
      C₀[i]'hi ≠ .inr g →
      C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) ≠ .inr g →
      ∃ dir : Bool, stdStep M g dir (C₀[i]'hi) =
        some (C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi hne1 hne2
    have hadj := hC₀'.2.2 i hi
    cases hx : C₀[i]'hi with
    | inl a =>
      cases hy : C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) with
      | inl b => exact (radialGraph_adj_inl_inl M a b (by rwa [hx, hy] at hadj)).elim
      | inr f =>
        have hfg : f ≠ g := fun h ↦ hne2 (hy.trans (congrArg Sum.inr h))
        have hi2 : (i + 2) % C₀.length < C₀.length := Nat.mod_lt _ (by omega)
        have hadj2 := hC₀'.2.2 ((i + 1) % C₀.length) (Nat.mod_lt _ (by omega))
        have hmod2 : ((i + 1) % C₀.length + 1) % C₀.length = (i + 2) % C₀.length := by
          rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
        simp only [hmod2, hy] at hadj2
        cases hz : C₀[(i + 2) % C₀.length]'hi2 with
        | inr f' => exact (radialGraph_adj_inr_inr M f f' (by rwa [hz] at hadj2)).elim
        | inl b =>
          have hab : a ≠ b := by
            intro h
            have hidx := (List.Nodup.getElem_inj_iff hC₀'.2.1).mp
              (hx.trans ((congrArg Sum.inl h).trans hz.symm))
            have : (i + 2) % C₀.length ≠ i := by
              by_cases hlt : i + 2 < C₀.length
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · rw [show i + 2 = (i + 2 - C₀.length) + C₀.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            exact this hidx.symm
          have haf : VertexIncidentFace M a f := by rwa [hx, hy] at hadj
          have hbf : VertexIncidentFace M b f := by rwa [hz] at hadj2
          have hag : VertexIncidentFace M a g :=
            hinc₀ a (mem_radialVerts.mpr (hx ▸ List.getElem_mem _))
          have hbg : VertexIncidentFace M b g :=
            hinc₀ b (mem_radialVerts.mpr (hz ▸ List.getElem_mem _))
          obtain ⟨dir, h1, _⟩ := stdStep_triple_of_ne_face h3 M hab hfg haf hbf hag hbg
          exact ⟨dir, h1⟩
    | inr f =>
      cases hy : C₀[(i + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) with
      | inr f' => exact (radialGraph_adj_inr_inr M f f' (by rwa [hx, hy] at hadj)).elim
      | inl b =>
        have hfg : f ≠ g := fun h ↦ hne1 (hx.trans (congrArg Sum.inr h))
        let ip := (i + C₀.length - 1) % C₀.length
        have hip : ip < C₀.length := Nat.mod_lt _ (by omega)
        have hadj0 := hC₀'.2.2 ip hip
        have hmod0 : (ip + 1) % C₀.length = i := by
          dsimp only [ip]
          rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod,
            show i + C₀.length - 1 + 1 = i + C₀.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hi]
        simp only [hmod0, hx] at hadj0
        cases hw : C₀[ip]'hip with
        | inr f' => exact (radialGraph_adj_inr_inr M f' f (by rwa [hw] at hadj0)).elim
        | inl a =>
          have hab : a ≠ b := by
            intro h
            have hidx := (List.Nodup.getElem_inj_iff hC₀'.2.1).mp
              (hw.trans ((congrArg Sum.inl h).trans hy.symm))
            have hne_idx : ip ≠ (i + 1) % C₀.length := by
              dsimp only [ip]
              by_cases hi0 : i = 0
              · subst hi0
                rw [Nat.mod_eq_of_lt (by omega : 0 + C₀.length - 1 < C₀.length),
                  Nat.mod_eq_of_lt (by omega : 0 + 1 < C₀.length)]
                omega
              · by_cases hil : i + 1 = C₀.length
                · rw [hil, Nat.mod_self, show i + C₀.length - 1 = (i - 1) + C₀.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
                · rw [Nat.mod_eq_of_lt (by omega : i + 1 < C₀.length),
                    show i + C₀.length - 1 = (i - 1) + C₀.length by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
            exact hne_idx hidx
          have haf : VertexIncidentFace M a f := by rwa [hw] at hadj0
          have hbf : VertexIncidentFace M b f := by rwa [hx, hy] at hadj
          have hag : VertexIncidentFace M a g :=
            hinc₀ a (mem_radialVerts.mpr (hw ▸ List.getElem_mem _))
          have hbg : VertexIncidentFace M b g :=
            hinc₀ b (mem_radialVerts.mpr (hy ▸ List.getElem_mem _))
          obtain ⟨dir, _, h2'⟩ := stdStep_triple_of_ne_face h3 M hab hfg haf hbf hag hbg
          exact ⟨dir, h2'⟩
  -- Key step-consistency lemma via `stdStep_rev`:
  have hdir_eq : ∀ {x y z : V ⊕ Face M} {dir₁ dir₂ : Bool},
      x ≠ z → stdStep M g dir₁ x = some y → stdStep M g dir₂ y = some z → dir₁ = dir₂ := by
    intro x y z dir₁ dir₂ hxz h1 h2'
    by_contra hne_d
    have hd2 : dir₂ = !dir₁ := by cases dir₁ <;> cases dir₂ <;> simp_all
    rw [hd2] at h2'
    exact hxz (Option.some.inj ((stdStep_rev h3 M h1).symm.trans h2'))
  -- Now fix `dir` from edge `1 → 2` of `C₀` (both `C₀[1]` and `C₀[2]` are `≠ .inr g` since
  -- `4 ≤ C₀.length`!) and prove by induction that EVERY edge `k → k+1` (`1 ≤ k`, `k + 1 <
  -- C₀.length`)
  -- AND (when `C₀[0] ≠ .inr g`) edges `0 → 1` and `(|C₀|-1) → 0` all have the SAME orientation
  -- `dir`!
  obtain ⟨dir, hdir1⟩ := hstep_ex 1 (by omega) (hne_g_pos 1 (by omega) (by omega))
    (hne_g_pos ((1 + 1) % C₀.length) (Nat.mod_lt _ (by omega)) (by
      rw [Nat.mod_eq_of_lt (by omega)]; omega))
  have hall_pos : ∀ (k : ℕ) (hk : k + 1 < C₀.length), 1 ≤ k →
      stdStep M g dir (C₀[k]'(by omega)) = some (C₀[k + 1]'hk) := by
    intro k
    induction k with
    | zero => intro _ h1; omega
    | succ k ih =>
      intro hk h1
      by_cases hk0 : k = 0
      · subst hk0
        simpa only [Nat.mod_eq_of_lt (by omega : 1 + 1 < C₀.length)] using hdir1
      · have hprev := ih (by omega) (by omega)
        obtain ⟨dir', hcur⟩ := hstep_ex (k + 1) (by omega) (hne_g_pos (k + 1) (by omega) (by omega))
          (hne_g_pos ((k + 1 + 1) % C₀.length) (Nat.mod_lt _ (by omega)) (by
            rw [Nat.mod_eq_of_lt hk]; omega))
        simp only [Nat.mod_eq_of_lt hk] at hcur
        have hne_xz : C₀[k]'(by omega) ≠ C₀[k + 1 + 1]'hk := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hC₀'.2.1).mp h; omega
        have heq_d : dir = dir' := hdir_eq hne_xz hprev hcur
        rwa [heq_d]
  have hall_C₀ : ∀ (j : ℕ) (hj : j < C₀.length),
      C₀[j]'hj ≠ .inr g →
      C₀[(j + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) ≠ .inr g →
      stdStep M g dir (C₀[j]'hj) = some (C₀[(j + 1) % C₀.length]'(Nat.mod_lt _ (by omega))) := by
    intro j hj hne1 hne2
    by_cases hj0 : j = 0
    · subst hj0
      obtain ⟨dir', h0⟩ := hstep_ex 0 hj hne1 hne2
      simp only [zero_add, Nat.mod_eq_of_lt (by omega : 1 < C₀.length)] at h0 ⊢
      have h1 := hall_pos 1 (by omega) le_rfl
      have hne_02 : C₀[0]'hj ≠ C₀[2]'(by omega) := fun h ↦ by
        have := (List.Nodup.getElem_inj_iff hC₀'.2.1).mp h; omega
      have heq_d : dir' = dir := hdir_eq hne_02 h0 h1
      rwa [← heq_d]
    · by_cases hjl : j + 1 < C₀.length
      · simp only [Nat.mod_eq_of_lt hjl]
        exact hall_pos j hjl (by omega)
      · have hjeq : j = C₀.length - 1 := by omega
        obtain ⟨dir', hlast⟩ := hstep_ex j hj hne1 hne2
        have hmod0 : (j + 1) % C₀.length = 0 := by
          rw [show j + 1 = C₀.length by omega, Nat.mod_self]
        simp only [hmod0] at hlast ⊢
        have hprev := hall_pos (j - 1) (by omega) (by omega)
        have hne_p0 : C₀[j - 1]'(by omega) ≠ C₀[0]'(by omega) := fun h ↦ by
          have := (List.Nodup.getElem_inj_iff hC₀'.2.1).mp h; omega
        have hprev' : stdStep M g dir (C₀[j - 1]'(by omega)) = some (C₀[j]'hj) := by
          simpa [show j - 1 + 1 = j by omega] using hprev
        have heq_d : dir = dir' := hdir_eq hne_p0 hprev' hlast
        rwa [heq_d]
  -- Transfer back from `C₀ = C.rotate p0` to `C`!
  refine ⟨dir, fun i hi hne1 hne2 ↦ ?_⟩
  let j := (i + C.length - p0) % C.length
  have hj : j < C₀.length := by rw [hC₀_len]; exact Nat.mod_lt _ (by omega)
  have hrot_j : C₀[j]'hj = C[i]'hi := by
    simp only [C₀, List.getElem_rotate, j]
    congr 1
    rw [Nat.add_mod ((i + C.length - p0) % C.length) p0, Nat.mod_mod, ← Nat.add_mod,
      show i + C.length - p0 + p0 = i + C.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hrot_j1 : C₀[(j + 1) % C₀.length]'(Nat.mod_lt _ (by omega)) =
      C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [C₀, List.getElem_rotate, hC₀_len, j]
    congr 1
    calc (((i + C.length - p0) % C.length + 1) % C.length + p0) % C.length
        = ((i + C.length - p0) % C.length + 1 + p0) % C.length := by
          rw [Nat.add_mod _ p0, Nat.mod_mod, ← Nat.add_mod]
      _ = ((i + C.length - p0) % C.length + (p0 + 1)) % C.length := by congr 1; omega
      _ = (i + C.length - p0 + (p0 + 1)) % C.length := by
          rw [Nat.add_mod _ (p0 + 1), Nat.mod_mod, ← Nat.add_mod]
      _ = ((i + 1) + C.length) % C.length := by congr 1; omega
      _ = (i + 1) % C.length := Nat.add_mod_right _ _
  have hres := hall_C₀ j hj (hrot_j.symm ▸ hne1) (hrot_j1.symm ▸ hne2)
  rwa [hrot_j, hrot_j1] at hres

/-- Transfer `stdStep_chain_same_dir` to any cyclic subpath `P'` of `C` (forward or reversed):
there is a single orientation `dir : Bool` such that every step `(P'[k], P'[k+1])` with neither
endpoint equal to `.inr g` satisfies `stdStep M g dir P'[k] = some P'[k+1]`. -/
private lemma stdStep_subpath_same_dir (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {g : Face M} {C P' : List (V ⊕ Face M)}
    (hC : IsSimpleCycleList (radialGraph M) C)
    (hinc : ∀ v ∈ radialVerts C, VertexIncidentFace M v g)
    (hsub : IsCyclicSubpath P' C) :
    ∃ dir : Bool, ∀ (k : ℕ) (hk : k + 1 < P'.length),
      P'[k]'(by omega) ≠ .inr g → P'[k + 1]'hk ≠ .inr g →
      stdStep M g dir (P'[k]'(by omega)) = some (P'[k + 1]'hk) := by
  obtain ⟨dir, hdir⟩ := stdStep_chain_same_dir h3 M hC hinc
  have hlen4 : 4 ≤ C.length := hC.even_length_radial.2
  rcases isCyclicSubpath_iff.mp hsub with ⟨r, hpre | hpre⟩
  · refine ⟨dir, fun k hk h1 h2' ↦ ?_⟩
    have hlt_rot : k + 1 < (C.rotate r).length := lt_of_lt_of_le hk hpre.length_le
    have hlt_C : k + 1 < C.length := by rwa [List.length_rotate] at hlt_rot
    have hk_eq : P'[k]'(by omega) = C[(k + r) % C.length]'(Nat.mod_lt _ (by omega)) := by
      rw [List.IsPrefix.getElem hpre (by omega), List.getElem_rotate]
    have hk1_eq : P'[k + 1]'hk = C[((k + r) % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
      by
        rw [List.IsPrefix.getElem hpre hk, List.getElem_rotate]
        congr 1
        rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
    have hres := hdir ((k + r) % C.length) (Nat.mod_lt _ (by omega))
      (hk_eq ▸ h1) (hk1_eq ▸ h2')
    rwa [← hk_eq, ← hk1_eq] at hres
  · refine ⟨!dir, fun k hk h1 h2' ↦ ?_⟩
    have hlt_rot : k + 1 < (C.reverse.rotate r).length := lt_of_lt_of_le hk hpre.length_le
    have hlt_C : k + 1 < C.length := by rwa [List.length_rotate, List.length_reverse] at hlt_rot
    let idx₁ : ℕ := (k + r) % C.length
    let idx₂ : ℕ := (k + 1 + r) % C.length
    have hidx₁ : idx₁ < C.length := Nat.mod_lt _ (by omega)
    have hidx₂ : idx₂ < C.length := Nat.mod_lt _ (by omega)
    have hk_eq : P'[k]'(by omega) = C[C.length - 1 - idx₁]'(by omega) := by
      rw [List.IsPrefix.getElem hpre (by omega), List.getElem_rotate, List.getElem_reverse]
      simp [idx₁]
    have hk1_eq : P'[k + 1]'hk = C[C.length - 1 - idx₂]'(by omega) := by
      rw [List.IsPrefix.getElem hpre hk, List.getElem_rotate, List.getElem_reverse]
      simp [idx₂]
    -- Show `((C.length - 1 - idx₂) + 1) % C.length = C.length - 1 - idx₁`!
    have hstep_idx : ((C.length - 1 - idx₂) + 1) % C.length = C.length - 1 - idx₁ := by
      have hsucc : idx₂ = (idx₁ + 1) % C.length := by
        dsimp only [idx₁, idx₂]
        rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      by_cases hi1 : idx₁ + 1 < C.length
      · have hi2 : idx₂ = idx₁ + 1 := hsucc.trans (Nat.mod_eq_of_lt hi1)
        rw [hi2, show C.length - 1 - (idx₁ + 1) + 1 = C.length - 1 - idx₁ by omega,
          Nat.mod_eq_of_lt (by omega)]
      · have hi1_eq : idx₁ = C.length - 1 := by omega
        have hi2 : idx₂ = 0 := by rw [hsucc, show idx₁ + 1 = C.length by omega, Nat.mod_self]
        rw [hi2, hi1_eq, Nat.sub_zero, Nat.sub_self, Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hfwd := hdir (C.length - 1 - idx₂) (by omega) (hk1_eq ▸ h2')
      (by simp only [hstep_idx]; exact hk_eq ▸ h1)
    simp only [hstep_idx, ← hk_eq, ← hk1_eq] at hfwd
    exact stdStep_rev h3 M hfwd

end StandardMoves

omit [Finite V] in
/-- Parity along any cyclic subpath `Q` of a simple cycle `C` in `radialGraph M`:
`(Q[k]).isLeft` alternates with `k % 2`. -/
private lemma radial_subpath_parity (M : PlanarMap G) {C Q : List (V ⊕ Face M)} {u : V ⊕ Face M}
    (hC : IsSimpleCycleList (radialGraph M) C) (hsub : IsCyclicSubpath Q C)
    (hhead : Q.head? = some u) (k : ℕ) (hk : k < Q.length) :
    (Q[k]'hk).isLeft = if k % 2 = 0 then u.isLeft else !u.isLeft := by
  have hQ0 : Q[0]'(by omega) = u := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hhead
    exact Option.some.inj hhead
  have hQadj : ∀ (j : ℕ) (hj : j + 1 < Q.length),
      (radialGraph M).Adj (Q[j]'(by omega)) (Q[j + 1]'hj) := by
    intro j hj
    rcases isCyclicSubpath_iff.mp hsub with ⟨r, hpre | hpre⟩
    · have hCr := isSimpleCycleList_iff.mp (hC.rotate r)
      have hstep := hCr.2.2 j (lt_of_lt_of_le (by omega) hpre.length_le)
      simp only [Nat.mod_eq_of_lt (lt_of_lt_of_le hj hpre.length_le)] at hstep
      rwa [← List.IsPrefix.getElem hpre (by omega), ← List.IsPrefix.getElem hpre hj] at hstep
    · have hCr := isSimpleCycleList_iff.mp (hC.reverse.rotate r)
      have hstep := hCr.2.2 j (lt_of_lt_of_le (by omega) hpre.length_le)
      simp only [Nat.mod_eq_of_lt (lt_of_lt_of_le hj hpre.length_le)] at hstep
      rwa [← List.IsPrefix.getElem hpre (by omega), ← List.IsPrefix.getElem hpre hj] at hstep
  induction k with
  | zero => simp [hQ0]
  | succ k ih =>
    have hprev := ih (by omega) hQ0 hQadj
    have hadj := hQadj k hk
    have hne : (Q[k]'(by omega)).isLeft ≠ (Q[k + 1]'hk).isLeft := by
      cases ha : Q[k]'(by omega) <;> cases hb : Q[k + 1]'hk <;> simp_all
    rw [hprev] at hne
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk1' : (k + 1) % 2 = 1 := by omega
      simp only [hk0, ↓reduceIte] at hne
      simp only [hk1', show (1 : ℕ) ≠ 0 by decide, ↓reduceIte]
      cases hu : u.isLeft <;> rw [hu] at hne <;>
        cases hc : (Q[k + 1]'hk).isLeft <;> rw [hc] at hne <;> simp at hne ⊢
    · have hk0' : (k + 1) % 2 = 0 := by omega
      simp only [hk1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hne
      simp only [hk0', ↓reduceIte]
      cases hu : u.isLeft <;> rw [hu] at hne <;>
        cases hc : (Q[k + 1]'hk).isLeft <;> rw [hc] at hne <;> simp at hne ⊢

/-- For a fixed face `g`, at most `12` paths of fixed length `ℓ` from `u` to `v` occur as cyclic
subpaths of a simple cycle `C` in `Λ(G)` of length `≤ 10` with `radialVerts C ⊆ ∂g`. -/
private lemma badPathsFor_ncard_le_twelve (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    (g : Face M) (u v : V ⊕ Face M) (ℓ : ℕ) :
    let S : Set (List (V ⊕ Face M)) :=
      {P' : List (V ⊕ Face M) |
        P'.length = ℓ + 1 ∧ P'.head? = some u ∧ P'.getLast? = some v ∧
        ∃ C : List (V ⊕ Face M),
          IsSimpleCycleList (radialGraph M) C ∧ C.length ≤ 10 ∧
          (∀ w ∈ radialVerts C, VertexIncidentFace M w g) ∧
          IsCyclicSubpath P' C}
    S.Finite ∧ S.ncard ≤ 12 := by
  classical
  intro S
  have hkey : ∀ P' ∈ S, ∃ key : Bool × Option (Fin 5),
      (∀ k : ℕ, (hk : k + 1 < P'.length) →
        P'[k]'(by omega) ≠ .inr g → P'[k + 1]'hk ≠ .inr g →
        stdStep M g key.1 (P'[k]'(by omega)) = some (P'[k + 1]'hk)) ∧
      match key.2 with
      | none => .inr g ∉ P'
      | some idx =>
        ∃ j : ℕ, ∃ hj : j < P'.length, P'[j]'hj = .inr g ∧ j / 2 = idx.1 ∧
          (∀ k : ℕ, (hk : k < P'.length) → P'[k]'hk = .inr g → k = j) := by
    rintro P' ⟨_, _, _, C, hC, hClen, hinc, hP'sub⟩
    obtain ⟨dir, hdir⟩ := stdStep_subpath_same_dir h3 M hC hinc hP'sub
    have hP'_nodup : P'.Nodup := by
      rcases isCyclicSubpath_iff.mp hP'sub with ⟨r, hpre | hpre⟩
      · exact ((List.nodup_rotate).mpr (isSimpleCycleList_iff.mp hC).2.1).sublist hpre.sublist
      · exact ((List.nodup_rotate).mpr ((List.nodup_reverse).mpr
          (isSimpleCycleList_iff.mp hC).2.1)).sublist hpre.sublist
    have hP'_len10 : P'.length ≤ 10 := by
      rcases isCyclicSubpath_iff.mp hP'sub with ⟨r, hpre | hpre⟩
      · exact le_trans hpre.length_le (by simpa using hClen)
      · exact le_trans hpre.length_le (by simpa using hClen)
    by_cases hg : (.inr g : V ⊕ Face M) ∈ P'
    · obtain ⟨j, hj, hPj⟩ := List.getElem_of_mem hg
      refine ⟨(dir, some ⟨j / 2, by omega⟩), hdir, j, hj, hPj, rfl, fun k hk hPk ↦ ?_⟩
      exact (List.Nodup.getElem_inj_iff hP'_nodup).mp (hPk.trans hPj.symm)
    · exact ⟨(dir, none), hdir, hg⟩
  let enc : S → Bool × Option (Fin 5) := fun P' ↦ (hkey P'.1 P'.2).choose
  have henc_inj : Function.Injective enc := by
    rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩ heq
    apply Subtype.ext
    dsimp only
    have hk₁ := (hkey P₁ hP₁).choose_spec
    have hk₂ := (hkey P₂ hP₂).choose_spec
    change enc ⟨P₁, hP₁⟩ = enc ⟨P₂, hP₂⟩ at heq
    have hlen1 : P₁.length = ℓ + 1 := hP₁.1
    have hlen2 : P₂.length = ℓ + 1 := hP₂.1
    have h0₁ : P₁[0]'(by omega) = u := by
      have h := hP₁.2.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have h0₂ : P₂[0]'(by omega) = u := by
      have h := hP₂.2.1; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have hl₁ : P₁[ℓ]'(by omega) = v := by
      have h := hP₁.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      simpa [hlen1] using Option.some.inj h
    have hl₂ : P₂[ℓ]'(by omega) = v := by
      have h := hP₂.2.2.1
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at h
      simpa [hlen2] using Option.some.inj h
    have hdir_eq : (enc ⟨P₁, hP₁⟩).1 = (enc ⟨P₂, hP₂⟩).1 := congrArg Prod.fst heq
    have hpos_eq : (enc ⟨P₁, hP₁⟩).2 = (enc ⟨P₂, hP₂⟩).2 := congrArg Prod.snd heq
    let dir := (enc ⟨P₁, hP₁⟩).1
    have hstep1 : ∀ (k : ℕ) (hk : k + 1 < P₁.length),
        P₁[k]'(by omega) ≠ .inr g → P₁[k + 1]'hk ≠ .inr g →
        stdStep M g dir (P₁[k]'(by omega)) = some (P₁[k + 1]'hk) := hk₁.1
    have hstep2 : ∀ (k : ℕ) (hk : k + 1 < P₂.length),
        P₂[k]'(by omega) ≠ .inr g → P₂[k + 1]'hk ≠ .inr g →
        stdStep M g dir (P₂[k]'(by omega)) = some (P₂[k + 1]'hk) := by
      dsimp only [dir]; rw [hdir_eq]; exact hk₂.1
    have hfwd_eq : ∀ (m : ℕ), (∀ (k : ℕ), k ≤ m → (hk' : k < ℓ + 1) →
          P₁[k]'(by omega) ≠ .inr g ∧ P₂[k]'(by omega) ≠ .inr g) →
        ∀ (k : ℕ), k ≤ m → (hk' : k < ℓ + 1) → P₁[k]'(by omega) = P₂[k]'(by omega) := by
      intro m hno k
      induction k with
      | zero => intro _ _; rw [h0₁, h0₂]
      | succ k ih =>
        intro hk hk'
        have hprev := ih (by omega) (by omega)
        have h1 := hstep1 k (by omega) (hno k (by omega) (by omega)).1 (hno (k + 1) hk hk').1
        have h2' := hstep2 k (by omega) (hno k (by omega) (by omega)).2 (hno (k + 1) hk hk').2
        rw [hprev] at h1
        exact Option.some.inj (h1.symm.trans h2')
    have hbwd_eq : ∀ (m : ℕ), (∀ (k : ℕ), m ≤ k → (hk' : k < ℓ + 1) →
          P₁[k]'(by omega) ≠ .inr g ∧ P₂[k]'(by omega) ≠ .inr g) →
        ∀ (t : ℕ), m ≤ ℓ - t → (ht : t ≤ ℓ) → P₁[ℓ - t]'(by omega) = P₂[ℓ - t]'(by omega) := by
      intro m hno t
      induction t with
      | zero => intro _ _; simp [hl₁, hl₂]
      | succ t ih =>
        intro hm ht
        have hnext := ih (by omega) (by omega)
        have h1 := hstep1 (ℓ - (t + 1)) (by omega)
          (hno (ℓ - (t + 1)) hm (by omega)).1
          (by simpa [show ℓ - (t + 1) + 1 = ℓ - t by omega] using
            (hno (ℓ - t) (by omega) (by omega)).1)
        have h2' := hstep2 (ℓ - (t + 1)) (by omega)
          (hno (ℓ - (t + 1)) hm (by omega)).2
          (by simpa [show ℓ - (t + 1) + 1 = ℓ - t by omega] using
            (hno (ℓ - t) (by omega) (by omega)).2)
        have hr1 := stdStep_rev h3 M h1
        have hr2 := stdStep_rev h3 M h2'
        simp only [show ℓ - (t + 1) + 1 = ℓ - t by omega] at hr1 hr2
        rw [hnext] at hr1
        exact Option.some.inj (hr1.symm.trans hr2)
    have hpos1 := hk₁.2
    have hpos2 := hk₂.2
    rw [← hpos_eq] at hpos2
    cases hpos : (enc ⟨P₁, hP₁⟩).2 with
    | none =>
      rw [hpos] at hpos1 hpos2
      refine List.ext_getElem (hlen1.trans hlen2.symm) fun k hk₁' hk₂' ↦ ?_
      exact hfwd_eq ℓ (fun j _ hj' ↦
        ⟨fun h ↦ hpos1 (h ▸ List.getElem_mem _), fun h ↦ hpos2 (h ▸ List.getElem_mem _)⟩)
        k (by omega) (by omega)
    | some idx =>
      rw [hpos] at hpos1 hpos2
      obtain ⟨j₁, hj₁, hP1j, hdiv₁, huniq₁⟩ := hpos1
      obtain ⟨j₂, hj₂, hP2j, hdiv₂, huniq₂⟩ := hpos2
      have hj_eq : j₁ = j₂ := by
        obtain ⟨C₁, hC₁, _, _, hsub₁⟩ := hP₁.2.2.2
        obtain ⟨C₂, hC₂, _, _, hsub₂⟩ := hP₂.2.2.2
        have hp1 := radial_subpath_parity M hC₁ hsub₁ hP₁.2.1 j₁ hj₁
        have hp2 := radial_subpath_parity M hC₂ hsub₂ hP₂.2.1 j₂ hj₂
        rw [hP1j] at hp1; rw [hP2j] at hp2
        have hpeq := hp1.symm.trans hp2
        have hmod_eq : j₁ % 2 = j₂ % 2 := by
          rcases Nat.mod_two_eq_zero_or_one j₁ with h1 | h1 <;>
            rcases Nat.mod_two_eq_zero_or_one j₂ with h2' | h2' <;>
            cases hu : u.isLeft <;>
            simp only [h1, h2', hu, ↓reduceIte, Bool.not_true, Bool.not_false,
              show (1 : ℕ) ≠ 0 by decide] at hpeq <;>
            try omega
          all_goals cases hpeq
        omega
      subst hj_eq
      refine List.ext_getElem (hlen1.trans hlen2.symm) fun k hk₁' hk₂' ↦ ?_
      by_cases hkj : k = j₁
      · subst hkj; exact hP1j.trans hP2j.symm
      · by_cases hklt : k < j₁
        · exact hfwd_eq (j₁ - 1)
            (fun i hi hi' ↦ ⟨fun h ↦ by have := huniq₁ i (by omega) h; omega,
              fun h ↦ by have := huniq₂ i (by omega) h; omega⟩)
            k (by omega) (by omega)
        · have hres := hbwd_eq (j₁ + 1)
            (fun i hi hi' ↦ ⟨fun h ↦ by have := huniq₁ i (by omega) h; omega,
              fun h ↦ by have := huniq₂ i (by omega) h; omega⟩)
            (ℓ - k) (by omega) (by omega)
          simpa only [show ℓ - (ℓ - k) = k by omega] using hres
  have hfin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)
  have hcard_le : S.ncard ≤ Fintype.card (Bool × Option (Fin 5)) := by
    have _ : Finite S := hfin.to_subtype
    have h1 := Nat.card_le_card_of_injective enc henc_inj
    rwa [Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
  have h12 : Fintype.card (Bool × Option (Fin 5)) = 12 := by decide
  exact ⟨hfin, h12 ▸ hcard_le⟩

/-- **Lemma 11 (`lem:badpaths`, `main.tex:626-765`)**: in a `3`-vertex-connected planar map `M`,
given a simple path `P` of length `≥ 1` in `Λ(G)`, vertices `u, v` of `Λ(G)`, and a length `ℓ`,
there are at most `36` paths `P'` of length `ℓ` (`P'.length = ℓ + 1`) from `u` to `v` that share a
`G`-facial cycle `C` of length at most `10` with `P` (strictly generalizing `u ≠ v`, `ℓ ≥ 1`). -/
theorem lem_badpaths (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {P : List (V ⊕ Face M)} (hP : IsSimplePathList (radialGraph M) P) (hPlen : 2 ≤ P.length)
    {u v : V ⊕ Face M} {ℓ : ℕ} :
    ({P' : List (V ⊕ Face M) |
      P'.length = ℓ + 1 ∧ P'.head? = some u ∧ P'.getLast? = some v ∧
      ∃ C : List (V ⊕ Face M),
        IsGFacialCycle M C ∧ C.length ≤ 10 ∧
        IsCyclicSubpath P C ∧ IsCyclicSubpath P' C}).ncard ≤ 36 := by
  classical
  have _ : Finite (Face M) := finite_face M
  let BadFaces : Set (Face M) := {g : Face M | ∃ C : List (V ⊕ Face M),
    IsSimpleCycleList (radialGraph M) C ∧ IsCyclicSubpath P C ∧
    ∀ w ∈ radialVerts C, VertexIncidentFace M w g}
  let BadPathsFor : Face M → Set (List (V ⊕ Face M)) := fun g ↦
    {P' : List (V ⊕ Face M) |
      P'.length = ℓ + 1 ∧ P'.head? = some u ∧ P'.getLast? = some v ∧
      ∃ C : List (V ⊕ Face M),
        IsSimpleCycleList (radialGraph M) C ∧ C.length ≤ 10 ∧
        (∀ w ∈ radialVerts C, VertexIncidentFace M w g) ∧
        IsCyclicSubpath P' C}
  let AllBad : Set (List (V ⊕ Face M)) :=
    {P' : List (V ⊕ Face M) |
      P'.length = ℓ + 1 ∧ P'.head? = some u ∧ P'.getLast? = some v ∧
      ∃ C : List (V ⊕ Face M),
        IsGFacialCycle M C ∧ C.length ≤ 10 ∧
        IsCyclicSubpath P C ∧ IsCyclicSubpath P' C}
  have hcover : AllBad ⊆ ⋃ g ∈ BadFaces, BadPathsFor g := by
    rintro P' ⟨hlen', hhead, hlast, C, hfac, hClen, hPsub, hP'sub⟩
    obtain ⟨hC, g, hinc⟩ := isGFacialCycle_iff.mp hfac
    exact Set.mem_biUnion ⟨C, hC, hPsub, hinc⟩ ⟨hlen', hhead, hlast, C, hC, hClen, hinc, hP'sub⟩
  have hfor_g : ∀ g : Face M, (BadPathsFor g).Finite ∧ (BadPathsFor g).ncard ≤ 12 :=
    fun g ↦ badPathsFor_ncard_le_twelve h3 M g u v ℓ
  let BF : Finset (Face M) := (Set.toFinite BadFaces).toFinset
  have hBF_card : BF.card ≤ 3 := by
    have h1 := lem_badfaces h3 M hP hPlen
    have h2 : (BF : Set (Face M)).ncard = BF.card := Set.ncard_coe_finset BF
    rw [← h2]
    simpa [BF, BadFaces] using h1
  have hsub_fin : AllBad ⊆ ⋃ g ∈ BF, BadPathsFor g := by
    intro P' hP'
    obtain ⟨g, hg, hmem⟩ := Set.mem_iUnion₂.mp (hcover hP')
    exact Set.mem_iUnion₂.mpr ⟨g, (Set.Finite.mem_toFinset _).mpr hg, hmem⟩
  have hunion_fin : (⋃ g ∈ BF, BadPathsFor g).Finite :=
    BF.finite_toSet.biUnion fun g _ ↦ (hfor_g g).1
  have hcard_biUnion : ∀ s : Finset (Face M),
      (⋃ g ∈ s, BadPathsFor g).ncard ≤ ∑ g ∈ s, (BadPathsFor g).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert g s hgs ih =>
      rw [Finset.sum_insert hgs]
      have heq : (⋃ x ∈ insert g s, BadPathsFor x) =
          BadPathsFor g ∪ ⋃ x ∈ s, BadPathsFor x := by
        ext x; simp
      rw [heq]
      exact le_trans (Set.ncard_union_le _ _) (Nat.add_le_add_left ih _)
  calc AllBad.ncard
      ≤ (⋃ g ∈ BF, BadPathsFor g).ncard := Set.ncard_le_ncard hsub_fin hunion_fin
    _ ≤ ∑ g ∈ BF, (BadPathsFor g).ncard := hcard_biUnion BF
    _ ≤ ∑ _g ∈ BF, 12 := Finset.sum_le_sum fun g _ ↦ (hfor_g g).2
    _ = BF.card * 12 := by simp
    _ ≤ 3 * 12 := Nat.mul_le_mul_right 12 hBF_card
    _ = 36 := by decide

section StepCandidate

/-- Locally computable candidate face set for a radial length-2 step `(u, f, w)`:
`g ∈ StepCand M u f w` iff `g = f` or `s(u, w)` is an edge shared by `∂f` and `∂g`. -/
def StepCand (M : PlanarMap G) (u : V) (f : Face M) (w : V) : Set (Face M) :=
  {g : Face M | g = f ∨ (EdgeIncidentFace M s(u, w) f ∧ EdgeIncidentFace M s(u, w) g)}

omit [Finite V] in
/-- Semantic characterization of `StepCand`. -/
theorem mem_stepCand_iff (M : PlanarMap G) {u w : V} {f g : Face M} :
    g ∈ StepCand M u f w ↔
      g = f ∨ (EdgeIncidentFace M s(u, w) f ∧ EdgeIncidentFace M s(u, w) g) :=
  Iff.rfl

/-- In a `3`-vertex-connected planar map `M`, for any two distinct vertices `u ≠ w` on `∂f`,
`StepCand M u f w` is EXACTLY the set of faces incident to both `u` and `w`. -/
theorem mem_stepCand_iff_incident (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {u w : V} {f g : Face M} (huw : u ≠ w)
    (huf : VertexIncidentFace M u f) (hwf : VertexIncidentFace M w f) :
    g ∈ StepCand M u f w ↔ VertexIncidentFace M u g ∧ VertexIncidentFace M w g := by
  rw [mem_stepCand_iff]
  constructor
  · rintro (rfl | ⟨_, hed_g⟩)
    · exact ⟨huf, hwf⟩
    · exact vertexIncidentFace_of_edgeIncidentFace_left hed_g
  · rintro ⟨hug, hwg⟩
    by_cases hgf : g = f
    · exact Or.inl hgf
    · right
      have hsh := shared_edge_of_two_vertices_two_faces h3 M huw (Ne.symm hgf) huf hwf hug hwg
      exact ⟨hsh.2.1, hsh.2.2⟩

/-- `StepCand M u f w` contains at most `2` faces (for `u ≠ w` on `∂f`). -/
theorem stepCand_ncard_le_two (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {u w : V} {f : Face M} (huw : u ≠ w)
    (huf : VertexIncidentFace M u f) (hwf : VertexIncidentFace M w f) :
    (StepCand M u f w).ncard ≤ 2 := by
  have heq : StepCand M u f w = {g : Face M | VertexIncidentFace M u g ∧
    VertexIncidentFace M w g} :=
    Set.ext fun _ ↦ mem_stepCand_iff_incident h3 M huw huf hwf
  rw [heq]
  exact lem_two_vertices_two_faces h3 M huw

/-- Local characterization of `IsGFacialCycle`: in a `3`-vertex-connected planar map `M`, a simple
cycle `C` in `Λ(G)` is `G`-facial iff there exists a face `g` belonging to `StepCand M u f w` for
every consecutive triple `(.inl u, .inr f, .inl w)` along `C`. -/
theorem isGFacialCycle_iff_exists_mem_stepCand (h3 : G.IsVertexConnected 3) (M : PlanarMap G)
    {C : List (V ⊕ Face M)} (hC : IsSimpleCycleList (radialGraph M) C) :
    IsGFacialCycle M C ↔
      ∃ g : Face M, ∀ (i : ℕ) (hi : i < C.length) (u w : V) (f : Face M),
        C[i]'hi = .inl u →
        C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f →
        C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl w →
        g ∈ StepCand M u f w := by
  have hC' := isSimpleCycleList_iff.mp hC
  have hlen4 : 4 ≤ C.length := hC.even_length_radial.2
  rw [isGFacialCycle_iff]
  constructor
  · rintro ⟨_, g, hinc⟩
    refine ⟨g, fun i hi u w f h0 h1 h2' ↦ ?_⟩
    have huw : u ≠ w := by
      intro h
      have hidx := (List.Nodup.getElem_inj_iff hC'.2.1).mp
        (h0.trans ((congrArg Sum.inl h).trans h2'.symm))
      by_cases hlt : i + 2 < C.length
      · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
      · rw [show i + 2 = (i + 2 - C.length) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hidx; omega
    have hstep1 := hC'.2.2 i hi
    have hstep2 := hC'.2.2 ((i + 1) % C.length) (Nat.mod_lt _ (by omega))
    have hmod2 : ((i + 1) % C.length + 1) % C.length = (i + 2) % C.length := by
      rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
    simp only [hmod2] at hstep2
    rw [h0, h1] at hstep1
    rw [h1, h2'] at hstep2
    exact (mem_stepCand_iff_incident h3 M huw hstep1 hstep2).mpr
      ⟨hinc u (mem_radialVerts.mpr (h0 ▸ List.getElem_mem _)),
       hinc w (mem_radialVerts.mpr (h2' ▸ List.getElem_mem _))⟩
  · rintro ⟨g, hall⟩
    refine ⟨hC, g, fun u hu ↦ ?_⟩
    obtain ⟨i, hi, hCi⟩ := List.getElem_of_mem hu
    have hstep1 := hC'.2.2 i hi
    have hstep2 := hC'.2.2 ((i + 1) % C.length) (Nat.mod_lt _ (by omega))
    have hmod2 : ((i + 1) % C.length + 1) % C.length = (i + 2) % C.length := by
      rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
    simp only [hmod2] at hstep2
    cases hf : C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
    | inl x => exact (radialGraph_adj_inl_inl M u x (by rwa [hCi, hf] at hstep1)).elim
    | inr f =>
      cases hw : C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) with
      | inr f' => exact (radialGraph_adj_inr_inr M f f' (by rwa [hf, hw] at hstep2)).elim
      | inl w =>
        have huw : u ≠ w := by
          intro h
          have hidx := (List.Nodup.getElem_inj_iff hC'.2.1).mp
            (hCi.trans ((congrArg Sum.inl h).trans hw.symm))
          by_cases hlt : i + 2 < C.length
          · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
          · rw [show i + 2 = (i + 2 - C.length) + C.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at hidx; omega
        rw [hCi, hf] at hstep1
        rw [hf, hw] at hstep2
        exact ((mem_stepCand_iff_incident h3 M huw hstep1 hstep2).mp
          (hall i hi u w f hCi hf hw)).1

end StepCandidate

end ProblematicPaths

end Papers.arxiv_2607_13677
