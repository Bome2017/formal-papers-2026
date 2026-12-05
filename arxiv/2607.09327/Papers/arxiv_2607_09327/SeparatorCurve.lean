module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriy Dementiev, Fedor Pribytkov, Danil
   Sagunov, "Subexponential Algorithm for High Multiplicity Fair Division of Mixed Instances via
   Stereometry", arXiv:2607.09327, https://arxiv.org/abs/2607.09327. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Geometry.Polyhedra.Polytope
public import Papers.arxiv_2607_09327.PolytopeEdges
public import Papers.arxiv_2607_09327.SphericalImage
public import TauCeti.Topology.JordanCurve.Basic

import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.Convex.Extreme
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Topology.JordanCurve.Interval

/-!
# Separator Curve `Γ` on `𝕊²` and Lemma 8 (`lem:regular`) (Section 5)

This module formalizes the §5 spherical polyline construction `Γ` (`main.tex:927-952`) of
`arXiv:2607.09327` and proves **Lemma 8 (`lem:regular`, `main.tex:963-991`)**: `Γ` is a simple
closed curve (`TauCeti.IsJordanCurve`) contained in `𝕊²`. Spherical Jordan separation, Lemma 9
(`lem:nocross`), and the 3D cube non-vacuity witness are proved in `SeparatorSeparation.lean`.

## Main definitions

- `Papers.arxiv_2607_09327.nextIdx`, `prevIdx`: cyclic successor and predecessor on `Fin n`.
- `Papers.arxiv_2607_09327.SeparatorCycle`: simple cycle of length `≥ 3` on a full-dimensional
  3D convex polytope `P` whose steps are edges or face diagonals (at most one diagonal per facet).
- `Papers.arxiv_2607_09327.gammaVertex`: spherical image midpoint (for edges) or facet normal
  (for face diagonals) of step `i` of a separator cycle.
- `Papers.arxiv_2607_09327.gammaArc`, `gammaOpenArc`, `gammaCurve`: spherical geodesic arcs
  and closed polyline `Γ ⊆ 𝕊²`.

## Main results

- `Papers.arxiv_2607_09327.gammaVertex_injective`: distinct cycle steps yield distinct vertices
  of `Γ`.
- `Papers.arxiv_2607_09327.gammaArc_inter_eq`: non-adjacent arcs of `Γ` are disjoint, and
  adjacent arcs meet only at their unique shared vertex.
- `Papers.arxiv_2607_09327.lem_regular`: **Lemma 8 (`lem:regular`)**, `Γ` is a simple closed
  curve (`TauCeti.IsJordanCurve`) on `𝕊²`.
-/

public section

namespace Papers.arxiv_2607_09327

open scoped RealInnerProductSpace

/-- Cyclic successor on `Fin n`. -/
@[expose] public def nextIdx (n : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.1 + 1) % n, Nat.mod_lt _ i.pos⟩

/-- Cyclic predecessor on `Fin n`. -/
@[expose] public def prevIdx (n : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.1 + (n - 1)) % n, Nat.mod_lt _ i.pos⟩

public theorem nextIdx_prevIdx {n : ℕ} (i : Fin n) : nextIdx n (prevIdx n i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi : i.1 < n := i.2
  have h1 : ((i.1 + (n - 1)) % n + 1) % n = (i.1 + (n - 1) + 1) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : i.1 + (n - 1) + 1 = i.1 + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

public theorem prevIdx_nextIdx {n : ℕ} (i : Fin n) : prevIdx n (nextIdx n i) = i := by
  ext
  simp only [nextIdx, prevIdx]
  have hi : i.1 < n := i.2
  have h1 : ((i.1 + 1) % n + (n - 1)) % n = (i.1 + 1 + (n - 1)) % n := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  have h2 : i.1 + 1 + (n - 1) = i.1 + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

public theorem nextIdx_injective (n : ℕ) : Function.Injective (nextIdx n) :=
  Function.LeftInverse.injective (prevIdx_nextIdx (n := n))

public theorem prevIdx_injective (n : ℕ) : Function.Injective (prevIdx n) :=
  Function.LeftInverse.injective (nextIdx_prevIdx (n := n))

public theorem nextIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : nextIdx n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIdx] at hv
  by_cases hlt : i.1 + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : i.1 + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv; omega

public theorem prevIdx_ne_self {n : ℕ} (hn : 2 ≤ n) (i : Fin n) : prevIdx n i ≠ i := by
  intro h
  exact nextIdx_ne_self hn (prevIdx n i) (by rw [nextIdx_prevIdx, h])

public theorem nextIdx_ne_prevIdx {n : ℕ} (hn : 3 ≤ n) (i : Fin n) :
    nextIdx n i ≠ prevIdx n i := by
  intro h
  have hv := congrArg Fin.val h
  simp only [nextIdx, prevIdx] at hv
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0] at hv
    simp only [zero_add] at hv
    rw [Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega : n - 1 < n)] at hv
    omega
  · by_cases hlast : i.1 + 1 = n
    · rw [hlast, Nat.mod_self] at hv
      have hsub : i.1 + (n - 1) = n + (n - 2) := by omega
      rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : n - 2 < n)] at hv
      omega
    · have hlt1 : i.1 + 1 < n := by omega
      have hsub : i.1 + (n - 1) = n + (i.1 - 1) := by omega
      rw [Nat.mod_eq_of_lt hlt1, hsub, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : i.1 - 1 < n)] at hv
      omega

/-- A simple cycle `C` of length `≥ 3` on a full-dimensional 3D convex polytope `P` whose steps
are edges or face diagonals of `P`, with at most one face diagonal per facet (`main.tex:929-991`).
-/
public structure SeparatorCycle (P : Set Vec3) where
  /-- Proof that `P` is a convex polytope. -/
  isPolytope : Cslib.Polyhedra.IsPolytope P
  /-- Proof that `P` is full-dimensional (nonempty interior). -/
  interior_nonempty : (interior P).Nonempty
  /-- Number of vertices in the cycle. -/
  len : ℕ
  /-- A simple cycle has at least 3 vertices. -/
  three_le_len : 3 ≤ len
  /-- Vertices of the cycle in cyclic order. -/
  verts : Fin len → Vec3
  /-- Every cycle vertex is a vertex (extreme point) of `P`. -/
  isVertex : ∀ i : Fin len, IsVertex P (verts i)
  /-- Distinct indices map to distinct vertices. -/
  verts_injective : Function.Injective verts
  /-- Every step `(verts i, verts (nextIdx len i))` is an edge or face diagonal of `P`. -/
  step_edge_or_diag : ∀ i : Fin len,
    IsEdge P (verts i) (verts (nextIdx len i)) ∨
      ∃ F : Set Vec3, IsFaceDiagonal P (verts i) (verts (nextIdx len i)) F
  /-- Every facet of `P` contains at most one face diagonal of the cycle (`main.tex:988-989`). -/
  at_most_one_diag_per_facet : ∀ i j : Fin len, ∀ F : Set Vec3,
    IsFaceDiagonal P (verts i) (verts (nextIdx len i)) F →
    IsFaceDiagonal P (verts j) (verts (nextIdx len j)) F → i = j

/-- The vertex of `Γ` corresponding to step `(verts i, verts (nextIdx len i))`: the spherical
midpoint of the dual edge arc if the step is an edge of `P`, or the unique facet normal if it is a
face diagonal (`main.tex:943-946`). -/
public noncomputable def gammaVertex {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) : Vec3 :=
  @dite _ (IsEdge P (C.verts i) (C.verts (nextIdx C.len i))) (Classical.propDecidable _)
    (fun he ↦
      let h := isEdge_exists_two_facets C.isPolytope C.interior_nonempty he
      slerpMidpoint
        (facetNormal C.isPolytope C.interior_nonempty h.choose_spec.choose_spec.choose)
        (facetNormal C.isPolytope C.interior_nonempty
          h.choose_spec.choose_spec.choose_spec.choose))
    (fun he ↦
      let hdiag : ∃ F, IsFaceDiagonal P (C.verts i) (C.verts (nextIdx C.len i)) F :=
        (C.step_edge_or_diag i).resolve_left he
      facetNormal C.isPolytope C.interior_nonempty hdiag.choose_spec.isFacet)

/-- The closed geodesic arc of `Γ` inside `s(verts i)`, connecting `gammaVertex C (prevIdx i)` to
`gammaVertex C i`. -/
public noncomputable def gammaArc {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    Set Vec3 :=
  slerpArc (gammaVertex C (prevIdx C.len i)) (gammaVertex C i)

public theorem gammaArc_eq {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    gammaArc C i = slerpArc (gammaVertex C (prevIdx C.len i)) (gammaVertex C i) := by
  rfl

/-- The open geodesic arc of `Γ` inside `s(verts i)`. -/
public noncomputable def gammaOpenArc {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    Set Vec3 :=
  openSlerpArc (gammaVertex C (prevIdx C.len i)) (gammaVertex C i)

public theorem gammaOpenArc_eq {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    gammaOpenArc C i = openSlerpArc (gammaVertex C (prevIdx C.len i)) (gammaVertex C i) := by
  rfl

/-- The closed spherical polyline `Γ ⊆ 𝕊²` of `C` (`main.tex:943-946`). -/
public noncomputable def gammaCurve {P : Set Vec3} (C : SeparatorCycle P) : Set Vec3 :=
  ⋃ i : Fin C.len, gammaArc C i

public theorem mem_gammaCurve_iff {P : Set Vec3} {C : SeparatorCycle P} {x : Vec3} :
    x ∈ gammaCurve C ↔ ∃ i : Fin C.len, x ∈ gammaArc C i := by
  simp [gammaCurve]

public theorem gammaVertex_eq_slerpMidpoint_of_isEdge {P : Set Vec3} (C : SeparatorCycle P)
    (i : Fin C.len) (he : IsEdge P (C.verts i) (C.verts (nextIdx C.len i)))
    {F₁ F₂ : Set Vec3} (hF₁ : IsFacet P F₁) (hF₂ : IsFacet P F₂) (hne : F₁ ≠ F₂)
    (h1 : segment ℝ (C.verts i) (C.verts (nextIdx C.len i)) ⊆ F₁)
    (h2 : segment ℝ (C.verts i) (C.verts (nextIdx C.len i)) ⊆ F₂) :
    gammaVertex C i =
      slerpMidpoint (facetNormal C.isPolytope C.interior_nonempty hF₁)
        (facetNormal C.isPolytope C.interior_nonempty hF₂) := by
  classical
  simp only [gammaVertex, he, ↓reduceDIte]
  let h := isEdge_exists_two_facets C.isPolytope C.interior_nonempty he
  have huniq := h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
  have hF₁_eq : F₁ = h.choose ∨ F₁ = h.choose_spec.choose := huniq F₁ hF₁ h1
  have hF₂_eq : F₂ = h.choose ∨ F₂ = h.choose_spec.choose := huniq F₂ hF₂ h2
  rcases hF₁_eq with rfl | rfl <;> rcases hF₂_eq with rfl | rfl
  · exact absurd rfl hne
  · rfl
  · exact slerpMidpoint_symm _ _
  · exact absurd rfl hne

public theorem gammaVertex_eq_facetNormal_of_isFaceDiagonal {P : Set Vec3} (C : SeparatorCycle P)
    (i : Fin C.len) {F : Set Vec3}
    (hdiag : IsFaceDiagonal P (C.verts i) (C.verts (nextIdx C.len i)) F) :
    gammaVertex C i = facetNormal C.isPolytope C.interior_nonempty hdiag.isFacet := by
  classical
  have hnot : ¬ IsEdge P (C.verts i) (C.verts (nextIdx C.len i)) :=
    (isFaceDiagonal_iff.mp hdiag).2.2.2.2.2.2
  simp only [gammaVertex, hnot, ↓reduceDIte]
  let hex := (C.step_edge_or_diag i).resolve_left hnot
  have h1 := (sphericalImage_faceDiagonal_eq C.isPolytope C.interior_nonempty hex.choose_spec).1
  have h2 := (sphericalImage_faceDiagonal_eq C.isPolytope C.interior_nonempty hdiag).1
  exact Set.singleton_eq_singleton_iff.mp (h1.symm.trans h2)

public theorem gammaVertex_mem_sphericalImage_left {P : Set Vec3} (C : SeparatorCycle P)
    (i : Fin C.len) : gammaVertex C i ∈ sphericalImage P {C.verts i} := by
  rcases C.step_edge_or_diag i with he | ⟨F, hdiag⟩
  · obtain ⟨F₁, F₂, hF₁, hF₂, hn_ne, _, hsub1, hsub2, hinter, _, _, _⟩ :=
      isEdge_exists_two_facets C.isPolytope C.interior_nonempty he
    have hFne : F₁ ≠ F₂ := fun h ↦ by
      subst h; exact hn_ne rfl
    rw [gammaVertex_eq_slerpMidpoint_of_isEdge C i he hF₁ hF₂ hFne hsub1 hsub2]
    have hmem : slerpMidpoint (facetNormal C.isPolytope C.interior_nonempty hF₁)
        (facetNormal C.isPolytope C.interior_nonempty hF₂) ∈
        sphericalImage P {C.verts i} ∩ sphericalImage P {C.verts (nextIdx C.len i)} := by
      rw [hinter]
      exact openSlerpArc_subset_slerpArc _ _ (slerpMidpoint_mem_openSlerpArc _ _)
    exact hmem.1
  · rw [gammaVertex_eq_facetNormal_of_isFaceDiagonal C i hdiag]
    have hmem : facetNormal C.isPolytope C.interior_nonempty hdiag.isFacet ∈
        sphericalImage P {C.verts i} ∩ sphericalImage P {C.verts (nextIdx C.len i)} := by
      rw [(sphericalImage_faceDiagonal_eq C.isPolytope C.interior_nonempty hdiag).1]
      exact Set.mem_singleton _
    exact hmem.1

public theorem gammaVertex_mem_sphericalImage_right {P : Set Vec3} (C : SeparatorCycle P)
    (i : Fin C.len) : gammaVertex C i ∈ sphericalImage P {C.verts (nextIdx C.len i)} := by
  rcases C.step_edge_or_diag i with he | ⟨F, hdiag⟩
  · obtain ⟨F₁, F₂, hF₁, hF₂, hn_ne, _, hsub1, hsub2, hinter, _, _, _⟩ :=
      isEdge_exists_two_facets C.isPolytope C.interior_nonempty he
    have hFne : F₁ ≠ F₂ := fun h ↦ by subst h; exact hn_ne rfl
    rw [gammaVertex_eq_slerpMidpoint_of_isEdge C i he hF₁ hF₂ hFne hsub1 hsub2]
    have hmem : slerpMidpoint (facetNormal C.isPolytope C.interior_nonempty hF₁)
        (facetNormal C.isPolytope C.interior_nonempty hF₂) ∈
        sphericalImage P {C.verts i} ∩ sphericalImage P {C.verts (nextIdx C.len i)} := by
      rw [hinter]
      exact openSlerpArc_subset_slerpArc _ _ (slerpMidpoint_mem_openSlerpArc _ _)
    exact hmem.2
  · rw [gammaVertex_eq_facetNormal_of_isFaceDiagonal C i hdiag]
    have hmem : facetNormal C.isPolytope C.interior_nonempty hdiag.isFacet ∈
        sphericalImage P {C.verts i} ∩ sphericalImage P {C.verts (nextIdx C.len i)} := by
      rw [(sphericalImage_faceDiagonal_eq C.isPolytope C.interior_nonempty hdiag).1]
      exact Set.mem_singleton _
    exact hmem.2

public theorem gammaVertex_mem_unitSphere {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    gammaVertex C i ∈ unitSphere 3 :=
  sphericalImage_subset_unitSphere P _ (gammaVertex_mem_sphericalImage_left C i)

public theorem supportFace_gammaVertex_of_isEdge {P : Set Vec3} (C : SeparatorCycle P)
    (i : Fin C.len) (he : IsEdge P (C.verts i) (C.verts (nextIdx C.len i))) :
    supportFace P (gammaVertex C i) = segment ℝ (C.verts i) (C.verts (nextIdx C.len i)) := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hn_ne, _, hsub1, hsub2, _, _, hopen, _⟩ :=
    isEdge_exists_two_facets C.isPolytope C.interior_nonempty he
  have hFne : F₁ ≠ F₂ := fun h ↦ by subst h; exact hn_ne rfl
  rw [gammaVertex_eq_slerpMidpoint_of_isEdge C i he hF₁ hF₂ hFne hsub1 hsub2]
  exact hopen _ (slerpMidpoint_mem_openSlerpArc _ _)

public theorem supportFace_gammaVertex_of_isFaceDiagonal {P : Set Vec3} (C : SeparatorCycle P)
    (i : Fin C.len) {F : Set Vec3}
    (hdiag : IsFaceDiagonal P (C.verts i) (C.verts (nextIdx C.len i)) F) :
    supportFace P (gammaVertex C i) = F := by
  rw [gammaVertex_eq_facetNormal_of_isFaceDiagonal C i hdiag]
  exact supportFace_facetNormal C.isPolytope C.interior_nonempty hdiag.isFacet

public theorem vertex_mem_segment_eq_endpoints {P : Set Vec3} {u v w : Vec3}
    (hu : u ∈ P) (hv : v ∈ P) (hwV : IsVertex P w) (hw : w ∈ segment ℝ u v) :
    w = u ∨ w = v := by
  by_contra h
  push Not at h
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hw
  have ha_pos : 0 < a := by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · exfalso; rw [zero_add] at hab; rw [hab, zero_smul, one_smul, zero_add] at hcomb
      exact h.2 hcomb.symm
    · exact hlt
  have hb_pos : 0 < b := by
    rcases eq_or_lt_of_le hb with rfl | hlt
    · exfalso; rw [add_zero] at hab; rw [hab, one_smul, zero_smul, add_zero] at hcomb
      exact h.1 hcomb.symm
    · exact hlt
  have hopen : w ∈ openSegment ℝ u v := ⟨a, b, ha_pos, hb_pos, hab, hcomb⟩
  exact h.1 ((isVertex_iff.mp hwV).2 hu hv hopen).symm

private lemma pair_eq_of_segment_eq {P : Set Vec3} {u₁ v₁ u₂ v₂ : Vec3}
    (hu₁ : IsVertex P u₁) (hv₁ : IsVertex P v₁) (hu₂ : IsVertex P u₂) (hv₂ : IsVertex P v₂)
    (hseg : segment ℝ u₁ v₁ = segment ℝ u₂ v₂) :
    ({u₁, v₁} : Set Vec3) = {u₂, v₂} := by
  have h1 : u₁ = u₂ ∨ u₁ = v₂ :=
    vertex_mem_segment_eq_endpoints hu₂.mem hv₂.mem hu₁ (hseg ▸ left_mem_segment ℝ u₁ v₁)
  have h2 : v₁ = u₂ ∨ v₁ = v₂ :=
    vertex_mem_segment_eq_endpoints hu₂.mem hv₂.mem hv₁ (hseg ▸ right_mem_segment ℝ u₁ v₁)
  have h3 : u₂ = u₁ ∨ u₂ = v₁ :=
    vertex_mem_segment_eq_endpoints hu₁.mem hv₁.mem hu₂ (hseg.symm ▸ left_mem_segment ℝ u₂ v₂)
  have h4 : v₂ = u₁ ∨ v₂ = v₁ :=
    vertex_mem_segment_eq_endpoints hu₁.mem hv₁.mem hv₂ (hseg.symm ▸ right_mem_segment ℝ u₂ v₂)
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | rfl)
    · exact h1
    · exact h2
  · rintro (rfl | rfl)
    · exact h3
    · exact h4

public theorem finrank_vectorSpan_segment_le_one_sep (u v : Vec3) :
    Module.finrank ℝ (vectorSpan ℝ (segment ℝ u v)) ≤ 1 := by
  have hsub : vectorSpan ℝ (segment ℝ u v) ≤ Submodule.span ℝ {v - u} := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨a₁, b₁, _, _, hab₁, rfl⟩ := hx
    obtain ⟨a₂, b₂, _, _, hab₂, rfl⟩ := hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨b₁ - b₂, ?_⟩
    have ha₁ : a₁ = 1 - b₁ := by linarith
    have ha₂ : a₂ = 1 - b₂ := by linarith
    rw [ha₁, ha₂]
    simp only [vsub_eq_sub, sub_smul, one_smul, smul_sub]
    abel
  calc Module.finrank ℝ (vectorSpan ℝ (segment ℝ u v))
      ≤ Module.finrank ℝ (Submodule.span ℝ {v - u}) := Submodule.finrank_mono hsub
    _ ≤ 1 := by
        by_cases h0 : v - u = 0
        · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
        · rw [finrank_span_singleton h0]

/-- Distinct steps of a separator cycle produce distinct vertices of `Γ` (`main.tex:983-990`). -/
public theorem gammaVertex_injective {P : Set Vec3} (C : SeparatorCycle P) :
    Function.Injective (gammaVertex C) := by
  intro i j hij
  rcases C.step_edge_or_diag i with hei | ⟨Fi, hdi⟩ <;>
    rcases C.step_edge_or_diag j with hej | ⟨Fj, hdj⟩
  · have hsf : segment ℝ (C.verts i) (C.verts (nextIdx C.len i)) =
        segment ℝ (C.verts j) (C.verts (nextIdx C.len j)) := by
      rw [← supportFace_gammaVertex_of_isEdge C i hei, hij,
        supportFace_gammaVertex_of_isEdge C j hej]
    have hpair := pair_eq_of_segment_eq (C.isVertex i) (C.isVertex _) (C.isVertex j)
      (C.isVertex _) hsf
    have hi_mem : C.verts i ∈ ({C.verts j, C.verts (nextIdx C.len j)} : Set Vec3) := by
      rw [← hpair]; exact Set.mem_insert _ _
    have hni_mem : C.verts (nextIdx C.len i) ∈
        ({C.verts j, C.verts (nextIdx C.len j)} : Set Vec3) := by
      rw [← hpair]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi_mem hni_mem
    rcases hi_mem with h1 | h1
    · exact C.verts_injective h1
    · have hi_eq : i = nextIdx C.len j := C.verts_injective h1
      rcases hni_mem with h2 | h2
      · have hni_eq : nextIdx C.len i = j := C.verts_injective h2
        exfalso
        have hbad : nextIdx C.len i = prevIdx C.len i := by
          rw [hni_eq, hi_eq, prevIdx_nextIdx]
        exact nextIdx_ne_prevIdx C.three_le_len i hbad
      · exfalso
        have : nextIdx C.len i = i := (C.verts_injective h2).trans hi_eq.symm
        exact nextIdx_ne_self (by have := C.three_le_len; omega) i this
  · exfalso
    have hsf : segment ℝ (C.verts i) (C.verts (nextIdx C.len i)) = Fj := by
      rw [← supportFace_gammaVertex_of_isEdge C i hei, hij,
        supportFace_gammaVertex_of_isFaceDiagonal C j hdj]
    have h1 := finrank_vectorSpan_segment_le_one_sep (C.verts i) (C.verts (nextIdx C.len i))
    rw [hsf, hdj.isFacet.finrank_eq_two] at h1
    omega
  · exfalso
    have hsf : Fi = segment ℝ (C.verts j) (C.verts (nextIdx C.len j)) := by
      rw [← supportFace_gammaVertex_of_isFaceDiagonal C i hdi, hij,
        supportFace_gammaVertex_of_isEdge C j hej]
    have h1 := finrank_vectorSpan_segment_le_one_sep (C.verts j) (C.verts (nextIdx C.len j))
    rw [← hsf, hdi.isFacet.finrank_eq_two] at h1
    omega
  · have hsf : Fi = Fj := by
      rw [← supportFace_gammaVertex_of_isFaceDiagonal C i hdi, hij,
        supportFace_gammaVertex_of_isFaceDiagonal C j hdj]
    subst hsf
    exact C.at_most_one_diag_per_facet i j Fi hdi hdj

public theorem gammaVertex_add_ne_zero {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    gammaVertex C (prevIdx C.len i) + gammaVertex C i ≠ 0 := by
  have hconv := sphericalImage_vertex_sphericallyConvex C.interior_nonempty (C.verts i)
  have h1 : gammaVertex C (prevIdx C.len i) ∈ sphericalImage P {C.verts i} := by
    have := gammaVertex_mem_sphericalImage_right C (prevIdx C.len i)
    rwa [nextIdx_prevIdx] at this
  have h2 : gammaVertex C i ∈ sphericalImage P {C.verts i} :=
    gammaVertex_mem_sphericalImage_left C i
  exact ((isSphericallyConvex_iff.mp hconv).2 _ h1 _ h2).1

public theorem gammaArc_subset_vertex {P : Set Vec3} (C : SeparatorCycle P) (i : Fin C.len) :
    gammaArc C i ⊆ sphericalImage P {C.verts i} := by
  have hconv := sphericalImage_vertex_sphericallyConvex C.interior_nonempty (C.verts i)
  have h1 : gammaVertex C (prevIdx C.len i) ∈ sphericalImage P {C.verts i} := by
    have := gammaVertex_mem_sphericalImage_right C (prevIdx C.len i)
    rwa [nextIdx_prevIdx] at this
  have h2 : gammaVertex C i ∈ sphericalImage P {C.verts i} :=
    gammaVertex_mem_sphericalImage_left C i
  exact ((isSphericallyConvex_iff.mp hconv).2 _ h1 _ h2).2

public theorem gammaCurve_subset_unitSphere {P : Set Vec3} (C : SeparatorCycle P) :
    gammaCurve C ⊆ unitSphere 3 := by
  rintro x hx
  obtain ⟨i, hi⟩ := mem_gammaCurve_iff.mp hx
  exact sphericalImage_subset_unitSphere P _ (gammaArc_subset_vertex C i hi)

/-! ### Linear independence on `𝕊²`, arc injectivity, and disjointness of `gammaArc`s -/

private lemma unitSphere_linIndep_of_ne_and_nonantipodal {u w : Vec3}
    (hu : u ∈ unitSphere 3) (hw : w ∈ unitSphere 3) (hne : u ≠ w) (hanti : u + w ≠ 0)
    {a b : ℝ} (h0 : a • u + b • w = 0) : a = 0 ∧ b = 0 := by
  rw [mem_unitSphere_iff] at hu hw
  by_cases ha : a = 0
  · subst ha
    simp only [zero_smul, zero_add] at h0
    rcases smul_eq_zero.mp h0 with hb | hw0
    · exact ⟨rfl, hb⟩
    · exfalso; rw [hw0, norm_zero] at hw; norm_num at hw
  · exfalso
    have heq : a • u = -(b • w) := eq_neg_of_add_eq_zero_left h0
    have hnorm : ‖a • u‖ = ‖-(b • w)‖ := congrArg norm heq
    rw [norm_neg, norm_smul, norm_smul, hu, hw, mul_one, mul_one, Real.norm_eq_abs,
      Real.norm_eq_abs] at hnorm
    rcases abs_eq_abs.mp hnorm with hab | hab
    · have hsum : a • (u + w) = 0 := by rw [smul_add, hab]; rw [hab] at h0; exact h0
      exact hanti ((smul_eq_zero.mp hsum).resolve_left ha)
    · have hdiff : a • (u - w) = 0 := by
        rw [smul_sub, sub_eq_add_neg, ← neg_smul, hab, neg_neg]; rw [hab] at h0; exact h0
      exact hne (sub_eq_zero.mp ((smul_eq_zero.mp hdiff).resolve_left ha))

private lemma slerpPoint_injOn_Icc {u w : Vec3} (hu : u ∈ unitSphere 3) (hw : w ∈ unitSphere 3)
    (hne : u ≠ w) (hanti : u + w ≠ 0) : Set.InjOn (slerpPoint u w) (Set.Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  have hcs_ne : (1 - s) • u + s • w ≠ 0 := chord_ne_zero_of_nonantipodal hu hw hanti hs.1 hs.2
  have hct_ne : (1 - t) • u + t • w ≠ 0 := chord_ne_zero_of_nonantipodal hu hw hanti ht.1 ht.2
  set cs : ℝ := ‖(1 - s) • u + s • w‖
  set ct : ℝ := ‖(1 - t) • u + t • w‖
  have hcs_pos : 0 < cs := norm_pos_iff.mpr hcs_ne
  have hct_pos : 0 < ct := norm_pos_iff.mpr hct_ne
  have hvec : (1 - s) • u + s • w = (cs / ct) • ((1 - t) • u + t • w) := by
    have h1 : cs • slerpPoint u w s = (1 - s) • u + s • w := by
      simp only [slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul, smul_smul]
      rw [mul_inv_cancel₀ hcs_pos.ne', one_smul]
    have h2 : ct • slerpPoint u w t = (1 - t) • u + t • w := by
      simp only [slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul, smul_smul]
      rw [mul_inv_cancel₀ hct_pos.ne', one_smul]
    rw [← h1, hst, ← h2, smul_smul, div_mul_cancel₀ _ hct_pos.ne']
  set r : ℝ := cs / ct
  have hzero : ((1 - s) - r * (1 - t)) • u + (s - r * t) • w = 0 := by
    have h3 : ((1 - s) • u + s • w) - r • ((1 - t) • u + t • w) = 0 := sub_eq_zero.mpr hvec
    rw [smul_add, smul_smul, smul_smul] at h3
    convert h3 using 1
    rw [sub_smul (1 - s) (r * (1 - t)), sub_smul s (r * t)]; abel
  have ⟨h1, h2⟩ := unitSphere_linIndep_of_ne_and_nonantipodal hu hw hne hanti hzero
  have hr : r = 1 := by linarith
  rw [hr, one_mul] at h2
  linarith

private lemma openSlerpArc_half_disjoint {n₁ n₂ : Vec3} (hn₁ : n₁ ∈ unitSphere 3)
    (hn₂ : n₂ ∈ unitSphere 3) (hne : n₁ ≠ n₂) (hanti : n₁ + n₂ ≠ 0) :
    Disjoint (openSlerpArc n₁ (slerpMidpoint n₁ n₂))
      (openSlerpArc (slerpMidpoint n₁ n₂) n₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  set m := slerpMidpoint n₁ n₂
  have hm_eq : m = normalizeVec (n₁ + n₂) := slerpMidpoint_eq_normalize_add n₁ n₂
  have hsum_ne : n₁ + n₂ ≠ 0 := hanti
  have hc_pos : 0 < ‖n₁ + n₂‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hsum_ne)
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := mem_openSlerpArc_iff.mp hx1
  obtain ⟨t, ⟨ht0, ht1⟩, hst⟩ := mem_openSlerpArc_iff.mp hx2
  have hm_unit : m ∈ unitSphere 3 := hm_eq ▸ normalizeVec_mem_unitSphere hsum_ne
  have hm_ne_n₁ : n₁ + m ≠ 0 := by
    intro h0
    rw [hm_eq, normalizeVec_eq_inv_norm_smul] at h0
    have h1 : (1 + ‖n₁ + n₂‖⁻¹) • n₁ + ‖n₁ + n₂‖⁻¹ • n₂ = 0 := by
      rw [add_smul, one_smul, add_assoc, ← smul_add]; exact h0
    have ⟨_, hb⟩ := unitSphere_linIndep_of_ne_and_nonantipodal hn₁ hn₂ hne hanti h1
    exact hc_pos.ne' hb
  have hm_ne_n₂ : m + n₂ ≠ 0 := by
    intro h0
    rw [hm_eq, normalizeVec_eq_inv_norm_smul] at h0
    have h1 : ‖n₁ + n₂‖⁻¹ • n₁ + (‖n₁ + n₂‖⁻¹ + 1) • n₂ = 0 := by
      rw [add_smul, one_smul, ← add_assoc, ← smul_add]; exact h0
    have ⟨ha, _⟩ := unitSphere_linIndep_of_ne_and_nonantipodal hn₁ hn₂ hne hanti h1
    exact hc_pos.ne' ha
  have hcs_pos : 0 < ‖(1 - s) • n₁ + s • m‖ :=
    norm_pos_iff.mpr (chord_ne_zero_of_nonantipodal hn₁ hm_unit hm_ne_n₁ hs0.le hs1.le)
  have hct_pos : 0 < ‖(1 - t) • m + t • n₂‖ :=
    norm_pos_iff.mpr (chord_ne_zero_of_nonantipodal hm_unit hn₂ hm_ne_n₂ ht0.le ht1.le)
  set r : ℝ := ‖(1 - s) • n₁ + s • m‖ / ‖(1 - t) • m + t • n₂‖
  have hr_pos : 0 < r := div_pos hcs_pos hct_pos
  have hvec : (1 - s) • n₁ + s • m = r • ((1 - t) • m + t • n₂) := by
    have h1 : ‖(1 - s) • n₁ + s • m‖ • slerpPoint n₁ m s = (1 - s) • n₁ + s • m := by
      simp only [slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul, smul_smul]
      rw [mul_inv_cancel₀ hcs_pos.ne', one_smul]
    have h2 : ‖(1 - t) • m + t • n₂‖ • slerpPoint m n₂ t = (1 - t) • m + t • n₂ := by
      simp only [slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul, smul_smul]
      rw [mul_inv_cancel₀ hct_pos.ne', one_smul]
    rw [← h1, ← hst, ← h2, smul_smul, div_mul_cancel₀ _ hct_pos.ne']
  have hexp : ((1 - s + s * ‖n₁ + n₂‖⁻¹) - r * ((1 - t) * ‖n₁ + n₂‖⁻¹)) • n₁ +
      (s * ‖n₁ + n₂‖⁻¹ - r * ((1 - t) * ‖n₁ + n₂‖⁻¹ + t)) • n₂ = 0 := by
    have hl : (1 - s) • n₁ + s • m =
        (1 - s + s * ‖n₁ + n₂‖⁻¹) • n₁ + (s * ‖n₁ + n₂‖⁻¹) • n₂ := by
      rw [hm_eq, normalizeVec_eq_inv_norm_smul, smul_smul, smul_add, ← add_assoc, ← add_smul]
    have hrr : r • ((1 - t) • m + t • n₂) =
        (r * ((1 - t) * ‖n₁ + n₂‖⁻¹)) • n₁ + (r * ((1 - t) * ‖n₁ + n₂‖⁻¹ + t)) • n₂ := by
      rw [hm_eq, normalizeVec_eq_inv_norm_smul, smul_add, smul_smul, smul_smul, smul_smul,
        smul_add, add_assoc, ← add_smul]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hzero : ((1 - s) • n₁ + s • m) - r • ((1 - t) • m + t • n₂) = 0 := sub_eq_zero.mpr hvec
    rw [hl, hrr] at hzero
    convert hzero using 1
    rw [sub_smul, sub_smul]; abel
  have ⟨h1, h2⟩ := unitSphere_linIndep_of_ne_and_nonantipodal hn₁ hn₂ hne hanti hexp
  have hdiff : 1 - s = -(r * t) := by linarith
  have hpos1 : 0 < 1 - s := by linarith
  have hpos2 : 0 < r * t := mul_pos hr_pos ht0
  linarith

private lemma eq_segment_of_finrank_eq_one' {P G : Set Vec3}
    (hG : Cslib.Polyhedra.IsPolytopeFace P G)
    {u v : Vec3} (huv : u ≠ v) (huV : IsVertex P u) (hvV : IsVertex P v)
    (huG : u ∈ G) (hvG : v ∈ G) (hdim : Module.finrank ℝ (vectorSpan ℝ G) = 1) :
    G = segment ℝ u v := by
  apply Set.Subset.antisymm
  · intro x hxG
    have hvu_mem : v - u ∈ vectorSpan ℝ G := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hvG huG
    have hvu_ne : (⟨v - u, hvu_mem⟩ : vectorSpan ℝ G) ≠ 0 := fun h0 ↦
      huv (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
    have hspan_top : Submodule.span ℝ {(⟨v - u, hvu_mem⟩ : vectorSpan ℝ G)} = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hvu_ne, hdim]
    have hxu_mem : x - u ∈ vectorSpan ℝ G := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hxG huG
    have hmem : (⟨x - u, hxu_mem⟩ : vectorSpan ℝ G) ∈
        Submodule.span ℝ {(⟨v - u, hvu_mem⟩ : vectorSpan ℝ G)} := by
      rw [hspan_top]; trivial
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
    have hsub : x - u = t • (v - u) := (congrArg Subtype.val ht).symm
    have hxt : x = (1 - t) • u + t • v := by
      have h1 : x = t • (v - u) + u := sub_eq_iff_eq_add.mp hsub
      rw [h1, smul_sub, sub_smul, one_smul]; abel
    have ht0 : 0 ≤ t := by
      by_contra hlt; push Not at hlt
      have h1mt : 0 < 1 - t := by linarith
      have hnt : 0 < -t := by linarith
      have hu_open : u ∈ openSegment ℝ x v := by
        refine ⟨1 / (1 - t), -t / (1 - t), by positivity, by positivity, ?_, ?_⟩
        · field_simp; ring
        · rw [hxt, smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
          have c1 : (1 / (1 - t)) * (1 - t) = 1 := by field_simp
          have c2 : (1 / (1 - t)) * t + -t / (1 - t) = 0 := by field_simp; ring
          rw [c1, c2, one_smul, zero_smul, add_zero]
      have hux : x = u := (isVertex_iff.mp huV).2 (hG.subset hxG) hvV.mem hu_open
      have ht0' : t • (v - u) = 0 := by rw [← hsub, hux, sub_self]
      rcases smul_eq_zero.mp ht0' with htzero | hvu0
      · linarith
      · exact huv (sub_eq_zero.mp hvu0).symm
    have ht1 : t ≤ 1 := by
      by_contra hgt; push Not at hgt
      have htpos : 0 < t := by linarith
      have htm1 : 0 < t - 1 := by linarith
      have hv_open : v ∈ openSegment ℝ u x := by
        refine ⟨(t - 1) / t, 1 / t, by positivity, by positivity, ?_, ?_⟩
        · field_simp; ring
        · rw [hxt, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
          have c1 : (t - 1) / t + (1 / t) * (1 - t) = 0 := by field_simp; ring
          have c2 : (1 / t) * t = 1 := by field_simp
          rw [c1, c2, zero_smul, zero_add, one_smul]
      exact huv ((isVertex_iff.mp hvV).2 huV.mem (hG.subset hxG) hv_open)
    exact ⟨1 - t, t, by linarith, ht0, by ring, hxt.symm⟩
  · exact hG.convex.segment_subset huG hvG

private lemma supportFace_finrank_le_two {P : Set Vec3} (hP : Cslib.Polyhedra.IsPolytope P)
    (hInt : (interior P).Nonempty) {w : Vec3} (hw : w ∈ unitSphere 3)
    (hne : (supportFace P w).Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (supportFace P w)) ≤ 2 := by
  have hle3 : Module.finrank ℝ (vectorSpan ℝ (supportFace P w)) ≤ 3 :=
    (Submodule.finrank_le (vectorSpan ℝ (supportFace P w))).trans_eq finrank_vec3
  by_contra hgt
  have h3 : Module.finrank ℝ (vectorSpan ℝ (supportFace P w)) = 3 := by omega
  have htop : vectorSpan ℝ (supportFace P w) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (h3.trans finrank_vec3.symm)
  obtain ⟨p, hp⟩ := hne
  have has : affineSpan ℝ (supportFace P w) = ⊤ := by
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨p, subset_affineSpan ℝ _ hp, trivial⟩
    rw [direction_affineSpan, htop, AffineSubspace.direction_top]
  have hface := supportFace_isPolytopeFace hP w
  have heqP : supportFace P w = P := by
    rw [← hface.inter_affineSpan_eq hP ⟨p, hp⟩, has, AffineSubspace.top_coe, Set.inter_univ]
  obtain ⟨o, ho⟩ := hInt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp ho)
  have hpos := inner_sub_interior_pos hr hball
    (isSupportNormal_iff.mpr ⟨hw, (mem_supportFace_iff.mp hp).2⟩)
  have ho_sf : o ∈ supportFace P w := heqP.symm ▸ interior_subset ho
  have hle := (mem_supportFace_iff.mp ho_sf).2 p (mem_supportFace_iff.mp hp).1
  rw [inner_sub_right] at hpos
  linarith

/-- If an open spherical arc `openSlerpArc p q` with `p, q ∈ s(v)` contains a point `x` supporting
another point `y ∈ P`, then both endpoints `p, q` also support `y`. -/
public theorem endpoints_support_of_openSlerpArc_mem {P : Set Vec3} {v y p q x : Vec3}
    (hp : p ∈ sphericalImage P {v}) (hq : q ∈ sphericalImage P {v})
    (hanti : p + q ≠ 0) (hx : x ∈ openSlerpArc p q) (hxy : ⟪x, y⟫ = ⟪x, v⟫) (hyP : y ∈ P) :
    ⟪p, y⟫ = ⟪p, v⟫ ∧ ⟪q, y⟫ = ⟪q, v⟫ := by
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_openSlerpArc_iff.mp hx
  have hp' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hp)
  have hq' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hq)
  have hch_ne : (1 - t) • p + t • q ≠ 0 :=
    chord_ne_zero_of_nonantipodal hp'.1 hq'.1 hanti ht0.le ht1.le
  have hnorm_pos : 0 < ‖(1 - t) • p + t • q‖ := norm_pos_iff.mpr hch_ne
  have hcomb : ⟪(1 - t) • p + t • q, y⟫ = ⟪(1 - t) • p + t • q, v⟫ := by
    simp only [slerpPoint_eq_normalizeVec, normalizeVec_eq_inv_norm_smul,
      real_inner_smul_left] at hxy
    exact mul_left_cancel₀ (inv_ne_zero hnorm_pos.ne') hxy
  rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left] at hcomb
  have hpy : ⟪p, y⟫ ≤ ⟪p, v⟫ := hp'.2 y hyP
  have hqy : ⟪q, y⟫ ≤ ⟪q, v⟫ := hq'.2 y hyP
  have h1mt : 0 < 1 - t := by linarith
  constructor
  · by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hpy hne) h1mt
    have hle := mul_le_mul_of_nonneg_left hqy ht0.le
    linarith
  · by_contra hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hqy hne) ht0
    have hle := mul_le_mul_of_nonneg_left hpy h1mt.le
    linarith

/-- Any two distinct arcs `gammaArc C i` and `gammaArc C j` (`i ≠ j`) intersect only at their
unique shared endpoint when `i` and `j` are adjacent in the cycle. -/
public theorem gammaArc_inter_eq {P : Set Vec3} (C : SeparatorCycle P) {i j : Fin C.len}
    (hij : i ≠ j) {x : Vec3} (hxi : x ∈ gammaArc C i) (hxj : x ∈ gammaArc C j) :
    (j = nextIdx C.len i ∧ x = gammaVertex C i) ∨
      (i = nextIdx C.len j ∧ x = gammaVertex C j) := by
  have hx_si : x ∈ sphericalImage P {C.verts i} := gammaArc_subset_vertex C i hxi
  have hx_sj : x ∈ sphericalImage P {C.verts j} := gammaArc_subset_vertex C j hxj
  have hx_unit : x ∈ unitSphere 3 := sphericalImage_subset_unitSphere P _ hx_si
  have hvi_sf : C.verts i ∈ supportFace P x :=
    mem_supportFace_iff.mpr
      ⟨(C.isVertex i).mem, (isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hx_si)).2⟩
  have hvj_sf : C.verts j ∈ supportFace P x :=
    mem_supportFace_iff.mpr
      ⟨(C.isVertex j).mem, (isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hx_sj)).2⟩
  have hv_ne : C.verts i ≠ C.verts j := fun h ↦ hij (C.verts_injective h)
  have hle2 := supportFace_finrank_le_two C.isPolytope C.interior_nonempty hx_unit
    ⟨C.verts i, hvi_sf⟩
  have hge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (supportFace P x)) := by
    have hsub_mem : C.verts j - C.verts i ∈ vectorSpan ℝ (supportFace P x) := by
      simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hvj_sf hvi_sf
    have hsub_ne : (⟨C.verts j - C.verts i, hsub_mem⟩ : vectorSpan ℝ (supportFace P x)) ≠ 0 :=
      fun h0 ↦ hv_ne (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
    have h1 := finrank_span_singleton (K := ℝ) hsub_ne
    have hle := Submodule.finrank_le
      (Submodule.span ℝ {(⟨C.verts j - C.verts i, hsub_mem⟩ : vectorSpan ℝ (supportFace P x))})
    omega
  -- Helper: match two endpoints from `gammaArc C i` and `gammaArc C j`.
  have hmatch_ends : ∀ (a b : Fin C.len),
      (a = prevIdx C.len i ∨ a = i) → (b = prevIdx C.len j ∨ b = j) →
      gammaVertex C a = gammaVertex C b →
      (j = nextIdx C.len i ∧ gammaVertex C a = gammaVertex C i) ∨
        (i = nextIdx C.len j ∧ gammaVertex C a = gammaVertex C j) := by
    intro a b ha hb hab
    have hEq : a = b := gammaVertex_injective C hab
    subst hEq
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact absurd (prevIdx_injective C.len h) hij
    · right; refine ⟨?_, by rw [h]⟩; rw [← h, nextIdx_prevIdx]
    · left; refine ⟨?_, rfl⟩; rw [h, nextIdx_prevIdx]
    · exact absurd h hij
  -- Helper: decompose `x ∈ gammaArc C k` into endpoint or open arc.
  have hsplit : ∀ k : Fin C.len, x ∈ gammaArc C k →
      x = gammaVertex C (prevIdx C.len k) ∨ x = gammaVertex C k ∨ x ∈ gammaOpenArc C k := by
    intro k hxk
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := mem_slerpArc_iff.mp hxk
    by_cases h0 : t = 0
    · left; rw [h0, slerpPoint_zero (gammaVertex_mem_unitSphere C _)]
    · by_cases h1 : t = 1
      · right; left; rw [h1, slerpPoint_one (gammaVertex_mem_unitSphere C _)]
      · right; right
        exact mem_openSlerpArc_iff.mpr
          ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, rfl⟩
  by_cases hdim2 : Module.finrank ℝ (vectorSpan ℝ (supportFace P x)) = 2
  · -- Case 1: `supportFace P x` is a 2D facet `F`, so `x = facetNormal F` avoids open arcs.
    have hF : IsFacet P (supportFace P x) :=
      isFacet_iff.mpr ⟨supportFace_isPolytopeFace C.isPolytope x, ⟨C.verts i, hvi_sf⟩, hdim2⟩
    have hnot_open : ∀ k : Fin C.len, C.verts k ∈ supportFace P x → x ∉ gammaOpenArc C k := by
      intro k hvk hxopen
      have hpk_s : gammaVertex C (prevIdx C.len k) ∈ sphericalImage P {C.verts k} := by
        have := gammaVertex_mem_sphericalImage_right C (prevIdx C.len k)
        rwa [nextIdx_prevIdx] at this
      have hqk_s : gammaVertex C k ∈ sphericalImage P {C.verts k} :=
        gammaVertex_mem_sphericalImage_left C k
      have hsub_p : supportFace P x ⊆ supportFace P (gammaVertex C (prevIdx C.len k)) := by
        intro y hy
        have hxy : ⟪x, y⟫ = ⟪x, C.verts k⟫ :=
          le_antisymm ((mem_supportFace_iff.mp hvk).2 y (mem_supportFace_iff.mp hy).1)
            ((mem_supportFace_iff.mp hy).2 (C.verts k) (mem_supportFace_iff.mp hvk).1)
        have hpy := (endpoints_support_of_openSlerpArc_mem hpk_s hqk_s
          (gammaVertex_add_ne_zero C k) hxopen hxy (mem_supportFace_iff.mp hy).1).1
        have hpk' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hpk_s)
        exact mem_supportFace_iff.mpr
          ⟨(mem_supportFace_iff.mp hy).1, fun z hz ↦ (hpk'.2 z hz).trans_eq hpy.symm⟩
      have hsub_q : supportFace P x ⊆ supportFace P (gammaVertex C k) := by
        intro y hy
        have hxy : ⟪x, y⟫ = ⟪x, C.verts k⟫ :=
          le_antisymm ((mem_supportFace_iff.mp hvk).2 y (mem_supportFace_iff.mp hy).1)
            ((mem_supportFace_iff.mp hy).2 (C.verts k) (mem_supportFace_iff.mp hvk).1)
        have hqy := (endpoints_support_of_openSlerpArc_mem hpk_s hqk_s
          (gammaVertex_add_ne_zero C k) hxopen hxy (mem_supportFace_iff.mp hy).1).2
        have hqk' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hqk_s)
        exact mem_supportFace_iff.mpr
          ⟨(mem_supportFace_iff.mp hy).1, fun z hz ↦ (hqk'.2 z hz).trans_eq hqy.symm⟩
      have hp_eq := eq_facetNormal_of_subset_supportFace C.isPolytope C.interior_nonempty hF
        (gammaVertex_mem_unitSphere C _) hsub_p
      have hq_eq := eq_facetNormal_of_subset_supportFace C.isPolytope C.interior_nonempty hF
        (gammaVertex_mem_unitSphere C _) hsub_q
      exact prevIdx_ne_self (by have := C.three_le_len; omega) k
        (gammaVertex_injective C (hp_eq.trans hq_eq.symm))
    have hsi := (hsplit i hxi).imp_right fun h ↦ h.resolve_right (hnot_open i hvi_sf)
    have hsj := (hsplit j hxj).imp_right fun h ↦ h.resolve_right (hnot_open j hvj_sf)
    rcases hsi with h1 | h1 <;> rcases hsj with h2 | h2
    · exact h1 ▸ hmatch_ends (prevIdx C.len i) (prevIdx C.len j) (Or.inl rfl) (Or.inl rfl)
        (h1.symm.trans h2)
    · exact h1 ▸ hmatch_ends (prevIdx C.len i) j (Or.inl rfl) (Or.inr rfl) (h1.symm.trans h2)
    · exact h1 ▸ hmatch_ends i (prevIdx C.len j) (Or.inr rfl) (Or.inl rfl) (h1.symm.trans h2)
    · exact h1 ▸ hmatch_ends i j (Or.inr rfl) (Or.inr rfl) (h1.symm.trans h2)
  · -- Case 2: `supportFace P x` has dimension 1, hence equals `segment ℝ (C.verts i) (C.verts j)`.
    have hdim1 : Module.finrank ℝ (vectorSpan ℝ (supportFace P x)) = 1 := by omega
    have hsf_seg : supportFace P x = segment ℝ (C.verts i) (C.verts j) :=
      eq_segment_of_finrank_eq_one' (supportFace_isPolytopeFace C.isPolytope x) hv_ne
        (C.isVertex i) (C.isVertex j) hvi_sf hvj_sf hdim1
    have hedge : IsEdge P (C.verts i) (C.verts j) :=
      isEdge_iff.mpr ⟨hv_ne, C.isVertex i, C.isVertex j,
        hsf_seg ▸ supportFace_isPolytopeFace C.isPolytope x⟩
    obtain ⟨F₁, F₂, hF₁, hF₂, hn_ne, hn_anti, hsub1, hsub2, hinter, _, hopen_sf, huniq_F⟩ :=
      isEdge_exists_two_facets C.isPolytope C.interior_nonempty hedge
    set n₁ := facetNormal C.isPolytope C.interior_nonempty hF₁
    set n₂ := facetNormal C.isPolytope C.interior_nonempty hF₂
    have hn₁_unit : n₁ ∈ unitSphere 3 :=
      facetNormal_mem_unitSphere C.isPolytope C.interior_nonempty hF₁
    have hn₂_unit : n₂ ∈ unitSphere 3 :=
      facetNormal_mem_unitSphere C.isPolytope C.interior_nonempty hF₂
    have hFne : F₁ ≠ F₂ := fun h ↦ by subst h; exact hn_ne rfl
    have hx_open : x ∈ openSlerpArc n₁ n₂ := by
      have hx_arc : x ∈ slerpArc n₁ n₂ := hinter ▸ ⟨hx_si, hx_sj⟩
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := mem_slerpArc_iff.mp hx_arc
      by_cases h0 : t = 0
      · exfalso
        rw [h0, slerpPoint_zero hn₁_unit] at ht_eq
        have hF1_eq : supportFace P x = F₁ := by
          rw [← ht_eq, supportFace_facetNormal]
        rw [hF1_eq, hF₁.finrank_eq_two] at hdim1; omega
      · by_cases h1 : t = 1
        · exfalso
          rw [h1, slerpPoint_one hn₂_unit] at ht_eq
          have hF2_eq : supportFace P x = F₂ := by
            rw [← ht_eq, supportFace_facetNormal]
          rw [hF2_eq, hF₂.finrank_eq_two] at hdim1; omega
        · exact mem_openSlerpArc_iff.mpr
            ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, ht_eq⟩
    -- Three-point classification of `gammaVertex C k ∈ slerpArc n₁ n₂`.
    have hclass : ∀ k : Fin C.len, gammaVertex C k ∈ slerpArc n₁ n₂ →
        gammaVertex C k = n₁ ∨ gammaVertex C k = n₂ ∨
          (gammaVertex C k = slerpMidpoint n₁ n₂ ∧
            ((k = i ∧ j = nextIdx C.len i) ∨ (k = j ∧ i = nextIdx C.len j))) := by
      intro k hk
      obtain ⟨t, ⟨ht0, ht1⟩, ht_eq⟩ := mem_slerpArc_iff.mp hk
      by_cases h0 : t = 0
      · left; rw [← ht_eq, h0, slerpPoint_zero hn₁_unit]
      · by_cases h1 : t = 1
        · right; left; rw [← ht_eq, h1, slerpPoint_one hn₂_unit]
        · right; right
          have hk_open : gammaVertex C k ∈ openSlerpArc n₁ n₂ :=
            mem_openSlerpArc_iff.mpr
              ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm h0), lt_of_le_of_ne ht1 h1⟩, ht_eq⟩
          have hsf_k : supportFace P (gammaVertex C k) = segment ℝ (C.verts i) (C.verts j) :=
            hopen_sf _ hk_open
          rcases C.step_edge_or_diag k with hek | ⟨Fk, hdk⟩
          · have hseg_eq : segment ℝ (C.verts k) (C.verts (nextIdx C.len k)) =
                segment ℝ (C.verts i) (C.verts j) :=
              (supportFace_gammaVertex_of_isEdge C k hek).symm.trans hsf_k
            have hmid : gammaVertex C k = slerpMidpoint n₁ n₂ :=
              gammaVertex_eq_slerpMidpoint_of_isEdge C k hek hF₁ hF₂ hFne
                (hseg_eq.symm ▸ hsub1) (hseg_eq.symm ▸ hsub2)
            have hpair := pair_eq_of_segment_eq (C.isVertex k) (C.isVertex _) (C.isVertex i)
              (C.isVertex j) hseg_eq
            have hk_in : C.verts k ∈ ({C.verts i, C.verts j} : Set Vec3) := by
              rw [← hpair]; exact Set.mem_insert _ _
            have hnk_in : C.verts (nextIdx C.len k) ∈ ({C.verts i, C.verts j} : Set Vec3) := by
              rw [← hpair]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk_in hnk_in
            refine ⟨hmid, ?_⟩
            rcases hk_in with hki | hkj
            · have hki' := C.verts_injective hki
              rcases hnk_in with h1' | h1'
              · exact absurd ((C.verts_injective h1').trans hki'.symm)
                  (nextIdx_ne_self (by have := C.three_le_len; omega) k)
              · left; exact ⟨hki', (C.verts_injective h1').symm.trans (by rw [hki'])⟩
            · have hkj' := C.verts_injective hkj
              rcases hnk_in with h1' | h1'
              · right; exact ⟨hkj', (C.verts_injective h1').symm.trans (by rw [hkj'])⟩
              · exact absurd ((C.verts_injective h1').trans hkj'.symm)
                  (nextIdx_ne_self (by have := C.three_le_len; omega) k)
          · exfalso
            have hFk : Fk = segment ℝ (C.verts i) (C.verts j) :=
              (supportFace_gammaVertex_of_isFaceDiagonal C k hdk).symm.trans hsf_k
            have hle1 := finrank_vectorSpan_segment_le_one_sep (C.verts i) (C.verts j)
            rw [← hFk, hdk.isFacet.finrank_eq_two] at hle1; omega
    -- If `x` is an endpoint `gammaVertex C k`, `x ∈ openSlerpArc n₁ n₂` yields adjacency.
    have hend_done : ∀ k : Fin C.len, x = gammaVertex C k →
        (j = nextIdx C.len i ∧ x = gammaVertex C i) ∨
          (i = nextIdx C.len j ∧ x = gammaVertex C j) := by
      intro k hxk
      have hk_arc : gammaVertex C k ∈ slerpArc n₁ n₂ :=
        hxk ▸ openSlerpArc_subset_slerpArc n₁ n₂ hx_open
      rcases hclass k hk_arc with h1 | h1 | ⟨_, ⟨rfl, hj⟩ | ⟨rfl, hi⟩⟩
      · exfalso
        have hF1 : supportFace P x = F₁ := by rw [hxk, h1, supportFace_facetNormal]
        rw [hF1, hF₁.finrank_eq_two] at hdim1; omega
      · exfalso
        have hF2 : supportFace P x = F₂ := by rw [hxk, h1, supportFace_facetNormal]
        rw [hF2, hF₂.finrank_eq_two] at hdim1; omega
      · left; exact ⟨hj, hxk⟩
      · right; exact ⟨hi, hxk⟩
    rcases hsplit i hxi with hi1 | hi2 | hi_open
    · exact hend_done _ hi1
    · exact hend_done _ hi2
    · rcases hsplit j hxj with hj1 | hj2 | hj_open
      · exact hend_done _ hj1
      · exact hend_done _ hj2
      · exfalso
        -- Both open arcs contain `x ∈ openSlerpArc n₁ n₂`, so all 4 endpoints lie on the arc.
        have hx_eq : ⟪x, C.verts j⟫ = ⟪x, C.verts i⟫ :=
          le_antisymm ((mem_supportFace_iff.mp hvi_sf).2 _ (mem_supportFace_iff.mp hvj_sf).1)
            ((mem_supportFace_iff.mp hvj_sf).2 _ (mem_supportFace_iff.mp hvi_sf).1)
        have hpi_s : gammaVertex C (prevIdx C.len i) ∈ sphericalImage P {C.verts i} := by
          have := gammaVertex_mem_sphericalImage_right C (prevIdx C.len i)
          rwa [nextIdx_prevIdx] at this
        have hqi_s : gammaVertex C i ∈ sphericalImage P {C.verts i} :=
          gammaVertex_mem_sphericalImage_left C i
        have hpj_s : gammaVertex C (prevIdx C.len j) ∈ sphericalImage P {C.verts j} := by
          have := gammaVertex_mem_sphericalImage_right C (prevIdx C.len j)
          rwa [nextIdx_prevIdx] at this
        have hqj_s : gammaVertex C j ∈ sphericalImage P {C.verts j} :=
          gammaVertex_mem_sphericalImage_left C j
        have ⟨hpi_vj, hqi_vj⟩ := endpoints_support_of_openSlerpArc_mem hpi_s hqi_s
          (gammaVertex_add_ne_zero C i) hi_open hx_eq (C.isVertex j).mem
        have ⟨hpj_vi, hqj_vi⟩ := endpoints_support_of_openSlerpArc_mem hpj_s hqj_s
          (gammaVertex_add_ne_zero C j) hj_open hx_eq.symm (C.isVertex i).mem
        have hpi_arc : gammaVertex C (prevIdx C.len i) ∈ slerpArc n₁ n₂ := by
          rw [← hinter]; refine ⟨hpi_s, ?_⟩
          have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hpi_s)
          exact mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨h'.1, fun z hz ↦ (h'.2 z hz).trans_eq hpi_vj.symm⟩)
        have hqi_arc : gammaVertex C i ∈ slerpArc n₁ n₂ := by
          rw [← hinter]; refine ⟨hqi_s, ?_⟩
          have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hqi_s)
          exact mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨h'.1, fun z hz ↦ (h'.2 z hz).trans_eq hqi_vj.symm⟩)
        have hpj_arc : gammaVertex C (prevIdx C.len j) ∈ slerpArc n₁ n₂ := by
          rw [← hinter]; refine ⟨?_, hpj_s⟩
          have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hpj_s)
          exact mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨h'.1, fun z hz ↦ (h'.2 z hz).trans_eq hpj_vi.symm⟩)
        have hqj_arc : gammaVertex C j ∈ slerpArc n₁ n₂ := by
          rw [← hinter]; refine ⟨?_, hqj_s⟩
          have h' := isSupportNormal_iff.mp (mem_sphericalImage_singleton_iff.mp hqj_s)
          exact mem_sphericalImage_singleton_iff.mpr
            (isSupportNormal_iff.mpr ⟨h'.1, fun z hz ↦ (h'.2 z hz).trans_eq hqj_vi.symm⟩)
        set pi := gammaVertex C (prevIdx C.len i)
        set qi := gammaVertex C i
        set pj := gammaVertex C (prevIdx C.len j)
        set qj := gammaVertex C j
        have hi_open' : x ∈ openSlerpArc pi qi := hi_open
        have hj_open' : x ∈ openSlerpArc pj qj := hj_open
        have hpi_ne_qi : pi ≠ qi := fun h ↦
          prevIdx_ne_self (by have := C.three_le_len; omega) i (gammaVertex_injective C h)
        have hpj_ne_qj : pj ≠ qj := fun h ↦
          prevIdx_ne_self (by have := C.three_le_len; omega) j (gammaVertex_injective C h)
        have hqi_eq_pj_mid : qi = pj → qi = slerpMidpoint n₁ n₂ := by
          intro hEq
          have hj_eq : j = nextIdx C.len i := by
            have := gammaVertex_injective C hEq
            rw [this, nextIdx_prevIdx]
          have hedge' : IsEdge P (C.verts i) (C.verts (nextIdx C.len i)) := hj_eq ▸ hedge
          exact gammaVertex_eq_slerpMidpoint_of_isEdge C i hedge' hF₁ hF₂ hFne
            (hj_eq ▸ hsub1) (hj_eq ▸ hsub2)
        have hpi_eq_qj_mid : pi = qj → qj = slerpMidpoint n₁ n₂ := by
          intro hEq
          have hi_eq : i = nextIdx C.len j := by
            have := gammaVertex_injective C hEq
            rw [← this, nextIdx_prevIdx]
          have hedge_symm : IsEdge P (C.verts j) (C.verts i) := by
            obtain ⟨hne', hv1, hv2, hface⟩ := isEdge_iff.mp hedge
            exact isEdge_iff.mpr
              ⟨hne'.symm, hv2, hv1, segment_symm ℝ (C.verts i) (C.verts j) ▸ hface⟩
          have hedge' : IsEdge P (C.verts j) (C.verts (nextIdx C.len j)) := hi_eq ▸ hedge_symm
          exact gammaVertex_eq_slerpMidpoint_of_isEdge C j hedge' hF₁ hF₂ hFne
            (by rw [← hi_eq, segment_symm]; exact hsub1)
            (by rw [← hi_eq, segment_symm]; exact hsub2)
        have hmid_ne_n₁ : slerpMidpoint n₁ n₂ ≠ n₁ := by
          intro h
          have h0 : (1 / 2 : ℝ) = 0 := slerpPoint_injOn_Icc hn₁_unit hn₂_unit hn_ne hn_anti
            ⟨by norm_num, by norm_num⟩ ⟨le_rfl, by norm_num⟩
            (h.trans (slerpPoint_zero hn₁_unit).symm)
          norm_num at h0
        have hmid_ne_n₂ : slerpMidpoint n₁ n₂ ≠ n₂ := by
          intro h
          have h1 : (1 / 2 : ℝ) = 1 := slerpPoint_injOn_Icc hn₁_unit hn₂_unit hn_ne hn_anti
            ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩
            (h.trans (slerpPoint_one hn₂_unit).symm)
          norm_num at h1
        have h4 : (pi = n₁ ∨ pi = n₂ ∨ pi = slerpMidpoint n₁ n₂) ∧
            (qi = n₁ ∨ qi = n₂ ∨ qi = slerpMidpoint n₁ n₂) ∧
            (pj = n₁ ∨ pj = n₂ ∨ pj = slerpMidpoint n₁ n₂) ∧
            (qj = n₁ ∨ qj = n₂ ∨ qj = slerpMidpoint n₁ n₂) :=
          ⟨(hclass _ hpi_arc).imp_right (fun h ↦ h.imp_right And.left),
           (hclass _ hqi_arc).imp_right (fun h ↦ h.imp_right And.left),
           (hclass _ hpj_arc).imp_right (fun h ↦ h.imp_right And.left),
           (hclass _ hqj_arc).imp_right (fun h ↦ h.imp_right And.left)⟩
        have hdisj := openSlerpArc_half_disjoint hn₁_unit hn₂_unit hn_ne hn_anti
        have hno_eq_pi_pj : pi ≠ pj := fun h ↦
          hij (prevIdx_injective C.len (gammaVertex_injective C h))
        have hno_eq_qi_qj : qi ≠ qj := fun h ↦ hij (gammaVertex_injective C h)
        have hno_both_adj : ¬ (pi = qj ∧ qi = pj) := by
          rintro ⟨h1, h2⟩
          have h1' : prevIdx C.len i = j := gammaVertex_injective C h1
          have h2' : i = prevIdx C.len j := gammaVertex_injective C h2
          exact nextIdx_ne_prevIdx C.three_le_len i
            (by rw [h1', h2', nextIdx_prevIdx])
        rcases h4 with ⟨hpi3, hqi3, hpj3, hqj3⟩
        rcases hpi3 with hpi3 | hpi3 | hpi3 <;>
          rcases hqi3 with hqi3 | hqi3 | hqi3 <;>
          rcases hpj3 with hpj3 | hpj3 | hpj3 <;>
          rcases hqj3 with hqj3 | hqj3 | hqj3 <;>
          (try exact hpi_ne_qi (hpi3.trans hqi3.symm)) <;>
          (try exact hpj_ne_qj (hpj3.trans hqj3.symm)) <;>
          (try exact hno_eq_pi_pj (hpi3.trans hpj3.symm)) <;>
          (try exact hno_eq_qi_qj (hqi3.trans hqj3.symm)) <;>
          (try exact hno_both_adj ⟨hpi3.trans hqj3.symm, hqi3.trans hpj3.symm⟩) <;>
          (try exact hmid_ne_n₁ ((hqi_eq_pj_mid (hqi3.trans hpj3.symm)).symm.trans hqi3)) <;>
          (try exact hmid_ne_n₂ ((hqi_eq_pj_mid (hqi3.trans hpj3.symm)).symm.trans hqi3)) <;>
          (try exact hmid_ne_n₁ ((hpi_eq_qj_mid (hpi3.trans hqj3.symm)).symm.trans hqj3)) <;>
          (try exact hmid_ne_n₂ ((hpi_eq_qj_mid (hpi3.trans hqj3.symm)).symm.trans hqj3))
        · exact Set.disjoint_left.mp hdisj (by rwa [hpi3, hqi3] at hi_open')
            (by rwa [hpj3, hqj3] at hj_open')
        · exact Set.disjoint_left.mp hdisj
            (by rw [openSlerpArc_symm]; rwa [hpj3, hqj3] at hj_open')
            (by rw [openSlerpArc_symm]; rwa [hpi3, hqi3] at hi_open')
        · exact Set.disjoint_left.mp hdisj
            (by rw [openSlerpArc_symm]; rwa [hpi3, hqi3] at hi_open')
            (by rw [openSlerpArc_symm]; rwa [hpj3, hqj3] at hj_open')
        · exact Set.disjoint_left.mp hdisj (by rwa [hpj3, hqj3] at hj_open')
            (by rwa [hpi3, hqi3] at hi_open')

/-! ### Lemma 8 (`lem:regular`): `Γ` is a simple closed curve (`TauCeti.IsJordanCurve`) -/

/-- Piecewise-geodesic unit-speed parameterization of `gammaCurve C` on `[0, 1]`. -/
private noncomputable def gammaParamRaw {P : Set Vec3} (C : SeparatorCycle P) (t : ℝ) : Vec3 :=
  let s : ℝ := (C.len : ℝ) * t
  if h : ⌊s⌋₊ < C.len then
    let k : Fin C.len := ⟨⌊s⌋₊, h⟩
    slerpPoint (gammaVertex C (prevIdx C.len k)) (gammaVertex C k) (s - (⌊s⌋₊ : ℝ))
  else
    gammaVertex C (prevIdx C.len ⟨0, by have := C.three_le_len; omega⟩)

private lemma gammaParamRaw_eq_on_subinterval {P : Set Vec3} (C : SeparatorCycle P) (k : Fin C.len)
    {t : ℝ} (ht1 : (k.1 : ℝ) / (C.len : ℝ) ≤ t) (ht2 : t ≤ ((k.1 + 1 : ℕ) : ℝ) / (C.len : ℝ)) :
    gammaParamRaw C t =
      slerpPoint (gammaVertex C (prevIdx C.len k)) (gammaVertex C k)
        ((C.len : ℝ) * t - (k.1 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (C.len : ℝ) := by
    exact_mod_cast (by have := C.three_le_len; omega : 0 < C.len)
  have hs_lo : (k.1 : ℝ) ≤ (C.len : ℝ) * t := by
    have := (div_le_iff₀ hn_pos).mp ht1; linarith
  have hs_hi : (C.len : ℝ) * t ≤ (k.1 : ℝ) + 1 := by
    have := (le_div_iff₀ hn_pos).mp ht2; push_cast at this; linarith
  by_cases hlt : (C.len : ℝ) * t < (k.1 : ℝ) + 1
  · have hfl : ⌊(C.len : ℝ) * t⌋₊ = k.1 := by
      rw [Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k.1) hs_lo)]
      exact ⟨hs_lo, hlt⟩
    simp only [gammaParamRaw, hfl, k.2, ↓reduceDIte]
  · have hseq : (C.len : ℝ) * t = (k.1 : ℝ) + 1 := le_antisymm hs_hi (not_lt.mp hlt)
    have hfl : ⌊(C.len : ℝ) * t⌋₊ = k.1 + 1 := by
      rw [hseq, show (k.1 : ℝ) + 1 = ((k.1 + 1 : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast]
    have hrhs : slerpPoint (gammaVertex C (prevIdx C.len k)) (gammaVertex C k)
        ((C.len : ℝ) * t - (k.1 : ℝ)) = gammaVertex C k := by
      rw [hseq, add_sub_cancel_left, slerpPoint_one (gammaVertex_mem_unitSphere C k)]
    rw [hrhs]
    simp only [gammaParamRaw, hfl]
    split_ifs with hlt2
    · have hsub0 : (C.len : ℝ) * t - ((k.1 + 1 : ℕ) : ℝ) = 0 := by
        rw [hseq]; push_cast; ring
      rw [hsub0, slerpPoint_zero (gammaVertex_mem_unitSphere C _)]
      congr 1
      ext
      simp only [prevIdx]
      have h1 : (k.1 + 1 + (C.len - 1)) % C.len = (k.1 + C.len) % C.len := by
        congr 1; omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    · have hk_last : k.1 = C.len - 1 := by omega
      congr 1
      ext
      simp only [prevIdx, zero_add]
      rw [Nat.mod_eq_of_lt (by have := C.three_le_len; omega : C.len - 1 < C.len), hk_last]

private lemma gammaParamRaw_continuousOn {P : Set Vec3} (C : SeparatorCycle P) :
    ContinuousOn (gammaParamRaw C) (Set.Icc (0 : ℝ) 1) := by
  have hn_pos : (0 : ℝ) < (C.len : ℝ) := by
    exact_mod_cast (by have := C.three_le_len; omega : 0 < C.len)
  have hpiece : ∀ m : ℕ, m ≤ C.len →
      ContinuousOn (gammaParamRaw C) (Set.Icc (0 : ℝ) ((m : ℝ) / (C.len : ℝ))) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_div, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ m ih =>
      have hm_lt : m < C.len := by omega
      set k : Fin C.len := ⟨m, hm_lt⟩
      have hI : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (C.len : ℝ)) =
          Set.Icc (0 : ℝ) ((m : ℝ) / (C.len : ℝ)) ∪
            Set.Icc ((m : ℝ) / (C.len : ℝ)) (((m + 1 : ℕ) : ℝ) / (C.len : ℝ)) := by
        ext t
        simp only [Set.mem_Icc, Set.mem_union]
        have hle : (m : ℝ) / (C.len : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (C.len : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn_pos.le
          exact_mod_cast Nat.le_succ m
        have h0 : (0 : ℝ) ≤ (m : ℝ) / (C.len : ℝ) := by positivity
        constructor
        · rintro ⟨ht0, ht1⟩
          rcases le_total t ((m : ℝ) / (C.len : ℝ)) with hle' | hge'
          · exact Or.inl ⟨ht0, hle'⟩
          · exact Or.inr ⟨hge', ht1⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨h1, h2.trans hle⟩
          · exact ⟨h0.trans h1, h2⟩
      rw [hI]
      refine ContinuousOn.union_of_isClosed (ih (by omega)) ?_ isClosed_Icc isClosed_Icc
      have hcont_seg : ContinuousOn (fun t : ℝ ↦
          slerpPoint (gammaVertex C (prevIdx C.len k)) (gammaVertex C k)
            ((C.len : ℝ) * t - (k.1 : ℝ)))
          (Set.Icc ((m : ℝ) / (C.len : ℝ)) (((m + 1 : ℕ) : ℝ) / (C.len : ℝ))) := by
        refine (continuousOn_slerpPoint (gammaVertex_mem_unitSphere C _)
          (gammaVertex_mem_unitSphere C _) (gammaVertex_add_ne_zero C k)).comp
          ((continuous_const.mul continuous_id).sub continuous_const).continuousOn ?_
        rintro t ⟨ht1, ht2⟩
        have h1 := (div_le_iff₀ hn_pos).mp ht1
        have h2 := (le_div_iff₀ hn_pos).mp ht2
        push_cast at h2
        exact ⟨by linarith, by linarith⟩
      refine hcont_seg.congr ?_
      rintro t ⟨ht1, ht2⟩
      exact gammaParamRaw_eq_on_subinterval C k ht1 ht2
  have h1 := hpiece C.len le_rfl
  rwa [div_self hn_pos.ne'] at h1

private lemma gammaParamRaw_closed {P : Set Vec3} (C : SeparatorCycle P) :
    gammaParamRaw C 0 = gammaParamRaw C 1 := by
  have hlen0 : 0 < C.len := by have := C.three_le_len; omega
  have h0 : gammaParamRaw C 0 = gammaVertex C (prevIdx C.len ⟨0, hlen0⟩) := by
    simp only [gammaParamRaw, mul_zero, Nat.floor_zero, hlen0, ↓reduceDIte, Nat.cast_zero, sub_self,
      slerpPoint_zero (gammaVertex_mem_unitSphere C _)]
  have h1 : gammaParamRaw C 1 = gammaVertex C (prevIdx C.len ⟨0, hlen0⟩) := by
    simp only [gammaParamRaw, mul_one, Nat.floor_natCast, lt_irrefl, ↓reduceDIte]
  exact h0.trans h1.symm

private lemma gammaParamRaw_image_Ico {P : Set Vec3} (C : SeparatorCycle P) :
    gammaParamRaw C '' Set.Ico (0 : ℝ) 1 = gammaCurve C := by
  have hn_pos : (0 : ℝ) < (C.len : ℝ) := by
    exact_mod_cast (by have := C.three_le_len; omega : 0 < C.len)
  ext x
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hs_nonneg : 0 ≤ (C.len : ℝ) * t := mul_nonneg hn_pos.le ht0
    have hs_lt : (C.len : ℝ) * t < (C.len : ℝ) := by nlinarith
    have hfl_lt : ⌊(C.len : ℝ) * t⌋₊ < C.len := (Nat.floor_lt hs_nonneg).mpr hs_lt
    set k : Fin C.len := ⟨⌊(C.len : ℝ) * t⌋₊, hfl_lt⟩
    rw [mem_gammaCurve_iff]
    refine ⟨k, mem_slerpArc_iff.mpr ⟨(C.len : ℝ) * t - (k.1 : ℝ), ?_, ?_⟩⟩
    · exact ⟨sub_nonneg.mpr (Nat.floor_le hs_nonneg),
        by linarith [Nat.lt_floor_add_one ((C.len : ℝ) * t)]⟩
    · simp only [gammaParamRaw, hfl_lt, ↓reduceDIte]; rfl
  · intro hx
    obtain ⟨k, hxk⟩ := mem_gammaCurve_iff.mp hx
    obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := mem_slerpArc_iff.mp hxk
    by_cases hr1' : r = 1
    · subst hr1'
      rw [slerpPoint_one (gammaVertex_mem_unitSphere C k)]
      set k' := nextIdx C.len k
      refine ⟨(k'.1 : ℝ) / (C.len : ℝ), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one hn_pos]; exact_mod_cast k'.2
      · have hlo : (k'.1 : ℝ) / (C.len : ℝ) ≤ (k'.1 : ℝ) / (C.len : ℝ) := le_rfl
        have hhi : (k'.1 : ℝ) / (C.len : ℝ) ≤ ((k'.1 + 1 : ℕ) : ℝ) / (C.len : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn_pos.le
          exact_mod_cast Nat.le_succ k'.1
        rw [gammaParamRaw_eq_on_subinterval C k' hlo hhi, mul_div_cancel₀ _ hn_pos.ne', sub_self,
          slerpPoint_zero (gammaVertex_mem_unitSphere C _), prevIdx_nextIdx]
    · have hr_lt : r < 1 := lt_of_le_of_ne hr1 hr1'
      refine ⟨((k.1 : ℝ) + r) / (C.len : ℝ), ⟨by positivity, ?_⟩, ?_⟩
      · rw [div_lt_one hn_pos]
        have hk1 : (k.1 : ℝ) + 1 ≤ (C.len : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
        linarith
      · have hlo : (k.1 : ℝ) / (C.len : ℝ) ≤ ((k.1 : ℝ) + r) / (C.len : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) hn_pos.le
        have hhi : ((k.1 : ℝ) + r) / (C.len : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) / (C.len : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn_pos.le
          push_cast; linarith
        rw [gammaParamRaw_eq_on_subinterval C k hlo hhi, mul_div_cancel₀ _ hn_pos.ne',
          add_sub_cancel_left]

private lemma gammaParamRaw_injOn_Ico {P : Set Vec3} (C : SeparatorCycle P) :
    Set.InjOn (gammaParamRaw C) (Set.Ico (0 : ℝ) 1) := by
  have hn_pos : (0 : ℝ) < (C.len : ℝ) := by
    exact_mod_cast (by have := C.three_le_len; omega : 0 < C.len)
  intro t₁ ht₁ t₂ ht₂ hEq
  have hs₁_0 : 0 ≤ (C.len : ℝ) * t₁ := mul_nonneg hn_pos.le ht₁.1
  have hs₂_0 : 0 ≤ (C.len : ℝ) * t₂ := mul_nonneg hn_pos.le ht₂.1
  have hfl₁ : ⌊(C.len : ℝ) * t₁⌋₊ < C.len := (Nat.floor_lt hs₁_0).mpr (by nlinarith [ht₁.2])
  have hfl₂ : ⌊(C.len : ℝ) * t₂⌋₊ < C.len := (Nat.floor_lt hs₂_0).mpr (by nlinarith [ht₂.2])
  set k₁ : Fin C.len := ⟨⌊(C.len : ℝ) * t₁⌋₊, hfl₁⟩
  set k₂ : Fin C.len := ⟨⌊(C.len : ℝ) * t₂⌋₊, hfl₂⟩
  set r₁ : ℝ := (C.len : ℝ) * t₁ - (k₁.1 : ℝ)
  set r₂ : ℝ := (C.len : ℝ) * t₂ - (k₂.1 : ℝ)
  have hr₁_0 : 0 ≤ r₁ := sub_nonneg.mpr (Nat.floor_le hs₁_0)
  have hr₁_1 : r₁ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hr₂_0 : 0 ≤ r₂ := sub_nonneg.mpr (Nat.floor_le hs₂_0)
  have hr₂_1 : r₂ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)
  have hval₁ : gammaParamRaw C t₁ =
      slerpPoint (gammaVertex C (prevIdx C.len k₁)) (gammaVertex C k₁) r₁ := by
    simp only [gammaParamRaw, hfl₁, ↓reduceDIte]; rfl
  have hval₂ : gammaParamRaw C t₂ =
      slerpPoint (gammaVertex C (prevIdx C.len k₂)) (gammaVertex C k₂) r₂ := by
    simp only [gammaParamRaw, hfl₂, ↓reduceDIte]; rfl
  by_cases hk : k₁ = k₂
  · rw [hval₁, hval₂, hk] at hEq
    have hne : gammaVertex C (prevIdx C.len k₂) ≠ gammaVertex C k₂ := fun h ↦
      prevIdx_ne_self (by have := C.three_le_len; omega) k₂ (gammaVertex_injective C h)
    have hr_eq : r₁ = r₂ := slerpPoint_injOn_Icc (gammaVertex_mem_unitSphere C _)
      (gammaVertex_mem_unitSphere C _) hne (gammaVertex_add_ne_zero C k₂)
      ⟨hr₁_0, hr₁_1.le⟩ ⟨hr₂_0, hr₂_1.le⟩ hEq
    have hval_k : (k₁.1 : ℝ) = (k₂.1 : ℝ) := by rw [hk]
    have hmul : (C.len : ℝ) * t₁ = (C.len : ℝ) * t₂ := by linarith
    exact mul_left_cancel₀ hn_pos.ne' hmul
  · exfalso
    have hx₁ : gammaParamRaw C t₁ ∈ gammaArc C k₁ :=
      mem_slerpArc_iff.mpr ⟨r₁, ⟨hr₁_0, hr₁_1.le⟩, hval₁.symm⟩
    have hx₂ : gammaParamRaw C t₁ ∈ gammaArc C k₂ :=
      hEq ▸ mem_slerpArc_iff.mpr ⟨r₂, ⟨hr₂_0, hr₂_1.le⟩, hval₂.symm⟩
    rcases gammaArc_inter_eq C hk hx₁ hx₂ with ⟨_, hxe⟩ | ⟨_, hxe⟩
    · rw [hval₁] at hxe
      have hne : gammaVertex C (prevIdx C.len k₁) ≠ gammaVertex C k₁ := fun h ↦
        prevIdx_ne_self (by have := C.three_le_len; omega) k₁ (gammaVertex_injective C h)
      have h1 : r₁ = 1 := slerpPoint_injOn_Icc (gammaVertex_mem_unitSphere C _)
        (gammaVertex_mem_unitSphere C _) hne (gammaVertex_add_ne_zero C k₁)
        ⟨hr₁_0, hr₁_1.le⟩ ⟨by norm_num, le_rfl⟩
        (hxe.trans (slerpPoint_one (gammaVertex_mem_unitSphere C k₁)).symm)
      linarith
    · rw [hEq, hval₂] at hxe
      have hne : gammaVertex C (prevIdx C.len k₂) ≠ gammaVertex C k₂ := fun h ↦
        prevIdx_ne_self (by have := C.three_le_len; omega) k₂ (gammaVertex_injective C h)
      have h1 : r₂ = 1 := slerpPoint_injOn_Icc (gammaVertex_mem_unitSphere C _)
        (gammaVertex_mem_unitSphere C _) hne (gammaVertex_add_ne_zero C k₂)
        ⟨hr₂_0, hr₂_1.le⟩ ⟨by norm_num, le_rfl⟩
        (hxe.trans (slerpPoint_one (gammaVertex_mem_unitSphere C k₂)).symm)
      linarith

/-- **Lemma 8 (`lem:regular`, `main.tex:963-991`)**: The spherical polyline `Γ = gammaCurve C`
of any separator cycle `C` on a full-dimensional 3D convex polytope is a simple closed curve
(`TauCeti.IsJordanCurve`) contained in `𝕊²`. -/
public theorem lem_regular {P : Set Vec3} (C : SeparatorCycle P) :
    TauCeti.IsJordanCurve (gammaCurve C) ∧ gammaCurve C ⊆ unitSphere 3 := by
  refine ⟨?_, gammaCurve_subset_unitSphere C⟩
  have hImg : gammaParamRaw C '' Set.Icc (0 : ℝ) 1 = gammaCurve C := by
    rw [← gammaParamRaw_image_Ico C]
    ext x
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      by_cases h1 : t = 1
      · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
        rw [h1, gammaParamRaw_closed C]
      · exact ⟨t, ⟨ht0, lt_of_le_of_ne ht1 h1⟩, rfl⟩
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      exact ⟨t, ⟨ht0, ht1.le⟩, rfl⟩
  rw [← hImg]
  exact TauCeti.isJordanCurve_image_Icc (by norm_num : (0 : ℝ) < 1) (gammaParamRaw_continuousOn C)
    (gammaParamRaw_closed C) (gammaParamRaw_injOn_Ico C)

end Papers.arxiv_2607_09327
