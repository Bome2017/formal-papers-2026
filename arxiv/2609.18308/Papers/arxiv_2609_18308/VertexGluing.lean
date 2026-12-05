module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicun Zhen, Shouxian Zhu, Shipeng Mao, "An
   efficient and rigorous criterion for the admissible time step of deforming grids in
   generalized Lagrangian and ALE methods", arXiv:2609.18308, https://arxiv.org/abs/2609.18308.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18308.EdgeGluing

/-!
# Vertex-Neighborhood Local-Homeomorphism Gluing in Dimensions Two and Three

This module proves that the deformed grid map `ϕ s₀` is a local homeomorphism at every
interior and boundary vertex of a regular grid in dimensions `2` and `3`
(`\label{thm: criterion}`, Case 3):

1. General dimension `d = m + 2 ≥ 2` interior-vertex transfer
   (`isLocalHomeomorphOn_interior_vertex`) and its `2D`/`3D` specializations
   (`isLocalHomeomorphOn_of_interior_vertex_2D`, `isLocalHomeomorphOn_of_interior_vertex_3D`);
2. General dimension `d = m + 2 ≥ 2` boundary-vertex transfer
   (`isLocalHomeomorphOn_boundary_vertex`) and its `2D`/`3D` specializations
   (`isLocalHomeomorphOn_of_boundary_vertex_2D`, `isLocalHomeomorphOn_of_boundary_vertex_3D`).

## Main declarations

- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_interior_vertex_2D`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_interior_vertex_3D`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_boundary_vertex_2D`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_boundary_vertex_3D`

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`),
Section 2, Proof of Theorem 1, Case 3 (lines 230–235).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter

/-- General interior-vertex local-homeomorphism lifting in dimension `d = m + 2 ≥ 2` off the
isolated vertex `{x}`. -/
theorem isLocalHomeomorphOn_interior_vertex {m : ℕ} {Ω : Set (Euc (m + 2))}
    (hΩ : IsCompactDomain Ω) {ι : Type*} [Finite ι] {K : GridDecomposition (m + 2) Ω ι}
    (hNull : HasNullSkeleton K) {s₀ : ℝ} {ϕ : ℝ → Euc (m + 2) → Euc (m + 2)}
    {ϕElem : ι → ℝ → Euc (m + 2) → Euc (m + 2)} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc (m + 2)} (hx_int : x ∈ interior Ω)
    {r : ℝ} (hr : 0 < r) (hcb_int : Metric.closedBall x r ⊆ interior Ω)
    (hloc_punct : ∀ z (hz : z ∈ Metric.ball x r \ {x}),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨z, interior_subset (hcb_int (Metric.ball_subset_closedBall hz.1))⟩}) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, interior_subset hx_int⟩} := by
  have hxΩ : x ∈ Ω := interior_subset hx_int
  let Φ : Euc (m + 2) → Euc (m + 2) := fun u ↦ x + u
  have hΦ_bij : Set.BijOn Φ (Metric.ball 0 r) (Metric.ball x r) :=
    ⟨fun u hu ↦ by simpa [Φ, Metric.mem_ball, dist_eq_norm] using hu,
      fun u _ v _ heq ↦ add_left_cancel heq,
      fun z hz ↦ ⟨z - x, by simpa [Metric.mem_ball, dist_eq_norm] using hz, add_sub_cancel x z⟩⟩
  have hΦ_cont : ContinuousOn Φ (Metric.ball 0 r) :=
    (continuous_const.add continuous_id).continuousOn
  have hΦ0 : Φ 0 = x := add_zero x
  have hU_int : Metric.ball x r ⊆ interior Ω := Metric.ball_subset_closedBall.trans hcb_int
  have hΦ_S_elem :
      ∃ i, x ∈ K.elem i ∧ ∀ u ∈ Metric.ball 0 r ∩ {(0 : Euc (m + 2))}, Φ u ∈ K.elem i := by
    have hxU : x ∈ ⋃ i, K.elem i := by rw [K.iUnion_elem]; exact hxΩ
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
    refine ⟨i, hxi, fun u ⟨_, hu0⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hu0
    rwa [hu0, hΦ0]
  have hloc : ∀ u (hu : u ∈ Metric.ball 0 r \ {(0 : Euc (m + 2))}),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨Φ u, interior_subset (hU_int (hΦ_bij.mapsTo hu.1))⟩} := by
    intro u ⟨hu_ball, hu_ne⟩
    have hΦu_punct : Φ u ∈ Metric.ball x r \ {x} :=
      ⟨hΦ_bij.mapsTo hu_ball, fun h ↦ hu_ne (add_eq_left.mp h)⟩
    exact hloc_punct (Φ u) hΦu_punct
  refine isLocalHomeomorphOn_interior_of_punctured hΩ hNull hϕ hx_int hr
    hU_int hΦ_bij hΦ_cont hΦ0 isClosed_singleton (Set.mem_singleton 0) hΦ_S_elem hloc ?_
  intro V hV_open hV_conn
  exact isConnected_open_sdiff_singleton 0 hV_open hV_conn

/-- **Case 3 of Theorem 1 (2D interior vertex)**: at an interior vertex `x ∈ interior Ω` in
dimension `2`, `hmaps.restrict (ϕ s₀) Ω Ω` is locally a homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_interior_vertex_2D {Ω : Set (Euc 2)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition 2 Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc 2 → Euc 2} {ϕElem : ι → ℝ → Euc 2 → Euc 2}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc 2} (hx_int : x ∈ interior Ω)
    {r : ℝ} (hr : 0 < r) (hcb_int : Metric.closedBall x r ⊆ interior Ω)
    (hpunct : ∀ z ∈ Metric.ball x r \ {x},
      (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, interior_subset hx_int⟩} := by
  refine isLocalHomeomorphOn_interior_vertex hΩ hNull hϕ hx_int hr hcb_int ?_
  intro z hz
  rcases hpunct z hz with ⟨i, hi⟩ | hintf
  · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
  · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ _ hintf

/-- **Case 3 of Theorem 1 (3D interior vertex)** (`\label{thm: criterion}`, lines 230–235): at an
interior vertex `x ∈ interior Ω` in dimension `3`, `hmaps.restrict (ϕ s₀) Ω Ω` is locally a
homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_interior_vertex_3D {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition 3 Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc 3 → Euc 3} {ϕElem : ι → ℝ → Euc 3 → Euc 3}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc 3} (hx_int : x ∈ interior Ω)
    {r : ℝ} (hr : 0 < r) (hcb_int : Metric.closedBall x r ⊆ interior Ω)
    (hpunct : ∀ z ∈ Metric.ball x r \ {x},
      (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z ∨
      IsInteriorEdgePoint3D K z) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, interior_subset hx_int⟩} := by
  refine isLocalHomeomorphOn_interior_vertex hΩ hNull hϕ hx_int hr hcb_int ?_
  intro z hz
  rcases hpunct z hz with ⟨i, hi⟩ | hintf | hedge
  · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
  · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ _ hintf
  · exact isLocalHomeomorphOn_of_isInteriorEdgePoint3D hΩ hNull hϕ hedge

/-- General boundary-vertex local-homeomorphism lifting in dimension `d = m + 2 ≥ 2` off `{0}`
in a half-space boundary chart. -/
theorem isLocalHomeomorphOn_boundary_vertex {m : ℕ} {Ω : Set (Euc (m + 2))}
    (hΩ : IsCompactDomain Ω) {ι : Type*} [Finite ι] {K : GridDecomposition (m + 2) Ω ι}
    (hReg : IsRegularGrid K) {s₀ : ℝ} {ϕ : ℝ → Euc (m + 2) → Euc (m + 2)}
    {ϕElem : ι → ℝ → Euc (m + 2) → Euc (m + 2)} (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc (m + 2)} (hxΩ : x ∈ Ω)
    {ε : ℝ} {U : Set (Euc (m + 2))} {Φ : Euc (m + 2) → Euc (m + 2)}
    (hε : 0 < ε) (hU : IsOpen U) (hΦ_bij : Set.BijOn Φ (Metric.ball 0 ε) U)
    (hΦ_cont : ContinuousOn Φ (Metric.ball 0 ε)) (hΦ0 : Φ 0 = x)
    (hΦ_Ω : ∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω)
    (hΦ_fr : ∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω)
    (hloc_punct : ∀ u (hu : u ∈ Metric.ball 0 ε \ {0}) (hu0 : 0 ≤ u 0),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨Φ u, (hΦ_Ω u hu.1).mp hu0⟩}) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω) {⟨x, hxΩ⟩} := by
  have hS_0 : ∀ u ∈ ({(0 : Euc (m + 2))} : Set (Euc (m + 2))), u 0 = 0 := fun u hu ↦ by
    rw [Set.mem_singleton_iff] at hu
    rw [hu]
    simp
  have hΦ_S_elem :
      ∃ i, x ∈ K.elem i ∧ ∀ u ∈ Metric.ball 0 ε ∩ {(0 : Euc (m + 2))}, Φ u ∈ K.elem i := by
    have hxU : x ∈ ⋃ i, K.elem i := by rw [K.iUnion_elem]; exact hxΩ
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
    refine ⟨i, hxi, fun u ⟨_, hu0⟩ ↦ ?_⟩
    rw [Set.mem_singleton_iff] at hu0
    rwa [hu0, hΦ0]
  refine isLocalHomeomorphOn_boundary_of_punctured hΩ hReg hϕ hxΩ hε hU hΦ_bij hΦ_cont hΦ0
    hΦ_Ω hΦ_fr isClosed_singleton (Set.mem_singleton 0) hS_0 hΦ_S_elem hloc_punct ?_
  intro V hV_open hV_conn
  exact isConnected_open_sdiff_singleton 0 hV_open hV_conn

/-- **Case 3 of Theorem 1 (2D boundary vertex)**: at a boundary vertex `x ∈ frontier Ω` in
dimension `2`, `hmaps.restrict (ϕ s₀) Ω Ω` is locally a homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_boundary_vertex_2D {Ω : Set (Euc 2)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition 2 Ω ι} (hReg : IsRegularGrid K)
    {s₀ : ℝ} {ϕ : ℝ → Euc 2 → Euc 2} {ϕElem : ι → ℝ → Euc 2 → Euc 2}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc 2} (hx_fr : x ∈ frontier Ω)
    {ε : ℝ} {U : Set (Euc 2)} {Φ : Euc 2 → Euc 2}
    (hε : 0 < ε) (hU : IsOpen U) (hΦ_bij : Set.BijOn Φ (Metric.ball 0 ε) U)
    (hΦ_cont : ContinuousOn Φ (Metric.ball 0 ε)) (hΦ0 : Φ 0 = x)
    (hΦ_Ω : ∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω)
    (hΦ_fr : ∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω)
    (hpunct : ∀ z ∈ (U ∩ Ω) \ {x},
      (∃ i, z ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K z ∨
      IsBoundaryFacePoint K z) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, K.isCompact_domain.isClosed.closure_eq ▸ frontier_subset_closure hx_fr⟩} := by
  have hxΩ : x ∈ Ω := K.isCompact_domain.isClosed.closure_eq ▸ frontier_subset_closure hx_fr
  refine isLocalHomeomorphOn_boundary_vertex hΩ hReg hϕ hxΩ hε hU hΦ_bij hΦ_cont hΦ0 hΦ_Ω hΦ_fr ?_
  intro u ⟨hu_ball, hu_ne⟩ hu0
  have hΦu_mem : Φ u ∈ (U ∩ Ω) \ {x} := by
    refine ⟨⟨hΦ_bij.mapsTo hu_ball, (hΦ_Ω u hu_ball).mp hu0⟩, fun h ↦ hu_ne ?_⟩
    exact hΦ_bij.injOn hu_ball (Metric.mem_ball_self hε) (h.trans hΦ0.symm)
  rcases hpunct (Φ u) hΦu_mem with ⟨i, hi⟩ | hintf | hface
  · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
  · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ _ hintf
  · exact isLocalHomeomorphOn_of_isBoundaryFacePoint hReg hϕ _ hface

/-- **Case 3 of Theorem 1 (3D boundary vertex)** (`\label{thm: criterion}`, line 234): at a
boundary vertex `x ∈ frontier Ω` in dimension `3`, `hmaps.restrict (ϕ s₀) Ω Ω` is locally a
homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_boundary_vertex_3D {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition 3 Ω ι} (hReg : IsRegularGrid K)
    {s₀ : ℝ} {ϕ : ℝ → Euc 3 → Euc 3} {ϕElem : ι → ℝ → Euc 3 → Euc 3}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc 3} (hx_fr : x ∈ frontier Ω)
    {ε : ℝ} {U : Set (Euc 3)} {Φ : Euc 3 → Euc 3}
    (hε : 0 < ε) (hU : IsOpen U) (hΦ_bij : Set.BijOn Φ (Metric.ball 0 ε) U)
    (hΦ_cont : ContinuousOn Φ (Metric.ball 0 ε)) (hΦ0 : Φ 0 = x)
    (hΦ_Ω : ∀ u ∈ Metric.ball 0 ε, 0 ≤ u 0 ↔ Φ u ∈ Ω)
    (hΦ_fr : ∀ u ∈ Metric.ball 0 ε, u 0 = 0 ↔ Φ u ∈ frontier Ω)
    (hpunct_pos : ∀ u ∈ Metric.ball 0 ε, 0 < u 0 →
      (∃ i, Φ u ∈ interior (K.elem i)) ∨ IsInteriorInterfacePoint K (Φ u) ∨
      IsInteriorEdgePoint3D K (Φ u))
    (hpunct_zero : ∀ u ∈ Metric.ball 0 ε, u 0 = 0 → u ≠ 0 →
      IsBoundaryFacePoint K (Φ u) ∨ IsBoundaryEdgePoint3D K (Φ u)) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, K.isCompact_domain.isClosed.closure_eq ▸ frontier_subset_closure hx_fr⟩} := by
  have hxΩ : x ∈ Ω := K.isCompact_domain.isClosed.closure_eq ▸ frontier_subset_closure hx_fr
  refine isLocalHomeomorphOn_boundary_vertex hΩ hReg hϕ hxΩ hε hU hΦ_bij hΦ_cont hΦ0 hΦ_Ω hΦ_fr ?_
  intro u ⟨hu_ball, hu_ne⟩ hu0
  rcases eq_or_lt_of_le hu0 with h0 | hpos
  · rcases hpunct_zero u hu_ball h0.symm hu_ne with hface | hedge
    · exact isLocalHomeomorphOn_of_isBoundaryFacePoint hReg hϕ _ hface
    · exact isLocalHomeomorphOn_of_isBoundaryEdgePoint3D hΩ hReg hϕ hedge
  · rcases hpunct_pos u hu_ball hpos with ⟨i, hi⟩ | hintf | hedge
    · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
    · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ _ hintf
    · exact isLocalHomeomorphOn_of_isInteriorEdgePoint3D hΩ hReg.hasNullSkeleton hϕ hedge

end Papers.arxiv_2609_18308
