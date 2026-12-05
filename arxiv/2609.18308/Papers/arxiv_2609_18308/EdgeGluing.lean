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

public import Papers.arxiv_2609_18308.BoundaryPunctured
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Edge-Neighborhood Local-Homeomorphism Gluing in Dimension Three

This module proves that the deformed grid map `ϕ s₀` is a local homeomorphism at every
non-vertex edge point in dimension `3` (`\label{thm: criterion}`, Case 2):

1. Interior edges (`IsInteriorEdgePoint3D`): passing to a Euclidean ball inside the cylindrical
   edge chart `cylindricalDomain η ε` punctured along the `0`-axis `{u | u 1 = 0 ∧ u 2 = 0}` and
   applying `isLocalHomeomorphOn_interior_of_punctured`;
2. Boundary edges (`IsBoundaryEdgePoint3D`): passing to the half-space boundary chart punctured
   along the boundary edge line `{u | u 0 = 0 ∧ u 1 = 0}` and applying
   `isLocalHomeomorphOn_boundary_of_punctured`.

## Main declarations

- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_isInteriorEdgePoint3D`
- `Papers.arxiv_2609_18308.isLocalHomeomorphOn_of_isBoundaryEdgePoint3D`

## Source correspondence

Corresponds to `cas-sc-sample.tex` (`arXiv:2609.18308`),
Section 2, Proof of Theorem 1, Case 2 (lines 197–229).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18308

open Set Topology Metric Filter

private lemma isOpen_cylindricalDomain {η ε : ℝ} : IsOpen (cylindricalDomain η ε) := by
  rw [cylindricalDomain_def]
  have h0 : IsOpen {p : Euc 3 | |p 0| < η} :=
    isOpen_Iio.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).abs
  have h12 : IsOpen {p : Euc 3 | p 1 ^ 2 + p 2 ^ 2 < ε ^ 2} :=
    isOpen_Iio.preimage
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).pow 2).add
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).pow 2))
  exact h0.inter h12

private lemma ball_subset_cylindricalDomain {η ε δ : ℝ} (hη : δ ≤ η) (hε : δ ≤ ε) :
    Metric.ball (0 : Euc 3) δ ⊆ cylindricalDomain η ε := by
  intro u hu
  rw [mem_cylindricalDomain_iff]
  rw [Metric.mem_ball, dist_zero_right] at hu
  have h0 : |u 0| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have hnonneg : 0 ≤ ‖u‖ := norm_nonneg u
  have hlt_sq : ‖u‖ ^ 2 < ε ^ 2 := by nlinarith
  exact ⟨by linarith, by nlinarith [sq_nonneg (u 0)]⟩

/-- **Case 2 of Theorem 1 (interior edge)** (`\label{thm: criterion}`, lines 201–229): at any
interior edge point `x ∈ interior Ω` in dimension `3` (`IsInteriorEdgePoint3D K x`),
`hmaps.restrict (ϕ s₀) Ω Ω` is locally a homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_isInteriorEdgePoint3D {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition 3 Ω ι} (hNull : HasNullSkeleton K)
    {s₀ : ℝ} {ϕ : ℝ → Euc 3 → Euc 3} {ϕElem : ι → ℝ → Euc 3 → Euc 3}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc 3} (hEdge : IsInteriorEdgePoint3D K x) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, interior_subset (isInteriorEdgePoint3D_iff.mp hEdge).1⟩} := by
  obtain ⟨hx_int, L, idx, η, ε, U, Φ, θ, _, hη, hε, _, hU_int, _, _, hΦ_bij, hΦ_cont, _, hΦ0,
    hθ0, _, _, hΦ_punct, hΦ_ray⟩ := isInteriorEdgePoint3D_iff.mp hEdge
  let δ_cyl : ℝ := min η ε
  have hδ_pos : 0 < δ_cyl := lt_min hη hε
  have hball_cyl : Metric.ball (0 : Euc 3) δ_cyl ⊆ cylindricalDomain η ε :=
    ball_subset_cylindricalDomain (min_le_left _ _) (min_le_right _ _)
  let U' : Set (Euc 3) := Φ '' Metric.ball 0 δ_cyl
  have hU'_open : IsOpen U' :=
    Metric.isOpen_ball.image_of_continuousOn_of_injOn (E := Euc 3) (F := Euc 3)
      (hΦ_cont.continuousOn.mono hball_cyl) (hΦ_bij.injOn.mono hball_cyl) rfl
  have hU'_int : U' ⊆ interior Ω := by
    rintro _ ⟨u, hu, rfl⟩
    exact hU_int (hΦ_bij.mapsTo (hball_cyl hu))
  have hΦ'_bij : Set.BijOn Φ (Metric.ball 0 δ_cyl) U' :=
    ⟨Set.mapsTo_image _ _, hΦ_bij.injOn.mono hball_cyl, Set.surjOn_image _ _⟩
  let S : Set (Euc 3) := {u : Euc 3 | u 1 = 0 ∧ u 2 = 0}
  have hS_closed : IsClosed S :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2) continuous_const)
  have h0_S : (0 : Euc 3) ∈ S := ⟨rfl, rfl⟩
  have haxis_elem : ∀ u ∈ cylindricalAxis η, Φ u ∈ K.elem (idx 0) := by
    intro u hu
    rw [mem_cylindricalAxis_iff] at hu
    have hu_cyl : u ∈ cylindricalDomain η ε := by
      rw [mem_cylindricalDomain_iff]
      refine ⟨hu.1, ?_⟩
      rw [hu.2.1, hu.2.2]
      nlinarith [hε]
    rw [← (K.isCompact_elem (idx 0)).isClosed.closure_eq, Metric.mem_closure_iff]
    intro r₀ hr₀_pos
    have hΦ_at_u : ContinuousAt Φ u :=
      hΦ_cont.continuousOn.continuousAt (isOpen_cylindricalDomain.mem_nhds hu_cyl)
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
      (hΦ_at_u.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀_pos)))
    let r₁ : ℝ := min ρ ε / 2
    have hr₁_pos : 0 < r₁ := half_pos (lt_min hρ_pos hε)
    have hr₁_ρ : r₁ < ρ := (half_lt_self (lt_min hρ_pos hε)).trans_le (min_le_left _ _)
    have hr₁_ε : r₁ < ε := (half_lt_self (lt_min hρ_pos hε)).trans_le (min_le_right _ _)
    let p : Euc 3 := cylindricalPoint (u 0) r₁ (θ 0)
    have hp0 : p 0 = u 0 := cylindricalPoint_apply_zero _ _ _
    have hp1 : p 1 = r₁ := by
      dsimp [p]
      rw [cylindricalPoint_apply_one, hθ0, Real.cos_zero, mul_one]
    have hp2 : p 2 = 0 := by
      dsimp [p]
      rw [cylindricalPoint_apply_two, hθ0, Real.sin_zero, mul_zero]
    have hp_ball : p ∈ Metric.ball u ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖p - u‖ ^ 2 = r₁ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hp0, hp1, hp2, hu.2.1, hu.2.2]
        ring
      have hnonneg : 0 ≤ ‖p - u‖ := norm_nonneg _
      nlinarith
    have hp_elem : Φ p ∈ K.elem (idx 0) :=
      hΦ_ray 0 (u 0) r₁ (abs_lt.mp hu.1) ⟨hr₁_pos, hr₁_ε⟩
    refine ⟨Φ p, hp_elem, ?_⟩
    rw [dist_comm]
    exact hρ_sub hp_ball
  have hΦ_S_elem : ∃ i, x ∈ K.elem i ∧ ∀ u ∈ Metric.ball 0 δ_cyl ∩ S, Φ u ∈ K.elem i := by
    refine ⟨idx 0, hΦ0 ▸ haxis_elem 0 (by rw [mem_cylindricalAxis_iff]; simp [hη]), ?_⟩
    intro u ⟨hu_ball, huS⟩
    refine haxis_elem u ?_
    rw [mem_cylindricalAxis_iff]
    exact ⟨(mem_cylindricalDomain_iff.mp (hball_cyl hu_ball)).1, huS⟩
  have hloc : ∀ u (hu : u ∈ Metric.ball 0 δ_cyl \ S),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨Φ u, interior_subset (hU'_int (hΦ'_bij.mapsTo hu.1))⟩} := by
    intro u ⟨hu_ball, hu_nS⟩
    have hu_punct : u ∈ cylindricalDomain η ε \ cylindricalAxis η := by
      refine ⟨hball_cyl hu_ball, fun hu_ax ↦ hu_nS ?_⟩
      rw [mem_cylindricalAxis_iff] at hu_ax
      exact hu_ax.2
    rcases hΦ_punct u hu_punct with ⟨i, hi⟩ | hintf
    · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
    · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ _ hintf
  refine isLocalHomeomorphOn_interior_of_punctured hΩ hNull hϕ hx_int hδ_pos hU'_int
    hΦ'_bij (hΦ_cont.continuousOn.mono hball_cyl) hΦ0 hS_closed h0_S hΦ_S_elem hloc ?_
  intro V hV_open hV_conn
  exact isConnected_open_sdiff_coordLine (show (1 : Fin 3) ≠ 2 by decide) hV_open hV_conn

/-- **Case 2 of Theorem 1 (boundary edge)** (`\label{thm: criterion}`, line 201): at any
boundary edge point `x ∈ frontier Ω` in dimension `3` (`IsBoundaryEdgePoint3D K x`),
`hmaps.restrict (ϕ s₀) Ω Ω` is locally a homeomorphism at `⟨x, hxΩ⟩`. -/
theorem isLocalHomeomorphOn_of_isBoundaryEdgePoint3D {Ω : Set (Euc 3)} {ι : Type*} [Finite ι]
    (hΩ : IsCompactDomain Ω) {K : GridDecomposition 3 Ω ι} (hReg : IsRegularGrid K)
    {s₀ : ℝ} {ϕ : ℝ → Euc 3 → Euc 3} {ϕElem : ι → ℝ → Euc 3 → Euc 3}
    (hϕ : IsGridDeformation K s₀ ϕ ϕElem)
    {x : Euc 3} (hEdge : IsBoundaryEdgePoint3D K x) :
    IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
      {⟨x, K.isCompact_domain.isClosed.closure_eq ▸
        frontier_subset_closure (isBoundaryEdgePoint3D_iff.mp hEdge).1⟩} := by
  obtain ⟨hx_fr, ε, U, Φ, hε, hU, _, hΦ_bij, hΦ_cont, hΦ0, hΦ_Ω, _, hΦ_fr,
    hEdge_elem, hEdge_pos, hEdge_zero⟩ := isBoundaryEdgePoint3D_iff.mp hEdge
  have hxΩ : x ∈ Ω := K.isCompact_domain.isClosed.closure_eq ▸ frontier_subset_closure hx_fr
  let S : Set (Euc 3) := {u : Euc 3 | u 0 = 0 ∧ u 1 = 0}
  have hS_closed : IsClosed S :=
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0) continuous_const).inter
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1) continuous_const)
  have h0_S : (0 : Euc 3) ∈ S := ⟨rfl, rfl⟩
  have hS_0 : ∀ u ∈ S, u 0 = 0 := fun _ hu ↦ hu.1
  have hΦ_S_elem : ∃ i, x ∈ K.elem i ∧ ∀ u ∈ Metric.ball 0 ε ∩ S, Φ u ∈ K.elem i := by
    have hxU : x ∈ ⋃ i, K.elem i := by rw [K.iUnion_elem]; exact hxΩ
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hxU
    exact ⟨i, hxi, fun u ⟨hu_ball, huS⟩ ↦ hEdge_elem i hxi u hu_ball huS.1 huS.2⟩
  have hloc_half : ∀ u (hu : u ∈ Metric.ball 0 ε \ S) (hu0 : 0 ≤ u 0),
      IsLocalHomeomorphOn (hϕ.mapsTo_domain_s₀.restrict (ϕ s₀) Ω Ω)
        {⟨Φ u, (hΦ_Ω u hu.1).mp hu0⟩} := by
    intro u ⟨hu_ball, hu_nS⟩ hu0
    rcases eq_or_lt_of_le hu0 with h0 | hpos
    · have hu1 : u 1 ≠ 0 := fun hu1 ↦ hu_nS ⟨h0.symm, hu1⟩
      exact isLocalHomeomorphOn_of_isBoundaryFacePoint hReg hϕ _ (hEdge_zero u hu_ball h0.symm hu1)
    · rcases hEdge_pos u hu_ball hpos with ⟨i, hi⟩ | hintf
      · exact isLocalHomeomorphOn_of_mem_interior_elem hϕ hi
      · exact isLocalHomeomorphOn_of_isInteriorInterfacePoint hϕ _ hintf
  refine isLocalHomeomorphOn_boundary_of_punctured hΩ hReg hϕ hxΩ hε hU hΦ_bij hΦ_cont hΦ0
    hΦ_Ω hΦ_fr hS_closed h0_S hS_0 hΦ_S_elem hloc_half ?_
  intro V hV_open hV_conn
  exact isConnected_open_sdiff_coordLine (show (0 : Fin 3) ≠ 1 by decide) hV_open hV_conn

end Papers.arxiv_2609_18308
