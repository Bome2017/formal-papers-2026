module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Meyer, "Finite convexification by
   Minkowski summation", arXiv:2610.26744, https://arxiv.org/abs/2610.26744. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_26744.Defs

import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Supporting Hyperplanes and Lower-Dimensional Convexifiers

Formalization of the boundary supporting-hyperplane theorem and Section 2.2
("Lower dimensional convexifiers") of Mark Meyer's paper
"Finite convexification by Minkowski summation" (`arXiv:2610.26744`):

- **Boundary supporting hyperplanes**: `exists_mem_exposedSet_of_mem_frontier` and
  `frontier_eq_iUnion_exposedSet`, showing that for a compact convex set
  $C \subset \mathbb{R}^n$, $\partial C = \bigcup_{u \in \mathbb{S}^{n-1}} C_u$.
- **Proposition 2.2 (`proposition_hausdorff_distance_finite_condition`)**: For a nonempty compact
  convex set $G \subset \mathbb{R}^n$ with $\dim(G) \ge 1$ and $0 \in \mathrm{relint}(G)$, and a
  nonempty compact set $A \subset \mathbb{R}^n$, $\rho^{(G)}(A) < \infty$ if and only if
  $(x + \mathrm{aff}(G)) \cap A \ne \varnothing$ for every $x \in \mathrm{conv}(A)$.
- **Corollary 2.3 (`corollary_projection_covering_condition`)**: Under the same hypotheses,
  $\rho^{(G)}(A) < \infty$ if and only if $P_{\mathrm{aff}(G)^\perp}(A)$ is convex.

## Main declarations

- `Papers.arxiv_2610_26744.exists_mem_exposedSet_of_mem_frontier`
- `Papers.arxiv_2610_26744.frontier_eq_iUnion_exposedSet`
- `Papers.arxiv_2610_26744.proposition_hausdorff_distance_finite_condition`
- `Papers.arxiv_2610_26744.corollary_projection_covering_condition`

## Source correspondence

Compiled source:
`generalized_schneider_index/2_MEYER_generalized_index.tex`
(`arXiv:2610.26744`).

- Section 2.1 (Equation (7), line 122): `exists_mem_exposedSet_of_mem_frontier`,
  `frontier_eq_iUnion_exposedSet`.
- Section 2.2, Proposition 2.2 (`\label{theorem:hausdorff_distance_finite_condition}`,
  lines 131–165): `proposition_hausdorff_distance_finite_condition`.
- Section 2.2, Corollary 2.3 (`\label{corollary:projection_covering_condition}`,
  lines 167–176): `corollary_projection_covering_condition`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Metric
open scoped Pointwise RealInnerProductSpace ENNReal

namespace Papers.arxiv_2610_26744

/-! ### 1. Supporting hyperplanes at boundary points -/

section BoundarySupportingHyperplanes

private lemma exists_nonzero_normal_of_mem_frontier {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier C) :
    ∃ w : EuclideanSpace ℝ (Fin n), w ≠ 0 ∧ ∀ y ∈ C, ⟪y, w⟫ ≤ ⟪x, w⟫ := by
  have hxC : x ∈ C := hC_comp.isClosed.closure_eq ▸ hx.1
  have hx_not_int : x ∉ _root_.interior C := hx.2
  by_cases hint : (_root_.interior C).Nonempty
  · obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC_conv.interior isOpen_interior hx_not_int
    let w : EuclideanSpace ℝ (Fin n) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f
    have hinner : ∀ z : EuclideanSpace ℝ (Fin n), ⟪z, w⟫ = f z := fun z ↦ by
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    have hw_ne : w ≠ 0 := by
      obtain ⟨a, ha⟩ := hint
      intro hw0
      have hlt := hf a ha
      rw [← hinner a, ← hinner x, hw0, inner_zero_right, inner_zero_right] at hlt
      exact lt_irrefl 0 hlt
    have hcl_int : closure (_root_.interior C) = closure C :=
      hC_conv.closure_interior_eq_closure_of_nonempty_interior hint
    have hclosed : IsClosed {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫ ≤ ⟪x, w⟫} :=
      isClosed_le (continuous_id.inner continuous_const) continuous_const
    have hsub_int : _root_.interior C ⊆ {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫ ≤ ⟪x, w⟫} := by
      intro a ha
      simp only [mem_ofPred_eq, hinner]
      exact (hf a ha).le
    have hsub_cl : closure (_root_.interior C) ⊆
        {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫ ≤ ⟪x, w⟫} :=
      hclosed.closure_subset_iff.mpr hsub_int
    refine ⟨w, hw_ne, fun y hy ↦ hsub_cl ?_⟩
    rw [hcl_int]
    exact subset_closure hy
  · rw [not_nonempty_iff_eq_empty] at hint
    have haff_ne_top : affineSpan ℝ C ≠ ⊤ := by
      intro htop
      have hne := (hC_conv.interior_nonempty_iff_affineSpan_eq_top).mpr htop
      rw [hint] at hne
      exact not_nonempty_empty hne
    set F : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ C
    have hF_ne_top : F ≠ ⊤ := by
      intro hFtop
      apply haff_ne_top
      rw [eq_top_iff]
      rintro z -
      have hmem_dir : z -ᵥ x ∈ (affineSpan ℝ C).direction := by
        rw [direction_affineSpan]
        change z -ᵥ x ∈ F
        rw [hFtop]
        trivial
      simpa using AffineSubspace.vadd_mem_of_mem_direction hmem_dir (subset_affineSpan ℝ C hxC)
    have hF_lt : Module.finrank ℝ F < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
      Submodule.finrank_lt hF_ne_top
    have hsum := Submodule.finrank_add_finrank_orthogonal F
    have horth_pos : 0 < Module.finrank ℝ Fᗮ := by omega
    have horth_ne_bot : Fᗮ ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at horth_pos
      exact lt_irrefl 0 horth_pos
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    refine ⟨w, hw_ne, fun y hy ↦ ?_⟩
    have hyx_mem : y - x ∈ F := by
      change y - x ∈ vectorSpan ℝ C
      rw [vectorSpan_def]
      exact Submodule.subset_span (vsub_mem_vsub hy hxC)
    have hinner_zero : ⟪y - x, w⟫ = 0 := F.inner_right_of_mem_orthogonal hyx_mem hw_orth
    rw [inner_sub_left, sub_eq_zero] at hinner_zero
    exact hinner_zero.le

/-- Every topological boundary point of a compact convex set $C \subset \mathbb{R}^n$ belongs to
the exposed set $C_u$ for some unit vector $u \in \mathbb{S}^{n-1}$. -/
theorem exists_mem_exposedSet_of_mem_frontier {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier C) :
    ∃ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, x ∈ exposedSet C u := by
  have hxC : x ∈ C := hC_comp.isClosed.closure_eq ▸ hx.1
  obtain ⟨w, hw_ne, hmax⟩ := exists_nonzero_normal_of_mem_frontier hC_comp hC_conv hx
  have hwnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let u : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu_sphere : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hwnorm_pos.ne'
  refine ⟨u, hu_sphere, ?_⟩
  rw [mem_exposedSet_iff hC_comp ⟨x, hxC⟩]
  refine ⟨hxC, fun y hy ↦ ?_⟩
  simp only [u, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hmax y hy) (inv_nonneg.mpr (norm_nonneg w))

private lemma exposedSet_subset_frontier {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} (hC_comp : IsCompact C)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    exposedSet C u ⊆ frontier C := by
  intro x hx
  have hxC : x ∈ C := exposedSet_subset C u hx
  refine ⟨subset_closure hxC, fun hx_int ↦ ?_⟩
  rw [mem_exposedSet_iff hC_comp ⟨x, hxC⟩] at hx
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx_int
  obtain ⟨ε, hε, hball⟩ := hx_int
  have hunorm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
  let y : EuclideanSpace ℝ (Fin n) := x + (ε / 2) • u
  have hy_ball : y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : y - x = (ε / 2) • u := by simp [y]
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε), hunorm, mul_one]
    exact half_lt_self hε
  have hle : ⟪y, u⟫ ≤ ⟪x, u⟫ := hx.2 y (hball hy_ball)
  have hgt : ⟪x, u⟫ < ⟪y, u⟫ := by
    simp only [y, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hunorm,
      one_pow, mul_one]
    linarith [half_pos hε]
  exact not_lt_of_ge hle hgt

/-- Equation (7): For a compact convex set $C \subset \mathbb{R}^n$, its topological boundary is
the union of its exposed sets over all unit directions $u \in \mathbb{S}^{n-1}$. -/
theorem frontier_eq_iUnion_exposedSet {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) :
    frontier C =
      ⋃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, exposedSet C u.1 := by
  ext x
  simp only [mem_iUnion, Subtype.exists, exists_prop]
  exact ⟨fun hx ↦ exists_mem_exposedSet_of_mem_frontier hC_comp hC_conv hx,
    fun ⟨u, hu, hxu⟩ ↦ exposedSet_subset_frontier hC_comp hu hxu⟩

end BoundarySupportingHyperplanes

/-! ### 2. Lower-dimensional convexifiers (Proposition 2.2 and Corollary 2.3) -/

section LowerDimensionalConvexifiers

private lemma coe_affineSpan_eq_vectorSpan_of_zero_mem {E : Type*} [AddCommGroup E] [Module ℝ E]
    {G : Set E} (h0 : (0 : E) ∈ affineSpan ℝ G) :
    (affineSpan ℝ G : Set E) = (vectorSpan ℝ G : Set E) := by
  ext v
  constructor
  · intro hv
    rw [SetLike.mem_coe, ← direction_affineSpan]
    simpa using AffineSubspace.vsub_mem_direction hv h0
  · intro hv
    rw [SetLike.mem_coe] at hv ⊢
    rw [← direction_affineSpan] at hv
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv h0

private lemma exists_closedBall_subset_of_zero_mem_intrinsicInterior {n : ℕ}
    {G : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ G) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ vectorSpan ℝ G, ‖v‖ ≤ r → v ∈ G := by
  set F : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ G
  have h0G : (0 : EuclideanSpace ℝ (Fin n)) ∈ G := intrinsicInterior_subset h0
  let projG : Set F := F.orthogonalProjectionOnto '' G
  have hmem_projG_iff : ∀ v : F, v ∈ projG ↔ (v : EuclideanSpace ℝ (Fin n)) ∈ G := by
    intro v
    constructor
    · rintro ⟨g, hg, rfl⟩
      have hgF : g ∈ F := by
        simpa using (show g - 0 ∈ vectorSpan ℝ G from
          vectorSpan_def ℝ G ▸ Submodule.subset_span (vsub_mem_vsub hg h0G))
      have hproj := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨g, hgF⟩
      exact (congr_arg Subtype.val hproj).symm ▸ hg
    · intro hvG
      refine ⟨(v : EuclideanSpace ℝ (Fin n)), hvG, ?_⟩
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  have h0_int_projG : (0 : F) ∈ _root_.interior projG := by
    rw [mem_intrinsicInterior] at h0
    obtain ⟨y, hy_int, hy0⟩ := h0
    let φ : F → affineSpan ℝ G := fun v ↦
      ⟨(v : EuclideanSpace ℝ (Fin n)), by
        rw [← SetLike.mem_coe, coe_affineSpan_eq_vectorSpan_of_zero_mem (subset_affineSpan ℝ G h0G)]
        exact v.2⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk continuous_subtype_val _
    have hy_eq : φ 0 = y := Subtype.ext hy0.symm
    have hpre :
        φ ⁻¹' _root_.interior ((↑) ⁻¹' G : Set (affineSpan ℝ G)) ⊆ _root_.interior projG := by
      refine interior_maximal ?_ (isOpen_interior.preimage hφ_cont)
      intro v hv
      have hv' : φ v ∈ ((↑) ⁻¹' G : Set (affineSpan ℝ G)) := interior_subset hv
      rw [hmem_projG_iff]
      exact hv'
    exact hpre (by simpa [hy_eq] using hy_int)
  have hproj_comp : IsCompact projG := hG_comp.image F.orthogonalProjectionOnto.continuous
  have hproj_ne : projG.Nonempty := hG_ne.image _
  have hproj_conv : Convex ℝ projG := hG_conv.linear_image F.orthogonalProjectionOnto.toLinearMap
  have hF_pos : 0 < Module.finrank ℝ F := by omega
  have hF_nontriv : Nontrivial F := Module.nontrivial_of_finrank_pos hF_pos
  have hfr_ne : (frontier projG).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hsub_int : projG ⊆ _root_.interior projG := by
      intro z hz
      by_contra hz_not
      have hz_fr : z ∈ frontier projG := ⟨subset_closure hz, hz_not⟩
      rw [hempty] at hz_fr
      exact hz_fr
    have hopen : IsOpen projG := isOpen_iff_mem_nhds.mpr fun z hz ↦
      mem_interior_iff_mem_nhds.mp (hsub_int hz)
    have huniv : projG = Set.univ :=
      IsClopen.eq_univ ⟨hproj_comp.isClosed, hopen⟩ hproj_ne
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hproj_comp.isBounded
    obtain ⟨w, hw0⟩ := exists_ne (0 : F)
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let z : F := ((|R| + 1) / ‖w‖) • w
    have hz_mem : z ∈ projG := by
      rw [huniv]
      trivial
    have hz_norm : ‖z‖ = |R| + 1 := by
      simp only [z, norm_smul, Real.norm_eq_abs, abs_div, abs_norm]
      rw [abs_of_pos (by positivity)]
      exact div_mul_cancel₀ _ hwnorm.ne'
    have hle := hR z hz_mem
    linarith [le_abs_self R]
  have hfr_comp : IsCompact (frontier projG) :=
    hproj_comp.of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans_eq hproj_comp.isClosed.closure_eq)
  obtain ⟨y₀, hy₀_fr, hy₀_min⟩ := hfr_comp.exists_isMinOn hfr_ne continuous_norm.continuousOn
  have hy₀_ne : y₀ ≠ 0 := by
    rintro rfl
    exact hy₀_fr.2 h0_int_projG
  let r : ℝ := ‖y₀‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hy₀_ne
  refine ⟨r, hr_pos, fun v hvF hvr ↦ ?_⟩
  rw [← hmem_projG_iff ⟨v, hvF⟩]
  by_contra hv_not
  let S : Set ℝ := Icc (0 : ℝ) 1 ∩ {t : ℝ | t • (⟨v, hvF⟩ : F) ∈ projG}
  have h0_projG : (0 : F) ∈ projG := interior_subset h0_int_projG
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by
    change (0 : ℝ) • (⟨v, hvF⟩ : F) ∈ projG
    rw [zero_smul]
    exact h0_projG⟩
  have hS_comp : IsCompact S := isCompact_Icc.inter_right
    (hproj_comp.isClosed.preimage (continuous_id.smul continuous_const))
  let t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_comp.sSup_mem hS_ne
  have ht₀_le_one : t₀ ≤ 1 := ht₀_mem.1.2
  have ht₀_nonneg : 0 ≤ t₀ := ht₀_mem.1.1
  have ht₀_proj : t₀ • (⟨v, hvF⟩ : F) ∈ projG := ht₀_mem.2
  have ht₀_lt_one : t₀ < 1 := by
    refine lt_of_le_of_ne ht₀_le_one fun heq ↦ hv_not ?_
    simpa [heq] using ht₀_proj
  have ht₀_fr : t₀ • (⟨v, hvF⟩ : F) ∈ frontier projG := by
    refine ⟨subset_closure ht₀_proj, fun hint_pt ↦ ?_⟩
    have hcont : ContinuousAt (fun t : ℝ ↦ t • (⟨v, hvF⟩ : F)) t₀ :=
      (continuous_id.smul continuous_const).continuousAt
    have hnhds : {t : ℝ | t • (⟨v, hvF⟩ : F) ∈ _root_.interior projG} ∈ 𝓝 t₀ :=
      hcont (isOpen_interior.mem_nhds hint_pt)
    rw [Metric.mem_nhds_iff] at hnhds
    obtain ⟨δ, hδ, hball⟩ := hnhds
    let t₁ : ℝ := t₀ + min (δ / 2) ((1 - t₀) / 2)
    have ht₁_gt : t₀ < t₁ := by
      have hpos : 0 < min (δ / 2) ((1 - t₀) / 2) :=
        lt_min (half_pos hδ) (half_pos (sub_pos.mpr ht₀_lt_one))
      linarith
    have ht₁_le_one : t₁ ≤ 1 := by
      have hle : min (δ / 2) ((1 - t₀) / 2) ≤ (1 - t₀) / 2 := min_le_right _ _
      linarith
    have ht₁_dist : dist t₁ t₀ < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht₁_gt)]
      have hle : min (δ / 2) ((1 - t₀) / 2) ≤ δ / 2 := min_le_left _ _
      linarith [half_lt_self hδ]
    have ht₁_int : t₁ • (⟨v, hvF⟩ : F) ∈ _root_.interior projG := hball ht₁_dist
    have ht₁_proj : t₁ • (⟨v, hvF⟩ : F) ∈ projG := interior_subset ht₁_int
    have ht₁_mem_S : t₁ ∈ S := ⟨⟨by linarith, ht₁_le_one⟩, ht₁_proj⟩
    exact not_lt_of_ge (le_csSup hS_comp.bddAbove ht₁_mem_S) ht₁_gt
  have hr_le : r ≤ ‖t₀ • (⟨v, hvF⟩ : F)‖ := hy₀_min ht₀_fr
  have hnorm_t₀ : ‖t₀ • (⟨v, hvF⟩ : F)‖ = t₀ * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht₀_nonneg]
    rfl
  rw [hnorm_t₀] at hr_le
  have ht₀_pos : 0 < t₀ := by
    refine lt_of_le_of_ne ht₀_nonneg fun heq ↦ ?_
    rw [← heq, zero_mul] at hr_le
    linarith
  have hmul_lt : t₀ * ‖v‖ < r := by
    calc t₀ * ‖v‖ ≤ t₀ * r := mul_le_mul_of_nonneg_left hvr ht₀_nonneg
      _ < 1 * r := mul_lt_mul_of_pos_right ht₀_lt_one hr_pos
      _ = r := one_mul r
  linarith

/-- Proposition 2.2:
For a nonempty compact convex set $G \subset \mathbb{R}^n$ with $\dim(G) \ge 1$ and
$0 \in \mathrm{relint}(G)$, and a nonempty compact set $A \subset \mathbb{R}^n$, the covering
radius $\rho^{(G)}(A)$ is finite if and only if $(x + \mathrm{aff}(G)) \cap A \ne \varnothing$
for every $x \in \mathrm{conv}(A)$. -/
theorem proposition_hausdorff_distance_finite_condition {n : ℕ}
    {G A : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ G)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    coveringRadius G A < ⊤ ↔
      ∀ x ∈ convexHull ℝ A,
        (((fun y ↦ x + y) '' (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin n)))) ∩ A).Nonempty := by
  have h0G : (0 : EuclideanSpace ℝ (Fin n)) ∈ G := intrinsicInterior_subset h0
  have haff_eq : (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin n))) =
      (vectorSpan ℝ G : Set (EuclideanSpace ℝ (Fin n))) :=
    coe_affineSpan_eq_vectorSpan_of_zero_mem (subset_affineSpan ℝ G h0G)
  constructor
  · intro hcov x hx
    obtain ⟨t, _, hsub⟩ := coveringRadius_lt_top_iff.mp hcov
    obtain ⟨a, ha, _, ⟨g, hg, rfl⟩, hax⟩ := hsub hx
    dsimp only at hax
    have hg_span : g ∈ vectorSpan ℝ G := by
      rw [← SetLike.mem_coe, ← haff_eq]
      exact subset_affineSpan ℝ G hg
    have hdiff_span : a - x ∈ vectorSpan ℝ G := by
      have heq : a - x = (-t) • g := by
        rw [neg_smul]
        exact sub_eq_iff_eq_add.mpr (by rw [← hax]; abel)
      rw [heq]
      exact (vectorSpan ℝ G).smul_mem (-t) hg_span
    refine ⟨a, ⟨a - x, ?_, add_sub_cancel x a⟩, ha⟩
    rw [haff_eq]
    exact hdiff_span
  · intro hinter
    obtain ⟨r, hr_pos, hball⟩ :=
      exists_closedBall_subset_of_zero_mem_intrinsicInterior hG_comp hG_ne hG_conv hG_dim h0
    have hcA_comp : IsCompact (convexHull ℝ A) := IsCompact.convexHull hA_comp
    have hcont_norm :
        Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖p.1 - p.2‖) :=
      (continuous_fst.sub continuous_snd).norm
    obtain ⟨p₀, _, hp₀_max⟩ :=
      (hcA_comp.prod hA_comp).exists_isMaxOn (hA_ne.convexHull.prod hA_ne)
        hcont_norm.continuousOn
    let D : ℝ := ‖p₀.1 - p₀.2‖ + 1
    have hD_pos : 0 < D := by positivity
    have hsub : convexHull ℝ A ⊆ A + (D / r) • G := by
      intro x hx
      obtain ⟨a, ⟨y, hy_aff, hyx⟩, haA⟩ := hinter x hx
      dsimp only at hyx
      have hy_span : y ∈ vectorSpan ℝ G := by
        rw [← SetLike.mem_coe, ← haff_eq]
        exact hy_aff
      have hxy_eq : x - a = -y := sub_eq_iff_eq_add.mpr (by rw [← hyx]; abel)
      have hdiff_span : x - a ∈ vectorSpan ℝ G := by
        rw [hxy_eq]
        exact (vectorSpan ℝ G).neg_mem hy_span
      have hdist_le : ‖x - a‖ ≤ D := by
        have hle : ‖x - a‖ ≤ ‖p₀.1 - p₀.2‖ := hp₀_max (a := (x, a)) (mk_mem_prod hx haA)
        linarith
      let g : EuclideanSpace ℝ (Fin n) := (r / D) • (x - a)
      have hg_span : g ∈ vectorSpan ℝ G := (vectorSpan ℝ G).smul_mem (r / D) hdiff_span
      have hg_norm : ‖g‖ ≤ r := by
        simp only [g, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr_pos, abs_of_pos hD_pos]
        calc (r / D) * ‖x - a‖ ≤ (r / D) * D :=
              mul_le_mul_of_nonneg_left hdist_le (div_nonneg hr_pos.le hD_pos.le)
          _ = r := div_mul_cancel₀ r hD_pos.ne'
      have hgG : g ∈ G := hball g hg_span hg_norm
      refine ⟨a, haA, (D / r) • g, ⟨g, hgG, rfl⟩, ?_⟩
      have hscale : (D / r) • g = x - a := by
        simp only [g, smul_smul]
        rw [div_mul_div_cancel₀ hr_pos.ne', div_self hD_pos.ne', one_smul]
      rw [hscale]
      exact add_sub_cancel a x
    exact (coveringRadius_le_of_subset (div_pos hD_pos hr_pos) hsub).trans_lt ENNReal.ofReal_lt_top

/-- Corollary 2.3:
Under the hypotheses of Proposition 2.2, $\rho^{(G)}(A) < \infty$ if and only if the orthogonal
projection $P_{\mathrm{aff}(G)^\perp}(A)$ is a convex set. -/
theorem corollary_projection_covering_condition {n : ℕ}
    {G A : Set (EuclideanSpace ℝ (Fin n))}
    (hG_comp : IsCompact G) (hG_ne : G.Nonempty) (hG_conv : Convex ℝ G)
    (hG_dim : 1 ≤ Module.finrank ℝ (vectorSpan ℝ G))
    (h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ intrinsicInterior ℝ G)
    (hA_comp : IsCompact A) (hA_ne : A.Nonempty) :
    coveringRadius G A < ⊤ ↔
      Convex ℝ ((vectorSpan ℝ G)ᗮ.orthogonalProjectionOnto '' A) := by
  rw [proposition_hausdorff_distance_finite_condition hG_comp hG_ne hG_conv hG_dim h0 hA_comp hA_ne]
  have h0G : (0 : EuclideanSpace ℝ (Fin n)) ∈ G := intrinsicInterior_subset h0
  have haff_eq : (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin n))) =
      (vectorSpan ℝ G : Set (EuclideanSpace ℝ (Fin n))) :=
    coe_affineSpan_eq_vectorSpan_of_zero_mem (subset_affineSpan ℝ G h0G)
  set F : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := vectorSpan ℝ G
  let P : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Fᗮ := Fᗮ.orthogonalProjectionOnto.toLinearMap
  have hproj_eq_iff : ∀ x a : EuclideanSpace ℝ (Fin n),
      P a = P x ↔ a ∈ (fun y ↦ x + y) '' (F : Set (EuclideanSpace ℝ (Fin n))) := by
    intro x a
    constructor
    · intro hpa
      have hsub_zero : Fᗮ.orthogonalProjectionOnto (a - x) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr hpa
      rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
        at hsub_zero
      exact ⟨a - x, hsub_zero, add_sub_cancel x a⟩
    · rintro ⟨y, hyF, rfl⟩
      have hy_orth : Fᗮ.orthogonalProjectionOnto y = 0 := by
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
        exact Submodule.le_orthogonal_orthogonal F hyF
      change Fᗮ.orthogonalProjectionOnto (x + y) = Fᗮ.orthogonalProjectionOnto x
      rw [map_add, hy_orth, add_zero]
  have hall_iff :
      (∀ x ∈ convexHull ℝ A,
        (((fun y ↦ x + y) '' (affineSpan ℝ G : Set (EuclideanSpace ℝ (Fin n)))) ∩ A).Nonempty) ↔
        P '' convexHull ℝ A ⊆ P '' A := by
    constructor
    · intro h r hr
      obtain ⟨x, hx, rfl⟩ := hr
      obtain ⟨a, ha_img, haA⟩ := h x hx
      rw [haff_eq] at ha_img
      exact ⟨a, haA, (hproj_eq_iff x a).mpr ha_img⟩
    · intro hsub x hx
      obtain ⟨a, haA, hpa⟩ := hsub ⟨x, hx, rfl⟩
      refine ⟨a, ?_, haA⟩
      rw [haff_eq]
      exact (hproj_eq_iff x a).mp hpa
  rw [hall_iff, LinearMap.image_convexHull]
  exact ⟨fun hsub ↦ (Subset.antisymm hsub (subset_convexHull ℝ (P '' A))) ▸
      convex_convexHull ℝ (P '' A),
    fun hconv ↦ hconv.convexHull_eq.subset⟩

end LowerDimensionalConvexifiers

end Papers.arxiv_2610_26744
