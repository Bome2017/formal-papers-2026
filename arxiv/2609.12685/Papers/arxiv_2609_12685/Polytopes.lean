module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Segal, "Self-dual sets up to a
   translation: a negative answer to Milman's question", arXiv:2609.12685,
   https://arxiv.org/abs/2609.12685. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Geometry.Convex.Polar
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.Analysis.PolyhedralBanach.Polytope
import Mathlib.Analysis.Convex.Topology
import PaperLib.Geometry.Convex.PolarSection
import PaperLib.Geometry.Convex.Polytope.NormalCone
import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

/-!
# Polytope Polarity Rigidity under Minkowski Addition

This module formalizes the positive rigidity result for convex polytopes from Alex Segal's
preprint *Self-dual sets up to a translation: a negative answer to Milman's question*
(`arXiv:2609.12685`): if `K, T ⊂ ℝⁿ` are convex polytopes containing the origin in their
interiors and `K + T = Kᵒ + Tᵒ`, then `K = Tᵒ`.

The proof introduces the radial-support difference functional `F_K(u) = h_K(u) - (ρ_K(u))⁻¹`,
shows that `F_K` ascends strictly when passing from a unit outer normal `u` to the normalized
direction `v = ‖x‖⁻¹ • x` of any distinct support point `x ∈ ∂K`, establishes a sign-flipping
property for `h_K - h_T` when `F_K = F_T` on the unit sphere, and derives a contradiction via
the finiteness of vertex directions of `K` and `Tᵒ`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `\label{thm-main-polyopes}`: `eq_polarBody_of_add_eq_add_polarBody`.
- Section 2 ($F_K = h_K - \rho_K^{-1}$, support points): `radialDiffFun`,
  `radialDiffFun_eq_of_add_polarBody_eq`,
  `radialDiffFun_eq_polarBody_of_add_eq`, `IsSupportPoint`,
  `radialDiffFun_le_radial_dir_of_isSupportPoint`,
  `supportFun_sub_lt_zero_and_radialDiffFun_lt_of_pos`,
  `supportFun_sub_pos_and_radialDiffFun_lt_of_neg`.
-/

namespace Papers.arxiv_2609_12685

public section

/-- The radial-support difference functional `F_K(u) = h_K(u) - (ρ_K(u))⁻¹` defined for a convex
body `K` in a real inner product space and a vector `u`. -/
noncomputable def radialDiffFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) : ℝ :=
  K.innerSupportFun u - (Convex.radialFun (K : Set E) u)⁻¹

/-- Definitional unfolding of `radialDiffFun`. -/
theorem radialDiffFun_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) :
    radialDiffFun K = fun u ↦ K.innerSupportFun u - (Convex.radialFun (K : Set E) u)⁻¹ := by
  funext u
  rw [radialDiffFun]

/-- Evaluation of `radialDiffFun` at a vector `u`. -/
@[simp]
theorem radialDiffFun_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u : E) :
    radialDiffFun K u = K.innerSupportFun u - (Convex.radialFun (K : Set E) u)⁻¹ := by
  rw [radialDiffFun]

private theorem innerSupportFun_add_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K L : ConvexBody E) (u : E) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  rw [ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.innerSupportFun_eq_supportFun_toDual,
    ConvexBody.supportFun_add]

/-- If `K + Tᵒ = Kᵒ + T` for convex bodies `K, T` containing the origin in their interiors, then
`F_K(u) = F_T(u)` for every nonzero `u`. -/
theorem radialDiffFun_eq_of_add_polarBody_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K T : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) (hT0 : (0 : E) ∈ interior (T : Set E))
    (heq : K + T.polarBody hT0 = K.polarBody hK0 + T) :
    ∀ u : E, u ≠ 0 → radialDiffFun K u = radialDiffFun T u := by
  intro u hu
  have h_supp : (K + T.polarBody hT0).innerSupportFun u = (K.polarBody hK0 + T).innerSupportFun u :=
    congrArg (fun C : ConvexBody E ↦ C.innerSupportFun u) heq
  rw [innerSupportFun_add_eq, innerSupportFun_add_eq,
    ConvexBody.innerSupportFun_polarBody_eq_inv_radialFun K hK0 hu,
    ConvexBody.innerSupportFun_polarBody_eq_inv_radialFun T hT0 hu] at h_supp
  simp only [radialDiffFun_apply]
  linarith

/-- If `K + T = Kᵒ + Tᵒ` for convex bodies `K, T` containing the origin in their interiors, then
`F_K(u) = F_{Tᵒ}(u)` for every nonzero `u`. -/
theorem radialDiffFun_eq_polarBody_of_add_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K T : ConvexBody E}
    (hK0 : (0 : E) ∈ interior (K : Set E)) (hT0 : (0 : E) ∈ interior (T : Set E))
    (heq : K + T = K.polarBody hK0 + T.polarBody hT0) :
    ∀ u : E, u ≠ 0 → radialDiffFun K u = radialDiffFun (T.polarBody hT0) u := by
  have hT'0 : (0 : E) ∈ interior (T.polarBody hT0 : Set E) := T.zero_mem_interior_polarBody hT0
  have heq' : K + (T.polarBody hT0).polarBody hT'0 = K.polarBody hK0 + T.polarBody hT0 := by
    rw [T.polarBody_polarBody hT0]
    exact heq
  exact radialDiffFun_eq_of_add_polarBody_eq hK0 hT'0 heq'

/-- A point `x` in the boundary of a convex body `K` is a support point of `K` with outer normal
`u` if `⟪x, u⟫ = h_K(u)`. -/
def IsSupportPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u x : E) : Prop :=
  x ∈ frontier (K : Set E) ∧ inner ℝ x u = K.innerSupportFun u

/-- Definitional unfolding of `IsSupportPoint`. -/
theorem isSupportPoint_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) (u x : E) :
    IsSupportPoint K u x = (x ∈ frontier (K : Set E) ∧ inner ℝ x u = K.innerSupportFun u) := by
  rw [IsSupportPoint]

/-- Characterization of `IsSupportPoint`. -/
@[simp]
theorem isSupportPoint_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {u x : E} :
    IsSupportPoint K u x ↔ x ∈ frontier (K : Set E) ∧ inner ℝ x u = K.innerSupportFun u := by
  rw [IsSupportPoint]

/-- Every support point of `K` belongs to `K`. -/
theorem IsSupportPoint.mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {u x : E} (hx : IsSupportPoint K u x) : x ∈ K := by
  change x ∈ (K : Set E)
  rw [← K.isCompact.isClosed.closure_eq]
  exact hx.1.1

/-- No support point of `K` lies in the interior of `K`. -/
theorem IsSupportPoint.notMem_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} {u x : E} (hx : IsSupportPoint K u x) : x ∉ interior (K : Set E) :=
  hx.1.2

/-- A point `x ∈ K` achieving `⟪x, u⟫ = h_K(u)` for a unit vector `u` lies in the boundary of `K`
and is therefore a support point of `K` with normal `u`. -/
theorem isSupportPoint_of_mem_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} {u x : E} (hu : ‖u‖ = 1) (hxK : x ∈ K)
    (hxu : inner ℝ x u = K.innerSupportFun u) :
    IsSupportPoint K u x := by
  refine ⟨⟨subset_closure hxK, fun hx_int ↦ ?_⟩, hxu⟩
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hy_ball : x + (r / 2) • u ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr_pos), hu, mul_one]
    exact half_lt_self hr_pos
  have hy_le : inner ℝ (x + (r / 2) • u) u ≤ K.innerSupportFun u :=
    K.inner_le_innerSupportFun u (hr_ball hy_ball)
  have hy_eq : inner ℝ (x + (r / 2) • u) u = K.innerSupportFun u + r / 2 := by
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu,
      one_pow, mul_one, hxu]
  linarith [half_pos hr_pos]

/-- When `0 ∈ interior K`, every support point `x` of `K` is nonzero. -/
theorem ne_zero_of_isSupportPoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E)) {u x : E}
    (hx : IsSupportPoint K u x) : x ≠ 0 := by
  intro hx0
  exact hx.notMem_interior (hx0 ▸ hK0)

/-- When `0 ∈ interior K`, every support point `x` of `K` has norm equal to the radial function of
`K` in direction `‖x‖⁻¹ • x`. -/
theorem norm_eq_radialFun_of_isSupportPoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    {u x : E} (hx : IsSupportPoint K u x) :
    ‖x‖ = Convex.radialFun (K : Set E) (‖x‖⁻¹ • x) := by
  have hx0 : x ≠ 0 := ne_zero_of_isSupportPoint hK0 hx
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set v : E := ‖x‖⁻¹ • x
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']
  have hv0 : v ≠ 0 := by
    intro hvz
    rw [hvz, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hxv : ‖x‖ • v = x := by
    simp only [v, smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
  have h_le : ‖x‖ ≤ Convex.radialFun (K : Set E) v := by
    rw [← Convex.smul_mem_iff_le_radialFun K.isCompact (K.convex.starConvex (interior_subset hK0))
      (interior_subset hK0) hv0 (norm_nonneg x), hxv]
    exact hx.mem
  refine le_antisymm h_le (le_of_not_gt fun h_lt ↦ ?_)
  set ρ : ℝ := Convex.radialFun (K : Set E) v
  have hρ_pos : 0 < ρ := lt_trans hnx_pos h_lt
  have hρ_mem : ρ • v ∈ (K : Set E) :=
    Convex.radialFun_smul_mem K.isCompact (interior_subset hK0) hv0
  have ht_pos : 0 < ‖x‖ / ρ := div_pos hnx_pos hρ_pos
  have ht_lt : ‖x‖ / ρ < 1 := (div_lt_one hρ_pos).mpr h_lt
  have hx_int : x ∈ interior (K : Set E) := by
    have hcombo := K.convex.combo_interior_self_mem_interior hK0 hρ_mem (sub_pos.mpr ht_lt)
      ht_pos.le (sub_add_cancel 1 (‖x‖ / ρ))
    have hcombo_eq : (1 - ‖x‖ / ρ) • (0 : E) + (‖x‖ / ρ) • (ρ • v) = x := by
      rw [smul_zero, zero_add, smul_smul, div_mul_cancel₀ _ hρ_pos.ne', hxv]
    rwa [hcombo_eq] at hcombo
  exact hx.notMem_interior hx_int

/-- Monotonicity of `F_K` along radial directions of support points: if `x ∈ ∂K` is a support
point of `K` with unit outer normal `u`, then `v = ‖x‖⁻¹ • x` is a unit vector satisfying
`F_K(u) ≤ F_K(v)`, with strict inequality whenever `v ≠ u`. -/
theorem radialDiffFun_le_radial_dir_of_isSupportPoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (K : ConvexBody E) (hK0 : (0 : E) ∈ interior (K : Set E))
    {u x : E} (hu : ‖u‖ = 1) (hx : IsSupportPoint K u x) :
    let v := ‖x‖⁻¹ • x
    ‖v‖ = 1 ∧ radialDiffFun K u ≤ radialDiffFun K v ∧
      (v ≠ u → radialDiffFun K u < radialDiffFun K v) := by
  intro v
  have hx0 : x ≠ 0 := ne_zero_of_isSupportPoint hK0 hx
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hv_norm : ‖v‖ = 1 := by
    dsimp only [v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']
  have hv0 : v ≠ 0 := by
    intro hvz
    rw [hvz, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hu0 : u ≠ 0 := by
    intro huz
    rw [huz, norm_zero] at hu
    exact zero_ne_one hu
  have hρv_eq : Convex.radialFun (K : Set E) v = ‖x‖ :=
    (norm_eq_radialFun_of_isSupportPoint hK0 hx).symm
  have hρv_pos : 0 < Convex.radialFun (K : Set E) v := hρv_eq ▸ hnx_pos
  have hρu_pos : 0 < Convex.radialFun (K : Set E) u :=
    Convex.radialFun_pos_of_zero_mem_interior K.isCompact hK0 hu0
  have hxv : Convex.radialFun (K : Set E) v • v = x := by
    dsimp only [v]
    rw [hρv_eq, smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
  set c : ℝ := inner ℝ u v
  have hhu_eq : K.innerSupportFun u = c * Convex.radialFun (K : Set E) v := by
    rw [← hx.2, ← hxv, inner_smul_left, RCLike.conj_to_real, real_inner_comm]
    ring
  have hc_le_one : c ≤ 1 := by
    calc
      c = inner ℝ u v := rfl
      _ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
      _ = 1 := by rw [hu, hv_norm, mul_one]
  have hhu_pos : 0 < K.innerSupportFun u := (K.innerSupportFun_pos_iff hK0).mpr hu0
  have hhu_le_ρv : K.innerSupportFun u ≤ Convex.radialFun (K : Set E) v := by
    rw [hhu_eq]
    nlinarith
  have hρv_le_hv : Convex.radialFun (K : Set E) v ≤ K.innerSupportFun v := by
    have h1 : inner ℝ x v ≤ K.innerSupportFun v := K.inner_le_innerSupportFun v hx.mem
    have h2 : inner ℝ x v = Convex.radialFun (K : Set E) v := by
      rw [← hxv, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hv_norm,
        one_pow, mul_one]
    linarith
  have hρu_le_hu : Convex.radialFun (K : Set E) u ≤ K.innerSupportFun u := by
    have hmem : Convex.radialFun (K : Set E) u • u ∈ (K : Set E) :=
      Convex.radialFun_smul_mem K.isCompact (interior_subset hK0) hu0
    have h1 : inner ℝ (Convex.radialFun (K : Set E) u • u) u ≤ K.innerSupportFun u :=
      K.inner_le_innerSupportFun u hmem
    have h2 : inner ℝ (Convex.radialFun (K : Set E) u • u) u = Convex.radialFun (K : Set E) u := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    linarith
  have hinv_hu_le : (K.innerSupportFun u)⁻¹ ≤ (Convex.radialFun (K : Set E) u)⁻¹ :=
    inv_anti₀ hρu_pos hρu_le_hu
  have hinv_ρv_le : (Convex.radialFun (K : Set E) v)⁻¹ ≤ (K.innerSupportFun u)⁻¹ :=
    inv_anti₀ hhu_pos hhu_le_ρv
  refine ⟨hv_norm, ?_, fun hvu ↦ ?_⟩
  · simp only [radialDiffFun_apply]
    linarith
  · have hc_lt_one : c < 1 := by
      refine lt_of_le_of_ne hc_le_one fun hc1 ↦ hvu ?_
      have hsq : ‖v - u‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hv_norm, hu,
          real_inner_comm u v]
        dsimp only [c] at hc1
        linarith
      have hnorm0 : ‖v - u‖ = 0 := sq_eq_zero_iff.mp hsq
      exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    have hhu_lt_ρv : K.innerSupportFun u < Convex.radialFun (K : Set E) v := by
      rw [hhu_eq]
      nlinarith
    have hinv_ρv_lt : (Convex.radialFun (K : Set E) v)⁻¹ < (K.innerSupportFun u)⁻¹ :=
      inv_strictAnti₀ hhu_pos hhu_lt_ρv
    simp only [radialDiffFun_apply]
    linarith

/-- Sign-flip and strict ascent of `F_K` when `h_K(u) - h_T(u) > 0`: if `F_K = F_T` on the unit
sphere, `u` is a unit vector with `0 < h_K(u) - h_T(u)`, and `x` is a support point of `K` with
normal `u`, then `v = ‖x‖⁻¹ • x` satisfies `‖v‖ = 1`, `h_K(v) - h_T(v) < 0`, and
`F_K(u) < F_K(v)`. -/
theorem supportFun_sub_lt_zero_and_radialDiffFun_lt_of_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K T : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hT0 : (0 : E) ∈ interior (T : Set E))
    (hF : ∀ w : E, ‖w‖ = 1 → radialDiffFun K w = radialDiffFun T w)
    {u x : E} (hu : ‖u‖ = 1) (hΔ : 0 < K.innerSupportFun u - T.innerSupportFun u)
    (hx : IsSupportPoint K u x) :
    let v := ‖x‖⁻¹ • x
    ‖v‖ = 1 ∧ K.innerSupportFun v - T.innerSupportFun v < 0 ∧
      radialDiffFun K u < radialDiffFun K v := by
  intro v
  obtain ⟨hv_norm, _, h_strict⟩ := radialDiffFun_le_radial_dir_of_isSupportPoint K hK0 hu hx
  change ‖v‖ = 1 at hv_norm
  have hv0 : v ≠ 0 := by
    intro hvz
    rw [hvz, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hx0 : x ≠ 0 := ne_zero_of_isSupportPoint hK0 hx
  have hnx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hx_notMem_T : x ∉ T := by
    intro hxT
    have h1 : inner ℝ x u ≤ T.innerSupportFun u := T.inner_le_innerSupportFun u hxT
    linarith [hx.2]
  have hρK_eq : Convex.radialFun (K : Set E) v = ‖x‖ :=
    (norm_eq_radialFun_of_isSupportPoint hK0 hx).symm
  have hρK_pos : 0 < Convex.radialFun (K : Set E) v := hρK_eq ▸ hnx_pos
  have hρT_pos : 0 < Convex.radialFun (T : Set E) v :=
    Convex.radialFun_pos_of_zero_mem_interior T.isCompact hT0 hv0
  have hρK_smul_notMem : Convex.radialFun (K : Set E) v • v ∉ (T : Set E) := by
    have hxv : Convex.radialFun (K : Set E) v • v = x := by
      dsimp only [v]
      rw [hρK_eq, smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
    rwa [hxv]
  have hρT_lt_ρK : Convex.radialFun (T : Set E) v < Convex.radialFun (K : Set E) v := by
    rw [← not_le, ← Convex.smul_mem_iff_le_radialFun T.isCompact
      (T.convex.starConvex (interior_subset hT0)) (interior_subset hT0) hv0 hρK_pos.le]
    exact hρK_smul_notMem
  have hinv_lt : (Convex.radialFun (K : Set E) v)⁻¹ < (Convex.radialFun (T : Set E) v)⁻¹ :=
    inv_strictAnti₀ hρT_pos hρT_lt_ρK
  have hFv : radialDiffFun K v = radialDiffFun T v := hF v hv_norm
  simp only [radialDiffFun_apply] at hFv
  have hΔv : K.innerSupportFun v - T.innerSupportFun v < 0 := by
    linarith
  have hvu : v ≠ u := by
    intro hvu_eq
    rw [hvu_eq] at hΔv
    linarith
  exact ⟨hv_norm, hΔv, h_strict hvu⟩

/-- Symmetric sign-flip and strict ascent of `F_T` when `h_K(u) - h_T(u) < 0`. -/
theorem supportFun_sub_pos_and_radialDiffFun_lt_of_neg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {K T : ConvexBody E} (hK0 : (0 : E) ∈ interior (K : Set E))
    (hT0 : (0 : E) ∈ interior (T : Set E))
    (hF : ∀ w : E, ‖w‖ = 1 → radialDiffFun K w = radialDiffFun T w)
    {u x : E} (hu : ‖u‖ = 1) (hΔ : K.innerSupportFun u - T.innerSupportFun u < 0)
    (hx : IsSupportPoint T u x) :
    let v := ‖x‖⁻¹ • x
    ‖v‖ = 1 ∧ 0 < K.innerSupportFun v - T.innerSupportFun v ∧
      radialDiffFun T u < radialDiffFun T v := by
  intro v
  obtain ⟨hv_norm, hΔv_neg, hF_lt⟩ :=
    supportFun_sub_lt_zero_and_radialDiffFun_lt_of_pos hT0 hK0
      (fun w hw ↦ (hF w hw).symm) hu (by linarith) hx
  exact ⟨hv_norm, by linarith, hF_lt⟩

private theorem exists_extremePoint_mem_supportFaceSet {n : ℕ}
    {P : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope (P : Set (EuclideanSpace ℝ (Fin n))))
    (u : EuclideanSpace ℝ (Fin n)) :
    ∃ x ∈ (P : Set _).extremePoints ℝ, x ∈ Convex.supportFaceSet (P : Set _) u := by
  have h_ne : (Convex.supportFaceSet (P : Set _) u).Nonempty :=
    Convex.supportFaceSet_nonempty P.isCompact P.nonempty u
  have h_eq : Convex.supportFaceSet (P : Set _) u =
      convexHull ℝ ((P : Set _).extremePoints ℝ ∩ Convex.supportFaceSet (P : Set _) u) :=
    Convex.IsFace.eq_convexHull_extremePoints hP (Convex.isFace_supportFaceSet (P : Set _) u)
  have h_inter_ne :
      ((P : Set _).extremePoints ℝ ∩ Convex.supportFaceSet (P : Set _) u).Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    rw [h_empty, convexHull_empty] at h_eq
    exact Set.not_nonempty_empty (h_eq ▸ h_ne)
  obtain ⟨x, hx_ext, hx_face⟩ := h_inter_ne
  exact ⟨x, hx_ext, hx_face⟩

/-- Rigidity of Minkowski sum polarity for polytopes: if `K, T ⊂ ℝⁿ` are convex polytopes
containing the origin in their interiors and `K + T = Kᵒ + Tᵒ`, then `K = Tᵒ`. -/
theorem eq_polarBody_of_add_eq_add_polarBody {n : ℕ}
    (K T : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hK0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (K : Set _))
    (hT0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (T : Set _))
    (hKpoly : Convex.IsPolytope (K : Set (EuclideanSpace ℝ (Fin n))))
    (hTpoly : Convex.IsPolytope (T : Set (EuclideanSpace ℝ (Fin n))))
    (heq : K + T = K.polarBody hK0 + T.polarBody hT0) :
    K = T.polarBody hT0 := by
  set T' : ConvexBody (EuclideanSpace ℝ (Fin n)) := T.polarBody hT0
  have hT'_poly_and_int := Convex.isPolytope_oneSidedPolar_of_zero_mem_interior hTpoly hT0
  rw [← T.coe_polarBody hT0] at hT'_poly_and_int
  have hT'poly : Convex.IsPolytope (T' : Set (EuclideanSpace ℝ (Fin n))) := hT'_poly_and_int.1
  have hT'0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior (T' : Set _) := hT'_poly_and_int.2.1
  have hF_ne : ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 → radialDiffFun K u = radialDiffFun T' u :=
    radialDiffFun_eq_polarBody_of_add_eq hK0 hT0 heq
  have hF_sphere : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      radialDiffFun K w = radialDiffFun T' w := by
    intro w hw
    apply hF_ne
    intro hw0
    rw [hw0, norm_zero] at hw
    exact zero_ne_one hw
  by_contra hKT'
  have h_not_fun : K.innerSupportFun ≠ T'.innerSupportFun :=
    fun h ↦ hKT' (ConvexBody.eq_iff_innerSupportFun_eq.mpr h)
  obtain ⟨w, hw_ne⟩ := Function.ne_iff.mp h_not_fun
  have hw0 : w ≠ 0 := by
    intro hwz
    apply hw_ne
    simp [hwz, ConvexBody.innerSupportFun_zero]
  have hnw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  set u₀ : EuclideanSpace ℝ (Fin n) := ‖w‖⁻¹ • w
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp only [u₀]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw_pos), inv_mul_cancel₀ hnw_pos.ne']
  have hu₀_Δ : K.innerSupportFun u₀ - T'.innerSupportFun u₀ ≠ 0 := by
    intro h0
    have h_eq_u₀ : K.innerSupportFun u₀ = T'.innerSupportFun u₀ := sub_eq_zero.mp h0
    have hw_smul : ‖w‖ • u₀ = w := by
      dsimp only [u₀]
      rw [smul_smul, mul_inv_cancel₀ hnw_pos.ne', one_smul]
    apply hw_ne
    rw [← hw_smul, ConvexBody.innerSupportFun_smul_of_nonneg K u₀ hnw_pos.le,
      ConvexBody.innerSupportFun_smul_of_nonneg T' u₀ hnw_pos.le, h_eq_u₀]
  set dir : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦ ‖x‖⁻¹ • x
  set V : Set (EuclideanSpace ℝ (Fin n)) :=
    (dir '' (K : Set _).extremePoints ℝ) ∪ (dir '' (T' : Set _).extremePoints ℝ)
  have hV_fin : V.Finite :=
    (hKpoly.extremePoints_finite.image dir).union (hT'poly.extremePoints_finite.image dir)
  have h_step : ∀ u : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 → K.innerSupportFun u - T'.innerSupportFun u ≠ 0 →
      ∃ v ∈ V, ‖v‖ = 1 ∧ K.innerSupportFun v - T'.innerSupportFun v ≠ 0 ∧
        radialDiffFun K u < radialDiffFun K v := by
    intro u hu hΔ
    rcases lt_or_gt_of_ne hΔ with hΔ_neg | hΔ_pos
    · obtain ⟨x, hx_ext, hx_face⟩ := exists_extremePoint_mem_supportFaceSet hT'poly u
      rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun] at hx_face
      have hx_supp : IsSupportPoint T' u x :=
        isSupportPoint_of_mem_of_inner_eq hu hx_face.1 hx_face.2
      obtain ⟨hv_norm, hΔv_pos, hFT_lt⟩ :=
        supportFun_sub_pos_and_radialDiffFun_lt_of_neg hK0 hT'0 hF_sphere hu hΔ_neg hx_supp
      refine ⟨dir x, Or.inr ⟨x, hx_ext, rfl⟩, hv_norm, ne_of_gt hΔv_pos, ?_⟩
      rwa [hF_sphere u hu, hF_sphere (dir x) hv_norm]
    · obtain ⟨x, hx_ext, hx_face⟩ := exists_extremePoint_mem_supportFaceSet hKpoly u
      rw [Convex.mem_supportFaceSet_coe_iff_inner_eq_innerSupportFun] at hx_face
      have hx_supp : IsSupportPoint K u x :=
        isSupportPoint_of_mem_of_inner_eq hu hx_face.1 hx_face.2
      obtain ⟨hv_norm, hΔv_neg, hFK_lt⟩ :=
        supportFun_sub_lt_zero_and_radialDiffFun_lt_of_pos hK0 hT'0 hF_sphere hu hΔ_pos hx_supp
      exact ⟨dir x, Or.inl ⟨x, hx_ext, rfl⟩, hv_norm, ne_of_lt hΔv_neg, hFK_lt⟩
  let seq : ℕ → Σ' u : EuclideanSpace ℝ (Fin n),
      ‖u‖ = 1 ∧ K.innerSupportFun u - T'.innerSupportFun u ≠ 0 :=
    Nat.rec ⟨u₀, hu₀_norm, hu₀_Δ⟩ fun _ p ↦
      let hex := h_step p.1 p.2.1 p.2.2
      ⟨Classical.choose hex, (Classical.choose_spec hex).2.1,
        (Classical.choose_spec hex).2.2.1⟩
  have hseq_V : ∀ k : ℕ, (seq (k + 1)).1 ∈ V := fun k ↦
    (Classical.choose_spec (h_step (seq k).1 (seq k).2.1 (seq k).2.2)).1
  have hseq_lt : ∀ k : ℕ, radialDiffFun K (seq k).1 < radialDiffFun K (seq (k + 1)).1 := fun k ↦
    (Classical.choose_spec (h_step (seq k).1 (seq k).2.1 (seq k).2.2)).2.2.2
  have h_mono : StrictMono (fun k : ℕ ↦ radialDiffFun K (seq k).1) :=
    strictMono_nat_of_lt_succ hseq_lt
  have : Finite V := hV_fin.to_subtype
  obtain ⟨a, b, hab, hfab⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ (⟨(seq (k + 1)).1, hseq_V k⟩ : V))
  have hu_eq : (seq (a + 1)).1 = (seq (b + 1)).1 := congrArg Subtype.val hfab
  have hF_eq : radialDiffFun K (seq (a + 1)).1 = radialDiffFun K (seq (b + 1)).1 :=
    congrArg (radialDiffFun K) hu_eq
  exact hab (Nat.succ_injective (h_mono.injective hF_eq))

end

end Papers.arxiv_2609_12685
