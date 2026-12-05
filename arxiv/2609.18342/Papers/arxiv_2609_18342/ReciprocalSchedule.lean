module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Harks, "A Robust Perceptron Cycling
   Theorem and Applications", arXiv:2609.18342 (v2), https://arxiv.org/abs/2609.18342. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2609_18342.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Affine Variational Inequality Reduction and Reciprocal Frank–Wolfe Schedules

Tangent-space reduction for affine variational inequalities on compact convex polytopes with a
relative-interior solution, together with reciprocal step-size normalization, transformed
Frank–Wolfe recursions, and power-law growth bounds, following Section 4.1 of Tobias Harks,
*A Robust Perceptron Cycling Theorem and Applications* (`arXiv:2609.18342v2`).

## Main declarations

* `Papers.«arxiv-2609.18342».inner_eq_zero_of_isVariationalInequalitySol_mem_intrinsicInterior`:
  relative-interior orthogonality `⟪Φ x_star, h⟫_ℝ = 0` for all `h ∈ vectorSpan ℝ K`.
* `Papers.«arxiv-2609.18342».shiftedVertices`,
  `Papers.«arxiv-2609.18342».shiftedVertices_nonempty`,
  `Papers.«arxiv-2609.18342».zero_mem_convexHull_shiftedVertices`,
  `Papers.«arxiv-2609.18342».minLinearScore_shiftedVertices_eq_sInf`,
  `Papers.«arxiv-2609.18342».inner_le_sInf_add_iff_forall_mem`,
  `Papers.«arxiv-2609.18342».le_minLinearScore_shiftedVertices_of_forall_mem_polytope`:
  shifted extreme-point set `U_* = {s - x^* : s ∈ vert(K)} ⊂ T_K` and linear minimization
  equivalence over `K` and `U_*`.
* `Papers.«arxiv-2609.18342».tangentOperator`,
  `Papers.«arxiv-2609.18342».inner_tangentOperator`,
  `Papers.«arxiv-2609.18342».isCoerciveLinearMap_tangentOperator`,
  `Papers.«arxiv-2609.18342».affine_score_eq_inner_tangentOperator`,
  `Papers.«arxiv-2609.18342».inner_tangentOperator_le_minLinearScore_of_forall_mem`,
  `Papers.«arxiv-2609.18342».inner_tangentOperator_le_minLinearScore_of_le_sInf`:
  compressed tangent-space operator `A_* = P_{T_K} L|_{T_K}`, coercivity preservation, and affine
  oracle score transfer.
* `Papers.«arxiv-2609.18342».reciprocalStep`,
  `Papers.«arxiv-2609.18342».reciprocalScale`,
  `Papers.«arxiv-2609.18342».reciprocalWeight`,
  `Papers.«arxiv-2609.18342».mem_of_reciprocal_fw_update`,
  `Papers.«arxiv-2609.18342».reciprocalScale_smul_sub_succ`,
  `Papers.«arxiv-2609.18342».harmonic_smul_sub_succ`:
  reciprocal step sizes `γ_k = α / (k + β)`, scaling factors `ρ_k`, transformed weights `w_k`,
  feasibility preservation, and additive transformed recursion.
* `Papers.«arxiv-2609.18342».log_reciprocalStep_remainder_bounds`,
  `Papers.«arxiv-2609.18342».log_reciprocalScale_eq_sum`,
  `Papers.«arxiv-2609.18342».exists_reciprocalScale_bounds`,
  `Papers.«arxiv-2609.18342».reciprocalScale_one_one`,
  `Papers.«arxiv-2609.18342».reciprocalWeight_one_one`,
  `Papers.«arxiv-2609.18342».reciprocalScale_two_two`,
  `Papers.«arxiv-2609.18342».reciprocalWeight_two_two`:
  logarithmic remainder inequality, uniform power-law growth bounds for `ρ_k` and `w_k`, and the
  closed-form harmonic `(α = 1, β = 1)` and quadratic-weight `(α = 2, β = 2)` schedules.

## Source correspondence

Formalized from Section 4.1 (`\label{subsec:affine-fw-app}`) of `arXiv:2609.18342v2`:
* `\label{eq:interior-orthogonality}`:
  `inner_eq_zero_of_isVariationalInequalitySol_mem_intrinsicInterior`, `shiftedVertices`,
  `tangentOperator`, `isCoerciveLinearMap_tangentOperator`,
  `affine_score_eq_inner_tangentOperator`
* `\label{eq:fw-reciprocal-scaling}`: `reciprocalStep`, `reciprocalScale`, `reciprocalWeight`,
  `mem_of_reciprocal_fw_update`, `reciprocalScale_smul_sub_succ`, `reciprocalScale_two_two`,
  `reciprocalWeight_two_two`
* `\label{eq:fw-reciprocal-growth}`: `log_reciprocalStep_remainder_bounds`,
  `log_reciprocalScale_eq_sum`, `exists_reciprocalScale_bounds`

-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2609_18342

section InteriorOrthogonality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Relative-interior orthogonality: if `x_star ∈ intrinsicInterior ℝ K` solves `VI(K, Φ)`, then
`⟪Φ x_star, h⟫_ℝ = 0` for every feasible direction `h ∈ vectorSpan ℝ K`. -/
theorem inner_eq_zero_of_isVariationalInequalitySol_mem_intrinsicInterior
    {K : Set E} {Φ : E → E} {x_star : E} (hx_int : x_star ∈ intrinsicInterior ℝ K)
    (hvi : GameTheory.IsVariationalInequalitySol K Φ x_star)
    {h : E} (hh : h ∈ vectorSpan ℝ K) : ⟪Φ x_star, h⟫_ℝ = 0 := by
  have hh_dir : h ∈ (affineSpan ℝ K).direction := by rwa [direction_affineSpan]
  have hnh_dir : -h ∈ (affineSpan ℝ K).direction := (affineSpan ℝ K).direction.neg_mem hh_dir
  have hev₁ :=
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int hh_dir).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hev₂ :=
    (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx_int hnh_dir).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hev₀ : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε :=
    self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))
  obtain ⟨t, ⟨ht_pos, ht₁⟩, ht₂⟩ := ((hev₀.and hev₁).and hev₂).exists
  have hge : 0 ≤ t * ⟪Φ x_star, h⟫_ℝ := by
    simpa [add_sub_cancel_left, real_inner_smul_right] using hvi.inner_nonneg ht₁
  have hle : 0 ≤ -(t * ⟪Φ x_star, h⟫_ℝ) := by
    simpa [add_sub_cancel_left, smul_neg, inner_neg_right, real_inner_smul_right] using
      hvi.inner_nonneg ht₂
  exact (mul_eq_zero.mp (le_antisymm (by linarith) hge)).resolve_left ht_pos.ne'

end InteriorOrthogonality

section ShiftedVertices

section ModuleOnly

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Shifted vertex set `U_* = {s - x_star : s ∈ extremePoints ℝ K}` as a finite subset of the
tangent space `vectorSpan ℝ K`. -/
noncomputable def shiftedVertices {K : Set E} (hK : Convex.IsPolytope K) {x_star : E}
    (hx_star : x_star ∈ K) : Finset (vectorSpan ℝ K) :=
  hK.extremePoints_finite.toFinset.attach.map
    ⟨fun s ↦ ⟨s.1 - x_star, vsub_mem_vectorSpan ℝ
        (extremePoints_subset (hK.extremePoints_finite.mem_toFinset.mp s.2)) hx_star⟩,
      fun _s₁ _s₂ h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))⟩

theorem shiftedVertices_def {K : Set E} (hK : Convex.IsPolytope K) {x_star : E}
    (hx_star : x_star ∈ K) : shiftedVertices hK hx_star =
      hK.extremePoints_finite.toFinset.attach.map
        ⟨fun s ↦ ⟨s.1 - x_star, vsub_mem_vectorSpan ℝ
            (extremePoints_subset (hK.extremePoints_finite.mem_toFinset.mp s.2)) hx_star⟩,
          fun _s₁ _s₂ h ↦ Subtype.ext (sub_left_inj.mp (congrArg Subtype.val h))⟩ := by
  unfold shiftedVertices; rfl

@[simp, grind =] theorem mem_shiftedVertices_iff {K : Set E} (hK : Convex.IsPolytope K)
    {x_star : E} (hx_star : x_star ∈ K) {u : vectorSpan ℝ K} :
    u ∈ shiftedVertices hK hx_star ↔ (u : E) + x_star ∈ K.extremePoints ℝ := by
  rw [shiftedVertices_def, Finset.mem_map]
  refine ⟨fun ⟨s, _, hs⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hval : s.1 - x_star = (u : E) := congrArg Subtype.val hs
    rw [← hval, sub_add_cancel]; exact hK.extremePoints_finite.mem_toFinset.mp s.2
  · exact ⟨⟨(u : E) + x_star, hK.extremePoints_finite.mem_toFinset.mpr hu⟩,
      Finset.mem_attach _ _, Subtype.ext (add_sub_cancel_right (u : E) x_star)⟩

/-- Membership characterization of `shiftedVertices` as differences `s - x_star` of extreme
points of `K`. -/
theorem mem_shiftedVertices_iff_exists {K : Set E} (hK : Convex.IsPolytope K) {x_star : E}
    (hx_star : x_star ∈ K) {u : vectorSpan ℝ K} :
    u ∈ shiftedVertices hK hx_star ↔ ∃ s ∈ K.extremePoints ℝ, (u : E) = s - x_star := by
  rw [mem_shiftedVertices_iff]
  exact ⟨fun h ↦ ⟨(u : E) + x_star, h, by abel⟩, fun ⟨s, hs, hu⟩ ↦ by rwa [hu, sub_add_cancel]⟩

/-- Every extreme point `s` of `K` shifts to an element of `shiftedVertices hK hx_star`. -/
theorem mk_sub_mem_shiftedVertices {K : Set E} (hK : Convex.IsPolytope K) {x_star s : E}
    (hx_star : x_star ∈ K) (hs : s ∈ K.extremePoints ℝ) :
    (⟨s - x_star, vsub_mem_vectorSpan ℝ (extremePoints_subset hs) hx_star⟩ : vectorSpan ℝ K) ∈
      shiftedVertices hK hx_star := by
  rw [mem_shiftedVertices_iff, sub_add_cancel]; exact hs

/-- Every element `u ∈ shiftedVertices hK hx_star` satisfies `(u : E) + x_star ∈ K`. -/
theorem coe_add_mem_of_mem_shiftedVertices {K : Set E} {hK : Convex.IsPolytope K} {x_star : E}
    {hx_star : x_star ∈ K} {u : vectorSpan ℝ K} (hu : u ∈ shiftedVertices hK hx_star) :
    (u : E) + x_star ∈ K :=
  extremePoints_subset ((mem_shiftedVertices_iff hK hx_star).mp hu)

end ModuleOnly

section NormedPolytope

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A polytope `K` containing `x_star` has nonempty shifted vertex set
`shiftedVertices hK hx_star`. -/
theorem shiftedVertices_nonempty {K : Set E} (hK : Convex.IsPolytope K) {x_star : E}
    (hx_star : x_star ∈ K) : (shiftedVertices hK hx_star).Nonempty := by
  have hne : (K.extremePoints ℝ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hKeq := hK.convexHull_extremePoints; rw [hemp, convexHull_empty] at hKeq
    exact Set.notMem_empty x_star (hKeq ▸ hx_star)
  obtain ⟨s, hs⟩ := hne
  exact ⟨⟨s - x_star, vsub_mem_vectorSpan ℝ (extremePoints_subset hs) hx_star⟩,
    mk_sub_mem_shiftedVertices hK hx_star hs⟩

/-- The origin `0 : vectorSpan ℝ K` lies in the convex hull of `shiftedVertices hK hx_star`. -/
theorem zero_mem_convexHull_shiftedVertices {K : Set E} (hK : Convex.IsPolytope K) {x_star : E}
    (hx_star : x_star ∈ K) :
    (0 : vectorSpan ℝ K) ∈ convexHull ℝ (shiftedVertices hK hx_star : Set (vectorSpan ℝ K)) := by
  let V : Finset E := hK.extremePoints_finite.toFinset
  have hx_hull : x_star ∈ convexHull ℝ (V : Set E) := by
    rw [hK.extremePoints_finite.coe_toFinset, ← hK.convexHull_extremePoints]; exact hx_star
  obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp hx_hull
  have hbij : ∑ u ∈ shiftedVertices hK hx_star, w ((u : E) + x_star) = ∑ s ∈ V, w s :=
    Finset.sum_bij (fun u _ ↦ (u : E) + x_star)
      (fun u hu ↦ hK.extremePoints_finite.mem_toFinset.mpr
        ((mem_shiftedVertices_iff hK hx_star).mp hu))
      (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h))
      (fun s hs ↦ ⟨⟨s - x_star, vsub_mem_vectorSpan ℝ
          (extremePoints_subset (hK.extremePoints_finite.mem_toFinset.mp hs)) hx_star⟩,
        mk_sub_mem_shiftedVertices hK hx_star (hK.extremePoints_finite.mem_toFinset.mp hs),
        sub_add_cancel s x_star⟩) (fun _ _ ↦ rfl)
  refine Finset.mem_convexHull'.mpr ⟨fun u ↦ w ((u : E) + x_star), fun u hu ↦ hw0 _
      (hK.extremePoints_finite.mem_toFinset.mpr ((mem_shiftedVertices_iff hK hx_star).mp hu)),
    hbij.trans hw1, Subtype.ext ?_⟩
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero]
  have hsum_vec : ∑ u ∈ shiftedVertices hK hx_star, w ((u : E) + x_star) • (u : E) =
      ∑ s ∈ V, w s • (s - x_star) :=
    Finset.sum_bij (fun u _ ↦ (u : E) + x_star)
      (fun u hu ↦ hK.extremePoints_finite.mem_toFinset.mpr
        ((mem_shiftedVertices_iff hK hx_star).mp hu))
      (fun _ _ _ _ h ↦ Subtype.ext (add_right_cancel h))
      (fun s hs ↦ ⟨⟨s - x_star, vsub_mem_vectorSpan ℝ
          (extremePoints_subset (hK.extremePoints_finite.mem_toFinset.mp hs)) hx_star⟩,
        mk_sub_mem_shiftedVertices hK hx_star (hK.extremePoints_finite.mem_toFinset.mp hs),
        sub_add_cancel s x_star⟩) (fun _ _ ↦ by rw [add_sub_cancel_right])
  rw [hsum_vec]
  calc
    ∑ s ∈ V, w s • (s - x_star)
        = ∑ s ∈ V, (w s • s - w s • x_star) :=
          Finset.sum_congr rfl fun s _ ↦ smul_sub (w s) s x_star
    _ = (∑ s ∈ V, w s • s) - (∑ s ∈ V, w s) • x_star := by
          rw [Finset.sum_sub_distrib, Finset.sum_smul]
    _ = 0 := by rw [hsum, hw1, one_smul, sub_self]

end NormedPolytope

section LinearMinimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nonempty compact subset `K`, an approximate linear minimization inequality using `sInf`
is equivalent to pairwise approximate optimality over all `s ∈ K`. -/
theorem inner_le_sInf_add_iff_forall_mem {K : Set E} (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (c s₀ : E) (δ : ℝ) :
    ⟪c, s₀⟫_ℝ ≤ sInf ((fun s ↦ ⟪c, s⟫_ℝ) '' K) + δ ↔ ∀ s ∈ K, ⟪c, s₀⟫_ℝ ≤ ⟪c, s⟫_ℝ + δ := by
  have hbdd : BddBelow ((fun s ↦ ⟪c, s⟫_ℝ) '' K) :=
    (hKcomp.image (continuous_const.inner continuous_id)).bddBelow
  refine ⟨fun h s hs ↦ by linarith [csInf_le hbdd (Set.mem_image_of_mem _ hs)], fun h ↦ ?_⟩
  have hle : ⟪c, s₀⟫_ℝ - δ ≤ sInf ((fun s ↦ ⟪c, s⟫_ℝ) '' K) :=
    le_csInf (hKne.image _) (by rintro _ ⟨s, hs, rfl⟩; linarith [h s hs])
  linarith

/-- For any polytope `K` containing `x_star` and tangent-space vector `c_T` representing
`⟪c, ·⟫_ℝ`, `minLinearScore (shiftedVertices hK hx_star) c_T ≤ ⟪c, s - x_star⟫_ℝ` for `s ∈ K`. -/
theorem minLinearScore_shiftedVertices_le_inner_sub {K : Set E} (hK : Convex.IsPolytope K)
    {x_star : E} (hx_star : x_star ∈ K) {c : E} {c_T : vectorSpan ℝ K}
    (hc : ∀ u : vectorSpan ℝ K, ⟪c_T, u⟫_ℝ = ⟪c, (u : E)⟫_ℝ) {s : E} (hs : s ∈ K) :
    minLinearScore (shiftedVertices hK hx_star) c_T ≤ ⟪c, s - x_star⟫_ℝ := by
  let V : Finset E := hK.extremePoints_finite.toFinset
  have hs_hull : s ∈ convexHull ℝ (V : Set E) := by
    rw [hK.extremePoints_finite.coe_toFinset, ← hK.convexHull_extremePoints]; exact hs
  obtain ⟨w, hw0, hw1, hsum⟩ := Finset.mem_convexHull'.mp hs_hull
  have hsub : s - x_star = ∑ v ∈ V, w v • (v - x_star) := by
    calc
      s - x_star = (∑ v ∈ V, w v • v) - (∑ v ∈ V, w v) • x_star := by rw [hsum, hw1, one_smul]
      _ = ∑ v ∈ V, (w v • v - w v • x_star) := by rw [Finset.sum_sub_distrib, Finset.sum_smul]
      _ = ∑ v ∈ V, w v • (v - x_star) := Finset.sum_congr rfl fun v _ ↦ (smul_sub _ _ _).symm
  rw [hsub, inner_sum, ← one_mul (minLinearScore _ _), ← hw1, Finset.sum_mul]
  refine Finset.sum_le_sum fun v hv ↦ ?_
  have hv_ext : v ∈ K.extremePoints ℝ := hK.extremePoints_finite.mem_toFinset.mp hv
  let u : vectorSpan ℝ K :=
    ⟨v - x_star, vsub_mem_vectorSpan ℝ (extremePoints_subset hv_ext) hx_star⟩
  rw [real_inner_smul_right, ← hc u]
  exact mul_le_mul_of_nonneg_left
    (minLinearScore_le_inner (mk_sub_mem_shiftedVertices hK hx_star hv_ext) c_T) (hw0 v hv)

/-- Linear minimization over `shiftedVertices hK hx_star` equals the infimum of
`⟪c, s - x_star⟫_ℝ` over the entire polytope `K`. -/
theorem minLinearScore_shiftedVertices_eq_sInf {K : Set E} (hK : Convex.IsPolytope K)
    {x_star : E} (hx_star : x_star ∈ K) {c : E} {c_T : vectorSpan ℝ K}
    (hc : ∀ u : vectorSpan ℝ K, ⟪c_T, u⟫_ℝ = ⟪c, (u : E)⟫_ℝ) :
    minLinearScore (shiftedVertices hK hx_star) c_T =
      sInf ((fun s ↦ ⟪c, s - x_star⟫_ℝ) '' K) := by
  have hU := shiftedVertices_nonempty hK hx_star
  have hlb : ∀ r ∈ (fun s ↦ ⟪c, s - x_star⟫_ℝ) '' K,
      minLinearScore (shiftedVertices hK hx_star) c_T ≤ r := by
    rintro _ ⟨s, hs, rfl⟩; exact minLinearScore_shiftedVertices_le_inner_sub hK hx_star hc hs
  refine le_antisymm (le_csInf (Set.Nonempty.image _ ⟨x_star, hx_star⟩) hlb) ?_
  obtain ⟨u, hu, heq⟩ := exists_mem_minLinearScore_eq hU c_T
  have hval : ⟪c, ((u : E) + x_star) - x_star⟫_ℝ =
      minLinearScore (shiftedVertices hK hx_star) c_T := by
    rw [add_sub_cancel_right, ← hc u, heq]
  exact hval ▸ csInf_le ⟨_, hlb⟩ (Set.mem_image_of_mem _ (coe_add_mem_of_mem_shiftedVertices hu))

/-- Shifted-out form of the linear minimization identity: `minLinearScore + ⟪c, x_star⟫_ℝ` equals
`sInf ((fun s ↦ ⟪c, s⟫_ℝ) '' K)`. -/
theorem minLinearScore_shiftedVertices_add_inner_eq_sInf {K : Set E} (hK : Convex.IsPolytope K)
    {x_star : E} (hx_star : x_star ∈ K) {c : E} {c_T : vectorSpan ℝ K}
    (hc : ∀ u : vectorSpan ℝ K, ⟪c_T, u⟫_ℝ = ⟪c, (u : E)⟫_ℝ) :
    minLinearScore (shiftedVertices hK hx_star) c_T + ⟪c, x_star⟫_ℝ =
      sInf ((fun s ↦ ⟪c, s⟫_ℝ) '' K) := by
  have hU := shiftedVertices_nonempty hK hx_star
  have hlb : ∀ r ∈ (fun s ↦ ⟪c, s⟫_ℝ) '' K,
      minLinearScore (shiftedVertices hK hx_star) c_T + ⟪c, x_star⟫_ℝ ≤ r := by
    rintro _ ⟨s, hs, rfl⟩
    have h1 := minLinearScore_shiftedVertices_le_inner_sub hK hx_star hc hs
    rw [inner_sub_right] at h1; linarith
  refine le_antisymm (le_csInf (Set.Nonempty.image _ ⟨x_star, hx_star⟩) hlb) ?_
  obtain ⟨u, hu, heq⟩ := exists_mem_minLinearScore_eq hU c_T
  have hval : ⟪c, (u : E) + x_star⟫_ℝ =
      minLinearScore (shiftedVertices hK hx_star) c_T + ⟪c, x_star⟫_ℝ := by
    rw [inner_add_right, ← hc u, heq]
  exact hval ▸ csInf_le ⟨_, hlb⟩ (Set.mem_image_of_mem _ (coe_add_mem_of_mem_shiftedVertices hu))

/-- Lower bound equivalence for `minLinearScore (shiftedVertices hK hx_star) c_T`:
`a ≤ minLinearScore (shiftedVertices hK hx_star) c_T ↔ ∀ s ∈ K, a ≤ ⟪c, s - x_star⟫_ℝ`. -/
theorem le_minLinearScore_shiftedVertices_iff_forall_mem {K : Set E} (hK : Convex.IsPolytope K)
    {x_star : E} (hx_star : x_star ∈ K) {c : E} {c_T : vectorSpan ℝ K}
    (hc : ∀ u : vectorSpan ℝ K, ⟪c_T, u⟫_ℝ = ⟪c, (u : E)⟫_ℝ) {a : ℝ} :
    a ≤ minLinearScore (shiftedVertices hK hx_star) c_T ↔
      ∀ s ∈ K, a ≤ ⟪c, s - x_star⟫_ℝ := by
  refine ⟨fun h s hs ↦ h.trans (minLinearScore_shiftedVertices_le_inner_sub hK hx_star hc hs),
    fun h ↦ (le_minLinearScore_iff (shiftedVertices_nonempty hK hx_star)).mpr fun u hu ↦ ?_⟩
  rw [hc u]
  simpa [add_sub_cancel_right] using h ((u : E) + x_star) (coe_add_mem_of_mem_shiftedVertices hu)

/-- A uniform lower bound `∀ s ∈ K, a ≤ ⟪c, s - x_star⟫_ℝ` on a polytope `K` transfers to
`a ≤ minLinearScore (shiftedVertices hK hx_star) c_T`. -/
theorem le_minLinearScore_shiftedVertices_of_forall_mem_polytope {K : Set E}
    (hK : Convex.IsPolytope K) {x_star : E} (hx_star : x_star ∈ K) {c : E}
    {c_T : vectorSpan ℝ K} (hc : ∀ u : vectorSpan ℝ K, ⟪c_T, u⟫_ℝ = ⟪c, (u : E)⟫_ℝ) {a : ℝ}
    (h : ∀ s ∈ K, a ≤ ⟪c, s - x_star⟫_ℝ) :
    a ≤ minLinearScore (shiftedVertices hK hx_star) c_T :=
  (le_minLinearScore_shiftedVertices_iff_forall_mem hK hx_star hc).mpr h

end LinearMinimization

end ShiftedVertices

section TangentOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The compressed linear operator `A_* := P_{T_K} ∘ L|_{T_K}` on the tangent space
`vectorSpan ℝ K`. -/
noncomputable def tangentOperator (K : Set E) (L : E →ₗ[ℝ] E) :
    vectorSpan ℝ K →ₗ[ℝ] vectorSpan ℝ K :=
  (vectorSpan ℝ K).orthogonalProjectionOnto.toLinearMap.comp (L.comp (vectorSpan ℝ K).subtype)

theorem tangentOperator_def (K : Set E) (L : E →ₗ[ℝ] E) :
    tangentOperator K L =
      (vectorSpan ℝ K).orthogonalProjectionOnto.toLinearMap.comp
        (L.comp (vectorSpan ℝ K).subtype) := by
  unfold tangentOperator; rfl

@[grind =] theorem inner_tangentOperator (K : Set E) (L : E →ₗ[ℝ] E)
    (h₁ h₂ : vectorSpan ℝ K) :
    ⟪tangentOperator K L h₁, h₂⟫_ℝ = ⟪L (h₁ : E), (h₂ : E)⟫_ℝ := by
  rw [tangentOperator_def]
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right h₂ (L (h₁ : E))

@[simp] theorem inner_coe_tangentOperator (K : Set E) (L : E →ₗ[ℝ] E)
    (h₁ h₂ : vectorSpan ℝ K) :
    ⟪(tangentOperator K L h₁ : E), (h₂ : E)⟫_ℝ = ⟪L (h₁ : E), (h₂ : E)⟫_ℝ :=
  inner_tangentOperator K L h₁ h₂

/-- `tangentOperator K L` inherits coercivity from strong monotonicity of `L` on
`vectorSpan ℝ K`. -/
theorem isCoerciveLinearMap_tangentOperator {K : Set E} {L : E →ₗ[ℝ] E} {μ : ℝ} (hμ : 0 < μ)
    (hcoer : ∀ h ∈ vectorSpan ℝ K, μ * ‖h‖ ^ 2 ≤ ⟪L h, h⟫_ℝ) :
    IsCoerciveLinearMap (tangentOperator K L) := by
  refine (isCoerciveLinearMap_iff _).mpr ⟨μ, hμ, fun h ↦ ?_⟩
  rw [inner_tangentOperator]; exact hcoer (h : E) h.2

/-- Score identity for an affine operator `Φ(x) = L x + a` with a relative-interior variational
inequality solution `x_star`: `⟪L x + a, u⟫_ℝ = ⟪A_* (x - x_star), u⟫_ℝ` for all `x ∈ K` and
`u ∈ vectorSpan ℝ K`. -/
theorem affine_score_eq_inner_tangentOperator {K : Set E} {L : E →ₗ[ℝ] E} {a x x_star : E}
    (hx_int : x_star ∈ intrinsicInterior ℝ K)
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    (hx : x ∈ K) (u : vectorSpan ℝ K) :
    ⟪L x + a, (u : E)⟫_ℝ =
      ⟪tangentOperator K L ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩, u⟫_ℝ := by
  have horth : ⟪L x_star + a, (u : E)⟫_ℝ = 0 :=
    inner_eq_zero_of_isVariationalInequalitySol_mem_intrinsicInterior hx_int hvi u.2
  have hdecomp : L x + a = (L x_star + a) + L (x - x_star) := by rw [map_sub]; abel
  rw [hdecomp, inner_add_left, horth, zero_add, inner_tangentOperator]

/-- Equivalence between the compressed `tangentOperator` approximate optimality inequality on
`shiftedVertices` and pairwise approximate optimality of `Φ(x) = L x + a` over `K`. -/
theorem inner_tangentOperator_le_minLinearScore_iff_forall_mem {K : Set E}
    (hK : Convex.IsPolytope K) {L : E →ₗ[ℝ] E} {a x s x_star : E}
    (hx_int : x_star ∈ intrinsicInterior ℝ K)
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    (hx : x ∈ K) (hs : s ∈ K) (δ : ℝ) :
    ⟪tangentOperator K L ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩,
        ⟨s - x_star, vsub_mem_vectorSpan ℝ hs hvi.mem⟩⟫_ℝ ≤
      minLinearScore (shiftedVertices hK hvi.mem)
        (tangentOperator K L ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩) + δ ↔
      ∀ s' ∈ K, ⟪L x + a, s⟫_ℝ ≤ ⟪L x + a, s'⟫_ℝ + δ := by
  have hc : ∀ u : vectorSpan ℝ K,
      ⟪tangentOperator K L ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩, u⟫_ℝ =
        ⟪L x + a, (u : E)⟫_ℝ := fun u ↦
    (affine_score_eq_inner_tangentOperator hx_int hvi hx u).symm
  rw [hc, ← sub_le_iff_le_add, le_minLinearScore_shiftedVertices_iff_forall_mem hK hvi.mem hc]
  refine forall₂_congr fun s' _ ↦ ?_
  simp only [inner_sub_right]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Equivalence between the compressed `tangentOperator` approximate optimality inequality on
`shiftedVertices` and `⟪L x + a, s⟫_ℝ ≤ inf_{s' ∈ K} ⟪L x + a, s'⟫_ℝ + δ`. -/
theorem inner_tangentOperator_le_minLinearScore_iff_le_sInf {K : Set E}
    (hK : Convex.IsPolytope K) {L : E →ₗ[ℝ] E} {a x s x_star : E}
    (hx_int : x_star ∈ intrinsicInterior ℝ K)
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    (hx : x ∈ K) (hs : s ∈ K) (δ : ℝ) :
    ⟪tangentOperator K L ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩,
        ⟨s - x_star, vsub_mem_vectorSpan ℝ hs hvi.mem⟩⟫_ℝ ≤
      minLinearScore (shiftedVertices hK hvi.mem)
        (tangentOperator K L ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩) + δ ↔
      ⟪L x + a, s⟫_ℝ ≤ sInf ((fun s' ↦ ⟪L x + a, s'⟫_ℝ) '' K) + δ := by
  rw [inner_tangentOperator_le_minLinearScore_iff_forall_mem hK hx_int hvi hx hs δ,
    inner_le_sInf_add_iff_forall_mem ⟨x_star, hvi.mem⟩ hK.isCompact]

/-- Scaled oracle transfer from pairwise optimality on `K`: multiplying `x - x_star` by `ρ ≥ 0`
scales the additive tolerance `δ` to `ρ * δ`. -/
theorem inner_tangentOperator_le_minLinearScore_of_forall_mem {K : Set E}
    (hK : Convex.IsPolytope K) {L : E →ₗ[ℝ] E} {a x s x_star : E}
    (hx_int : x_star ∈ intrinsicInterior ℝ K)
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    (hx : x ∈ K) (hs : s ∈ K) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hopt : ∀ s' ∈ K, ⟪L x + a, s⟫_ℝ ≤ ⟪L x + a, s'⟫_ℝ + δ) :
    ⟪tangentOperator K L (ρ • ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩),
        ⟨s - x_star, vsub_mem_vectorSpan ℝ hs hvi.mem⟩⟫_ℝ ≤
      minLinearScore (shiftedVertices hK hvi.mem)
        (tangentOperator K L (ρ • ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩)) + ρ * δ := by
  have h1 :=
    (inner_tangentOperator_le_minLinearScore_iff_forall_mem hK hx_int hvi hx hs δ).mpr hopt
  rw [map_smul, real_inner_smul_left,
    minLinearScore_smul_of_nonneg (shiftedVertices hK hvi.mem) _ hρ, ← mul_add]
  exact mul_le_mul_of_nonneg_left h1 hρ

/-- Scaled oracle transfer from the `sInf` oracle inequality on `K`. -/
theorem inner_tangentOperator_le_minLinearScore_of_le_sInf {K : Set E}
    (hK : Convex.IsPolytope K) {L : E →ₗ[ℝ] E} {a x s x_star : E}
    (hx_int : x_star ∈ intrinsicInterior ℝ K)
    (hvi : GameTheory.IsVariationalInequalitySol K (fun y ↦ L y + a) x_star)
    (hx : x ∈ K) (hs : s ∈ K) {ρ δ : ℝ} (hρ : 0 ≤ ρ)
    (hopt : ⟪L x + a, s⟫_ℝ ≤ sInf ((fun s' ↦ ⟪L x + a, s'⟫_ℝ) '' K) + δ) :
    ⟪tangentOperator K L (ρ • ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩),
        ⟨s - x_star, vsub_mem_vectorSpan ℝ hs hvi.mem⟩⟫_ℝ ≤
      minLinearScore (shiftedVertices hK hvi.mem)
        (tangentOperator K L (ρ • ⟨x - x_star, vsub_mem_vectorSpan ℝ hx hvi.mem⟩)) + ρ * δ :=
  inner_tangentOperator_le_minLinearScore_of_forall_mem hK hx_int hvi hx hs hρ
    ((inner_le_sInf_add_iff_forall_mem ⟨x_star, hvi.mem⟩ hK.isCompact _ _ _).mp hopt)

end TangentOperator

section ReciprocalScaling

/-- Reciprocal Frank–Wolfe step size `γ_k = α / (k + β)`. -/
noncomputable def reciprocalStep (α β : ℝ) (k : ℕ) : ℝ := α / ((k : ℝ) + β)

theorem reciprocalStep_def (α β : ℝ) (k : ℕ) : reciprocalStep α β k = α / ((k : ℝ) + β) := by
  unfold reciprocalStep; rfl

@[simp, grind =] theorem reciprocalStep_apply (α β : ℝ) (k : ℕ) :
    reciprocalStep α β k = α / ((k : ℝ) + β) := by
  unfold reciprocalStep; rfl

/-- Positivity of `reciprocalStep α β k` when `0 < α ≤ β`. -/
theorem reciprocalStep_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    0 < reciprocalStep α β k := by
  rw [reciprocalStep_def]
  exact div_pos hα (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Upper bound `reciprocalStep α β k ≤ 1` for all `k : ℕ` when `0 < α ≤ β`. -/
theorem reciprocalStep_le_one {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    reciprocalStep α β k ≤ 1 := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [reciprocalStep_def, div_le_one (by linarith)]; linarith

/-- Strict upper bound `reciprocalStep α β k < 1` for `k ≥ 1` when `0 < α ≤ β`. -/
theorem reciprocalStep_lt_one {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    reciprocalStep α β k < 1 := by
  have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rw [reciprocalStep_def, div_lt_one (by linarith)]; linarith

/-- Nonnegativity `0 ≤ 1 - reciprocalStep α β k` for all `k : ℕ` when `0 < α ≤ β`. -/
theorem one_sub_reciprocalStep_nonneg {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    0 ≤ 1 - reciprocalStep α β k :=
  sub_nonneg.mpr (reciprocalStep_le_one hα hαβ k)

/-- Positivity `0 < 1 - reciprocalStep α β k` for `k ≥ 1` when `0 < α ≤ β`. -/
theorem one_sub_reciprocalStep_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    0 < 1 - reciprocalStep α β k :=
  sub_pos.mpr (reciprocalStep_lt_one hα hαβ hk)

/-- Uniform upper bound `reciprocalStep α β k ≤ α / (1 + β)` for `k ≥ 1` when `0 < α ≤ β`. -/
theorem reciprocalStep_le_base {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    reciprocalStep α β k ≤ α / (1 + β) := by
  rw [reciprocalStep_def]; have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact div_le_div_of_nonneg_left hα.le (by linarith) (by linarith)

/-- Reciprocal Frank–Wolfe scaling factors `ρ_1 = 1` and `ρ_{k+1} = ρ_k / (1 - γ_k)` for `k ≥ 1`,
with dummy value `ρ_0 = 1`. -/
noncomputable def reciprocalScale (α β : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => if k = 0 then 1 else reciprocalScale α β k / (1 - reciprocalStep α β k)

@[simp, grind =] theorem reciprocalScale_zero (α β : ℝ) : reciprocalScale α β 0 = 1 := by
  unfold reciprocalScale; rfl

@[simp, grind =] theorem reciprocalScale_one (α β : ℝ) : reciprocalScale α β 1 = 1 := by
  unfold reciprocalScale; rfl

/-- Step-wise definitional equation for `reciprocalScale α β (k + 1)`. -/
theorem reciprocalScale_succ_def (α β : ℝ) (k : ℕ) :
    reciprocalScale α β (k + 1) =
      if k = 0 then 1 else reciprocalScale α β k / (1 - reciprocalStep α β k) := by
  conv_lhs => unfold reciprocalScale

/-- Recurrence `ρ_{k+1} = ρ_k / (1 - γ_k)` for all `k ≥ 1`. -/
theorem reciprocalScale_succ {α β : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    reciprocalScale α β (k + 1) = reciprocalScale α β k / (1 - reciprocalStep α β k) := by
  rw [reciprocalScale_succ_def, ite_eq_right (by omega)]

/-- Positivity of `reciprocalScale α β k` for all `k : ℕ` when `0 < α ≤ β`. -/
theorem reciprocalScale_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    0 < reciprocalScale α β k := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k = 0
    · simp [hk]
    · rw [reciprocalScale_succ (Nat.pos_of_ne_zero hk)]
      exact div_pos ih (one_sub_reciprocalStep_pos hα hαβ (Nat.pos_of_ne_zero hk))

/-- Clearing the denominator: `ρ_{k+1} * (1 - γ_k) = ρ_k` for all `k ≥ 1` when `0 < α ≤ β`. -/
theorem reciprocalScale_succ_mul_one_sub {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ}
    (hk : 1 ≤ k) :
    reciprocalScale α β (k + 1) * (1 - reciprocalStep α β k) = reciprocalScale α β k := by
  rw [reciprocalScale_succ hk, div_mul_cancel₀ _ (one_sub_reciprocalStep_pos hα hαβ hk).ne']

/-- Transformed reciprocal Frank–Wolfe weight `w_k = ρ_{k+1} * γ_k`. -/
noncomputable def reciprocalWeight (α β : ℝ) (k : ℕ) : ℝ :=
  reciprocalScale α β (k + 1) * reciprocalStep α β k

theorem reciprocalWeight_def (α β : ℝ) (k : ℕ) :
    reciprocalWeight α β k = reciprocalScale α β (k + 1) * reciprocalStep α β k := by
  unfold reciprocalWeight; rfl

@[simp, grind =] theorem reciprocalWeight_apply (α β : ℝ) (k : ℕ) :
    reciprocalWeight α β k = reciprocalScale α β (k + 1) * reciprocalStep α β k := by
  unfold reciprocalWeight; rfl

/-- Positivity of `reciprocalWeight α β k` for all `k : ℕ` when `0 < α ≤ β`. -/
theorem reciprocalWeight_pos {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (k : ℕ) :
    0 < reciprocalWeight α β k := by
  rw [reciprocalWeight_def]
  exact mul_pos (reciprocalScale_pos hα hαβ (k + 1)) (reciprocalStep_pos hα hαβ k)

/-- Feasibility preservation: iterates of the reciprocal Frank–Wolfe update remain in a convex
set `K` whenever `x 0 ∈ K`, `∀ k, s k ∈ K`, and `0 < α ≤ β`. -/
theorem mem_of_reciprocal_fw_update {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (hK : Convex ℝ K) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    {x s : ℕ → E} (hx0 : x 0 ∈ K) (hs : ∀ k, s k ∈ K)
    (hstep : ∀ k, x (k + 1) = (1 - reciprocalStep α β k) • x k + reciprocalStep α β k • s k)
    (k : ℕ) : x k ∈ K := by
  induction k with
  | zero => exact hx0
  | succ k ih =>
    rw [hstep k]
    exact hK ih (hs k) (one_sub_reciprocalStep_nonneg hα hαβ k)
      (reciprocalStep_pos hα hαβ k).le (by ring)

/-- Transformed additive recursion: for `0 < α ≤ β` and `k ≥ 1`, if
`xk1 = (1 - γ_k) • xk + γ_k • sk`, then
`ρ_{k+1} • (xk1 - x_star) = ρ_k • (xk - x_star) + w_k • (sk - x_star)`. -/
theorem reciprocalScale_smul_sub_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {x_star xk xk1 sk : E} {k : ℕ} (hk : 1 ≤ k)
    (hstep : xk1 = (1 - reciprocalStep α β k) • xk + reciprocalStep α β k • sk) :
    reciprocalScale α β (k + 1) • (xk1 - x_star) =
      reciprocalScale α β k • (xk - x_star) + reciprocalWeight α β k • (sk - x_star) := by
  have hsub : xk1 - x_star =
      (1 - reciprocalStep α β k) • (xk - x_star) + reciprocalStep α β k • (sk - x_star) := by
    rw [hstep, smul_sub, smul_sub]
    conv_lhs => rw [show x_star = (1 - reciprocalStep α β k) • x_star +
      reciprocalStep α β k • x_star from by rw [← add_smul]; simp]
    abel
  rw [hsub, smul_add, smul_smul, smul_smul, reciprocalScale_succ_mul_one_sub hα hαβ hk,
    reciprocalWeight_def]

/-- Harmonic additive recursion for `γ_k = 1 / (k + 1)` holding for all `k : ℕ` (including
`k = 0`): if `xk1 = xk + ((k : ℝ) + 1)⁻¹ • (sk - xk)`, then
`((k + 1 : ℕ) : ℝ) • (xk1 - x_star) = (k : ℝ) • (xk - x_star) + (sk - x_star)`. -/
theorem harmonic_smul_sub_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x_star xk xk1 sk : E} {k : ℕ}
    (hstep : xk1 = xk + (((k : ℝ) + 1)⁻¹) • (sk - xk)) :
    ((k + 1 : ℕ) : ℝ) • (xk1 - x_star) = (k : ℝ) • (xk - x_star) + (sk - x_star) := by
  have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
  have hrewrite : xk1 - x_star =
      (xk - x_star) + ((k : ℝ) + 1)⁻¹ • ((sk - x_star) - (xk - x_star)) := by
    rw [hstep, show sk - xk = (sk - x_star) - (xk - x_star) from by abel]; abel
  rw [hrewrite, Nat.cast_add_one, smul_add, smul_smul, mul_inv_cancel₀ hk1, one_smul,
    add_smul, one_smul]; abel

/-- Closed form for the harmonic schedule `(α = 1, β = 1)`: `reciprocalScale 1 1 k = k` for all
`k ≥ 1`. -/
theorem reciprocalScale_one_one (k : ℕ) (hk : 1 ≤ k) :
    reciprocalScale 1 1 k = (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [reciprocalScale_succ hk, ih, reciprocalStep_def]
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    rw [show 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k : ℝ) + 1) from by field_simp; ring,
      div_div_eq_mul_div, mul_div_cancel_left₀ _ hk0.ne', Nat.cast_add_one]

/-- Closed form for the harmonic schedule `(α = 1, β = 1)`: `reciprocalWeight 1 1 k = 1` for all
`k ≥ 1`. -/
theorem reciprocalWeight_one_one (k : ℕ) (hk : 1 ≤ k) :
    reciprocalWeight 1 1 k = 1 := by
  rw [reciprocalWeight_def, reciprocalScale_one_one (k + 1) (by omega), reciprocalStep_def,
    Nat.cast_add_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- Explicit schedule example `(α = 2, β = 2)`: `reciprocalScale 2 2 k = k * (k + 1) / 2` for all
`k ≥ 1`. -/
theorem reciprocalScale_two_two (k : ℕ) (hk : 1 ≤ k) :
    reciprocalScale 2 2 k = (k : ℝ) * ((k : ℝ) + 1) / 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [reciprocalScale_succ hk, ih, reciprocalStep_def]
    have hk_ne : (k : ℝ) ≠ 0 := (by exact_mod_cast hk : (0 : ℝ) < (k : ℝ)).ne'
    rw [show 1 - 2 / ((k : ℝ) + 2) = (k : ℝ) / ((k : ℝ) + 2) from by field_simp; ring,
      Nat.cast_add_one]
    calc
      (k : ℝ) * ((k : ℝ) + 1) / 2 / ((k : ℝ) / ((k : ℝ) + 2))
          = (k : ℝ) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) / (2 * (k : ℝ)) := by field_simp
      _ = ((k : ℝ) + 1) * ((k : ℝ) + 1 + 1) / 2 := by
          rw [mul_comm (2 : ℝ) (k : ℝ), mul_div_mul_left _ _ hk_ne]; ring

/-- Explicit schedule example `(α = 2, β = 2)`: `reciprocalWeight 2 2 k = k + 1` for all
`k ≥ 1`. -/
theorem reciprocalWeight_two_two (k : ℕ) (hk : 1 ≤ k) :
    reciprocalWeight 2 2 k = (k : ℝ) + 1 := by
  rw [reciprocalWeight_def, reciprocalScale_two_two (k + 1) (by omega), reciprocalStep_def,
    Nat.cast_add_one]
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp; ring

end ReciprocalScaling

section ReciprocalGrowth

private lemma log_one_sub_remainder_bounds {q t : ℝ} (ht0 : 0 ≤ t) (htq : t ≤ q) (hq1 : q < 1) :
    0 ≤ -Real.log (1 - t) - t ∧ -Real.log (1 - t) - t ≤ t ^ 2 / (2 * (1 - q)) := by
  have h1t : 0 < 1 - t := by linarith
  refine ⟨by linarith [Real.log_le_sub_one_of_pos h1t], ?_⟩
  let f : ℝ → ℝ := fun s ↦ s ^ 2 / (2 * (1 - q)) + s + Real.log (1 - s)
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) q,
      HasDerivAt f (2 * s ^ 1 / (2 * (1 - q)) + 1 + -1 / (1 - s)) s := fun s hs ↦ by
    have h1s : 1 - s ≠ 0 := by linarith [hs.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / (2 * (1 - q)))
        (2 * s ^ 1 / (2 * (1 - q))) s := by
      simpa using (hasDerivAt_pow 2 s).div_const (2 * (1 - q))
    have hd3 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - s)) s := by
      simpa [sub_eq_add_neg] using ((hasDerivAt_id s).const_sub 1).log h1s
    exact (hd1.add (hasDerivAt_id s)).add hd3
  have hmono : MonotoneOn f (Set.Icc 0 q) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 q)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ ?_
    have hs' : s ∈ Set.Icc (0 : ℝ) q := interior_subset hs
    rw [(hderiv s hs').deriv, show 2 * s ^ 1 / (2 * (1 - q)) + 1 + -1 / (1 - s) =
      s * (q - s) / ((1 - q) * (1 - s)) from by
        have : 1 - q ≠ 0 := by linarith
        have : 1 - s ≠ 0 := by linarith [hs'.2]
        field_simp; ring]
    exact div_nonneg (mul_nonneg hs'.1 (sub_nonneg.mpr hs'.2))
      (mul_pos (by linarith) (by linarith [hs'.2])).le
  have hft : (0 : ℝ) ≤ f t := by simpa [f] using hmono ⟨le_rfl, ht0.trans htq⟩ ⟨ht0, htq⟩ ht0
  dsimp only [f] at hft; linarith

/-- Logarithmic remainder bound along `reciprocalStep α β j` for `j ≥ 1` and `0 < α ≤ β`:
`0 ≤ -Real.log (1 - γ_j) - γ_j ≤ γ_j ^ 2 / (2 * (1 - α / (1 + β)))`. -/
theorem log_reciprocalStep_remainder_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {j : ℕ}
    (hj : 1 ≤ j) :
    0 ≤ -Real.log (1 - reciprocalStep α β j) - reciprocalStep α β j ∧
      -Real.log (1 - reciprocalStep α β j) - reciprocalStep α β j ≤
        (reciprocalStep α β j) ^ 2 / (2 * (1 - α / (1 + β))) := by
  have hq1 : α / (1 + β) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact log_one_sub_remainder_bounds (reciprocalStep_pos hα hαβ j).le
    (reciprocalStep_le_base hα hαβ hj) hq1

/-- Logarithmic expansion `Real.log (reciprocalScale α β k) = ∑ j ∈ Ico 1 k, -Real.log (1 - γ_j)`
for all `k ≥ 1` and `0 < α ≤ β`. -/
theorem log_reciprocalScale_eq_sum {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    Real.log (reciprocalScale α β k) =
      ∑ j ∈ Finset.Ico 1 k, -Real.log (1 - reciprocalStep α β j) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [reciprocalScale_succ hk,
      Real.log_div (reciprocalScale_pos hα hαβ k).ne' (one_sub_reciprocalStep_pos hα hαβ hk).ne',
      ih, Finset.sum_Ico_succ_top hk, sub_eq_add_neg]

private lemma inv_add_one_le_log_sub_and_le_inv {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x ∧ Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  have hx1 : 0 < x + 1 := by linarith
  rw [← Real.log_div hx1.ne' hx.ne']
  have hdiv : 0 < (x + 1) / x := div_pos hx1 hx
  exact ⟨by linarith [Real.one_sub_inv_le_log_of_pos hdiv,
      (by field_simp; ring : (x + 1)⁻¹ = 1 - ((x + 1) / x)⁻¹)],
    by linarith [Real.log_le_sub_one_of_pos hdiv,
      (by field_simp; ring : (x + 1) / x - 1 = x⁻¹)]⟩

private lemma sum_inv_add_bounds {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k : ℝ) + β) - Real.log (1 + β) ≤ ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ ∧
      ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ ≤ Real.log ((k : ℝ) + β) - Real.log β := by
  have hlower : ∀ m : ℕ, 1 ≤ m →
      Real.log ((m : ℝ) + β) - Real.log (1 + β) ≤ ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) + β)⁻¹ := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_add_one, show (m : ℝ) + 1 + β = (m : ℝ) + β + 1
        from by ring]
      linarith [(inv_add_one_le_log_sub_and_le_inv (x := (m : ℝ) + β) (by positivity)).2]
  have hupper : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) + β)⁻¹ ≤ Real.log ((m : ℝ) - 1 + β) - Real.log β := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_add_one]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hstep := (inv_add_one_le_log_sub_and_le_inv (x := (m : ℝ) - 1 + β) (by linarith)).1
      rw [show (m : ℝ) - 1 + β + 1 = (m : ℝ) + β from by ring] at hstep
      rw [show (m : ℝ) + 1 - 1 + β = (m : ℝ) + β from by ring]; linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmono : Real.log ((k : ℝ) - 1 + β) ≤ Real.log ((k : ℝ) + β) :=
    Real.log_le_log (by linarith) (by linarith)
  exact ⟨hlower k hk, (hupper k hk).trans (by linarith)⟩

private lemma sum_inv_add_sq_le {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ ^ 2 ≤ β⁻¹ := by
  have htele : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.Ico 1 m, ((j : ℝ) + β)⁻¹ ^ 2 ≤ β⁻¹ - ((m : ℝ) - 1 + β)⁻¹ := by
    intro m hm; induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_add_one]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hx : 0 < (m : ℝ) - 1 + β := by linarith
      have hy : 0 < (m : ℝ) + β := by linarith
      have hterm : ((m : ℝ) + β)⁻¹ ^ 2 ≤ ((m : ℝ) - 1 + β)⁻¹ - ((m : ℝ) + β)⁻¹ := by
        rw [show ((m : ℝ) - 1 + β)⁻¹ - ((m : ℝ) + β)⁻¹ =
          (((m : ℝ) - 1 + β) * ((m : ℝ) + β))⁻¹ from by field_simp; ring, sq, ← mul_inv]
        exact inv_anti₀ (mul_pos hx hy) (mul_le_mul_of_nonneg_right (by linarith) hy.le)
      rw [show (m : ℝ) + 1 - 1 + β = (m : ℝ) + β from by ring]; linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith [htele k hk, inv_pos.mpr (show 0 < (k : ℝ) - 1 + β by linarith)]

private lemma linear_shift_comparison (β : ℝ) (k : ℕ) :
    min 1 β * ((k : ℝ) + 1) ≤ (k : ℝ) + β ∧ (k : ℝ) + β ≤ max 1 β * ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  exact ⟨by linarith [mul_le_mul_of_nonneg_right (min_le_left 1 β) hk, min_le_right 1 β],
    by linarith [mul_le_mul_of_nonneg_right (le_max_left 1 β) hk, le_max_right 1 β]⟩

/-- Power-law growth bounds for the reciprocal Frank–Wolfe scaling factors and transformed
weights: for `0 < α ≤ β`, there exist constants `c₀ > 0`, `c₁ > 0`, `c₂ > 0` depending only on
`α` and `β` such that for all `k ≥ 1`,
`c₀ * (k + 1) ^ α ≤ ρ_k ≤ c₁ * (k + 1) ^ α` and `w_k ≤ c₂ * (k + 1) ^ (α - 1)`. -/
theorem exists_reciprocalScale_bounds {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ c₀ > 0, ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, 1 ≤ k →
      c₀ * ((k : ℝ) + 1) ^ α ≤ reciprocalScale α β k ∧
        reciprocalScale α β k ≤ c₁ * ((k : ℝ) + 1) ^ α ∧
        reciprocalWeight α β k ≤ c₂ * ((k : ℝ) + 1) ^ (α - 1) := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  let q : ℝ := α / (1 + β)
  have hq1 : q < 1 := by rw [div_lt_one (by positivity)]; linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmin_pos : 0 < min 1 β := lt_min zero_lt_one hβ
  have hmax_pos : 0 < max 1 β := lt_of_lt_of_le zero_lt_one (le_max_left 1 β)
  let L₀ : ℝ := α * (Real.log (min 1 β) - Real.log (1 + β))
  let U₀ : ℝ := α * (Real.log (max 1 β) - Real.log β) + α ^ 2 / (2 * (1 - q)) * β⁻¹
  let c₀ : ℝ := Real.exp L₀
  let c₁ : ℝ := Real.exp U₀
  let c₂ : ℝ := c₁ * (2 : ℝ) ^ α * α / min 1 β
  have hc₁ : 0 < c₁ := Real.exp_pos U₀
  have hρ_bounds : ∀ k : ℕ, 1 ≤ k →
      c₀ * ((k : ℝ) + 1) ^ α ≤ reciprocalScale α β k ∧
        reciprocalScale α β k ≤ c₁ * ((k : ℝ) + 1) ^ α := by
    intro k hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    let rem : ℕ → ℝ := fun j ↦ -Real.log (1 - reciprocalStep α β j) - reciprocalStep α β j
    have hrem_nonneg : 0 ≤ ∑ j ∈ Finset.Ico 1 k, rem j :=
      Finset.sum_nonneg fun j hj ↦
        (log_reciprocalStep_remainder_bounds hα hαβ (Finset.mem_Ico.mp hj).1).1
    have hrem_upper : ∑ j ∈ Finset.Ico 1 k, rem j ≤ α ^ 2 / (2 * (1 - q)) * β⁻¹ := by
      calc
        ∑ j ∈ Finset.Ico 1 k, rem j
            ≤ ∑ j ∈ Finset.Ico 1 k, (reciprocalStep α β j) ^ 2 / (2 * (1 - q)) :=
              Finset.sum_le_sum fun j hj ↦
                (log_reciprocalStep_remainder_bounds hα hαβ (Finset.mem_Ico.mp hj).1).2
        _ = α ^ 2 / (2 * (1 - q)) * ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [reciprocalStep_def]; ring
        _ ≤ α ^ 2 / (2 * (1 - q)) * β⁻¹ :=
            mul_le_mul_of_nonneg_left (sum_inv_add_sq_le hβ hk) (by positivity)
    have hsplit : Real.log (reciprocalScale α β k) =
        α * ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ + ∑ j ∈ Finset.Ico 1 k, rem j := by
      rw [log_reciprocalScale_eq_sum hα hαβ hk, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [rem]; rw [reciprocalStep_def, div_eq_mul_inv]; ring
    have hharm := sum_inv_add_bounds hβ hk
    have hshift := linear_shift_comparison β k
    have hlog_lo : Real.log (min 1 β) + Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + β) := by
      rw [← Real.log_mul hmin_pos.ne' hk1_pos.ne']
      exact Real.log_le_log (mul_pos hmin_pos hk1_pos) hshift.1
    have hlog_hi : Real.log ((k : ℝ) + β) ≤ Real.log (max 1 β) + Real.log ((k : ℝ) + 1) := by
      rw [← Real.log_mul hmax_pos.ne' hk1_pos.ne']
      exact Real.log_le_log (by positivity) hshift.2
    have hlo_log : L₀ + α * Real.log ((k : ℝ) + 1) ≤ Real.log (reciprocalScale α β k) := by
      have h1 : Real.log (min 1 β) - Real.log (1 + β) + Real.log ((k : ℝ) + 1) ≤
          ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ := by linarith [hharm.1, hlog_lo]
      dsimp only [L₀]; linarith [mul_le_mul_of_nonneg_left h1 hα.le, hsplit, hrem_nonneg]
    have hhi_log : Real.log (reciprocalScale α β k) ≤ U₀ + α * Real.log ((k : ℝ) + 1) := by
      have h1 : ∑ j ∈ Finset.Ico 1 k, ((j : ℝ) + β)⁻¹ ≤
          Real.log (max 1 β) - Real.log β + Real.log ((k : ℝ) + 1) := by
        linarith [hharm.2, hlog_hi]
      dsimp only [U₀]; linarith [mul_le_mul_of_nonneg_left h1 hα.le, hsplit, hrem_upper]
    have hrpow : Real.exp (α * Real.log ((k : ℝ) + 1)) = ((k : ℝ) + 1) ^ α := by
      rw [Real.rpow_def_of_pos hk1_pos, mul_comm]
    exact ⟨by simpa [Real.exp_add, hrpow, Real.exp_log (reciprocalScale_pos hα hαβ k)] using
        Real.exp_le_exp.mpr hlo_log,
      by simpa [Real.exp_add, hrpow, Real.exp_log (reciprocalScale_pos hα hαβ k)] using
        Real.exp_le_exp.mpr hhi_log⟩
  refine ⟨c₀, Real.exp_pos L₀, c₁, hc₁, c₂, by positivity,
    fun k hk ↦ ⟨(hρ_bounds k hk).1, (hρ_bounds k hk).2, ?_⟩⟩
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hρ_next : reciprocalScale α β (k + 1) ≤ c₁ * (((k : ℝ) + 1) + 1) ^ α := by
    simpa [Nat.cast_add_one] using (hρ_bounds (k + 1) (by omega)).2
  have hpow_step : (((k : ℝ) + 1) + 1) ^ α ≤ (2 : ℝ) ^ α * ((k : ℝ) + 1) ^ α := by
    rw [← Real.mul_rpow (by positivity) hk1_pos.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hα.le
  have hstep_le : reciprocalStep α β k ≤ α / (min 1 β * ((k : ℝ) + 1)) := by
    rw [reciprocalStep_def]
    exact div_le_div_of_nonneg_left hα.le (mul_pos hmin_pos hk1_pos)
      (linear_shift_comparison β k).1
  rw [reciprocalWeight_def]
  calc
    reciprocalScale α β (k + 1) * reciprocalStep α β k
        ≤ (c₁ * ((2 : ℝ) ^ α * ((k : ℝ) + 1) ^ α)) * (α / (min 1 β * ((k : ℝ) + 1))) :=
          mul_le_mul (hρ_next.trans (mul_le_mul_of_nonneg_left hpow_step hc₁.le)) hstep_le
            (reciprocalStep_pos hα hαβ k).le (by positivity)
    _ = c₂ * (((k : ℝ) + 1) ^ α * ((k : ℝ) + 1)⁻¹) := by dsimp only [c₂]; field_simp
    _ = c₂ * ((k : ℝ) + 1) ^ (α - 1) := by
          rw [← Real.rpow_neg_one ((k : ℝ) + 1), ← Real.rpow_add hk1_pos, sub_eq_add_neg]

end ReciprocalGrowth

end Papers.arxiv_2609_18342
