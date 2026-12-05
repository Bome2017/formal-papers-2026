module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Hyun Nam, Hyun-Young Park, Si-Hyeon
   Lee, "Optimal Privacy-Utility Trade-Offs in LDP: Functional and Geometric Perspectives",
   arXiv:2605.02319 (v2), https://arxiv.org/abs/2605.02319. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Geometry.Convex.Cone.Face.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Finiteness.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.Cone.Face.Finite
import TauCeti.Geometry.Convex.Cone.Face.Generation
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Polyhedral Cone Extreme-Ray Prerequisites

Convex-geometric extreme-ray prerequisites for `arXiv:2605.02319v2`
(`2611_main_single.tex`, Section II-B `\label{sec:conv_geo}`),
built directly over Mathlib's `PointedCone.positive`, `PointedCone.IsFaceOf`, and TauCeti's
Minkowski–Weyl and finite-face API (`TauCeti.Geometry.Convex.Cone.*`).

## Main declarations

- `Papers.«arxiv-2605.02319».polyhedralCone_caratheodory`: Proposition 1
  (`\label{prop:carath_cone}`), finiteness of extremal rays and conic-hull generation by extremal
  ray generators for salient homogeneous polyhedral cones.
- `Papers.«arxiv-2605.02319».isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix`: Proposition 2
  (`\label{prop:ex_ray_rank}`), rank-one active-constraint kernel criterion for extremal ray
  generators.
- `Papers.«arxiv-2605.02319».ray_smul_eq_ray`,
  `Papers.«arxiv-2605.02319».extremalRayGen_smul_iff`,
  `Papers.«arxiv-2605.02319».exists_extremalRayGen_of_comap_ne_bot`: ray scaling and nontrivial
  extreme-ray existence helpers.

## Source correspondence

From `2611_main_single.tex` (`arXiv:2605.02319v2`),
Section II-B (`\label{sec:conv_geo}`):

- Proposition 1 (`\label{prop:carath_cone}`): `polyhedralCone_caratheodory`.
- Proposition 2 (`\label{prop:ex_ray_rank}`): `isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_02319

open scoped Matrix

/-- Positive scalar rescaling leaves a generated ray `R ∙₊ v` unchanged. -/
theorem ray_smul_eq_ray {R M : Type*} [DivisionRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [AddCommGroup M] [Module R M] {c : R} (hc : 0 < c) (v : M) :
    (R ∙₊ (c • v)) = (R ∙₊ v) := by
  refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · exact PointedCone.mem_hull_singleton.mpr ⟨c, hc.le, rfl⟩
  · exact PointedCone.mem_hull_singleton.mpr ⟨c⁻¹, (inv_pos.mpr hc).le, inv_smul_smul₀ hc.ne' v⟩

/-- Positive scalar rescaling preserves being an extremal ray generator of a pointed cone `C`. -/
theorem extremalRayGen_smul_iff {R M : Type*} [DivisionRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [AddCommGroup M] [Module R M] {C : PointedCone R M} {c : R}
    (hc : 0 < c) {v : M} :
    (c • v ≠ 0 ∧ (R ∙₊ (c • v)).IsFaceOf C) ↔ (v ≠ 0 ∧ (R ∙₊ v).IsFaceOf C) := by
  rw [ray_smul_eq_ray hc v, smul_ne_zero_iff, and_iff_right hc.ne']

theorem mem_comap_positive_iff {Y X : Type*} [Fintype X] {T : Matrix Y X ℝ} {v : X → ℝ} :
    v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) ↔
      ∀ y : Y, 0 ≤ (T *ᵥ v) y := by
  simp only [PointedCone.mem_comap, PointedCone.mem_positive, Pi.le_def, Pi.zero_apply,
    Matrix.mulVecLin_apply]

theorem fg_comap_positive {Y X : Type*} [Finite Y] [Fintype X] (T : Matrix Y X ℝ) :
    (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ))).FG := by
  let p : Module.Dual ℝ (X → ℝ) →ₗ[ℝ] Module.Dual ℝ (X → ℝ) := LinearMap.id
  let s : Set (Module.Dual ℝ (X → ℝ)) :=
    Set.range fun y : Y ↦ (LinearMap.proj y).comp T.mulVecLin
  have hEq : PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) =
      PointedCone.dual p s := by
    ext v
    simp only [mem_comap_positive_iff, PointedCone.mem_dual, Set.mem_range, forall_exists_index,
      forall_apply_eq_imp_iff, p, s, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Matrix.mulVecLin_apply]
  rw [hEq]
  exact PointedCone.fg_iff_dualFG.mpr (PointedCone.DualFG.dual_of_finite p (Set.finite_range _))

/-- **Proposition 1** (`\label{prop:carath_cone}`): every salient homogeneous polyhedral cone
`PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ))` on finite index sets has finitely
many extremal rays and equals the conic hull of a finite set of extremal ray generators. -/
theorem polyhedralCone_caratheodory {Y X : Type*} [Finite Y] [Fintype X] {T : Matrix Y X ℝ}
    (hsal : ((PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) :
      PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient) :
    {R : PointedCone ℝ (X → ℝ) |
      ∃ v : X → ℝ, v ≠ 0 ∧ R = (ℝ ∙₊ v) ∧
        (ℝ ∙₊ v).IsFaceOf
          (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)))}.Finite ∧
      ∃ s : Finset (X → ℝ),
        (∀ v ∈ s, v ≠ 0 ∧
          (ℝ ∙₊ v).IsFaceOf
            (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)))) ∧
          PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) =
            PointedCone.hull ℝ (s : Set (X → ℝ)) := by
  let C : PointedCone ℝ (X → ℝ) := PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ))
  have hfg : C.FG := fg_comap_positive T
  obtain ⟨s, hs_hull, hs_gen⟩ := PointedCone.FG.exists_finset_hull_eq_isFaceOf hfg hsal
  have : Finite C.Face := PointedCone.FG.finite_face hfg
  have hfin : {R : PointedCone ℝ (X → ℝ) |
      ∃ v : X → ℝ, v ≠ 0 ∧ R = (ℝ ∙₊ v) ∧ (ℝ ∙₊ v).IsFaceOf C}.Finite :=
    (Set.finite_range (fun F : C.Face ↦ (F : PointedCone ℝ (X → ℝ)))).subset
      fun R ⟨v, _, hR, hface⟩ ↦ ⟨⟨R, hR ▸ hface⟩, rfl⟩
  exact ⟨hfin, s, hs_gen, hs_hull.symm⟩

/-- Every nontrivial salient homogeneous polyhedral cone on finite index sets admits at least one
extremal ray generator. -/
theorem exists_extremalRayGen_of_comap_ne_bot {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ}
    (hsal : ((PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) :
      PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient)
    (hne : PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) ≠ ⊥) :
    ∃ v : X → ℝ, v ≠ 0 ∧
      (ℝ ∙₊ v).IsFaceOf (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ))) := by
  obtain ⟨s, hs_gen, hs_hull⟩ := (polyhedralCone_caratheodory hsal).2
  have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun hs0 ↦ by
    apply hne
    simpa [hs0] using hs_hull
  obtain ⟨v, hv⟩ := hs_ne
  exact ⟨v, hs_gen v hv⟩

private lemma submatrix_mulVec_apply {Y X : Type*} [Fintype X] (T : Matrix Y X ℝ)
    (v u : X → ℝ) (y : {y : Y | (T *ᵥ v) y = 0}) :
    (T.submatrix Subtype.val id *ᵥ u) y = (T *ᵥ u) y.1 := rfl

private lemma exists_pos_step_mem_comap {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ} {v d : X → ℝ}
    (hv : v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)))
    (hd : d ∈ LinearMap.ker
      (T.submatrix (Subtype.val : {y : Y | (T *ᵥ v) y = 0} → Y) id).mulVecLin) :
    ∃ δ : ℝ, 0 < δ ∧
      v + δ • d ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) ∧
      v - δ • d ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) := by
  classical
  have hd_act : ∀ y : Y, (T *ᵥ v) y = 0 → (T *ᵥ d) y = 0 := fun y hy ↦ by
    have h0 := congrFun (LinearMap.mem_ker.mp hd) ⟨y, hy⟩
    rw [Matrix.mulVecLin_apply, submatrix_mulVec_apply] at h0
    exact h0
  let _ : Fintype Y := Fintype.ofFinite Y
  let I : Finset Y := Finset.univ.filter fun y : Y ↦ (T *ᵥ v) y ≠ 0
  have hI_pos : ∀ y ∈ I, 0 < (T *ᵥ v) y := fun y hy ↦
    lt_of_le_of_ne (mem_comap_positive_iff.mp hv y) ((Finset.mem_filter.mp hy).2).symm
  by_cases hI : I.Nonempty
  · let δ : ℝ := I.inf' hI (fun y ↦ (T *ᵥ v) y / (1 + |(T *ᵥ d) y|))
    have hδ_pos : 0 < δ :=
      (Finset.lt_inf'_iff hI).mpr fun y hy ↦ div_pos (hI_pos y hy) (by positivity)
    have hδ_bound : ∀ y ∈ I, δ * |(T *ᵥ d) y| ≤ (T *ᵥ v) y := fun y hy ↦ by
      have hle : δ ≤ (T *ᵥ v) y / (1 + |(T *ᵥ d) y|) :=
        Finset.inf'_le (fun z ↦ (T *ᵥ v) z / (1 + |(T *ᵥ d) z|)) hy
      have hden : (0 : ℝ) < 1 + |(T *ᵥ d) y| := by positivity
      calc
        δ * |(T *ᵥ d) y| ≤ δ * (1 + |(T *ᵥ d) y|) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
        _ ≤ (T *ᵥ v) y := (le_div_iff₀ hden).mp hle
    refine ⟨δ, hδ_pos, mem_comap_positive_iff.mpr fun y ↦ ?_,
      mem_comap_positive_iff.mpr fun y ↦ ?_⟩
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy0 : (T *ᵥ v) y = 0
      · rw [hy0, hd_act y hy0, mul_zero, add_zero]
      · have hb := hδ_bound y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩)
        have hneg : -|(T *ᵥ d) y| ≤ (T *ᵥ d) y := neg_abs_le _
        nlinarith
    · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hy0 : (T *ᵥ v) y = 0
      · rw [hy0, hd_act y hy0, mul_zero, sub_zero]
      · have hb := hδ_bound y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy0⟩)
        have hle_abs : (T *ᵥ d) y ≤ |(T *ᵥ d) y| := le_abs_self _
        nlinarith
  · refine ⟨1, one_pos, mem_comap_positive_iff.mpr fun y ↦ ?_,
      mem_comap_positive_iff.mpr fun y ↦ ?_⟩
    · have hy0 : (T *ᵥ v) y = 0 := by
        by_contra hne
        exact hI ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
      rw [one_smul, Matrix.mulVec_add, Pi.add_apply, hy0, hd_act y hy0, add_zero]
    · have hy0 : (T *ᵥ v) y = 0 := by
        by_contra hne
        exact hI ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne⟩⟩
      rw [one_smul, Matrix.mulVec_sub, Pi.sub_apply, hy0, hd_act y hy0, sub_zero]

/-- **Proposition 2** (`\label{prop:ex_ray_rank}`): for a salient homogeneous polyhedral cone
`C = PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ))` on finite index sets, a
nonzero vector `v ∈ C` is an extremal ray generator if and only if the kernel of the active
constraint submatrix of `T` at `v` equals `ℝ ∙ v`. -/
theorem isExtremalRayGen_ofMatrix_iff_ker_activeSubmatrix {Y X : Type*} [Finite Y] [Fintype X]
    {T : Matrix Y X ℝ}
    (hsal : ((PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)) :
      PointedCone ℝ (X → ℝ)) : ConvexCone ℝ (X → ℝ)).Salient)
    {v : X → ℝ}
    (hv_mem : v ∈ PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)))
    (hv_ne : v ≠ 0) :
    (v ≠ 0 ∧
      (ℝ ∙₊ v).IsFaceOf (PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ)))) ↔
      LinearMap.ker (T.submatrix (Subtype.val : {y : Y | (T *ᵥ v) y = 0} → Y) id).mulVecLin =
        (ℝ ∙ v) := by
  let C : PointedCone ℝ (X → ℝ) := PointedCone.comap T.mulVecLin (PointedCone.positive ℝ (Y → ℝ))
  let Kact : Submodule ℝ (X → ℝ) :=
    LinearMap.ker (T.submatrix (Subtype.val : {y : Y | (T *ᵥ v) y = 0} → Y) id).mulVecLin
  have hmem_ker_iff : ∀ u : X → ℝ, u ∈ Kact ↔ ∀ y : Y, (T *ᵥ v) y = 0 → (T *ᵥ u) y = 0 := fun u ↦ by
    refine ⟨fun hu y hy ↦ ?_, fun hu ↦ LinearMap.mem_ker.mpr (funext fun ⟨y, hy⟩ ↦ ?_)⟩
    · have h0 := congrFun (LinearMap.mem_ker.mp hu) ⟨y, hy⟩
      rwa [Matrix.mulVecLin_apply, submatrix_mulVec_apply] at h0
    · rw [Matrix.mulVecLin_apply, submatrix_mulVec_apply]
      exact hu y hy
  have hle_ker : (ℝ ∙ v) ≤ Kact := Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
    (hmem_ker_iff v).mpr fun _ hy ↦ hy
  refine ⟨fun hv ↦ le_antisymm (fun d hd ↦ ?_) hle_ker, fun hker ↦ ?_⟩
  · obtain ⟨δ, hδ_pos, h_add, h_sub⟩ := exists_pos_step_mem_comap hv_mem hd
    have hsum_mem : (1 : ℝ) • (v + δ • d) + (v - δ • d) ∈ (ℝ ∙₊ v) := by
      rw [one_smul, show (v + δ • d) + (v - δ • d) = (2 : ℝ) • v by ext x; simp; ring]
      exact PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, rfl⟩
    have hmem_span : v + δ • d ∈ (ℝ ∙ v) :=
      PointedCone.hull_le_span ℝ {v} (hv.2.mem_of_smul_add_mem h_add h_sub one_pos hsum_mem)
    have hδd : δ • d ∈ (ℝ ∙ v) := by
      simpa only [add_sub_cancel_left] using
        Submodule.sub_mem (ℝ ∙ v) hmem_span (Submodule.mem_span_singleton_self v)
    simpa [inv_smul_smul₀ hδ_pos.ne'] using Submodule.smul_mem (ℝ ∙ v) δ⁻¹ hδd
  · refine ⟨hv_ne, ⟨Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_mem),
      fun {x w a} hx hw ha hsum ↦ ?_⟩⟩
    obtain ⟨c, _, hc_eq⟩ := PointedCone.mem_hull_singleton.mp hsum
    have hx_ker : x ∈ Kact := (hmem_ker_iff x).mpr fun y hy ↦ by
      have hrow : a * (T *ᵥ x) y + (T *ᵥ w) y = 0 := by
        have hcongr := congrFun (congrArg (T *ᵥ ·) hc_eq) y
        simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, hy, mul_zero] at hcongr
        exact hcongr.symm
      have hx_nn := mem_comap_positive_iff.mp hx y
      have hw_nn := mem_comap_positive_iff.mp hw y
      have hax0 : a * (T *ᵥ x) y = 0 := by nlinarith
      exact (mul_eq_zero.mp hax0).resolve_left ha.ne'
    change x ∈ LinearMap.ker
      (T.submatrix (Subtype.val : {y : Y | (T *ᵥ v) y = 0} → Y) id).mulVecLin at hx_ker
    rw [hker] at hx_ker
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hx_ker
    have hr_nn : 0 ≤ r := by
      by_contra hr_neg
      push Not at hr_neg
      have hneg_pos : 0 < -r := neg_pos.mpr hr_neg
      have hnv : -v ∈ C := by
        have hsmul := C.smul_mem (inv_nonneg.mpr hneg_pos.le) hx
        have heq : (-r)⁻¹ • (r • v) = -v := by
          rw [smul_smul, inv_neg, neg_mul, inv_mul_cancel₀ hr_neg.ne, neg_one_smul]
        rwa [heq] at hsmul
      exact hsal v hv_mem hv_ne hnv
    exact PointedCone.mem_hull_singleton.mpr ⟨r, hr_nn, rfl⟩

end Papers.arxiv_2605_02319

end
