module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Francis Dixon, "Schur-Riesz
   Variational Enrichment: A Generalized Refinement Framework for Finite Elements",
   arXiv:2608.11764, https://arxiv.org/abs/2608.11764. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Core Definitions for Schur--Riesz Variational Refinement (`arXiv:2608.11764`)

This module defines the shared Schur--Riesz variational refinement operators on real Hilbert spaces
and proves the fundamental orthogonal-projection and Moore--Penrose pseudoinverse identities
reused throughout the formalization of `arXiv:2608.11764`.

## Main definitions
- `Papers.arxiv_2608_11764.innovationOp`: projected innovation operator
  `Q = (I - P_Z) (T ∘ C)`.
- `Papers.arxiv_2608_11764.schurGram`: Schur Gram operator `D = Q* Q`.
- `Papers.arxiv_2608_11764.schurResidual`: projected residual vector `b = Q* r`.
- `Papers.arxiv_2608_11764.schurGain`: exact Schur gain `⟪b, D† b⟫`.
- `Papers.arxiv_2608_11764.minresResidual`: minimum-residual error `r = g - P_Z g`.

## Main results
- `Papers.arxiv_2608_11764.starProjection_sup_of_le_orthogonal`: additive decomposition of
  orthogonal projections onto orthogonal closed subspaces.
- `Papers.arxiv_2608_11764.starProjection_range_eq_apply_moorePenrose`: explicit formula
  `P_{ran Q} r = Q (D† (Q* r))`.
- `Papers.arxiv_2608_11764.schurGain_eq_residual_drop`: exact drop in squared residual norm
  from adjoining a finite-dimensional candidate block.
- `Papers.arxiv_2608_11764.schurGain_le_div_of_lower_bound` and
  `Papers.arxiv_2608_11764.div_le_schurGain_of_upper_bound`: two-sided quotient Riesz bounds
  on the exact Schur gain.
- `Papers.arxiv_2608_11764.nesting_minres_monotone`: monotonicity of the minimum residual
  under nested approximation spaces (Section 2.2).
-/

public section

namespace Papers.arxiv_2608_11764

open scoped InnerProductSpace

section CoreDefs

variable {X Y E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Projected innovation operator `Q = (I - P_Z) ∘ T ∘ C` removing content already represented
by the closed subspace `Z ⊆ Y`. -/
noncomputable def innovationOp (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : E →L[ℝ] X) : E →L[ℝ] Y :=
  Zᗮ.starProjection.comp (T.comp C)

theorem innovationOp_def (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : E →L[ℝ] X) :
    innovationOp Z T C = Zᗮ.starProjection.comp (T.comp C) := by
  rfl

@[simp]
theorem innovationOp_apply (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : E →L[ℝ] X) (e : E) :
    innovationOp Z T C e = Zᗮ.starProjection (T (C e)) := by
  rfl

/-- Minimum-residual error `r = g - P_Z g` for a closed image subspace `Z ⊆ Y`. -/
noncomputable def minresResidual (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (g : Y) : Y :=
  g - Z.starProjection g

theorem minresResidual_def (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (g : Y) :
    minresResidual Z g = g - Z.starProjection g := by
  rfl

@[simp]
theorem minresResidual_eq_orthogonal_starProjection (Z : Submodule ℝ Y)
    [Z.HasOrthogonalProjection] (g : Y) :
    minresResidual Z g = Zᗮ.starProjection g := by
  rw [minresResidual_def]
  exact (eq_sub_of_add_eq' (Z.starProjection_add_starProjection_orthogonal g)).symm

theorem minresResidual_mem_orthogonal (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (g : Y) :
    minresResidual Z g ∈ Zᗮ := by
  rw [minresResidual_eq_orthogonal_starProjection]
  exact Zᗮ.starProjection_apply_mem g

section AdjointDefs

variable [CompleteSpace Y] [CompleteSpace E]

/-- Schur Gram operator `D = Q* Q : E →L[ℝ] E` of a bounded innovation operator `Q : E →L[ℝ] Y`. -/
noncomputable def schurGram (Q : E →L[ℝ] Y) : E →L[ℝ] E :=
  Q.adjoint.comp Q

theorem schurGram_def (Q : E →L[ℝ] Y) :
    schurGram Q = Q.adjoint.comp Q := by
  rfl

@[simp]
theorem schurGram_apply (Q : E →L[ℝ] Y) (e : E) :
    schurGram Q e = Q.adjoint (Q e) := by
  rfl

/-- Projected residual coefficient vector `b = Q* r ∈ E`. -/
noncomputable def schurResidual (Q : E →L[ℝ] Y) (r : Y) : E :=
  Q.adjoint r

theorem schurResidual_def (Q : E →L[ℝ] Y) (r : Y) :
    schurResidual Q r = Q.adjoint r := by
  rfl

/-- Exact Schur variational gain `G_C = ⟪b, D† b⟫` associated to a finite-dimensional candidate
innovation operator `Q : E →L[ℝ] Y` and residual `r ∈ Y`. -/
noncomputable def schurGain [FiniteDimensional ℝ E] (Q : E →L[ℝ] Y) (r : Y) : ℝ :=
  ⟪schurResidual Q r, (schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r)⟫_ℝ

theorem schurGain_def [FiniteDimensional ℝ E] (Q : E →L[ℝ] Y) (r : Y) :
    schurGain Q r =
      ⟪schurResidual Q r,
        (schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r)⟫_ℝ := by
  rfl

end AdjointDefs

end CoreDefs

section OrthogonalProjectionAPI

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Distance optimality of orthogonal projection: for every `z ∈ Z`,
`‖g - P_Z g‖ ≤ ‖g - z‖`. -/
theorem norm_minresResidual_le (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (g : Y) {z : Y} (hz : z ∈ Z) :
    ‖minresResidual Z g‖ ≤ ‖g - z‖ := by
  rw [minresResidual_def]
  have horth : ⟪g - Z.starProjection g, Z.starProjection g - z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (Z.sub_starProjection_mem_orthogonal g) _
      (Z.sub_mem (Z.starProjection_apply_mem g) hz)
  have hsplit : g - z = (g - Z.starProjection g) + (Z.starProjection g - z) := by abel
  have hsq : ‖g - Z.starProjection g‖ ^ 2 ≤ ‖g - z‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth]
    nlinarith [sq_nonneg ‖Z.starProjection g - z‖]
  nlinarith [norm_nonneg (g - Z.starProjection g), norm_nonneg (g - z)]

/-- Monotonicity of the minimum-residual error under nested subspaces (Section 2.2):
enlarging the approximation subspace cannot increase the residual norm. -/
theorem nesting_minres_monotone {Z₁ Z₂ : Submodule ℝ Y}
    [Z₁.HasOrthogonalProjection] [Z₂.HasOrthogonalProjection]
    (hZ : Z₁ ≤ Z₂) (g : Y) :
    ‖minresResidual Z₂ g‖ ≤ ‖minresResidual Z₁ g‖ := by
  have hmem : Z₁.starProjection g ∈ Z₂ := hZ (Z₁.starProjection_apply_mem g)
  exact norm_minresResidual_le Z₂ g hmem

/-- Pythagoras for a closed subspace `Z`: `‖g - P_Z g‖² = ‖g‖² - ‖P_Z g‖²`. -/
theorem norm_minresResidual_sq (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (g : Y) :
    ‖minresResidual Z g‖ ^ 2 = ‖g‖ ^ 2 - ‖Z.starProjection g‖ ^ 2 := by
  have hpyth := Submodule.norm_sq_eq_add_norm_sq_starProjection (S := Z) g
  rw [minresResidual_eq_orthogonal_starProjection]
  linarith

/-- Characterization of the orthogonal projection `P_Z y`: `p = P_Z y` iff `p ∈ Z` and
`y - p ∈ Zᗮ`. -/
theorem starProjection_eq_of_mem_of_sub_mem_orthogonal (Z : Submodule ℝ Y)
    [Z.HasOrthogonalProjection] {y p : Y} (hp : p ∈ Z) (horth : y - p ∈ Zᗮ) :
    Z.starProjection y = p := by
  have hdiff : Z.starProjection y - p ∈ Z := Z.sub_mem (Z.starProjection_apply_mem y) hp
  have hdiff_orth : Z.starProjection y - p ∈ Zᗮ := by
    have hsub : Z.starProjection y - p = (y - p) - (y - Z.starProjection y) := by abel
    rw [hsub]
    exact Zᗮ.sub_mem horth (Z.sub_starProjection_mem_orthogonal y)
  have h0 : ⟪Z.starProjection y - p, Z.starProjection y - p⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hdiff_orth _ hdiff
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- Additive decomposition of orthogonal projections onto mutually orthogonal closed subspaces:
if `W ≤ Zᗮ`, then `P_{Z ⊔ W} y = P_Z y + P_W y`. -/
theorem starProjection_sup_of_le_orthogonal {Z W : Submodule ℝ Y}
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] [(Z ⊔ W).HasOrthogonalProjection]
    (hZW : W ≤ Zᗮ) (y : Y) :
    (Z ⊔ W).starProjection y = Z.starProjection y + W.starProjection y := by
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal (Z ⊔ W) ?_ ?_
  · exact Submodule.add_mem (Z ⊔ W) (Submodule.mem_sup_left (Z.starProjection_apply_mem y))
      (Submodule.mem_sup_right (W.starProjection_apply_mem y))
  · intro u hu
    rcases Submodule.mem_sup.1 hu with ⟨z, hz, w, hw, rfl⟩
    have hzW : ⟪W.starProjection y, z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 (hZW (W.starProjection_apply_mem y)) z hz
    have hwZ : ⟪Z.starProjection y, w⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (hZW hw) _ (Z.starProjection_apply_mem y)
    have h1 : ⟪y - Z.starProjection y, z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 (Z.sub_starProjection_mem_orthogonal y) z hz
    have h2 : ⟪y - W.starProjection y, w⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal y) w hw
    have h1' : ⟪y - Z.starProjection y - W.starProjection y, z⟫_ℝ = 0 := by
      rw [inner_sub_left, h1, hzW, sub_zero]
    have h2' : ⟪y - W.starProjection y - Z.starProjection y, w⟫_ℝ = 0 := by
      rw [inner_sub_left, h2, hwZ, sub_zero]
    have hl : y - (Z.starProjection y + W.starProjection y) =
        y - Z.starProjection y - W.starProjection y := by abel
    have hr : y - (Z.starProjection y + W.starProjection y) =
        y - W.starProjection y - Z.starProjection y := by abel
    rw [real_inner_comm, inner_add_right, hl, h1', ← hl, hr, h2', add_zero]

/-- Orthogonal-projection Pythagorean drop: when `W ≤ Zᗮ`,
`‖g - P_Z g‖² - ‖g - P_{Z ⊔ W} g‖² = ‖P_W (g - P_Z g)‖²`. -/
theorem norm_sq_minresResidual_sub_of_le_orthogonal {Z W : Submodule ℝ Y}
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] [(Z ⊔ W).HasOrthogonalProjection]
    (hZW : W ≤ Zᗮ) (g : Y) :
    ‖minresResidual Z g‖ ^ 2 - ‖minresResidual (Z ⊔ W) g‖ ^ 2 =
      ‖W.starProjection (minresResidual Z g)‖ ^ 2 := by
  have hPWZ : W.starProjection (Z.starProjection g) = 0 := by
    refine starProjection_eq_of_mem_of_sub_mem_orthogonal W W.zero_mem ?_
    rw [sub_zero]
    intro w hw
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (hZW hw) _ (Z.starProjection_apply_mem g)
  have hPW : W.starProjection (minresResidual Z g) = W.starProjection g := by
    rw [minresResidual_def, map_sub, hPWZ, sub_zero]
  have horth : ⟪Z.starProjection g, W.starProjection g⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (hZW (W.starProjection_apply_mem g)) _
      (Z.starProjection_apply_mem g)
  rw [norm_minresResidual_sq, norm_minresResidual_sq, starProjection_sup_of_le_orthogonal hZW,
    norm_add_sq_real, horth, hPW]
  ring

/-- Range of the innovation operator lies in `Zᗮ`. -/
theorem range_innovationOp_le_orthogonal {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : E →L[ℝ] X) :
    LinearMap.range (innovationOp Z T C).toLinearMap ≤ Zᗮ := by
  rintro y ⟨e, rfl⟩
  exact Zᗮ.starProjection_apply_mem (T (C e))

/-- Adjoining `range (T ∘ C)` to `Z` yields the same space as adjoining `range Q`. -/
theorem sup_range_comp_eq_sup_range_innovationOp {X E : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : E →L[ℝ] X) :
    Z ⊔ LinearMap.range (T.comp C).toLinearMap =
      Z ⊔ LinearMap.range (innovationOp Z T C).toLinearMap := by
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro y ⟨e, rfl⟩
    have hsplit : T (C e) = Z.starProjection (T (C e)) + Zᗮ.starProjection (T (C e)) :=
      (Z.starProjection_add_starProjection_orthogonal (T (C e))).symm
    rw [show (T.comp C).toLinearMap e = T (C e) from rfl, hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Z.starProjection_apply_mem _))
      (Submodule.mem_sup_right ⟨e, rfl⟩)
  · refine sup_le le_sup_left ?_
    rintro y ⟨e, rfl⟩
    have hsplit : Zᗮ.starProjection (T (C e)) = T (C e) - Z.starProjection (T (C e)) :=
      eq_sub_of_add_eq' (Z.starProjection_add_starProjection_orthogonal (T (C e)))
    rw [show (innovationOp Z T C).toLinearMap e = Zᗮ.starProjection (T (C e)) from rfl, hsplit]
    exact Submodule.sub_mem _ (Submodule.mem_sup_right ⟨e, rfl⟩)
      (Submodule.mem_sup_left (Z.starProjection_apply_mem _))

end OrthogonalProjectionAPI

section SchurGramAPI

variable {Y E : Type*}
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Inner product identity `⟪x, D y⟫ = ⟪Q x, Q y⟫`. -/
theorem inner_schurGram (Q : E →L[ℝ] Y) (x y : E) :
    ⟪x, schurGram Q y⟫_ℝ = ⟪Q x, Q y⟫_ℝ := by
  rw [schurGram_apply, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form identity `⟪x, D x⟫ = ‖Q x‖²`. -/
theorem inner_schurGram_self (Q : E →L[ℝ] Y) (x : E) :
    ⟪x, schurGram Q x⟫_ℝ = ‖Q x‖ ^ 2 := by
  rw [inner_schurGram, real_inner_self_eq_norm_sq]

/-- `D = Q* Q` is symmetric (self-adjoint). -/
theorem isSymmetric_schurGram (Q : E →L[ℝ] Y) :
    (schurGram Q).toLinearMap.IsSymmetric := by
  intro x y
  change ⟪schurGram Q x, y⟫_ℝ = ⟪x, schurGram Q y⟫_ℝ
  rw [real_inner_comm, inner_schurGram, inner_schurGram, real_inner_comm]

/-- Kernel equality `ker(Q* Q) = ker Q`. -/
theorem ker_schurGram_eq_ker (Q : E →L[ℝ] Y) :
    LinearMap.ker (schurGram Q).toLinearMap = LinearMap.ker Q.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hnorm : ‖Q x‖ ^ 2 = 0 := by
      rw [← inner_schurGram_self, hx, inner_zero_right]
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)
  · intro hx
    rw [schurGram_apply, hx, map_zero]

/-- `Q* r` is orthogonal to `ker Q`. -/
theorem schurResidual_mem_ker_orthogonal (Q : E →L[ℝ] Y) (r : Y) :
    schurResidual Q r ∈ (LinearMap.ker Q.toLinearMap)ᗮ := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  rw [schurResidual_def, ContinuousLinearMap.adjoint_inner_right,
    show Q z = 0 from hz, inner_zero_left]

/-- `ran(Q* Q) = (ker Q)ᗮ` when `E` is finite-dimensional. -/
theorem range_schurGram_eq_ker_orthogonal [FiniteDimensional ℝ E] (Q : E →L[ℝ] Y) :
    LinearMap.range (schurGram Q).toLinearMap = (LinearMap.ker Q.toLinearMap)ᗮ := by
  have hle : LinearMap.range (schurGram Q).toLinearMap ≤ (LinearMap.ker Q.toLinearMap)ᗮ := by
    rintro _ ⟨x, rfl⟩
    exact schurResidual_mem_ker_orthogonal Q (Q x)
  apply Submodule.eq_of_le_of_finrank_eq hle
  have h1 := LinearMap.finrank_range_add_finrank_ker (schurGram Q).toLinearMap
  have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker Q.toLinearMap)
  rw [ker_schurGram_eq_ker] at h1
  omega

/-- For finite-dimensional `E`, `D†` is symmetric. -/
theorem isSymmetric_moorePenroseInverse_schurGram [FiniteDimensional ℝ E] (Q : E →L[ℝ] Y) :
    (schurGram Q).toLinearMap.moorePenroseInverse.IsSymmetric := by
  have hsymm := isSymmetric_schurGram Q
  have hadj : (schurGram Q).toLinearMap.adjoint = (schurGram Q).toLinearMap :=
    LinearMap.IsSymmetric.adjoint_eq hsymm
  have hmp := LinearMap.moorePenroseInverse_adjoint (A := (schurGram Q).toLinearMap)
  rw [hadj] at hmp
  intro x y
  have h := LinearMap.adjoint_inner_left (schurGram Q).toLinearMap.moorePenroseInverse y x
  rw [← hmp] at h
  exact h

/-- `D (D† x) = x` for every `x ∈ (ker Q)ᗮ`. -/
theorem schurGram_moorePenroseInverse_of_mem_ker_orthogonal [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) {x : E} (hx : x ∈ (LinearMap.ker Q.toLinearMap)ᗮ) :
    schurGram Q ((schurGram Q).toLinearMap.moorePenroseInverse x) = x := by
  rw [← range_schurGram_eq_ker_orthogonal] at hx
  rcases hx with ⟨z, rfl⟩
  exact (LinearMap.isMoorePenroseInverse_moorePenroseInverse (schurGram Q).toLinearMap)
    |>.apply_apply_apply z

/-- `D† x ∈ (ker Q)ᗮ` for every `x ∈ E`. -/
theorem moorePenroseInverse_schurGram_mem_ker_orthogonal [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) (x : E) :
    (schurGram Q).toLinearMap.moorePenroseInverse x ∈ (LinearMap.ker Q.toLinearMap)ᗮ := by
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hdz : (schurGram Q).toLinearMap z = 0 := by
    change schurGram Q z = 0
    rw [schurGram_apply, show Q z = 0 from hz, map_zero]
  have hmp := LinearMap.isMoorePenroseInverse_moorePenroseInverse (schurGram Q).toLinearMap
  have hcomp :
      (schurGram Q).toLinearMap.moorePenroseInverse x =
        ((schurGram Q).toLinearMap.moorePenroseInverse ∘ₗ (schurGram Q).toLinearMap)
          ((schurGram Q).toLinearMap.moorePenroseInverse x) :=
    (hmp.apply_apply_apply' x).symm
  rw [hcomp, ← hmp.isSymmetric_comp', LinearMap.comp_apply, hdz, map_zero, inner_zero_left]

/-- Explicit orthogonal projection onto `ran Q` via the Schur Gram pseudoinverse:
`P_{ran Q} r = Q (D† (Q* r))`. -/
theorem starProjection_range_eq_apply_moorePenrose [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) (r : Y) :
    (LinearMap.range Q.toLinearMap).starProjection r =
      Q ((schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r)) := by
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal (LinearMap.range Q.toLinearMap) ?_ ?_
  · exact ⟨(schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r), rfl⟩
  · rintro _ ⟨e, rfl⟩
    rw [real_inner_comm]
    change ⟪r - Q ((schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r)), Q e⟫_ℝ = 0
    rw [inner_sub_left, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.adjoint_inner_left, ← schurResidual_def, ← schurGram_apply,
      schurGram_moorePenroseInverse_of_mem_ker_orthogonal Q (schurResidual_mem_ker_orthogonal Q r),
      sub_self]

/-- Squared norm of the projection onto `ran Q` equals the Schur gain `⟪b, D† b⟫`. -/
theorem norm_sq_starProjection_range_eq_schurGain [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) (r : Y) :
    ‖(LinearMap.range Q.toLinearMap).starProjection r‖ ^ 2 = schurGain Q r := by
  rw [starProjection_range_eq_apply_moorePenrose, ← inner_schurGram_self,
    schurGram_moorePenroseInverse_of_mem_ker_orthogonal Q (schurResidual_mem_ker_orthogonal Q r),
    real_inner_comm, schurGain_def]

/-- The exact Schur gain is always nonnegative. -/
theorem schurGain_nonneg [FiniteDimensional ℝ E] (Q : E →L[ℝ] Y) (r : Y) :
    0 ≤ schurGain Q r := by
  rw [← norm_sq_starProjection_range_eq_schurGain]
  exact sq_nonneg _

omit [CompleteSpace Y] in
/-- If `W ≤ Zᗮ` and both `Z` and `W` admit orthogonal projections, then `Z ⊔ W` also admits
an orthogonal projection. -/
theorem hasOrthogonalProjection_sup_of_le_orthogonal {Z W : Submodule ℝ Y}
    [Z.HasOrthogonalProjection] [W.HasOrthogonalProjection] (hZW : W ≤ Zᗮ) :
    (Z ⊔ W).HasOrthogonalProjection := by
  refine ⟨fun y => ?_⟩
  refine ⟨Z.starProjection y + W.starProjection y,
    Submodule.add_mem _ (Submodule.mem_sup_left (Z.starProjection_apply_mem y))
      (Submodule.mem_sup_right (W.starProjection_apply_mem y)), ?_⟩
  intro u hu
  rcases Submodule.mem_sup.1 hu with ⟨z, hz, w, hw, rfl⟩
  have hzW : ⟪W.starProjection y, z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (hZW (W.starProjection_apply_mem y)) z hz
  have hwZ : ⟪Z.starProjection y, w⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 (hZW hw) _ (Z.starProjection_apply_mem y)
  have h1 : ⟪y - Z.starProjection y, z⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (Z.sub_starProjection_mem_orthogonal y) z hz
  have h2 : ⟪y - W.starProjection y, w⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (W.sub_starProjection_mem_orthogonal y) w hw
  have h1' : ⟪y - Z.starProjection y - W.starProjection y, z⟫_ℝ = 0 := by
    rw [inner_sub_left, h1, hzW, sub_zero]
  have h2' : ⟪y - W.starProjection y - Z.starProjection y, w⟫_ℝ = 0 := by
    rw [inner_sub_left, h2, hwZ, sub_zero]
  have hl : y - (Z.starProjection y + W.starProjection y) =
      y - Z.starProjection y - W.starProjection y := by abel
  have hr : y - (Z.starProjection y + W.starProjection y) =
      y - W.starProjection y - Z.starProjection y := by abel
  rw [real_inner_comm, inner_add_right, hl, h1', ← hl, hr, h2', add_zero]

omit [CompleteSpace Y] [CompleteSpace E] in
/-- Adjoining a finite-dimensional image `range (T ∘ C)` to an orthogonally complemented subspace
`Z` yields an orthogonally complemented subspace. -/
theorem hasOrthogonalProjection_sup_range_comp {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ E]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection] (T : X →L[ℝ] Y) (C : E →L[ℝ] X) :
    (Z ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection := by
  rw [sup_range_comp_eq_sup_range_innovationOp Z T C]
  have _ : FiniteDimensional ℝ (LinearMap.range (innovationOp Z T C).toLinearMap) :=
    LinearMap.finiteDimensional_range (innovationOp Z T C).toLinearMap
  have _ : (LinearMap.range (innovationOp Z T C).toLinearMap).HasOrthogonalProjection :=
    inferInstance
  exact hasOrthogonalProjection_sup_of_le_orthogonal (range_innovationOp_le_orthogonal Z T C)

/-- Exact squared residual drop from adjoining a finite-dimensional block `C : E →L[ℝ] X`:
`‖g - P_Z g‖² - ‖g - P_{Z + T(ran C)} g‖² = ⟪b, D† b⟫`. -/
theorem schurGain_eq_residual_drop {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ E]
    (Z : Submodule ℝ Y) [Z.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C : E →L[ℝ] X)
    [(Z ⊔ LinearMap.range (T.comp C).toLinearMap).HasOrthogonalProjection] (g : Y) :
    ‖minresResidual Z g‖ ^ 2 -
        ‖minresResidual (Z ⊔ LinearMap.range (T.comp C).toLinearMap) g‖ ^ 2 =
      schurGain (innovationOp Z T C) (minresResidual Z g) := by
  set Q := innovationOp Z T C
  have hsup : Z ⊔ LinearMap.range (T.comp C).toLinearMap = Z ⊔ LinearMap.range Q.toLinearMap :=
    sup_range_comp_eq_sup_range_innovationOp Z T C
  have hle : LinearMap.range Q.toLinearMap ≤ Zᗮ := range_innovationOp_le_orthogonal Z T C
  have _ : FiniteDimensional ℝ (LinearMap.range Q.toLinearMap) :=
    LinearMap.finiteDimensional_range Q.toLinearMap
  have _ : (LinearMap.range Q.toLinearMap).HasOrthogonalProjection := inferInstance
  have _ : (Z ⊔ LinearMap.range Q.toLinearMap).HasOrthogonalProjection :=
    hasOrthogonalProjection_sup_of_le_orthogonal hle
  have hproj_eq :
      minresResidual (Z ⊔ LinearMap.range (T.comp C).toLinearMap) g =
        minresResidual (Z ⊔ LinearMap.range Q.toLinearMap) g := by
    rw [minresResidual_def, minresResidual_def]
    congr 1
    refine starProjection_eq_of_mem_of_sub_mem_orthogonal _ ?_ ?_
    · rw [hsup]
      exact (Z ⊔ LinearMap.range Q.toLinearMap).starProjection_apply_mem g
    · rw [hsup]
      exact (Z ⊔ LinearMap.range Q.toLinearMap).sub_starProjection_mem_orthogonal g
  rw [hproj_eq, norm_sq_minresResidual_sub_of_le_orthogonal hle g,
    norm_sq_starProjection_range_eq_schurGain]

/-- Upper bound on the Schur gain from a quotient lower Riesz bound `D ⪰ A I` on `(ker Q)ᗮ`:
`G_C ≤ ‖b‖² / A`. -/
theorem schurGain_le_div_of_lower_bound [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) (r : Y) {A : ℝ} (hA : 0 < A)
    (hlow : ∀ z ∈ (LinearMap.ker Q.toLinearMap)ᗮ, A * ‖z‖ ^ 2 ≤ ⟪z, schurGram Q z⟫_ℝ) :
    schurGain Q r ≤ ‖schurResidual Q r‖ ^ 2 / A := by
  set z := (schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r)
  have hz : z ∈ (LinearMap.ker Q.toLinearMap)ᗮ :=
    moorePenroseInverse_schurGram_mem_ker_orthogonal Q _
  have hDz : schurGram Q z = schurResidual Q r :=
    schurGram_moorePenroseInverse_of_mem_ker_orthogonal Q (schurResidual_mem_ker_orthogonal Q r)
  have hgain : schurGain Q r = ⟪z, schurGram Q z⟫_ℝ := by
    rw [schurGain_def, hDz, real_inner_comm]
  have h1 : A * ‖z‖ ^ 2 ≤ schurGain Q r := by
    rw [hgain]
    exact hlow z hz
  have hcs : schurGain Q r ≤ ‖schurResidual Q r‖ * ‖z‖ := by
    rw [schurGain_def]
    exact real_inner_le_norm _ _
  have hgnn : 0 ≤ schurGain Q r := schurGain_nonneg Q r
  have hsq : A * schurGain Q r ^ 2 ≤ ‖schurResidual Q r‖ ^ 2 * schurGain Q r := by
    have hmul : A * schurGain Q r ^ 2 ≤ A * (‖schurResidual Q r‖ * ‖z‖) ^ 2 := by
      gcongr
    calc
      A * schurGain Q r ^ 2 ≤ A * (‖schurResidual Q r‖ * ‖z‖) ^ 2 := hmul
      _ = ‖schurResidual Q r‖ ^ 2 * (A * ‖z‖ ^ 2) := by ring
      _ ≤ ‖schurResidual Q r‖ ^ 2 * schurGain Q r := by gcongr
  rcases eq_or_lt_of_le hgnn with hzero | hpos
  · rw [← hzero]
    exact div_nonneg (sq_nonneg _) hA.le
  · rw [le_div_iff₀ hA]
    nlinarith

/-- Lower bound on the Schur gain from a quotient upper Riesz bound `D ⪯ B I` on `(ker Q)ᗮ`:
`‖b‖² / B ≤ G_C`. -/
theorem div_le_schurGain_of_upper_bound [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) (r : Y) {B : ℝ} (hB : 0 < B)
    (hup : ∀ z ∈ (LinearMap.ker Q.toLinearMap)ᗮ, ⟪z, schurGram Q z⟫_ℝ ≤ B * ‖z‖ ^ 2) :
    ‖schurResidual Q r‖ ^ 2 / B ≤ schurGain Q r := by
  set b := schurResidual Q r
  set z := (schurGram Q).toLinearMap.moorePenroseInverse b
  have hb : b ∈ (LinearMap.ker Q.toLinearMap)ᗮ := schurResidual_mem_ker_orthogonal Q r
  have hDz : schurGram Q z = b :=
    schurGram_moorePenroseInverse_of_mem_ker_orthogonal Q hb
  have hQb : ‖Q b‖ ^ 2 ≤ B * ‖b‖ ^ 2 := by
    rw [← inner_schurGram_self]
    exact hup b hb
  have hQz : ‖Q z‖ ^ 2 = schurGain Q r := by
    rw [← inner_schurGram_self, hDz, real_inner_comm, schurGain_def]
  have hinner : ⟪Q z, Q b⟫_ℝ = ‖b‖ ^ 2 := by
    rw [← inner_schurGram]
    change ⟪z, (schurGram Q).toLinearMap b⟫_ℝ = ‖b‖ ^ 2
    rw [← isSymmetric_schurGram Q,
      show (schurGram Q).toLinearMap z = b from hDz, real_inner_self_eq_norm_sq]
  have hcs : (‖b‖ ^ 2) ^ 2 ≤ ‖Q z‖ ^ 2 * ‖Q b‖ ^ 2 := by
    rw [← hinner]
    have h := abs_real_inner_le_norm (Q z) (Q b)
    have hsq : |⟪Q z, Q b⟫_ℝ| ^ 2 ≤ (‖Q z‖ * ‖Q b‖) ^ 2 := by
      nlinarith [abs_nonneg ⟪Q z, Q b⟫_ℝ, h]
    rw [sq_abs] at hsq
    linarith [mul_pow ‖Q z‖ ‖Q b‖ 2]
  rw [hQz] at hcs
  have hgnn : 0 ≤ schurGain Q r := schurGain_nonneg Q r
  have hchain : ‖b‖ ^ 4 ≤ schurGain Q r * (B * ‖b‖ ^ 2) := by
    have h4 : (‖b‖ ^ 2) ^ 2 = ‖b‖ ^ 4 := by ring
    rw [← h4]
    exact hcs.trans (mul_le_mul_of_nonneg_left hQb hgnn)
  rw [div_le_iff₀ hB]
  rcases eq_or_lt_of_le (sq_nonneg ‖b‖) with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg hgnn hB.le
  · nlinarith

end SchurGramAPI

end Papers.arxiv_2608_11764
