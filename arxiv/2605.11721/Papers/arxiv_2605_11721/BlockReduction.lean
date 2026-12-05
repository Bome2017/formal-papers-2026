module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11721.SpatialDiscretization

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Algebraic Block Reduction and One-Step Dual-SAV Reconstruction

Dual zero-mean load projection, frozen normal and tangential linear response vectors ($L^2$ and
subspace $H^{-1}$ normal metrics), explicit mesh SAV scalar update, $(K + 1)$-dimensional reduced
nonlinear residual map, and exact bidirectional equivalence with fully discrete SAV dissipation
(`arXiv:2605.11721v1`, Sections 6.5 and 6.7).

## Main declarations
* `dualZeroMeanProj`, `sum_dualZeroMeanProj`, `dualZeroMeanProj_idem`, `dualZeroMeanProj_self`,
  `dotProduct_dualZeroMeanProj_of_mem_zeroMean`, `dualZeroMeanProj_eq_zero_iff`,
  `hMinusOne_response_zero_of_smul_mass`.
* `normalGeomResponse`, `normalConstraintResponse`, `tangentMeshResponse`, `subspaceResponse`,
  `subspaceResponse_dualZeroMeanProj`, `meshSAVDenom`, `one_le_meshSAVDenom`, `meshSAVUpdate`,
  `synthesizedTangentVel`, `meshSAVUpdate_sub_div_dt`.
* `synthesizedNormalVel`, `intermediatePolygon`, `reducedSAVResidual`, `reducedResidual`,
  `finrank_reducedUnknownSpace`, `block_reduction_iff_fully_discrete`,
  `block_reduction_subspace_iff_fully_discrete`, `algorithm_one_step_dissipation`,
  `algorithm_one_step_subspace_dissipation`.

## Source correspondence
* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Section 6.5 (`\label{subsec:block_reduction}`, lines 2201--2455): `dualZeroMeanProj`,
    `normalGeomResponse`, `normalConstraintResponse`, `tangentMeshResponse`, `subspaceResponse`,
    `synthesizedTangentVel`, `meshSAVUpdate`, `synthesizedNormalVel`, `intermediatePolygon`,
    `reducedSAVResidual`, `reducedResidual`, `block_reduction_iff_fully_discrete`,
    `block_reduction_subspace_iff_fully_discrete`, `hMinusOne_response_zero_of_smul_mass`.
  - Section 6.7 (`\label{subsec:algorithmic_summary}`,
    lines 2715--2863): `algorithm_one_step_dissipation`, `algorithm_one_step_subspace_dissipation`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_11721

open Matrix
open scoped Real InnerProductSpace EuclideanGeometry

/-! ### 1. Dual Zero-Mean Load Projection and Constant-Mode Annihilation -/

section DualZeroMeanProjection
variable {N : ℕ}

/-- Dual zero-mean projection $\Pi_{0,h}^* \mathbf{F} = \mathbf{F} -
((\mathbf{1}^\top \mathbf{F}) / (\mathbf{1}^\top \mathbf{m})) \mathbf{m}$ wrt lumped mass $m$. -/
noncomputable def dualZeroMeanProj (m F : Fin N → ℝ) : Fin N → ℝ :=
  F - ((∑ j : Fin N, F j) / (∑ j : Fin N, m j)) • m
theorem dualZeroMeanProj_def (m F : Fin N → ℝ) :
    dualZeroMeanProj m F = F - ((∑ j : Fin N, F j) / (∑ j : Fin N, m j)) • m := by rfl
@[simp] theorem dualZeroMeanProj_apply (m F : Fin N → ℝ) (j : Fin N) :
    dualZeroMeanProj m F j = F j - ((∑ k : Fin N, F k) / (∑ k : Fin N, m k)) * m j := by rfl
@[simp] theorem dualZeroMeanProj_zero (m : Fin N → ℝ) : dualZeroMeanProj m 0 = 0 := by ext j; simp
theorem dualZeroMeanProj_add (m F₁ F₂ : Fin N → ℝ) :
    dualZeroMeanProj m (F₁ + F₂) = dualZeroMeanProj m F₁ + dualZeroMeanProj m F₂ := by
  ext j; simp only [dualZeroMeanProj_apply, Pi.add_apply, Finset.sum_add_distrib, add_div]; ring
theorem dualZeroMeanProj_smul (m : Fin N → ℝ) (c : ℝ) (F : Fin N → ℝ) :
    dualZeroMeanProj m (c • F) = c • dualZeroMeanProj m F := by
  ext j; simp only [dualZeroMeanProj_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- The entries of $\Pi_{0,h}^* \mathbf{F}$ sum to zero whenever $\sum_j m_j \neq 0$. -/
theorem sum_dualZeroMeanProj {m : Fin N → ℝ} (hm : ∑ j : Fin N, m j ≠ 0) (F : Fin N → ℝ) :
    ∑ j : Fin N, dualZeroMeanProj m F j = 0 := by
  simp_rw [dualZeroMeanProj_apply, Finset.sum_sub_distrib, ← Finset.mul_sum, div_mul_cancel₀ _ hm,
    sub_self]

/-- Idempotence and mass annihilation of `dualZeroMeanProj m` when $\sum_j m_j \neq 0$. -/
theorem dualZeroMeanProj_idem {m : Fin N → ℝ} (hm : ∑ j : Fin N, m j ≠ 0) (F : Fin N → ℝ) :
    dualZeroMeanProj m (dualZeroMeanProj m F) = dualZeroMeanProj m F := by
  ext j; rw [dualZeroMeanProj_apply, sum_dualZeroMeanProj hm, zero_div, zero_mul, sub_zero]
theorem dualZeroMeanProj_self {m : Fin N → ℝ} (hm : ∑ j : Fin N, m j ≠ 0) :
    dualZeroMeanProj m m = 0 := by ext j; simp [dualZeroMeanProj_apply, div_self hm]

/-- Pairing invariance of `dualZeroMeanProj m F` on `discreteZeroMeanSubspace m`. -/
theorem dotProduct_dualZeroMeanProj_of_mem_zeroMean (m F : Fin N → ℝ) {V : Fin N → ℝ}
    (hV : V ∈ discreteZeroMeanSubspace m) :
    dotProduct (dualZeroMeanProj m F) V = dotProduct F V := by
  rw [dualZeroMeanProj_def, sub_dotProduct, smul_dotProduct, smul_eq_mul,
    mem_discreteZeroMeanSubspace_iff.mp hV, mul_zero, sub_zero]
theorem dotProduct_of_mem_zeroMean_dualZeroMeanProj (m F : Fin N → ℝ) {V : Fin N → ℝ}
    (hV : V ∈ discreteZeroMeanSubspace m) :
    dotProduct V (dualZeroMeanProj m F) = dotProduct V F := by
  rw [dotProduct_comm, dotProduct_dualZeroMeanProj_of_mem_zeroMean m F hV, dotProduct_comm]

/-- Kernel characterization of `dualZeroMeanProj m` when $\sum_j m_j \neq 0$. -/
theorem dualZeroMeanProj_eq_zero_iff {m : Fin N → ℝ} (hm : ∑ j : Fin N, m j ≠ 0)
    (F : Fin N → ℝ) : dualZeroMeanProj m F = 0 ↔ ∃ c : ℝ, F = c • m := by
  refine ⟨fun h0 ↦ ⟨(∑ j : Fin N, F j) / (∑ j : Fin N, m j), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · exact sub_eq_zero.mp (by rwa [← dualZeroMeanProj_def])
  · subst hc; rw [dualZeroMeanProj_smul, dualZeroMeanProj_self hm, smul_zero]

end DualZeroMeanProjection

/-! ### 2. Frozen Full-Space and Subspace Linear Response Vectors -/

section ResponseVectors
variable {N K : ℕ}

/-- Full-space normal geometric response $\mathbf{V}_{\mathrm{g},h} = -\mathbf{M}_{\nu,h}^{-1}
\mathbf{F}_{\mathrm{g},h}$. -/
noncomputable def normalGeomResponse (Mν : Matrix (Fin N) (Fin N) ℝ) (Fg : Fin N → ℝ) :
    Fin N → ℝ := -(Mν⁻¹ *ᵥ Fg)
theorem normalGeomResponse_def (Mν : Matrix (Fin N) (Fin N) ℝ) (Fg : Fin N → ℝ) :
    normalGeomResponse Mν Fg = -(Mν⁻¹ *ᵥ Fg) := by rfl
@[simp] theorem normalGeomResponse_apply (Mν : Matrix (Fin N) (Fin N) ℝ) (Fg : Fin N → ℝ)
    (j : Fin N) : normalGeomResponse Mν Fg j = -(Mν⁻¹ *ᵥ Fg) j := by rfl

/-- Full-space normal $i$-th constraint response $\mathbf{V}_{i,h} = -\mathbf{M}_{\nu,h}^{-1}
\mathbf{G}_{i,h}$. -/
noncomputable def normalConstraintResponse (Mν : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin K → Fin N → ℝ) (i : Fin K) : Fin N → ℝ := -(Mν⁻¹ *ᵥ G i)
theorem normalConstraintResponse_def (Mν : Matrix (Fin N) (Fin N) ℝ) (G : Fin K → Fin N → ℝ)
    (i : Fin K) : normalConstraintResponse Mν G i = -(Mν⁻¹ *ᵥ G i) := by rfl
@[simp] theorem normalConstraintResponse_apply (Mν : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin K → Fin N → ℝ) (i : Fin K) (j : Fin N) :
    normalConstraintResponse Mν G i j = -(Mν⁻¹ *ᵥ G i) j := by rfl
theorem normalConstraintResponse_eq_normalGeomResponse (Mν : Matrix (Fin N) (Fin N) ℝ)
    (G : Fin K → Fin N → ℝ) (i : Fin K) :
    normalConstraintResponse Mν G i = normalGeomResponse Mν (G i) := by rfl

/-- Full-space tangential mesh response $\mathbf{V}_{\mathrm{m},h} = -\mathbf{M}_{\tau,h}^{-1}
\mathbf{F}_{\mathrm{m},h}$. -/
noncomputable def tangentMeshResponse (Mτ : Matrix (Fin N) (Fin N) ℝ) (Fm : Fin N → ℝ) :
    Fin N → ℝ := -(Mτ⁻¹ *ᵥ Fm)
theorem tangentMeshResponse_def (Mτ : Matrix (Fin N) (Fin N) ℝ) (Fm : Fin N → ℝ) :
    tangentMeshResponse Mτ Fm = -(Mτ⁻¹ *ᵥ Fm) := by rfl
@[simp] theorem tangentMeshResponse_apply (Mτ : Matrix (Fin N) (Fin N) ℝ) (Fm : Fin N → ℝ)
    (j : Fin N) : tangentMeshResponse Mτ Fm j = -(Mτ⁻¹ *ᵥ Fm) j := by rfl

/-- Matrix solve identities and uniqueness for full-space normal and tangential responses. -/
theorem mulVec_normalGeomResponse {Mν : Matrix (Fin N) (Fin N) ℝ} (hMν : IsUnit Mν)
    (Fg : Fin N → ℝ) : Mν *ᵥ normalGeomResponse Mν Fg = -Fg := by
  have hdet : IsUnit Mν.det := (isUnit_iff_isUnit_det Mν).mp hMν
  rw [normalGeomResponse_def, mulVec_neg, mulVec_mulVec, Mν.mul_nonsing_inv hdet, one_mulVec]
theorem eq_normalGeomResponse_iff {Mν : Matrix (Fin N) (Fin N) ℝ} (hMν : IsUnit Mν)
    {Fg V : Fin N → ℝ} : Mν *ᵥ V = -Fg ↔ V = normalGeomResponse Mν Fg := by
  have hdet : IsUnit Mν.det := (isUnit_iff_isUnit_det Mν).mp hMν
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mulVec_normalGeomResponse hMν Fg⟩
  have hmul := congrArg (Mν⁻¹ *ᵥ ·) h
  rw [mulVec_mulVec, Mν.nonsing_inv_mul hdet, one_mulVec, mulVec_neg] at hmul
  exact hmul.trans (normalGeomResponse_def Mν Fg).symm
theorem mulVec_normalConstraintResponse {Mν : Matrix (Fin N) (Fin N) ℝ} (hMν : IsUnit Mν)
    (G : Fin K → Fin N → ℝ) (i : Fin K) :
    Mν *ᵥ normalConstraintResponse Mν G i = -G i := mulVec_normalGeomResponse hMν (G i)
theorem eq_normalConstraintResponse_iff {Mν : Matrix (Fin N) (Fin N) ℝ} (hMν : IsUnit Mν)
    {G : Fin K → Fin N → ℝ} {i : Fin K} {V : Fin N → ℝ} :
    Mν *ᵥ V = -G i ↔ V = normalConstraintResponse Mν G i := eq_normalGeomResponse_iff hMν
theorem mulVec_tangentMeshResponse {Mτ : Matrix (Fin N) (Fin N) ℝ} (hMτ : IsUnit Mτ)
    (Fm : Fin N → ℝ) : Mτ *ᵥ tangentMeshResponse Mτ Fm = -Fm := mulVec_normalGeomResponse hMτ Fm
theorem eq_tangentMeshResponse_iff {Mτ : Matrix (Fin N) (Fin N) ℝ} (hMτ : IsUnit Mτ)
    {Fm V : Fin N → ℝ} : Mτ *ᵥ V = -Fm ↔ V = tangentMeshResponse Mτ Fm :=
  eq_normalGeomResponse_iff hMτ
theorem tangentMeshResponse_ne_zero_iff {Mτ : Matrix (Fin N) (Fin N) ℝ} (hMτ : IsUnit Mτ)
    {Fm : Fin N → ℝ} : tangentMeshResponse Mτ Fm ≠ 0 ↔ Fm ≠ 0 := by
  refine not_congr ⟨fun h0 ↦ ?_, fun hFm ↦ ?_⟩
  · have hm := mulVec_tangentMeshResponse hMτ Fm
    rw [h0, mulVec_zero] at hm; exact neg_eq_zero.mp hm.symm
  · rw [hFm, tangentMeshResponse_def, mulVec_zero, neg_zero]

section SubspaceResponseAPI
variable (Wν : Submodule ℝ (Fin N → ℝ)) {Mν : Matrix (Fin N) (Fin N) ℝ}
  (hMν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u (Mν *ᵥ u))

/-- Subspace normal response vector $\mathbf{V} \in W_\nu$ uniquely solving
$w^\top \mathbf{M}_\nu \mathbf{V} = -w^\top \mathbf{F}$ for all $w \in W_\nu$. -/
noncomputable def subspaceResponse (F : Fin N → ℝ) : Fin N → ℝ :=
  (existsUnique_mem_subspace_dotProduct_mulVec_eq Wν hMν (-F)).choose
theorem subspaceResponse_def (F : Fin N → ℝ) :
    subspaceResponse Wν hMν F =
      (existsUnique_mem_subspace_dotProduct_mulVec_eq Wν hMν (-F)).choose := by rfl
theorem subspaceResponse_mem (F : Fin N → ℝ) : subspaceResponse Wν hMν F ∈ Wν :=
  (existsUnique_mem_subspace_dotProduct_mulVec_eq Wν hMν (-F)).choose_spec.1.1
theorem subspaceResponse_spec (F : Fin N → ℝ) :
    ∀ w ∈ Wν, dotProduct w (Mν *ᵥ subspaceResponse Wν hMν F) = -dotProduct w F := by
  intro w hw; rw [subspaceResponse_def]
  simpa [dotProduct_neg] using
    (existsUnique_mem_subspace_dotProduct_mulVec_eq Wν hMν (-F)).choose_spec.1.2 w hw
theorem eq_subspaceResponse_iff {F V : Fin N → ℝ} :
    (V ∈ Wν ∧ ∀ w ∈ Wν, dotProduct w (Mν *ᵥ V) = -dotProduct w F) ↔
      V = subspaceResponse Wν hMν F := by
  refine ⟨fun ⟨hmem, hgal⟩ ↦ ?_, fun h ↦ h ▸ ⟨subspaceResponse_mem Wν hMν F,
    subspaceResponse_spec Wν hMν F⟩⟩
  rw [subspaceResponse_def]
  exact (existsUnique_mem_subspace_dotProduct_mulVec_eq Wν hMν (-F)).choose_spec.2 V
    ⟨hmem, fun w hw ↦ by rw [dotProduct_neg, hgal w hw]⟩
@[simp] theorem subspaceResponse_zero : subspaceResponse Wν hMν 0 = 0 :=
  ((eq_subspaceResponse_iff Wν hMν).mp ⟨Wν.zero_mem, fun w _ ↦ by simp⟩).symm
end SubspaceResponseAPI

/-- On `discreteZeroMeanSubspace m`, solving against `dualZeroMeanProj m F` yields the exact same
unique subspace response vector as solving against `F`. -/
theorem subspaceResponse_dualZeroMeanProj (m : Fin N → ℝ) {Mν : Matrix (Fin N) (Fin N) ℝ}
    (hMν : ∀ u ∈ discreteZeroMeanSubspace m, u ≠ 0 → 0 < dotProduct u (Mν *ᵥ u))
    (F : Fin N → ℝ) :
    subspaceResponse (discreteZeroMeanSubspace m) hMν (dualZeroMeanProj m F) =
      subspaceResponse (discreteZeroMeanSubspace m) hMν F := by
  symm; rw [← eq_subspaceResponse_iff]
  refine ⟨subspaceResponse_mem (discreteZeroMeanSubspace m) hMν F, fun w hw ↦ ?_⟩
  rw [dotProduct_of_mem_zeroMean_dualZeroMeanProj m F hw]
  exact subspaceResponse_spec (discreteZeroMeanSubspace m) hMν F w hw

/-- **Compatibility of constraints with the discrete $H^{-1}$ zero-mean normal space**: if a
constraint gradient $\mathbf{G}_i = c\,\mathbf{m}$ lies in the constant lumped-mass density mode
($\sum_j m_j \neq 0$), its dual zero-mean projection and $H^{-1}$ subspace response both vanish. -/
theorem hMinusOne_response_zero_of_smul_mass {m : Fin N → ℝ} (hm : ∑ j : Fin N, m j ≠ 0)
    {Mν : Matrix (Fin N) (Fin N) ℝ}
    (hMν : ∀ u ∈ discreteZeroMeanSubspace m, u ≠ 0 → 0 < dotProduct u (Mν *ᵥ u)) (c : ℝ) :
    dualZeroMeanProj m (c • m) = 0 ∧
      (∀ V ∈ discreteZeroMeanSubspace m, dotProduct (c • m) V = 0) ∧
      subspaceResponse (discreteZeroMeanSubspace m) hMν (c • m) = 0 := by
  have hproj : dualZeroMeanProj m (c • m) = 0 :=
    (dualZeroMeanProj_eq_zero_iff hm (c • m)).mpr ⟨c, rfl⟩
  refine ⟨hproj, fun V hV ↦ ?_, ?_⟩
  · rw [smul_dotProduct, smul_eq_mul, mem_discreteZeroMeanSubspace_iff.mp hV, mul_zero]
  · rw [← subspaceResponse_dualZeroMeanProj m hMν (c • m), hproj, subspaceResponse_zero]

end ResponseVectors

/-! ### 3. Explicit Mesh SAV Update and Tangential Velocity Reconstruction -/

section MeshSAVUpdate
variable {N : ℕ}

private lemma dotProduct_tangentMeshResponse_eq_neg_quad {Mτ : Matrix (Fin N) (Fin N) ℝ}
    (hMτ : IsUnit Mτ) (Fm : Fin N → ℝ) :
    dotProduct Fm (tangentMeshResponse Mτ Fm) =
      -dotProduct (Mτ⁻¹ *ᵥ Fm) (Mτ *ᵥ (Mτ⁻¹ *ᵥ Fm)) := by
  set v : Fin N → ℝ := Mτ⁻¹ *ᵥ Fm
  have hdet : IsUnit Mτ.det := (isUnit_iff_isUnit_det Mτ).mp hMτ
  have hv : Mτ *ᵥ v = Fm := by rw [mulVec_mulVec, Mτ.mul_nonsing_inv hdet, one_mulVec]
  rw [tangentMeshResponse_def, dotProduct_neg]
  change -(dotProduct Fm v) = -dotProduct v (Mτ *ᵥ v); rw [← hv, dotProduct_comm]

/-- Nonpositivity (and strict negativity for nonzero load) of $\mathbf{F}_{\mathrm{m}}^\top
\mathbf{V}_{\mathrm{m}}$ under `Mτ.PosDef`. -/
theorem dotProduct_tangentMeshResponse_nonpos {Mτ : Matrix (Fin N) (Fin N) ℝ} (hMτ : Mτ.PosDef)
    (Fm : Fin N → ℝ) : dotProduct Fm (tangentMeshResponse Mτ Fm) ≤ 0 := by
  rw [dotProduct_tangentMeshResponse_eq_neg_quad hMτ.isUnit]
  linarith [show 0 ≤ dotProduct (Mτ⁻¹ *ᵥ Fm) (Mτ *ᵥ (Mτ⁻¹ *ᵥ Fm)) by
    simpa using hMτ.posSemidef.dotProduct_mulVec_nonneg (Mτ⁻¹ *ᵥ Fm)]
theorem dotProduct_tangentMeshResponse_neg {Mτ : Matrix (Fin N) (Fin N) ℝ} (hMτ : Mτ.PosDef)
    {Fm : Fin N → ℝ} (hFm : Fm ≠ 0) : dotProduct Fm (tangentMeshResponse Mτ Fm) < 0 := by
  rw [dotProduct_tangentMeshResponse_eq_neg_quad hMτ.isUnit]
  have hv_ne : Mτ⁻¹ *ᵥ Fm ≠ 0 := by
    have hne := (tangentMeshResponse_ne_zero_iff hMτ.isUnit).mpr hFm
    rwa [tangentMeshResponse_def, neg_ne_zero] at hne
  linarith [show 0 < dotProduct (Mτ⁻¹ *ᵥ Fm) (Mτ *ᵥ (Mτ⁻¹ *ᵥ Fm)) by
    simpa using hMτ.dotProduct_mulVec_pos hv_ne]

/-- Denominator $1 - \frac{\Delta t}{2 S_{\mathrm{m}}^2} \mathbf{F}_{\mathrm{m}}^\top
\mathbf{V}_{\mathrm{m}} \ge 1$ of the explicit mesh SAV scalar update. -/
noncomputable def meshSAVDenom (dt Sm : ℝ) (Fm Vm : Fin N → ℝ) : ℝ :=
  1 - (dt / (2 * Sm ^ 2)) * dotProduct Fm Vm
theorem meshSAVDenom_def (dt Sm : ℝ) (Fm Vm : Fin N → ℝ) :
    meshSAVDenom dt Sm Fm Vm = 1 - (dt / (2 * Sm ^ 2)) * dotProduct Fm Vm := by rfl
theorem one_le_meshSAVDenom {Mτ : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (Sm : ℝ)
    (hMτ : Mτ.PosDef) (Fm : Fin N → ℝ) :
    1 ≤ meshSAVDenom dt Sm Fm (tangentMeshResponse Mτ Fm) := by
  rw [meshSAVDenom_def]
  have hcoef : 0 ≤ dt / (2 * Sm ^ 2) := div_nonneg hdt (mul_nonneg zero_le_two (sq_nonneg Sm))
  nlinarith [dotProduct_tangentMeshResponse_nonpos hMτ Fm]
theorem one_lt_meshSAVDenom_of_ne_zero {Mτ : Matrix (Fin N) (Fin N) ℝ} {dt Sm : ℝ}
    (hdt : 0 < dt) (hSm : Sm ≠ 0) (hMτ : Mτ.PosDef) {Fm : Fin N → ℝ} (hFm : Fm ≠ 0) :
    1 < meshSAVDenom dt Sm Fm (tangentMeshResponse Mτ Fm) := by
  rw [meshSAVDenom_def]
  have hcoef : 0 < dt / (2 * Sm ^ 2) := div_pos hdt (mul_pos zero_lt_two (sq_pos_of_ne_zero hSm))
  nlinarith [dotProduct_tangentMeshResponse_neg hMτ hFm]
theorem meshSAVDenom_pos {Mτ : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (Sm : ℝ)
    (hMτ : Mτ.PosDef) (Fm : Fin N → ℝ) :
    0 < meshSAVDenom dt Sm Fm (tangentMeshResponse Mτ Fm) :=
  lt_of_lt_of_le zero_lt_one (one_le_meshSAVDenom hdt Sm hMτ Fm)
theorem meshSAVDenom_ne_zero {Mτ : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ} (hdt : 0 ≤ dt) (Sm : ℝ)
    (hMτ : Mτ.PosDef) (Fm : Fin N → ℝ) :
    meshSAVDenom dt Sm Fm (tangentMeshResponse Mτ Fm) ≠ 0 :=
  (meshSAVDenom_pos hdt Sm hMτ Fm).ne'

/-- Explicit mesh SAV scalar update $r_{\mathrm{m}}^{n+1} = r_{\mathrm{m}}^n /
\mathrm{meshSAVDenom}$ and contraction bound $|r_{\mathrm{m}}^{n+1}| \le |r_{\mathrm{m}}^n|$. -/
noncomputable def meshSAVUpdate (rmn dt Sm : ℝ) (Fm Vm : Fin N → ℝ) : ℝ :=
  rmn / meshSAVDenom dt Sm Fm Vm
theorem meshSAVUpdate_def (rmn dt Sm : ℝ) (Fm Vm : Fin N → ℝ) :
    meshSAVUpdate rmn dt Sm Fm Vm = rmn / meshSAVDenom dt Sm Fm Vm := by rfl
theorem abs_meshSAVUpdate_le {Mτ : Matrix (Fin N) (Fin N) ℝ} {dt : ℝ} (rmn : ℝ) (hdt : 0 ≤ dt)
    (Sm : ℝ) (hMτ : Mτ.PosDef) (Fm : Fin N → ℝ) :
    |meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse Mτ Fm)| ≤ |rmn| := by
  rw [meshSAVUpdate_def, abs_div, abs_of_pos (meshSAVDenom_pos hdt Sm hMτ Fm)]
  exact div_le_self (abs_nonneg rmn) (one_le_meshSAVDenom hdt Sm hMτ Fm)

/-- Synthesized tangential velocity $\mathbf{V}_\tau^{n+1} = (r_{\mathrm{m}}^{n+1} /
S_{\mathrm{m}}^n) \mathbf{V}_{\mathrm{m},h}^n$ and exact mesh SAV scalar identity. -/
noncomputable def synthesizedTangentVel (rm Sm : ℝ) (Vm : Fin N → ℝ) : Fin N → ℝ := (rm / Sm) • Vm
theorem synthesizedTangentVel_def (rm Sm : ℝ) (Vm : Fin N → ℝ) :
    synthesizedTangentVel rm Sm Vm = (rm / Sm) • Vm := by rfl
@[simp] theorem synthesizedTangentVel_apply (rm Sm : ℝ) (Vm : Fin N → ℝ) (j : Fin N) :
    synthesizedTangentVel rm Sm Vm j = (rm / Sm) * Vm j := by rfl
theorem mulVec_synthesizedTangentVel {Mτ : Matrix (Fin N) (Fin N) ℝ} (hMτ : IsUnit Mτ)
    (rm Sm : ℝ) (Fm : Fin N → ℝ) :
    Mτ *ᵥ synthesizedTangentVel rm Sm (tangentMeshResponse Mτ Fm) = -(rm / Sm) • Fm := by
  rw [synthesizedTangentVel_def, mulVec_smul, mulVec_tangentMeshResponse hMτ Fm, smul_neg, neg_smul]
theorem rm_eq_iff_meshSAVUpdate {dt Sm : ℝ} (hdt : dt ≠ 0) (hSm : Sm ≠ 0) {Fm Vm : Fin N → ℝ}
    (hden : meshSAVDenom dt Sm Fm Vm ≠ 0) (rm rmn : ℝ) :
    (rm - rmn) / dt = (1 / (2 * Sm)) * dotProduct Fm (synthesizedTangentVel rm Sm Vm) ↔
      rm = meshSAVUpdate rmn dt Sm Fm Vm := by
  rw [synthesizedTangentVel_def, dotProduct_smul, smul_eq_mul, meshSAVUpdate_def, eq_div_iff hden,
    meshSAVDenom_def]
  have htwo : (2 : ℝ) * Sm ≠ 0 := mul_ne_zero two_ne_zero hSm
  have hsq : (2 : ℝ) * Sm ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hSm)
  have halg : dt * ((1 / (2 * Sm)) * (rm / Sm * dotProduct Fm Vm)) =
      rm * ((dt / (2 * Sm ^ 2)) * dotProduct Fm Vm) := by field_simp [hSm, htwo, hsq]
  rw [div_eq_iff hdt]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem meshSAVUpdate_sub_div_dt {dt Sm : ℝ} (hdt : dt ≠ 0) (hSm : Sm ≠ 0) {Fm Vm : Fin N → ℝ}
    (hden : meshSAVDenom dt Sm Fm Vm ≠ 0) (rmn : ℝ) :
    (meshSAVUpdate rmn dt Sm Fm Vm - rmn) / dt =
      (1 / (2 * Sm)) * dotProduct Fm
        (synthesizedTangentVel (meshSAVUpdate rmn dt Sm Fm Vm) Sm Vm) :=
  (rm_eq_iff_meshSAVUpdate hdt hSm hden (meshSAVUpdate rmn dt Sm Fm Vm) rmn).mpr rfl

end MeshSAVUpdate

/-! ### 4. Reduced $(K + 1)$-Dimensional Nonlinear System and Equivalence Theorems -/

section ReducedSystemAndEquivalence
variable {N K : ℕ}

/-- Synthesized normal velocity $\mathbf{V}_\nu(\bm{\Xi}) = (\Xi_0 / S_{\mathrm{g}})
\mathbf{V}_{\mathrm{g}} + \sum_{i=1}^K \Xi_{i+1} \mathbf{V}_i$ for $\bm{\Xi} \in \mathbb{R}^{K+1}$.
-/
noncomputable def synthesizedNormalVel (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
    (Ξ : Fin (K + 1) → ℝ) : Fin N → ℝ :=
  (Ξ 0 / Sg) • Vg + ∑ i : Fin K, Ξ i.succ • Vc i
theorem synthesizedNormalVel_def (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
    (Ξ : Fin (K + 1) → ℝ) :
    synthesizedNormalVel Sg Vg Vc Ξ = (Ξ 0 / Sg) • Vg + ∑ i : Fin K, Ξ i.succ • Vc i := by rfl
@[simp] theorem synthesizedNormalVel_apply (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
    (Ξ : Fin (K + 1) → ℝ) (j : Fin N) :
    synthesizedNormalVel Sg Vg Vc Ξ j =
      (Ξ 0 / Sg) * Vg j + ∑ i : Fin K, Ξ i.succ * Vc i j := by simp [synthesizedNormalVel_def]
@[simp] theorem synthesizedNormalVel_cons (Sg : ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
    (rg : ℝ) (lam : Fin K → ℝ) :
    synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam) =
      (rg / Sg) • Vg + ∑ i : Fin K, lam i • Vc i := by simp [synthesizedNormalVel_def]
theorem synthesizedNormalVel_mem_subspace {Wν : Submodule ℝ (Fin N → ℝ)} (Sg : ℝ)
    {Vg : Fin N → ℝ} {Vc : Fin K → Fin N → ℝ} (hVg : Vg ∈ Wν)
    (hVc : ∀ i : Fin K, Vc i ∈ Wν) (Ξ : Fin (K + 1) → ℝ) :
    synthesizedNormalVel Sg Vg Vc Ξ ∈ Wν :=
  Wν.add_mem (Wν.smul_mem _ hVg) (Wν.sum_mem fun i _ ↦ Wν.smul_mem _ (hVc i))

/-- Full-space and subspace normal velocity synthesis characterizations. -/
theorem mulVec_eq_iff_synthesizedNormalVel {Mν : Matrix (Fin N) (Fin N) ℝ} (hMν : IsUnit Mν)
    (Sg rg : ℝ) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (Vν : Fin N → ℝ) :
    Mν *ᵥ Vν = -(rg / Sg) • Fg - ∑ i : Fin K, lam i • G i ↔
      Vν = synthesizedNormalVel Sg (normalGeomResponse Mν Fg) (normalConstraintResponse Mν G)
        (Fin.cons rg lam) := by
  have hdet : IsUnit Mν.det := (isUnit_iff_isUnit_det Mν).mp hMν
  have hsynth : Mν *ᵥ synthesizedNormalVel Sg (normalGeomResponse Mν Fg)
      (normalConstraintResponse Mν G) (Fin.cons rg lam) =
        -(rg / Sg) • Fg - ∑ i : Fin K, lam i • G i := by
    rw [synthesizedNormalVel_cons, mulVec_add, mulVec_smul, mulVec_normalGeomResponse hMν,
      mulVec_sum]
    simp_rw [mulVec_smul, mulVec_normalConstraintResponse hMν, smul_neg, Finset.sum_neg_distrib,
      neg_smul, sub_eq_add_neg]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ hsynth⟩
  simpa [mulVec_mulVec, Mν.nonsing_inv_mul hdet] using congrArg (Mν⁻¹ *ᵥ ·) (h.trans hsynth.symm)
theorem subspace_normal_iff_synthesizedNormalVel (Wν : Submodule ℝ (Fin N → ℝ))
    {Mν : Matrix (Fin N) (Fin N) ℝ} (hMν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u (Mν *ᵥ u))
    (Sg rg : ℝ) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) (Vν : Fin N → ℝ) :
    (Vν ∈ Wν ∧ ∀ w ∈ Wν, dotProduct w (Mν *ᵥ Vν) =
        -(rg / Sg) * dotProduct w Fg - ∑ i : Fin K, lam i * dotProduct w (G i)) ↔
      Vν = synthesizedNormalVel Sg (subspaceResponse Wν hMν Fg)
        (fun i ↦ subspaceResponse Wν hMν (G i)) (Fin.cons rg lam) := by
  set Vsynth := synthesizedNormalVel Sg (subspaceResponse Wν hMν Fg)
    (fun i ↦ subspaceResponse Wν hMν (G i)) (Fin.cons rg lam)
  have hmem_s : Vsynth ∈ Wν := synthesizedNormalVel_mem_subspace Sg
    (subspaceResponse_mem Wν hMν Fg) (fun i ↦ subspaceResponse_mem Wν hMν (G i)) _
  have hgal_s : ∀ w ∈ Wν, dotProduct w (Mν *ᵥ Vsynth) =
      -(rg / Sg) * dotProduct w Fg - ∑ i : Fin K, lam i * dotProduct w (G i) := fun w hw ↦ by
    simp [Vsynth, synthesizedNormalVel_cons, mulVec_add, mulVec_smul, mulVec_sum, dotProduct_add,
      dotProduct_smul, dotProduct_sum, subspaceResponse_spec Wν hMν _ w hw, sub_eq_add_neg]
  refine ⟨fun ⟨hmem, hgal⟩ ↦ ?_, fun h ↦ h ▸ ⟨hmem_s, hgal_s⟩⟩
  by_contra hne
  have hsub_mem : Vν - Vsynth ∈ Wν := Wν.sub_mem hmem hmem_s
  have hpos := hMν (Vν - Vsynth) hsub_mem (sub_ne_zero.mpr hne)
  have hzero : dotProduct (Vν - Vsynth) (Mν *ᵥ (Vν - Vsynth)) = 0 := by
    rw [mulVec_sub, dotProduct_sub, hgal _ hsub_mem, hgal_s _ hsub_mem, sub_self]
  exact hpos.ne' hzero

section ResidualDefs
variable (poly : Polygon (EuclideanSpace ℝ (Fin 2)) N) (ν τ : Fin N → EuclideanSpace ℝ (Fin 2))
  (C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ) (rgn dt Sg : ℝ)
  (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ)
  (VτNext : Fin N → ℝ) (Ξ : Fin (K + 1) → ℝ)

/-- Intermediate polygonal curve $\bm{\gamma}_h(\bm{\Xi})$ with updated vertices at $\bm{\Xi}$. -/
noncomputable def intermediatePolygon : Polygon (EuclideanSpace ℝ (Fin 2)) N :=
  polygonalUpdate poly ν τ dt (synthesizedNormalVel Sg Vg Vc Ξ) VτNext
theorem intermediatePolygon_def :
    intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ =
      polygonalUpdate poly ν τ dt (synthesizedNormalVel Sg Vg Vc Ξ) VτNext := by rfl
@[simp] theorem intermediatePolygon_apply (j : Fin N) :
    intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ j =
      poly j + dt • (synthesizedNormalVel Sg Vg Vc Ξ j • ν j + VτNext j • τ j) := by
  rw [intermediatePolygon_def, polygonalUpdate_apply]
@[simp] theorem intermediatePolygon_vertices :
    (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ).vertices =
      fun j ↦ poly j + dt • (synthesizedNormalVel Sg Vg Vc Ξ j • ν j + VτNext j • τ j) := by
  rw [intermediatePolygon_def, polygonalUpdate_vertices]

/-- Geometric SAV component $R_0(\bm{\Xi})$ of the reduced residual. -/
noncomputable def reducedSAVResidual : ℝ :=
  (Ξ 0 - rgn) / dt - (1 / (2 * Sg)) * dotProduct Fg (synthesizedNormalVel Sg Vg Vc Ξ) -
    ∑ i : Fin K, (Ξ i.succ / (2 * Ξ 0)) * dotProduct (G i) (synthesizedNormalVel Sg Vg Vc Ξ)
theorem reducedSAVResidual_def :
    reducedSAVResidual rgn dt Sg Fg G Vg Vc Ξ =
      (Ξ 0 - rgn) / dt - (1 / (2 * Sg)) * dotProduct Fg (synthesizedNormalVel Sg Vg Vc Ξ) -
        ∑ i : Fin K,
          (Ξ i.succ / (2 * Ξ 0)) * dotProduct (G i) (synthesizedNormalVel Sg Vg Vc Ξ) := by rfl
/-- Full $(K + 1)$-dimensional reduced residual $\bm{R}(\bm{\Xi})$. -/
noncomputable def reducedResidual : Fin (K + 1) → ℝ :=
  Fin.cons (reducedSAVResidual rgn dt Sg Fg G Vg Vc Ξ)
    (fun i ↦ C i (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ))
theorem reducedResidual_def :
    reducedResidual poly ν τ C rgn dt Sg Fg G Vg Vc VτNext Ξ =
      Fin.cons (reducedSAVResidual rgn dt Sg Fg G Vg Vc Ξ)
        (fun i ↦ C i (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ)) := by rfl
@[simp] theorem reducedResidual_zero :
    reducedResidual poly ν τ C rgn dt Sg Fg G Vg Vc VτNext Ξ 0 =
      reducedSAVResidual rgn dt Sg Fg G Vg Vc Ξ := by rfl
@[simp] theorem reducedResidual_succ (i : Fin K) :
    reducedResidual poly ν τ C rgn dt Sg Fg G Vg Vc VτNext Ξ i.succ =
      C i (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ) := by rfl
theorem reducedResidual_eq_zero_iff :
    reducedResidual poly ν τ C rgn dt Sg Fg G Vg Vc VτNext Ξ = 0 ↔
      reducedSAVResidual rgn dt Sg Fg G Vg Vc Ξ = 0 ∧
        ∀ i : Fin K, C i (intermediatePolygon poly ν τ dt Sg Vg Vc VτNext Ξ) = 0 := by
  rw [funext_iff, Fin.forall_fin_succ]; simp
end ResidualDefs

/-- Denominator-cleared characterization of $R_0(r_{\mathrm{g}}, \bm{\lambda}) = 0$ when
$\Delta t \neq 0$, $S_{\mathrm{g}} \neq 0$, and $r_{\mathrm{g}} \neq 0$. -/
theorem reducedSAVResidual_cons_eq_zero_iff {rgn dt Sg rg : ℝ} (hdt : dt ≠ 0) (hSg : Sg ≠ 0)
    (hrg : rg ≠ 0) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ) (Vg : Fin N → ℝ)
    (Vc : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    reducedSAVResidual rgn dt Sg Fg G Vg Vc (Fin.cons rg lam) = 0 ↔
      2 * rg * Sg * (rg - rgn) =
        dt * (rg * dotProduct Fg (synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam)) +
          Sg * ∑ i : Fin K,
            lam i * dotProduct (G i) (synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam))) := by
  set Vν := synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam)
  have hfac : 2 * rg * Sg ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hrg) hSg
  have hmul_sum : 2 * rg * Sg * ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν =
      Sg * ∑ i : Fin K, lam i * dotProduct (G i) Vν := by
    rw [mul_comm (2 * rg) Sg, mul_assoc, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ (lam i) (mul_ne_zero two_ne_zero hrg)]
  have hmul_fg : 2 * rg * Sg * ((1 / (2 * Sg)) * dotProduct Fg Vν) = rg * dotProduct Fg Vν := by
    field_simp [hSg]
  rw [reducedSAVResidual_def]; simp only [Fin.cons_zero, Fin.cons_succ]
  change (rg - rgn) / dt - (1 / (2 * Sg)) * dotProduct Fg Vν -
      ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν = 0 ↔ _
  rw [sub_sub, sub_eq_zero, ← mul_right_inj' hfac, mul_add, hmul_fg, hmul_sum,
    show 2 * rg * Sg * ((rg - rgn) / dt) = (2 * rg * Sg * (rg - rgn)) / dt by ring, div_eq_iff hdt]
  ring_nf

private lemma rg_eq_iff_reducedSAVResidual_cons_eq_zero {rgn dt Sg rg : ℝ}
    (hdt : dt ≠ 0) (hSg : Sg ≠ 0) (hrg : rg ≠ 0) (Fg : Fin N → ℝ) (G : Fin K → Fin N → ℝ)
    (Vg : Fin N → ℝ) (Vc : Fin K → Fin N → ℝ) (lam : Fin K → ℝ) :
    ((rg - rgn) / dt =
        (1 / (2 * Sg)) * dotProduct Fg (synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam)) +
          ∑ i : Fin K, (lam i / (2 * rg)) *
            dotProduct (G i) (synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam))) ↔
      reducedSAVResidual rgn dt Sg Fg G Vg Vc (Fin.cons rg lam) = 0 := by
  rw [reducedSAVResidual_cons_eq_zero_iff hdt hSg hrg]
  set Vν := synthesizedNormalVel Sg Vg Vc (Fin.cons rg lam)
  have hfac : 2 * rg * Sg ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hrg) hSg
  have hsum : 2 * rg * ∑ i : Fin K, (lam i / (2 * rg)) * dotProduct (G i) Vν =
      ∑ i : Fin K, lam i * dotProduct (G i) Vν := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hrg)]
  have hfg : 2 * Sg * ((1 / (2 * Sg)) * dotProduct Fg Vν) = dotProduct Fg Vν := by
    rw [← mul_assoc, mul_one_div_cancel (mul_ne_zero two_ne_zero hSg), one_mul]
  rw [div_eq_iff hdt, ← mul_right_inj' hfac]
  exact ⟨fun h ↦ by linear_combination h + dt * rg * hfg + dt * Sg * hsum,
    fun h ↦ by linear_combination h - dt * rg * hfg - dt * Sg * hsum⟩

/-- The reduced unknown space `Fin (K + 1) → ℝ` has dimension $K + 1$, independent of $N$. -/
theorem finrank_reducedUnknownSpace (K : ℕ) : Module.finrank ℝ (Fin (K + 1) → ℝ) = K + 1 := by
  rw [Module.finrank_pi, Fintype.card_fin]
theorem finrank_reducedUnknownSpace_two : Module.finrank ℝ (Fin (2 + 1) → ℝ) = 3 :=
  finrank_reducedUnknownSpace 2

/-- **Exact bidirectional algebraic equivalence between the full-space fully discrete dual-SAV
system and the $(K + 1)$-dimensional block-reduced formulation**. -/
theorem block_reduction_iff_fully_discrete
    {poly polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    {ν τ : Fin N → EuclideanSpace ℝ (Fin 2)} {Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ}
    {Fg Fm : Fin N → ℝ} {G : Fin K → Fin N → ℝ}
    {C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ}
    {Sg Sm rgn rmn dt rg rm : ℝ} {Vν Vτ : Fin N → ℝ} {lam : Fin K → ℝ}
    (hdt : 0 < dt) (hSg : 0 < Sg) (hSm : 0 < Sm)
    (hMν : (Aν + dt • Dν).PosDef) (hMτ : (Aτ + dt • Dτ).PosDef) (hrg : rg ≠ 0) :
    IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ rg rm lam polyNext ↔
      reducedResidual poly ν τ C rgn dt Sg Fg G
          (normalGeomResponse (Aν + dt • Dν) Fg) (normalConstraintResponse (Aν + dt • Dν) G)
          (synthesizedTangentVel
            (meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse (Aτ + dt • Dτ) Fm)) Sm
            (tangentMeshResponse (Aτ + dt • Dτ) Fm))
          (Fin.cons rg lam) = 0 ∧
        rm = meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse (Aτ + dt • Dτ) Fm) ∧
        Vτ = synthesizedTangentVel rm Sm (tangentMeshResponse (Aτ + dt • Dτ) Fm) ∧
        Vν = synthesizedNormalVel Sg (normalGeomResponse (Aν + dt • Dν) Fg)
          (normalConstraintResponse (Aν + dt • Dν) G) (Fin.cons rg lam) ∧
        polyNext = intermediatePolygon poly ν τ dt Sg
          (normalGeomResponse (Aν + dt • Dν) Fg) (normalConstraintResponse (Aν + dt • Dν) G)
          Vτ (Fin.cons rg lam) := by
  set Mν := Aν + dt • Dν; set Mτ := Aτ + dt • Dτ
  set Vg := normalGeomResponse Mν Fg; set Vc := normalConstraintResponse Mν G
  set Vm := tangentMeshResponse Mτ Fm
  have hden : meshSAVDenom dt Sm Fm Vm ≠ 0 := meshSAVDenom_ne_zero hdt.le Sm hMτ Fm
  have htan_iff : Mτ *ᵥ Vτ = -(rm / Sm) • Fm ↔ Vτ = synthesizedTangentVel rm Sm Vm := by
    rw [neg_smul, eq_tangentMeshResponse_iff hMτ.isUnit]
    simp [Vm, tangentMeshResponse_def, synthesizedTangentVel_def, mulVec_smul]
  rw [isFullyDiscreteDualSAVStep_iff, mulVec_eq_iff_synthesizedNormalVel hMν.isUnit, htan_iff,
    reducedResidual_eq_zero_iff]
  refine ⟨fun ⟨hVν, hVτ, hrg_eq, hrm_eq, hupd, hC⟩ ↦ ?_,
    fun ⟨⟨hR0, hC⟩, hrm, hVτ, hVν, hupd⟩ ↦ ?_⟩
  · subst hVν hVτ
    have hrm := (rm_eq_iff_meshSAVUpdate hdt.ne' hSm.ne' hden rm rmn).mp hrm_eq
    subst hrm hupd
    exact ⟨⟨(rg_eq_iff_reducedSAVResidual_cons_eq_zero hdt.ne' hSg.ne' hrg Fg G Vg Vc lam).mp
      hrg_eq, hC⟩, rfl, rfl, rfl, rfl⟩
  · subst hrm hVτ hVν hupd
    exact ⟨rfl, rfl,
      (rg_eq_iff_reducedSAVResidual_cons_eq_zero hdt.ne' hSg.ne' hrg Fg G Vg Vc lam).mpr hR0,
      meshSAVUpdate_sub_div_dt hdt.ne' hSm.ne' hden rmn, rfl, hC⟩

/-- **Exact bidirectional algebraic equivalence on a normal velocity subspace `Wν`** (including
`discreteZeroMeanSubspace m` for fourth-order nonlocal $H^{-1}$ flows). -/
theorem block_reduction_subspace_iff_fully_discrete (Wν : Submodule ℝ (Fin N → ℝ))
    {poly polyNext : Polygon (EuclideanSpace ℝ (Fin 2)) N}
    {ν τ : Fin N → EuclideanSpace ℝ (Fin 2)} {Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ}
    {Fg Fm : Fin N → ℝ} {G : Fin K → Fin N → ℝ}
    {C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ}
    {Sg Sm rgn rmn dt rg rm : ℝ} {Vν Vτ : Fin N → ℝ} {lam : Fin K → ℝ}
    (hdt : 0 < dt) (hSg : 0 < Sg) (hSm : 0 < Sm)
    (hMν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u ((Aν + dt • Dν) *ᵥ u))
    (hMτ : (Aτ + dt • Dτ).PosDef) (hrg : rg ≠ 0) :
    IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ rg rm lam polyNext ↔
      reducedResidual poly ν τ C rgn dt Sg Fg G
          (subspaceResponse Wν hMν Fg) (fun i ↦ subspaceResponse Wν hMν (G i))
          (synthesizedTangentVel
            (meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse (Aτ + dt • Dτ) Fm)) Sm
            (tangentMeshResponse (Aτ + dt • Dτ) Fm))
          (Fin.cons rg lam) = 0 ∧
        rm = meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse (Aτ + dt • Dτ) Fm) ∧
        Vτ = synthesizedTangentVel rm Sm (tangentMeshResponse (Aτ + dt • Dτ) Fm) ∧
        Vν = synthesizedNormalVel Sg (subspaceResponse Wν hMν Fg)
          (fun i ↦ subspaceResponse Wν hMν (G i)) (Fin.cons rg lam) ∧
        polyNext = intermediatePolygon poly ν τ dt Sg (subspaceResponse Wν hMν Fg)
          (fun i ↦ subspaceResponse Wν hMν (G i)) Vτ (Fin.cons rg lam) := by
  set Mτ := Aτ + dt • Dτ; set Vg := subspaceResponse Wν hMν Fg
  set Vc : Fin K → Fin N → ℝ := fun i ↦ subspaceResponse Wν hMν (G i)
  set Vm := tangentMeshResponse Mτ Fm
  have hden : meshSAVDenom dt Sm Fm Vm ≠ 0 := meshSAVDenom_ne_zero hdt.le Sm hMτ Fm
  have htan_iff : Mτ *ᵥ Vτ = -(rm / Sm) • Fm ↔ Vτ = synthesizedTangentVel rm Sm Vm := by
    rw [neg_smul, eq_tangentMeshResponse_iff hMτ.isUnit]
    simp [Vm, tangentMeshResponse_def, synthesizedTangentVel_def, mulVec_smul]
  rw [isFullyDiscreteSubspaceStep_iff, ← and_assoc,
    subspace_normal_iff_synthesizedNormalVel Wν hMν Sg rg Fg G lam Vν, htan_iff,
    reducedResidual_eq_zero_iff]
  refine ⟨fun ⟨hVν, hVτ, hrg_eq, hrm_eq, hupd, hC⟩ ↦ ?_,
    fun ⟨⟨hR0, hC⟩, hrm, hVτ, hVν, hupd⟩ ↦ ?_⟩
  · subst hVν hVτ
    have hrm := (rm_eq_iff_meshSAVUpdate hdt.ne' hSm.ne' hden rm rmn).mp hrm_eq
    subst hrm hupd
    exact ⟨⟨(rg_eq_iff_reducedSAVResidual_cons_eq_zero hdt.ne' hSg.ne' hrg Fg G Vg Vc lam).mp
      hrg_eq, hC⟩, rfl, rfl, rfl, rfl⟩
  · subst hrm hVτ hVν hupd
    exact ⟨rfl, rfl,
      (rg_eq_iff_reducedSAVResidual_cons_eq_zero hdt.ne' hSg.ne' hrg Fg G Vg Vc lam).mpr hR0,
      meshSAVUpdate_sub_div_dt hdt.ne' hSm.ne' hden rmn, rfl, hC⟩

/-- **One-step block-reduced algorithm dissipation (full-space $L^2$ normal metric)**: any step
reconstructed from a root `Ξ` of `reducedResidual ... Ξ = 0` with `Ξ 0 ≠ 0` satisfies
`IsFullyDiscreteDualSAVStep` and all modified-energy dissipation bounds. -/
theorem algorithm_one_step_dissipation
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} {ν τ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ} {Fg Fm : Fin N → ℝ} {G : Fin K → Fin N → ℝ}
    {C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ} {Sg Sm rgn rmn dt : ℝ}
    {Ξ : Fin (K + 1) → ℝ} (hAν : Aν.PosDef) (hDν : Dν.PosSemidef) (hAτ : Aτ.PosDef)
    (hDτ : Dτ.PosSemidef) (hdt : 0 < dt) (hSg : 0 < Sg) (hSm : 0 < Sm) (hΞ0 : Ξ 0 ≠ 0)
    (hroot : reducedResidual poly ν τ C rgn dt Sg Fg G (normalGeomResponse (Aν + dt • Dν) Fg)
      (normalConstraintResponse (Aν + dt • Dν) G)
      (synthesizedTangentVel (meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse (Aτ + dt • Dτ) Fm))
        Sm (tangentMeshResponse (Aτ + dt • Dτ) Fm)) Ξ = 0) :
    let Vg := normalGeomResponse (Aν + dt • Dν) Fg
    let Vc := normalConstraintResponse (Aν + dt • Dν) G
    let Vm := tangentMeshResponse (Aτ + dt • Dτ) Fm; let rm := meshSAVUpdate rmn dt Sm Fm Vm
    let Vτ := synthesizedTangentVel rm Sm Vm; let Vν := synthesizedNormalVel Sg Vg Vc Ξ
    let polyNext := intermediatePolygon poly ν τ dt Sg Vg Vc Vτ Ξ
    IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ (Ξ 0) rm (Fin.tail Ξ) polyNext ∧
      ((Ξ 0 ^ 2 - rgn ^ 2) / dt ≤ -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ∧
        -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ≤ 0) ∧
      ((rm ^ 2 - rmn ^ 2) / dt ≤ -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ∧
        -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ≤ 0) ∧
      Ξ 0 ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 := by
  set Vg := normalGeomResponse (Aν + dt • Dν) Fg
  set Vc := normalConstraintResponse (Aν + dt • Dν) G
  set Vm := tangentMeshResponse (Aτ + dt • Dτ) Fm; set rm := meshSAVUpdate rmn dt Sm Fm Vm
  set Vτ := synthesizedTangentVel rm Sm Vm; set Vν := synthesizedNormalVel Sg Vg Vc Ξ
  set polyNext := intermediatePolygon poly ν τ dt Sg Vg Vc Vτ Ξ
  have hstep : IsFullyDiscreteDualSAVStep poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ (Ξ 0) rm (Fin.tail Ξ) polyNext := by
    rw [block_reduction_iff_fully_discrete hdt hSg hSm (hAν.add_posSemidef (hDν.smul hdt.le))
      (hAτ.add_posSemidef (hDτ.smul hdt.le)) hΞ0, Fin.cons_self_tail Ξ]
    exact ⟨hroot, rfl, rfl, rfl, rfl⟩
  exact ⟨hstep, fully_discrete_modified_energy_dissipation hAν hDν hAτ hDτ hdt hΞ0 hstep⟩

/-- **One-step block-reduced algorithm dissipation on a normal subspace `Wν`** (covering
`discreteZeroMeanSubspace m` for the discrete $H^{-1}$ normal metric). -/
theorem algorithm_one_step_subspace_dissipation (Wν : Submodule ℝ (Fin N → ℝ))
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) N} {ν τ : Fin N → EuclideanSpace ℝ (Fin 2)}
    {Aν Dν Aτ Dτ : Matrix (Fin N) (Fin N) ℝ} {Fg Fm : Fin N → ℝ} {G : Fin K → Fin N → ℝ}
    {C : Fin K → Polygon (EuclideanSpace ℝ (Fin 2)) N → ℝ} {Sg Sm rgn rmn dt : ℝ}
    {Ξ : Fin (K + 1) → ℝ} (hAν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u (Aν *ᵥ u))
    (hDν : Dν.PosSemidef) (hAτ : Aτ.PosDef) (hDτ : Dτ.PosSemidef)
    (hdt : 0 < dt) (hSg : 0 < Sg) (hSm : 0 < Sm) (hΞ0 : Ξ 0 ≠ 0)
    (hMν : ∀ u ∈ Wν, u ≠ 0 → 0 < dotProduct u ((Aν + dt • Dν) *ᵥ u))
    (hroot : reducedResidual poly ν τ C rgn dt Sg Fg G (subspaceResponse Wν hMν Fg)
      (fun i ↦ subspaceResponse Wν hMν (G i))
      (synthesizedTangentVel (meshSAVUpdate rmn dt Sm Fm (tangentMeshResponse (Aτ + dt • Dτ) Fm))
        Sm (tangentMeshResponse (Aτ + dt • Dτ) Fm)) Ξ = 0) :
    let Vg := subspaceResponse Wν hMν Fg; let Vc := fun i ↦ subspaceResponse Wν hMν (G i)
    let Vm := tangentMeshResponse (Aτ + dt • Dτ) Fm; let rm := meshSAVUpdate rmn dt Sm Fm Vm
    let Vτ := synthesizedTangentVel rm Sm Vm; let Vν := synthesizedNormalVel Sg Vg Vc Ξ
    let polyNext := intermediatePolygon poly ν τ dt Sg Vg Vc Vτ Ξ
    IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
        Vν Vτ (Ξ 0) rm (Fin.tail Ξ) polyNext ∧
      ((Ξ 0 ^ 2 - rgn ^ 2) / dt ≤ -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ∧
        -dotProduct Vν (Aν *ᵥ Vν) - dt * dotProduct Vν (Dν *ᵥ Vν) ≤ 0) ∧
      ((rm ^ 2 - rmn ^ 2) / dt ≤ -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ∧
        -dotProduct Vτ (Aτ *ᵥ Vτ) - dt * dotProduct Vτ (Dτ *ᵥ Vτ) ≤ 0) ∧
      Ξ 0 ^ 2 ≤ rgn ^ 2 ∧ rm ^ 2 ≤ rmn ^ 2 := by
  set Vg := subspaceResponse Wν hMν Fg
  set Vc : Fin K → Fin N → ℝ := fun i ↦ subspaceResponse Wν hMν (G i)
  set Vm := tangentMeshResponse (Aτ + dt • Dτ) Fm; set rm := meshSAVUpdate rmn dt Sm Fm Vm
  set Vτ := synthesizedTangentVel rm Sm Vm; set Vν := synthesizedNormalVel Sg Vg Vc Ξ
  set polyNext := intermediatePolygon poly ν τ dt Sg Vg Vc Vτ Ξ
  have hstep : IsFullyDiscreteSubspaceStep Wν poly ν τ Aν Dν Aτ Dτ Fg Fm G C Sg Sm rgn rmn dt
      Vν Vτ (Ξ 0) rm (Fin.tail Ξ) polyNext := by
    rw [block_reduction_subspace_iff_fully_discrete Wν hdt hSg hSm hMν
      (hAτ.add_posSemidef (hDτ.smul hdt.le)) hΞ0, Fin.cons_self_tail Ξ]
    exact ⟨hroot, rfl, rfl, rfl, rfl⟩
  exact ⟨hstep,
    fully_discrete_subspace_modified_energy_dissipation hAν hDν hAτ hDτ hdt hΞ0 hstep⟩

end ReducedSystemAndEquivalence

end Papers.arxiv_2605_11721
