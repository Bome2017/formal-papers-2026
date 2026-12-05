module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingxiao Chen, Mark Cannon, "Successive
   convex optimization for transformer encoder model predictive control", arXiv:2605.14846,
   https://arxiv.org/abs/2605.14846v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2605_14846.Defs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Self-Attention Stage 1: Polarization, Minimum Curvature, and DC Bounds

Formalizes Section 5.1 of Chen and Cannon: the polarization identity for inner products, the
minimum-curvature optimality of the polarization DC quadratic decomposition (Footnote 1), the
entrywise DC decomposition of `P(Z₁) = Q(Z₁) K(Z₁)ᵀ`, and the concave lower bound `P̲` and
convex upper bound `P̄` with exact remainder identities, tightness at `Z₁ᵏ`, and quadratic gap
estimates.

## Main declarations

- `Papers.arxiv_2605_14846.inner_eq_quarter_norm_sq_sub`: polarization identity
  `⟪x, y⟫ = (1/4) ‖x + y‖² - (1/4) ‖x - y‖²`.
- `Papers.arxiv_2605_14846.curvature_ge_one_of_dc_inner`,
  `Papers.arxiv_2605_14846.polarization_achieves_unit_curvature`: minimum-curvature optimality
  of the polarization DC decomposition among convex quadratic splittings.
- `Papers.arxiv_2605_14846.stage1P1`, `Papers.arxiv_2605_14846.stage1P2`,
  `Papers.arxiv_2605_14846.attnLogits_eq_stage1P1_sub_stage1P2`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage1P1`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage1P2`: DC decomposition of `P(Z₁)`.
- `Papers.arxiv_2605_14846.stage1PLower`, `Papers.arxiv_2605_14846.stage1PUpper`,
  `Papers.arxiv_2605_14846.stage1PLower_le_attnLogits`,
  `Papers.arxiv_2605_14846.attnLogits_le_stage1PUpper`,
  `Papers.arxiv_2605_14846.concaveOn_univ_stage1PLower`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage1PUpper`,
  `Papers.arxiv_2605_14846.stage1PLower_self`, `Papers.arxiv_2605_14846.stage1PUpper_self`,
  `Papers.arxiv_2605_14846.stage1PUpper_sub_stage1PLower_le`: Stage-1 convex/concave bounds,
  tightness, and quadratic gap estimate.

## Source correspondence

- `\label{fun:bilinear-identity}` and Footnote 1 (`root.tex` lines 420–429):
  `inner_eq_quarter_norm_sq_sub`, `curvature_ge_one_of_dc_inner`,
  `polarization_achieves_unit_curvature`.
- `\label{fun:PZ1}` and `\label{eq:P-entry-inner-product}` (`root.tex` lines 403–439):
  `stage1P1`, `stage1P2`, `attnLogits_eq_stage1P1_sub_stage1P2`, `convexOn_univ_stage1P1`,
  `convexOn_univ_stage1P2`.
- `\label{fun:Pboundslow}` and `\label{fun:Pboundsup}` (`root.tex` lines 446–463):
  `stage1PLower`, `stage1PUpper`, `stage1PLower_le_attnLogits`, `attnLogits_le_stage1PUpper`,
  `concaveOn_univ_stage1PLower`, `convexOn_univ_stage1PUpper`.

## Formalization Notes

None (in `arXiv:2605.14846v2`, `\label{fun:Pboundslow}` and `\label{fun:Pboundsup}` both state
the entrywise bounds relative to `P_{ij}(Z₁)`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Matrix
open scoped InnerProductSpace

/-! ### Polarization identity and minimum curvature optimality -/

section Polarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Polarization identity `⟪x, y⟫_ℝ = (1/4) ‖x + y‖² - (1/4) ‖x - y‖²`. -/
theorem inner_eq_quarter_norm_sq_sub (x y : E) :
    ⟪x, y⟫_ℝ = (1 / 4 : ℝ) * ‖x + y‖ ^ 2 - (1 / 4 : ℝ) * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Global `2`-strong convexity of `x ↦ ‖x‖ ^ 2` on any real inner product space. -/
theorem strongConvexOn_univ_norm_sq :
    StrongConvexOn (Set.univ : Set E) 2 (fun x : E ↦ ‖x‖ ^ 2) := by
  rw [strongConvexOn_iff_convex]
  have hzero : (fun x : E ↦ ‖x‖ ^ 2 - 2 / 2 * ‖x‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    ext x
    ring
  rw [hzero]
  exact convexOn_const 0 convex_univ

/-- Global convexity of `x ↦ ‖x‖ ^ 2` on any real inner product space. -/
theorem convexOn_univ_norm_sq :
    ConvexOn ℝ (Set.univ : Set E) (fun x : E ↦ ‖x‖ ^ 2) :=
  (strongConvexOn_univ_norm_sq).convexOn fun _ ↦ by positivity

/-- Any DC quadratic decomposition `(1/2) B₁(z, z) - (1/2) B₂(z, z) = ⟪x, y⟫` into positive
semidefinite quadratic forms on a nontrivial inner product space `E × E` has Hessian curvature
constants `Λ₁ ≥ 1` and `Λ₂ ≥ 1`. -/
theorem curvature_ge_one_of_dc_inner [Nontrivial E]
    {B₁ B₂ : (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ}
    (hB₁_pos : ∀ z, 0 ≤ B₁ z z) (hB₂_pos : ∀ z, 0 ≤ B₂ z z)
    (hdc : ∀ x y : E, (1 / 2 : ℝ) * B₁ (x, y) (x, y) - (1 / 2 : ℝ) * B₂ (x, y) (x, y) = ⟪x, y⟫_ℝ)
    {Λ₁ Λ₂ : ℝ}
    (hΛ₁ : ∀ z : E × E, B₁ z z ≤ Λ₁ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))
    (hΛ₂ : ∀ z : E × E, B₂ z z ≤ Λ₂ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) :
    1 ≤ Λ₁ ∧ 1 ≤ Λ₂ := by
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h1 : ‖x‖ ^ 2 ≤ Λ₁ * ‖x‖ ^ 2 := by
    have hdiag := hdc x x
    rw [real_inner_self_eq_norm_sq] at hdiag
    have hbound := hΛ₁ (x, x)
    have h2 : 0 ≤ B₂ (x, x) (x, x) := hB₂_pos (x, x)
    linarith
  have h2 : ‖x‖ ^ 2 ≤ Λ₂ * ‖x‖ ^ 2 := by
    have hanti := hdc x (-x)
    rw [inner_neg_right, real_inner_self_eq_norm_sq] at hanti
    have hbound := hΛ₂ (x, -x)
    simp only [norm_neg] at hbound
    have h1_nonneg : 0 ≤ B₁ (x, -x) (x, -x) := hB₁_pos (x, -x)
    linarith
  exact ⟨(le_mul_iff_one_le_left hx_pos).mp h1, (le_mul_iff_one_le_left hx_pos).mp h2⟩

/-- The polarization bilinear forms `(1/2) ⟪x₁ + y₁, x₂ + y₂⟫` and `(1/2) ⟪x₁ - y₁, x₂ - y₂⟫`
witness that unit curvature `Λ₁ = Λ₂ = 1` is attained. -/
theorem polarization_achieves_unit_curvature :
    ∃ B₁ B₂ : (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ,
      (∀ z, 0 ≤ B₁ z z) ∧ (∀ z, 0 ≤ B₂ z z) ∧
      (∀ x y : E, (1 / 2 : ℝ) * B₁ (x, y) (x, y) - (1 / 2 : ℝ) * B₂ (x, y) (x, y) = ⟪x, y⟫_ℝ) ∧
      (∀ z : E × E, B₁ z z ≤ 1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) ∧
      (∀ z : E × E, B₂ z z ≤ 1 * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2)) := by
  let L₁ : E × E →ₗ[ℝ] E :=
    { toFun := fun z ↦ z.1 + z.2
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add]; abel
      map_smul' := fun r a ↦ by simp [smul_add] }
  let L₂ : E × E →ₗ[ℝ] E :=
    { toFun := fun z ↦ z.1 - z.2
      map_add' := fun a b ↦ by simp only [Prod.fst_add, Prod.snd_add]; abel
      map_smul' := fun r a ↦ by simp [smul_sub] }
  let B₁ : (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ :=
    { toFun := fun z₁ ↦
        { toFun := fun z₂ ↦ (1 / 2 : ℝ) * ⟪L₁ z₁, L₁ z₂⟫_ℝ
          map_add' := fun a b ↦ by simp only [map_add, inner_add_right]; ring
          map_smul' := fun r a ↦ by
            simp only [map_smul, real_inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun a b ↦ by
        apply LinearMap.ext; intro z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left]
        ring
      map_smul' := fun r a ↦ by
        apply LinearMap.ext; intro z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        ring }
  let B₂ : (E × E) →ₗ[ℝ] (E × E) →ₗ[ℝ] ℝ :=
    { toFun := fun z₁ ↦
        { toFun := fun z₂ ↦ (1 / 2 : ℝ) * ⟪L₂ z₁, L₂ z₂⟫_ℝ
          map_add' := fun a b ↦ by simp only [map_add, inner_add_right]; ring
          map_smul' := fun r a ↦ by
            simp only [map_smul, real_inner_smul_right, RingHom.id_apply]; ring }
      map_add' := fun a b ↦ by
        apply LinearMap.ext; intro z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add, inner_add_left]
        ring
      map_smul' := fun r a ↦ by
        apply LinearMap.ext; intro z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul,
          real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨B₁, B₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    simp only [B₁, L₁, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
    positivity
  · intro z
    simp only [B₂, L₂, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
    positivity
  · intro x y
    simp only [B₁, B₂, L₁, L₂, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq]
    rw [inner_eq_quarter_norm_sq_sub]
    ring
  · intro z
    simp only [B₁, L₁, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq, one_mul]
    have hdiff : 0 ≤ ‖z.1 - z.2‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real]
    rw [norm_sub_sq_real] at hdiff
    linarith
  · intro z
    simp only [B₂, L₂, LinearMap.coe_mk, AddHom.coe_mk, real_inner_self_eq_norm_sq, one_mul]
    have hsum : 0 ≤ ‖z.1 + z.2‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real]
    rw [norm_add_sq_real] at hsum
    linarith

end Polarization

/-! ### Stage-1 DC decomposition and bounds on `P(Z₁) = Q(Z₁) K(Z₁)ᵀ` -/

section Stage1

variable {w p d_k : ℕ}

/-- First convex quadratic component `P₁(Z₁)ᵢⱼ = (1/4) ‖qᵢ(Z₁) + kⱼ(Z₁)‖₂²`. -/
noncomputable def stage1P1 (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i j : Fin (w + p)) : ℝ :=
  (1 / 4 : ℝ) * ‖queryRow θ Z₁ i + keyRow θ Z₁ j‖ ^ 2

/-- Second convex quadratic component `P₂(Z₁)ᵢⱼ = (1/4) ‖qᵢ(Z₁) - kⱼ(Z₁)‖₂²`. -/
noncomputable def stage1P2 (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i j : Fin (w + p)) : ℝ :=
  (1 / 4 : ℝ) * ‖queryRow θ Z₁ i - keyRow θ Z₁ j‖ ^ 2

/-- Definitional unfolding of `stage1P1`. -/
theorem stage1P1_def (θ : TfeWeights w p d_k) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i j : Fin (w + p)) :
    stage1P1 θ Z₁ i j = (1 / 4 : ℝ) * ‖queryRow θ Z₁ i + keyRow θ Z₁ j‖ ^ 2 :=
  rfl

/-- Entrywise DC decomposition `P(Z₁)ᵢⱼ = P₁(Z₁)ᵢⱼ - P₂(Z₁)ᵢⱼ` of `\label{eq:P-entry-dc}`. -/
theorem attnLogits_eq_stage1P1_sub_stage1P2 (θ : TfeWeights w p d_k)
    (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    attnLogits θ Z₁ i j = stage1P1 θ Z₁ i j - stage1P2 θ Z₁ i j := by
  rw [attnLogits_apply, inner_eq_quarter_norm_sq_sub]
  rfl

/-- Linear map extracting `WithLp.toLp 2 (W *ᵥ vecToMat Z₁ i)` from `Z₁ : MatVec (w + p) d_k`. -/
def rowMulVecLinear (W : Matrix (Fin d_k) (Fin d_k) ℝ) (i : Fin (w + p)) :
    MatVec (w + p) d_k →ₗ[ℝ] Vec d_k where
  toFun z := WithLp.toLp 2 (W *ᵥ (vecToMat z i))
  map_add' A B := by
    ext c
    simp only [PiLp.add_apply, Matrix.mulVec, dotProduct, vecToMat_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  map_smul' r A := by
    ext c
    simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      vecToMat_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring

@[simp]
lemma rowMulVecLinear_apply (W : Matrix (Fin d_k) (Fin d_k) ℝ) (i : Fin (w + p))
    (z : MatVec (w + p) d_k) :
    rowMulVecLinear (w := w) (p := p) W i z = WithLp.toLp 2 (W *ᵥ (vecToMat z i)) := rfl

private lemma rowMulVec_add_bias (W : Matrix (Fin d_k) (Fin d_k) ℝ) (b : Fin d_k → ℝ)
    (i : Fin (w + p)) (dz z : MatVec (w + p) d_k) :
    WithLp.toLp 2 (fun c ↦ (vecToMat (dz + z) * Wᵀ) i c + b c) =
      rowMulVecLinear W i dz + WithLp.toLp 2 (fun c ↦ (vecToMat z * Wᵀ) i c + b c) := by
  ext c
  simp only [PiLp.add_apply, rowMulVecLinear_apply, Matrix.mul_apply, Matrix.transpose_apply,
    vecToMat_apply, Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : Fin d_k, (dz (i, j) + z (i, j)) * W c j =
        (∑ j : Fin d_k, W c j * dz (i, j)) + ∑ j : Fin d_k, z (i, j) * W c j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Affine map extracting `qᵢ(vecToMat Z₁) + kⱼ(vecToMat Z₁)` from `Z₁ : MatVec (w + p) d_k`. -/
def stage1SumAffine (θ : TfeWeights w p d_k) (i j : Fin (w + p)) :
    MatVec (w + p) d_k →ᵃ[ℝ] Vec d_k where
  toFun Z₁ := queryRow θ (vecToMat Z₁) i + keyRow θ (vecToMat Z₁) j
  linear := rowMulVecLinear θ.wQ i + rowMulVecLinear θ.wK j
  map_vadd' z dz := by
    have hq : queryRow θ (vecToMat (dz + z)) i =
        rowMulVecLinear θ.wQ i dz + queryRow θ (vecToMat z) i :=
      rowMulVec_add_bias θ.wQ θ.bQ i dz z
    have hk : keyRow θ (vecToMat (dz + z)) j =
        rowMulVecLinear θ.wK j dz + keyRow θ (vecToMat z) j :=
      rowMulVec_add_bias θ.wK θ.bK j dz z
    simp only [vadd_eq_add, LinearMap.add_apply]
    rw [hq, hk]
    abel

/-- Affine map extracting `qᵢ(vecToMat Z₁) - kⱼ(vecToMat Z₁)` from `Z₁ : MatVec (w + p) d_k`. -/
def stage1DiffAffine (θ : TfeWeights w p d_k) (i j : Fin (w + p)) :
    MatVec (w + p) d_k →ᵃ[ℝ] Vec d_k where
  toFun Z₁ := queryRow θ (vecToMat Z₁) i - keyRow θ (vecToMat Z₁) j
  linear := rowMulVecLinear θ.wQ i - rowMulVecLinear θ.wK j
  map_vadd' z dz := by
    have hq : queryRow θ (vecToMat (dz + z)) i =
        rowMulVecLinear θ.wQ i dz + queryRow θ (vecToMat z) i :=
      rowMulVec_add_bias θ.wQ θ.bQ i dz z
    have hk : keyRow θ (vecToMat (dz + z)) j =
        rowMulVecLinear θ.wK j dz + keyRow θ (vecToMat z) j :=
      rowMulVec_add_bias θ.wK θ.bK j dz z
    simp only [vadd_eq_add, LinearMap.sub_apply]
    rw [hq, hk]
    abel

/-- Convexity of `Z₁ ↦ stage1P1 θ (vecToMat Z₁) i j` on `MatVec (w + p) d_k`. -/
theorem convexOn_univ_stage1P1 (θ : TfeWeights w p d_k) (i j : Fin (w + p)) :
    ConvexOn ℝ Set.univ (fun Z₁ : MatVec (w + p) d_k ↦ stage1P1 θ (vecToMat Z₁) i j) := by
  have hcomp :
      (fun Z₁ : MatVec (w + p) d_k ↦ stage1P1 θ (vecToMat Z₁) i j) =
        fun Z₁ ↦ (1 / 4 : ℝ) * ‖stage1SumAffine θ i j Z₁‖ ^ 2 := rfl
  rw [hcomp]
  exact ((convexOn_univ_norm_sq.comp_affineMap (stage1SumAffine θ i j)).smul (by norm_num))

/-- Convexity of `Z₁ ↦ stage1P2 θ (vecToMat Z₁) i j` on `MatVec (w + p) d_k`. -/
theorem convexOn_univ_stage1P2 (θ : TfeWeights w p d_k) (i j : Fin (w + p)) :
    ConvexOn ℝ Set.univ (fun Z₁ : MatVec (w + p) d_k ↦ stage1P2 θ (vecToMat Z₁) i j) := by
  have hcomp :
      (fun Z₁ : MatVec (w + p) d_k ↦ stage1P2 θ (vecToMat Z₁) i j) =
        fun Z₁ ↦ (1 / 4 : ℝ) * ‖stage1DiffAffine θ i j Z₁‖ ^ 2 := rfl
  rw [hcomp]
  exact ((convexOn_univ_norm_sq.comp_affineMap (stage1DiffAffine θ i j)).smul (by norm_num))

/-- Concave lower bound `P̲ᵢⱼ(Z₁)` at linearization point `Z₁ᵏ` from
eq. `\label{fun:Pboundslow}`. -/
noncomputable def stage1PLower (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) : ℝ :=
  (1 / 4 : ℝ) * ‖queryRow θ Z₁k i + keyRow θ Z₁k j‖ ^ 2 -
    (1 / 4 : ℝ) * ‖queryRow θ Z₁ i - keyRow θ Z₁ j‖ ^ 2 +
    (1 / 2 : ℝ) *
      ⟪queryRow θ Z₁k i + keyRow θ Z₁k j, WithLp.toLp 2 (θ.wQ *ᵥ (Z₁ i - Z₁k i))⟫_ℝ +
    (1 / 2 : ℝ) *
      ⟪queryRow θ Z₁k i + keyRow θ Z₁k j, WithLp.toLp 2 (θ.wK *ᵥ (Z₁ j - Z₁k j))⟫_ℝ

/-- Convex upper bound `P̄ᵢⱼ(Z₁)` at linearization point `Z₁ᵏ` from eq. `\label{fun:Pboundsup}`. -/
noncomputable def stage1PUpper (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) : ℝ :=
  (1 / 4 : ℝ) * ‖queryRow θ Z₁ i + keyRow θ Z₁ j‖ ^ 2 -
    (1 / 4 : ℝ) * ‖queryRow θ Z₁k i - keyRow θ Z₁k j‖ ^ 2 -
    (1 / 2 : ℝ) *
      ⟪queryRow θ Z₁k i - keyRow θ Z₁k j, WithLp.toLp 2 (θ.wQ *ᵥ (Z₁ i - Z₁k i))⟫_ℝ +
    (1 / 2 : ℝ) *
      ⟪queryRow θ Z₁k i - keyRow θ Z₁k j, WithLp.toLp 2 (θ.wK *ᵥ (Z₁ j - Z₁k j))⟫_ℝ

/-- Exact remainder formula for `stage1PLower`:
`P̲ᵢⱼ(Z₁) = P(Z₁)ᵢⱼ - (1/4) ‖(qᵢ(Z₁) - qᵢ(Z₁ᵏ)) + (kⱼ(Z₁) - kⱼ(Z₁ᵏ))‖²`. -/
theorem stage1PLower_eq_sub_sq (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    stage1PLower θ Z₁k Z₁ i j =
      attnLogits θ Z₁ i j -
        (1 / 4 : ℝ) *
          ‖(queryRow θ Z₁ i - queryRow θ Z₁k i) + (keyRow θ Z₁ j - keyRow θ Z₁k j)‖ ^ 2 := by
  have hq : WithLp.toLp 2 (θ.wQ *ᵥ (Z₁ i - Z₁k i)) = queryRow θ Z₁ i - queryRow θ Z₁k i := by
    ext c; exact (queryRow_sub θ Z₁ Z₁k i c).symm
  have hk : WithLp.toLp 2 (θ.wK *ᵥ (Z₁ j - Z₁k j)) = keyRow θ Z₁ j - keyRow θ Z₁k j := by
    ext c; exact (keyRow_sub θ Z₁ Z₁k j c).symm
  rw [stage1PLower, hq, hk, attnLogits_eq_stage1P1_sub_stage1P2, stage1P1, stage1P2]
  let s₀ := queryRow θ Z₁k i + keyRow θ Z₁k j
  let ds := (queryRow θ Z₁ i - queryRow θ Z₁k i) + (keyRow θ Z₁ j - keyRow θ Z₁k j)
  have hsum : queryRow θ Z₁ i + keyRow θ Z₁ j = s₀ + ds := by dsimp [s₀, ds]; abel
  have hds : ⟪s₀, ds⟫_ℝ =
      ⟪s₀, queryRow θ Z₁ i - queryRow θ Z₁k i⟫_ℝ + ⟪s₀, keyRow θ Z₁ j - keyRow θ Z₁k j⟫_ℝ :=
    inner_add_right s₀ _ _
  have hnorm := norm_add_sq_real s₀ ds
  rw [hsum, hnorm, hds]
  dsimp only [s₀, ds]
  ring

/-- Exact remainder formula for `stage1PUpper`:
`P̄ᵢⱼ(Z₁) = P(Z₁)ᵢⱼ + (1/4) ‖(qᵢ(Z₁) - qᵢ(Z₁ᵏ)) - (kⱼ(Z₁) - kⱼ(Z₁ᵏ))‖²`. -/
theorem stage1PUpper_eq_add_sq (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    stage1PUpper θ Z₁k Z₁ i j =
      attnLogits θ Z₁ i j +
        (1 / 4 : ℝ) *
          ‖(queryRow θ Z₁ i - queryRow θ Z₁k i) - (keyRow θ Z₁ j - keyRow θ Z₁k j)‖ ^ 2 := by
  have hq : WithLp.toLp 2 (θ.wQ *ᵥ (Z₁ i - Z₁k i)) = queryRow θ Z₁ i - queryRow θ Z₁k i := by
    ext c; exact (queryRow_sub θ Z₁ Z₁k i c).symm
  have hk : WithLp.toLp 2 (θ.wK *ᵥ (Z₁ j - Z₁k j)) = keyRow θ Z₁ j - keyRow θ Z₁k j := by
    ext c; exact (keyRow_sub θ Z₁ Z₁k j c).symm
  rw [stage1PUpper, hq, hk, attnLogits_eq_stage1P1_sub_stage1P2, stage1P1, stage1P2]
  let d₀ := queryRow θ Z₁k i - keyRow θ Z₁k j
  let dd := (queryRow θ Z₁ i - queryRow θ Z₁k i) - (keyRow θ Z₁ j - keyRow θ Z₁k j)
  have hdiff : queryRow θ Z₁ i - keyRow θ Z₁ j = d₀ + dd := by dsimp [d₀, dd]; abel
  have hdd : ⟪d₀, dd⟫_ℝ =
      ⟪d₀, queryRow θ Z₁ i - queryRow θ Z₁k i⟫_ℝ - ⟪d₀, keyRow θ Z₁ j - keyRow θ Z₁k j⟫_ℝ :=
    inner_sub_right d₀ _ _
  have hnorm := norm_add_sq_real d₀ dd
  rw [hdiff, hnorm, hdd]
  dsimp only [d₀, dd]
  ring

/-- Stage-1 lower bound `P̲ᵢⱼ(Z₁) ≤ P(Z₁)ᵢⱼ`. -/
theorem stage1PLower_le_attnLogits (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    stage1PLower θ Z₁k Z₁ i j ≤ attnLogits θ Z₁ i j := by
  rw [stage1PLower_eq_sub_sq]
  linarith [show 0 ≤ (1 / 4 : ℝ) *
    ‖(queryRow θ Z₁ i - queryRow θ Z₁k i) + (keyRow θ Z₁ j - keyRow θ Z₁k j)‖ ^ 2 by positivity]

/-- Stage-1 upper bound `P(Z₁)ᵢⱼ ≤ P̄ᵢⱼ(Z₁)`. -/
theorem attnLogits_le_stage1PUpper (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    attnLogits θ Z₁ i j ≤ stage1PUpper θ Z₁k Z₁ i j := by
  rw [stage1PUpper_eq_add_sq]
  linarith [show 0 ≤ (1 / 4 : ℝ) *
    ‖(queryRow θ Z₁ i - queryRow θ Z₁k i) - (keyRow θ Z₁ j - keyRow θ Z₁k j)‖ ^ 2 by positivity]

/-- Tightness of `stage1PLower` at the linearization point `Z₁ = Z₁ᵏ`. -/
@[simp]
theorem stage1PLower_self (θ : TfeWeights w p d_k) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i j : Fin (w + p)) :
    stage1PLower θ Z₁k Z₁k i j = attnLogits θ Z₁k i j := by
  simp [stage1PLower_eq_sub_sq]

/-- Tightness of `stage1PUpper` at the linearization point `Z₁ = Z₁ᵏ`. -/
@[simp]
theorem stage1PUpper_self (θ : TfeWeights w p d_k) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i j : Fin (w + p)) :
    stage1PUpper θ Z₁k Z₁k i j = attnLogits θ Z₁k i j := by
  simp [stage1PUpper_eq_add_sq]

private noncomputable def innerLinear (v : Vec d_k) : Vec d_k →ₗ[ℝ] ℝ where
  toFun x := ⟪v, x⟫_ℝ
  map_add' := inner_add_right v
  map_smul' r x := real_inner_smul_right v x r

private noncomputable def stage1RowInnerAffine (v : Vec d_k) (W : Matrix (Fin d_k) (Fin d_k) ℝ)
    (i : Fin (w + p)) (z₀ : Matrix (Fin (w + p)) (Fin d_k) ℝ) :
    MatVec (w + p) d_k →ᵃ[ℝ] ℝ where
  toFun z := ⟪v, WithLp.toLp 2 (W *ᵥ (vecToMat z i - z₀ i))⟫_ℝ
  linear := (innerLinear v).comp (rowMulVecLinear W i)
  map_vadd' z dz := by
    have hsplit : WithLp.toLp 2 (W *ᵥ (vecToMat (dz + z) i - z₀ i)) =
        rowMulVecLinear W i dz + WithLp.toLp 2 (W *ᵥ (vecToMat z i - z₀ i)) := by
      ext c
      simp only [PiLp.add_apply, rowMulVecLinear_apply, Matrix.mulVec, dotProduct, vecToMat_apply,
        Pi.sub_apply]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    simp only [vadd_eq_add, LinearMap.comp_apply, innerLinear, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hsplit, inner_add_right]

/-- Concavity of `Z₁ ↦ P̲ᵢⱼ(Z₁)` on `MatVec (w + p) d_k`. -/
theorem concaveOn_univ_stage1PLower (θ : TfeWeights w p d_k)
    (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    ConcaveOn ℝ Set.univ (fun Z₁ : MatVec (w + p) d_k ↦ stage1PLower θ Z₁k (vecToMat Z₁) i j) := by
  let s₀ := queryRow θ Z₁k i + keyRow θ Z₁k j
  let aq := stage1RowInnerAffine s₀ θ.wQ i Z₁k
  let ak := stage1RowInnerAffine s₀ θ.wK j Z₁k
  let A : MatVec (w + p) d_k →ᵃ[ℝ] ℝ :=
    { toFun := fun Z₁ ↦ (1 / 4 : ℝ) * ‖s₀‖ ^ 2 + (1 / 2 : ℝ) * aq Z₁ + (1 / 2 : ℝ) * ak Z₁
      linear := (1 / 2 : ℝ) • aq.linear + (1 / 2 : ℝ) • ak.linear
      map_vadd' := fun dz z ↦ by
        have hq := aq.map_vadd dz z
        have hk := ak.map_vadd dz z
        simp only [vadd_eq_add] at hq hk ⊢
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [hq, hk]
        ring }
  have heq :
      (fun Z₁ : MatVec (w + p) d_k ↦ stage1PLower θ Z₁k (vecToMat Z₁) i j) =
        fun Z₁ ↦ A Z₁ + (-stage1P2 θ (vecToMat Z₁) i j) := by
    ext Z₁
    simp only [stage1PLower, A, aq, ak, stage1RowInnerAffine, AffineMap.coe_mk, stage1P2, s₀]
    ring
  rw [heq]
  have hA : ConcaveOn ℝ Set.univ A := (concaveOn_id convex_univ).comp_affineMap A
  exact hA.add (convexOn_univ_stage1P2 θ i j).neg

/-- Convexity of `Z₁ ↦ P̄ᵢⱼ(Z₁)` on `MatVec (w + p) d_k`. -/
theorem convexOn_univ_stage1PUpper (θ : TfeWeights w p d_k)
    (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    ConvexOn ℝ Set.univ (fun Z₁ : MatVec (w + p) d_k ↦ stage1PUpper θ Z₁k (vecToMat Z₁) i j) := by
  let d₀ := queryRow θ Z₁k i - keyRow θ Z₁k j
  let aq := stage1RowInnerAffine d₀ θ.wQ i Z₁k
  let ak := stage1RowInnerAffine d₀ θ.wK j Z₁k
  let A : MatVec (w + p) d_k →ᵃ[ℝ] ℝ :=
    { toFun := fun Z₁ ↦ -(1 / 4 : ℝ) * ‖d₀‖ ^ 2 - (1 / 2 : ℝ) * aq Z₁ + (1 / 2 : ℝ) * ak Z₁
      linear := -(1 / 2 : ℝ) • aq.linear + (1 / 2 : ℝ) • ak.linear
      map_vadd' := fun dz z ↦ by
        have hq := aq.map_vadd dz z
        have hk := ak.map_vadd dz z
        simp only [vadd_eq_add] at hq hk ⊢
        simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.neg_apply, neg_smul,
          smul_eq_mul]
        rw [hq, hk]
        ring }
  have heq :
      (fun Z₁ : MatVec (w + p) d_k ↦ stage1PUpper θ Z₁k (vecToMat Z₁) i j) =
        fun Z₁ ↦ stage1P1 θ (vecToMat Z₁) i j + A Z₁ := by
    ext Z₁
    simp only [stage1PUpper, A, aq, ak, stage1RowInnerAffine, AffineMap.coe_mk, stage1P1, d₀]
    ring
  rw [heq]
  have hA : ConvexOn ℝ Set.univ A := (convexOn_id convex_univ).comp_affineMap A
  exact (convexOn_univ_stage1P1 θ i j).add hA

/-- Exact parallelogram identity for the Stage-1 bound gap
`P̄ᵢⱼ(Z₁) - P̲ᵢⱼ(Z₁) = (1/2) (‖qᵢ(Z₁) - qᵢ(Z₁ᵏ)‖² + ‖kⱼ(Z₁) - kⱼ(Z₁ᵏ)‖²)`. -/
theorem stage1PUpper_sub_stage1PLower (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    stage1PUpper θ Z₁k Z₁ i j - stage1PLower θ Z₁k Z₁ i j =
      (1 / 2 : ℝ) *
        (‖queryRow θ Z₁ i - queryRow θ Z₁k i‖ ^ 2 + ‖keyRow θ Z₁ j - keyRow θ Z₁k j‖ ^ 2) := by
  rw [stage1PUpper_eq_add_sq, stage1PLower_eq_sub_sq, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Quadratic Stage-1 bound gap in terms of the Frobenius distance `‖matToVec (Z₁ - Z₁ᵏ)‖²`. -/
theorem stage1PUpper_sub_stage1PLower_le (θ : TfeWeights w p d_k)
    (Z₁k Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ) (i j : Fin (w + p)) :
    stage1PUpper θ Z₁k Z₁ i j - stage1PLower θ Z₁k Z₁ i j ≤
      (1 / 2 : ℝ) * (‖matToVec θ.wQ‖ ^ 2 + ‖matToVec θ.wK‖ ^ 2) * ‖matToVec (Z₁ - Z₁k)‖ ^ 2 := by
  rw [stage1PUpper_sub_stage1PLower]
  have hq : ‖queryRow θ Z₁ i - queryRow θ Z₁k i‖ ^ 2 ≤
      ‖matToVec θ.wQ‖ ^ 2 * ‖matRow (Z₁ - Z₁k) i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ c : Fin d_k, ‖(queryRow θ Z₁ i - queryRow θ Z₁k i) c‖ ^ 2
        = ∑ c : Fin d_k, (∑ l : Fin d_k, θ.wQ c l * (Z₁ i l - Z₁k i l)) ^ 2 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, queryRow_sub]
          rfl
      _ ≤ ∑ c : Fin d_k, (∑ l : Fin d_k, θ.wQ c l ^ 2) * ∑ l : Fin d_k, (Z₁ i l - Z₁k i l) ^ 2 := by
          refine Finset.sum_le_sum fun c _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ c : Fin d_k, ∑ l : Fin d_k, θ.wQ c l ^ 2) * ∑ l : Fin d_k, (Z₁ i l - Z₁k i l) ^ 2 := by
          rw [← Finset.sum_mul]
      _ = ‖matToVec θ.wQ‖ ^ 2 * ‖matRow (Z₁ - Z₁k) i‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          simp [Real.norm_eq_abs, sq_abs]
  have hk : ‖keyRow θ Z₁ j - keyRow θ Z₁k j‖ ^ 2 ≤
      ‖matToVec θ.wK‖ ^ 2 * ‖matRow (Z₁ - Z₁k) j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ c : Fin d_k, ‖(keyRow θ Z₁ j - keyRow θ Z₁k j) c‖ ^ 2
        = ∑ c : Fin d_k, (∑ l : Fin d_k, θ.wK c l * (Z₁ j l - Z₁k j l)) ^ 2 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, keyRow_sub]
          rfl
      _ ≤ ∑ c : Fin d_k, (∑ l : Fin d_k, θ.wK c l ^ 2) * ∑ l : Fin d_k, (Z₁ j l - Z₁k j l) ^ 2 := by
          refine Finset.sum_le_sum fun c _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ c : Fin d_k, ∑ l : Fin d_k, θ.wK c l ^ 2) * ∑ l : Fin d_k, (Z₁ j l - Z₁k j l) ^ 2 := by
          rw [← Finset.sum_mul]
      _ = ‖matToVec θ.wK‖ ^ 2 * ‖matRow (Z₁ - Z₁k) j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          simp [Real.norm_eq_abs, sq_abs]
  have hri : ‖matRow (Z₁ - Z₁k) i‖ ^ 2 ≤ ‖matToVec (Z₁ - Z₁k)‖ ^ 2 :=
    norm_matRow_sq_le (Z₁ - Z₁k) i
  have hrj : ‖matRow (Z₁ - Z₁k) j‖ ^ 2 ≤ ‖matToVec (Z₁ - Z₁k)‖ ^ 2 :=
    norm_matRow_sq_le (Z₁ - Z₁k) j
  nlinarith [sq_nonneg ‖matToVec θ.wQ‖, sq_nonneg ‖matToVec θ.wK‖]

end Stage1

end Papers.arxiv_2605_14846
