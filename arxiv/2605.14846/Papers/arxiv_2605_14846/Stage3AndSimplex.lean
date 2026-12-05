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

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Jensen
public import Papers.arxiv_2605_14846.Stage1

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Self-Attention Stage 3 DC Bounds and Simplex Uncertainty Sets

Formalizes Section 5.3 of Chen and Cannon: the entrywise DC decomposition of the Stage-3 product
`S(R, Z₁) = R V(Z₁)`, the jointly concave lower bound `S̲` and jointly convex upper bound `S̄`
with exact remainder formulas and quadratic gap bounds, and the shifted-scaled simplex
`C(α, β) = {x | -α ≤ x ∧ ∑ i, x i ≤ β}` with its affine-image characterization from `C(0, 1)`,
affine vertex representation, finite-vertex attainment of convex maxima and concave minima,
singleton identity, and diameter bound.

## Main declarations

- `Papers.arxiv_2605_14846.stage3S1`, `Papers.arxiv_2605_14846.stage3S2`,
  `Papers.arxiv_2605_14846.attnOutput_eq_stage3S1_sub_stage3S2`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage3S1`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage3S2`: Stage-3 DC decomposition.
- `Papers.arxiv_2605_14846.stage3SLower`, `Papers.arxiv_2605_14846.stage3SUpper`,
  `Papers.arxiv_2605_14846.stage3SLower_le_attnOutput`,
  `Papers.arxiv_2605_14846.attnOutput_le_stage3SUpper`,
  `Papers.arxiv_2605_14846.concaveOn_univ_stage3SLower`,
  `Papers.arxiv_2605_14846.convexOn_univ_stage3SUpper`,
  `Papers.arxiv_2605_14846.stage3SUpper_sub_stage3SLower_le`: jointly concave/convex Stage-3
  bounds, tightness at `(Rᵏ, Z₁ᵏ)`, and Frobenius quadratic gap bound.
- `Papers.arxiv_2605_14846.stdCornerSimplex`, `Papers.arxiv_2605_14846.shiftedSimplex`,
  `Papers.arxiv_2605_14846.simplexScale`, `Papers.arxiv_2605_14846.simplexVertex`,
  `Papers.arxiv_2605_14846.mem_stdCornerSimplex_iff`,
  `Papers.arxiv_2605_14846.shiftedSimplex_eq_image_stdCornerSimplex`,
  `Papers.arxiv_2605_14846.shiftedSimplex_eq_convexHull_vertices`,
  `Papers.arxiv_2605_14846.convex_shiftedSimplex`,
  `Papers.arxiv_2605_14846.isCompact_shiftedSimplex`,
  `Papers.arxiv_2605_14846.sSup_shiftedSimplex_eq_sup'_vertices`,
  `Papers.arxiv_2605_14846.shiftedSimplex_singleton`,
  `Papers.arxiv_2605_14846.diam_shiftedSimplex_le`: simplex uncertainty propagation theory.

## Source correspondence

- Stage-3 bounds (`root.tex` lines 587–623, eqs. `\label{fun:Sboundlow}`–`\label{fun:Sboundup}`):
  `stage3S1`, `stage3S2`, `stage3SLower`, `stage3SUpper`, `stage3SLower_le_attnOutput`,
  `attnOutput_le_stage3SUpper`, `concaveOn_univ_stage3SLower`, `convexOn_univ_stage3SUpper`.
- Simplex uncertainty sets (`root.tex` lines 641–680): `stdCornerSimplex`, `shiftedSimplex`,
  `simplexScale`, `simplexVertex`, `mem_stdCornerSimplex_iff`,
  `shiftedSimplex_eq_image_stdCornerSimplex`, `shiftedSimplex_eq_convexHull_vertices`,
  `sSup_shiftedSimplex_eq_sup'_vertices`.

## Formalization Notes

In `arXiv:2605.14846v2` Section 5.3 (`root.tex` lines 589–620), Stage 3 is formulated entrywise
with `\underline{S}_{ij}` and `\overline{S}_{ij}` on `Rᵢ` and `[Z₁ W_Vᵀ + 1 b_Vᵀ]ⱼ`, and only
the unnumbered DC display (`root.tex` line 595) retains a minor typographical symbol `V_Kᵀ` in place
of `W_Vᵀ` (as clarified on lines 589, 597, 599, and 602–620).
-/

@[expose] public section

namespace Papers.arxiv_2605_14846

open Finset Matrix
open scoped InnerProductSpace

/-! ### Stage-3 entrywise DC decomposition and bounds on `S(R, Z₁) = R V(Z₁)` -/

section Stage3

variable {w p d_k : ℕ}

/-- First Stage-3 convex quadratic term `S₁(R, Z₁)ᵢⱼ = (1/4) ‖rᵢ + vⱼ(Z₁)‖₂²`. -/
noncomputable def stage3S1 (θ : TfeWeights w p d_k)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) : ℝ :=
  (1 / 4 : ℝ) * ‖matRow R i + valueCol θ Z₁ j‖ ^ 2

/-- Second Stage-3 convex quadratic term `S₂(R, Z₁)ᵢⱼ = (1/4) ‖rᵢ - vⱼ(Z₁)‖₂²`. -/
noncomputable def stage3S2 (θ : TfeWeights w p d_k)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) : ℝ :=
  (1 / 4 : ℝ) * ‖matRow R i - valueCol θ Z₁ j‖ ^ 2

/-- Entrywise Stage-3 DC decomposition `S(R, Z₁)ᵢⱼ = S₁(R, Z₁)ᵢⱼ - S₂(R, Z₁)ᵢⱼ`. -/
theorem attnOutput_eq_stage3S1_sub_stage3S2 (θ : TfeWeights w p d_k)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    attnOutput θ R Z₁ i j = stage3S1 θ R Z₁ i j - stage3S2 θ R Z₁ i j := by
  rw [attnOutput_apply, inner_eq_quarter_norm_sq_sub]
  rfl

/-- Affine map `(R, Z₁) ↦ matRow R i + valueCol θ Z₁ j` on the product space. -/
def stage3SumAffine (θ : TfeWeights w p d_k) (i : Fin (w + p)) (j : Fin d_k) :
    MatVec (w + p) (w + p) × MatVec (w + p) d_k →ᵃ[ℝ] Vec (w + p) where
  toFun p := matRow (vecToMat p.1) i + valueCol θ (vecToMat p.2) j
  linear :=
    { toFun := fun p ↦
        matRow (vecToMat p.1) i +
          WithLp.toLp 2 (fun l ↦ (vecToMat p.2 * θ.wVᵀ) l j)
      map_add' := fun a b ↦ by
        ext l
        simp only [PiLp.add_apply, matRow_apply, vecToMat_apply, Prod.fst_add, Prod.snd_add,
          Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r a ↦ by
        ext l
        simp only [RingHom.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, matRow_apply,
          vecToMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have hs : ∑ c : Fin d_k, (r • a).2 (l, c) * θ.wV j c =
            r * ∑ c : Fin d_k, a.2 (l, c) * θ.wV j c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hc : (r • a).2 (l, c) = r * a.2 (l, c) := rfl
          rw [hc]
          ring
        have h1 : (r • a).1 (i, l) = r * a.1 (i, l) := rfl
        rw [h1, hs]
        ring }
  map_vadd' := fun p a ↦ by
    ext l
    simp only [vadd_eq_add, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk, matRow_apply,
      valueCol_apply, vecToMat_apply, Prod.fst_add, Prod.snd_add, Matrix.mul_apply,
      Matrix.transpose_apply]
    have hs :
        ∑ c : Fin d_k, (a.2 (l, c) + p.2 (l, c)) * θ.wV j c =
          (∑ c : Fin d_k, a.2 (l, c) * θ.wV j c) + ∑ c : Fin d_k, p.2 (l, c) * θ.wV j c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hs]
    ring

/-- Affine map `(R, Z₁) ↦ matRow R i - valueCol θ Z₁ j` on the product space. -/
def stage3DiffAffine (θ : TfeWeights w p d_k) (i : Fin (w + p)) (j : Fin d_k) :
    MatVec (w + p) (w + p) × MatVec (w + p) d_k →ᵃ[ℝ] Vec (w + p) where
  toFun p := matRow (vecToMat p.1) i - valueCol θ (vecToMat p.2) j
  linear :=
    { toFun := fun p ↦
        matRow (vecToMat p.1) i -
          WithLp.toLp 2 (fun l ↦ (vecToMat p.2 * θ.wVᵀ) l j)
      map_add' := fun a b ↦ by
        ext l
        simp only [PiLp.sub_apply, PiLp.add_apply, matRow_apply, vecToMat_apply, Prod.fst_add,
          Prod.snd_add, Matrix.mul_apply, Matrix.transpose_apply]
        simp_rw [add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun r a ↦ by
        ext l
        simp only [RingHom.id_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, matRow_apply,
          vecToMat_apply, Matrix.mul_apply, Matrix.transpose_apply]
        have hs : ∑ c : Fin d_k, (r • a).2 (l, c) * θ.wV j c =
            r * ∑ c : Fin d_k, a.2 (l, c) * θ.wV j c := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          have hc : (r • a).2 (l, c) = r * a.2 (l, c) := rfl
          rw [hc]
          ring
        have h1 : (r • a).1 (i, l) = r * a.1 (i, l) := rfl
        rw [h1, hs]
        ring }
  map_vadd' := fun p a ↦ by
    ext l
    simp only [vadd_eq_add, PiLp.sub_apply, PiLp.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      matRow_apply, valueCol_apply, vecToMat_apply, Prod.fst_add, Prod.snd_add, Matrix.mul_apply,
      Matrix.transpose_apply]
    have hs :
        ∑ c : Fin d_k, (a.2 (l, c) + p.2 (l, c)) * θ.wV j c =
          (∑ c : Fin d_k, a.2 (l, c) * θ.wV j c) + ∑ c : Fin d_k, p.2 (l, c) * θ.wV j c := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hs]
    ring

/-- Joint convexity of `(R, Z₁) ↦ stage3S1 θ (vecToMat R) (vecToMat Z₁) i j`. -/
theorem convexOn_univ_stage3S1 (θ : TfeWeights w p d_k) (i : Fin (w + p)) (j : Fin d_k) :
    ConvexOn ℝ Set.univ
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3S1 θ (vecToMat q.1) (vecToMat q.2) i j) := by
  have heq :
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3S1 θ (vecToMat q.1) (vecToMat q.2) i j) =
      fun q ↦ (1 / 4 : ℝ) * ‖stage3SumAffine θ i j q‖ ^ 2 := rfl
  rw [heq]
  exact ((convexOn_univ_norm_sq.comp_affineMap (stage3SumAffine θ i j)).smul (by norm_num))

/-- Joint convexity of `(R, Z₁) ↦ stage3S2 θ (vecToMat R) (vecToMat Z₁) i j`. -/
theorem convexOn_univ_stage3S2 (θ : TfeWeights w p d_k) (i : Fin (w + p)) (j : Fin d_k) :
    ConvexOn ℝ Set.univ
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3S2 θ (vecToMat q.1) (vecToMat q.2) i j) := by
  have heq :
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3S2 θ (vecToMat q.1) (vecToMat q.2) i j) =
      fun q ↦ (1 / 4 : ℝ) * ‖stage3DiffAffine θ i j q‖ ^ 2 := rfl
  rw [heq]
  exact ((convexOn_univ_norm_sq.comp_affineMap (stage3DiffAffine θ i j)).smul (by norm_num))

/-- Jointly concave Stage-3 lower bound `S̲ᵢⱼ(R, Z₁)` linearized at `(Rᵏ, Z₁ᵏ)`. -/
noncomputable def stage3SLower (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) : ℝ :=
  (1 / 4 : ℝ) * ‖matRow Rk i + valueCol θ Z₁k j‖ ^ 2 -
    (1 / 4 : ℝ) * ‖matRow R i - valueCol θ Z₁ j‖ ^ 2 +
    (1 / 2 : ℝ) * ⟪matRow Rk i + valueCol θ Z₁k j, matRow R i - matRow Rk i⟫_ℝ +
    (1 / 2 : ℝ) * ⟪matRow Rk i + valueCol θ Z₁k j, valueCol θ Z₁ j - valueCol θ Z₁k j⟫_ℝ

/-- Jointly convex Stage-3 upper bound `S̄ᵢⱼ(R, Z₁)` linearized at `(Rᵏ, Z₁ᵏ)`. -/
noncomputable def stage3SUpper (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) : ℝ :=
  (1 / 4 : ℝ) * ‖matRow R i + valueCol θ Z₁ j‖ ^ 2 -
    (1 / 4 : ℝ) * ‖matRow Rk i - valueCol θ Z₁k j‖ ^ 2 -
    (1 / 2 : ℝ) * ⟪matRow Rk i - valueCol θ Z₁k j, matRow R i - matRow Rk i⟫_ℝ +
    (1 / 2 : ℝ) * ⟪matRow Rk i - valueCol θ Z₁k j, valueCol θ Z₁ j - valueCol θ Z₁k j⟫_ℝ

/-- Definitional unfolding of `stage3SLower`. -/
theorem stage3SLower_def (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SLower θ Rk Z₁k R Z₁ i j =
      (1 / 4 : ℝ) * ‖matRow Rk i + valueCol θ Z₁k j‖ ^ 2 -
        (1 / 4 : ℝ) * ‖matRow R i - valueCol θ Z₁ j‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪matRow Rk i + valueCol θ Z₁k j, matRow R i - matRow Rk i⟫_ℝ +
        (1 / 2 : ℝ) * ⟪matRow Rk i + valueCol θ Z₁k j, valueCol θ Z₁ j - valueCol θ Z₁k j⟫_ℝ :=
  rfl

/-- Definitional unfolding of `stage3SUpper`. -/
theorem stage3SUpper_def (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SUpper θ Rk Z₁k R Z₁ i j =
      (1 / 4 : ℝ) * ‖matRow R i + valueCol θ Z₁ j‖ ^ 2 -
        (1 / 4 : ℝ) * ‖matRow Rk i - valueCol θ Z₁k j‖ ^ 2 -
        (1 / 2 : ℝ) * ⟪matRow Rk i - valueCol θ Z₁k j, matRow R i - matRow Rk i⟫_ℝ +
        (1 / 2 : ℝ) * ⟪matRow Rk i - valueCol θ Z₁k j, valueCol θ Z₁ j - valueCol θ Z₁k j⟫_ℝ :=
  rfl

/-- Exact remainder formula for `stage3SLower`. -/
theorem stage3SLower_eq_sub_sq (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SLower θ Rk Z₁k R Z₁ i j =
      attnOutput θ R Z₁ i j -
        (1 / 4 : ℝ) *
          ‖(matRow R i - matRow Rk i) + (valueCol θ Z₁ j - valueCol θ Z₁k j)‖ ^ 2 := by
  rw [stage3SLower, attnOutput_eq_stage3S1_sub_stage3S2, stage3S1, stage3S2]
  let s₀ := matRow Rk i + valueCol θ Z₁k j
  let ds := (matRow R i - matRow Rk i) + (valueCol θ Z₁ j - valueCol θ Z₁k j)
  have hsum : matRow R i + valueCol θ Z₁ j = s₀ + ds := by dsimp [s₀, ds]; abel
  have hds : ⟪s₀, ds⟫_ℝ =
      ⟪s₀, matRow R i - matRow Rk i⟫_ℝ + ⟪s₀, valueCol θ Z₁ j - valueCol θ Z₁k j⟫_ℝ :=
    inner_add_right s₀ _ _
  have hnorm := norm_add_sq_real s₀ ds
  rw [hsum, hnorm, hds]
  dsimp only [s₀, ds]
  ring

/-- Exact remainder formula for `stage3SUpper`. -/
theorem stage3SUpper_eq_add_sq (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SUpper θ Rk Z₁k R Z₁ i j =
      attnOutput θ R Z₁ i j +
        (1 / 4 : ℝ) *
          ‖(matRow R i - matRow Rk i) - (valueCol θ Z₁ j - valueCol θ Z₁k j)‖ ^ 2 := by
  rw [stage3SUpper, attnOutput_eq_stage3S1_sub_stage3S2, stage3S1, stage3S2]
  let d₀ := matRow Rk i - valueCol θ Z₁k j
  let dd := (matRow R i - matRow Rk i) - (valueCol θ Z₁ j - valueCol θ Z₁k j)
  have hdiff : matRow R i - valueCol θ Z₁ j = d₀ + dd := by dsimp [d₀, dd]; abel
  have hdd : ⟪d₀, dd⟫_ℝ =
      ⟪d₀, matRow R i - matRow Rk i⟫_ℝ - ⟪d₀, valueCol θ Z₁ j - valueCol θ Z₁k j⟫_ℝ :=
    inner_sub_right d₀ _ _
  have hnorm := norm_add_sq_real d₀ dd
  rw [hdiff, hnorm, hdd]
  dsimp only [d₀, dd]
  ring

theorem stage3SLower_le_attnOutput (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SLower θ Rk Z₁k R Z₁ i j ≤ attnOutput θ R Z₁ i j := by
  rw [stage3SLower_eq_sub_sq]
  linarith [show 0 ≤ (1 / 4 : ℝ) *
    ‖(matRow R i - matRow Rk i) + (valueCol θ Z₁ j - valueCol θ Z₁k j)‖ ^ 2 by positivity]

theorem attnOutput_le_stage3SUpper (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    attnOutput θ R Z₁ i j ≤ stage3SUpper θ Rk Z₁k R Z₁ i j := by
  rw [stage3SUpper_eq_add_sq]
  linarith [show 0 ≤ (1 / 4 : ℝ) *
    ‖(matRow R i - matRow Rk i) - (valueCol θ Z₁ j - valueCol θ Z₁k j)‖ ^ 2 by positivity]

@[simp]
theorem stage3SLower_self (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SLower θ Rk Z₁k Rk Z₁k i j = attnOutput θ Rk Z₁k i j := by
  simp [stage3SLower_eq_sub_sq]

@[simp]
theorem stage3SUpper_self (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SUpper θ Rk Z₁k Rk Z₁k i j = attnOutput θ Rk Z₁k i j := by
  simp [stage3SUpper_eq_add_sq]

/-- Joint concavity of `(R, Z₁) ↦ stage3SLower θ Rᵏ Z₁ᵏ (vecToMat R) (vecToMat Z₁) i j`. -/
theorem concaveOn_univ_stage3SLower (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    ConcaveOn ℝ Set.univ
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3SLower θ Rk Z₁k (vecToMat q.1) (vecToMat q.2) i j) := by
  let s₀ := matRow Rk i + valueCol θ Z₁k j
  let A : MatVec (w + p) (w + p) × MatVec (w + p) d_k →ᵃ[ℝ] ℝ :=
    { toFun := fun q ↦
        (1 / 4 : ℝ) * ‖s₀‖ ^ 2 +
          (1 / 2 : ℝ) * ⟪s₀, matRow (vecToMat q.1) i - matRow Rk i⟫_ℝ +
          (1 / 2 : ℝ) * ⟪s₀, valueCol θ (vecToMat q.2) j - valueCol θ Z₁k j⟫_ℝ
      linear :=
        { toFun := fun q ↦
            (1 / 2 : ℝ) * ⟪s₀, matRow (vecToMat q.1) i⟫_ℝ +
            (1 / 2 : ℝ) * ⟪s₀, WithLp.toLp 2 (fun l ↦ (vecToMat q.2 * θ.wVᵀ) l j)⟫_ℝ
          map_add' := fun a b ↦ by
            have h1 : matRow (vecToMat (a + b).1) i =
                matRow (vecToMat a.1) i + matRow (vecToMat b.1) i := rfl
            have h2 : WithLp.toLp 2 (fun l ↦ (vecToMat (a + b).2 * θ.wVᵀ) l j) =
                WithLp.toLp 2 (fun l ↦ (vecToMat a.2 * θ.wVᵀ) l j) +
                  WithLp.toLp 2 (fun l ↦ (vecToMat b.2 * θ.wVᵀ) l j) := by
              ext l
              simp only [PiLp.add_apply, vecToMat_apply, Prod.snd_add, Matrix.mul_apply,
                Matrix.transpose_apply]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              ring
            rw [h1, h2, inner_add_right, inner_add_right]
            ring
          map_smul' := fun r a ↦ by
            have h1 : matRow (vecToMat (r • a).1) i = r • matRow (vecToMat a.1) i := rfl
            have h2 : WithLp.toLp 2 (fun l ↦ (vecToMat (r • a).2 * θ.wVᵀ) l j) =
                r • WithLp.toLp 2 (fun l ↦ (vecToMat a.2 * θ.wVᵀ) l j) := by
              ext l
              simp only [PiLp.smul_apply, smul_eq_mul, vecToMat_apply, Matrix.mul_apply,
                Matrix.transpose_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hc : (r • a).2 (l, c) = r * a.2 (l, c) := rfl
              rw [hc]
              ring
            rw [h1, h2, real_inner_smul_right, real_inner_smul_right, RingHom.id_apply]
            ring }
      map_vadd' := fun q a ↦ by
        have h1 : matRow (vecToMat (a + q).1) i - matRow Rk i =
            matRow (vecToMat a.1) i + (matRow (vecToMat q.1) i - matRow Rk i) := by
          ext l; simp [add_sub_assoc]
        have h2 : valueCol θ (vecToMat (a + q).2) j - valueCol θ Z₁k j =
            WithLp.toLp 2 (fun l ↦ (vecToMat a.2 * θ.wVᵀ) l j) +
              (valueCol θ (vecToMat q.2) j - valueCol θ Z₁k j) := by
          ext l
          simp only [PiLp.sub_apply, PiLp.add_apply, valueCol_apply, vecToMat_apply, Prod.snd_add,
            Matrix.mul_apply, Matrix.transpose_apply]
          have hs :
              ∑ c : Fin d_k, (a.2 (l, c) + q.2 (l, c)) * θ.wV j c =
                (∑ c : Fin d_k, a.2 (l, c) * θ.wV j c) +
                  ∑ c : Fin d_k, q.2 (l, c) * θ.wV j c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            ring
          rw [hs]
          ring
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
        rw [h1, h2, inner_add_right, inner_add_right]
        ring }
  have heq :
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3SLower θ Rk Z₁k (vecToMat q.1) (vecToMat q.2) i j) =
      fun q ↦ A q + (-stage3S2 θ (vecToMat q.1) (vecToMat q.2) i j) := by
    ext q
    simp only [stage3SLower, A, AffineMap.coe_mk, stage3S2, s₀]
    ring
  rw [heq]
  have hA : ConcaveOn ℝ Set.univ A := (concaveOn_id convex_univ).comp_affineMap A
  exact hA.add (convexOn_univ_stage3S2 θ i j).neg

/-- Joint convexity of `(R, Z₁) ↦ stage3SUpper θ Rᵏ Z₁ᵏ (vecToMat R) (vecToMat Z₁) i j`. -/
theorem convexOn_univ_stage3SUpper (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    ConvexOn ℝ Set.univ
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3SUpper θ Rk Z₁k (vecToMat q.1) (vecToMat q.2) i j) := by
  let d₀ := matRow Rk i - valueCol θ Z₁k j
  let A : MatVec (w + p) (w + p) × MatVec (w + p) d_k →ᵃ[ℝ] ℝ :=
    { toFun := fun q ↦
        -(1 / 4 : ℝ) * ‖d₀‖ ^ 2 -
          (1 / 2 : ℝ) * ⟪d₀, matRow (vecToMat q.1) i - matRow Rk i⟫_ℝ +
          (1 / 2 : ℝ) * ⟪d₀, valueCol θ (vecToMat q.2) j - valueCol θ Z₁k j⟫_ℝ
      linear :=
        { toFun := fun q ↦
            -(1 / 2 : ℝ) * ⟪d₀, matRow (vecToMat q.1) i⟫_ℝ +
            (1 / 2 : ℝ) * ⟪d₀, WithLp.toLp 2 (fun l ↦ (vecToMat q.2 * θ.wVᵀ) l j)⟫_ℝ
          map_add' := fun a b ↦ by
            have h1 : matRow (vecToMat (a + b).1) i =
                matRow (vecToMat a.1) i + matRow (vecToMat b.1) i := rfl
            have h2 : WithLp.toLp 2 (fun l ↦ (vecToMat (a + b).2 * θ.wVᵀ) l j) =
                WithLp.toLp 2 (fun l ↦ (vecToMat a.2 * θ.wVᵀ) l j) +
                  WithLp.toLp 2 (fun l ↦ (vecToMat b.2 * θ.wVᵀ) l j) := by
              ext l
              simp only [PiLp.add_apply, vecToMat_apply, Prod.snd_add, Matrix.mul_apply,
                Matrix.transpose_apply]
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              ring
            rw [h1, h2, inner_add_right, inner_add_right]
            ring
          map_smul' := fun r a ↦ by
            have h1 : matRow (vecToMat (r • a).1) i = r • matRow (vecToMat a.1) i := rfl
            have h2 : WithLp.toLp 2 (fun l ↦ (vecToMat (r • a).2 * θ.wVᵀ) l j) =
                r • WithLp.toLp 2 (fun l ↦ (vecToMat a.2 * θ.wVᵀ) l j) := by
              ext l
              simp only [PiLp.smul_apply, smul_eq_mul, vecToMat_apply, Matrix.mul_apply,
                Matrix.transpose_apply]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              have hc : (r • a).2 (l, c) = r * a.2 (l, c) := rfl
              rw [hc]
              ring
            rw [h1, h2, real_inner_smul_right, real_inner_smul_right, RingHom.id_apply]
            ring }
      map_vadd' := fun q a ↦ by
        have h1 : matRow (vecToMat (a + q).1) i - matRow Rk i =
            matRow (vecToMat a.1) i + (matRow (vecToMat q.1) i - matRow Rk i) := by
          ext l; simp [add_sub_assoc]
        have h2 : valueCol θ (vecToMat (a + q).2) j - valueCol θ Z₁k j =
            WithLp.toLp 2 (fun l ↦ (vecToMat a.2 * θ.wVᵀ) l j) +
              (valueCol θ (vecToMat q.2) j - valueCol θ Z₁k j) := by
          ext l
          simp only [PiLp.sub_apply, PiLp.add_apply, valueCol_apply, vecToMat_apply, Prod.snd_add,
            Matrix.mul_apply, Matrix.transpose_apply]
          have hs :
              ∑ c : Fin d_k, (a.2 (l, c) + q.2 (l, c)) * θ.wV j c =
                (∑ c : Fin d_k, a.2 (l, c) * θ.wV j c) +
                  ∑ c : Fin d_k, q.2 (l, c) * θ.wV j c := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            ring
          rw [hs]
          ring
        simp only [vadd_eq_add, LinearMap.coe_mk, AddHom.coe_mk]
        rw [h1, h2, inner_add_right, inner_add_right]
        ring }
  have heq :
      (fun q : MatVec (w + p) (w + p) × MatVec (w + p) d_k ↦
        stage3SUpper θ Rk Z₁k (vecToMat q.1) (vecToMat q.2) i j) =
      fun q ↦ stage3S1 θ (vecToMat q.1) (vecToMat q.2) i j + A q := by
    ext q
    simp only [stage3SUpper, A, AffineMap.coe_mk, stage3S1, d₀]
    ring
  rw [heq]
  have hA : ConvexOn ℝ Set.univ A := (convexOn_id convex_univ).comp_affineMap A
  exact (convexOn_univ_stage3S1 θ i j).add hA

/-- Exact parallelogram gap for Stage 3:
`S̄ᵢⱼ(R, Z₁) - S̲ᵢⱼ(R, Z₁) = (1/2) (‖rᵢ - rᵢᵏ‖² + ‖vⱼ(Z₁) - vⱼ(Z₁ᵏ)‖²)`. -/
theorem stage3SUpper_sub_stage3SLower (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SUpper θ Rk Z₁k R Z₁ i j - stage3SLower θ Rk Z₁k R Z₁ i j =
      (1 / 2 : ℝ) *
        (‖matRow R i - matRow Rk i‖ ^ 2 + ‖valueCol θ Z₁ j - valueCol θ Z₁k j‖ ^ 2) := by
  rw [stage3SUpper_eq_add_sq, stage3SLower_eq_sub_sq, norm_add_sq_real, norm_sub_sq_real]
  ring

/-- Quadratic Stage-3 gap bound in Frobenius norm `‖R - Rᵏ‖²` and `‖Z₁ - Z₁ᵏ‖²`. -/
theorem stage3SUpper_sub_stage3SLower_le (θ : TfeWeights w p d_k)
    (Rk : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁k : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (R : Matrix (Fin (w + p)) (Fin (w + p)) ℝ) (Z₁ : Matrix (Fin (w + p)) (Fin d_k) ℝ)
    (i : Fin (w + p)) (j : Fin d_k) :
    stage3SUpper θ Rk Z₁k R Z₁ i j - stage3SLower θ Rk Z₁k R Z₁ i j ≤
      (1 / 2 : ℝ) *
        (‖matToVec (R - Rk)‖ ^ 2 + ‖matToVec θ.wV‖ ^ 2 * ‖matToVec (Z₁ - Z₁k)‖ ^ 2) := by
  rw [stage3SUpper_sub_stage3SLower]
  have hr : ‖matRow R i - matRow Rk i‖ ^ 2 ≤ ‖matToVec (R - Rk)‖ ^ 2 := by
    simpa [matRow_sub] using norm_matRow_sq_le (R - Rk) i
  have hv : ‖valueCol θ Z₁ j - valueCol θ Z₁k j‖ ^ 2 ≤
      ‖matToVec θ.wV‖ ^ 2 * ‖matToVec (Z₁ - Z₁k)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ l : Fin (w + p), ‖(valueCol θ Z₁ j - valueCol θ Z₁k j) l‖ ^ 2
        = ∑ l : Fin (w + p), (∑ c : Fin d_k, θ.wV j c * (Z₁ l c - Z₁k l c)) ^ 2 := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Real.norm_eq_abs, sq_abs, valueCol_sub]
          simp [Matrix.mul_apply]
      _ ≤ ∑ l : Fin (w + p),
            (∑ c : Fin d_k, θ.wV j c ^ 2) * ∑ c : Fin d_k, (Z₁ l c - Z₁k l c) ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ c : Fin d_k, θ.wV j c ^ 2) *
            ∑ l : Fin (w + p), ∑ c : Fin d_k, (Z₁ l c - Z₁k l c) ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ‖matToVec θ.wV‖ ^ 2 * ‖matToVec (Z₁ - Z₁k)‖ ^ 2 := by
          have hwv : ∑ c : Fin d_k, θ.wV j c ^ 2 ≤ ‖matToVec θ.wV‖ ^ 2 := by
            simpa [EuclideanSpace.norm_sq_eq] using norm_matRow_sq_le θ.wV j
          have hz : ∑ l : Fin (w + p), ∑ c : Fin d_k, (Z₁ l c - Z₁k l c) ^ 2 =
              ‖matToVec (Z₁ - Z₁k)‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
            simp [Real.norm_eq_abs, sq_abs]
          rw [hz]
          exact mul_le_mul_of_nonneg_right hwv (sq_nonneg _)
  linarith

end Stage3

/-! ### Shifted-scaled simplex `C(α, β)` and finite-vertex reductions -/

section Simplex

variable {ι : Type*} [Fintype ι]

/-- Standard corner simplex `C(0, 1) = conv(0, e₁, ..., eₙ)` in `EuclideanSpace ℝ ι`. -/
def stdCornerSimplex (ι : Type*) [DecidableEq ι] : Set (EuclideanSpace ℝ ι) :=
  convexHull ℝ
    (insert (0 : EuclideanSpace ℝ ι) (Set.range fun i : ι ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))))

/-- Shifted-scaled simplex `C(α, β) = {x | -α ≤ x ∧ ∑ i, x i ≤ β}`. -/
def shiftedSimplex (α : EuclideanSpace ℝ ι) (β : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x : EuclideanSpace ℝ ι | (∀ i : ι, -α i ≤ x i) ∧ ∑ i : ι, x i ≤ β}

/-- Scaling factor `β + ∑ i, α i` of the shifted-scaled simplex `C(α, β)`. -/
def simplexScale (α : EuclideanSpace ℝ ι) (β : ℝ) : ℝ :=
  β + ∑ i : ι, α i

/-- Definitional unfolding of `simplexScale`. -/
theorem simplexScale_def (α : EuclideanSpace ℝ ι) (β : ℝ) :
    simplexScale α β = β + ∑ i : ι, α i :=
  rfl

/-- Vertex `v : Option ι` of `C(α, β)`: `none ↦ -α` and `some i ↦ -α + (β + ∑ j, α j) • eᵢ`. -/
def simplexVertex [DecidableEq ι] (α : EuclideanSpace ℝ ι) (β : ℝ) :
    Option ι → EuclideanSpace ℝ ι
  | none => -α
  | some i => -α + simplexScale α β • WithLp.toLp 2 (Pi.single i (1 : ℝ))

@[simp]
lemma mem_shiftedSimplex_iff {α : EuclideanSpace ℝ ι} {β : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ shiftedSimplex α β ↔ (∀ i : ι, -α i ≤ x i) ∧ ∑ i : ι, x i ≤ β :=
  Iff.rfl

@[simp]
lemma simplexScale_neg_sum (x : EuclideanSpace ℝ ι) :
    simplexScale (-x) (∑ i : ι, x i) = 0 := by
  simp [simplexScale, Finset.sum_neg_distrib]

/-- Coordinatewise characterization `C(0, 1) = {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1}`. -/
theorem mem_stdCornerSimplex_iff [DecidableEq ι] {y : EuclideanSpace ℝ ι} :
    y ∈ stdCornerSimplex ι ↔ (∀ i : ι, 0 ≤ y i) ∧ ∑ i : ι, y i ≤ 1 := by
  let S : Set (EuclideanSpace ℝ ι) := {x | (∀ i : ι, 0 ≤ x i) ∧ ∑ i : ι, x i ≤ 1}
  have hS_conv : Convex ℝ S := by
    intro a ha b hb u v hu hv huv
    refine ⟨fun i ↦ add_nonneg (mul_nonneg hu (ha.1 i)) (mul_nonneg hv (hb.1 i)), ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [ha.2, hb.2]
  constructor
  · intro hy
    refine convexHull_min ?_ hS_conv hy
    rintro z (rfl | ⟨i, rfl⟩)
    · exact ⟨fun _ ↦ le_rfl, by simp⟩
    · refine ⟨fun j ↦ ?_, ?_⟩
      · simp [Pi.single_apply]; split_ifs <;> norm_num
      · simp [Pi.single_apply]
  · rintro ⟨hy0, hysum⟩
    let w : Option ι → ℝ
      | none => 1 - ∑ i : ι, y i
      | some i => y i
    let p : Option ι → EuclideanSpace ℝ ι
      | none => 0
      | some i => WithLp.toLp 2 (Pi.single i (1 : ℝ))
    have hw₀ : ∀ v ∈ (Finset.univ : Finset (Option ι)), 0 ≤ w v := by
      rintro (rfl | i) _
      · exact sub_nonneg.mpr hysum
      · exact hy0 i
    have hw₁ : ∑ v : Option ι, w v = 1 := by
      rw [Fintype.sum_option]
      simp [w]
    have hcm : (Finset.univ : Finset (Option ι)).centerMass w p = y := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw₁, Fintype.sum_option]
      simp only [w, p, smul_zero, zero_add]
      ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← hcm]
    refine Finset.centerMass_mem_convexHull (Finset.univ : Finset (Option ι)) hw₀
      (hw₁.symm ▸ zero_lt_one) ?_
    rintro (rfl | i) _
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem 0 ⟨i, rfl⟩

/-- `C(α, β)` is the scaled and translated image `(β + ∑ α) • C(0, 1) - α` whenever
`0 ≤ β + ∑ α`. -/
theorem shiftedSimplex_eq_image_stdCornerSimplex [DecidableEq ι]
    {α : EuclideanSpace ℝ ι} {β : ℝ} (hscale : 0 ≤ simplexScale α β) :
    shiftedSimplex α β =
      (fun y : EuclideanSpace ℝ ι ↦ simplexScale α β • y - α) '' stdCornerSimplex ι := by
  ext x
  constructor
  · intro hx
    by_cases h0 : simplexScale α β = 0
    · refine ⟨0, (mem_stdCornerSimplex_iff).mpr ⟨fun _ ↦ le_rfl, by simp⟩, ?_⟩
      simp only [smul_zero, zero_sub]
      have hx_sum : ∑ i : ι, (x i + α i) = 0 := by
        have h1 : ∀ i, 0 ≤ x i + α i := fun i ↦ by linarith [hx.1 i]
        have h2 : ∑ i : ι, (x i + α i) ≤ 0 := by
          rw [Finset.sum_add_distrib]
          linarith [hx.2, show simplexScale α β = β + ∑ i : ι, α i from rfl]
        exact le_antisymm h2 (Finset.sum_nonneg fun i _ ↦ h1 i)
      ext i
      have hi : x i + α i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by linarith [hx.1 j]).mp hx_sum i
          (Finset.mem_univ i)
      simp only [PiLp.neg_apply]
      linarith
    · have hpos : 0 < simplexScale α β := lt_of_le_of_ne hscale (Ne.symm h0)
      let y : EuclideanSpace ℝ ι := (simplexScale α β)⁻¹ • (x + α)
      refine ⟨y, (mem_stdCornerSimplex_iff).mpr ⟨?_, ?_⟩, ?_⟩
      · intro i
        have hxi : 0 ≤ (x + α) i := by simp only [PiLp.add_apply]; linarith [hx.1 i]
        exact mul_nonneg (inv_nonneg.mpr hscale) hxi
      · simp only [y, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ← Finset.mul_sum,
          Finset.sum_add_distrib]
        rw [← div_eq_inv_mul, div_le_one hpos]
        linarith [hx.2, show simplexScale α β = β + ∑ i : ι, α i from rfl]
      · simp only [y, smul_inv_smul₀ h0, add_sub_cancel_right]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_stdCornerSimplex_iff] at hy
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hmul : 0 ≤ simplexScale α β * y i := mul_nonneg hscale (hy.1 i)
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linarith
    · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      have hmul : simplexScale α β * ∑ i : ι, y i ≤ simplexScale α β * 1 :=
        mul_le_mul_of_nonneg_left hy.2 hscale
      linarith [show simplexScale α β = β + ∑ i : ι, α i from rfl]

/-- `C(α, β)` equals the convex hull of its `Option ι` vertices whenever `0 ≤ β + ∑ α`. -/
theorem shiftedSimplex_eq_convexHull_vertices [DecidableEq ι]
    {α : EuclideanSpace ℝ ι} {β : ℝ} (hscale : 0 ≤ simplexScale α β) :
    shiftedSimplex α β = convexHull ℝ (Set.range (simplexVertex α β)) := by
  let f : EuclideanSpace ℝ ι →ᵃ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun y ↦ simplexScale α β • y - α
      linear := LinearMap.lsmul ℝ (EuclideanSpace ℝ ι) (simplexScale α β)
      map_vadd' := fun a y ↦ by simp [smul_add]; abel }
  have hf_img : f '' insert 0 (Set.range fun i : ι ↦ WithLp.toLp 2 (Pi.single i (1 : ℝ))) =
      Set.range (simplexVertex α β) := by
    ext z
    constructor
    · rintro ⟨y, rfl | ⟨i, rfl⟩, rfl⟩
      · exact ⟨none, by simp [f, simplexVertex]⟩
      · exact ⟨some i, by simp only [f, simplexVertex, AffineMap.coe_mk]; abel⟩
    · rintro ⟨none | i, rfl⟩
      · exact ⟨0, Set.mem_insert 0 _, by simp [f, simplexVertex]⟩
      · exact ⟨WithLp.toLp 2 (Pi.single i (1 : ℝ)), Set.mem_insert_of_mem 0 ⟨i, rfl⟩,
          by simp only [f, simplexVertex, AffineMap.coe_mk]; abel⟩
  have hcoe : (fun y : EuclideanSpace ℝ ι ↦ simplexScale α β • y - α) = ⇑f := rfl
  rw [shiftedSimplex_eq_image_stdCornerSimplex hscale, stdCornerSimplex, hcoe,
    f.image_convexHull, hf_img]

/-- `C(α, β)` is nonempty if and only if `0 ≤ β + ∑ α`. -/
theorem shiftedSimplex_nonempty_iff {α : EuclideanSpace ℝ ι} {β : ℝ} :
    (shiftedSimplex α β).Nonempty ↔ 0 ≤ simplexScale α β := by
  constructor
  · rintro ⟨x, hx⟩
    have hsum : ∑ i : ι, (-α i) ≤ ∑ i : ι, x i := Finset.sum_le_sum fun i _ ↦ hx.1 i
    rw [Finset.sum_neg_distrib] at hsum
    linarith [hx.2, show simplexScale α β = β + ∑ i : ι, α i from rfl]
  · intro h
    refine ⟨-α, fun i ↦ by simp, ?_⟩
    simp only [PiLp.neg_apply, Finset.sum_neg_distrib]
    linarith [show simplexScale α β = β + ∑ i : ι, α i from rfl]

/-- `C(α, β)` is a convex subset of `EuclideanSpace ℝ ι`. -/
theorem convex_shiftedSimplex (α : EuclideanSpace ℝ ι) (β : ℝ) :
    Convex ℝ (shiftedSimplex α β) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left (hx.1 i) ha
    have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hb
    have hcomb : a * (-α i) + b * (-α i) = -α i := by rw [← add_mul, hab, one_mul]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    have hsum : a * ∑ i : ι, x i + b * ∑ i : ι, y i ≤ a * β + b * β :=
      add_le_add (mul_le_mul_of_nonneg_left hx.2 ha) (mul_le_mul_of_nonneg_left hy.2 hb)
    have hβ : a * β + b * β = β := by rw [← add_mul, hab, one_mul]
    linarith

/-- Every shifted-scaled simplex `C(α, β)` is compact. -/
theorem isCompact_shiftedSimplex (α : EuclideanSpace ℝ ι) (β : ℝ) :
    IsCompact (shiftedSimplex α β) := by
  classical
  by_cases h : 0 ≤ simplexScale α β
  · rw [shiftedSimplex_eq_convexHull_vertices h]
    exact (Set.finite_range (simplexVertex α β)).isCompact_convexHull ℝ
  · have hemp : shiftedSimplex α β = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun hne ↦ h (shiftedSimplex_nonempty_iff.mp hne)
    rw [hemp]
    exact isCompact_empty

/-- Each simplex vertex `(α, β) ↦ simplexVertex α β v` is affine in `(α, β)`. -/
def simplexVertexAffine [DecidableEq ι] (v : Option ι) :
    (EuclideanSpace ℝ ι × ℝ) →ᵃ[ℝ] EuclideanSpace ℝ ι where
  toFun p := simplexVertex p.1 p.2 v
  linear :=
    { toFun := fun p ↦ simplexVertex p.1 p.2 v
      map_add' := fun a b ↦ by
        cases v with
        | none => simp only [simplexVertex, Prod.fst_add]; abel
        | some i =>
          ext j
          simp only [simplexVertex, simplexScale, Prod.fst_add, Prod.snd_add, PiLp.add_apply,
            PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Pi.single_apply, Finset.sum_add_distrib]
          split_ifs <;> ring
      map_smul' := fun r a ↦ by
        cases v with
        | none => simp [simplexVertex]
        | some i =>
          ext j
          simp only [RingHom.id_apply, simplexVertex, simplexScale, PiLp.add_apply, PiLp.neg_apply,
            PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
          have h1 : ∀ x, (r • a).1 x = r * a.1 x := fun _ ↦ rfl
          have h2 : (r • a).2 = r * a.2 := rfl
          simp_rw [h1, h2, ← Finset.mul_sum]
          split_ifs <;> ring }
  map_vadd' := fun p a ↦ by
    cases v with
    | none =>
      simp only [simplexVertex, vadd_eq_add, Prod.fst_add, LinearMap.coe_mk, AddHom.coe_mk]
      abel
    | some i =>
      ext j
      simp only [simplexVertex, simplexScale, vadd_eq_add, Prod.fst_add, Prod.snd_add,
        LinearMap.coe_mk, AddHom.coe_mk, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
        smul_eq_mul, Pi.single_apply, Finset.sum_add_distrib]
      split_ifs <;> ring

@[simp]
lemma simplexVertexAffine_apply [DecidableEq ι] (v : Option ι) (p : EuclideanSpace ℝ ι × ℝ) :
    simplexVertexAffine v p = simplexVertex p.1 p.2 v := rfl

/-- A convex function `f` is bounded above by `M` on `C(α, β)` iff it is bounded above by `M` at
every vertex `simplexVertex α β v` (when `0 ≤ β + ∑ α`). -/
theorem convexOn_le_of_vertices [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : EuclideanSpace ℝ ι} {β M : ℝ}
    (hscale : 0 ≤ simplexScale α β) :
    (∀ x ∈ shiftedSimplex α β, f x ≤ M) ↔ ∀ v : Option ι, f (simplexVertex α β v) ≤ M := by
  rw [shiftedSimplex_eq_convexHull_vertices hscale]
  constructor
  · intro h v
    exact h _ (subset_convexHull ℝ _ ⟨v, rfl⟩)
  · intro h x hx
    obtain ⟨y, ⟨v, rfl⟩, hy⟩ := hf.exists_ge_of_mem_convexHull (Set.subset_univ _) hx
    exact hy.trans (h v)

/-- A concave function `g` is bounded below by `m` on `C(α, β)` iff it is bounded below by `m` at
every vertex `simplexVertex α β v` (when `0 ≤ β + ∑ α`). -/
theorem concaveOn_ge_of_vertices [DecidableEq ι] {g : EuclideanSpace ℝ ι → ℝ}
    (hg : ConcaveOn ℝ Set.univ g) {α : EuclideanSpace ℝ ι} {β m : ℝ}
    (hscale : 0 ≤ simplexScale α β) :
    (∀ x ∈ shiftedSimplex α β, m ≤ g x) ↔ ∀ v : Option ι, m ≤ g (simplexVertex α β v) := by
  have hneg := convexOn_le_of_vertices hg.neg hscale (M := -m)
  simp only [Pi.neg_apply, neg_le_neg_iff] at hneg
  exact hneg

/-- The supremum of a globally convex function `f` over `C(α, β)` equals the finite maximum
`Finset.univ.sup' univ_nonempty (fun v ↦ f (simplexVertex α β v))`. -/
theorem sSup_shiftedSimplex_eq_sup'_vertices [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {α : EuclideanSpace ℝ ι} {β : ℝ}
    (hscale : 0 ≤ simplexScale α β) :
    sSup (f '' shiftedSimplex α β) =
      (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty
        (fun v ↦ f (simplexVertex α β v)) := by
  let sMax := (Finset.univ : Finset (Option ι)).sup' Finset.univ_nonempty
    (fun v ↦ f (simplexVertex α β v))
  refine le_antisymm ?_ ?_
  · refine csSup_le ?_ ?_
    · exact (shiftedSimplex_nonempty_iff.mpr hscale).image f
    · rintro _ ⟨x, hx, rfl⟩
      exact (convexOn_le_of_vertices hf hscale).mpr
        (fun v ↦ Finset.le_sup' (fun v ↦ f (simplexVertex α β v)) (Finset.mem_univ v)) x hx
  · refine Finset.sup'_le _ _ fun v _ ↦ le_csSup ?_ ?_
    · refine ⟨sMax, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (convexOn_le_of_vertices hf hscale).mpr
        (fun u ↦ Finset.le_sup' (fun u ↦ f (simplexVertex α β u)) (Finset.mem_univ u)) x hx
    · refine ⟨simplexVertex α β v, ?_, rfl⟩
      rw [shiftedSimplex_eq_convexHull_vertices hscale]
      exact subset_convexHull ℝ _ ⟨v, rfl⟩

/-- Singleton identity `C(-x, ∑ i, x i) = {x}`. -/
theorem shiftedSimplex_singleton (x : EuclideanSpace ℝ ι) :
    shiftedSimplex (-x) (∑ i : ι, x i) = {x} := by
  ext y
  rw [mem_shiftedSimplex_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hlow, hsum⟩
    have hdiff_nonneg : ∀ i : ι, 0 ≤ y i - x i := fun i ↦ by
      have hi := hlow i
      simp only [PiLp.neg_apply, neg_neg] at hi
      linarith
    have hdiff_nonneg_sum : 0 ≤ ∑ i : ι, (y i - x i) := Finset.sum_nonneg fun i _ ↦ hdiff_nonneg i
    have hdiff_le : ∑ i : ι, (y i - x i) ≤ 0 := by
      rw [Finset.sum_sub_distrib]
      linarith
    have hdiff_sum : ∑ i : ι, (y i - x i) = 0 := le_antisymm hdiff_le hdiff_nonneg_sum
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hdiff_nonneg j).mp hdiff_sum i
      (Finset.mem_univ i)
    linarith
  · rintro rfl
    exact ⟨fun i ↦ by simp, le_rfl⟩

/-- L1 and L2 diameter bound for points inside `C(α, β)`:
`‖x - y‖ ≤ 2 * (β + ∑ i, α i)`. -/
theorem norm_sub_le_of_mem_shiftedSimplex {α : EuclideanSpace ℝ ι} {β : ℝ}
    {x y : EuclideanSpace ℝ ι} (hx : x ∈ shiftedSimplex α β) (hy : y ∈ shiftedSimplex α β) :
    ‖x - y‖ ≤ 2 * simplexScale α β := by
  have hx_l1 : ∑ i : ι, |x i + α i| ≤ simplexScale α β := by
    have h1 : ∀ i, |x i + α i| = x i + α i := fun i ↦ abs_of_nonneg (by linarith [hx.1 i])
    simp_rw [h1, Finset.sum_add_distrib]
    linarith [hx.2, show simplexScale α β = β + ∑ i : ι, α i from rfl]
  have hy_l1 : ∑ i : ι, |y i + α i| ≤ simplexScale α β := by
    have h1 : ∀ i, |y i + α i| = y i + α i := fun i ↦ abs_of_nonneg (by linarith [hy.1 i])
    simp_rw [h1, Finset.sum_add_distrib]
    linarith [hy.2, show simplexScale α β = β + ∑ i : ι, α i from rfl]
  have hscale_nonneg : 0 ≤ simplexScale α β :=
    shiftedSimplex_nonempty_iff.mp ⟨x, hx⟩
  have hl1 : ∑ i : ι, |x i - y i| ≤ 2 * simplexScale α β := by
    calc
      ∑ i : ι, |x i - y i|
        = ∑ i : ι, |(x i + α i) - (y i + α i)| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring_nf
      _ ≤ ∑ i : ι, (|x i + α i| + |y i + α i|) :=
          Finset.sum_le_sum fun i _ ↦ abs_sub _ _
      _ = (∑ i : ι, |x i + α i|) + ∑ i : ι, |y i + α i| := Finset.sum_add_distrib
      _ ≤ 2 * simplexScale α β := by linarith
  have hsq : ‖x - y‖ ^ 2 ≤ (2 * simplexScale α β) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : ι, ‖(x - y) i‖ ^ 2
        = ∑ i : ι, |x i - y i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ (∑ i : ι, |x i - y i|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
      _ ≤ (2 * simplexScale α β) ^ 2 := by
          nlinarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ abs_nonneg (x i - y i)]
  nlinarith [norm_nonneg (x - y), hscale_nonneg]

/-- Diameter of `C(α, β)` is at most `2 * max 0 (β + ∑ i, α i)`. -/
theorem diam_shiftedSimplex_le (α : EuclideanSpace ℝ ι) (β : ℝ) :
    Metric.diam (shiftedSimplex α β) ≤ 2 * max 0 (simplexScale α β) := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
  rw [dist_eq_norm]
  have hscale : 0 ≤ simplexScale α β := shiftedSimplex_nonempty_iff.mp ⟨x, hx⟩
  calc
    ‖x - y‖ ≤ 2 * simplexScale α β := norm_sub_le_of_mem_shiftedSimplex hx hy
    _ ≤ 2 * max 0 (simplexScale α β) := by gcongr; exact le_max_right 0 _

end Simplex

end Papers.arxiv_2605_14846
