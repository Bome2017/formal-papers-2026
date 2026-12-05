module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Yuchen Fang, Sen Na,
   "TR-SSQP: A Trust-Region Method for Constrained Stochastic Optimization under Heavy-Tailed
   Noise", arXiv:2609.30732, https://arxiv.org/abs/2609.30732. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30732.Defs

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Null-Space Step Geometry, Tangential Cauchy Reduction, and Basis Invariance

Null-space orthonormal basis existence and operator-norm bounds, KKT multiplier and
normal–tangential step bounds, Lemma `lemma:Ful_cauchy` (tangential Cauchy-point reduction),
Remark 2 (`eq:constraint_violation`, `eq:Ful_Cauchy_2`), and basis-invariance of the primal Cauchy
tangential step `Z *ᵥ u^{CP}` for `arXiv:2609.30732`.

## Main declarations

* **Null-space basis & step geometry**:
  `Papers.arxiv_2609_30732.exists_isNullSpaceBasis_of_hasGramBounds`,
  `Papers.arxiv_2609_30732.canonicalNullSpaceBasis`,
  `Papers.arxiv_2609_30732.isNullSpaceBasis_canonicalNullSpaceBasis`,
  `Papers.arxiv_2609_30732.optResidual_eq_add_transpose_mul_lagrangianMultiplier`,
  `Papers.arxiv_2609_30732.norm_lagrangianMultiplier_le`,
  `Papers.arxiv_2609_30732.TrSsqpTrajectory.norm_fullStep_le`.
* **Tangential Cauchy reduction (`lemma:Ful_cauchy`)**:
  `Papers.arxiv_2609_30732.tangentialSubQuad_cauchyPoint_le`,
  `Papers.arxiv_2609_30732.isFractionalCauchyDecrease_tangentialCauchyPoint`,
  `Papers.arxiv_2609_30732.tangentialSubQuad_le_of_isFractionalCauchyDecrease`.
* **Remark 2 identities (`eq:constraint_violation`, `eq:Ful_Cauchy_2`)**:
  `Papers.arxiv_2609_30732.norm_add_mulVec_fullStep_sub_norm_eq`,
  `Papers.arxiv_2609_30732.norm_add_mulVec_fullStep_sub_norm_nonpos`,
  `Papers.arxiv_2609_30732.norm_add_mulVec_fullStep_sub_norm_neg`,
  `Papers.arxiv_2609_30732.norm_transpose_mulVec_add_eq_norm_optResidual_add`,
  `Papers.arxiv_2609_30732.tangentialSubQuad_cauchyPoint_le_optResidual`,
  `Papers.arxiv_2609_30732.tangentialSubQuad_cauchyPoint_le_lagrangianGrad`.
* **Basis invariance of primal Cauchy tangential step**:
  `Papers.arxiv_2609_30732.primalTangentialCauchyStep`,
  `Papers.arxiv_2609_30732.mulVec_tangentialCauchyPoint_eq_primalTangentialCauchyStep`.

## Source correspondence

* Section 1 (Notation) & Section 2.1 (`\label{eq:Sto_normal_step}`–`\label{equ:reduction}`):
  null-space basis properties, normal/tangential step bounds, full trial-step trust-region bound.
* Section 2.1 (`\label{lemma:Ful_cauchy}`, Appendix B.1):
  `Papers.arxiv_2609_30732.tangentialSubQuad_cauchyPoint_le`,
  `Papers.arxiv_2609_30732.tangentialSubQuad_le_of_isFractionalCauchyDecrease`.
* Section 2.1, Remark 2:
  `Papers.arxiv_2609_30732.norm_add_mulVec_fullStep_sub_norm_eq`,
  `Papers.arxiv_2609_30732.norm_add_mulVec_fullStep_sub_norm_nonpos`,
  `Papers.arxiv_2609_30732.norm_add_mulVec_fullStep_sub_norm_neg`,
  `Papers.arxiv_2609_30732.norm_transpose_mulVec_add_eq_norm_optResidual_add`,
  `Papers.arxiv_2609_30732.tangentialSubQuad_cauchyPoint_le_optResidual`,
  `Papers.arxiv_2609_30732.tangentialSubQuad_cauchyPoint_le_lagrangianGrad`.

## Formalization Notes

None.
-/

public section

open Finset Matrix MeasureTheory Optimization ProbabilityTheory
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_30732

/-! ### 1. Orthonormal Null-Space Basis Properties and Existence -/

section NullSpaceBasisProps

/-- Null-space condition `G * Z = 0` implied by `Z * Zᵀ = kerProjector G` and `Zᵀ * Z = 1`. -/
theorem IsNullSpaceBasis.mul_self_eq_zero {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) : G * Z = 0 := by
  calc G * Z = G * (Z * (1 : Matrix (Fin (d - m)) (Fin (d - m)) ℝ)) := by rw [Matrix.mul_one]
    _ = G * (Z * (Zᵀ * Z)) := by rw [hZ.transpose_mul_self]
    _ = (G * (Z * Zᵀ)) * Z := by simp only [Matrix.mul_assoc]
    _ = (G * kerProjector G) * Z := by rw [hZ.mul_transpose]
    _ = (0 : Matrix (Fin m) (Fin d) ℝ) * Z := by rw [mul_kerProjector]
    _ = 0 := Matrix.zero_mul Z

/-- Vector null-space invariance `G *ᵥ (Z *ᵥ u) = 0`. -/
theorem IsNullSpaceBasis.mulVec_mulVec_eq_zero {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) (u : Fin (d - m) → ℝ) :
    G *ᵥ (Z *ᵥ u) = 0 := by
  rw [mulVec_mulVec, hZ.mul_self_eq_zero, zero_mulVec]

/-- Projector idempotence on tangential steps: `kerProjector G *ᵥ (Z *ᵥ u) = Z *ᵥ u`. -/
theorem IsNullSpaceBasis.kerProjector_mulVec {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) (u : Fin (d - m) → ℝ) :
    kerProjector G *ᵥ (Z *ᵥ u) = Z *ᵥ u := by
  calc kerProjector G *ᵥ (Z *ᵥ u)
      = (Z * Zᵀ) *ᵥ (Z *ᵥ u) := by rw [hZ.mul_transpose]
    _ = ((Z * Zᵀ) * Z) *ᵥ u := by rw [mulVec_mulVec]
    _ = (Z * (Zᵀ * Z)) *ᵥ u := by rw [Matrix.mul_assoc]
    _ = Z *ᵥ u := by rw [hZ.transpose_mul_self, Matrix.mul_one]

/-- `Z.toEuclideanLin` is an isometric embedding: `‖WithLp.toLp 2 (Z *ᵥ u.ofLp)‖ = ‖u‖`. -/
theorem IsNullSpaceBasis.norm_mulVec_toLp {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (u : EuclideanSpace ℝ (Fin (d - m))) :
    ‖(WithLp.toLp 2 (Z *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin d))‖ = ‖u‖ := by
  have hsq : ‖(WithLp.toLp 2 (Z *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin d))‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change ∑ i : Fin d, ‖(Z *ᵥ u.ofLp) i‖ ^ 2 = ∑ i : Fin (d - m), ‖u.ofLp i‖ ^ 2
    have hl : ∑ i : Fin d, ‖(Z *ᵥ u.ofLp) i‖ ^ 2 = (Z *ᵥ u.ofLp) ⬝ᵥ (Z *ᵥ u.ofLp) := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    have hr : ∑ i : Fin (d - m), ‖u.ofLp i‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
      simp [dotProduct, Real.norm_eq_abs, sq]
    rw [hl, hr, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hZ.transpose_mul_self,
      one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Euclidean operator norm of `Z` is at most `1`. -/
theorem IsNullSpaceBasis.l2_opNorm_le_one {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) : ‖Z‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  change ‖(WithLp.toLp 2 (Z *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin d))‖ ≤ 1 * ‖u‖
  rw [hZ.norm_mulVec_toLp, one_mul]

/-- Euclidean operator norm of `Zᵀ` is at most `1`. -/
theorem IsNullSpaceBasis.l2_opNorm_transpose_le_one {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z) : ‖Zᵀ‖ ≤ 1 := by
  calc ‖Zᵀ‖ = ‖Zᴴ‖ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    _ = ‖Z‖ := Matrix.l2_opNorm_conjTranspose Z
    _ ≤ 1 := hZ.l2_opNorm_le_one

/-- Equality of projected norms `‖Zᵀ g‖ = ‖kerProjector G g‖`. -/
theorem IsNullSpaceBasis.norm_transpose_mulVec_toLp {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (g : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (Zᵀ *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin (d - m)))‖ =
      ‖(WithLp.toLp 2 (kerProjector G *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin d))‖ := by
  have h1 : WithLp.toLp 2 (kerProjector G *ᵥ g.ofLp) =
      (WithLp.toLp 2 (Z *ᵥ ((WithLp.toLp 2 (Zᵀ *ᵥ g.ofLp) :
        EuclideanSpace ℝ (Fin (d - m))).ofLp)) : EuclideanSpace ℝ (Fin d)) := by
    apply WithLp.ofLp_injective 2
    change kerProjector G *ᵥ g.ofLp = Z *ᵥ (Zᵀ *ᵥ g.ofLp)
    rw [mulVec_mulVec, hZ.mul_transpose]
  rw [h1, hZ.norm_mulVec_toLp]

/-- Under `HasGramBounds G κ₁ κ₂`, the nullity of `G.toEuclideanLin` equals `d - m` (and
`m ≤ d`). -/
theorem finrank_ker_eq_sub_of_hasGramBounds {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {κ₁ κ₂ : ℝ} (hG : HasGramBounds G κ₁ κ₂) :
    m ≤ d ∧ Module.finrank ℝ (LinearMap.ker G.toEuclideanLin) = d - m := by
  have hsurj_mv : Function.Surjective G.mulVec :=
    (injective_transpose_mulVec_iff_surjective_mulVec G).mp
      (injective_transpose_mulVec_of_hasGramBounds hG)
  have hsurj : Function.Surjective G.toEuclideanLin := fun y ↦ by
    obtain ⟨x, hx⟩ := hsurj_mv y.ofLp
    refine ⟨WithLp.toLp 2 x, WithLp.ofLp_injective 2 ?_⟩
    exact hx
  have hrange : LinearMap.range G.toEuclideanLin = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrn := LinearMap.finrank_range_add_finrank_ker G.toEuclideanLin
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hrn
  omega

/-- Canonical orthonormal null-space basis matrix `Z ∈ ℝ^{d × (d - m)}` of `ker(G)`. Equals `0`
if `finrank (ker G) ≠ d - m`. -/
noncomputable def canonicalNullSpaceBasis {d m : ℕ} (G : Matrix (Fin m) (Fin d) ℝ) :
    Matrix (Fin d) (Fin (d - m)) ℝ :=
  if h : Module.finrank ℝ (LinearMap.ker G.toEuclideanLin) = d - m then
    let b := (stdOrthonormalBasis ℝ (LinearMap.ker G.toEuclideanLin)).reindex
      (Fin.castOrderIso h).toEquiv
    Matrix.of fun i l ↦ (b l : EuclideanSpace ℝ (Fin d)).ofLp i
  else 0

/-- Under `HasGramBounds G κ₁ κ₂`, `canonicalNullSpaceBasis G` satisfies `IsNullSpaceBasis G`. -/
theorem isNullSpaceBasis_canonicalNullSpaceBasis {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {κ₁ κ₂ : ℝ} (hG : HasGramBounds G κ₁ κ₂) :
    IsNullSpaceBasis G (canonicalNullSpaceBasis G) := by
  classical
  have hker := (finrank_ker_eq_sub_of_hasGramBounds hG).2
  dsimp only [canonicalNullSpaceBasis]
  split_ifs with h
  · let b : OrthonormalBasis (Fin (d - m)) ℝ (LinearMap.ker G.toEuclideanLin) :=
      (stdOrthonormalBasis ℝ (LinearMap.ker G.toEuclideanLin)).reindex
        (Fin.castOrderIso h).toEquiv
    rw [isNullSpaceBasis_iff]
    refine ⟨?_, ?_⟩
    · ext l₁ l₂
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      have hinner :
          ∑ k : Fin d, (b l₁ : EuclideanSpace ℝ (Fin d)).ofLp k *
              (b l₂ : EuclideanSpace ℝ (Fin d)).ofLp k =
            ⟪(b l₁ : EuclideanSpace ℝ (Fin d)), (b l₂ : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; rfl
      rw [hinner]
      change ⟪b l₁, b l₂⟫_ℝ = if l₁ = l₂ then 1 else 0
      exact orthonormal_iff_ite.mp b.orthonormal l₁ l₂
    · rw [kerProjector_eq_sum_of_orthonormalBasis G b]
      ext i j
      rw [Matrix.mul_apply, Matrix.sum_apply]
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      rfl
  · exact absurd hker h

/-- Existence of an orthonormal null-space basis `Z : Matrix (Fin d) (Fin (d - m)) ℝ` whenever
`HasGramBounds G κ₁ κ₂` holds. -/
theorem exists_isNullSpaceBasis_of_hasGramBounds {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {κ₁ κ₂ : ℝ} (hG : HasGramBounds G κ₁ κ₂) :
    ∃ Z : Matrix (Fin d) (Fin (d - m)) ℝ, IsNullSpaceBasis G Z :=
  ⟨canonicalNullSpaceBasis G, isNullSpaceBasis_canonicalNullSpaceBasis hG⟩

end NullSpaceBasisProps

/-! ### 2. KKT Residual, Multiplier, and Normal–Tangential Step Bounds -/

section StepBounds

/-- Exact identification `optResidual G g = g + Gᵀ λ` when `Gᵀ.mulVec` is injective. -/
theorem optResidual_eq_add_transpose_mul_lagrangianMultiplier {d m : ℕ}
    {G : Matrix (Fin m) (Fin d) ℝ} (hG : Function.Injective Gᵀ.mulVec)
    (g : EuclideanSpace ℝ (Fin d)) :
    optResidual G g =
      g + WithLp.toLp 2 (Gᵀ *ᵥ (lagrangianMultiplier G g).ofLp) := by
  apply WithLp.ofLp_injective 2
  rw [optResidual_def, lagrangianMultiplier_def,
    kerProjector_eq_one_sub_transpose_mul_inv_mul hG]
  simp only [WithLp.ofLp_add, sub_mulVec, one_mulVec, Matrix.mul_assoc, mulVec_neg]
  rw [← mulVec_mulVec, sub_eq_add_neg]

/-- Norm bound `‖lagrangianMultiplier G g‖ ≤ (Real.sqrt κ₁)⁻¹ * ‖g‖` under `HasGramBounds`. -/
theorem norm_lagrangianMultiplier_le {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {κ₁ κ₂ : ℝ} (hG : HasGramBounds G κ₁ κ₂) (g : EuclideanSpace ℝ (Fin d)) :
    ‖lagrangianMultiplier G g‖ ≤ (Real.sqrt κ₁)⁻¹ * ‖g‖ := by
  have hgt_le : ‖Gᵀ * (G * Gᵀ)⁻¹‖ ≤ (Real.sqrt κ₁)⁻¹ := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg κ₁)) fun c ↦ ?_
    exact norm_transpose_mul_inv_mul_toLp_le hG c
  have hadj : ‖(G * Gᵀ)⁻¹ * G‖ ≤ (Real.sqrt κ₁)⁻¹ := by
    have htr : ((G * Gᵀ)⁻¹ * G)ᵀ = Gᵀ * (G * Gᵀ)⁻¹ := by
      have hsym : ((G * Gᵀ)⁻¹).IsSymm := by
        have hpd :=
          posDef_mul_transpose_of_injective (injective_transpose_mulVec_of_hasGramBounds hG)
        exact Matrix.isHermitian_iff_isSymm.mp hpd.inv.isHermitian
      rw [Matrix.transpose_mul, hsym.eq]
    rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, htr]
    exact hgt_le
  have hmv : ‖(WithLp.toLp 2 (((G * Gᵀ)⁻¹ * G) *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin m))‖ ≤
      ‖(G * Gᵀ)⁻¹ * G‖ * ‖g‖ :=
    Matrix.l2_opNorm_mulVec ((G * Gᵀ)⁻¹ * G) g
  have hneg : ‖lagrangianMultiplier G g‖ =
      ‖(WithLp.toLp 2 (((G * Gᵀ)⁻¹ * G) *ᵥ g.ofLp) : EuclideanSpace ℝ (Fin m))‖ := by
    rw [lagrangianMultiplier_def]
    have h0 : (WithLp.toLp 2 (-(((G * Gᵀ)⁻¹ * G) *ᵥ g.ofLp)) : EuclideanSpace ℝ (Fin m)) =
        -(WithLp.toLp 2 (((G * Gᵀ)⁻¹ * G) *ᵥ g.ofLp)) := rfl
    rw [h0, norm_neg]
  rw [hneg]
  exact hmv.trans (mul_le_mul_of_nonneg_right hadj (norm_nonneg g))

/-- Triangle upper bound `‖kktVector r c‖ ≤ ‖r‖ + ‖c‖`. -/
theorem norm_kktVector_le_add {d m : ℕ} (r : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin m)) :
    ‖kktVector r c‖ ≤ ‖r‖ + ‖c‖ := by
  rw [kktVector_def, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  rw [Real.sqrt_le_iff]
  refine ⟨add_nonneg (norm_nonneg r) (norm_nonneg c), ?_⟩
  nlinarith [norm_nonneg r, norm_nonneg c]

/-- Lower bound `max ‖r‖ ‖c‖ ≤ ‖kktVector r c‖`. -/
theorem max_norm_le_norm_kktVector {d m : ℕ} (r : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin m)) :
    max ‖r‖ ‖c‖ ≤ ‖kktVector r c‖ := by
  rw [kktVector_def, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  exact max_le (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖c‖]))
    (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg ‖r‖]))

/-- Equivalence bound `‖r‖ + ‖c‖ ≤ √2 * ‖kktVector r c‖`. -/
theorem add_norm_le_sqrt_two_mul_norm_kktVector {d m : ℕ} (r : EuclideanSpace ℝ (Fin d))
    (c : EuclideanSpace ℝ (Fin m)) :
    ‖r‖ + ‖c‖ ≤ Real.sqrt 2 * ‖kktVector r c‖ := by
  rw [kktVector_def, WithLp.prod_norm_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  have hsq : (‖r‖ + ‖c‖) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (‖r‖ ^ 2 + ‖c‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖r‖ - ‖c‖)]
  exact (sq_le_sq₀ (add_nonneg (norm_nonneg r) (norm_nonneg c)) (by positivity)).mp hsq

/-- Relaxation factor lies in `(0, 1]` whenever `0 < θ` and `0 < Δ`. -/
theorem relaxationFactor_pos_and_le_one {d : ℕ} {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 < relaxationFactor θ Δ v ∧ relaxationFactor θ Δ v ≤ 1 := by
  rw [relaxationFactor_def]
  split_ifs with hv
  · exact ⟨zero_lt_one, le_rfl⟩
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    exact ⟨lt_min (div_pos (mul_pos hθ hΔ) hv_pos) zero_lt_one, min_le_right _ _⟩

/-- Normal step norm bound `‖normalStep θ Δ G c‖ ≤ θ * Δ` whenever `0 < θ` and `0 < Δ`. -/
theorem norm_normalStep_le {d m : ℕ} {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ)
    (G : Matrix (Fin m) (Fin d) ℝ) (c_x : EuclideanSpace ℝ (Fin m)) :
    ‖normalStep θ Δ G c_x‖ ≤ θ * Δ := by
  rw [normalStep_def, norm_smul,
    Real.norm_of_nonneg (relaxationFactor_pos_and_le_one hθ hΔ _).1.le, relaxationFactor_def]
  split_ifs with hv
  · rw [hv, norm_zero, mul_zero]; positivity
  · have hv_pos : 0 < ‖minNormNormalDir G c_x‖ := norm_pos_iff.mpr hv
    calc min (θ * Δ / ‖minNormNormalDir G c_x‖) 1 * ‖minNormNormalDir G c_x‖
        ≤ (θ * Δ / ‖minNormNormalDir G c_x‖) * ‖minNormNormalDir G c_x‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hv_pos.le
      _ = θ * Δ := div_mul_cancel₀ _ hv_pos.ne'

/-- When `Gᵀ.mulVec` is injective, `G *ᵥ (minNormNormalDir G c).ofLp = -c.ofLp`. -/
theorem mulVec_minNormNormalDir {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (c_x : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (G *ᵥ (minNormNormalDir G c_x).ofLp) = -c_x := by
  apply WithLp.ofLp_injective 2
  rw [minNormNormalDir_def, WithLp.ofLp_toLp, mulVec_neg, mulVec_mulVec,
    mul_rightInverse_eq_one hG, one_mulVec]
  rfl

/-- Under injectivity of `Gᵀ`, `minNormNormalDir G c = 0 ↔ c = 0`. -/
theorem minNormNormalDir_eq_zero_iff {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (c_x : EuclideanSpace ℝ (Fin m)) :
    minNormNormalDir G c_x = 0 ↔ c_x = 0 := by
  constructor
  · intro hv
    have h1 := mulVec_minNormNormalDir hG c_x
    rw [hv, WithLp.ofLp_zero, mulVec_zero] at h1
    change (0 : EuclideanSpace ℝ (Fin m)) = -c_x at h1
    exact neg_eq_zero.mp h1.symm
  · intro hc
    rw [minNormNormalDir_def, hc, WithLp.ofLp_zero, mulVec_zero, neg_zero]
    rfl

/-- Right-hand side linearized update identity: `G (normalStep θ Δ G c) = -γ c`. -/
theorem mulVec_normalStep {d m : ℕ} (θ Δ : ℝ) {G : Matrix (Fin m) (Fin d) ℝ}
    (hG : Function.Injective Gᵀ.mulVec) (c_x : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (G *ᵥ (normalStep θ Δ G c_x).ofLp) =
      -(relaxationFactor θ Δ (minNormNormalDir G c_x)) • c_x := by
  apply WithLp.ofLp_injective 2
  rw [normalStep_def, WithLp.ofLp_smul, mulVec_smul,
    show G *ᵥ (minNormNormalDir G c_x).ofLp =
      (WithLp.toLp 2 (G *ᵥ (minNormNormalDir G c_x).ofLp) : EuclideanSpace ℝ (Fin m)).ofLp
      from rfl,
    mulVec_minNormNormalDir hG c_x, WithLp.ofLp_neg, smul_neg, neg_smul]
  rfl

/-- Bounds `√(1 - θ^2) * Δ ≤ tangentialRadius Δ (normalStep θ Δ G c) ≤ Δ` whenever `0 < θ < 1`
and `0 < Δ`. -/
theorem tangentialRadius_bounds {d m : ℕ} {θ Δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hΔ : 0 < Δ) (G : Matrix (Fin m) (Fin d) ℝ) (c_x : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt (1 - θ ^ 2) * Δ ≤ tangentialRadius Δ (normalStep θ Δ G c_x) ∧
      tangentialRadius Δ (normalStep θ Δ G c_x) ≤ Δ := by
  have hw := norm_normalStep_le hθ0 hΔ G c_x
  rw [tangentialRadius_def]
  constructor
  · have h1 : (1 - θ ^ 2) * Δ ^ 2 ≤ Δ ^ 2 - ‖normalStep θ Δ G c_x‖ ^ 2 := by
      have hw_sq : ‖normalStep θ Δ G c_x‖ ^ 2 ≤ (θ * Δ) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hw
      nlinarith
    have hsqrt := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul (by nlinarith : 0 ≤ 1 - θ ^ 2), Real.sqrt_sq hΔ.le] at hsqrt
  · exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖normalStep θ Δ G c_x‖])).trans_eq
      (Real.sqrt_sq hΔ.le)

/-- Trust-region step norm bound `‖Δ̄x_k‖ ≤ Δ_k` along any `TrSsqpTrajectory`. -/
theorem TrSsqpTrajectory.norm_fullStep_le {d m : ℕ} {Ξ : Type*} [MeasurableSpace Ξ]
    {prob : EqualityConstrainedStochOpt d m Ξ} {sched : TrSsqpSchedule}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ}
    (traj : TrSsqpTrajectory prob sched Ω μ ℱ) (k : ℕ) (ω : Ω) :
    ‖traj.fullStep k ω‖ ≤ scheduleRadius sched.Δ₀ sched.a₁ k := by
  let G := jacobianMatrix prob.c (traj.x k ω)
  let w := normalStep sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k) G (prob.c (traj.x k ω))
  let t : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (traj.Z k ω *ᵥ (traj.u k ω).ofLp)
  have ht_orth : ⟪w, t⟫_ℝ = 0 := by
    have hZ := traj.isNullSpaceBasis_Z k ω
    have hw_eq : w =
        relaxationFactor sched.θ (scheduleRadius sched.Δ₀ sched.a₁ k)
          (minNormNormalDir G (prob.c (traj.x k ω))) •
          minNormNormalDir G (prob.c (traj.x k ω)) := normalStep_def _ _ _ _
    rw [hw_eq, minNormNormalDir_def, real_inner_smul_left]
    have hi : ⟪(WithLp.toLp 2 (-((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ (prob.c (traj.x k ω)).ofLp)) :
        EuclideanSpace ℝ (Fin d)), t⟫_ℝ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
      change (-((Gᵀ * (G * Gᵀ)⁻¹) *ᵥ (prob.c (traj.x k ω)).ofLp)) ⬝ᵥ
          (traj.Z k ω *ᵥ (traj.u k ω).ofLp) = 0
      rw [neg_dotProduct, ← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec,
        hZ.mulVec_mulVec_eq_zero, dotProduct_zero, neg_zero]
    rw [hi, mul_zero]
  have hnorm_sq : ‖traj.fullStep k ω‖ ^ 2 ≤ scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 := by
    have hpyth : ‖w + t‖ ^ 2 = ‖w‖ ^ 2 + ‖t‖ ^ 2 := by
      rw [norm_add_sq_real, ht_orth, mul_zero, add_zero]
    have ht_norm : ‖t‖ = ‖traj.u k ω‖ := (traj.isNullSpaceBasis_Z k ω).norm_mulVec_toLp _
    have hu_le : ‖traj.u k ω‖ ≤ tangentialRadius (scheduleRadius sched.Δ₀ sched.a₁ k) w :=
      ((isFractionalCauchyDecrease_iff).mp (traj.isFractionalCauchyDecrease_u k ω)).1
    have hw_le : ‖w‖ ≤ scheduleRadius sched.Δ₀ sched.a₁ k := by
      have h1 := norm_normalStep_le sched.hθ_pos
        (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k) G (prob.c (traj.x k ω))
      nlinarith [sched.hθ_lt, scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k]
    have hrad_nn : 0 ≤ scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 - ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w]
    have hu_sq : ‖traj.u k ω‖ ^ 2 ≤ scheduleRadius sched.Δ₀ sched.a₁ k ^ 2 - ‖w‖ ^ 2 := by
      rw [tangentialRadius_def] at hu_le
      have hsq := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hu_le
      rwa [Real.sq_sqrt hrad_nn] at hsq
    rw [traj.fullStep_def]
    change ‖w + t‖ ^ 2 ≤ _
    rw [hpyth, ht_norm]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (scheduleRadius_pos sched.hΔ₀_pos sched.a₁ k).le).mp hnorm_sq

end StepBounds

/-! ### 3. Tangential Cauchy Reduction (`lemma:Ful_cauchy`) and Remark 2 -/

section TangentialCauchyAndRemark2

private lemma l2_opNorm_transpose_mul_mul_le {d m : ℕ} {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (B : Matrix (Fin d) (Fin d) ℝ) :
    ‖(Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap‖ ≤ ‖B‖ := by
  have hop : ‖(Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap‖ = ‖Zᵀ * B * Z‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hop]
  calc ‖Zᵀ * B * Z‖ ≤ ‖Zᵀ * B‖ * ‖Z‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖Zᵀ‖ * ‖B‖) * ‖Z‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg Z)
    _ ≤ (1 * ‖B‖) * 1 := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hZ.l2_opNorm_transpose_le_one
          (norm_nonneg B)) hZ.l2_opNorm_le_one (norm_nonneg Z) (by positivity)
    _ = ‖B‖ := by ring

/-- **Tangential Cauchy-point reduction bound**: for any `0 ≤ Δt`,
any orthonormal null-space basis `Z` of `ker(G)`, and any `B ∈ ℝ^{d × d}`,
`tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) - tangentialSubQuad g B Z w 0 ≤
-‖Zᵀ (g + B w)‖ * Δt + (1 / 2) * ‖B‖ * Δt ^ 2`. -/
theorem tangentialSubQuad_cauchyPoint_le {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (w : EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) -
        tangentialSubQuad g B Z w 0 ≤
      -‖(WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp) :
          EuclideanSpace ℝ (Fin (d - m)))‖ * Δt +
        (1 / 2 : ℝ) * ‖B‖ * Δt ^ 2 := by
  let gT : EuclideanSpace ℝ (Fin (d - m)) :=
    WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)
  let H : EuclideanSpace ℝ (Fin (d - m)) →L[ℝ] EuclideanSpace ℝ (Fin (d - m)) :=
    (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap
  have hcp := Optimization.isCauchyDecrease_cauchyPoint H gT hΔt
  have hbase :=
    Optimization.quadraticModel_le_neg_norm_mul_add_half_opNorm_of_isCauchyDecrease hΔt hcp
  rw [tangentialSubQuad_zero, sub_zero, tangentialSubQuad_def, tangentialCauchyPoint_def]
  have hH_le : ‖H‖ ≤ ‖B‖ := l2_opNorm_transpose_mul_mul_le hZ B
  have hquad : (1 / 2 : ℝ) * ‖H‖ * Δt ^ 2 ≤ (1 / 2 : ℝ) * ‖B‖ * Δt ^ 2 := by gcongr
  exact hbase.trans (by linarith)

/-- `tangentialCauchyPoint` satisfies `IsFractionalCauchyDecrease η` for every `η ≤ 1` and
`0 ≤ Δt`. -/
theorem isFractionalCauchyDecrease_tangentialCauchyPoint {d m : ℕ} {η : ℝ} (hη : η ≤ 1)
    (g : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ)
    (Z : Matrix (Fin d) (Fin (d - m)) ℝ) (w : EuclideanSpace ℝ (Fin d))
    {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    IsFractionalCauchyDecrease η g B Z w Δt (tangentialCauchyPoint g B Z w Δt) := by
  let gT : EuclideanSpace ℝ (Fin (d - m)) :=
    WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)
  let H : EuclideanSpace ℝ (Fin (d - m)) →L[ℝ] EuclideanSpace ℝ (Fin (d - m)) :=
    (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap
  have hcp := Optimization.isCauchyDecrease_cauchyPoint H gT hΔt
  rw [isFractionalCauchyDecrease_iff, tangentialCauchyPoint_def, tangentialSubQuad_def]
  refine ⟨hcp.norm_le, ?_⟩
  have hnonpos : Optimization.quadraticModel 0 gT H 0 (Optimization.cauchyPoint H gT Δt) ≤ 0 :=
    hcp.nonpos
  nlinarith

/-- **Fractional Cauchy decrease bound**: if `0 ≤ η`, `0 ≤ Δt`, `IsNullSpaceBasis G Z`, and
`IsFractionalCauchyDecrease η g B Z w Δt u`, then
`tangentialSubQuad g B Z w u - tangentialSubQuad g B Z w 0 ≤
η * (-‖Zᵀ (g + B w)‖ * Δt + (1 / 2) * ‖B‖ * Δt ^ 2)`. -/
theorem tangentialSubQuad_le_of_isFractionalCauchyDecrease {d m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (g : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin m) (Fin d) ℝ} {Z : Matrix (Fin d) (Fin (d - m)) ℝ}
    (hZ : IsNullSpaceBasis G Z) (w : EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : 0 ≤ Δt)
    {u : EuclideanSpace ℝ (Fin (d - m))} (hu : IsFractionalCauchyDecrease η g B Z w Δt u) :
    tangentialSubQuad g B Z w u - tangentialSubQuad g B Z w 0 ≤
      η * (-‖(WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp) :
          EuclideanSpace ℝ (Fin (d - m)))‖ * Δt +
        (1 / 2 : ℝ) * ‖B‖ * Δt ^ 2) := by
  have hred := ((isFractionalCauchyDecrease_iff).mp hu).2
  rw [tangentialSubQuad_zero, sub_zero]
  have hcp := tangentialSubQuad_cauchyPoint_le g B hZ w hΔt
  rw [tangentialSubQuad_zero, sub_zero] at hcp
  exact hred.trans (mul_le_mul_of_nonneg_left hcp hη)

/-- **Linearized constraint reduction identity**: for `θ > 0`, `Δ > 0`,
`Gᵀ.mulVec` injective, `IsNullSpaceBasis G Z`, and `Δx = normalStep θ Δ G c + Z u`,
`‖c + G Δx‖ - ‖c‖ = -relaxationFactor θ Δ (minNormNormalDir G c) * ‖c‖`. -/
theorem norm_add_mulVec_fullStep_sub_norm_eq {d m : ℕ} {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ)
    {G : Matrix (Fin m) (Fin d) ℝ} (hG : Function.Injective Gᵀ.mulVec)
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (c_x : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin (d - m))) :
    let Δx : EuclideanSpace ℝ (Fin d) :=
      normalStep θ Δ G c_x + WithLp.toLp 2 (Z *ᵥ u.ofLp)
    ‖c_x + WithLp.toLp 2 (G *ᵥ Δx.ofLp)‖ - ‖c_x‖ =
      -relaxationFactor θ Δ (minNormNormalDir G c_x) * ‖c_x‖ := by
  intro Δx
  set γ : ℝ := relaxationFactor θ Δ (minNormNormalDir G c_x)
  have hγ_le : γ ≤ 1 := (relaxationFactor_pos_and_le_one hθ hΔ (minNormNormalDir G c_x)).2
  have hGΔx : WithLp.toLp 2 (G *ᵥ Δx.ofLp) = -γ • c_x := by
    apply WithLp.ofLp_injective 2
    dsimp only [Δx]
    rw [WithLp.ofLp_add, mulVec_add, hZ.mulVec_mulVec_eq_zero, add_zero]
    exact congrArg WithLp.ofLp (mulVec_normalStep θ Δ hG c_x)
  have hsum : c_x + WithLp.toLp 2 (G *ᵥ Δx.ofLp) = (1 - γ) • c_x := by
    rw [hGΔx, sub_smul, one_smul, neg_smul, sub_eq_add_neg]
  rw [hsum, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hγ_le)]
  ring

/-- Nonpositivity of linearized constraint reduction:
`‖c + G (normalStep θ Δ G c + Z u)‖ - ‖c‖ ≤ 0`. -/
theorem norm_add_mulVec_fullStep_sub_norm_nonpos {d m : ℕ} {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ)
    {G : Matrix (Fin m) (Fin d) ℝ} (hG : Function.Injective Gᵀ.mulVec)
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (c_x : EuclideanSpace ℝ (Fin m)) (u : EuclideanSpace ℝ (Fin (d - m))) :
    ‖c_x + WithLp.toLp 2
        (G *ᵥ (normalStep θ Δ G c_x + WithLp.toLp 2 (Z *ᵥ u.ofLp)).ofLp)‖ -
      ‖c_x‖ ≤ 0 := by
  rw [norm_add_mulVec_fullStep_sub_norm_eq hθ hΔ hG hZ c_x u]
  have hγ_pos := (relaxationFactor_pos_and_le_one hθ hΔ (minNormNormalDir G c_x)).1
  nlinarith [norm_nonneg c_x]

/-- Strict decrease of linearized constraint violation whenever `c ≠ 0`:
`‖c + G (normalStep θ Δ G c + Z u)‖ - ‖c‖ < 0`. -/
theorem norm_add_mulVec_fullStep_sub_norm_neg {d m : ℕ} {θ Δ : ℝ} (hθ : 0 < θ) (hΔ : 0 < Δ)
    {G : Matrix (Fin m) (Fin d) ℝ} (hG : Function.Injective Gᵀ.mulVec)
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    {c_x : EuclideanSpace ℝ (Fin m)} (hc : c_x ≠ 0) (u : EuclideanSpace ℝ (Fin (d - m))) :
    ‖c_x + WithLp.toLp 2
        (G *ᵥ (normalStep θ Δ G c_x + WithLp.toLp 2 (Z *ᵥ u.ofLp)).ofLp)‖ -
      ‖c_x‖ < 0 := by
  rw [norm_add_mulVec_fullStep_sub_norm_eq hθ hΔ hG hZ c_x u]
  have hγ_pos := (relaxationFactor_pos_and_le_one hθ hΔ (minNormNormalDir G c_x)).1
  have hc_pos : 0 < ‖c_x‖ := norm_pos_iff.mpr hc
  nlinarith

/-- Norm equivalence `‖Zᵀ (g + B w)‖ = ‖optResidual G g + P (B w)‖` for any
`IsNullSpaceBasis G Z`. -/
theorem norm_transpose_mulVec_add_eq_norm_optResidual_add {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin m) (Fin d) ℝ} {Z : Matrix (Fin d) (Fin (d - m)) ℝ}
    (hZ : IsNullSpaceBasis G Z) (w : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (Zᵀ *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp) :
        EuclideanSpace ℝ (Fin (d - m)))‖ =
      ‖optResidual G g + WithLp.toLp 2 (kerProjector G *ᵥ (B *ᵥ w.ofLp))‖ := by
  rw [hZ.norm_transpose_mulVec_toLp (g + WithLp.toLp 2 (B *ᵥ w.ofLp))]
  congr 1
  apply WithLp.ofLp_injective 2
  rw [optResidual_def, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_toLp, WithLp.ofLp_toLp,
    WithLp.ofLp_add, WithLp.ofLp_toLp, mulVec_add]

/-- **Projected Cauchy-point reduction bound (`optResidual` form)**:
`tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) - tangentialSubQuad g B Z w 0 ≤
-‖optResidual G g + P (B w)‖ * Δt + (1 / 2) * ‖B‖ * Δt ^ 2`. -/
theorem tangentialSubQuad_cauchyPoint_le_optResidual {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin m) (Fin d) ℝ}
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (w : EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) -
        tangentialSubQuad g B Z w 0 ≤
      -‖optResidual G g + WithLp.toLp 2 (kerProjector G *ᵥ (B *ᵥ w.ofLp))‖ * Δt +
        (1 / 2 : ℝ) * ‖B‖ * Δt ^ 2 := by
  rw [← norm_transpose_mulVec_add_eq_norm_optResidual_add g B hZ w]
  exact tangentialSubQuad_cauchyPoint_le g B hZ w hΔt

/-- **Projected Cauchy-point reduction bound (Lagrangian gradient form)**:
when `Gᵀ.mulVec` is injective (`∇_x ℒ = g + Gᵀ λ`),
`tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) - tangentialSubQuad g B Z w 0 ≤
-‖(g + Gᵀ (lagrangianMultiplier G g)) + P (B w)‖ * Δt + (1 / 2) * ‖B‖ * Δt ^ 2`. -/
theorem tangentialSubQuad_cauchyPoint_le_lagrangianGrad {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) {G : Matrix (Fin m) (Fin d) ℝ}
    (hG : Function.Injective Gᵀ.mulVec)
    {Z : Matrix (Fin d) (Fin (d - m)) ℝ} (hZ : IsNullSpaceBasis G Z)
    (w : EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : 0 ≤ Δt) :
    tangentialSubQuad g B Z w (tangentialCauchyPoint g B Z w Δt) -
        tangentialSubQuad g B Z w 0 ≤
      -‖(g + WithLp.toLp 2 (Gᵀ *ᵥ (lagrangianMultiplier G g).ofLp)) +
          WithLp.toLp 2 (kerProjector G *ᵥ (B *ᵥ w.ofLp))‖ * Δt +
        (1 / 2 : ℝ) * ‖B‖ * Δt ^ 2 := by
  rw [← optResidual_eq_add_transpose_mul_lagrangianMultiplier hG g]
  exact tangentialSubQuad_cauchyPoint_le_optResidual g B hZ w hΔt

end TangentialCauchyAndRemark2

/-! ### 4. Basis-Invariance of the Primal Cauchy Tangential Step -/

section PrimalCauchyStep

/-- Primal tangential Cauchy step in `ℝ^d` expressed purely via `kerProjector G`, independent of
any choice of orthonormal basis `Z` of `ker(G)`. -/
noncomputable def primalTangentialCauchyStep {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin m) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Optimization.cauchyPoint B.toEuclideanLin.toContinuousLinearMap
    (WithLp.toLp 2 (kerProjector G *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)) Δt

/-- Definitional expansion of `Papers.arxiv_2609_30732.primalTangentialCauchyStep`. -/
theorem primalTangentialCauchyStep_def {d m : ℕ} (g : EuclideanSpace ℝ (Fin d))
    (B : Matrix (Fin d) (Fin d) ℝ) (G : Matrix (Fin m) (Fin d) ℝ)
    (w : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) :
    primalTangentialCauchyStep g B G w Δt =
      Optimization.cauchyPoint B.toEuclideanLin.toContinuousLinearMap
        (WithLp.toLp 2 (kerProjector G *ᵥ (g + WithLp.toLp 2 (B *ᵥ w.ofLp)).ofLp)) Δt := by
  rfl

/-- For any orthonormal null-space basis `IsNullSpaceBasis G Z`, the embedded tangential Cauchy
step `Z *ᵥ (tangentialCauchyPoint g B Z w Δt)` equals `primalTangentialCauchyStep g B G w Δt`. -/
theorem mulVec_tangentialCauchyPoint_eq_primalTangentialCauchyStep {d m : ℕ}
    (g : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ)
    {G : Matrix (Fin m) (Fin d) ℝ} {Z : Matrix (Fin d) (Fin (d - m)) ℝ}
    (hZ : IsNullSpaceBasis G Z) (w : EuclideanSpace ℝ (Fin d)) (Δt : ℝ) :
    (WithLp.toLp 2 (Z *ᵥ (tangentialCauchyPoint g B Z w Δt).ofLp) :
        EuclideanSpace ℝ (Fin d)) =
      primalTangentialCauchyStep g B G w Δt := by
  classical
  let gf : EuclideanSpace ℝ (Fin d) := g + WithLp.toLp 2 (B *ᵥ w.ofLp)
  let gT : EuclideanSpace ℝ (Fin (d - m)) := WithLp.toLp 2 (Zᵀ *ᵥ gf.ofLp)
  let p : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (kerProjector G *ᵥ gf.ofLp)
  let H : EuclideanSpace ℝ (Fin (d - m)) →L[ℝ] EuclideanSpace ℝ (Fin (d - m)) :=
    (Zᵀ * B * Z).toEuclideanLin.toContinuousLinearMap
  let HB : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    B.toEuclideanLin.toContinuousLinearMap
  have hZgT : (WithLp.toLp 2 (Z *ᵥ gT.ofLp) : EuclideanSpace ℝ (Fin d)) = p := by
    apply WithLp.ofLp_injective 2
    change Z *ᵥ (Zᵀ *ᵥ gf.ofLp) = kerProjector G *ᵥ gf.ofLp
    rw [mulVec_mulVec, hZ.mul_transpose]
  have hnorm : ‖gT‖ = ‖p‖ := hZ.norm_transpose_mulVec_toLp gf
  have hne_iff : gT = 0 ↔ p = 0 := by
    rw [← norm_eq_zero (a := gT), ← norm_eq_zero (a := p), hnorm]
  have hcurv_eq : ⟪gT, H gT⟫_ℝ = ⟪p, HB p⟫_ℝ := by
    rw [← hZgT]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    change ((Zᵀ * B * Z) *ᵥ gT.ofLp) ⬝ᵥ gT.ofLp = (B *ᵥ (Z *ᵥ gT.ofLp)) ⬝ᵥ (Z *ᵥ gT.ofLp)
    have h1 : (Zᵀ * B * Z) *ᵥ gT.ofLp = Zᵀ *ᵥ (B *ᵥ (Z *ᵥ gT.ofLp)) := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have h2 : gT.ofLp ᵥ* Zᵀ = Z *ᵥ gT.ofLp := by
      simpa only [Matrix.transpose_transpose] using (Matrix.mulVec_transpose Zᵀ gT.ofLp).symm
    rw [h1, dotProduct_comm, dotProduct_mulVec, h2, dotProduct_comm]
  rw [tangentialCauchyPoint_def, primalTangentialCauchyStep_def]
  change (WithLp.toLp 2 (Z *ᵥ (Optimization.cauchyPoint H gT Δt).ofLp) :
      EuclideanSpace ℝ (Fin d)) = Optimization.cauchyPoint HB p Δt
  rcases le_or_gt Δt 0 with hΔt | hΔt
  · rw [Optimization.cauchyPoint_of_nonpos hΔt, Optimization.cauchyPoint_of_nonpos hΔt]
    apply WithLp.ofLp_injective 2
    simp
  · by_cases hp : p = 0
    · have hgT : gT = 0 := hne_iff.mpr hp
      rw [hp, hgT, Optimization.cauchyPoint_zero_grad, Optimization.cauchyPoint_zero_grad]
      apply WithLp.ofLp_injective 2
      simp
    · have hgT : gT ≠ 0 := fun h ↦ hp (hne_iff.mp h)
      rw [Optimization.cauchyPoint_of_pos hΔt hgT, Optimization.cauchyPoint_of_pos hΔt hp,
        hnorm, hcurv_eq]
      split_ifs <;>
      · apply WithLp.ofLp_injective 2
        rw [WithLp.ofLp_toLp, WithLp.ofLp_smul, mulVec_smul, ← hZgT]
        rfl

end PrimalCauchyStep

end Papers.arxiv_2609_30732
