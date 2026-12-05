module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanakorn Udomworarat, Ignacio Brevis,
   Kristoffer G. van der Zee, Sergio Rojas, "Neural network approximation in discrete dual norms
   with adaptive test spaces", arXiv:2606.20972, https://arxiv.org/abs/2606.20972. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20972.VariationalFramework
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Discrete Riesz Representative, RVPINN Loss, and Gram Quadratic Form

This module formalizes the discrete test-space formulation and loss functional of robust
variational physics-informed neural networks (RVPINNs) under standard Lean axioms:

1. Discrete Riesz representative `discreteRieszRep b l V_k w ∈ V_k` obtained as the orthogonal
   projection of `rieszRep b l w` onto a test subspace `V_k : Submodule ℝ V` admitting an
   orthogonal projection, together with Galerkin orthogonality, uniqueness, non-expansiveness,
   and Lipschitz continuity.
2. Discrete dual-norm identity `‖(residual b l w).comp V_k.subtypeL‖ = ‖discreteRieszRep b l V_k w‖`
   and error lower bound `(1 / μ) * ‖discreteRieszRep b l V_k w‖ ≤ ‖exactSolution b hα hnd l - w‖`.
3. The RVPINN loss functionals `rvpinnLoss` (with constraint penalty `C`) and `rvpinnLoss₀`
   (unconstrained squared discrete dual norm).
4. Basis expansion of `discreteRieszRep` over a linearly independent spanning family
   `φ : Fin N → V`, positive definiteness and invertibility of `gramMatrix φ`, the linear system
   `gramMatrix φ *ᵥ η = residualVec b l φ w`, and the quadratic-form representations of
   `‖discreteRieszRep b l V_k w‖ ^ 2` and `rvpinnLoss`.
5. Orthogonal decomposition of `rvpinnLoss₀` and its Gram quadratic form on a product test
   subspace `prodTestSubspace V_kΩ V_kΓ ≤ WithLp 2 (V_Ω × V_Γ)`.
6. A concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying the Gram
   quadratic-form identity explicitly.

## Main declarations

* `Papers.arxiv_2606_20972.discreteRieszRep`: orthogonal projection of `rieszRep b l w` onto
  `V_k`.
* `Papers.arxiv_2606_20972.inner_discreteRieszRep_eq_residual`,
  `Papers.arxiv_2606_20972.eq_discreteRieszRep`: discrete Riesz characterization and uniqueness.
* `Papers.arxiv_2606_20972.norm_residual_comp_subtypeL_eq`,
  `Papers.arxiv_2606_20972.discreteRieszRep_error_lower_bound`: discrete dual norm identity and
  error lower bound.
* `Papers.arxiv_2606_20972.rvpinnLoss`, `Papers.arxiv_2606_20972.rvpinnLoss₀`: RVPINN loss
  functionals.
* `Papers.arxiv_2606_20972.gramMatrix`, `Papers.arxiv_2606_20972.residualVec`,
  `Papers.arxiv_2606_20972.gramMatrix_posDef`,
  `Papers.arxiv_2606_20972.norm_sq_discreteRieszRep_eq_quadraticForm`,
  `Papers.arxiv_2606_20972.rvpinnLoss_eq_quadraticForm`: Gram matrix and quadratic-form
  identities.
* `Papers.arxiv_2606_20972.prodTestSubspace`,
  `Papers.arxiv_2606_20972.rvpinnLoss₀_prodTestSubspace_eq_add`,
  `Papers.arxiv_2606_20972.rvpinnLoss₀_prodTestSubspace_eq_quadraticForm_add`: composite product
  test-space loss decomposition.

## Source correspondence

Corresponds to `ex_article.tex`, Section 3.3
(`\label{Sec:RVPINNs}`, lines 416–473):
* `\eqref{eq:discreteRiesz}`: `discreteRieszRep`, `inner_discreteRieszRep_eq_residual`,
  `eq_discreteRieszRep`.
* `\eqref{Eq: discrete dual norm of residual}`: `norm_residual_comp_subtypeL_eq`,
  `sSup_residual_ne_zero_subspace_eq`, `discreteRieszRep_error_lower_bound`.
* `\eqref{eq:loss_RVPINNs}`: `rvpinnLoss`, `rvpinnLoss₀`.
* `\eqref{eq:linear_comb}`, `\eqref{eq:Riesz_mat}`, `\eqref{eq:AVPINNs_loss_mat}`:
  `gramMatrix`, `residualVec`, `gramMatrix_isSymm`, `gramMatrix_posDef`,
  `gramMatrix_mulVec_inv_residualVec`, `discreteRieszRep_eq_sum_basis`,
  `norm_sq_discreteRieszRep_eq_quadraticForm`, `rvpinnLoss_eq_quadraticForm`.
* `\eqref{Eq: loss combined}`, `\eqref{Eq: loss two terms}`: `prodTestSubspace`,
  `rvpinnLoss₀_prodTestSubspace_eq_add`, `rvpinnLoss₀_prodTestSubspace_eq_quadraticForm_add`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2606_20972

section DiscreteRiesz

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Discrete Riesz representative `ϕ_k(w) ∈ V_k` of the variational residual `residual b l w`
with respect to a subspace `V_k : Submodule ℝ V` admitting an orthogonal projection. -/
def discreteRieszRep (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) : V :=
  V_k.starProjection (rieszRep b l w)

/-- Definitional unfolding of `discreteRieszRep`. -/
lemma discreteRieszRep_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    discreteRieszRep b l V_k w = V_k.starProjection (rieszRep b l w) := by rfl

/-- The discrete Riesz representative `discreteRieszRep b l V_k w` lies in `V_k`. -/
@[simp]
theorem discreteRieszRep_mem (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    discreteRieszRep b l V_k w ∈ V_k := by
  rw [discreteRieszRep_def]
  exact V_k.starProjection_apply_mem (rieszRep b l w)

/-- Galerkin orthogonality of the continuous and discrete Riesz representatives:
`⟪rieszRep b l w - discreteRieszRep b l V_k w, v_k⟫_ℝ = 0` for all `v_k ∈ V_k`. -/
theorem inner_rieszRep_sub_discreteRieszRep_eq_zero (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    (w : U) {v_k : V} (hv : v_k ∈ V_k) :
    ⟪rieszRep b l w - discreteRieszRep b l V_k w, v_k⟫_ℝ = 0 := by
  rw [discreteRieszRep_def]
  exact V_k.starProjection_inner_eq_zero (rieszRep b l w) v_k hv

/-- Discrete Riesz representation property:
`⟪discreteRieszRep b l V_k w, v_k⟫_ℝ = residual b l w v_k` for all `v_k ∈ V_k`. -/
theorem inner_discreteRieszRep_eq_residual (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    (w : U) {v_k : V} (hv : v_k ∈ V_k) :
    ⟪discreteRieszRep b l V_k w, v_k⟫_ℝ = residual b l w v_k := by
  have horth := inner_rieszRep_sub_discreteRieszRep_eq_zero b l V_k w hv
  rw [inner_sub_left, inner_rieszRep_eq_residual, sub_eq_zero] at horth
  exact horth.symm

/-- Uniqueness of the discrete Riesz representative: any `z ∈ V_k` satisfying
`∀ v_k ∈ V_k, ⟪z, v_k⟫_ℝ = residual b l w v_k` equals `discreteRieszRep b l V_k w`. -/
theorem eq_discreteRieszRep (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) {z : V}
    (hz_mem : z ∈ V_k) (hz : ∀ v_k ∈ V_k, ⟪z, v_k⟫_ℝ = residual b l w v_k) :
    z = discreteRieszRep b l V_k w := by
  rw [discreteRieszRep_def]
  symm
  refine V_k.eq_starProjection_of_mem_of_inner_eq_zero hz_mem fun v_k hv ↦ ?_
  rw [inner_sub_left, inner_rieszRep_eq_residual, hz v_k hv, sub_self]

/-- If the continuous Riesz representative already lies in `V_k`, then
`discreteRieszRep b l V_k w = rieszRep b l w`. -/
theorem discreteRieszRep_eq_rieszRep_of_mem (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    (w : U) (hmem : rieszRep b l w ∈ V_k) :
    discreteRieszRep b l V_k w = rieszRep b l w := by
  rw [discreteRieszRep_def]
  exact V_k.starProjection_eq_self_iff.mpr hmem

/-- Non-expansiveness of the discrete Riesz representative:
`‖discreteRieszRep b l V_k w‖ ≤ ‖rieszRep b l w‖`. -/
theorem norm_discreteRieszRep_le_norm_rieszRep (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    ‖discreteRieszRep b l V_k w‖ ≤ ‖rieszRep b l w‖ := by
  rw [discreteRieszRep_def]
  exact V_k.norm_starProjection_apply_le (rieszRep b l w)

/-- Lipschitz continuity of the discrete Riesz representative with respect to `w`:
`‖discreteRieszRep b l V_k w₁ - discreteRieszRep b l V_k w₂‖ ≤ μ * ‖w₁ - w₂‖`. -/
theorem norm_discreteRieszRep_sub_le {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w₁ w₂ : U) :
    ‖discreteRieszRep b l V_k w₁ - discreteRieszRep b l V_k w₂‖ ≤ μ * ‖w₁ - w₂‖ := by
  calc ‖discreteRieszRep b l V_k w₁ - discreteRieszRep b l V_k w₂‖
      = ‖V_k.starProjection (rieszRep b l w₁ - rieszRep b l w₂)‖ := by
          rw [discreteRieszRep_def, discreteRieszRep_def, ← map_sub]
    _ ≤ ‖rieszRep b l w₁ - rieszRep b l w₂‖ :=
          V_k.norm_starProjection_apply_le _
    _ ≤ μ * ‖w₁ - w₂‖ := norm_rieszRep_sub_le hb l w₁ w₂

/-- Discrete dual norm identity: the dual norm of the residual restricted to `V_k` equals
`‖discreteRieszRep b l V_k w‖`. -/
theorem norm_residual_comp_subtypeL_eq (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    ‖(residual b l w).comp V_k.subtypeL‖ = ‖discreteRieszRep b l V_k w‖ := by
  set φ_k := discreteRieszRep b l V_k w
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg φ_k) fun x ↦ ?_
    have hx : ((residual b l w).comp V_k.subtypeL) x = ⟪φ_k, (x : V)⟫_ℝ :=
      (inner_discreteRieszRep_eq_residual b l V_k w x.2).symm
    rw [hx, Real.norm_eq_abs]
    exact (abs_real_inner_le_norm φ_k (x : V)).trans (by simp)
  · rcases eq_or_ne φ_k 0 with h0 | hne
    · simp only [h0, norm_zero, norm_nonneg]
    · let φ_k' : V_k := ⟨φ_k, discreteRieszRep_mem b l V_k w⟩
      have hnorm : ‖φ_k'‖ = ‖φ_k‖ := rfl
      have hpos : 0 < ‖φ_k‖ := norm_pos_iff.mpr hne
      have hsq : ‖φ_k‖ ^ 2 ≤ ‖(residual b l w).comp V_k.subtypeL‖ * ‖φ_k‖ := by
        calc ‖φ_k‖ ^ 2 = ⟪φ_k, φ_k⟫_ℝ := (real_inner_self_eq_norm_sq φ_k).symm
          _ = residual b l w φ_k :=
              inner_discreteRieszRep_eq_residual b l V_k w (discreteRieszRep_mem b l V_k w)
          _ = ((residual b l w).comp V_k.subtypeL) φ_k' := rfl
          _ ≤ |((residual b l w).comp V_k.subtypeL) φ_k'| := le_abs_self _
          _ = ‖((residual b l w).comp V_k.subtypeL) φ_k'‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖(residual b l w).comp V_k.subtypeL‖ * ‖φ_k'‖ :=
              ((residual b l w).comp V_k.subtypeL).le_opNorm φ_k'
          _ = ‖(residual b l w).comp V_k.subtypeL‖ * ‖φ_k‖ := by rw [hnorm]
      have hsq' : ‖φ_k‖ * ‖φ_k‖ ≤ ‖(residual b l w).comp V_k.subtypeL‖ * ‖φ_k‖ := by
        simpa [sq] using hsq
      exact le_of_mul_le_mul_right hsq' hpos

/-- Nonzero-supremum formulation of the discrete dual norm identity:
`sSup { residual b l w v / ‖v‖ | 0 ≠ v ∈ V_k } = ‖discreteRieszRep b l V_k w‖`. -/
theorem sSup_residual_ne_zero_subspace_eq (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    sSup ((fun v : {v : V_k // v ≠ 0} ↦ residual b l w v.1.1 / ‖v.1.1‖) '' Set.univ) =
      ‖discreteRieszRep b l V_k w‖ := by
  have h := dualNorm_eq_sSup_ne_zero ((residual b l w).comp V_k.subtypeL)
  rw [norm_residual_comp_subtypeL_eq] at h
  exact h.symm

/-- RVPINN loss functional `ℒ_k(w) = ‖discreteRieszRep b l V_k w‖ ^ 2 + C w` with constraint
penalty `C : U → ℝ`. -/
def rvpinnLoss (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (C : U → ℝ) (w : U) : ℝ :=
  ‖discreteRieszRep b l V_k w‖ ^ 2 + C w

/-- Definitional unfolding of `rvpinnLoss`. -/
lemma rvpinnLoss_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (C : U → ℝ) (w : U) :
    rvpinnLoss b l V_k C w = ‖discreteRieszRep b l V_k w‖ ^ 2 + C w := by rfl

/-- Unconstrained RVPINN loss functional `ℒ_k(w) = ‖discreteRieszRep b l V_k w‖ ^ 2` (`C = 0`). -/
def rvpinnLoss₀ (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) : ℝ :=
  ‖discreteRieszRep b l V_k w‖ ^ 2

/-- Definitional unfolding of `rvpinnLoss₀`. -/
lemma rvpinnLoss₀_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    rvpinnLoss₀ b l V_k w = ‖discreteRieszRep b l V_k w‖ ^ 2 := by rfl

/-- With zero constraint penalty, `rvpinnLoss` reduces to `rvpinnLoss₀`. -/
@[simp]
theorem rvpinnLoss_zero_constraint (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    rvpinnLoss b l V_k (fun _ ↦ 0) w = rvpinnLoss₀ b l V_k w := by
  simp [rvpinnLoss_def, rvpinnLoss₀_def]

/-- The unconstrained RVPINN loss `rvpinnLoss₀ b l V_k w` is nonnegative. -/
theorem rvpinnLoss₀_nonneg (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    0 ≤ rvpinnLoss₀ b l V_k w := by
  rw [rvpinnLoss₀_def]
  exact sq_nonneg _

end DiscreteRiesz

section ErrorLowerBound

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Error lower bound via the discrete Riesz representative:
`(1 / μ) * ‖discreteRieszRep b l V_k w‖ ≤ ‖exactSolution b hα hnd l - w‖`. -/
theorem discreteRieszRep_error_lower_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {μ α : ℝ}
    (hb : IsBoundedBilinWith b μ) (hα : b.SatisfiesInfSupWith α)
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    (1 / μ) * ‖discreteRieszRep b l V_k w‖ ≤ ‖exactSolution b hα hnd l - w‖ := by
  calc (1 / μ) * ‖discreteRieszRep b l V_k w‖
      ≤ (1 / μ) * ‖rieszRep b l w‖ :=
        mul_le_mul_of_nonneg_left (norm_discreteRieszRep_le_norm_rieszRep b l V_k w)
          (one_div_nonneg.mpr hb.pos.le)
    _ ≤ ‖exactSolution b hα hnd l - w‖ := (robust_error_bounds hb hα hnd l w).1

end ErrorLowerBound

section GramDefs

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Gram matrix `G_k(i, j) = ⟪φ j, φ i⟫_ℝ` associated with a family `φ : Fin N → V`. -/
def gramMatrix {N : ℕ} (φ : Fin N → V) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ⟪φ j, φ i⟫_ℝ

/-- Definitional unfolding of `gramMatrix`. -/
lemma gramMatrix_def {N : ℕ} (φ : Fin N → V) :
    gramMatrix φ = Matrix.of fun i j ↦ ⟪φ j, φ i⟫_ℝ := by rfl

/-- Entrywise evaluation of `gramMatrix φ`. -/
@[simp, grind =]
lemma gramMatrix_apply {N : ℕ} (φ : Fin N → V) (i j : Fin N) :
    gramMatrix φ i j = ⟪φ j, φ i⟫_ℝ := by
  rw [gramMatrix_def]
  rfl

/-- Discrete residual load vector `r_{w, k}(i) = residual b l w (φ i)` for `φ : Fin N → V`. -/
def residualVec {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (φ : Fin N → V) (w : U) : Fin N → ℝ :=
  fun i ↦ residual b l w (φ i)

/-- Definitional unfolding of `residualVec`. -/
lemma residualVec_def {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (φ : Fin N → V) (w : U) :
    residualVec b l φ w = fun i ↦ residual b l w (φ i) := by rfl

/-- Entrywise evaluation of `residualVec`. -/
@[simp, grind =]
lemma residualVec_apply {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V)
    (φ : Fin N → V) (w : U) (i : Fin N) :
    residualVec b l φ w i = residual b l w (φ i) := by
  rw [residualVec_def]

/-- The Gram matrix `gramMatrix φ` is symmetric. -/
theorem gramMatrix_isSymm {N : ℕ} (φ : Fin N → V) : (gramMatrix φ).IsSymm := by
  ext i j
  simp [gramMatrix_apply, real_inner_comm]

private lemma dotProduct_gramMatrix_mulVec {N : ℕ} (φ : Fin N → V) (c : Fin N → ℝ) :
    dotProduct c (gramMatrix φ *ᵥ c) = ‖∑ i, c i • φ i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, inner_sum, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]
  ring

/-- When `φ : Fin N → V` is linearly independent over `ℝ`, its Gram matrix `gramMatrix φ` is
symmetric positive definite. -/
theorem gramMatrix_posDef {N : ℕ} {φ : Fin N → V} (hli : LinearIndependent ℝ φ) :
    (gramMatrix φ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (gramMatrix_isSymm φ)) fun c hc ↦ ?_
  have hsum_ne : ∑ i, c i • φ i ≠ 0 := by
    intro hzero
    exact hc (funext fun i ↦ Fintype.linearIndependent_iff.mp hli c hzero i)
  have hpos : 0 < ‖∑ i, c i • φ i‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hsum_ne)
  simpa [dotProduct_gramMatrix_mulVec] using hpos

/-- When `φ : Fin N → V` is linearly independent over `ℝ`, its Gram matrix `gramMatrix φ` is
invertible (`IsUnit`). -/
theorem gramMatrix_isUnit {N : ℕ} {φ : Fin N → V} (hli : LinearIndependent ℝ φ) :
    IsUnit (gramMatrix φ) :=
  (gramMatrix_posDef hli).isUnit

/-- The coefficient vector `η := (gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w` solves the Gram
linear system `gramMatrix φ *ᵥ η = residualVec b l φ w`. -/
theorem gramMatrix_mulVec_inv_residualVec {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) {φ : Fin N → V} (hli : LinearIndependent ℝ φ) (w : U) :
    gramMatrix φ *ᵥ ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) = residualVec b l φ w := by
  have hdet : IsUnit (gramMatrix φ).det :=
    (Matrix.isUnit_iff_isUnit_det (gramMatrix φ)).mp (gramMatrix_isUnit hli)
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

end GramDefs

section GramMatrixAndQuadraticForm

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Basis expansion of the discrete Riesz representative: when `φ : Fin N → V` is linearly
independent and spans `V_k`,
`discreteRieszRep b l V_k w = ∑ i, ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) i • φ i`. -/
theorem discreteRieszRep_eq_sum_basis {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    {φ : Fin N → V} (hli : LinearIndependent ℝ φ)
    (hspan : V_k = Submodule.span ℝ (Set.range φ)) (w : U) :
    discreteRieszRep b l V_k w =
      ∑ i, ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) i • φ i := by
  set η := (gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w
  set z := ∑ i, η i • φ i
  have hz_mem : z ∈ V_k := by
    rw [hspan]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hz_basis : ∀ j : Fin N, ⟪z, φ j⟫_ℝ = residual b l w (φ j) := by
    intro j
    have hsys := congr_fun (gramMatrix_mulVec_inv_residualVec b l hli w) j
    calc ⟪z, φ j⟫_ℝ = ∑ i, η i * ⟪φ i, φ j⟫_ℝ := by
          simp [z, sum_inner, inner_smul_left]
      _ = ∑ i, gramMatrix φ j i * η i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [gramMatrix_apply, mul_comm]
      _ = (gramMatrix φ *ᵥ η) j := rfl
      _ = residualVec b l φ w j := hsys
      _ = residual b l w (φ j) := by rw [residualVec_apply]
  refine (eq_discreteRieszRep b l V_k w hz_mem fun v_k hv_k ↦ ?_).symm
  rw [hspan, Submodule.mem_span_range_iff_exists_fun] at hv_k
  obtain ⟨c, rfl⟩ := hv_k
  simp only [inner_sum, inner_smul_right, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hz_basis j]

/-- Quadratic-form identity for the squared norm of the discrete Riesz representative:
`‖discreteRieszRep b l V_k w‖ ^ 2 =
  dotProduct (residualVec b l φ w) ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w)`. -/
theorem norm_sq_discreteRieszRep_eq_quadraticForm {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    {φ : Fin N → V} (hli : LinearIndependent ℝ φ)
    (hspan : V_k = Submodule.span ℝ (Set.range φ)) (w : U) :
    ‖discreteRieszRep b l V_k w‖ ^ 2 =
      dotProduct (residualVec b l φ w) ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) := by
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [discreteRieszRep_eq_sum_basis b l V_k hli hspan w]
  simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, inner_discreteRieszRep_eq_residual b l V_k w (by
    rw [hspan]
    exact Submodule.subset_span ⟨i, rfl⟩), residualVec_apply, mul_comm]

/-- Quadratic-form expression for the unconstrained RVPINN loss `rvpinnLoss₀`. -/
theorem rvpinnLoss₀_eq_quadraticForm {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    {φ : Fin N → V} (hli : LinearIndependent ℝ φ)
    (hspan : V_k = Submodule.span ℝ (Set.range φ)) (w : U) :
    rvpinnLoss₀ b l V_k w =
      dotProduct (residualVec b l φ w) ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) := by
  rw [rvpinnLoss₀_def, norm_sq_discreteRieszRep_eq_quadraticForm b l V_k hli hspan w]

/-- Quadratic-form expression for `rvpinnLoss` with constraint penalty `C`:
`rvpinnLoss b l V_k C w =
  dotProduct (residualVec b l φ w) ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) + C w`. -/
theorem rvpinnLoss_eq_quadraticForm {N : ℕ} (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection]
    (C : U → ℝ) {φ : Fin N → V} (hli : LinearIndependent ℝ φ)
    (hspan : V_k = Submodule.span ℝ (Set.range φ)) (w : U) :
    rvpinnLoss b l V_k C w =
      dotProduct (residualVec b l φ w) ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) + C w := by
  rw [rvpinnLoss_def, norm_sq_discreteRieszRep_eq_quadraticForm b l V_k hli hspan w]

end GramMatrixAndQuadraticForm

section CompositeDefs

variable {V_Ω V_Γ : Type*}
  [NormedAddCommGroup V_Ω] [InnerProductSpace ℝ V_Ω]
  [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ]

/-- Product discrete test subspace `V_k^Ω × V_k^Γ` inside `WithLp 2 (V_Ω × V_Γ)`. -/
def prodTestSubspace (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ) :
    Submodule ℝ (WithLp 2 (V_Ω × V_Γ)) where
  carrier := {v | (WithLp.ofLp v).1 ∈ V_kΩ ∧ (WithLp.ofLp v).2 ∈ V_kΓ}
  zero_mem' := ⟨V_kΩ.zero_mem, V_kΓ.zero_mem⟩
  add_mem' ha hb := ⟨V_kΩ.add_mem ha.1 hb.1, V_kΓ.add_mem ha.2 hb.2⟩
  smul_mem' c _ hx := ⟨V_kΩ.smul_mem c hx.1, V_kΓ.smul_mem c hx.2⟩

/-- Membership characterization for `prodTestSubspace`. -/
@[simp, grind =]
theorem mem_prodTestSubspace_iff (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ)
    (v : WithLp 2 (V_Ω × V_Γ)) :
    v ∈ prodTestSubspace V_kΩ V_kΓ ↔ (WithLp.ofLp v).1 ∈ V_kΩ ∧ (WithLp.ofLp v).2 ∈ V_kΓ := by
  rfl

/-- Membership of `WithLp.toLp 2 (v₁, v₂)` in `prodTestSubspace V_kΩ V_kΓ`. -/
theorem toLp_mem_prodTestSubspace_iff (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ)
    (v₁ : V_Ω) (v₂ : V_Γ) :
    WithLp.toLp 2 (v₁, v₂) ∈ prodTestSubspace V_kΩ V_kΓ ↔ v₁ ∈ V_kΩ ∧ v₂ ∈ V_kΓ := by
  rfl

/-- Orthogonal projection onto `prodTestSubspace V_kΩ V_kΓ` exists whenever `V_kΩ` and `V_kΓ`
admit orthogonal projections. -/
instance instHasOrthogonalProjectionProdTestSubspace
    (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ)
    [V_kΩ.HasOrthogonalProjection] [V_kΓ.HasOrthogonalProjection] :
    (prodTestSubspace V_kΩ V_kΓ).HasOrthogonalProjection where
  exists_orthogonal v := by
    let p₁ := V_kΩ.starProjection (WithLp.ofLp v).1
    let p₂ := V_kΓ.starProjection (WithLp.ofLp v).2
    refine ⟨WithLp.toLp 2 (p₁, p₂),
      ⟨V_kΩ.starProjection_apply_mem _, V_kΓ.starProjection_apply_mem _⟩, ?_⟩
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [WithLp.prod_inner_apply]
    have h₁ : ⟪(WithLp.ofLp v).1 - p₁, (WithLp.ofLp u).1⟫_ℝ = 0 :=
      V_kΩ.starProjection_inner_eq_zero _ _ hu.1
    have h₂ : ⟪(WithLp.ofLp v).2 - p₂, (WithLp.ofLp u).2⟫_ℝ = 0 :=
      V_kΓ.starProjection_inner_eq_zero _ _ hu.2
    change ⟪(WithLp.ofLp v).1 - p₁, (WithLp.ofLp u).1⟫_ℝ +
      ⟪(WithLp.ofLp v).2 - p₂, (WithLp.ofLp u).2⟫_ℝ = 0
    rw [h₁, h₂, add_zero]

end CompositeDefs

section CompositeProductSpace

variable {U V_Ω V_Γ : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V_Ω] [InnerProductSpace ℝ V_Ω] [CompleteSpace V_Ω]
  [NormedAddCommGroup V_Γ] [InnerProductSpace ℝ V_Γ] [CompleteSpace V_Γ]

/-- On `prodTestSubspace V_kΩ V_kΓ`, when the composite residual decomposes additively as
`residual b l w (WithLp.toLp 2 (v_Ω, v_Γ)) = residual b_Ω l_Ω w v_Ω + residual b_Γ l_Γ w v_Γ`,
the discrete Riesz representative is the pair of component discrete Riesz representatives. -/
theorem discreteRieszRep_prodTestSubspace_eq (b : U →L[ℝ] WithLp 2 (V_Ω × V_Γ) →L[ℝ] ℝ)
    (l : StrongDual ℝ (WithLp 2 (V_Ω × V_Γ)))
    (b_Ω : U →L[ℝ] V_Ω →L[ℝ] ℝ) (l_Ω : StrongDual ℝ V_Ω)
    (b_Γ : U →L[ℝ] V_Γ →L[ℝ] ℝ) (l_Γ : StrongDual ℝ V_Γ)
    (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ)
    [V_kΩ.HasOrthogonalProjection] [V_kΓ.HasOrthogonalProjection]
    (w : U)
    (hres : ∀ (v_Ω : V_Ω) (v_Γ : V_Γ),
      residual b l w (WithLp.toLp 2 (v_Ω, v_Γ)) =
        residual b_Ω l_Ω w v_Ω + residual b_Γ l_Γ w v_Γ) :
    discreteRieszRep b l (prodTestSubspace V_kΩ V_kΓ) w =
      WithLp.toLp 2 (discreteRieszRep b_Ω l_Ω V_kΩ w, discreteRieszRep b_Γ l_Γ V_kΓ w) := by
  symm
  refine eq_discreteRieszRep b l (prodTestSubspace V_kΩ V_kΓ) w
    ⟨discreteRieszRep_mem b_Ω l_Ω V_kΩ w, discreteRieszRep_mem b_Γ l_Γ V_kΓ w⟩ fun v_k hv_k ↦ ?_
  rw [WithLp.prod_inner_apply]
  have h₁ := inner_discreteRieszRep_eq_residual b_Ω l_Ω V_kΩ w hv_k.1
  have h₂ := inner_discreteRieszRep_eq_residual b_Γ l_Γ V_kΓ w hv_k.2
  change ⟪discreteRieszRep b_Ω l_Ω V_kΩ w, (WithLp.ofLp v_k).1⟫_ℝ +
    ⟪discreteRieszRep b_Γ l_Γ V_kΓ w, (WithLp.ofLp v_k).2⟫_ℝ = residual b l w v_k
  rw [h₁, h₂, ← hres (WithLp.ofLp v_k).1 (WithLp.ofLp v_k).2]

/-- Composite product test-space loss decomposition: `rvpinnLoss₀` on
`prodTestSubspace V_kΩ V_kΓ` equals the sum of the two squared discrete Riesz norms. -/
theorem rvpinnLoss₀_prodTestSubspace_eq_add (b : U →L[ℝ] WithLp 2 (V_Ω × V_Γ) →L[ℝ] ℝ)
    (l : StrongDual ℝ (WithLp 2 (V_Ω × V_Γ)))
    (b_Ω : U →L[ℝ] V_Ω →L[ℝ] ℝ) (l_Ω : StrongDual ℝ V_Ω)
    (b_Γ : U →L[ℝ] V_Γ →L[ℝ] ℝ) (l_Γ : StrongDual ℝ V_Γ)
    (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ)
    [V_kΩ.HasOrthogonalProjection] [V_kΓ.HasOrthogonalProjection]
    (w : U)
    (hres : ∀ (v_Ω : V_Ω) (v_Γ : V_Γ),
      residual b l w (WithLp.toLp 2 (v_Ω, v_Γ)) =
        residual b_Ω l_Ω w v_Ω + residual b_Γ l_Γ w v_Γ) :
    rvpinnLoss₀ b l (prodTestSubspace V_kΩ V_kΓ) w =
      ‖discreteRieszRep b_Ω l_Ω V_kΩ w‖ ^ 2 + ‖discreteRieszRep b_Γ l_Γ V_kΓ w‖ ^ 2 := by
  rw [rvpinnLoss₀_def,
    discreteRieszRep_prodTestSubspace_eq b l b_Ω l_Ω b_Γ l_Γ V_kΩ V_kΓ w hres,
    WithLp.prod_norm_sq_eq_of_L2]
  rfl

/-- Composite product test-space loss in Gram quadratic-form representation:
the sum of the two component Gram quadratic forms. -/
theorem rvpinnLoss₀_prodTestSubspace_eq_quadraticForm_add {N_Ω N_Γ : ℕ}
    (b : U →L[ℝ] WithLp 2 (V_Ω × V_Γ) →L[ℝ] ℝ)
    (l : StrongDual ℝ (WithLp 2 (V_Ω × V_Γ)))
    (b_Ω : U →L[ℝ] V_Ω →L[ℝ] ℝ) (l_Ω : StrongDual ℝ V_Ω)
    (b_Γ : U →L[ℝ] V_Γ →L[ℝ] ℝ) (l_Γ : StrongDual ℝ V_Γ)
    (V_kΩ : Submodule ℝ V_Ω) (V_kΓ : Submodule ℝ V_Γ)
    [V_kΩ.HasOrthogonalProjection] [V_kΓ.HasOrthogonalProjection]
    {φ_Ω : Fin N_Ω → V_Ω} (hli_Ω : LinearIndependent ℝ φ_Ω)
    (hspan_Ω : V_kΩ = Submodule.span ℝ (Set.range φ_Ω))
    {φ_Γ : Fin N_Γ → V_Γ} (hli_Γ : LinearIndependent ℝ φ_Γ)
    (hspan_Γ : V_kΓ = Submodule.span ℝ (Set.range φ_Γ))
    (w : U)
    (hres : ∀ (v_Ω : V_Ω) (v_Γ : V_Γ),
      residual b l w (WithLp.toLp 2 (v_Ω, v_Γ)) =
        residual b_Ω l_Ω w v_Ω + residual b_Γ l_Γ w v_Γ) :
    rvpinnLoss₀ b l (prodTestSubspace V_kΩ V_kΓ) w =
      dotProduct (residualVec b_Ω l_Ω φ_Ω w) ((gramMatrix φ_Ω)⁻¹ *ᵥ residualVec b_Ω l_Ω φ_Ω w) +
        dotProduct (residualVec b_Γ l_Γ φ_Γ w)
          ((gramMatrix φ_Γ)⁻¹ *ᵥ residualVec b_Γ l_Γ φ_Γ w) := by
  rw [rvpinnLoss₀_prodTestSubspace_eq_add b l b_Ω l_Ω b_Γ l_Γ V_kΩ V_kΓ w hres,
    norm_sq_discreteRieszRep_eq_quadraticForm b_Ω l_Ω V_kΩ hli_Ω hspan_Ω w,
    norm_sq_discreteRieszRep_eq_quadraticForm b_Γ l_Γ V_kΓ hli_Γ hspan_Γ w]

end CompositeProductSpace

section Witness

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with
`V_k = Submodule.span ℝ {EuclideanSpace.single 0 1}` verifying the Gram quadratic-form identity
explicitly with non-zero discrete Riesz representative and loss. -/
theorem exists_nondegenerate_discrete_riesz_witness :
    ∃ (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (V_k : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : V_k.HasOrthogonalProjection)
      (φ : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (w : EuclideanSpace ℝ (Fin 2)),
      V_k = Submodule.span ℝ {EuclideanSpace.single 0 1} ∧
      LinearIndependent ℝ φ ∧
      discreteRieszRep b l V_k w ≠ 0 ∧
      ‖discreteRieszRep b l V_k w‖ ^ 2 =
        dotProduct (residualVec b l φ w) ((gramMatrix φ)⁻¹ *ᵥ residualVec b l φ w) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let l : StrongDual ℝ E := InnerProductSpace.toDual ℝ E e₀
  let φ : Fin 1 → E := fun _ ↦ e₀
  let V_k : Submodule ℝ E := Submodule.span ℝ {e₀}
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h00 := congr_arg (fun x : E ↦ x 0) h0
    simp [e₀] at h00
  have hli : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simp only [Fin.sum_univ_one, φ, smul_eq_zero] at hc
    exact hc.resolve_right he₀_ne
  have hspan : V_k = Submodule.span ℝ (Set.range φ) := by
    simp [V_k, φ, Set.range_const]
  have hquad := norm_sq_discreteRieszRep_eq_quadraticForm b l V_k hli hspan e₁
  have hres0 : residual b l e₁ e₀ = 1 := by
    have h0 : ⟪e₀, e₀⟫_ℝ = 1 := by
      rw [PiLp.inner_apply]
      simp [e₀]
    have h1 : ⟪e₁, e₀⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      simp [e₀, e₁]
    have hl0 : l e₀ = ⟪e₀, e₀⟫_ℝ := rfl
    have hb10 : b e₁ e₀ = ⟪e₁, e₀⟫_ℝ := rfl
    rw [residual_apply, hl0, hb10, h0, h1, sub_zero]
  have hne : discreteRieszRep b l V_k e₁ ≠ 0 := by
    intro hzero
    have hin := inner_discreteRieszRep_eq_residual b l V_k e₁
      (Submodule.subset_span (Set.mem_singleton e₀))
    rw [hzero, inner_zero_left, hres0] at hin
    exact zero_ne_one hin
  exact ⟨b, l, V_k, inferInstance, φ, e₁, rfl, hli, hne, hquad⟩

end Witness

end Papers.arxiv_2606_20972
