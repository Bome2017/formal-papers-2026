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

public import Papers.arxiv_2606_20972.DiscreteRieszAndLoss

/-!
# Error Upper Bounds and Equivalence of A Posteriori Estimators

This module formalizes the two a posteriori error upper bounds for robust variational
physics-informed neural networks (RVPINNs) and their quantitative equivalence under standard Lean
axioms:

1. The residual remainder functional `residualRemainder b u Π_k w`, defined as the dual norm of
   `v ↦ b (u - w) (v - Π_k v)` for a bounded projection/approximation operator `Π_k : V →L[ℝ] V`
   mapping into a discrete test subspace `V_k`, together with its nonzero-supremum
   characterization and boundedness estimates.
2. The first error upper bound via the discrete Riesz norm and the residual remainder:
   `‖rieszRep b l w‖ ≤ C_Π * ‖discreteRieszRep b l V_k w‖ + residualRemainder b u Π_k w` and
   `‖u - w‖ ≤ (1 / α) * (C_Π * ‖discreteRieszRep b l V_k w‖ + residualRemainder b u Π_k w)`.
3. The second error upper bound via the discrete Riesz norm and the Riesz discrepancy:
   `‖u - w‖ ≤ (1 / α) * (‖discreteRieszRep b l V_k w‖ +`
   `‖rieszRep b l w - discreteRieszRep b l V_k w‖)`.
4. The Riesz discrepancy identity
   `⟪rieszRep b l w - discreteRieszRep b l V_k w, v⟫_ℝ =`
   `b (u - w) (v - π_k v) - ⟪discreteRieszRep b l V_k w, v - π_k v⟫_ℝ`
   and the two-sided equivalence between the remainder-based and Riesz-discrepancy-based upper
   bounds.
5. A concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` verifying all hypotheses and
   both equivalence inequalities with non-zero residual remainder.

## Main declarations

* `Papers.arxiv_2606_20972.residualRemainder`: residual remainder dual norm
  `‖(b (u - w)).comp (ContinuousLinearMap.id ℝ V - π_k)‖`.
* `Papers.arxiv_2606_20972.residualRemainder_eq_sSup_ne_zero`: nonzero-supremum characterization
  of `residualRemainder`.
* `Papers.arxiv_2606_20972.norm_rieszRep_le_mul_discrete_add_remainder`,
  `Papers.arxiv_2606_20972.norm_sub_le_inv_alpha_mul_remainder_bound`: remainder-based error
  upper bounds.
* `Papers.arxiv_2606_20972.norm_sub_le_inv_alpha_mul_riesz_discrepancy_bound`: Riesz-discrepancy
  error upper bound.
* `Papers.arxiv_2606_20972.inner_rieszRep_sub_discreteRieszRep_eq`: Riesz discrepancy
  inner-product identity.
* `Papers.arxiv_2606_20972.riesz_discrepancy_bound_le_remainder_bound`,
  `Papers.arxiv_2606_20972.remainder_bound_le_riesz_discrepancy_bound`: equivalence inequalities
  between the two error upper bounds.

## Source correspondence

Corresponds to `ex_article.tex`, Section 4
(`\label{sec: Error estimates}`, lines 476–562):
* `\eqref{Eq: error bound osc}`: `residualRemainder`, `residualRemainder_eq_sSup_ne_zero`,
  `norm_rieszRep_le_mul_discrete_add_remainder`, `norm_sub_le_inv_alpha_mul_remainder_bound`.
* `\eqref{Eq: true error upper bound}`: `norm_sub_le_inv_alpha_mul_riesz_discrepancy_bound`.
* Lemma `\ref{lem: Riesz disc identity}`: `inner_rieszRep_sub_discreteRieszRep_eq`.
* Proposition (Equivalence of two upper bounds), `\eqref{Eq: equiv1}`, `\eqref{Eq: equiv2}`:
  `norm_rieszRep_sub_discreteRieszRep_le`, `riesz_discrepancy_bound_le_remainder_bound`,
  `residualRemainder_le`, `remainder_bound_le_riesz_discrepancy_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2606_20972

section ResidualRemainderSeminormed

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- Residual remainder `ℛ_k(u - w)` associated with a continuous linear operator `π_k : V →L[ℝ] V`,
defined as the dual norm of the linear functional `v ↦ b (u - w) (v - π_k v)`. -/
def residualRemainder (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (π_k : V →L[ℝ] V) (w : U) : ℝ :=
  ‖(b (u - w)).comp (ContinuousLinearMap.id ℝ V - π_k)‖

/-- Definitional unfolding of `residualRemainder`. -/
lemma residualRemainder_def (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (π_k : V →L[ℝ] V) (w : U) :
    residualRemainder b u π_k w =
      ‖(b (u - w)).comp (ContinuousLinearMap.id ℝ V - π_k)‖ := by rfl

/-- The residual remainder `residualRemainder b u π_k w` is nonnegative. -/
theorem residualRemainder_nonneg (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (π_k : V →L[ℝ] V) (w : U) :
    0 ≤ residualRemainder b u π_k w := by
  rw [residualRemainder_def]
  exact norm_nonneg _

/-- At `w = u`, the residual remainder vanishes. -/
@[simp]
theorem residualRemainder_self (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (π_k : V →L[ℝ] V) :
    residualRemainder b u π_k u = 0 := by
  simp [residualRemainder_def]

/-- Pointwise bound `|b (u - w) (v - π_k v)| ≤ residualRemainder b u π_k w * ‖v‖`. -/
theorem abs_bilin_sub_apply_sub_le (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (π_k : V →L[ℝ] V)
    (w : U) (v : V) :
    |b (u - w) (v - π_k v)| ≤ residualRemainder b u π_k w * ‖v‖ := by
  rw [residualRemainder_def, ← Real.norm_eq_abs]
  exact ((b (u - w)).comp (ContinuousLinearMap.id ℝ V - π_k)).le_opNorm v

/-- Operator-norm upper bound on the residual remainder:
`residualRemainder b u π_k w ≤ ‖b (u - w)‖ * ‖ContinuousLinearMap.id ℝ V - π_k‖`. -/
theorem residualRemainder_le_mul_opNorm (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (π_k : V →L[ℝ] V)
    (w : U) :
    residualRemainder b u π_k w ≤ ‖b (u - w)‖ * ‖ContinuousLinearMap.id ℝ V - π_k‖ := by
  rw [residualRemainder_def]
  exact (b (u - w)).opNorm_comp_le (ContinuousLinearMap.id ℝ V - π_k)

/-- Upper bound on the residual remainder when `b` is bounded with constant `μ > 0`. -/
theorem residualRemainder_le_isBoundedBilinWith {b : U →L[ℝ] V →L[ℝ] ℝ} {μ : ℝ}
    (hb : IsBoundedBilinWith b μ) (u : U) (π_k : V →L[ℝ] V) (w : U) :
    residualRemainder b u π_k w ≤ μ * ‖u - w‖ * ‖ContinuousLinearMap.id ℝ V - π_k‖ := by
  calc residualRemainder b u π_k w
      ≤ ‖b (u - w)‖ * ‖ContinuousLinearMap.id ℝ V - π_k‖ :=
        residualRemainder_le_mul_opNorm b u π_k w
    _ ≤ μ * ‖u - w‖ * ‖ContinuousLinearMap.id ℝ V - π_k‖ := by
        gcongr
        exact hb.norm_apply_le (u - w)

end ResidualRemainderSeminormed

section ResidualRemainderNormed

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Nonzero-supremum formulation of the residual remainder:
`residualRemainder b u π_k w = sSup { b (u - w) (v - π_k v) / ‖v‖ | v ≠ 0 }`. -/
theorem residualRemainder_eq_sSup_ne_zero (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U)
    (π_k : V →L[ℝ] V) (w : U) :
    residualRemainder b u π_k w =
      sSup ((fun v : {v : V // v ≠ 0} ↦ b (u - w) (v.1 - π_k v.1) / ‖v.1‖) '' Set.univ) := by
  rw [residualRemainder_def, dualNorm_eq_sSup_ne_zero]
  rfl

end ResidualRemainderNormed

section ErrorUpperBounds

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Upper bound on the continuous Riesz representative norm via the discrete Riesz norm and the
residual remainder:
`‖rieszRep b l w‖ ≤ C_π * ‖discreteRieszRep b l V_k w‖ + residualRemainder b u π_k w`. -/
theorem norm_rieszRep_le_mul_discrete_add_remainder {b : U →L[ℝ] V →L[ℝ] ℝ} {α C_π : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hC : 0 < C_π) (hπ_mem : ∀ v : V, π_k v ∈ V_k)
    (hπ_bound : ∀ v : V, ‖π_k v‖ ≤ C_π * ‖v‖) (w : U) :
    ‖rieszRep b l w‖ ≤
      C_π * ‖discreteRieszRep b l V_k w‖ +
        residualRemainder b (exactSolution b hα hnd l) π_k w := by
  set u := exactSolution b hα hnd l
  set φ := rieszRep b l w
  set φ_k := discreteRieszRep b l V_k w
  set rem := residualRemainder b u π_k w
  rcases eq_or_ne φ 0 with hφ0 | hφ_ne
  · rw [hφ0, norm_zero]
    exact add_nonneg (mul_nonneg hC.le (norm_nonneg φ_k)) (residualRemainder_nonneg b u π_k w)
  · have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ_ne
    have hsplit : ‖φ‖ ^ 2 = ⟪φ_k, π_k φ⟫_ℝ + b (u - w) (φ - π_k φ) := by
      calc ‖φ‖ ^ 2 = ⟪φ, φ⟫_ℝ := (real_inner_self_eq_norm_sq φ).symm
        _ = residual b l w φ := inner_rieszRep_eq_residual b l w φ
        _ = b (u - w) φ := by rw [residual_eq_bilin_sub b hα hnd l w]
        _ = b (u - w) (π_k φ + (φ - π_k φ)) := by rw [add_sub_cancel]
        _ = b (u - w) (π_k φ) + b (u - w) (φ - π_k φ) := map_add _ _ _
        _ = residual b l w (π_k φ) + b (u - w) (φ - π_k φ) := by
            rw [residual_eq_bilin_sub b hα hnd l w]
        _ = ⟪φ_k, π_k φ⟫_ℝ + b (u - w) (φ - π_k φ) := by
            rw [inner_discreteRieszRep_eq_residual b l V_k w (hπ_mem φ)]
    have h1 : ⟪φ_k, π_k φ⟫_ℝ ≤ C_π * ‖φ_k‖ * ‖φ‖ := by
      calc ⟪φ_k, π_k φ⟫_ℝ ≤ ‖φ_k‖ * ‖π_k φ‖ := real_inner_le_norm φ_k (π_k φ)
        _ ≤ ‖φ_k‖ * (C_π * ‖φ‖) :=
            mul_le_mul_of_nonneg_left (hπ_bound φ) (norm_nonneg φ_k)
        _ = C_π * ‖φ_k‖ * ‖φ‖ := by ring
    have h2 : b (u - w) (φ - π_k φ) ≤ rem * ‖φ‖ :=
      (le_abs_self _).trans (abs_bilin_sub_apply_sub_le b u π_k w φ)
    have hsq : ‖φ‖ * ‖φ‖ ≤ (C_π * ‖φ_k‖ + rem) * ‖φ‖ := by
      calc ‖φ‖ * ‖φ‖ = ‖φ‖ ^ 2 := (sq ‖φ‖).symm
        _ = ⟪φ_k, π_k φ⟫_ℝ + b (u - w) (φ - π_k φ) := hsplit
        _ ≤ C_π * ‖φ_k‖ * ‖φ‖ + rem * ‖φ‖ := add_le_add h1 h2
        _ = (C_π * ‖φ_k‖ + rem) * ‖φ‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- First error upper bound via the discrete Riesz norm and residual remainder:
`‖u - w‖ ≤ (1 / α) * (C_π * ‖discreteRieszRep b l V_k w‖ + residualRemainder b u π_k w)`. -/
theorem norm_sub_le_inv_alpha_mul_remainder_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {α C_π : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hC : 0 < C_π) (hπ_mem : ∀ v : V, π_k v ∈ V_k)
    (hπ_bound : ∀ v : V, ‖π_k v‖ ≤ C_π * ‖v‖) (w : U) :
    ‖exactSolution b hα hnd l - w‖ ≤
      (1 / α) * (C_π * ‖discreteRieszRep b l V_k w‖ +
        residualRemainder b (exactSolution b hα hnd l) π_k w) := by
  have hrob := (robust_error_bounds (isBoundedBilinWith_max_opNorm_one b) hα hnd l w).2
  have hrem := norm_rieszRep_le_mul_discrete_add_remainder hα hnd l V_k π_k hC hπ_mem hπ_bound w
  exact hrob.trans (mul_le_mul_of_nonneg_left hrem (one_div_nonneg.mpr hα.pos.le))

/-- Second error upper bound via the discrete Riesz norm and Riesz discrepancy:
`‖u - w‖ ≤ (1 / α) * (‖discreteRieszRep b l V_k w‖ +`
`‖rieszRep b l w - discreteRieszRep b l V_k w‖)`. -/
theorem norm_sub_le_inv_alpha_mul_riesz_discrepancy_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (w : U) :
    ‖exactSolution b hα hnd l - w‖ ≤
      (1 / α) * (‖discreteRieszRep b l V_k w‖ +
        ‖rieszRep b l w - discreteRieszRep b l V_k w‖) := by
  have hrob := (robust_error_bounds (isBoundedBilinWith_max_opNorm_one b) hα hnd l w).2
  have htri : ‖rieszRep b l w‖ ≤
      ‖discreteRieszRep b l V_k w‖ + ‖rieszRep b l w - discreteRieszRep b l V_k w‖ := by
    calc ‖rieszRep b l w‖
        = ‖discreteRieszRep b l V_k w + (rieszRep b l w - discreteRieszRep b l V_k w)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖discreteRieszRep b l V_k w‖ + ‖rieszRep b l w - discreteRieszRep b l V_k w‖ :=
          norm_add_le _ _
  exact hrob.trans (mul_le_mul_of_nonneg_left htri (one_div_nonneg.mpr hα.pos.le))

end ErrorUpperBounds

section EquivalenceOfBounds

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Riesz discrepancy inner-product identity:
`⟪rieszRep b l w - discreteRieszRep b l V_k w, v⟫_ℝ =`
`b (u - w) (v - π_k v) - ⟪discreteRieszRep b l V_k w, v - π_k v⟫_ℝ`. -/
theorem inner_rieszRep_sub_discreteRieszRep_eq {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hπ_mem : ∀ v : V, π_k v ∈ V_k) (w : U) (v : V) :
    ⟪rieszRep b l w - discreteRieszRep b l V_k w, v⟫_ℝ =
      b (exactSolution b hα hnd l - w) (v - π_k v) -
        ⟪discreteRieszRep b l V_k w, v - π_k v⟫_ℝ := by
  set u := exactSolution b hα hnd l
  set φ := rieszRep b l w
  set φ_k := discreteRieszRep b l V_k w
  have h1 : ⟪φ - φ_k, v⟫_ℝ = ⟪φ, v⟫_ℝ - ⟪φ_k, v⟫_ℝ := inner_sub_left φ φ_k v
  have h2 : ⟪φ_k, v⟫_ℝ = ⟪φ_k, v - π_k v⟫_ℝ + ⟪φ_k, π_k v⟫_ℝ := by
    calc ⟪φ_k, v⟫_ℝ = ⟪φ_k, (v - π_k v) + π_k v⟫_ℝ := by rw [sub_add_cancel]
      _ = ⟪φ_k, v - π_k v⟫_ℝ + ⟪φ_k, π_k v⟫_ℝ := inner_add_right φ_k (v - π_k v) (π_k v)
  have h3 : ⟪φ, v⟫_ℝ = b (u - w) v := by
    rw [inner_rieszRep_eq_residual, residual_eq_bilin_sub b hα hnd l w]
  have h4 : ⟪φ_k, π_k v⟫_ℝ = b (u - w) (π_k v) := by
    rw [inner_discreteRieszRep_eq_residual b l V_k w (hπ_mem v),
      residual_eq_bilin_sub b hα hnd l w]
  have h5 : b (u - w) (v - π_k v) = b (u - w) v - b (u - w) (π_k v) := map_sub _ _ _
  linarith

/-- Upper bound on the Riesz discrepancy in terms of the residual remainder and discrete Riesz
norm:
`‖rieszRep b l w - discreteRieszRep b l V_k w‖ ≤`
`residualRemainder b u π_k w + ‖id - π_k‖ * ‖discreteRieszRep b l V_k w‖`. -/
theorem norm_rieszRep_sub_discreteRieszRep_le {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hπ_mem : ∀ v : V, π_k v ∈ V_k) (w : U) :
    ‖rieszRep b l w - discreteRieszRep b l V_k w‖ ≤
      residualRemainder b (exactSolution b hα hnd l) π_k w +
        ‖ContinuousLinearMap.id ℝ V - π_k‖ * ‖discreteRieszRep b l V_k w‖ := by
  set u := exactSolution b hα hnd l
  set φ_k := discreteRieszRep b l V_k w
  set z := rieszRep b l w - φ_k
  set rem := residualRemainder b u π_k w
  set dπ := ‖ContinuousLinearMap.id ℝ V - π_k‖
  rcases eq_or_ne z 0 with hz0 | hz_ne
  · rw [hz0, norm_zero]
    exact add_nonneg (residualRemainder_nonneg b u π_k w)
      (mul_nonneg (norm_nonneg _) (norm_nonneg φ_k))
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
    have h1 : b (u - w) (z - π_k z) ≤ rem * ‖z‖ :=
      (le_abs_self _).trans (abs_bilin_sub_apply_sub_le b u π_k w z)
    have h2 : -⟪φ_k, z - π_k z⟫_ℝ ≤ dπ * ‖φ_k‖ * ‖z‖ := by
      calc -⟪φ_k, z - π_k z⟫_ℝ ≤ |⟪φ_k, z - π_k z⟫_ℝ| := neg_le_abs _
        _ ≤ ‖φ_k‖ * ‖z - π_k z‖ := abs_real_inner_le_norm φ_k (z - π_k z)
        _ ≤ ‖φ_k‖ * (dπ * ‖z‖) :=
            mul_le_mul_of_nonneg_left
              ((ContinuousLinearMap.id ℝ V - π_k).le_opNorm z) (norm_nonneg φ_k)
        _ = dπ * ‖φ_k‖ * ‖z‖ := by ring
    have hsq : ‖z‖ * ‖z‖ ≤ (rem + dπ * ‖φ_k‖) * ‖z‖ := by
      calc ‖z‖ * ‖z‖ = ‖z‖ ^ 2 := (sq ‖z‖).symm
        _ = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
        _ = b (u - w) (z - π_k z) - ⟪φ_k, z - π_k z⟫_ℝ :=
            inner_rieszRep_sub_discreteRieszRep_eq hα hnd l V_k π_k hπ_mem w z
        _ = b (u - w) (z - π_k z) + -⟪φ_k, z - π_k z⟫_ℝ := sub_eq_add_neg _ _
        _ ≤ rem * ‖z‖ + dπ * ‖φ_k‖ * ‖z‖ := add_le_add h1 h2
        _ = (rem + dπ * ‖φ_k‖) * ‖z‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- First equivalence inequality comparing the Riesz-discrepancy upper bound with the
residual-remainder upper bound. -/
theorem riesz_discrepancy_bound_le_remainder_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hπ_mem : ∀ v : V, π_k v ∈ V_k) (w : U) :
    ‖rieszRep b l w - discreteRieszRep b l V_k w‖ + ‖discreteRieszRep b l V_k w‖ ≤
      residualRemainder b (exactSolution b hα hnd l) π_k w +
        (1 + ‖ContinuousLinearMap.id ℝ V - π_k‖) * ‖discreteRieszRep b l V_k w‖ := by
  have h := norm_rieszRep_sub_discreteRieszRep_le hα hnd l V_k π_k hπ_mem w
  linarith

/-- Upper bound on the residual remainder in terms of the Riesz discrepancy and discrete Riesz
norm:
`residualRemainder b u π_k w ≤`
`‖rieszRep b l w - discreteRieszRep b l V_k w‖ + ‖id - π_k‖ * ‖discreteRieszRep b l V_k w‖`. -/
theorem residualRemainder_le {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hπ_mem : ∀ v : V, π_k v ∈ V_k) (w : U) :
    residualRemainder b (exactSolution b hα hnd l) π_k w ≤
      ‖rieszRep b l w - discreteRieszRep b l V_k w‖ +
        ‖ContinuousLinearMap.id ℝ V - π_k‖ * ‖discreteRieszRep b l V_k w‖ := by
  set u := exactSolution b hα hnd l
  set φ_k := discreteRieszRep b l V_k w
  set z := rieszRep b l w - φ_k
  set dπ := ‖ContinuousLinearMap.id ℝ V - π_k‖
  rw [residualRemainder_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (add_nonneg (norm_nonneg z) (mul_nonneg (norm_nonneg _) (norm_nonneg φ_k))) fun v ↦ ?_
  have hid : ((b (u - w)).comp (ContinuousLinearMap.id ℝ V - π_k)) v =
      ⟪z, v⟫_ℝ + ⟪φ_k, v - π_k v⟫_ℝ := by
    have heq := inner_rieszRep_sub_discreteRieszRep_eq hα hnd l V_k π_k hπ_mem w v
    change b (u - w) (v - π_k v) = ⟪z, v⟫_ℝ + ⟪φ_k, v - π_k v⟫_ℝ
    linarith
  rw [hid, Real.norm_eq_abs]
  calc |⟪z, v⟫_ℝ + ⟪φ_k, v - π_k v⟫_ℝ|
      ≤ |⟪z, v⟫_ℝ| + |⟪φ_k, v - π_k v⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖z‖ * ‖v‖ + ‖φ_k‖ * ‖v - π_k v‖ :=
        add_le_add (abs_real_inner_le_norm z v) (abs_real_inner_le_norm φ_k (v - π_k v))
    _ ≤ ‖z‖ * ‖v‖ + ‖φ_k‖ * (dπ * ‖v‖) := by
        gcongr
        exact (ContinuousLinearMap.id ℝ V - π_k).le_opNorm v
    _ = (‖z‖ + dπ * ‖φ_k‖) * ‖v‖ := by ring

/-- Second equivalence inequality comparing the residual-remainder upper bound with the
Riesz-discrepancy upper bound. -/
theorem remainder_bound_le_riesz_discrepancy_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {α : ℝ}
    (hα : b.SatisfiesInfSupWith α) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V)
    (V_k : Submodule ℝ V) [V_k.HasOrthogonalProjection] (π_k : V →L[ℝ] V)
    (hπ_mem : ∀ v : V, π_k v ∈ V_k) (w : U) :
    residualRemainder b (exactSolution b hα hnd l) π_k w + ‖discreteRieszRep b l V_k w‖ ≤
      ‖rieszRep b l w - discreteRieszRep b l V_k w‖ +
        (1 + ‖ContinuousLinearMap.id ℝ V - π_k‖) * ‖discreteRieszRep b l V_k w‖ := by
  have h := residualRemainder_le hα hnd l V_k π_k hπ_mem w
  linarith

end EquivalenceOfBounds

section Witness

/-- Concrete non-degenerate witness on `EuclideanSpace ℝ (Fin 2)` with
`V_k = Submodule.span ℝ {EuclideanSpace.single 0 1}` and
`π_k = V_k.subtypeL.comp V_k.orthogonalProjectionOnto`, verifying projection constant `1`,
`∀ v, π_k v ∈ V_k`, non-vanishing residual remainder, and both equivalence inequalities. -/
theorem exists_nondegenerate_error_bounds_witness :
    ∃ (b : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (l : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)))
      (hα : b.SatisfiesInfSupWith 1) (hnd : b.IsAdjointNondegenerate)
      (V_k : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (_ : V_k.HasOrthogonalProjection)
      (π_k : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (w : EuclideanSpace ℝ (Fin 2)),
      V_k = Submodule.span ℝ {EuclideanSpace.single 0 1} ∧
      π_k = V_k.subtypeL.comp V_k.orthogonalProjectionOnto ∧
      (∀ v, π_k v ∈ V_k) ∧
      (∀ v, ‖π_k v‖ ≤ 1 * ‖v‖) ∧
      residualRemainder b (exactSolution b hα hnd l) π_k w ≠ 0 ∧
      ‖rieszRep b l w - discreteRieszRep b l V_k w‖ + ‖discreteRieszRep b l V_k w‖ ≤
        residualRemainder b (exactSolution b hα hnd l) π_k w +
          (1 + ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - π_k‖) *
            ‖discreteRieszRep b l V_k w‖ ∧
      residualRemainder b (exactSolution b hα hnd l) π_k w + ‖discreteRieszRep b l V_k w‖ ≤
        ‖rieszRep b l w - discreteRieszRep b l V_k w‖ +
          (1 + ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - π_k‖) *
            ‖discreteRieszRep b l V_k w‖ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  let e₁ : E := EuclideanSpace.single 1 1
  let b : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  let l : StrongDual ℝ E := InnerProductSpace.toDual ℝ E (e₀ + e₁)
  let V_k : Submodule ℝ E := Submodule.span ℝ {e₀}
  let π_k : E →L[ℝ] E := V_k.subtypeL.comp V_k.orthogonalProjectionOnto
  have hα : b.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
    refine ⟨zero_lt_one, fun u ↦ ?_⟩
    rw [one_mul]
    have hdu : b u = InnerProductSpace.toDual ℝ E u := rfl
    rw [hdu, (InnerProductSpace.toDual ℝ E).norm_map u]
  have hnd : b.IsAdjointNondegenerate := by
    rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
    intro v hv
    exact inner_self_eq_zero.mp (hv v)
  have hπ_mem : ∀ v : E, π_k v ∈ V_k := fun v ↦ (V_k.orthogonalProjectionOnto v).2
  have hπ_bound : ∀ v : E, ‖π_k v‖ ≤ 1 * ‖v‖ := by
    intro v
    rw [one_mul]
    exact V_k.norm_starProjection_apply_le v
  have hexact : exactSolution b hα hnd l = e₀ + e₁ := by
    symm
    refine eq_exactSolution b hα hnd fun v ↦ rfl
  have he₁_orth : e₁ ∈ V_kᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    rw [Submodule.mem_span_singleton] at hu
    obtain ⟨c, rfl⟩ := hu
    have h01 : ⟪e₁, e₀⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      simp [e₀, e₁]
    rw [inner_smul_right, h01, mul_zero]
  have hπe₁ : π_k e₁ = 0 := by
    change V_k.starProjection e₁ = 0
    refine V_k.eq_starProjection_of_mem_of_inner_eq_zero V_k.zero_mem fun v_k hv ↦ ?_
    rw [sub_zero]
    exact (Submodule.mem_orthogonal' V_k e₁).mp he₁_orth v_k hv
  have hrem_ne : residualRemainder b (exactSolution b hα hnd l) π_k 0 ≠ 0 := by
    intro hzero
    have he₁_norm : ‖e₁‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [e₁]
    have hbe₁ : b (exactSolution b hα hnd l - 0) (e₁ - π_k e₁) = 1 := by
      rw [hexact, sub_zero, hπe₁, sub_zero]
      change ⟪e₀ + e₁, e₁⟫_ℝ = 1
      rw [inner_add_left]
      have h01 : ⟪e₀, e₁⟫_ℝ = 0 := by
        rw [PiLp.inner_apply]
        simp [e₀, e₁]
      have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by
        rw [PiLp.inner_apply]
        simp [e₁]
      rw [h01, h11, zero_add]
    have hle := abs_bilin_sub_apply_sub_le b (exactSolution b hα hnd l) π_k 0 e₁
    rw [hbe₁, hzero, zero_mul, abs_one] at hle
    exact not_le_of_gt zero_lt_one hle
  exact ⟨b, l, hα, hnd, V_k, inferInstance, π_k, 0, rfl, rfl, hπ_mem, hπ_bound, hrem_ne,
    riesz_discrepancy_bound_le_remainder_bound hα hnd l V_k π_k hπ_mem 0,
    remainder_bound_le_riesz_discrepancy_bound hα hnd l V_k π_k hπ_mem 0⟩

end Witness

end Papers.arxiv_2606_20972
