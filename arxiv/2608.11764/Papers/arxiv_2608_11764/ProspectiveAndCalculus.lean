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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2608_11764.Defs

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Prospective Certificate, Compositional Gain Calculus, and Perturbation-Safe Ranking

This module formalizes the prospective error-control, variable-projection differentiation,
and perturbation-safe ranking results of Section 3 of Matthew Francis Dixon,
*Schur--Riesz Refinement for Variational Approximation* (`arXiv:2608.11764`):

- **Theorem 3.1 (`thm:prospective-certificate`)**: Stability transfer, residual contraction
  certificate `prospectiveCertRatio`, strict improvement before solving, and inf--sup error
  conversion (`prospective_stability_transfer`, `prospective_enrichment_certificate`,
  `prospective_enrichment_certificate_exists`, `prospective_enrichment_certificate_sInf`,
  `prospective_strict_improvement`, `prospective_infsup_error_bound`).
- **Theorem 3.2 (`thm:compositional-gain-calculus`) and
  Eq. (`eq:certified-compositional-discovery`)**:
  Fréchet derivative of the quotient Schur gain at constant rank, reparameterization invariance,
  compositional chain rule through finite-depth layers, continuity under constant rank, and
  existence of compact maximizers (`compositional_gain_hasFDerivAt`,
  `schurGain_comp_continuousLinearEquiv`, `hasFDerivAt_innovationOp_comp`,
  `hasFDerivAt_innovationOp_compositionalLayer`, `exists_maximizer_certified_discovery`).
- **Proposition 3.4 (`prop:main-safe-ranking`)**: Perturbation-safe ranking margin `rankingMargin`
  and its positive-improvement and strict-ranking consequences (`perturbation_safe_ranking_bound`,
  `positive_gain_of_ranking_margin`, `strict_ranking_of_margin_separation`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2608_11764

open scoped InnerProductSpace

/-! ## Section 3.1: Prospective Operator-Coordinate Enrichment Certificate (Theorem 3.1) -/

section ProspectiveCertificate

variable {X Y E : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Prospective residual contraction ratio `√(1 - γ) + (ε_C / √A_C) √γ`. -/
noncomputable def prospectiveCertRatio (A_C ε_C γ : ℝ) : ℝ :=
  Real.sqrt (1 - γ) + (ε_C / Real.sqrt A_C) * Real.sqrt γ

theorem prospectiveCertRatio_def (A_C ε_C γ : ℝ) :
    prospectiveCertRatio A_C ε_C γ =
      Real.sqrt (1 - γ) + (ε_C / Real.sqrt A_C) * Real.sqrt γ := by
  rfl

/-- Stability transfer: a quotient lower singular-value bound `√A_C * ‖z‖ ≤ ‖Q z‖` on `(ker Q)ᗮ`
transfers under perturbation `‖Q_hat - Q‖ ≤ ε_C` to `(√A_C - ε_C) * ‖z‖ ≤ ‖Q_hat z‖` on
`(ker Q)ᗮ`. -/
theorem prospective_stability_transfer
    (Q Q_hat : E →L[ℝ] Y) {A_C ε_C : ℝ}
    (hlow : ∀ z ∈ (LinearMap.ker Q.toLinearMap)ᗮ, Real.sqrt A_C * ‖z‖ ≤ ‖Q z‖)
    (hpert : ‖Q_hat - Q‖ ≤ ε_C) :
    ∀ z ∈ (LinearMap.ker Q.toLinearMap)ᗮ, (Real.sqrt A_C - ε_C) * ‖z‖ ≤ ‖Q_hat z‖ := by
  intro z hz
  have htri : ‖Q z‖ ≤ ‖Q_hat z‖ + ‖(Q_hat - Q) z‖ := by
    have hsplit : Q z = Q_hat z - (Q_hat - Q) z := by
      simp
    calc
      ‖Q z‖ = ‖Q_hat z - (Q_hat - Q) z‖ := by rw [hsplit]
      _ ≤ ‖Q_hat z‖ + ‖(Q_hat - Q) z‖ := norm_sub_le _ _
  have hdiff : ‖(Q_hat - Q) z‖ ≤ ε_C * ‖z‖ := by
    calc
      ‖(Q_hat - Q) z‖ ≤ ‖Q_hat - Q‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
      _ ≤ ε_C * ‖z‖ := mul_le_mul_of_nonneg_right hpert (norm_nonneg z)
  have hQz := hlow z hz
  linarith

/-- On the quotient space where `ker Q = ⊥`, if `ε_C < √A_C` then the perturbed innovation
operator `Q_hat` satisfies the uniform lower bound `(√A_C - ε_C) * ‖z‖ ≤ ‖Q_hat z‖` and is
injective. -/
theorem prospective_injective_of_ker_eq_bot
    (Q Q_hat : E →L[ℝ] Y) {A_C ε_C : ℝ}
    (hker : LinearMap.ker Q.toLinearMap = ⊥)
    (hlow : ∀ z ∈ (LinearMap.ker Q.toLinearMap)ᗮ, Real.sqrt A_C * ‖z‖ ≤ ‖Q z‖)
    (hpert : ‖Q_hat - Q‖ ≤ ε_C) (hε : ε_C < Real.sqrt A_C) :
    Function.Injective Q_hat ∧ ∀ z : E, (Real.sqrt A_C - ε_C) * ‖z‖ ≤ ‖Q_hat z‖ := by
  have hall : ∀ z : E, (Real.sqrt A_C - ε_C) * ‖z‖ ≤ ‖Q_hat z‖ := by
    intro z
    have hz : z ∈ (LinearMap.ker Q.toLinearMap)ᗮ := by
      rw [hker, Submodule.bot_orthogonal_eq_top]
      trivial
    exact prospective_stability_transfer Q Q_hat hlow hpert z hz
  refine ⟨?_, hall⟩
  intro x y hxy
  have h0 : (Real.sqrt A_C - ε_C) * ‖x - y‖ ≤ 0 := by
    calc
      (Real.sqrt A_C - ε_C) * ‖x - y‖ ≤ ‖Q_hat (x - y)‖ := hall (x - y)
      _ = ‖Q_hat x - Q_hat y‖ := by rw [map_sub]
      _ = 0 := by rw [hxy, sub_self, norm_zero]
  have hpos : 0 < Real.sqrt A_C - ε_C := sub_pos.mpr hε
  have hnorm : ‖x - y‖ = 0 := by
    nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- Unnormalized prospective residual bound at the ideal optimal coefficient `z* = D† (Q* r_m)`. -/
private theorem prospective_test_vector_bound [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C C_hat : E →L[ℝ] X) (g : Y)
    {A_C ε_C : ℝ} (hA : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp Z_m T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp Z_m T C z‖)
    (hpert : ‖innovationOp Z_m T C_hat - innovationOp Z_m T C‖ ≤ ε_C)
    (hr : minresResidual Z_m g ≠ 0) :
    let Q := innovationOp Z_m T C
    let Q_hat := innovationOp Z_m T C_hat
    let r_m := minresResidual Z_m g
    let z_star := (schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r_m)
    let γ := schurGain Q r_m / ‖r_m‖ ^ 2
    ‖r_m - Q_hat z_star‖ ≤ prospectiveCertRatio A_C ε_C γ * ‖r_m‖ := by
  intro Q Q_hat r_m z_star γ
  have hr_pos : 0 < ‖r_m‖ := norm_pos_iff.mpr hr
  have hr_sq_pos : 0 < ‖r_m‖ ^ 2 := sq_pos_of_pos hr_pos
  have hsqrtA_pos : 0 < Real.sqrt A_C := Real.sqrt_pos.mpr hA
  have hz_mem : z_star ∈ (LinearMap.ker Q.toLinearMap)ᗮ :=
    moorePenroseInverse_schurGram_mem_ker_orthogonal Q _
  have hQz_proj : Q z_star = (LinearMap.range Q.toLinearMap).starProjection r_m :=
    (starProjection_range_eq_apply_moorePenrose Q r_m).symm
  have hQz_sq : ‖Q z_star‖ ^ 2 = schurGain Q r_m := by
    rw [hQz_proj, norm_sq_starProjection_range_eq_schurGain]
  have hG_nn : 0 ≤ schurGain Q r_m := schurGain_nonneg Q r_m
  have hQz_norm : ‖Q z_star‖ = Real.sqrt (schurGain Q r_m) := by
    rw [← hQz_sq, Real.sqrt_sq (norm_nonneg _)]
  have hz_bound : ‖z_star‖ ≤ Real.sqrt (schurGain Q r_m) / Real.sqrt A_C := by
    rw [le_div_iff₀ hsqrtA_pos, mul_comm]
    calc
      Real.sqrt A_C * ‖z_star‖ ≤ ‖Q z_star‖ := hlow z_star hz_mem
      _ = Real.sqrt (schurGain Q r_m) := hQz_norm
  have h_ideal_sq : ‖r_m - Q z_star‖ ^ 2 = ‖r_m‖ ^ 2 - schurGain Q r_m := by
    have _ : FiniteDimensional ℝ (LinearMap.range Q.toLinearMap) :=
      LinearMap.finiteDimensional_range Q.toLinearMap
    have hpyth := norm_minresResidual_sq (LinearMap.range Q.toLinearMap) r_m
    rw [minresResidual_def, ← hQz_proj, hQz_sq] at hpyth
    exact hpyth
  have h_one_sub_γ : 0 ≤ 1 - γ := by
    have hle : schurGain Q r_m ≤ ‖r_m‖ ^ 2 := by
      linarith [sq_nonneg ‖r_m - Q z_star‖, h_ideal_sq]
    have hγ_le : γ ≤ 1 := (div_le_one hr_sq_pos).mpr hle
    linarith
  have h_ideal_norm : ‖r_m - Q z_star‖ = Real.sqrt (1 - γ) * ‖r_m‖ := by
    have hsq_eq : ‖r_m - Q z_star‖ ^ 2 = (1 - γ) * ‖r_m‖ ^ 2 := by
      rw [h_ideal_sq]
      dsimp only [γ]
      field_simp [hr_sq_pos.ne']
    rw [← Real.sqrt_sq (norm_nonneg (r_m - Q z_star)), hsq_eq,
      Real.sqrt_mul h_one_sub_γ, Real.sqrt_sq hr_pos.le]
  have hγ_nn : 0 ≤ γ := div_nonneg hG_nn hr_sq_pos.le
  have hsqrtG : Real.sqrt (schurGain Q r_m) = Real.sqrt γ * ‖r_m‖ := by
    have hG_eq : schurGain Q r_m = γ * ‖r_m‖ ^ 2 := by
      dsimp only [γ]
      field_simp [hr_sq_pos.ne']
    rw [hG_eq, Real.sqrt_mul hγ_nn, Real.sqrt_sq hr_pos.le]
  have hε_nn : 0 ≤ ε_C := (norm_nonneg _).trans hpert
  have h_pert_term : ‖(Q_hat - Q) z_star‖ ≤ (ε_C / Real.sqrt A_C) * Real.sqrt γ * ‖r_m‖ := by
    calc
      ‖(Q_hat - Q) z_star‖ ≤ ‖Q_hat - Q‖ * ‖z_star‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε_C * ‖z_star‖ := mul_le_mul_of_nonneg_right hpert (norm_nonneg _)
      _ ≤ ε_C * (Real.sqrt (schurGain Q r_m) / Real.sqrt A_C) :=
        mul_le_mul_of_nonneg_left hz_bound hε_nn
      _ = (ε_C / Real.sqrt A_C) * Real.sqrt (schurGain Q r_m) := by ring
      _ = (ε_C / Real.sqrt A_C) * Real.sqrt γ * ‖r_m‖ := by rw [hsqrtG]; ring
  have hsplit : r_m - Q_hat z_star = (r_m - Q z_star) - (Q_hat - Q) z_star := by
    simp only [sub_apply]
    abel
  calc
    ‖r_m - Q_hat z_star‖ = ‖(r_m - Q z_star) - (Q_hat - Q) z_star‖ := by rw [hsplit]
    _ ≤ ‖r_m - Q z_star‖ + ‖(Q_hat - Q) z_star‖ := norm_sub_le _ _
    _ ≤ Real.sqrt (1 - γ) * ‖r_m‖ + (ε_C / Real.sqrt A_C) * Real.sqrt γ * ‖r_m‖ := by
      rw [h_ideal_norm]
      linarith
    _ = prospectiveCertRatio A_C ε_C γ * ‖r_m‖ := by
      rw [prospectiveCertRatio_def]
      ring

/-- Prospective operator-coordinate enrichment certificate: the enriched minimum residual after
adjoining `range (T ∘ C_hat)` contracts relative to `‖r_m‖` by at most
`prospectiveCertRatio A_C ε_C γ`. -/
theorem prospective_enrichment_certificate [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C C_hat : E →L[ℝ] X)
    [(Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap).HasOrthogonalProjection]
    (g : Y) {A_C ε_C : ℝ} (hA : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp Z_m T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp Z_m T C z‖)
    (hpert : ‖innovationOp Z_m T C_hat - innovationOp Z_m T C‖ ≤ ε_C)
    (hr : minresResidual Z_m g ≠ 0) :
    ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ /
        ‖minresResidual Z_m g‖ ≤
      prospectiveCertRatio A_C ε_C
        (schurGain (innovationOp Z_m T C) (minresResidual Z_m g) /
          ‖minresResidual Z_m g‖ ^ 2) := by
  set Q := innovationOp Z_m T C
  set Q_hat := innovationOp Z_m T C_hat
  set r_m := minresResidual Z_m g
  set z_star := (schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r_m)
  set γ := schurGain Q r_m / ‖r_m‖ ^ 2
  have hmem : Z_m.starProjection g + Q_hat z_star ∈
      Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap := by
    rw [sup_range_comp_eq_sup_range_innovationOp Z_m T C_hat]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Z_m.starProjection_apply_mem g))
      (Submodule.mem_sup_right ⟨z_star, rfl⟩)
  have hmin : ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ ≤
      ‖r_m - Q_hat z_star‖ := by
    have hsub : g - (Z_m.starProjection g + Q_hat z_star) = r_m - Q_hat z_star := by
      dsimp only [r_m]
      rw [minresResidual_def]
      abel
    rw [← hsub]
    exact norm_minresResidual_le _ g hmem
  have hbound := prospective_test_vector_bound Z_m T C C_hat g hA hlow hpert hr
  have hr_pos : 0 < ‖r_m‖ := norm_pos_iff.mpr hr
  rw [div_le_iff₀ hr_pos]
  exact hmin.trans hbound

/-- Explicit trial-space witness for the prospective certificate when `Z_m = T(V_m)`: there exists
`w ∈ V_m ⊔ range C_hat` achieving `‖g - T w‖ / ‖r_m‖ ≤ prospectiveCertRatio A_C ε_C γ`. -/
theorem prospective_enrichment_certificate_exists [CompleteSpace Y] [FiniteDimensional ℝ E]
    (V_m : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V_m.map T.toLinearMap).HasOrthogonalProjection]
    (C C_hat : E →L[ℝ] X) (g : Y) {A_C ε_C : ℝ} (hA : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp (V_m.map T.toLinearMap) T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp (V_m.map T.toLinearMap) T C z‖)
    (hpert : ‖innovationOp (V_m.map T.toLinearMap) T C_hat -
      innovationOp (V_m.map T.toLinearMap) T C‖ ≤ ε_C)
    (hr : minresResidual (V_m.map T.toLinearMap) g ≠ 0) :
    ∃ w ∈ V_m ⊔ LinearMap.range C_hat.toLinearMap,
      ‖g - T w‖ / ‖minresResidual (V_m.map T.toLinearMap) g‖ ≤
        prospectiveCertRatio A_C ε_C
          (schurGain (innovationOp (V_m.map T.toLinearMap) T C)
            (minresResidual (V_m.map T.toLinearMap) g) /
            ‖minresResidual (V_m.map T.toLinearMap) g‖ ^ 2) := by
  set Z_m := V_m.map T.toLinearMap
  set Q := innovationOp Z_m T C
  set Q_hat := innovationOp Z_m T C_hat
  set r_m := minresResidual Z_m g
  set z_star := (schurGram Q).toLinearMap.moorePenroseInverse (schurResidual Q r_m)
  rcases Z_m.starProjection_apply_mem g with ⟨v₀, hv₀, hv₀_eq⟩
  rcases Z_m.starProjection_apply_mem (T (C_hat z_star)) with ⟨v₁, hv₁, hv₁_eq⟩
  refine ⟨(v₀ - v₁) + C_hat z_star,
    Submodule.add_mem _ (Submodule.mem_sup_left (V_m.sub_mem hv₀ hv₁))
      (Submodule.mem_sup_right ⟨z_star, rfl⟩), ?_⟩
  have hTw : T ((v₀ - v₁) + C_hat z_star) = Z_m.starProjection g + Q_hat z_star := by
    have hQhat : Q_hat z_star = T (C_hat z_star) - Z_m.starProjection (T (C_hat z_star)) := by
      dsimp only [Q_hat]
      rw [innovationOp_apply]
      exact eq_sub_of_add_eq' (Z_m.starProjection_add_starProjection_orthogonal (T (C_hat z_star)))
    rw [map_add, map_sub, show T v₀ = Z_m.starProjection g from hv₀_eq,
      show T v₁ = Z_m.starProjection (T (C_hat z_star)) from hv₁_eq, hQhat]
    abel
  have hsub : g - T ((v₀ - v₁) + C_hat z_star) = r_m - Q_hat z_star := by
    rw [hTw]
    dsimp only [r_m]
    rw [minresResidual_def]
    abel
  rw [hsub, div_le_iff₀ (norm_pos_iff.mpr hr)]
  exact prospective_test_vector_bound Z_m T C C_hat g hA hlow hpert hr

/-- Infimum formulation of the prospective enrichment certificate on the trial space
`V_m + C_hat(E)`. -/
theorem prospective_enrichment_certificate_sInf [CompleteSpace Y] [FiniteDimensional ℝ E]
    (V_m : Submodule ℝ X) (T : X →L[ℝ] Y)
    [(V_m.map T.toLinearMap).HasOrthogonalProjection]
    (C C_hat : E →L[ℝ] X) (g : Y) {A_C ε_C : ℝ} (hA : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp (V_m.map T.toLinearMap) T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp (V_m.map T.toLinearMap) T C z‖)
    (hpert : ‖innovationOp (V_m.map T.toLinearMap) T C_hat -
      innovationOp (V_m.map T.toLinearMap) T C‖ ≤ ε_C)
    (hr : minresResidual (V_m.map T.toLinearMap) g ≠ 0) :
    sInf {t : ℝ | ∃ w ∈ V_m ⊔ LinearMap.range C_hat.toLinearMap, t = ‖g - T w‖} /
        ‖minresResidual (V_m.map T.toLinearMap) g‖ ≤
      prospectiveCertRatio A_C ε_C
        (schurGain (innovationOp (V_m.map T.toLinearMap) T C)
          (minresResidual (V_m.map T.toLinearMap) g) /
          ‖minresResidual (V_m.map T.toLinearMap) g‖ ^ 2) := by
  rcases prospective_enrichment_certificate_exists V_m T C C_hat g hA hlow hpert hr with
    ⟨w, hw, hbound⟩
  have hbdd : BddBelow {t : ℝ | ∃ w' ∈ V_m ⊔ LinearMap.range C_hat.toLinearMap, t = ‖g - T w'‖} :=
    ⟨0, by rintro t ⟨w', _, rfl⟩; exact norm_nonneg _⟩
  have hle : sInf {t : ℝ | ∃ w' ∈ V_m ⊔ LinearMap.range C_hat.toLinearMap, t = ‖g - T w'‖} ≤
      ‖g - T w‖ :=
    csInf_le hbdd ⟨w, hw, rfl⟩
  have hr_pos : 0 < ‖minresResidual (V_m.map T.toLinearMap) g‖ := norm_pos_iff.mpr hr
  exact (div_le_div_of_nonneg_right hle hr_pos.le).trans hbound

/-- Strict residual improvement before solving: if `prospectiveCertRatio A_C ε_C γ < 1`, then the
computed enriched residual is strictly smaller than `‖r_m‖`. -/
theorem prospective_strict_improvement [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C C_hat : E →L[ℝ] X)
    [(Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap).HasOrthogonalProjection]
    (g : Y) {A_C ε_C : ℝ} (hA : 0 < A_C)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp Z_m T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp Z_m T C z‖)
    (hpert : ‖innovationOp Z_m T C_hat - innovationOp Z_m T C‖ ≤ ε_C)
    (hr : minresResidual Z_m g ≠ 0)
    (hcert : prospectiveCertRatio A_C ε_C
      (schurGain (innovationOp Z_m T C) (minresResidual Z_m g) /
        ‖minresResidual Z_m g‖ ^ 2) < 1) :
    ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ <
      ‖minresResidual Z_m g‖ := by
  have hle := prospective_enrichment_certificate Z_m T C C_hat g hA hlow hpert hr
  have hr_pos : 0 < ‖minresResidual Z_m g‖ := norm_pos_iff.mpr hr
  have hlt : ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ /
      ‖minresResidual Z_m g‖ < 1 := lt_of_le_of_lt hle hcert
  rwa [div_lt_one hr_pos] at hlt

/-- Inf--sup `X`-error conversion: dividing the prospective residual bound by the continuous
inf--sup constant `β > 0` yields an explicit error bound in the trial space `X`. -/
theorem prospective_infsup_error_bound [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (C C_hat : E →L[ℝ] X)
    [(Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap).HasOrthogonalProjection]
    (g : Y) {u u_hat : X} {A_C ε_C β : ℝ}
    (hA : 0 < A_C) (hβ : 0 < β)
    (hinfsup : ∀ x : X, β * ‖x‖ ≤ ‖T x‖)
    (hu : T u = g)
    (hu_hat : T u_hat = (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap).starProjection g)
    (hlow : ∀ z ∈ (LinearMap.ker (innovationOp Z_m T C).toLinearMap)ᗮ,
      Real.sqrt A_C * ‖z‖ ≤ ‖innovationOp Z_m T C z‖)
    (hpert : ‖innovationOp Z_m T C_hat - innovationOp Z_m T C‖ ≤ ε_C)
    (hr : minresResidual Z_m g ≠ 0) :
    ‖u - u_hat‖ ≤
      prospectiveCertRatio A_C ε_C
          (schurGain (innovationOp Z_m T C) (minresResidual Z_m g) /
            ‖minresResidual Z_m g‖ ^ 2) *
        ‖minresResidual Z_m g‖ / β := by
  have hcert := prospective_enrichment_certificate Z_m T C C_hat g hA hlow hpert hr
  have hr_pos : 0 < ‖minresResidual Z_m g‖ := norm_pos_iff.mpr hr
  have hres : ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ ≤
      prospectiveCertRatio A_C ε_C
        (schurGain (innovationOp Z_m T C) (minresResidual Z_m g) /
          ‖minresResidual Z_m g‖ ^ 2) * ‖minresResidual Z_m g‖ :=
    (div_le_iff₀ hr_pos).mp hcert
  have hTdiff : T (u - u_hat) =
      minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g := by
    rw [map_sub, hu, hu_hat, minresResidual_def]
  rw [le_div_iff₀ hβ, mul_comm]
  calc
    β * ‖u - u_hat‖ ≤ ‖T (u - u_hat)‖ := hinfsup (u - u_hat)
    _ = ‖minresResidual (Z_m ⊔ LinearMap.range (T.comp C_hat).toLinearMap) g‖ := by rw [hTdiff]
    _ ≤ _ := hres

end ProspectiveCertificate

/-! ## Section 3.2: Variable Projection in Quotient Coordinates (Theorem 3.2) -/

section CompositionalGainCalculus

variable {Θ X Y E H : Type*}
  [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Instance-independent congruence for `Submodule.starProjection`. -/
private theorem starProjection_congr {W₁ W₂ : Submodule ℝ Y}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (h : W₁ = W₂) (y : Y) : W₁.starProjection y = W₂.starProjection y := by
  refine starProjection_eq_of_mem_of_sub_mem_orthogonal W₁ ?_ ?_
  · rw [h]; exact W₂.starProjection_apply_mem y
  · rw [h]; exact W₂.sub_starProjection_mem_orthogonal y

/-- Reparameterization invariance: precomposing `Q` with any continuous linear automorphism
`R : E ≃L[ℝ] E` leaves the exact Schur gain unchanged. -/
theorem schurGain_comp_continuousLinearEquiv [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q : E →L[ℝ] Y) (R : E ≃L[ℝ] E) (r_m : Y) :
    schurGain (Q.comp R.toContinuousLinearMap) r_m = schurGain Q r_m := by
  have hrange : LinearMap.range (Q.comp R.toContinuousLinearMap).toLinearMap =
      LinearMap.range Q.toLinearMap := by
    ext y
    constructor
    · rintro ⟨e, rfl⟩
      exact ⟨R e, rfl⟩
    · rintro ⟨e, rfl⟩
      exact ⟨R.symm e, by simp⟩
  rw [← norm_sq_starProjection_range_eq_schurGain, ← norm_sq_starProjection_range_eq_schurGain,
    starProjection_congr hrange r_m]

/-- The real adjoint map `A ↦ A.adjoint` as a continuous `ℝ`-linear map. -/
private noncomputable def adjointCLM {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W] :
    (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) :=
  LinearMap.mkContinuous
    { toFun := fun A => A.adjoint
      map_add' := fun A B => map_add ContinuousLinearMap.adjoint A B
      map_smul' := fun c A => by
        change ContinuousLinearMap.adjoint (c • A) = c • ContinuousLinearMap.adjoint A
        rw [map_smul] }
    1
    (fun A => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint A).le)

private theorem adjointCLM_apply {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (A : V →L[ℝ] W) :
    adjointCLM A = A.adjoint :=
  rfl

/-- An injective continuous linear endomorphism of a finite-dimensional real normed space is a
unit in the operator ring `V →L[ℝ] V`. -/
private theorem isUnit_of_injective_finDim {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →L[ℝ] V} (hinj : Function.Injective A) : IsUnit A := by
  have hbij : Function.Bijective A.toLinearMap :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : V ≃ₗ[ℝ] V := LinearEquiv.ofBijective A.toLinearMap hbij
  let B : V →L[ℝ] V := e.symm.toLinearMap.toContinuousLinearMap
  have hAB : A * B = 1 := by
    ext v
    exact e.apply_symm_apply v
  have hBA : B * A = 1 := by
    ext v
    exact e.symm_apply_apply v
  exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

/-- If `A` on a finite-dimensional inner product space `V` is a unit, then `Ring.inverse A`
agrees with the Moore--Penrose inverse of `A`. -/
private theorem moorePenroseInverse_eq_ringInverse_of_isUnit {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {A : V →L[ℝ] V} (hA : IsUnit A) (v : V) :
    A.toLinearMap.moorePenroseInverse v = Ring.inverse A v := by
  rcases hA with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  have hBA : u.inv.toLinearMap ∘ₗ u.val.toLinearMap = LinearMap.id := by
    ext x
    change (u.inv * u.val) x = x
    rw [u.inv_val]; rfl
  have hAB : u.val.toLinearMap ∘ₗ u.inv.toLinearMap = LinearMap.id := by
    ext x
    change (u.val * u.inv) x = x
    rw [u.val_inv]; rfl
  have hmp : LinearMap.IsMoorePenroseInverse u.val.toLinearMap u.inv.toLinearMap :=
    LinearMap.IsMoorePenroseInverse.of_comp_eq_id hBA hAB
  have heq : u.inv.toLinearMap = u.val.toLinearMap.moorePenroseInverse :=
    hmp.unique (LinearMap.isMoorePenroseInverse_moorePenroseInverse u.val.toLinearMap)
  exact (LinearMap.congr_fun heq v).symm

/-- If `A` is a symmetric unit on an inner product space, then `Ring.inverse A` is symmetric. -/
private theorem isSymmetric_ringInverse_of_isSymmetric {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A : V →L[ℝ] V} (hsymm : A.toLinearMap.IsSymmetric) (hA : IsUnit A) :
    (Ring.inverse A).toLinearMap.IsSymmetric := by
  rcases hA with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  intro x y
  change ⟪u.inv x, y⟫_ℝ = ⟪x, u.inv y⟫_ℝ
  have hx : x = u.val (u.inv x) := by
    change x = (u.val * u.inv) x
    rw [u.val_inv]; rfl
  have hy : y = u.val (u.inv y) := by
    change y = (u.val * u.inv) y
    rw [u.val_inv]; rfl
  conv_lhs => rw [hy]
  conv_rhs => rw [hx]
  exact (hsymm (u.inv x) (u.inv y)).symm

/-- On the quotient orthogonal complement `V₀ = (ker Q₀)ᗮ`, the restricted Schur Gram operator
at `Q₀` is a unit. -/
private theorem isUnit_schurGram_restrict_at [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q₀ : E →L[ℝ] Y) :
    IsUnit (schurGram (Q₀.comp (LinearMap.ker Q₀.toLinearMap)ᗮ.subtypeL)) := by
  set V₀ := (LinearMap.ker Q₀.toLinearMap)ᗮ
  set Q_sub := Q₀.comp V₀.subtypeL
  refine isUnit_of_injective_finDim ?_
  intro v₁ v₂ hv
  have hker : v₁ - v₂ ∈ LinearMap.ker (schurGram Q_sub).toLinearMap := by
    rw [LinearMap.mem_ker]
    change schurGram Q_sub (v₁ - v₂) = 0
    rw [map_sub, hv, sub_self]
  rw [ker_schurGram_eq_ker, LinearMap.mem_ker] at hker
  have hmem_ker : (v₁ - v₂ : E) ∈ LinearMap.ker Q₀.toLinearMap := hker
  have hmem_orth : (v₁ - v₂ : E) ∈ V₀ := V₀.sub_mem v₁.2 v₂.2
  have h0 : ⟪(v₁ - v₂ : E), (v₁ - v₂ : E)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).1 hmem_orth _ hmem_ker
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp h0))

/-- When `schurGram (Q₁.comp (ker Q₀)ᗮ.subtypeL)` is a unit and `Q₁` has the same rank as `Q₀`,
the restricted operator has the same range as `Q₁`. -/
private theorem range_comp_ker_orthogonal_eq [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q₀ Q₁ : E →L[ℝ] Y)
    (hunit : IsUnit (schurGram (Q₁.comp (LinearMap.ker Q₀.toLinearMap)ᗮ.subtypeL)))
    (hrank : Module.finrank ℝ (LinearMap.range Q₁.toLinearMap) =
      Module.finrank ℝ (LinearMap.range Q₀.toLinearMap)) :
    LinearMap.range (Q₁.comp (LinearMap.ker Q₀.toLinearMap)ᗮ.subtypeL).toLinearMap =
      LinearMap.range Q₁.toLinearMap := by
  let V₀ := (LinearMap.ker Q₀.toLinearMap)ᗮ
  let Q_sub : V₀ →L[ℝ] Y := Q₁.comp V₀.subtypeL
  have hD_inj : Function.Injective (schurGram Q_sub) := by
    rcases hunit with ⟨u, hu⟩
    intro v₁ v₂ hv
    have h := congrArg u.inv hv
    rw [← hu] at h
    change (u.inv * u.val) v₁ = (u.inv * u.val) v₂ at h
    rw [u.inv_val] at h
    exact h
  have hQ_inj : Function.Injective Q_sub.toLinearMap := by
    intro v₁ v₂ hv
    apply hD_inj
    rw [schurGram_apply, schurGram_apply]
    exact congrArg Q_sub.adjoint hv
  have hle : LinearMap.range Q_sub.toLinearMap ≤ LinearMap.range Q₁.toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨v.1, rfl⟩
  have hfin_sub : Module.finrank ℝ (LinearMap.range Q_sub.toLinearMap) = Module.finrank ℝ V₀ :=
    LinearMap.finrank_range_of_inj hQ_inj
  have hV₀ : Module.finrank ℝ V₀ = Module.finrank ℝ (LinearMap.range Q₀.toLinearMap) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Q₀.toLinearMap
    have h2 := Submodule.finrank_add_finrank_orthogonal (LinearMap.ker Q₀.toLinearMap)
    change Module.finrank ℝ (LinearMap.ker Q₀.toLinearMap) + Module.finrank ℝ V₀ =
      Module.finrank ℝ E at h2
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hfin_sub.trans (hV₀.trans hrank.symm))

/-- When `D_sub = schurGram (Q₁.comp (ker Q₀)ᗮ.subtypeL)` is a unit and `Q₁` has the same rank
as `Q₀`, `schurGain Q₁ r_m` equals `⟪b_sub, Ring.inverse D_sub b_sub⟫`. -/
private theorem schurGain_eq_inner_ringInverse_of_rank_eq
    [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q₀ Q₁ : E →L[ℝ] Y) (r_m : Y)
    (hunit : IsUnit (schurGram (Q₁.comp (LinearMap.ker Q₀.toLinearMap)ᗮ.subtypeL)))
    (hrank : Module.finrank ℝ (LinearMap.range Q₁.toLinearMap) =
      Module.finrank ℝ (LinearMap.range Q₀.toLinearMap)) :
    let Q_sub := Q₁.comp (LinearMap.ker Q₀.toLinearMap)ᗮ.subtypeL
    schurGain Q₁ r_m =
      ⟪schurResidual Q_sub r_m, Ring.inverse (schurGram Q_sub) (schurResidual Q_sub r_m)⟫_ℝ := by
  intro Q_sub
  have hrange : LinearMap.range Q_sub.toLinearMap = LinearMap.range Q₁.toLinearMap :=
    range_comp_ker_orthogonal_eq Q₀ Q₁ hunit hrank
  rw [← norm_sq_starProjection_range_eq_schurGain, ← starProjection_congr hrange r_m,
    norm_sq_starProjection_range_eq_schurGain, schurGain_def,
    moorePenroseInverse_eq_ringInverse_of_isUnit hunit]

/-- Explicit Fréchet derivative functional `dθ ↦ 2 * ⟪e₀, (Q' dθ) z₀⟫` for variable projection. -/
noncomputable def schurGainFDeriv [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q₀ : E →L[ℝ] Y) (Q' : Θ →L[ℝ] (E →L[ℝ] Y)) (r_m : Y) : Θ →L[ℝ] ℝ :=
  let z₀ := (schurGram Q₀).toLinearMap.moorePenroseInverse (schurResidual Q₀ r_m)
  let e₀ := r_m - Q₀ z₀
  (2 : ℝ) • ((innerSL ℝ e₀).comp ((ContinuousLinearMap.apply ℝ Y z₀).comp Q'))

@[simp]
theorem schurGainFDeriv_apply [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q₀ : E →L[ℝ] Y) (Q' : Θ →L[ℝ] (E →L[ℝ] Y)) (r_m : Y) (dθ : Θ) :
    schurGainFDeriv Q₀ Q' r_m dθ =
      2 * ⟪r_m - Q₀ ((schurGram Q₀).toLinearMap.moorePenroseInverse (schurResidual Q₀ r_m)),
        (Q' dθ) ((schurGram Q₀).toLinearMap.moorePenroseInverse (schurResidual Q₀ r_m))⟫_ℝ := by
  rfl

/-- Fréchet derivative of the quadratic form `θ ↦ ⟪b θ, (D θ)⁻¹ (b θ)⟫_ℝ` at a point `θ₀` where
`D θ₀` is a symmetric invertible continuous linear operator. -/
private theorem hasFDerivAt_inner_ringInverse {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {D : Θ → (V →L[ℝ] V)} {D' : Θ →L[ℝ] (V →L[ℝ] V)}
    {b : Θ → V} {b' : Θ →L[ℝ] V} {θ₀ : Θ}
    (hD : HasFDerivAt D D' θ₀) (hb : HasFDerivAt b b' θ₀)
    (hunit : IsUnit (D θ₀)) (hsymm : (D θ₀).toLinearMap.IsSymmetric) :
    HasFDerivAt (fun θ => ⟪b θ, Ring.inverse (D θ) (b θ)⟫_ℝ)
      ((2 : ℝ) • ((innerSL ℝ (Ring.inverse (D θ₀) (b θ₀))).comp b') -
        (innerSL ℝ (Ring.inverse (D θ₀) (b θ₀))).comp
          ((ContinuousLinearMap.apply ℝ V (Ring.inverse (D θ₀) (b θ₀))).comp D')) θ₀ := by
  rcases hunit with ⟨u₀, hu₀⟩
  have h_inv : HasFDerivAt (fun θ => Ring.inverse (D θ))
      ((-ContinuousLinearMap.mulLeftRight ℝ (V →L[ℝ] V) u₀.inv u₀.inv).comp D') θ₀ := by
    have hri := hasFDerivAt_ringInverse (𝕜 := ℝ) u₀
    rw [hu₀] at hri
    exact hri.comp θ₀ hD
  have hg := hb.inner ℝ (h_inv.clm_apply hb)
  have hinv_symm : (Ring.inverse (D θ₀)).toLinearMap.IsSymmetric :=
    isSymmetric_ringInverse_of_isSymmetric hsymm ⟨u₀, hu₀⟩
  have hu₀_inv : (u₀.inv : V →L[ℝ] V) = Ring.inverse (D θ₀) := by
    rw [← hu₀, Ring.inverse_unit]
    rfl
  convert hg using 1
  ext dθ
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.prod_apply, add_apply,
    ContinuousLinearMap.flip_apply, neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, smul_eq_mul, hu₀_inv]
  set invD₀ : V →L[ℝ] V := Ring.inverse (D θ₀)
  set v₀ : V := invD₀ (b θ₀)
  have hmul : ((invD₀ * D' dθ * invD₀) : V →L[ℝ] V) (b θ₀) = invD₀ (D' dθ v₀) := rfl
  rw [hmul, inner_add_right, inner_neg_right,
    show ⟪b θ₀, invD₀ (b' dθ)⟫_ℝ = ⟪v₀, b' dθ⟫_ℝ from (hinv_symm (b θ₀) (b' dθ)).symm,
    show ⟪b θ₀, invD₀ (D' dθ v₀)⟫_ℝ = ⟪v₀, D' dθ v₀⟫_ℝ from (hinv_symm (b θ₀) (D' dθ v₀)).symm,
    real_inner_comm (b' dθ) v₀]
  ring

/-- Variable projection in quotient coordinates: if `Q : Θ → (E →L[ℝ] Y)` has Fréchet derivative
`Q'` at `θ₀` and constant rank in a neighborhood of `θ₀`, then `θ ↦ schurGain (Q θ) r_m` has
Fréchet derivative `dθ ↦ 2 * ⟪e_θ₀, (Q' dθ) z_θ₀⟫` at `θ₀`, where `z_θ₀ = D_θ₀† b_θ₀` and
`e_θ₀ = r_m - Q_θ₀ z_θ₀`. -/
theorem compositional_gain_hasFDerivAt [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q : Θ → (E →L[ℝ] Y)) (Q' : Θ →L[ℝ] (E →L[ℝ] Y)) (θ₀ : Θ) (r_m : Y)
    (hQ : HasFDerivAt Q Q' θ₀)
    (hrank : ∀ᶠ θ in nhds θ₀,
      Module.finrank ℝ (LinearMap.range (Q θ).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (Q θ₀).toLinearMap)) :
    HasFDerivAt (fun θ => schurGain (Q θ) r_m) (schurGainFDeriv (Q θ₀) Q' r_m) θ₀ := by
  set V₀ := (LinearMap.ker (Q θ₀).toLinearMap)ᗮ
  set ι : V₀ →L[ℝ] E := V₀.subtypeL
  set precomp : (E →L[ℝ] Y) →L[ℝ] (V₀ →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ V₀ E Y).flip ι
  set Q_sub : Θ → (V₀ →L[ℝ] Y) := fun θ => (Q θ).comp ι
  set Q_sub' : Θ →L[ℝ] (V₀ →L[ℝ] Y) := precomp.comp Q'
  have hQ_sub : HasFDerivAt Q_sub Q_sub' θ₀ := precomp.hasFDerivAt.comp θ₀ hQ
  set Q_adj : Θ → (Y →L[ℝ] V₀) := fun θ => (Q_sub θ).adjoint
  set Q_adj' : Θ →L[ℝ] (Y →L[ℝ] V₀) := (adjointCLM (V := V₀) (W := Y)).comp Q_sub'
  have hQ_adj : HasFDerivAt Q_adj Q_adj' θ₀ := by
    have heq : Q_adj = (adjointCLM (V := V₀) (W := Y)) ∘ Q_sub := funext fun _ => rfl
    rw [heq]
    exact (adjointCLM (V := V₀) (W := Y)).hasFDerivAt.comp θ₀ hQ_sub
  set D_sub : Θ → (V₀ →L[ℝ] V₀) := fun θ => schurGram (Q_sub θ)
  set D_sub' : Θ →L[ℝ] (V₀ →L[ℝ] V₀) :=
    (ContinuousLinearMap.compL ℝ V₀ Y V₀ (Q_adj θ₀)).comp Q_sub' +
      ((ContinuousLinearMap.compL ℝ V₀ Y V₀).comp Q_adj').flip (Q_sub θ₀)
  have hD_sub : HasFDerivAt D_sub D_sub' θ₀ := by
    have heq : D_sub = fun θ => (ContinuousLinearMap.compL ℝ V₀ Y V₀ (Q_adj θ)) (Q_sub θ) :=
      funext fun θ => schurGram_def (Q_sub θ)
    rw [heq]
    have hcomp := (ContinuousLinearMap.compL ℝ V₀ Y V₀).hasFDerivAt.comp θ₀ hQ_adj
    exact hcomp.clm_apply hQ_sub
  set b_sub : Θ → V₀ := fun θ => schurResidual (Q_sub θ) r_m
  set b_sub' : Θ →L[ℝ] V₀ := (ContinuousLinearMap.apply ℝ V₀ r_m).comp Q_adj'
  have hb_sub : HasFDerivAt b_sub b_sub' θ₀ := by
    have heq : b_sub = (ContinuousLinearMap.apply ℝ V₀ r_m) ∘ Q_adj :=
      funext fun θ => schurResidual_def (Q_sub θ) r_m
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ V₀ r_m).hasFDerivAt.comp θ₀ hQ_adj
  have hunit₀ : IsUnit (D_sub θ₀) := isUnit_schurGram_restrict_at (Q θ₀)
  have hg := hasFDerivAt_inner_ringInverse hD_sub hb_sub hunit₀ (isSymmetric_schurGram (Q_sub θ₀))
  have hunit_ev : ∀ᶠ θ in nhds θ₀, IsUnit (D_sub θ) :=
    hD_sub.continuousAt.eventually (Units.isOpen.mem_nhds hunit₀)
  have hev : (fun θ => schurGain (Q θ) r_m) =ᶠ[nhds θ₀]
      (fun θ => ⟪b_sub θ, Ring.inverse (D_sub θ) (b_sub θ)⟫_ℝ) := by
    filter_upwards [hunit_ev, hrank] with θ hθ_unit hθ_rank
    exact schurGain_eq_inner_ringInverse_of_rank_eq (Q θ₀) (Q θ) r_m hθ_unit hθ_rank
  have hderiv := hg.congr_of_eventuallyEq hev
  convert hderiv using 1
  set v₀ : V₀ := Ring.inverse (D_sub θ₀) (b_sub θ₀)
  set z₀ : E := (schurGram (Q θ₀)).toLinearMap.moorePenroseInverse (schurResidual (Q θ₀) r_m)
  have hv₀_eq_z₀ : (v₀ : E) = z₀ := by
    have hz_mem : z₀ ∈ V₀ := moorePenroseInverse_schurGram_mem_ker_orthogonal (Q θ₀) _
    have hrange₀ : LinearMap.range (Q_sub θ₀).toLinearMap =
        LinearMap.range (Q θ₀).toLinearMap :=
      range_comp_ker_orthogonal_eq (Q θ₀) (Q θ₀) hunit₀ rfl
    have hQv₀ : Q θ₀ (v₀ : E) = Q θ₀ z₀ := by
      have hmp_v₀ : v₀ = (D_sub θ₀).toLinearMap.moorePenroseInverse (b_sub θ₀) :=
        (moorePenroseInverse_eq_ringInverse_of_isUnit hunit₀ (b_sub θ₀)).symm
      change Q_sub θ₀ v₀ = Q θ₀ z₀
      rw [hmp_v₀, ← starProjection_range_eq_apply_moorePenrose (Q_sub θ₀) r_m,
        starProjection_congr hrange₀ r_m, starProjection_range_eq_apply_moorePenrose (Q θ₀) r_m]
    have hdiff_ker : (v₀ : E) - z₀ ∈ LinearMap.ker (Q θ₀).toLinearMap := by
      rw [LinearMap.mem_ker]
      change Q θ₀ ((v₀ : E) - z₀) = 0
      rw [map_sub, hQv₀, sub_self]
    have hdiff_orth : (v₀ : E) - z₀ ∈ V₀ := V₀.sub_mem v₀.2 hz_mem
    have h0 : ⟪(v₀ : E) - z₀, (v₀ : E) - z₀⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).1 hdiff_orth _ hdiff_ker
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  ext dθ
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, innerSL_apply_apply, smul_eq_mul, schurGainFDeriv_apply]
  have hb_term : ⟪v₀, b_sub' dθ⟫_ℝ = ⟪r_m, Q_sub' dθ v₀⟫_ℝ := by
    change ⟪v₀, (Q_sub' dθ).adjoint r_m⟫_ℝ = ⟪r_m, Q_sub' dθ v₀⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hD_term : ⟪v₀, D_sub' dθ v₀⟫_ℝ = 2 * ⟪Q_sub θ₀ v₀, Q_sub' dθ v₀⟫_ℝ := by
    have hD_eval : D_sub' dθ v₀ =
        (Q_sub θ₀).adjoint (Q_sub' dθ v₀) + (Q_sub' dθ).adjoint (Q_sub θ₀ v₀) := rfl
    rw [hD_eval, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm (Q_sub' dθ v₀) (Q_sub θ₀ v₀)]
    ring
  have h1 : Q_sub θ₀ v₀ = Q θ₀ z₀ := by
    change Q θ₀ (v₀ : E) = Q θ₀ z₀
    rw [hv₀_eq_z₀]
  have h2 : Q_sub' dθ v₀ = (Q' dθ) z₀ := by
    change (Q' dθ) (v₀ : E) = (Q' dθ) z₀
    rw [hv₀_eq_z₀]
  rw [hb_term, hD_term, h1, h2, inner_sub_left]
  ring

/-- Projection chain rule: differentiating `θ ↦ innovationOp Z_m T (C θ)` applies the fixed
projection operator `(I - P_{Z_m}) T` to the derivative `C'`. -/
theorem hasFDerivAt_innovationOp_comp
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection] (T : X →L[ℝ] Y)
    (C : Θ → (E →L[ℝ] X)) (C' : Θ →L[ℝ] (E →L[ℝ] X)) (θ₀ : Θ)
    (hC : HasFDerivAt C C' θ₀) :
    HasFDerivAt (fun θ => innovationOp Z_m T (C θ))
      (((ContinuousLinearMap.compL ℝ E X Y) (Z_mᗮ.starProjection.comp T)).comp C') θ₀ := by
  have heq : (fun θ => innovationOp Z_m T (C θ)) =
      fun θ => ((ContinuousLinearMap.compL ℝ E X Y) (Z_mᗮ.starProjection.comp T)) (C θ) := by
    ext θ e
    rw [innovationOp_apply]
    rfl
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ E X Y) (Z_mᗮ.starProjection.comp T)).hasFDerivAt.comp θ₀ hC

/-- Pointwise evaluation of the projected innovation derivative from
`hasFDerivAt_innovationOp_comp`: `D((I - P_{Z_m}) T C)[dθ] = (I - P_{Z_m}) T (C'[dθ])`. -/
theorem innovationOp_fderiv_apply
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection] (T : X →L[ℝ] Y)
    (C' : Θ →L[ℝ] (E →L[ℝ] X)) (dθ : Θ) :
    (((ContinuousLinearMap.compL ℝ E X Y) (Z_mᗮ.starProjection.comp T)).comp C') dθ =
      innovationOp Z_m T (C' dθ) := by
  ext e
  rw [innovationOp_apply]
  rfl

/-- Finite-depth compositional layer map `h_0 = h₀`, `h_{ℓ+1} = Φ_{ℓ+1}(h_ℓ, θ)`. -/
def compositionalLayer : (L : ℕ) → (Fin L → H × Θ → H) → H → Θ → H
  | 0, _, h₀, _ => h₀
  | L + 1, Φ, h₀, θ =>
    Φ (Fin.last L) (compositionalLayer L (fun i => Φ i.castSucc) h₀ θ, θ)

/-- Chain-rule Fréchet derivative of `compositionalLayer` through `L` layers. -/
noncomputable def compositionalLayerFDeriv :
    (L : ℕ) → (Fin L → H × Θ →L[ℝ] H) → Θ →L[ℝ] H
  | 0, _ => 0
  | L + 1, dΦ =>
    (dΦ (Fin.last L)).comp
      ((compositionalLayerFDeriv L (fun i => dΦ i.castSucc)).prod
        (ContinuousLinearMap.id ℝ Θ))

/-- Chain rule for finite compositions of differentiable parameter-dependent layers
`Φ_1, ..., Φ_L`. -/
theorem hasFDerivAt_compositionalLayer :
    ∀ (L : ℕ) (Φ : Fin L → H × Θ → H) (dΦ : Fin L → H × Θ →L[ℝ] H) (h₀ : H) (θ₀ : Θ),
      (∀ (ℓ : Fin L),
        HasFDerivAt (Φ ℓ) (dΦ ℓ)
          (compositionalLayer ℓ.1 (fun i => Φ ⟨i.1, lt_trans i.2 ℓ.2⟩) h₀ θ₀, θ₀)) →
      HasFDerivAt (compositionalLayer L Φ h₀) (compositionalLayerFDeriv L dΦ) θ₀
  | 0, _, _, h₀, θ₀, _ => hasFDerivAt_const h₀ θ₀
  | L + 1, Φ, dΦ, h₀, θ₀, hΦ => by
    have hprev : HasFDerivAt
        (compositionalLayer L (fun i => Φ i.castSucc) h₀)
        (compositionalLayerFDeriv L (fun i => dΦ i.castSucc)) θ₀ := by
      refine hasFDerivAt_compositionalLayer L (fun i => Φ i.castSucc)
        (fun i => dΦ i.castSucc) h₀ θ₀ (fun ℓ => ?_)
      simpa using hΦ ℓ.castSucc
    have hlast : HasFDerivAt (Φ (Fin.last L)) (dΦ (Fin.last L))
        (compositionalLayer L (fun i => Φ i.castSucc) h₀ θ₀, θ₀) := by
      have hfun : (fun i : Fin L => Φ ⟨i.1, lt_trans i.2 (Fin.last L).2⟩) =
          fun i => Φ i.castSucc := funext fun i => rfl
      simpa [hfun] using hΦ (Fin.last L)
    have hpair : HasFDerivAt
        (fun θ => (compositionalLayer L (fun i => Φ i.castSucc) h₀ θ, θ))
        ((compositionalLayerFDeriv L (fun i => dΦ i.castSucc)).prod
          (ContinuousLinearMap.id ℝ Θ)) θ₀ :=
      hprev.prodMk (hasFDerivAt_id θ₀)
    exact HasFDerivAt.comp (f := fun θ =>
      (compositionalLayer L (fun i => Φ i.castSucc) h₀ θ, θ)) θ₀ hlast hpair

/-- Full compositional chain rule: differentiating `θ ↦ innovationOp Z_m T (Ψ (h_L(θ)))` applies
the chain rule through `Φ_1, ..., Φ_L` and `Ψ`, followed by the fixed innovation projection
`(I - P_{Z_m}) T`. -/
theorem hasFDerivAt_innovationOp_compositionalLayer
    (Z_m : Submodule ℝ Y) [Z_m.HasOrthogonalProjection] (T : X →L[ℝ] Y)
    (L : ℕ) (Φ : Fin L → H × Θ → H) (dΦ : Fin L → H × Θ →L[ℝ] H) (h₀ : H)
    (Ψ : H → (E →L[ℝ] X)) (dΨ : H →L[ℝ] (E →L[ℝ] X)) (θ₀ : Θ)
    (hΦ : ∀ (ℓ : Fin L),
      HasFDerivAt (Φ ℓ) (dΦ ℓ)
        (compositionalLayer ℓ.1 (fun i => Φ ⟨i.1, lt_trans i.2 ℓ.2⟩) h₀ θ₀, θ₀))
    (hΨ : HasFDerivAt Ψ dΨ (compositionalLayer L Φ h₀ θ₀)) :
    HasFDerivAt (fun θ => innovationOp Z_m T (Ψ (compositionalLayer L Φ h₀ θ)))
      (((ContinuousLinearMap.compL ℝ E X Y) (Z_mᗮ.starProjection.comp T)).comp
        (dΨ.comp (compositionalLayerFDeriv L dΦ))) θ₀ := by
  have hlayer := hasFDerivAt_compositionalLayer L Φ dΦ h₀ θ₀ hΦ
  have hC : HasFDerivAt (fun θ => Ψ (compositionalLayer L Φ h₀ θ))
      (dΨ.comp (compositionalLayerFDeriv L dΦ)) θ₀ := hΨ.comp θ₀ hlayer
  exact hasFDerivAt_innovationOp_comp Z_m T _ _ θ₀ hC

omit [NormedSpace ℝ Θ] in
/-- Continuity of the exact Schur gain on a parameter set `S` where `Q` is continuous and has
constant quotient rank. -/
theorem continuousOn_schurGain_of_const_rank [CompleteSpace Y] [FiniteDimensional ℝ E]
    (Q : Θ → (E →L[ℝ] Y)) (r_m : Y) (S : Set Θ) (k : ℕ)
    (hQ : ContinuousOn Q S)
    (hrank : ∀ θ ∈ S, Module.finrank ℝ (LinearMap.range (Q θ).toLinearMap) = k) :
    ContinuousOn (fun θ => schurGain (Q θ) r_m) S := by
  intro θ₀ hθ₀
  set V₀ := (LinearMap.ker (Q θ₀).toLinearMap)ᗮ
  set ι : V₀ →L[ℝ] E := V₀.subtypeL
  set precomp : (E →L[ℝ] Y) →L[ℝ] (V₀ →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ V₀ E Y).flip ι
  set Q_sub : Θ → (V₀ →L[ℝ] Y) := fun θ => (Q θ).comp ι
  set Q_adj : Θ → (Y →L[ℝ] V₀) := fun θ => (Q_sub θ).adjoint
  set D_sub : Θ → (V₀ →L[ℝ] V₀) := fun θ => schurGram (Q_sub θ)
  set b_sub : Θ → V₀ := fun θ => schurResidual (Q_sub θ) r_m
  have hQ_sub : ContinuousWithinAt Q_sub S θ₀ :=
    precomp.continuous.continuousAt.comp_continuousWithinAt (hQ θ₀ hθ₀)
  have hQ_adj : ContinuousWithinAt Q_adj S θ₀ := by
    have heq : Q_adj = (adjointCLM (V := V₀) (W := Y)) ∘ Q_sub := funext fun _ => rfl
    rw [heq]
    exact (adjointCLM (V := V₀) (W := Y)).continuous.continuousAt.comp_continuousWithinAt hQ_sub
  have hD_sub : ContinuousWithinAt D_sub S θ₀ := by
    have heq : D_sub = fun θ => (ContinuousLinearMap.compL ℝ V₀ Y V₀ (Q_adj θ)) (Q_sub θ) :=
      funext fun θ => schurGram_def (Q_sub θ)
    rw [heq]
    have hcomp :=
      (ContinuousLinearMap.compL ℝ V₀ Y V₀).continuous.continuousAt.comp_continuousWithinAt hQ_adj
    exact hcomp.clm_apply hQ_sub
  have hb_sub : ContinuousWithinAt b_sub S θ₀ := by
    have heq : b_sub = (ContinuousLinearMap.apply ℝ V₀ r_m) ∘ Q_adj :=
      funext fun θ => schurResidual_def (Q_sub θ) r_m
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ V₀ r_m).continuous.continuousAt.comp_continuousWithinAt
      hQ_adj
  have hunit₀ : IsUnit (D_sub θ₀) := isUnit_schurGram_restrict_at (Q θ₀)
  rcases hunit₀ with ⟨u₀, hu₀⟩
  have h_inv : ContinuousWithinAt (fun θ => Ring.inverse (D_sub θ)) S θ₀ := by
    have hri := (hasFDerivAt_ringInverse (𝕜 := ℝ) u₀).continuousAt
    rw [hu₀] at hri
    exact hri.comp_continuousWithinAt hD_sub
  have h_rhs :
      ContinuousWithinAt (fun θ => ⟪b_sub θ, Ring.inverse (D_sub θ) (b_sub θ)⟫_ℝ) S θ₀ :=
    hb_sub.inner (h_inv.clm_apply hb_sub)
  have hunit_ev : ∀ᶠ θ in nhdsWithin θ₀ S, IsUnit (D_sub θ) :=
    hD_sub.eventually (Units.isOpen.mem_nhds ⟨u₀, hu₀⟩)
  have hev : (fun θ => schurGain (Q θ) r_m) =ᶠ[nhdsWithin θ₀ S]
      (fun θ => ⟪b_sub θ, Ring.inverse (D_sub θ) (b_sub θ)⟫_ℝ) := by
    filter_upwards [hunit_ev, self_mem_nhdsWithin] with θ hθ_unit hθS
    have hθ_rank : Module.finrank ℝ (LinearMap.range (Q θ).toLinearMap) =
        Module.finrank ℝ (LinearMap.range (Q θ₀).toLinearMap) := by
      rw [hrank θ hθS, hrank θ₀ hθ₀]
    exact schurGain_eq_inner_ringInverse_of_rank_eq (Q θ₀) (Q θ) r_m hθ_unit hθ_rank
  exact h_rhs.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hθ₀)

omit [NormedSpace ℝ Θ] in
/-- Existence of a maximizer for a continuous discovery objective on a nonempty compact parameter
set `Θ_set`. -/
private theorem exists_maximizer_certified_discovery
    {Θ_set : Set Θ} (hcomp : IsCompact Θ_set) (hne : Θ_set.Nonempty)
    (G_tilde Ξ K_cost : Θ → ℝ) (lam : ℝ)
    (hG : ContinuousOn G_tilde Θ_set) (hΞ : ContinuousOn Ξ Θ_set)
    (hK : ContinuousOn K_cost Θ_set) :
    ∃ θ_star ∈ Θ_set, IsMaxOn (fun θ => G_tilde θ - Ξ θ - lam * K_cost θ) Θ_set θ_star := by
  have hcont : ContinuousOn (fun θ => G_tilde θ - Ξ θ - lam * K_cost θ) Θ_set :=
    (hG.sub hΞ).sub (continuousOn_const.mul hK)
  exact hcomp.exists_isMaxOn hne hcont

omit [NormedSpace ℝ Θ] in
/-- Existence of a maximizer for the certified compositional discovery objective
`θ ↦ schurGain (Q θ) r_m - Ξ θ - lam * K_cost θ` when `Q` is continuous with constant rank on
a nonempty compact parameter set `Θ_set`. -/
theorem exists_maximizer_certified_discovery_of_const_rank
    [CompleteSpace Y] [FiniteDimensional ℝ E]
    {Θ_set : Set Θ} (hcomp : IsCompact Θ_set) (hne : Θ_set.Nonempty)
    (Q : Θ → (E →L[ℝ] Y)) (r_m : Y) (k : ℕ)
    (hQ : ContinuousOn Q Θ_set)
    (hrank : ∀ θ ∈ Θ_set, Module.finrank ℝ (LinearMap.range (Q θ).toLinearMap) = k)
    (Ξ K_cost : Θ → ℝ) (lam : ℝ)
    (hΞ : ContinuousOn Ξ Θ_set) (hK : ContinuousOn K_cost Θ_set) :
    ∃ θ_star ∈ Θ_set,
      IsMaxOn (fun θ => schurGain (Q θ) r_m - Ξ θ - lam * K_cost θ) Θ_set θ_star :=
  exists_maximizer_certified_discovery hcomp hne (fun θ => schurGain (Q θ) r_m) Ξ K_cost lam
    (continuousOn_schurGain_of_const_rank Q r_m Θ_set k hQ hrank) hΞ hK

end CompositionalGainCalculus

/-! ## Section 3.3: Perturbation-Safe Ranking (Proposition 3.4) -/

section PerturbationSafeRanking

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operational perturbation-safe ranking margin `Ξ_C`. -/
noncomputable def rankingMargin (A_C ε_D ε_b norm_b_tilde : ℝ) : ℝ :=
  (2 * norm_b_tilde * ε_b + ε_b ^ 2) / A_C +
    (norm_b_tilde ^ 2 * ε_D) / (A_C * (A_C - ε_D))

theorem rankingMargin_def (A_C ε_D ε_b norm_b_tilde : ℝ) :
    rankingMargin A_C ε_D ε_b norm_b_tilde =
      (2 * norm_b_tilde * ε_b + ε_b ^ 2) / A_C +
        (norm_b_tilde ^ 2 * ε_D) / (A_C * (A_C - ε_D)) := by
  rfl

/-- Lower coercivity `c * ‖z‖ ≤ ‖A z‖` with `0 < c` on a finite-dimensional space implies `A` is
a unit whose inverse satisfies `‖Ring.inverse A y‖ ≤ c⁻¹ * ‖y‖`. -/
private theorem isUnit_and_norm_ringInverse_le [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) {c : ℝ} (hc : 0 < c) (hlow : ∀ z : E, c * ‖z‖ ≤ ‖A z‖) :
    IsUnit A ∧ ∀ y : E, ‖Ring.inverse A y‖ ≤ c⁻¹ * ‖y‖ := by
  have hinj : Function.Injective A := by
    intro x y hxy
    have h0 : c * ‖x - y‖ ≤ 0 := by
      calc
        c * ‖x - y‖ ≤ ‖A (x - y)‖ := hlow (x - y)
        _ = ‖A x - A y‖ := by rw [map_sub]
        _ = 0 := by rw [hxy, sub_self, norm_zero]
    have hnorm : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)
  have hunit : IsUnit A := isUnit_of_injective_finDim hinj
  refine ⟨hunit, ?_⟩
  rcases hunit with ⟨u, rfl⟩
  rw [Ring.inverse_unit]
  intro y
  have happly : u.val (u.inv y) = y := by
    change (u.val * u.inv) y = y
    rw [u.val_inv]; rfl
  have h1 := hlow (u.inv y)
  rw [happly] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact h1

/-- Perturbation-safe ranking bound: if `D_C` is symmetric and coercive with `D_C ⪰ A_C I`,
`‖D_tilde - D_C‖ ≤ ε_D < A_C`, and `‖b_tilde - b_C‖ ≤ ε_b`, then
`|⟪b_C, D_C† b_C⟫ - ⟪b_tilde, D_tilde† b_tilde⟫| ≤ rankingMargin A_C ε_D ε_b ‖b_tilde‖`. -/
theorem perturbation_safe_ranking_bound [FiniteDimensional ℝ E]
    (D_C D_tilde : E →L[ℝ] E) (b_C b_tilde : E) {A_C ε_D ε_b : ℝ}
    (hD_symm : D_C.toLinearMap.IsSymmetric)
    (hA : 0 < A_C)
    (hcoerc : ∀ z : E, A_C * ‖z‖ ^ 2 ≤ ⟪z, D_C z⟫_ℝ)
    (hε_D_lt : ε_D < A_C)
    (hpert_D : ‖D_tilde - D_C‖ ≤ ε_D)
    (hpert_b : ‖b_tilde - b_C‖ ≤ ε_b) :
    |⟪b_C, D_C.toLinearMap.moorePenroseInverse b_C⟫_ℝ -
        ⟪b_tilde, D_tilde.toLinearMap.moorePenroseInverse b_tilde⟫_ℝ| ≤
      rankingMargin A_C ε_D ε_b ‖b_tilde‖ := by
  have hlow_D : ∀ z : E, A_C * ‖z‖ ≤ ‖D_C z‖ := by
    intro z
    by_cases hz : z = 0
    · simp [hz]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have h1 : A_C * ‖z‖ ^ 2 ≤ ‖z‖ * ‖D_C z‖ :=
        (hcoerc z).trans (real_inner_le_norm z (D_C z))
      nlinarith
  have hlow_tilde : ∀ z : E, (A_C - ε_D) * ‖z‖ ≤ ‖D_tilde z‖ := by
    intro z
    have htri : ‖D_C z‖ ≤ ‖D_tilde z‖ + ‖(D_tilde - D_C) z‖ := by
      have hsplit : D_C z = D_tilde z - (D_tilde - D_C) z := by
        simp
      calc
        ‖D_C z‖ = ‖D_tilde z - (D_tilde - D_C) z‖ := by rw [hsplit]
        _ ≤ ‖D_tilde z‖ + ‖(D_tilde - D_C) z‖ := norm_sub_le _ _
    have hdiff : ‖(D_tilde - D_C) z‖ ≤ ε_D * ‖z‖ := by
      calc
        ‖(D_tilde - D_C) z‖ ≤ ‖D_tilde - D_C‖ * ‖z‖ := ContinuousLinearMap.le_opNorm _ z
        _ ≤ ε_D * ‖z‖ := mul_le_mul_of_nonneg_right hpert_D (norm_nonneg z)
    linarith [hlow_D z]
  have hA_sub_pos : 0 < A_C - ε_D := sub_pos.mpr hε_D_lt
  obtain ⟨hunit_D, hnorm_D_inv⟩ := isUnit_and_norm_ringInverse_le D_C hA hlow_D
  obtain ⟨hunit_tilde, hnorm_tilde_inv⟩ :=
    isUnit_and_norm_ringInverse_le D_tilde hA_sub_pos hlow_tilde
  rw [moorePenroseInverse_eq_ringInverse_of_isUnit hunit_D,
    moorePenroseInverse_eq_ringInverse_of_isUnit hunit_tilde]
  set invD := Ring.inverse D_C
  set invT := Ring.inverse D_tilde
  set Δb := b_C - b_tilde
  have hΔb_norm : ‖Δb‖ ≤ ε_b := by
    simpa only [Δb, norm_sub_rev] using hpert_b
  have hinvD_symm : invD.toLinearMap.IsSymmetric :=
    isSymmetric_ringInverse_of_isSymmetric hD_symm hunit_D
  have hsplit_main :
      ⟪b_C, invD b_C⟫_ℝ - ⟪b_tilde, invT b_tilde⟫_ℝ =
        (⟪b_C, invD b_C⟫_ℝ - ⟪b_tilde, invD b_tilde⟫_ℝ) +
          (⟪b_tilde, invD b_tilde⟫_ℝ - ⟪b_tilde, invT b_tilde⟫_ℝ) := by
    ring
  have hterm1_id :
      ⟪b_C, invD b_C⟫_ℝ - ⟪b_tilde, invD b_tilde⟫_ℝ =
        2 * ⟪b_tilde, invD Δb⟫_ℝ + ⟪Δb, invD Δb⟫_ℝ := by
    have hbC : b_C = b_tilde + Δb := by dsimp only [Δb]; abel
    rw [hbC, map_add, inner_add_left, inner_add_right, inner_add_right]
    have hsym : ⟪Δb, invD b_tilde⟫_ℝ = ⟪b_tilde, invD Δb⟫_ℝ := by
      rw [real_inner_comm]
      exact hinvD_symm b_tilde Δb
    linarith
  have hterm1_bound :
      |⟪b_C, invD b_C⟫_ℝ - ⟪b_tilde, invD b_tilde⟫_ℝ| ≤
        (2 * ‖b_tilde‖ * ε_b + ε_b ^ 2) / A_C := by
    rw [hterm1_id]
    have h1 : |⟪b_tilde, invD Δb⟫_ℝ| ≤ ‖b_tilde‖ * (A_C⁻¹ * ε_b) := by
      calc
        |⟪b_tilde, invD Δb⟫_ℝ| ≤ ‖b_tilde‖ * ‖invD Δb‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖b_tilde‖ * (A_C⁻¹ * ‖Δb‖) :=
          mul_le_mul_of_nonneg_left (hnorm_D_inv Δb) (norm_nonneg _)
        _ ≤ ‖b_tilde‖ * (A_C⁻¹ * ε_b) := by
          gcongr
    have h2 : |⟪Δb, invD Δb⟫_ℝ| ≤ ε_b * (A_C⁻¹ * ε_b) := by
      have hεb_nn : 0 ≤ ε_b := (norm_nonneg _).trans hΔb_norm
      calc
        |⟪Δb, invD Δb⟫_ℝ| ≤ ‖Δb‖ * ‖invD Δb‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖Δb‖ * (A_C⁻¹ * ‖Δb‖) :=
          mul_le_mul_of_nonneg_left (hnorm_D_inv Δb) (norm_nonneg _)
        _ ≤ ε_b * (A_C⁻¹ * ε_b) := by
          gcongr
    have htri : |2 * ⟪b_tilde, invD Δb⟫_ℝ + ⟪Δb, invD Δb⟫_ℝ| ≤
        2 * |⟪b_tilde, invD Δb⟫_ℝ| + |⟪Δb, invD Δb⟫_ℝ| := by
      calc
        |2 * ⟪b_tilde, invD Δb⟫_ℝ + ⟪Δb, invD Δb⟫_ℝ| ≤
            |2 * ⟪b_tilde, invD Δb⟫_ℝ| + |⟪Δb, invD Δb⟫_ℝ| := abs_add_le _ _
        _ = 2 * |⟪b_tilde, invD Δb⟫_ℝ| + |⟪Δb, invD Δb⟫_ℝ| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq_rhs : 2 * (‖b_tilde‖ * (A_C⁻¹ * ε_b)) + ε_b * (A_C⁻¹ * ε_b) =
        (2 * ‖b_tilde‖ * ε_b + ε_b ^ 2) / A_C := by
      field_simp [hA.ne']
    linarith
  have hresolvent : invD b_tilde - invT b_tilde = invD ((D_tilde - D_C) (invT b_tilde)) := by
    rcases hunit_D with ⟨uD, huD⟩
    rcases hunit_tilde with ⟨uT, huT⟩
    have hD_inv : invD = uD.inv := by
      dsimp only [invD]
      rw [← huD, Ring.inverse_unit]
      rfl
    have hT_inv : invT = uT.inv := by
      dsimp only [invT]
      rw [← huT, Ring.inverse_unit]
      rfl
    rw [hD_inv, hT_inv, ← huD, ← huT, sub_apply, map_sub]
    have h1 : uT.val (uT.inv b_tilde) = b_tilde := by
      change (uT.val * uT.inv) b_tilde = b_tilde
      rw [uT.val_inv]; rfl
    have h2 : uD.inv (uD.val (uT.inv b_tilde)) = uT.inv b_tilde := by
      change (uD.inv * uD.val) (uT.inv b_tilde) = uT.inv b_tilde
      rw [uD.inv_val]; rfl
    rw [h1, h2]
  have hterm2_bound :
      |⟪b_tilde, invD b_tilde⟫_ℝ - ⟪b_tilde, invT b_tilde⟫_ℝ| ≤
        (‖b_tilde‖ ^ 2 * ε_D) / (A_C * (A_C - ε_D)) := by
    rw [← inner_sub_right, hresolvent]
    have hεD_nn : 0 ≤ ε_D := (norm_nonneg _).trans hpert_D
    have hstep1 : ‖invD ((D_tilde - D_C) (invT b_tilde))‖ ≤
        A_C⁻¹ * (ε_D * ((A_C - ε_D)⁻¹ * ‖b_tilde‖)) := by
      calc
        ‖invD ((D_tilde - D_C) (invT b_tilde))‖ ≤
            A_C⁻¹ * ‖(D_tilde - D_C) (invT b_tilde)‖ := hnorm_D_inv _
        _ ≤ A_C⁻¹ * (‖D_tilde - D_C‖ * ‖invT b_tilde‖) := by
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ A_C⁻¹ * (ε_D * ((A_C - ε_D)⁻¹ * ‖b_tilde‖)) := by
          gcongr
          exact hnorm_tilde_inv b_tilde
    calc
      |⟪b_tilde, invD ((D_tilde - D_C) (invT b_tilde))⟫_ℝ| ≤
          ‖b_tilde‖ * ‖invD ((D_tilde - D_C) (invT b_tilde))‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖b_tilde‖ * (A_C⁻¹ * (ε_D * ((A_C - ε_D)⁻¹ * ‖b_tilde‖))) :=
        mul_le_mul_of_nonneg_left hstep1 (norm_nonneg _)
      _ = (‖b_tilde‖ ^ 2 * ε_D) / (A_C * (A_C - ε_D)) := by
        field_simp [hA.ne', hA_sub_pos.ne']
  rw [hsplit_main, rankingMargin_def]
  exact (abs_add_le _ _).trans (add_le_add hterm1_bound hterm2_bound)

/-- Certified positive improvement from perturbation-safe ranking: if the computed Schur gain
exceeds `rankingMargin A_C ε_D ε_b ‖b_tilde‖`, then the true variational gain is strictly
positive. -/
theorem positive_gain_of_ranking_margin [FiniteDimensional ℝ E]
    (D_C D_tilde : E →L[ℝ] E) (b_C b_tilde : E) {A_C ε_D ε_b : ℝ}
    (hD_symm : D_C.toLinearMap.IsSymmetric)
    (hA : 0 < A_C)
    (hcoerc : ∀ z : E, A_C * ‖z‖ ^ 2 ≤ ⟪z, D_C z⟫_ℝ)
    (hε_D_lt : ε_D < A_C)
    (hpert_D : ‖D_tilde - D_C‖ ≤ ε_D)
    (hpert_b : ‖b_tilde - b_C‖ ≤ ε_b)
    (hpos : 0 < ⟪b_tilde, D_tilde.toLinearMap.moorePenroseInverse b_tilde⟫_ℝ -
      rankingMargin A_C ε_D ε_b ‖b_tilde‖) :
    0 < ⟪b_C, D_C.toLinearMap.moorePenroseInverse b_C⟫_ℝ := by
  have hbound := perturbation_safe_ranking_bound D_C D_tilde b_C b_tilde
    hD_symm hA hcoerc hε_D_lt hpert_D hpert_b
  have hlow := (abs_sub_le_iff.mp hbound).2
  linarith

/-- Certified strict ordering between two candidate blocks: if the difference of computed Schur
gains exceeds the sum of their `rankingMargin` radii, then the first candidate has strictly
greater true variational gain than the second. -/
theorem strict_ranking_of_margin_separation {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (D_C D_tilde : E →L[ℝ] E) (b_C b_tilde : E) {A_C ε_D ε_b : ℝ}
    (hD_symm : D_C.toLinearMap.IsSymmetric)
    (hA : 0 < A_C)
    (hcoerc : ∀ z : E, A_C * ‖z‖ ^ 2 ≤ ⟪z, D_C z⟫_ℝ)
    (hε_D_lt : ε_D < A_C)
    (hpert_D : ‖D_tilde - D_C‖ ≤ ε_D)
    (hpert_b : ‖b_tilde - b_C‖ ≤ ε_b)
    (D_C' D_tilde' : E' →L[ℝ] E') (b_C' b_tilde' : E') {A_C' ε_D' ε_b' : ℝ}
    (hD_symm' : D_C'.toLinearMap.IsSymmetric)
    (hA' : 0 < A_C')
    (hcoerc' : ∀ z : E', A_C' * ‖z‖ ^ 2 ≤ ⟪z, D_C' z⟫_ℝ)
    (hε_D_lt' : ε_D' < A_C')
    (hpert_D' : ‖D_tilde' - D_C'‖ ≤ ε_D')
    (hpert_b' : ‖b_tilde' - b_C'‖ ≤ ε_b')
    (hsep : rankingMargin A_C ε_D ε_b ‖b_tilde‖ + rankingMargin A_C' ε_D' ε_b' ‖b_tilde'‖ <
      ⟪b_tilde, D_tilde.toLinearMap.moorePenroseInverse b_tilde⟫_ℝ -
        ⟪b_tilde', D_tilde'.toLinearMap.moorePenroseInverse b_tilde'⟫_ℝ) :
    ⟪b_C', D_C'.toLinearMap.moorePenroseInverse b_C'⟫_ℝ <
      ⟪b_C, D_C.toLinearMap.moorePenroseInverse b_C⟫_ℝ := by
  have hbound := perturbation_safe_ranking_bound D_C D_tilde b_C b_tilde
    hD_symm hA hcoerc hε_D_lt hpert_D hpert_b
  have hbound' := perturbation_safe_ranking_bound D_C' D_tilde' b_C' b_tilde'
    hD_symm' hA' hcoerc' hε_D_lt' hpert_D' hpert_b'
  have h1 := (abs_sub_le_iff.mp hbound).2
  have h2 := (abs_sub_le_iff.mp hbound').1
  linarith

end PerturbationSafeRanking

end Papers.arxiv_2608_11764
