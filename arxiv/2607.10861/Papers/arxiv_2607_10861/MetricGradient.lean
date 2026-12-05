module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Luhao Xue, Xiaoming Yuan, and
   Hangrui Yue, "Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
   Foundations", arXiv:2607.10861, https://arxiv.org/abs/2607.10861. Original paper copyright
   (c) 2026 Yongcun Song, Luhao Xue, Xiaoming Yuan, and Hangrui Yue, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2607_10861.Derivatives
public import Papers.arxiv_2607_10861.UniformCoercivity

import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Projection-Induced Riemannian Metric and Gradient

Section 6 of Song, Xue, Yuan, and Yue, *Optimization on Affine-Transversal Hilbert Submanifolds:
Part I -- Theoretical Foundations* (`arXiv:2607.10861`,
`Part_I_Final.tex`): bounds on `P_x^B`, metric operators `A_x`
and `K_x = A_x⁻¹`, Hilbert inner product `g̃_x`, continuity via `Â_x` and `K̂_x`, exact gradient
`G_x`, and uniform gradient norm and angle equivalences.

## Main declarations

- Lemma 6.1–6.2: `norm_feasibleProj_le`, `exists_opNorm_feasibleProj_le_explicit`,
  `exists_opNorm_feasibleProj_le`, `feasibleProj_adjoint_ambGrad_eq`.
- Prop. 6.1: `projMetricOp`, `isInvertible_projMetricOp`, `projMetricInvOp`, `projInducedMetric`,
  `projInducedNorm`, `metric_norm_equiv`, `projInducedNorm_complete`, `continuousOn_feasibleProj`,
  `ambientMetricOp`, `ambientMetricInvOp`, `continuousOn_projInducedMetric_ambient`, `projGrad`,
  `projInducedMetric_projGrad_eq_riemannianGrad`,
  `projInducedMetric_projGrad_eq_fderiv_pullbackSub`.
- Cor. 6.1: `projInducedNorm_projGrad_eq_norm_adjoint`, `pointwise_norm_equivalences_max`,
  `inner_projGrad_riemannianGrad_ge_pointwise`, `inner_projGrad_riemannianGrad_ge`,
  `uniform_norm_equivalences`.

## Source correspondence

- Lemma 6.1 (`lem:PxB upper bound`): `norm_feasibleProj_le`, `exists_opNorm_feasibleProj_le`.
- Lemma 6.2 (`lem:PxBstar gradient identity`): `feasibleProj_adjoint_ambGrad_eq`.
- Prop. 6.1 (`prop:projection induced metric gradient`): `projMetricOp`, `projMetricInvOp`,
  `projInducedMetric`, `projInducedNorm`, `projInducedNorm_complete`, `metric_norm_equiv`,
  `continuousOn_projInducedMetric_ambient`, `projGrad`.
- Cor. 6.1 (`cor:uniform norm equivalences`): `projInducedNorm_projGrad_eq_norm_adjoint`,
  `inner_projGrad_riemannianGrad_ge`, `uniform_norm_equivalences`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open Filter Topology
open scoped InnerProductSpace

section BoundsAndAdjoint
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {M : EmbeddedHilbertSubmanifold E}

/-- Pointwise operator-norm bound on `feasibleProj P B x`. -/
theorem norm_feasibleProj_le (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) :
    ‖feasibleProj P B x‖ ≤
      ‖P.proj x‖ + ‖P.proj x‖ ^ 2 * ‖B.op‖ ^ 2 * ‖(couplingOp P B x).inverse‖ := by
  rw [feasibleProj_def]; refine (norm_sub_le _ _).trans ?_; gcongr
  refine (((P.proj x).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((B.op.adjoint.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
      (((couplingOp P B x).inverse.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        (B.op.opNorm_comp_le _) (norm_nonneg _))) (norm_nonneg _))) (norm_nonneg _))).trans_eq
    (by rw [ContinuousLinearMap.adjoint.norm_map]; ring)

/-- Explicit uniform operator-norm bound on `feasibleProj P B x` over bounded `S`. -/
theorem exists_opNorm_feasibleProj_le_explicit {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_P > 0, ∃ K_L > 0, (∀ x ∈ S, ‖P.proj x‖ ≤ K_P) ∧
      (∀ x ∈ S, (couplingOp P B x).IsInvertible ∧ ‖(couplingOp P B x).inverse‖ ≤ K_L) ∧
      (∀ x ∈ S, ‖feasibleProj P B x‖ ≤ K_P + K_P ^ 2 * K_L * ‖B.op‖ ^ 2) := by
  obtain ⟨K_P, hKP_pos, hKP⟩ := hP.exists_opNorm_le (hSf.trans (feasibleSet_subset M B)) hSb
  obtain ⟨K_L, hKL_pos, hKL⟩ := hCoer.exists_opNorm_inverse_le hSf hSb
  refine ⟨K_P, hKP_pos, K_L, hKL_pos, hKP, hKL, fun x hx ↦ (norm_feasibleProj_le P B x).trans ?_⟩
  exact (add_le_add (hKP x hx) (mul_le_mul (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hKP x hx) 2) (sq_nonneg _)) (hKL x hx).2
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

/-- Uniform operator-norm bound `‖feasibleProj P B x‖ ≤ K_B` with `1 ≤ K_B` on bounded `S`. -/
theorem exists_opNorm_feasibleProj_le {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B > 0, 1 ≤ K_B ∧ ∀ x ∈ S, ‖feasibleProj P B x‖ ≤ K_B := by
  obtain ⟨K_P, _, K_L, _, _, _, hb⟩ := exists_opNorm_feasibleProj_le_explicit hCoer hP hSf hSb
  exact ⟨max (K_P + K_P ^ 2 * K_L * ‖B.op‖ ^ 2) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    le_max_right _ _, fun x hx ↦ (hb x hx).trans (le_max_left _ _)⟩

/-- Adjoint gradient identity `(P_x^B)^* grad J(x) = (P_x^B)^* grad J^B(x)`. -/
theorem feasibleProj_adjoint_ambGrad_eq (J : CoerciveObjective E) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : (feasibleProj P B x).adjoint (J.ambGrad x) =
      (feasibleProj P B x).adjoint (riemannianGrad J M B x) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left, J.ambGrad_def]
  exact (inner_riemannianGrad_eq (feasibleProj_mem P B hx hL u)).symm
end BoundsAndAdjoint

section MetricOperators
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem isSelfAdjoint_inverse_of_isSelfAdjoint {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {A : V →L[ℝ] V} (hA : A.IsInvertible)
    (hSA : IsSelfAdjoint A) : IsSelfAdjoint A.inverse := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric] at hSA ⊢; intro u v
  calc ⟪A.inverse u, v⟫_ℝ = ⟪A.inverse u, A (A.inverse v)⟫_ℝ := by rw [hA.self_apply_inverse]
    _ = ⟪A (A.inverse u), A.inverse v⟫_ℝ := (hSA _ _).symm
    _ = ⟪u, A.inverse v⟫_ℝ := by rw [hA.self_apply_inverse]

variable {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M) (B : AffineConstraint E Y)

/-- Projection-induced tangent operator `A_x = P_x^B (P_x^B)^* |_{T_x M^B}` (totalized to `0`
outside `M.carrier` or when `couplingOp P B x` is not invertible). -/
noncomputable def projMetricOp (x : E) : feasibleTangent M B x →L[ℝ] feasibleTangent M B x := by
  classical
  exact if h : x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible then
    ((feasibleProj P B x).comp ((feasibleProj P B x).adjoint.comp
      (feasibleTangent M B x).subtypeL)).codRestrict
      (feasibleTangent M B x) fun _ ↦ feasibleProj_mem P B h.1 h.2 _
  else 0
theorem projMetricOp_def {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible) :
    projMetricOp P B x = ((feasibleProj P B x).comp ((feasibleProj P B x).adjoint.comp
      (feasibleTangent M B x).subtypeL)).codRestrict
      (feasibleTangent M B x) fun _ ↦ feasibleProj_mem P B hx hL _ := by
  rw [projMetricOp]; split_ifs with h <;> first | rfl | exact absurd ⟨hx, hL⟩ h
@[simp] theorem coe_projMetricOp_apply {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u : feasibleTangent M B x) :
    (projMetricOp P B x u : E) = feasibleProj P B x ((feasibleProj P B x).adjoint (u : E)) := by
  rw [projMetricOp_def P B hx hL]; rfl
theorem projMetricOp_eq_zero_of_not {x : E}
    (h : ¬ (x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible)) : projMetricOp P B x = 0 := by
  rw [projMetricOp]; split_ifs; rfl
/-- Inner-product identity `⟪projMetricOp P B x u, v⟫ = ⟪(P_x^B)^* u, (P_x^B)^* v⟫`. -/
theorem inner_projMetricOp_eq {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (u v : feasibleTangent M B x) : ⟪projMetricOp P B x u, v⟫_ℝ =
      ⟪(feasibleProj P B x).adjoint (u : E), (feasibleProj P B x).adjoint (v : E)⟫_ℝ := by
  change ⟪(projMetricOp P B x u : E), (v : E)⟫_ℝ = _; rw [coe_projMetricOp_apply P B hx hL]
  exact (ContinuousLinearMap.adjoint_inner_right (feasibleProj P B x) _ (v : E)).symm
/-- Self-adjointness of `projMetricOp P B x` on `feasibleTangent M B x`. -/
theorem isSelfAdjoint_projMetricOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
    IsSelfAdjoint (projMetricOp P B x) := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
  change ⟪projMetricOp P B x u, v⟫_ℝ = ⟪u, projMetricOp P B x v⟫_ℝ
  rw [inner_projMetricOp_eq P B hx hL, real_inner_comm (projMetricOp P B x v) u,
    inner_projMetricOp_eq P B hx hL, real_inner_comm]
/-- Coercivity `‖v‖^2 ≤ ⟪projMetricOp P B x v, v⟫` on `feasibleTangent M B x`. -/
theorem coercive_projMetricOp {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (v : feasibleTangent M B x) : ‖v‖ ^ 2 ≤ ⟪projMetricOp P B x v, v⟫_ℝ := by
  rw [inner_projMetricOp_eq P B hx hL, real_inner_self_eq_norm_sq]
  by_cases hv : v = 0; · simp [hv]
  have h0 : ‖v‖ ^ 2 = ⟪(v : E), (feasibleProj P B x).adjoint (v : E)⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right, feasibleProj_id P B hx v.2,
      real_inner_self_eq_norm_sq]; rfl
  have h1 : ‖v‖ ^ 2 ≤ ‖v‖ * ‖(feasibleProj P B x).adjoint (v : E)‖ :=
    h0 ▸ real_inner_le_norm (v : E) ((feasibleProj P B x).adjoint (v : E))
  exact (sq_le_sq₀ (norm_nonneg v) (norm_nonneg _)).mpr
    (le_of_mul_le_mul_left (by simpa [sq] using h1) (norm_pos_iff.mpr hv))
/-- Operator-norm bound `‖projMetricOp P B x‖ ≤ ‖feasibleProj P B x‖ ^ 2`. -/
theorem opNorm_projMetricOp_le (x : E) : ‖projMetricOp P B x‖ ≤ ‖feasibleProj P B x‖ ^ 2 := by
  by_cases h : x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible
  · refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun u ↦ ?_
    change ‖(projMetricOp P B x u : E)‖ ≤ ‖feasibleProj P B x‖ ^ 2 * ‖(u : E)‖
    rw [coe_projMetricOp_apply P B h.1 h.2]
    have h2 := (feasibleProj P B x).adjoint.le_opNorm (u : E)
    rw [ContinuousLinearMap.adjoint.norm_map] at h2
    exact (((feasibleProj P B x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))).trans_eq (by ring)
  · rw [projMetricOp_eq_zero_of_not P B h, norm_zero]; exact sq_nonneg _
/-- Upper quadratic-form bound `⟪projMetricOp P B x v, v⟫ ≤ ‖P_x^B‖^2 * ‖v‖^2`. -/
theorem inner_projMetricOp_le_mul_norm_sq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ⟪projMetricOp P B x v, v⟫_ℝ ≤ ‖feasibleProj P B x‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_projMetricOp_eq P B hx hL, real_inner_self_eq_norm_sq, ← mul_pow]
  have h1 := (feasibleProj P B x).adjoint.le_opNorm (v : E)
  rw [ContinuousLinearMap.adjoint.norm_map] at h1
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h1
/-- Lax--Milgram invertibility of `projMetricOp P B x`. -/
theorem isInvertible_projMetricOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : (projMetricOp P B x).IsInvertible := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
  let Bform : feasibleTangent M B x →L[ℝ] feasibleTangent M B x →L[ℝ] ℝ :=
    (innerSL ℝ).bilinearComp (projMetricOp P B x) (ContinuousLinearMap.id ℝ _)
  have hBcoer : IsCoercive Bform :=
    ⟨1, zero_lt_one, fun v ↦ by simpa [Bform, sq] using coercive_projMetricOp P B hx hL v⟩
  refine ⟨hBcoer.continuousLinearEquivOfBilin, ?_⟩; ext1 u; refine ext_inner_right ℝ fun v ↦ ?_
  change ⟪hBcoer.continuousLinearEquivOfBilin u, v⟫_ℝ = ⟪projMetricOp P B x u, v⟫_ℝ
  rw [hBcoer.continuousLinearEquivOfBilin_apply]; rfl
/-- Inverse metric operator `K_x = A_x⁻¹` on `feasibleTangent M B x`. -/
noncomputable def projMetricInvOp (x : E) : feasibleTangent M B x →L[ℝ] feasibleTangent M B x :=
  (projMetricOp P B x).inverse
theorem projMetricInvOp_def (x : E) : projMetricInvOp P B x = (projMetricOp P B x).inverse := rfl
@[simp] theorem projMetricOp_apply_projMetricInvOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projMetricOp P B x (projMetricInvOp P B x v) = v :=
  (isInvertible_projMetricOp P B hx hL).self_apply_inverse v
@[simp] theorem projMetricInvOp_apply_projMetricOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projMetricInvOp P B x (projMetricOp P B x v) = v :=
  (isInvertible_projMetricOp P B hx hL).inverse_apply_self v
/-- Self-adjointness of `projMetricInvOp P B x`. -/
theorem isSelfAdjoint_projMetricInvOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
    IsSelfAdjoint (projMetricInvOp P B x) := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
  exact isSelfAdjoint_inverse_of_isSelfAdjoint
    (isInvertible_projMetricOp P B hx hL) (isSelfAdjoint_projMetricOp P B hx hL)
/-- Operator-norm bound `‖projMetricInvOp P B x‖ ≤ 1`. -/
theorem norm_projMetricInvOp_le {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ‖projMetricInvOp P B x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_; rw [one_mul]
  let w := projMetricInvOp P B x u; by_cases hw : w = 0; · simp [w, hw]
  have hle : ‖w‖ ^ 2 ≤ ‖u‖ * ‖w‖ := (coercive_projMetricOp P B hx hL w).trans
    (by rw [projMetricOp_apply_projMetricInvOp P B hx hL]; exact real_inner_le_norm u w)
  exact le_of_mul_le_mul_right (by simpa [sq] using hle) (norm_pos_iff.mpr hw)
/-- Lower quadratic-form bound `‖v‖^2 ≤ ⟪K_x v, v⟫ * ‖P_x^B‖^2`. -/
theorem norm_sq_le_inner_projMetricInvOp_mul {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ‖v‖ ^ 2 ≤ ⟪projMetricInvOp P B x v, v⟫_ℝ * ‖feasibleProj P B x‖ ^ 2 := by
  let w := projMetricInvOp P B x v
  have hAw : projMetricOp P B x w = v := projMetricOp_apply_projMetricInvOp P B hx hL v
  have hinner : ⟪projMetricInvOp P B x v, v⟫_ℝ = ‖(feasibleProj P B x).adjoint (w : E)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← inner_projMetricOp_eq P B hx hL w w, real_inner_comm, hAw]
  have hv_le : ‖v‖ ≤ ‖feasibleProj P B x‖ * ‖(feasibleProj P B x).adjoint (w : E)‖ := by
    change ‖(v : E)‖ ≤ _; rw [← hAw, coe_projMetricOp_apply P B hx hL w]
    exact ContinuousLinearMap.le_opNorm _ _
  exact ((sq_le_sq₀ (norm_nonneg v) (by positivity)).mpr hv_le).trans_eq
    (by rw [mul_pow, hinner, mul_comm])
/-- Guarded reciprocal quadratic-form lower bound `(1 / ‖P_x^B‖^2) * ‖v‖^2 ≤ ⟪K_x v, v⟫`. -/
theorem inv_norm_sq_mul_norm_sq_le_inner_projMetricInvOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    (1 / ‖feasibleProj P B x‖ ^ 2) * ‖v‖ ^ 2 ≤ ⟪projMetricInvOp P B x v, v⟫_ℝ := by
  by_cases hP : feasibleProj P B x = 0
  · have h0 := (sq_nonneg ‖projMetricInvOp P B x v‖).trans (coercive_projMetricOp P B hx hL _)
    rw [projMetricOp_apply_projMetricInvOp P B hx hL, real_inner_comm] at h0; simpa [hP] using h0
  · rw [one_div_mul_eq_div, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hP))]
    exact norm_sq_le_inner_projMetricInvOp_mul P B hx hL v
/-- Upper quadratic-form estimate `⟪K_x v, v⟫ ≤ ‖v‖^2`. -/
theorem inner_projMetricInvOp_le_norm_sq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ⟪projMetricInvOp P B x v, v⟫_ℝ ≤ ‖v‖ ^ 2 := by
  have h1 := (projMetricInvOp P B x).le_opNorm v; have h2 := norm_projMetricInvOp_le P B hx hL
  have h3 := real_inner_le_norm (projMetricInvOp P B x v) v; nlinarith [norm_nonneg v]
end MetricOperators

section MetricAndNorm
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {M : EmbeddedHilbertSubmanifold E} (P : SubmanifoldProjection M) (B : AffineConstraint E Y)

/-- Projection-induced bilinear form `g̃_x(u, v) = ⟪K_x u, v⟫` on `feasibleTangent M B x`. -/
noncomputable def projInducedMetric (x : E) (u v : feasibleTangent M B x) : ℝ :=
  ⟪projMetricInvOp P B x u, v⟫_ℝ
/-- Norm induced by `projInducedMetric`. -/
noncomputable def projInducedNorm (x : E) (v : feasibleTangent M B x) : ℝ :=
  Real.sqrt (projInducedMetric P B x v v)
theorem projInducedMetric_def (x : E) (u v : feasibleTangent M B x) :
    projInducedMetric P B x u v = ⟪projMetricInvOp P B x u, v⟫_ℝ := rfl
theorem projInducedNorm_def (x : E) (v : feasibleTangent M B x) :
    projInducedNorm P B x v = Real.sqrt (projInducedMetric P B x v v) := rfl

/-- Ambient factorization `g̃_x(u, v) = ⟪(P_x^B)^*(K_x u), (P_x^B)^*(K_x v)⟫`. -/
theorem projInducedMetric_eq_inner_adjoint_inv {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u v : feasibleTangent M B x) :
    projInducedMetric P B x u v =
      ⟪(feasibleProj P B x).adjoint (projMetricInvOp P B x u : E),
        (feasibleProj P B x).adjoint (projMetricInvOp P B x v : E)⟫_ℝ := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
  rw [projInducedMetric_def, ← ContinuousLinearMap.adjoint_inner_right,
    (isSelfAdjoint_projMetricInvOp P B hx hL).adjoint_eq,
    ← inner_projMetricOp_eq P B hx hL, projMetricOp_apply_projMetricInvOp P B hx hL]
theorem projInducedNorm_eq_norm_adjoint_inv {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projInducedNorm P B x v = ‖(feasibleProj P B x).adjoint (projMetricInvOp P B x v : E)‖ := by
  rw [projInducedNorm_def, projInducedMetric_eq_inner_adjoint_inv P B hx hL,
    real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
theorem projInducedMetric_symm {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (u v : feasibleTangent M B x) : projInducedMetric P B x u v = projInducedMetric P B x v u := by
  simp only [projInducedMetric_eq_inner_adjoint_inv P B hx hL, real_inner_comm]
theorem projInducedMetric_add_left (x : E) (u w v : feasibleTangent M B x) :
    projInducedMetric P B x (u + w) v = projInducedMetric P B x u v + projInducedMetric P B x w v :=
  by simp only [projInducedMetric_def, map_add, inner_add_left]
theorem projInducedMetric_smul_left (x : E) (c : ℝ) (u v : feasibleTangent M B x) :
    projInducedMetric P B x (c • u) v = c * projInducedMetric P B x u v := by
  simp only [projInducedMetric_def, map_smul, real_inner_smul_left]
theorem projInducedMetric_nonneg {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    0 ≤ projInducedMetric P B x v v := by
  rw [projInducedMetric_eq_inner_adjoint_inv P B hx hL, real_inner_self_eq_norm_sq]; positivity
theorem projInducedMetric_eq_zero_iff {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projInducedMetric P B x v v = 0 ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by simp [projInducedMetric_def, hv]⟩
  have hle := norm_sq_le_inner_projMetricInvOp_mul P B hx hL v
  rw [← projInducedMetric_def, hv, zero_mul] at hle; exact norm_eq_zero.mp (by nlinarith)
theorem projInducedNorm_nonneg (x : E) (v : feasibleTangent M B x) :
    0 ≤ projInducedNorm P B x v := Real.sqrt_nonneg _
theorem projInducedNorm_sq {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (v : feasibleTangent M B x) : projInducedNorm P B x v ^ 2 = projInducedMetric P B x v v :=
  Real.sq_sqrt (projInducedMetric_nonneg P B hx hL v)
theorem projInducedNorm_eq_zero_iff {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projInducedNorm P B x v = 0 ↔ v = 0 := by
  rw [projInducedNorm_def, Real.sqrt_eq_zero (projInducedMetric_nonneg P B hx hL v),
    projInducedMetric_eq_zero_iff P B hx hL v]
theorem projInducedNorm_smul {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (c : ℝ) (v : feasibleTangent M B x) :
    projInducedNorm P B x (c • v) = |c| * projInducedNorm P B x v := by
  simp only [projInducedNorm_eq_norm_adjoint_inv P B hx hL, map_smul, Submodule.coe_smul,
    norm_smul, Real.norm_eq_abs]
/-- Cauchy--Schwarz inequality for `projInducedMetric`. -/
theorem projInducedMetric_cauchy_schwarz {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u v : feasibleTangent M B x) :
    |projInducedMetric P B x u v| ≤ projInducedNorm P B x u * projInducedNorm P B x v := by
  simp only [projInducedMetric_eq_inner_adjoint_inv P B hx hL,
    projInducedNorm_eq_norm_adjoint_inv P B hx hL, abs_real_inner_le_norm]
/-- Triangle inequality for `projInducedNorm`. -/
theorem projInducedNorm_add_le {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (u v : feasibleTangent M B x) :
    projInducedNorm P B x (u + v) ≤ projInducedNorm P B x u + projInducedNorm P B x v := by
  simp only [projInducedNorm_eq_norm_adjoint_inv P B hx hL, map_add, Submodule.coe_add,
    norm_add_le]
theorem projInducedNorm_le_norm {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (v : feasibleTangent M B x) : projInducedNorm P B x v ≤ ‖v‖ :=
  Real.sqrt_le_iff.mpr ⟨norm_nonneg v, inner_projMetricInvOp_le_norm_sq P B hx hL v⟩
theorem norm_le_projInducedNorm_mul {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ‖v‖ ≤ projInducedNorm P B x v * ‖feasibleProj P B x‖ := by
  refine (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (projInducedNorm_nonneg P B x v)
    (norm_nonneg _))).mp ?_
  rw [mul_pow, projInducedNorm_sq P B hx hL]; exact norm_sq_le_inner_projMetricInvOp_mul P B hx hL v

/-- Cauchy sequences for `projInducedNorm` coincide with ambient Cauchy sequences. -/
theorem projInducedNorm_cauchy_iff {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u : ℕ → feasibleTangent M B x) :
    (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, projInducedNorm P B x (u m - u n) < ε) ↔
      CauchySeq u := by
  rw [Metric.cauchySeq_iff]; refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · have hK : 0 < max ‖feasibleProj P B x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N, hN⟩ := h (ε / max ‖feasibleProj P B x‖ 1) (div_pos hε hK)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hle := (norm_le_projInducedNorm_mul P B hx hL (u m - u n)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ 1) (projInducedNorm_nonneg P B x (u m - u n)))
    rw [mul_comm] at hle; exact hle.trans_lt
      ((mul_lt_mul_of_pos_left (hN m hm n hn) hK).trans_eq (mul_div_cancel₀ ε hK.ne'))
  · obtain ⟨N, hN⟩ := h ε hε; exact ⟨N, fun m hm n hn ↦
      (projInducedNorm_le_norm P B hx hL _).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩

/-- Completeness of `feasibleTangent M B x` under `projInducedNorm`. -/
theorem projInducedNorm_complete {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (u : ℕ → feasibleTangent M B x)
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, projInducedNorm P B x (u m - u n) < ε) :
    ∃ l : feasibleTangent M B x,
      (∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, projInducedNorm P B x (u n - l) < ε) ∧ Tendsto u atTop (𝓝 l) := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete ((projInducedNorm_cauchy_iff P B hx hL u).mp hu)
  refine ⟨l, fun ε hε ↦ ?_, hl⟩; obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl ε hε
  exact ⟨N, fun n hn ↦ (projInducedNorm_le_norm P B hx hL _).trans_lt
    (by simpa [dist_eq_norm] using hN n hn)⟩

/-- Uniform norm equivalence between `projInducedNorm` and the ambient tangent norm on `S`. -/
theorem metric_norm_equiv {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) {S : Set E}
    (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B > 0, 1 ≤ K_B ∧ ∀ x ∈ S, ∀ v : feasibleTangent M B x,
      (1 / K_B) * ‖v‖ ≤ projInducedNorm P B x v ∧ projInducedNorm P B x v ≤ ‖v‖ := by
  obtain ⟨K_B, hKB_pos, hKB_one, hKB⟩ := exists_opNorm_feasibleProj_le hCoer hP hSf hSb
  refine ⟨K_B, hKB_pos, hKB_one, fun x hxS v ↦ ?_⟩
  have hx := hSf hxS; have hL := hCoer.isCouplingInvertible x hx
  refine ⟨?_, projInducedNorm_le_norm P B hx.1 hL v⟩
  rw [one_div_mul_eq_div, div_le_iff₀ hKB_pos]; exact (norm_le_projInducedNorm_mul P B hx.1 hL
    v).trans (mul_le_mul_of_nonneg_left (hKB x hxS) (projInducedNorm_nonneg P B x v))
end MetricAndNorm

section Continuity
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private theorem inverse_sub_inverse {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : V →L[ℝ] V} (hf : f.IsInvertible) (hg : g.IsInvertible) :
    f.inverse - g.inverse = f.inverse ∘L (g - f) ∘L g.inverse := by
  ext v; simp only [sub_apply, ContinuousLinearMap.comp_apply, map_sub, hg.self_apply_inverse,
    hf.inverse_apply_self]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private theorem continuousWithinAt_inverse_of_bound {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {S : Set E} {f : E → V →L[ℝ] V} {x : E} (hx : x ∈ S)
    (hf : ContinuousWithinAt f S x)
    (hbdd : ∃ U ∈ 𝓝[S] x, ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ U, (f y).IsInvertible ∧ ‖(f y).inverse‖ ≤ K) :
    ContinuousWithinAt (fun y ↦ (f y).inverse) S x := by
  obtain ⟨U, hU, K, hK, hb⟩ := hbdd; have hxU := (pure_le_nhdsWithin hx) hU
  rw [ContinuousWithinAt, Metric.tendsto_nhds]; intro ε hε
  have hpos : 0 < max (K ^ 2) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [hU, hf.tendsto (Metric.ball_mem_nhds _ (div_pos hε hpos))] with y hyU hyf
  have h1 : ‖(f y).inverse - (f x).inverse‖ ≤ max (K ^ 2) 1 * dist (f y) (f x) := by
    rw [inverse_sub_inverse (hb y hyU).1 (hb x hxU).1, dist_eq_norm]
    have h2 : ‖(f y).inverse ∘L (f x - f y) ∘L (f x).inverse‖ ≤ K * (‖f y - f x‖ * K) := by
      refine (((f y).inverse.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
        ((f x - f y).opNorm_comp_le _) (norm_nonneg _))).trans ?_
      rw [norm_sub_rev]; gcongr; exacts [(hb y hyU).2, (hb x hxU).2]
    exact h2.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_eq'
      (by ring))
  rw [dist_eq_norm]; exact h1.trans_lt
    ((mul_lt_mul_of_pos_left (Metric.mem_ball.mp hyf) hpos).trans_eq (mul_div_cancel₀ ε hpos.ne'))

variable {M : EmbeddedHilbertSubmanifold E}

/-- Operator-norm continuity of `x ↦ couplingOp P B x` on `feasibleSet M B`. -/
theorem continuousOn_couplingOp {P : SubmanifoldProjection M} (hP : IsProjBoundedContinuous P)
    (B : AffineConstraint E Y) : ContinuousOn (couplingOp P B) (feasibleSet M B) := by
  rw [show couplingOp P B = fun x ↦ B.op.comp ((P.proj x).comp B.op.adjoint) from
    funext (couplingOp_def P B)]
  exact continuousOn_const.clm_comp
    ((hP.2.mono (feasibleSet_subset M B)).clm_comp continuousOn_const)
/-- Operator-norm continuity of `x ↦ (couplingOp P B x).inverse` on `feasibleSet M B`. -/
theorem continuousOn_couplingOp_inverse {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) :
    ContinuousOn (fun x ↦ (couplingOp P B x).inverse) (feasibleSet M B) := by
  intro x hx; let U : Set E := Metric.ball x 1 ∩ feasibleSet M B
  have hU : U ∈ 𝓝[feasibleSet M B] x := Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one)) self_mem_nhdsWithin
  obtain ⟨K_L, hKL_pos, hKL⟩ := hCoer.exists_opNorm_inverse_le Set.inter_subset_right
    (Metric.isBounded_ball.subset Set.inter_subset_left)
  exact continuousWithinAt_inverse_of_bound hx (continuousOn_couplingOp hP B x hx)
    ⟨U, hU, K_L, hKL_pos.le, hKL⟩
/-- Operator-norm continuity of `x ↦ feasibleProj P B x` on `feasibleSet M B`. -/
theorem continuousOn_feasibleProj {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) :
    ContinuousOn (feasibleProj P B) (feasibleSet M B) := by
  have hP' := hP.2.mono (feasibleSet_subset M B)
  rw [show feasibleProj P B = fun x ↦ P.proj x - (P.proj x).comp
    (B.op.adjoint.comp ((couplingOp P B x).inverse.comp (B.op.comp (P.proj x)))) from
    funext (feasibleProj_def P B)]
  exact hP'.sub (hP'.clm_comp (continuousOn_const.clm_comp
    ((continuousOn_couplingOp_inverse hCoer hP).clm_comp (continuousOn_const.clm_comp hP'))))
/-- Ambient extension `Â_x = P_x^B (P_x^B)^* P_x^B + (I - P_x^B) : E →L[ℝ] E`. -/
noncomputable def ambientMetricOp (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : E →L[ℝ] E :=
  (feasibleProj P B x).comp ((feasibleProj P B x).adjoint.comp (feasibleProj P B x)) +
    (ContinuousLinearMap.id ℝ E - feasibleProj P B x)
theorem ambientMetricOp_def (P : SubmanifoldProjection M) (B : AffineConstraint E Y) (x : E) :
    ambientMetricOp P B x = (feasibleProj P B x).comp
      ((feasibleProj P B x).adjoint.comp (feasibleProj P B x)) +
      (ContinuousLinearMap.id ℝ E - feasibleProj P B x) := rfl
@[simp] theorem ambientMetricOp_apply (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x u : E) : ambientMetricOp P B x u =
      feasibleProj P B x ((feasibleProj P B x).adjoint (feasibleProj P B x u)) +
        (u - feasibleProj P B x u) := rfl
/-- Operator-norm continuity of `x ↦ ambientMetricOp P B x` on `feasibleSet M B`. -/
theorem continuousOn_ambientMetricOp {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) :
    ContinuousOn (ambientMetricOp P B) (feasibleSet M B) := by
  have hPB := continuousOn_feasibleProj hCoer hP
  exact (hPB.clm_comp (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E)
    (F := E)).continuous.comp_continuousOn hPB).clm_comp hPB)).add (continuousOn_const.sub hPB)
/-- Ambient extension `K̂_x = K_x P_x^B + (I - P_x^B) : E →L[ℝ] E` (totalized to `0` outside
`M.carrier` or when `couplingOp P B x` is not invertible). -/
noncomputable def ambientMetricInvOp (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
    (x : E) : E →L[ℝ] E := by
  classical
  exact if h : x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible then
    (feasibleTangent M B x).subtypeL.comp ((projMetricInvOp P B x).comp
      ((feasibleProj P B x).codRestrict (feasibleTangent M B x) (feasibleProj_mem P B h.1 h.2))) +
      (ContinuousLinearMap.id ℝ E - feasibleProj P B x)
  else 0
section AmbientInvAPI
variable (P : SubmanifoldProjection M) (B : AffineConstraint E Y)
theorem ambientMetricInvOp_def {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ambientMetricInvOp P B x =
      (feasibleTangent M B x).subtypeL.comp ((projMetricInvOp P B x).comp
        ((feasibleProj P B x).codRestrict (feasibleTangent M B x) (feasibleProj_mem P B hx hL))) +
        (ContinuousLinearMap.id ℝ E - feasibleProj P B x) := by
  rw [ambientMetricInvOp]; split_ifs with h <;> first | rfl | exact absurd ⟨hx, hL⟩ h
theorem ambientMetricInvOp_apply {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u : E) : ambientMetricInvOp P B x u =
      (projMetricInvOp P B x ⟨feasibleProj P B x u, feasibleProj_mem P B hx hL u⟩ : E) +
        (u - feasibleProj P B x u) := by rw [ambientMetricInvOp_def P B hx hL]; rfl
theorem ambientMetricInvOp_eq_zero_of_not {x : E}
    (h : ¬ (x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible)) : ambientMetricInvOp P B x = 0 := by
  rw [ambientMetricInvOp]; split_ifs; rfl
/-- Right inverse identity `Â_x ∘L K̂_x = id` on `E`. -/
theorem ambientMetricOp_comp_ambientMetricInvOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    ambientMetricOp P B x ∘L ambientMetricInvOp P B x = ContinuousLinearMap.id ℝ E := by
  ext u; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ambientMetricInvOp_apply P B hx hL, ambientMetricOp_apply]
  set w := projMetricInvOp P B x ⟨feasibleProj P B x u, feasibleProj_mem P B hx hL u⟩
  rw [map_add, feasibleProj_id P B hx w.2, map_sub, feasibleProj_apply_feasibleProj P B hx hL,
    sub_self, add_zero, ← coe_projMetricOp_apply P B hx hL w,
    projMetricOp_apply_projMetricInvOp P B hx hL]; abel
/-- Left inverse identity `K̂_x ∘L Â_x = id` on `E`. -/
theorem ambientMetricInvOp_comp_ambientMetricOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    ambientMetricInvOp P B x ∘L ambientMetricOp P B x = ContinuousLinearMap.id ℝ E := by
  ext u; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ambientMetricInvOp_apply P B hx hL, ambientMetricOp_apply]
  set uT : feasibleTangent M B x := ⟨feasibleProj P B x u, feasibleProj_mem P B hx hL u⟩
  have hPA : feasibleProj P B x (feasibleProj P B x ((feasibleProj P B x).adjoint
      (feasibleProj P B x u)) + (u - feasibleProj P B x u)) = (projMetricOp P B x uT : E) := by
    rw [map_add, feasibleProj_id P B hx (feasibleProj_mem P B hx hL _), map_sub,
      feasibleProj_apply_feasibleProj P B hx hL, sub_self, add_zero]
    rw [coe_projMetricOp_apply P B hx hL]
  rw [show ⟨_, feasibleProj_mem P B hx hL _⟩ = projMetricOp P B x uT from Subtype.ext hPA,
    projMetricInvOp_apply_projMetricOp P B hx hL, hPA, coe_projMetricOp_apply P B hx hL]
  change (uT : E) + _ = u; dsimp only [uT]; abel
theorem isInvertible_ambientMetricOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : (ambientMetricOp P B x).IsInvertible :=
  ContinuousLinearMap.IsInvertible.of_inverse
    (ambientMetricOp_comp_ambientMetricInvOp P B hx hL)
    (ambientMetricInvOp_comp_ambientMetricOp P B hx hL)
theorem ambientMetricInvOp_eq_inverse {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    ambientMetricInvOp P B x = (ambientMetricOp P B x).inverse :=
  (ContinuousLinearMap.inverse_eq (ambientMetricOp_comp_ambientMetricInvOp P B hx hL)
    (ambientMetricInvOp_comp_ambientMetricOp P B hx hL)).symm
@[simp] theorem ambientMetricInvOp_apply_mem {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    ambientMetricInvOp P B x (v : E) = (projMetricInvOp P B x v : E) := by
  rw [ambientMetricInvOp_apply P B hx hL]; have hv := feasibleProj_id P B hx v.2
  rw [show (⟨feasibleProj P B x (v : E), _⟩ : feasibleTangent M B x) = v from Subtype.ext hv,
    hv, sub_self, add_zero]
/-- Operator-norm bound `‖K̂_x‖ ≤ 1 + 2 * ‖P_x^B‖`. -/
theorem opNorm_ambientMetricInvOp_le {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    ‖ambientMetricInvOp P B x‖ ≤ 1 + 2 * ‖feasibleProj P B x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hK1 : ‖(projMetricInvOp P B x ⟨feasibleProj P B x u,
      feasibleProj_mem P B hx hL u⟩ : E)‖ ≤ 1 * (‖feasibleProj P B x‖ * ‖u‖) :=
    ((projMetricInvOp P B x).le_opNorm _).trans (mul_le_mul (norm_projMetricInvOp_le P B hx hL)
      ((feasibleProj P B x).le_opNorm u) (norm_nonneg _) zero_le_one)
  have hP := (feasibleProj P B x).le_opNorm u
  have h2 : ‖u - feasibleProj P B x u‖ ≤ ‖u‖ + ‖feasibleProj P B x‖ * ‖u‖ :=
    (norm_sub_le _ _).trans (by linarith)
  rw [ambientMetricInvOp_apply P B hx hL]
  exact ((norm_add_le _ _).trans (add_le_add hK1 h2)).trans_eq (by ring)
theorem projInducedMetric_eq_inner_ambientMetricInvOp {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u v : feasibleTangent M B x) :
    projInducedMetric P B x u v = ⟪ambientMetricInvOp P B x (u : E), (v : E)⟫_ℝ := by
  rw [projInducedMetric_def, ambientMetricInvOp_apply_mem P B hx hL u]; rfl
end AmbientInvAPI
/-- Operator-norm continuity of `x ↦ ambientMetricInvOp P B x` on `feasibleSet M B`. -/
theorem continuousOn_ambientMetricInvOp {P : SubmanifoldProjection M} {B : AffineConstraint E Y}
    (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) :
    ContinuousOn (ambientMetricInvOp P B) (feasibleSet M B) := by
  intro x hx; let U : Set E := Metric.ball x 1 ∩ feasibleSet M B
  have hU : U ∈ 𝓝[feasibleSet M B] x := Filter.inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x zero_lt_one)) self_mem_nhdsWithin
  obtain ⟨K_B, _, _, hKB⟩ := exists_opNorm_feasibleProj_le hCoer hP Set.inter_subset_right
    (Metric.isBounded_ball.subset Set.inter_subset_left)
  have hinv : ContinuousWithinAt (fun y ↦ (ambientMetricOp P B y).inverse) (feasibleSet M B) x := by
    refine continuousWithinAt_inverse_of_bound hx (continuousOn_ambientMetricOp hCoer hP x hx)
      ⟨U, hU, 1 + 2 * K_B, by positivity, fun y hyU ↦ ?_⟩
    have hyL := hCoer.isCouplingInvertible y hyU.2
    refine ⟨isInvertible_ambientMetricOp P B hyU.2.1 hyL, ?_⟩
    rw [← ambientMetricInvOp_eq_inverse P B hyU.2.1 hyL]
    linarith [opNorm_ambientMetricInvOp_le P B hyU.2.1 hyL, hKB y hyU]
  exact hinv.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr ⟨feasibleSet M B,
    self_mem_nhdsWithin, fun y hy ↦ ambientMetricInvOp_eq_inverse P B hy.1
      (hCoer.isCouplingInvertible y hy)⟩)
    (ambientMetricInvOp_eq_inverse P B hx.1 (hCoer.isCouplingInvertible x hx))
/-- Joint continuity of `(p : E × E × E) ↦ ⟪ambientMetricInvOp P B p.1 p.2.1, p.2.2⟫_ℝ` on
`feasibleSet M B ×ˢ Set.univ`. -/
theorem continuousOn_projInducedMetric_ambient {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P) :
    ContinuousOn (fun p : E × E × E ↦ ⟪ambientMetricInvOp P B p.1 p.2.1, p.2.2⟫_ℝ)
      (feasibleSet M B ×ˢ (Set.univ : Set (E × E))) := by
  have hK : ContinuousOn (fun p : E × E × E ↦ ambientMetricInvOp P B p.1)
      (feasibleSet M B ×ˢ (Set.univ : Set (E × E))) :=
    (continuousOn_ambientMetricInvOp hCoer hP).comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  exact (hK.clm_apply (continuous_fst.comp continuous_snd).continuousOn).inner
    (continuous_snd.comp continuous_snd).continuousOn
end Continuity

section ExactGradientAndCorollaries
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {M : EmbeddedHilbertSubmanifold E}

/-- Projection-induced gradient `G_x = P_x^B (P_x^B)^* grad J(x) ∈ E`. -/
noncomputable def projGrad (J : CoerciveObjective E) (P : SubmanifoldProjection M)
    (B : AffineConstraint E Y) (x : E) : E :=
  feasibleProj P B x ((feasibleProj P B x).adjoint (J.ambGrad x))

section ProjGradAPI
variable (J : CoerciveObjective E) (P : SubmanifoldProjection M) (B : AffineConstraint E Y)

theorem projGrad_def (x : E) :
    projGrad J P B x = feasibleProj P B x ((feasibleProj P B x).adjoint (J.ambGrad x)) := rfl
theorem projGrad_mem {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible) :
    projGrad J P B x ∈ feasibleTangent M B x := feasibleProj_mem P B hx hL _

/-- Operator relation `G_x = A_x grad J^B(x)`. -/
theorem projGrad_eq_projMetricOp_riemannianGrad {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : projGrad J P B x =
      (projMetricOp P B x ⟨riemannianGrad J M B x, riemannianGrad_mem hx⟩ : E) := by
  rw [projGrad_def, feasibleProj_adjoint_ambGrad_eq J P B hx hL, coe_projMetricOp_apply P B hx hL]

/-- Exact gradient characterization `g̃_x(G_x, v) = ⟪grad J^B(x), v⟫`. -/
theorem projInducedMetric_projGrad_eq_riemannianGrad {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projInducedMetric P B x ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ v =
      ⟪riemannianGrad J M B x, (v : E)⟫_ℝ := by
  have hG : (⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ : feasibleTangent M B x) =
      projMetricOp P B x ⟨riemannianGrad J M B x, riemannianGrad_mem hx⟩ :=
    Subtype.ext (projGrad_eq_projMetricOp_riemannianGrad J P B hx hL)
  rw [projInducedMetric_def, hG, projMetricInvOp_apply_projMetricOp P B hx hL]; rfl

/-- Weak ambient gradient characterization `g̃_x(G_x, v) = ⟪grad J(x), v⟫`. -/
theorem projInducedMetric_projGrad_eq_ambGrad {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : feasibleTangent M B x) :
    projInducedMetric P B x ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ v =
      ⟪J.ambGrad x, (v : E)⟫_ℝ := by
  rw [projInducedMetric_projGrad_eq_riemannianGrad J P B hx hL, J.ambGrad_def]
  exact inner_riemannianGrad_eq v.2

/-- Exact norm identity `‖G_x‖_{g̃_x} = ‖(P_x^B)^* grad J(x)‖`. -/
theorem projInducedNorm_projGrad_eq_norm_adjoint {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    projInducedNorm P B x ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ =
      ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ := by
  refine (sq_eq_sq₀ (projInducedNorm_nonneg _ _ _ _) (norm_nonneg _)).mp ?_
  rw [projInducedNorm_sq P B hx hL, projInducedMetric_projGrad_eq_ambGrad J P B hx hL]
  change ⟪J.ambGrad x, projGrad J P B x⟫_ℝ = _
  rw [projGrad_def, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

/-- Pointwise lower bound `‖grad J^B(x)‖ ≤ ‖G_x‖_{g̃_x}`. -/
theorem riemannianGrad_norm_le_projInducedNorm_projGrad {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ‖riemannianGrad J M B x‖ ≤
      projInducedNorm P B x ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ := by
  let g : feasibleTangent M B x := ⟨riemannianGrad J M B x, riemannianGrad_mem hx⟩
  let G : feasibleTangent M B x := ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩
  by_cases hg : g = 0; · change ‖g‖ ≤ _; rw [hg, norm_zero]; exact projInducedNorm_nonneg _ _ _ _
  have h0 : ‖g‖ ^ 2 = projInducedMetric P B x G g := by
    rw [projInducedMetric_projGrad_eq_riemannianGrad J P B hx hL g, real_inner_self_eq_norm_sq]; rfl
  have h2 : ‖g‖ ^ 2 ≤ projInducedNorm P B x G * ‖g‖ :=
    (h0 ▸ (le_abs_self _).trans (projInducedMetric_cauchy_schwarz P B hx hL G g)).trans
      (mul_le_mul_of_nonneg_left (projInducedNorm_le_norm P B hx hL g)
        (projInducedNorm_nonneg P B x G))
  exact le_of_mul_le_mul_right (by simpa [sq] using h2) (norm_pos_iff.mpr hg)
/-- Pointwise upper bound `‖G_x‖_{g̃_x} ≤ ‖P_x^B‖ * ‖grad J^B(x)‖`. -/
theorem projInducedNorm_projGrad_le {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    projInducedNorm P B x ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ ≤
      ‖feasibleProj P B x‖ * ‖riemannianGrad J M B x‖ := by
  rw [projInducedNorm_projGrad_eq_norm_adjoint J P B hx hL,
    feasibleProj_adjoint_ambGrad_eq J P B hx hL, ← ContinuousLinearMap.adjoint.norm_map]
  exact ContinuousLinearMap.le_opNorm _ _
/-- Pointwise inner-product coercivity `‖grad J^B(x)‖^2 ≤ ⟪G_x, grad J^B(x)⟫`. -/
theorem norm_sq_riemannianGrad_le_inner_projGrad {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    ‖riemannianGrad J M B x‖ ^ 2 ≤ ⟪projGrad J P B x, riemannianGrad J M B x⟫_ℝ := by
  let g : feasibleTangent M B x := ⟨riemannianGrad J M B x, riemannianGrad_mem hx⟩
  change ‖g‖ ^ 2 ≤ ⟪projGrad J P B x, (g : E)⟫_ℝ
  rw [projGrad_eq_projMetricOp_riemannianGrad J P B hx hL]; exact coercive_projMetricOp P B hx hL g
/-- Pointwise lower bound `‖grad J^B(x)‖ ≤ ‖G_x‖`. -/
theorem riemannianGrad_norm_le_projGrad {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ‖riemannianGrad J M B x‖ ≤ ‖projGrad J P B x‖ := by
  by_cases hg : riemannianGrad J M B x = 0; · simp [hg]
  exact le_of_mul_le_mul_right (by simpa [sq] using
    (norm_sq_riemannianGrad_le_inner_projGrad J P B hx hL).trans (real_inner_le_norm _ _))
    (norm_pos_iff.mpr hg)
/-- Pointwise upper bound `‖G_x‖ ≤ ‖P_x^B‖^2 * ‖grad J^B(x)‖`. -/
theorem projGrad_norm_le {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible) :
    ‖projGrad J P B x‖ ≤ ‖feasibleProj P B x‖ ^ 2 * ‖riemannianGrad J M B x‖ := by
  let g : feasibleTangent M B x := ⟨riemannianGrad J M B x, riemannianGrad_mem hx⟩
  rw [projGrad_eq_projMetricOp_riemannianGrad J P B hx hL]
  change ‖projMetricOp P B x g‖ ≤ ‖feasibleProj P B x‖ ^ 2 * ‖g‖
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (opNorm_projMetricOp_le P B x) (norm_nonneg g))
private theorem inner_projGrad_riemannianGrad_ge_of_le {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) {K : ℝ} (hK : 0 < K) (hle : ‖feasibleProj P B x‖ ≤ K) :
    (1 / K ^ 2) * ‖projGrad J P B x‖ * ‖riemannianGrad J M B x‖ ≤
      ⟪projGrad J P B x, riemannianGrad J M B x⟫_ℝ := by
  have hG : ‖projGrad J P B x‖ ≤ K ^ 2 * ‖riemannianGrad J M B x‖ := (projGrad_norm_le J P B hx
    hL).trans (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hK.le).mpr hle)
    (norm_nonneg _))
  have hK2 : K ^ 2 ≠ 0 := pow_ne_zero 2 hK.ne'
  have h1 : (1 / K ^ 2) * ‖projGrad J P B x‖ * ‖riemannianGrad J M B x‖ ≤
      ‖riemannianGrad J M B x‖ ^ 2 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG (by positivity))
      (norm_nonneg _)).trans_eq ?_; field_simp
  exact h1.trans (norm_sq_riemannianGrad_le_inner_projGrad J P B hx hL)
/-- Pointwise gradient norm and angle equivalences with `1 ≤ max ‖P_x^B‖ 1`. -/
theorem pointwise_norm_equivalences_max {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    let K := max ‖feasibleProj P B x‖ 1
    let G : feasibleTangent M B x := ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩
    1 ≤ K ∧ (‖riemannianGrad J M B x‖ ≤ projInducedNorm P B x G ∧
      projInducedNorm P B x G ≤ K * ‖riemannianGrad J M B x‖) ∧
      (‖riemannianGrad J M B x‖ ≤ ‖projGrad J P B x‖ ∧
        ‖projGrad J P B x‖ ≤ K ^ 2 * ‖riemannianGrad J M B x‖) ∧
      (1 / K ^ 2) * ‖projGrad J P B x‖ * ‖riemannianGrad J M B x‖ ≤
        ⟪projGrad J P B x, riemannianGrad J M B x⟫_ℝ := by
  have hK : 0 < max ‖feasibleProj P B x‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  exact ⟨le_max_right _ _, ⟨riemannianGrad_norm_le_projInducedNorm_projGrad J P B hx hL,
    (projInducedNorm_projGrad_le J P B hx hL).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))⟩, ⟨riemannianGrad_norm_le_projGrad J P B hx hL,
    (projGrad_norm_le J P B hx hL).trans (mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (norm_nonneg _) hK.le).mpr (le_max_left _ _)) (norm_nonneg _))⟩,
    inner_projGrad_riemannianGrad_ge_of_le J P B hx hL hK (le_max_left _ _)⟩
/-- Guarded pointwise angle estimate `(1 / ‖P_x^B‖^2) * ‖G_x‖ * ‖grad J^B(x)‖ ≤ ...`. -/
theorem inner_projGrad_riemannianGrad_ge_pointwise {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    (1 / ‖feasibleProj P B x‖ ^ 2) * ‖projGrad J P B x‖ * ‖riemannianGrad J M B x‖ ≤
      ⟪projGrad J P B x, riemannianGrad J M B x⟫_ℝ := by
  by_cases hP : feasibleProj P B x = 0
  · simpa [hP] using (sq_nonneg _).trans (norm_sq_riemannianGrad_le_inner_projGrad J P B hx hL)
  · exact inner_projGrad_riemannianGrad_ge_of_le J P B hx hL (norm_pos_iff.mpr hP) le_rfl
end ProjGradAPI

/-- Pullback differential identity `g̃_x(G_x, v) = fderiv ℝ (pullbackSub J R P B x) 0 v`. -/
theorem projInducedMetric_projGrad_eq_fderiv_pullbackSub (J : CoerciveObjective E)
    (R : GlobalRetraction M) (P : SubmanifoldProjection M) (B : AffineConstraint E Y) {x : E}
    (hx : x ∈ feasibleSet M B) (hL : (couplingOp P B x).IsInvertible)
    (v : feasibleTangent M B x) :
    projInducedMetric P B x ⟨projGrad J P B x, projGrad_mem J P B hx.1 hL⟩ v =
      fderiv ℝ (pullbackSub J R P B x) 0 v := by
  have : CompleteSpace (feasibleTangent M B x) := completeSpace_feasibleTangent B hx.1
  have hfv := DFunLike.congr_fun ((contDiffAt_pullbackSub_zero J R P B hx hL).differentiableAt
    (by decide)).hasGradientAt.hasFDerivAt.fderiv v
  rw [InnerProductSpace.toDual_apply_apply] at hfv
  rw [projInducedMetric_projGrad_eq_riemannianGrad J P B hx.1 hL,
    inner_riemannianGrad_eq_pullbackGrad J R P B hx hL, pullbackGrad_def]; exact hfv.symm

/-- Uniform angle estimate on bounded feasible subsets `S ⊆ feasibleSet M B`. -/
theorem inner_projGrad_riemannianGrad_ge (J : CoerciveObjective E) {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B > 0, 1 ≤ K_B ∧ ∀ x ∈ S, (1 / K_B ^ 2) * ‖projGrad J P B x‖ *
      ‖riemannianGrad J M B x‖ ≤ ⟪projGrad J P B x, riemannianGrad J M B x⟫_ℝ := by
  obtain ⟨K_B, hKB_pos, hKB_one, hKB⟩ := exists_opNorm_feasibleProj_le hCoer hP hSf hSb
  exact ⟨K_B, hKB_pos, hKB_one, fun x hxS ↦ inner_projGrad_riemannianGrad_ge_of_le J P B
    (hSf hxS).1 (hCoer.isCouplingInvertible x (hSf hxS)) hKB_pos (hKB x hxS)⟩

/-- Uniform gradient norm and angle equivalences on any bounded feasible subset `S`. -/
theorem uniform_norm_equivalences (J : CoerciveObjective E) {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B > 0, 1 ≤ K_B ∧ ∀ x (hxS : x ∈ S),
      let G : feasibleTangent M B x :=
        ⟨projGrad J P B x, projGrad_mem J P B (hSf hxS).1 (hCoer.isCouplingInvertible x (hSf hxS))⟩
      (‖riemannianGrad J M B x‖ ≤ projInducedNorm P B x G ∧
        projInducedNorm P B x G = ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ ∧
        projInducedNorm P B x G ≤ K_B * ‖riemannianGrad J M B x‖) ∧
      (‖riemannianGrad J M B x‖ ≤ ‖projGrad J P B x‖ ∧
        ‖projGrad J P B x‖ ≤ K_B ^ 2 * ‖riemannianGrad J M B x‖) ∧
      (1 / K_B ^ 2) * ‖projGrad J P B x‖ * ‖riemannianGrad J M B x‖ ≤
        ⟪projGrad J P B x, riemannianGrad J M B x⟫_ℝ := by
  obtain ⟨K_B, hKB_pos, hKB_one, hKB⟩ := exists_opNorm_feasibleProj_le hCoer hP hSf hSb
  refine ⟨K_B, hKB_pos, hKB_one, fun x hxS ↦ ?_⟩
  have hx := (hSf hxS).1; have hL := hCoer.isCouplingInvertible x (hSf hxS)
  exact ⟨⟨riemannianGrad_norm_le_projInducedNorm_projGrad J P B hx hL,
      projInducedNorm_projGrad_eq_norm_adjoint J P B hx hL, (projInducedNorm_projGrad_le J P B hx
        hL).trans (mul_le_mul_of_nonneg_right (hKB x hxS) (norm_nonneg _))⟩,
    ⟨riemannianGrad_norm_le_projGrad J P B hx hL, (projGrad_norm_le J P B hx hL).trans
      (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (norm_nonneg _) hKB_pos.le).mpr (hKB x hxS))
        (norm_nonneg _))⟩, inner_projGrad_riemannianGrad_ge_of_le J P B hx hL hKB_pos (hKB x hxS)⟩
end ExactGradientAndCorollaries
end Papers.arxiv_2607_10861
