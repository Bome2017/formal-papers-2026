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

public import Papers.arxiv_2607_10861.MetricGradient

/-!
# Trust-Region Quadratic Model and Projection-Induced CG--Steihaug Method

Section 8.1 (`subsec:algorithmTRdesign`, `Part_I_Final.tex` ll. 2460–3086) of Song, Xue, Yuan,
and Yue, *Optimization on Affine-Transversal Hilbert Submanifolds: Part I -- Theoretical
Foundations* (`arXiv:2607.10861`): trust-region model `(8.1)–(8.3)` & Alg. 3 (`trModel`,
`IsCauchyDecrease`, `trNextRadius`, `trNextPoint`, `trStepRatio`, `trTerminationMeasure`),
Alg. 4 (`ClassicalCGState`, weak characterizations `(8.7)–(8.8)`), projection-induced operators
`(8.9)–(8.13)` (`ambientModelHess`, `projModelHessOp`), and Alg. 5 / Props. 8.1–8.3 /
Lemmas 8.1–8.2 / Remark 8.5 (`boundaryStepLen`, `cauchyPoint`, `ProjCGState`, `projCGSeq`,
`projCGSteihaug`, `IsProjCGOutput`). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2607_10861

open scoped InnerProductSpace

section ScalarHelpers
/-- Guarded Cauchy radius `min Δ (gNorm / hNorm)`, equal to `Δ` when `hNorm = 0`. -/
noncomputable def cauchyRadiusBound (Δ gNorm hNorm : ℝ) : ℝ :=
  if hNorm = 0 then Δ else min Δ (gNorm / hNorm)
theorem cauchyRadiusBound_def (Δ gNorm hNorm : ℝ) : cauchyRadiusBound Δ gNorm hNorm =
    if hNorm = 0 then Δ else min Δ (gNorm / hNorm) := rfl
@[simp] theorem cauchyRadiusBound_zero (Δ gNorm : ℝ) : cauchyRadiusBound Δ gNorm 0 = Δ := by
  simp [cauchyRadiusBound_def]
theorem cauchyRadiusBound_eq_min (Δ gNorm : ℝ) {hNorm : ℝ} (hh : 0 < hNorm) :
    cauchyRadiusBound Δ gNorm hNorm = min Δ (gNorm / hNorm) := by
  simp [cauchyRadiusBound_def, hh.ne']
theorem cauchyRadiusBound_le_left (Δ gNorm hNorm : ℝ) : cauchyRadiusBound Δ gNorm hNorm ≤ Δ := by
  rw [cauchyRadiusBound_def]; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
theorem cauchyRadiusBound_nonneg {Δ gNorm hNorm : ℝ} (hΔ : 0 ≤ Δ) (hg : 0 ≤ gNorm)
    (hh : 0 ≤ hNorm) : 0 ≤ cauchyRadiusBound Δ gNorm hNorm := by
  rw [cauchyRadiusBound_def]; split_ifs <;> [exact hΔ; exact le_min hΔ (div_nonneg hg hh)]
theorem cauchyRadiusBound_mono_left (Δ : ℝ) {g₁ g₂ hNorm : ℝ} (hg : g₁ ≤ g₂) (hh : 0 ≤ hNorm) :
    cauchyRadiusBound Δ g₁ hNorm ≤ cauchyRadiusBound Δ g₂ hNorm := by
  rw [cauchyRadiusBound_def, cauchyRadiusBound_def]
  split_ifs <;> [exact le_rfl; exact min_le_min_left Δ (div_le_div_of_nonneg_right hg hh)]
theorem min_div_le_cauchyRadiusBound (Δ gNorm hNorm : ℝ) :
    min Δ (gNorm / hNorm) ≤ cauchyRadiusBound Δ gNorm hNorm := by
  rw [cauchyRadiusBound_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
theorem min_div_le_cauchyRadiusBound_of_le (Δ : ℝ) {gNorm hNorm β_H : ℝ} (hg : 0 ≤ gNorm)
    (hh : 0 ≤ hNorm) (hle : hNorm ≤ β_H) :
    min Δ (gNorm / β_H) ≤ cauchyRadiusBound Δ gNorm hNorm := by
  rw [cauchyRadiusBound_def]; split_ifs with h0 <;> [exact min_le_left _ _;
    exact min_le_min_left Δ (div_le_div_of_nonneg_left hg (lt_of_le_of_ne hh (Ne.symm h0)) hle)]
/-- Trust-region radius update `Δ^{k+1}` in Algorithm 3 (`alg:trust-region`). -/
noncomputable def trNextRadius (Δ Δbar ρ pNorm : ℝ) : ℝ :=
  if ρ < 1 / 4 then (1 / 4 : ℝ) * Δ else if 3 / 4 < ρ ∧ pNorm = Δ then min (2 * Δ) Δbar else Δ
theorem trNextRadius_def (Δ Δbar ρ pNorm : ℝ) : trNextRadius Δ Δbar ρ pNorm = if ρ < 1 / 4 then
    (1 / 4 : ℝ) * Δ else if 3 / 4 < ρ ∧ pNorm = Δ then min (2 * Δ) Δbar else Δ := rfl
theorem trNextRadius_pos {Δ Δbar ρ pNorm : ℝ} (hΔ : 0 < Δ) (hΔbar : 0 < Δbar) :
    0 < trNextRadius Δ Δbar ρ pNorm := by rw [trNextRadius_def]; split_ifs <;> positivity
theorem trNextRadius_le {Δ Δbar ρ pNorm : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ Δbar) :
    trNextRadius Δ Δbar ρ pNorm ≤ Δbar := by
  rw [trNextRadius_def]; split_ifs <;> [linarith; exact min_le_right _ _; exact hΔ]
/-- Iterate acceptance rule `x^{k+1}` in Algorithm 3 (`alg:trust-region`). -/
noncomputable def trNextPoint {α : Type*} (x xPlus : α) (ρ rTilde : ℝ) : α :=
  if rTilde < ρ then xPlus else x
theorem trNextPoint_def {α : Type*} (x xPlus : α) (ρ rTilde : ℝ) :
    trNextPoint x xPlus ρ rTilde = if rTilde < ρ then xPlus else x := rfl
end ScalarHelpers

section AmbientSpaces
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {M : EmbeddedHilbertSubmanifold E}

section ModelAndAlg34
variable (J : CoerciveObjective E) (R : GlobalRetraction M) (P : SubmanifoldProjection M)
  (B : AffineConstraint E Y)

/-- Local quadratic trust-region model `m_k(p)` on `feasibleTangent M B x` `(8.1)–(8.2)`. -/
noncomputable def trModel (x : E) (p : feasibleTangent M B x) : ℝ :=
  J.val x + ⟪riemannianGrad J M B x, (p : E)⟫_ℝ + (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ
theorem trModel_def (x : E) (p : feasibleTangent M B x) : trModel J R P B x p = J.val x +
    ⟪riemannianGrad J M B x, (p : E)⟫_ℝ + (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ := rfl
@[simp] theorem trModel_zero (x : E) : trModel J R P B x 0 = J.val x := by simp [trModel_def]
theorem trModel_sub_zero (x : E) (p : feasibleTangent M B x) : trModel J R P B x p -
    trModel J R P B x 0 = ⟪riemannianGrad J M B x, (p : E)⟫_ℝ +
      (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ := by rw [trModel_def, trModel_zero]; ring
/-- Pullback-derivative form `(8.1)` of `trModel`. -/
theorem trModel_eq_pullback {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (p : feasibleTangent M B x) : trModel J R P B x p =
      pullbackSub J R P B x 0 + ⟪pullbackGrad J R P B x, p⟫_ℝ +
        (1 / 2 : ℝ) * ⟪pullbackHessOp J R P B x p, p⟫_ℝ := by
  rw [trModel_def, pullbackSub_zero J R P B hx hL,
    inner_riemannianGrad_eq_pullbackGrad J R P B hx hL p]
/-- Ambient model Hessian `H^k = Hess J(x) + π_x : E →L[ℝ] E` `(8.9)`. -/
noncomputable def ambientModelHess (x : E) : E →L[ℝ] E := J.ambHess x + pullbackRieszOp J R P B x
theorem ambientModelHess_def (x : E) :
    ambientModelHess J R P B x = J.ambHess x + pullbackRieszOp J R P B x := rfl
@[simp] theorem ambientModelHess_apply (x v : E) :
    ambientModelHess J R P B x v = J.ambHess x v + pullbackRieszOp J R P B x v := rfl
theorem isSelfAdjoint_ambientModelHess {x : E} (hx : x ∈ M.carrier) : IsSelfAdjoint
    (ambientModelHess J R P B x) :=
  (J.isSelfAdjoint_ambHess x).add (isSelfAdjoint_pullbackRieszOp J R P B hx)
/-- Ambient representation `(8.11)` (first equality) of `trModel`. -/
theorem trModel_eq_ambient {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (p : feasibleTangent M B x) : trModel J R P B x p =
      J.val x + ⟪J.ambGrad x, (p : E)⟫_ℝ +
        (1 / 2 : ℝ) * ⟪ambientModelHess J R P B x (p : E), (p : E)⟫_ℝ := by
  rw [trModel_def, J.ambGrad_def, inner_riemannianGrad_eq p.2,
    inner_pullbackHessOp_eq J R P B hx hL p p, ambientModelHess_def]
/-- Riesz representation identity `(8.10)`: `g̃_x(P_x^B (P_x^B)^* w, z) = ⟪w, z⟫_E`. -/
theorem projInducedMetric_feasibleProj_adjoint_eq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (w : E) (z : feasibleTangent M B x) :
    projInducedMetric P B x ⟨feasibleProj P B x ((feasibleProj P B x).adjoint w),
      feasibleProj_mem P B hx hL _⟩ z = ⟪w, (z : E)⟫_ℝ := by
  rw [projInducedMetric_symm P B hx hL _ z, projInducedMetric_def]
  change ⟪(projMetricInvOp P B x z : E), feasibleProj P B x ((feasibleProj P B x).adjoint w)⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
    ← coe_projMetricOp_apply P B hx hL, projMetricOp_apply_projMetricInvOp P B hx hL z,
    real_inner_comm]
/-- Projection-induced Hessian `H_k = P_x^B (P_x^B)^* H^k |_{T_x M^B}` (totalized to `0`). -/
noncomputable def projModelHessOp (x : E) : feasibleTangent M B x →L[ℝ] feasibleTangent M B x := by
  classical
  exact if h : x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible then
    ((feasibleProj P B x).comp ((feasibleProj P B x).adjoint.comp
      ((ambientModelHess J R P B x).comp (feasibleTangent M B x).subtypeL))).codRestrict
      (feasibleTangent M B x) fun _ ↦ feasibleProj_mem P B h.1 h.2 _ else 0
theorem projModelHessOp_def {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible) :
    projModelHessOp J R P B x = ((feasibleProj P B x).comp ((feasibleProj P B x).adjoint.comp
      ((ambientModelHess J R P B x).comp (feasibleTangent M B x).subtypeL))).codRestrict
      (feasibleTangent M B x) fun _ ↦ feasibleProj_mem P B hx hL _ := by
  rw [projModelHessOp]; split_ifs with h <;> first | rfl | exact absurd ⟨hx, hL⟩ h
@[simp] theorem coe_projModelHessOp_apply {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u : feasibleTangent M B x) :
    (projModelHessOp J R P B x u : E) = feasibleProj P B x ((feasibleProj P B x).adjoint
      (ambientModelHess J R P B x (u : E))) := by rw [projModelHessOp_def J R P B hx hL]; rfl
theorem projModelHessOp_eq_zero_of_not {x : E}
    (h : ¬ (x ∈ M.carrier ∧ (couplingOp P B x).IsInvertible)) :
    projModelHessOp J R P B x = 0 := by rw [projModelHessOp]; split_ifs; rfl
/-- Curvature identity `(8.13)`: `g̃_x(H_k u, v) = ⟪H^k u, v⟫_E`. -/
theorem projInducedMetric_projModelHessOp_eq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u v : feasibleTangent M B x) :
    projInducedMetric P B x (projModelHessOp J R P B x u) v =
      ⟪ambientModelHess J R P B x (u : E), (v : E)⟫_ℝ := by
  rw [← projInducedMetric_feasibleProj_adjoint_eq P B hx hL (ambientModelHess J R P B x (u : E)) v]
  congr 1; exact Subtype.ext (coe_projModelHessOp_apply J R P B hx hL u)
/-- Self-adjointness of `projModelHessOp` with respect to `projInducedMetric`. -/
theorem projInducedMetric_projModelHessOp_symm {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (u v : feasibleTangent M B x) :
    projInducedMetric P B x (projModelHessOp J R P B x u) v =
      projInducedMetric P B x u (projModelHessOp J R P B x v) := by
  rw [projInducedMetric_projModelHessOp_eq J R P B hx hL u v, projInducedMetric_symm P B hx hL u _,
    projInducedMetric_projModelHessOp_eq J R P B hx hL v u,
    ← ContinuousLinearMap.adjoint_inner_right,
    (isSelfAdjoint_ambientModelHess J R P B hx).adjoint_eq, real_inner_comm]
/-- Projection-induced metric representation `(8.11)` of `trModel`. -/
theorem trModel_eq_projInducedMetric {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (p : feasibleTangent M B x) : trModel J R P B x p =
      J.val x + projInducedMetric P B x ⟨projGrad J P B x, projGrad_mem J P B hx.1 hL⟩ p +
        (1 / 2 : ℝ) * projInducedMetric P B x (projModelHessOp J R P B x p) p := by
  rw [trModel_eq_ambient J R P B hx hL p, projInducedMetric_projGrad_eq_ambGrad J P B hx.1 hL p,
    projInducedMetric_projModelHessOp_eq J R P B hx.1 hL p p]
/-- Cauchy decrease condition `(8.6)` with `/ 0`-guarded `cauchyRadiusBound`. -/
def IsCauchyDecrease (x : E) (Δ c₁ : ℝ) (p : feasibleTangent M B x) : Prop :=
  ‖p‖ ≤ Δ ∧ c₁ * ‖riemannianGrad J M B x‖ *
      cauchyRadiusBound Δ ‖riemannianGrad J M B x‖ ‖pullbackHessOp J R P B x‖ ≤
    trModel J R P B x 0 - trModel J R P B x p
@[simp] theorem isCauchyDecrease_iff (x : E) (Δ c₁ : ℝ) (p : feasibleTangent M B x) :
    IsCauchyDecrease J R P B x Δ c₁ p ↔ ‖p‖ ≤ Δ ∧ c₁ * ‖riemannianGrad J M B x‖ *
      cauchyRadiusBound Δ ‖riemannianGrad J M B x‖ ‖pullbackHessOp J R P B x‖ ≤
        trModel J R P B x 0 - trModel J R P B x p := Iff.rfl
/-- Agreement ratio `ρ_k` `(8.4)` in Algorithm 3 (`alg:trust-region`). -/
noncomputable def trStepRatio (x : E) (p : feasibleTangent M B x) : ℝ :=
  (pullbackObj J R P B x 0 - pullbackObj J R P B x (p : E)) /
    (trModel J R P B x 0 - trModel J R P B x p)
theorem trStepRatio_def (x : E) (p : feasibleTangent M B x) : trStepRatio J R P B x p =
    (pullbackObj J R P B x 0 - pullbackObj J R P B x (p : E)) /
      (trModel J R P B x 0 - trModel J R P B x p) := rfl
/-- Computable trust-region stopping measure `η_k = ‖(P_x^B)^* grad J(x)‖` `(8.5)`. -/
noncomputable def trTerminationMeasure (x : E) : ℝ := ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖
theorem trTerminationMeasure_def (x : E) :
    trTerminationMeasure J P B x = ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ := rfl
theorem trTerminationMeasure_eq_projInducedNorm {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : trTerminationMeasure J P B x =
      projInducedNorm P B x ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩ :=
  (projInducedNorm_projGrad_eq_norm_adjoint J P B hx hL).symm
theorem trTerminationMeasure_pos_iff {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    0 < trTerminationMeasure J P B x ↔ riemannianGrad J M B x ≠ 0 := by
  rw [trTerminationMeasure_def]; refine ⟨fun h hg ↦ by
    simp [feasibleProj_adjoint_ambGrad_eq J P B hx hL, hg] at h, fun hg ↦ ((norm_pos_iff.mpr
      hg).trans_le (riemannianGrad_norm_le_projInducedNorm_projGrad J P B hx hL)).trans_eq
      (projInducedNorm_projGrad_eq_norm_adjoint J P B hx hL)⟩
private theorem eq_of_inner_feasibleProj_eq {x : E} (hx : x ∈ M.carrier) (u v : E)
    (hu : u ∈ feasibleTangent M B x) (hv : v ∈ feasibleTangent M B x)
    (h : ∀ w : E, ⟪u, feasibleProj P B x w⟫_ℝ = ⟪v, feasibleProj P B x w⟫_ℝ) : u = v :=
  sub_eq_zero.mp <| inner_self_eq_zero.mp (by rw [inner_sub_left,
    ← feasibleProj_id P B hx (Submodule.sub_mem _ hu hv), h, sub_self] : ⟪u - v, u - v⟫_ℝ = 0)
/-- Weak characterization `(8.7)` of the initial residual `r_0 = grad J^B(x)`. -/
theorem inner_feasibleProj_riemannianGrad_eq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (v : E) :
    ⟪riemannianGrad J M B x, feasibleProj P B x v⟫_ℝ = ⟪J.ambGrad x, feasibleProj P B x v⟫_ℝ := by
  rw [J.ambGrad_def, inner_riemannianGrad_eq (feasibleProj_mem P B hx hL v)]
theorem inner_feasibleProj_riemannianGrad_iff {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (r : feasibleTangent M B x) :
    (∀ v : E, ⟪(r : E), feasibleProj P B x v⟫_ℝ = ⟪J.ambGrad x, feasibleProj P B x v⟫_ℝ) ↔
      (r : E) = riemannianGrad J M B x :=
  ⟨fun h ↦ eq_of_inner_feasibleProj_eq P B hx _ _ r.2 (riemannianGrad_mem hx) fun v ↦
    (h v).trans (inner_feasibleProj_riemannianGrad_eq J P B hx hL v).symm,
  fun hr v ↦ hr ▸ inner_feasibleProj_riemannianGrad_eq J P B hx hL v⟩
/-- Weak characterization `(8.8)` of the Algorithm 4 residual update. -/
theorem inner_feasibleProj_hess_eq {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (r d : feasibleTangent M B x) (α : ℝ) (v : E) :
    ⟪((r + α • pullbackHessOp J R P B x d : feasibleTangent M B x) : E), feasibleProj P B x v⟫_ℝ =
      ⟪(r : E), feasibleProj P B x v⟫_ℝ + α * ⟪ambientModelHess J R P B x (d : E),
        feasibleProj P B x v⟫_ℝ := by
  let pv : feasibleTangent M B x := ⟨feasibleProj P B x v, feasibleProj_mem P B hx.1 hL v⟩
  rw [Submodule.coe_add, Submodule.coe_smul, inner_add_left, real_inner_smul_left]
  change ⟪(r : E), (pv : E)⟫_ℝ + α * ⟪pullbackHessOp J R P B x d, pv⟫_ℝ = _
  rw [inner_pullbackHessOp_eq J R P B hx hL d pv, ambientModelHess_def]
theorem inner_feasibleProj_hess_iff {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (rNext r d : feasibleTangent M B x) (α : ℝ) :
    (∀ v : E, ⟪(rNext : E), feasibleProj P B x v⟫_ℝ = ⟪(r : E), feasibleProj P B x v⟫_ℝ +
        α * ⟪ambientModelHess J R P B x (d : E), feasibleProj P B x v⟫_ℝ) ↔
      rNext = r + α • pullbackHessOp J R P B x d :=
  ⟨fun h ↦ Subtype.ext <| eq_of_inner_feasibleProj_eq P B hx.1 _ _ rNext.2
    (r + α • pullbackHessOp J R P B x d).2 fun v ↦ (h v).trans
      (inner_feasibleProj_hess_eq J R P B hx hL r d α v).symm,
  fun hr v ↦ hr ▸ inner_feasibleProj_hess_eq J R P B hx hL r d α v⟩
/-- Iterate state `(j, p_j, r_j, d_j)` of the intrinsic CG--Steihaug method (Algorithm 4). -/
@[ext] structure ClassicalCGState (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) where
  /-- Inner iteration counter `j`. -/
  j : ℕ
  /-- Current trial tangent step `p_j`. -/
  p : feasibleTangent M B x
  /-- Current intrinsic tangent residual `r_j`. -/
  r : feasibleTangent M B x
  /-- Current conjugate search direction `d_j`. -/
  d : feasibleTangent M B x
/-- Initial state `(0, 0, grad J^B(x), -grad J^B(x))` of Algorithm 4. -/
noncomputable def classicalCGInit (M : EmbeddedHilbertSubmanifold E)
    (B : AffineConstraint E Y) {x : E} (hx : x ∈ M.carrier) : ClassicalCGState M B x :=
  let r₀ : feasibleTangent M B x := ⟨riemannianGrad J M B x, riemannianGrad_mem hx⟩
  { j := 0, p := 0, r := r₀, d := -r₀ }
/-- One conjugate-gradient update step of Algorithm 4. -/
noncomputable def classicalCGStep (x : E) (s : ClassicalCGState M B x) : ClassicalCGState M B x :=
  let α := ⟪s.r, s.r⟫_ℝ / ⟪pullbackHessOp J R P B x s.d, s.d⟫_ℝ
  let rNext := s.r + α • pullbackHessOp J R P B x s.d
  { j := s.j + 1, p := s.p + α • s.d, r := rNext,
    d := -rNext + (⟪rNext, rNext⟫_ℝ / ⟪s.r, s.r⟫_ℝ) • s.d }
/-- Remark 8.1: every iterate, residual, and search direction lies in `feasibleTangent M B x`. -/
theorem classicalCGStep_mem {B : AffineConstraint E Y} {x : E} (s : ClassicalCGState M B x) :
    (s.p : E) ∈ feasibleTangent M B x ∧ (s.r : E) ∈ feasibleTangent M B x ∧
      (s.d : E) ∈ feasibleTangent M B x := ⟨s.p.2, s.r.2, s.d.2⟩
end ModelAndAlg34

theorem cauchy_decrease_min {J : CoerciveObjective E} {R : GlobalRetraction M}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {x : E} {Δ c₁ : ℝ}
    {p : feasibleTangent M B x} (hC : IsCauchyDecrease J R P B x Δ c₁ p) (hc₁ : 0 ≤ c₁) :
    c₁ * ‖riemannianGrad J M B x‖ * min Δ (‖riemannianGrad J M B x‖ / ‖pullbackHessOp J R P B x‖) ≤
      trModel J R P B x 0 - trModel J R P B x p :=
  (mul_le_mul_of_nonneg_left (min_div_le_cauchyRadiusBound _ _ _)
    (mul_nonneg hc₁ (norm_nonneg _))).trans hC.2
theorem cauchy_decrease_min_of_bound {J : CoerciveObjective E} {R : GlobalRetraction M}
    {P : SubmanifoldProjection M} {B : AffineConstraint E Y} {x : E} {Δ c₁ β_H : ℝ}
    {p : feasibleTangent M B x} (hC : IsCauchyDecrease J R P B x Δ c₁ p) (hc₁ : 0 ≤ c₁)
    (hle : ‖pullbackHessOp J R P B x‖ ≤ β_H) : c₁ * ‖riemannianGrad J M B x‖ *
      min Δ (‖riemannianGrad J M B x‖ / β_H) ≤ trModel J R P B x 0 - trModel J R P B x p :=
  (mul_le_mul_of_nonneg_left (min_div_le_cauchyRadiusBound_of_le Δ (norm_nonneg _)
    (norm_nonneg _) hle) (mul_nonneg hc₁ (norm_nonneg _))).trans hC.2
/-- Uniform equivalence `(8.5)` between `trTerminationMeasure` and `‖grad J^B(x)‖`. -/
theorem trTerminationMeasure_equiv (J : CoerciveObjective E) {P : SubmanifoldProjection M}
    {B : AffineConstraint E Y} (hCoer : IsUniformlyCoercive P B) (hP : IsProjBoundedContinuous P)
    {S : Set E} (hSf : S ⊆ feasibleSet M B) (hSb : Bornology.IsBounded S) :
    ∃ K_B > 0, 1 ≤ K_B ∧ ∀ x ∈ S, ‖riemannianGrad J M B x‖ ≤ trTerminationMeasure J P B x ∧
      trTerminationMeasure J P B x ≤ K_B * ‖riemannianGrad J M B x‖ := by
  obtain ⟨K_B, hKB_pos, hKB_one, heq⟩ := uniform_norm_equivalences J hCoer hP hSf hSb
  exact ⟨K_B, hKB_pos, hKB_one, fun x hxS ↦ by
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := heq x hxS; rw [trTerminationMeasure_def, ← h2]; exact ⟨h1, h3⟩⟩

section BoundaryStep
variable {B : AffineConstraint E Y} {x : E}
/-- Positive root `τ` solving `‖p + τ • d‖ = Δ` along `p + t • d`. -/
noncomputable def boundaryStepLen (p d : feasibleTangent M B x) (Δ : ℝ) : ℝ :=
  (-⟪p, d⟫_ℝ + Real.sqrt (⟪p, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (Δ ^ 2 - ‖p‖ ^ 2))) / ‖d‖ ^ 2
theorem boundaryStepLen_def (p d : feasibleTangent M B x) (Δ : ℝ) : boundaryStepLen p d Δ =
    (-⟪p, d⟫_ℝ + Real.sqrt (⟪p, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (Δ ^ 2 - ‖p‖ ^ 2))) / ‖d‖ ^ 2 := rfl
private theorem norm_add_smul_sq (p d : feasibleTangent M B x) (t : ℝ) :
    ‖p + t • d‖ ^ 2 = ‖p‖ ^ 2 + 2 * t * ⟪p, d⟫_ℝ + t ^ 2 * ‖d‖ ^ 2 := by
  change ‖(p : E) + t • (d : E)‖ ^ 2 = _; rw [norm_add_sq_real, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  change ‖p‖ ^ 2 + 2 * (t * ⟪p, d⟫_ℝ) + t ^ 2 * ‖d‖ ^ 2 = _; ring
private theorem boundaryStepLen_zero (d : feasibleTangent M B x) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    boundaryStepLen (0 : feasibleTangent M B x) d Δ = Δ / ‖d‖ := by
  simp only [boundaryStepLen_def, inner_zero_left, neg_zero, zero_add, norm_zero, sq, zero_mul,
    sub_zero, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (norm_nonneg _),
    Real.sqrt_mul_self hΔ]
  by_cases hd : ‖d‖ = 0 <;> [simp [hd]; exact mul_div_mul_left _ _ hd]
theorem boundaryStepLen_nonneg {p d : feasibleTangent M B x} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hp : ‖p‖ ≤ Δ) : 0 ≤ boundaryStepLen p d Δ := by
  rw [boundaryStepLen_def]
  exact div_nonneg (by linarith [(le_abs_self ⟪p, d⟫_ℝ).trans ((Real.sqrt_sq_eq_abs _).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (mul_nonneg (sq_nonneg ‖d‖)
      (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg p) hΔ).mpr hp))))))]) (sq_nonneg _)
theorem boundaryStepLen_pos {p d : feasibleTangent M B x} {Δ : ℝ} (hΔ : 0 ≤ Δ) (hp : ‖p‖ < Δ)
    (hd : d ≠ 0) : 0 < boundaryStepLen p d Δ := by
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd); rw [boundaryStepLen_def]
  exact div_pos (by linarith [(le_abs_self ⟪p, d⟫_ℝ).trans_lt ((Real.sqrt_sq_eq_abs _).symm.trans_lt
    (Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right _ (mul_pos hd2
      (sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg p) hΔ).mpr hp))))))]) hd2
theorem norm_add_boundaryStepLen_smul {p d : feasibleTangent M B x} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hp : ‖p‖ ≤ Δ) (hd : d ≠ 0) : ‖p + boundaryStepLen p d Δ • d‖ = Δ := by
  have hd_ne : ‖d‖ ≠ 0 := (norm_pos_iff.mpr hd).ne'
  set D := ⟪p, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (Δ ^ 2 - ‖p‖ ^ 2)
  have hD : 0 ≤ D := add_nonneg (sq_nonneg _)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg p) hΔ).mpr hp)))
  refine (sq_eq_sq₀ (norm_nonneg _) hΔ).mp ?_
  rw [norm_add_smul_sq, boundaryStepLen_def, div_pow, add_sq, neg_sq, Real.sq_sqrt hD]
  dsimp only [D]; field_simp; ring
theorem boundaryStepLen_le {p d : feasibleTangent M B x} {Δ α : ℝ} (hΔ : 0 ≤ Δ)
    (hp : ‖p‖ ≤ Δ) (hd : d ≠ 0) (hα : 0 < α) (hnorm : Δ ≤ ‖p + α • d‖) :
    boundaryStepLen p d Δ ≤ α := by
  have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd)
  have hp2 := (sq_le_sq₀ (norm_nonneg p) hΔ).mpr hp
  have hα_sq := (sq_le_sq₀ hΔ (norm_nonneg _)).mpr hnorm; rw [norm_add_smul_sq] at hα_sq
  have hlin : 0 ≤ ‖d‖ ^ 2 * α + ⟪p, d⟫_ℝ := not_lt.mp fun hlt ↦ by nlinarith [mul_pos hd2 hα]
  have hquad : ⟪p, d⟫_ℝ ^ 2 + ‖d‖ ^ 2 * (Δ ^ 2 - ‖p‖ ^ 2) ≤ (‖d‖ ^ 2 * α + ⟪p, d⟫_ℝ) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hα_sq hd2.le]
  rw [boundaryStepLen_def, div_le_iff₀ hd2]; linarith [Real.sqrt_le_iff.mpr ⟨hlin, hquad⟩]
end BoundaryStep

section ProjCG
/-- Iterate state `(j, p_j, n_j, y_j, d_j)` of Algorithm 5. -/
@[ext] structure ProjCGState (M : EmbeddedHilbertSubmanifold E) (B : AffineConstraint E Y)
    (x : E) where
  /-- Inner iteration counter `j`. -/
  j : ℕ
  /-- Current trial tangent step `p_j`. -/
  p : feasibleTangent M B x
  /-- Ambient model gradient `n_j = grad J(x) + H^k p_j`. -/
  n : E
  /-- Projection-induced residual `y_j = P_x^B (P_x^B)^* n_j`. -/
  y : feasibleTangent M B x
  /-- Projection-induced conjugate search direction `d_j`. -/
  d : feasibleTangent M B x
variable (J : CoerciveObjective E) (R : GlobalRetraction M) (P : SubmanifoldProjection M)
  (B : AffineConstraint E Y)
/-- CG step size `α_j = ⟪n_j, y_j⟫ / ⟪H^k d_j, d_j⟫` in Algorithm 5. -/
noncomputable def projCGAlpha (x : E) (s : ProjCGState M B x) : ℝ :=
  ⟪s.n, (s.y : E)⟫_ℝ / ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ
theorem projCGAlpha_def (x : E) (s : ProjCGState M B x) : projCGAlpha J R P B x s =
    ⟪s.n, (s.y : E)⟫_ℝ / ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ := rfl
/-- Initial state `(0, 0, grad J(x), G_x, -G_x)` of Algorithm 5. -/
noncomputable def projCGInit {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ProjCGState M B x :=
  let y₀ : feasibleTangent M B x := ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩
  { j := 0, p := 0, n := J.ambGrad x, y := y₀, d := -y₀ }
/-- Non-truncated update step of Algorithm 5. -/
noncomputable def projCGStep (x : E) (s : ProjCGState M B x) : ProjCGState M B x :=
  let α := projCGAlpha J R P B x s; let nNext := s.n + α • ambientModelHess J R P B x (s.d : E)
  let yNext := s.y + α • projModelHessOp J R P B x s.d
  { j := s.j + 1, p := s.p + α • s.d, n := nNext, y := yNext,
    d := -yNext + (⟪nNext, (yNext : E)⟫_ℝ / ⟪s.n, (s.y : E)⟫_ℝ) • s.d }
/-- Unbounded sequence generated by iterating `projCGStep` from `projCGInit`. -/
noncomputable def projCGSeq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ℕ → ProjCGState M B x
  | 0 => projCGInit J P B hx hL | j + 1 => projCGStep J R P B x (projCGSeq hx hL j)
@[simp] theorem projCGSeq_zero {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible) :
    projCGSeq J R P B hx hL 0 = projCGInit J P B hx hL := rfl
@[simp] theorem projCGSeq_succ {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (j : ℕ) :
    projCGSeq J R P B hx hL (j + 1) = projCGStep J R P B x (projCGSeq J R P B hx hL j) := rfl
/-- Cauchy step size `τ^k` `(8.16)` along `-G_k`. -/
noncomputable def cauchyStepSize (x : E) (Δ : ℝ) : ℝ :=
  let G := projGrad J P B x; let curv := ⟪ambientModelHess J R P B x G, G⟫_ℝ
  if curv ≤ 0 then Δ / ‖G‖
  else min (Δ / ‖G‖) (‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ ^ 2 / curv)
theorem cauchyStepSize_def (x : E) (Δ : ℝ) : cauchyStepSize J R P B x Δ =
    let G := projGrad J P B x; let curv := ⟪ambientModelHess J R P B x G, G⟫_ℝ
    if curv ≤ 0 then Δ / ‖G‖
    else min (Δ / ‖G‖) (‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ ^ 2 / curv) := rfl
/-- Projection-induced Cauchy point `p = -τ^k G_k` in Proposition 8.1. -/
noncomputable def cauchyPoint {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (Δ : ℝ) : feasibleTangent M B x :=
  -(cauchyStepSize J R P B x Δ • ⟨projGrad J P B x, projGrad_mem J P B hx hL⟩)
theorem cauchyStepSize_nonneg (x : E) {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ cauchyStepSize J R P B x Δ := by
  rw [cauchyStepSize_def]; dsimp only; split_ifs with hc <;> [exact div_nonneg hΔ (norm_nonneg _);
    exact le_min (div_nonneg hΔ (norm_nonneg _)) (div_nonneg (sq_nonneg _) (lt_of_not_ge hc).le)]
theorem norm_cauchyPoint_le {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) : ‖cauchyPoint J R P B hx hL Δ‖ ≤ Δ := by
  change ‖-(cauchyStepSize J R P B x Δ • projGrad J P B x)‖ ≤ Δ
  rw [norm_neg, norm_smul, Real.norm_of_nonneg (cauchyStepSize_nonneg J R P B x hΔ)]
  by_cases hG : projGrad J P B x = 0; · simp [hG, hΔ]
  have hGp := norm_pos_iff.mpr hG
  refine (mul_le_mul_of_nonneg_right ?_ hGp.le).trans_eq (div_mul_cancel₀ Δ hGp.ne')
  rw [cauchyStepSize_def]; dsimp only; split_ifs <;> [exact le_rfl; exact min_le_left _ _]
/-- Proposition 8.1 (`prop:Cauchy decrease`), adjoint-gradient decrease bound `(8.17)`. -/
theorem cauchyPoint_adjoint_decrease {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {K_B Δ : ℝ} (hKB : 1 ≤ K_B)
    (hPB : ‖feasibleProj P B x‖ ≤ K_B) (hΔ : 0 ≤ Δ) :
    (1 / (2 * K_B ^ 2)) * ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ *
        cauchyRadiusBound Δ ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖
          ‖pullbackHessOp J R P B x‖ ≤
      trModel J R P B x 0 - trModel J R P B x (cauchyPoint J R P B hx.1 hL Δ) := by
  let gAdj := (feasibleProj P B x).adjoint (J.ambGrad x); let G := projGrad J P B x
  let H := ambientModelHess J R P B x; let τ := cauchyStepSize J R P B x Δ
  rw [show trModel J R P B x 0 - trModel J R P B x (cauchyPoint J R P B hx.1 hL Δ) =
      τ * ‖gAdj‖ ^ 2 - (τ ^ 2 / 2) * ⟪H G, G⟫_ℝ by
    have hinner : ⟪J.ambGrad x, G⟫_ℝ = ‖gAdj‖ ^ 2 := by dsimp only [G, gAdj]; rw [projGrad_def,
      ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [trModel_zero, cauchyPoint, trModel_eq_ambient J R P B hx hL]; change J.val x - (J.val x +
      ⟪J.ambGrad x, -(τ • G)⟫_ℝ + (1 / 2 : ℝ) * ⟪H (-(τ • G)), -(τ • G)⟫_ℝ) = _
    simp only [inner_neg_right, real_inner_smul_right, map_neg, map_smul, inner_neg_left,
      neg_neg, real_inner_smul_left, hinner]; ring]
  by_cases hg : riemannianGrad J M B x = 0
  · have hg0 : gAdj = 0 := by simp [gAdj, feasibleProj_adjoint_ambGrad_eq J P B hx.1 hL, hg]
    have hG0 : G = 0 := by change feasibleProj P B x gAdj = 0; rw [hg0, map_zero]
    simp [gAdj, hg0, G, hG0, τ, cauchyStepSize_def]
  have hG_pos := (norm_pos_iff.mpr hg).trans_le (riemannianGrad_norm_le_projGrad J P B hx.1 hL)
  have hgAdj_pos : 0 < ‖gAdj‖ := (trTerminationMeasure_pos_iff J P B hx.1 hL).mpr hg
  have hG_le : ‖G‖ ≤ K_B * ‖gAdj‖ := (projGrad_def J P B x ▸
    (feasibleProj P B x).le_opNorm gAdj).trans (mul_le_mul_of_nonneg_right hPB (norm_nonneg _))
  by_cases hquad : ⟪H G, G⟫_ℝ ≤ 0 ∨ Δ / ‖G‖ < ‖gAdj‖ ^ 2 / ⟪H G, G⟫_ℝ
  · have hτ : τ = Δ / ‖G‖ := by
      dsimp only [τ]; rw [cauchyStepSize_def]; dsimp only
      split_ifs with hif <;> [rfl; exact min_eq_left (hquad.resolve_left hif).le]
    have hτc : τ * ⟪H G, G⟫_ℝ ≤ ‖gAdj‖ ^ 2 := by
      rcases le_or_gt ⟪H G, G⟫_ℝ 0 with hc | hcp
      · exact (mul_nonpos_of_nonneg_of_nonpos (hτ ▸ div_nonneg hΔ hG_pos.le) hc).trans
          (sq_nonneg _)
      · exact hτ ▸ ((lt_div_iff₀ hcp).mp (hquad.resolve_left hcp.not_ge)).le
    have hτ_bd : (1 / (2 * K_B ^ 2)) * ‖gAdj‖ * Δ ≤ (τ / 2) * ‖gAdj‖ ^ 2 := by
      rw [hτ, show (1 / (2 * K_B ^ 2)) * ‖gAdj‖ * Δ = (Δ * ‖gAdj‖) / (2 * K_B ^ 2) by ring,
        show (Δ / ‖G‖ / 2) * ‖gAdj‖ ^ 2 = (Δ * ‖gAdj‖ ^ 2) / (2 * ‖G‖) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hG_le2 : ‖G‖ ≤ K_B ^ 2 * ‖gAdj‖ := hG_le.trans (by nlinarith)
      nlinarith [mul_nonneg hΔ hgAdj_pos.le]
    nlinarith [(mul_le_mul_of_nonneg_left (cauchyRadiusBound_le_left Δ ‖gAdj‖
      ‖pullbackHessOp J R P B x‖) (by positivity)).trans hτ_bd, show 0 ≤ τ by rw [hτ]; positivity]
  · push Not at hquad; rcases hquad with ⟨hcurv, hmin⟩
    have hτ : τ = ‖gAdj‖ ^ 2 / ⟪H G, G⟫_ℝ := by
      dsimp only [τ]; rw [cauchyStepSize_def]; dsimp only
      split_ifs with hif <;> [exact absurd hcurv hif.not_gt; exact min_eq_right hmin]
    have hH_bd : ⟪H G, G⟫_ℝ ≤ ‖pullbackHessOp J R P B x‖ * ‖G‖ ^ 2 := by
      let GT : feasibleTangent M B x := ⟨G, projGrad_mem J P B hx.1 hL⟩
      dsimp only [H]; rw [ambientModelHess_def, ← inner_pullbackHessOp_eq J R P B hx hL GT GT]
      exact ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        ((pullbackHessOp J R P B x).le_opNorm GT) (norm_nonneg _))).trans_eq
        (by rw [show ‖GT‖ = ‖G‖ from rfl]; ring)
    have hH_pos : 0 < ‖pullbackHessOp J R P B x‖ := by
      by_contra h0; rw [le_antisymm (le_of_not_gt h0) (norm_nonneg _), zero_mul] at hH_bd; linarith
    calc (1 / (2 * K_B ^ 2)) * ‖gAdj‖ * cauchyRadiusBound Δ ‖gAdj‖ ‖pullbackHessOp J R P B x‖
      _ ≤ (1 / (2 * K_B ^ 2)) * ‖gAdj‖ * (‖gAdj‖ / ‖pullbackHessOp J R P B x‖) := by
          rw [cauchyRadiusBound_eq_min _ _ hH_pos]; gcongr; exact min_le_right _ _
      _ = (1 / 2 : ℝ) * (‖gAdj‖ ^ 4 / (‖pullbackHessOp J R P B x‖ * (K_B ^ 2 * ‖gAdj‖ ^ 2))) :=
          by field_simp
      _ ≤ (1 / 2 : ℝ) * (‖gAdj‖ ^ 4 / ⟪H G, G⟫_ℝ) := by
          gcongr; exact hH_bd.trans (mul_le_mul_of_nonneg_left (((sq_le_sq₀ (norm_nonneg _)
            (by positivity)).mpr hG_le).trans_eq (mul_pow _ _ _)) hH_pos.le)
      _ = τ * ‖gAdj‖ ^ 2 - (τ ^ 2 / 2) * ⟪H G, G⟫_ℝ := by rw [hτ]; field_simp; ring
/-- Prop. 8.1 (`prop:Cauchy decrease`), `IsCauchyDecrease` `(8.18)` with `1 / (2 * K_B ^ 2)`. -/
theorem isCauchyDecrease_cauchyPoint {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {K_B Δ : ℝ} (hKB : 1 ≤ K_B)
    (hPB : ‖feasibleProj P B x‖ ≤ K_B) (hΔ : 0 ≤ Δ) :
    IsCauchyDecrease J R P B x Δ (1 / (2 * K_B ^ 2)) (cauchyPoint J R P B hx.1 hL Δ) :=
  ⟨norm_cauchyPoint_le J R P B hx.1 hL hΔ,
    let hgn := (riemannianGrad_norm_le_projInducedNorm_projGrad J P B hx.1 hL).trans_eq
      (projInducedNorm_projGrad_eq_norm_adjoint J P B hx.1 hL)
    (mul_le_mul (mul_le_mul_of_nonneg_left hgn (by positivity))
      (cauchyRadiusBound_mono_left Δ hgn (norm_nonneg _))
      (cauchyRadiusBound_nonneg hΔ (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans
      (cauchyPoint_adjoint_decrease J R P B hx hL hKB hPB hΔ)⟩
/-- Ambient representation invariant `n_j = grad J(x) + H^k p_j` `(8.14)` of `projCGSeq`. -/
theorem projCGSeq_n_eq {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (j : ℕ) : (projCGSeq J R P B hx hL j).n =
      J.ambGrad x + ambientModelHess J R P B x ((projCGSeq J R P B hx hL j).p : E) := by
  induction j with | zero => simp [projCGInit] | succ j ih =>
    simp [projCGStep, ih, map_add, map_smul]; abel
/-- Residual projection invariant `y_j = P_x^B (P_x^B)^* n_j` of `projCGSeq`. -/
theorem projCGSeq_y_eq {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (j : ℕ) : ((projCGSeq J R P B hx hL j).y : E) =
      feasibleProj P B x ((feasibleProj P B x).adjoint (projCGSeq J R P B hx hL j).n) := by
  induction j with | zero => simp [projCGInit, projGrad_def] | succ j ih =>
    simp only [projCGSeq_succ, projCGStep, Submodule.coe_add, Submodule.coe_smul, ih,
      coe_projModelHessOp_apply J R P B hx hL, map_add, map_smul]
/-- Residual norm identity `(8.15)`: `⟪n_j, y_j⟫ = ‖(P_x^B)^* n_j‖^2`. -/
theorem projCGSeq_inner_n_y_eq {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (j : ℕ) : ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).y : E)⟫_ℝ =
      ‖(feasibleProj P B x).adjoint (projCGSeq J R P B hx hL j).n‖ ^ 2 := by
  rw [projCGSeq_y_eq J R P B hx hL j, ← ContinuousLinearMap.adjoint_inner_left,
    real_inner_self_eq_norm_sq]
theorem projCGSeq_inner_n_y_nonneg {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (j : ℕ) :
    0 ≤ ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).y : E)⟫_ℝ :=
  (projCGSeq_inner_n_y_eq J R P B hx hL j).symm ▸ sq_nonneg _
/-- Exact `g̃_x`-norm identity `(8.15)`: `g̃_x(y_j, y_j) = ⟪n_j, y_j⟫_E`. -/
theorem projInducedMetric_projCGSeq_y_eq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (j : ℕ) :
    projInducedMetric P B x (projCGSeq J R P B hx hL j).y (projCGSeq J R P B hx hL j).y =
      ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).y : E)⟫_ℝ := by
  rw [← projInducedMetric_feasibleProj_adjoint_eq P B hx hL (projCGSeq J R P B hx hL j).n _]
  congr 1; exact Subtype.ext (projCGSeq_y_eq J R P B hx hL j)
/-- Exact expansion of `m_k(s.p + t • s.d)` when `s.n = grad J(x) + H^k s.p`. -/
theorem trModel_add_smul_eq {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {s : ProjCGState M B x}
    (hn : s.n = J.ambGrad x + ambientModelHess J R P B x (s.p : E)) (t : ℝ) :
    trModel J R P B x (s.p + t • s.d) = trModel J R P B x s.p + t * ⟪s.n, (s.d : E)⟫_ℝ +
      (t ^ 2 / 2) * ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ := by
  rw [trModel_eq_ambient J R P B hx hL, trModel_eq_ambient J R P B hx hL]
  simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [show ⟪ambientModelHess J R P B x (s.d : E), (s.p : E)⟫_ℝ =
      ⟪ambientModelHess J R P B x (s.p : E), (s.d : E)⟫_ℝ by
    rw [← ContinuousLinearMap.adjoint_inner_right,
      (isSelfAdjoint_ambientModelHess J R P B hx.1).adjoint_eq, real_inner_comm],
    hn, inner_add_left]; ring
/-- Lemma 8.1 (`lem:model_expansion`): exact expansion of `m_k(p_{j+1})` along `projCGSeq`. -/
theorem projCGSeq_model_expansion {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (j : ℕ) :
    let s := projCGSeq J R P B hx.1 hL j; let α := projCGAlpha J R P B x s
    trModel J R P B x (projCGSeq J R P B hx.1 hL (j + 1)).p = trModel J R P B x s.p +
      α * ⟪s.n, (s.d : E)⟫_ℝ + (α ^ 2 / 2) * ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ :=
  trModel_add_smul_eq J R P B hx hL (projCGSeq_n_eq J R P B hx.1 hL j) _
private theorem projCGSeq_ortho_and_descent {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) : ∀ j : ℕ,
      (∀ i < j, ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx hL i).d : E),
        ((projCGSeq J R P B hx hL i).d : E)⟫_ℝ ≠ 0) →
      (1 ≤ j → ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL (j - 1)).d : E)⟫_ℝ = 0) ∧
      ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).d : E)⟫_ℝ =
        -⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).y : E)⟫_ℝ
  | 0, _ => ⟨fun h ↦ absurd h (by decide), by simp [projCGInit, inner_neg_right]⟩
  | j + 1, hcurv => by
    have hprev := projCGSeq_ortho_and_descent hx hL j fun i hi ↦ hcurv i (Nat.lt_succ_of_lt hi)
    set s := projCGSeq J R P B hx hL j; set sNext := projCGSeq J R P B hx hL (j + 1)
    have hnd : ⟪sNext.n, (s.d : E)⟫_ℝ = 0 := by
      rw [show sNext.n = s.n + projCGAlpha J R P B x s • ambientModelHess J R P B x (s.d : E) from
        rfl, inner_add_left, real_inner_smul_left, hprev.2, projCGAlpha_def,
        div_mul_cancel₀ _ (hcurv j (Nat.lt_succ_self j)), neg_add_cancel]
    exact ⟨fun _ ↦ hnd, by
      rw [show (sNext.d : E) = -(sNext.y : E) +
        (⟪sNext.n, (sNext.y : E)⟫_ℝ / ⟪s.n, (s.y : E)⟫_ℝ) • (s.d : E) from rfl,
        inner_add_right, inner_neg_right, real_inner_smul_right, hnd, mul_zero, add_zero]⟩
/-- Lemma 8.2 (`lem:cg_orthogonality`): `⟪n_j, d_{j-1}⟫ = 0` for all `j ≥ 1`. -/
theorem projCGSeq_inner_n_prev_d {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) {j : ℕ} (hj : 1 ≤ j)
    (hcurv : ∀ i < j, ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx hL i).d : E),
      ((projCGSeq J R P B hx hL i).d : E)⟫_ℝ ≠ 0) :
    ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL (j - 1)).d : E)⟫_ℝ = 0 :=
  (projCGSeq_ortho_and_descent J R P B hx hL j hcurv).1 hj
/-- Equation `(8.20)` (`eqn:nj=yj`): `⟪n_j, d_j⟫ = -⟪n_j, y_j⟫` for all `j`. -/
theorem projCGSeq_inner_n_d_eq {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) (j : ℕ)
    (hcurv : ∀ i < j, ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx hL i).d : E),
      ((projCGSeq J R P B hx hL i).d : E)⟫_ℝ ≠ 0) :
    ⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).d : E)⟫_ℝ =
      -⟪(projCGSeq J R P B hx hL j).n, ((projCGSeq J R P B hx hL j).y : E)⟫_ℝ :=
  (projCGSeq_ortho_and_descent J R P B hx hL j hcurv).2
theorem projCGSeq_model_diff_eq {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) (j : ℕ)
    (hcurv : ∀ i ≤ j, ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
      ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ ≠ 0) : let s := projCGSeq J R P B hx.1 hL j
    trModel J R P B x (projCGSeq J R P B hx.1 hL (j + 1)).p - trModel J R P B x s.p =
      -(1 / 2 : ℝ) * projCGAlpha J R P B x s * ⟪s.n, (s.y : E)⟫_ℝ := by
  intro s; rw [projCGSeq_model_expansion J R P B hx hL j, projCGSeq_inner_n_d_eq J R P B hx.1
    hL j fun i hi ↦ hcurv i hi.le, projCGAlpha_def]; have h0 := hcurv j le_rfl; field_simp; ring
/-- Nontermination condition at inner step `i` of Algorithm 5. -/
def projCGNontermStep {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (Δ tol₂ : ℝ) (i : ℕ) : Prop :=
  let s0 := projCGSeq J R P B hx hL 0; let s := projCGSeq J R P B hx hL i
  let sNext := projCGSeq J R P B hx hL (i + 1)
  0 < ⟪s.n, (s.y : E)⟫_ℝ ∧ 0 < ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ ∧
    ‖sNext.p‖ < Δ ∧ tol₂ * Real.sqrt ⟪s0.n, (s0.y : E)⟫_ℝ < Real.sqrt ⟪sNext.n, (sNext.y : E)⟫_ℝ
/-- Proposition 8.2 (`prop:cg_strict_decrease`): `m_k(p_{j+1}) < m_k(p_j)`. -/
theorem projCGSeq_model_strict_decrease {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {j : ℕ}
    (hcurv : ∀ i ≤ j, 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
      ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ)
    (hres : 0 < ⟪(projCGSeq J R P B hx.1 hL j).n, ((projCGSeq J R P B hx.1 hL j).y : E)⟫_ℝ) :
    trModel J R P B x (projCGSeq J R P B hx.1 hL (j + 1)).p <
      trModel J R P B x (projCGSeq J R P B hx.1 hL j).p := by
  have hdiff := projCGSeq_model_diff_eq J R P B hx hL j fun i hi ↦ (hcurv i hi).ne'
  have hα : 0 < projCGAlpha J R P B x (projCGSeq J R P B hx.1 hL j) := div_pos hres (hcurv j le_rfl)
  linarith [mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 2) hα) hres]
private theorem projCGSeq_d_ne_zero {B : AffineConstraint E Y} {x : E} {s : ProjCGState M B x}
    (hnd : ⟪s.n, (s.d : E)⟫_ℝ = -⟪s.n, (s.y : E)⟫_ℝ) (hres : 0 < ⟪s.n, (s.y : E)⟫_ℝ) :
    s.d ≠ 0 := fun hd0 ↦ by rw [hd0, ZeroMemClass.coe_zero, inner_zero_right] at hnd; linarith
/-- Proposition 8.3 (`prop:cg_truncation_decrease`), nonpositive-curvature branch. -/
theorem projCG_nonpos_curv_decrease {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {j : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hcurv_prev : ∀ i < j, 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
      ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ)
    (hres : 0 < ⟪(projCGSeq J R P B hx.1 hL j).n, ((projCGSeq J R P B hx.1 hL j).y : E)⟫_ℝ)
    (hp : ‖(projCGSeq J R P B hx.1 hL j).p‖ < Δ)
    (hcurv_j : ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL j).d : E),
      ((projCGSeq J R P B hx.1 hL j).d : E)⟫_ℝ ≤ 0) : let s := projCGSeq J R P B hx.1 hL j
    trModel J R P B x (s.p + boundaryStepLen s.p s.d Δ • s.d) < trModel J R P B x s.p := by
  intro s; have hnd := projCGSeq_inner_n_d_eq J R P B hx.1 hL j fun i hi ↦ (hcurv_prev i hi).ne'
  have hτ := boundaryStepLen_pos hΔ hp (projCGSeq_d_ne_zero hnd hres)
  rw [trModel_add_smul_eq J R P B hx hL (projCGSeq_n_eq J R P B hx.1 hL j) _, hnd]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (boundaryStepLen s.p s.d Δ)) hcurv_j]
/-- Ray-minimality in the nonpositive-curvature branch of Algorithm 5. -/
theorem projCG_nonpos_curv_ray_min {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {j : ℕ} {Δ t : ℝ} (hΔ : 0 ≤ Δ) (ht0 : 0 ≤ t)
    (hcurv_prev : ∀ i < j, 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
      ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ)
    (hres : 0 < ⟪(projCGSeq J R P B hx.1 hL j).n, ((projCGSeq J R P B hx.1 hL j).y : E)⟫_ℝ)
    (hp : ‖(projCGSeq J R P B hx.1 hL j).p‖ < Δ)
    (hcurv_j : ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL j).d : E),
      ((projCGSeq J R P B hx.1 hL j).d : E)⟫_ℝ ≤ 0)
    (htΔ : ‖(projCGSeq J R P B hx.1 hL j).p + t • (projCGSeq J R P B hx.1 hL j).d‖ ≤ Δ) :
    let s := projCGSeq J R P B hx.1 hL j
    trModel J R P B x (s.p + boundaryStepLen s.p s.d Δ • s.d) ≤
      trModel J R P B x (s.p + t • s.d) := by
  intro s; set τ := boundaryStepLen s.p s.d Δ
  have hnd := projCGSeq_inner_n_d_eq J R P B hx.1 hL j fun i hi ↦ (hcurv_prev i hi).ne'
  have hd_ne := projCGSeq_d_ne_zero hnd hres; have hτ_pos := boundaryStepLen_pos hΔ hp hd_ne
  have ht_le : t ≤ τ := by
    by_contra hlt; push Not at hlt
    have ht_pos := hτ_pos.trans hlt; have hc := (div_lt_one ht_pos).mpr hlt
    have hbd : ‖s.p + τ • s.d‖ < Δ := by
      rw [show s.p + τ • s.d = (1 - τ / t) • s.p + (τ / t) • (s.p + t • s.d) by
        ext1; simp [smul_add, smul_smul, div_mul_cancel₀ τ ht_pos.ne']; module]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_pos.mpr hc).le,
        Real.norm_of_nonneg (div_pos hτ_pos ht_pos).le]
      nlinarith [sub_pos.mpr hc, div_pos hτ_pos ht_pos]
    linarith [norm_add_boundaryStepLen_smul hΔ hp.le hd_ne]
  rw [trModel_add_smul_eq J R P B hx hL (projCGSeq_n_eq J R P B hx.1 hL j) τ,
    trModel_add_smul_eq J R P B hx hL (projCGSeq_n_eq J R P B hx.1 hL j) t, hnd]
  have hsq := (sq_le_sq₀ ht0 hτ_pos.le).mpr ht_le; nlinarith
/-- Proposition 8.3 (`prop:cg_truncation_decrease`), trust-region boundary branch. -/
theorem projCG_boundary_decrease {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {j : ℕ} {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hcurv_prev : ∀ i < j, 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
      ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ)
    (hres : 0 < ⟪(projCGSeq J R P B hx.1 hL j).n, ((projCGSeq J R P B hx.1 hL j).y : E)⟫_ℝ)
    (hp : ‖(projCGSeq J R P B hx.1 hL j).p‖ < Δ)
    (hcurv_j : 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL j).d : E),
      ((projCGSeq J R P B hx.1 hL j).d : E)⟫_ℝ)
    (hbd : Δ ≤ ‖(projCGSeq J R P B hx.1 hL (j + 1)).p‖) : let s := projCGSeq J R P B hx.1 hL j
    trModel J R P B x (s.p + boundaryStepLen s.p s.d Δ • s.d) < trModel J R P B x s.p := by
  intro s; set τ := boundaryStepLen s.p s.d Δ
  have hnd := projCGSeq_inner_n_d_eq J R P B hx.1 hL j fun i hi ↦ (hcurv_prev i hi).ne'
  have hd_ne := projCGSeq_d_ne_zero hnd hres; have hτ_pos := boundaryStepLen_pos hΔ hp hd_ne
  have hτ_mul := (le_div_iff₀ hcurv_j).mp
    (boundaryStepLen_le hΔ hp.le hd_ne (div_pos hres hcurv_j) hbd)
  rw [trModel_add_smul_eq J R P B hx hL (projCGSeq_n_eq J R P B hx.1 hL j) τ, hnd]
  nlinarith [mul_nonneg (half_pos hτ_pos).le (sub_nonneg.mpr hτ_mul), mul_pos hτ_pos hres]
/-- Bounded-horizon inner loop helper for `projCGSteihaug`. -/
noncomputable def projCGSteihaugLoop (x : E) (Δ tol₂ : ℝ) :
    ℕ → ProjCGState M B x → ProjCGState M B x → feasibleTangent M B x
  | 0, _, s => s.p
  | k + 1, s₀, s =>
    if ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ ≤ 0 then
      s.p + boundaryStepLen s.p s.d Δ • s.d
    else let sNext := projCGStep J R P B x s
      if Δ ≤ ‖sNext.p‖ then s.p + boundaryStepLen s.p s.d Δ • s.d
      else if ⟪sNext.n, (sNext.y : E)⟫_ℝ ≤ 0 ∨
          Real.sqrt ⟪sNext.n, (sNext.y : E)⟫_ℝ ≤ tol₂ * Real.sqrt ⟪s₀.n, (s₀.y : E)⟫_ℝ then sNext.p
      else projCGSteihaugLoop x Δ tol₂ k s₀ sNext
/-- Bounded-horizon deterministic execution of Algorithm 5. -/
noncomputable def projCGSteihaug {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (Δ tol₂ : ℝ) (N_max : ℕ) : feasibleTangent M B x :=
  let s₀ := projCGInit J P B hx hL; projCGSteihaugLoop J R P B x Δ tol₂ N_max s₀ s₀
private theorem projCGSteihaugLoop_norm_le (x : E) {Δ tol₂ : ℝ} (hΔ : 0 ≤ Δ) :
    ∀ k s₀ s, ‖s.p‖ ≤ Δ → ‖projCGSteihaugLoop J R P B x Δ tol₂ k s₀ s‖ ≤ Δ
  | 0, _, _, hs => hs
  | k + 1, s₀, s, hs => by
    have htr : ‖s.p + boundaryStepLen s.p s.d Δ • s.d‖ ≤ Δ := by
      by_cases hd : s.d = 0; · simpa [hd] using hs
      exact (norm_add_boundaryStepLen_smul hΔ hs hd).le
    rw [projCGSteihaugLoop]; dsimp only; split_ifs with _ hbd _ <;>
      [exact htr; exact htr; exact (lt_of_not_ge hbd).le;
        exact projCGSteihaugLoop_norm_le x hΔ k s₀ _ (lt_of_not_ge hbd).le]
theorem projCGSteihaug_norm_le {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (tol₂ : ℝ) (N_max : ℕ) :
    ‖projCGSteihaug J R P B hx hL Δ tol₂ N_max‖ ≤ Δ :=
  projCGSteihaugLoop_norm_le J R P B x hΔ N_max _ _ (by simp [projCGInit, hΔ])
private theorem projCGSeq1_data {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) :
    let s₀ := projCGSeq J R P B hx hL 0; let G := projGrad J P B x
    let H := ambientModelHess J R P B x
    ⟪H (s₀.d : E), (s₀.d : E)⟫_ℝ = ⟪H G, G⟫_ℝ ∧
    projCGAlpha J R P B x s₀ = ‖(feasibleProj P B x).adjoint (J.ambGrad x)‖ ^ 2 / ⟪H G, G⟫_ℝ ∧
    (projCGSeq J R P B hx hL 1).p = -(projCGAlpha J R P B x s₀ • ⟨G, projGrad_mem J P B hx hL⟩) ∧
    (0 < ⟪H G, G⟫_ℝ → ‖(projCGSeq J R P B hx hL 1).p‖ = projCGAlpha J R P B x s₀ * ‖G‖) := by
  intro s₀ G H
  have hc : ⟪H (s₀.d : E), (s₀.d : E)⟫_ℝ = ⟪H G, G⟫_ℝ := by simp [s₀, projCGInit, G]
  refine ⟨hc, by rw [projCGAlpha_def, hc, projCGSeq_inner_n_y_eq J R P B hx hL 0]; rfl,
    by change (0 : feasibleTangent M B x) + _ = _; rw [zero_add]; exact smul_neg _ _,
    fun hcurv ↦ ?_⟩
  have hα0 : 0 ≤ projCGAlpha J R P B x s₀ :=
    div_nonneg (projCGSeq_inner_n_y_nonneg J R P B hx hL 0) (hc ▸ hcurv.le)
  change ‖(0 : feasibleTangent M B x) + _‖ = _
  rw [zero_add, norm_smul, Real.norm_of_nonneg hα0]; change _ * ‖-G‖ = _; rw [norm_neg]
private theorem boundary_step_zero_eq_cauchyPoint {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hcond : ⟪ambientModelHess J R P B x (projGrad J P B x), projGrad J P B x⟫_ℝ ≤ 0 ∨
      Δ ≤ ‖(projCGSeq J R P B hx hL 1).p‖) : let s₀ := projCGSeq J R P B hx hL 0
    s₀.p + boundaryStepLen s₀.p s₀.d Δ • s₀.d = cauchyPoint J R P B hx hL Δ := by
  intro s₀; let G := projGrad J P B x; have h1 := projCGSeq1_data J R P B hx hL
  have htau : boundaryStepLen 0 s₀.d Δ = cauchyStepSize J R P B x Δ := by
    rw [boundaryStepLen_zero s₀.d hΔ, show ‖s₀.d‖ = ‖G‖ from norm_neg G, cauchyStepSize_def]
    dsimp only; by_cases hG : G = 0; · simp [G, hG]
    split_ifs with hc0; · rfl
    rcases hcond with hc | hle; · exact absurd hc hc0
    rw [min_eq_left _]; rw [← h1.2.1, div_le_iff₀ (norm_pos_iff.mpr hG)]
    linarith [h1.2.2.2 (lt_of_not_ge hc0)]
  rw [show s₀.p = 0 from rfl, zero_add, htau]; ext1; exact smul_neg _ _
private theorem projCGSeq_step1_eq_cauchyPoint {x : E} (hx : x ∈ M.carrier)
    (hL : (couplingOp P B x).IsInvertible) {Δ : ℝ}
    (hcurv : 0 < ⟪ambientModelHess J R P B x (projGrad J P B x), projGrad J P B x⟫_ℝ)
    (hp1 : ‖(projCGSeq J R P B hx hL 1).p‖ < Δ) :
    (projCGSeq J R P B hx hL 1).p = cauchyPoint J R P B hx hL Δ := by
  let G := projGrad J P B x; have h1 := projCGSeq1_data J R P B hx hL
  have hGp : 0 < ‖G‖ := norm_pos_iff.mpr fun hG ↦ by simp [G, hG] at hcurv
  have htau : cauchyStepSize J R P B x Δ = projCGAlpha J R P B x (projCGSeq J R P B hx hL 0) := by
    rw [cauchyStepSize_def]; dsimp only; split_ifs with hif
    · exact absurd hcurv hif.not_gt
    · rw [← h1.2.1]; exact min_eq_right ((lt_div_iff₀ hGp).mpr (h1.2.2.2 hcurv ▸ hp1)).le
  rw [h1.2.2.1, ← htau]; rfl
private theorem projCGSteihaugLoop_model_le {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {Δ tol₂ : ℝ} (hΔ : 0 ≤ Δ) : ∀ k j,
      (∀ i < j, 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
        ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ) →
      0 < ⟪(projCGSeq J R P B hx.1 hL j).n, ((projCGSeq J R P B hx.1 hL j).y : E)⟫_ℝ →
      ‖(projCGSeq J R P B hx.1 hL j).p‖ < Δ →
      trModel J R P B x (projCGSteihaugLoop J R P B x Δ tol₂ k (projCGSeq J R P B hx.1 hL 0)
        (projCGSeq J R P B hx.1 hL j)) ≤ trModel J R P B x (projCGSeq J R P B hx.1 hL j).p
  | 0, _, _, _, _ => le_rfl
  | k + 1, j, hcp, hres, hp => by
    rw [projCGSteihaugLoop]; dsimp only; split_ifs with hc hbd hrs
    · exact (projCG_nonpos_curv_decrease J R P B hx hL hΔ hcp hres hp hc).le
    · exact (projCG_boundary_decrease J R P B hx hL hΔ hcp hres hp (lt_of_not_ge hc) hbd).le
    all_goals
      have hcle : ∀ i ≤ j, 0 < ⟪ambientModelHess J R P B x
          ((projCGSeq J R P B hx.1 hL i).d : E), ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ :=
        fun i hi ↦ hi.lt_or_eq.elim (hcp i) (· ▸ lt_of_not_ge hc)
      have hdec := (projCGSeq_model_strict_decrease J R P B hx hL hcle hres).le
    · exact hdec
    · push Not at hrs; exact (projCGSteihaugLoop_model_le hx hL hΔ k (j + 1)
        (fun i hi ↦ hcle i (Nat.lt_succ_iff.mp hi)) hrs.1 (lt_of_not_ge hbd)).trans hdec
/-- Monotonicity relative to `cauchyPoint` (`Remark 8.5`) for `projCGSteihaug`. -/
theorem projCGSteihaug_model_le_cauchy {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {Δ : ℝ} (hΔ : 0 < Δ) (tol₂ : ℝ) {N_max : ℕ}
    (hN : 1 ≤ N_max) : trModel J R P B x (projCGSteihaug J R P B hx.1 hL Δ tol₂ N_max) ≤
      trModel J R P B x (cauchyPoint J R P B hx.1 hL Δ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  rw [projCGSteihaug, ← projCGSeq_zero J R P B hx.1 hL, projCGSteihaugLoop]; dsimp only
  have hc0 := (projCGSeq1_data J R P B hx.1 hL).1; split_ifs with hc hbd hrs
  · rw [boundary_step_zero_eq_cauchyPoint J R P B hx.1 hL hΔ.le (Or.inl (hc0 ▸ hc))]
  · rw [boundary_step_zero_eq_cauchyPoint J R P B hx.1 hL hΔ.le (Or.inr hbd)]
  all_goals
    have hs1 := projCGSeq_step1_eq_cauchyPoint J R P B hx.1 hL (hc0 ▸ lt_of_not_ge hc)
      (lt_of_not_ge hbd); rw [← projCGSeq_succ J R P B hx.1 hL 0]
  · rw [hs1]
  · push Not at hrs; exact (projCGSteihaugLoop_model_le J R P B hx hL hΔ.le k 1 (fun i hi ↦
      (Nat.lt_one_iff.mp hi) ▸ lt_of_not_ge hc) hrs.1 (lt_of_not_ge hbd)).trans_eq
      (congrArg (trModel J R P B x) hs1)
/-- Cauchy decrease (`Remark 8.5`) for `projCGSteihaug`. -/
theorem projCGSteihaug_isCauchyDecrease {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {K_B Δ : ℝ} (hKB : 1 ≤ K_B)
    (hPB : ‖feasibleProj P B x‖ ≤ K_B) (hΔ : 0 < Δ) (tol₂ : ℝ) {N_max : ℕ} (hN : 1 ≤ N_max) :
    IsCauchyDecrease J R P B x Δ (1 / (2 * K_B ^ 2))
      (projCGSteihaug J R P B hx.1 hL Δ tol₂ N_max) :=
  ⟨projCGSteihaug_norm_le J R P B hx.1 hL hΔ.le tol₂ N_max,
    (isCauchyDecrease_cauchyPoint J R P B hx hL hKB hPB hΔ.le).2.trans
      (sub_le_sub_left (projCGSteihaug_model_le_cauchy J R P B hx hL hΔ tol₂ hN) _)⟩
/-- Specification characterizing any valid stopping output `p` of Algorithm 5. -/
def IsProjCGOutput {x : E} (hx : x ∈ M.carrier) (hL : (couplingOp P B x).IsInvertible)
    (Δ tol₂ : ℝ) (p : feasibleTangent M B x) : Prop :=
  ∃ j : ℕ, (∀ i < j, projCGNontermStep J R P B hx hL Δ tol₂ i) ∧
    let s₀ := projCGSeq J R P B hx hL 0; let s := projCGSeq J R P B hx hL j
    let sNext := projCGSeq J R P B hx hL (j + 1)
    ((⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ ≤ 0 ∧
        p = s.p + boundaryStepLen s.p s.d Δ • s.d) ∨
      (0 < ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ ∧ Δ ≤ ‖sNext.p‖ ∧
        p = s.p + boundaryStepLen s.p s.d Δ • s.d) ∨
      (0 < ⟪ambientModelHess J R P B x (s.d : E), (s.d : E)⟫_ℝ ∧ ‖sNext.p‖ < Δ ∧
        Real.sqrt ⟪sNext.n, (sNext.y : E)⟫_ℝ ≤ tol₂ * Real.sqrt ⟪s₀.n, (s₀.y : E)⟫_ℝ ∧
        p = sNext.p))
private theorem isProjCGOutput_invariants {x : E} (hx : x ∈ feasibleSet M B)
    (hL : (couplingOp P B x).IsInvertible) {Δ tol₂ : ℝ} (hΔ : 0 < Δ) (htol₂ : 0 < tol₂)
    (hg : riemannianGrad J M B x ≠ 0) :
    ∀ j : ℕ, (∀ i < j, projCGNontermStep J R P B hx.1 hL Δ tol₂ i) →
      (∀ i < j, 0 < ⟪ambientModelHess J R P B x ((projCGSeq J R P B hx.1 hL i).d : E),
        ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ) ∧
      0 < ⟪(projCGSeq J R P B hx.1 hL j).n, ((projCGSeq J R P B hx.1 hL j).y : E)⟫_ℝ ∧
      ‖(projCGSeq J R P B hx.1 hL j).p‖ < Δ ∧ (1 ≤ j → trModel J R P B x
        (projCGSeq J R P B hx.1 hL j).p ≤ trModel J R P B x (projCGSeq J R P B hx.1 hL 1).p)
  | 0, _ => ⟨fun _ h ↦ absurd h (Nat.not_lt_zero _), (projCGSeq_inner_n_y_eq J R P B hx.1 hL
      0).symm ▸ sq_pos_of_pos ((trTerminationMeasure_pos_iff J P B hx.1 hL).mpr hg),
      by simp [projCGInit, hΔ], fun h ↦ absurd h (by decide)⟩
  | j + 1, hnon => by
    have hprev := isProjCGOutput_invariants hx hL hΔ htol₂ hg j
      fun i hi ↦ hnon i (Nat.lt_succ_of_lt hi)
    have hnj := hnon j j.lt_succ_self
    have hcurv_all : ∀ i ≤ j, 0 < ⟪ambientModelHess J R P B x
        ((projCGSeq J R P B hx.1 hL i).d : E), ((projCGSeq J R P B hx.1 hL i).d : E)⟫_ℝ :=
      fun i hi ↦ hi.lt_or_eq.elim (hprev.1 i) (· ▸ hnj.2.1)
    refine ⟨fun i hi ↦ hcurv_all i (Nat.lt_succ_iff.mp hi), lt_of_not_ge fun hle ↦
      ((mul_nonneg htol₂.le (Real.sqrt_nonneg _)).trans_lt
        (Real.sqrt_eq_zero_of_nonpos hle ▸ hnj.2.2.2)).false, hnj.2.2.1, fun _ ↦
      j.eq_zero_or_pos.elim (fun h0 ↦ h0 ▸ le_rfl) fun hj ↦
        (projCGSeq_model_strict_decrease J R P B hx hL hcurv_all hprev.2.1).le.trans
          (hprev.2.2.2 hj)⟩
end ProjCG

section ProjCGOutputProps
variable {J : CoerciveObjective E} {R : GlobalRetraction M} {P : SubmanifoldProjection M}
  {B : AffineConstraint E Y}
theorem IsProjCGOutput.norm_le {x : E} {hx0 : x ∈ M.carrier}
    {hL : (couplingOp P B x).IsInvertible} {Δ tol₂ : ℝ} {p : feasibleTangent M B x}
    (hout : IsProjCGOutput J R P B hx0 hL Δ tol₂ p) (hx : x ∈ feasibleSet M B) (hΔ : 0 < Δ)
    (htol₂ : 0 < tol₂) (hg : riemannianGrad J M B x ≠ 0) : ‖p‖ ≤ Δ := by
  rcases hout with ⟨j, hnon, hcases⟩
  have hinv := isProjCGOutput_invariants J R P B hx hL hΔ htol₂ hg j hnon
  have hd_ne := projCGSeq_d_ne_zero
    (projCGSeq_inner_n_d_eq J R P B hx.1 hL j fun i hi ↦ (hinv.1 i hi).ne') hinv.2.1
  rcases hcases with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, hlt, _, rfl⟩ <;>
    first | exact (norm_add_boundaryStepLen_smul hΔ.le hinv.2.2.1.le hd_ne).le | exact hlt.le
/-- Model comparison `m_k(p) ≤ m_k(cauchyPoint)` (`Remark 8.5`) for any `IsProjCGOutput`. -/
theorem IsProjCGOutput.model_le_cauchy {x : E} {hx0 : x ∈ M.carrier}
    {hL : (couplingOp P B x).IsInvertible} {Δ tol₂ : ℝ} {p : feasibleTangent M B x}
    (hout : IsProjCGOutput J R P B hx0 hL Δ tol₂ p) (hx : x ∈ feasibleSet M B) (hΔ : 0 < Δ)
    (htol₂ : 0 < tol₂) (hg : riemannianGrad J M B x ≠ 0) :
    trModel J R P B x p ≤ trModel J R P B x (cauchyPoint J R P B hx.1 hL Δ) := by
  rcases hout with ⟨j, hnon, hcases⟩
  have hinv := isProjCGOutput_invariants J R P B hx hL hΔ htol₂ hg j hnon
  have hc0 := (projCGSeq1_data J R P B hx.1 hL).1
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rcases hcases with ⟨hc, rfl⟩ | ⟨_, hbd, rfl⟩ | ⟨hc, hlt, _, rfl⟩ <;> [
      rw [boundary_step_zero_eq_cauchyPoint J R P B hx.1 hL hΔ.le (Or.inl (hc0 ▸ hc))];
      rw [boundary_step_zero_eq_cauchyPoint J R P B hx.1 hL hΔ.le (Or.inr hbd)];
      rw [projCGSeq_step1_eq_cauchyPoint J R P B hx.1 hL (hc0 ▸ hc) hlt]]
  · have hnon0 := hnon 0 hj
    refine le_trans ?_ ((projCGSeq_step1_eq_cauchyPoint J R P B hx.1 hL
      (hc0 ▸ hnon0.2.1) hnon0.2.2.1) ▸ hinv.2.2.2 hj)
    rcases hcases with ⟨hc, rfl⟩ | ⟨hc, hbd, rfl⟩ | ⟨hc, _, _, rfl⟩
    · exact (projCG_nonpos_curv_decrease J R P B hx hL hΔ.le hinv.1 hinv.2.1 hinv.2.2.1 hc).le
    · exact (projCG_boundary_decrease J R P B hx hL hΔ.le hinv.1 hinv.2.1 hinv.2.2.1 hc hbd).le
    · exact (projCGSeq_model_strict_decrease J R P B hx hL (fun i hi ↦
        Nat.lt_or_eq_of_le hi |>.elim (hinv.1 i) (· ▸ hc)) hinv.2.1).le
/-- Cauchy decrease (`Remark 8.5`) for any valid Algorithm 5 output `IsProjCGOutput`. -/
theorem IsProjCGOutput.isCauchyDecrease {x : E} {hx0 : x ∈ M.carrier}
    {hL : (couplingOp P B x).IsInvertible} {K_B Δ tol₂ : ℝ} {p : feasibleTangent M B x}
    (hout : IsProjCGOutput J R P B hx0 hL Δ tol₂ p) (hx : x ∈ feasibleSet M B)
    (hKB : 1 ≤ K_B) (hPB : ‖feasibleProj P B x‖ ≤ K_B) (hΔ : 0 < Δ) (htol₂ : 0 < tol₂)
    (hg : riemannianGrad J M B x ≠ 0) : IsCauchyDecrease J R P B x Δ (1 / (2 * K_B ^ 2)) p :=
  ⟨hout.norm_le hx hΔ htol₂ hg, (isCauchyDecrease_cauchyPoint J R P B hx hL hKB hPB hΔ.le).2.trans
    (sub_le_sub_left (hout.model_le_cauchy hx hΔ htol₂ hg) _)⟩
end ProjCGOutputProps

end AmbientSpaces

end Papers.arxiv_2607_10861
