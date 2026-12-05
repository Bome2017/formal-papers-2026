module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bingcheng Hu, Zhaoxiang Li,
   "CARE-SAV: A Conditioning-Aware Random-Feature Framework for Energy-Stable Simulation of
   Gradient Flows", arXiv:2608.25300 (v1), https://arxiv.org/abs/2608.25300v1. Original paper
   Copyright © 2026 Bingcheng Hu, Zhaoxiang Li, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2608_25300.ReferenceResiduals

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Fully Discrete Convergence of the CARE-SAV Scheme

Formalization of the global $O(\Delta t^2 + \mathfrak{A}_{M,N,K}(T) + \mathfrak{Q}_{M,N,K}(T))$
fully discrete error estimate for the multi-step `careSAVRollout` solver and reconstructed CARE
field (Theorem 5.3), together with a joint non-vacuity witness on continuous $L^2(\Omega)$ with
two distinct Euclidean Gaussian features.

## Main declarations

- `careSAVCoeffErrorConst`, `careSAVGlobalErrorConst`, `careSAV_coefficient_error_estimate`,
  `careSAV_fully_discrete_error_estimate_explicit`, `careSAV_fully_discrete_error_estimate`,
  `careSAV_fully_discrete_error_estimate_univ`, `exists_gaussian_L2_careSAV_convergence_witness`.

## Source correspondence

- `CARE-SAV0824.tex` (`arXiv:2608.25300v1`):
  - Section 5.3, Theorem `\label{thm:fully-discrete-error-estimate}`
    (`\label{eq:initial-consistency}`, lines 841--877).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2608_25300

/-! ### 4. Global Fully Discrete Error Estimate -/

section GlobalErrorEstimate
open scoped Matrix.Norms.L2Operator
variable {Ω H : Type*} {N M K : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit `dt`-independent reduced-coefficient error constant `C_{T,K}^{\mathrm{coeff}} ≥ 0`
for `(‖c_*(n dt) - c^n‖ + |r(n dt) - r^n|)`. -/
noncomputable def careSAVCoeffErrorConst (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ) : ℝ :=
  let C_K := careSAVStabilityConst L_K G_K L_b B_b B_r M_c1
  let C_start := careSAVStartupResidualConst L_b B_r M_c1
  let C_res := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 +
    careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
  Real.exp (2 * C_K * T) * (C_init + C_K * (C_start + C_res) + T * C_K * C_res)

theorem careSAVCoeffErrorConst_def (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ) :
    careSAVCoeffErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
        M_c1 M_c2 M_c3 M_r2 M_r3 C_init =
      let C_K := careSAVStabilityConst L_K G_K L_b B_b B_r M_c1
      let C_start := careSAVStartupResidualConst L_b B_r M_c1
      let C_res := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 +
        careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
      Real.exp (2 * C_K * T) * (C_init + C_K * (C_start + C_res) + T * C_K * C_res) := by rfl

theorem careSAVCoeffErrorConst_nonneg (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    {T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ}
    (hT : 0 ≤ T) (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hB_L : 0 ≤ B_L) (hB_ϕ' : 0 ≤ B_ϕ') (hB_U : 0 ≤ B_U) (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b)
    (hB_r : 0 ≤ B_r) (hMc1 : 0 ≤ M_c1) (hMc2 : 0 ≤ M_c2) (hMc3 : 0 ≤ M_c3)
    (hMr2 : 0 ≤ M_r2) (hMr3 : 0 ≤ M_r3) (hC_init : 0 ≤ C_init) :
    0 ≤ careSAVCoeffErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
      M_c1 M_c2 M_c3 M_r2 M_r3 C_init := by
  rw [careSAVCoeffErrorConst_def]; dsimp only
  have hCK := careSAVStabilityConst_nonneg L_K G_K hL_b hB_b hB_r hMc1
  have hCstart := careSAVStartupResidualConst_nonneg hL_b hB_r hMc1
  have hCtime := careSAVTemporalResidualConst_nonneg L_K hL_b hB_b hB_r hMc1 hMc2 hMc3 hMr2 hMr3
  have hCsp := careSpatialConsistencyConst_nonneg hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b
  positivity

/-- Explicit `dt`-independent global CARE-SAV error constant `C_{T,K} ≥ 0` bounding
`‖ι (ϕ (n dt) - careReconstruct ψ c^n)‖ + |r (n dt) - r^n|`. -/
noncomputable def careSAVGlobalErrorConst (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ) : ℝ :=
  (1 + C_P) + (1 + C_eq) *
    careSAVCoeffErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
      M_c1 M_c2 M_c3 M_r2 M_r3 C_init

theorem careSAVGlobalErrorConst_def (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    (T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ) :
    careSAVGlobalErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
        M_c1 M_c2 M_c3 M_r2 M_r3 C_init =
      (1 + C_P) + (1 + C_eq) *
        careSAVCoeffErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
          M_c1 M_c2 M_c3 M_r2 M_r3 C_init := by rfl

theorem careSAVGlobalErrorConst_nonneg (L_K G_K : Matrix (Fin K) (Fin K) ℝ)
    {T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ}
    (hT : 0 ≤ T) (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hB_L : 0 ≤ B_L) (hB_ϕ' : 0 ≤ B_ϕ') (hB_U : 0 ≤ B_U) (hL_b : 0 ≤ L_b) (hB_b : 0 ≤ B_b)
    (hB_r : 0 ≤ B_r) (hMc1 : 0 ≤ M_c1) (hMc2 : 0 ≤ M_c2) (hMc3 : 0 ≤ M_c3)
    (hMr2 : 0 ≤ M_r2) (hMr3 : 0 ≤ M_r3) (hC_init : 0 ≤ C_init) :
    0 ≤ careSAVGlobalErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
      M_c1 M_c2 M_c3 M_r2 M_r3 C_init := by
  rw [careSAVGlobalErrorConst_def]
  have hcoeff := careSAVCoeffErrorConst_nonneg L_K G_K hT hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U
    hL_b hB_b hB_r hMc1 hMc2 hMc3 hMr2 hMr3 hC_init
  positivity

private lemma careApproxBound_nonneg_and_le_norm {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] (Q : QuadratureRule Ω N) (Q_K : Matrix (Fin N) (Fin K) ℝ)
    (φ : Fin M → Ω → ℝ) (ι_X : (Ω → ℝ) →ₗ[ℝ] X) (f : X) :
    0 ≤ careApproxBound Q Q_K φ ι_X f ∧ careApproxBound Q Q_K φ ι_X f ≤ ‖f‖ := by
  rw [careApproxBound_def]
  have hnn : ∀ a : EuclideanSpace ℝ (Fin M), 0 ≤
      ‖f - ι_X (fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y)‖ +
        samplingLift Q φ ι_X * qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖ := fun a ↦
    add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (samplingLift_nonneg Q φ ι_X) (qrTailBound_nonneg Q_K _))
        (norm_nonneg a))
  have hbdd : BddBelow (Set.range fun a : EuclideanSpace ℝ (Fin M) ↦
      ‖f - ι_X (fun y ↦ ∑ j : Fin M, a.ofLp j * φ j y)‖ +
        samplingLift Q φ ι_X * qrTailBound Q_K (weightedFeatureMatrix Q φ) * ‖a‖) :=
    ⟨0, by rintro _ ⟨a, rfl⟩; exact hnn a⟩
  refine ⟨Real.iInf_nonneg hnn, ?_⟩
  refine (ciInf_le hbdd (0 : EuclideanSpace ℝ (Fin M))).trans_eq ?_
  rw [show (fun y ↦ ∑ j : Fin M, (0 : EuclideanSpace ℝ (Fin M)).ofLp j * φ j y) = 0 from by
    ext y; simp, map_zero, sub_zero, norm_zero, mul_zero, add_zero]

private lemma isNodalSamplingInjective_graphLift
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ) (ι : (Ω → ℝ) →ₗ[ℝ] H) (A : H →ₗ[ℝ] H)
    (hinj : IsNodalSamplingInjective Q φ ι) :
    IsNodalSamplingInjective Q φ (graphLift A ι) := by
  rw [isNodalSamplingInjective_def] at hinj ⊢
  intro v hv hq
  rw [norm_graphLift, norm_eq_zero.mp (hinj v hv hq), graphNorm_zero]

/-- Reduced-coefficient and SAV scalar error estimate along `careSAVRollout`: for all `0 < dt`
with `dt ≤ careSAVMaxStep L_K G_K B_b` and `(N_t : ℝ) * dt ≤ T`, and every step `n ≤ N_t`,
`‖c_*(n dt) - c^n‖ + |r(n dt) - r^n| ≤ C_coeff * (dt ^ 2 + 𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem careSAV_coefficient_error_estimate
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (hAdm : IsAdmissibleCARESAVOperators L_K G_K)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ) (hT : 0 ≤ T)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hL_b : 0 ≤ L_b) (hC_init : 0 ≤ C_init)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ}
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    (S : Set (EuclideanSpace ℝ (Fin K)))
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x -
        careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ y‖ ≤ L_b * ‖x - y‖)
    (hb_S_bdd : ∀ x ∈ S, ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x‖ ≤ B_b)
    (hc_star_S : ∀ t ∈ Set.Icc 0 T, c_star t ∈ S)
    {dt : ℝ} {N_t : ℕ} {c₀ : EuclideanSpace ℝ (Fin K)} {r₀ : ℝ}
    (hdt : 0 < dt) (hdt_max : dt ≤ careSAVMaxStep L_K G_K B_b) (hNt_dt : (N_t : ℝ) * dt ≤ T)
    (hc_star_ext_S : ∀ m, 1 ≤ m → m < N_t →
      cnExtrapolate (c_star (((m - 1 : ℕ) : ℝ) * dt)) (c_star ((m : ℝ) * dt)) ∈ S)
    (hc_num_ext_S : ∀ m < N_t,
      careSAVExtrapolate m
        (careSAVRollout L_K G_K dt
          (careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀) c₀ r₀ (m - 1)).1
        (careSAVRollout L_K G_K dt
          (careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀) c₀ r₀ m).1 ∈ S)
    (hinit : careSAVStateError (c_star 0) c₀ (r 0) r₀ ≤
      C_init * (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
        careQuadratureConsistencyError Q (careBasisFun φ T_mat) ι L G L_K G_K E₁ E₁_Q U
          ϕ ϕ' μ T))
    {n : ℕ} (hn : n ≤ N_t) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    let sol := careSAVRollout L_K G_K dt b_K c₀ r₀ n
    careSAVStateError (c_star ((n : ℝ) * dt)) sol.1 (r ((n : ℝ) * dt)) sol.2 ≤
      careSAVCoeffErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
        M_c1 M_c2 M_c3 M_r2 M_r3 C_init *
        (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
          careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  intro ψ b_K sol
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hB_L : 0 ≤ B_L := (norm_nonneg _).trans (hL_bdd 0 h0_mem)
  have hB_ϕ' : 0 ≤ B_ϕ' := (norm_nonneg _).trans (hϕ'_bdd 0 h0_mem)
  have hB_U : 0 ≤ B_U := (norm_nonneg _).trans (hU_bdd 0 h0_mem)
  have hB_b : 0 ≤ B_b := (norm_nonneg _).trans (hb_S_bdd _ (hc_star_S 0 h0_mem))
  have hB_r : 0 ≤ B_r := (abs_nonneg _).trans (hr_bdd 0 h0_mem)
  have hMc1 : 0 ≤ M_c1 := (norm_nonneg _).trans (hc1_bdd 0 h0_mem)
  have hMc2 : 0 ≤ M_c2 := (norm_nonneg _).trans (hc2_bdd 0 h0_mem)
  have hMc3 : 0 ≤ M_c3 := (norm_nonneg _).trans (hc3_bdd 0 h0_mem)
  have hMr2 : 0 ≤ M_r2 := (abs_nonneg _).trans (hr2_bdd 0 h0_mem)
  have hMr3 : 0 ≤ M_r3 := (abs_nonneg _).trans (hr3_bdd 0 h0_mem)
  set ErrA := careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T
  set ErrQ := careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T
  have hErrA_nn : 0 ≤ ErrA := careTrajectoryApproxError_nonneg Q Q_K φ ι L_H G_H ϕ ϕ' μ T
  have hErrQ_nn : 0 ≤ ErrQ :=
    careQuadratureConsistencyError_nonneg Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T
  set C_K := careSAVStabilityConst L_K G_K L_b B_b B_r M_c1
  set C_start := careSAVStartupResidualConst L_b B_r M_c1
  set C_res := careSAVTemporalResidualConst L_K L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 +
    careSpatialConsistencyConst C_P C_eq L_U r_min B_L B_ϕ' B_U B_b
  have hCK_nn : 0 ≤ C_K := careSAVStabilityConst_nonneg L_K G_K hL_b hB_b hB_r hMc1
  have hCstart_nn : 0 ≤ C_start := careSAVStartupResidualConst_nonneg hL_b hB_r hMc1
  have hCres_nn : 0 ≤ C_res := add_nonneg
    (careSAVTemporalResidualConst_nonneg L_K hL_b hB_b hB_r hMc1 hMc2 hMc3 hMr2 hMr3)
    (careSpatialConsistencyConst_nonneg hC_P hC_eq hL_U hr_min hB_L hB_ϕ' hB_U hB_b)
  set Eseq : ℕ → ℝ := fun k ↦
    careSAVStateError (c_star ((k : ℝ) * dt)) (careSAVRollout L_K G_K dt b_K c₀ r₀ k).1
      (r ((k : ℝ) * dt)) (careSAVRollout L_K G_K dt b_K c₀ r₀ k).2
  set K_max := C_res * (dt ^ 2 + ErrA + ErrQ)
  set K₀ := C_start * dt + K_max
  have hK_max_nn : 0 ≤ K_max := by dsimp only [K_max]; positivity
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hstep_bds : ∀ m < N_t,
      |(1 / 2 : ℝ) * (r (((m + 1 : ℕ) : ℝ) * dt) + r ((m : ℝ) * dt))| ≤ B_r ∧
        ‖dt⁻¹ • (c_star (((m + 1 : ℕ) : ℝ) * dt) - c_star ((m : ℝ) * dt))‖ ≤ M_c1 := by
    intro m hm
    have hm1_dt : ((m + 1 : ℕ) : ℝ) * dt ≤ T :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hdt.le).trans hNt_dt
    have hm_nn : 0 ≤ (m : ℝ) * dt := mul_nonneg (Nat.cast_nonneg m) hdt.le
    have hm_eq : ((m + 1 : ℕ) : ℝ) * dt = (m : ℝ) * dt + dt := by push_cast; ring
    have hsub_m : Set.Icc ((m : ℝ) * dt) (((m + 1 : ℕ) : ℝ) * dt) ⊆ Set.Icc 0 T :=
      fun s hs ↦ ⟨hm_nn.trans hs.1, hs.2.trans hm1_dt⟩
    have hm_mem : (m : ℝ) * dt ∈ Set.Icc 0 T := ⟨hm_nn, (by linarith : (m : ℝ) * dt ≤
      ((m + 1 : ℕ) : ℝ) * dt).trans hm1_dt⟩
    have hm1_mem : ((m + 1 : ℕ) : ℝ) * dt ∈ Set.Icc 0 T := ⟨by positivity, hm1_dt⟩
    refine ⟨?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [abs_add_le (r (((m + 1 : ℕ) : ℝ) * dt)) (r ((m : ℝ) * dt)),
        hr_bdd _ hm1_mem, hr_bdd _ hm_mem]
    · have hdiff := norm_sub_le_of_hasDerivWithinAt_le
        (fun s hs ↦ (hc_deriv1 s (hsub_m hs)).mono hsub_m)
        (fun s hs ↦ hc1_bdd s (hsub_m hs))
        ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩
      rw [show ((m + 1 : ℕ) : ℝ) * dt - (m : ℝ) * dt = dt by linarith, abs_of_pos hdt] at hdiff
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdt.le)]
      calc dt⁻¹ * ‖c_star (((m + 1 : ℕ) : ℝ) * dt) - c_star ((m : ℝ) * dt)‖
          ≤ dt⁻¹ * (M_c1 * dt) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hdt.le)
        _ = M_c1 := by field_simp [hdt.ne']
  have hstart : 1 ≤ N_t → Eseq 1 ≤ (1 + 2 * C_K * dt) * Eseq 0 + C_K * dt * K₀ := by
    intro h1Nt
    have hNum0 := isCARESAVStep_careSAVRollout hAdm hdt b_K c₀ r₀ 0
    have hRef0 := isPerturbedCARESAVStep_projected_trajectory L_K G_K dt b_K c_star d_star r 0
    simp only [careSAVExtrapolate_zero, careSAVRollout_zero, Nat.cast_zero, zero_mul]
      at hNum0 hRef0
    have hc0_num_S : c₀ ∈ S := by
      simpa only [careSAVExtrapolate_zero, careSAVRollout_zero] using hc_num_ext_S 0 h1Nt
    obtain ⟨hr0_bd, hDt0_bd⟩ := hstep_bds 0 h1Nt
    simp only [Nat.cast_zero, zero_mul] at hr0_bd hDt0_bd
    have hstab0 := careSAVStateError_startup_le hdt hdt_max hL_b hB_b hB_r hMc1 hb_lip
      (hc_star_S 0 h0_mem) hc0_num_S hRef0 hNum0 (hb_S_bdd c₀ hc0_num_S) hr0_bd hDt0_bd
    have hres0 := careSAV_reference_residual_startup_le Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
      hL_int hG_int L_K G_K E₁ E₁_Q U C₀ T hinj_H hC_P hC_eq hL_U hr_min hL_b
      hstab_H hstab_L hstab_G heq_norm hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc' hd
      hr_lb hr_hat_lb hU_lip hL_bdd hG_bdd hϕ'_bdd hU_bdd hQ_bdd hc_deriv1 hc_deriv2 hc_deriv3
      hc1_bdd hc2_bdd hc3_bdd hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd
      S hb_lip hb_S_bdd hc_star_S hdt h1Nt hNt_dt
    have hE0_eq : Eseq 0 = careSAVStateError (c_star 0) c₀ (r 0) r₀ := by
      simp [Eseq, careSAVRollout_zero]
    rw [hE0_eq]
    exact hstab0.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hres0 (mul_nonneg hCK_nn hdt.le)))
  have hstep : ∀ m, 1 ≤ m → m < N_t →
      Eseq (m + 1) ≤ (1 + C_K * dt) * Eseq m + C_K * dt * Eseq (m - 1) + C_K * dt * K_max := by
    intro m hm1 hm_lt
    have hm_ne : m ≠ 0 := Nat.ne_of_gt hm1
    have hNum_m := isCARESAVStep_careSAVRollout hAdm hdt b_K c₀ r₀ m
    have hRef_m := isPerturbedCARESAVStep_projected_trajectory L_K G_K dt b_K c_star d_star r m
    have hc_num_m : cnExtrapolate
        (careSAVRollout L_K G_K dt b_K c₀ r₀ (m - 1)).1
        (careSAVRollout L_K G_K dt b_K c₀ r₀ m).1 ∈ S := by
      have h := hc_num_ext_S m hm_lt
      rwa [careSAVExtrapolate_of_ne_zero hm_ne, ← cnExtrapolate_def] at h
    dsimp only at hNum_m
    rw [careSAVExtrapolate_of_ne_zero hm_ne, ← cnExtrapolate_def] at hNum_m hRef_m
    obtain ⟨hrm_bd, hDtm_bd⟩ := hstep_bds m hm_lt
    have hstab_m := careSAVStateError_succ_le hdt hdt_max hL_b hB_b hB_r hMc1 hb_lip
      (hc_star_ext_S m hm1 hm_lt) hc_num_m hRef_m hNum_m (hb_S_bdd _ hc_num_m) hrm_bd hDtm_bd
      (r_star_prev := r (((m - 1 : ℕ) : ℝ) * dt))
      (r_prev := (careSAVRollout L_K G_K dt b_K c₀ r₀ (m - 1)).2)
    have hres_m := careSAV_reference_residual_succ_le Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
      hL_int hG_int L_K G_K E₁ E₁_Q U C₀ T hinj_H hC_P hC_eq hL_U hr_min hL_b
      hstab_H hstab_L hstab_G heq_norm hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc' hd
      hr_lb hr_hat_lb hU_lip hL_bdd hG_bdd hϕ'_bdd hU_bdd hQ_bdd hc_deriv1 hc_deriv2 hc_deriv3
      hc1_bdd hc2_bdd hc3_bdd hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd
      S hb_lip hb_S_bdd hc_star_S hdt hm1 hm_lt hNt_dt (hc_star_ext_S m hm1 hm_lt)
    exact hstab_m.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hres_m (mul_nonneg hCK_nn hdt.le)))
  have hgron := twoStep_discrete_gronwall_le (E := Eseq) hdt.le hCK_nn hNt_dt
    (fun k _ ↦ by dsimp only [Eseq]; exact careSAVStateError_nonneg _ _ _ _)
    hK₀_nn hK_max_nn hstart hstep hn
  have hdt_le_one : dt ≤ 1 := hdt_max.trans (careSAVMaxStep_le_one L_K G_K B_b)
  have hE0_le : Eseq 0 ≤ C_init * (dt ^ 2 + ErrA + ErrQ) := by
    have hE0_eq : Eseq 0 = careSAVStateError (c_star 0) c₀ (r 0) r₀ := by
      simp [Eseq, careSAVRollout_zero]
    rw [hE0_eq]
    exact hinit.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg dt]) hC_init)
  have hK₀_term : C_K * dt * K₀ ≤ C_K * (C_start + C_res) * (dt ^ 2 + ErrA + ErrQ) := by
    dsimp only [K₀, K_max]
    have h1 : C_start * dt ^ 2 ≤ C_start * (dt ^ 2 + ErrA + ErrQ) :=
      mul_le_mul_of_nonneg_left (by linarith) hCstart_nn
    have h2 : dt * (C_res * (dt ^ 2 + ErrA + ErrQ)) ≤ C_res * (dt ^ 2 + ErrA + ErrQ) := by
      have hrhs_nn : 0 ≤ C_res * (dt ^ 2 + ErrA + ErrQ) :=
        mul_nonneg hCres_nn (by linarith [sq_nonneg dt])
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hdt_le_one hrhs_nn
    have h3 : C_K * (dt * (C_start * dt + C_res * (dt ^ 2 + ErrA + ErrQ))) ≤
        C_K * ((C_start + C_res) * (dt ^ 2 + ErrA + ErrQ)) :=
      mul_le_mul_of_nonneg_left (by
        linarith [show dt * (C_start * dt) = C_start * dt ^ 2 by ring,
          show (C_start + C_res) * (dt ^ 2 + ErrA + ErrQ) =
            C_start * (dt ^ 2 + ErrA + ErrQ) + C_res * (dt ^ 2 + ErrA + ErrQ) by ring]) hCK_nn
    linarith [show C_K * dt * (C_start * dt + C_res * (dt ^ 2 + ErrA + ErrQ)) =
      C_K * (dt * (C_start * dt + C_res * (dt ^ 2 + ErrA + ErrQ))) by ring,
      show C_K * (C_start + C_res) * (dt ^ 2 + ErrA + ErrQ) =
        C_K * ((C_start + C_res) * (dt ^ 2 + ErrA + ErrQ)) by ring]
  rw [careSAVCoeffErrorConst_def]; dsimp only
  rw [mul_assoc]
  have hT_term : T * C_K * K_max = T * C_K * C_res * (dt ^ 2 + ErrA + ErrQ) := by
    dsimp only [K_max]; ring
  have hinner : Eseq 0 + C_K * dt * K₀ + T * C_K * K_max ≤
      (C_init + C_K * (C_start + C_res) + T * C_K * C_res) * (dt ^ 2 + ErrA + ErrQ) := by
    linarith [hE0_le, hK₀_term, hT_term]
  exact hgron.trans (mul_le_mul_of_nonneg_left hinner (Real.exp_pos _).le)

/-- Explicit-constant global fully discrete CARE-SAV error estimate: for all `0 < dt` with
`dt ≤ careSAVMaxStep L_K G_K B_b`, `(N_t : ℝ) * dt ≤ T`, and every step `n ≤ N_t`, the ambient
`L²` field reconstruction error plus SAV scalar error is bounded by
`careSAVGlobalErrorConst ... * (dt ^ 2 + 𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem careSAV_fully_discrete_error_estimate_explicit
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (hAdm : IsAdmissibleCARESAVOperators L_K G_K)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ) (hT : 0 ≤ T)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hL_b : 0 ≤ L_b) (hC_init : 0 ≤ C_init)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ}
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    (S : Set (EuclideanSpace ℝ (Fin K)))
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x -
        careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ y‖ ≤ L_b * ‖x - y‖)
    (hb_S_bdd : ∀ x ∈ S, ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x‖ ≤ B_b)
    (hc_star_S : ∀ t ∈ Set.Icc 0 T, c_star t ∈ S)
    {dt : ℝ} {N_t : ℕ} {c₀ : EuclideanSpace ℝ (Fin K)} {r₀ : ℝ}
    (hdt : 0 < dt) (hdt_max : dt ≤ careSAVMaxStep L_K G_K B_b) (hNt_dt : (N_t : ℝ) * dt ≤ T)
    (hc_star_ext_S : ∀ m, 1 ≤ m → m < N_t →
      cnExtrapolate (c_star (((m - 1 : ℕ) : ℝ) * dt)) (c_star ((m : ℝ) * dt)) ∈ S)
    (hc_num_ext_S : ∀ m < N_t,
      careSAVExtrapolate m
        (careSAVRollout L_K G_K dt
          (careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀) c₀ r₀ (m - 1)).1
        (careSAVRollout L_K G_K dt
          (careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀) c₀ r₀ m).1 ∈ S)
    (hinit : careSAVStateError (c_star 0) c₀ (r 0) r₀ ≤
      C_init * (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
        careQuadratureConsistencyError Q (careBasisFun φ T_mat) ι L G L_K G_K E₁ E₁_Q U
          ϕ ϕ' μ T))
    {n : ℕ} (hn : n ≤ N_t) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    let sol := careSAVRollout L_K G_K dt b_K c₀ r₀ n
    ‖ι (ϕ ((n : ℝ) * dt) - careReconstruct ψ sol.1)‖ + |r ((n : ℝ) * dt) - sol.2| ≤
      careSAVGlobalErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
        M_c1 M_c2 M_c3 M_r2 M_r3 C_init *
        (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
          careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  intro ψ b_K sol
  set t_n := (n : ℝ) * dt
  have htn_mem : t_n ∈ Set.Icc 0 T :=
    ⟨mul_nonneg (Nat.cast_nonneg n) hdt.le,
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le).trans hNt_dt⟩
  have hψ : IsQuadOrthonormal Q ψ :=
    isQuadOrthonormal_careBasisFun_of_sqrtWeight_mul_eq Q φ hT_mat hQ_K
  have hcoeff := careSAV_coefficient_error_estimate Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
    hL_int hG_int L_K G_K hAdm E₁ E₁_Q U C₀ T hT hinj_H hC_P hC_eq hL_U hr_min hL_b hC_init
    hstab_H hstab_L hstab_G heq_norm hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc' hd
    hr_lb hr_hat_lb hU_lip hL_bdd hG_bdd hϕ'_bdd hU_bdd hQ_bdd hc_deriv1 hc_deriv2 hc_deriv3
    hc1_bdd hc2_bdd hc3_bdd hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd
    S hb_lip hb_S_bdd hc_star_S hdt hdt_max hNt_dt hc_star_ext_S hc_num_ext_S hinit hn
  have hdecomp : ϕ t_n - careReconstruct ψ sol.1 =
      (ϕ t_n - careProj Q ψ (ϕ t_n)) + careReconstruct ψ (c_star t_n - sol.1) := by
    rw [careReconstruct_sub, hc t_n htn_mem, ← careProj_def]; abel
  have hproj_err : ‖ι (ϕ t_n - careProj Q ψ (ϕ t_n))‖ ≤
      (1 + C_P) * careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T := by
    have hErr_L := norm_sub_careProj_le_careApproxBound Q φ hT_mat hQ_K (graphLift L_H ι)
      (isNodalSamplingInjective_graphLift Q φ ι L_H hinj_H) D hcare_D hC_P hstab_L
      (ϕ t_n) (hϕ_D t_n htn_mem)
    rw [norm_graphLift] at hErr_L
    have h1 : ‖ι (ϕ t_n - careProj Q ψ (ϕ t_n))‖ ≤
        (1 + C_P) * careApproxBound Q Q_K φ (graphLift L_H ι) (graphLift L_H ι (ϕ t_n)) := by
      dsimp only [ψ]
      exact (norm_le_graphNorm L_H _).trans hErr_L
    have ha_G := (careApproxBound_nonneg_and_le_norm Q Q_K φ (graphLift G_H ι)
      (graphLift G_H ι (μ t_n))).1
    have ha_H := (careApproxBound_nonneg_and_le_norm Q Q_K φ ι (ι (ϕ' t_n))).1
    have hA_bdd : BddAbove ((fun τ ↦ carePointwiseApproxError Q Q_K φ ι L_H G_H
        (ϕ τ) (ϕ' τ) (μ τ)) '' Set.Icc 0 T) := by
      refine ⟨B_L + B_G + B_ϕ', ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩; dsimp only; rw [carePointwiseApproxError_def]
      linarith [(careApproxBound_nonneg_and_le_norm Q Q_K φ (graphLift L_H ι)
          (graphLift L_H ι (ϕ τ))).2,
        (careApproxBound_nonneg_and_le_norm Q Q_K φ (graphLift G_H ι)
          (graphLift G_H ι (μ τ))).2,
        (careApproxBound_nonneg_and_le_norm Q Q_K φ ι (ι (ϕ' τ))).2,
        hL_bdd τ hτ, hG_bdd τ hτ, hϕ'_bdd τ hτ]
    have hle_pt : careApproxBound Q Q_K φ (graphLift L_H ι) (graphLift L_H ι (ϕ t_n)) ≤
        careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T := by
      rw [careTrajectoryApproxError_def]
      refine (?_ : _ ≤ carePointwiseApproxError Q Q_K φ ι L_H G_H (ϕ t_n) (ϕ' t_n) (μ t_n)).trans
        (le_csSup hA_bdd ⟨t_n, htn_mem, rfl⟩)
      rw [carePointwiseApproxError_def]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hle_pt (by linarith))
  have hrec_err : ‖ι (careReconstruct ψ (c_star t_n - sol.1))‖ ≤
      C_eq * ‖c_star t_n - sol.1‖ := by
    calc ‖ι (careReconstruct ψ (c_star t_n - sol.1))‖
        ≤ C_eq * quadNorm Q (careReconstruct ψ (c_star t_n - sol.1)) :=
          heq_norm _ (careReconstruct_mem_span ψ _)
      _ = C_eq * ‖c_star t_n - sol.1‖ := by rw [quadNorm_careReconstruct hψ]
  have hfield_tri : ‖ι (ϕ t_n - careReconstruct ψ sol.1)‖ ≤
      ‖ι (ϕ t_n - careProj Q ψ (ϕ t_n))‖ + ‖ι (careReconstruct ψ (c_star t_n - sol.1))‖ := by
    rw [hdecomp, map_add]; exact norm_add_le _ _
  have hcomb_state : C_eq * ‖c_star t_n - sol.1‖ + |r t_n - sol.2| ≤
      (1 + C_eq) * careSAVStateError (c_star t_n) sol.1 (r t_n) sol.2 := by
    rw [careSAVStateError_def]
    nlinarith [norm_nonneg (c_star t_n - sol.1), abs_nonneg (r t_n - sol.2)]
  have hErrQ_nn :=
    careQuadratureConsistencyError_nonneg Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T
  rw [careSAVGlobalErrorConst_def]
  have hstep1 : ‖ι (ϕ t_n - careReconstruct ψ sol.1)‖ + |r t_n - sol.2| ≤
      (1 + C_P) * careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
        (1 + C_eq) * careSAVStateError (c_star t_n) sol.1 (r t_n) sol.2 := by
    linarith [hfield_tri, hproj_err, hrec_err, hcomb_state]
  have hstep2 := mul_le_mul_of_nonneg_left hcoeff (by linarith : 0 ≤ 1 + C_eq)
  have hstep3 : (1 + C_P) * careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T ≤
      (1 + C_P) * (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
        careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg dt]) (by linarith)
  linarith

/-- Global fully discrete CARE-SAV error estimate: there exists `C_{T,K} ≥ 0` independent of
`dt`, `N_t`, `c₀`, and `r₀` such that for all `0 < dt ≤ careSAVMaxStep L_K G_K B_b` with
`(N_t : ℝ) * dt ≤ T` and consistent initial data, every rollout step `n ≤ N_t` satisfies
`‖ι (ϕ(n dt) - ϕ_K^n)‖ + |r(n dt) - r^n| ≤ C_{T,K} (dt² + 𝔄_{M,N,K}(T) + 𝔔_{M,N,K}(T))`. -/
theorem careSAV_fully_discrete_error_estimate
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (hAdm : IsAdmissibleCARESAVOperators L_K G_K)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ) (hT : 0 ≤ T)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hL_b : 0 ≤ L_b) (hC_init : 0 ≤ C_init)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ}
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    (S : Set (EuclideanSpace ℝ (Fin K)))
    (hb_lip : ∀ x ∈ S, ∀ y ∈ S,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x -
        careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ y‖ ≤ L_b * ‖x - y‖)
    (hb_S_bdd : ∀ x ∈ S, ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x‖ ≤ B_b)
    (hc_star_S : ∀ t ∈ Set.Icc 0 T, c_star t ∈ S) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    ∃ C_TK ≥ 0, ∀ {dt : ℝ} {N_t : ℕ} {c₀ : EuclideanSpace ℝ (Fin K)} {r₀ : ℝ},
      0 < dt → dt ≤ careSAVMaxStep L_K G_K B_b → (N_t : ℝ) * dt ≤ T →
      (∀ m, 1 ≤ m → m < N_t →
        cnExtrapolate (c_star (((m - 1 : ℕ) : ℝ) * dt)) (c_star ((m : ℝ) * dt)) ∈ S) →
      (∀ m < N_t,
        careSAVExtrapolate m (careSAVRollout L_K G_K dt b_K c₀ r₀ (m - 1)).1
          (careSAVRollout L_K G_K dt b_K c₀ r₀ m).1 ∈ S) →
      careSAVStateError (c_star 0) c₀ (r 0) r₀ ≤
        C_init * (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
          careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) →
      ∀ n ≤ N_t,
        ‖ι (ϕ ((n : ℝ) * dt) - careReconstruct ψ (careSAVRollout L_K G_K dt b_K c₀ r₀ n).1)‖ +
          |r ((n : ℝ) * dt) - (careSAVRollout L_K G_K dt b_K c₀ r₀ n).2| ≤
          C_TK * (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
            careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  refine ⟨careSAVGlobalErrorConst L_K G_K T C_P C_eq L_U r_min B_L B_ϕ' B_U L_b B_b B_r
      M_c1 M_c2 M_c3 M_r2 M_r3 C_init,
    careSAVGlobalErrorConst_nonneg L_K G_K hT hC_P hC_eq hL_U hr_min
      ((norm_nonneg _).trans (hL_bdd 0 h0_mem))
      ((norm_nonneg _).trans (hϕ'_bdd 0 h0_mem))
      ((norm_nonneg _).trans (hU_bdd 0 h0_mem))
      hL_b ((norm_nonneg _).trans (hb_S_bdd _ (hc_star_S 0 h0_mem)))
      ((abs_nonneg _).trans (hr_bdd 0 h0_mem))
      ((norm_nonneg _).trans (hc1_bdd 0 h0_mem))
      ((norm_nonneg _).trans (hc2_bdd 0 h0_mem))
      ((norm_nonneg _).trans (hc3_bdd 0 h0_mem))
      ((abs_nonneg _).trans (hr2_bdd 0 h0_mem))
      ((abs_nonneg _).trans (hr3_bdd 0 h0_mem)) hC_init,
    fun hdt hdt_max hNt_dt hc_star_ext_S hc_num_ext_S hinit n hn ↦
      careSAV_fully_discrete_error_estimate_explicit Q φ hT_mat hQ_K ι L G L_H G_H D hcare_D
        hL_int hG_int L_K G_K hAdm E₁ E₁_Q U C₀ T hT hinj_H hC_P hC_eq hL_U hr_min hL_b hC_init
        hstab_H hstab_L hstab_G heq_norm hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq hc hc' hd
        hr_lb hr_hat_lb hU_lip hL_bdd hG_bdd hϕ'_bdd hU_bdd hQ_bdd hc_deriv1 hc_deriv2 hc_deriv3
        hc1_bdd hc2_bdd hc3_bdd hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd
        S hb_lip hb_S_bdd hc_star_S hdt hdt_max hNt_dt hc_star_ext_S hc_num_ext_S hinit hn⟩

/-- Global fully discrete CARE-SAV error estimate specialized to globally Lipschitz and bounded
reduced nonlinear direction maps (`S = Set.univ`). -/
theorem careSAV_fully_discrete_error_estimate_univ
    (Q : QuadratureRule Ω N) (φ : Fin M → Ω → ℝ)
    {T_mat : Matrix (Fin M) (Fin K) ℝ} {Q_K : Matrix (Fin N) (Fin K) ℝ}
    (hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K) (hQ_K : Q_K.IsUnitaryCols)
    (ι : (Ω → ℝ) →ₗ[ℝ] H) (L G : (Ω → ℝ) →ₗ[ℝ] (Ω → ℝ)) (L_H G_H : H →ₗ[ℝ] H)
    (D : Submodule ℝ (Ω → ℝ)) (hcare_D : careSpace φ T_mat ≤ D)
    (hL_int : ∀ v ∈ D, ι (L v) = L_H (ι v)) (hG_int : ∀ v ∈ D, ι (G v) = G_H (ι v))
    (L_K G_K : Matrix (Fin K) (Fin K) ℝ) (hAdm : IsAdmissibleCARESAVOperators L_K G_K)
    (E₁ E₁_Q : (Ω → ℝ) → ℝ) (U : (Ω → ℝ) → (Ω → ℝ)) (C₀ T : ℝ) (hT : 0 ≤ T)
    (hinj_H : IsNodalSamplingInjective Q φ ι)
    {C_P C_eq L_U r_min B_L B_G B_ϕ' B_U L_b B_b B_r M_c1 M_c2 M_c3 M_r2 M_r3 C_init : ℝ}
    (hC_P : 0 ≤ C_P) (hC_eq : 0 ≤ C_eq) (hL_U : 0 ≤ L_U) (hr_min : 0 < r_min)
    (hL_b : 0 ≤ L_b) (hC_init : 0 ≤ C_init)
    (hstab_H : ∀ w ∈ D, ‖ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤ C_P * ‖ι w‖)
    (hstab_L : ∀ w ∈ D, ‖graphLift L_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift L_H ι w‖)
    (hstab_G : ∀ w ∈ D, ‖graphLift G_H ι (careProj Q (careBasisFun φ T_mat) w)‖ ≤
      C_P * ‖graphLift G_H ι w‖)
    (heq_norm : ∀ v_K ∈ Submodule.span ℝ (Set.range (careBasisFun φ T_mat)),
      ‖ι v_K‖ ≤ C_eq * quadNorm Q v_K)
    {ϕ ϕ' μ : ℝ → Ω → ℝ}
    {c_star c_star' c_star'' c_star''' d_star : ℝ → EuclideanSpace ℝ (Fin K)}
    {r r' r'' r''' : ℝ → ℝ}
    (hϕ_D : ∀ t ∈ Set.Icc 0 T, ϕ t ∈ D)
    (hϕ'_D : ∀ t ∈ Set.Icc 0 T, ϕ' t ∈ D)
    (hμ_D : ∀ t ∈ Set.Icc 0 T, μ t ∈ D)
    (hϕ'_eq : ∀ t ∈ Set.Icc 0 T, ϕ' t = G (μ t))
    (hμ_eq : ∀ t ∈ Set.Icc 0 T, μ t = L (ϕ t) + U (ϕ t))
    (hr_eq : ∀ t ∈ Set.Icc 0 T, r t = savScalar E₁ C₀ (ϕ t))
    (hr'_eq : ∀ t ∈ Set.Icc 0 T, r' t = (1 / (2 * r t)) * ⟪ι (U (ϕ t)), ι (ϕ' t)⟫_ℝ)
    (hc : ∀ t ∈ Set.Icc 0 T, c_star t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ t))
    (hc' : ∀ t ∈ Set.Icc 0 T, c_star' t = careCoeffVec Q (careBasisFun φ T_mat) (ϕ' t))
    (hd : ∀ t ∈ Set.Icc 0 T, d_star t = careCoeffVec Q (careBasisFun φ T_mat) (μ t))
    (hr_lb : ∀ t ∈ Set.Icc 0 T, r_min ≤ r t)
    (hr_hat_lb : ∀ t ∈ Set.Icc 0 T,
      r_min ≤ careProjectedScalar E₁_Q C₀ (careProj Q (careBasisFun φ T_mat) (ϕ t)))
    (hU_lip : ∀ t ∈ Set.Icc 0 T,
      ‖ι (U (ϕ t) - U (careProj Q (careBasisFun φ T_mat) (ϕ t)))‖ ≤
        L_U * ‖ι (ϕ t - careProj Q (careBasisFun φ T_mat) (ϕ t))‖)
    (hL_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift L_H ι (ϕ t)‖ ≤ B_L)
    (hG_bdd : ∀ t ∈ Set.Icc 0 T, ‖graphLift G_H ι (μ t)‖ ≤ B_G)
    (hϕ'_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (ϕ' t)‖ ≤ B_ϕ')
    (hU_bdd : ∀ t ∈ Set.Icc 0 T, ‖ι (U (ϕ t))‖ ≤ B_U)
    (hQ_bdd : BddAbove ((fun t ↦ carePointwiseQuadratureError Q (careBasisFun φ T_mat) ι
      L G L_K G_K E₁ E₁_Q U (ϕ t) (ϕ' t) (μ t)) '' Set.Icc 0 T))
    (hc_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star (c_star' t) (Set.Icc 0 T) t)
    (hc_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star' (c_star'' t) (Set.Icc 0 T) t)
    (hc_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt c_star'' (c_star''' t) (Set.Icc 0 T) t)
    (hc1_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star' t‖ ≤ M_c1)
    (hc2_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star'' t‖ ≤ M_c2)
    (hc3_bdd : ∀ t ∈ Set.Icc 0 T, ‖c_star''' t‖ ≤ M_c3)
    (hr_deriv1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r (r' t) (Set.Icc 0 T) t)
    (hr_deriv2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r' (r'' t) (Set.Icc 0 T) t)
    (hr_deriv3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt r'' (r''' t) (Set.Icc 0 T) t)
    (hr_bdd : ∀ t ∈ Set.Icc 0 T, |r t| ≤ B_r)
    (hr2_bdd : ∀ t ∈ Set.Icc 0 T, |r'' t| ≤ M_r2)
    (hr3_bdd : ∀ t ∈ Set.Icc 0 T, |r''' t| ≤ M_r3)
    (hb_lip : ∀ x y,
      ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x -
        careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ y‖ ≤ L_b * ‖x - y‖)
    (hb_bdd : ∀ x, ‖careSAVDirVec Q (careBasisFun φ T_mat) E₁_Q U C₀ x‖ ≤ B_b) :
    let ψ := careBasisFun φ T_mat
    let b_K := careSAVDirVec Q ψ E₁_Q U C₀
    ∃ C_TK ≥ 0, ∀ {dt : ℝ} {N_t : ℕ} {c₀ : EuclideanSpace ℝ (Fin K)} {r₀ : ℝ},
      0 < dt → dt ≤ careSAVMaxStep L_K G_K B_b → (N_t : ℝ) * dt ≤ T →
      careSAVStateError (c_star 0) c₀ (r 0) r₀ ≤
        C_init * (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
          careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) →
      ∀ n ≤ N_t,
        ‖ι (ϕ ((n : ℝ) * dt) - careReconstruct ψ (careSAVRollout L_K G_K dt b_K c₀ r₀ n).1)‖ +
          |r ((n : ℝ) * dt) - (careSAVRollout L_K G_K dt b_K c₀ r₀ n).2| ≤
          C_TK * (dt ^ 2 + careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' μ T +
            careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁_Q U ϕ ϕ' μ T) := by
  obtain ⟨C_TK, hC_TK_nn, hmain⟩ := careSAV_fully_discrete_error_estimate Q φ hT_mat hQ_K ι L G
    L_H G_H D hcare_D hL_int hG_int L_K G_K hAdm E₁ E₁_Q U C₀ T hT hinj_H hC_P hC_eq hL_U hr_min
    hL_b hC_init hstab_H hstab_L hstab_G heq_norm hϕ_D hϕ'_D hμ_D hϕ'_eq hμ_eq hr_eq hr'_eq
    hc hc' hd hr_lb hr_hat_lb hU_lip hL_bdd hG_bdd hϕ'_bdd hU_bdd hQ_bdd hc_deriv1 hc_deriv2
    hc_deriv3 hc1_bdd hc2_bdd hc3_bdd hr_deriv1 hr_deriv2 hr_deriv3 hr_bdd hr2_bdd hr3_bdd
    Set.univ (fun x _ y _ ↦ hb_lip x y) (fun x _ ↦ hb_bdd x) (fun _ _ ↦ Set.mem_univ _)
  exact ⟨C_TK, hC_TK_nn, fun hdt hdt_max hNt_dt hinit n hn ↦
    hmain hdt hdt_max hNt_dt (fun _ _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _) hinit n hn⟩

end GlobalErrorEstimate

/-! ### 5. Joint Non-Vacuity Witness on Continuous `L²(Ω)` with Two Gaussian Features -/

section JointNonVacuityWitness
open MeasureTheory
open scoped Matrix.Norms.L2Operator

/-- Joint non-vacuity witness for `careSAV_fully_discrete_error_estimate` on the intended continuous
Hilbert space `H = Lp ℝ 2 (volume.restrict Ω)` with `Ω = Metric.closedBall 0 1 ⊆ ℝ¹`, canonical
lift `ι = lpLinearLift (volume.restrict Ω)`, `M = N = K = 2` distinct Euclidean Gaussian features,
distinct interior quadrature nodes, constructive CPQR-orthonormalized CARE basis, admissible
reduced operators `(L_K, G_K) = (I₂, -I₂)`, and a nonzero decaying gradient-flow trajectory in
`D = careSpace φ T_mat` evaluated over 4 steps of size `dt = 1 / 4`. -/
theorem exists_gaussian_L2_careSAV_convergence_witness :
    let Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let μΩ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
    let ι : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 μΩ := lpLinearLift μΩ
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let Q : QuadratureRule (EuclideanSpace ℝ (Fin 1)) 2 :=
      ⟨Fin.cases x₀ (fun _ ↦ x₁), fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      Fin.cases (euclideanGaussianFeature 0 1) (fun _ ↦ euclideanGaussianFeature 0 (1 / 2))
    let L : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) → ℝ) := LinearMap.id
    let G : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) → ℝ) := -LinearMap.id
    let L_H : Lp ℝ 2 μΩ →ₗ[ℝ] Lp ℝ 2 μΩ := LinearMap.id
    let G_H : Lp ℝ 2 μΩ →ₗ[ℝ] Lp ℝ 2 μΩ := -LinearMap.id
    let L_K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let G_K : Matrix (Fin 2) (Fin 2) ℝ := -1
    let E₁ : (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ := fun _ ↦ 0
    let U : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) := fun _ ↦ 0
    ∃ (T_mat Q_K : Matrix (Fin 2) (Fin 2) ℝ)
      (ϕ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ) (c₀ : EuclideanSpace ℝ (Fin 2)) (C_TK : ℝ),
      (∀ q : Fin 2, Q.nodes q ∈ Ω) ∧ Function.Injective Q.nodes ∧
        sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K ∧ Q_K.IsUnitaryCols ∧
        IsNodalSamplingInjective Q φ ι ∧ IsAdmissibleCARESAVOperators L_K G_K ∧
        ι (ϕ 0) ≠ 0 ∧ 0 ≤ C_TK ∧
        let ψ := careBasisFun φ T_mat
        let b_K := careSAVDirVec Q ψ E₁ U 1
        ∀ n : ℕ, n ≤ 4 →
          ‖ι (ϕ ((n : ℝ) * (1 / 4 : ℝ)) -
              careReconstruct ψ (careSAVRollout L_K G_K (1 / 4 : ℝ) b_K c₀ 1 n).1)‖ +
            |(1 : ℝ) - (careSAVRollout L_K G_K (1 / 4 : ℝ) b_K c₀ 1 n).2| ≤
            C_TK * ((1 / 4 : ℝ) ^ 2 +
              careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ (fun t ↦ -ϕ t) ϕ 1 +
              careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁ U
                ϕ (fun t ↦ -ϕ t) ϕ 1) := by
  dsimp only
  set Ω : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  set μΩ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict Ω
  set ι : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] Lp ℝ 2 μΩ := lpLinearLift μΩ
  set x₀ : EuclideanSpace ℝ (Fin 1) := 0
  set x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
  set Q : QuadratureRule (EuclideanSpace ℝ (Fin 1)) 2 :=
    ⟨Fin.cases x₀ (fun _ ↦ x₁), fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
  set φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    Fin.cases (euclideanGaussianFeature 0 1) (fun _ ↦ euclideanGaussianFeature 0 (1 / 2))
  set L : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) → ℝ) := LinearMap.id
  set G : (EuclideanSpace ℝ (Fin 1) → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 1) → ℝ) := -LinearMap.id
  set L_H : Lp ℝ 2 μΩ →ₗ[ℝ] Lp ℝ 2 μΩ := LinearMap.id
  set G_H : Lp ℝ 2 μΩ →ₗ[ℝ] Lp ℝ 2 μΩ := -LinearMap.id
  set L_K : Matrix (Fin 2) (Fin 2) ℝ := 1
  set G_K : Matrix (Fin 2) (Fin 2) ℝ := -1
  set E₁ : (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ := fun _ ↦ 0
  set U : (EuclideanSpace ℝ (Fin 1) → ℝ) → (EuclideanSpace ℝ (Fin 1) → ℝ) := fun _ ↦ 0
  have hx₁_norm : ‖x₁‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]; simp [x₁]
  have hx₀_ball : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    simp [x₀]
  have hx₁_ball : x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    rw [Metric.mem_ball, dist_zero_right, hx₁_norm]; norm_num
  have hQ0 : Q.nodes 0 = x₀ := rfl
  have hQ1 : Q.nodes 1 = x₁ := rfl
  have hnodes_mem : ∀ q : Fin 2, Q.nodes q ∈ Ω :=
    Fin.forall_fin_two.mpr
      ⟨Metric.ball_subset_closedBall hx₀_ball, Metric.ball_subset_closedBall hx₁_ball⟩
  have hnodes_inj : Function.Injective Q.nodes := by
    refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨fun _ ↦ rfl, fun h ↦ ?_⟩,
      Fin.forall_fin_two.mpr ⟨fun h ↦ ?_, fun _ ↦ rfl⟩⟩
    · rw [hQ0, hQ1] at h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [x₀, x₁] at h0
    · rw [hQ1, hQ0] at h
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [x₀, x₁] at h0
  set α₀ : ℝ := Real.exp (-1 / 8)
  set α₁ : ℝ := Real.exp (-1 / 2)
  have hα₁_lt_α₀ : α₁ < α₀ := Real.exp_lt_exp.mpr (by norm_num)
  have hα_sub_ne : α₁ - α₀ ≠ 0 := sub_ne_zero.mpr hα₁_lt_α₀.ne
  have hφ0_x₀ : φ 0 x₀ = 1 := euclideanGaussianFeature_self 0 one_ne_zero
  have hφ1_x₀ : φ 1 x₀ = 1 := euclideanGaussianFeature_self 0 (by norm_num)
  have hφ0_x₁ : φ 0 x₁ = α₀ := by
    change Real.exp (-‖x₁ - 0‖ ^ 2 / (2 * 1 ^ 2)) = Real.exp (-1 / 8)
    rw [sub_zero, hx₁_norm]; congr 1; norm_num
  have hφ1_x₁ : φ 1 x₁ = α₁ := by
    change Real.exp (-‖x₁ - 0‖ ^ 2 / (2 * (1 / 2) ^ 2)) = Real.exp (-1 / 2)
    rw [sub_zero, hx₁_norm]; congr 1; norm_num
  set A : Matrix (Fin 2) (Fin 2) ℝ := weightedFeatureMatrix Q φ
  have hA00 : A 0 0 = 1 := by
    dsimp only [A]; rw [weightedFeatureMatrix_apply, hQ0]
    dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ0_x₀]
  have hA01 : A 0 1 = 1 := by
    dsimp only [A]; rw [weightedFeatureMatrix_apply, hQ0]
    dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ1_x₀]
  have hA10 : A 1 0 = α₀ := by
    dsimp only [A]; rw [weightedFeatureMatrix_apply, hQ1]
    dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ0_x₁]
  have hA11 : A 1 1 = α₁ := by
    dsimp only [A]; rw [weightedFeatureMatrix_apply, hQ1]
    dsimp [Q]; rw [Real.sqrt_one, one_mul, hφ1_x₁]
  have hA_det : A.det ≠ 0 := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10, hA11]; linarith [hα₁_lt_α₀]
  have hinj_H : IsNodalSamplingInjective Q φ ι := by
    rw [isNodalSamplingInjective_def]
    intro v hv hq
    rw [Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨c, rfl⟩
    rw [← norm_weightedEvalVec, norm_eq_zero] at hq
    have hq0 := congrFun (congrArg WithLp.ofLp hq) 0
    have hq1 := congrFun (congrArg WithLp.ofLp hq) 1
    rw [weightedEvalVec_apply, hQ0] at hq0
    rw [weightedEvalVec_apply, hQ1] at hq1
    simp only [PiLp.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two,
      hφ0_x₀, hφ1_x₀, hφ0_x₁, hφ1_x₁, Q, Real.sqrt_one, one_mul] at hq0 hq1
    have hc1 : c 1 = -c 0 := by linarith
    have hc0 : c 0 = 0 := by
      have hmul : c 0 * (α₁ - α₀) = 0 := by linear_combination -hq1 + α₁ * hq0
      exact (mul_eq_zero.mp hmul).resolve_right hα_sub_ne
    have hfun : ∑ i : Fin 2, c i • φ i = 0 := by
      rw [Fin.sum_univ_two, hc0, show c 1 = 0 by linarith, zero_smul, zero_smul, add_zero]
    rw [hfun, map_zero, norm_zero]
  obtain ⟨P, Q_K, R, hcpqr⟩ := exists_cpqr (le_refl 2) A
  have hthin := (isThinCPQR_def A P Q_K R).mp hcpqr.1
  have hQ_K : Q_K.IsUnitaryCols := hthin.1
  have hAP : A * P.permMatrix ℝ = Q_K * R := hthin.2.2.2.2
  have hP_det : (P.permMatrix ℝ).det ≠ 0 := by
    have hmul : P.permMatrix ℝ * P⁻¹.permMatrix ℝ = 1 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single (P i)]
      · simp [Equiv.Perm.permMatrix, Matrix.one_apply]
      · intro k _ hk
        simp [Equiv.Perm.permMatrix, hk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    intro h0
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at hdet
    exact zero_ne_one hdet
  have hR_unit : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hRdet
    have hdet_eq : (A * P.permMatrix ℝ).det = (Q_K * R).det := congrArg Matrix.det hAP
    rw [Matrix.det_mul, Matrix.det_mul, hRdet, mul_zero] at hdet_eq
    exact mul_ne_zero hA_det hP_det hdet_eq
  set T_mat : Matrix (Fin 2) (Fin 2) ℝ := P.permMatrix ℝ * R⁻¹
  have hT_mat : sqrtWeightMatrix Q * featureMatrix Q φ * T_mat = Q_K := by
    rw [← weightedFeatureMatrix_def]
    change A * (P.permMatrix ℝ * R⁻¹) = Q_K
    rw [← Matrix.mul_assoc, hAP, Matrix.mul_assoc, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det R).mp hR_unit), Matrix.mul_one]
  set ψ := careBasisFun φ T_mat
  have hψ : IsQuadOrthonormal Q ψ :=
    isQuadOrthonormal_careBasisFun_of_sqrtWeight_mul_eq Q φ hT_mat hQ_K
  set D : Submodule ℝ (EuclideanSpace ℝ (Fin 1) → ℝ) := careSpace φ T_mat
  have hproj_D : ∀ w ∈ D, careProj Q ψ w = w := fun w hw ↦
    careProj_eq_self_of_mem_span hψ (by rwa [← careSpace_def])
  have hAdm : IsAdmissibleCARESAVOperators L_K G_K := by
    rw [isAdmissibleCARESAVOperators_iff]
    refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun z ↦ ?_⟩,
      fun z ↦ ?_⟩
    · simp only [L_K, star_trivial, Matrix.one_mulVec, dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i)
    · simp only [G_K, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct, Pi.neg_apply, mul_neg,
        Finset.sum_neg_distrib]
      exact neg_nonpos.mpr (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (z i))
  set c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set v₀ : EuclideanSpace ℝ (Fin 1) → ℝ := careReconstruct ψ c₀
  have hv₀_D : v₀ ∈ D := by
    dsimp only [D]; rw [careSpace_def]; exact careReconstruct_mem_span ψ c₀
  have hc₀_eq : careCoeffVec Q ψ v₀ = c₀ := careCoeffVec_careReconstruct hψ c₀
  set ϕ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ Real.exp (-t) • v₀
  set ϕ' : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun t ↦ -ϕ t
  set c_star : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.exp (-t) • c₀
  have hv₀_cont : Continuous v₀ := by
    have hψ_cont : ∀ k : Fin 2, Continuous (ψ k) := fun k ↦ by
      have heq : ψ k = fun y ↦ φ 0 y * T_mat 0 k + φ 1 y * T_mat 1 k := by
        ext y; dsimp only [ψ]; rw [careBasisFun_apply, Fin.sum_univ_two]
      rw [heq]
      exact ((continuous_euclideanGaussianFeature 0 1).mul continuous_const).add
        ((continuous_euclideanGaussianFeature 0 (1 / 2)).mul continuous_const)
    have hv_eq : v₀ = fun y ↦ c₀.ofLp 0 * ψ 0 y + c₀.ofLp 1 * ψ 1 y := by
      ext y; dsimp only [v₀]; rw [careReconstruct_apply, Fin.sum_univ_two]
    rw [hv_eq]
    exact (continuous_const.mul (hψ_cont 0)).add (continuous_const.mul (hψ_cont 1))
  have hΩ_compact : IsCompact Ω := isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
  have : IsFiniteMeasure μΩ := ⟨by
    change volume.restrict Ω Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hΩ_compact.measure_lt_top⟩
  obtain ⟨C_v, hC_v⟩ := hΩ_compact.exists_bound_of_continuousOn hv₀_cont.continuousOn
  have hv₀_memLp : MemLp v₀ 2 μΩ :=
    MemLp.of_bound hv₀_cont.aestronglyMeasurable C_v
      ((ae_restrict_iff' measurableSet_closedBall).mpr (Filter.Eventually.of_forall hC_v))
  have hι_v₀_ne : ι (ϕ 0) ≠ 0 := by
    have hϕ0 : ϕ 0 = v₀ := by simp [ϕ]
    rw [hϕ0]
    intro hzero
    have hae : v₀ =ᵐ[μΩ] 0 :=
      (coeFn_lpLinearLift μΩ hv₀_memLp).symm.trans (by rw [hzero]; exact Lp.coeFn_zero ℝ 2 μΩ)
    have hball_zero : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, v₀ y = 0 := fun y hy ↦ by
      by_contra hne
      have hopen : IsOpen (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ {z | v₀ z ≠ 0}) :=
        Metric.isOpen_ball.inter (isOpen_ne_fun hv₀_cont continuous_const)
      have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ {z | v₀ z ≠ 0}) :=
        hopen.measure_pos volume ⟨y, hy, hne⟩
      have hsub_ae : (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ∩ {z | v₀ z ≠ 0}) ⊆
          Ω ∩ {z | v₀ z ≠ 0} :=
        Set.inter_subset_inter_left _ Metric.ball_subset_closedBall
      have hmeas_zero : volume (Ω ∩ {z | v₀ z ≠ 0}) = 0 := by
        change ∀ᵐ z ∂μΩ, v₀ z = 0 at hae
        rw [MeasureTheory.ae_iff, Measure.restrict_apply' measurableSet_closedBall] at hae
        simpa [Set.inter_comm] using hae
      exact hpos.ne' (measure_mono_null hsub_ae hmeas_zero)
    have hq_zero : quadNorm Q v₀ = 0 := by
      rw [← norm_weightedEvalVec, norm_eq_zero]
      refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
      · rw [weightedEvalVec_apply, hQ0]; simp [hball_zero x₀ hx₀_ball]
      · rw [weightedEvalVec_apply, hQ1]; simp [hball_zero x₁ hx₁_ball]
    have hc₀_zero : ‖c₀‖ = 0 := by rw [← quadNorm_careReconstruct hψ c₀]; exact hq_zero
    have h0 := congrFun (congrArg WithLp.ofLp (norm_eq_zero.mp hc₀_zero)) 0
    simp [c₀] at h0
  have hspan_sub : Submodule.span ℝ (Set.range ψ) ≤ Submodule.span ℝ (Set.range φ) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have heq : ψ k = ∑ j : Fin 2, T_mat j k • φ j := by
      ext y; simp [ψ, careBasisFun_apply, mul_comm]
    rw [heq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hL_mat : careReducedOpMatrix Q ψ L = L_K := by
    ext i j
    rw [careReducedOpMatrix_apply]
    change quadInner Q (ψ j) (ψ i) = L_K i j
    rw [(isQuadOrthonormal_def Q ψ).mp hψ i j]
    simp [L_K, Matrix.one_apply]
  have hG_mat : careReducedOpMatrix Q ψ G = G_K := by
    ext i j
    rw [careReducedOpMatrix_apply]
    change quadInner Q (-ψ j) (ψ i) = G_K i j
    rw [quadInner_neg_left, (isQuadOrthonormal_def Q ψ).mp hψ i j]
    simp [G_K, Matrix.one_apply]
  have hexp_le_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.exp (-t) ≤ 1 := fun t ht ↦
    Real.exp_le_one_iff.mpr (by linarith [ht.1])
  have hderiv_c : ∀ t : ℝ, HasDerivAt c_star (-c_star t) t := fun t ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (-Real.exp (-t)) t := by
      have hcomp : HasDerivAt (fun τ : ℝ ↦ Real.exp (-τ)) (Real.exp (-t) * -1) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      rwa [mul_neg_one] at hcomp
    simpa [c_star, neg_smul] using h1.smul_const c₀
  have hderiv_neg_c : ∀ t : ℝ, HasDerivAt (fun τ ↦ -c_star τ) (c_star t) t := fun t ↦ by
    have h : HasDerivAt (fun τ ↦ -c_star τ) (-(-c_star t)) t := (hderiv_c t).neg
    rwa [neg_neg] at h
  have hQ_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      carePointwiseQuadratureError Q ψ ι L G L_K G_K E₁ E₁ U (ϕ t) (ϕ' t) (ϕ t) = 0 := by
    intro t _
    have hϕ_mem : ϕ t ∈ D := D.smul_mem _ hv₀_D
    rw [carePointwiseQuadratureError_def, hproj_D _ hϕ_mem, sub_self, map_zero, map_zero,
      hL_mat, hG_mat, sub_self, sub_self]
    simp [quadProjDefect_def, U, E₁, careCoeffVec_zero, careReconstruct_zero, quadInner_zero_left]
  obtain ⟨C_TK, hC_TK_nn, hbound⟩ := careSAV_fully_discrete_error_estimate Q φ hT_mat hQ_K
    ι L G L_H G_H D le_rfl (fun _ _ ↦ rfl) (fun v _ ↦ map_neg ι v) L_K G_K hAdm E₁ E₁ U 1 1
    zero_le_one hinj_H
    (C_P := 1) (C_eq := samplingLift Q φ ι) (L_U := 0) (r_min := 1)
    (B_L := 2 * ‖ι v₀‖) (B_G := 2 * ‖ι v₀‖) (B_ϕ' := ‖ι v₀‖) (B_U := 0)
    (L_b := 0) (B_b := 0) (B_r := 1) (M_c1 := ‖c₀‖) (M_c2 := ‖c₀‖) (M_c3 := ‖c₀‖)
    (M_r2 := 0) (M_r3 := 0) (C_init := 0)
    zero_le_one (samplingLift_nonneg Q φ ι) le_rfl zero_lt_one le_rfl le_rfl
    (fun w hw ↦ by rw [hproj_D w hw, one_mul])
    (fun w hw ↦ by rw [hproj_D w hw, one_mul])
    (fun w hw ↦ by rw [hproj_D w hw, one_mul])
    (fun _ hv_K ↦ norm_map_le_samplingLift_mul_quadNorm Q φ ι hinj_H (hspan_sub hv_K))
    (ϕ := ϕ) (ϕ' := ϕ') (μ := ϕ)
    (c_star := c_star) (c_star' := fun t ↦ -c_star t) (c_star'' := c_star)
    (c_star''' := fun t ↦ -c_star t) (d_star := c_star)
    (r := fun _ ↦ 1) (r' := fun _ ↦ 0) (r'' := fun _ ↦ 0) (r''' := fun _ ↦ 0)
    (fun t _ ↦ D.smul_mem _ hv₀_D)
    (fun t _ ↦ D.neg_mem (D.smul_mem _ hv₀_D))
    (fun t _ ↦ D.smul_mem _ hv₀_D)
    (fun _ _ ↦ rfl)
    (fun t _ ↦ by simp [L, U])
    (fun _ _ ↦ by simp [savScalar_def, E₁])
    (fun _ _ ↦ by simp [U])
    (fun t _ ↦ by
      change Real.exp (-t) • c₀ = careCoeffVec Q ψ (Real.exp (-t) • v₀)
      rw [careCoeffVec_smul, hc₀_eq])
    (fun t _ ↦ by
      have hneg : ϕ' t = (-Real.exp (-t)) • v₀ := by ext y; simp [ϕ', ϕ]
      change -c_star t = careCoeffVec Q ψ (ϕ' t)
      rw [hneg, careCoeffVec_smul, hc₀_eq, neg_smul])
    (fun t _ ↦ by
      change Real.exp (-t) • c₀ = careCoeffVec Q ψ (Real.exp (-t) • v₀)
      rw [careCoeffVec_smul, hc₀_eq])
    (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp [careProjectedScalar_def, E₁])
    (fun _ _ ↦ by simp [U])
    (fun t ht ↦ by
      rw [norm_graphLift, graphNorm_def]
      change ‖ι (Real.exp (-t) • v₀)‖ + ‖ι (Real.exp (-t) • v₀)‖ ≤ 2 * ‖ι v₀‖
      rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hexp_le_one t ht, norm_nonneg (ι v₀)])
    (fun t ht ↦ by
      rw [norm_graphLift, graphNorm_def]
      change ‖ι (Real.exp (-t) • v₀)‖ + ‖-ι (Real.exp (-t) • v₀)‖ ≤ 2 * ‖ι v₀‖
      rw [norm_neg, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hexp_le_one t ht, norm_nonneg (ι v₀)])
    (fun t ht ↦ by
      change ‖ι (-(Real.exp (-t) • v₀))‖ ≤ ‖ι v₀‖
      rw [map_neg, norm_neg, map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hexp_le_one t ht, norm_nonneg (ι v₀)])
    (fun _ _ ↦ by simp [U])
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact (hQ_zero t ht).le⟩
    (fun t _ ↦ (hderiv_c t).hasDerivWithinAt)
    (fun t _ ↦ (hderiv_neg_c t).hasDerivWithinAt)
    (fun t _ ↦ (hderiv_c t).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [norm_neg]; dsimp only [c_star]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hexp_le_one t ht, norm_nonneg c₀])
    (fun t ht ↦ by
      dsimp only [c_star]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hexp_le_one t ht, norm_nonneg c₀])
    (fun t ht ↦ by
      rw [norm_neg]; dsimp only [c_star]
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [hexp_le_one t ht, norm_nonneg c₀])
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ hasDerivWithinAt_const _ _ _)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
    (fun _ _ ↦ by norm_num)
    Set.univ
    (fun _ _ _ _ ↦ by simp [careSAVDirVec_def, careNonlinearVec_def, U, careCoeffVec_zero])
    (fun _ _ ↦ by simp [careSAVDirVec_def, careNonlinearVec_def, U, careCoeffVec_zero])
    (fun _ _ ↦ Set.mem_univ _)
  have h1_opNorm : ‖L_K‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x‖ ≤ 1 * ‖x‖
    rw [Matrix.toLpLin_one, LinearMap.id_apply, one_mul]
  have hdt_max : (1 / 4 : ℝ) ≤ careSAVMaxStep L_K G_K 0 := by
    rw [careSAVMaxStep_def]
    have hG_opNorm : ‖G_K‖ ≤ 1 := by
      rw [show G_K = -L_K from rfl, norm_neg]; exact h1_opNorm
    have hden_le : 1 + ‖G_K‖ * ‖L_K‖ + (1 / 2 : ℝ) * ‖G_K‖ * 0 ^ 2 ≤ 4 := by
      nlinarith [norm_nonneg G_K, norm_nonneg L_K]
    have hden_pos : 0 < 1 + ‖G_K‖ * ‖L_K‖ + (1 / 2 : ℝ) * ‖G_K‖ * 0 ^ 2 := by
      have := norm_nonneg G_K; have := norm_nonneg L_K; positivity
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hden_pos hden_le
  have hinit : careSAVStateError (c_star 0) c₀ 1 1 ≤
      0 * (careTrajectoryApproxError Q Q_K φ ι L_H G_H ϕ ϕ' ϕ 1 +
        careQuadratureConsistencyError Q ψ ι L G L_K G_K E₁ E₁ U ϕ ϕ' ϕ 1) := by
    simp [c_star]
  refine ⟨T_mat, Q_K, ϕ, c₀, C_TK, hnodes_mem, hnodes_inj, hT_mat, hQ_K, hinj_H, hAdm,
    hι_v₀_ne, hC_TK_nn, fun n hn ↦ hbound (dt := 1 / 4) (N_t := 4) (c₀ := c₀) (r₀ := 1)
      (by norm_num) hdt_max (by norm_num) (fun _ _ _ ↦ Set.mem_univ _)
      (fun _ _ ↦ Set.mem_univ _) hinit n hn⟩

end JointNonVacuityWitness

end Papers.arxiv_2608_25300

