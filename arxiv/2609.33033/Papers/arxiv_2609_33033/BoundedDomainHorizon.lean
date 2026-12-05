module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "Formalization of the Galerkin
   Construction for the Two-Dimensional Navier--Stokes Equations in Lean", arXiv:2609.33033,
   https://arxiv.org/abs/2609.33033. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_33033.BoundedDomainGalerkin

/-!
# Diagonal Subsequence Extraction Across Integer Horizons on Bounded Open Domains

This module formalizes in Lean with standard Lean axioms the uniform dual time-derivative $L^2$
bounds and diagonal subsequence extraction across all integer time horizons $[0, N]$ for the
unforced spectral Galerkin approximations on a bounded open planar domain $\Omega \subset Q^\circ$.

## Main declarations

- `Papers.arxiv_2609_33033.openDomainLiftTraj` and
  `Papers.arxiv_2609_33033.openDomainVelTraj`: $V_\Omega$-lifted and $H_\Omega$-valued Galerkin
  trajectories on $[0, N]$, with continuity, $L^2$ measurability, and uniform $L^2(0, N; V_\Omega)$
  bounds.
- `Papers.arxiv_2609_33033.HorizonSubseqProp` and
  `Papers.arxiv_2609_33033.exists_diagonal_horizon_subseq`: existence of a single strictly
  increasing diagonal subsequence $(m_k)_{k \in \mathbb{N}}$ such that on every integer horizon
  $[0, N]$, the Galerkin velocities converge strongly in $L^2(0, N; H_\Omega)$, the lifted paths
  converge weakly in $L^2(0, N; V_\Omega)$, and every fixed finite spectral projection converges
  uniformly on $[0, N]$.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 8 lines 1902--1925):
  uniform energy/dual bounds and diagonal extraction for Theorem 2.1 (`thm:open-domain-global`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_33033

/-! ### 1. Lifted and Velocity Galerkin Trajectories on $[0, N]$ -/

/-- Continuity of `openDomainGalerkinSol Ω a b u₀ m N` on $[0, N]$. -/
theorem continuousOn_openDomainGalerkinSol
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    ContinuousOn (openDomainGalerkinSol Ω a b u₀ m N) (Icc (0 : ℝ) (N : ℝ)) :=
  ((isVariationalSolution_iff _ _ _ _ _ _).mp
    (isVariationalSolution_openDomainGalerkinSol Ω a b u₀ m N)).1

/-- Lifted energy-space trajectory $E_{\Omega, m} U_m^N : \mathbb{R} \to V_\Omega$. -/
noncomputable def openDomainLiftTraj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    openDomainEnergySpace Ω a b :=
  openDomainGalerkinLift Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)

/-- Evaluation of `openDomainLiftTraj`. -/
@[simp, grind =]
theorem openDomainLiftTraj_apply
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    openDomainLiftTraj Ω a b u₀ m N t =
      openDomainGalerkinLift Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t) := by rfl

/-- Velocity-space trajectory $U_m^N : \mathbb{R} \to H_\Omega$ viewed in $H_\Omega$. -/
noncomputable def openDomainVelTraj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    openDomainVelocitySpace Ω a b :=
  (openDomainGalerkinSol Ω a b u₀ m N t : openDomainVelocitySpace Ω a b)

/-- Evaluation of `openDomainVelTraj`. -/
@[simp, grind =]
theorem openDomainVelTraj_apply
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    openDomainVelTraj Ω a b u₀ m N t =
      (openDomainGalerkinSol Ω a b u₀ m N t : openDomainVelocitySpace Ω a b) := by rfl

/-- The lifted Galerkin trajectory lies in $L^2([0, N]; V_\Omega)$. -/
theorem memLp_openDomainLiftTraj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    MemLp (openDomainLiftTraj Ω a b u₀ m N) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
  memLp_Icc_of_continuousOn
    ((openDomainGalerkinLift Ω a b m).continuous.comp_continuousOn
      (continuousOn_openDomainGalerkinSol Ω a b u₀ m N)) 2

/-- The velocity Galerkin trajectory lies in $L^2([0, N]; H_\Omega)$. -/
theorem memLp_openDomainVelTraj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    MemLp (openDomainVelTraj Ω a b u₀ m N) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
  memLp_Icc_of_continuousOn
    (continuous_subtype_val.comp_continuousOn
      (continuousOn_openDomainGalerkinSol Ω a b u₀ m N)) 2

/-- Compatibility $J_\Omega(E_{\Omega, m} U_m^N(t)) = U_m^N(t)$ in $H_\Omega$. -/
theorem openDomainVelocityProj_openDomainLiftTraj
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    openDomainVelocityProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t) =
      openDomainVelTraj Ω a b u₀ m N t := by
  rw [openDomainLiftTraj_apply, openDomainVelTraj_apply]
  exact openDomainVelocityProj_openDomainGalerkinLift Ω a b m _

/-- Uniform $L^2([0, N]; V_\Omega)$ energy bound
$\|E_{\Omega, m} U_m^N\|_{L^2([0, N]; V_\Omega)} \le \sqrt{N \|u_0\|^2 + \|u_0\|^2}$. -/
theorem norm_openDomainLiftTraj_toLp_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    ‖(memLp_openDomainLiftTraj Ω a b u₀ m N).toLp (openDomainLiftTraj Ω a b u₀ m N)‖ ≤
      Real.sqrt ((N : ℝ) * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let hmem := memLp_openDomainLiftTraj Ω a b u₀ m N
  let vLp : Lp (openDomainEnergySpace Ω a b) 2 μ :=
    hmem.toLp (openDomainLiftTraj Ω a b u₀ m N)
  have hnorm_vLp : ‖vLp‖ ^ 2 = ∫ t, ⟪vLp t, vLp t⟫_ℝ ∂μ := by
    rw [← real_inner_self_eq_norm_sq vLp, L2.inner_def]
  have hae : (fun t ↦ ⟪vLp t, vLp t⟫_ℝ) =ᵐ[μ]
      fun t ↦ ‖openDomainVelTraj Ω a b u₀ m N t‖ ^ 2 +
        ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ ^ 2 := by
    filter_upwards [hmem.coeFn_toLp] with t hvt
    have hvt' : vLp t = openDomainLiftTraj Ω a b u₀ m N t := hvt
    rw [hvt', real_inner_self_eq_norm_sq, norm_openDomainEnergySpace_sq,
      openDomainVelocityProj_openDomainLiftTraj]
  have hint1 : IntegrableOn (fun t ↦ ‖openDomainVelTraj Ω a b u₀ m N t‖ ^ 2)
      (Icc (0 : ℝ) (N : ℝ)) :=
    ((continuous_subtype_val.comp_continuousOn
      (continuousOn_openDomainGalerkinSol Ω a b u₀ m N)).norm.pow 2).integrableOn_Icc
  have hint2 : IntegrableOn
      (fun t ↦ ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ ^ 2)
      (Icc (0 : ℝ) (N : ℝ)) :=
    (((openDomainGradProj Ω a b).continuous.comp_continuousOn
      ((openDomainGalerkinLift Ω a b m).continuous.comp_continuousOn
        (continuousOn_openDomainGalerkinSol Ω a b u₀ m N))).norm.pow 2).integrableOn_Icc
  have h1 : (∫ t in Icc (0 : ℝ) (N : ℝ), ‖openDomainVelTraj Ω a b u₀ m N t‖ ^ 2) ≤
      (N : ℝ) * ‖u₀‖ ^ 2 := by
    calc
      (∫ t in Icc (0 : ℝ) (N : ℝ), ‖openDomainVelTraj Ω a b u₀ m N t‖ ^ 2)
        ≤ ∫ _ in Icc (0 : ℝ) (N : ℝ), ‖u₀‖ ^ 2 := by
          refine setIntegral_mono_on hint1
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun t ht ↦ ?_
          have hn : ‖openDomainVelTraj Ω a b u₀ m N t‖ ≤ ‖u₀‖ := by
            rw [openDomainVelTraj_apply]
            exact norm_openDomainGalerkinSol_le Ω a b u₀ m N ht
          nlinarith [norm_nonneg (openDomainVelTraj Ω a b u₀ m N t)]
      _ = (N : ℝ) * ‖u₀‖ ^ 2 := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (Nat.cast_nonneg N), sub_zero,
            smul_eq_mul]
  have h2 := integral_norm_grad_openDomainGalerkinSol_le Ω a b u₀ m N
  have hsq : ‖vLp‖ ^ 2 ≤ (N : ℝ) * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2 := by
    rw [hnorm_vLp, integral_congr_ae hae]
    change (∫ t in Icc (0 : ℝ) (N : ℝ),
        ‖openDomainVelTraj Ω a b u₀ m N t‖ ^ 2 +
          ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ ^ 2) ≤
      (N : ℝ) * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2
    rw [integral_add hint1 hint2]
    simpa only [openDomainLiftTraj_apply] using add_le_add h1 h2
  exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; exact hsq) (Real.sqrt_nonneg _)

/-! ### 2. Dual Derivative $L^2$ Bounds and Diagonal Subsequence Extraction -/

private noncomputable def openDomainDualDeriv
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    StrongDual ℝ (openDomainEnergySpace Ω a b) :=
  variationalDualDeriv
    (openDomainGalerkinDiffusionForm Ω a b m)
    (openDomainGalerkinConvectionForm Ω a b m)
    0 (openDomainGalerkinTestProj Ω a b m)
    (openDomainGalerkinSol Ω a b u₀ m N) t

private lemma norm_openDomainDualDeriv_sq_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    ‖openDomainDualDeriv Ω a b u₀ m N t‖ ^ 2 ≤
      2 * (1 + boxConvectionConst * boxLadyzhenskayaConst *
        Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖u₀‖) ^ 2 *
        ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ ^ 2 := by
  let U := openDomainGalerkinSol Ω a b u₀ m N
  let v := openDomainLiftTraj Ω a b u₀ m N t
  let c_B : ℝ := boxConvectionConst * boxLadyzhenskayaConst *
    Real.sqrt (1 + boxPoincareConst a b ^ 2)
  have hc_B : 0 ≤ c_B :=
    mul_nonneg (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg)
      (Real.sqrt_nonneg _)
  have hv_le : ‖v‖ ≤ Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖openDomainGradProj Ω a b v‖ := by
    have hnorm_v : ‖openDomainToBoxEnergy Ω a b v‖ = ‖v‖ := by
      change ‖(openDomainToBoxEnergy Ω a b v : BoxL2Graph a b)‖ = ‖(v : BoxL2Graph a b)‖
      rw [coe_openDomainToBoxEnergy]
    have hgrad_v :
        boxGradProj a b (openDomainToBoxEnergy Ω a b v) = openDomainGradProj Ω a b v := by
      rw [boxGradProj_apply, coe_openDomainToBoxEnergy, openDomainGradProj_apply]
    have hp := norm_boxEnergySpace_le_poincare a b (openDomainToBoxEnergy Ω a b v)
    rwa [hnorm_v, hgrad_v] at hp
  have hJu_eq : openDomainVelocityProj Ω a b v = openDomainVelTraj Ω a b u₀ m N t :=
    openDomainVelocityProj_openDomainLiftTraj Ω a b u₀ m N t
  have hh_le : ‖openDomainVelTraj Ω a b u₀ m N t‖ ≤ ‖u₀‖ := by
    rw [openDomainVelTraj_apply]
    exact norm_openDomainGalerkinSol_le Ω a b u₀ m N ht
  have ha : ∀ φ : openDomainEnergySpace Ω a b,
      |openDomainGalerkinDiffusionForm Ω a b m (U t) (openDomainGalerkinTestProj Ω a b m φ)| ≤
        1 * ‖openDomainGradProj Ω a b v‖ * ‖φ‖ := fun φ ↦ by
    rw [openDomainGalerkinDiffusionForm_apply, openDomainDiffusionForm_apply]
    let φ_m := openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)
    have h1 : |⟪openDomainGradProj Ω a b v, openDomainGradProj Ω a b φ_m⟫_ℝ| ≤
        ‖openDomainGradProj Ω a b v‖ * ‖openDomainGradProj Ω a b φ_m‖ :=
      abs_real_inner_le_norm _ _
    have hgrad_eq : boxGradProj a b (openDomainToBoxEnergy Ω a b φ_m) =
        openDomainGradProj Ω a b φ_m := by
      rw [boxGradProj_apply, coe_openDomainToBoxEnergy, openDomainGradProj_apply]
    have hnorm_eq : ‖openDomainToBoxEnergy Ω a b φ_m‖ = ‖φ_m‖ := by
      change ‖(openDomainToBoxEnergy Ω a b φ_m : BoxL2Graph a b)‖ = ‖(φ_m : BoxL2Graph a b)‖
      rw [coe_openDomainToBoxEnergy]
    have h2 : ‖openDomainGradProj Ω a b φ_m‖ ≤ ‖φ‖ := by
      have hb' := norm_boxGradProj_apply_le a b (openDomainToBoxEnergy Ω a b φ_m)
      rw [hgrad_eq, hnorm_eq] at hb'
      exact hb'.trans (norm_openDomainGalerkinLift_testProj_le Ω a b m φ)
    have h3 : ‖openDomainGradProj Ω a b v‖ * ‖openDomainGradProj Ω a b φ_m‖ ≤
        1 * ‖openDomainGradProj Ω a b v‖ * ‖φ‖ := by
      rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    exact h1.trans h3
  have hb : ∀ φ : openDomainEnergySpace Ω a b,
      |openDomainGalerkinConvectionForm Ω a b m (U t) (U t)
          (openDomainGalerkinTestProj Ω a b m φ)| ≤
        c_B * ‖openDomainVelTraj Ω a b u₀ m N t‖ *
          ‖openDomainGradProj Ω a b v‖ * ‖φ‖ := fun φ ↦ by
    rw [openDomainGalerkinConvectionForm_apply]
    let φ_m := openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)
    have h1 : |openDomainConvectionForm Ω a b v v φ_m| ≤
        ‖openDomainConvectionForm Ω a b v v‖ * ‖φ_m‖ :=
      (openDomainConvectionForm Ω a b v v).le_opNorm φ_m
    have h2 : ‖openDomainConvectionForm Ω a b v v‖ * ‖φ_m‖ ≤
        (boxConvectionConst * boxLadyzhenskayaConst *
          ‖openDomainVelocityProj Ω a b v‖ * ‖v‖) * ‖φ‖ :=
      mul_le_mul (norm_openDomainConvectionForm_diag_le Ω a b v)
        (norm_openDomainGalerkinLift_testProj_le Ω a b m φ) (norm_nonneg _)
        (mul_nonneg (mul_nonneg (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg)
          (norm_nonneg _)) (norm_nonneg _))
    have h3 : (boxConvectionConst * boxLadyzhenskayaConst *
          ‖openDomainVelocityProj Ω a b v‖ * ‖v‖) * ‖φ‖ ≤
        c_B * ‖openDomainVelTraj Ω a b u₀ m N t‖ *
          ‖openDomainGradProj Ω a b v‖ * ‖φ‖ := by
      rw [hJu_eq]
      have h3' : (boxConvectionConst * boxLadyzhenskayaConst *
            ‖openDomainVelTraj Ω a b u₀ m N t‖ * ‖v‖) * ‖φ‖ ≤
          (boxConvectionConst * boxLadyzhenskayaConst *
            ‖openDomainVelTraj Ω a b u₀ m N t‖ *
            (Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖openDomainGradProj Ω a b v‖)) * ‖φ‖ := by
        gcongr; exact mul_nonneg (mul_nonneg boxConvectionConst_pos.le boxLadyzhenskayaConst_nonneg)
          (norm_nonneg _)
      exact h3'.trans_eq (by dsimp [c_B]; ring)
    exact (h1.trans h2).trans h3
  have hraw := norm_variationalDualDeriv_sq_le
    (a := openDomainGalerkinDiffusionForm Ω a b m)
    (b := openDomainGalerkinConvectionForm Ω a b m)
    (ℱ := (0 : ℝ → StrongDual ℝ (openDomainGalerkinSpace Ω a b m)))
    (Q := openDomainGalerkinTestProj Ω a b m)
    (u := U) (t := t)
    zero_le_one hc_B (norm_nonneg _) (norm_nonneg (openDomainGradProj Ω a b v)) le_rfl
    ha hb (fun φ ↦ by change |(0 : ℝ)| ≤ 0 * ‖φ‖; simp) hh_le
  change ‖openDomainDualDeriv Ω a b u₀ m N t‖ ^ 2 ≤
      2 * (1 + c_B * ‖u₀‖) ^ 2 * ‖openDomainGradProj Ω a b v‖ ^ 2 + 2 * 0 ^ 2 at hraw
  linarith

private noncomputable def precompStrongDual
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : StrongDual ℝ F →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦ ψ.comp L
      map_add' := fun _ _ ↦ by ext x; rfl
      map_smul' := fun _ _ ↦ by ext x; rfl }
    ‖L‖
    fun ψ ↦ (ContinuousLinearMap.opNorm_comp_le ψ L).trans_eq (mul_comm _ _)

private lemma openDomainDualDeriv_eq_precomp
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) (t : ℝ) :
    openDomainDualDeriv Ω a b u₀ m N t =
      precompStrongDual ((openDomainGalerkinLift Ω a b m).comp (openDomainGalerkinTestProj Ω a b m))
        (-(openDomainDiffusionForm Ω a b (openDomainLiftTraj Ω a b u₀ m N t)) -
          openDomainConvectionForm Ω a b
            (openDomainLiftTraj Ω a b u₀ m N t) (openDomainLiftTraj Ω a b u₀ m N t)) := by
  ext φ
  rw [openDomainDualDeriv, variationalDualDeriv_apply]
  change -openDomainGalerkinDiffusionForm Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)
        (openDomainGalerkinTestProj Ω a b m φ) -
      openDomainGalerkinConvectionForm Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)
        (openDomainGalerkinSol Ω a b u₀ m N t) (openDomainGalerkinTestProj Ω a b m φ) + 0 =
    -(openDomainDiffusionForm Ω a b (openDomainLiftTraj Ω a b u₀ m N t)
        (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ))) -
      openDomainConvectionForm Ω a b (openDomainLiftTraj Ω a b u₀ m N t)
        (openDomainLiftTraj Ω a b u₀ m N t)
        (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ))
  simp only [add_zero, openDomainGalerkinDiffusionForm_apply,
    openDomainGalerkinConvectionForm_apply, openDomainLiftTraj_apply]

private lemma memLp_openDomainDualDeriv
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    MemLp (openDomainDualDeriv Ω a b u₀ m N) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let V := openDomainEnergySpace Ω a b
  let P_m : V →L[ℝ] V :=
    (openDomainGalerkinLift Ω a b m).comp (openDomainGalerkinTestProj Ω a b m)
  let Pstar : StrongDual ℝ V →L[ℝ] StrongDual ℝ V := precompStrongDual P_m
  let B : V →L[ℝ] V →L[ℝ] StrongDual ℝ V := openDomainConvectionForm Ω a b
  have hv_mem : MemLp (openDomainLiftTraj Ω a b u₀ m N) 2 μ :=
    memLp_openDomainLiftTraj Ω a b u₀ m N
  have hdiff_cont : Continuous (fun w : V ↦ -(openDomainDiffusionForm Ω a b w)) :=
    (openDomainDiffusionForm Ω a b).continuous.neg
  have hconv_cont : Continuous (fun w : V ↦ B w w) :=
    (B.continuous.clm_apply continuous_id)
  have hΦ_cont : Continuous (fun w : V ↦ Pstar (-(openDomainDiffusionForm Ω a b w) - B w w)) :=
    Pstar.continuous.comp (hdiff_cont.sub hconv_cont)
  have hΦ_meas : AEStronglyMeasurable
      (fun t ↦ Pstar (-(openDomainDiffusionForm Ω a b (openDomainLiftTraj Ω a b u₀ m N t)) -
        B (openDomainLiftTraj Ω a b u₀ m N t) (openDomainLiftTraj Ω a b u₀ m N t)))
      μ :=
    hΦ_cont.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable
  have heq : openDomainDualDeriv Ω a b u₀ m N =
      fun t ↦ Pstar (-(openDomainDiffusionForm Ω a b (openDomainLiftTraj Ω a b u₀ m N t)) -
        B (openDomainLiftTraj Ω a b u₀ m N t) (openDomainLiftTraj Ω a b u₀ m N t)) :=
    funext (openDomainDualDeriv_eq_precomp Ω a b u₀ m N)
  rw [heq]
  let K_b : ℝ := 1 + boxConvectionConst * boxLadyzhenskayaConst *
    Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖u₀‖
  let K_f : ℝ := Real.sqrt 2 * K_b
  have hK_b : 0 ≤ K_b := by
    have h1 : 0 ≤ boxConvectionConst := boxConvectionConst_pos.le
    have h2 : 0 ≤ boxLadyzhenskayaConst := boxLadyzhenskayaConst_nonneg
    dsimp only [K_b]
    positivity
  have hK_f : 0 ≤ K_f := mul_nonneg (Real.sqrt_nonneg _) hK_b
  have hae_bound : ∀ᵐ t ∂μ,
      ‖Pstar (-(openDomainDiffusionForm Ω a b (openDomainLiftTraj Ω a b u₀ m N t)) -
        B (openDomainLiftTraj Ω a b u₀ m N t) (openDomainLiftTraj Ω a b u₀ m N t))‖ ≤
        K_f * ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [← openDomainDualDeriv_eq_precomp]
    have hsq := norm_openDomainDualDeriv_sq_le Ω a b u₀ m N ht
    have hsq' : ‖openDomainDualDeriv Ω a b u₀ m N t‖ ^ 2 ≤
        (K_f * ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖) ^ 2 := by
      have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
      calc
        ‖openDomainDualDeriv Ω a b u₀ m N t‖ ^ 2
            ≤ 2 * K_b ^ 2 * ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖ ^ 2 :=
              hsq
        _ = (K_f * ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t)‖) ^ 2 := by
              dsimp only [K_f]; rw [mul_pow, mul_pow, h2]
    exact le_of_sq_le_sq hsq' (mul_nonneg hK_f (norm_nonneg _))
  exact (((openDomainGradProj Ω a b).comp_memLp' hv_mem).norm.const_mul K_f).mono' hΦ_meas
    hae_bound

private lemma integral_norm_openDomainDualDeriv_sq_le
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (m N : ℕ) :
    (∫ t in Icc (0 : ℝ) (N : ℝ), ‖openDomainDualDeriv Ω a b u₀ m N t‖ ^ 2) ≤
      2 * (1 + boxConvectionConst * boxLadyzhenskayaConst *
        Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖u₀‖) ^ 2 * ‖u₀‖ ^ 2 := by
  let K_c : ℝ := 2 * (1 + boxConvectionConst * boxLadyzhenskayaConst *
    Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖u₀‖) ^ 2
  have hK_c : 0 ≤ K_c := by
    have h1 : 0 ≤ boxConvectionConst := boxConvectionConst_pos.le
    have h2 : 0 ≤ boxLadyzhenskayaConst := boxLadyzhenskayaConst_nonneg
    dsimp only [K_c]
    positivity
  have hint_g : IntegrableOn
      (fun r ↦ ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N r)‖ ^ 2)
      (Icc (0 : ℝ) (N : ℝ)) :=
    (((openDomainGradProj Ω a b).continuous.comp_continuousOn
      ((openDomainGalerkinLift Ω a b m).continuous.comp_continuousOn
        (continuousOn_openDomainGalerkinSol Ω a b u₀ m N))).norm.pow 2).integrableOn_Icc
  have hint_d : IntegrableOn (fun r ↦ ‖openDomainDualDeriv Ω a b u₀ m N r‖ ^ 2)
      (Icc (0 : ℝ) (N : ℝ)) :=
    (memLp_openDomainDualDeriv Ω a b u₀ m N).integrable_norm_pow two_ne_zero
  have hmono : (∫ r in Icc (0 : ℝ) (N : ℝ), ‖openDomainDualDeriv Ω a b u₀ m N r‖ ^ 2) ≤
      ∫ r in Icc (0 : ℝ) (N : ℝ),
        K_c * ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N r)‖ ^ 2 :=
    setIntegral_mono_on hint_d (hint_g.const_mul K_c) measurableSet_Icc
      fun _ hr ↦ norm_openDomainDualDeriv_sq_le Ω a b u₀ m N hr
  have hmul : (∫ r in Icc (0 : ℝ) (N : ℝ),
        K_c * ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N r)‖ ^ 2) =
      K_c * ∫ r in Icc (0 : ℝ) (N : ℝ),
        ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N r)‖ ^ 2 :=
    integral_const_mul K_c _
  have hgrad := mul_le_mul_of_nonneg_left (integral_norm_grad_openDomainGalerkinSol_le Ω a b u₀ m N)
    hK_c
  have hgrad' :
      K_c * ∫ r in Icc (0 : ℝ) (N : ℝ),
          ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N r)‖ ^ 2 ≤
        K_c * ‖u₀‖ ^ 2 := by
    simpa only [openDomainLiftTraj_apply] using hgrad
  exact (hmono.trans_eq hmul).trans hgrad'

/-- Subsequence convergence property on horizon $[0, N]$: strong $L^2([0, N]; H_\Omega)$
convergence, weak $L^2([0, N]; V_\Omega)$ convergence, and uniform convergence on $[0, N]$ of
every fixed finite spectral projection. -/
def HorizonSubseqProp
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (N : ℕ)
    (φ : ℕ → ℕ)
    (u_H : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
    (u_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))) : Prop :=
  StrictMono φ ∧
  Tendsto
    (fun k ↦ (memLp_openDomainVelTraj Ω a b u₀ (φ k) N).toLp
      (openDomainVelTraj Ω a b u₀ (φ k) N))
    atTop (𝓝 u_H) ∧
  (∀ ψ_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
    Tendsto
      (fun k ↦ ⟪(memLp_openDomainLiftTraj Ω a b u₀ (φ k) N).toLp
        (openDomainLiftTraj Ω a b u₀ (φ k) N), ψ_V⟫_ℝ)
      atTop (𝓝 ⟪u_V, ψ_V⟫_ℝ)) ∧
  (∀ j : ℕ, ∃ w_j : ℝ → openDomainVelocitySpace Ω a b,
    TendstoUniformlyOn
      (fun k t ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) j (openDomainVelTraj Ω a b u₀ (φ k) N t))
      w_j atTop (Icc (0 : ℝ) (N : ℝ)))

/-- Characterization of `HorizonSubseqProp`. -/
@[simp, grind =]
theorem horizonSubseqProp_iff
    {Ω : Set (EuclVec 2)} {a b : Fin 2 → ℝ}
    {u₀ : openDomainVelocitySpace Ω a b} {N : ℕ}
    {φ : ℕ → ℕ}
    {u_H : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))} :
    HorizonSubseqProp Ω a b u₀ N φ u_H u_V ↔
      StrictMono φ ∧
      Tendsto
        (fun k ↦ (memLp_openDomainVelTraj Ω a b u₀ (φ k) N).toLp
          (openDomainVelTraj Ω a b u₀ (φ k) N))
        atTop (𝓝 u_H) ∧
      (∀ ψ_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
        Tendsto
          (fun k ↦ ⟪(memLp_openDomainLiftTraj Ω a b u₀ (φ k) N).toLp
            (openDomainLiftTraj Ω a b u₀ (φ k) N), ψ_V⟫_ℝ)
          atTop (𝓝 ⟪u_V, ψ_V⟫_ℝ)) ∧
      (∀ j : ℕ, ∃ w_j : ℝ → openDomainVelocitySpace Ω a b,
        TendstoUniformlyOn
          (fun k t ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
            (openDomainSpectralFinset Ω a b) j (openDomainVelTraj Ω a b u₀ (φ k) N t))
          w_j atTop (Icc (0 : ℝ) (N : ℝ))) := by rfl

private lemma exists_horizon_extraction
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (N : ℕ)
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (θ : ℕ → ℕ)
      (u_H : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
      (u_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))),
      StrictMono θ ∧ HorizonSubseqProp Ω a b u₀ N (ψ ∘ θ) u_H u_V := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let v_n : ℕ → ℝ → openDomainEnergySpace Ω a b := fun k ↦ openDomainLiftTraj Ω a b u₀ (ψ k) N
  have hv_cont : ∀ k, ContinuousOn (v_n k) (Icc (0 : ℝ) (N : ℝ)) := fun k ↦
    (openDomainGalerkinLift Ω a b (ψ k)).continuous.comp_continuousOn
      (continuousOn_openDomainGalerkinSol Ω a b u₀ (ψ k) N)
  have hv_memLp : ∀ k, MemLp (v_n k) 2 μ := fun k ↦
    memLp_openDomainLiftTraj Ω a b u₀ (ψ k) N
  have hu_memLp : ∀ k, MemLp (fun t ↦ openDomainVelocityProj Ω a b (v_n k t)) 2 μ := fun k ↦ by
    have hfun : (fun t ↦ openDomainVelocityProj Ω a b (v_n k t)) =
        openDomainVelTraj Ω a b u₀ (ψ k) N :=
      funext (openDomainVelocityProj_openDomainLiftTraj Ω a b u₀ (ψ k) N)
    rw [hfun]
    exact memLp_openDomainVelTraj Ω a b u₀ (ψ k) N
  let R_V : ℝ := Real.sqrt ((N : ℝ) * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2)
  have hv_bdd : ∀ k, ‖(hv_memLp k).toLp (v_n k)‖ ≤ R_V := fun k ↦
    norm_openDomainLiftTraj_toLp_le Ω a b u₀ (ψ k) N
  let K_c : ℝ := 2 * (1 + boxConvectionConst * boxLadyzhenskayaConst *
    Real.sqrt (1 + boxPoincareConst a b ^ 2) * ‖u₀‖) ^ 2
  have hK_c : 0 ≤ K_c := by
    have h1 : 0 ≤ boxConvectionConst := boxConvectionConst_pos.le
    have h2 : 0 ≤ boxLadyzhenskayaConst := boxLadyzhenskayaConst_nonneg
    dsimp only [K_c]
    positivity
  let C_D : ℝ := Real.sqrt K_c * ‖u₀‖
  have hC_D : 0 ≤ C_D := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hC_D_sq : K_c * ‖u₀‖ ^ 2 = C_D ^ 2 := by
    have hsq : Real.sqrt K_c ^ 2 = K_c := Real.sq_sqrt hK_c
    dsimp only [C_D]; rw [mul_pow, hsq]
  have h_holder : ∀ j : ℕ, ∃ C_j : ℝ, ∀ k : ℕ, ∀ s ∈ Icc (0 : ℝ) (N : ℝ),
      ∀ t ∈ Icc (0 : ℝ) (N : ℝ),
      ‖hilbertBasisProj (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) j
          (openDomainVelocityProj Ω a b (v_n k t)) -
        hilbertBasisProj (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) j
          (openDomainVelocityProj Ω a b (v_n k s))‖ ≤ C_j * |t - s| ^ ((1 : ℝ) / 2) := by
    intro j
    refine ⟨spectralTestNormSum (openDomainSpectralFinset Ω a b)
      (openDomainScaledEnergyMode Ω a b) j * C_D, fun k s hs t ht ↦ ?_⟩
    exact norm_hilbertBasisProj_sub_le_of_dual_l2
      (u := openDomainGalerkinSol Ω a b u₀ (ψ k) N)
      (v := v_n k)
      (Q := openDomainGalerkinTestProj Ω a b (ψ k))
      (𝒟 := openDomainDualDeriv Ω a b u₀ (ψ k) N)
      (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset Ω a b) j
      (openDomainVelocityProj Ω a b) (openDomainScaledEnergyMode Ω a b) hC_D
      (fun r _ i ↦ by
        dsimp only [v_n]
        rw [openDomainVelocityProj_openDomainLiftTraj,
          inner_openDomainGalerkinTestProj_scaledMode,
          openDomainVelocityProj_openDomainGalerkinLift, openDomainVelTraj_apply])
      (fun r hr i ↦ hasDerivWithinAt_inner_map_variationalSolution
        (isVariationalSolution_openDomainGalerkinSol Ω a b u₀ (ψ k) N)
        (openDomainGalerkinTestProj Ω a b (ψ k)) (openDomainScaledEnergyMode Ω a b i) hr)
      (memLp_openDomainDualDeriv Ω a b u₀ (ψ k) N)
      ((integral_norm_openDomainDualDeriv_sq_le Ω a b u₀ (ψ k) N).trans_eq hC_D_sq)
      s hs t ht
  obtain ⟨θ₁, u_H, hθ₁, hu_H_lim, hw_unif⟩ :=
    exists_subseq_tendsto_Lp_and_uniform_proj
      (openDomainVelocityBasis Ω a b)
      (openDomainSpectralFinset_mono Ω a b)
      (iUnion_openDomainSpectralFinset Ω a b)
      (isCompactOperator_openDomainVelocityProj Ω a b)
      (by norm_num : (0 : ℝ) < 1 / 2)
      hv_cont hv_memLp hu_memLp hv_bdd
      (fun k t ht ↦ by
        rw [openDomainVelocityProj_openDomainLiftTraj, openDomainVelTraj_apply]
        exact norm_openDomainGalerkinSol_le Ω a b u₀ (ψ k) N ht)
      h_holder
  obtain ⟨u_V, _, θ₂, hθ₂, hu_V_lim⟩ :=
    exists_subseq_weak_inner_tendsto_of_bounded
      (x := fun r ↦ (hv_memLp (θ₁ r)).toLp (v_n (θ₁ r)))
      (fun r ↦ hv_bdd (θ₁ r))
  refine ⟨θ₁ ∘ θ₂, u_H, u_V, hθ₁.comp hθ₂, ?_⟩
  rw [horizonSubseqProp_iff]
  refine ⟨hψ.comp (hθ₁.comp hθ₂), ?_, hu_V_lim, fun j ↦ ?_⟩
  · have hu_H_sub : Tendsto
        (fun r ↦ (hu_memLp (θ₁ (θ₂ r))).toLp
          (fun t ↦ openDomainVelocityProj Ω a b (v_n (θ₁ (θ₂ r)) t)))
        atTop (𝓝 u_H) :=
      hu_H_lim.comp hθ₂.tendsto_atTop
    refine hu_H_sub.congr fun r ↦ ?_
    apply Lp.ext
    filter_upwards [(hu_memLp (θ₁ (θ₂ r))).coeFn_toLp,
      (memLp_openDomainVelTraj Ω a b u₀ (ψ (θ₁ (θ₂ r))) N).coeFn_toLp] with t h1 h2
    exact h1.trans
      ((openDomainVelocityProj_openDomainLiftTraj Ω a b u₀ (ψ (θ₁ (θ₂ r))) N t).trans h2.symm)
  · obtain ⟨w_j, hw_j⟩ := hw_unif j
    refine ⟨w_j, ?_⟩
    have hw_j' : TendstoUniformlyOn
        (fun k t ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
          (openDomainSpectralFinset Ω a b) j
          (openDomainVelTraj Ω a b u₀ (ψ (θ₁ k)) N t))
        w_j atTop (Icc (0 : ℝ) (N : ℝ)) := by
      have hfn : (fun k t ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
            (openDomainSpectralFinset Ω a b) j
            (openDomainVelocityProj Ω a b (v_n (θ₁ k) t))) =
          (fun k t ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
            (openDomainSpectralFinset Ω a b) j
            (openDomainVelTraj Ω a b u₀ (ψ (θ₁ k)) N t)) := by
        funext k t
        exact congrArg (hilbertBasisProj (openDomainVelocityBasis Ω a b)
          (openDomainSpectralFinset Ω a b) j)
          (openDomainVelocityProj_openDomainLiftTraj Ω a b u₀ (ψ (θ₁ k)) N t)
      rwa [← hfn]
    rw [Metric.tendstoUniformlyOn_iff] at hw_j' ⊢
    intro ε hε
    exact hθ₂.tendsto_atTop.eventually (hw_j' ε hε)

private noncomputable def diagonalHorizonStep
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) :
    (N : ℕ) → Σ' (φ : ℕ → ℕ)
      (u_H : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
      (u_V : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))),
      HorizonSubseqProp Ω a b u₀ N φ u_H u_V
  | 0 =>
    let ex := exists_horizon_extraction Ω a b u₀ 0 strictMono_id
    let θ := Classical.choose ex
    let ex1 := Classical.choose_spec ex
    let u_H := Classical.choose ex1
    let ex2 := Classical.choose_spec ex1
    let u_V := Classical.choose ex2
    ⟨id ∘ θ, u_H, u_V, (Classical.choose_spec ex2).2⟩
  | N + 1 =>
    let prev := diagonalHorizonStep Ω a b u₀ N
    let ex := exists_horizon_extraction Ω a b u₀ (N + 1)
      (horizonSubseqProp_iff.mp prev.2.2.2).1
    let θ := Classical.choose ex
    let ex1 := Classical.choose_spec ex
    let u_H := Classical.choose ex1
    let ex2 := Classical.choose_spec ex1
    let u_V := Classical.choose ex2
    ⟨prev.1 ∘ θ, u_H, u_V, (Classical.choose_spec ex2).2⟩

private noncomputable def diagonalHorizonSeq
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (N : ℕ) : ℕ → ℕ :=
  (diagonalHorizonStep Ω a b u₀ N).1

private noncomputable def diagonalHorizonUH
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (N : ℕ) :
    Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
  (diagonalHorizonStep Ω a b u₀ N).2.1

private noncomputable def diagonalHorizonUV
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (N : ℕ) :
    Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) :=
  (diagonalHorizonStep Ω a b u₀ N).2.2.1

private lemma diagonalHorizonStep_spec
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) (N : ℕ) :
    HorizonSubseqProp Ω a b u₀ N
      (diagonalHorizonSeq Ω a b u₀ N)
      (diagonalHorizonUH Ω a b u₀ N)
      (diagonalHorizonUV Ω a b u₀ N) :=
  (diagonalHorizonStep Ω a b u₀ N).2.2.2

/-- Diagonal subsequence extraction producing a single strictly increasing sequence
$(m_k)_{k \in \mathbb{N}}$ satisfying `HorizonSubseqProp` on every integer horizon $[0, N]$. -/
theorem exists_diagonal_horizon_subseq
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) :
    ∃ (m_seq : ℕ → ℕ)
      (u_H : ∀ N : ℕ, Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))))
      (u_V : ∀ N : ℕ, Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))),
      ∀ N : ℕ, HorizonSubseqProp Ω a b u₀ N m_seq (u_H N) (u_V N) := by
  have hsub_rel : ∀ (N r : ℕ), ∃ τ : ℕ → ℕ, StrictMono τ ∧
      diagonalHorizonSeq Ω a b u₀ (N + r) = diagonalHorizonSeq Ω a b u₀ N ∘ τ := by
    intro N r
    induction r with
    | zero => exact ⟨id, strictMono_id, rfl⟩
    | succ r ih =>
      obtain ⟨τ, hτ, heq⟩ := ih
      let ex := exists_horizon_extraction Ω a b u₀ (N + r + 1)
        (horizonSubseqProp_iff.mp (diagonalHorizonStep_spec Ω a b u₀ (N + r))).1
      let θ := Classical.choose ex
      have hθ : StrictMono θ :=
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))).1
      have hsucc : diagonalHorizonSeq Ω a b u₀ (N + r + 1) =
          diagonalHorizonSeq Ω a b u₀ (N + r) ∘ θ := rfl
      refine ⟨τ ∘ θ, hτ.comp hθ, ?_⟩
      rw [← Nat.add_assoc, hsucc, heq]; rfl
  let m_seq : ℕ → ℕ := fun k ↦ diagonalHorizonSeq Ω a b u₀ k k
  have hm_mono : StrictMono m_seq := by
    intro k₁ k₂ hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hk
    obtain ⟨τ, hτ, heq⟩ := hsub_rel k₁ (r + 1)
    change diagonalHorizonSeq Ω a b u₀ k₁ k₁ <
      diagonalHorizonSeq Ω a b u₀ (k₁ + (r + 1)) (k₁ + (r + 1))
    rw [heq, Function.comp_apply]
    have hle := hτ.id_le (k₁ + (r + 1))
    simp only [id_eq] at hle
    exact (horizonSubseqProp_iff.mp (diagonalHorizonStep_spec Ω a b u₀ k₁)).1
      (lt_of_lt_of_le (by omega) hle)
  have htail : ∀ N : ℕ, ∃ τ : ℕ → ℕ, StrictMono τ ∧
      ∀ r : ℕ, m_seq (N + r) = diagonalHorizonSeq Ω a b u₀ N (τ r) := by
    intro N
    refine ⟨fun r ↦ (Classical.choose (hsub_rel N r)) (N + r), ?_, fun r ↦ ?_⟩
    · intro r₁ r₂ hr
      have heq1 := (Classical.choose_spec (hsub_rel N r₁)).2
      have heq2 := (Classical.choose_spec (hsub_rel N r₂)).2
      have h1 : diagonalHorizonSeq Ω a b u₀ N
          ((Classical.choose (hsub_rel N r₁)) (N + r₁)) = m_seq (N + r₁) :=
        congrFun heq1.symm (N + r₁)
      have h2 : diagonalHorizonSeq Ω a b u₀ N
          ((Classical.choose (hsub_rel N r₂)) (N + r₂)) = m_seq (N + r₂) :=
        congrFun heq2.symm (N + r₂)
      by_contra hle
      push Not at hle
      have hmono : m_seq (N + r₂) ≤ m_seq (N + r₁) :=
        le_of_eq_of_le h2.symm
          (le_of_le_of_eq
            ((horizonSubseqProp_iff.mp (diagonalHorizonStep_spec Ω a b u₀ N)).1.monotone hle) h1)
      exact not_lt_of_ge hmono (hm_mono (by omega))
    · exact congrFun (Classical.choose_spec (hsub_rel N r)).2 (N + r)
  refine ⟨m_seq, diagonalHorizonUH Ω a b u₀, diagonalHorizonUV Ω a b u₀, fun N ↦ ?_⟩
  obtain ⟨τ, hτ, hτ_eq⟩ := htail N
  obtain ⟨_, h1, h2, h3⟩ := horizonSubseqProp_iff.mp (diagonalHorizonStep_spec Ω a b u₀ N)
  rw [horizonSubseqProp_iff]
  refine ⟨hm_mono, ?_, fun ψ_V ↦ ?_, fun j ↦ ?_⟩
  · rw [← tendsto_add_atTop_iff_nat N]
    refine (h1.comp hτ.tendsto_atTop).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hidx : diagonalHorizonSeq Ω a b u₀ N (τ n) = m_seq (n + N) := by
      rw [Nat.add_comm n N, hτ_eq]
    apply Lp.ext
    filter_upwards [(memLp_openDomainVelTraj Ω a b u₀ _ N).coeFn_toLp,
      (memLp_openDomainVelTraj Ω a b u₀ _ N).coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, hidx]
  · rw [← tendsto_add_atTop_iff_nat N]
    refine ((h2 ψ_V).comp hτ.tendsto_atTop).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    have hidx : diagonalHorizonSeq Ω a b u₀ N (τ n) = m_seq (n + N) := by
      rw [Nat.add_comm n N, hτ_eq]
    refine congrArg (⟪·, ψ_V⟫_ℝ) ?_
    apply Lp.ext
    filter_upwards [(memLp_openDomainLiftTraj Ω a b u₀ _ N).coeFn_toLp,
      (memLp_openDomainLiftTraj Ω a b u₀ _ N).coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, hidx]
  · obtain ⟨w_j, hw_j⟩ := h3 j
    refine ⟨w_j, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff] at hw_j ⊢
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hw_j ε hε)
    refine eventually_atTop.mpr ⟨N + K₀, fun k hk t ht ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hle := hτ.id_le (K₀ + r)
    simp only [id_eq] at hle
    have hm_idx : diagonalHorizonSeq Ω a b u₀ N (τ (K₀ + r)) = m_seq (N + (K₀ + r)) :=
      (hτ_eq (K₀ + r)).symm
    rw [Nat.add_assoc, ← hm_idx]
    exact hK₀ (τ (K₀ + r)) (le_trans (by omega) hle) t ht

end Papers.arxiv_2609_33033
