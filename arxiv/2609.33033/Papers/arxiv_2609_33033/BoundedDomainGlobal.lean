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

public import Papers.arxiv_2609_33033.BoundedDomainLimits

/-!
# Global Leray--Hopf Weak Solutions on Bounded Open Planar Domains

This module formalizes in Lean with standard Lean axioms the global-in-time Leray--Hopf weak
solution theory for the unforced two-dimensional Navier--Stokes equations on an arbitrary bounded
planar domain $\Omega \subset \mathbb{R}^2$ (`thm:open-domain-global`), building on the bounded
domain spaces, diagonal horizon extraction, and finite-horizon limit theorems in
`BoundedDomainSpaces`, `BoundedDomainGalerkin`, `BoundedDomainHorizon`, and `BoundedDomainLimits`.

## Main declarations

- `Papers.arxiv_2609_33033.exists_openDomain_global_leray_hopf`,
  `Papers.arxiv_2609_33033.exists_openDomain_global_leray_hopf_of_isBounded`: Theorem 2.1
  (`thm:open-domain-global`), constructing a weakly continuous global trajectory
  $u_c : [0, \infty) \to H_\Omega$ and energy approximations $u_V^N \in L^2([0, N]; V_\Omega)$ via
  diagonal subsequence extraction across integer horizons and overlap identification.
- `Papers.arxiv_2609_33033.exists_openUnitDisc_nontrivial_global_leray_hopf`: concrete
  non-vacuity verification on the open unit disc $B(0, 1) \subset \mathbb{R}^2$ with nontrivial
  solenoidal initial velocity $u_0 \ne 0$.

## Source correspondence

- `main.tex` (`arXiv:2609.33033`, Section 2 lines 197--232 and
  Section 8 lines 1883--1942): Theorem 2.1 (`thm:open-domain-global`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2609_33033

/-! ### 1. Horizon Limits, Overlap Identification, and Theorem 2.1 -/

private lemma openDomainGalerkinSol_time_test_ibp
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    (m N : ℕ) (φ : openDomainEnergySpace Ω a b) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc (0 : ℝ) (N : ℝ))) (hη_top : η (N : ℝ) = 0) :
    -(∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainVelTraj Ω a b u₀ m N t, openDomainVelocityProj Ω a b φ⟫_ℝ *
          derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) +
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t),
          openDomainGradProj Ω a b
            (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ))⟫_ℝ *
          η t) +
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b
          (openDomainLiftTraj Ω a b u₀ m N t)
          (openDomainLiftTraj Ω a b u₀ m N t)
          (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)) * η t) =
      ⟪openDomainVelTraj Ω a b u₀ m N 0, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0 := by
  have hibp := variationalSolution_time_test_ibp (Nat.cast_nonneg N) continuousOn_const
    (isVariationalSolution_openDomainGalerkinSol Ω a b u₀ m N)
    (openDomainGalerkinTestProj Ω a b m) φ hη hη_top
  have hpair : ∀ t : ℝ,
      ⟪openDomainGalerkinSol Ω a b u₀ m N t, openDomainGalerkinTestProj Ω a b m φ⟫_ℝ =
        ⟪openDomainVelTraj Ω a b u₀ m N t, openDomainVelocityProj Ω a b φ⟫_ℝ := fun t ↦ by
    rw [inner_openDomainGalerkinTestProj_eq Ω a b m _ φ, openDomainVelTraj_apply]
  have h1 :
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainGalerkinSol Ω a b u₀ m N t, openDomainGalerkinTestProj Ω a b m φ⟫_ℝ *
          derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) =
      ∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainVelTraj Ω a b u₀ m N t, openDomainVelocityProj Ω a b φ⟫_ℝ *
          derivWithin η (Icc (0 : ℝ) (N : ℝ)) t :=
    congrArg (fun f ↦ ∫ t in Icc (0 : ℝ) (N : ℝ), f t)
      (funext fun t ↦ congrArg (· * derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) (hpair t))
  have h2 :
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainGalerkinDiffusionForm Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)
          (openDomainGalerkinTestProj Ω a b m φ) * η t) =
      ∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t),
          openDomainGradProj Ω a b
            (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ))⟫_ℝ *
          η t :=
    congrArg (fun f ↦ ∫ t in Icc (0 : ℝ) (N : ℝ), f t) (funext fun t ↦
      congrArg (· * η t) (by
        rw [openDomainGalerkinDiffusionForm_apply, openDomainDiffusionForm_apply,
          openDomainLiftTraj_apply]))
  have h3 :
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainGalerkinConvectionForm Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)
          (openDomainGalerkinSol Ω a b u₀ m N t) (openDomainGalerkinTestProj Ω a b m φ) * η t) =
      ∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b
          (openDomainLiftTraj Ω a b u₀ m N t)
          (openDomainLiftTraj Ω a b u₀ m N t)
          (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)) * η t :=
    congrArg (fun f ↦ ∫ t in Icc (0 : ℝ) (N : ℝ), f t) (funext fun t ↦
      congrArg (· * η t) (by
        rw [openDomainGalerkinConvectionForm_apply, openDomainLiftTraj_apply]))
  have h4 :
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        (0 : ℝ → StrongDual ℝ (openDomainGalerkinSpace Ω a b m)) t
          (openDomainGalerkinTestProj Ω a b m φ) * η t) = 0 := by
    simp only [Pi.zero_apply, zero_apply, zero_mul, integral_zero]
  have h0 :
      ⟪openDomainGalerkinSol Ω a b u₀ m N 0, openDomainGalerkinTestProj Ω a b m φ⟫_ℝ * η 0 =
        ⟪openDomainVelTraj Ω a b u₀ m N 0, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0 :=
    congrArg (· * η 0) (hpair 0)
  calc
    -(∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainVelTraj Ω a b u₀ m N t, openDomainVelocityProj Ω a b φ⟫_ℝ *
          derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) +
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ m N t),
          openDomainGradProj Ω a b
            (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ))⟫_ℝ *
          η t) +
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b
          (openDomainLiftTraj Ω a b u₀ m N t)
          (openDomainLiftTraj Ω a b u₀ m N t)
          (openDomainGalerkinLift Ω a b m (openDomainGalerkinTestProj Ω a b m φ)) * η t)
      = -(∫ t in Icc (0 : ℝ) (N : ℝ),
          ⟪openDomainGalerkinSol Ω a b u₀ m N t, openDomainGalerkinTestProj Ω a b m φ⟫_ℝ *
            derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) +
        (∫ t in Icc (0 : ℝ) (N : ℝ),
          openDomainGalerkinDiffusionForm Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)
            (openDomainGalerkinTestProj Ω a b m φ) * η t) +
        (∫ t in Icc (0 : ℝ) (N : ℝ),
          openDomainGalerkinConvectionForm Ω a b m (openDomainGalerkinSol Ω a b u₀ m N t)
            (openDomainGalerkinSol Ω a b u₀ m N t) (openDomainGalerkinTestProj Ω a b m φ) * η t) :=
        congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg Neg.neg h1.symm) h2.symm) h3.symm
    _ = ⟪openDomainGalerkinSol Ω a b u₀ m N 0, openDomainGalerkinTestProj Ω a b m φ⟫_ℝ * η 0 +
        ∫ t in Icc (0 : ℝ) (N : ℝ),
          (0 : ℝ → StrongDual ℝ (openDomainGalerkinSpace Ω a b m)) t
            (openDomainGalerkinTestProj Ω a b m φ) * η t := hibp
    _ = ⟪openDomainVelTraj Ω a b u₀ m N 0, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0 :=
        (congrArg (⟪openDomainGalerkinSol Ω a b u₀ m N 0,
            openDomainGalerkinTestProj Ω a b m φ⟫_ℝ * η 0 + ·) h4).trans
          ((add_zero _).trans h0)

private lemma weak_pde_on_Icc_of_limits
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    {m_seq : ℕ → ℕ} (hm_mono : StrictMono m_seq) (N : ℕ)
    {u_cN : ℝ → openDomainVelocitySpace Ω a b}
    {u_VN : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (huV_weak : ∀ ψ_V : Lp (openDomainEnergySpace Ω a b) 2
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
      Tendsto (fun k ↦
        ⟪(memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N), ψ_V⟫_ℝ)
        atTop (𝓝 ⟪u_VN, ψ_V⟫_ℝ))
    (hJ_lim : Tendsto
      (fun k ↦ (openDomainVelocityProj Ω a b).compLp
        ((memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N)))
      atTop (𝓝 ((openDomainVelocityProj Ω a b).compLp u_VN)))
    (huc_weak : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), ∀ y : openDomainVelocitySpace Ω a b,
      Tendsto (fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) N t, y⟫_ℝ)
        atTop (𝓝 ⟪u_cN t, y⟫_ℝ))
    (h0_lim : Tendsto (fun k ↦ openDomainVelTraj Ω a b u₀ (m_seq k) N 0) atTop (𝓝 u₀))
    (φ : openDomainEnergySpace Ω a b) (η : ℝ → ℝ)
    (hη : ContDiffOn ℝ 1 η (Icc (0 : ℝ) (N : ℝ))) (hη_top : η (N : ℝ) = 0) :
    -(∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪u_cN t, openDomainVelocityProj Ω a b φ⟫_ℝ *
          derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) +
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪((openDomainGradProj Ω a b).compLp u_VN) t,
          openDomainGradProj Ω a b φ⟫_ℝ * η t) +
      (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b (u_VN t) (u_VN t) φ * η t) =
      ⟪u₀, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0 := by
  rcases (Nat.cast_nonneg (α := ℝ) N).eq_or_lt with hN0 | hN_pos
  · have hη0 : η 0 = 0 := by rwa [← hN0] at hη_top
    have hI0 : Icc (0 : ℝ) (N : ℝ) = {0} := by rw [← hN0, Icc_self]
    have hvol : volume (Icc (0 : ℝ) (N : ℝ)) = 0 := by rw [hI0, Real.volume_singleton]
    have h1 : (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪u_cN t, openDomainVelocityProj Ω a b φ⟫_ℝ *
          derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) = 0 :=
      setIntegral_measure_zero _ hvol
    have h2 : (∫ t in Icc (0 : ℝ) (N : ℝ),
        ⟪((openDomainGradProj Ω a b).compLp u_VN) t,
          openDomainGradProj Ω a b φ⟫_ℝ * η t) = 0 :=
      setIntegral_measure_zero _ hvol
    have h3 : (∫ t in Icc (0 : ℝ) (N : ℝ),
        openDomainConvectionForm Ω a b (u_VN t) (u_VN t) φ * η t) = 0 :=
      setIntegral_measure_zero _ hvol
    rw [h1, h2, h3, hη0]; simp
  · have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) (N : ℝ)) := uniqueDiffOn_Icc hN_pos
    have hη'_cont : ContinuousOn (derivWithin η (Icc (0 : ℝ) (N : ℝ))) (Icc (0 : ℝ) (N : ℝ)) :=
      ((contDiffOn_one_iff_derivWithin huniq).mp hη).2
    have hη_cont : ContinuousOn η (Icc (0 : ℝ) (N : ℝ)) := hη.continuousOn
    let u_k : ℕ → ℝ → openDomainVelocitySpace Ω a b := fun k ↦
      openDomainVelTraj Ω a b u₀ (m_seq k) N
    let v_k : ℕ → ℝ → openDomainEnergySpace Ω a b := fun k ↦
      openDomainLiftTraj Ω a b u₀ (m_seq k) N
    let hv_memLp : ∀ k, MemLp (v_k k) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) := fun k ↦
      memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N
    let φ_k : ℕ → openDomainEnergySpace Ω a b := fun k ↦
      openDomainGalerkinLift Ω a b (m_seq k) (openDomainGalerkinTestProj Ω a b (m_seq k) φ)
    have hφ_lim : Tendsto φ_k atTop (𝓝 φ) :=
      (tendsto_openDomainGalerkinLift_testProj Ω a b φ).comp hm_mono.tendsto_atTop
    have h_ibp_k : ∀ k : ℕ,
        -(∫ t in Icc (0 : ℝ) (N : ℝ), ⟪u_k k t, openDomainVelocityProj Ω a b φ⟫_ℝ *
            derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) +
          (∫ t in Icc (0 : ℝ) (N : ℝ),
            ⟪openDomainGradProj Ω a b (v_k k t), openDomainGradProj Ω a b (φ_k k)⟫_ℝ * η t) +
          (∫ t in Icc (0 : ℝ) (N : ℝ),
            openDomainConvectionForm Ω a b (v_k k t) (v_k k t) (φ_k k) * η t) =
          ⟪u_k k 0, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0 := fun k ↦
      openDomainGalerkinSol_time_test_ibp Ω a b u₀ (m_seq k) N φ hη hη_top
    have hu_cont : ∀ k, ContinuousOn (u_k k) (Icc (0 : ℝ) (N : ℝ)) := fun k ↦
      (continuous_subtype_val.comp_continuousOn
        (continuousOn_openDomainGalerkinSol Ω a b u₀ (m_seq k) N)).congr
        fun t _ ↦ by dsimp only [u_k]; rw [openDomainVelTraj_apply]; rfl
    have h_term1 := vel_test_limit_on_Icc Ω a b N hu_cont
      (fun k t ht ↦ by
        simp only [u_k, openDomainVelTraj_apply]
        exact norm_openDomainGalerkinSol_le Ω a b u₀ (m_seq k) N ht)
      huc_weak (openDomainVelocityProj Ω a b φ) hη'_cont
    have h_term2 := grad_test_limit_on_Icc Ω a b N (R_g := ‖u₀‖) hv_memLp huV_weak
      (fun k ↦ norm_openDomainGradProj_compLp_le Ω a b u₀ (m_seq k) N)
      hφ_lim hη_cont
    have h_term3 : Tendsto
        (fun k ↦ ∫ t in Icc (0 : ℝ) (N : ℝ),
          openDomainConvectionForm Ω a b (v_k k t) (v_k k t) (φ_k k) * η t)
        atTop
        (𝓝 (∫ t in Icc (0 : ℝ) (N : ℝ),
          openDomainConvectionForm Ω a b (u_VN t) (u_VN t) φ * η t)) := by
      have hvLp_bdd : ∃ R_V : ℝ, ∀ k, ‖(hv_memLp k).toLp (v_k k)‖ ≤ R_V :=
        ⟨Real.sqrt ((N : ℝ) * ‖u₀‖ ^ 2 + ‖u₀‖ ^ 2), fun k ↦
          norm_openDomainLiftTraj_toLp_le Ω a b u₀ (m_seq k) N⟩
      refine (convection_limit_on_Icc Ω a b N hvLp_bdd hJ_lim hφ_lim hη_cont).congr fun k ↦ ?_
      refine integral_congr_ae ?_
      filter_upwards [(hv_memLp k).coeFn_toLp] with t hvt
      exact congrArg (· * η t) (congrArg (fun x ↦ openDomainConvectionForm Ω a b x x (φ_k k)) hvt)
    have h_init : Tendsto
        (fun k ↦ ⟪u_k k 0, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0)
        atTop (𝓝 (⟪u₀, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0)) :=
      (h0_lim.inner tendsto_const_nhds).mul tendsto_const_nhds
    have h_lhs := (((h_term1.neg).add h_term2).add h_term3).congr h_ibp_k
    exact tendsto_nhds_unique h_lhs h_init

private lemma horizon_energy_ineq_along_diag
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    (m_seq : ℕ → ℕ) (N : ℕ)
    {u_cN : ℝ → openDomainVelocitySpace Ω a b}
    {u_VN : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (huV_weak : ∀ ψ_V : Lp (openDomainEnergySpace Ω a b) 2
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
      Tendsto (fun k ↦
        ⟪(memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N), ψ_V⟫_ℝ)
        atTop (𝓝 ⟪u_VN, ψ_V⟫_ℝ))
    (huc_weak : ∀ t ∈ Icc (0 : ℝ) (N : ℝ), ∀ y : openDomainVelocitySpace Ω a b,
      Tendsto (fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) N t, y⟫_ℝ)
        atTop (𝓝 ⟪u_cN t, y⟫_ℝ))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    ‖u_cN t‖ ^ 2 +
      2 * (∫ s in Icc (0 : ℝ) t,
        ‖((openDomainGradProj Ω a b).compLp u_VN) s‖ ^ 2) ≤ ‖u₀‖ ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) (N : ℝ))
  let vLp : ℕ → Lp (openDomainEnergySpace Ω a b) 2 μ := fun k ↦
    (memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
      (openDomainLiftTraj Ω a b u₀ (m_seq k) N)
  let g_k : ℕ → Lp (BoxL2Mat a b) 2 μ := fun k ↦ (openDomainGradProj Ω a b).compLp (vLp k)
  have hg_weak : ∀ ψ : Lp (BoxL2Mat a b) 2 μ,
      Tendsto (fun k ↦ ⟪g_k k, ψ⟫_ℝ)
        atTop (𝓝 ⟪(openDomainGradProj Ω a b).compLp u_VN, ψ⟫_ℝ) := fun ψ ↦
    weak_inner_tendsto_comp ((openDomainGradProj Ω a b).compLpL 2 μ) huV_weak ψ
  refine norm_sq_add_two_integral_le_of_weak_tendsto (a := 0) (t := t) (b_time := (N : ℝ))
    (B_lim := ‖u₀‖ ^ 2) ht.2 (huc_weak t ht) hg_weak (fun k ↦ ?_) tendsto_const_nhds
  have hμ_t : volume.restrict (Icc (0 : ℝ) t) = μ.restrict (Icc (0 : ℝ) t) := by
    dsimp only [μ]
    rw [Measure.restrict_restrict measurableSet_Icc,
      Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ht.2)]
  have hint_eq : (∫ s in Icc (0 : ℝ) t, ‖g_k k s‖ ^ 2) =
      ∫ s in Icc (0 : ℝ) t,
        ‖openDomainGradProj Ω a b (openDomainLiftTraj Ω a b u₀ (m_seq k) N s)‖ ^ 2 := by
    rw [hμ_t]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae ((openDomainGradProj Ω a b).coeFn_compLp (vLp k)),
      ae_restrict_of_ae (memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).coeFn_toLp] with
      s hs1 hs2
    have hs1' : g_k k s = openDomainGradProj Ω a b ((vLp k) s) := hs1
    dsimp only [vLp] at hs1'
    rw [hs1', hs2]
  rw [hint_eq]
  simpa only [openDomainVelTraj_apply, openDomainLiftTraj_apply] using
    norm_sq_add_two_integral_grad_openDomainGalerkinSol_le Ω a b u₀ (m_seq k) N ht

private lemma openDomainVelocityProj_compLp_eq_of_weak
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    (m_seq : ℕ → ℕ) (N : ℕ)
    {u_HN : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_VN : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (huH_lim : Tendsto
      (fun k ↦ (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainVelTraj Ω a b u₀ (m_seq k) N))
      atTop (𝓝 u_HN))
    (huV_weak : ∀ ψ_V : Lp (openDomainEnergySpace Ω a b) 2
        (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
      Tendsto (fun k ↦
        ⟪(memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N), ψ_V⟫_ℝ)
        atTop (𝓝 ⟪u_VN, ψ_V⟫_ℝ)) :
    (∀ k, (openDomainVelocityProj Ω a b).compLp
        ((memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N)) =
      (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainVelTraj Ω a b u₀ (m_seq k) N)) ∧
    (openDomainVelocityProj Ω a b).compLp u_VN = u_HN := by
  have hJ_vLp : ∀ k, (openDomainVelocityProj Ω a b).compLp
      ((memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainLiftTraj Ω a b u₀ (m_seq k) N)) =
      (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainVelTraj Ω a b u₀ (m_seq k) N) := fun k ↦ by
    apply Lp.ext
    filter_upwards [(openDomainVelocityProj Ω a b).coeFn_compLp _,
      (memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).coeFn_toLp,
      (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).coeFn_toLp] with t h1 h2 h3
    rw [h1, h2, h3, openDomainVelocityProj_openDomainLiftTraj]
  refine ⟨hJ_vLp, eq_of_weak_inner_tendsto_and_tendsto (fun ψ ↦ ?_) huH_lim⟩
  have hcompL_eq : ∀ w : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))),
      (openDomainVelocityProj Ω a b).compLpL 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) w =
        (openDomainVelocityProj Ω a b).compLp w := fun w ↦ by
    apply Lp.ext
    filter_upwards [(openDomainVelocityProj Ω a b).coeFn_compLpL w,
      (openDomainVelocityProj Ω a b).coeFn_compLp w] with t h1 h2
    exact h1.trans h2.symm
  have hw := weak_inner_tendsto_comp
    ((openDomainVelocityProj Ω a b).compLpL 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))) huV_weak ψ
  simp_rw [hcompL_eq, hJ_vLp] at hw
  exact hw

private lemma tendsto_openDomainGalerkinSol_zero
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    {m_seq : ℕ → ℕ} (hm_mono : StrictMono m_seq) (N : ℕ) :
    Tendsto
      (fun k ↦ openDomainVelTraj Ω a b u₀ (m_seq k) N 0)
      atTop (𝓝 u₀) := by
  have h0_eq :
      (fun k ↦ openDomainVelTraj Ω a b u₀ (m_seq k) N 0) =
      fun k ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) (m_seq k) u₀ := by
    ext1 k
    rw [openDomainVelTraj_apply, openDomainGalerkinSol_zero Ω a b u₀ (m_seq k) N,
      coe_hilbertBasisProjOnto_apply]
  rw [h0_eq]
  exact (tendsto_hilbertBasisProj_openDomainVelocityBasis Ω a b u₀).comp hm_mono.tendsto_atTop

private lemma ae_openDomainVelocityProj_eq_of_compLp_eq
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (N : ℕ)
    {u_HN : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_VN : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_cN : ℝ → openDomainVelocitySpace Ω a b}
    (hJuV_eq : (openDomainVelocityProj Ω a b).compLp u_VN = u_HN)
    (huc_ae_uH : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)), u_cN t = u_HN t) :
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
      openDomainVelocityProj Ω a b (u_VN t) = u_cN t := by
  have hfn :
      ((openDomainVelocityProj Ω a b).compLp u_VN :
          ℝ → openDomainVelocitySpace Ω a b) =
        (u_HN : ℝ → openDomainVelocitySpace Ω a b) :=
    congrArg
      (fun f : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ))) ↦
        (f : ℝ → openDomainVelocitySpace Ω a b))
      hJuV_eq
  filter_upwards [(openDomainVelocityProj Ω a b).coeFn_compLp u_VN, huc_ae_uH] with t h1 h2
  exact h1.symm.trans ((congrFun hfn t).trans h2.symm)

private lemma openDomainVelocityProj_compLp_tendsto
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    (m_seq : ℕ → ℕ) (N : ℕ)
    {u_HN : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_VN : Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (huH_lim : Tendsto
      (fun k ↦ (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainVelTraj Ω a b u₀ (m_seq k) N))
      atTop (𝓝 u_HN))
    (hJ_vLp : ∀ k, (openDomainVelocityProj Ω a b).compLp
        ((memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N)) =
      (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainVelTraj Ω a b u₀ (m_seq k) N))
    (hJuV_eq : (openDomainVelocityProj Ω a b).compLp u_VN = u_HN) :
    Tendsto
      (fun k ↦ (openDomainVelocityProj Ω a b).compLp
        ((memLp_openDomainLiftTraj Ω a b u₀ (m_seq k) N).toLp
          (openDomainLiftTraj Ω a b u₀ (m_seq k) N)))
      atTop (𝓝 ((openDomainVelocityProj Ω a b).compLp u_VN)) := by
  rw [← hJuV_eq] at huH_lim
  exact huH_lim.congr fun k ↦ (hJ_vLp k).symm

private lemma exists_horizon_weaklyContinuous_rep
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    (m_seq : ℕ → ℕ) (N : ℕ)
    {u_HN : Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (huH_lim : Tendsto
      (fun k ↦ (memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N).toLp
        (openDomainVelTraj Ω a b u₀ (m_seq k) N))
      atTop (𝓝 u_HN))
    (hw_unif : ∀ j : ℕ, ∃ w_j : ℝ → openDomainVelocitySpace Ω a b,
      TendstoUniformlyOn
        (fun k t ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
          (openDomainSpectralFinset Ω a b) j (openDomainVelTraj Ω a b u₀ (m_seq k) N t))
        w_j atTop (Icc (0 : ℝ) (N : ℝ))) :
    ∃ u_cN : ℝ → openDomainVelocitySpace Ω a b,
      (∀ t ∈ Icc (0 : ℝ) (N : ℝ), ∀ y : openDomainVelocitySpace Ω a b,
        Tendsto (fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) N t, y⟫_ℝ)
          atTop (𝓝 ⟪u_cN t, y⟫_ℝ)) ∧
      (∀ y : openDomainVelocitySpace Ω a b,
        ContinuousOn (fun t ↦ ⟪u_cN t, y⟫_ℝ) (Icc (0 : ℝ) (N : ℝ))) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)), u_cN t = u_HN t) ∧
      (Tendsto (fun k ↦ openDomainVelTraj Ω a b u₀ (m_seq k) N 0) atTop (𝓝 u₀) →
        u_cN 0 = u₀) := by
  obtain ⟨u_cN, huc_weak, _, huc_cont, _, huc_ae_uH, huc_zero_fn, _⟩ :=
    exists_weaklyContinuous_representative_of_uniform_proj
      (Nat.cast_nonneg N) (norm_nonneg u₀)
      (openDomainVelocityBasis Ω a b) (openDomainSpectralFinset_mono Ω a b)
      (iUnion_openDomainSpectralFinset Ω a b)
      (u_k := fun k ↦ openDomainVelTraj Ω a b u₀ (m_seq k) N)
      (fun k ↦ (continuous_subtype_val.comp_continuousOn
        (continuousOn_openDomainGalerkinSol Ω a b u₀ (m_seq k) N)).congr
        fun t _ ↦ by rw [openDomainVelTraj_apply]; rfl)
      (fun k t ht ↦ by
        rw [openDomainVelTraj_apply]
        exact norm_openDomainGalerkinSol_le Ω a b u₀ (m_seq k) N ht)
      (fun k ↦ memLp_openDomainVelTraj Ω a b u₀ (m_seq k) N)
      huH_lim hw_unif
  exact ⟨u_cN, huc_weak, huc_cont, huc_ae_uH, fun h0 ↦ huc_zero_fn u₀ h0⟩

private lemma exists_horizon_leray_hopf_along_diag
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
    {m_seq : ℕ → ℕ}
    {u_H : ∀ N : ℕ, Lp (openDomainVelocitySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    {u_V : ∀ N : ℕ, Lp (openDomainEnergySpace Ω a b) 2 (volume.restrict (Icc (0 : ℝ) (N : ℝ)))}
    (h_diag : ∀ N : ℕ, HorizonSubseqProp Ω a b u₀ N m_seq (u_H N) (u_V N)) (N : ℕ) :
    ∃ u_cN : ℝ → openDomainVelocitySpace Ω a b,
      (∀ t ∈ Icc (0 : ℝ) (N : ℝ), ∀ y : openDomainVelocitySpace Ω a b,
        Tendsto (fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) N t, y⟫_ℝ)
          atTop (𝓝 ⟪u_cN t, y⟫_ℝ)) ∧
      u_cN 0 = u₀ ∧
      (∀ y : openDomainVelocitySpace Ω a b,
        ContinuousOn (fun t ↦ ⟪u_cN t, y⟫_ℝ) (Icc (0 : ℝ) (N : ℝ))) ∧
      (∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) (N : ℝ)),
        openDomainVelocityProj Ω a b (u_V N t) = u_cN t) ∧
      (∀ t ∈ Icc (0 : ℝ) (N : ℝ),
        ‖u_cN t‖ ^ 2 +
          2 * (∫ s in Icc (0 : ℝ) t,
            ‖((openDomainGradProj Ω a b).compLp (u_V N)) s‖ ^ 2) ≤ ‖u₀‖ ^ 2) ∧
      (∀ (φ : openDomainEnergySpace Ω a b) (η : ℝ → ℝ),
        ContDiffOn ℝ 1 η (Icc (0 : ℝ) (N : ℝ)) → η (N : ℝ) = 0 →
        -(∫ t in Icc (0 : ℝ) (N : ℝ),
            ⟪u_cN t, openDomainVelocityProj Ω a b φ⟫_ℝ *
              derivWithin η (Icc (0 : ℝ) (N : ℝ)) t) +
          (∫ t in Icc (0 : ℝ) (N : ℝ),
            ⟪((openDomainGradProj Ω a b).compLp (u_V N)) t,
              openDomainGradProj Ω a b φ⟫_ℝ * η t) +
          (∫ t in Icc (0 : ℝ) (N : ℝ),
            openDomainConvectionForm Ω a b (u_V N t) (u_V N t) φ * η t) =
          ⟪u₀, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0) := by
  obtain ⟨hm_mono, huH_lim, huV_weak, hw_unif⟩ := horizonSubseqProp_iff.mp (h_diag N)
  obtain ⟨hJ_vLp, hJuV_eq⟩ := openDomainVelocityProj_compLp_eq_of_weak Ω a b u₀ m_seq N
    huH_lim huV_weak
  obtain ⟨u_cN, huc_weak, huc_cont, huc_ae_uH, huc_zero_fn⟩ :=
    exists_horizon_weaklyContinuous_rep Ω a b u₀ m_seq N huH_lim hw_unif
  have h0_lim := tendsto_openDomainGalerkinSol_zero Ω a b u₀ hm_mono N
  have huc_ae_JV := ae_openDomainVelocityProj_eq_of_compLp_eq Ω a b N hJuV_eq huc_ae_uH
  have hJ_lim_vLp := openDomainVelocityProj_compLp_tendsto Ω a b u₀ m_seq N huH_lim hJ_vLp hJuV_eq
  exact ⟨u_cN, huc_weak, huc_zero_fn h0_lim, huc_cont, huc_ae_JV,
    fun t ht ↦ horizon_energy_ineq_along_diag Ω a b u₀ m_seq N huV_weak huc_weak ht,
    fun φ η hη hη_top ↦ weak_pde_on_Icc_of_limits Ω a b u₀ hm_mono N huV_weak
      hJ_lim_vLp huc_weak h0_lim φ η hη hη_top⟩

private lemma overlap_identification_along_diag
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b)
    {m_seq : ℕ → ℕ}
    {u_c : ℕ → ℝ → openDomainVelocitySpace Ω a b}
    (hweak : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc (0 : ℝ) (N : ℝ) →
      ∀ y : openDomainVelocitySpace Ω a b,
        Tendsto (fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) N t, y⟫_ℝ)
          atTop (𝓝 ⟪u_c N t, y⟫_ℝ))
    {N M : ℕ} (hNM : N ≤ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (N : ℝ)) :
    u_c N t = u_c M t := by
  have htM : t ∈ Icc (0 : ℝ) (M : ℝ) := Set.Icc_subset_Icc_right (Nat.cast_le.mpr hNM) ht
  refine ext_inner_right (𝕜 := ℝ) fun y ↦ ?_
  have hproj_eq : ∀ j : ℕ,
      ⟪u_c N t, hilbertBasisProj (openDomainVelocityBasis Ω a b)
          (openDomainSpectralFinset Ω a b) j y⟫_ℝ =
      ⟪u_c M t, hilbertBasisProj (openDomainVelocityBasis Ω a b)
          (openDomainSpectralFinset Ω a b) j y⟫_ℝ := fun j ↦ by
    let py := hilbertBasisProj (openDomainVelocityBasis Ω a b)
      (openDomainSpectralFinset Ω a b) j y
    have h1 := hweak N ht py
    have h2 := hweak M htM py
    have hseq :
        (fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) N t, py⟫_ℝ) =
        fun k ↦ ⟪openDomainVelTraj Ω a b u₀ (m_seq k) M t, py⟫_ℝ :=
      funext fun k ↦ by
        simp only [openDomainVelTraj_apply,
          openDomainGalerkinSol_eq_of_le Ω a b u₀ (m_seq k) hNM ht]
    rw [hseq] at h1
    exact tendsto_nhds_unique h1 h2
  have hlim_py : Tendsto
      (fun j ↦ hilbertBasisProj (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) j y) atTop (𝓝 y) :=
    tendsto_hilbertBasisProj_openDomainVelocityBasis Ω a b y
  have hl1 : Tendsto
      (fun j ↦ ⟪u_c N t, hilbertBasisProj (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) j y⟫_ℝ) atTop (𝓝 ⟪u_c N t, y⟫_ℝ) :=
    tendsto_const_nhds.inner hlim_py
  have hl2 : Tendsto
      (fun j ↦ ⟪u_c M t, hilbertBasisProj (openDomainVelocityBasis Ω a b)
        (openDomainSpectralFinset Ω a b) j y⟫_ℝ) atTop (𝓝 ⟪u_c M t, y⟫_ℝ) :=
    tendsto_const_nhds.inner hlim_py
  simp_rw [hproj_eq] at hl1
  exact tendsto_nhds_unique hl1 hl2

/-- Theorem 2.1 (`thm:open-domain-global`, global solution on a bounded open domain):
for every initial velocity $u_0 \in H_\Omega$, there exist a weakly continuous global path
$u_c : [0, \infty) \to H_\Omega$ and a family $u_V^N \in L^2([0, N]; V_\Omega)$ ($N \ge 0$)
satisfying $u_c(0) = u_0$, $J_\Omega u_V^N = u_c$ almost everywhere on $[0, N]$, the Leray--Hopf
energy inequality at every $t \in [0, N]$, and the weak Navier--Stokes formulation against all
$\varphi \in V_\Omega$ and $\eta \in C^1([0, N])$ with $\eta(N) = 0$. -/
theorem exists_openDomain_global_leray_hopf
    (Ω : Set (EuclVec 2)) (a b : Fin 2 → ℝ)
    (u₀ : openDomainVelocitySpace Ω a b) :
    ∃ (u_c : ℝ → openDomainVelocitySpace Ω a b)
      (u_V : ∀ N : ℕ, Lp (openDomainEnergySpace Ω a b) 2
        (volume.restrict (Set.Icc 0 (N : ℝ)))),
      u_c 0 = u₀ ∧
      (∀ y : openDomainVelocitySpace Ω a b,
        ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Ici 0)) ∧
      ∀ N : ℕ,
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 (N : ℝ)),
          openDomainVelocityProj Ω a b (u_V N t) = u_c t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (N : ℝ),
          ‖u_c t‖ ^ 2 +
            2 * (∫ s in Set.Icc 0 t,
              ‖((openDomainGradProj Ω a b).compLp (u_V N)) s‖ ^ 2) ≤ ‖u₀‖ ^ 2) ∧
        (∀ (φ : openDomainEnergySpace Ω a b) (η : ℝ → ℝ),
          ContDiffOn ℝ 1 η (Set.Icc 0 (N : ℝ)) → η (N : ℝ) = 0 →
          -(∫ t in Set.Icc 0 (N : ℝ),
              ⟪u_c t, openDomainVelocityProj Ω a b φ⟫_ℝ *
                derivWithin η (Set.Icc 0 (N : ℝ)) t) +
            (∫ t in Set.Icc 0 (N : ℝ),
              ⟪((openDomainGradProj Ω a b).compLp (u_V N)) t,
                openDomainGradProj Ω a b φ⟫_ℝ * η t) +
            (∫ t in Set.Icc 0 (N : ℝ),
              openDomainConvectionForm Ω a b (u_V N t) (u_V N t) φ * η t) =
            ⟪u₀, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0) := by
  obtain ⟨m_seq, _, u_V, h_diag⟩ := exists_diagonal_horizon_subseq Ω a b u₀
  choose u_cN huc_weak huc_0 huc_cont huc_ae huc_en huc_eq using
    fun N : ℕ ↦ exists_horizon_leray_hopf_along_diag Ω a b u₀ h_diag N
  let u_c : ℝ → openDomainVelocitySpace Ω a b := fun t ↦ u_cN (Nat.ceil (max t 0)) t
  have huc_agree : ∀ (N : ℕ) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) (N : ℝ) → u_c t = u_cN N t := by
    intro N t ht
    let K : ℕ := Nat.ceil (max t 0)
    have hmax : max t 0 = t := max_eq_left ht.1
    have hK_le_N : K ≤ N := Nat.ceil_le.mpr (by rw [hmax]; exact ht.2)
    have ht_K : t ∈ Set.Icc (0 : ℝ) (K : ℝ) := ⟨ht.1, by rw [← hmax]; exact Nat.le_ceil _⟩
    exact overlap_identification_along_diag Ω a b u₀ huc_weak hK_le_N ht_K
  refine ⟨u_c, u_V, ?_, ?_, fun N ↦ ?_⟩
  · rw [huc_agree 0 (Set.left_mem_Icc.mpr (by norm_num)), huc_0 0]
  · intro y t₀ ht₀
    let N : ℕ := Nat.ceil t₀ + 1
    have ht₀_lt : t₀ < (N : ℝ) := by
      have hceil : t₀ ≤ (Nat.ceil t₀ : ℝ) := Nat.le_ceil t₀
      have hsucc : ((Nat.ceil t₀ : ℝ) + 1) = (N : ℝ) := by dsimp [N]; push_cast; ring
      linarith
    have hnhds : Set.Icc (0 : ℝ) (N : ℝ) ∈ 𝓝[Set.Ici 0] t₀ :=
      mem_nhdsWithin.mpr ⟨Set.Iio (N : ℝ), isOpen_Iio, ht₀_lt,
        fun s ⟨hs_lt, hs_ge⟩ ↦ ⟨hs_ge, hs_lt.le⟩⟩
    have hcongr : Set.EqOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (fun t ↦ ⟪u_cN N t, y⟫_ℝ)
        (Set.Icc (0 : ℝ) (N : ℝ)) := fun t ht ↦ congrArg (⟪·, y⟫_ℝ) (huc_agree N ht)
    exact (((huc_cont N y).congr hcongr).continuousWithinAt
      (mem_of_mem_nhdsWithin ht₀ hnhds)).mono_of_mem_nhdsWithin hnhds
  · refine ⟨?_, fun t ht ↦ ?_, fun φ η hη hη_top ↦ ?_⟩
    · have hae_agree : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (N : ℝ)), u_c t = u_cN N t := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact huc_agree N ht
      have huc_ae_N : ∀ᵐ t ∂volume.restrict (Set.Icc 0 (N : ℝ)),
          openDomainVelocityProj Ω a b ((u_V N) t) = u_cN N t := huc_ae N
      filter_upwards [hae_agree, huc_ae_N] with t hagree h_ae
      exact h_ae.trans hagree.symm
    · rw [huc_agree N ht]; exact huc_en N t ht
    · have hcongr : Set.EqOn
          (fun t ↦ ⟪u_c t, openDomainVelocityProj Ω a b φ⟫_ℝ *
            derivWithin η (Set.Icc 0 (N : ℝ)) t)
          (fun t ↦ ⟪u_cN N t, openDomainVelocityProj Ω a b φ⟫_ℝ *
            derivWithin η (Set.Icc 0 (N : ℝ)) t)
          (Set.Icc 0 (N : ℝ)) := fun t ht ↦ by dsimp only; rw [huc_agree N ht]
      rw [setIntegral_congr_fun measurableSet_Icc hcongr]
      exact huc_eq N φ η hη hη_top

/-- Intrinsic global Leray--Hopf existence and nontriviality on any nonempty bounded open planar
domain $\Omega \subset \mathbb{R}^2$, constructing an enclosing rectangle $Q$ with
$\overline{\Omega} \subset Q^\circ$. -/
theorem exists_openDomain_global_leray_hopf_of_isBounded
    {Ω : Set (EuclVec 2)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) :
    ∃ (a b : Fin 2 → ℝ),
      (∀ i, a i < b i) ∧
      closure Ω ⊆ boxInterior a b ∧
      (∃ u₀ : openDomainVelocitySpace Ω a b, u₀ ≠ 0) ∧
      ∀ u₀ : openDomainVelocitySpace Ω a b,
        ∃ (u_c : ℝ → openDomainVelocitySpace Ω a b)
          (u_V : ∀ N : ℕ, Lp (openDomainEnergySpace Ω a b) 2
            (volume.restrict (Set.Icc 0 (N : ℝ)))),
          u_c 0 = u₀ ∧
          (∀ y : openDomainVelocitySpace Ω a b,
            ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Ici 0)) ∧
          ∀ N : ℕ,
            (∀ᵐ t ∂volume.restrict (Set.Icc 0 (N : ℝ)),
              openDomainVelocityProj Ω a b (u_V N t) = u_c t) ∧
            (∀ t ∈ Set.Icc (0 : ℝ) (N : ℝ),
              ‖u_c t‖ ^ 2 +
                2 * (∫ s in Set.Icc 0 t,
                  ‖((openDomainGradProj Ω a b).compLp (u_V N)) s‖ ^ 2) ≤ ‖u₀‖ ^ 2) ∧
            (∀ (φ : openDomainEnergySpace Ω a b) (η : ℝ → ℝ),
              ContDiffOn ℝ 1 η (Set.Icc 0 (N : ℝ)) → η (N : ℝ) = 0 →
              -(∫ t in Set.Icc 0 (N : ℝ),
                  ⟪u_c t, openDomainVelocityProj Ω a b φ⟫_ℝ *
                    derivWithin η (Set.Icc 0 (N : ℝ)) t) +
                (∫ t in Set.Icc 0 (N : ℝ),
                  ⟪((openDomainGradProj Ω a b).compLp (u_V N)) t,
                    openDomainGradProj Ω a b φ⟫_ℝ * η t) +
                (∫ t in Set.Icc 0 (N : ℝ),
                  openDomainConvectionForm Ω a b (u_V N t) (u_V N t) φ * η t) =
                ⟪u₀, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0) := by
  obtain ⟨a, b, hab, hcl⟩ := exists_enclosing_box hΩ_bdd
  have hΩ_sub : Ω ⊆ boxInterior a b := subset_closure.trans hcl
  obtain ⟨u, Du, hu_smooth, hu_cs, hu_ts, hcore, hDu_eq, hpos⟩ :=
    exists_nonzero_solenoidal_core_supported_in_open a b hΩ_open hΩ_ne hΩ_sub
  have hc : IsOpenDomainSolenoidalCore Ω u Du := by
    rw [isOpenDomainSolenoidalCore_iff]
    refine ⟨hu_smooth.of_le (by simp), hu_cs, hu_ts, hDu_eq, fun x ↦ ?_⟩
    by_cases hx : x ∈ boxIcc a b
    · exact (isBoxSolenoidalCore_iff.mp hcore).2.2.2.2.2.1 x hx
    · have hu_ev : u =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp fun hx_ts ↦
        hx ((hu_ts.trans (hΩ_sub.trans (boxInterior_subset_boxIcc a b))) hx_ts)
      have h0 : (0 : EuclVec 2 → EuclVec 2) = fun _ ↦ 0 := rfl
      rw [← hDu_eq x, hu_ev.fderiv_eq, h0, fderiv_const_apply, ← jacobianMatrixCLM_apply,
        ← matrixTraceCLM_apply, map_zero, map_zero]
  let v₀ : openDomainEnergySpace Ω a b := hc.toEnergySpace hΩ_sub
  let u₀ : openDomainVelocitySpace Ω a b := openDomainVelocityProj Ω a b v₀
  have hnorm_sq : ‖u₀‖ ^ 2 = ∫ x in boxIcc a b, ‖u x‖ ^ 2 := by
    change ‖(u₀ : BoxL2Vec a b)‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂(boxMeasure a b)
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hc.isBoxSolenoidalCore hΩ_sub).memLp_vel.coeFn_toLp] with x hx
    have hu₀_val : (u₀ : BoxL2Vec a b) = (hc.isBoxSolenoidalCore hΩ_sub).memLp_vel.toLp u := by
      dsimp only [u₀, v₀]
      rw [coe_openDomainVelocityProj_apply, IsOpenDomainSolenoidalCore.coe_toEnergySpace]
      rfl
    rw [hu₀_val, hx, real_inner_self_eq_norm_sq]
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hnorm_sq; linarith
  exact ⟨a, b, hab, hcl, ⟨u₀, hu₀_ne⟩, exists_openDomain_global_leray_hopf Ω a b⟩

/-- Concrete intended-domain non-vacuity on the open unit disc
$\Omega = B(0, 1) \subset \mathbb{R}^2$: there exist an enclosing rectangle $Q$ with
$\overline{B(0, 1)} \subset Q^\circ$, a nonzero solenoidal initial velocity
$u_0 \in H_{B(0, 1)}$, and a nontrivial global Leray--Hopf weak solution $(u_c, u_V^N)$ on
$[0, \infty)$ attaining $u_c(0) = u_0 \ne 0$. -/
theorem exists_openUnitDisc_nontrivial_global_leray_hopf :
    let Ω : Set (EuclVec 2) := Metric.ball (0 : EuclVec 2) 1
    ∃ (a b : Fin 2 → ℝ) (u₀ : openDomainVelocitySpace Ω a b)
      (u_c : ℝ → openDomainVelocitySpace Ω a b)
      (u_V : ∀ N : ℕ, Lp (openDomainEnergySpace Ω a b) 2
        (volume.restrict (Set.Icc 0 (N : ℝ)))),
      (∀ i, a i < b i) ∧
      closure Ω ⊆ boxInterior a b ∧
      u₀ ≠ 0 ∧
      u_c 0 = u₀ ∧
      (∀ y : openDomainVelocitySpace Ω a b,
        ContinuousOn (fun t ↦ ⟪u_c t, y⟫_ℝ) (Set.Ici 0)) ∧
      ∀ N : ℕ,
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 (N : ℝ)),
          openDomainVelocityProj Ω a b (u_V N t) = u_c t) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (N : ℝ),
          ‖u_c t‖ ^ 2 +
            2 * (∫ s in Set.Icc 0 t,
              ‖((openDomainGradProj Ω a b).compLp (u_V N)) s‖ ^ 2) ≤ ‖u₀‖ ^ 2) ∧
        (∀ (φ : openDomainEnergySpace Ω a b) (η : ℝ → ℝ),
          ContDiffOn ℝ 1 η (Set.Icc 0 (N : ℝ)) → η (N : ℝ) = 0 →
          -(∫ t in Set.Icc 0 (N : ℝ),
              ⟪u_c t, openDomainVelocityProj Ω a b φ⟫_ℝ *
                derivWithin η (Set.Icc 0 (N : ℝ)) t) +
            (∫ t in Set.Icc 0 (N : ℝ),
              ⟪((openDomainGradProj Ω a b).compLp (u_V N)) t,
                openDomainGradProj Ω a b φ⟫_ℝ * η t) +
            (∫ t in Set.Icc 0 (N : ℝ),
              openDomainConvectionForm Ω a b (u_V N t) (u_V N t) φ * η t) =
            ⟪u₀, openDomainVelocityProj Ω a b φ⟫_ℝ * η 0) := by
  dsimp only
  let Ω : Set (EuclVec 2) := Metric.ball (0 : EuclVec 2) 1
  obtain ⟨a, b, hab, hcl, ⟨u₀, hu₀⟩, hsol⟩ :=
    exists_openDomain_global_leray_hopf_of_isBounded
      Metric.isOpen_ball ⟨0, Metric.mem_ball_self zero_lt_one⟩ Metric.isBounded_ball
  obtain ⟨u_c, u_V, h0, hcont, hN⟩ := hsol u₀
  exact ⟨a, b, u₀, u_c, u_V, hab, hcl, hu₀, h0, hcont, hN⟩

end Papers.arxiv_2609_33033
