module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh
   Nguyen, Tuan-Vu Truong, Symeon Shatzinotas, "Performance Analysis and Sensing-Aware Resource
   Allocation for Full-Duplex Massive MIMO ISCC Networks", arXiv:2610.10598,
   https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vo Phi Son, Van-Dinh Nguyen,
Nhan Thanh Nguyen, Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas),
"Performance Analysis and Sensing-Aware Resource Allocation for Full-Duplex
Massive MIMO ISCC Networks", arXiv:2610.10598 (v1),
https://arxiv.org/abs/2610.10598. Original paper copyright (c) 2026 the
author(s), licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2610_10598/README.md.
-/

public import Papers.arxiv_2610_10598.SystemModel
public import Papers.arxiv_2610_10598.ScaSurrogates
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Sensing-Aware Resource Allocation for Full-Duplex Massive MIMO ISCC Networks

This module formalizes the resource allocation problem formulations, SCA algorithm soundness and
convergence, computational complexity dimensions, half-duplex benchmark, and coupled multi-antenna
intended-domain witness from Sections IV and V of Vo Phi Son, Van-Dinh Nguyen, Nhan Thanh Nguyen,
Tuan-Vu Truong, and Symeon Shatzinotas (S. Chatzinotas), *Performance Analysis and Sensing-Aware
Resource Allocation for Full-Duplex Massive MIMO ISCC Networks*
(`main_1stSubmission.tex`, `arXiv:2610.10598v1`).

## Main declarations (`namespace Papers.arxiv_2610_10598`)

- **Original and relaxed problem exact feasibility equivalence** (`\label{eq:Main}` and
  `\label{eq:Main_relax}`, Sections IV-A and IV-B):
  `IsFeasibleResourceAlloc`, `IsFeasibleRelaxedAlloc`,
  `IsFeasibleRelaxedAlloc.toIsFeasibleResourceAlloc`,
  `IsFeasibleRelaxedAlloc.avgE2eLatency_le`,
  `IsFeasibleResourceAlloc.toIsFeasibleRelaxedAlloc`,
  `avgRelaxedE2eLatency_eq_avgE2eLatency_of_inv`.
- **Convex SCA subproblem, self-feasibility, and Algorithm 1
  monotone convergence** (Sections IV-B and IV-C):
  `IsFeasibleScaSubproblem`, `IsFeasibleScaSubproblem.toIsFeasibleRelaxedAlloc`,
  `IsFeasibleScaSubproblem.toIsFeasibleResourceAlloc`,
  `IsFeasibleRelaxedAlloc.toIsFeasibleScaSubproblem_self`,
  `avgE2eLatency_le_avgScaE2eLatency`, `avgRelaxedE2eLatency_next_le_curr`,
  `exists_limit_of_sca_iterates`.
- **Complexity dimensions, half-duplex ISCC benchmark, and coupled Table I witness**
  (Sections IV-C and V):
  `scaScalarVarCount`, `scaConstraintCount`, `hdMecUplinkRate`, `hdCommUplinkRate`,
  `hdSensingInterfNoiseCov`, `hdE2eLatency`,
  `hdMecUplinkRate_eq_half_mecUplinkRate_of_zero_radar`,
  `hdCommUplinkRate_eq_half_commUplinkRate_of_zero_radar`,
  `exists_intendedDomain_feasibleResourceAlloc`.

## Source correspondence

- **Section IV-A** (`\label{subsec_Problem_main}`, lines 311–322,
  constraints `\label{eq:Mainb}`–`\label{eq:Mainh}`): `IsFeasibleResourceAlloc`.
- **Section IV-B** (`\label{subsection_proposed_solution}`, lines 325–441):
  - Relaxed problem (`\label{eq:Main_relax}`, lines 340–346,
    `\label{eq:Main_relaxa}`–`\label{eq:Main_relaxc}`):
    `IsFeasibleRelaxedAlloc`, `IsFeasibleRelaxedAlloc.toIsFeasibleResourceAlloc`,
    `IsFeasibleResourceAlloc.toIsFeasibleRelaxedAlloc`.
  - Convex SCA subproblem (`\label{eq:Main_convex}`, lines 418–423,
    `\label{eq:Main_convexa}`–`\label{eq:Main_convexb}`) and Algorithm 1:
    `IsFeasibleScaSubproblem`, `IsFeasibleScaSubproblem.toIsFeasibleRelaxedAlloc`,
    `IsFeasibleScaSubproblem.toIsFeasibleResourceAlloc`,
    `IsFeasibleRelaxedAlloc.toIsFeasibleScaSubproblem_self`,
    `avgE2eLatency_le_avgScaE2eLatency`, `avgRelaxedE2eLatency_next_le_curr`,
    `exists_limit_of_sca_iterates`.
- **Section IV-C** (`\label{subsec_complexity_analysis}`, line 444):
  `scaScalarVarCount`, `scaConstraintCount`.
- **Section V-A and Section V-B** (`\label{sec_simulation_setup}`,
  lines 448–485, Table I): `hdMecUplinkRate`, `hdCommUplinkRate`, `hdSensingInterfNoiseCov`,
  `hdE2eLatency`, `hdMecUplinkRate_eq_half_mecUplinkRate_of_zero_radar`,
  `exists_intendedDomain_feasibleResourceAlloc`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_10598

open scoped BigOperators Matrix

/-! ### Sections IV-A & IV-B: Resource Allocation Problem and Exact Slack Equivalence -/

/-- Joint feasibility predicate for the nonconvex ISCC resource allocation problem. -/
def IsFeasibleResourceAlloc {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B τ_p T_s : ℝ) (L N_t N_rh N_rv : ℕ)
    (ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ)
    (ξ_com ε_com β_com P_com_max : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ)
    (φ_MEC p_MEC f_MEC : K_MEC → ℝ) (p_com : K_com → ℝ) (ρ : ℝ) : Prop :=
  (∀ k : K_MEC, e2eLatency (pilotDuration τ_p T_s) (φ_MEC k) (D_MEC k) (C_MEC k) (f_ue k)
      (mecUplinkRate B (N_rh * N_rv) N_t p_MEC ξ_MEC ε_MEC p_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k) (f_MEC k) ≤ T_max k) ∧
  (∀ k : K_MEC, totalMecEnergy (μ_MEC k) (φ_MEC k) (C_MEC k) (f_ue k) (p_MEC k) (D_MEC k)
      (mecUplinkRate B (N_rh * N_rv) N_t p_MEC ξ_MEC ε_MEC p_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k) (ϑ_MEC k) τ_p T_s ≤ E_max k) ∧
  (∀ k' : K_com, R_min ≤ commUplinkRate B (N_rh * N_rv) N_t p_MEC ε_MEC p_com ξ_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k') ∧
  alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ ≤ Φ_θ_0 ∧
  alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ ≤ Φ_φ_0 ∧
  (∀ k : K_MEC, 0 < f_MEC k) ∧ (∑ k : K_MEC, f_MEC k) ≤ F_es_max ∧ (0 < ρ ∧ ρ ≤ P_AP_max) ∧
  (∀ k : K_MEC, 0 ≤ p_MEC k ∧ p_MEC k ≤ P_MEC_max k) ∧
  (∀ k' : K_com, 0 ≤ p_com k' ∧ p_com k' ≤ P_com_max k') ∧
  (∀ k : K_MEC, 0 ≤ φ_MEC k ∧ φ_MEC k ≤ 1)

/-- Feasibility predicate for the slack-variable reformulated resource allocation problem with
inverse-rate slacks $\boldsymbol{\varrho}$. -/
def IsFeasibleRelaxedAlloc {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B τ_p T_s : ℝ) (L N_t N_rh N_rv : ℕ)
    (ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ)
    (ξ_com ε_com β_com P_com_max : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ)
    (φ_MEC p_MEC f_MEC ϱ_MEC : K_MEC → ℝ) (p_com : K_com → ℝ) (ρ : ℝ) : Prop :=
  (∀ k : K_MEC, relaxedE2eLatency (pilotDuration τ_p T_s) (φ_MEC k) (ϱ_MEC k) (D_MEC k) (C_MEC k)
      (f_ue k) (f_MEC k) ≤ T_max k) ∧
  (∀ k : K_MEC, relaxedMecEnergy (μ_MEC k) (φ_MEC k) (C_MEC k) (f_ue k) (p_MEC k) (ϱ_MEC k)
      (D_MEC k) (ϑ_MEC k) τ_p T_s ≤ E_max k) ∧
  (∀ k : K_MEC, 0 < ϱ_MEC k ∧ 1 / ϱ_MEC k ≤ mecUplinkRate B (N_rh * N_rv) N_t p_MEC ξ_MEC
      ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k) ∧
  (∀ k' : K_com, R_min ≤ commUplinkRate B (N_rh * N_rv) N_t p_MEC ε_MEC p_com ξ_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k') ∧
  alignedCrlbTheta L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq θ φ ρ ≤ Φ_θ_0 ∧
  alignedCrlbPhi L N_t N_rh N_rv p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq φ ρ ≤ Φ_φ_0 ∧
  (∀ k : K_MEC, 0 < f_MEC k) ∧ (∑ k : K_MEC, f_MEC k) ≤ F_es_max ∧ (0 < ρ ∧ ρ ≤ P_AP_max) ∧
  (∀ k : K_MEC, 0 ≤ p_MEC k ∧ p_MEC k ≤ P_MEC_max k) ∧
  (∀ k' : K_com, 0 ≤ p_com k' ∧ p_com k' ≤ P_com_max k') ∧
  (∀ k : K_MEC, 0 ≤ φ_MEC k ∧ φ_MEC k ≤ 1)

/-- Any feasible solution of the slack-reformulated problem projects to a feasible solution of the
original nonconvex resource allocation problem. -/
theorem IsFeasibleRelaxedAlloc.toIsFeasibleResourceAlloc
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B τ_p T_s : ℝ} {L N_t N_rh N_rv : ℕ}
    {ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ}
    {ξ_com ε_com β_com P_com_max : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ}
    {φ_MEC p_MEC f_MEC ϱ_MEC : K_MEC → ℝ} {p_com : K_com → ℝ} {ρ : ℝ}
    (hD : ∀ k, 0 ≤ D_MEC k)
    (h : IsFeasibleRelaxedAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ) :
    IsFeasibleResourceAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC p_com ρ := by
  rcases h with ⟨hT, hE, hϱ, hRcm, hθ, hφ, hf_pos, hf_sum, hρ, hp_MEC, hp_com, hφ_MEC⟩
  refine ⟨fun k ↦ le_trans (e2eLatency_le_relaxedE2eLatency (hφ_MEC k).1 (hD k) (hϱ k).1 (hϱ k).2)
    (hT k), fun k ↦ le_trans (totalMecEnergy_le_relaxedMecEnergy (hp_MEC k).1 (hφ_MEC k).1 (hD k)
    (hϱ k).1 (hϱ k).2) (hE k), hRcm, hθ, hφ, hf_pos, hf_sum, hρ, hp_MEC, hp_com, hφ_MEC⟩

/-- For any feasible solution of the slack-reformulated problem, the true average end-to-end
latency is bounded above by the relaxed average end-to-end latency. -/
theorem IsFeasibleRelaxedAlloc.avgE2eLatency_le
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B τ_p T_s : ℝ} {L N_t N_rh N_rv : ℕ}
    {ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ}
    {ξ_com ε_com β_com P_com_max : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ}
    {φ_MEC p_MEC f_MEC ϱ_MEC : K_MEC → ℝ} {p_com : K_com → ℝ} {ρ : ℝ}
    (hD : ∀ k, 0 ≤ D_MEC k)
    (h : IsFeasibleRelaxedAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ) :
    avgE2eLatency (fun k ↦ e2eLatency (pilotDuration τ_p T_s) (φ_MEC k) (D_MEC k) (C_MEC k)
        (f_ue k) (mecUplinkRate B (N_rh * N_rv) N_t p_MEC ξ_MEC ε_MEC p_com ε_com
          α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k) (f_MEC k)) ≤
      avgE2eLatency (fun k ↦ relaxedE2eLatency (pilotDuration τ_p T_s) (φ_MEC k) (ϱ_MEC k)
        (D_MEC k) (C_MEC k) (f_ue k) (f_MEC k)) := by
  rcases h with ⟨_, _, hϱ, _, _, _, _, _, _, _, _, hφ_MEC⟩
  exact avgE2eLatency_mono fun k ↦
    e2eLatency_le_relaxedE2eLatency (hφ_MEC k).1 (hD k) (hϱ k).1 (hϱ k).2

/-- Exact converse lifting: any feasible solution of the original resource allocation problem with
strictly positive MEC uplink rates lifts via $\varrho_k = 1 / R_k^{\mathtt{cp}}$ to a feasible
solution of the slack-reformulated problem. -/
theorem IsFeasibleResourceAlloc.toIsFeasibleRelaxedAlloc
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B τ_p T_s : ℝ} {L N_t N_rh N_rv : ℕ}
    {ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ}
    {ξ_com ε_com β_com P_com_max : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ}
    {φ_MEC p_MEC f_MEC : K_MEC → ℝ} {p_com : K_com → ℝ} {ρ : ℝ}
    (hR_pos : ∀ k : K_MEC, 0 < mecUplinkRate B (N_rh * N_rv) N_t p_MEC ξ_MEC ε_MEC p_com ε_com
      α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k)
    (h : IsFeasibleResourceAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC p_com ρ) :
    IsFeasibleRelaxedAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC
      (fun k ↦ 1 / mecUplinkRate B (N_rh * N_rv) N_t p_MEC ξ_MEC ε_MEC p_com ε_com
        α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k) p_com ρ := by
  rcases h with ⟨hT, hE, hRcm, hθ, hφ, hf_pos, hf_sum, hρ, hp_MEC, hp_com, hφ_MEC⟩
  refine ⟨fun k ↦ by rw [relaxedE2eLatency_eq_e2eLatency_of_inv]; exact hT k,
    fun k ↦ by rw [relaxedMecEnergy_eq_totalMecEnergy_of_inv]; exact hE k,
    fun k ↦ ⟨one_div_pos.mpr (hR_pos k), by rw [one_div_one_div]⟩,
    hRcm, hθ, hφ, hf_pos, hf_sum, hρ, hp_MEC, hp_com, hφ_MEC⟩

/-- Setting $\varrho_k = 1 / R_k$ preserves the average end-to-end latency objective identically. -/
theorem avgRelaxedE2eLatency_eq_avgE2eLatency_of_inv {K_MEC : Type*} [Fintype K_MEC]
    (t_p : ℝ) (φ_MEC D_MEC C_MEC f_ue R_MEC f_MEC : K_MEC → ℝ) :
    avgE2eLatency (fun k ↦ relaxedE2eLatency t_p (φ_MEC k) (1 / R_MEC k) (D_MEC k) (C_MEC k)
        (f_ue k) (f_MEC k)) =
      avgE2eLatency (fun k ↦ e2eLatency t_p (φ_MEC k) (D_MEC k) (C_MEC k) (f_ue k)
        (R_MEC k) (f_MEC k)) := by
  congr 1; ext k; exact relaxedE2eLatency_eq_e2eLatency_of_inv t_p _ _ _ _ _ _

/-! ### Sections IV-B & IV-C: Convex SCA Subproblem, Soundness, and Monotone Convergence -/

/-- Feasibility predicate for the convex SCA subproblem linearized around the current iterate
$(\boldsymbol{\varphi}_0, \boldsymbol{p}_0, \rho_0, \boldsymbol{f}_0, \boldsymbol{\varrho}_0)$. -/
def IsFeasibleScaSubproblem {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B τ_p T_s : ℝ) (L N_t N_rh N_rv : ℕ)
    (ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ)
    (ξ_com ε_com β_com P_com_max : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ)
    (φ_0 p_MEC_0 f_0 ϱ_0 : K_MEC → ℝ) (p_com_0 : K_com → ℝ) (ρ_0 : ℝ)
    (φ_MEC p_MEC f_MEC ϱ_MEC : K_MEC → ℝ) (p_com : K_com → ℝ) (ρ : ℝ) : Prop :=
  (∀ k : K_MEC, scaE2eLatency (pilotDuration τ_p T_s) (D_MEC k) (C_MEC k) (f_ue k)
      (φ_0 k) (ϱ_0 k) (f_0 k) (φ_MEC k) (ϱ_MEC k) (f_MEC k) ≤ T_max k) ∧
  (∀ k : K_MEC, scaMecEnergy (μ_MEC k) (C_MEC k) (f_ue k) (D_MEC k) (ϑ_MEC k) τ_p T_s
      (p_MEC_0 k) (φ_0 k) (ϱ_0 k) (p_MEC k) (φ_MEC k) (ϱ_MEC k) ≤ E_max k) ∧
  (∀ k : K_MEC, 0 < ϱ_MEC k ∧ 1 / ϱ_MEC k ≤ scaMecUplinkRate B (N_rh * N_rv) N_t p_MEC_0 p_MEC
      ξ_MEC ε_MEC p_com_0 p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq k) ∧
  (∀ k' : K_com, R_min ≤ scaCommUplinkRate B (N_rh * N_rv) N_t p_MEC_0 p_MEC ε_MEC p_com_0 p_com
      ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ_0 ρ σ_c_sq k') ∧
  affineSensingLhs (crlbDeltaTheta L N_t N_rh N_rv α_sq θ φ) Φ_θ_0
    (uplinkSensingInterf p_MEC β_MEC p_com β_com) χ_SI σ_c_sq ρ ≤ 0 ∧
  affineSensingLhs (crlbDeltaPhi L N_t N_rh N_rv α_sq φ) Φ_φ_0
    (uplinkSensingInterf p_MEC β_MEC p_com β_com) χ_SI σ_c_sq ρ ≤ 0 ∧
  (∀ k : K_MEC, f_0 k / 2 < f_MEC k) ∧ (∑ k : K_MEC, f_MEC k) ≤ F_es_max ∧ (0 < ρ ∧ ρ ≤ P_AP_max) ∧
  (∀ k : K_MEC, 0 < p_MEC k ∧ p_MEC k ≤ P_MEC_max k) ∧
  (∀ k' : K_com, 0 < p_com k' ∧ p_com k' ≤ P_com_max k') ∧
  (∀ k : K_MEC, 0 ≤ φ_MEC k ∧ φ_MEC k ≤ 1)

/-- Every feasible solution of the convex SCA subproblem is feasible for the slack-reformulated
resource allocation problem. -/
theorem IsFeasibleScaSubproblem.toIsFeasibleRelaxedAlloc
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B τ_p T_s : ℝ} {L N_t N_rh N_rv : ℕ}
    {ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ}
    {ξ_com ε_com β_com P_com_max : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ}
    {φ_0 p_MEC_0 f_0 ϱ_0 : K_MEC → ℝ} {p_com_0 : K_com → ℝ} {ρ_0 : ℝ}
    {φ_MEC p_MEC f_MEC ϱ_MEC : K_MEC → ℝ} {p_com : K_com → ℝ} {ρ : ℝ}
    (hB : 0 ≤ B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_rh * N_rv)
    (hD : ∀ k, 0 ≤ D_MEC k) (hC : ∀ k, 0 ≤ C_MEC k)
    (hξ_MEC : ∀ k, 0 < ξ_MEC k) (hε_MEC : ∀ k, 0 ≤ ε_MEC k)
    (hξ_com : ∀ k', 0 < ξ_com k') (hε_com : ∀ k', 0 ≤ ε_com k')
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI) (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V)
    (hσ : 0 < σ_c_sq) (hΦθ : 0 < Φ_θ_0) (hΦφ : 0 < Φ_φ_0)
    (hφ0 : ∀ k, 0 < φ_0 k) (hp_MEC_0 : ∀ k, 0 < p_MEC_0 k) (hp_com_0 : ∀ k', 0 < p_com_0 k')
    (hρ0 : 0 ≤ ρ_0) (hf0 : ∀ k, 0 < f_0 k) (hϱ0 : ∀ k, 0 < ϱ_0 k)
    (h : IsFeasibleScaSubproblem B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max
      φ_0 p_MEC_0 f_0 ϱ_0 p_com_0 ρ_0 φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ) :
    IsFeasibleRelaxedAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ := by
  rcases h with
    ⟨hT, hE, hϱ, hRcm, hθ_aff, hφ_aff, hf_half, hf_sum, hρ, hp_MEC, hp_com, hφ_MEC⟩
  have hI0 : 0 < interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq := by
    have h1 := interUserErrorInterf_nonneg (fun k ↦ (hp_MEC_0 k).le) hε_MEC
      (fun k' ↦ (hp_com_0 k').le) hε_com
    have h2 := radarCrossInterf_nonneg (N_t := N_t) hα hχ hκ hDH hDV hρ0
    linarith
  have hI : 0 < interUserErrorInterf p_MEC ε_MEC p_com ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ + σ_c_sq := by
    have h1 := interUserErrorInterf_nonneg (fun k ↦ (hp_MEC k).1.le) hε_MEC
      (fun k' ↦ (hp_com k').1.le) hε_com
    have h2 := radarCrossInterf_nonneg (N_t := N_t) hα hχ hκ hDH hDV hρ.1.le
    linarith
  refine ⟨fun k ↦ le_trans (relaxedE2eLatency_le_scaE2eLatency (hD k) (hC k) (hφ0 k) (hϱ0 k)
    (hf0 k) (hf_half k)) (hT k),
    fun k ↦ le_trans (relaxedMecEnergy_le_scaMecEnergy (hD k) (hp_MEC_0 k) (hφ0 k) (hϱ0 k)
      (hp_MEC k).1.le (hφ_MEC k).1 (hϱ k).1.le) (hE k),
    fun k ↦ ⟨(hϱ k).1, le_trans (hϱ k).2 (scaMecUplinkRate_le_mecUplinkRate hB hNr (hp_MEC_0 k)
      (hp_MEC k).1 (hξ_MEC k) hI0 hI)⟩,
    fun k' ↦ le_trans (hRcm k') (scaCommUplinkRate_le_commUplinkRate hB hNr (hp_com_0 k')
      (hp_com k').1 (hξ_com k') hI0 hI),
    (alignedCrlbTheta_le_iff_affineSensingLhs_nonpos hρ.1 hΦθ).mpr hθ_aff,
    (alignedCrlbPhi_le_iff_affineSensingLhs_nonpos hρ.1 hΦφ).mpr hφ_aff,
    fun k ↦ lt_trans (half_pos (hf0 k)) (hf_half k), hf_sum, hρ,
    fun k ↦ ⟨(hp_MEC k).1.le, (hp_MEC k).2⟩,
    fun k' ↦ ⟨(hp_com k').1.le, (hp_com k').2⟩, hφ_MEC⟩

/-- Every feasible solution of the convex SCA subproblem projects to a feasible solution of the
original nonconvex resource allocation problem. -/
theorem IsFeasibleScaSubproblem.toIsFeasibleResourceAlloc
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B τ_p T_s : ℝ} {L N_t N_rh N_rv : ℕ}
    {ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ}
    {ξ_com ε_com β_com P_com_max : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ}
    {φ_0 p_MEC_0 f_0 ϱ_0 : K_MEC → ℝ} {p_com_0 : K_com → ℝ} {ρ_0 : ℝ}
    {φ_MEC p_MEC f_MEC ϱ_MEC : K_MEC → ℝ} {p_com : K_com → ℝ} {ρ : ℝ}
    (hB : 0 ≤ B) (hNr : Fintype.card K_MEC + Fintype.card K_com < N_rh * N_rv)
    (hD : ∀ k, 0 ≤ D_MEC k) (hC : ∀ k, 0 ≤ C_MEC k)
    (hξ_MEC : ∀ k, 0 < ξ_MEC k) (hε_MEC : ∀ k, 0 ≤ ε_MEC k)
    (hξ_com : ∀ k', 0 < ξ_com k') (hε_com : ∀ k', 0 ≤ ε_com k')
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI) (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V)
    (hσ : 0 < σ_c_sq) (hΦθ : 0 < Φ_θ_0) (hΦφ : 0 < Φ_φ_0)
    (hφ0 : ∀ k, 0 < φ_0 k) (hp_MEC_0 : ∀ k, 0 < p_MEC_0 k) (hp_com_0 : ∀ k', 0 < p_com_0 k')
    (hρ0 : 0 ≤ ρ_0) (hf0 : ∀ k, 0 < f_0 k) (hϱ0 : ∀ k, 0 < ϱ_0 k)
    (h : IsFeasibleScaSubproblem B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max
      φ_0 p_MEC_0 f_0 ϱ_0 p_com_0 ρ_0 φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ) :
    IsFeasibleResourceAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC p_com ρ :=
  (h.toIsFeasibleRelaxedAlloc hB hNr hD hC hξ_MEC hε_MEC hξ_com hε_com
    hα hχ hκ hDH hDV hσ hΦθ hΦφ hφ0 hp_MEC_0 hp_com_0 hρ0 hf0 hϱ0).toIsFeasibleResourceAlloc hD

/-- Self-feasibility of the SCA subproblem: any strictly positive feasible iterate of the
slack-reformulated problem is feasible for the convex SCA subproblem linearized at itself. -/
theorem IsFeasibleRelaxedAlloc.toIsFeasibleScaSubproblem_self
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    {B τ_p T_s : ℝ} {L N_t N_rh N_rv : ℕ}
    {ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : K_MEC → ℝ}
    {ξ_com ε_com β_com P_com_max : K_com → ℝ}
    {α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ}
    {φ_0 p_MEC_0 f_0 ϱ_0 : K_MEC → ℝ} {p_com_0 : K_com → ℝ} {ρ_0 : ℝ}
    (hNr : Fintype.card K_MEC + Fintype.card K_com < N_rh * N_rv)
    (hξ_MEC : ∀ k, 0 < ξ_MEC k) (hε_MEC : ∀ k, 0 ≤ ε_MEC k)
    (hξ_com : ∀ k', 0 < ξ_com k') (hε_com : ∀ k', 0 ≤ ε_com k')
    (hα : 0 ≤ α_sq) (hχ : 0 ≤ χ_SI) (hκ : 0 ≤ κ_SI) (hDH : 0 ≤ D_H) (hDV : 0 ≤ D_V)
    (hσ : 0 < σ_c_sq) (hΦθ : 0 < Φ_θ_0) (hΦφ : 0 < Φ_φ_0)
    (hφ0 : ∀ k, 0 < φ_0 k) (hp_MEC_0 : ∀ k, 0 < p_MEC_0 k) (hp_com_0 : ∀ k', 0 < p_com_0 k')
    (h : IsFeasibleRelaxedAlloc B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_0 p_MEC_0 f_0 ϱ_0 p_com_0 ρ_0) :
    IsFeasibleScaSubproblem B τ_p T_s L N_t N_rh N_rv
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq θ φ
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max
      φ_0 p_MEC_0 f_0 ϱ_0 p_com_0 ρ_0 φ_0 p_MEC_0 f_0 ϱ_0 p_com_0 ρ_0 := by
  rcases h with ⟨hT, hE, hϱ, hRcm, hθ, hφ, hf_pos, hf_sum, hρ, hp_MEC, hp_com, hφ_MEC⟩
  have hI0 : 0 < interUserErrorInterf p_MEC_0 ε_MEC p_com_0 ε_com +
      radarCrossInterf N_t α_sq χ_SI κ_SI D_H D_V ρ_0 + σ_c_sq := by
    have h1 := interUserErrorInterf_nonneg (fun k ↦ (hp_MEC_0 k).le) hε_MEC
      (fun k' ↦ (hp_com_0 k').le) hε_com
    have h2 := radarCrossInterf_nonneg (N_t := N_t) hα hχ hκ hDH hDV hρ.1.le
    linarith
  refine ⟨fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_, fun k' ↦ ?_,
    (alignedCrlbTheta_le_iff_affineSensingLhs_nonpos hρ.1 hΦθ).mp hθ,
    (alignedCrlbPhi_le_iff_affineSensingLhs_nonpos hρ.1 hΦφ).mp hφ,
    fun k ↦ half_lt_self (hf_pos k), hf_sum, hρ,
    fun k ↦ ⟨hp_MEC_0 k, (hp_MEC k).2⟩, fun k' ↦ ⟨hp_com_0 k', (hp_com k').2⟩, hφ_MEC⟩
  · rw [scaE2eLatency_self (ne_of_gt (hφ0 k)) (ne_of_gt (hϱ k).1) (ne_of_gt (hf_pos k))]
    exact hT k
  · rw [scaMecEnergy_self (ne_of_gt (hp_MEC_0 k)) (ne_of_gt (hφ0 k)) (ne_of_gt (hϱ k).1)]
    exact hE k
  · refine ⟨(hϱ k).1, ?_⟩
    rw [scaMecUplinkRate_self hNr (hp_MEC_0 k) (hξ_MEC k) hI0]
    exact (hϱ k).2
  · rw [scaCommUplinkRate_self hNr (hp_com_0 k') (hξ_com k') hI0]
    exact hRcm k'

/-- Objective majorization: `avgE2eLatency` is bounded above by the SCA subproblem objective. -/
theorem avgE2eLatency_le_avgScaE2eLatency {K_MEC : Type*} [Fintype K_MEC]
    {t_p : ℝ} {D_MEC C_MEC f_ue φ_0 ϱ_0 f_0 φ_MEC ϱ_MEC R_MEC f_MEC : K_MEC → ℝ}
    (hφ : ∀ k, 0 ≤ φ_MEC k) (hD : ∀ k, 0 ≤ D_MEC k) (hC : ∀ k, 0 ≤ C_MEC k)
    (hφ0 : ∀ k, 0 < φ_0 k) (hϱ0 : ∀ k, 0 < ϱ_0 k) (hf0 : ∀ k, 0 < f_0 k)
    (hϱ : ∀ k, 0 < ϱ_MEC k) (hR : ∀ k, 1 / ϱ_MEC k ≤ R_MEC k) (hf : ∀ k, f_0 k / 2 < f_MEC k) :
    avgE2eLatency (fun k ↦
        e2eLatency t_p (φ_MEC k) (D_MEC k) (C_MEC k) (f_ue k) (R_MEC k) (f_MEC k)) ≤
      avgE2eLatency (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_0 k) (ϱ_0 k) (f_0 k) (φ_MEC k) (ϱ_MEC k) (f_MEC k)) :=
  avgE2eLatency_mono fun k ↦
    e2eLatency_le_scaE2eLatency (hφ k) (hD k) (hC k) (hφ0 k) (hϱ0 k) (hf0 k) (hϱ k) (hR k) (hf k)

/-- Monotone objective non-increase across successive SCA iterations. -/
theorem avgRelaxedE2eLatency_next_le_curr {K_MEC : Type*} [Fintype K_MEC]
    {t_p : ℝ} {D_MEC C_MEC f_ue φ_curr ϱ_curr f_curr φ_next ϱ_next f_next : K_MEC → ℝ}
    (hD : ∀ k, 0 ≤ D_MEC k) (hC : ∀ k, 0 ≤ C_MEC k)
    (hφ_curr : ∀ k, 0 < φ_curr k) (hϱ_curr : ∀ k, 0 < ϱ_curr k) (hf_curr : ∀ k, 0 < f_curr k)
    (hf_next : ∀ k, f_curr k / 2 < f_next k)
    (h_opt :
      avgE2eLatency (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_curr k) (ϱ_curr k) (f_curr k) (φ_next k) (ϱ_next k) (f_next k)) ≤
      avgE2eLatency (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_curr k) (ϱ_curr k) (f_curr k) (φ_curr k) (ϱ_curr k) (f_curr k))) :
    avgE2eLatency (fun k ↦
        relaxedE2eLatency t_p (φ_next k) (ϱ_next k) (D_MEC k) (C_MEC k) (f_ue k) (f_next k)) ≤
      avgE2eLatency (fun k ↦
        relaxedE2eLatency t_p (φ_curr k) (ϱ_curr k) (D_MEC k) (C_MEC k) (f_ue k) (f_curr k)) := by
  have h_major :
      avgE2eLatency (fun k ↦
        relaxedE2eLatency t_p (φ_next k) (ϱ_next k) (D_MEC k) (C_MEC k) (f_ue k) (f_next k)) ≤
      avgE2eLatency (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_curr k) (ϱ_curr k) (f_curr k) (φ_next k) (ϱ_next k) (f_next k)) :=
    avgE2eLatency_mono fun k ↦
      relaxedE2eLatency_le_scaE2eLatency (hD k) (hC k)
        (hφ_curr k) (hϱ_curr k) (hf_curr k) (hf_next k)
  have h_self :
      (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_curr k) (ϱ_curr k) (f_curr k) (φ_curr k) (ϱ_curr k) (f_curr k)) =
      (fun k ↦
        relaxedE2eLatency t_p (φ_curr k) (ϱ_curr k) (D_MEC k) (C_MEC k) (f_ue k) (f_curr k)) := by
    ext k
    exact scaE2eLatency_self (ne_of_gt (hφ_curr k)) (ne_of_gt (hϱ_curr k)) (ne_of_gt (hf_curr k))
  rw [h_self] at h_opt; exact le_trans h_major h_opt

/-- Convergence of the SCA objective sequence: for any sequence of strictly positive iterates
satisfying the per-iteration SCA surrogate descent inequality, the sequence of average relaxed
end-to-end latencies is antitone, bounded below by zero, and converges to a nonnegative limit. -/
theorem exists_limit_of_sca_iterates {K_MEC : Type*} [Fintype K_MEC]
    {t_p : ℝ} {D_MEC C_MEC f_ue : K_MEC → ℝ}
    {φ_seq ϱ_seq f_seq : ℕ → K_MEC → ℝ}
    (hD : ∀ k, 0 ≤ D_MEC k) (hC : ∀ k, 0 ≤ C_MEC k) (hf_ue : ∀ k, 0 ≤ f_ue k)
    (hφ_pos : ∀ i k, 0 < φ_seq i k) (hφ_le : ∀ i k, φ_seq i k ≤ 1)
    (hϱ_pos : ∀ i k, 0 < ϱ_seq i k) (hf_pos : ∀ i k, 0 < f_seq i k)
    (hf_half : ∀ i k, f_seq i k / 2 < f_seq (i + 1) k)
    (h_opt : ∀ i,
      avgE2eLatency (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_seq i k) (ϱ_seq i k) (f_seq i k)
          (φ_seq (i + 1) k) (ϱ_seq (i + 1) k) (f_seq (i + 1) k)) ≤
      avgE2eLatency (fun k ↦
        scaE2eLatency t_p (D_MEC k) (C_MEC k) (f_ue k)
          (φ_seq i k) (ϱ_seq i k) (f_seq i k)
          (φ_seq i k) (ϱ_seq i k) (f_seq i k))) :
    let obj : ℕ → ℝ := fun i ↦ avgE2eLatency (fun k ↦
      relaxedE2eLatency t_p (φ_seq i k) (ϱ_seq i k) (D_MEC k) (C_MEC k) (f_ue k) (f_seq i k))
    Antitone obj ∧ BddBelow (Set.range obj) ∧
      ∃ L_lim : ℝ, 0 ≤ L_lim ∧ Filter.Tendsto obj Filter.atTop (nhds L_lim) := by
  intro obj
  have h_step : ∀ i, obj (i + 1) ≤ obj i := fun i ↦
    avgRelaxedE2eLatency_next_le_curr hD hC (hφ_pos i) (hϱ_pos i) (hf_pos i) (hf_half i) (h_opt i)
  have h_anti : Antitone obj := antitone_nat_of_succ_le h_step
  have h_nonneg : ∀ i, 0 ≤ obj i := fun i ↦ avgE2eLatency_nonneg fun k ↦ by
    rw [relaxedE2eLatency_def]
    exact le_trans (localComputeTime_nonneg (hφ_le i k) (hC k) (hf_ue k)) (le_max_left _ _)
  have h_bdd : BddBelow (Set.range obj) := ⟨0, by rintro _ ⟨i, rfl⟩; exact h_nonneg i⟩
  exact ⟨h_anti, h_bdd, ⨅ i, obj i, le_ciInf h_nonneg, tendsto_atTop_ciInf h_anti h_bdd⟩

/-! ### Section IV-C & Section V: Complexity Dimensions, HD-ISCC Benchmark, and Witness -/

/-- Number of primary scalar decision variables $4 K_{\mathtt{MEC}} + K_{\mathtt{com}} + 1$. -/
def scaScalarVarCount (K_MEC K_com : ℕ) : ℕ := 4 * K_MEC + K_com + 1

theorem scaScalarVarCount_def (K_MEC K_com : ℕ) :
    scaScalarVarCount K_MEC K_com = 4 * K_MEC + K_com + 1 := by rfl

/-- Number of linear, quadratic, and SOC constraints
$4 K_{\mathtt{MEC}} + 2 K_{\mathtt{com}} + 4$. -/
def scaConstraintCount (K_MEC K_com : ℕ) : ℕ := 4 * K_MEC + 2 * K_com + 4

theorem scaConstraintCount_def (K_MEC K_com : ℕ) :
    scaConstraintCount K_MEC K_com = 4 * K_MEC + 2 * K_com + 4 := by rfl

/-- Half-duplex ISCC achievable uplink offloading rate $R_{k,\mathtt{HD}}^{\mathtt{cp}}$. -/
noncomputable def hdMecUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (σ_c_sq : ℝ) (k : K_MEC) : ℝ :=
  (1 / 2) * uplinkRateFormula B (p_MEC k)
    ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
    (ξ_MEC k) (interUserErrorInterf p_MEC ε_MEC p_com ε_com) 0 σ_c_sq

theorem hdMecUplinkRate_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (σ_c_sq : ℝ) (k : K_MEC) :
    hdMecUplinkRate B N_r p_MEC ξ_MEC ε_MEC p_com ε_com σ_c_sq k =
      (1 / 2) * uplinkRateFormula B (p_MEC k)
        ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
        (ξ_MEC k) (interUserErrorInterf p_MEC ε_MEC p_com ε_com) 0 σ_c_sq := by rfl

/-- Half-duplex ISCC achievable communication rate $R_{k',\mathtt{HD}}^{\mathtt{cm}}$. -/
noncomputable def hdCommUplinkRate {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r : ℕ) (p_MEC ε_MEC : K_MEC → ℝ) (p_com ξ_com ε_com : K_com → ℝ)
    (σ_c_sq : ℝ) (k' : K_com) : ℝ :=
  (1 / 2) * uplinkRateFormula B (p_com k')
    ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
    (ξ_com k') (interUserErrorInterf p_MEC ε_MEC p_com ε_com) 0 σ_c_sq

theorem hdCommUplinkRate_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r : ℕ) (p_MEC ε_MEC : K_MEC → ℝ) (p_com ξ_com ε_com : K_com → ℝ)
    (σ_c_sq : ℝ) (k' : K_com) :
    hdCommUplinkRate B N_r p_MEC ε_MEC p_com ξ_com ε_com σ_c_sq k' =
      (1 / 2) * uplinkRateFormula B (p_com k')
        ((N_r : ℝ) - ((Fintype.card K_MEC + Fintype.card K_com : ℕ) : ℝ))
        (ξ_com k') (interUserErrorInterf p_MEC ε_MEC p_com ε_com) 0 σ_c_sq := by rfl

/-- Half-duplex ISCC radar interference-plus-noise covariance matrix
$\boldsymbol{R}_{\mathtt{in},\mathtt{HD}} = (\chi_{\mathtt{SI}} \rho + \sigma_c^2)
\boldsymbol{I}_{N_{\mathtt{r}} L}$. -/
noncomputable def hdSensingInterfNoiseCov (Idx : Type*) [DecidableEq Idx]
    (χ_SI σ_c_sq ρ : ℝ) : Matrix Idx Idx ℂ :=
  (radarEffNoiseVar χ_SI σ_c_sq ρ : ℂ) • (1 : Matrix Idx Idx ℂ)

theorem hdSensingInterfNoiseCov_def (Idx : Type*) [DecidableEq Idx]
    (χ_SI σ_c_sq ρ : ℝ) :
    hdSensingInterfNoiseCov Idx χ_SI σ_c_sq ρ =
      (radarEffNoiseVar χ_SI σ_c_sq ρ : ℂ) • (1 : Matrix Idx Idx ℂ) := by rfl

/-- Half-duplex ISCC end-to-end latency $T_{k,\mathtt{HD}}^{\mathtt{e2e}}$. -/
noncomputable def hdE2eLatency {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (σ_c_sq t_p φ_k D_k C_k f_ue_k f_k : ℝ) (k : K_MEC) : ℝ :=
  e2eLatency t_p φ_k D_k C_k f_ue_k
    (hdMecUplinkRate B N_r p_MEC ξ_MEC ε_MEC p_com ε_com σ_c_sq k) f_k

theorem hdE2eLatency_def {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (σ_c_sq t_p φ_k D_k C_k f_ue_k f_k : ℝ) (k : K_MEC) :
    hdE2eLatency B N_r p_MEC ξ_MEC ε_MEC p_com ε_com σ_c_sq t_p φ_k D_k C_k f_ue_k f_k k =
      e2eLatency t_p φ_k D_k C_k f_ue_k
        (hdMecUplinkRate B N_r p_MEC ξ_MEC ε_MEC p_com ε_com σ_c_sq k) f_k := by rfl

/-- When radar cross-interference vanishes ($\rho = 0$),
`hdMecUplinkRate = (1 / 2) * mecUplinkRate`. -/
theorem hdMecUplinkRate_eq_half_mecUplinkRate_of_zero_radar
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ξ_MEC ε_MEC : K_MEC → ℝ) (p_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V σ_c_sq : ℝ) (k : K_MEC) :
    hdMecUplinkRate B N_r p_MEC ξ_MEC ε_MEC p_com ε_com σ_c_sq k =
      (1 / 2) * mecUplinkRate B N_r N_t p_MEC ξ_MEC ε_MEC p_com ε_com
        α_sq χ_SI κ_SI D_H D_V 0 σ_c_sq k := by
  rw [hdMecUplinkRate_def, mecUplinkRate_def, radarCrossInterf_def, zero_mul]

/-- When radar cross-interference vanishes ($\rho = 0$),
`hdCommUplinkRate = (1 / 2) * commUplinkRate`. -/
theorem hdCommUplinkRate_eq_half_commUplinkRate_of_zero_radar
    {K_MEC K_com : Type*} [Fintype K_MEC] [Fintype K_com]
    (B : ℝ) (N_r N_t : ℕ) (p_MEC ε_MEC : K_MEC → ℝ) (p_com ξ_com ε_com : K_com → ℝ)
    (α_sq χ_SI κ_SI D_H D_V σ_c_sq : ℝ) (k' : K_com) :
    hdCommUplinkRate B N_r p_MEC ε_MEC p_com ξ_com ε_com σ_c_sq k' =
      (1 / 2) * commUplinkRate B N_r N_t p_MEC ε_MEC p_com ξ_com ε_com
        α_sq χ_SI κ_SI D_H D_V 0 σ_c_sq k' := by
  rw [hdCommUplinkRate_def, commUplinkRate_def, radarCrossInterf_def, zero_mul]

/-- Coupled intended-domain joint non-vacuity witness on the multi-antenna geometry
($N_{\mathtt{rh}} = N_{\mathtt{rv}} = 8$, $N_{\mathtt{r}} = 64$,
$N_{\mathtt{th}} = N_{\mathtt{tv}} = 15$, $N_{\mathtt{t}} = 225$,
$K_{\mathtt{MEC}} = K_{\mathtt{com}} = 8$, $L = 30$, target angles
$(\theta, \phi) = (\pi / 8, \pi / 4)$, self-interference angles
$(\theta_{\mathtt{SI}}, \phi_{\mathtt{SI}}) = (\pi / 2, \pi / 2)$), coupling the channel
variances through `mmseEstVar` and `mmseErrVar` and the LoS self-interference array gains through
`horizDirichletKernel` and `vertDirichletKernel`. -/
theorem exists_intendedDomain_feasibleResourceAlloc :
    ∃ (B τ_p T_s : ℝ)
      (β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max : Fin 8 → ℝ)
      (β_com ϑ_com P_com_max : Fin 8 → ℝ)
      (α_sq χ_SI κ_SI σ_c_sq R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max : ℝ)
      (φ_MEC p_MEC f_MEC ϱ_MEC : Fin 8 → ℝ) (p_com : Fin 8 → ℝ) (ρ : ℝ),
      let ξ_MEC : Fin 8 → ℝ := fun k ↦ mmseEstVar τ_p (ϑ_MEC k) (β_MEC k) σ_c_sq
      let ε_MEC : Fin 8 → ℝ := fun k ↦ mmseErrVar τ_p (ϑ_MEC k) (β_MEC k) σ_c_sq
      let ξ_com : Fin 8 → ℝ := fun k' ↦ mmseEstVar τ_p (ϑ_com k') (β_com k') σ_c_sq
      let ε_com : Fin 8 → ℝ := fun k' ↦ mmseErrVar τ_p (ϑ_com k') (β_com k') σ_c_sq
      let D_H : ℝ :=
        horizDirichletKernel 15 (Real.pi / 8) (Real.pi / 4) (Real.pi / 2) (Real.pi / 2)
      let D_V : ℝ := vertDirichletKernel 15 (Real.pi / 4) (Real.pi / 2)
      0 < B ∧ 0 < τ_p ∧ 0 < T_s ∧ 0 < σ_c_sq ∧ 0 < R_min ∧ 0 < Φ_θ_0 ∧ 0 < Φ_φ_0 ∧
      (∀ k, 0 < β_MEC k ∧ 0 < ϑ_MEC k ∧ 0 < D_MEC k ∧ 0 < C_MEC k ∧ 0 < f_ue k ∧
        0 < T_max k ∧ 0 < E_max k ∧ 0 < φ_MEC k ∧ φ_MEC k < 1) ∧
      (∀ k', 0 < β_com k' ∧ 0 < ϑ_com k') ∧
      IsFeasibleScaSubproblem B τ_p T_s 30 225 8 8
        ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
        ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq (Real.pi / 8) (Real.pi / 4)
        R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max
        φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ ∧
      IsFeasibleRelaxedAlloc B τ_p T_s 30 225 8 8
        ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
        ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq (Real.pi / 8) (Real.pi / 4)
        R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ ∧
      IsFeasibleResourceAlloc B τ_p T_s 30 225 8 8
        ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
        ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq (Real.pi / 8) (Real.pi / 4)
        R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC p_com ρ := by
  let B : ℝ := 10; let τ_p : ℝ := 16; let T_s : ℝ := 1 / 10
  let β_MEC : Fin 8 → ℝ := fun _ ↦ 11 / 10; let D_MEC : Fin 8 → ℝ := fun _ ↦ 1
  let C_MEC : Fin 8 → ℝ := fun _ ↦ 1; let f_ue : Fin 8 → ℝ := fun _ ↦ 1
  let μ_MEC : Fin 8 → ℝ := fun _ ↦ 1; let ϑ_MEC : Fin 8 → ℝ := fun _ ↦ 2
  let P_MEC_max : Fin 8 → ℝ := fun _ ↦ 2
  let β_com : Fin 8 → ℝ := fun _ ↦ 11 / 10; let ϑ_com : Fin 8 → ℝ := fun _ ↦ 2
  let P_com_max : Fin 8 → ℝ := fun _ ↦ 2
  let α_sq : ℝ := 1; let χ_SI : ℝ := 1 / 1000000; let κ_SI : ℝ := 3; let σ_c_sq : ℝ := 1
  let φ_MEC : Fin 8 → ℝ := fun _ ↦ 1 / 2; let p_MEC : Fin 8 → ℝ := fun _ ↦ 1
  let f_MEC : Fin 8 → ℝ := fun _ ↦ 2; let p_com : Fin 8 → ℝ := fun _ ↦ 1; let ρ : ℝ := 10
  let ξ_MEC : Fin 8 → ℝ := fun k ↦ mmseEstVar τ_p (ϑ_MEC k) (β_MEC k) σ_c_sq
  let ε_MEC : Fin 8 → ℝ := fun k ↦ mmseErrVar τ_p (ϑ_MEC k) (β_MEC k) σ_c_sq
  let ξ_com : Fin 8 → ℝ := fun k' ↦ mmseEstVar τ_p (ϑ_com k') (β_com k') σ_c_sq
  let ε_com : Fin 8 → ℝ := fun k' ↦ mmseErrVar τ_p (ϑ_com k') (β_com k') σ_c_sq
  let D_H : ℝ := horizDirichletKernel 15 (Real.pi / 8) (Real.pi / 4) (Real.pi / 2) (Real.pi / 2)
  let D_V : ℝ := vertDirichletKernel 15 (Real.pi / 4) (Real.pi / 2)
  let R_k : Fin 8 → ℝ := fun k ↦
    mecUplinkRate B (8 * 8) 225 p_MEC ξ_MEC ε_MEC p_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq k
  let ϱ_MEC : Fin 8 → ℝ := fun k ↦ 1 / R_k k
  let T_max : Fin 8 → ℝ := fun k ↦
    relaxedE2eLatency (pilotDuration τ_p T_s) (φ_MEC k) (ϱ_MEC k) (D_MEC k) (C_MEC k)
      (f_ue k) (f_MEC k)
  let E_max : Fin 8 → ℝ := fun k ↦
    relaxedMecEnergy (μ_MEC k) (φ_MEC k) (C_MEC k) (f_ue k) (p_MEC k) (ϱ_MEC k)
      (D_MEC k) (ϑ_MEC k) τ_p T_s
  let R_min : ℝ :=
    commUplinkRate B (8 * 8) 225 p_MEC ε_MEC p_com ξ_com ε_com α_sq χ_SI κ_SI D_H D_V ρ σ_c_sq 0
  let Φ_θ_0 : ℝ :=
    alignedCrlbTheta 30 225 8 8 p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq
      (Real.pi / 8) (Real.pi / 4) ρ
  let Φ_φ_0 : ℝ :=
    alignedCrlbPhi 30 225 8 8 p_MEC β_MEC p_com β_com χ_SI σ_c_sq α_sq (Real.pi / 4) ρ
  let F_es_max : ℝ := 20; let P_AP_max : ℝ := 20
  have hNr : Fintype.card (Fin 8) + Fintype.card (Fin 8) < 8 * 8 := by decide
  have hB : 0 < B := by norm_num [B]
  have hτ : 0 < τ_p := by norm_num [τ_p]
  have hTs : 0 < T_s := by norm_num [T_s]
  have hσ : 0 < σ_c_sq := by norm_num [σ_c_sq]
  have hρ : 0 < ρ := by norm_num [ρ]
  have hα : 0 < α_sq := by norm_num [α_sq]
  have hχ : 0 ≤ χ_SI := by norm_num [χ_SI]
  have hκ : 0 ≤ κ_SI := by norm_num [κ_SI]
  have hDH : 0 ≤ D_H := horizDirichletKernel_nonneg 15 _ _ _ _
  have hDV : 0 ≤ D_V := vertDirichletKernel_nonneg 15 _ _
  have hξ_MEC : ∀ k, 0 < ξ_MEC k := fun _ ↦
    mmseEstVar_pos hτ (by norm_num [ϑ_MEC]) (by norm_num [β_MEC]) hσ.le
  have hε_MEC : ∀ k, 0 ≤ ε_MEC k := fun _ ↦
    mmseErrVar_nonneg hτ.le (by norm_num [ϑ_MEC]) (by norm_num [β_MEC]) hσ.le
  have hξ_com : ∀ k', 0 < ξ_com k' := fun _ ↦
    mmseEstVar_pos hτ (by norm_num [ϑ_com]) (by norm_num [β_com]) hσ.le
  have hε_com : ∀ k', 0 ≤ ε_com k' := fun _ ↦
    mmseErrVar_nonneg hτ.le (by norm_num [ϑ_com]) (by norm_num [β_com]) hσ.le
  have hRk_pos : ∀ k : Fin 8, 0 < R_k k := fun k ↦
    mecUplinkRate_pos hB hNr (by norm_num [p_MEC]) (hξ_MEC k)
      (fun _ ↦ by norm_num [p_MEC]) hε_MEC (fun _ ↦ by norm_num [p_com]) hε_com
      hα.le hχ hκ hDH hDV hρ.le hσ
  have hϱ_pos : ∀ k : Fin 8, 0 < ϱ_MEC k := fun k ↦ one_div_pos.mpr (hRk_pos k)
  have hRmin_pos : 0 < R_min :=
    commUplinkRate_pos hB hNr (by norm_num [p_com]) (hξ_com 0)
      (fun _ ↦ by norm_num [p_MEC]) hε_MEC (fun _ ↦ by norm_num [p_com]) hε_com
      hα.le hχ hκ hDH hDV hρ.le hσ
  have hcos_pi8 : Real.cos (Real.pi / 8) ≠ 0 :=
    ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hsin_pi4 : Real.sin (Real.pi / 4) ≠ 0 := by rw [Real.sin_pi_div_four]; positivity
  have hΦθ_pos : 0 < Φ_θ_0 :=
    alignedCrlbTheta_pos (by decide) (by decide) (by decide) (by decide)
      (fun _ ↦ by norm_num [p_MEC]) (fun _ ↦ by norm_num [β_MEC])
      (fun _ ↦ by norm_num [p_com]) (fun _ ↦ by norm_num [β_com])
      hχ hσ hα hcos_pi8 hsin_pi4 hρ
  have hΦφ_pos : 0 < Φ_φ_0 :=
    alignedCrlbPhi_pos (by decide) (by decide) (by decide) (by decide)
      (fun _ ↦ by norm_num [p_MEC]) (fun _ ↦ by norm_num [β_MEC])
      (fun _ ↦ by norm_num [p_com]) (fun _ ↦ by norm_num [β_com])
      hχ hσ hα hsin_pi4 hρ
  have hT_pos : ∀ k : Fin 8, 0 < T_max k := fun k ↦ by
    dsimp [T_max]
    rw [relaxedE2eLatency_def]
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [localComputeTime_def]; norm_num [φ_MEC, C_MEC, f_ue]
  have hE_pos : ∀ k : Fin 8, 0 < E_max k := fun k ↦ by
    dsimp [E_max]
    rw [relaxedMecEnergy_def]
    have hloc : 0 ≤ localComputeEnergy (μ_MEC k) (φ_MEC k) (C_MEC k) (f_ue k) :=
      localComputeEnergy_nonneg (by norm_num [μ_MEC]) (by norm_num [φ_MEC]) (by norm_num [C_MEC])
    have hup : 0 ≤ p_MEC k * φ_MEC k * ϱ_MEC k * D_MEC k :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num [p_MEC]) (by norm_num [φ_MEC]))
        (hϱ_pos k).le) (by norm_num [D_MEC])
    have hpil : 0 < ϑ_MEC k * τ_p * T_s := by norm_num [ϑ_MEC, τ_p, T_s]
    linarith
  have h_rel : IsFeasibleRelaxedAlloc B τ_p T_s 30 225 8 8
      ξ_MEC ε_MEC β_MEC D_MEC C_MEC f_ue μ_MEC ϑ_MEC T_max E_max P_MEC_max
      ξ_com ε_com β_com P_com_max α_sq χ_SI κ_SI D_H D_V σ_c_sq (Real.pi / 8) (Real.pi / 4)
      R_min Φ_θ_0 Φ_φ_0 F_es_max P_AP_max φ_MEC p_MEC f_MEC ϱ_MEC p_com ρ :=
    ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl,
      fun k ↦ ⟨hϱ_pos k, by dsimp [ϱ_MEC, R_k]; rw [one_div_one_div]⟩,
      fun _ ↦ by dsimp [R_min]; rw [commUplinkRate_def, commUplinkRate_def],
      le_rfl, le_rfl, fun _ ↦ by norm_num [f_MEC],
      by simp [f_MEC, F_es_max]; norm_num, by norm_num [ρ, P_AP_max],
      fun _ ↦ by norm_num [p_MEC, P_MEC_max], fun _ ↦ by norm_num [p_com, P_com_max],
      fun _ ↦ by norm_num [φ_MEC]⟩
  have h_sca := h_rel.toIsFeasibleScaSubproblem_self hNr hξ_MEC hε_MEC hξ_com hε_com
    hα.le hχ hκ hDH hDV hσ hΦθ_pos hΦφ_pos (fun _ ↦ by norm_num [φ_MEC])
    (fun _ ↦ by norm_num [p_MEC]) (fun _ ↦ by norm_num [p_com])
  have h_orig := h_rel.toIsFeasibleResourceAlloc (fun _ ↦ by norm_num [D_MEC])
  exact ⟨B, τ_p, T_s, β_MEC, D_MEC, C_MEC, f_ue, μ_MEC, ϑ_MEC, T_max, E_max, P_MEC_max,
    β_com, ϑ_com, P_com_max, α_sq, χ_SI, κ_SI, σ_c_sq, R_min, Φ_θ_0, Φ_φ_0, F_es_max, P_AP_max,
    φ_MEC, p_MEC, f_MEC, ϱ_MEC, p_com, ρ,
    hB, hτ, hTs, hσ, hRmin_pos, hΦθ_pos, hΦφ_pos,
    fun k ↦ ⟨by norm_num [β_MEC], by norm_num [ϑ_MEC], by norm_num [D_MEC], by norm_num [C_MEC],
      by norm_num [f_ue], hT_pos k, hE_pos k, by norm_num [φ_MEC], by norm_num [φ_MEC]⟩,
    fun _ ↦ ⟨by norm_num [β_com], by norm_num [ϑ_com]⟩, h_sca, h_rel, h_orig⟩

end Papers.arxiv_2610_10598
