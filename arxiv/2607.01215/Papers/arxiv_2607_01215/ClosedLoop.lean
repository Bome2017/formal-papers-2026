module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huu-Thinh Do, Trung B. Tran, Jing Sun, Ilya
   Kolmanovsky, "Computationally Efficient Near-Optimal Control for Current Ripple Reduction and
   Optimization of Three-Phase Motors via LMIs", arXiv:2607.01215,
   https://arxiv.org/abs/2607.01215. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01215.BellmanLMI

/-!
# Horizon-One LMI-ADP Controller, Positive Invariance, and Average Ripple Cost Bound

This module formalizes the closed-loop horizon-one model predictive control (LMI-ADP) switching
law, its piecewise-affine polyhedral cell partition and piecewise-quadratic one-step value
representation (Lemma 1), the positive invariance verification procedure for quadratic sublevel
sets $\Omega_\delta$ (Proposition 2), the infinite-horizon asymptotic average current-ripple cost
bound (Corollary 1), a compiling counterexample documenting the missing transpose in
$\breve{q}_i(\theta_{\mathrm{re}})$ in `\eqref{eq:Vplus}`, and a non-vacuity witness on the
electric-vehicle (EV) PMSM benchmark for Huu-Thinh Do, Trung B. Tran, Jing Sun, and Ilya
Kolmanovsky, *Computationally Efficient Near-Optimal Control for Current Ripple Reduction and
Optimization of Three-Phase Motors via LMIs* (`arXiv:2607.01215`, Subsection III-C):

1. **Horizon-one LMI-ADP controller**: `oneStepMPCObjective`, `oneStepMPC`
   (`\eqref{eq:oneStepMPC}`), feasibility `oneStepMPC_mem`, optimality `oneStepMPC_isMinOn`,
   $2\pi$-periodicity `oneStepMPC_periodic`, and closed-loop one-step cost `vPlus`.
2. **Piecewise-affine cells and piecewise-quadratic value function (Lemma 1)**: `mpcOffsetVec`,
   `mpcHalfspaceNormal`, `mpcHalfspaceOffset`, `mpcRegion`, `cellQuadParam`, cell optimality
   `mem_mpcRegion_iff_isMinOn`, strict-interior uniqueness `oneStepMPC_eq_of_strict_mpcRegion`,
   piecewise-quadratic identity `vPlus_eq_cellQuadParam_of_mem_mpcRegion` (`\label{lem:PWQ}`), and
   source erratum counterexample `erratum_qBreve_untransposed_ev_counterexample`.
3. **Positive invariance verification (Proposition 2)**: `sigmaDeltaCell`, `sigmaDelta`
   (`\eqref{eq:sigma_def}`), $2\pi$-periodicity `sigmaDelta_periodic`, forward invariance
   `vPlus_le_delta_of_sigmaDelta_le` (`\eqref{eq:invariant_cond}`),
   `isRobustPositiveInvariantSet_omegaDelta_of_sigmaDelta_le`, and trajectory invariance
   `closedLoopTraj_mem_omegaDelta` (`\label{prop:stab_veri}`).
4. **Asymptotic average ripple cost bound (Corollary 1)**: `dissipationResidual`,
   `avgCostUpperBound`, finite-horizon telescoping `finset_sum_rippleStageCost_le`,
   `limsup_avgRippleCost_le_nu` (`\label{coro:AvgCost}`), and the EV PMSM certification witness
   `exists_certified_ev_invariance_and_avgCost`.

## Main declarations

- `Papers.arxiv_2607_01215.oneStepMPCObjective`, `Papers.arxiv_2607_01215.oneStepMPC`,
  `Papers.arxiv_2607_01215.oneStepMPC_mem`, `Papers.arxiv_2607_01215.oneStepMPC_isMinOn`,
  `Papers.arxiv_2607_01215.oneStepMPC_periodic`, `Papers.arxiv_2607_01215.vPlus`,
  `Papers.arxiv_2607_01215.vPlus_periodic`.
- `Papers.arxiv_2607_01215.mpcOffsetVec`, `Papers.arxiv_2607_01215.mpcHalfspaceNormal`,
  `Papers.arxiv_2607_01215.mpcHalfspaceOffset`, `Papers.arxiv_2607_01215.mpcRegion`,
  `Papers.arxiv_2607_01215.cellQuadParam`,
  `Papers.arxiv_2607_01215.eval_pmsmErrorStep_le_iff_halfspace`,
  `Papers.arxiv_2607_01215.mem_mpcRegion_iff_isMinOn`,
  `Papers.arxiv_2607_01215.oneStepMPC_eq_of_strict_mpcRegion`,
  `Papers.arxiv_2607_01215.vPlus_eq_cellQuadParam_of_mem_mpcRegion`,
  `Papers.arxiv_2607_01215.erratum_qBreve_untransposed_ev_counterexample`.
- `Papers.arxiv_2607_01215.sigmaDeltaCell`, `Papers.arxiv_2607_01215.sigmaDelta`,
  `Papers.arxiv_2607_01215.vPlus_le_delta_of_sigmaDelta_le`,
  `Papers.arxiv_2607_01215.isRobustPositiveInvariantSet_omegaDelta_of_sigmaDelta_le`,
  `Papers.arxiv_2607_01215.closedLoopTraj`,
  `Papers.arxiv_2607_01215.closedLoopTraj_mem_omegaDelta`.
- `Papers.arxiv_2607_01215.dissipationResidual`, `Papers.arxiv_2607_01215.avgCostUpperBound`,
  `Papers.arxiv_2607_01215.finset_sum_rippleStageCost_le`,
  `Papers.arxiv_2607_01215.limsup_avgRippleCost_le_nu`,
  `Papers.arxiv_2607_01215.exists_certified_ev_invariance_and_avgCost`.

## Source correspondence

Corresponds to `root.tex` (`arXiv:2607.01215`, Subsection III-C):
- `\eqref{eq:reducedHatV}`, `\eqref{eq:oneStepMPC}`: `oneStepMPCObjective`, `oneStepMPC`, `vPlus`.
- Lemma 1 (`\label{lem:PWQ}`, `\eqref{eq:Control_pwc}`, `\eqref{eq:hRep_ttre}`, `\eqref{eq:Vplus}`):
  `mpcRegion`, `cellQuadParam`, `oneStepMPC_eq_of_strict_mpcRegion`,
  `vPlus_eq_cellQuadParam_of_mem_mpcRegion`.
- Proposition 2 (`\label{prop:stab_veri}`, `\eqref{eq:sigma_def}`, `\eqref{eq:invariant_cond}`):
  `sigmaDeltaCell`, `sigmaDelta`, `vPlus_le_delta_of_sigmaDelta_le`,
  `isRobustPositiveInvariantSet_omegaDelta_of_sigmaDelta_le`, `closedLoopTraj_mem_omegaDelta`.
- Corollary 1 (`\label{coro:AvgCost}`, `\eqref{eq:ISS_cond}`, `\eqref{eq:Avg_cost_1}`):
  `dissipationResidual`, `avgCostUpperBound`, `finset_sum_rippleStageCost_le`,
  `limsup_avgRippleCost_le_nu`.

## Formalization notes

In `root.tex` (line 684, Lemma 1, eq. (31)), the linear
coefficient of $\hat{V}_i^+(\xi, \theta_{\mathrm{re}})$ is written
$\breve{q}_i(\theta_{\mathrm{re}}) = A_d^\top P h_i(\theta_{\mathrm{re}}) + A_d q$ without
transposing $A_d$ on the second term. Because $A_d$ is non-symmetric for nonzero electrical rotor
speed $\omega_{\mathrm{re}} \ne 0$, the exact expansion of
$\hat{V}(A_d \xi + h_i(\theta_{\mathrm{re}}))$ requires
$\breve{q}_i(\theta_{\mathrm{re}}) = A_d^\top P h_i(\theta_{\mathrm{re}}) + A_d^\top q$; see
`erratum_qBreve_untransposed_ev_counterexample`.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Matrix MatrixOrder InnerProductSpace Topology

namespace Papers.arxiv_2607_01215

/-! ### 1. Horizon-One LMI-ADP Switching Law (`\eqref{eq:oneStepMPC}`) -/

/-- One-step lookahead objective $\ell(\xi) + \gamma \hat{V}(f(\xi, \theta, u))$ minimized by the
horizon-one LMI-ADP controller `\eqref{eq:oneStepMPC}`. -/
def oneStepMPCObjective (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  rippleStageCost ξ + γ * Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u)

/-- Definitional expansion of `oneStepMPCObjective`. -/
lemma oneStepMPCObjective_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ = fun u ↦
      rippleStageCost ξ + γ * Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u) := rfl

@[simp, grind =]
lemma oneStepMPCObjective_apply (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ u =
      rippleStageCost ξ + γ * Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u) := rfl

/-- `oneStepMPCObjective` is $2\pi$-periodic in the electrical angle `θ`. -/
theorem oneStepMPCObjective_periodic (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (u : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (fun θ ↦ oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ u) (2 * Real.pi) :=
  fun θ ↦ by simp only [oneStepMPCObjective_apply, pmsmErrorStep_periodic A_d B_d x_bar ξ u θ]

/-- Horizon-one LMI-ADP control law
$\mathbf{k}(\xi, \theta) \in \arg\min_{u \in \mathbb{U}}
[\ell(\xi) + \gamma \hat{V}(f(\xi, \theta, u))]$ over the finite control set `𝕌`. -/
def oneStepMPC (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if h𝕌 : 𝕌.Nonempty then
    Classical.choose (Finset.exists_min_image 𝕌
      (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) h𝕌)
  else 0

/-- For every nonempty finite control set `𝕌`, `oneStepMPC ... ξ θ` belongs to `𝕌`. -/
theorem oneStepMPC_mem {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ}
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ ∈ 𝕌 := by
  simp only [oneStepMPC, h𝕌, ↓reduceDIte]
  exact (Classical.choose_spec
    (Finset.exists_min_image 𝕌 (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) h𝕌)).1

/-- For every nonempty finite control set `𝕌`, `oneStepMPC ... ξ θ` minimizes
`oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ` over `𝕌`. -/
theorem oneStepMPC_isMinOn {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ}
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    (Θ : QuadValueParam) (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    IsMinOn (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) ↑𝕌
      (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ) := by
  simp only [oneStepMPC, h𝕌, ↓reduceDIte]
  intro u hu
  exact (Classical.choose_spec
    (Finset.exists_min_image 𝕌 (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) h𝕌)).2 u hu

/-- The horizon-one controller `oneStepMPC` is $2\pi$-periodic in the electrical angle `θ`. -/
theorem oneStepMPC_periodic (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ) (2 * Real.pi) := by
  intro θ
  by_cases h𝕌 : 𝕌.Nonempty
  · simp only [oneStepMPC, h𝕌, ↓reduceDIte]
    have hobj :
        oneStepMPCObjective A_d B_d x_bar γ Θ ξ (θ + 2 * Real.pi) =
          oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ :=
      funext fun u ↦ oneStepMPCObjective_periodic A_d B_d x_bar γ Θ ξ u θ
    simp only [hobj]
  · simp only [oneStepMPC, h𝕌, ↓reduceDIte]

/-- Closed-loop one-step quadratic value $\hat{V}^+(\xi, \theta) =
\hat{V}(f(\xi, \theta, \mathbf{k}(\xi, \theta)))$ (`\eqref{eq:Vplus}`). -/
def vPlus (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ))

/-- Definitional expansion of `vPlus`. -/
lemma vPlus_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    vPlus A_d B_d x_bar γ 𝕌 Θ ξ θ =
      Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ)) := rfl

/-- `vPlus` is $2\pi$-periodic in the electrical angle `θ`. -/
theorem vPlus_periodic (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (γ : ℝ) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (vPlus A_d B_d x_bar γ 𝕌 Θ ξ) (2 * Real.pi) := by
  intro θ
  rw [vPlus_def, vPlus_def, oneStepMPC_periodic A_d B_d x_bar γ 𝕌 Θ ξ θ]
  congr 1
  exact pmsmErrorStep_periodic A_d B_d x_bar ξ _ θ

/-! ### 2. Piecewise-Affine Cells & Piecewise-Quadratic Value Form (Lemma 1 `\label{lem:PWQ}`) -/

/-- Action-dependent affine offset vector $h_i(\theta) = B_d \mathsf{R}(\theta) u_i + \bar{x}_e$.
-/
def mpcOffsetVec (B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  B_d.toEuclideanLin (rotorVoltage θ u) + x_bar

/-- Definitional expansion of `mpcOffsetVec`. -/
lemma mpcOffsetVec_def (B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    mpcOffsetVec B_d x_bar θ u = B_d.toEuclideanLin (rotorVoltage θ u) + x_bar := rfl

/-- Decomposition `pmsmErrorStep A_d B_d x_bar ξ θ u = A_d ξ + mpcOffsetVec B_d x_bar θ u`. -/
theorem pmsmErrorStep_eq_add_mpcOffsetVec (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    pmsmErrorStep A_d B_d x_bar ξ θ u =
      A_d.toEuclideanLin ξ + mpcOffsetVec B_d x_bar θ u := by
  rw [pmsmErrorStep_apply, mpcOffsetVec_def, add_assoc]

/-- Pairwise separating hyperplane normal
$a_{ij}(\theta) = 2 A_d^\top P (h_i(\theta) - h_j(\theta))$ in `\eqref{eq:hRep_ttre}`. -/
def mpcHalfspaceNormal (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (P : Matrix (Fin 2) (Fin 2) ℝ)
    (θ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (2 : ℝ) • (A_dᵀ * P).toEuclideanLin
    (mpcOffsetVec B_d x_bar θ u₁ - mpcOffsetVec B_d x_bar θ u₂)

/-- Pairwise separating hyperplane scalar offset
$b_{ij}(\theta) = \|h_i(\theta)\|_P^2 - \|h_j(\theta)\|_P^2 +
2 q^\top (h_i(\theta) - h_j(\theta))$ in `\eqref{eq:hRep_ttre}`. -/
def mpcHalfspaceOffset (B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (Θ : QuadValueParam) (θ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪mpcOffsetVec B_d x_bar θ u₁, Θ.P.toEuclideanLin (mpcOffsetVec B_d x_bar θ u₁)⟫_ℝ -
    ⟪mpcOffsetVec B_d x_bar θ u₂, Θ.P.toEuclideanLin (mpcOffsetVec B_d x_bar θ u₂)⟫_ℝ +
    2 * ⟪Θ.q, mpcOffsetVec B_d x_bar θ u₁ - mpcOffsetVec B_d x_bar θ u₂⟫_ℝ

/-- Polyhedral power-diagram cell
$\mathcal{R}_i(\theta) = \{\xi \in \mathbb{R}^2 : \forall u_j \in \mathbb{U},\,
\langle a_{ij}(\theta), \xi \rangle \le -b_{ij}(\theta)\}$ (`\eqref{eq:Control_pwc}`). -/
def mpcRegion (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {ξ | ∀ v ∈ 𝕌, ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u v, ξ⟫_ℝ ≤
    -mpcHalfspaceOffset B_d x_bar Θ θ u v}

/-- Definitional expansion of `mpcRegion`. -/
lemma mpcRegion_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam) (θ : ℝ)
    (u : EuclideanSpace ℝ (Fin 2)) :
    mpcRegion A_d B_d x_bar 𝕌 Θ θ u =
      {ξ | ∀ v ∈ 𝕌, ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u v, ξ⟫_ℝ ≤
        -mpcHalfspaceOffset B_d x_bar Θ θ u v} := rfl

@[simp, grind =]
lemma mem_mpcRegion_iff {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))}
    {Θ : QuadValueParam} {θ : ℝ} {u ξ : EuclideanSpace ℝ (Fin 2)} :
    ξ ∈ mpcRegion A_d B_d x_bar 𝕌 Θ θ u ↔
      ∀ v ∈ 𝕌, ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u v, ξ⟫_ℝ ≤
        -mpcHalfspaceOffset B_d x_bar Θ θ u v := Iff.rfl

/-- Each polyhedral cell `mpcRegion ... u` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_mpcRegion (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Θ : QuadValueParam) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (mpcRegion A_d B_d x_bar 𝕌 Θ θ u) := by
  rw [mpcRegion_def]
  have heq :
      {ξ | ∀ v ∈ 𝕌, ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u v, ξ⟫_ℝ ≤
        -mpcHalfspaceOffset B_d x_bar Θ θ u v} =
      ⋂ v ∈ (𝕌 : Set _),
        {ξ | ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u v, ξ⟫_ℝ ≤
          -mpcHalfspaceOffset B_d x_bar Θ θ u v} := by
    ext ξ; simp
  rw [heq]
  refine isClosed_biInter fun v _ ↦ isClosed_le ?_ continuous_const
  exact continuous_const.inner continuous_id

/-- Quadratic parameter tuple $(\breve{P}, \breve{q}_i(\theta), \breve{r}_i(\theta))$ of the
cell value function $\hat{V}_i^+(\xi, \theta) = \hat{V}(f(\xi, \theta, u_i))$ in
`\eqref{eq:Vplus}` (with the corrected transposed linear coefficient
$\breve{q}_i(\theta) = A_d^\top P h_i(\theta) + A_d^\top q$). -/
def cellQuadParam (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ) (x_bar : EuclideanSpace ℝ (Fin 2))
    (Θ : QuadValueParam) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : QuadValueParam where
  P := A_dᵀ * Θ.P * A_d
  q := (A_dᵀ * Θ.P).toEuclideanLin (mpcOffsetVec B_d x_bar θ u) + A_dᵀ.toEuclideanLin Θ.q
  r := ⟪mpcOffsetVec B_d x_bar θ u, Θ.P.toEuclideanLin (mpcOffsetVec B_d x_bar θ u)⟫_ℝ +
    2 * ⟪Θ.q, mpcOffsetVec B_d x_bar θ u⟫_ℝ + Θ.r

/-- Exact algebraic identity `Θ.eval (f(ξ, θ, u)) = (cellQuadParam ... u).eval ξ` when `Θ.P` is
symmetric. -/
theorem eval_pmsmErrorStep_eq_cellQuadParam (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) {Θ : QuadValueParam} (hP : Θ.P.IsSymm)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u) =
      (cellQuadParam A_d B_d x_bar Θ θ u).eval ξ := by
  let h : EuclideanSpace ℝ (Fin 2) := mpcOffsetVec B_d x_bar θ u
  rw [pmsmErrorStep_eq_add_mpcOffsetVec]
  change Θ.eval (A_d.toEuclideanLin ξ + h) = (cellQuadParam A_d B_d x_bar Θ θ u).eval ξ
  rw [Θ.eval_add_of_isSymm hP (A_d.toEuclideanLin ξ) h, QuadValueParam.eval_apply]
  have h1 :
      ⟪A_d.toEuclideanLin ξ, Θ.P.toEuclideanLin (A_d.toEuclideanLin ξ)⟫_ℝ =
        ⟪ξ, (A_dᵀ * Θ.P * A_d).toEuclideanLin ξ⟫_ℝ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.transpose_apply]
    ring
  have h2 :
      ⟪A_d.toEuclideanLin ξ, Θ.P.toEuclideanLin h + Θ.q⟫_ℝ =
        ⟪(A_dᵀ * Θ.P).toEuclideanLin h + A_dᵀ.toEuclideanLin Θ.q, ξ⟫_ℝ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, WithLp.ofLp_add, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.transpose_apply]
    ring
  rw [h1, h2]
  dsimp [cellQuadParam, h]

/-- **Pairwise action comparison equivalence (`\eqref{eq:hRep_ttre}`)**: when `Θ.P` is symmetric,
`Θ.eval (f(ξ, θ, u₁)) ≤ Θ.eval (f(ξ, θ, u₂))` holds if and only if
`⟪a_{12}(θ), ξ⟫ ≤ -b_{12}(θ)`. -/
theorem eval_pmsmErrorStep_le_iff_halfspace (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) {Θ : QuadValueParam} (hP : Θ.P.IsSymm)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin 2)) :
    Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u₁) ≤
      Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u₂) ↔
      ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u₁ u₂, ξ⟫_ℝ ≤
        -mpcHalfspaceOffset B_d x_bar Θ θ u₁ u₂ := by
  rw [eval_pmsmErrorStep_eq_cellQuadParam A_d B_d x_bar hP ξ θ u₁,
    eval_pmsmErrorStep_eq_cellQuadParam A_d B_d x_bar hP ξ θ u₂,
    QuadValueParam.eval_apply, QuadValueParam.eval_apply]
  dsimp [cellQuadParam, mpcHalfspaceNormal, mpcHalfspaceOffset]
  have hlin :
      ⟪(2 : ℝ) • (A_dᵀ * Θ.P).toEuclideanLin
          (mpcOffsetVec B_d x_bar θ u₁ - mpcOffsetVec B_d x_bar θ u₂), ξ⟫_ℝ =
        2 * ⟪(A_dᵀ * Θ.P).toEuclideanLin (mpcOffsetVec B_d x_bar θ u₁), ξ⟫_ℝ -
          2 * ⟪(A_dᵀ * Θ.P).toEuclideanLin (mpcOffsetVec B_d x_bar θ u₂), ξ⟫_ℝ := by
    rw [real_inner_smul_left, map_sub, inner_sub_left]
    ring
  have hq :
      2 * ⟪Θ.q, mpcOffsetVec B_d x_bar θ u₁ - mpcOffsetVec B_d x_bar θ u₂⟫_ℝ =
        2 * ⟪Θ.q, mpcOffsetVec B_d x_bar θ u₁⟫_ℝ -
          2 * ⟪Θ.q, mpcOffsetVec B_d x_bar θ u₂⟫_ℝ := by
    rw [inner_sub_right]
    ring
  rw [hlin, hq]
  simp only [inner_add_left]
  constructor <;> intro h <;> linarith

/-- **Lemma 1, Part 1 (`\label{lem:PWQ}`)**: for `0 < γ` and symmetric `Θ.P`,
`ξ ∈ mpcRegion ... u` if and only if `u` minimizes `oneStepMPCObjective` over `𝕌`. -/
theorem mem_mpcRegion_iff_isMinOn {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} {Θ : QuadValueParam} (hP : Θ.P.IsSymm)
    {θ : ℝ} {u : EuclideanSpace ℝ (Fin 2)} (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ ∈ mpcRegion A_d B_d x_bar 𝕌 Θ θ u ↔
      IsMinOn (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) ↑𝕌 u := by
  rw [mem_mpcRegion_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · have hstep := (eval_pmsmErrorStep_le_iff_halfspace A_d B_d x_bar hP ξ θ u v).mpr
      (h v (Finset.mem_coe.mp hv))
    simp only [oneStepMPCObjective_apply, Set.mem_ofPred_eq]
    linarith [mul_le_mul_of_nonneg_left hstep (le_of_lt hγ)]
  · have hobj : oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ u ≤
        oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ v := h hv
    simp only [oneStepMPCObjective_apply, add_le_add_iff_left] at hobj
    exact (eval_pmsmErrorStep_le_iff_halfspace A_d B_d x_bar hP ξ θ u v).mp
      (le_of_mul_le_mul_left hobj hγ)

/-- Every state `ξ ∈ ℝ²` belongs to the polyhedral cell of `oneStepMPC ... ξ θ` (hence the cells
`mpcRegion ... u` for `u ∈ 𝕌` cover `ℝ²`). -/
theorem oneStepMPC_mem_mpcRegion {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.IsSymm) (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ξ ∈ mpcRegion A_d B_d x_bar 𝕌 Θ θ (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ) :=
  (mem_mpcRegion_iff_isMinOn hγ hP ξ).mpr (oneStepMPC_isMinOn h𝕌 Θ ξ θ)

/-- **Lemma 1, Part 2 (`\eqref{eq:Control_pwc}`)**: on the strict interior of cell
`mpcRegion ... u`, `oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ = u` uniquely. -/
theorem oneStepMPC_eq_of_strict_mpcRegion {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} {Θ : QuadValueParam} (hP : Θ.P.IsSymm)
    {θ : ℝ} {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ 𝕌) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hstrict : ∀ v ∈ 𝕌, v ≠ u →
      ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u v, ξ⟫_ℝ <
        -mpcHalfspaceOffset B_d x_bar Θ θ u v) :
    oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ = u := by
  have h𝕌 : 𝕌.Nonempty := ⟨u, hu⟩
  set k := oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ
  by_contra! hne
  have hk_mem : k ∈ 𝕌 := oneStepMPC_mem h𝕌 Θ ξ θ
  have hk_min : IsMinOn (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) ↑𝕌 k :=
    oneStepMPC_isMinOn h𝕌 Θ ξ θ
  have hlt_half := hstrict k hk_mem hne
  have hle_ku_half :
      ⟪mpcHalfspaceNormal A_d B_d x_bar Θ.P θ k u, ξ⟫_ℝ ≤
        -mpcHalfspaceOffset B_d x_bar Θ θ k u :=
    (mem_mpcRegion_iff_isMinOn hγ hP ξ).mpr hk_min u hu
  have hnorm_swap :
      mpcHalfspaceNormal A_d B_d x_bar Θ.P θ k u =
        -mpcHalfspaceNormal A_d B_d x_bar Θ.P θ u k := by
    dsimp [mpcHalfspaceNormal]
    simp only [map_sub, smul_sub]
    abel
  have hoff_swap :
      mpcHalfspaceOffset B_d x_bar Θ θ k u =
        -mpcHalfspaceOffset B_d x_bar Θ θ u k := by
    dsimp [mpcHalfspaceOffset]
    simp only [inner_sub_right]
    ring
  rw [hnorm_swap, hoff_swap, inner_neg_left, neg_neg] at hle_ku_half
  linarith

/-- **Lemma 1, Part 3 (`\eqref{eq:Vplus}`)**: for every `ξ ∈ mpcRegion ... u` (including cell
boundaries regardless of tie-breaking), `vPlus ... ξ θ = (cellQuadParam ... u).eval ξ`. -/
theorem vPlus_eq_cellQuadParam_of_mem_mpcRegion {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} {Θ : QuadValueParam} (hP : Θ.P.IsSymm)
    {θ : ℝ} {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ 𝕌) {ξ : EuclideanSpace ℝ (Fin 2)}
    (hξ : ξ ∈ mpcRegion A_d B_d x_bar 𝕌 Θ θ u) :
    vPlus A_d B_d x_bar γ 𝕌 Θ ξ θ = (cellQuadParam A_d B_d x_bar Θ θ u).eval ξ := by
  have hmin : IsMinOn (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) ↑𝕌 u :=
    (mem_mpcRegion_iff_isMinOn hγ hP ξ).mp hξ
  have hk_min : IsMinOn (oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ) ↑𝕌
      (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ) :=
    oneStepMPC_isMinOn ⟨u, hu⟩ Θ ξ θ
  have heq_obj :
      oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ) =
        oneStepMPCObjective A_d B_d x_bar γ Θ ξ θ u :=
    le_antisymm (hk_min hu) (hmin (oneStepMPC_mem ⟨u, hu⟩ Θ ξ θ))
  simp only [oneStepMPCObjective_apply, add_right_inj] at heq_obj
  have heval_eq :
      Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ)) =
        Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u) :=
    mul_left_cancel₀ hγ.ne' heq_obj
  rw [vPlus_def, heval_eq, eval_pmsmErrorStep_eq_cellQuadParam A_d B_d x_bar hP ξ θ u]

/-- **Compiling counterexample for the missing transpose in `\eqref{eq:Vplus}`**:
on the Subsection IV-A EV PMSM (`evPMSMParams`, `evSamplingTime`, `evRefCurrent`) with positive
definite `P = I₂`, `q = [1, 0]ᵀ`, `r = 0`, `u = 0`, `θ = 0`, and `ξ = [0, 1]ᵀ`, replacing
`A_dᵀ q` by the un-transposed `A_d q` in `\eqref{eq:Vplus}` yields a value strictly different from
$\hat{V}(f(\xi, \theta, u))$. -/
theorem erratum_qBreve_untransposed_ev_counterexample :
    let A_d := pmsmDiscreteA evPMSMParams evSamplingTime
    let B_d := pmsmDiscreteB evPMSMParams evSamplingTime
    let x_bar := pmsmErrorOffset A_d (pmsmDiscreteE evPMSMParams evSamplingTime) evRefCurrent
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let Θ : QuadValueParam := { P := 1, q := q, r := 0 }
    let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    let qBrevePaper := (A_dᵀ * Θ.P).toEuclideanLin (mpcOffsetVec B_d x_bar 0 0) +
      A_d.toEuclideanLin Θ.q
    let Θ_paper : QuadValueParam :=
      { P := (cellQuadParam A_d B_d x_bar Θ 0 0).P
        q := qBrevePaper
        r := (cellQuadParam A_d B_d x_bar Θ 0 0).r }
    Θ.P.PosDef ∧ Θ_paper.eval ξ ≠ Θ.eval (pmsmErrorStep A_d B_d x_bar ξ 0 0) := by
  intro A_d B_d x_bar q Θ ξ qBrevePaper Θ_paper
  refine ⟨Matrix.PosDef.one, fun heq ↦ ?_⟩
  rw [eval_pmsmErrorStep_eq_cellQuadParam A_d B_d x_bar Matrix.isSymm_one ξ 0 0] at heq
  simp only [QuadValueParam.eval_apply, Θ_paper] at heq
  have hq_eq : ⟪qBrevePaper, ξ⟫_ℝ = ⟪(cellQuadParam A_d B_d x_bar Θ 0 0).q, ξ⟫_ℝ := by linarith
  dsimp [qBrevePaper, cellQuadParam] at hq_eq
  rw [inner_add_left, inner_add_left] at hq_eq
  have h1 : ⟪A_d.toEuclideanLin q, ξ⟫_ℝ = ⟪A_dᵀ.toEuclideanLin q, ξ⟫_ℝ := by
    dsimp [Θ] at hq_eq; linarith
  have hentry : ((A_d - A_dᵀ).toEuclideanLin q).ofLp 1 = 0 := by
    have hcomp1 : (A_d.toEuclideanLin q).ofLp 1 = (A_dᵀ.toEuclideanLin q).ofLp 1 := by
      simpa [ξ, PiLp.inner_apply, Fin.sum_univ_two] using h1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Pi.sub_apply] at hcomp1 ⊢
    linarith
  have hdiag : ((A_d - A_dᵀ).toEuclideanLin q).ofLp 0 = 0 := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, q]
  have hvec_zero : (A_d - A_dᵀ).toEuclideanLin q = 0 := by
    ext i; fin_cases i
    · exact hdiag
    · exact hentry
  have hne := sub_transpose_pmsmDiscreteA_toEuclideanLin_ne_zero
    (p := evPMSMParams) (T_s := evSamplingTime) (q := q)
    (by norm_num [evSamplingTime_def])
    (by rw [evPMSMParams_ω_re]; exact ne_of_gt (by positivity))
    (by norm_num) (by norm_num)
    (fun hq0 ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hq0
      simp [q] at h0)
  exact hne hvec_zero

/-! ### 3. Positive Invariance Verification (Proposition 2 `\label{prop:stab_veri}`) -/

/-- Cell-wise maximum
$\sigma_{\delta, i}(\theta) = \sup_{\xi \in \mathcal{R}_i(\theta) \cap \Omega_\delta}
\hat{V}_i^+(\xi, \theta)$ (`\eqref{eq:sigma_def}`). -/
def sigmaDeltaCell (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Θ : QuadValueParam) (δ θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sSup ((cellQuadParam A_d B_d x_bar Θ θ u).eval ''
    (mpcRegion A_d B_d x_bar 𝕌 Θ θ u ∩ omegaDelta Θ δ))

/-- Worst-case one-step sublevel certificate $\sigma_\delta(\theta) =
\max_{u \in \mathbb{U}} \sigma_{\delta, u}(\theta)$ (`\eqref{eq:sigma_def}`). -/
def sigmaDelta (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Θ : QuadValueParam) (δ θ : ℝ) : ℝ :=
  sSup ((sigmaDeltaCell A_d B_d x_bar 𝕌 Θ δ θ) '' (𝕌 : Set _))

/-- `sigmaDelta` is $2\pi$-periodic in the electrical angle `θ`. -/
theorem sigmaDelta_periodic (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (𝕌 : Finset (EuclideanSpace ℝ (Fin 2)))
    (Θ : QuadValueParam) (δ : ℝ) :
    Function.Periodic (sigmaDelta A_d B_d x_bar 𝕌 Θ δ) (2 * Real.pi) := by
  intro θ
  have hcell : ∀ u : EuclideanSpace ℝ (Fin 2),
      sigmaDeltaCell A_d B_d x_bar 𝕌 Θ δ (θ + 2 * Real.pi) u =
        sigmaDeltaCell A_d B_d x_bar 𝕌 Θ δ θ u := by
    intro u
    have hoff : ∀ v : EuclideanSpace ℝ (Fin 2),
        mpcOffsetVec B_d x_bar (θ + 2 * Real.pi) v = mpcOffsetVec B_d x_bar θ v := fun v ↦ by
      simp only [mpcOffsetVec_def, rotorVoltage_periodic v θ]
    have hreg : mpcRegion A_d B_d x_bar 𝕌 Θ (θ + 2 * Real.pi) u =
        mpcRegion A_d B_d x_bar 𝕌 Θ θ u := by
      ext ξ
      simp only [mem_mpcRegion_iff, mpcHalfspaceNormal, mpcHalfspaceOffset, hoff]
    have hquad : cellQuadParam A_d B_d x_bar Θ (θ + 2 * Real.pi) u =
        cellQuadParam A_d B_d x_bar Θ θ u := by
      ext <;> simp [cellQuadParam, hoff]
    simp only [sigmaDeltaCell, hreg, hquad]
  simp only [sigmaDelta, hcell]

private lemma exists_angle_mod_two_pi (θ : ℝ) :
    ∃ (n : ℤ) (θ₀ : ℝ), θ₀ ∈ Set.Ico 0 (2 * Real.pi) ∧ θ = θ₀ + (n : ℝ) * (2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let n : ℤ := ⌊θ / (2 * Real.pi)⌋
  refine ⟨n, θ - (n : ℝ) * (2 * Real.pi), ⟨?_, ?_⟩, by ring⟩
  · have hle : (n : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hmul := (le_div_iff₀ h2pi).mp hle
    linarith
  · have hlt : θ / (2 * Real.pi) < (n : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul := (div_lt_iff₀ h2pi).mp hlt
    linarith

private lemma periodic_le_of_Ico {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    {c : ℝ} (hIco : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), f θ ≤ c) (θ : ℝ) : f θ ≤ c := by
  obtain ⟨n, θ₀, hθ₀, rfl⟩ := exists_angle_mod_two_pi θ
  have hper : f (θ₀ + (n : ℝ) * (2 * Real.pi)) = f θ₀ := by
    simpa [mul_comm] using hf.int_mul n θ₀
  rw [hper]
  exact hIco θ₀ hθ₀

/-- **Proposition 2 (`\label{prop:stab_veri}`, `\eqref{eq:invariant_cond}`)**: when `Θ.P` is
positive definite, `0 < γ`, and `σ_δ(θ) ≤ δ` for all `θ ∈ [0, 2π)`, every state `ξ ∈ Ω_δ`
satisfies `vPlus ... ξ θ ≤ δ` for all `θ ∈ ℝ`. -/
theorem vPlus_le_delta_of_sigmaDelta_le {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.PosDef) {δ : ℝ}
    (hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ omegaDelta Θ δ) (θ : ℝ) :
    vPlus A_d B_d x_bar γ 𝕌 Θ ξ θ ≤ δ := by
  have hSymm : Θ.P.IsSymm := Matrix.isHermitian_iff_isSymm.mp hP.isHermitian
  let u : EuclideanSpace ℝ (Fin 2) := oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ
  have hu : u ∈ 𝕌 := oneStepMPC_mem h𝕌 Θ ξ θ
  have hξ_reg : ξ ∈ mpcRegion A_d B_d x_bar 𝕌 Θ θ u :=
    oneStepMPC_mem_mpcRegion hγ h𝕌 hSymm ξ θ
  rw [vPlus_eq_cellQuadParam_of_mem_mpcRegion hγ hSymm hu hξ_reg]
  have hcomp : IsCompact (mpcRegion A_d B_d x_bar 𝕌 Θ θ u ∩ omegaDelta Θ δ) :=
    (isCompact_omegaDelta hP δ).inter_left (isClosed_mpcRegion A_d B_d x_bar 𝕌 Θ θ u)
  have hbdd1 : BddAbove ((cellQuadParam A_d B_d x_bar Θ θ u).eval ''
      (mpcRegion A_d B_d x_bar 𝕌 Θ θ u ∩ omegaDelta Θ δ)) :=
    (hcomp.image (cellQuadParam A_d B_d x_bar Θ θ u).continuous_eval).bddAbove
  have hle1 : (cellQuadParam A_d B_d x_bar Θ θ u).eval ξ ≤
      sigmaDeltaCell A_d B_d x_bar 𝕌 Θ δ θ u :=
    le_csSup hbdd1 (Set.mem_image_of_mem _ ⟨hξ_reg, hξ⟩)
  have hbdd2 : BddAbove ((sigmaDeltaCell A_d B_d x_bar 𝕌 Θ δ θ) '' (𝕌 : Set _)) :=
    (𝕌.finite_toSet.image _).bddAbove
  have hle2 : sigmaDeltaCell A_d B_d x_bar 𝕌 Θ δ θ u ≤
      sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ :=
    le_csSup hbdd2 (Set.mem_image_of_mem _ hu)
  exact (hle1.trans hle2).trans
    (periodic_le_of_Ico (sigmaDelta_periodic A_d B_d x_bar 𝕌 Θ δ) hcert θ)

/-- **Robust positive invariance of `omegaDelta Θ δ` (`\label{prop:stab_veri}`)**: under the
certificate `σ_δ(θ) ≤ δ` on `[0, 2π)`, `omegaDelta Θ δ` is a `Dynamics.IsRobustPositiveInvariantSet`
for the angle-dependent closed-loop error dynamics. -/
theorem isRobustPositiveInvariantSet_omegaDelta_of_sigmaDelta_le
    {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ} {x_bar : EuclideanSpace ℝ (Fin 2)}
    {γ : ℝ} (hγ : 0 < γ) {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.PosDef) {δ : ℝ}
    (hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ) :
    Dynamics.IsRobustPositiveInvariantSet
      (fun ξ θ ↦ pmsmErrorStep A_d B_d x_bar ξ θ (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξ θ))
      Set.univ Set.univ (omegaDelta Θ δ) :=
  ⟨Set.subset_univ _, fun _ hξ θ _ ↦
    vPlus_le_delta_of_sigmaDelta_le hγ h𝕌 hP hcert hξ θ⟩

/-- Closed-loop tracking-error trajectory `ξ(k)` generated recursively by the horizon-one LMI-ADP
controller `oneStepMPC` from initial state `(ξ₀, θ₀)`. -/
def closedLoopTraj (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (ω_re T_s γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => ξ₀
  | k + 1 =>
    let ξk := closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k
    let θk := θ₀ + (k : ℝ) * (ω_re * T_s)
    pmsmErrorStep A_d B_d x_bar ξk θk (oneStepMPC A_d B_d x_bar γ 𝕌 Θ ξk θk)

@[simp, grind =]
lemma closedLoopTraj_zero (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (ω_re T_s γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) :
    closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ 0 = ξ₀ := rfl

@[simp, grind =]
lemma closedLoopTraj_succ (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (ω_re T_s γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ₀ : EuclideanSpace ℝ (Fin 2)) (θ₀ : ℝ) (k : ℕ) :
    closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ (k + 1) =
      pmsmErrorStep A_d B_d x_bar
        (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k)
        (θ₀ + (k : ℝ) * (ω_re * T_s))
        (oneStepMPC A_d B_d x_bar γ 𝕌 Θ
          (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k)
          (θ₀ + (k : ℝ) * (ω_re * T_s))) := rfl

/-- Every closed-loop trajectory initialized inside a certified sublevel set `Ω_δ` remains in
`Ω_δ` at all discrete times `k : ℕ`. -/
theorem closedLoopTraj_mem_omegaDelta {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {ω_re T_s γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.PosDef) {δ : ℝ}
    (hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ξ₀ ∈ omegaDelta Θ δ) (θ₀ : ℝ) (k : ℕ) :
    closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k ∈ omegaDelta Θ δ := by
  induction k with
  | zero => exact hξ₀
  | succ k ih =>
    rw [closedLoopTraj_succ]
    exact vPlus_le_delta_of_sigmaDelta_le hγ h𝕌 hP hcert ih _

/-! ### 4. Infinite-Horizon Average Ripple Cost Bound (Corollary 1 `\label{coro:AvgCost}`) -/

/-- One-step dissipation residual
$\Gamma(\xi, \theta) = \hat{V}^+(\xi, \theta) - \hat{V}(\xi) + \ell(\xi)$ in Corollary 1. -/
def dissipationResidual (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℝ :=
  vPlus A_d B_d x_bar γ 𝕌 Θ ξ θ - Θ.eval ξ + rippleStageCost ξ

/-- Definitional expansion of `dissipationResidual`. -/
lemma dissipationResidual_def (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    dissipationResidual A_d B_d x_bar γ 𝕌 Θ ξ θ =
      vPlus A_d B_d x_bar γ 𝕌 Θ ξ θ - Θ.eval ξ + rippleStageCost ξ := rfl

/-- `dissipationResidual` is $2\pi$-periodic in the electrical angle `θ`. -/
theorem dissipationResidual_periodic (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    Function.Periodic (dissipationResidual A_d B_d x_bar γ 𝕌 Θ ξ) (2 * Real.pi) := fun θ ↦ by
  simp only [dissipationResidual_def, vPlus_periodic A_d B_d x_bar γ 𝕌 Θ ξ θ]

/-- Worst-case dissipation bound
$\nu = \sup_{\theta \in [0, 2\pi],\, \xi \in \Omega_\delta} \Gamma(\xi, \theta)$ in Corollary 1. -/
def avgCostUpperBound (A_d B_d : Matrix (Fin 2) (Fin 2) ℝ)
    (x_bar : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
    (𝕌 : Finset (EuclideanSpace ℝ (Fin 2))) (Θ : QuadValueParam) (δ : ℝ) : ℝ :=
  sSup {c : ℝ | ∃ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ ξ ∈ omegaDelta Θ δ,
    c = dissipationResidual A_d B_d x_bar γ 𝕌 Θ ξ θ}

/-- **One-step dissipation inequality (`\eqref{eq:ISS_cond}`)**: on a certified invariant sublevel
set `Ω_δ`, `vPlus ... ξ θ - Θ.eval ξ ≤ -rippleStageCost ξ + ν` for all `ξ ∈ Ω_δ` and `θ ∈ ℝ`. -/
theorem oneStep_dissipation_le {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.PosDef) {δ : ℝ}
    (hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ)
    {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ξ ∈ omegaDelta Θ δ) (θ : ℝ) :
    vPlus A_d B_d x_bar γ 𝕌 Θ ξ θ - Θ.eval ξ ≤
      -rippleStageCost ξ + avgCostUpperBound A_d B_d x_bar γ 𝕌 Θ δ := by
  obtain ⟨m, hm⟩ := Θ.bddBelow_range_eval hP
  obtain ⟨R, hR⟩ := (isCompact_omegaDelta hP δ).isBounded.subset_closedBall 0
  have hbdd : BddAbove {c : ℝ | ∃ θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∃ ξ' ∈ omegaDelta Θ δ,
      c = dissipationResidual A_d B_d x_bar γ 𝕌 Θ ξ' θ'} := by
    refine ⟨δ - m + (max 0 R) ^ 2, ?_⟩
    rintro _ ⟨θ', _, ξ', hξ', rfl⟩
    have hv : vPlus A_d B_d x_bar γ 𝕌 Θ ξ' θ' ≤ δ :=
      vPlus_le_delta_of_sigmaDelta_le hγ h𝕌 hP hcert hξ' θ'
    have hm' : m ≤ Θ.eval ξ' := hm (Set.mem_range_self ξ')
    have hnorm : ‖ξ'‖ ≤ max 0 R := by
      have hb := Metric.mem_closedBall.mp (hR hξ')
      rw [dist_zero_right] at hb
      exact hb.trans (le_max_right 0 R)
    have hcost : rippleStageCost ξ' ≤ (max 0 R) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg ξ') hnorm 2
    rw [dissipationResidual_def]
    linarith
  have hle_Ico : ∀ θ' ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      dissipationResidual A_d B_d x_bar γ 𝕌 Θ ξ θ' ≤
        avgCostUpperBound A_d B_d x_bar γ 𝕌 Θ δ := fun θ' hθ' ↦
    le_csSup hbdd ⟨θ', Set.Ico_subset_Icc_self hθ', ξ, hξ, rfl⟩
  have hres := periodic_le_of_Ico (dissipationResidual_periodic A_d B_d x_bar γ 𝕌 Θ ξ) hle_Ico θ
  rw [dissipationResidual_def] at hres
  linarith

/-- **Finite-horizon telescoping bound (`\eqref{eq:Avg_cost_1}`)**: for every `N : ℕ`,
`∑ k ∈ range N, ℓ(ξ(k)) ≤ N * ν - (Θ.eval (ξ(N)) - Θ.eval ξ₀)`. -/
theorem finset_sum_rippleStageCost_le {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {ω_re T_s γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.PosDef) {δ : ℝ}
    (hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ξ₀ ∈ omegaDelta Θ δ) (θ₀ : ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N,
      rippleStageCost (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k)) ≤
      (N : ℝ) * avgCostUpperBound A_d B_d x_bar γ 𝕌 Θ δ -
        (Θ.eval (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ N) - Θ.eval ξ₀) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    have hmemN := closedLoopTraj_mem_omegaDelta (ω_re := ω_re) (T_s := T_s) hγ h𝕌 hP hcert hξ₀ θ₀ N
    have hdiss := oneStep_dissipation_le hγ h𝕌 hP hcert hmemN (θ₀ + (N : ℝ) * (ω_re * T_s))
    rw [vPlus_def, ← closedLoopTraj_succ] at hdiss
    linarith

/-- **Corollary 1 (`\label{coro:AvgCost}`)**: along any closed-loop trajectory initialized in a
certified invariant sublevel set `Ω_δ` (`Θ.P` positive definite), the asymptotic average ripple
cost satisfies $\limsup_{N \to \infty} \frac{1}{N} \sum_{k=0}^{N-1} \ell(\xi(k)) \le \nu$. -/
theorem limsup_avgRippleCost_le_nu {A_d B_d : Matrix (Fin 2) (Fin 2) ℝ}
    {x_bar : EuclideanSpace ℝ (Fin 2)} {ω_re T_s γ : ℝ} (hγ : 0 < γ)
    {𝕌 : Finset (EuclideanSpace ℝ (Fin 2))} (h𝕌 : 𝕌.Nonempty)
    {Θ : QuadValueParam} (hP : Θ.P.PosDef) {δ : ℝ}
    (hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ)
    {ξ₀ : EuclideanSpace ℝ (Fin 2)} (hξ₀ : ξ₀ ∈ omegaDelta Θ δ) (θ₀ : ℝ) :
    Filter.limsup
      (fun N : ℕ ↦ (1 / (N : ℝ)) *
        ∑ k ∈ Finset.range N,
          rippleStageCost (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k))
      Filter.atTop ≤ avgCostUpperBound A_d B_d x_bar γ 𝕌 Θ δ := by
  let ν : ℝ := avgCostUpperBound A_d B_d x_bar γ 𝕌 Θ δ
  let avg : ℕ → ℝ := fun N ↦ (1 / (N : ℝ)) *
    ∑ k ∈ Finset.range N,
      rippleStageCost (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k)
  obtain ⟨m, hm⟩ := Θ.bddBelow_range_eval hP
  let upper : ℕ → ℝ := fun N ↦ ν + (Θ.eval ξ₀ - m) / (N : ℝ)
  have hle_upper : ∀ᶠ N : ℕ in Filter.atTop, avg N ≤ upper N := by
    rw [Filter.eventually_atTop]
    refine ⟨1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum := finset_sum_rippleStageCost_le (ω_re := ω_re) (T_s := T_s) hγ h𝕌 hP hcert hξ₀ θ₀ N
    have hmN : m ≤ Θ.eval (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ N) :=
      hm (Set.mem_range_self _)
    have hbound :
        (∑ k ∈ Finset.range N,
          rippleStageCost (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k)) ≤
        (N : ℝ) * ν + (Θ.eval ξ₀ - m) := by linarith
    dsimp [avg, upper]
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hN_pos]
    calc (∑ k ∈ Finset.range N,
          rippleStageCost (closedLoopTraj A_d B_d x_bar ω_re T_s γ 𝕌 Θ ξ₀ θ₀ k))
        ≤ (N : ℝ) * ν + (Θ.eval ξ₀ - m) := hbound
      _ = (ν + (Θ.eval ξ₀ - m) / (N : ℝ)) * (N : ℝ) := by field_simp [hN_pos.ne']
  have htendsto : Tendsto upper Filter.atTop (𝓝 ν) := by
    have hdiv : Tendsto (fun N : ℕ ↦ (Θ.eval ξ₀ - m) / (N : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [upper] using tendsto_const_nhds.add hdiv
  have hcobdd : IsCoboundedUnder (· ≤ ·) Filter.atTop avg :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0) fun N ↦
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ rippleStageCost_nonneg _)
  have hbdd_upper : IsBoundedUnder (· ≤ ·) Filter.atTop upper := by
    refine ⟨ν + |Θ.eval ξ₀ - m|, Filter.eventually_map.mpr ?_⟩
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN_ge1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hN_pos : (0 : ℝ) < N := by linarith
    have hdiv_le : (Θ.eval ξ₀ - m) / (N : ℝ) ≤ |Θ.eval ξ₀ - m| := by
      rw [div_le_iff₀ hN_pos]
      calc Θ.eval ξ₀ - m ≤ |Θ.eval ξ₀ - m| := le_abs_self _
        _ = |Θ.eval ξ₀ - m| * 1 := (mul_one _).symm
        _ ≤ |Θ.eval ξ₀ - m| * (N : ℝ) :=
            mul_le_mul_of_nonneg_left hN_ge1 (abs_nonneg _)
    change ν + (Θ.eval ξ₀ - m) / (N : ℝ) ≤ ν + |Θ.eval ξ₀ - m|
    linarith
  exact (Filter.limsup_le_limsup hle_upper hcobdd hbdd_upper).trans (le_of_eq htendsto.limsup_eq)

/-- **Intended-domain non-vacuity witness for Proposition 2 and Corollary 1 on the EV PMSM**:
for the Subsection IV-A EV PMSM parameters (`evPMSMParams`, `evBusVoltage`, `evRefCurrent`,
$N_{\mathrm{level}} = 2$, $\gamma = 0.975$) at sampling period $T_s = 10^{-8}\,\mathrm{s}$, the
flux-linkage quadratic value function `Θ = (diag(L_d², L_q²), 0, 0)` and sublevel threshold
`δ = 10^{24}` satisfy the positive invariance certificate of Proposition 2 with nonempty interior,
yielding both robust positive invariance of `Ω_{10^{24}}` and the Corollary 1 average ripple cost
bound. -/
theorem exists_certified_ev_invariance_and_avgCost :
    let T_s : ℝ := 1e-8
    let A_d := pmsmDiscreteA evPMSMParams T_s
    let B_d := pmsmDiscreteB evPMSMParams T_s
    let x_bar := pmsmErrorOffset A_d (pmsmDiscreteE evPMSMParams T_s) evRefCurrent
    let 𝕌 := inverterFCS evBusVoltage 2
    let Θ : QuadValueParam :=
      { P := Matrix.diagonal ![(46e-5 : ℝ) ^ 2, (140e-5 : ℝ) ^ 2], q := 0, r := 0 }
    ∃ δ : ℝ, 0 < δ ∧ (0 : EuclideanSpace ℝ (Fin 2)) ∈ omegaDelta Θ δ ∧
      (∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ δ θ ≤ δ) ∧
      ∀ ξ₀ ∈ omegaDelta Θ δ, ∀ θ₀ : ℝ,
        Filter.limsup
          (fun N : ℕ ↦ (1 / (N : ℝ)) *
            ∑ k ∈ Finset.range N,
              rippleStageCost
                (closedLoopTraj A_d B_d x_bar evPMSMParams.ω_re T_s 0.975 𝕌 Θ ξ₀ θ₀ k))
          Filter.atTop ≤ avgCostUpperBound A_d B_d x_bar 0.975 𝕌 Θ δ := by
  intro T_s A_d B_d x_bar 𝕌 Θ
  have hP_pos : Θ.P.PosDef := by
    refine Matrix.PosDef.diagonal fun i ↦ ?_
    fin_cases i <;> norm_num
  have hP_symm : Θ.P.IsSymm := Matrix.isSymm_diagonal _
  have heval_eq : ∀ ξ : EuclideanSpace ℝ (Fin 2),
      Θ.eval ξ = (46e-5 * ξ.ofLp 0) ^ 2 + (140e-5 * ξ.ofLp 1) ^ 2 := by
    intro ξ
    simp [Θ, QuadValueParam.eval_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      PiLp.inner_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hpi_le : Real.pi ≤ (4 : ℝ) := Real.pi_le_four
  have hω_pos : 0 < evPMSMParams.ω_re := by
    rw [evPMSMParams_ω_re]; positivity
  have hω_le : evPMSMParams.ω_re ≤ 6000 := by
    rw [evPMSMParams_ω_re]; linarith
  have ha00_eq : A_d 0 0 = 1 - 16 / 23000000 := by
    dsimp [A_d, T_s]
    rw [pmsmDiscreteA_zero_zero, evPMSMParams_R, evPMSMParams_L_d]
    norm_num
  have ha11_eq : A_d 1 1 = 1 - 16 / 70000000 := by
    dsimp [A_d, T_s]
    rw [pmsmDiscreteA_one_one, evPMSMParams_R, evPMSMParams_L_q]
    norm_num
  have ha01_eq : A_d 0 1 = (7 / 230000000) * evPMSMParams.ω_re := by
    dsimp [A_d, T_s]
    rw [pmsmDiscreteA_zero_one, evPMSMParams_L_q, evPMSMParams_L_d, evPMSMParams_ω_re]
    ring
  have ha10_eq : A_d 1 0 = -(23 / 7000000000) * evPMSMParams.ω_re := by
    dsimp [A_d, T_s]
    rw [pmsmDiscreteA_one_zero, evPMSMParams_L_d, evPMSMParams_L_q, evPMSMParams_ω_re]
    ring
  have hxbar0_abs : |46e-5 * x_bar.ofLp 0| ≤ 1e-5 := by
    have hx0 : x_bar.ofLp 0 = (A_d 0 0 - 1) * (-194.59) + A_d 0 1 * 52.53 + 0 := by
      dsimp [x_bar, T_s]
      rw [pmsmDiscreteE_zero, evRefCurrent_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hx0, ha00_eq, ha01_eq, abs_le]
    constructor <;> linarith
  have hxbar1_abs : |140e-5 * x_bar.ofLp 1| ≤ 1e-5 := by
    have hx1 : x_bar.ofLp 1 =
        A_d 1 0 * (-194.59) + (A_d 1 1 - 1) * 52.53 + 1539 / 1000000000000 := by
      dsimp [x_bar, T_s]
      rw [pmsmDiscreteE_one, evRefCurrent_def]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      norm_num
    rw [hx1, ha10_eq, ha11_eq, abs_le]
    constructor <;> linarith
  have hstep0_eval : ∀ (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
      Θ.eval ξ ≤ 1e24 → Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ 0) ≤ 1e24 := by
    intro ξ θ hξ
    rw [heval_eq] at hξ
    rw [pmsmErrorStep_apply, rotorVoltage_zero_vec, map_zero, add_zero, heval_eq]
    let y0 : ℝ := 46e-5 * ξ.ofLp 0
    let y1 : ℝ := 140e-5 * ξ.ofLp 1
    let α : ℝ := 1 - 16 / 23000000
    let β : ℝ := 1 - 16 / 70000000
    let ω : ℝ := (1 / 100000000 : ℝ) * evPMSMParams.ω_re
    have hz0 : 46e-5 * (A_d.toEuclideanLin ξ + x_bar).ofLp 0 =
        (α * y0 + ω * y1) + 46e-5 * x_bar.ofLp 0 := by
      have hc0 : (A_d.toEuclideanLin ξ + x_bar).ofLp 0 =
          A_d 0 0 * ξ.ofLp 0 + A_d 0 1 * ξ.ofLp 1 + x_bar.ofLp 0 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
      rw [hc0, ha00_eq, ha01_eq]
      dsimp [y0, y1, α, ω]
      ring
    have hz1 : 140e-5 * (A_d.toEuclideanLin ξ + x_bar).ofLp 1 =
        (-ω * y0 + β * y1) + 140e-5 * x_bar.ofLp 1 := by
      have hc1 : (A_d.toEuclideanLin ξ + x_bar).ofLp 1 =
          A_d 1 0 * ξ.ofLp 0 + A_d 1 1 * ξ.ofLp 1 + x_bar.ofLp 1 := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_two]
      rw [hc1, ha10_eq, ha11_eq]
      dsimp [y0, y1, β, ω]
      ring
    rw [hz0, hz1]
    have hb0 : (46e-5 * x_bar.ofLp 0) ^ 2 ≤ (1e-5) ^ 2 :=
      sq_le_sq.mpr (hxbar0_abs.trans (le_abs_self _))
    have hb1 : (140e-5 * x_bar.ofLp 1) ^ 2 ≤ (1e-5) ^ 2 :=
      sq_le_sq.mpr (hxbar1_abs.trans (le_abs_self _))
    have hω0 : 0 ≤ ω := by dsimp [ω]; positivity
    have hω_hi : ω ≤ 6 / 100000 := by dsimp [ω]; linarith
    have hω_sq : ω ^ 2 ≤ (6 / 100000) ^ 2 :=
      pow_le_pow_left₀ hω0 hω_hi 2
    have hcross : 2 * ω * (α - β) * y0 * y1 ≤ 1e-9 * (y0 ^ 2 + y1 ^ 2) := by
      have hαβ : -(1e-6 : ℝ) ≤ α - β ∧ α - β ≤ 0 := by dsimp [α, β]; constructor <;> norm_num
      have hcoeff_le : 2 * ω * (1e-6) ≤ 1e-9 := by linarith
      have hxy : -2 * |y0 * y1| ≤ y0 ^ 2 + y1 ^ 2 := by
        have h1 : 0 ≤ (|y0| - |y1|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at h1
        have h3 : (0 : ℝ) ≤ (y0 ^ 2 - 2 * |y0 * y1| + y1 ^ 2) + 4 * |y0 * y1| :=
          add_nonneg h1 (by positivity)
        rw [show -2 * |y0 * y1| = 0 - 2 * |y0 * y1| by ring,
          show y0 ^ 2 + y1 ^ 2 =
            ((y0 ^ 2 - 2 * |y0 * y1| + y1 ^ 2) + 4 * |y0 * y1|) - 2 * |y0 * y1| by ring]
        exact sub_le_sub_right h3 _
      have h1 : 2 * ω * (α - β) * y0 * y1 ≤ 2 * ω * (1e-6) * |y0 * y1| := by
        have habs : (α - β) * (y0 * y1) ≤ 1e-6 * |y0 * y1| := by
          calc (α - β) * (y0 * y1) ≤ |(α - β) * (y0 * y1)| := le_abs_self _
            _ = |α - β| * |y0 * y1| := abs_mul _ _
            _ ≤ 1e-6 * |y0 * y1| :=
                mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hαβ.1, by linarith [hαβ.2]⟩)
                  (abs_nonneg _)
        have h2 : 2 * ω * ((α - β) * (y0 * y1)) ≤ 2 * ω * (1e-6 * |y0 * y1|) :=
          mul_le_mul_of_nonneg_left habs (by positivity)
        linarith [show 2 * ω * (α - β) * y0 * y1 = 2 * ω * ((α - β) * (y0 * y1)) by ring,
          show 2 * ω * (1e-6) * |y0 * y1| = 2 * ω * (1e-6 * |y0 * y1|) by ring]
      have h3 : (2 * ω * (1e-6)) * |y0 * y1| ≤ 1e-9 * |y0 * y1| :=
        mul_le_mul_of_nonneg_right hcoeff_le (abs_nonneg _)
      have h4 : |y0 * y1| ≤ y0 ^ 2 + y1 ^ 2 := by
        have h1 : 0 ≤ (|y0| - |y1|) ^ 2 := sq_nonneg _
        rw [sub_sq, sq_abs, sq_abs, mul_assoc, ← abs_mul] at h1
        have h3 : (0 : ℝ) ≤ (y0 ^ 2 - 2 * |y0 * y1| + y1 ^ 2) + |y0 * y1| :=
          add_nonneg h1 (abs_nonneg _)
        rw [show |y0 * y1| = 0 + |y0 * y1| by ring,
          show y0 ^ 2 + y1 ^ 2 =
            ((y0 ^ 2 - 2 * |y0 * y1| + y1 ^ 2) + |y0 * y1|) + |y0 * y1| by ring]
        exact add_le_add_left h3 _
      calc 2 * ω * (α - β) * y0 * y1
          ≤ 2 * ω * (1e-6) * |y0 * y1| := h1
        _ ≤ 1e-9 * |y0 * y1| := h3
        _ ≤ 1e-9 * (y0 ^ 2 + y1 ^ 2) := mul_le_mul_of_nonneg_left h4 (by norm_num)
    have hrot : (α * y0 + ω * y1) ^ 2 + (-ω * y0 + β * y1) ^ 2 ≤
        (1 - 1e-7) * (y0 ^ 2 + y1 ^ 2) := by
      have hid :
          (α * y0 + ω * y1) ^ 2 + (-ω * y0 + β * y1) ^ 2 =
            (α ^ 2 + ω ^ 2) * y0 ^ 2 + (β ^ 2 + ω ^ 2) * y1 ^ 2 +
              2 * ω * (α - β) * y0 * y1 := by ring
      have hα2 : α ^ 2 + ω ^ 2 + 1e-9 ≤ 1 - 1e-7 := by dsimp [α]; linarith
      have hβ2 : β ^ 2 + ω ^ 2 + 1e-9 ≤ 1 - 1e-7 := by dsimp [β]; linarith
      have hy0 : (α ^ 2 + ω ^ 2 + 1e-9) * y0 ^ 2 ≤ (1 - 1e-7) * y0 ^ 2 :=
        mul_le_mul_of_nonneg_right hα2 (sq_nonneg y0)
      have hy1 : (β ^ 2 + ω ^ 2 + 1e-9) * y1 ^ 2 ≤ (1 - 1e-7) * y1 ^ 2 :=
        mul_le_mul_of_nonneg_right hβ2 (sq_nonneg y1)
      have hdist : (1 - 1e-7) * (y0 ^ 2 + y1 ^ 2) =
          (1 - 1e-7) * y0 ^ 2 + (1 - 1e-7) * y1 ^ 2 := by ring
      have hdist2 :
          (α ^ 2 + ω ^ 2) * y0 ^ 2 + (β ^ 2 + ω ^ 2) * y1 ^ 2 + 1e-9 * (y0 ^ 2 + y1 ^ 2) =
            (α ^ 2 + ω ^ 2 + 1e-9) * y0 ^ 2 + (β ^ 2 + ω ^ 2 + 1e-9) * y1 ^ 2 := by ring
      rw [hid, hdist]
      linarith [hy0, hy1, hcross, hdist2]
    have hamgm0 : ((α * y0 + ω * y1) + 46e-5 * x_bar.ofLp 0) ^ 2 ≤
        (1 + 1e-8) * (α * y0 + ω * y1) ^ 2 + (1 + 1e8) * (46e-5 * x_bar.ofLp 0) ^ 2 := by
      have hsq := sq_nonneg (1e-4 * (α * y0 + ω * y1) - 1e4 * (46e-5 * x_bar.ofLp 0))
      linarith [show (1e-4 * (α * y0 + ω * y1) - 1e4 * (46e-5 * x_bar.ofLp 0)) ^ 2 =
        (1 + 1e-8) * (α * y0 + ω * y1) ^ 2 + (1 + 1e8) * (46e-5 * x_bar.ofLp 0) ^ 2 -
          ((α * y0 + ω * y1) + 46e-5 * x_bar.ofLp 0) ^ 2 by ring]
    have hamgm1 : ((-ω * y0 + β * y1) + 140e-5 * x_bar.ofLp 1) ^ 2 ≤
        (1 + 1e-8) * (-ω * y0 + β * y1) ^ 2 + (1 + 1e8) * (140e-5 * x_bar.ofLp 1) ^ 2 := by
      have hsq := sq_nonneg (1e-4 * (-ω * y0 + β * y1) - 1e4 * (140e-5 * x_bar.ofLp 1))
      linarith [show (1e-4 * (-ω * y0 + β * y1) - 1e4 * (140e-5 * x_bar.ofLp 1)) ^ 2 =
        (1 + 1e-8) * (-ω * y0 + β * y1) ^ 2 + (1 + 1e8) * (140e-5 * x_bar.ofLp 1) ^ 2 -
          ((-ω * y0 + β * y1) + 140e-5 * x_bar.ofLp 1) ^ 2 by ring]
    have hsum_rot :
        (1 + 1e-8) * ((α * y0 + ω * y1) ^ 2 + (-ω * y0 + β * y1) ^ 2) ≤
          (1 + 1e-8) * ((1 - 1e-7) * (y0 ^ 2 + y1 ^ 2)) :=
      mul_le_mul_of_nonneg_left hrot (by norm_num)
    have hsum_y :
        (1 + 1e-8) * ((1 - 1e-7) * (y0 ^ 2 + y1 ^ 2)) ≤
          (1 + 1e-8) * ((1 - 1e-7) * 1e24) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hξ (by norm_num)) (by norm_num)
    linarith
  have hcert : ∀ θ ∈ Set.Ico 0 (2 * Real.pi), sigmaDelta A_d B_d x_bar 𝕌 Θ (1e24) θ ≤ 1e24 := by
    intro θ _
    rw [sigmaDelta, csSup_le_iff (𝕌.finite_toSet.image _).bddAbove
      ((Finset.coe_nonempty.mpr (inverterFCS_nonempty evBusVoltage 2)).image _)]
    rintro _ ⟨u, hu, rfl⟩
    rw [sigmaDeltaCell]
    by_cases hemp : (mpcRegion A_d B_d x_bar 𝕌 Θ θ u ∩ omegaDelta Θ (1e24)).Nonempty
    · have hcomp : IsCompact (mpcRegion A_d B_d x_bar 𝕌 Θ θ u ∩ omegaDelta Θ (1e24)) :=
        (isCompact_omegaDelta hP_pos (1e24)).inter_left
          (isClosed_mpcRegion A_d B_d x_bar 𝕌 Θ θ u)
      rw [csSup_le_iff
        (hcomp.image (cellQuadParam A_d B_d x_bar Θ θ u).continuous_eval).bddAbove
        (hemp.image _)]
      rintro _ ⟨ξ, ⟨hξ_reg, hξ⟩, rfl⟩
      rw [← eval_pmsmErrorStep_eq_cellQuadParam A_d B_d x_bar hP_symm ξ θ u]
      have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ 𝕌 := zero_mem_inverterFCS evBusVoltage 2
      have hopt : Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u) ≤
          Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ 0) := by
        have hmin := (mem_mpcRegion_iff_isMinOn (by norm_num : (0 : ℝ) < 0.975)
          hP_symm ξ).mp hξ_reg h0_mem
        simp only [Set.mem_ofPred_eq, oneStepMPCObjective_apply] at hmin
        have hmin' : (0.975 : ℝ) * Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ u) ≤
            (0.975 : ℝ) * Θ.eval (pmsmErrorStep A_d B_d x_bar ξ θ 0) := by linarith
        exact le_of_mul_le_mul_left hmin' (by norm_num : (0 : ℝ) < 0.975)
      exact hopt.trans (hstep0_eval ξ θ hξ)
    · rw [Set.not_nonempty_iff_eq_empty] at hemp
      simp only [hemp, Set.image_empty, Real.sSup_empty]
      norm_num
  refine ⟨1e24, by norm_num, ?_, hcert, fun ξ₀ hξ₀ θ₀ ↦ ?_⟩
  · rw [omegaDelta_def, Set.mem_ofPred_eq]
    simp only [Θ, QuadValueParam.eval_apply, map_zero, inner_zero_right, add_zero]
    norm_num
  · exact limsup_avgRippleCost_le_nu (by norm_num : (0 : ℝ) < 0.975)
      (inverterFCS_nonempty evBusVoltage 2) hP_pos hcert hξ₀ θ₀

end Papers.arxiv_2607_01215

end
