module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Leonardo Colombo,
   "Feasibility and Singularity in High-Order Safety-Critical Control for Quadrotor UAVs",
   arXiv:2609.19362 (v1), https://arxiv.org/abs/2609.19362. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Papers.arxiv_2609_19362.AggregateFeasibility
public import Papers.arxiv_2609_19362.SingularityAndSafety

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Learning-Based Robust Margins, Local Feasibility, and Benchmark Witnesses

Formalizes the Gaussian-process fourth-order residual envelope and its instantiation into Theorem
3.3 (Section IV), the pointwise single-edge and multi-edge local feasibility propositions together
with the $M \le 4N$ full-row-rank edge bound (Section IV-A, Propositions 4.1 and 4.2), the
decentralized product decomposition $\mathcal{W}_a(z) = \prod_{i=1}^N \mathcal{W}_{a,i}(z_i)$ and
communication mismatch margin $\rho_{ij}^{\mathrm{comm}}(z)$ (Section IV-B), and explicit
non-vacuity and separation witnesses on the Section V benchmark configurations from Omayra Yago
Nieto and Leonardo Colombo, *"Feasibility and Singularity in High-Order Safety-Critical Control for
Quadrotor UAVs"* (`arXiv:2609.19362v1`).

## Main declarations

- `gpResidualEnvelope`, `IsGPConfidenceEvent`, `abs_fourthOrderResidual_le_gpResidualEnvelope`,
  `torqueAwareQP_safety_of_gpConfidenceEvent`: GP confidence event $\mathcal{E}_{\mathrm{GP}}$,
  residual bound $\rho_{ij}^{(4)}(z) = |\mu_{ij}^\delta(z_{ij})| + \sqrt{\beta_{ij}}
  \sigma_{ij}^\delta(z_{ij})$, and Theorem 3.3 safety guarantee on $\mathcal{E}_{\mathrm{GP}}$.
- `eta4Ref`, `nominalRobustDeficit`, `pairAdmissibleExtendedSet`, `pairScaledAdmissibleSet`,
  `singleEdge_local_feasibility`: Proposition 4.1 (`prop:single_edge_feasibility`).
- `stackedScaledExtendedMap`, `teamScaledAdmissibleSet`, `multiEdge_local_feasibility`,
  `multiEdge_fullRowRank_edge_bound`: Proposition 4.2 (`prop:multi_edge_feasibility`) and
  the full-row-rank edge bound $M \le 4N$.
- `prodTeamInputSet`, `agentExtendedAdmissibleSet`, `decentralized_admissibleSet_prod`,
  `extendedInputLeftBlock`, `extendedInputRightBlock`, `extendedInputRightScaledBlock`,
  `commMismatchMargin`, `IsDecentralizedTorqueAwareQPOpt`, `decentralized_comm_margin_sound`,
  `decentralized_comm_margin_fourthOrderRefDeriv`: Section IV-B decentralized product
  decomposition, local QP, and communication mismatch soundness.
- `benchmark3Quad_uniform_bound_eq`, `benchmark3Quad_singularity_removal_witness`,
  `benchmark3Quad_nonsingular_infeasible_thrust_witness`,
  `torqueAwareQP_hover_nonvacuity_witness`: Section V exact uniform-bound evaluation, separation
  witnesses using `robustThrustMarginOf`, and joint non-vacuity witness for Theorem 3.3.

## Source correspondence

- `paper.tex`:
  - Section IV, $\mathcal{E}_{\mathrm{GP}}$ and $\rho_{ij}^{(4)}$ (lines 1032–1079)
  - Section IV-A, Propositions 4.1 (`prop:single_edge_feasibility`), 4.2
    (`prop:multi_edge_feasibility`), and $M \le 4N$ (lines 1081–1153)
  - Section IV-B, decentralized implementation and $\rho_{ij}^{\mathrm{comm}}$
    (lines 1154–1195)
  - Section V, three-quadrotor simulation benchmark parameters and separation phenomena
    (lines 1196–1271)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_19362

open scoped InnerProductSpace Matrix BigOperators

/-! ### Gaussian Process Residual Envelope (Section IV) -/

/-- Gaussian-process fourth-order residual upper bound
$\rho_{ij}^{(4)}(z) = |\mu_{ij}^\delta(z_{ij})| + \sqrt{\beta_{ij}} \sigma_{ij}^\delta(z_{ij})$
(Section IV). -/
noncomputable def gpResidualEnvelope (μ σ β : ℝ) : ℝ :=
  |μ| + Real.sqrt β * σ

theorem gpResidualEnvelope_def (μ σ β : ℝ) :
    gpResidualEnvelope μ σ β = |μ| + Real.sqrt β * σ := by rfl

theorem gpResidualEnvelope_nonneg {μ σ β : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ gpResidualEnvelope μ σ β := by
  rw [gpResidualEnvelope_def]
  positivity

theorem abs_residual_le_gpResidualEnvelope {δ μ σ β : ℝ}
    (hgp : |δ - μ| ≤ Real.sqrt β * σ) :
    |δ| ≤ gpResidualEnvelope μ σ β := by
  rw [gpResidualEnvelope_def]
  have htri : |δ| ≤ |δ - μ| + |μ| := by
    simpa [sub_add_cancel] using abs_add_le (δ - μ) μ
  linarith

/-- Uniform Gaussian-process confidence event $\mathcal{E}_{\mathrm{GP}}$ on the pair states
$z_{ij} = (z_i, z_j)$ (Section IV):
$|\delta_{ij}^{(4)}(z) - \mu_{ij}^\delta(z_{ij})| \le \sqrt{\beta_{ij}}
\sigma_{ij}^\delta(z_{ij})$ for every $(i, j) \in \mathcal{E}$. -/
def IsGPConfidenceEvent {N M : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (g₀ dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (Δf : Fin N → Vec3 → Vec3 → Vec3) (Δτ : Fin N → QuadrotorAgent → Vec3)
    (edges : Fin M → Fin N × Fin N)
    (μGP σGP : Fin M → ExtendedQuadrotorAgent × ExtendedQuadrotorAgent → ℝ)
    (β : Fin M → ℝ) (z : Fin N → ExtendedQuadrotorAgent) : Prop :=
  ∀ e : Fin M,
    |fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z (edges e).1 (edges e).2 -
        μGP e (z (edges e).1, z (edges e).2)| ≤
      Real.sqrt (β e) * σGP e (z (edges e).1, z (edges e).2)

/-- On the GP confidence event $\mathcal{E}_{\mathrm{GP}}$, the true fourth-order residual satisfies
$|\delta_{ij}^{(4)}(z)| \le \rho_{ij}^{(4)}(z)$ for every edge $(i, j) \in \mathcal{E}$
(Section IV). -/
theorem abs_fourthOrderResidual_le_gpResidualEnvelope {N M : ℕ} {m : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {g₀ dMin : ℝ} {α₁ α₂ α₃ α₄ : ℝ → ℝ}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {edges : Fin M → Fin N × Fin N}
    {μGP σGP : Fin M → ExtendedQuadrotorAgent × ExtendedQuadrotorAgent → ℝ}
    {β : Fin M → ℝ} {z : Fin N → ExtendedQuadrotorAgent}
    (hgp : IsGPConfidenceEvent m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ edges μGP σGP β z)
    (e : Fin M) :
    |fourthOrderResidual m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ z (edges e).1 (edges e).2| ≤
      gpResidualEnvelope (μGP e (z (edges e).1, z (edges e).2))
        (σGP e (z (edges e).1, z (edges e).2)) (β e) :=
  abs_residual_le_gpResidualEnvelope (hgp e)

/-- Section IV safety instantiation: whenever the GP confidence event $\mathcal{E}_{\mathrm{GP}}$
holds along the trajectory $z(t)$ for $t \ge 0$, Theorem 3.3 applies directly with
$\rho_{ij}^{(4)}(z) = |\mu_{ij}^\delta(z_{ij})| + \sqrt{\beta_{ij}} \sigma_{ij}^\delta(z_{ij})$.
-/
theorem torqueAwareQP_safety_of_gpConfidenceEvent {N M : ℕ}
    {m fMin fMax : Fin N → ℝ} {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ}
    {g₀ dMin : ℝ} {edges : Fin M → Fin N × Fin N}
    {Δf : Fin N → Vec3 → Vec3 → Vec3} {Δτ : Fin N → QuadrotorAgent → Vec3}
    {α₁ α₂ α₃ α₄ αf₁ αf₂ : ℝ → ℝ}
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    {H : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ}
    {μGP σGP : Fin M → ExtendedQuadrotorAgent × ExtendedQuadrotorAgent → ℝ}
    {β : Fin M → ℝ}
    {wNom : (Fin N → ExtendedQuadrotorAgent) → EuclideanSpace ℝ (Fin (4 * N))}
    {wStar : ℝ → EuclideanSpace ℝ (Fin (4 * N))}
    {z : ℝ → Fin N → ExtendedQuadrotorAgent}
    (htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ
      (fun t i ↦ teamNu (wStar t) i) (fun t i ↦ teamTau (wStar t) i) z)
    (hH : H.PosDef)
    (hα₁ : ODE.IsExtendedClassK α₁) (hα₂ : ODE.IsExtendedClassK α₂)
    (hα₃ : ODE.IsExtendedClassK α₃) (hα₄ : ODE.IsExtendedClassK α₄)
    (hαf₁ : ODE.IsExtendedClassK αf₁) (hαf₂ : ODE.IsExtendedClassK αf₂)
    (hcα₁ : ContDiff ℝ 3 α₁) (hcα₂ : ContDiff ℝ 2 α₂)
    (hcα₃ : ContDiff ℝ 1 α₃) (hcαf₁ : ContDiff ℝ 1 αf₁)
    (hgp : ∀ t : ℝ, 0 ≤ t →
      IsGPConfidenceEvent m J g₀ dMin α₁ α₂ α₃ α₄ Δf Δτ edges μGP σGP β (z t))
    (hqp : ∀ t : ℝ, 0 ≤ t →
      IsTorqueAwareQPOpt H
        (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ (z t))
        (fun e ↦ fullExtendedInputRow m J (z t) (edges e).1 (edges e).2)
        (fun e ↦
          gpResidualEnvelope (μGP e (z t (edges e).1, z t (edges e).2))
            (σGP e (z t (edges e).1, z t (edges e).2)) (β e) -
          fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ (z t) (edges e).1 (edges e).2)
        (wNom (z t)) (wStar t))
    (hinit : z 0 ∈ extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ∩
      extendedSafeSetF fMin fMax αf₁) :
    (∀ t : ℝ, 0 ≤ t →
      z t ∈ extendedSafeSetH m g₀ dMin α₁ α₂ α₃ Δf edges ∩
        extendedSafeSetF fMin fMax αf₁) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ e : Fin M,
      dMin ≤ ‖relPos (extendedToBase (z t)) (edges e).1 (edges e).2‖) ∧
    (∀ t : ℝ, 0 ≤ t → ∀ i : Fin N, fMin i ≤ (z t i).f ∧ (z t i).f ≤ fMax i) ∧
    (∀ t : ℝ, 0 ≤ t →
      wNom (z t) ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ (z t) →
      (∀ e : Fin M,
        gpResidualEnvelope (μGP e (z t (edges e).1, z t (edges e).2))
          (σGP e (z t (edges e).1, z t (edges e).2)) (β e) -
        fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ (z t) (edges e).1 (edges e).2 ≤
          ⟪fullExtendedInputRow m J (z t) (edges e).1 (edges e).2, wNom (z t)⟫_ℝ) →
      wStar t = wNom (z t)) :=
  torqueAwareQP_safety_and_nominal_recovery
    (ρ4 := fun e st ↦
      gpResidualEnvelope (μGP e (st (edges e).1, st (edges e).2))
        (σGP e (st (edges e).1, st (edges e).2)) (β e))
    htraj hH hα₁ hα₂ hα₃ hα₄ hαf₁ hαf₂ hcα₁ hcα₂ hcα₃ hcαf₁
    (fun e t ht ↦ abs_fourthOrderResidual_le_gpResidualEnvelope (hgp t ht) e)
    hqp hinit

/-! ### Pointwise Local Feasibility (Section IV-A, Propositions 4.1 and 4.2) -/

/-- Fourth-order reference HOCBF expression $\eta_{4,ij}^{\mathrm{ref}}(z, w_{ij}) =
\ell_{ij}^{\mathrm{ref}}(z) + \langle A_{ij}^{\mathrm{ext}}(z), w_{ij} \rangle$
(Section III-B, Eq. `\eqref{eq:eta4_affine}`). -/
noncomputable def eta4Ref {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) (wIJ : EuclideanSpace ℝ (Fin 8)) : ℝ :=
  fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j +
    ⟪extendedInputRow m J z i j, wIJ⟫_ℝ

theorem eta4Ref_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) (wIJ : EuclideanSpace ℝ (Fin 8)) :
    eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j wIJ =
      fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j +
        ⟪extendedInputRow m J z i j, wIJ⟫_ℝ := by rfl

theorem eta4Ref_team {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ) (α₁ α₂ α₃ α₄ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N)
    (w : EuclideanSpace ℝ (Fin (4 * N))) :
    eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (teamAgentInput w i) (teamAgentInput w j)) =
      fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j +
        ⟪fullExtendedInputRow m J z i j, w⟫_ℝ := by
  rw [eta4Ref_def, inner_fullExtendedInputRow]

/-- Nominal robust deficit
$r_{ij}(z) = [\rho_{ij}^{(4)}(z) - \eta_{4,ij}^{\mathrm{ref}}(z, w_{ij}^{\mathrm{nom}})]_+$
(Section IV-A). -/
def nominalRobustDeficit (ρ4 η4RefNom : ℝ) : ℝ :=
  max 0 (ρ4 - η4RefNom)

theorem nominalRobustDeficit_def (ρ4 η4RefNom : ℝ) :
    nominalRobustDeficit ρ4 η4RefNom = max 0 (ρ4 - η4RefNom) := by rfl

theorem nominalRobustDeficit_nonneg (ρ4 η4RefNom : ℝ) :
    0 ≤ nominalRobustDeficit ρ4 η4RefNom :=
  le_max_left 0 _

/-- Projection $\mathcal{W}_{a,ij}(z)$ of $\mathcal{W}_a(z)$ onto pairwise inputs
$w_{ij} \in \mathbb{R}^8$ (Section IV-A). -/
noncomputable def pairAdmissibleExtendedSet {N : ℕ}
    (W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))) (fMin fMax : Fin N → ℝ)
    (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    Set (EuclideanSpace ℝ (Fin 8)) :=
  (fun w ↦ pairExtendedInput (teamAgentInput w i) (teamAgentInput w j)) ''
    admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z

/-- Normalized pairwise admissible extended-input set
$\bar{\mathcal{W}}_{a,ij}(z) = S_{ij}^{-1} \mathcal{W}_{a,ij}(z)$ (Section IV-A). -/
noncomputable def pairScaledAdmissibleSet {N : ℕ} (sNu sTau : Fin N → ℝ)
    (W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))) (fMin fMax : Fin N → ℝ)
    (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    Set (EuclideanSpace ℝ (Fin 8)) :=
  {wBar | WithLp.toLp 2 (pairInputScaleMatrix sNu sTau i j *ᵥ wBar.ofLp) ∈
    pairAdmissibleExtendedSet W0 fMin fMax αf₁ αf₂ z i j}

/-- Proposition 4.1 (`prop:single_edge_feasibility`):
Suppose $\mathcal{B}(\bar{w}_{ij}^{\mathrm{nom}}, r_w) \subset \bar{\mathcal{W}}_{a,ij}(z)$,
where $\bar{w}_{ij}^{\mathrm{nom}} = S_{ij}^{-1} w_{ij}^{\mathrm{nom}}$ and $r_w > 0$. If
$r_{ij}(z) < r_w \|A_{ij}^{\mathrm{ext}, S}(z)\|$, then there exists $w \in \mathcal{W}_a(z)$
satisfying the robust fourth-order HOCBF constraint for edge $(i, j)$ at $z$. -/
theorem singleEdge_local_feasibility {N : ℕ} {m fMin fMax sNu sTau : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {dMin rW ρ4 : ℝ}
    {α₁ α₂ α₃ α₄ αf₁ αf₂ : ℝ → ℝ}
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    {z : Fin N → ExtendedQuadrotorAgent} {i j : Fin N}
    {wNomIJ : EuclideanSpace ℝ (Fin 8)}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k) (hrW : 0 < rW)
    (hball : Metric.ball
      (WithLp.toLp 2 ((pairInputScaleMatrix sNu sTau i j)⁻¹ *ᵥ wNomIJ.ofLp)) rW ⊆
        pairScaledAdmissibleSet sNu sTau W0 fMin fMax αf₁ αf₂ z i j)
    (hmargin : nominalRobustDeficit ρ4 (eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j wNomIJ) <
      rW * extendedInputEffectiveness m J sNu sTau z i j) :
    ∃ w ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z,
      ρ4 ≤ fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j +
        ⟪fullExtendedInputRow m J z i j, w⟫_ℝ := by
  let Sij := pairInputScaleMatrix sNu sTau i j
  have : Invertible Sij := (pairInputScaleMatrix_posDef hsNu hsTau i j).isUnit.invertible
  let wBarNom : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 (Sij⁻¹ *ᵥ wNomIJ.ofLp)
  have hS_inv : WithLp.toLp 2 (Sij *ᵥ wBarNom.ofLp) = wNomIJ := by
    ext r
    change (Sij *ᵥ (Sij⁻¹ *ᵥ wNomIJ.ofLp)) r = wNomIJ.ofLp r
    rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  let AExtS := extendedInputScaledRow m J sNu sTau z i j
  let lRef := fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z i j
  have hinner_nom : ⟪AExtS, wBarNom⟫_ℝ = ⟪extendedInputRow m J z i j, wNomIJ⟫_ℝ := by
    rw [inner_extendedInputScaledRow, hS_inv]
  have hscaled_feas : ∃ wBar ∈ pairScaledAdmissibleSet sNu sTau W0 fMin fMax αf₁ αf₂ z i j,
      ρ4 ≤ lRef + ⟪AExtS, wBar⟫_ℝ := by
    set r := nominalRobustDeficit ρ4 (eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j wNomIJ)
    by_cases hr_zero : r ≤ 0
    · refine ⟨wBarNom, hball (Metric.mem_ball_self hrW), ?_⟩
      have hle : ρ4 - eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j wNomIJ ≤ r := le_max_right 0 _
      rw [eta4Ref_def, ← hinner_nom] at hle
      dsimp only [lRef]
      linarith
    · push Not at hr_zero
      have hnorm_pos : 0 < ‖AExtS‖ := by
        by_contra hle
        push Not at hle
        have h0 : ‖AExtS‖ = 0 := le_antisymm hle (norm_nonneg AExtS)
        have hEff0 : extendedInputEffectiveness m J sNu sTau z i j = 0 := by
          rw [extendedInputEffectiveness_def]; exact h0
        rw [hEff0, mul_zero] at hmargin
        linarith
      set lam := (r / ‖AExtS‖ + rW) / 2
      rw [extendedInputEffectiveness_def] at hmargin
      have hlt : r / ‖AExtS‖ < rW := (div_lt_iff₀ hnorm_pos).mpr hmargin
      have hlam_gt : r / ‖AExtS‖ < lam := by dsimp only [lam]; linarith
      have hlam_lt : lam < rW := by dsimp only [lam]; linarith
      have hlam_pos : 0 < lam := (div_pos hr_zero hnorm_pos).trans hlam_gt
      set dwBar : EuclideanSpace ℝ (Fin 8) := (lam / ‖AExtS‖) • AExtS
      refine ⟨wBarNom + dwBar, hball ?_, ?_⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        dsimp only [dwBar]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hlam_pos.le hnorm_pos.le),
          div_mul_cancel₀ _ hnorm_pos.ne']
        exact hlam_lt
      · rw [inner_add_right, hinner_nom]
        have hinner_dw : ⟪AExtS, dwBar⟫_ℝ = lam * ‖AExtS‖ := by
          dsimp only [dwBar]
          rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
            div_mul_cancel₀ _ hnorm_pos.ne']
        rw [hinner_dw]
        have hr_lt : r < lam * ‖AExtS‖ := (div_lt_iff₀ hnorm_pos).mp hlam_gt
        have hle : ρ4 - eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j wNomIJ ≤ r := le_max_right 0 _
        rw [eta4Ref_def] at hle
        dsimp only [lRef]
        linarith
  obtain ⟨wBar, hwBar_mem, hwBar_ineq⟩ := hscaled_feas
  obtain ⟨w, hw_Wa, hw_pair⟩ := hwBar_mem
  refine ⟨w, hw_Wa, ?_⟩
  dsimp only at hw_pair
  have hinner_w : ⟪fullExtendedInputRow m J z i j, w⟫_ℝ = ⟪AExtS, wBar⟫_ℝ := by
    rw [inner_fullExtendedInputRow, hw_pair, ← inner_extendedInputScaledRow]
  rw [hinner_w]
  exact hwBar_ineq

/-- Stacked scaled extended-input linear map
$A_{\mathrm{ext}}^S(z) : \mathbb{R}^{4N} \to \mathbb{R}^M$ whose $e$-th row is
$\bar{A}_{ij}^{\mathrm{ext}}(z) S$ for edge $e = (i, j)$ (Section IV-A). -/
noncomputable def stackedScaledExtendedMap {N M : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (edges : Fin M → Fin N × Fin N) (z : Fin N → ExtendedQuadrotorAgent) :
    EuclideanSpace ℝ (Fin (4 * N)) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) where
  toFun wBar :=
    WithLp.toLp 2 fun e : Fin M ↦
      ⟪fullExtendedInputScaledRow m J sNu sTau z (edges e).1 (edges e).2, wBar⟫_ℝ
  map_add' u v := by
    ext e
    simp [inner_add_right]
  map_smul' c u := by
    ext e
    simp [inner_smul_right]

@[simp]
theorem stackedScaledExtendedMap_apply {N M : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (edges : Fin M → Fin N × Fin N) (z : Fin N → ExtendedQuadrotorAgent)
    (wBar : EuclideanSpace ℝ (Fin (4 * N))) (e : Fin M) :
    stackedScaledExtendedMap m J sNu sTau edges z wBar e =
      ⟪fullExtendedInputScaledRow m J sNu sTau z (edges e).1 (edges e).2, wBar⟫_ℝ := by rfl

/-- Normalized admissible extended-input set
$\bar{\mathcal{W}}_a(z) = S^{-1} \mathcal{W}_a(z)$ (Section IV-A). -/
noncomputable def teamScaledAdmissibleSet {N : ℕ} (sNu sTau : Fin N → ℝ)
    (W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))) (fMin fMax : Fin N → ℝ)
    (αf₁ αf₂ : ℝ → ℝ) (z : Fin N → ExtendedQuadrotorAgent) :
    Set (EuclideanSpace ℝ (Fin (4 * N))) :=
  {wBar | WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBar.ofLp) ∈
    admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z}

/-- Proposition 4.2 (`prop:multi_edge_feasibility`):
Suppose $\mathcal{B}(\bar{w}^{\mathrm{nom}}, r_w) \subset \bar{\mathcal{W}}_a(z)$, where
$\bar{w}^{\mathrm{nom}} = S^{-1} w^{\mathrm{nom}}$ and $r_w > 0$. If the stacked scaled map
$A_{\mathrm{ext}}^S(z)$ has full row rank (`Function.Surjective`) and
$\|(A_{\mathrm{ext}}^S(z))^\dagger r(z)\| < r_w$, then the torque-aware QP `\eqref{eq:extended_qp}`
is feasible and admits a unique optimizer $w^\star \in \mathcal{W}_a(z)$ when $H \succ 0$ and
$\mathcal{W}_0$ is closed and convex. -/
theorem multiEdge_local_feasibility {N M : ℕ} {m fMin fMax sNu sTau : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {dMin rW : ℝ}
    {α₁ α₂ α₃ α₄ αf₁ αf₂ : ℝ → ℝ}
    {W0 : Set (EuclideanSpace ℝ (Fin (4 * N)))}
    {H : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ}
    {edges : Fin M → Fin N × Fin N}
    {z : Fin N → ExtendedQuadrotorAgent}
    {ρ4 : Fin M → ℝ} {wNom : EuclideanSpace ℝ (Fin (4 * N))}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k)
    (hH : H.PosDef) (hW0_conv : Convex ℝ W0) (hW0_closed : IsClosed W0) (hrW : 0 < rW)
    (hball : Metric.ball
      (WithLp.toLp 2 ((teamInputScaleMatrix sNu sTau)⁻¹ *ᵥ wNom.ofLp)) rW ⊆
        teamScaledAdmissibleSet sNu sTau W0 fMin fMax αf₁ αf₂ z)
    (hsurj : Function.Surjective (stackedScaledExtendedMap m J sNu sTau edges z))
    (hmp_norm :
      ‖(stackedScaledExtendedMap m J sNu sTau edges z).moorePenroseInverse
        (WithLp.toLp 2 (fun e : Fin M ↦
          nominalRobustDeficit (ρ4 e)
            (fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2 +
              ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, wNom⟫_ℝ)))‖ < rW) :
    ∃! wStar : EuclideanSpace ℝ (Fin (4 * N)),
      IsTorqueAwareQPOpt H (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z)
        (fun e ↦ fullExtendedInputRow m J z (edges e).1 (edges e).2)
        (fun e ↦ ρ4 e -
          fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2)
        wNom wStar := by
  let AExtS := stackedScaledExtendedMap m J sNu sTau edges z
  let wBarNom : EuclideanSpace ℝ (Fin (4 * N)) :=
    WithLp.toLp 2 ((teamInputScaleMatrix sNu sTau)⁻¹ *ᵥ wNom.ofLp)
  let rVec : EuclideanSpace ℝ (Fin M) :=
    WithLp.toLp 2 (fun e : Fin M ↦
      nominalRobustDeficit (ρ4 e)
        (fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2 +
          ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, wNom⟫_ℝ))
  let wBar : EuclideanSpace ℝ (Fin (4 * N)) := wBarNom + AExtS.moorePenroseInverse rVec
  by_cases hr0 : rVec = 0
  · have hwNom_mem : wNom ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z := by
      have hmem : WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBarNom.ofLp) ∈
          admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z :=
        hball (Metric.mem_ball_self hrW)
      simpa only [wBarNom, WithLp.ofLp_toLp,
        teamInputScaleMatrix_inv_mulVec_mulVec hsNu hsTau wNom] using hmem
    have hfeas : ∃ w ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z,
        ∀ e : Fin M,
          ρ4 e - fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2 ≤
            ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, w⟫_ℝ := by
      refine ⟨wNom, hwNom_mem, fun e ↦ ?_⟩
      have he : rVec e = 0 := by rw [hr0]; rfl
      have hr_ge :
          ρ4 e - (fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2 +
              ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, wNom⟫_ℝ) ≤ rVec e :=
        le_max_right 0 _
      linarith
    exact existsUnique_isTorqueAwareQPOpt hH
      (convex_admissibleExtendedInputSet hW0_conv fMin fMax αf₁ αf₂ z)
      (isClosed_admissibleExtendedInputSet hW0_closed fMin fMax αf₁ αf₂ z) hfeas
  have hwBar_ball : wBar ∈ Metric.ball wBarNom rW := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hmp_norm
  have hw_Wa : WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBar.ofLp) ∈
      admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z := hball hwBar_ball
  have hfeas : ∃ w ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₂ z,
      ∀ e : Fin M,
        ρ4 e - fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2 ≤
          ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, w⟫_ℝ := by
    refine ⟨WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBar.ofLp), hw_Wa, fun e ↦ ?_⟩
    have hcomp := LinearMap.comp_moorePenroseInverse_of_surjective AExtS hsurj
    have hAdw : AExtS (AExtS.moorePenroseInverse rVec) = rVec := LinearMap.congr_fun hcomp rVec
    have hnom_e : AExtS wBarNom e =
        ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, wNom⟫_ℝ := by
      rw [stackedScaledExtendedMap_apply, inner_fullExtendedInputScaledRow,
        teamInputScaleMatrix_inv_mulVec_mulVec hsNu hsTau wNom]
    have hw_e : ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2,
        WithLp.toLp 2 (teamInputScaleMatrix sNu sTau *ᵥ wBar.ofLp)⟫_ℝ =
        ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, wNom⟫_ℝ + rVec e := by
      rw [← inner_fullExtendedInputScaledRow, ← stackedScaledExtendedMap_apply]
      change (AExtS (wBarNom + AExtS.moorePenroseInverse rVec)) e = _
      rw [map_add, hAdw]
      have hplus : (AExtS wBarNom + rVec) e = AExtS wBarNom e + rVec e := rfl
      rw [hplus, hnom_e]
    have hr_ge :
        ρ4 e - (fourthOrderRefHOCBFDrift m J dMin α₁ α₂ α₃ α₄ z (edges e).1 (edges e).2 +
            ⟪fullExtendedInputRow m J z (edges e).1 (edges e).2, wNom⟫_ℝ) ≤ rVec e :=
      le_max_right 0 _
    linarith
  exact existsUnique_isTorqueAwareQPOpt hH
    (convex_admissibleExtendedInputSet hW0_conv fMin fMax αf₁ αf₂ z)
    (isClosed_admissibleExtendedInputSet hW0_closed fMin fMax αf₁ αf₂ z) hfeas

/-- Dimension restriction for Proposition 4.2 (Section IV-A): since
$A_{\mathrm{ext}}^S(z) \in \mathbb{R}^{M \times 4N}$, surjectivity (full row rank) requires
$M \le 4N$. -/
theorem multiEdge_fullRowRank_edge_bound {N M : ℕ}
    {m : Fin N → ℝ} {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {sNu sTau : Fin N → ℝ}
    {edges : Fin M → Fin N × Fin N} {z : Fin N → ExtendedQuadrotorAgent}
    (hsurj : Function.Surjective (stackedScaledExtendedMap m J sNu sTau edges z)) :
    M ≤ 4 * N := by
  have hrange : LinearMap.range (stackedScaledExtendedMap m J sNu sTau edges z) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hle := LinearMap.finrank_range_le (stackedScaledExtendedMap m J sNu sTau edges z)
  rw [hrange, finrank_top, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at hle
  exact hle

/-! ### Decentralized Product Decomposition and Communication Margin (Section IV-B) -/

/-- Product actuator constraint set $\mathcal{W}_0 = \prod_{i=1}^N \mathcal{W}_{0,i}$ across
agents (Section IV-B). -/
def prodTeamInputSet {N : ℕ} (W0i : Fin N → Set (EuclideanSpace ℝ (Fin 4))) :
    Set (EuclideanSpace ℝ (Fin (4 * N))) :=
  {w | ∀ i : Fin N, teamAgentSlice w i ∈ W0i i}

/-- Agent-wise admissible extended-input set $\mathcal{W}_{a,i}(z_i) =
\{w_i \in \mathcal{W}_{0,i} : \vartheta_{2,i}^-(z_i, w_i) \ge 0,\;
\vartheta_{2,i}^+(z_i, w_i) \ge 0\}$ (Section IV-B, Eq. `(22)`). -/
noncomputable def agentExtendedAdmissibleSet (fMin fMax : ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (W0i : Set (EuclideanSpace ℝ (Fin 4))) (zi : ExtendedQuadrotorAgent) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {wi ∈ W0i |
    0 ≤ thrustBarrier2Minus fMin αf₁ αf₂ zi (lpToAgentInput wi) ∧
    0 ≤ thrustBarrier2Plus fMax αf₁ αf₂ zi (lpToAgentInput wi)}

/-- Exact product decomposition $\mathcal{W}_a(z) = \prod_{i=1}^N \mathcal{W}_{a,i}(z_i)$ when
$\mathcal{W}_0 = \prod_{i=1}^N \mathcal{W}_{0,i}$ (Section IV-B, Eq. `(23)`). -/
theorem decentralized_admissibleSet_prod {N : ℕ}
    (W0i : Fin N → Set (EuclideanSpace ℝ (Fin 4)))
    (fMin fMax : Fin N → ℝ) (αf₁ αf₂ : ℝ → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (w : EuclideanSpace ℝ (Fin (4 * N))) :
    w ∈ admissibleExtendedInputSet (prodTeamInputSet W0i) fMin fMax αf₁ αf₂ z ↔
      ∀ i : Fin N, teamAgentSlice w i ∈
        agentExtendedAdmissibleSet (fMin i) (fMax i) αf₁ αf₂ (W0i i) (z i) := by
  simp only [mem_admissibleExtendedInputSet_iff, prodTeamInputSet, agentExtendedAdmissibleSet,
    Set.mem_ofPred_eq, teamAgentInput_eq_lpToAgentInput]
  exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩

/-- Left block $A_{ij,i}^{\mathrm{ext}}(z) \in \mathbb{R}^4$ of $A_{ij}^{\mathrm{ext}}(z)$
multiplying $w_i$ (Section IV-B). -/
noncomputable def extendedInputLeftBlock {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : EuclideanSpace ℝ (Fin 4) :=
  let row := extendedInputRow m J z i j
  WithLp.toLp 2 ![row 0, row 2, row 3, row 4]

/-- Right block $A_{ij,j}^{\mathrm{ext}}(z) \in \mathbb{R}^4$ of $A_{ij}^{\mathrm{ext}}(z)$
multiplying $w_j$ (Section IV-B). -/
noncomputable def extendedInputRightBlock {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) : EuclideanSpace ℝ (Fin 4) :=
  let row := extendedInputRow m J z i j
  WithLp.toLp 2 ![row 1, row 5, row 6, row 7]

/-- Scaled right block $A_{ij,j}^{\mathrm{ext}}(z) S_j \in \mathbb{R}^4$ (Section IV-B). -/
noncomputable def extendedInputRightScaledBlock {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (agentInputScaleMatrix sNu sTau j *ᵥ (extendedInputRightBlock m J z i j).ofLp)

theorem inner_extendedInputRow_split {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (z : Fin N → ExtendedQuadrotorAgent)
    (i j : Fin N) (wi wj : EuclideanSpace ℝ (Fin 4)) :
    ⟪extendedInputRow m J z i j, pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wj)⟫_ℝ =
      ⟪extendedInputLeftBlock m J z i j, wi⟫_ℝ +
        ⟪extendedInputRightBlock m J z i j, wj⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_eight,
    Fin.sum_univ_four, pairExtendedInput_def, lpToAgentInput_def, extendedInputLeftBlock,
    extendedInputRightBlock, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem inner_extendedInputRightScaledBlock {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N)
    (wBarj : EuclideanSpace ℝ (Fin 4)) :
    ⟪extendedInputRightScaledBlock m J sNu sTau z i j, wBarj⟫_ℝ =
      ⟪extendedInputRightBlock m J z i j,
        WithLp.toLp 2 (agentInputScaleMatrix sNu sTau j *ᵥ wBarj.ofLp)⟫_ℝ := by
  simp only [extendedInputRightScaledBlock, agentInputScaleMatrix_def, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Communication mismatch margin
$\rho_{ij}^{\mathrm{comm}}(z) = \|A_{ij,j}^{\mathrm{ext}}(z) S_j\| \varepsilon_{ij}$
(Section IV-B). -/
noncomputable def commMismatchMargin {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) (εij : ℝ) : ℝ :=
  ‖extendedInputRightScaledBlock m J sNu sTau z i j‖ * εij

theorem commMismatchMargin_def {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) (εij : ℝ) :
    commMismatchMargin m J sNu sTau z i j εij =
      ‖extendedInputRightScaledBlock m J sNu sTau z i j‖ * εij := by rfl

theorem commMismatchMargin_zero_of_exact {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (sNu sTau : Fin N → ℝ)
    (z : Fin N → ExtendedQuadrotorAgent) (i j : Fin N) :
    commMismatchMargin m J sNu sTau z i j 0 = 0 := by
  simp [commMismatchMargin]

/-- Agent $i$'s decentralized robust torque-aware QP optimality predicate (Section IV-B):
$w_i^\star = \arg\min_{w_i \in \mathcal{W}_{a,i}(z_i)} \frac{1}{2} \|w_i - w_i^{\mathrm{nom}}
\|_{H_i}^2$ subject to $\eta_{4,ij}^{\mathrm{ref}}(z, w_i, w_j^{\mathrm{ref}}) \ge
\rho_{ij}^{(4)}(z) + \rho_{ij}^{\mathrm{comm}}(z)$ for all $j \in \mathcal{N}_i$. -/
def IsDecentralizedTorqueAwareQPOpt {N : ℕ} (m : Fin N → ℝ)
    (J : Fin N → Matrix (Fin 3) (Fin 3) ℝ) (dMin : ℝ) (α₁ α₂ α₃ α₄ αf₁ αf₂ : ℝ → ℝ)
    (fMin fMax : Fin N → ℝ) (W0i : Set (EuclideanSpace ℝ (Fin 4)))
    (Hi : Matrix (Fin 4) (Fin 4) ℝ) (z : Fin N → ExtendedQuadrotorAgent) (i : Fin N)
    (neighbors : Finset (Fin N)) (wRef : Fin N → EuclideanSpace ℝ (Fin 4))
    (ρ4 ρComm : Fin N → ℝ) (wNomI wStarI : EuclideanSpace ℝ (Fin 4)) : Prop :=
  wStarI ∈ agentExtendedAdmissibleSet (fMin i) (fMax i) αf₁ αf₂ W0i (z i) ∧
  (∀ j ∈ neighbors,
    ρ4 j + ρComm j ≤
      eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (lpToAgentInput wStarI) (lpToAgentInput (wRef j)))) ∧
  ∀ wi ∈ agentExtendedAdmissibleSet (fMin i) (fMax i) αf₁ αf₂ W0i (z i),
    (∀ j ∈ neighbors,
      ρ4 j + ρComm j ≤
        eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
          (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput (wRef j)))) →
    torqueAwareQPObj Hi wStarI wNomI ≤ torqueAwareQPObj Hi wi wNomI

/-- Soundness of the decentralized robust constraint with communication mismatch margin
(Section IV-B, Eq. `(24)`): if $\|\bar{w}_j - \bar{w}_j^{\mathrm{ref}}\| \le \varepsilon_{ij}$
for $\bar{w}_j = S_j^{-1} w_j$ and $\bar{w}_j^{\mathrm{ref}} = S_j^{-1} w_j^{\mathrm{ref}}$, then
$\eta_{4,ij}^{\mathrm{ref}}(z, w_i, w_j) \ge \eta_{4,ij}^{\mathrm{ref}}(z, w_i, w_j^{\mathrm{ref}})
- \rho_{ij}^{\mathrm{comm}}(z)$, so the local decentralized QP constraint implies the robust
pairwise HOCBF condition $\eta_{4,ij}^{\mathrm{ref}}(z, w_i, w_j) \ge \rho_{ij}^{(4)}(z)$. -/
theorem decentralized_comm_margin_sound {N : ℕ} {m sNu sTau : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {dMin ρ4 εij : ℝ}
    {α₁ α₂ α₃ α₄ : ℝ → ℝ} {z : Fin N → ExtendedQuadrotorAgent} {i j : Fin N}
    {wi wj wjRef : EuclideanSpace ℝ (Fin 4)}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k)
    (hmismatch :
      ‖WithLp.toLp 2 ((agentInputScaleMatrix sNu sTau j)⁻¹ *ᵥ wj.ofLp) -
        WithLp.toLp 2 ((agentInputScaleMatrix sNu sTau j)⁻¹ *ᵥ wjRef.ofLp)‖ ≤ εij) :
    eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wjRef)) -
      commMismatchMargin m J sNu sTau z i j εij ≤
      eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wj)) ∧
    (ρ4 + commMismatchMargin m J sNu sTau z i j εij ≤
        eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
          (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wjRef)) →
      ρ4 ≤ eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wj))) := by
  let Sj := agentInputScaleMatrix sNu sTau j
  have : Invertible Sj := (agentInputScaleMatrix_posDef hsNu hsTau j).isUnit.invertible
  let wBarj : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Sj⁻¹ *ᵥ wj.ofLp)
  let wBarjRef : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Sj⁻¹ *ᵥ wjRef.ofLp)
  have hS_inv : ∀ u : EuclideanSpace ℝ (Fin 4),
      WithLp.toLp 2 (Sj *ᵥ (WithLp.toLp 2 (Sj⁻¹ *ᵥ u.ofLp) : EuclideanSpace ℝ (Fin 4)).ofLp) = u :=
    fun u ↦ by
      ext r
      change (Sj *ᵥ (Sj⁻¹ *ᵥ u.ofLp)) r = u.ofLp r
      rw [Matrix.mulVec_mulVec, Matrix.mul_inv_of_invertible, Matrix.one_mulVec]
  let AijjS := extendedInputRightScaledBlock m J sNu sTau z i j
  have hdiff_inner : ⟪extendedInputRightBlock m J z i j, wj - wjRef⟫_ℝ =
      ⟪AijjS, wBarj - wBarjRef⟫_ℝ := by
    have h1 : ⟪AijjS, wBarj⟫_ℝ = ⟪extendedInputRightBlock m J z i j, wj⟫_ℝ := by
      dsimp only [AijjS, wBarj]
      rw [inner_extendedInputRightScaledBlock, hS_inv]
    have h2 : ⟪AijjS, wBarjRef⟫_ℝ = ⟪extendedInputRightBlock m J z i j, wjRef⟫_ℝ := by
      dsimp only [AijjS, wBarjRef]
      rw [inner_extendedInputRightScaledBlock, hS_inv]
    rw [inner_sub_right, inner_sub_right, h1, h2]
  have hcs : |⟪AijjS, wBarj - wBarjRef⟫_ℝ| ≤ ‖AijjS‖ * ‖wBarj - wBarjRef‖ :=
    abs_real_inner_le_norm AijjS (wBarj - wBarjRef)
  have hbound : -commMismatchMargin m J sNu sTau z i j εij ≤ ⟪AijjS, wBarj - wBarjRef⟫_ℝ := by
    have hmul : ‖AijjS‖ * ‖wBarj - wBarjRef‖ ≤ commMismatchMargin m J sNu sTau z i j εij :=
      mul_le_mul_of_nonneg_left hmismatch (norm_nonneg AijjS)
    have habs := (abs_le.mp (hcs.trans hmul)).1
    linarith
  have hsplit : eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wj)) =
      eta4Ref m J dMin α₁ α₂ α₃ α₄ z i j
        (pairExtendedInput (lpToAgentInput wi) (lpToAgentInput wjRef)) +
      ⟪AijjS, wBarj - wBarjRef⟫_ℝ := by
    rw [eta4Ref_def, eta4Ref_def, inner_extendedInputRow_split, inner_extendedInputRow_split]
    have hsplit_inner : ⟪extendedInputRightBlock m J z i j, wj⟫_ℝ -
        ⟪extendedInputRightBlock m J z i j, wjRef⟫_ℝ = ⟪AijjS, wBarj - wBarjRef⟫_ℝ := by
      rw [← inner_sub_right, hdiff_inner]
    linarith [hsplit_inner]
  refine ⟨by linarith, fun hloc ↦ by linarith⟩

/-- Analogous mismatch bound directly on the unshifted fourth-order reference derivative
$h_{ij,\mathrm{ref}}^{(4)}(z, w_i, w_j)$ (Section IV-B). -/
theorem decentralized_comm_margin_fourthOrderRefDeriv {N : ℕ} {m sNu sTau : Fin N → ℝ}
    {J : Fin N → Matrix (Fin 3) (Fin 3) ℝ} {εij : ℝ}
    {z : Fin N → ExtendedQuadrotorAgent} {i j : Fin N}
    {wi wj wjRef : EuclideanSpace ℝ (Fin 4)}
    (hsNu : ∀ k, 0 < sNu k) (hsTau : ∀ k, 0 < sTau k)
    (hmismatch :
      ‖WithLp.toLp 2 ((agentInputScaleMatrix sNu sTau j)⁻¹ *ᵥ wj.ofLp) -
        WithLp.toLp 2 ((agentInputScaleMatrix sNu sTau j)⁻¹ *ᵥ wjRef.ofLp)‖ ≤ εij) :
    fourthOrderRefDeriv m J z i j (lpToAgentInput wi) (lpToAgentInput wjRef) -
      commMismatchMargin m J sNu sTau z i j εij ≤
      fourthOrderRefDeriv m J z i j (lpToAgentInput wi) (lpToAgentInput wj) := by
  have h := (decentralized_comm_margin_sound (m := m) (J := J) (dMin := 0) (ρ4 := 0)
    (α₁ := id) (α₂ := id) (α₃ := id) (α₄ := id) (z := z) (i := i) (wi := wi)
    hsNu hsTau hmismatch).1
  rw [eta4Ref_def, eta4Ref_def] at h
  rw [fourthOrderRefDeriv_def, fourthOrderRefDeriv_def]
  linarith

/-! ### Non-Vacuity and Separation Witnesses on the Section V Three-Quadrotor Benchmark -/

/-- Benchmark vehicle mass $m_i = 1.30\text{ kg}$ (Section V). -/
noncomputable def benchmark3QuadMass : Fin 3 → ℝ := fun _ ↦ 13 / 10

/-- Benchmark inertia tensor $J_i = \mathrm{diag}(0.022, 0.022, 0.040)\text{ kg\,m}^2$
(Section V). -/
noncomputable def benchmark3QuadInertia : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![22 / 1000, 22 / 1000, 40 / 1000]

theorem benchmark3QuadInertia_posDef : benchmark3QuadInertia.PosDef := by
  rw [benchmark3QuadInertia, Matrix.posDef_diagonal_iff]
  intro k
  fin_cases k <;> norm_num

theorem benchmark3Quad_maxEigenvalue3_eq :
    maxEigenvalue3 benchmark3QuadInertia_posDef = 40 / 1000 := by
  refine le_antisymm ?_ ?_
  · rw [maxEigenvalue3_def, Finset.sup'_le_iff]
    intro k _
    let b := benchmark3QuadInertia_posDef.1.eigenvectorBasis
    have hbk_norm : ‖b k‖ = 1 := b.orthonormal.1 k
    have heig : benchmark3QuadInertia *ᵥ (b k).ofLp =
        benchmark3QuadInertia_posDef.1.eigenvalues k • (b k).ofLp :=
      benchmark3QuadInertia_posDef.1.mulVec_eigenvectorBasis k
    have hlam_pos : 0 ≤ benchmark3QuadInertia_posDef.1.eigenvalues k :=
      (benchmark3QuadInertia_posDef.eigenvalues_pos k).le
    have hnorm_eq : ‖WithLp.toLp 2 (benchmark3QuadInertia *ᵥ (b k).ofLp)‖ =
        benchmark3QuadInertia_posDef.1.eigenvalues k := by
      have hlp : (WithLp.toLp 2 (benchmark3QuadInertia *ᵥ (b k).ofLp) : Vec3) =
          benchmark3QuadInertia_posDef.1.eigenvalues k • b k := by
        ext r; exact congr_fun heig r
      rw [hlp, norm_smul, Real.norm_of_nonneg hlam_pos, hbk_norm, mul_one]
    have hsq_le : ‖WithLp.toLp 2 (benchmark3QuadInertia *ᵥ (b k).ofLp)‖ ^ 2 ≤
        ((40 / 1000 : ℝ) * ‖b k‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
        Fin.sum_univ_three]
      have h0 : ‖(WithLp.toLp 2 (benchmark3QuadInertia *ᵥ (b k).ofLp)).ofLp 0‖ ^ 2 ≤
          (40 / 1000) ^ 2 * ‖(b k).ofLp 0‖ ^ 2 := by
        simp only [benchmark3QuadInertia, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_zero]
        nlinarith [sq_nonneg ((b k).ofLp 0)]
      have h1 : ‖(WithLp.toLp 2 (benchmark3QuadInertia *ᵥ (b k).ofLp)).ofLp 1‖ ^ 2 ≤
          (40 / 1000) ^ 2 * ‖(b k).ofLp 1‖ ^ 2 := by
        simp only [benchmark3QuadInertia, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val_one, Matrix.cons_val]
        nlinarith [sq_nonneg ((b k).ofLp 1)]
      have h2 : ‖(WithLp.toLp 2 (benchmark3QuadInertia *ᵥ (b k).ofLp)).ofLp 2‖ ^ 2 ≤
          (40 / 1000) ^ 2 * ‖(b k).ofLp 2‖ ^ 2 := by
        simp only [benchmark3QuadInertia, Matrix.mulVec_diagonal, Real.norm_eq_abs, sq_abs,
          Matrix.cons_val]
        nlinarith [sq_nonneg ((b k).ofLp 2)]
      linarith
    rw [hnorm_eq, hbk_norm, mul_one] at hsq_le
    nlinarith
  · have hle := mulVec_norm_le_maxEigenvalue3 benchmark3QuadInertia_posDef e3
    have he3_norm : ‖e3‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [e3_apply]
    have hJe3_norm : ‖WithLp.toLp 2 (benchmark3QuadInertia *ᵥ e3.ofLp)‖ = 40 / 1000 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [benchmark3QuadInertia, Matrix.mulVec_diagonal, e3_apply]
    rw [he3_norm, hJe3_norm, mul_one] at hle
    exact hle

/-- Exact evaluation of the uniform extended effectiveness lower bound (Eq. `(13)` and Section V):
$\frac{2 d_{\min}}{m_i} \min\left\{s_{\nu,i}, \frac{f_i^{\min} s_{\tau,i}}{\lambda_{\max}(J_i)}
\right\} = \frac{1000}{13} \approx 76.923$ for $d_{\min} = 0.8$, $m_i = 1.30$, $f_i^{\min} = 1$,
$s_{\nu,i} = 100$, $s_{\tau,i} = 2.5$, and $\lambda_{\max}(J_i) = 0.040$. -/
theorem benchmark3Quad_uniform_bound_eq :
    (2 * (4 / 5 : ℝ) / (13 / 10)) *
        min (100 : ℝ) (1 * (5 / 2) / maxEigenvalue3 benchmark3QuadInertia_posDef) =
      1000 / 13 := by
  rw [benchmark3Quad_maxEigenvalue3_eq]
  norm_num

/-- Non-vacuity and singularity-removal witness on the Section V three-quadrotor system:
at a horizontal crossing configuration in $\mathcal{C}_{01} \cap \Sigma_{01}^{\mathrm{th}}$
($d_{\min} = 0.8$, $\|p_{01}\| = 2 \ge 0.8$, upright hover attitude $R_k = I$, positive thrust
$f_k = 13/10 \cdot 981/100 \in [1, 25]$), the second-order thrust-effectiveness measure vanishes
($\gamma_{01}^{\mathrm{th}}(x) = 0$), whereas the dynamically extended input row is nonzero and
satisfies $\gamma_{01}^{\mathrm{ext}, S}(z) \ge 1000/13 > 0$. -/
theorem benchmark3Quad_singularity_removal_witness :
    let z : Fin 3 → ExtendedQuadrotorAgent := ![
      ⟨⟨WithLp.toLp 2 ![-1, 0, 3 / 2], 0, 1, 0⟩, 13 / 10 * (981 / 100), 0⟩,
      ⟨⟨WithLp.toLp 2 ![1, 0, 3 / 2], 0, 1, 0⟩, 13 / 10 * (981 / 100), 0⟩,
      ⟨⟨WithLp.toLp 2 ![0, 2, 12 / 5], 0, 1, 0⟩, 13 / 10 * (981 / 100), 0⟩
    ]
    let J : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ benchmark3QuadInertia
    let sNu : Fin 3 → ℝ := fun _ ↦ 100
    let sTau : Fin 3 → ℝ := fun _ ↦ 5 / 2
    extendedToBase z ∈ pairwiseSafeSet 3 (4 / 5) 0 1 ∧
    extendedToBase z ∈ thrustSingularSet benchmark3QuadMass 0 1 ∧
    thrustEffectiveness benchmark3QuadMass (extendedToBase z) 0 1 = 0 ∧
    extendedInputRow benchmark3QuadMass J z 0 1 ≠ 0 ∧
    1000 / 13 ≤ extendedInputEffectiveness benchmark3QuadMass J sNu sTau z 0 1 := by
  intro z J sNu sTau
  have hsafe : extendedToBase z ∈ pairwiseSafeSet 3 (4 / 5) 0 1 := by
    rw [mem_pairwiseSafeSet_iff, pairwiseBarrier_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [z, relPos_def]
    norm_num
  have hsing : extendedToBase z ∈ thrustSingularSet benchmark3QuadMass 0 1 := by
    rw [mem_thrustSingularSet_iff (by norm_num [benchmark3QuadMass])
      (by norm_num [benchmark3QuadMass])]
    refine ⟨?_, ?_⟩ <;>
    · simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
        thrustDir_def, rotMulVec_apply]
      simp [z, relPos_def]
  have hth_eff : thrustEffectiveness benchmark3QuadMass (extendedToBase z) 0 1 = 0 :=
    (thrustEffectiveness_eq_zero_iff benchmark3QuadMass (extendedToBase z) 0 1).mpr hsing
  have hthm31 := singularity_removal_and_uniform_bound
    (m := benchmark3QuadMass) (J := J) (sNu := sNu) (sTau := sTau)
    (fMin := fun _ ↦ 1) (fMax := fun _ ↦ 25) (dMin := 4 / 5)
    (fun _ ↦ by norm_num [benchmark3QuadMass])
    (fun _ ↦ benchmark3QuadInertia_posDef)
    (fun _ ↦ by norm_num [sNu])
    (fun _ ↦ by norm_num [sTau])
    (by norm_num)
    hsafe
  have hrow_ne : extendedInputRow benchmark3QuadMass J z 0 1 ≠ 0 :=
    hthm31.1 (Or.inl (by norm_num [z]))
  have hunif := (hthm31.2.2.2.1 (by norm_num) (by norm_num [z]) (by norm_num [z])).1
  have hbnd : (2 * (4 / 5 : ℝ) / benchmark3QuadMass 0) *
      min (sNu 0) (1 * sTau 0 / maxEigenvalue3 benchmark3QuadInertia_posDef) = 1000 / 13 := by
    simpa [benchmark3QuadMass, sNu, sTau] using benchmark3Quad_uniform_bound_eq
  rw [hbnd] at hunif
  exact ⟨hsafe, hsing, hth_eff, hrow_ne, hunif⟩

/-- Separation witness for Remark 2.3 and Section V:
there exists a three-quadrotor configuration in the safe set with Section V parameters
($m_i = 1.30$, $d_{\min} = 0.8$, $f_i \in [1, 25]$, $\alpha_1(s) = \alpha_2(s) = 8s$) where all
three pairwise thrust-effectiveness measures $\gamma_{01}^{\mathrm{th}}, \gamma_{12}^{\mathrm{th}},
\gamma_{02}^{\mathrm{th}}$ are strictly positive (every pair is nonsingular), yet the exact
aggregate robust thrust-feasibility margin $\Gamma_{\mathrm{th}}^{\mathrm{rob}}(x)$ evaluated via
`robustThrustMarginOf` over $\mathcal{F} = [1, 25]^3$ is strictly negative (infeasible). -/
theorem benchmark3Quad_nonsingular_infeasible_thrust_witness :
    let x : Fin 3 → QuadrotorAgent := ![
      ⟨WithLp.toLp 2 ![0, 0, 1], 0, 1, 0⟩,
      ⟨WithLp.toLp 2 ![1, 0, 2], 0, 1, 0⟩,
      ⟨WithLp.toLp 2 ![0, 1, 3], 0, 1, 0⟩
    ]
    let edges : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (0, 2)]
    let α₁ : ℝ → ℝ := fun s ↦ 8 * s
    let α₁' : ℝ → ℝ := fun _ ↦ 8
    let α₂ : ℝ → ℝ := fun s ↦ 8 * s
    let μf : Fin 3 → Vec3 → Vec3 → Vec3 := fun _ _ _ ↦ 0
    let dBar : Fin 3 → Vec3 → Vec3 → ℝ := fun _ _ _ ↦ 39
    (∀ e : Fin 3, x ∈ pairwiseSafeSet 3 (4 / 5) (edges e).1 (edges e).2) ∧
    (∀ e : Fin 3, 0 < thrustEffectiveness benchmark3QuadMass x (edges e).1 (edges e).2) ∧
    robustThrustMarginOf benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf dBar edges
      (fun _ ↦ 1) (fun _ ↦ 25) x < 0 := by
  intro x edges α₁ α₁' α₂ μf dBar
  have hsafe : ∀ e : Fin 3, x ∈ pairwiseSafeSet 3 (4 / 5) (edges e).1 (edges e).2 := by
    intro e
    fin_cases e <;>
    · rw [mem_pairwiseSafeSet_iff, pairwiseBarrier_def, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three]
      simp [x, edges, relPos_def]
      norm_num
  have hnonsing : ∀ e : Fin 3,
      0 < thrustEffectiveness benchmark3QuadMass x (edges e).1 (edges e).2 := by
    intro e
    rw [thrustEffectiveness_def, norm_pos_iff]
    intro h0
    have hc0 := congr_fun (congr_arg WithLp.ofLp h0) 0
    fin_cases e <;>
    · simp only [thrustRow_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        Fin.sum_univ_three, thrustDir_def, rotMulVec_apply] at hc0
      simp [x, edges, relPos_def, benchmark3QuadMass] at hc0
      norm_num at hc0
  have hbox_ne : (thrustBox (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 25)).Nonempty := by
    refine ⟨WithLp.toLp 2 (fun _ ↦ 1), ?_⟩
    rw [mem_thrustBox_iff]
    exact fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hth0 : 50 ≤ robustThrustThreshold benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf dBar x 0 1 := by
    have hnorm_ge : (14 / 10 : ℝ) ≤ ‖relPos x 0 1‖ := by
      have hsq : (14 / 10 : ℝ) ^ 2 ≤ ‖relPos x 0 1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [x, relPos_def]
        norm_num
      nlinarith [norm_nonneg (relPos x 0 1)]
    have hdrift : secondOrderKnownDrift benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf x 0 1 =
        2176 / 25 := by
      simp [secondOrderKnownDrift_def, hocbfPhi1_def, pairwiseBarrier_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, x, relPos_def, relVel_def, α₁, α₁', α₂, μf]
      norm_num
    have hres : 168 ≤ secondOrderResidualBound benchmark3QuadMass dBar x 0 1 := by
      rw [secondOrderResidualBound_def]
      have hcoef : dBar 0 (x 0).p (x 0).v / benchmark3QuadMass 0 +
          dBar 1 (x 1).p (x 1).v / benchmark3QuadMass 1 = 60 := by
        norm_num [dBar, benchmark3QuadMass]
      rw [hcoef]
      linarith
    rw [robustThrustThreshold_def, hdrift]
    linarith
  have hth1 : 50 ≤ robustThrustThreshold benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf dBar x 1 2 := by
    have hnorm_ge : (17 / 10 : ℝ) ≤ ‖relPos x 1 2‖ := by
      have hsq : (17 / 10 : ℝ) ^ 2 ≤ ‖relPos x 1 2‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [x, relPos_def]
        norm_num
      nlinarith [norm_nonneg (relPos x 1 2)]
    have hdrift : secondOrderKnownDrift benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf x 1 2 =
        3776 / 25 := by
      simp [secondOrderKnownDrift_def, hocbfPhi1_def, pairwiseBarrier_def,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, x, relPos_def, relVel_def, α₁, α₁', α₂, μf]
      norm_num
    have hres : 204 ≤ secondOrderResidualBound benchmark3QuadMass dBar x 1 2 := by
      rw [secondOrderResidualBound_def]
      have hcoef : dBar 1 (x 1).p (x 1).v / benchmark3QuadMass 1 +
          dBar 2 (x 2).p (x 2).v / benchmark3QuadMass 2 = 60 := by
        norm_num [dBar, benchmark3QuadMass]
      rw [hcoef]
      linarith
    rw [robustThrustThreshold_def, hdrift]
    linarith
  have hmargin_lt : robustThrustMarginOf benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf dBar edges
      (fun _ ↦ 1) (fun _ ↦ 25) x < 0 := by
    rw [robustThrustMarginOf_def, robustThrustMargin_def]
    let rRob : Fin 3 → ℝ :=
      fun e ↦ robustThrustThreshold benchmark3QuadMass (4 / 5) α₁ α₁' α₂ μf dBar x
        (edges e).1 (edges e).2
    have hbnd : ∀ f ∈ thrustBox (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 25),
        Finset.univ.inf' Finset.univ_nonempty
          (fun e : Fin 3 ↦ ⟪fullThrustRow benchmark3QuadMass x (edges e).1 (edges e).2, f⟫_ℝ -
            rRob e) ≤ 240 / 13 - 50 := by
      intro f hf
      rw [mem_thrustBox_iff] at hf
      have hf0 := hf 0
      have hf2 := hf 2
      have h0 : ⟪fullThrustRow benchmark3QuadMass x (edges 0).1 (edges 0).2, f⟫_ℝ =
          (20 / 13 : ℝ) * (f 1 - f 0) := by
        simp only [edges, fullThrustRow_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three]
        simp [x, relPos_def, benchmark3QuadMass]
        simp [thrustDir_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e3_apply]
        ring
      have h1 : ⟪fullThrustRow benchmark3QuadMass x (edges 1).1 (edges 1).2, f⟫_ℝ =
          (20 / 13 : ℝ) * (f 2 - f 1) := by
        simp only [edges, fullThrustRow_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
          Fin.sum_univ_three]
        simp [x, relPos_def, benchmark3QuadMass]
        simp [thrustDir_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, e3_apply]
        ring
      have hle0 := Finset.inf'_le
        (f := fun e : Fin 3 ↦
          ⟪fullThrustRow benchmark3QuadMass x (edges e).1 (edges e).2, f⟫_ℝ - rRob e)
        (Finset.mem_univ (0 : Fin 3))
      have hle1 := Finset.inf'_le
        (f := fun e : Fin 3 ↦
          ⟪fullThrustRow benchmark3QuadMass x (edges e).1 (edges e).2, f⟫_ℝ - rRob e)
        (Finset.mem_univ (1 : Fin 3))
      have hr0 : 50 ≤ rRob 0 := hth0
      have hr1 : 50 ≤ rRob 1 := hth1
      rw [h0] at hle0
      rw [h1] at hle1
      linarith [hf0.1, hf2.2]
    have hsup_le : sSup ((fun f ↦ Finset.univ.inf' Finset.univ_nonempty
          (fun e : Fin 3 ↦
            ⟪fullThrustRow benchmark3QuadMass x (edges e).1 (edges e).2, f⟫_ℝ - rRob e)) ''
        thrustBox (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ 25)) ≤ 240 / 13 - 50 := by
      refine csSup_le (hbox_ne.image _) ?_
      rintro y ⟨f, hf, rfl⟩
      exact hbnd f hf
    linarith
  exact ⟨hsafe, hnonsing, hmargin_lt⟩

/-- Joint non-vacuity witness for Theorem 3.3 (`torqueAwareQP_safety_and_nominal_recovery`):
two hovering quadrotors at $p_0 = (0, 0, 2)$, $p_1 = (2, 0, 2)$ with $R_i = I$, $v_i = 0$,
$\Omega_i = 0$, $f_i = m_i g_0$, $q_i = 0$, Section V gains $\alpha_k(s) = 8s$, $\alpha_{f,k}(s)
= 4s$, thrust box $[1, 25]$, compact convex actuator box $|\nu_i| \le 100$, $\|\tau_i\|_\infty \le
2.5$, $H = I$, $w^{\mathrm{nom}} = 0$, and $w^\star(t) = 0$ satisfy EVERY hypothesis of Theorem 3.3
jointly under standard Lean axioms, yielding forward invariance, collision avoidance
$\|p_{01}(t)\| \ge 0.8$, thrust bounds $f_i(t) \in [1, 25]$, and exact nominal input recovery
$w^\star(t) = 0$. -/
theorem torqueAwareQP_hover_nonvacuity_witness :
    let m : Fin 2 → ℝ := fun _ ↦ 13 / 10
    let J : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ benchmark3QuadInertia
    let g₀ : ℝ := 981 / 100
    let dMin : ℝ := 4 / 5
    let fMin : Fin 2 → ℝ := fun _ ↦ 1
    let fMax : Fin 2 → ℝ := fun _ ↦ 25
    let edges : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
    let α₁ : ℝ → ℝ := fun s ↦ 8 * s
    let αf₁ : ℝ → ℝ := fun s ↦ 4 * s
    let Δf : Fin 2 → Vec3 → Vec3 → Vec3 := fun _ _ _ ↦ 0
    let Δτ : Fin 2 → QuadrotorAgent → Vec3 := fun _ _ ↦ 0
    let z0 : Fin 2 → ExtendedQuadrotorAgent := ![
      ⟨⟨WithLp.toLp 2 ![0, 0, 2], 0, 1, 0⟩, 13 / 10 * (981 / 100), 0⟩,
      ⟨⟨WithLp.toLp 2 ![2, 0, 2], 0, 1, 0⟩, 13 / 10 * (981 / 100), 0⟩
    ]
    let z : ℝ → Fin 2 → ExtendedQuadrotorAgent := fun _ ↦ z0
    let W0 : Set (EuclideanSpace ℝ (Fin (4 * 2))) :=
      {w | ∀ i : Fin 2, |teamNu w i| ≤ 100 ∧ ∀ c : Fin 3, |teamTau w i c| ≤ 5 / 2}
    let H : Matrix (Fin (4 * 2)) (Fin (4 * 2)) ℝ := 1
    let wNom : (Fin 2 → ExtendedQuadrotorAgent) → EuclideanSpace ℝ (Fin (4 * 2)) := fun _ ↦ 0
    let wStar : ℝ → EuclideanSpace ℝ (Fin (4 * 2)) := fun _ ↦ 0
    let ρ4 : Fin 1 → (Fin 2 → ExtendedQuadrotorAgent) → ℝ := fun _ _ ↦ 0
    IsExtendedQuadrotorTraj m J g₀ Δf Δτ
      (fun t i ↦ teamNu (wStar t) i) (fun t i ↦ teamTau (wStar t) i) z ∧
    Convex ℝ W0 ∧
    IsCompact W0 ∧
    W0.Nonempty ∧
    H.PosDef ∧
    ODE.IsExtendedClassK α₁ ∧
    ODE.IsExtendedClassK αf₁ ∧
    ContDiff ℝ 3 α₁ ∧
    ContDiff ℝ 2 α₁ ∧
    ContDiff ℝ 1 α₁ ∧
    ContDiff ℝ 1 αf₁ ∧
    (∀ e : Fin 1, ∀ t : ℝ, 0 ≤ t →
      |fourthOrderResidual m J g₀ dMin α₁ α₁ α₁ α₁ Δf Δτ (z t) (edges e).1 (edges e).2| ≤
        ρ4 e (z t)) ∧
    (∀ t : ℝ, 0 ≤ t →
      IsTorqueAwareQPOpt H
        (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₁ (z t))
        (fun e ↦ fullExtendedInputRow m J (z t) (edges e).1 (edges e).2)
        (fun e ↦ ρ4 e (z t) -
          fourthOrderRefHOCBFDrift m J dMin α₁ α₁ α₁ α₁ (z t) (edges e).1 (edges e).2)
        (wNom (z t)) (wStar t)) ∧
    z 0 ∈ extendedSafeSetH m g₀ dMin α₁ α₁ α₁ Δf edges ∩
      extendedSafeSetF fMin fMax αf₁ ∧
    (∀ t : ℝ, 0 ≤ t →
      wStar t ∈ W0 ∧
      dMin ≤ ‖relPos (extendedToBase (z t)) 0 1‖ ∧
      ∀ i : Fin 2, fMin i ≤ (z t i).f ∧ (z t i).f ≤ fMax i) := by
  intro m J g₀ dMin fMin fMax edges α₁ αf₁ Δf Δτ z0 z W0 H wNom wStar ρ4
  have hderiv8 : deriv α₁ = fun _ ↦ (8 : ℝ) := by
    ext s; simp [α₁, deriv_const_mul_id]
  have hderiv4 : deriv αf₁ = fun _ ↦ (4 : ℝ) := by
    ext s; simp [αf₁, deriv_const_mul_id]
  have hderiv8_2 : deriv (deriv α₁) = fun _ ↦ (0 : ℝ) := by
    rw [hderiv8]; simp
  have hderiv8_3 : deriv (deriv (deriv α₁)) = fun _ ↦ (0 : ℝ) := by
    rw [hderiv8_2]; simp
  have hzero_tau : ∀ t i, teamTau (wStar t) i = 0 := fun t i ↦ by
    ext c; simp [wStar]
  have hzero_nu : ∀ t i, teamNu (wStar t) i = 0 := fun t i ↦ by
    simp [wStar, teamNu_def]
  have hv_eq : ∀ i : Fin 2,
      ((z0 i).f / m i) • thrustDir (z0 i).R + gravityVec g₀ +
        (1 / m i) • Δf i (z0 i).p (z0 i).v = 0 := fun i ↦ by
    have hR : (z0 i).R = 1 := by fin_cases i <;> rfl
    have hf : (z0 i).f = 13 / 10 * (981 / 100) := by fin_cases i <;> rfl
    ext k
    fin_cases k <;> simp [hR, hf, m, g₀, Δf, thrustDir_def, gravityVec_apply]
  have htraj : IsExtendedQuadrotorTraj m J g₀ Δf Δτ
      (fun t i ↦ teamNu (wStar t) i) (fun t i ↦ teamTau (wStar t) i) z := by
    refine ⟨⟨fun _ ↦ by norm_num [m], fun _ ↦ benchmark3QuadInertia_posDef,
      by norm_num [g₀], ?_, ?_, ?_, ?_⟩, ?_, ?_, fun _ ↦ contDiff_const⟩
    · intro i t _
      have hv0 : (extendedToBase (z t) i).v = 0 := by
        rw [extendedToBase_apply]; fin_cases i <;> rfl
      rw [hv0]
      simp_rw [extendedToBase_apply, z]
      exact hasDerivWithinAt_const t (Set.Ici 0) (z0 i).p
    · intro i t _
      have hΩ0 : (extendedToBase (z t) i).Ω = 0 := by
        rw [extendedToBase_apply]; fin_cases i <;> rfl
      rw [hΩ0, hat_zero, mul_zero]
      simp_rw [extendedToBase_apply, z]
      have h0 : ContinuousLinearMap.toSpanSingleton ℝ (0 : Matrix (Fin 3) (Fin 3) ℝ) = 0 :=
        ContinuousLinearMap.ext fun c ↦ by simp
      change HasFDerivWithinAt (fun _ : ℝ ↦ (z0 i).R.1)
        (ContinuousLinearMap.toSpanSingleton ℝ (0 : Matrix (Fin 3) (Fin 3) ℝ)) (Set.Ici 0) t
      rw [h0]
      exact hasFDerivWithinAt_const (𝕜 := ℝ) (z0 i).R.1 t (Set.Ici 0)
    · intro i t _
      have hfi : (z t i).f = (z0 i).f := rfl
      have hRi : (extendedToBase (z t) i).R = (z0 i).R := by
        rw [extendedToBase_apply]
      have hpi : (extendedToBase (z t) i).p = (z0 i).p := by
        rw [extendedToBase_apply]
      have hvi : (extendedToBase (z t) i).v = (z0 i).v := by
        rw [extendedToBase_apply]
      rw [hfi, hRi, hpi, hvi, hv_eq i]
      simp_rw [extendedToBase_apply, z]
      exact hasDerivWithinAt_const t (Set.Ici 0) (z0 i).v
    · intro i t _
      have hΩ0 : (extendedToBase (z t) i).Ω = 0 := by
        rw [extendedToBase_apply]; fin_cases i <;> rfl
      have hτ0 : teamTau (wStar t) i = 0 := hzero_tau t i
      have hΔ0 : Δτ i (extendedToBase (z t) i) = 0 := rfl
      rw [hΩ0, hτ0, hΔ0]
      simp only [cross3_zero_left, add_zero, sub_zero, show (0 : Vec3).ofLp = 0 from rfl,
        Matrix.mulVec_zero, WithLp.toLp_zero]
      simp_rw [extendedToBase_apply, z]
      exact hasDerivWithinAt_const t (Set.Ici 0) (z0 i).Ω
    · intro i t _
      have hq0 : (z t i).q = 0 := by fin_cases i <;> rfl
      rw [hq0]
      exact hasDerivWithinAt_const t (Set.Ici 0) (z0 i).f
    · intro i t _
      rw [hzero_nu t i]
      exact hasDerivWithinAt_const t (Set.Ici 0) (z0 i).q
  have hH : H.PosDef := Matrix.PosDef.one
  have hα₁ : ODE.IsExtendedClassK α₁ := ODE.isExtendedClassK_mul_left (by norm_num)
  have hαf₁ : ODE.IsExtendedClassK αf₁ := ODE.isExtendedClassK_mul_left (by norm_num)
  have hcα₁_3 : ContDiff ℝ 3 α₁ := contDiff_const.mul contDiff_id
  have hcα₁_2 : ContDiff ℝ 2 α₁ := hcα₁_3.of_le (by norm_num)
  have hcα₁_1 : ContDiff ℝ 1 α₁ := hcα₁_3.of_le (by norm_num)
  have hcαf₁_1 : ContDiff ℝ 1 αf₁ := contDiff_const.mul contDiff_id
  have hres : ∀ e : Fin 1, ∀ t : ℝ, 0 ≤ t →
      |fourthOrderResidual m J g₀ dMin α₁ α₁ α₁ α₁ Δf Δτ (z t) (edges e).1 (edges e).2| ≤
        ρ4 e (z t) := fun e t _ ↦ by
    have hzero_res :
        fourthOrderResidual m J g₀ dMin α₁ α₁ α₁ α₁ Δf Δτ (z t) (edges e).1 (edges e).2 = 0 := by
      rw [fourthOrderResidual_def, fourthOrderRefHOCBFDrift_eq_true_zero]
      exact sub_self _
    rw [hzero_res, abs_zero]
  have hspec_eq : specificThrust (m 0) (z0 0) = specificThrust (m 1) (z0 1) := by
    simp [specificThrust_def, z0, m, thrustDir_def]
  have hdir_zero : ∀ k : Fin 2, thrustDirDeriv (z0 k).R (z0 k).Ω = 0 := fun k ↦ by
    have hΩ : (z0 k).Ω = 0 := by fin_cases k <;> rfl
    ext c
    simp [thrustDirDeriv_def, hΩ]
  have hrot_zero : ∀ k : Fin 2, rotThrustDrift (J k) (z0 k).toQuadrotorAgent = 0 := fun k ↦ by
    have hΩ : (z0 k).Ω = 0 := by fin_cases k <;> rfl
    ext c
    simp [rotThrustDrift_def, hΩ]
  have hspec_d : ∀ k : Fin 2, specificThrustDeriv (m k) (z0 k) = 0 := fun k ↦ by
    have hq : (z0 k).q = 0 := by fin_cases k <;> rfl
    simp [specificThrustDeriv_def, hq, hdir_zero k]
  have hspec_dd : ∀ k : Fin 2, specificThrustSecondDerivDrift (m k) (J k) (z0 k) = 0 := fun k ↦ by
    have hq : (z0 k).q = 0 := by fin_cases k <;> rfl
    simp [specificThrustSecondDerivDrift_def, hq, hdir_zero k, hrot_zero k]
  have heta0_val : eta0 dMin z0 0 1 = 84 / 25 := by
    rw [eta0_def, pairwiseBarrier_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [z0, relPos_def, dMin]
    norm_num
  have hdot_val : hDot z0 0 1 = 0 := by
    simp [hDot_def, relVel_def, z0]
  have hddot_val : hDDotTrue m Δf z0 0 1 = 0 := by
    rw [hDDotTrue_def, relAccelTrue_def]
    simp only [Δf, smul_zero, add_zero]
    rw [hspec_eq]
    simp [relVel_def, z0]
  have h3dot_val : h3DotTrue m g₀ Δf z0 0 1 = 0 := by
    have hvel0 : relVel (extendedToBase z0) 0 1 = 0 := by
      ext k; fin_cases k <;> simp [z0, relVel_def]
    have hpert : ∀ k : Fin 2, forcePerturbDeriv (m k) g₀ (Δf k) (z0 k) = 0 := fun k ↦ by
      simp [forcePerturbDeriv_def, Δf]
    simp [h3DotTrue_def, hvel0, relAccelDerivTrue_def, velSecondDerivTrue_def, hspec_d, hpert]
  have heta1_val : eta1 dMin α₁ z0 0 1 = 672 / 25 := by
    rw [eta1_def, heta0_val, hdot_val]
    norm_num [α₁]
  have heta2_val : eta2 m dMin α₁ α₁ Δf z0 0 1 = 5376 / 25 := by
    rw [eta2_def, heta0_val, hdot_val, hddot_val, heta1_val, hderiv8]
    norm_num [α₁]
  have heta3_val : eta3 m g₀ dMin α₁ α₁ α₁ Δf z0 0 1 = 43008 / 25 := by
    rw [eta3_def, heta0_val, hdot_val, hddot_val, h3dot_val, heta1_val, heta2_val, hderiv8_2,
      hderiv8]
    norm_num [α₁]
  have hdrift_pos : 0 ≤ fourthOrderRefHOCBFDrift m J dMin α₁ α₁ α₁ α₁ z0 0 1 := by
    rw [fourthOrderRefHOCBFDrift_def, fourthOrderTrueHOCBFDrift_def]
    have h4zero : h4DotTrueDrift m J 0 (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) z0 0 1 = 0 := by
      have ha : relAccelTrue m (fun _ _ _ ↦ 0) z0 0 1 = 0 := by
        simp [relAccelTrue_def, hspec_eq]
      have hda : relAccelDerivTrue m 0 (fun _ _ _ ↦ 0) z0 0 1 = 0 := by
        simp [relAccelDerivTrue_def, velSecondDerivTrue_def, forcePerturbDeriv_def, hspec_d]
      have hdda : relAccelSecondDerivDriftTrue m J 0 (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) z0 0 1 =
          0 := by
        simp [relAccelSecondDerivDriftTrue_def, forcePerturbSecondDeriv_def, hspec_dd]
      simp [h4DotTrueDrift_def, ha, hda, hdda]
    have h30 : h3DotTrue m 0 (fun _ _ _ ↦ 0) z0 0 1 = 0 := by
      have hv : relVel (extendedToBase z0) 0 1 = 0 := by
        ext k; fin_cases k <;> simp [z0, relVel_def]
      simp [h3DotTrue_def, hv, relAccelDerivTrue_def, velSecondDerivTrue_def,
        forcePerturbDeriv_def, hspec_d]
    have he3_zero : eta3 m 0 dMin α₁ α₁ α₁ (fun _ _ _ ↦ 0) z0 0 1 = 43008 / 25 := by
      rw [eta3_def, heta0_val, hdot_val, hddot_val, h30, heta1_val, heta2_val, hderiv8_2, hderiv8]
      norm_num [α₁]
    rw [h4zero, h30, heta0_val, hdot_val, hddot_val, heta1_val, heta2_val, he3_zero, hderiv8_3,
      hderiv8_2, hderiv8]
    dsimp only
    norm_num [α₁]
  have hW0_ne : W0.Nonempty :=
    ⟨0, fun _ ↦ ⟨by simp [teamNu_def], fun _ ↦ by simp [teamTau_apply]; norm_num⟩⟩
  have hW0_conv : Convex ℝ W0 := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab i
    refine ⟨?_, fun c ↦ ?_⟩
    · rw [teamNu_add, teamNu_smul, teamNu_smul]
      have h1 := (hw₁ i).1
      have h2 := (hw₂ i).1
      calc |a * teamNu w₁ i + b * teamNu w₂ i|
          ≤ |a * teamNu w₁ i| + |b * teamNu w₂ i| := abs_add_le _ _
        _ = a * |teamNu w₁ i| + b * |teamNu w₂ i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 100 + b * 100 := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
            (mul_le_mul_of_nonneg_left h2 hb)
        _ = 100 := by rw [← add_mul, hab, one_mul]
    · simp only [teamTau_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : |w₁ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)| ≤ 5 / 2 := by
        simpa [teamTau_apply] using (hw₁ i).2 c
      have h2 : |w₂ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)| ≤ 5 / 2 := by
        simpa [teamTau_apply] using (hw₂ i).2 c
      calc |a * w₁ (agentCoordIndex i ⟨c.1 + 1, by omega⟩) +
            b * w₂ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)|
          ≤ |a * w₁ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)| +
            |b * w₂ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)| := abs_add_le _ _
        _ = a * |w₁ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)| +
            b * |w₂ (agentCoordIndex i ⟨c.1 + 1, by omega⟩)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (5 / 2) + b * (5 / 2) := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
            (mul_le_mul_of_nonneg_left h2 hb)
        _ = 5 / 2 := by rw [← add_mul, hab, one_mul]
  have hW0_comp : IsCompact W0 := by
    have hclosed : IsClosed W0 := by
      have heq : W0 = (⋂ i : Fin 2, {w | |teamNu w i| ≤ 100}) ∩
          (⋂ i : Fin 2, ⋂ c : Fin 3, {w | |teamTau w i c| ≤ 5 / 2}) := by
        ext w
        simp only [W0, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
        exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i c ↦ (h i).2 c⟩,
          fun h i ↦ ⟨h.1 i, h.2 i⟩⟩
      rw [heq]
      refine (isClosed_iInter fun i ↦ isClosed_le (continuous_teamNu i).abs continuous_const).inter
        (isClosed_iInter fun i ↦ isClosed_iInter fun c ↦ ?_)
      have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin (4 * 2)) ↦ teamTau w i c) := by
        simp_rw [teamTau_apply]
        exact (EuclideanSpace.proj (agentCoordIndex i ⟨c.1 + 1, by omega⟩)).continuous
      exact isClosed_le hcont.abs continuous_const
    have hbdd : Bornology.IsBounded W0 := by
      refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin (4 * 2))))
        (r := 300)).subset fun w hw ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      have hcoord : ∀ r : Fin (4 * 2), |w r| ≤ 100 := fun r ↦ by
        have hnu : ∀ i : Fin 2, |w ⟨4 * i.1 + (0 : Fin 4).1, by omega⟩| ≤ 100 := fun i ↦ by
          have h := (hw i).1
          rw [teamNu_def, agentCoordIndex_def] at h
          exact h
        have htau : ∀ (i : Fin 2) (c : Fin 3),
            |w ⟨4 * i.1 + (c.1 + 1), by omega⟩| ≤ 100 := fun i c ↦ by
          have h := (hw i).2 c
          rw [teamTau_apply, agentCoordIndex_def] at h
          exact h.trans (by norm_num)
        fin_cases r <;> dsimp only
        · exact hnu 0
        · exact htau 0 0
        · exact htau 0 1
        · exact htau 0 2
        · exact hnu 1
        · exact htau 1 0
        · exact htau 1 1
        · exact htau 1 2
      have hsq : ‖w‖ ^ 2 ≤ (300 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hsum : ∑ r : Fin (4 * 2), ‖w r‖ ^ 2 ≤ ∑ _ : Fin (4 * 2), (100 : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (w r), hcoord r]) (hcoord r)
        have hconst : ∑ _ : Fin (4 * 2), (100 : ℝ) ^ 2 ≤ (300 : ℝ) ^ 2 := by norm_num
        exact hsum.trans hconst
      nlinarith [norm_nonneg w]
    exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have hW0_zero : ∀ t : ℝ, 0 ≤ t → wStar t ∈ W0 := fun t _ _ ↦
    ⟨by simp [wStar, teamNu_def], fun _ ↦ by simp [wStar, teamTau_apply]; norm_num⟩
  have hWa_zero : ∀ t : ℝ, 0 ≤ t →
      wStar t ∈ admissibleExtendedInputSet W0 fMin fMax αf₁ αf₁ (z t) := fun t ht ↦ by
    rw [mem_admissibleExtendedInputSet_iff]
    refine ⟨hW0_zero t ht, fun i ↦ ?_⟩
    have hf : (z t i).f = 13 / 10 * (981 / 100) := by fin_cases i <;> rfl
    have hq : (z t i).q = 0 := by fin_cases i <;> rfl
    have hfmin : fMin i = 1 := rfl
    have hfmax : fMax i = 25 := rfl
    have hnu0 : (teamAgentInput (wStar t) i).1 = 0 := by
      simp [wStar, teamAgentInput_fst, teamNu_def]
    simp only [thrustBarrier2Minus_def, thrustBarrier2Plus_def, thrustBarrier1Minus_def,
      thrustBarrier1Plus_def, thrustLowerBarrier_def, thrustUpperBarrier_def,
      hnu0, hderiv4, hq, hf, hfmin, hfmax]
    constructor <;> norm_num [αf₁]
  have hqp : ∀ t : ℝ, 0 ≤ t →
      IsTorqueAwareQPOpt H
        (admissibleExtendedInputSet W0 fMin fMax αf₁ αf₁ (z t))
        (fun e ↦ fullExtendedInputRow m J (z t) (edges e).1 (edges e).2)
        (fun e ↦ ρ4 e (z t) -
          fourthOrderRefHOCBFDrift m J dMin α₁ α₁ α₁ α₁ (z t) (edges e).1 (edges e).2)
        (wNom (z t)) (wStar t) := fun t ht ↦ by
    rw [IsTorqueAwareQPOpt_def]
    refine ⟨hWa_zero t ht, fun e ↦ ?_, fun w _ _ ↦ ?_⟩
    · simp only [ρ4, edges, wStar, inner_zero_right, z]
      linarith
    · simp only [torqueAwareQPObj_def, wStar, wNom, sub_zero, inner_zero_left, mul_zero,
        H, Matrix.one_mulVec, WithLp.toLp_ofLp, real_inner_self_eq_norm_sq]
      positivity
  have hinit : z 0 ∈ extendedSafeSetH m g₀ dMin α₁ α₁ α₁ Δf edges ∩
      extendedSafeSetF fMin fMax αf₁ := by
    rw [Set.mem_inter_iff, mem_extendedSafeSetH_iff, mem_extendedSafeSetF_iff]
    refine ⟨fun e ↦ ?_, fun i ↦ ?_⟩
    · simp only [edges, z]
      rw [heta0_val, heta1_val, heta2_val, heta3_val]
      norm_num
    · have hf : (z 0 i).f = 13 / 10 * (981 / 100) := by fin_cases i <;> rfl
      have hq : (z 0 i).q = 0 := by fin_cases i <;> rfl
      simp only [thrustLowerBarrier_def, thrustUpperBarrier_def, thrustBarrier1Minus_def,
        thrustBarrier1Plus_def, hf, hq, fMin, fMax]
      norm_num [αf₁]
  have hthm := torqueAwareQP_safety_and_nominal_recovery htraj hH hα₁ hα₁ hα₁ hα₁ hαf₁ hαf₁
    hcα₁_3 hcα₁_2 hcα₁_1 hcαf₁_1 hres hqp hinit
  refine ⟨htraj, hW0_conv, hW0_comp, hW0_ne, hH, hα₁, hαf₁, hcα₁_3, hcα₁_2, hcα₁_1, hcαf₁_1,
    hres, hqp, hinit, fun t ht ↦ ⟨hW0_zero t ht, hthm.2.1 t ht 0, hthm.2.2.1 t ht⟩⟩

end Papers.arxiv_2609_19362
