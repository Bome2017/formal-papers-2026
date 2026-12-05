module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carmine Giordano, "Low-Thrust Trajectory
   Optimization with Quantum Computing and Sequential Convex Programming", arXiv:2609.00861,
   https://arxiv.org/abs/2609.00861v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00861.Defs
public import Papers.arxiv_2609_00861.DiscreteSCP
public import Papers.arxiv_2609_00861.IntervalRefinement
public import Papers.arxiv_2609_00861.QupTranscription

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum-Based Sequential Convex Programming (quSCP) Two-Loop Algorithm

Formalization of Algorithm 1 (`\label{alg:quSCP}`, Section 3.2 lines 399–484) and Section 4
propellant-consumption metrics of Carmine Giordano, *Low-Thrust Trajectory
Optimization with Quantum Computing and Sequential Convex Programming* (`arXiv:2609.00861v1`).

## Main declarations

- **Inner QUBO refinement loop (Algorithm 1, lines 460–472)**: `QuSCPInnerState`,
  `quSCPInnerExit`, `quSCPInnerStep`, `quSCPInnerStep_accepted_props`,
  `quSCPInnerStep_rejected_rho3_strictMono`, `exists_iterRefined_quSCPInnerExit`.
- **Joint exact-penalty feasibility & trust-region theorem**:
  `quSCP_problem3_minimizer_feasible_and_tr_respected`.
- **Outer SCP loop (Algorithm 1, lines 455–482)**: `QuSCPOuterState`, `quSCPOuterStep`,
  `quSCPOuterStep_radius_pos`, `quSCPOuterStep_rejected_props`, `quSCPOuterStep_accepted_props`.
- **Propellant mass & Earth–Mars benchmark verification (Section 4)**:
  `propellantMass`, `propellantMass_eq_m0_mul_one_sub_exp`, `propellantMass_strictAnti`,
  `earthMars_quSCP_subproblem_exists`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2609.00861v1`):
- Section 3.2 (lines 399–405) & Algorithm 1 (`\label{alg:quSCP}`, lines 460–472):
  `QuSCPInnerState`, `quSCPInnerExit`, `quSCPInnerStep`, `quSCPInnerStep_accepted_props`,
  `quSCPInnerStep_rejected_rho3_strictMono`, `exists_iterRefined_quSCPInnerExit`.
- Section 3.1–3.2 (`\label{eq:J2}`, line 399):
  `quSCP_problem3_minimizer_feasible_and_tr_respected`.
- Algorithm 1 (`\label{alg:quSCP}`, lines 455–482): `QuSCPOuterState`, `quSCPOuterStep`,
  `quSCPOuterStep_radius_pos`, `quSCPOuterStep_rejected_props`, `quSCPOuterStep_accepted_props`.
- Section 4 (`\label{sec:Results}`, Tables 1–3): `propellantMass`,
  `propellantMass_eq_m0_mul_one_sub_exp`, `propellantMass_strictAnti`,
  `earthMars_quSCP_subproblem_exists`.

## Formalization Notes

None (builds on the repaired penalty threshold of `exact_penalty_separation` in
`QuboEncoding.lean` and the corrected inequality right-hand side `ineqRhs` in
`QupTranscription.lean`).
-/

@[expose] public section

open scoped Matrix
open PaperLib

namespace Papers.arxiv_2609_00861

/-! ### 1. Inner QUBO refinement loop (Algorithm 1, lines 460–472) -/

section InnerQUBOLoop

/-- State of the inner QUBO refinement loop in Algorithm 1 (`\label{alg:quSCP}`, lines 460–472):
current variable box `(yMin, yMax)`, trust-region penalty weight `rho3`, iteration counter `iter`,
and best candidate `yBest` with objective `bestCost`. -/
@[ext]
structure QuSCPInnerState (m : ℕ) where
  /-- Current lower bounds $y_{i,\min}$ on `Fin m → ℝ`. -/
  yMin : Fin m → ℝ
  /-- Current upper bounds $y_{i,\max}$ on `Fin m → ℝ`. -/
  yMax : Fin m → ℝ
  /-- Current trust-region penalty weight $\rho_3$. -/
  rho3 : ℝ
  /-- Completed inner loop iterations. -/
  iter : ℕ
  /-- Best decoded candidate vector $\mathbf{y}^\star$ so far. -/
  yBest : Fin m → ℝ
  /-- Objective value associated with `yBest`. -/
  bestCost : ℝ

/-- Step-size stopping predicate $\max_i \Delta_i \le \varepsilon_\Delta$ for the inner QUBO loop
(line 400 and line 460). -/
noncomputable def quSCPInnerExit {m : ℕ} (nb : ℕ) (epsDelta : ℝ) (st : QuSCPInnerState m) : Prop :=
  ∀ i : Fin m, fixedPointStep (st.yMin i) (st.yMax i) nb ≤ epsDelta

/-- Single iteration of the inner QUBO refinement loop (Algorithm 1, lines 462–471):
decodes `yStar = vecFixedPointDecode st.yMin st.yMax nb zStar` from the QUBO solution `zStar`;
if `deltaR yStar ≤ 0` (trust region respected), recenter and shrink `(yMin, yMax)` around `yStar`
via Eqs.--; otherwise reject and scale
`rho3 := zetaR * rho3`. -/
noncomputable def quSCPInnerStep {m nb : ℕ} (beta : ℝ) (wMin : Fin m → ℝ) (zetaR : ℝ)
    (deltaR : (Fin m → ℝ) → ℝ) (costFn : (Fin m → ℝ) → ℝ)
    (st : QuSCPInnerState m) (zStar : Fin m × Fin nb → ℝ) : QuSCPInnerState m :=
  let yStar := vecFixedPointDecode st.yMin st.yMax nb zStar
  if deltaR yStar ≤ 0 then
    { yMin := vecRefinedMin beta wMin nb st.yMin st.yMax yStar
      yMax := vecRefinedMax beta wMin nb st.yMin st.yMax yStar
      rho3 := st.rho3
      iter := st.iter + 1
      yBest := if costFn yStar ≤ st.bestCost then yStar else st.yBest
      bestCost := min (costFn yStar) st.bestCost }
  else
    { yMin := st.yMin
      yMax := st.yMax
      rho3 := zetaR * st.rho3
      iter := st.iter + 1
      yBest := st.yBest
      bestCost := st.bestCost }

/-- **Inner Loop Acceptance Theorem (Algorithm 1, lines 466–467)**: when `deltaR yStar ≤ 0`,
`1 ≤ nb`, and `0 ≤ wMin i`, `quSCPInnerStep` shrinks every coordinate width to
`refinedWidth beta (wMin i) (st.yMax i - st.yMin i)`, keeps `rho3` unchanged, and makes `yStar`
the exact center grid point `centerBinaryVec m nb` of the next QUBO box. -/
theorem quSCPInnerStep_accepted_props {m nb : ℕ} (beta : ℝ) {wMin : Fin m → ℝ}
    (hnb : 1 ≤ nb) (hwMin : ∀ i, 0 ≤ wMin i) (zetaR : ℝ)
    (deltaR : (Fin m → ℝ) → ℝ) (costFn : (Fin m → ℝ) → ℝ)
    (st : QuSCPInnerState m) (zStar : Fin m × Fin nb → ℝ)
    (hacc : deltaR (vecFixedPointDecode st.yMin st.yMax nb zStar) ≤ 0) :
    let st' := quSCPInnerStep beta wMin zetaR deltaR costFn st zStar
    let yStar := vecFixedPointDecode st.yMin st.yMax nb zStar
    st'.rho3 = st.rho3 ∧
      st'.iter = st.iter + 1 ∧
      (∀ i, st'.yMax i - st'.yMin i = refinedWidth beta (wMin i) (st.yMax i - st.yMin i)) ∧
      vecFixedPointDecode st'.yMin st'.yMax nb (centerBinaryVec m nb) = yStar ∧
      ∀ i, yStar i ∈ Set.Icc (st'.yMin i) (st'.yMax i) := by
  dsimp only [quSCPInnerStep]
  simp only [hacc, ↓reduceIte, true_and]
  refine ⟨fun i ↦ ?_,
    (vecFixedPointDecode_refined_center beta hnb hwMin st.yMin st.yMax _).1,
    (vecFixedPointDecode_refined_center beta hnb hwMin st.yMin st.yMax _).2⟩
  rw [vecRefinedMax_apply, vecRefinedMin_apply, refinedMax_sub_refinedMin beta (wMin i) hnb]

/-- **Inner Loop Rejection Theorem (Algorithm 1, lines 468–469)**: when the trust-region
constraint is violated (`0 < deltaR yStar`), `1 < zetaR`, and `0 < st.rho3`, `quSCPInnerStep`
preserves the encoding interval and strictly increases `rho3`. -/
theorem quSCPInnerStep_rejected_rho3_strictMono {m nb : ℕ} (beta : ℝ) (wMin : Fin m → ℝ)
    {zetaR : ℝ} (hzeta : 1 < zetaR)
    (deltaR : (Fin m → ℝ) → ℝ) (costFn : (Fin m → ℝ) → ℝ)
    (st : QuSCPInnerState m) (zStar : Fin m × Fin nb → ℝ)
    (hrho : 0 < st.rho3)
    (hrej : 0 < deltaR (vecFixedPointDecode st.yMin st.yMax nb zStar)) :
    let st' := quSCPInnerStep beta wMin zetaR deltaR costFn st zStar
    st'.yMin = st.yMin ∧ st'.yMax = st.yMax ∧ st.rho3 < st'.rho3 := by
  dsimp only [quSCPInnerStep]
  simp only [not_le.mpr hrej, ↓reduceIte, true_and]
  exact lt_mul_of_one_lt_left hrho hzeta

/-- **Finite-Step Inner Tolerance Termination**: for $\beta \in (0, 1)$, $1 \le n_b$, and
$W_{i,\min} / (2^{n_b} - 1) \le \varepsilon_\Delta$ ($\varepsilon_\Delta > 0$), after finitely
many accepted refinement steps `k`, all coordinate discretization steps satisfy
`iterRefinedStep ≤ epsDelta`. -/
theorem exists_iterRefined_quSCPInnerExit {m nb : ℕ} {beta epsDelta : ℝ}
    {wMin yMin yMax : Fin m → ℝ}
    (hbeta0 : 0 < beta) (hbeta1 : beta < 1) (hnb : 1 ≤ nb)
    (hwMin : ∀ i, wMin i / ((2 : ℝ) ^ nb - 1) ≤ epsDelta) (heps : 0 < epsDelta) :
    ∃ k : ℕ, ∀ i : Fin m, iterRefinedStep beta (wMin i) (yMax i - yMin i) nb k ≤ epsDelta :=
  exists_iterRefinedStep_uniform_le hbeta0 hbeta1 hnb hwMin heps

end InnerQUBOLoop

/-! ### 2. Joint exact-penalty feasibility and trust-region guarantee for Problem 3 -/

section JointExactPenalty

/-- Combined quadratic constraint violation $V(\hat{\mathbf{z}})$ on the fixed-point QUBO grid:
sum of equality penalty, slack-augmented inequality penalty, and positive trust-region violation. -/
noncomputable def qupGridViolation {N nb : ℕ} (tau R : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ) (beq : Fin N × Fin 5 → ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ)
    (yHatMin yHatMax : Fin (13 * N) → ℝ) (z : Fin (13 * N) × Fin nb → ℝ) : ℝ :=
  let d := vecFixedPointDecode yHatMin yHatMax nb z
  eqPenaltyQuad Aeq beq (unpackQUPY d) +
    ineqPenaltyQuad G h (unpackQUPY d) (unpackQUPSigma d) +
    max 0 (trViolation tau R xBar uBar (unpackQUPY d))

/-- **Joint Exact-Penalty Feasibility and Trust-Region Guarantee**: suppose `zFeas` is a binary
configuration on the fixed-point grid `(yHatMin, yHatMax)` (with `1 ≤ nb`, `yHatMin ≤ yHatMax`,
and nonnegative slack lower bounds `0 ≤ yHatMin (qupIndexEquiv N (.inr k))`) that simultaneously
satisfies:
1. discrete FOH dynamics `Aeq *ᵥ yFeas = beq`,
2. linearized thrust slack equality `G *ᵥ yFeas + sigmaFeas = h`, and
3. the trust-region bound `trViolation tau R xBar uBar yFeas ≤ 0` (with `sigmaR = 0`).

If the combined quadratic violation `V(z) = qupGridViolation ... z` has positive minimum nonzero
gap `δ > 0` on the binary grid and the uniform penalty `ρ > ΔJ / δ^2` (`0 ≤ ρ`) dominates the
base-objective spread `ΔJ`, then **every** global binary minimizer `zStar` of `baseQuadObj + ρ * V`
simultaneously:
- satisfies `Aeq *ᵥ yStar = beq` (exact discrete FOH dynamics),
- satisfies `G *ᵥ yStar ≤ h` (exact linearized thrust upper bound),
- satisfies `trViolation tau R xBar uBar yStar ≤ 0` (trust region respected in Algorithm 1), and
- minimizes `baseQuadObj` among all feasible grid points. -/
theorem quSCP_problem3_minimizer_feasible_and_tr_respected {N nb : ℕ} (hN : 0 < N) (hnb : 1 ≤ nb)
    (kappa tau R δ ΔJ ρ : ℝ)
    (Aeq : Matrix (Fin N × Fin 5) (Fin (12 * N)) ℝ) (beq : Fin N × Fin 5 → ℝ)
    (G : Matrix (Fin N) (Fin (12 * N)) ℝ) (h : Fin N → ℝ)
    (xBar : Fin N → Fin 5 → ℝ) (uBar : Fin N → Fin 2 → ℝ)
    {yHatMin yHatMax : Fin (13 * N) → ℝ} (hy : ∀ i, yHatMin i ≤ yHatMax i)
    (hslack_lb : ∀ k : Fin N, 0 ≤ yHatMin (qupIndexEquiv N (.inr k)))
    (zFeas : Fin (13 * N) × Fin nb → ℝ)
    (hzFeas_bin : UnitCommitment.IsBinaryVec zFeas)
    (hzFeas_eq : Aeq *ᵥ unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zFeas) = beq)
    (hzFeas_ineq :
      G *ᵥ unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zFeas) +
        unpackQUPSigma (vecFixedPointDecode yHatMin yHatMax nb zFeas) = h)
    (hzFeas_tr : trViolation tau R xBar uBar
      (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zFeas)) ≤ 0)
    (hδ : 0 < δ)
    (hgap : ∀ z : Fin (13 * N) × Fin nb → ℝ, UnitCommitment.IsBinaryVec z →
      qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax z ≠ 0 →
      δ ^ 2 ≤ qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax z)
    (hspread : ∀ z₁ z₂, UnitCommitment.IsBinaryVec z₁ → UnitCommitment.IsBinaryVec z₂ →
      qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax z₁ = 0 →
      qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax z₂ ≠ 0 →
      baseQuadObj hN kappa (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z₁)) -
        baseQuadObj hN kappa (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z₂)) ≤ ΔJ)
    (hρ_nonneg : 0 ≤ ρ) (hρ : ΔJ / δ ^ 2 < ρ)
    {zStar : Fin (13 * N) × Fin nb → ℝ} (hzStar_bin : UnitCommitment.IsBinaryVec zStar)
    (hzStar_min : ∀ z', UnitCommitment.IsBinaryVec z' →
      baseQuadObj hN kappa (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zStar)) +
        ρ * qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax zStar ≤
      baseQuadObj hN kappa (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z')) +
        ρ * qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax z') :
    let dStar := vecFixedPointDecode yHatMin yHatMax nb zStar
    Aeq *ᵥ unpackQUPY dStar = beq ∧
      (∀ k, (G *ᵥ unpackQUPY dStar) k ≤ h k) ∧
      trViolation tau R xBar uBar (unpackQUPY dStar) ≤ 0 ∧
      ∀ z', UnitCommitment.IsBinaryVec z' →
        let d' := vecFixedPointDecode yHatMin yHatMax nb z'
        Aeq *ᵥ unpackQUPY d' = beq →
        G *ᵥ unpackQUPY d' + unpackQUPSigma d' = h →
        trViolation tau R xBar uBar (unpackQUPY d') ≤ 0 →
        baseQuadObj hN kappa (unpackQUPY dStar) ≤ baseQuadObj hN kappa (unpackQUPY d') := by
  have hV_nonneg :
      ∀ z, 0 ≤ qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax z :=
    fun z ↦ by
      simp only [qupGridViolation]
      linarith [eqPenaltyQuad_nonneg Aeq beq
          (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z)),
        ineqPenaltyQuad_nonneg G h (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z))
          (unpackQUPSigma (vecFixedPointDecode yHatMin yHatMax nb z)),
        le_max_left (0 : ℝ) (trViolation tau R xBar uBar
          (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z)))]
  have hV_feas : qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax zFeas = 0 := by
    simp only [qupGridViolation]
    have h1 : eqPenaltyQuad Aeq beq
        (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zFeas)) = 0 :=
      (eqPenaltyQuad_eq_zero_iff Aeq beq _).mpr hzFeas_eq
    have h2 : ineqPenaltyQuad G h
        (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zFeas))
        (unpackQUPSigma (vecFixedPointDecode yHatMin yHatMax nb zFeas)) = 0 :=
      (ineqPenaltyQuad_eq_zero_iff G h _ _).mpr hzFeas_ineq
    have h3 : max 0 (trViolation tau R xBar uBar
        (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb zFeas))) = 0 :=
      max_eq_left hzFeas_tr
    rw [h1, h2, h3, add_zero, add_zero]
  obtain ⟨hV_star, hopt⟩ := exact_penalty_separation
    (fun z ↦ baseQuadObj hN kappa (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z)))
    (qupGridViolation tau R Aeq beq G h xBar uBar yHatMin yHatMax)
    zFeas δ ΔJ ρ hzFeas_bin hV_feas hδ hgap hspread hρ_nonneg hρ hzStar_bin hzStar_min
  simp only [qupGridViolation] at hV_star
  set dStar := vecFixedPointDecode yHatMin yHatMax nb zStar
  have heq_nn := eqPenaltyQuad_nonneg Aeq beq (unpackQUPY dStar)
  have hineq_nn := ineqPenaltyQuad_nonneg G h (unpackQUPY dStar) (unpackQUPSigma dStar)
  have htr_nn : 0 ≤ max 0 (trViolation tau R xBar uBar (unpackQUPY dStar)) := le_max_left _ _
  have h1_zero : eqPenaltyQuad Aeq beq (unpackQUPY dStar) = 0 := by linarith
  have h2_zero : ineqPenaltyQuad G h (unpackQUPY dStar) (unpackQUPSigma dStar) = 0 := by linarith
  have h3_zero : max 0 (trViolation tau R xBar uBar (unpackQUPY dStar)) = 0 := by linarith
  have h_ineq_eq : G *ᵥ unpackQUPY dStar + unpackQUPSigma dStar = h :=
    (ineqPenaltyQuad_eq_zero_iff G h _ _).mp h2_zero
  refine ⟨(eqPenaltyQuad_eq_zero_iff Aeq beq _).mp h1_zero, fun k ↦ ?_,
    max_eq_left_iff.mp h3_zero, fun z' hz'_bin h1' h2' h3' ↦ ?_⟩
  · have hk := congrFun h_ineq_eq k
    rw [Pi.add_apply] at hk
    have hsig_k : 0 ≤ unpackQUPSigma dStar k :=
      (hslack_lb k).trans (vecFixedPointDecode_mem_Icc hnb hy hzStar_bin _).1
    linarith
  · refine hopt z' hz'_bin ?_
    simp only [qupGridViolation]
    have ha : eqPenaltyQuad Aeq beq
        (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z')) = 0 :=
      (eqPenaltyQuad_eq_zero_iff Aeq beq _).mpr h1'
    have hb : ineqPenaltyQuad G h
        (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z'))
        (unpackQUPSigma (vecFixedPointDecode yHatMin yHatMax nb z')) = 0 :=
      (ineqPenaltyQuad_eq_zero_iff G h _ _).mpr h2'
    have hc : max 0 (trViolation tau R xBar uBar
        (unpackQUPY (vecFixedPointDecode yHatMin yHatMax nb z'))) = 0 :=
      max_eq_left h3'
    rw [ha, hb, hc, add_zero, add_zero]

end JointExactPenalty

/-! ### 3. Outer SCP loop (Algorithm 1, lines 455–482) -/

section OuterSCPLoop

/-- State of the outer SCP loop in Algorithm 1 (`\label{alg:quSCP}`, lines 455–482):
current reference trajectory `(xBar, uBar)`, trust-region radius `radius`, outer iteration count
`iter`, and convergence flag `converged`. -/
@[ext]
structure QuSCPOuterState (N : ℕ) where
  /-- Current reference state trajectory $\bar{\mathbf{x}}$ on $N + 1$ nodes. -/
  xBar : Fin (N + 1) → Fin 5 → ℝ
  /-- Current reference control trajectory $\bar{\mathbf{u}}$ on $N + 1$ nodes. -/
  uBar : Fin (N + 1) → Fin 2 → ℝ
  /-- Current trust-region radius $R$. -/
  radius : ℝ
  /-- Completed outer SCP iterations. -/
  iter : ℕ
  /-- Whether successful SCP stopping conditions were met. -/
  converged : Bool

/-- Single outer SCP iteration of Algorithm 1 (`\label{alg:quSCP}`, lines 473–481):
computes the merit ratio `r = meritRatio phiBar phi varphi`; if `r < trSpec.r0`
(step rejected), retains `(st.xBar, st.uBar)` and contracts `radius := st.radius / trSpec.a`;
otherwise (step accepted), updates `(xBar, uBar) := (xCand, uCand)` and updates `radius` via
Eq.. -/
noncomputable def quSCPOuterStep (trSpec : TrustRegionSpec) {N : ℕ}
    (xCand : Fin (N + 1) → Fin 5 → ℝ) (uCand : Fin (N + 1) → Fin 2 → ℝ)
    (phiBar phi varphi : ℝ) (st : QuSCPOuterState N) : QuSCPOuterState N :=
  let r := meritRatio phiBar phi varphi
  if r < trSpec.r0 then
    { xBar := st.xBar
      uBar := st.uBar
      radius := st.radius / trSpec.a
      iter := st.iter + 1
      converged := false }
  else
    { xBar := xCand
      uBar := uCand
      radius := updateTrustRegionRadius trSpec st.radius r
      iter := st.iter + 1
      converged := false }

/-- **Outer Loop Trust-Region Positivity Invariant**: under any admissible `TrustRegionSpec`,
strict positivity `0 < st.radius` is preserved by `quSCPOuterStep` regardless of acceptance or
rejection. -/
theorem quSCPOuterStep_radius_pos {trSpec : TrustRegionSpec}
    (hadm : IsAdmissibleTrustRegionSpec trSpec) {N : ℕ}
    (xCand : Fin (N + 1) → Fin 5 → ℝ) (uCand : Fin (N + 1) → Fin 2 → ℝ)
    (phiBar phi varphi : ℝ) (st : QuSCPOuterState N) (hR : 0 < st.radius) :
    0 < (quSCPOuterStep trSpec xCand uCand phiBar phi varphi st).radius := by
  dsimp only [quSCPOuterStep]
  split_ifs
  · exact div_pos hR hadm.a_pos
  · exact updateTrustRegionRadius_pos hadm hR _

/-- **Outer Loop Rejection Theorem (Algorithm 1, lines 474–475)**: when `meritRatio < trSpec.r0`,
the reference trajectory `(xBar, uBar)` is preserved and the trust-region radius strictly
contracts (`st'.radius < st.radius`) for `0 < st.radius`. -/
theorem quSCPOuterStep_rejected_props {trSpec : TrustRegionSpec}
    (hadm : IsAdmissibleTrustRegionSpec trSpec) {N : ℕ}
    (xCand : Fin (N + 1) → Fin 5 → ℝ) (uCand : Fin (N + 1) → Fin 2 → ℝ)
    (phiBar phi varphi : ℝ) (st : QuSCPOuterState N) (hR : 0 < st.radius)
    (hrej : meritRatio phiBar phi varphi < trSpec.r0) :
    let st' := quSCPOuterStep trSpec xCand uCand phiBar phi varphi st
    st'.xBar = st.xBar ∧ st'.uBar = st.uBar ∧ st'.radius < st.radius := by
  dsimp only [quSCPOuterStep]
  simp only [hrej, ↓reduceIte, true_and]
  exact div_lt_self hR hadm.one_lt_a

/-- **Outer Loop Acceptance Theorem (Algorithm 1, lines 476–478)**: when
`trSpec.r0 ≤ meritRatio`, the reference trajectory updates to `(xCand, uCand)` and the
trust-region radius updates via `updateTrustRegionRadius`. -/
theorem quSCPOuterStep_accepted_props (trSpec : TrustRegionSpec) {N : ℕ}
    (xCand : Fin (N + 1) → Fin 5 → ℝ) (uCand : Fin (N + 1) → Fin 2 → ℝ)
    (phiBar phi varphi : ℝ) (st : QuSCPOuterState N)
    (hacc : trSpec.r0 ≤ meritRatio phiBar phi varphi) :
    let st' := quSCPOuterStep trSpec xCand uCand phiBar phi varphi st
    st'.xBar = xCand ∧ st'.uBar = uCand ∧
      st'.radius = updateTrustRegionRadius trSpec st.radius (meritRatio phiBar phi varphi) := by
  dsimp only [quSCPOuterStep]
  simp only [not_lt.mpr hacc, ↓reduceIte, true_and]

end OuterSCPLoop

/-! ### 4. Propellant mass metric and Earth–Mars benchmark verification (Section 4) -/

section PropellantAndBenchmark

/-- Propellant mass consumed $m_p = m_0 - m(t_f) = m_0 - e^{w_N}$ reported in Tables 3–4. -/
noncomputable def propellantMass (m0 wTf : ℝ) : ℝ := m0 - Real.exp wTf
lemma propellantMass_def (m0 wTf : ℝ) : propellantMass m0 wTf = m0 - Real.exp wTf := rfl
@[simp, grind =] lemma propellantMass_apply (m0 wTf : ℝ) :
    propellantMass m0 wTf = m0 - Real.exp wTf := rfl

/-- When `0 < m0`, `propellantMass m0 wTf = m0 * (1 - Real.exp (wTf - Real.log m0))`. -/
theorem propellantMass_eq_m0_mul_one_sub_exp {m0 : ℝ} (hm0 : 0 < m0) (wTf : ℝ) :
    propellantMass m0 wTf = m0 * (1 - Real.exp (wTf - Real.log m0)) := by
  rw [propellantMass_apply, Real.exp_sub, Real.exp_log hm0]
  field_simp [hm0.ne']

/-- `propellantMass m0` is strictly antitone in terminal log-mass $w_N$: maximizing $w_N$
(minimizing $-w_N$) is strictly equivalent to minimizing propellant consumption $m_p$. -/
theorem propellantMass_strictAnti (m0 : ℝ) : StrictAnti (propellantMass m0) :=
  fun _ _ h ↦ sub_lt_sub_left (Real.exp_lt_exp.mpr h) m0

/-- **Earth–Mars End-to-End QUBO Subproblem Theorem**: on `earthMarsTransferSpec` and
`paperTrustRegionSpec` (Tables 1–2), for $N = 4$ segments and $n_b = 6$ bits ($312$ binary
variables) and any admissible variable bounds $\hat{\mathbf{y}}_{\min} \le \hat{\mathbf{y}}_{\max}$,
the quSCP QUBO matrix $\tilde{Q}_{\mathrm{quSCP}}$ admits a global binary minimizer that
minimizes the Problem 2 penalty-augmented cost over the binary grid. -/
theorem earthMars_quSCP_subproblem_exists
    (rho1 rho2 rho3 : ℝ)
    (Aeq : Matrix (Fin 4 × Fin 5) (Fin (12 * 4)) ℝ) (beq : Fin 4 × Fin 5 → ℝ)
    (wBar : Fin 4 → ℝ) (xBar : Fin 4 → Fin 5 → ℝ) (uBar : Fin 4 → Fin 2 → ℝ) (sigmaR : ℝ)
    {yHatMin yHatMax : Fin (13 * 4) → ℝ} (hy : ∀ i, yHatMin i ≤ yHatMax i) :
    let G := ineqMatrix earthMarsTransferSpec.tMax wBar
    let h := ineqRhs earthMarsTransferSpec.tMax wBar
    let Q := qupFullMat paperTrustRegionSpec.kappa paperTrustRegionSpec.tau rho1 rho2 rho3 Aeq G
    let q := qupFullLin paperTrustRegionSpec.tau rho1 rho2 rho3 Aeq beq G h xBar uBar
    let D := encodingMatrix yHatMin yHatMax 6
    quboBinaryVarCount 4 6 = 312 ∧
      ∃ z : Fin (13 * 4) × Fin 6 → ℝ,
        Optimization.Qubo.IsQUBOMinSol
          (absorbDiag (quadSubstMat D Q) (quadSubstLin yHatMin D Q q)) 0 0 z ∧
        UnitCommitment.IsBinaryVec z := by
  refine ⟨quboBinaryVarCount_N4_nb6, ?_⟩
  obtain ⟨z, hz_qubo, hz_bin, _⟩ := exists_isQUBOMinSol_quSCP_subproblem
    (N := 4) (nb := 6) (by norm_num) (by norm_num)
    paperTrustRegionSpec.kappa paperTrustRegionSpec.tau paperTrustRegionSpec.R0
    rho1 rho2 rho3 Aeq beq (ineqMatrix earthMarsTransferSpec.tMax wBar)
    (ineqRhs earthMarsTransferSpec.tMax wBar) xBar uBar sigmaR hy
  exact ⟨z, hz_qubo, hz_bin⟩

end PropellantAndBenchmark

end Papers.arxiv_2609_00861
