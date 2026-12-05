module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_35613.GraphConvolution
public import Papers.arxiv_2610_35613.SlidingSurface

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# GCN-Controller Parameter Bridge, Simulation Setup, and Integral Performance Evaluation

This module connects the graph-convolutional actor-critic parameter optimization layer to the
Unified Flexible Terminal Sliding-Mode Control (UFT-SMC) design bundle and formalizes the numerical
simulation setup and integral performance evaluation indices from
`paper.tex` (arXiv:2610.35613v1, Sections 5.3, 5.4, 6.1, and 6.2)
under standard Lean axioms:

1. **Bidirectional bridge between `UftSmcParams` and `admissibleParamSet`**: six-gain extraction
   `UftSmcParams.gainVec`, nine-parameter embedding `UftSmcParams.toControllerParamVec` into
   `admissibleParamSet`, inverse constructor `UftSmcParams.ofAdmissibleParamVec` for fixed
   fractional/switching exponents $(\omega, p, \beta, q)$, and exact round-trip bijectivity.
2. **Actor-projection admissibility, crossing-safe box preservation, and interior surjectivity**:
   range characterization `range_logisticBoundMap_eq_Ioo` of the coordinatewise logistic projection
   onto the open box $\prod_j (\theta_j^-, \theta_j^+)$, composite actor parameter map
   `actorProducedParams`, unconditional preservation of $\gamma_3 \le \gamma_6$ whenever
   $\theta_3^+ \le \theta_6^-$, and concrete crossing-safe box `(sectionSixThetaMin,
   sectionSixThetaMax)` containing `sectionSixParams` strictly in its interior.
3. **Simulation setup constants and integral performance functionals**: benchmark initial state
   `sectionSixInitialState`, channel uncertainty/saturation bounds `sectionSixSigma` and
   `sectionSixLam`, and the four evaluation functionals `iaeIndex`, `iseIndex`, `itaeIndex`, and
   `itseIndex` with $\ell^1$/$\ell^2$ norm representations, interval integrability, unconditional
   nonnegativity, horizon monotonicity, and strict positive-definiteness on $[0, T]$ for $T > 0$.
4. **Finite-time horizon saturation and comparative improvement benchmarks**: finite-horizon
   saturation and `atTop` convergence of all four performance indices for finite-time stabilized
   trajectories (linked directly to `UftSmcParams.finite_time_origin_of_equivSlidingDynamics`), and
   `relativeImprovementPct` properties together with verification of the reported IAE (`29.36%`) and
   ISE (`31.88%`, exact half-ULP rounding of `31.875%`) reductions.

## Main declarations

- `Papers.arxiv_2610_35613.UftSmcParams.gainVec`,
  `Papers.arxiv_2610_35613.UftSmcParams.toControllerParamVec`,
  `Papers.arxiv_2610_35613.UftSmcParams.toControllerParamVec_mem_admissibleParamSet`,
  `Papers.arxiv_2610_35613.UftSmcParams.ofAdmissibleParamVec`,
  `Papers.arxiv_2610_35613.UftSmcParams.toControllerParamVec_ofAdmissibleParamVec`,
  `Papers.arxiv_2610_35613.UftSmcParams.ofAdmissibleParamVec_toControllerParamVec`
- `Papers.arxiv_2610_35613.range_logisticBoundMap_eq_Ioo`,
  `Papers.arxiv_2610_35613.actorProducedParams`,
  `Papers.arxiv_2610_35613.actorProducedParams_gamma3_le_gamma6`,
  `Papers.arxiv_2610_35613.sectionSixThetaMin`, `Papers.arxiv_2610_35613.sectionSixThetaMax`,
  `Papers.arxiv_2610_35613.exists_raw_actorProducedParams_eq_sectionSixParams`
- `Papers.arxiv_2610_35613.sectionSixInitialState`, `Papers.arxiv_2610_35613.sectionSixSigma`,
  `Papers.arxiv_2610_35613.sectionSixLam`
- `Papers.arxiv_2610_35613.iaeIndex`, `Papers.arxiv_2610_35613.iseIndex`,
  `Papers.arxiv_2610_35613.itaeIndex`, `Papers.arxiv_2610_35613.itseIndex`,
  `Papers.arxiv_2610_35613.iaeIndex_eq_zero_iff`,
  `Papers.arxiv_2610_35613.iseIndex_eq_zero_iff`,
  `Papers.arxiv_2610_35613.itaeIndex_eq_zero_iff`,
  `Papers.arxiv_2610_35613.itseIndex_eq_zero_iff`,
  `Papers.arxiv_2610_35613.UftSmcParams.performance_indices_saturate_of_equivSlidingDynamics`
- `Papers.arxiv_2610_35613.relativeImprovementPct`,
  `Papers.arxiv_2610_35613.abs_relativeImprovementPct_iae_sub_lt`,
  `Papers.arxiv_2610_35613.relativeImprovementPct_ise_benchmark_eq`,
  `Papers.arxiv_2610_35613.abs_relativeImprovementPct_ise_sub_le`

## Source correspondence

- Section 5.3 (`\eqref{eq:parameters}`, parameter bounds and positivity/dominance constraints):
  `UftSmcParams.gainVec`, `UftSmcParams.toControllerParamVec`,
  `UftSmcParams.toControllerParamVec_mem_admissibleParamSet`, `UftSmcParams.ofAdmissibleParamVec`.
- Section 5.4 (`\eqref{eq:actor}`, bound-preserving actor mapping $\mathcal{M}_\Theta$):
  `range_logisticBoundMap_eq_Ioo`, `actorProducedParams`, `actorProducedParams_gamma3_le_gamma6`,
  `sectionSixThetaMin`, `sectionSixThetaMax`, `exists_raw_actorProducedParams_eq_sectionSixParams`.
- Section 6.1 (numerical simulation initial conditions and uncertainty/saturation bounds):
  `sectionSixInitialState`, `stateLyapunovV1_sectionSixInitialState`, `sectionSixSigma`,
  `sectionSixLam`.
- Section 6.2 (`\eqref{eq:performance_indices}`, relative improvement formula, and benchmark
  reductions): `iaeIndex`, `iseIndex`, `itaeIndex`, `itseIndex`,
  `UftSmcParams.performance_indices_saturate_of_equivSlidingDynamics`, `relativeImprovementPct`,
  `abs_relativeImprovementPct_iae_sub_lt`, `relativeImprovementPct_ise_benchmark_eq`,
  `abs_relativeImprovementPct_ise_sub_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace Papers.arxiv_2610_35613

/-! ## 1. Bidirectional Controller Parameterization Bridge -/

private theorem forall_fin_nine_iff {P : Fin 9 → Prop} :
    (∀ k : Fin 9, P k) ↔
      (∀ j : Fin 6, P (Fin.castAdd 3 j)) ∧ (∀ i : Fin 3, P (Fin.natAdd 6 i)) := by
  refine ⟨fun h ↦ ⟨fun j ↦ h _, fun i ↦ h _⟩, fun ⟨h1, h2⟩ k ↦ ?_⟩
  by_cases hk : (k : ℕ) < 6
  · convert h1 ⟨k, hk⟩; ext; simp
  · convert h2 ⟨(k : ℕ) - 6, by omega⟩; ext; simp; omega

namespace UftSmcParams

/-- Six-component positive gain vector
$[\gamma_1, \gamma_2, \gamma_3, \gamma_4, \gamma_5, \gamma_6]^\top \in \mathbb{R}^6$ of an
admissible UFT-SMC parameter bundle. -/
def gainVec (P : UftSmcParams) : Fin 6 → ℝ :=
  ![P.gamma1, P.gamma2, P.gamma3, P.gamma4, P.gamma5, P.gamma6]

/-- Definitional formula for `UftSmcParams.gainVec`. -/
theorem gainVec_def (P : UftSmcParams) :
    P.gainVec = ![P.gamma1, P.gamma2, P.gamma3, P.gamma4, P.gamma5, P.gamma6] := by rfl

@[simp, grind =] theorem gainVec_zero (P : UftSmcParams) : P.gainVec 0 = P.gamma1 := by rfl
@[simp, grind =] theorem gainVec_one (P : UftSmcParams) : P.gainVec 1 = P.gamma2 := by rfl
@[simp, grind =] theorem gainVec_two (P : UftSmcParams) : P.gainVec 2 = P.gamma3 := by rfl
@[simp, grind =] theorem gainVec_three (P : UftSmcParams) : P.gainVec 3 = P.gamma4 := by rfl
@[simp, grind =] theorem gainVec_four (P : UftSmcParams) : P.gainVec 4 = P.gamma5 := by rfl
@[simp, grind =] theorem gainVec_five (P : UftSmcParams) : P.gainVec 5 = P.gamma6 := by rfl

/-- Strict positivity of every entry of `P.gainVec`. -/
theorem gainVec_pos (P : UftSmcParams) (j : Fin 6) : 0 < P.gainVec j := by
  fin_cases j
  exacts [P.gamma1_pos, P.gamma2_pos, P.gamma3_pos, P.gamma4_pos, P.gamma5_pos, P.gamma6_pos]

/-- Nine-component adjustable controller optimization vector
$\boldsymbol{\Theta}_c = [\gamma_1,\dots,\gamma_6,\mu_1,\mu_2,\mu_3]^\top \in \mathbb{R}^9$
associated with `P : UftSmcParams`. -/
def toControllerParamVec (P : UftSmcParams) : Fin 9 → ℝ :=
  controllerParamVec P.gainVec P.mu

/-- Definitional formula for `UftSmcParams.toControllerParamVec`. -/
theorem toControllerParamVec_def (P : UftSmcParams) :
    P.toControllerParamVec = controllerParamVec P.gainVec P.mu := by rfl

@[simp, grind =] theorem toControllerParamVec_castAdd (P : UftSmcParams) (j : Fin 6) :
    P.toControllerParamVec (Fin.castAdd 3 j) = P.gainVec j := by
  rw [toControllerParamVec_def, controllerParamVec_castAdd]

@[simp, grind =] theorem toControllerParamVec_natAdd (P : UftSmcParams) (i : Fin 3) :
    P.toControllerParamVec (Fin.natAdd 6 i) = P.mu i := by
  rw [toControllerParamVec_def, controllerParamVec_natAdd]

/-- Every `UftSmcParams` bundle maps into the theoretically admissible set `admissibleParamSet`. -/
theorem toControllerParamVec_mem_admissibleParamSet (P : UftSmcParams) :
    P.toControllerParamVec ∈ admissibleParamSet := by
  rw [mem_admissibleParamSet_iff]
  exact ⟨fun j ↦ by rw [toControllerParamVec_castAdd]; exact P.gainVec_pos j,
    fun i ↦ by rw [toControllerParamVec_natAdd]; exact P.one_lt_mu i⟩

section FixedExponents

variable {omega p beta q : ℝ}
  (homega0 : 0 < omega) (homega1 : omega < 1) (hp1 : 1 < p) (hp2 : p < 2)
  (hbeta0 : 0 < beta) (hbeta1 : beta < 1) (hq1 : 1 < q) (hq2 : q < 2)

/-- Inverse constructor assembling an admissible `UftSmcParams` bundle from fixed admissible
exponents $(\omega, p, \beta, q)$ and a nine-component vector `theta ∈ admissibleParamSet`. -/
def ofAdmissibleParamVec (theta : Fin 9 → ℝ) (htheta : theta ∈ admissibleParamSet) :
    UftSmcParams :=
  { omega := omega, p := p, beta := beta, q := q,
    gamma1 := theta (Fin.castAdd 3 0), gamma2 := theta (Fin.castAdd 3 1),
    gamma3 := theta (Fin.castAdd 3 2), gamma4 := theta (Fin.castAdd 3 3),
    gamma5 := theta (Fin.castAdd 3 4), gamma6 := theta (Fin.castAdd 3 5),
    mu := fun i ↦ theta (Fin.natAdd 6 i),
    omega_pos := homega0, omega_lt_one := homega1, one_lt_p := hp1, p_lt_two := hp2,
    beta_pos := hbeta0, beta_lt_one := hbeta1, one_lt_q := hq1, q_lt_two := hq2,
    gamma1_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 0,
    gamma2_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 1,
    gamma3_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 2,
    gamma4_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 3,
    gamma5_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 4,
    gamma6_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 5,
    one_lt_mu := ((mem_admissibleParamSet_iff theta).mp htheta).2 }

/-- Definitional formula for `UftSmcParams.ofAdmissibleParamVec`. -/
theorem ofAdmissibleParamVec_def (theta : Fin 9 → ℝ) (htheta : theta ∈ admissibleParamSet) :
    ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta =
      { omega := omega, p := p, beta := beta, q := q,
        gamma1 := theta (Fin.castAdd 3 0), gamma2 := theta (Fin.castAdd 3 1),
        gamma3 := theta (Fin.castAdd 3 2), gamma4 := theta (Fin.castAdd 3 3),
        gamma5 := theta (Fin.castAdd 3 4), gamma6 := theta (Fin.castAdd 3 5),
        mu := fun i ↦ theta (Fin.natAdd 6 i),
        omega_pos := homega0, omega_lt_one := homega1, one_lt_p := hp1, p_lt_two := hp2,
        beta_pos := hbeta0, beta_lt_one := hbeta1, one_lt_q := hq1, q_lt_two := hq2,
        gamma1_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 0,
        gamma2_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 1,
        gamma3_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 2,
        gamma4_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 3,
        gamma5_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 4,
        gamma6_pos := ((mem_admissibleParamSet_iff theta).mp htheta).1 5,
        one_lt_mu := ((mem_admissibleParamSet_iff theta).mp htheta).2 } := by rfl

@[simp, grind =] theorem omega_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).omega =
      omega := by rfl
@[simp, grind =] theorem p_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).p = p := by
  rfl
@[simp, grind =] theorem beta_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).beta =
      beta := by rfl
@[simp, grind =] theorem q_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).q = q := by
  rfl
@[simp, grind =] theorem gamma1_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gamma1 =
      theta (Fin.castAdd 3 0) := by rfl
@[simp, grind =] theorem gamma2_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gamma2 =
      theta (Fin.castAdd 3 1) := by rfl
@[simp, grind =] theorem gamma3_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gamma3 =
      theta (Fin.castAdd 3 2) := by rfl
@[simp, grind =] theorem gamma4_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gamma4 =
      theta (Fin.castAdd 3 3) := by rfl
@[simp, grind =] theorem gamma5_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gamma5 =
      theta (Fin.castAdd 3 4) := by rfl
@[simp, grind =] theorem gamma6_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gamma6 =
      theta (Fin.castAdd 3 5) := by rfl
@[simp, grind =] theorem mu_ofAdmissibleParamVec_apply (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) (i : Fin 3) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).mu i =
      theta (Fin.natAdd 6 i) := by rfl
@[simp, grind =] theorem gainVec_ofAdmissibleParamVec_apply (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) (j : Fin 6) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta htheta).gainVec j =
      theta (Fin.castAdd 3 j) := by fin_cases j <;> rfl

/-- Right-inverse identity: extracting `toControllerParamVec` from `ofAdmissibleParamVec` recovers
`theta` identically. -/
@[simp, grind =]
theorem toControllerParamVec_ofAdmissibleParamVec (theta : Fin 9 → ℝ)
    (htheta : theta ∈ admissibleParamSet) :
    (ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 theta
        htheta).toControllerParamVec = theta := by
  funext k; revert k
  exact forall_fin_nine_iff.mpr ⟨fun j ↦ by simp, fun i ↦ by simp⟩

end FixedExponents

/-- Left-inverse identity: reconstructing `UftSmcParams` from `P.toControllerParamVec` and the
fixed exponents of `P` recovers `P` identically. -/
@[simp, grind =]
theorem ofAdmissibleParamVec_toControllerParamVec (P : UftSmcParams) :
    ofAdmissibleParamVec P.omega_pos P.omega_lt_one P.one_lt_p P.p_lt_two
        P.beta_pos P.beta_lt_one P.one_lt_q P.q_lt_two
        P.toControllerParamVec P.toControllerParamVec_mem_admissibleParamSet = P :=
  UftSmcParams.ext rfl rfl rfl rfl
    ((P.toControllerParamVec_castAdd 0).trans P.gainVec_zero)
    ((P.toControllerParamVec_castAdd 1).trans P.gainVec_one)
    ((P.toControllerParamVec_castAdd 2).trans P.gainVec_two)
    ((P.toControllerParamVec_castAdd 3).trans P.gainVec_three)
    ((P.toControllerParamVec_castAdd 4).trans P.gainVec_four)
    ((P.toControllerParamVec_castAdd 5).trans P.gainVec_five)
    (funext P.toControllerParamVec_natAdd)

end UftSmcParams

/-! ## 2. Actor Parameter Projection, Crossing-Safe Box Bounds, and Interior Surjectivity -/

/-- Whenever `thetaMin j < thetaMax j` for every coordinate `j`, `logisticBoundMap` maps every raw
actor vector strictly into the open interval `(thetaMin j, thetaMax j)` in each coordinate. -/
theorem logisticBoundMap_apply_mem_Ioo {n : ℕ} {thetaMin thetaMax : Fin n → ℝ}
    (hStrict : ∀ j : Fin n, thetaMin j < thetaMax j) (raw : Fin n → ℝ) (j : Fin n) :
    logisticBoundMap thetaMin thetaMax raw j ∈ Set.Ioo (thetaMin j) (thetaMax j) := by
  rw [logisticBoundMap_apply]
  have hDiff : 0 < thetaMax j - thetaMin j := sub_pos.mpr (hStrict j)
  have hExp : 0 < Real.exp (-raw j) := Real.exp_pos (-raw j)
  have hInvPos : 0 < (1 + Real.exp (-raw j))⁻¹ := inv_pos.mpr (by linarith)
  have hInvLt : (1 + Real.exp (-raw j))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨by linarith [mul_pos hDiff hInvPos], ?_⟩
  linarith [mul_lt_mul_of_pos_left hInvLt hDiff]

/-- Exact range characterization of `logisticBoundMap`: under strict box bounds
`∀ j, thetaMin j < thetaMax j`, the image of `logisticBoundMap thetaMin thetaMax` is precisely the
open hyperrectangle $\prod_j (\theta_j^-, \theta_j^+)$. -/
theorem range_logisticBoundMap_eq_Ioo {n : ℕ} {thetaMin thetaMax : Fin n → ℝ}
    (hStrict : ∀ j : Fin n, thetaMin j < thetaMax j) :
    Set.range (logisticBoundMap thetaMin thetaMax) =
      {theta : Fin n → ℝ | ∀ j, theta j ∈ Set.Ioo (thetaMin j) (thetaMax j)} := by
  ext theta
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨raw, hraw⟩ j ↦ hraw ▸ logisticBoundMap_apply_mem_Ioo hStrict raw j,
    fun htheta ↦ ?_⟩
  refine ⟨fun j ↦ Real.log ((theta j - thetaMin j) / (thetaMax j - theta j)), ?_⟩
  funext j
  have ha : 0 < theta j - thetaMin j := sub_pos.mpr (htheta j).1
  have hb : 0 < thetaMax j - theta j := sub_pos.mpr (htheta j).2
  have hExp :
      Real.exp (-Real.log ((theta j - thetaMin j) / (thetaMax j - theta j))) =
        (thetaMax j - theta j) / (theta j - thetaMin j) := by
    rw [Real.exp_neg, Real.exp_log (div_pos ha hb), inv_div]
  rw [logisticBoundMap_apply, hExp]
  have haNe : theta j - thetaMin j ≠ 0 := ha.ne'
  have hDiffNe : thetaMax j - thetaMin j ≠ 0 := (sub_pos.mpr (hStrict j)).ne'
  have hDenEq :
      1 + (thetaMax j - theta j) / (theta j - thetaMin j) =
        (thetaMax j - thetaMin j) / (theta j - thetaMin j) := by
    field_simp [haNe]
    ring
  rw [hDenEq, inv_div]
  field_simp [hDiffNe]
  ring

/-- Global injectivity of `logisticBoundMap thetaMin thetaMax` when `∀ j, thetaMin j < thetaMax j`.
-/
theorem injective_logisticBoundMap {n : ℕ} {thetaMin thetaMax : Fin n → ℝ}
    (hStrict : ∀ j : Fin n, thetaMin j < thetaMax j) :
    Function.Injective (logisticBoundMap thetaMin thetaMax) := by
  intro u v huv
  funext j
  have hj := congrFun huv j
  simp only [logisticBoundMap_apply] at hj
  have hDiffNe : thetaMax j - thetaMin j ≠ 0 := (sub_pos.mpr (hStrict j)).ne'
  have hInvEq : (1 + Real.exp (-u j))⁻¹ = (1 + Real.exp (-v j))⁻¹ :=
    mul_left_cancel₀ hDiffNe (by linarith)
  have hDenEq : 1 + Real.exp (-u j) = 1 + Real.exp (-v j) := inv_injective hInvEq
  linarith [Real.exp_injective (by linarith : Real.exp (-u j) = Real.exp (-v j))]

section ActorBridge

variable {omega p beta q : ℝ}
  (homega0 : 0 < omega) (homega1 : omega < 1)
  (hp1 : 1 < p) (hp2 : p < 2)
  (hbeta0 : 0 < beta) (hbeta1 : beta < 1)
  (hq1 : 1 < q) (hq2 : q < 2)
  {thetaMin thetaMax : Fin 9 → ℝ}
  (hMin : thetaMin ∈ admissibleParamSet) (hBox : thetaMin ≤ thetaMax)

/-- Composite actor-to-controller mapping producing a complete admissible `UftSmcParams` bundle from
any raw actor output `raw : Fin 9 → ℝ` via `logisticBoundMap thetaMin thetaMax` whenever
`thetaMin ∈ admissibleParamSet` and `thetaMin ≤ thetaMax`. -/
noncomputable def actorProducedParams (raw : Fin 9 → ℝ) : UftSmcParams :=
  UftSmcParams.ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2
    (logisticBoundMap thetaMin thetaMax raw)
    (logisticBoundMap_mem_admissibleParamSet hMin hBox raw)

/-- Definitional formula for `actorProducedParams`. -/
theorem actorProducedParams_def (raw : Fin 9 → ℝ) :
    actorProducedParams homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 hMin hBox raw =
      UftSmcParams.ofAdmissibleParamVec homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2
        (logisticBoundMap thetaMin thetaMax raw)
        (logisticBoundMap_mem_admissibleParamSet hMin hBox raw) := by rfl

@[simp, grind =]
theorem toControllerParamVec_actorProducedParams (raw : Fin 9 → ℝ) :
    (actorProducedParams homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 hMin hBox
        raw).toControllerParamVec =
      logisticBoundMap thetaMin thetaMax raw := by
  simp [actorProducedParams_def]

/-- Crossing-safe box preservation: whenever the upper bound $\theta_3^+$ on $\gamma_3$ does not
exceed the lower bound $\theta_6^-$ on $\gamma_6$, every raw actor output produces controller gains
satisfying $\gamma_3 \le \gamma_6$. -/
theorem actorProducedParams_gamma3_le_gamma6
    (hCross : thetaMax (Fin.castAdd 3 2) ≤ thetaMin (Fin.castAdd 3 5)) (raw : Fin 9 → ℝ) :
    (actorProducedParams homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 hMin hBox raw).gamma3 ≤
      (actorProducedParams homega0 homega1 hp1 hp2 hbeta0 hbeta1 hq1 hq2 hMin hBox raw).gamma6 := by
  rw [actorProducedParams_def, UftSmcParams.gamma3_ofAdmissibleParamVec,
    UftSmcParams.gamma6_ofAdmissibleParamVec]
  have hIcc := logisticBoundMap_mem_Icc hBox raw
  exact (hIcc.2 (Fin.castAdd 3 2)).trans (hCross.trans (hIcc.1 (Fin.castAdd 3 5)))

end ActorBridge

/-- Interior surjectivity of `actorProducedParams`: every admissible controller bundle `P` whose
optimization vector lies strictly inside `(thetaMin, thetaMax)` is realized by some raw actor vector
`raw : Fin 9 → ℝ`. -/
theorem exists_raw_actorProducedParams_eq (P : UftSmcParams)
    {thetaMin thetaMax : Fin 9 → ℝ}
    (hMin : thetaMin ∈ admissibleParamSet)
    (hStrict : ∀ j : Fin 9, thetaMin j < thetaMax j)
    (hMem : ∀ j : Fin 9, P.toControllerParamVec j ∈ Set.Ioo (thetaMin j) (thetaMax j)) :
    ∃ raw : Fin 9 → ℝ,
      actorProducedParams P.omega_pos P.omega_lt_one P.one_lt_p P.p_lt_two
        P.beta_pos P.beta_lt_one P.one_lt_q P.q_lt_two
        hMin (fun j ↦ (hStrict j).le) raw = P := by
  have hInRange : P.toControllerParamVec ∈ Set.range (logisticBoundMap thetaMin thetaMax) := by
    rw [range_logisticBoundMap_eq_Ioo hStrict]
    exact hMem
  obtain ⟨raw, hraw⟩ := hInRange
  have hCongr :
      ∀ {t1 t2 : Fin 9 → ℝ} (heq : t1 = t2)
        (h1 : t1 ∈ admissibleParamSet) (h2 : t2 ∈ admissibleParamSet),
        UftSmcParams.ofAdmissibleParamVec P.omega_pos P.omega_lt_one P.one_lt_p P.p_lt_two
            P.beta_pos P.beta_lt_one P.one_lt_q P.q_lt_two t1 h1 =
          UftSmcParams.ofAdmissibleParamVec P.omega_pos P.omega_lt_one P.one_lt_p P.p_lt_two
            P.beta_pos P.beta_lt_one P.one_lt_q P.q_lt_two t2 h2 := by
    rintro t _ rfl _ _
    rfl
  exact ⟨raw, (hCongr hraw _ _).trans P.ofAdmissibleParamVec_toControllerParamVec⟩

/-- Lower bound vector $\theta^-$ of a concrete crossing-safe admissible parameter box containing
the optimized benchmark `sectionSixParams` strictly in its interior. -/
noncomputable def sectionSixThetaMin : Fin 9 → ℝ :=
  controllerParamVec ![1, 1, 1, 1, 1, 13 / 5] ![6 / 5, 6 / 5, 6 / 5]

/-- Definitional formula for `sectionSixThetaMin`. -/
theorem sectionSixThetaMin_def :
    sectionSixThetaMin =
      controllerParamVec ![1, 1, 1, 1, 1, 13 / 5] ![6 / 5, 6 / 5, 6 / 5] := by rfl

/-- Upper bound vector $\theta^+$ of a concrete crossing-safe admissible parameter box containing
the optimized benchmark `sectionSixParams` strictly in its interior. -/
noncomputable def sectionSixThetaMax : Fin 9 → ℝ :=
  controllerParamVec ![4, 4, 5 / 2, 4, 4, 4] ![2, 2, 2]

/-- Definitional formula for `sectionSixThetaMax`. -/
theorem sectionSixThetaMax_def :
    sectionSixThetaMax = controllerParamVec ![4, 4, 5 / 2, 4, 4, 4] ![2, 2, 2] := by rfl

/-- The lower benchmark box bound `sectionSixThetaMin` belongs to `admissibleParamSet`. -/
theorem sectionSixThetaMin_mem_admissibleParamSet :
    sectionSixThetaMin ∈ admissibleParamSet := by
  rw [mem_admissibleParamSet_iff, sectionSixThetaMin_def]
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [controllerParamVec_castAdd]
    fin_cases j <;> norm_num
  · rw [controllerParamVec_natAdd]
    fin_cases i <;> norm_num

/-- Strict coordinatewise box inequality `sectionSixThetaMin j < sectionSixThetaMax j`. -/
theorem sectionSixThetaMin_lt_sectionSixThetaMax :
    ∀ j : Fin 9, sectionSixThetaMin j < sectionSixThetaMax j := by
  refine forall_fin_nine_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [sectionSixThetaMin_def, sectionSixThetaMax_def,
      controllerParamVec_castAdd, controllerParamVec_castAdd]
    fin_cases j <;> norm_num
  · rw [sectionSixThetaMin_def, sectionSixThetaMax_def,
      controllerParamVec_natAdd, controllerParamVec_natAdd]
    fin_cases i <;> norm_num

/-- Non-strict box ordering `sectionSixThetaMin ≤ sectionSixThetaMax`. -/
theorem sectionSixThetaMin_le_sectionSixThetaMax :
    sectionSixThetaMin ≤ sectionSixThetaMax :=
  fun j ↦ (sectionSixThetaMin_lt_sectionSixThetaMax j).le

/-- Crossing-safe separation $\theta_3^+ = 5/2 \le 13/5 = \theta_6^-$ between the $\gamma_3$ upper
bound and $\gamma_6$ lower bound. -/
theorem sectionSixThetaMax_two_le_sectionSixThetaMin_five :
    sectionSixThetaMax (Fin.castAdd 3 2) ≤ sectionSixThetaMin (Fin.castAdd 3 5) := by
  rw [sectionSixThetaMax_def, sectionSixThetaMin_def,
    controllerParamVec_castAdd, controllerParamVec_castAdd]
  norm_num

/-- Every coordinate of `sectionSixParams.toControllerParamVec` lies strictly inside the open box
`(sectionSixThetaMin j, sectionSixThetaMax j)`. -/
theorem sectionSixParams_toControllerParamVec_mem_Ioo :
    ∀ j : Fin 9,
      sectionSixParams.toControllerParamVec j ∈
        Set.Ioo (sectionSixThetaMin j) (sectionSixThetaMax j) := by
  refine forall_fin_nine_iff.mpr ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · rw [UftSmcParams.toControllerParamVec_castAdd, sectionSixThetaMin_def, sectionSixThetaMax_def,
      controllerParamVec_castAdd, controllerParamVec_castAdd]
    fin_cases j
    · norm_num [Set.mem_Ioo, UftSmcParams.gainVec_zero, sectionSixParams_gamma1]
    · norm_num [Set.mem_Ioo, UftSmcParams.gainVec_one, sectionSixParams_gamma2]
    · norm_num [Set.mem_Ioo, UftSmcParams.gainVec_two, sectionSixParams_gamma3]
    · norm_num [Set.mem_Ioo, UftSmcParams.gainVec_three, sectionSixParams_gamma4]
    · norm_num [Set.mem_Ioo, UftSmcParams.gainVec_four, sectionSixParams_gamma5]
    · norm_num [Set.mem_Ioo, UftSmcParams.gainVec_five, sectionSixParams_gamma6]
  · rw [UftSmcParams.toControllerParamVec_natAdd, sectionSixThetaMin_def, sectionSixThetaMax_def,
      controllerParamVec_natAdd, controllerParamVec_natAdd]
    fin_cases i <;> norm_num [Set.mem_Ioo, sectionSixParams_mu_apply]

/-- Every raw actor output projected through `(sectionSixThetaMin, sectionSixThetaMax)` satisfies
the gain dominance condition `gamma3 ≤ gamma6`. -/
theorem sectionSixActor_gamma3_le_gamma6 (raw : Fin 9 → ℝ) :
    (actorProducedParams sectionSixParams.omega_pos sectionSixParams.omega_lt_one
        sectionSixParams.one_lt_p sectionSixParams.p_lt_two sectionSixParams.beta_pos
        sectionSixParams.beta_lt_one sectionSixParams.one_lt_q sectionSixParams.q_lt_two
        sectionSixThetaMin_mem_admissibleParamSet sectionSixThetaMin_le_sectionSixThetaMax
        raw).gamma3 ≤
      (actorProducedParams sectionSixParams.omega_pos sectionSixParams.omega_lt_one
        sectionSixParams.one_lt_p sectionSixParams.p_lt_two sectionSixParams.beta_pos
        sectionSixParams.beta_lt_one sectionSixParams.one_lt_q sectionSixParams.q_lt_two
        sectionSixThetaMin_mem_admissibleParamSet sectionSixThetaMin_le_sectionSixThetaMax
        raw).gamma6 :=
  actorProducedParams_gamma3_le_gamma6 sectionSixParams.omega_pos sectionSixParams.omega_lt_one
    sectionSixParams.one_lt_p sectionSixParams.p_lt_two sectionSixParams.beta_pos
    sectionSixParams.beta_lt_one sectionSixParams.one_lt_q sectionSixParams.q_lt_two
    sectionSixThetaMin_mem_admissibleParamSet sectionSixThetaMin_le_sectionSixThetaMax
    sectionSixThetaMax_two_le_sectionSixThetaMin_five raw

/-- Realizability of the optimized benchmark `sectionSixParams` via `actorProducedParams` on the
crossing-safe box `(sectionSixThetaMin, sectionSixThetaMax)`. -/
theorem exists_raw_actorProducedParams_eq_sectionSixParams :
    ∃ raw : Fin 9 → ℝ,
      actorProducedParams sectionSixParams.omega_pos sectionSixParams.omega_lt_one
        sectionSixParams.one_lt_p sectionSixParams.p_lt_two sectionSixParams.beta_pos
        sectionSixParams.beta_lt_one sectionSixParams.one_lt_q sectionSixParams.q_lt_two
        sectionSixThetaMin_mem_admissibleParamSet sectionSixThetaMin_le_sectionSixThetaMax
        raw = sectionSixParams :=
  exists_raw_actorProducedParams_eq sectionSixParams sectionSixThetaMin_mem_admissibleParamSet
    sectionSixThetaMin_lt_sectionSixThetaMax sectionSixParams_toControllerParamVec_mem_Ioo

/-! ## 3. Simulation Setup Initial Conditions and Robustness Bounds -/

/-- Benchmark initial state $x(0) = [0.1, 0.05, 0]^\top \in \mathbb{R}^3$ for the controlled Chua
circuit simulation. -/
noncomputable def sectionSixInitialState : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 10, 1 / 20, 0]

/-- Definitional formula for `sectionSixInitialState`. -/
theorem sectionSixInitialState_def :
    sectionSixInitialState = WithLp.toLp 2 ![1 / 10, 1 / 20, 0] := by rfl

@[simp, grind =] theorem sectionSixInitialState_zero : sectionSixInitialState 0 = 1 / 10 := by rfl
@[simp, grind =] theorem sectionSixInitialState_one : sectionSixInitialState 1 = 1 / 20 := by rfl
@[simp, grind =] theorem sectionSixInitialState_two : sectionSixInitialState 2 = 0 := by rfl

/-- Initial $\ell^1$ Lyapunov value `stateLyapunovV1 sectionSixInitialState = 3 / 20`. -/
@[simp, grind =]
theorem stateLyapunovV1_sectionSixInitialState :
    stateLyapunovV1 sectionSixInitialState = 3 / 20 := by
  rw [stateLyapunovV1_def, Fin.sum_univ_three, sectionSixInitialState_zero,
    sectionSixInitialState_one, sectionSixInitialState_two]
  norm_num

/-- The benchmark initial state `sectionSixInitialState` is nonzero. -/
theorem sectionSixInitialState_ne_zero : sectionSixInitialState ≠ 0 := by
  intro h0
  have hV := stateLyapunovV1_sectionSixInitialState
  rw [h0, stateLyapunovV1_zero] at hV
  norm_num at hV

/-- Channelwise combined drift-and-uncertainty bounds
$\sigma = [4.2, 1.3, 0.001]^\top \in \mathbb{R}^3$ used in the benchmark simulation. -/
noncomputable def sectionSixSigma : Fin 3 → ℝ := ![21 / 5, 13 / 10, 1 / 1000]

/-- Definitional formula for `sectionSixSigma`. -/
theorem sectionSixSigma_def : sectionSixSigma = ![21 / 5, 13 / 10, 1 / 1000] := by rfl

@[simp, grind =] theorem sectionSixSigma_zero : sectionSixSigma 0 = 21 / 5 := by rfl
@[simp, grind =] theorem sectionSixSigma_one : sectionSixSigma 1 = 13 / 10 := by rfl
@[simp, grind =] theorem sectionSixSigma_two : sectionSixSigma 2 = 1 / 1000 := by rfl

/-- Strict positivity of every entry of `sectionSixSigma`. -/
theorem sectionSixSigma_pos (i : Fin 3) : 0 < sectionSixSigma i := by fin_cases i <;> simp

/-- Channelwise saturation-mismatch bounds
$\lambda = [0.2, 0.2, 0.2]^\top \in \mathbb{R}^3$ used in the benchmark simulation. -/
noncomputable def sectionSixLam : Fin 3 → ℝ := ![1 / 5, 1 / 5, 1 / 5]

/-- Definitional formula for `sectionSixLam`. -/
theorem sectionSixLam_def : sectionSixLam = ![1 / 5, 1 / 5, 1 / 5] := by rfl

@[simp, grind =] theorem sectionSixLam_apply (i : Fin 3) : sectionSixLam i = 1 / 5 := by
  fin_cases i <;> rfl

/-- Strict positivity of every entry of `sectionSixLam`. -/
theorem sectionSixLam_pos (i : Fin 3) : 0 < sectionSixLam i := by simp

/-! ## 4. Integral Performance Indices: Integrability, Monotonicity, and Positive-Definiteness -/

/-- Integral Absolute Error performance index
$\mathrm{IAE}(x, T) = \int_0^T \sum_{i = 1}^3 |x_i(t)|\,dt$. -/
noncomputable def iaeIndex (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, |x t i|

/-- Definitional formula for `iaeIndex`. -/
theorem iaeIndex_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    iaeIndex x T = ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, |x t i| := by rfl

/-- Integral Squared Error performance index
$\mathrm{ISE}(x, T) = \int_0^T \sum_{i = 1}^3 x_i(t)^2\,dt$. -/
noncomputable def iseIndex (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, (x t i) ^ 2

/-- Definitional formula for `iseIndex`. -/
theorem iseIndex_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    iseIndex x T = ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, (x t i) ^ 2 := by rfl

/-- Integral Time-weighted Absolute Error performance index
$\mathrm{ITAE}(x, T) = \int_0^T t \sum_{i = 1}^3 |x_i(t)|\,dt$. -/
noncomputable def itaeIndex (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, t * ∑ i : Fin 3, |x t i|

/-- Definitional formula for `itaeIndex`. -/
theorem itaeIndex_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    itaeIndex x T = ∫ t in (0 : ℝ)..T, t * ∑ i : Fin 3, |x t i| := by rfl

/-- Integral Time-weighted Squared Error performance index
$\mathrm{ITSE}(x, T) = \int_0^T t \sum_{i = 1}^3 x_i(t)^2\,dt$. -/
noncomputable def itseIndex (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, t * ∑ i : Fin 3, (x t i) ^ 2

/-- Definitional formula for `itseIndex`. -/
theorem itseIndex_def (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    itseIndex x T = ∫ t in (0 : ℝ)..T, t * ∑ i : Fin 3, (x t i) ^ 2 := by rfl

private theorem sum_sq_eq_norm_sq (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, (v i) ^ 2) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Representation of `iaeIndex` as the time integral of `stateLyapunovV1`. -/
theorem iaeIndex_eq_integral_stateLyapunovV1 (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    iaeIndex x T = ∫ t in (0 : ℝ)..T, stateLyapunovV1 (x t) := by
  simp_rw [iaeIndex_def, stateLyapunovV1_def]

/-- Representation of `iseIndex` as the time integral of the squared Euclidean norm `‖x t‖ ^ 2`. -/
theorem iseIndex_eq_integral_norm_sq (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    iseIndex x T = ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2 := by
  simp_rw [iseIndex_def, sum_sq_eq_norm_sq]

/-- Representation of `itaeIndex` via `stateLyapunovV1`. -/
theorem itaeIndex_eq_integral_mul_stateLyapunovV1 (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    itaeIndex x T = ∫ t in (0 : ℝ)..T, t * stateLyapunovV1 (x t) := by
  simp_rw [itaeIndex_def, stateLyapunovV1_def]

/-- Representation of `itseIndex` via the squared Euclidean norm `‖x t‖ ^ 2`. -/
theorem itseIndex_eq_integral_mul_norm_sq (x : ℝ → EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    itseIndex x T = ∫ t in (0 : ℝ)..T, t * ‖x t‖ ^ 2 := by
  simp_rw [itseIndex_def, sum_sq_eq_norm_sq]

@[simp, grind =] theorem iaeIndex_zero_horizon (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    iaeIndex x 0 = 0 := by simp [iaeIndex_def]
@[simp, grind =] theorem iseIndex_zero_horizon (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    iseIndex x 0 = 0 := by simp [iseIndex_def]
@[simp, grind =] theorem itaeIndex_zero_horizon (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    itaeIndex x 0 = 0 := by simp [itaeIndex_def]
@[simp, grind =] theorem itseIndex_zero_horizon (x : ℝ → EuclideanSpace ℝ (Fin 3)) :
    itseIndex x 0 = 0 := by simp [itseIndex_def]
@[simp, grind =] theorem iaeIndex_zero_traj (T : ℝ) : iaeIndex 0 T = 0 := by simp [iaeIndex_def]
@[simp, grind =] theorem iseIndex_zero_traj (T : ℝ) : iseIndex 0 T = 0 := by simp [iseIndex_def]
@[simp, grind =] theorem itaeIndex_zero_traj (T : ℝ) : itaeIndex 0 T = 0 := by simp [itaeIndex_def]
@[simp, grind =] theorem itseIndex_zero_traj (T : ℝ) : itseIndex 0 T = 0 := by simp [itseIndex_def]

private theorem continuousOn_sum_abs {x : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ ∑ i : Fin 3, |x t i|) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun t ↦ |x t i|) s := fun i ↦
    continuous_abs.comp_continuousOn ((EuclideanSpace.proj i).continuous.comp_continuousOn hx)
  have hEq : (fun t ↦ ∑ i : Fin 3, |x t i|) =
      ((fun t ↦ |x t 0|) + fun t ↦ |x t 1|) + fun t ↦ |x t 2| := by
    ext t; simp [Fin.sum_univ_three, add_assoc]
  exact hEq ▸ ((hc 0).add (hc 1)).add (hc 2)

private theorem continuousOn_sum_sq {x : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ}
    (hx : ContinuousOn x s) :
    ContinuousOn (fun t ↦ ∑ i : Fin 3, (x t i) ^ 2) s := by
  have hc : ∀ i : Fin 3, ContinuousOn (fun t ↦ (x t i) ^ 2) s := fun i ↦
    ((EuclideanSpace.proj i).continuous.comp_continuousOn hx).pow 2
  have hEq : (fun t ↦ ∑ i : Fin 3, (x t i) ^ 2) =
      ((fun t ↦ (x t 0) ^ 2) + fun t ↦ (x t 1) ^ 2) + fun t ↦ (x t 2) ^ 2 := by
    ext t; simp [Fin.sum_univ_three, add_assoc]
  exact hEq ▸ ((hc 0).add (hc 1)).add (hc 2)

private theorem continuousOn_time_mul {g : ℝ → ℝ} {s : Set ℝ} (hg : ContinuousOn g s) :
    ContinuousOn (fun t ↦ t * g t) s :=
  fun t ht ↦ continuousWithinAt_id.mul (hg t ht)

/-- Interval integrability of the IAE integrand for trajectories continuous on `Set.uIcc 0 T`. -/
theorem intervalIntegrable_iaeIntegrand_of_continuousOn {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hx : ContinuousOn x (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin 3, |x t i|) volume 0 T :=
  (continuousOn_sum_abs hx).intervalIntegrable

/-- Interval integrability of the ISE integrand for trajectories continuous on `Set.uIcc 0 T`. -/
theorem intervalIntegrable_iseIntegrand_of_continuousOn {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hx : ContinuousOn x (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin 3, (x t i) ^ 2) volume 0 T :=
  (continuousOn_sum_sq hx).intervalIntegrable

/-- Interval integrability of the ITAE integrand for trajectories continuous on `Set.uIcc 0 T`. -/
theorem intervalIntegrable_itaeIntegrand_of_continuousOn {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hx : ContinuousOn x (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ t * ∑ i : Fin 3, |x t i|) volume 0 T :=
  (continuousOn_time_mul (continuousOn_sum_abs hx)).intervalIntegrable

/-- Interval integrability of the ITSE integrand for trajectories continuous on `Set.uIcc 0 T`. -/
theorem intervalIntegrable_itseIntegrand_of_continuousOn {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hx : ContinuousOn x (Set.uIcc 0 T)) :
    IntervalIntegrable (fun t ↦ t * ∑ i : Fin 3, (x t i) ^ 2) volume 0 T :=
  (continuousOn_time_mul (continuousOn_sum_sq hx)).intervalIntegrable

/-- Interval integrability of the IAE integrand for absolutely continuous `x` on `[0, T]`. -/
theorem intervalIntegrable_iaeIntegrand_of_ac {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsAbsolutelyContinuousOn x 0 T) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin 3, |x t i|) volume 0 T :=
  intervalIntegrable_iaeIntegrand_of_continuousOn (Set.uIcc_of_le hT ▸ hx.continuousOn hT)

/-- Interval integrability of the ISE integrand for absolutely continuous `x` on `[0, T]`. -/
theorem intervalIntegrable_iseIntegrand_of_ac {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsAbsolutelyContinuousOn x 0 T) :
    IntervalIntegrable (fun t ↦ ∑ i : Fin 3, (x t i) ^ 2) volume 0 T :=
  intervalIntegrable_iseIntegrand_of_continuousOn (Set.uIcc_of_le hT ▸ hx.continuousOn hT)

/-- Interval integrability of the ITAE integrand for absolutely continuous `x` on `[0, T]`. -/
theorem intervalIntegrable_itaeIntegrand_of_ac {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsAbsolutelyContinuousOn x 0 T) :
    IntervalIntegrable (fun t ↦ t * ∑ i : Fin 3, |x t i|) volume 0 T :=
  intervalIntegrable_itaeIntegrand_of_continuousOn (Set.uIcc_of_le hT ▸ hx.continuousOn hT)

/-- Interval integrability of the ITSE integrand for absolutely continuous `x` on `[0, T]`. -/
theorem intervalIntegrable_itseIntegrand_of_ac {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 ≤ T) (hx : ODE.IsAbsolutelyContinuousOn x 0 T) :
    IntervalIntegrable (fun t ↦ t * ∑ i : Fin 3, (x t i) ^ 2) volume 0 T :=
  intervalIntegrable_itseIntegrand_of_continuousOn (Set.uIcc_of_le hT ▸ hx.continuousOn hT)

/-- Unconditional nonnegativity of `iaeIndex x T` for nonnegative horizons `0 ≤ T`. -/
theorem iaeIndex_nonneg (x : ℝ → EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ iaeIndex x T :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (x t i)

/-- Unconditional nonnegativity of `iseIndex x T` for nonnegative horizons `0 ≤ T`. -/
theorem iseIndex_nonneg (x : ℝ → EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ iseIndex x T :=
  intervalIntegral.integral_nonneg hT fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i)

/-- Unconditional nonnegativity of `itaeIndex x T` for nonnegative horizons `0 ≤ T`. -/
theorem itaeIndex_nonneg (x : ℝ → EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ itaeIndex x T :=
  intervalIntegral.integral_nonneg hT fun t ht ↦
    mul_nonneg ht.1 (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x t i))

/-- Unconditional nonnegativity of `itseIndex x T` for nonnegative horizons `0 ≤ T`. -/
theorem itseIndex_nonneg (x : ℝ → EuclideanSpace ℝ (Fin 3)) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ itseIndex x T :=
  intervalIntegral.integral_nonneg hT fun t ht ↦
    mul_nonneg ht.1 (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i))

private theorem intervalIntegrable_sub_Icc {f : ℝ → ℝ} {a b c d : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume c d :=
  (hf.mono (Set.uIcc_of_le hcd ▸ Set.Icc_subset_Icc hac hdb)).intervalIntegrable

private theorem integral_mono_horizon_of_nonneg {f : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hf_cont : ContinuousOn f (Set.Icc 0 T₂))
    (hf_nn : ∀ t ∈ Set.Icc T₁ T₂, 0 ≤ f t) :
    (∫ t in (0 : ℝ)..T₁, f t) ≤ ∫ t in (0 : ℝ)..T₂, f t := by
  have hInt1 := intervalIntegrable_sub_Icc le_rfl hT₁ hT₁₂ hf_cont
  have hInt2 := intervalIntegrable_sub_Icc hT₁ hT₁₂ le_rfl hf_cont
  have hTail : 0 ≤ ∫ t in T₁..T₂, f t := intervalIntegral.integral_nonneg hT₁₂ hf_nn
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  linarith

/-- Horizon monotonicity of `iaeIndex` along continuous trajectories. -/
theorem iaeIndex_mono_horizon {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hx : ContinuousOn x (Set.Icc 0 T₂)) :
    iaeIndex x T₁ ≤ iaeIndex x T₂ :=
  integral_mono_horizon_of_nonneg hT₁ hT₁₂ (continuousOn_sum_abs hx)
    fun t _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (x t i)

/-- Horizon monotonicity of `iseIndex` along continuous trajectories. -/
theorem iseIndex_mono_horizon {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hx : ContinuousOn x (Set.Icc 0 T₂)) :
    iseIndex x T₁ ≤ iseIndex x T₂ :=
  integral_mono_horizon_of_nonneg hT₁ hT₁₂ (continuousOn_sum_sq hx)
    fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i)

/-- Horizon monotonicity of `itaeIndex` along continuous trajectories. -/
theorem itaeIndex_mono_horizon {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hx : ContinuousOn x (Set.Icc 0 T₂)) :
    itaeIndex x T₁ ≤ itaeIndex x T₂ :=
  integral_mono_horizon_of_nonneg hT₁ hT₁₂ (continuousOn_time_mul (continuousOn_sum_abs hx))
    fun t ht ↦ mul_nonneg (hT₁.trans ht.1) (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x t i))

/-- Horizon monotonicity of `itseIndex` along continuous trajectories. -/
theorem itseIndex_mono_horizon {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₁₂ : T₁ ≤ T₂) (hx : ContinuousOn x (Set.Icc 0 T₂)) :
    itseIndex x T₁ ≤ itseIndex x T₂ :=
  integral_mono_horizon_of_nonneg hT₁ hT₁₂ (continuousOn_time_mul (continuousOn_sum_sq hx))
    fun t ht ↦ mul_nonneg (hT₁.trans ht.1) (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i))

private theorem integral_eq_zero_iff_of_continuousOn_nonneg {f : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ f t) :
    (∫ t in (0 : ℝ)..T, f t) = 0 ↔ ∀ t ∈ Set.Icc 0 T, f t = 0 := by
  refine ⟨fun hInt t₀ ht₀ ↦ ?_, fun hZero ↦ ?_⟩
  · by_contra hne
    have hft₀ : 0 < f t₀ := lt_of_le_of_ne (hf_nn t₀ ht₀) (Ne.symm hne)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousWithinAt_iff.mp (hf_cont t₀ ht₀) (f t₀ / 2) (half_pos hft₀)
    let a : ℝ := max 0 (t₀ - δ / 2)
    let b : ℝ := min T (t₀ + δ / 2)
    have ha0 : 0 ≤ a := le_max_left 0 _
    have hbT : b ≤ T := min_le_left T _
    have hab : a < b := max_lt (lt_min hT (by linarith [ht₀.1]))
      (lt_min (by linarith [ht₀.2]) (by linarith))
    have hf_sub : ∀ t ∈ Set.Icc a b, f t₀ / 2 ≤ f t := fun t ht ↦ by
      have hdist : dist t t₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [(le_max_right 0 (t₀ - δ / 2)).trans ht.1],
          by linarith [ht.2.trans (min_le_right T (t₀ + δ / 2))]⟩
      have hclose := hδ_ball ⟨ha0.trans ht.1, ht.2.trans hbT⟩ hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith [hclose.1]
    have hInt0a := intervalIntegrable_sub_Icc le_rfl ha0 (hab.le.trans hbT) hf_cont
    have hIntab := intervalIntegrable_sub_Icc ha0 hab.le hbT hf_cont
    have hIntbT := intervalIntegrable_sub_Icc (ha0.trans hab.le) hbT le_rfl hf_cont
    have hSplit : (∫ t in (0 : ℝ)..a, f t) + (∫ t in a..b, f t) + (∫ t in b..T, f t) =
        ∫ t in (0 : ℝ)..T, f t := by
      rw [intervalIntegral.integral_add_adjacent_intervals hInt0a hIntab,
        intervalIntegral.integral_add_adjacent_intervals (hInt0a.trans hIntab) hIntbT]
    have h0a_nn : 0 ≤ ∫ t in (0 : ℝ)..a, f t :=
      intervalIntegral.integral_nonneg ha0 fun t ht ↦ hf_nn t ⟨ht.1, ht.2.trans (hab.le.trans hbT)⟩
    have hbT_nn : 0 ≤ ∫ t in b..T, f t :=
      intervalIntegral.integral_nonneg hbT fun t ht ↦ hf_nn t ⟨(ha0.trans hab.le).trans ht.1, ht.2⟩
    have hab_ge : (b - a) * (f t₀ / 2) ≤ ∫ t in a..b, f t := by
      have hConst : (∫ _ in a..b, f t₀ / 2) = (b - a) * (f t₀ / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      exact hConst ▸ intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hIntab hf_sub
    linarith [mul_pos (sub_pos.mpr hab) (half_pos hft₀)]
  · simpa using intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (Set.uIcc_of_le hT.le ▸ fun t ht ↦ hZero t ht)

private theorem time_weighted_integral_eq_zero_iff {g : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) :
    (∫ t in (0 : ℝ)..T, t * g t) = 0 ↔ ∀ t ∈ Set.Icc 0 T, g t = 0 := by
  rw [integral_eq_zero_iff_of_continuousOn_nonneg hT (continuousOn_time_mul hg_cont)
    (fun t ht ↦ mul_nonneg ht.1 (hg_nn t ht))]
  refine ⟨fun hMul t ht ↦ ?_, fun hZero t ht ↦ by simp [hZero t ht]⟩
  rcases eq_or_lt_of_le ht.1 with rfl | htPos
  · let tSeq : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 1)
    have htSeq_mem : ∀ n : ℕ, tSeq n ∈ Set.Ioc 0 T := fun n ↦ by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨div_pos hT (zero_lt_one.trans_le hn1), div_le_self hT.le hn1⟩
    have hgSeq_zero : ∀ n : ℕ, g (tSeq n) = 0 := fun n ↦
      (mul_eq_zero.mp (hMul (tSeq n) (Set.Ioc_subset_Icc_self (htSeq_mem n)))).resolve_left
        (htSeq_mem n).1.ne'
    have htSeq_tendsto : Tendsto tSeq atTop (𝓝[Set.Icc 0 T] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ Set.Ioc_subset_Icc_self (htSeq_mem n)⟩
    exact tendsto_nhds_unique ((hg_cont 0 ⟨le_rfl, hT.le⟩).tendsto.comp htSeq_tendsto)
      (tendsto_const_nhds.congr fun n ↦ (hgSeq_zero n).symm)
  · exact (mul_eq_zero.mp (hMul t ht)).resolve_left htPos.ne'

private theorem sum_sq_eq_zero_iff (v : EuclideanSpace ℝ (Fin 3)) :
    (∑ i : Fin 3, (v i) ^ 2) = 0 ↔ v = 0 := by
  rw [sum_sq_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero]

/-- Strict positive-definiteness of `iaeIndex` on `[0, T]` (`0 < T`): `iaeIndex x T = 0` if and only
if `x` vanishes identically on `Set.Icc 0 T`. -/
theorem iaeIndex_eq_zero_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 < T) (hx : ContinuousOn x (Set.Icc 0 T)) :
    iaeIndex x T = 0 ↔ ∀ t ∈ Set.Icc 0 T, x t = 0 := by
  rw [iaeIndex_def, integral_eq_zero_iff_of_continuousOn_nonneg hT (continuousOn_sum_abs hx)
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (x t i))]
  exact ⟨fun h t ht ↦ (stateLyapunovV1_eq_zero_iff (x t)).mp (stateLyapunovV1_def (x t) ▸ h t ht),
    fun h t ht ↦ by simp [h t ht]⟩

/-- Strict positive-definiteness of `iseIndex` on `[0, T]` (`0 < T`): `iseIndex x T = 0` if and only
if `x` vanishes identically on `Set.Icc 0 T`. -/
theorem iseIndex_eq_zero_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 < T) (hx : ContinuousOn x (Set.Icc 0 T)) :
    iseIndex x T = 0 ↔ ∀ t ∈ Set.Icc 0 T, x t = 0 := by
  rw [iseIndex_def, integral_eq_zero_iff_of_continuousOn_nonneg hT (continuousOn_sum_sq hx)
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i))]
  exact ⟨fun h t ht ↦ (sum_sq_eq_zero_iff (x t)).mp (h t ht),
    fun h t ht ↦ (sum_sq_eq_zero_iff (x t)).mpr (h t ht)⟩

/-- Strict positive-definiteness of `itaeIndex` on `[0, T]` (`0 < T`): continuity on `[0, T]`
ensures `itaeIndex x T = 0` if and only if `x` vanishes identically on `Set.Icc 0 T`. -/
theorem itaeIndex_eq_zero_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 < T) (hx : ContinuousOn x (Set.Icc 0 T)) :
    itaeIndex x T = 0 ↔ ∀ t ∈ Set.Icc 0 T, x t = 0 := by
  rw [itaeIndex_def, time_weighted_integral_eq_zero_iff hT (continuousOn_sum_abs hx)
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg (x t i))]
  exact ⟨fun h t ht ↦ (stateLyapunovV1_eq_zero_iff (x t)).mp (stateLyapunovV1_def (x t) ▸ h t ht),
    fun h t ht ↦ by simp [h t ht]⟩

/-- Strict positive-definiteness of `itseIndex` on `[0, T]` (`0 < T`): continuity on `[0, T]`
ensures `itseIndex x T = 0` if and only if `x` vanishes identically on `Set.Icc 0 T`. -/
theorem itseIndex_eq_zero_iff {x : ℝ → EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    (hT : 0 < T) (hx : ContinuousOn x (Set.Icc 0 T)) :
    itseIndex x T = 0 ↔ ∀ t ∈ Set.Icc 0 T, x t = 0 := by
  rw [itseIndex_def, time_weighted_integral_eq_zero_iff hT (continuousOn_sum_sq hx)
    (fun t _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg (x t i))]
  exact ⟨fun h t ht ↦ (sum_sq_eq_zero_iff (x t)).mp (h t ht),
    fun h t ht ↦ (sum_sq_eq_zero_iff (x t)).mpr (h t ht)⟩

/-! ## 5. Finite-Time Stabilization Horizon Saturation and Asymptotic Limits -/

private theorem integral_eq_of_eq_zero_on_Icc {f : ℝ → ℝ} {tFin T : ℝ}
    (htFin : 0 ≤ tFin) (hT : tFin ≤ T) (hf_cont : ContinuousOn f (Set.Icc 0 T))
    (hf_zero : ∀ t ∈ Set.Icc tFin T, f t = 0) :
    (∫ t in (0 : ℝ)..T, f t) = ∫ t in (0 : ℝ)..tFin, f t := by
  have hInt1 := intervalIntegrable_sub_Icc le_rfl htFin hT hf_cont
  have hInt2 := intervalIntegrable_sub_Icc htFin hT le_rfl hf_cont
  rw [← intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2]
  have hTail : (∫ t in tFin..T, f t) = 0 := by
    simpa using intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (Set.uIcc_of_le hT ▸ fun t ht ↦ hf_zero t ht)
  linarith

/-- Finite-horizon saturation of `iaeIndex` when `x` vanishes on `Set.Icc tFin T`. -/
theorem iaeIndex_eq_of_eq_zero_on_Icc {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin T : ℝ}
    (htFin : 0 ≤ tFin) (hT : tFin ≤ T) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_zero : ∀ t ∈ Set.Icc tFin T, x t = 0) :
    iaeIndex x T = iaeIndex x tFin :=
  integral_eq_of_eq_zero_on_Icc htFin hT (continuousOn_sum_abs hx_cont)
    fun t ht ↦ by simp [hx_zero t ht]

/-- Finite-horizon saturation of `iseIndex` when `x` vanishes on `Set.Icc tFin T`. -/
theorem iseIndex_eq_of_eq_zero_on_Icc {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin T : ℝ}
    (htFin : 0 ≤ tFin) (hT : tFin ≤ T) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_zero : ∀ t ∈ Set.Icc tFin T, x t = 0) :
    iseIndex x T = iseIndex x tFin :=
  integral_eq_of_eq_zero_on_Icc htFin hT (continuousOn_sum_sq hx_cont)
    fun t ht ↦ by simp [hx_zero t ht]

/-- Finite-horizon saturation of `itaeIndex` when `x` vanishes on `Set.Icc tFin T`. -/
theorem itaeIndex_eq_of_eq_zero_on_Icc {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin T : ℝ}
    (htFin : 0 ≤ tFin) (hT : tFin ≤ T) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_zero : ∀ t ∈ Set.Icc tFin T, x t = 0) :
    itaeIndex x T = itaeIndex x tFin :=
  integral_eq_of_eq_zero_on_Icc htFin hT (continuousOn_time_mul (continuousOn_sum_abs hx_cont))
    fun t ht ↦ by simp [hx_zero t ht]

/-- Finite-horizon saturation of `itseIndex` when `x` vanishes on `Set.Icc tFin T`. -/
theorem itseIndex_eq_of_eq_zero_on_Icc {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin T : ℝ}
    (htFin : 0 ≤ tFin) (hT : tFin ≤ T) (hx_cont : ContinuousOn x (Set.Icc 0 T))
    (hx_zero : ∀ t ∈ Set.Icc tFin T, x t = 0) :
    itseIndex x T = itseIndex x tFin :=
  integral_eq_of_eq_zero_on_Icc htFin hT (continuousOn_time_mul (continuousOn_sum_sq hx_cont))
    fun t ht ↦ by simp [hx_zero t ht]

/-- Constant-horizon identity `iaeIndex x T = iaeIndex x tFin` for `T ≥ tFin` when `x` vanishes
on `[tFin, ∞)`. -/
theorem iaeIndex_eq_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_zero : ∀ t ≥ tFin, x t = 0) {T : ℝ} (hT : tFin ≤ T) :
    iaeIndex x T = iaeIndex x tFin :=
  iaeIndex_eq_of_eq_zero_on_Icc htFin hT (hx_cont.mono fun _ hs ↦ hs.1) fun t ht ↦ hx_zero t ht.1

/-- Constant-horizon identity `iseIndex x T = iseIndex x tFin` for `T ≥ tFin` when `x` vanishes
on `[tFin, ∞)`. -/
theorem iseIndex_eq_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_zero : ∀ t ≥ tFin, x t = 0) {T : ℝ} (hT : tFin ≤ T) :
    iseIndex x T = iseIndex x tFin :=
  iseIndex_eq_of_eq_zero_on_Icc htFin hT (hx_cont.mono fun _ hs ↦ hs.1) fun t ht ↦ hx_zero t ht.1

/-- Constant-horizon identity `itaeIndex x T = itaeIndex x tFin` for `T ≥ tFin` when `x` vanishes
on `[tFin, ∞)`. -/
theorem itaeIndex_eq_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_zero : ∀ t ≥ tFin, x t = 0) {T : ℝ} (hT : tFin ≤ T) :
    itaeIndex x T = itaeIndex x tFin :=
  itaeIndex_eq_of_eq_zero_on_Icc htFin hT (hx_cont.mono fun _ hs ↦ hs.1) fun t ht ↦ hx_zero t ht.1

/-- Constant-horizon identity `itseIndex x T = itseIndex x tFin` for `T ≥ tFin` when `x` vanishes
on `[tFin, ∞)`. -/
theorem itseIndex_eq_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0))
    (hx_zero : ∀ t ≥ tFin, x t = 0) {T : ℝ} (hT : tFin ≤ T) :
    itseIndex x T = itseIndex x tFin :=
  itseIndex_eq_of_eq_zero_on_Icc htFin hT (hx_cont.mono fun _ hs ↦ hs.1) fun t ht ↦ hx_zero t ht.1

/-- Infinite-horizon convergence of `iaeIndex x` under finite-time stabilization at `tFin ≥ 0`. -/
theorem tendsto_iaeIndex_atTop_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0)) (hx_zero : ∀ t ≥ tFin, x t = 0) :
    Tendsto (iaeIndex x) atTop (𝓝 (iaeIndex x tFin)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop tFin).mono fun _ hT ↦
    (iaeIndex_eq_of_eventually_zero htFin hx_cont hx_zero hT).symm

/-- Infinite-horizon convergence of `iseIndex x` under finite-time stabilization at `tFin ≥ 0`. -/
theorem tendsto_iseIndex_atTop_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0)) (hx_zero : ∀ t ≥ tFin, x t = 0) :
    Tendsto (iseIndex x) atTop (𝓝 (iseIndex x tFin)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop tFin).mono fun _ hT ↦
    (iseIndex_eq_of_eventually_zero htFin hx_cont hx_zero hT).symm

/-- Infinite-horizon convergence of `itaeIndex x` under finite-time stabilization at `tFin ≥ 0`. -/
theorem tendsto_itaeIndex_atTop_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0)) (hx_zero : ∀ t ≥ tFin, x t = 0) :
    Tendsto (itaeIndex x) atTop (𝓝 (itaeIndex x tFin)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop tFin).mono fun _ hT ↦
    (itaeIndex_eq_of_eventually_zero htFin hx_cont hx_zero hT).symm

/-- Infinite-horizon convergence of `itseIndex x` under finite-time stabilization at `tFin ≥ 0`. -/
theorem tendsto_itseIndex_atTop_of_eventually_zero {x : ℝ → EuclideanSpace ℝ (Fin 3)} {tFin : ℝ}
    (htFin : 0 ≤ tFin) (hx_cont : ContinuousOn x (Set.Ici 0)) (hx_zero : ∀ t ≥ tFin, x t = 0) :
    Tendsto (itseIndex x) atTop (𝓝 (itseIndex x tFin)) :=
  tendsto_const_nhds.congr' <| (eventually_ge_atTop tFin).mono fun _ hT ↦
    (itseIndex_eq_of_eventually_zero htFin hx_cont hx_zero hT).symm

private theorem continuousOn_Ici_of_coord_ac {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T) :
    ContinuousOn x (Set.Ici 0) := fun t (ht : 0 ≤ t) ↦ by
  have hlt : 0 < t + 1 := by linarith
  have hc := (isAbsolutelyContinuousOn_euclidean_iff.mpr
    fun i ↦ hx_ac i (t + 1) hlt).continuousOn hlt.le t ⟨ht, by linarith⟩
  refine hc.mono_of_mem_nhdsWithin (Filter.mem_of_superset
    (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))))
    fun s (hs : s ∈ Set.Ici 0 ∩ Set.Iio (t + 1)) ↦ ⟨hs.1, hs.2.le⟩)

namespace UftSmcParams

/-- **Finite-horizon saturation and `atTop` convergence of all four performance indices along
equivalent sliding trajectories**: for any locally absolutely continuous trajectory `x` solving
`deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)` almost everywhere on `[0, T]` (`T > 0`),
all four indices `iaeIndex`, `iseIndex`, `itaeIndex`, and `itseIndex` become constant at the finite
hitting time `tHit := hittingTimeZero 0 (fun t ↦ stateLyapunovV1 (x t)) ≤ P.muBar *
(stateLyapunovV1 (x 0)) ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega))` and converge to their
finite-horizon values at `tHit` as `T → ∞`. -/
theorem performance_indices_saturate_of_equivSlidingDynamics (P : UftSmcParams)
    {x : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hx_ac : ∀ i, ∀ T > 0, ODE.IsAbsolutelyContinuousOn (fun τ ↦ x τ i) 0 T)
    (hx_ode : ∀ i, ∀ T > 0, ∀ᵐ t ∂volume.restrict (Set.Icc 0 T),
      deriv (fun τ ↦ x τ i) t = P.equivSlidingField i (x t i)) :
    let tHit := hittingTimeZero 0 (fun t ↦ stateLyapunovV1 (x t))
    0 ≤ tHit ∧
      tHit ≤ P.muBar * (stateLyapunovV1 (x 0)) ^ (1 - P.omega) / (P.gamma1 * (1 - P.omega)) ∧
      (∀ T ≥ tHit, iaeIndex x T = iaeIndex x tHit ∧ iseIndex x T = iseIndex x tHit ∧
        itaeIndex x T = itaeIndex x tHit ∧ itseIndex x T = itseIndex x tHit) ∧
      Tendsto (iaeIndex x) atTop (𝓝 (iaeIndex x tHit)) ∧
      Tendsto (iseIndex x) atTop (𝓝 (iseIndex x tHit)) ∧
      Tendsto (itaeIndex x) atTop (𝓝 (itaeIndex x tHit)) ∧
      Tendsto (itseIndex x) atTop (𝓝 (itseIndex x tHit)) := by
  obtain ⟨_, _, htHit_nn, htHit_le, hstay_hit, _⟩ :=
    P.finite_time_origin_of_equivSlidingDynamics (t0 := 0) hx_ac hx_ode
  rw [zero_add] at htHit_le
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuousOn_Ici_of_coord_ac hx_ac
  exact ⟨htHit_nn, htHit_le,
    fun T hT ↦ ⟨iaeIndex_eq_of_eventually_zero htHit_nn hx_cont hstay_hit hT,
      iseIndex_eq_of_eventually_zero htHit_nn hx_cont hstay_hit hT,
      itaeIndex_eq_of_eventually_zero htHit_nn hx_cont hstay_hit hT,
      itseIndex_eq_of_eventually_zero htHit_nn hx_cont hstay_hit hT⟩,
    tendsto_iaeIndex_atTop_of_eventually_zero htHit_nn hx_cont hstay_hit,
    tendsto_iseIndex_atTop_of_eventually_zero htHit_nn hx_cont hstay_hit,
    tendsto_itaeIndex_atTop_of_eventually_zero htHit_nn hx_cont hstay_hit,
    tendsto_itseIndex_atTop_of_eventually_zero htHit_nn hx_cont hstay_hit⟩

/-- **Global existence of equivalent sliding trajectories with strictly positive saturated
performance indices**: for every `P : UftSmcParams` and nonzero initial state `x0 ≠ 0`, there
exists a forward equivalent sliding trajectory `x` starting at `x 0 = x0` along which all four
performance indices saturate at a finite horizon `tFin > 0` at strictly positive finite values and
converge to those values as `T → ∞`. -/
theorem exists_equivSliding_with_pos_saturated_indices (P : UftSmcParams)
    {x0 : EuclideanSpace ℝ (Fin 3)} (hx0 : x0 ≠ 0) :
    ∃ (x : ℝ → EuclideanSpace ℝ (Fin 3)) (tFin : ℝ),
      x 0 = x0 ∧ 0 < tFin ∧
      tFin ≤ max 1 (P.muBar * (stateLyapunovV1 x0) ^ (1 - P.omega) /
        (P.gamma1 * (1 - P.omega))) ∧
      0 < iaeIndex x tFin ∧ 0 < iseIndex x tFin ∧ 0 < itaeIndex x tFin ∧ 0 < itseIndex x tFin ∧
      (∀ T ≥ tFin, iaeIndex x T = iaeIndex x tFin ∧ iseIndex x T = iseIndex x tFin ∧
        itaeIndex x T = itaeIndex x tFin ∧ itseIndex x T = itseIndex x tFin) ∧
      Tendsto (iaeIndex x) atTop (𝓝 (iaeIndex x tFin)) ∧
      Tendsto (iseIndex x) atTop (𝓝 (iseIndex x tFin)) ∧
      Tendsto (itaeIndex x) atTop (𝓝 (itaeIndex x tFin)) ∧
      Tendsto (itseIndex x) atTop (𝓝 (itseIndex x tFin)) := by
  obtain ⟨x, hx_init, _, hx_ac, hx_ode⟩ := P.exists_equivSliding_trajectory 0 x0
  obtain ⟨_, _, _, htHit_le, hstay_hit, _⟩ :=
    P.finite_time_origin_of_equivSlidingDynamics (t0 := 0) hx_ac hx_ode
  rw [zero_add, hx_init] at htHit_le
  let tFin : ℝ := max 1 (hittingTimeZero 0 (fun t ↦ stateLyapunovV1 (x t)))
  have htFin_pos : 0 < tFin := zero_lt_one.trans_le (le_max_left 1 _)
  have hstay_tFin : ∀ t ≥ tFin, x t = 0 := fun t ht ↦ hstay_hit t ((le_max_right 1 _).trans ht)
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuousOn_Ici_of_coord_ac hx_ac
  have hx_cont_Icc : ContinuousOn x (Set.Icc 0 tFin) := hx_cont.mono fun _ hs ↦ hs.1
  have hNotAll : ¬ ∀ t ∈ Set.Icc 0 tFin, x t = 0 := fun h ↦
    hx0 (hx_init ▸ h 0 ⟨le_rfl, htFin_pos.le⟩)
  exact ⟨x, tFin, hx_init, htFin_pos, max_le_max_left 1 htHit_le,
    lt_of_le_of_ne (iaeIndex_nonneg x htFin_pos.le) fun h ↦
      hNotAll ((iaeIndex_eq_zero_iff htFin_pos hx_cont_Icc).mp h.symm),
    lt_of_le_of_ne (iseIndex_nonneg x htFin_pos.le) fun h ↦
      hNotAll ((iseIndex_eq_zero_iff htFin_pos hx_cont_Icc).mp h.symm),
    lt_of_le_of_ne (itaeIndex_nonneg x htFin_pos.le) fun h ↦
      hNotAll ((itaeIndex_eq_zero_iff htFin_pos hx_cont_Icc).mp h.symm),
    lt_of_le_of_ne (itseIndex_nonneg x htFin_pos.le) fun h ↦
      hNotAll ((itseIndex_eq_zero_iff htFin_pos hx_cont_Icc).mp h.symm),
    fun T hT ↦ ⟨iaeIndex_eq_of_eventually_zero htFin_pos.le hx_cont hstay_tFin hT,
      iseIndex_eq_of_eventually_zero htFin_pos.le hx_cont hstay_tFin hT,
      itaeIndex_eq_of_eventually_zero htFin_pos.le hx_cont hstay_tFin hT,
      itseIndex_eq_of_eventually_zero htFin_pos.le hx_cont hstay_tFin hT⟩,
    tendsto_iaeIndex_atTop_of_eventually_zero htFin_pos.le hx_cont hstay_tFin,
    tendsto_iseIndex_atTop_of_eventually_zero htFin_pos.le hx_cont hstay_tFin,
    tendsto_itaeIndex_atTop_of_eventually_zero htFin_pos.le hx_cont hstay_tFin,
    tendsto_itseIndex_atTop_of_eventually_zero htFin_pos.le hx_cont hstay_tFin⟩

end UftSmcParams

/-! ## 6. Relative Improvement Percentage and Comparative Benchmark Verification -/

/-- Percentage relative improvement
$\mathrm{Improvement}(\%) = \frac{J_{\mathrm{ref}} - J_{\mathrm{prop}}}{J_{\mathrm{ref}}} \times
100$ of a proposed performance index $J_{\mathrm{prop}}$ relative to a reference index
$J_{\mathrm{ref}}$. -/
noncomputable def relativeImprovementPct (jRef jProp : ℝ) : ℝ :=
  (jRef - jProp) / jRef * 100

/-- Definitional formula for `relativeImprovementPct`. -/
theorem relativeImprovementPct_def (jRef jProp : ℝ) :
    relativeImprovementPct jRef jProp = (jRef - jProp) / jRef * 100 := by rfl

@[simp, grind =] theorem relativeImprovementPct_self (jRef : ℝ) :
    relativeImprovementPct jRef jRef = 0 := by simp [relativeImprovementPct_def]

/-- For a strictly positive reference index `0 < jRef`, `relativeImprovementPct jRef jProp` is
strictly positive if and only if `jProp < jRef`. -/
theorem relativeImprovementPct_pos_iff {jRef jProp : ℝ} (hjRef : 0 < jRef) :
    0 < relativeImprovementPct jRef jProp ↔ jProp < jRef := by
  rw [relativeImprovementPct_def]
  refine ⟨fun h ↦ ?_, fun hlt ↦ mul_pos (div_pos (sub_pos.mpr hlt) hjRef) (by norm_num)⟩
  have hDiv : 0 < (jRef - jProp) / jRef := pos_of_mul_pos_left h (by norm_num)
  exact sub_pos.mp ((div_pos_iff_of_pos_right hjRef).mp hDiv)

/-- For strictly positive indices `0 < jRef` and `0 < jProp`, the percentage relative improvement is
strictly less than `100`. -/
theorem relativeImprovementPct_lt_hundred_of_pos {jRef jProp : ℝ}
    (hjRef : 0 < jRef) (hjProp : 0 < jProp) :
    relativeImprovementPct jRef jProp < 100 := by
  rw [relativeImprovementPct_def]
  have hQuotPos : 0 < jProp / jRef := div_pos hjProp hjRef
  have hSplit : (jRef - jProp) / jRef * 100 = 100 - jProp / jRef * 100 := by field_simp [hjRef.ne']
  linarith

/-- Strict antitone monotonicity of `relativeImprovementPct jRef` in the proposed index `jProp`
whenever `0 < jRef`. -/
theorem strictAnti_relativeImprovementPct {jRef : ℝ} (hjRef : 0 < jRef) :
    StrictAnti (relativeImprovementPct jRef) := fun a b hab ↦ by
  rw [relativeImprovementPct_def, relativeImprovementPct_def]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by linarith) hjRef) (by norm_num)

/-- Exact rational evaluation of the benchmark IAE relative improvement (`0.2786 → 0.1968`). -/
theorem relativeImprovementPct_iae_benchmark_eq :
    relativeImprovementPct (2786 / 10000) (1968 / 10000) = 40900 / 1393 := by
  rw [relativeImprovementPct_def]; norm_num

/-- Two-decimal rounding verification for the benchmark IAE reduction (`29.36%`, error strictly less
than `0.005 = 1 / 200`). -/
theorem abs_relativeImprovementPct_iae_sub_lt :
    |relativeImprovementPct (2786 / 10000) (1968 / 10000) - 2936 / 100| < 1 / 200 := by
  rw [relativeImprovementPct_def]; norm_num

/-- Exact rational evaluation of the benchmark ISE relative improvement (`0.1920 → 0.1308`),
equaling `255 / 8 = 31.875`. -/
theorem relativeImprovementPct_ise_benchmark_eq :
    relativeImprovementPct (1920 / 10000) (1308 / 10000) = 255 / 8 := by
  rw [relativeImprovementPct_def]; norm_num

/-- Exact half-ULP rounding residual for the benchmark ISE reduction (`31.875%` rounded half-up to
`31.88%`, with exact residual `1 / 200 = 0.005`). -/
theorem abs_relativeImprovementPct_ise_sub_eq :
    |relativeImprovementPct (1920 / 10000) (1308 / 10000) - 3188 / 100| = 1 / 200 := by
  rw [relativeImprovementPct_def]; norm_num

/-- Two-decimal half-ULP rounding bound for the benchmark ISE reduction (`≤ 1 / 200`). -/
theorem abs_relativeImprovementPct_ise_sub_le :
    |relativeImprovementPct (1920 / 10000) (1308 / 10000) - 3188 / 100| ≤ 1 / 200 := by
  rw [abs_relativeImprovementPct_ise_sub_eq]

export UftSmcParams (
  gainVec gainVec_def gainVec_zero gainVec_one gainVec_two gainVec_three gainVec_four gainVec_five
  gainVec_pos
  toControllerParamVec toControllerParamVec_def
  toControllerParamVec_castAdd toControllerParamVec_natAdd
  toControllerParamVec_mem_admissibleParamSet
  ofAdmissibleParamVec ofAdmissibleParamVec_def
  omega_ofAdmissibleParamVec p_ofAdmissibleParamVec
  beta_ofAdmissibleParamVec q_ofAdmissibleParamVec
  gamma1_ofAdmissibleParamVec gamma2_ofAdmissibleParamVec gamma3_ofAdmissibleParamVec
  gamma4_ofAdmissibleParamVec gamma5_ofAdmissibleParamVec gamma6_ofAdmissibleParamVec
  mu_ofAdmissibleParamVec_apply gainVec_ofAdmissibleParamVec_apply
  toControllerParamVec_ofAdmissibleParamVec ofAdmissibleParamVec_toControllerParamVec
  performance_indices_saturate_of_equivSlidingDynamics
  exists_equivSliding_with_pos_saturated_indices
)

end Papers.arxiv_2610_35613
