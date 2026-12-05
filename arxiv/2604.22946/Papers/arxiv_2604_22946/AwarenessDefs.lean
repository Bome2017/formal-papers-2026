module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_22946.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Population-Awareness Model Definitions, Costs, Equilibrium, and FBODE Systems

Core mathematical definitions and basic API lemmas for the population-awareness extension of the
multi-population continuous-time SIR mean field game: awareness cost weights (`AwarenessCoeffs`),
composite infected proportion (`compositeInfected`), intensity-parameterized awareness running cost
and value function (`awareRunningCost`, `awareCostFrom`, `awareTotalCost`, `awareValueFunction`),
mean-field Nash equilibrium (`IsAwareMFNE`), unclamped and clamped population-awareness FBODE
predicates (`IsAwareFBODESolution`, `IsClampedAwareFBODESolution`), and the short-time margin and
horizon predicates (`awareDelta`, `IsAwareShortTime`).

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Awareness weights and composite infected proportion**:
  `AwarenessCoeffs`, `compositeInfected`, `compositeInfected_def`, `compositeInfected_nonneg`,
  `compositeInfected_le_one`, `continuousOn_compositeInfected`.
- **Awareness running costs, cost-to-go, and value function**:
  `awareRunningCost`, `awareRunningCost_def`, `awareRunningCost_S`, `awareRunningCost_I`,
  `awareRunningCost_R`, `awareRunningCost_zero`, `awareRunningCost_nonneg`,
  `awareRunningCost_mono_theta`, `awareCostFrom`, `awareCostFrom_def`, `awareCostFrom_zero`,
  `awareTotalCost`, `awareTotalCost_def`, `awareTotalCost_zero`, `awareValueFunction`,
  `awareValueFunction_def`, `awareValueFunction_zero`.
- **Equilibrium and FBODE predicates**:
  `IsAwareMFNE`, `isAwareMFNE_iff`, `IsAwareFBODESolution`, `isAwareFBODESolution_iff`,
  `IsClampedAwareFBODESolution`, `isClampedAwareFBODESolution_iff`,
  `isClampedAwareFBODESolution_of_isAwareFBODESolution`.
- **Short-time margin and horizon condition**:
  `awareDelta`, `awareDelta_def`, `awareDelta_ge_sub`, `awareDelta_pos`, `awareDelta_le_sub_mul`,
  `IsAwareShortTime`, `isAwareShortTime_def`, `isAwareShortTime_iff`,
  `awareDelta_pos_of_isAwareShortTime`, `isAwareShortTime_of_horizon_le`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Section 3 (`\label{sec:pop-aware}`, lines 516–553): `AwarenessCoeffs`, `compositeInfected`,
  `awareRunningCost`, `awareCostFrom`, `awareTotalCost`, `awareValueFunction`, `IsAwareMFNE`,
  `IsAwareFBODESolution`, `IsClampedAwareFBODESolution`.
- Appendix proof of Theorem 3.2 (`\label{thm:aware_bang_bang}`, lines 1101–1103):
  `awareDelta`, `IsAwareShortTime`.

## Formalization Notes

None (discrepancies between unclamped and `[0, 1]`-clamped optimal socialization controls in the
population-awareness FBODE system are analyzed with an explicit counterexample in
`AwarenessBangBang.lean`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2604_22946

/-! ### Population-Awareness Weights and Composite Infected Proportion -/

section AwarenessParameters

/-- Population-awareness cost weights `(c_p^{k, S}, c_p^{k, I})` for each population group `k`
scaling the composite infected proportion `P_t(I)` in states `S` and `I`. -/
@[ext]
structure AwarenessCoeffs (K : ℕ) where
  /-- Susceptible-state awareness cost weight `c_p^{k, S} > 0` for each group `k`. -/
  susceptibleWeight : Fin K → ℝ
  susceptibleWeight_pos : ∀ k, 0 < susceptibleWeight k
  /-- Infected-state awareness cost weight `c_p^{k, I} > 0` for each group `k`. -/
  infectedWeight : Fin K → ℝ
  infectedWeight_pos : ∀ k, 0 < infectedWeight k

/-- Composite infected proportion `P_t(I) = ∑ l, m^l p_t^l(I)` across all population groups. -/
@[expose] def compositeInfected {K : ℕ} (G : MultiPopSIR K)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) (t : ℝ) : ℝ :=
  ∑ l : Fin K, G.groupMass l * p l t .I

theorem compositeInfected_def {K : ℕ} (G : MultiPopSIR K)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) (t : ℝ) :
    compositeInfected G p t = ∑ l : Fin K, G.groupMass l * p l t .I := rfl

/-- Whenever each group state distribution lies in `epidemicSimplex`, the composite infected
proportion `compositeInfected G p t` is nonnegative. -/
theorem compositeInfected_nonneg {K : ℕ} (G : MultiPopSIR K)
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState} {t : ℝ}
    (hp : ∀ l, p l t ∈ epidemicSimplex) : 0 ≤ compositeInfected G p t :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (G.groupMass_pos l).le ((hp l).1 .I)

/-- Whenever each group state distribution lies in `epidemicSimplex`, the composite infected
proportion `compositeInfected G p t` is at most `1`. -/
theorem compositeInfected_le_one {K : ℕ} (G : MultiPopSIR K)
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState} {t : ℝ}
    (hp : ∀ l, p l t ∈ epidemicSimplex) : compositeInfected G p t ≤ 1 := by
  calc compositeInfected G p t
    _ ≤ ∑ l : Fin K, G.groupMass l := Finset.sum_le_sum fun l _ ↦
        mul_le_of_le_one_right (G.groupMass_pos l).le
          (ODE.coord_le_of_mem_massSimplex (hp l) .I)
    _ = 1 := G.groupMass_sum

/-- If each group state path `p l` is continuous on `[0, T]`, then `compositeInfected G p` is
continuous on `[0, T]`. -/
theorem continuousOn_compositeInfected {K : ℕ} (G : MultiPopSIR K)
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState} {T : ℝ}
    (hp : ∀ l, ContinuousOn (p l) (Set.Icc (0 : ℝ) T)) :
    ContinuousOn (compositeInfected G p) (Set.Icc (0 : ℝ) T) :=
  continuousOn_finsetSum _ fun l _ ↦
    continuousOn_const.mul
      ((PiLp.continuous_apply 2 (fun _ : EpidemicState ↦ ℝ) .I).comp_continuousOn (hp l))

end AwarenessParameters

/-! ### Intensity-Parameterized Awareness Costs and Value Function -/

section AwarenessCosts

/-- Population-awareness running cost parameterized by awareness intensity `θ : ℝ`: equal to
`runningCost` at `θ = 0`, and adding `θ * c_p^{k, S} * P_I t` in state `S` and
`θ * c_p^{k, I} * P_I t` in state `I` (with zero awareness cost in state `R`). -/
@[expose] def awareRunningCost {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t : ℝ) (e : EpidemicState) (α ν : ℝ) : ℝ :=
  runningCost G k t e α ν +
    match e with
    | .S => θ * A.susceptibleWeight k * P_I t
    | .I => θ * A.infectedWeight k * P_I t
    | .R => 0

theorem awareRunningCost_def {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t : ℝ) (e : EpidemicState) (α ν : ℝ) :
    awareRunningCost G A k P_I θ t e α ν =
      runningCost G k t e α ν +
        match e with
        | .S => θ * A.susceptibleWeight k * P_I t
        | .I => θ * A.infectedWeight k * P_I t
        | .R => 0 := rfl

@[simp]
theorem awareRunningCost_S {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t α ν : ℝ) :
    awareRunningCost G A k P_I θ t .S α ν =
      G.socialCost k * (G.guideline k .S t - α) ^ 2 + G.vaccineCost k * ν +
        θ * A.susceptibleWeight k * P_I t := by
  simp [awareRunningCost_def]

@[simp]
theorem awareRunningCost_I {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t α ν : ℝ) :
    awareRunningCost G A k P_I θ t .I α ν =
      (G.guideline k .I t - α) ^ 2 + G.infectionCost k + θ * A.infectedWeight k * P_I t := by
  simp [awareRunningCost_def]

@[simp]
theorem awareRunningCost_R {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (θ t α ν : ℝ) :
    awareRunningCost G A k P_I θ t .R α ν = (G.guideline k .R t - α) ^ 2 := by
  simp [awareRunningCost_def]

@[simp]
theorem awareRunningCost_zero {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (P_I : ℝ → ℝ) (t : ℝ) (e : EpidemicState) (α ν : ℝ) :
    awareRunningCost G A k P_I 0 t e α ν = runningCost G k t e α ν := by
  cases e <;> simp [awareRunningCost_def]

/-- When `θ ≥ 0`, `P_I t ≥ 0`, and `ν ≥ 0`, the awareness running cost is nonnegative. -/
theorem awareRunningCost_nonneg {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {P_I : ℝ → ℝ} {θ t : ℝ} (hθ : 0 ≤ θ) (hP : 0 ≤ P_I t) (e : EpidemicState) (α : ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) : 0 ≤ awareRunningCost G A k P_I θ t e α ν := by
  rw [awareRunningCost_def]
  refine add_nonneg (runningCost_nonneg G k t e α hν) ?_
  cases e
  · exact mul_nonneg (mul_nonneg hθ (A.susceptibleWeight_pos k).le) hP
  · exact mul_nonneg (mul_nonneg hθ (A.infectedWeight_pos k).le) hP
  · exact le_rfl

/-- For nonnegative `P_I t`, the awareness running cost is monotone nondecreasing in the
awareness intensity `θ`. -/
theorem awareRunningCost_mono_theta {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) {P_I : ℝ → ℝ} {θ₁ θ₂ t : ℝ} (hθ : θ₁ ≤ θ₂) (hP : 0 ≤ P_I t)
    (e : EpidemicState) (α ν : ℝ) :
    awareRunningCost G A k P_I θ₁ t e α ν ≤ awareRunningCost G A k P_I θ₂ t e α ν := by
  rw [awareRunningCost_def, awareRunningCost_def]
  refine add_le_add_right ?_ _
  cases e
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hθ (A.susceptibleWeight_pos k).le) hP
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hθ (A.infectedWeight_pos k).le) hP
  · exact le_rfl

/-- Expected population-awareness cost-to-go from `(t₀, e₀)` under measurable control `u`,
mean-field aggregate `Z`, composite infected path `P_I`, and awareness intensity `θ`. -/
@[expose] noncomputable def awareCostFrom {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (u : MeasurableControl G.horizon)
    (θ t₀ : ℝ) (e₀ : EpidemicState) : ℝ :=
  ∫ s in t₀..G.horizon, ∑ e : EpidemicState,
    Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
      awareRunningCost G A k P_I θ s e (u.social e s) (u.vaccine s)

theorem awareCostFrom_def {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (u : MeasurableControl G.horizon)
    (θ t₀ : ℝ) (e₀ : EpidemicState) :
    awareCostFrom G A k Z P_I u θ t₀ e₀ =
      ∫ s in t₀..G.horizon, ∑ e : EpidemicState,
        Matrix.markovEvolution (agentGenerator G k (Z k) u) t₀ s e₀ e *
          awareRunningCost G A k P_I θ s e (u.social e s) (u.vaccine s) := rfl

@[simp]
theorem awareCostFrom_zero {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (u : MeasurableControl G.horizon)
    (t₀ : ℝ) (e₀ : EpidemicState) :
    awareCostFrom G A k Z P_I u 0 t₀ e₀ = costFrom G k Z u t₀ e₀ := by
  rw [awareCostFrom_def]
  simp_rw [awareRunningCost_zero]
  rfl

/-- Total expected population-awareness cost starting from the initial group distribution
`π_0^k`. -/
@[expose] noncomputable def awareTotalCost {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (u : MeasurableControl G.horizon)
    (θ : ℝ) : ℝ :=
  ∑ e₀ : EpidemicState, G.initDist k e₀ * awareCostFrom G A k Z P_I u θ 0 e₀

theorem awareTotalCost_def {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (u : MeasurableControl G.horizon)
    (θ : ℝ) :
    awareTotalCost G A k Z P_I u θ =
      ∑ e₀ : EpidemicState, G.initDist k e₀ * awareCostFrom G A k Z P_I u θ 0 e₀ := rfl

@[simp]
theorem awareTotalCost_zero {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (u : MeasurableControl G.horizon) :
    awareTotalCost G A k Z P_I u 0 = totalCost G k Z u := by
  rw [awareTotalCost_def]
  simp_rw [awareCostFrom_zero]
  rfl

/-- Population-awareness value function `u_t^{k,θ}(e)` defined as the infimum of `awareCostFrom`
over all admissible controls `EpidemicControl G.horizon`. -/
@[expose] noncomputable def awareValueFunction {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (θ t : ℝ) (e : EpidemicState) : ℝ :=
  sInf {c : ℝ | ∃ u : EpidemicControl G.horizon,
    c = awareCostFrom G A k Z P_I (u.toMeasurableControl G.horizon_pos.le) θ t e}

theorem awareValueFunction_def {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (θ t : ℝ) (e : EpidemicState) :
    awareValueFunction G A k Z P_I θ t e =
      sInf {c : ℝ | ∃ u : EpidemicControl G.horizon,
        c = awareCostFrom G A k Z P_I (u.toMeasurableControl G.horizon_pos.le) θ t e} := rfl

@[simp]
theorem awareValueFunction_zero {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) (Z : Fin K → ℝ → ℝ) (P_I : ℝ → ℝ) (t : ℝ) (e : EpidemicState) :
    awareValueFunction G A k Z P_I 0 t e = valueFunction G k Z t e := by
  rw [awareValueFunction_def]
  simp_rw [awareCostFrom_zero]
  rfl

end AwarenessCosts

/-! ### Population-Awareness Equilibrium and FBODE Solution Predicates -/

section AwarenessFBODE

/-- Mean field Nash equilibrium with population-awareness (`θ = 1`): `(u, Z, p)` is an aware MFNE
if each `p^k` is the controlled state flow starting at `π_0^k`, `Z` satisfies the aggregate
consistency equation `Z_t^k = ∑_l w(k, l) α_t^l(I) p_t^l(I) m^l`, and no representative agent `k`
can strictly reduce `awareTotalCost` (at `θ = 1`, with `P_I = compositeInfected G p`) by deviating
to any admissible `EpidemicControl G.horizon`. -/
@[expose] def IsAwareMFNE {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (u : Fin K → EpidemicControl G.horizon) (Z : Fin K → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  let P_I : ℝ → ℝ := compositeInfected G p
  (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
    p k t = controlledStateFlow G k (Z k) ((u k).toMeasurableControl G.horizon_pos.le)
      (G.initDist k) t) ∧
  (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
    Z k t = meanFieldAggregate G (fun l ↦ (u l).social .I) p t k) ∧
  (∀ k, ∀ v : EpidemicControl G.horizon,
    awareTotalCost G A k Z P_I ((u k).toMeasurableControl G.horizon_pos.le) 1 ≤
      awareTotalCost G A k Z P_I (v.toMeasurableControl G.horizon_pos.le) 1)

theorem isAwareMFNE_iff {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (u : Fin K → EpidemicControl G.horizon) (Z : Fin K → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) :
    IsAwareMFNE G A u Z p ↔
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        p k t = controlledStateFlow G k (Z k) ((u k).toMeasurableControl G.horizon_pos.le)
          (G.initDist k) t) ∧
      (∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        Z k t = meanFieldAggregate G (fun l ↦ (u l).social .I) p t k) ∧
      (∀ k, ∀ v : EpidemicControl G.horizon,
        awareTotalCost G A k Z (compositeInfected G p)
          ((u k).toMeasurableControl G.horizon_pos.le) 1 ≤
        awareTotalCost G A k Z (compositeInfected G p)
          (v.toMeasurableControl G.horizon_pos.le) 1) := Iff.rfl

/-- Carathéodory solution predicate for the unclamped population-awareness FBODE system using
`unclampedOptAlpha`. -/
@[expose] def IsAwareFBODESolution {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let P_I : ℝ → ℝ := compositeInfected G p
  let αS : Fin K → ℝ → ℝ := fun k t ↦ unclampedOptAlpha G k Z u t
  let ν : Fin K → ℝ → ℝ := fun k t ↦ optVac G k u t
  (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
  (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
  (∀ k e, u k e G.horizon = 0) ∧
  (∀ k, p k 0 = G.initDist k) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (fun s ↦ p k s .S)
      (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
        G.vaccineEfficacy k * ν k t * p k t .S) t ∧
    HasDerivAt (fun s ↦ p k s .I)
      (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
    HasDerivAt (fun s ↦ p k s .R)
      (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (u k .S)
      (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
        G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
        G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 -
        G.vaccineCost k * ν k t - A.susceptibleWeight k * P_I t) t ∧
    HasDerivAt (u k .I)
      (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k -
        A.infectedWeight k * P_I t) t ∧
    HasDerivAt (u k .R) 0 t)

theorem isAwareFBODESolution_iff {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) :
    IsAwareFBODESolution G A u p ↔
      let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
      let P_I : ℝ → ℝ := compositeInfected G p
      let αS : Fin K → ℝ → ℝ := fun k t ↦ unclampedOptAlpha G k Z u t
      let ν : Fin K → ℝ → ℝ := fun k t ↦ optVac G k u t
      (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
      (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
      (∀ k e, u k e G.horizon = 0) ∧
      (∀ k, p k 0 = G.initDist k) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (fun s ↦ p k s .S)
          (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
            G.vaccineEfficacy k * ν k t * p k t .S) t ∧
        HasDerivAt (fun s ↦ p k s .I)
          (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
        HasDerivAt (fun s ↦ p k s .R)
          (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (u k .S)
          (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
            G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
            G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 -
            G.vaccineCost k * ν k t - A.susceptibleWeight k * P_I t) t ∧
        HasDerivAt (u k .I)
          (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k -
            A.infectedWeight k * P_I t) t ∧
        HasDerivAt (u k .R) 0 t) := Iff.rfl

/-- Carathéodory solution predicate for the clamped population-awareness FBODE system using
`clampedOptAlpha` (the exact `[0, 1]`-constrained Hamiltonian minimizer). -/
@[expose] def IsClampedAwareFBODESolution {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) : Prop :=
  let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
  let P_I : ℝ → ℝ := compositeInfected G p
  let αS : Fin K → ℝ → ℝ := fun k t ↦ clampedOptAlpha G k Z u t
  let ν : Fin K → ℝ → ℝ := fun k t ↦ optVac G k u t
  (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
  (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
  (∀ k e, u k e G.horizon = 0) ∧
  (∀ k, p k 0 = G.initDist k) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (fun s ↦ p k s .S)
      (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
        G.vaccineEfficacy k * ν k t * p k t .S) t ∧
    HasDerivAt (fun s ↦ p k s .I)
      (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
    HasDerivAt (fun s ↦ p k s .R)
      (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
  (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
    HasDerivAt (u k .S)
      (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
        G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
        G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 -
        G.vaccineCost k * ν k t - A.susceptibleWeight k * P_I t) t ∧
    HasDerivAt (u k .I)
      (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k -
        A.infectedWeight k * P_I t) t ∧
    HasDerivAt (u k .R) 0 t)

theorem isClampedAwareFBODESolution_iff {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (u : Fin K → EpidemicState → ℝ → ℝ)
    (p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState) :
    IsClampedAwareFBODESolution G A u p ↔
      let Z : Fin K → ℝ → ℝ := fun k t ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p t k
      let P_I : ℝ → ℝ := compositeInfected G p
      let αS : Fin K → ℝ → ℝ := fun k t ↦ clampedOptAlpha G k Z u t
      let ν : Fin K → ℝ → ℝ := fun k t ↦ optVac G k u t
      (∀ k e, AbsolutelyContinuousOnInterval (u k e) 0 G.horizon) ∧
      (∀ k, AbsolutelyContinuousOnInterval (p k) 0 G.horizon) ∧
      (∀ k e, u k e G.horizon = 0) ∧
      (∀ k, p k 0 = G.initDist k) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (fun s ↦ p k s .S)
          (-(G.transmissionRate k * αS k t * Z k t * p k t .S) -
            G.vaccineEfficacy k * ν k t * p k t .S) t ∧
        HasDerivAt (fun s ↦ p k s .I)
          (G.transmissionRate k * αS k t * Z k t * p k t .S - G.recoveryRate k * p k t .I) t ∧
        HasDerivAt (fun s ↦ p k s .R)
          (G.recoveryRate k * p k t .I + G.vaccineEfficacy k * ν k t * p k t .S) t) ∧
      (∀ k, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) G.horizon),
        HasDerivAt (u k .S)
          (G.transmissionRate k * αS k t * Z k t * (u k .S t - u k .I t) +
            G.vaccineEfficacy k * ν k t * (u k .S t - u k .R t) -
            G.socialCost k * (G.guideline k .S t - αS k t) ^ 2 -
            G.vaccineCost k * ν k t - A.susceptibleWeight k * P_I t) t ∧
        HasDerivAt (u k .I)
          (G.recoveryRate k * (u k .I t - u k .R t) - G.infectionCost k -
            A.infectedWeight k * P_I t) t ∧
        HasDerivAt (u k .R) 0 t) := Iff.rfl

/-- Any unclamped population-awareness FBODE solution whose optimal susceptible socialization
control remains inside `[0, 1]` on `[0, G.horizon]` also solves the clamped population-awareness
FBODE system. -/
theorem isClampedAwareFBODESolution_of_isAwareFBODESolution {K : ℕ} {G : MultiPopSIR K}
    {A : AwarenessCoeffs K} {u : Fin K → EpidemicState → ℝ → ℝ}
    {p : Fin K → ℝ → EuclideanSpace ℝ EpidemicState}
    (hsol : IsAwareFBODESolution G A u p)
    (hmem : ∀ k, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      unclampedOptAlpha G k (fun j s ↦ meanFieldAggregate G (fun l ↦ G.guideline l .I) p s j)
        u t ∈ Set.Icc (0 : ℝ) 1) :
    IsClampedAwareFBODESolution G A u p := by
  obtain ⟨hu_ac, hp_ac, huT, hp0, hp_ode, hu_ode⟩ := hsol
  refine ⟨hu_ac, hp_ac, huT, hp0, fun k ↦ ?_, fun k ↦ ?_⟩
  · filter_upwards [hp_ode k, ae_restrict_mem measurableSet_Icc] with t hpt ht
    have hα := clampedOptAlpha_eq_unclamped G k (hmem k t ht)
    simpa only [hα] using hpt
  · filter_upwards [hu_ode k, ae_restrict_mem measurableSet_Icc] with t hut ht
    have hα := clampedOptAlpha_eq_unclamped G k (hmem k t ht)
    simpa only [hα] using hut

end AwarenessFBODE

/-! ### Short-Time Margin and Horizon Condition -/

section AwarenessShortTime

/-- Effective infection-cost margin `δ_k = c_I^k - max (c_p^{k, S} - c_p^{k, I}) 0` governing the
comparison between `u^k(S)` and `u^k(I)` in the population-awareness extension. -/
@[expose] noncomputable def awareDelta {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (k : Fin K) : ℝ :=
  G.infectionCost k - max (A.susceptibleWeight k - A.infectedWeight k) 0

theorem awareDelta_def {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K) :
    awareDelta G A k = G.infectionCost k - max (A.susceptibleWeight k - A.infectedWeight k) 0 :=
  rfl

/-- Since `c_p^{k, I} > 0` and `c_p^{k, S} > 0`, the margin `awareDelta G A k` is bounded below by
`c_I^k - c_p^{k, S}`. -/
theorem awareDelta_ge_sub {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K) :
    G.infectionCost k - A.susceptibleWeight k ≤ awareDelta G A k := by
  rw [awareDelta_def]
  have hmax : max (A.susceptibleWeight k - A.infectedWeight k) 0 ≤ A.susceptibleWeight k :=
    max_le (by linarith [A.infectedWeight_pos k]) (A.susceptibleWeight_pos k).le
  linarith

/-- Whenever `c_p^{k, S} < c_I^k`, the effective margin `awareDelta G A k` is strictly positive. -/
theorem awareDelta_pos {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    (hc : A.susceptibleWeight k < G.infectionCost k) : 0 < awareDelta G A k :=
  lt_of_lt_of_le (sub_pos.mpr hc) (awareDelta_ge_sub G A k)

/-- For any composite infected proportion `p ∈ [0, 1]`, the awareness-adjusted infection margin
`c_I^k - (c_p^{k, S} - c_p^{k, I}) p` is bounded below by `awareDelta G A k`. -/
theorem awareDelta_le_sub_mul {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) (k : Fin K)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    awareDelta G A k ≤ G.infectionCost k - (A.susceptibleWeight k - A.infectedWeight k) * p := by
  rw [awareDelta_def]
  have h1 : (A.susceptibleWeight k - A.infectedWeight k) * p ≤
      max (A.susceptibleWeight k - A.infectedWeight k) 0 * p :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hp.1
  have h2 : max (A.susceptibleWeight k - A.infectedWeight k) 0 * p ≤
      max (A.susceptibleWeight k - A.infectedWeight k) 0 :=
    mul_le_of_le_one_right (le_max_right _ _) hp.2
  linarith

/-- Short-time horizon condition for the population-awareness extension:
`(c_I^k + c_p^{k, I}) (1 - exp (-γ^k T)) < awareDelta G A k` for every group `k`. -/
@[expose] def IsAwareShortTime {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) : Prop :=
  ∀ k, (G.infectionCost k + A.infectedWeight k) *
    (1 - Real.exp (-G.recoveryRate k * G.horizon)) < awareDelta G A k

theorem isAwareShortTime_def {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) :
    IsAwareShortTime G A =
      ∀ k, (G.infectionCost k + A.infectedWeight k) *
        (1 - Real.exp (-G.recoveryRate k * G.horizon)) < awareDelta G A k := rfl

@[simp, grind =]
theorem isAwareShortTime_iff {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K) :
    IsAwareShortTime G A ↔
      ∀ k, (G.infectionCost k + A.infectedWeight k) *
        (1 - Real.exp (-G.recoveryRate k * G.horizon)) < awareDelta G A k := Iff.rfl

/-- Any game satisfying `IsAwareShortTime G A` has strictly positive margin `awareDelta G A k`
for every group `k`. -/
theorem awareDelta_pos_of_isAwareShortTime {K : ℕ} {G : MultiPopSIR K} {A : AwarenessCoeffs K}
    (hshort : IsAwareShortTime G A) (k : Fin K) : 0 < awareDelta G A k := by
  have hexp_lt : Real.exp (-G.recoveryRate k * G.horizon) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [G.recoveryRate_pos k, G.horizon_pos])
  have hpos : 0 < (G.infectionCost k + A.infectedWeight k) *
      (1 - Real.exp (-G.recoveryRate k * G.horizon)) :=
    mul_pos (add_pos (G.infectionCost_pos k) (A.infectedWeight_pos k)) (sub_pos.mpr hexp_lt)
  exact hpos.trans (hshort k)

/-- Elementary linear sufficient condition for `IsAwareShortTime G A`: if
`G.horizon ≤ awareDelta G A k / (γ^k * (c_I^k + c_p^{k, I}))` for every group `k`, then
`IsAwareShortTime G A` holds. -/
theorem isAwareShortTime_of_horizon_le {K : ℕ} (G : MultiPopSIR K) (A : AwarenessCoeffs K)
    (hT : ∀ k, G.horizon ≤
      awareDelta G A k / (G.recoveryRate k * (G.infectionCost k + A.infectedWeight k))) :
    IsAwareShortTime G A := by
  intro k
  have hγT_pos : 0 < G.recoveryRate k * G.horizon := mul_pos (G.recoveryRate_pos k) G.horizon_pos
  have hexp : 1 - Real.exp (-G.recoveryRate k * G.horizon) < G.recoveryRate k * G.horizon := by
    have hlt := Real.add_one_lt_exp (neg_ne_zero.mpr hγT_pos.ne')
    rw [neg_mul]
    linarith
  have hden : 0 < G.recoveryRate k * (G.infectionCost k + A.infectedWeight k) :=
    mul_pos (G.recoveryRate_pos k) (add_pos (G.infectionCost_pos k) (A.infectedWeight_pos k))
  have hmul : (G.infectionCost k + A.infectedWeight k) * (G.recoveryRate k * G.horizon) ≤
      awareDelta G A k := by
    have h1 := (le_div_iff₀ hden).mp (hT k)
    linarith
  have hlt1 : (G.infectionCost k + A.infectedWeight k) *
      (1 - Real.exp (-G.recoveryRate k * G.horizon)) <
      (G.infectionCost k + A.infectedWeight k) * (G.recoveryRate k * G.horizon) :=
    mul_lt_mul_of_pos_left hexp (add_pos (G.infectionCost_pos k) (A.infectedWeight_pos k))
  exact hlt1.trans_le hmul

end AwarenessShortTime

end Papers.arxiv_2604_22946
