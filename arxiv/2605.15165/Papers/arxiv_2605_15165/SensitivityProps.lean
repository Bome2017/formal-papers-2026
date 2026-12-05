module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Daw, Chloe Pache, Angela Zhou, "Due
   Process on Hold: A Queueing Framework for Improving Access in SNAP", arXiv:2605.15165 (v1),
   https://arxiv.org/abs/2605.15165v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_15165.SteadyState
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial Derivatives of Overloaded Steady-State Performance Metrics

This module formalizes the partial derivatives of the six focal SNAP call center steady-state
performance metrics with respect to the four operational design parameters (`deltaB`, `c`, `mu`,
and `pPos`, where `muPos = mu * pPos` and `muNeg = mu * (1 - pPos)`) in the overloaded regime from:

* Andrew Daw, Chloe Pache, and Angela Zhou, *Due Process on Hold: A Queueing Framework for
  Improving Access in SNAP*, `arXiv:2605.15165v1` (`for-EAAMO.tex`, lines 1951–2222).

## Source Correspondence

* Overloaded parameter-domain sets for boundary-inclusive differentiation:
  `overloadedDeltaBSet`, `overloadedStaffingSet`, `overloadedServiceSet`, `overloadedSuccessSet`.
* Partial derivatives of the procedural denial rate (`dPDprop`, lines 1951–1985):
  `partialDeriv_proceduralDenialRate`, `partialDerivWithin_proceduralDenialRate`.
* Partial derivatives of the mean number of waiting callers (`qNumWaitprop`, lines 1988–2016):
  `partialDeriv_meanWaitingCallers`, `partialDerivWithin_meanWaitingCallers`,
  `partialDeriv_steadyQueue_sub`, `partialDerivWithin_steadyQueue_sub`.
* Partial derivatives of the mean waiting time (`dWaitprop`, lines 2019–2089):
  `partialDeriv_meanWaitingTime`, `partialDerivWithin_meanWaitingTime`.
* Partial derivatives of the average speed to answer (`dASAprop`, lines 2092–2138):
  `partialDeriv_avgSpeedToAnswer`, `partialDerivWithin_avgSpeedToAnswer`.
* Partial derivatives of endogenous congestion from redials (`dECRprop`, lines 2142–2185):
  `partialDeriv_redialCongestion`, `partialDerivWithin_redialCongestion`.
* Partial derivatives of endogenous congestion from recertifications (`dECBprop`, lines
  2189–2222): `partialDeriv_recertCongestion`, `partialDerivWithin_recertCongestion`.

Every derivative is proved directly for the general steady-state performance metrics defined in
`SteadyState.lean`, providing both interior two-sided `HasDerivAt` (under strict overload
`c < steadyQueue`) and boundary-inclusive `HasDerivWithinAt` on the overloaded parameter sets
(under `c ≤ steadyQueue`). All results are proved unconditionally under standard Lean axioms.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2605_15165

open scoped Topology

/-! ### Overloaded Operational Parameter Domains -/

/-- Positive recertification rates `deltaB'` for which the equilibrium queue is overloaded. -/
def overloadedDeltaBSet (lam c mu pPos gamma thetaA : ℝ) : Set ℝ :=
  {deltaB' : ℝ | 0 < deltaB' ∧ c ≤ steadyQueue lam c (mu * pPos) gamma deltaB' thetaA}

/-- Unfolding equation for `overloadedDeltaBSet`. -/
theorem overloadedDeltaBSet_def : overloadedDeltaBSet = fun lam c mu pPos gamma thetaA ↦
    {deltaB' : ℝ | 0 < deltaB' ∧ c ≤ steadyQueue lam c (mu * pPos) gamma deltaB' thetaA} := by rfl

/-- Membership characterization for `overloadedDeltaBSet`. -/
@[simp, grind =]
theorem mem_overloadedDeltaBSet_iff (lam c mu pPos gamma thetaA deltaB' : ℝ) :
    deltaB' ∈ overloadedDeltaBSet lam c mu pPos gamma thetaA ↔
      0 < deltaB' ∧ c ≤ steadyQueue lam c (mu * pPos) gamma deltaB' thetaA := by rfl

/-- Positive staffing levels `c'` for which the equilibrium queue is overloaded. -/
def overloadedStaffingSet (lam mu pPos gamma deltaB thetaA : ℝ) : Set ℝ :=
  {c' : ℝ | 0 < c' ∧ c' ≤ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA}

/-- Unfolding equation for `overloadedStaffingSet`. -/
theorem overloadedStaffingSet_def : overloadedStaffingSet = fun lam mu pPos gamma deltaB thetaA ↦
    {c' : ℝ | 0 < c' ∧ c' ≤ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA} := by rfl

/-- Membership characterization for `overloadedStaffingSet`. -/
@[simp, grind =]
theorem mem_overloadedStaffingSet_iff (lam mu pPos gamma deltaB thetaA c' : ℝ) :
    c' ∈ overloadedStaffingSet lam mu pPos gamma deltaB thetaA ↔
      0 < c' ∧ c' ≤ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA := by rfl

/-- Positive service rates `mu'` for which the equilibrium queue is overloaded. -/
def overloadedServiceSet (lam c pPos gamma deltaB thetaA : ℝ) : Set ℝ :=
  {mu' : ℝ | 0 < mu' ∧ c ≤ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA}

/-- Unfolding equation for `overloadedServiceSet`. -/
theorem overloadedServiceSet_def : overloadedServiceSet = fun lam c pPos gamma deltaB thetaA ↦
    {mu' : ℝ | 0 < mu' ∧ c ≤ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA} := by rfl

/-- Membership characterization for `overloadedServiceSet`. -/
@[simp, grind =]
theorem mem_overloadedServiceSet_iff (lam c pPos gamma deltaB thetaA mu' : ℝ) :
    mu' ∈ overloadedServiceSet lam c pPos gamma deltaB thetaA ↔
      0 < mu' ∧ c ≤ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA := by rfl

/-- Success shares `pPos' ∈ (0, 1]` for which the equilibrium queue is overloaded. -/
def overloadedSuccessSet (lam c mu gamma deltaB thetaA : ℝ) : Set ℝ :=
  {pPos' : ℝ | 0 < pPos' ∧ pPos' ≤ 1 ∧ c ≤ steadyQueue lam c (mu * pPos') gamma deltaB thetaA}

/-- Unfolding equation for `overloadedSuccessSet`. -/
theorem overloadedSuccessSet_def : overloadedSuccessSet = fun lam c mu gamma deltaB thetaA ↦
    {pPos' : ℝ |
      0 < pPos' ∧ pPos' ≤ 1 ∧ c ≤ steadyQueue lam c (mu * pPos') gamma deltaB thetaA} := by rfl

/-- Membership characterization for `overloadedSuccessSet`. -/
@[simp, grind =]
theorem mem_overloadedSuccessSet_iff (lam c mu gamma deltaB thetaA pPos' : ℝ) :
    pPos' ∈ overloadedSuccessSet lam c mu gamma deltaB thetaA ↔
      0 < pPos' ∧ pPos' ≤ 1 ∧ c ≤ steadyQueue lam c (mu * pPos') gamma deltaB thetaA := by rfl

/-! ### Private Neighborhood and Calculus Helpers -/

private theorem totalServiceRate_split_eq (mu pPos : ℝ) :
    totalServiceRate (mu * pPos) (mu * (1 - pPos)) = mu := by
  rw [totalServiceRate_apply]; ring

private theorem overloadedDeltaBSet_mem_nhds {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    overloadedDeltaBSet lam c mu pPos gamma thetaA ∈ 𝓝 deltaB := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hcont : ContinuousAt (fun d : ℝ ↦ gamma * c * (mu * pPos) / (gamma + d)) deltaB :=
    continuousAt_const.div (continuousAt_const.add continuousAt_id) hgb.ne'
  filter_upwards [Ioi_mem_nhds hdeltaB, (tendsto_order.mp hcont.tendsto).2 lam hlt] with d hd hdlt
  exact (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mpr
    ⟨hd, (overloaded_steadyQueue_iff_freshArrival hmp hgamma hd hthetaA).mpr hdlt.le⟩

private theorem overloadedStaffingSet_mem_nhds {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    overloadedStaffingSet lam mu pPos gamma deltaB thetaA ∈ 𝓝 c := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hcont : ContinuousAt (fun c' : ℝ ↦ gamma * c' * (mu * pPos) / (gamma + deltaB)) c :=
    ((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div
      continuousAt_const hgb.ne'
  filter_upwards [Ioi_mem_nhds hc, (tendsto_order.mp hcont.tendsto).2 lam hlt] with c' hc' hclt
  exact (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mpr
    ⟨hc', (overloaded_steadyQueue_iff_freshArrival hmp hgamma hdeltaB hthetaA).mpr hclt.le⟩

private theorem overloadedServiceSet_mem_nhds {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    overloadedServiceSet lam c pPos gamma deltaB thetaA ∈ 𝓝 mu := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hcont : ContinuousAt (fun mu' : ℝ ↦ gamma * c * (mu' * pPos) / (gamma + deltaB)) mu :=
    (continuousAt_const.mul (continuousAt_id.mul continuousAt_const)).div
      continuousAt_const hgb.ne'
  filter_upwards [Ioi_mem_nhds hmu, (tendsto_order.mp hcont.tendsto).2 lam hlt] with mu' hmu' hmult
  exact (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mpr
    ⟨hmu', (overloaded_steadyQueue_iff_freshArrival (mul_pos hmu' hpPos) hgamma hdeltaB
      hthetaA).mpr hmult.le⟩

private theorem overloadedSuccessSet_mem_nhds {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    overloadedSuccessSet lam c mu gamma deltaB thetaA ∈ 𝓝 pPos := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hlt := (overloaded_steadyQueue_lt_iff_freshArrival hmp hgamma hdeltaB hthetaA).mp hover
  have hcont : ContinuousAt (fun p' : ℝ ↦ gamma * c * (mu * p') / (gamma + deltaB)) pPos :=
    (continuousAt_const.mul (continuousAt_const.mul continuousAt_id)).div
      continuousAt_const hgb.ne'
  filter_upwards [Ioi_mem_nhds hpPos, Iio_mem_nhds hpPos1,
    (tendsto_order.mp hcont.tendsto).2 lam hlt] with p' hp0 hp1 hplt
  exact (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mpr
    ⟨hp0, hp1.le, (overloaded_steadyQueue_iff_freshArrival (mul_pos hmu hp0) hgamma hdeltaB
      hthetaA).mpr hplt.le⟩

private theorem hasDerivAt_pd_closed_deltaB (lam c mu pPos gamma deltaB : ℝ)
    (hgb : gamma + deltaB ≠ 0) :
    HasDerivAt (fun d : ℝ ↦ lam - (gamma / (gamma + d)) * (c * (mu * pPos)))
      (gamma * c * mu * pPos / (gamma + deltaB) ^ 2) deltaB := by
  have hden : HasDerivAt (fun d : ℝ ↦ gamma + d) 1 deltaB :=
    (hasDerivAt_id deltaB).const_add gamma
  have hinv := ((hden.inv hgb).const_mul gamma).mul_const (c * (mu * pPos))
  have hsub := (hasDerivAt_const deltaB lam).sub hinv
  refine (hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun d ↦ ?_)).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · field_simp [hgb]; ring

private theorem hasDerivAt_pd_closed_c (lam c mu pPos gamma deltaB : ℝ) :
    HasDerivAt (fun c' : ℝ ↦ lam - (gamma / (gamma + deltaB)) * (c' * (mu * pPos)))
      (-(gamma * mu * pPos / (gamma + deltaB))) c := by
  have hlin := (((hasDerivAt_id c).mul_const (mu * pPos)).const_mul (gamma / (gamma + deltaB)))
  exact ((hasDerivAt_const c lam).sub hlin).congr_deriv (by ring)

private theorem hasDerivAt_pd_closed_mu (lam c mu pPos gamma deltaB : ℝ) :
    HasDerivAt (fun mu' : ℝ ↦ lam - (gamma / (gamma + deltaB)) * (c * (mu' * pPos)))
      (-(gamma * c * pPos / (gamma + deltaB))) mu := by
  have hlin := ((((hasDerivAt_id mu).mul_const pPos).const_mul c).const_mul
    (gamma / (gamma + deltaB)))
  exact ((hasDerivAt_const mu lam).sub hlin).congr_deriv (by ring)

private theorem hasDerivAt_pd_closed_pPos (lam c mu pPos gamma deltaB : ℝ) :
    HasDerivAt (fun p' : ℝ ↦ lam - (gamma / (gamma + deltaB)) * (c * (mu * p')))
      (-(gamma * c * mu / (gamma + deltaB))) pPos := by
  have hlin := ((((hasDerivAt_id pPos).const_mul mu).const_mul c).const_mul
    (gamma / (gamma + deltaB)))
  exact ((hasDerivAt_const pPos lam).sub hlin).congr_deriv (by ring)

private theorem hasDerivWithinAt_wait_quotient {P A : ℝ → ℝ} {S : Set ℝ} {x dP dA thetaA theta : ℝ}
    (hP : HasDerivWithinAt P dP S x) (hA : HasDerivWithinAt A dA S x)
    (hden : A x * thetaA + theta * P x ≠ 0) :
    HasDerivWithinAt (fun y ↦ P y / (A y * thetaA + theta * P y))
      (thetaA * (A x * dP - P x * dA) / (A x * thetaA + theta * P x) ^ 2) S x := by
  have hD := (hA.mul_const thetaA).add (hP.const_mul theta)
  refine ((hP.div hD hden).congr (fun y _ ↦ ?_) ?_).congr_deriv ?_
  · simp
  · simp
  · simp only [Pi.add_apply]; field_simp [hden]; ring

/-! ### Partial Derivatives of the Procedural Denial Rate -/

/-- Boundary-inclusive partial derivative of `proceduralDenialRate` with respect to `deltaB`. -/
theorem hasDerivWithinAt_proceduralDenialRate_deltaB {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA)
      (gamma * c * mu * pPos / (gamma + deltaB) ^ 2)
      (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  refine (hasDerivAt_pd_closed_deltaB lam c mu pPos gamma deltaB hgb.ne').hasDerivWithinAt.congr
    (fun d hd ↦ ?_) (proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hover)
  rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd with ⟨hd0, hdov⟩
  exact proceduralDenialRate_of_overloaded hmp hgamma hd0 hthetaA hdov

/-- Boundary-inclusive partial derivative of `proceduralDenialRate` with respect to `c`. -/
theorem hasDerivWithinAt_proceduralDenialRate_c {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA)
      (-(gamma * mu * pPos / (gamma + deltaB)))
      (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  refine (hasDerivAt_pd_closed_c lam c mu pPos gamma deltaB).hasDerivWithinAt.congr
    (fun c' hc' ↦ ?_) (proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hover)
  rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc' with ⟨_, hcov⟩
  exact proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hcov

/-- Boundary-inclusive partial derivative of `proceduralDenialRate` with respect to `mu`. -/
theorem hasDerivWithinAt_proceduralDenialRate_mu {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
      (-(gamma * c * pPos / (gamma + deltaB)))
      (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  refine (hasDerivAt_pd_closed_mu lam c mu pPos gamma deltaB).hasDerivWithinAt.congr
    (fun mu' hmu' ↦ ?_) (proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hover)
  rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu' with ⟨hmu0, hmuov⟩
  exact proceduralDenialRate_of_overloaded (mul_pos hmu0 hpPos) hgamma hdeltaB hthetaA hmuov

/-- Boundary-inclusive partial derivative of `proceduralDenialRate` with respect to `pPos`. -/
theorem hasDerivWithinAt_proceduralDenialRate_pPos {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
      (-(gamma * c * mu / (gamma + deltaB)))
      (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  refine (hasDerivAt_pd_closed_pPos lam c mu pPos gamma deltaB).hasDerivWithinAt.congr
    (fun p' hp' ↦ ?_) (proceduralDenialRate_of_overloaded hmp hgamma hdeltaB hthetaA hover)
  rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp' with ⟨hp0, _, hpov⟩
  exact proceduralDenialRate_of_overloaded (mul_pos hmu hp0) hgamma hdeltaB hthetaA hpov

/-- Interior two-sided partial derivative of `proceduralDenialRate` with respect to `deltaB`. -/
theorem hasDerivAt_proceduralDenialRate_deltaB {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA)
      (gamma * c * mu * pPos / (gamma + deltaB) ^ 2) deltaB :=
  (hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA
    hover.le).hasDerivAt (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `proceduralDenialRate` with respect to `c`. -/
theorem hasDerivAt_proceduralDenialRate_c {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA)
      (-(gamma * mu * pPos / (gamma + deltaB))) c :=
  (hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `proceduralDenialRate` with respect to `mu`. -/
theorem hasDerivAt_proceduralDenialRate_mu {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
      (-(gamma * c * pPos / (gamma + deltaB))) mu :=
  (hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `proceduralDenialRate` with respect to `pPos`. -/
theorem hasDerivAt_proceduralDenialRate_pPos {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
      (-(gamma * c * mu / (gamma + deltaB))) pPos :=
  (hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)

/-- Boundary-inclusive partial derivatives of `proceduralDenialRate` with respect to all four
operational parameters on the overloaded regime. -/
theorem partialDerivWithin_proceduralDenialRate {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA)
        (gamma * c * mu * pPos / (gamma + deltaB) ^ 2)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA)
        (-(gamma * mu * pPos / (gamma + deltaB)))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
        (-(gamma * c * pPos / (gamma + deltaB)))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
        (-(gamma * c * mu / (gamma + deltaB)))
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA hover⟩

/-- Interior two-sided partial derivatives of `proceduralDenialRate` with respect to all four
operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_proceduralDenialRate {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ proceduralDenialRate lam c (mu * pPos) gamma d thetaA)
        (gamma * c * mu * pPos / (gamma + deltaB) ^ 2) deltaB ∧
      HasDerivAt (fun c' ↦ proceduralDenialRate lam c' (mu * pPos) gamma deltaB thetaA)
        (-(gamma * mu * pPos / (gamma + deltaB))) c ∧
      HasDerivAt (fun mu' ↦ proceduralDenialRate lam c (mu' * pPos) gamma deltaB thetaA)
        (-(gamma * c * pPos / (gamma + deltaB))) mu ∧
      HasDerivAt (fun p' ↦ proceduralDenialRate lam c (mu * p') gamma deltaB thetaA)
        (-(gamma * c * mu / (gamma + deltaB))) pPos :=
  ⟨hasDerivAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_proceduralDenialRate_c hc hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_proceduralDenialRate_pPos hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover⟩

/-! ### Partial Derivatives of Mean Waiting Callers -/

/-- Boundary-inclusive partial derivative of `meanWaitingCallers` with respect to `deltaB`. -/
theorem hasDerivWithinAt_meanWaitingCallers_deltaB {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA)
      (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2))
      (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB := by
  have h := (hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA
    hover).const_mul (1 / thetaA)
  exact (h.congr (fun _ _ ↦ meanWaitingCallers_eq_in_terms_of_pd hthetaA)
    (meanWaitingCallers_eq_in_terms_of_pd hthetaA)).congr_deriv
    (by field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne'])

/-- Boundary-inclusive partial derivative of `meanWaitingCallers` with respect to `c`. -/
theorem hasDerivWithinAt_meanWaitingCallers_c {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA)
      (-(gamma * mu * pPos / (thetaA * (gamma + deltaB))))
      (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c := by
  have h := (hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA
    hover).const_mul (1 / thetaA)
  exact (h.congr (fun _ _ ↦ meanWaitingCallers_eq_in_terms_of_pd hthetaA)
    (meanWaitingCallers_eq_in_terms_of_pd hthetaA)).congr_deriv
    (by field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne'])

/-- Boundary-inclusive partial derivative of `meanWaitingCallers` with respect to `mu`. -/
theorem hasDerivWithinAt_meanWaitingCallers_mu {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
      (-(gamma * c * pPos / (thetaA * (gamma + deltaB))))
      (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu := by
  have h := (hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA
    hover).const_mul (1 / thetaA)
  exact (h.congr (fun _ _ ↦ meanWaitingCallers_eq_in_terms_of_pd hthetaA)
    (meanWaitingCallers_eq_in_terms_of_pd hthetaA)).congr_deriv
    (by field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne'])

/-- Boundary-inclusive partial derivative of `meanWaitingCallers` with respect to `pPos`. -/
theorem hasDerivWithinAt_meanWaitingCallers_pPos {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA)
      (-(gamma * c * mu / (thetaA * (gamma + deltaB))))
      (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos := by
  have h := (hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA
    hover).const_mul (1 / thetaA)
  exact (h.congr (fun _ _ ↦ meanWaitingCallers_eq_in_terms_of_pd hthetaA)
    (meanWaitingCallers_eq_in_terms_of_pd hthetaA)).congr_deriv
    (by field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne'])

/-- Interior two-sided partial derivative of `meanWaitingCallers` with respect to `deltaB`. -/
theorem hasDerivAt_meanWaitingCallers_deltaB {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA)
      (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2)) deltaB :=
  (hasDerivWithinAt_meanWaitingCallers_deltaB hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `meanWaitingCallers` with respect to `c`. -/
theorem hasDerivAt_meanWaitingCallers_c {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA)
      (-(gamma * mu * pPos / (thetaA * (gamma + deltaB)))) c :=
  (hasDerivWithinAt_meanWaitingCallers_c hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `meanWaitingCallers` with respect to `mu`. -/
theorem hasDerivAt_meanWaitingCallers_mu {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
      (-(gamma * c * pPos / (thetaA * (gamma + deltaB)))) mu :=
  (hasDerivWithinAt_meanWaitingCallers_mu hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `meanWaitingCallers` with respect to `pPos`. -/
theorem hasDerivAt_meanWaitingCallers_pPos {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA)
      (-(gamma * c * mu / (thetaA * (gamma + deltaB)))) pPos :=
  (hasDerivWithinAt_meanWaitingCallers_pPos hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)

/-- Boundary-inclusive partial derivatives of `meanWaitingCallers` with respect to all four
operational parameters on the overloaded regime. -/
theorem partialDerivWithin_meanWaitingCallers {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA)
        (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2))
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA)
        (-(gamma * mu * pPos / (thetaA * (gamma + deltaB))))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
        (-(gamma * c * pPos / (thetaA * (gamma + deltaB))))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA)
        (-(gamma * c * mu / (thetaA * (gamma + deltaB))))
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨hasDerivWithinAt_meanWaitingCallers_deltaB hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_meanWaitingCallers_c hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_meanWaitingCallers_mu hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_meanWaitingCallers_pPos hmu hpPos hgamma hdeltaB hthetaA hover⟩

/-- Interior two-sided partial derivatives of `meanWaitingCallers` with respect to all four
operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_meanWaitingCallers {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ meanWaitingCallers lam c (mu * pPos) gamma d thetaA)
        (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2)) deltaB ∧
      HasDerivAt (fun c' ↦ meanWaitingCallers lam c' (mu * pPos) gamma deltaB thetaA)
        (-(gamma * mu * pPos / (thetaA * (gamma + deltaB)))) c ∧
      HasDerivAt (fun mu' ↦ meanWaitingCallers lam c (mu' * pPos) gamma deltaB thetaA)
        (-(gamma * c * pPos / (thetaA * (gamma + deltaB)))) mu ∧
      HasDerivAt (fun p' ↦ meanWaitingCallers lam c (mu * p') gamma deltaB thetaA)
        (-(gamma * c * mu / (thetaA * (gamma + deltaB)))) pPos :=
  ⟨hasDerivAt_meanWaitingCallers_deltaB hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_meanWaitingCallers_c hc hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_meanWaitingCallers_mu hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_meanWaitingCallers_pPos hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover⟩

/-- Boundary-inclusive partial derivatives of excess queue length `steadyQueue - c` with respect to
all four operational parameters on the overloaded regime. -/
theorem partialDerivWithin_steadyQueue_sub {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ steadyQueue lam c (mu * pPos) gamma d thetaA - c)
        (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2))
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt (fun c' ↦ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA - c')
        (-(gamma * mu * pPos / (thetaA * (gamma + deltaB))))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt (fun mu' ↦ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA - c)
        (-(gamma * c * pPos / (thetaA * (gamma + deltaB))))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt (fun p' ↦ steadyQueue lam c (mu * p') gamma deltaB thetaA - c)
        (-(gamma * c * mu / (thetaA * (gamma + deltaB))))
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨(hasDerivWithinAt_meanWaitingCallers_deltaB hmu hpPos hgamma hdeltaB hthetaA hover).congr
      (fun _ hd ↦ (meanWaitingCallers_of_overloaded
        ((mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd).2).symm)
      (meanWaitingCallers_of_overloaded hover).symm,
    (hasDerivWithinAt_meanWaitingCallers_c hmu hpPos hgamma hdeltaB hthetaA hover).congr
      (fun _ hc' ↦ (meanWaitingCallers_of_overloaded
        ((mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc').2).symm)
      (meanWaitingCallers_of_overloaded hover).symm,
    (hasDerivWithinAt_meanWaitingCallers_mu hmu hpPos hgamma hdeltaB hthetaA hover).congr
      (fun _ hmu' ↦ (meanWaitingCallers_of_overloaded
        ((mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu').2).symm)
      (meanWaitingCallers_of_overloaded hover).symm,
    (hasDerivWithinAt_meanWaitingCallers_pPos hmu hpPos hgamma hdeltaB hthetaA hover).congr
      (fun _ hp' ↦ (meanWaitingCallers_of_overloaded
        ((mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp').2.2).symm)
      (meanWaitingCallers_of_overloaded hover).symm⟩

/-- Interior two-sided partial derivatives of excess queue length `steadyQueue - c` with respect to
all four operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_steadyQueue_sub {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ steadyQueue lam c (mu * pPos) gamma d thetaA - c)
        (gamma * c * mu * pPos / (thetaA * (gamma + deltaB) ^ 2)) deltaB ∧
      HasDerivAt (fun c' ↦ steadyQueue lam c' (mu * pPos) gamma deltaB thetaA - c')
        (-(gamma * mu * pPos / (thetaA * (gamma + deltaB)))) c ∧
      HasDerivAt (fun mu' ↦ steadyQueue lam c (mu' * pPos) gamma deltaB thetaA - c)
        (-(gamma * c * pPos / (thetaA * (gamma + deltaB)))) mu ∧
      HasDerivAt (fun p' ↦ steadyQueue lam c (mu * p') gamma deltaB thetaA - c)
        (-(gamma * c * mu / (thetaA * (gamma + deltaB)))) pPos := by
  rcases partialDerivWithin_steadyQueue_sub hmu hpPos hgamma hdeltaB hthetaA hover.le with
    ⟨h1, h2, h3, h4⟩
  exact ⟨h1.hasDerivAt (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover),
    h2.hasDerivAt (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover),
    h3.hasDerivAt (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover),
    h4.hasDerivAt (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)⟩

/-! ### Partial Derivatives of Mean Waiting Time -/

private theorem wait_denom_pos {lam c mu pPos gamma deltaB thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hthetaA : 0 < thetaA)
    (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL) :
    0 < c * mu * thetaA +
      totalAbandonRate thetaA thetaS thetaL *
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA := by
  have htheta : 0 < totalAbandonRate thetaA thetaS thetaL := by
    rw [totalAbandonRate_apply]; linarith
  have hpd := proceduralDenialRate_nonneg (lam := lam) (c := c) (muPos := mu * pPos)
    (gamma := gamma) (deltaB := deltaB) hthetaA.le
  linarith [mul_pos (mul_pos hc hmu) hthetaA, mul_nonneg htheta.le hpd]

private theorem meanWaitingTime_split_of_overloaded
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL =
      proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA /
        (c * mu * thetaA +
          totalAbandonRate thetaA thetaS thetaL *
            proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA) := by
  rw [meanWaitingTime_of_overloaded (mul_pos hmu hpPos)
      (mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    totalServiceRate_split_eq]

/-- Boundary-inclusive partial derivative of `meanWaitingTime` with respect to `deltaB`. -/
theorem hasDerivWithinAt_meanWaitingTime_deltaB
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivWithinAt
      (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
        thetaA thetaS thetaL)
      (gamma * thetaA * pPos * (c * mu / ((c * mu * thetaA + theta * pd) * (gamma + deltaB))) ^ 2)
      (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB := by
  dsimp only
  have hden := wait_denom_pos (lam := lam) (pPos := pPos) (gamma := gamma) (deltaB := deltaB)
    hc hmu hthetaA hthetaS hthetaL
  have hq := hasDerivWithinAt_wait_quotient
    (hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA hover)
    (hasDerivWithinAt_const deltaB _ (c * mu)) hden.ne'
  refine (hq.congr (fun d hd ↦ ?_)
    (meanWaitingTime_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover)).congr_deriv ?_
  · rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd with ⟨hd0, hdov⟩
    exact meanWaitingTime_split_of_overloaded hmu hpPos hpPos1 hgamma hd0 hdeltaS hdeltaL
      hthetaA hdov
  · field_simp [hden.ne', (add_pos hgamma hdeltaB).ne']; ring

/-- Boundary-inclusive partial derivative of `meanWaitingTime` with respect to `c`. -/
theorem hasDerivWithinAt_meanWaitingTime_c
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivWithinAt
      (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(lam * mu * thetaA / (c * mu * thetaA + theta * pd) ^ 2))
      (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c := by
  dsimp only
  have hden := wait_denom_pos (lam := lam) (pPos := pPos) (gamma := gamma) (deltaB := deltaB)
    hc hmu hthetaA hthetaS hthetaL
  have hA : HasDerivAt (fun c' : ℝ ↦ id c' * mu) mu c :=
    ((hasDerivAt_id c).mul_const mu).congr_deriv (one_mul mu)
  have hq := hasDerivWithinAt_wait_quotient
    (hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA hover)
    hA.hasDerivWithinAt hden.ne'
  refine (hq.congr (fun c' hc' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc' with ⟨_, hcov⟩
    simpa using meanWaitingTime_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB
      hdeltaS hdeltaL hthetaA hcov
  · simpa using meanWaitingTime_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB
      hdeltaS hdeltaL hthetaA hover
  · have hpd_eq := proceduralDenialRate_of_overloaded (mul_pos hmu hpPos) hgamma hdeltaB
      hthetaA hover
    have hnum : id c * mu * -(gamma * mu * pPos / (gamma + deltaB)) -
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA * mu = -(lam * mu) := by
      simp only [id_eq]; rw [hpd_eq]; field_simp [(add_pos hgamma hdeltaB).ne']; ring
    simp only [id_eq] at hnum ⊢; rw [hnum]; ring

/-- Boundary-inclusive partial derivative of `meanWaitingTime` with respect to `mu`. -/
theorem hasDerivWithinAt_meanWaitingTime_mu
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivWithinAt
      (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(lam * c * thetaA / (c * mu * thetaA + theta * pd) ^ 2))
      (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu := by
  dsimp only
  have hden := wait_denom_pos (lam := lam) (pPos := pPos) (gamma := gamma) (deltaB := deltaB)
    hc hmu hthetaA hthetaS hthetaL
  have hA : HasDerivAt (fun mu' : ℝ ↦ c * id mu') c mu :=
    ((hasDerivAt_id mu).const_mul c).congr_deriv (mul_one c)
  have hq := hasDerivWithinAt_wait_quotient
    (hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA hover)
    hA.hasDerivWithinAt hden.ne'
  refine (hq.congr (fun mu' hmu' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu' with ⟨hmu0, hmuov⟩
    simpa using meanWaitingTime_split_of_overloaded hmu0 hpPos hpPos1 hgamma hdeltaB
      hdeltaS hdeltaL hthetaA hmuov
  · simpa using meanWaitingTime_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB
      hdeltaS hdeltaL hthetaA hover
  · have hpd_eq := proceduralDenialRate_of_overloaded (mul_pos hmu hpPos) hgamma hdeltaB
      hthetaA hover
    have hnum : c * id mu * -(gamma * c * pPos / (gamma + deltaB)) -
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA * c = -(lam * c) := by
      simp only [id_eq]; rw [hpd_eq]; field_simp [(add_pos hgamma hdeltaB).ne']; ring
    simp only [id_eq] at hnum ⊢; rw [hnum]; ring

/-- Boundary-inclusive partial derivative of `meanWaitingTime` with respect to `pPos`. -/
theorem hasDerivWithinAt_meanWaitingTime_pPos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivWithinAt
      (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma * thetaA / (gamma + deltaB)) * (c * mu / (c * mu * thetaA + theta * pd)) ^ 2)
      (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos := by
  dsimp only
  have hden := wait_denom_pos (lam := lam) (pPos := pPos) (gamma := gamma) (deltaB := deltaB)
    hc hmu hthetaA hthetaS hthetaL
  have hq := hasDerivWithinAt_wait_quotient
    (hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA hover)
    (hasDerivWithinAt_const pPos _ (c * mu)) hden.ne'
  refine (hq.congr (fun p' hp' ↦ ?_)
    (meanWaitingTime_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover)).congr_deriv ?_
  · rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp' with ⟨hp0, hp1, hpov⟩
    exact meanWaitingTime_split_of_overloaded hmu hp0 hp1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hpov
  · field_simp [hden.ne', (add_pos hgamma hdeltaB).ne']; ring

/-- Interior two-sided partial derivative of `meanWaitingTime` with respect to `deltaB`. -/
theorem hasDerivAt_meanWaitingTime_deltaB
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivAt
      (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
        thetaA thetaS thetaL)
      (gamma * thetaA * pPos * (c * mu / ((c * mu * thetaA + theta * pd) * (gamma + deltaB))) ^ 2)
      deltaB :=
  (hasDerivWithinAt_meanWaitingTime_deltaB hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover.le).hasDerivAt
    (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `meanWaitingTime` with respect to `c`. -/
theorem hasDerivAt_meanWaitingTime_c
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivAt
      (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(lam * mu * thetaA / (c * mu * thetaA + theta * pd) ^ 2)) c :=
  (hasDerivWithinAt_meanWaitingTime_c hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover.le).hasDerivAt
    (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `meanWaitingTime` with respect to `mu`. -/
theorem hasDerivAt_meanWaitingTime_mu
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivAt
      (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(lam * c * thetaA / (c * mu * thetaA + theta * pd) ^ 2)) mu :=
  (hasDerivWithinAt_meanWaitingTime_mu hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover.le).hasDerivAt
    (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `meanWaitingTime` with respect to `pPos`. -/
theorem hasDerivAt_meanWaitingTime_pPos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivAt
      (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma * thetaA / (gamma + deltaB)) * (c * mu / (c * mu * thetaA + theta * pd)) ^ 2)
      pPos :=
  (hasDerivWithinAt_meanWaitingTime_pPos hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hthetaS hthetaL hover.le).hasDerivAt
    (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)

/-- Boundary-inclusive partial derivatives of `meanWaitingTime` with respect to all four
operational parameters on the overloaded regime. -/
theorem partialDerivWithin_meanWaitingTime
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivWithinAt
        (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL)
        (gamma * thetaA * pPos * (c * mu / ((c * mu * thetaA + theta * pd) * (gamma + deltaB))) ^ 2)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt
        (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(lam * mu * thetaA / (c * mu * thetaA + theta * pd) ^ 2))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt
        (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(lam * c * thetaA / (c * mu * thetaA + theta * pd) ^ 2))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt
        (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma * thetaA / (gamma + deltaB)) * (c * mu / (c * mu * thetaA + theta * pd)) ^ 2)
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨hasDerivWithinAt_meanWaitingTime_deltaB hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    hasDerivWithinAt_meanWaitingTime_c hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    hasDerivWithinAt_meanWaitingTime_mu hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    hasDerivWithinAt_meanWaitingTime_pPos hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover⟩

/-- Interior two-sided partial derivatives of `meanWaitingTime` with respect to all four
operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_meanWaitingTime
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hthetaS : 0 ≤ thetaS) (hthetaL : 0 ≤ thetaL)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    let theta := totalAbandonRate thetaA thetaS thetaL
    HasDerivAt
        (fun d ↦ meanWaitingTime lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL)
        (gamma * thetaA * pPos * (c * mu / ((c * mu * thetaA + theta * pd) * (gamma + deltaB))) ^ 2)
        deltaB ∧
      HasDerivAt
        (fun c' ↦ meanWaitingTime lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(lam * mu * thetaA / (c * mu * thetaA + theta * pd) ^ 2)) c ∧
      HasDerivAt
        (fun mu' ↦ meanWaitingTime lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(lam * c * thetaA / (c * mu * thetaA + theta * pd) ^ 2)) mu ∧
      HasDerivAt
        (fun p' ↦ meanWaitingTime lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma * thetaA / (gamma + deltaB)) * (c * mu / (c * mu * thetaA + theta * pd)) ^ 2)
        pPos :=
  ⟨hasDerivAt_meanWaitingTime_deltaB hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    hasDerivAt_meanWaitingTime_c hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    hasDerivAt_meanWaitingTime_mu hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover,
    hasDerivAt_meanWaitingTime_pPos hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hthetaS hthetaL hover⟩

/-! ### Partial Derivatives of Average Speed to Answer -/

private theorem avgSpeedToAnswer_split_of_overloaded
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL =
      (1 / (c * mu * thetaA)) *
        proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA := by
  rw [avgSpeedToAnswer_of_overloaded (mul_pos hmu hpPos)
      (mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hover,
    totalServiceRate_split_eq]

/-- Boundary-inclusive partial derivative of `avgSpeedToAnswer` with respect to `deltaB`. -/
theorem hasDerivWithinAt_avgSpeedToAnswer_deltaB
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
      (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
        thetaA thetaS thetaL)
      (gamma * pPos / (thetaA * (gamma + deltaB) ^ 2))
      (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB := by
  have hP := (hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA
    hover).const_mul (1 / (c * mu * thetaA))
  refine (hP.congr (fun d hd ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd with ⟨hd0, hdov⟩
    exact avgSpeedToAnswer_split_of_overloaded hmu hpPos hpPos1 hgamma hd0 hdeltaS hdeltaL
      hthetaA hdov
  · exact avgSpeedToAnswer_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover
  · field_simp [hc.ne', hmu.ne', hthetaA.ne', (add_pos hgamma hdeltaB).ne']

/-- Boundary-inclusive partial derivative of `avgSpeedToAnswer` with respect to `c`. -/
theorem hasDerivWithinAt_avgSpeedToAnswer_c
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    HasDerivWithinAt
      (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma * pPos / (c * thetaA * (gamma + deltaB))) - pd / (c ^ 2 * mu * thetaA))
      (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c := by
  dsimp only
  have hD : HasDerivAt (fun c' : ℝ ↦ id c' * (mu * thetaA)) (mu * thetaA) c :=
    ((hasDerivAt_id c).mul_const (mu * thetaA)).congr_deriv (one_mul _)
  have hq := (hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA hover).div
    hD.hasDerivWithinAt (mul_ne_zero hc.ne' (mul_ne_zero hmu.ne' hthetaA.ne'))
  refine (hq.congr (fun c' hc' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc' with ⟨_, hcov⟩
    simp only [Pi.div_apply, id_eq]
    rw [avgSpeedToAnswer_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hcov]; ring
  · simp only [Pi.div_apply, id_eq]
    rw [avgSpeedToAnswer_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover]; ring
  · simp only [id_eq]; field_simp [hc.ne', hmu.ne', hthetaA.ne', (add_pos hgamma hdeltaB).ne']

/-- Boundary-inclusive partial derivative of `avgSpeedToAnswer` with respect to `mu`. -/
theorem hasDerivWithinAt_avgSpeedToAnswer_mu
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    HasDerivWithinAt
      (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma * pPos / (mu * thetaA * (gamma + deltaB))) - pd / (c * mu ^ 2 * thetaA))
      (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu := by
  dsimp only
  have hD : HasDerivAt (fun mu' : ℝ ↦ c * id mu' * thetaA) (c * thetaA) mu :=
    (((hasDerivAt_id mu).const_mul c).mul_const thetaA).congr_deriv (by ring)
  have hq := (hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA hover).div
    hD.hasDerivWithinAt (mul_ne_zero (mul_ne_zero hc.ne' hmu.ne') hthetaA.ne')
  refine (hq.congr (fun mu' hmu' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu' with ⟨hmu0, hmuov⟩
    simp only [Pi.div_apply, id_eq]
    rw [avgSpeedToAnswer_split_of_overloaded hmu0 hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hmuov]; ring
  · simp only [Pi.div_apply, id_eq]
    rw [avgSpeedToAnswer_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover]; ring
  · simp only [id_eq]; field_simp [hc.ne', hmu.ne', hthetaA.ne', (add_pos hgamma hdeltaB).ne']

/-- Boundary-inclusive partial derivative of `avgSpeedToAnswer` with respect to `pPos`. -/
theorem hasDerivWithinAt_avgSpeedToAnswer_pPos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
      (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma / (thetaA * (gamma + deltaB))))
      (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos := by
  have hP := (hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA
    hover).const_mul (1 / (c * mu * thetaA))
  refine (hP.congr (fun p' hp' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp' with ⟨hp0, hp1, hpov⟩
    exact avgSpeedToAnswer_split_of_overloaded hmu hp0 hp1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hpov
  · exact avgSpeedToAnswer_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover
  · field_simp [hc.ne', hmu.ne', hthetaA.ne', (add_pos hgamma hdeltaB).ne']

/-- Interior two-sided partial derivative of `avgSpeedToAnswer` with respect to `deltaB`. -/
theorem hasDerivAt_avgSpeedToAnswer_deltaB
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
        thetaA thetaS thetaL)
      (gamma * pPos / (thetaA * (gamma + deltaB) ^ 2)) deltaB :=
  (hasDerivWithinAt_avgSpeedToAnswer_deltaB hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `avgSpeedToAnswer` with respect to `c`. -/
theorem hasDerivAt_avgSpeedToAnswer_c
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    HasDerivAt
      (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma * pPos / (c * thetaA * (gamma + deltaB))) - pd / (c ^ 2 * mu * thetaA)) c :=
  (hasDerivWithinAt_avgSpeedToAnswer_c hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `avgSpeedToAnswer` with respect to `mu`. -/
theorem hasDerivAt_avgSpeedToAnswer_mu
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    HasDerivAt
      (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma * pPos / (mu * thetaA * (gamma + deltaB))) - pd / (c * mu ^ 2 * thetaA)) mu :=
  (hasDerivWithinAt_avgSpeedToAnswer_mu hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `avgSpeedToAnswer` with respect to `pPos`. -/
theorem hasDerivAt_avgSpeedToAnswer_pPos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-(gamma / (thetaA * (gamma + deltaB)))) pPos :=
  (hasDerivWithinAt_avgSpeedToAnswer_pPos hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)

/-- Boundary-inclusive partial derivatives of `avgSpeedToAnswer` with respect to all four
operational parameters on the overloaded regime. -/
theorem partialDerivWithin_avgSpeedToAnswer
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    HasDerivWithinAt
        (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL)
        (gamma * pPos / (thetaA * (gamma + deltaB) ^ 2))
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt
        (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma * pPos / (c * thetaA * (gamma + deltaB))) - pd / (c ^ 2 * mu * thetaA))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt
        (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma * pPos / (mu * thetaA * (gamma + deltaB))) - pd / (c * mu ^ 2 * thetaA))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt
        (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma / (thetaA * (gamma + deltaB))))
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨hasDerivWithinAt_avgSpeedToAnswer_deltaB hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivWithinAt_avgSpeedToAnswer_c hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivWithinAt_avgSpeedToAnswer_mu hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivWithinAt_avgSpeedToAnswer_pPos hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover⟩

/-- Interior two-sided partial derivatives of `avgSpeedToAnswer` with respect to all four
operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_avgSpeedToAnswer
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    let pd := proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA
    HasDerivAt
        (fun d ↦ avgSpeedToAnswer lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL)
        (gamma * pPos / (thetaA * (gamma + deltaB) ^ 2)) deltaB ∧
      HasDerivAt
        (fun c' ↦ avgSpeedToAnswer lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma * pPos / (c * thetaA * (gamma + deltaB))) - pd / (c ^ 2 * mu * thetaA)) c ∧
      HasDerivAt
        (fun mu' ↦ avgSpeedToAnswer lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma * pPos / (mu * thetaA * (gamma + deltaB))) - pd / (c * mu ^ 2 * thetaA)) mu ∧
      HasDerivAt
        (fun p' ↦ avgSpeedToAnswer lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-(gamma / (thetaA * (gamma + deltaB)))) pPos :=
  ⟨hasDerivAt_avgSpeedToAnswer_deltaB hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivAt_avgSpeedToAnswer_c hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivAt_avgSpeedToAnswer_mu hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivAt_avgSpeedToAnswer_pPos hc hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover⟩

/-! ### Partial Derivatives of Endogenous Congestion from Redials -/

private theorem redialCongestion_split_of_overloaded
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
      thetaA thetaS thetaL =
      c * (mu * (1 - pPos)) +
        ((thetaS + thetaL) / thetaA) *
          proceduralDenialRate lam c (mu * pPos) gamma deltaB thetaA :=
  redialCongestion_of_overloaded (mul_pos hmu hpPos)
    (mul_nonneg hmu.le (sub_nonneg.mpr hpPos1)) hgamma hdeltaB hdeltaS hdeltaL hthetaA hover

/-- Boundary-inclusive partial derivative of `redialCongestion` with respect to `deltaB`. -/
theorem hasDerivWithinAt_redialCongestion_deltaB
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
      (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
        thetaA thetaS thetaL)
      (gamma * c * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB) ^ 2))
      (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB := by
  have hP := (hasDerivWithinAt_const deltaB _ (c * (mu * (1 - pPos)))).add
    ((hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA
      hover).const_mul ((thetaS + thetaL) / thetaA))
  refine (hP.congr (fun d hd ↦ ?_)
    (redialCongestion_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover)).congr_deriv ?_
  · rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd with ⟨hd0, hdov⟩
    exact redialCongestion_split_of_overloaded hmu hpPos hpPos1 hgamma hd0 hdeltaS hdeltaL
      hthetaA hdov
  · field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne']; ring

/-- Boundary-inclusive partial derivative of `redialCongestion` with respect to `c`. -/
theorem hasDerivWithinAt_redialCongestion_c
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
      (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (mu * (1 - pPos) - gamma * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
      (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c := by
  have hP := ((hasDerivWithinAt_id c _).mul_const (mu * (1 - pPos))).add
    ((hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA
      hover).const_mul ((thetaS + thetaL) / thetaA))
  refine (hP.congr (fun c' hc' ↦ ?_)
    (redialCongestion_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover)).congr_deriv ?_
  · rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc' with ⟨_, hcov⟩
    exact redialCongestion_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hcov
  · field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne']; ring

/-- Boundary-inclusive partial derivative of `redialCongestion` with respect to `mu`. -/
theorem hasDerivWithinAt_redialCongestion_mu
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
      (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (c * (1 - pPos) - gamma * c * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
      (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu := by
  have hP := (((hasDerivWithinAt_id mu _).mul_const (1 - pPos)).const_mul c).add
    ((hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA
      hover).const_mul ((thetaS + thetaL) / thetaA))
  refine (hP.congr (fun mu' hmu' ↦ ?_)
    (redialCongestion_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover)).congr_deriv ?_
  · rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu' with ⟨hmu0, hmuov⟩
    exact redialCongestion_split_of_overloaded hmu0 hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hmuov
  · field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne']; ring

/-- Boundary-inclusive partial derivative of `redialCongestion` with respect to `pPos`. -/
theorem hasDerivWithinAt_redialCongestion_pPos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
      (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-c * mu - gamma * c * mu * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
      (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos := by
  have hlin : HasDerivAt (fun p' : ℝ ↦ c * (mu * ((fun _ ↦ (1 : ℝ)) p' - id p')))
      (c * (mu * (0 - 1))) pPos :=
    ((((hasDerivAt_const pPos 1).sub (hasDerivAt_id pPos)).const_mul mu).const_mul c)
  have hP := hlin.hasDerivWithinAt.add
    ((hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA
      hover).const_mul ((thetaS + thetaL) / thetaA))
  refine (hP.congr (fun p' hp' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp' with ⟨hp0, hp1, hpov⟩
    simpa using redialCongestion_split_of_overloaded hmu hp0 hp1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hpov
  · simpa using redialCongestion_split_of_overloaded hmu hpPos hpPos1 hgamma hdeltaB hdeltaS
      hdeltaL hthetaA hover
  · field_simp [hthetaA.ne', (add_pos hgamma hdeltaB).ne']; ring

/-- Interior two-sided partial derivative of `redialCongestion` with respect to `deltaB`. -/
theorem hasDerivAt_redialCongestion_deltaB
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
        thetaA thetaS thetaL)
      (gamma * c * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB) ^ 2)) deltaB :=
  (hasDerivWithinAt_redialCongestion_deltaB hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `redialCongestion` with respect to `c`. -/
theorem hasDerivAt_redialCongestion_c
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (mu * (1 - pPos) - gamma * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB))) c :=
  (hasDerivWithinAt_redialCongestion_c hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `redialCongestion` with respect to `mu`. -/
theorem hasDerivAt_redialCongestion_mu
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (c * (1 - pPos) - gamma * c * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB))) mu :=
  (hasDerivWithinAt_redialCongestion_mu hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `redialCongestion` with respect to `pPos`. -/
theorem hasDerivAt_redialCongestion_pPos
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
      (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
        thetaA thetaS thetaL)
      (-c * mu - gamma * c * mu * (thetaS + thetaL) / (thetaA * (gamma + deltaB))) pPos :=
  (hasDerivWithinAt_redialCongestion_pPos hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
    hthetaA hover.le).hasDerivAt
    (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)

/-- Boundary-inclusive partial derivatives of `redialCongestion` with respect to all four
operational parameters on the overloaded regime. -/
theorem partialDerivWithin_redialCongestion
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos ≤ 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt
        (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL)
        (gamma * c * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB) ^ 2))
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt
        (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (mu * (1 - pPos) - gamma * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt
        (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (c * (1 - pPos) - gamma * c * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt
        (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-c * mu - gamma * c * mu * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨hasDerivWithinAt_redialCongestion_deltaB hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivWithinAt_redialCongestion_c hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivWithinAt_redialCongestion_mu hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivWithinAt_redialCongestion_pPos hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover⟩

/-- Interior two-sided partial derivatives of `redialCongestion` with respect to all four
operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_redialCongestion
    {lam c mu pPos gamma deltaB deltaS deltaL thetaA thetaS thetaL : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1)
    (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB) (hdeltaS : 0 < deltaS) (hdeltaL : 0 < deltaL)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt
        (fun d ↦ redialCongestion lam c (mu * pPos) (mu * (1 - pPos)) gamma d deltaS deltaL
          thetaA thetaS thetaL)
        (gamma * c * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB) ^ 2)) deltaB ∧
      HasDerivAt
        (fun c' ↦ redialCongestion lam c' (mu * pPos) (mu * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (mu * (1 - pPos) - gamma * mu * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB))) c ∧
      HasDerivAt
        (fun mu' ↦ redialCongestion lam c (mu' * pPos) (mu' * (1 - pPos)) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (c * (1 - pPos) - gamma * c * pPos * (thetaS + thetaL) / (thetaA * (gamma + deltaB)))
        mu ∧
      HasDerivAt
        (fun p' ↦ redialCongestion lam c (mu * p') (mu * (1 - p')) gamma deltaB deltaS deltaL
          thetaA thetaS thetaL)
        (-c * mu - gamma * c * mu * (thetaS + thetaL) / (thetaA * (gamma + deltaB))) pPos :=
  ⟨hasDerivAt_redialCongestion_deltaB hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivAt_redialCongestion_c hc hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivAt_redialCongestion_mu hmu hpPos hpPos1.le hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover,
    hasDerivAt_redialCongestion_pPos hmu hpPos hpPos1 hgamma hdeltaB hdeltaS hdeltaL
      hthetaA hover⟩

/-! ### Partial Derivatives of Endogenous Congestion from Recertifications -/

/-- Boundary-inclusive partial derivative of `recertCongestion` with respect to `deltaB`. -/
theorem hasDerivWithinAt_recertCongestion_deltaB {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ recertCongestion lam c (mu * pPos) gamma d)
      (gamma * c * mu * pPos / (gamma + deltaB) ^ 2)
      (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hP := (hasDerivWithinAt_const deltaB _ (c * (mu * pPos) - lam)).add
    (hasDerivWithinAt_proceduralDenialRate_deltaB hmu hpPos hgamma hdeltaB hthetaA hover)
  refine (hP.congr (fun d hd ↦ ?_) ?_).congr_deriv (by ring)
  · rcases (mem_overloadedDeltaBSet_iff _ _ _ _ _ _ _).mp hd with ⟨hd0, hdov⟩
    exact recertCongestion_of_overloaded hmp hgamma hd0 hthetaA hdov
  · exact recertCongestion_of_overloaded hmp hgamma hdeltaB hthetaA hover

/-- Boundary-inclusive partial derivative of `recertCongestion` with respect to `c`. -/
theorem hasDerivWithinAt_recertCongestion_c {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB)
      (deltaB * mu * pPos / (gamma + deltaB))
      (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hP := (((hasDerivWithinAt_id c _).mul_const (mu * pPos)).sub
    (hasDerivWithinAt_const c _ lam)).add
    (hasDerivWithinAt_proceduralDenialRate_c hmu hpPos hgamma hdeltaB hthetaA hover)
  refine (hP.congr (fun c' hc' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedStaffingSet_iff _ _ _ _ _ _ _).mp hc' with ⟨_, hcov⟩
    exact recertCongestion_of_overloaded hmp hgamma hdeltaB hthetaA hcov
  · exact recertCongestion_of_overloaded hmp hgamma hdeltaB hthetaA hover
  · field_simp [hgb.ne']; ring

/-- Boundary-inclusive partial derivative of `recertCongestion` with respect to `mu`. -/
theorem hasDerivWithinAt_recertCongestion_mu {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB)
      (deltaB * c * pPos / (gamma + deltaB))
      (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hP := ((((hasDerivWithinAt_id mu _).mul_const pPos).const_mul c).sub
    (hasDerivWithinAt_const mu _ lam)).add
    (hasDerivWithinAt_proceduralDenialRate_mu hmu hpPos hgamma hdeltaB hthetaA hover)
  refine (hP.congr (fun mu' hmu' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedServiceSet_iff _ _ _ _ _ _ _).mp hmu' with ⟨hmu0, hmuov⟩
    exact recertCongestion_of_overloaded (mul_pos hmu0 hpPos) hgamma hdeltaB hthetaA hmuov
  · exact recertCongestion_of_overloaded hmp hgamma hdeltaB hthetaA hover
  · field_simp [hgb.ne']; ring

/-- Boundary-inclusive partial derivative of `recertCongestion` with respect to `pPos`. -/
theorem hasDerivWithinAt_recertCongestion_pPos {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB)
      (deltaB * c * mu / (gamma + deltaB))
      (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos := by
  have hmp : 0 < mu * pPos := mul_pos hmu hpPos
  have hgb : 0 < gamma + deltaB := add_pos hgamma hdeltaB
  have hP := ((((hasDerivWithinAt_id pPos _).const_mul mu).const_mul c).sub
    (hasDerivWithinAt_const pPos _ lam)).add
    (hasDerivWithinAt_proceduralDenialRate_pPos hmu hpPos hgamma hdeltaB hthetaA hover)
  refine (hP.congr (fun p' hp' ↦ ?_) ?_).congr_deriv ?_
  · rcases (mem_overloadedSuccessSet_iff _ _ _ _ _ _ _).mp hp' with ⟨hp0, _, hpov⟩
    exact recertCongestion_of_overloaded (mul_pos hmu hp0) hgamma hdeltaB hthetaA hpov
  · exact recertCongestion_of_overloaded hmp hgamma hdeltaB hthetaA hover
  · field_simp [hgb.ne']; ring

/-- Interior two-sided partial derivative of `recertCongestion` with respect to `deltaB`. -/
theorem hasDerivAt_recertCongestion_deltaB {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ recertCongestion lam c (mu * pPos) gamma d)
      (gamma * c * mu * pPos / (gamma + deltaB) ^ 2) deltaB :=
  (hasDerivWithinAt_recertCongestion_deltaB hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedDeltaBSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `recertCongestion` with respect to `c`. -/
theorem hasDerivAt_recertCongestion_c {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB)
      (deltaB * mu * pPos / (gamma + deltaB)) c :=
  (hasDerivWithinAt_recertCongestion_c hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedStaffingSet_mem_nhds hc hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `recertCongestion` with respect to `mu`. -/
theorem hasDerivAt_recertCongestion_mu {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB)
      (deltaB * c * pPos / (gamma + deltaB)) mu :=
  (hasDerivWithinAt_recertCongestion_mu hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedServiceSet_mem_nhds hmu hpPos hgamma hdeltaB hthetaA hover)

/-- Interior two-sided partial derivative of `recertCongestion` with respect to `pPos`. -/
theorem hasDerivAt_recertCongestion_pPos {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB)
      (deltaB * c * mu / (gamma + deltaB)) pPos :=
  (hasDerivWithinAt_recertCongestion_pPos hmu hpPos hgamma hdeltaB hthetaA hover.le).hasDerivAt
    (overloadedSuccessSet_mem_nhds hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover)

/-- Boundary-inclusive partial derivatives of `recertCongestion` with respect to all four
operational parameters on the overloaded regime. -/
theorem partialDerivWithin_recertCongestion {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hmu : 0 < mu) (hpPos : 0 < pPos) (hgamma : 0 < gamma) (hdeltaB : 0 < deltaB)
    (hthetaA : 0 < thetaA) (hover : c ≤ steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivWithinAt (fun d ↦ recertCongestion lam c (mu * pPos) gamma d)
        (gamma * c * mu * pPos / (gamma + deltaB) ^ 2)
        (overloadedDeltaBSet lam c mu pPos gamma thetaA) deltaB ∧
      HasDerivWithinAt (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB)
        (deltaB * mu * pPos / (gamma + deltaB))
        (overloadedStaffingSet lam mu pPos gamma deltaB thetaA) c ∧
      HasDerivWithinAt (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB)
        (deltaB * c * pPos / (gamma + deltaB))
        (overloadedServiceSet lam c pPos gamma deltaB thetaA) mu ∧
      HasDerivWithinAt (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB)
        (deltaB * c * mu / (gamma + deltaB))
        (overloadedSuccessSet lam c mu gamma deltaB thetaA) pPos :=
  ⟨hasDerivWithinAt_recertCongestion_deltaB hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_recertCongestion_c hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_recertCongestion_mu hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivWithinAt_recertCongestion_pPos hmu hpPos hgamma hdeltaB hthetaA hover⟩

/-- Interior two-sided partial derivatives of `recertCongestion` with respect to all four
operational parameters in the strictly overloaded regime. -/
theorem partialDeriv_recertCongestion {lam c mu pPos gamma deltaB thetaA : ℝ}
    (hc : 0 < c) (hmu : 0 < mu) (hpPos : 0 < pPos) (hpPos1 : pPos < 1) (hgamma : 0 < gamma)
    (hdeltaB : 0 < deltaB) (hthetaA : 0 < thetaA)
    (hover : c < steadyQueue lam c (mu * pPos) gamma deltaB thetaA) :
    HasDerivAt (fun d ↦ recertCongestion lam c (mu * pPos) gamma d)
        (gamma * c * mu * pPos / (gamma + deltaB) ^ 2) deltaB ∧
      HasDerivAt (fun c' ↦ recertCongestion lam c' (mu * pPos) gamma deltaB)
        (deltaB * mu * pPos / (gamma + deltaB)) c ∧
      HasDerivAt (fun mu' ↦ recertCongestion lam c (mu' * pPos) gamma deltaB)
        (deltaB * c * pPos / (gamma + deltaB)) mu ∧
      HasDerivAt (fun p' ↦ recertCongestion lam c (mu * p') gamma deltaB)
        (deltaB * c * mu / (gamma + deltaB)) pPos :=
  ⟨hasDerivAt_recertCongestion_deltaB hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_recertCongestion_c hc hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_recertCongestion_mu hmu hpPos hgamma hdeltaB hthetaA hover,
    hasDerivAt_recertCongestion_pPos hmu hpPos hpPos1 hgamma hdeltaB hthetaA hover⟩

end Papers.arxiv_2605_15165
