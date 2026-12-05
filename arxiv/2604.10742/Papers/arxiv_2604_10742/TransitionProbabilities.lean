module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Minyu Feng, Yuhan Li, and Jürgen Kurths, "Epidemic Transmission Modelling on the Birth-death
Evolving Network with Indirect Contacts", arXiv:2604.10742 (v1),
https://arxiv.org/abs/2604.10742, DOI: https://doi.org/10.1016/j.apm.2026.116905. Original paper
copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2604_10742.Defs
public import Papers.arxiv_2604_10742.EvolvingNetwork

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Markovian Queueing Network and Transition Probabilities of Epidemic States

This module formalizes the finite-time entry and exit probabilities, Lemma 1,
and Theorem 1 for the three-server SIRS Markovian queueing network from
Section 2.3 of Minyu Feng, Yuhan Li, and Jürgen Kurths, *Epidemic Transmission Modelling on the
Birth-death Evolving Network with Indirect Contacts* (`arXiv:2604.10742v1`).

## Main declarations

- `Papers.arxiv_2604_10742.combinedEntryProb`, `Papers.arxiv_2604_10742.expExitProb`:
  finite-time entry and exit probabilities linked to `ProbabilityTheory.poissonMeasure` and
  `ProbabilityTheory.expMeasure`, with `[0, 1]` probability bounds.
- `Papers.arxiv_2604_10742.probSIn`, `Papers.arxiv_2604_10742.probIIn`,
  `Papers.arxiv_2604_10742.probRIn`, `Papers.arxiv_2604_10742.probSOut`,
  `Papers.arxiv_2604_10742.probIOut`, `Papers.arxiv_2604_10742.probROut`: compartment entry
  and exit probabilities during `Δt` (Equations 7–12).
- `Papers.arxiv_2604_10742.geom_sum_probSOut`, `Papers.arxiv_2604_10742.geom_sum_probIOut`,
  `Papers.arxiv_2604_10742.geom_sum_probROut`: telescoping geometric-sum identities for exit
  probabilities (Equations 8, 10, 12).
- `Papers.arxiv_2604_10742.lemma1_entry_exit_asymptotics`: Lemma 1 (`\label{lm:1}`, Equations
  5–6).
- `Papers.arxiv_2604_10742.counterexample_lemma1_proof_positive_exp_entry`,
  `Papers.arxiv_2604_10742.counterexample_lemma1_proof_positive_exp_exit`: compiling
  counterexamples documenting the positive-exponent sign slips printed in the intermediate proof
  Equations (8)–(12) of `arXiv:2604.10742v1` (logged in `README.md#formalization-notes`).
- `Papers.arxiv_2604_10742.probSTransition`, `Papers.arxiv_2604_10742.probITransition`,
  `Papers.arxiv_2604_10742.probRTransition`,
  `Papers.arxiv_2604_10742.thm1_susceptible_transition_asymptotics`,
  `Papers.arxiv_2604_10742.thm1_infected_transition_asymptotics`,
  `Papers.arxiv_2604_10742.thm1_recovered_transition_asymptotics`,
  `Papers.arxiv_2604_10742.thm1_population_transition_asymptotics`: Theorem 1 (`\label{th:1}`,
  Equations 13–21).

## Source correspondence

- `main_revised-2round.tex` (`arXiv:2604.10742v1`):
  - Section 2.3, Lemma 1 (`\label{lm:1}`, lines 276–350, Equations 5–12):
    `probSIn`, `probIIn`, `probRIn`, `probSOut`, `probIOut`, `probROut`,
    `lemma1_entry_exit_asymptotics`.
  - Section 2.3, Theorem 1 (`\label{th:1}`, lines 378–510, Equations 13–21):
    `probSTransition`, `probITransition`, `probRTransition`,
    `thm1_population_transition_asymptotics`.
-/

public section

namespace Papers.arxiv_2604_10742

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped NNReal

/-! ### 1. General Entry/Exit Probability Primitives and Probability Bounds -/

/-- Total-probability entry formula combining an external Poisson single-arrival probability
`r_ext Δt e^{-r_ext Δt}` with an internal exponential transition probability `1 - e^{-r_int Δt}`
during `Δt` (Equations 7, 9, 11 in the proof of Lemma 1). -/
noncomputable def combinedEntryProb (rInt rExt dt : ℝ) : ℝ :=
  rExt * dt * Real.exp (-rExt * dt) * Real.exp (-rInt * dt) +
    (1 - rExt * dt * Real.exp (-rExt * dt)) * (1 - Real.exp (-rInt * dt))

lemma combinedEntryProb_def (rInt rExt dt : ℝ) :
    combinedEntryProb rInt rExt dt =
      rExt * dt * Real.exp (-rExt * dt) * Real.exp (-rInt * dt) +
        (1 - rExt * dt * Real.exp (-rExt * dt)) * (1 - Real.exp (-rInt * dt)) := by rfl

/-- Cumulative exponential service/departure exit probability `1 - e^{-r_out Δt}` during `Δt`
(Equations 8, 10, 12 in the proof of Lemma 1). -/
noncomputable def expExitProb (rOut dt : ℝ) : ℝ :=
  1 - Real.exp (-rOut * dt)

lemma expExitProb_def (rOut dt : ℝ) :
    expExitProb rOut dt = 1 - Real.exp (-rOut * dt) := by rfl

/-- Bridge to Mathlib's `ProbabilityTheory.expMeasure`: for `rOut > 0` and `dt ≥ 0`,
`expExitProb rOut dt` equals `cdf (expMeasure rOut) dt`. -/
theorem expExitProb_eq_cdf_expMeasure {rOut dt : ℝ} (hr : 0 < rOut) (hdt : 0 ≤ dt) :
    expExitProb rOut dt = cdf (expMeasure rOut) dt := by
  rw [expExitProb_def, lifespanCdf_eq_piecewise hr dt, ite_eq_left hdt]

/-- Bridge to Mathlib's `ProbabilityTheory.poissonMeasure` and `ProbabilityTheory.expMeasure`:
for `rInt > 0`, `rExt ≥ 0`, and `dt ≥ 0`, `combinedEntryProb rInt rExt dt` is the exact
law-of-total-probability combination of `(poissonMeasure (rExt * dt)).real {1}` and
`cdf (expMeasure rInt) dt`. -/
theorem combinedEntryProb_eq_poissonMeasure_expMeasure {rInt : ℝ} (hrInt : 0 < rInt)
    (rExt dt : ℝ≥0) :
    combinedEntryProb rInt (rExt : ℝ) (dt : ℝ) =
      (poissonMeasure (rExt * dt)).real {1} * (1 - cdf (expMeasure rInt) (dt : ℝ)) +
        (1 - (poissonMeasure (rExt * dt)).real {1}) * cdf (expMeasure rInt) (dt : ℝ) := by
  rw [combinedEntryProb_def, poissonIncrementProb_one,
    lifespanCdf_eq_piecewise hrInt (dt : ℝ), ite_eq_left dt.coe_nonneg]
  ring

@[simp]
lemma combinedEntryProb_zero (rInt rExt : ℝ) :
    combinedEntryProb rInt rExt 0 = 0 := by
  simp [combinedEntryProb_def]

@[simp]
lemma expExitProb_zero (rOut : ℝ) :
    expExitProb rOut 0 = 0 := by
  simp [expExitProb_def]

/-- For non-negative `rOut` and `dt`, `expExitProb rOut dt` is a valid probability in `[0, 1]`. -/
theorem expExitProb_mem_Icc {rOut dt : ℝ} (hr : 0 ≤ rOut) (hdt : 0 ≤ dt) :
    0 ≤ expExitProb rOut dt ∧ expExitProb rOut dt ≤ 1 := by
  rw [expExitProb_def]
  have hle : Real.exp (-rOut * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpos : 0 < Real.exp (-rOut * dt) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- For non-negative `rInt`, `rExt`, and `dt`, `combinedEntryProb rInt rExt dt` is a valid
probability in `[0, 1]`. -/
theorem combinedEntryProb_mem_Icc {rInt rExt dt : ℝ}
    (hrInt : 0 ≤ rInt) (hrExt : 0 ≤ rExt) (hdt : 0 ≤ dt) :
    0 ≤ combinedEntryProb rInt rExt dt ∧ combinedEntryProb rInt rExt dt ≤ 1 := by
  rw [combinedEntryProb_def]
  have hx : 0 ≤ rExt * dt := mul_nonneg hrExt hdt
  have hexp_ge : rExt * dt + 1 ≤ Real.exp (rExt * dt) := Real.add_one_le_exp (rExt * dt)
  have hp1_le : rExt * dt * Real.exp (-rExt * dt) ≤ 1 := by
    have hmul : rExt * dt * Real.exp (-rExt * dt) ≤
        Real.exp (rExt * dt) * Real.exp (-rExt * dt) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have hprod : Real.exp (rExt * dt) * Real.exp (-rExt * dt) = 1 := by
      rw [← Real.exp_add]
      simp
    linarith
  have hp1_nn : 0 ≤ rExt * dt * Real.exp (-rExt * dt) :=
    mul_nonneg hx (Real.exp_pos _).le
  have hq_nn : 0 ≤ Real.exp (-rInt * dt) := (Real.exp_pos _).le
  have hq_le : Real.exp (-rInt * dt) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  constructor
  · nlinarith
  · nlinarith

/-- The geometric series `∑_{m=0}^{N-1} (e^{-r₁ Δt} e^{-r₂ Δt})^m (1 - e^{-r₁ Δt} e^{-r₂ Δt})`
telescopes to the cumulative exit probability `1 - e^{-N (r₁ + r₂) Δt}` (Equations 8, 10, 12). -/
theorem geom_sum_expExitProb (N : ℕ) (r₁ r₂ dt : ℝ) :
    (∑ m ∈ range N,
      (Real.exp (-r₁ * dt) * Real.exp (-r₂ * dt)) ^ m *
        (1 - Real.exp (-r₁ * dt) * Real.exp (-r₂ * dt))) =
      expExitProb ((N : ℝ) * (r₁ + r₂)) dt := by
  set q : ℝ := Real.exp (-r₁ * dt) * Real.exp (-r₂ * dt)
  have hsum : (∑ m ∈ range N, q ^ m * (1 - q)) = 1 - q ^ N := by
    rw [← sum_mul, geom_sum_mul_neg]
  rw [hsum, expExitProb_def]
  congr 1
  have hq : q = Real.exp (-(r₁ + r₂) * dt) := by
    dsimp [q]
    rw [← Real.exp_add]
    ring_nf
  rw [hq, ← Real.exp_nat_mul]
  ring_nf

private lemma hasDerivAt_of_eq {f g : ℝ → ℝ} {d₁ d₂ x : ℝ}
    (h : HasDerivAt f d₁ x) (hf : f = g) (hd : d₁ = d₂) :
    HasDerivAt g d₂ x := by
  subst hf hd
  exact h

private lemma hasDerivAt_neg_mul_zero (r : ℝ) :
    HasDerivAt (fun dt : ℝ ↦ -r * dt) (-r) 0 := by
  simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-r)

private lemma hasDerivAt_exp_neg_mul_zero (r : ℝ) :
    HasDerivAt (fun dt : ℝ ↦ Real.exp (-r * dt)) (-r) 0 := by
  have h := (hasDerivAt_neg_mul_zero r).exp
  simpa using h

private lemma hasDerivAt_poissonOne_zero (r : ℝ) :
    HasDerivAt (fun dt : ℝ ↦ r * dt * Real.exp (-r * dt)) r 0 := by
  have h1 : HasDerivAt (fun dt : ℝ ↦ r * dt) r 0 :=
    hasDerivAt_of_eq ((hasDerivAt_id (0 : ℝ)).const_mul r) (by ext dt; rfl) (mul_one r)
  exact hasDerivAt_of_eq (h1.mul (hasDerivAt_exp_neg_mul_zero r)) (by ext dt; rfl) (by simp)

/-- Derivative of `combinedEntryProb rInt rExt` at `Δt = 0` is `rInt + rExt`. -/
theorem hasDerivAt_combinedEntryProb_zero (rInt rExt : ℝ) :
    HasDerivAt (combinedEntryProb rInt rExt) (rInt + rExt) 0 := by
  have ha := hasDerivAt_poissonOne_zero rExt
  have hb := hasDerivAt_exp_neg_mul_zero rInt
  have h1 := ha.mul hb
  have h2 := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ha).mul
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hb)
  exact hasDerivAt_of_eq (h1.add h2) (by ext dt; exact (combinedEntryProb_def _ _ _).symm)
    (by simp; ring)

/-- First-order Taylor expansion of `combinedEntryProb`:
`combinedEntryProb rInt rExt Δt = (rInt + rExt) Δt + o(Δt)` as `Δt → 0`. -/
theorem combinedEntryProb_sub_isLittleO (rInt rExt : ℝ) :
    (fun dt ↦ combinedEntryProb rInt rExt dt - (rInt + rExt) * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  have h := (hasDerivAt_combinedEntryProb_zero rInt rExt).isLittleO
  simpa [combinedEntryProb_zero, mul_comm] using h

/-- Derivative of `expExitProb rOut` at `Δt = 0` is `rOut`. -/
theorem hasDerivAt_expExitProb_zero (rOut : ℝ) :
    HasDerivAt (expExitProb rOut) rOut 0 :=
  hasDerivAt_of_eq
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_exp_neg_mul_zero rOut))
    (by ext dt; exact (expExitProb_def _ _).symm) (by ring)

/-- First-order Taylor expansion of `expExitProb`:
`expExitProb rOut Δt = rOut Δt + o(Δt)` as `Δt → 0`. -/
theorem expExitProb_sub_isLittleO (rOut : ℝ) :
    (fun dt ↦ expExitProb rOut dt - rOut * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  have h := (hasDerivAt_expExitProb_zero rOut).isLittleO
  simpa [expExitProb_zero, mul_comm] using h

/-! ### 2. Lemma 1: Entry and Exit Probabilities of States `S`, `I`, and `R` -/

/-- Finite-time probability `P_{S,in}(Δt)` that a new individual enters state `S` during `Δt`
(Equation 7). -/
noncomputable def probSIn (p : SIRSQueueRates) (R dt : ℝ) : ℝ :=
  combinedEntryProb (R * p.alpha) (p.piSIn * p.lam) dt

lemma probSIn_def (p : SIRSQueueRates) (R dt : ℝ) :
    probSIn p R dt = combinedEntryProb (R * p.alpha) (p.piSIn * p.lam) dt := by rfl

/-- Finite-time probability `P_{I,in}(Δt)` that a new individual enters state `I` during `Δt`
(Equation 9, with standard survival probability `e^{-S I β k Δt}`). -/
noncomputable def probIIn (p : SIRSQueueRates) (S I k dt : ℝ) : ℝ :=
  combinedEntryProb (S * I * p.beta * k) (p.piIIn * p.lam) dt

lemma probIIn_def (p : SIRSQueueRates) (S I k dt : ℝ) :
    probIIn p S I k dt = combinedEntryProb (S * I * p.beta * k) (p.piIIn * p.lam) dt := by rfl

/-- Finite-time probability `P_{R,in}(Δt)` that a new individual enters state `R` during `Δt`
(Equation 11, with standard survival probability `e^{-I γ Δt}`). -/
noncomputable def probRIn (p : SIRSQueueRates) (I dt : ℝ) : ℝ :=
  combinedEntryProb (I * p.gamma) (p.piRIn * p.lam) dt

lemma probRIn_def (p : SIRSQueueRates) (I dt : ℝ) :
    probRIn p I dt = combinedEntryProb (I * p.gamma) (p.piRIn * p.lam) dt := by rfl

/-- Finite-time probability `P_{S,out}(Δt)` that an individual leaves state `S` during `Δt`
(Equation 8, with standard survival probability `e^{-π_S^{out} μ Δt}`). -/
noncomputable def probSOut (p : SIRSQueueRates) (S I k dt : ℝ) : ℝ :=
  expExitProb (rateSOut p S I k) dt

lemma probSOut_def (p : SIRSQueueRates) (S I k dt : ℝ) :
    probSOut p S I k dt = expExitProb (rateSOut p S I k) dt := by rfl

/-- Finite-time probability `P_{I,out}(Δt)` that an individual leaves state `I` during `Δt`
(Equation 10, with standard survival probability `e^{-π_I^{out} μ Δt}`). -/
noncomputable def probIOut (p : SIRSQueueRates) (I dt : ℝ) : ℝ :=
  expExitProb (rateIOut p I) dt

lemma probIOut_def (p : SIRSQueueRates) (I dt : ℝ) :
    probIOut p I dt = expExitProb (rateIOut p I) dt := by rfl

/-- Finite-time probability `P_{R,out}(Δt)` that an individual leaves state `R` during `Δt`
(Equation 12, with standard survival probability `e^{-π_R^{out} μ Δt}`). -/
noncomputable def probROut (p : SIRSQueueRates) (R dt : ℝ) : ℝ :=
  expExitProb (rateROut p R) dt

lemma probROut_def (p : SIRSQueueRates) (R dt : ℝ) :
    probROut p R dt = expExitProb (rateROut p R) dt := by rfl

/-- Geometric-sum representation of `P_{S,out}(Δt)` for an integer susceptible population `S : ℕ`
(Equation 8). -/
theorem geom_sum_probSOut (p : SIRSQueueRates) (S : ℕ) (I k dt : ℝ) :
    (∑ m ∈ range S,
      (Real.exp (-(I * p.beta * k) * dt) * Real.exp (-(p.piSOut * p.mu) * dt)) ^ m *
        (1 - Real.exp (-(I * p.beta * k) * dt) * Real.exp (-(p.piSOut * p.mu) * dt))) =
      probSOut p (S : ℝ) I k dt := by
  rw [probSOut_def, rateSOut_def]
  exact geom_sum_expExitProb S (I * p.beta * k) (p.piSOut * p.mu) dt

/-- Geometric-sum representation of `P_{I,out}(Δt)` for an integer infected population `I : ℕ`
(Equation 10). -/
theorem geom_sum_probIOut (p : SIRSQueueRates) (I : ℕ) (dt : ℝ) :
    (∑ m ∈ range I,
      (Real.exp (-p.gamma * dt) * Real.exp (-(p.piIOut * p.mu) * dt)) ^ m *
        (1 - Real.exp (-p.gamma * dt) * Real.exp (-(p.piIOut * p.mu) * dt))) =
      probIOut p (I : ℝ) dt := by
  rw [probIOut_def, rateIOut_def]
  exact geom_sum_expExitProb I p.gamma (p.piIOut * p.mu) dt

/-- Geometric-sum representation of `P_{R,out}(Δt)` for an integer recovered population `R : ℕ`
(Equation 12). -/
theorem geom_sum_probROut (p : SIRSQueueRates) (R : ℕ) (dt : ℝ) :
    (∑ m ∈ range R,
      (Real.exp (-p.alpha * dt) * Real.exp (-(p.piROut * p.mu) * dt)) ^ m *
        (1 - Real.exp (-p.alpha * dt) * Real.exp (-(p.piROut * p.mu) * dt))) =
      probROut p (R : ℝ) dt := by
  rw [probROut_def, rateROut_def]
  exact geom_sum_expExitProb R p.alpha (p.piROut * p.mu) dt

/-- Lemma 1 (`P_{S,in}`): `P_{S,in}(Δt) = [R(t) α + π_S^{in} λ] Δt + o(Δt)` as `Δt → 0`. -/
theorem probSIn_sub_isLittleO (p : SIRSQueueRates) (R : ℝ) :
    (fun dt ↦ probSIn p R dt - rateSIn p R * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  simpa [probSIn_def, rateSIn_def] using
    combinedEntryProb_sub_isLittleO (R * p.alpha) (p.piSIn * p.lam)

/-- Lemma 1 (`P_{I,in}`): `P_{I,in}(Δt) = [S(t) I(t) β k(t) + π_I^{in} λ] Δt + o(Δt)` as
`Δt → 0`. -/
theorem probIIn_sub_isLittleO (p : SIRSQueueRates) (S I k : ℝ) :
    (fun dt ↦ probIIn p S I k dt - rateIIn p S I k * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  simpa [probIIn_def, rateIIn_def] using
    combinedEntryProb_sub_isLittleO (S * I * p.beta * k) (p.piIIn * p.lam)

/-- Lemma 1 (`P_{R,in}`): `P_{R,in}(Δt) = [I(t) γ + π_R^{in} λ] Δt + o(Δt)` as `Δt → 0`. -/
theorem probRIn_sub_isLittleO (p : SIRSQueueRates) (I : ℝ) :
    (fun dt ↦ probRIn p I dt - rateRIn p I * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  simpa [probRIn_def, rateRIn_def] using
    combinedEntryProb_sub_isLittleO (I * p.gamma) (p.piRIn * p.lam)

/-- Lemma 1 (`P_{S,out}`): `P_{S,out}(Δt) = S(t) [I(t) β k(t) + π_S^{out} μ] Δt + o(Δt)` as
`Δt → 0`. -/
theorem probSOut_sub_isLittleO (p : SIRSQueueRates) (S I k : ℝ) :
    (fun dt ↦ probSOut p S I k dt - rateSOut p S I k * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  simpa [probSOut_def] using expExitProb_sub_isLittleO (rateSOut p S I k)

/-- Lemma 1 (`P_{I,out}`): `P_{I,out}(Δt) = I(t) [γ + π_I^{out} μ] Δt + o(Δt)` as `Δt → 0`. -/
theorem probIOut_sub_isLittleO (p : SIRSQueueRates) (I : ℝ) :
    (fun dt ↦ probIOut p I dt - rateIOut p I * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  simpa [probIOut_def] using expExitProb_sub_isLittleO (rateIOut p I)

/-- Lemma 1 (`P_{R,out}`): `P_{R,out}(Δt) = R(t) (α + π_R^{out} μ) Δt + o(Δt)` as `Δt → 0`. -/
theorem probROut_sub_isLittleO (p : SIRSQueueRates) (R : ℝ) :
    (fun dt ↦ probROut p R dt - rateROut p R * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  simpa [probROut_def] using expExitProb_sub_isLittleO (rateROut p R)

/-- Lemma 1 (`\label{lm:1}`, Equations 5 and 6): joint first-order asymptotic expansion of the six
entry and exit probabilities `P_{S,in}, P_{I,in}, P_{R,in}, P_{S,out}, P_{I,out}, P_{R,out}` as
`Δt → 0`. -/
theorem lemma1_entry_exit_asymptotics (p : SIRSQueueRates) (S I R k : ℝ) :
    ((fun dt ↦ probSIn p R dt - (R * p.alpha + p.piSIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probIIn p S I k dt - (S * I * p.beta * k + p.piIIn * p.lam) * dt)
      =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probRIn p I dt - (I * p.gamma + p.piRIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probSOut p S I k dt - S * (I * p.beta * k + p.piSOut * p.mu) * dt)
      =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probIOut p I dt - I * (p.gamma + p.piIOut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probROut p R dt - R * (p.alpha + p.piROut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [rateSIn_def] using probSIn_sub_isLittleO p R
  · simpa [rateIIn_def] using probIIn_sub_isLittleO p S I k
  · simpa [rateRIn_def] using probRIn_sub_isLittleO p I
  · simpa [rateSOut_def] using probSOut_sub_isLittleO p S I k
  · simpa [rateIOut_def] using probIOut_sub_isLittleO p I
  · simpa [rateROut_def] using probROut_sub_isLittleO p R

/-! ### 3. Counterexamples to the Positive-Exponent Sign Slips in Lemma 1's Proof
(README.md#formalization-notes) -/

/-- Counterexample for Equations (9) and (11) in the proof of Lemma 1 (`arXiv:2604.10742v1`,
lines 319–325 and 338–340): with the printed positive exponent `e^{+rInt Δt}` instead of
`e^{-rInt Δt}`, the derivative at `Δt = 0` is `rExt - rInt` rather than `rInt + rExt`, so the
printed intermediate formula cannot satisfy Lemma 1's `(rInt + rExt) Δt + o(Δt)` asymptotic
whenever `rInt ≠ 0`. -/
theorem counterexample_lemma1_proof_positive_exp_entry {rInt rExt : ℝ} (hr : rInt ≠ 0) :
    ¬ ((fun dt : ℝ ↦
        (rExt * dt * Real.exp (-rExt * dt) * Real.exp (rInt * dt) +
          (1 - rExt * dt * Real.exp (-rExt * dt)) * (1 - Real.exp (rInt * dt))) -
          (rInt + rExt) * dt) =o[𝓝 0] (fun dt ↦ dt)) := by
  intro ho
  have hEq :
      (fun dt : ℝ ↦
        (rExt * dt * Real.exp (-rExt * dt) * Real.exp (rInt * dt) +
          (1 - rExt * dt * Real.exp (-rExt * dt)) * (1 - Real.exp (rInt * dt))) -
          (rInt + rExt) * dt) =
      (fun dt : ℝ ↦ combinedEntryProb (-rInt) rExt dt - (rInt + rExt) * dt) := by
    ext dt
    simp [combinedEntryProb_def]
  have hd1 : HasDerivAt (combinedEntryProb (-rInt) rExt) (-rInt + rExt) 0 :=
    hasDerivAt_combinedEntryProb_zero (-rInt) rExt
  have hd2 : HasDerivAt (combinedEntryProb (-rInt) rExt) (rInt + rExt) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have h0 : combinedEntryProb (-rInt) rExt 0 = 0 := combinedEntryProb_zero (-rInt) rExt
    rw [hEq] at ho
    simpa [h0, mul_comm] using ho
  have heq : -rInt + rExt = rInt + rExt := hd1.unique hd2
  exact hr (by linarith)

/-- Counterexample for Equations (8), (10), and (12) in the proof of Lemma 1 (`arXiv:2604.10742v1`,
lines 313–315, 330–331, 345–346): with the printed positive exponent `e^{+r₂ Δt}` instead of
`e^{-r₂ Δt}`, the geometric sum telescopes to `1 - e^{-N (r₁ - r₂) Δt}` with derivative
`N (r₁ - r₂)` at `Δt = 0`, so it cannot satisfy Lemma 1's `N (r₁ + r₂) Δt + o(Δt)` asymptotic
whenever `N ≠ 0` and `r₂ ≠ 0`. -/
theorem counterexample_lemma1_proof_positive_exp_exit {N : ℕ} {r₁ r₂ : ℝ}
    (hN : N ≠ 0) (hr₂ : r₂ ≠ 0) :
    ¬ ((fun dt : ℝ ↦
        (∑ m ∈ range N,
          (Real.exp (-r₁ * dt) * Real.exp (r₂ * dt)) ^ m *
            (1 - Real.exp (-r₁ * dt) * Real.exp (r₂ * dt))) -
          (N : ℝ) * (r₁ + r₂) * dt) =o[𝓝 0] (fun dt ↦ dt)) := by
  intro ho
  have hsum_eq :
      (fun dt : ℝ ↦
        (∑ m ∈ range N,
          (Real.exp (-r₁ * dt) * Real.exp (r₂ * dt)) ^ m *
            (1 - Real.exp (-r₁ * dt) * Real.exp (r₂ * dt))) -
          (N : ℝ) * (r₁ + r₂) * dt) =
      (fun dt : ℝ ↦ expExitProb ((N : ℝ) * (r₁ + (-r₂))) dt - (N : ℝ) * (r₁ + r₂) * dt) := by
    ext dt
    have hg := geom_sum_expExitProb N r₁ (-r₂) dt
    simp only [neg_neg] at hg
    rw [hg]
  have hd1 : HasDerivAt (expExitProb ((N : ℝ) * (r₁ + (-r₂)))) ((N : ℝ) * (r₁ + (-r₂))) 0 :=
    hasDerivAt_expExitProb_zero ((N : ℝ) * (r₁ + (-r₂)))
  have hd2 : HasDerivAt (expExitProb ((N : ℝ) * (r₁ + (-r₂)))) ((N : ℝ) * (r₁ + r₂)) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have h0 : expExitProb ((N : ℝ) * (r₁ + (-r₂))) 0 = 0 := expExitProb_zero _
    rw [hsum_eq] at ho
    simpa [h0, mul_comm] using ho
  have heq : (N : ℝ) * (r₁ + (-r₂)) = (N : ℝ) * (r₁ + r₂) := hd1.unique hd2
  have hNreal : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hmul : (N : ℝ) * (2 * r₂) = 0 := by linarith
  rcases mul_eq_zero.mp hmul with h1 | h2
  · exact hNreal h1
  · exact hr₂ (by linarith)

/-! ### 4. Theorem 1: Population Size Transition Probabilities -/

/-- General `+1` population transition probability `P_{m, m+1}(Δt) = P_{in}(Δt) e^{-r_{out} Δt}`
from the proof of Theorem 1 (Equations 16 and 19). -/
noncomputable def transUpProb (rInt rExt rOut dt : ℝ) : ℝ :=
  combinedEntryProb rInt rExt dt * Real.exp (-rOut * dt)

lemma transUpProb_def (rInt rExt rOut dt : ℝ) :
    transUpProb rInt rExt rOut dt = combinedEntryProb rInt rExt dt * Real.exp (-rOut * dt) := by rfl

/-- General `-1` population transition probability
`P_{m, m-1}(Δt) = P_{out}(Δt) (1 - P_{in}(Δt))` from the proof of Theorem 1 (Equations 17 and
20). -/
noncomputable def transDownProb (rInt rExt rOut dt : ℝ) : ℝ :=
  expExitProb rOut dt * (1 - combinedEntryProb rInt rExt dt)

lemma transDownProb_def (rInt rExt rOut dt : ℝ) :
    transDownProb rInt rExt rOut dt =
      expExitProb rOut dt * (1 - combinedEntryProb rInt rExt dt) := by rfl

/-- General `0`-change population transition probability
`P_{m, m}(Δt) = 1 - P_{m, m+1}(Δt) - P_{m, m-1}(Δt)` from the proof of Theorem 1 (Equations 18
and 21). -/
noncomputable def transStayProb (rInt rExt rOut dt : ℝ) : ℝ :=
  1 - transUpProb rInt rExt rOut dt - transDownProb rInt rExt rOut dt

lemma transStayProb_def (rInt rExt rOut dt : ℝ) :
    transStayProb rInt rExt rOut dt =
      1 - transUpProb rInt rExt rOut dt - transDownProb rInt rExt rOut dt := by rfl

@[simp]
lemma transUpProb_zero (rInt rExt rOut : ℝ) :
    transUpProb rInt rExt rOut 0 = 0 := by
  simp [transUpProb_def]

@[simp]
lemma transDownProb_zero (rInt rExt rOut : ℝ) :
    transDownProb rInt rExt rOut 0 = 0 := by
  simp [transDownProb_def]

@[simp]
lemma transStayProb_zero (rInt rExt rOut : ℝ) :
    transStayProb rInt rExt rOut 0 = 1 := by
  simp [transStayProb_def]

lemma transUpProb_add_transDownProb_add_transStayProb (rInt rExt rOut dt : ℝ) :
    transUpProb rInt rExt rOut dt + transDownProb rInt rExt rOut dt +
      transStayProb rInt rExt rOut dt = 1 := by
  simp [transStayProb_def]

/-- Boundary vanishing: when `rOut = 0` (e.g., empty compartment `m = 0`), the downward transition
probability `P_{0, -1}(Δt)` vanishes identically. -/
@[simp]
lemma transDownProb_zero_rate (rInt rExt dt : ℝ) :
    transDownProb rInt rExt 0 dt = 0 := by
  simp [transDownProb_def, expExitProb_def]

/-- First-order product lemma (Theorem 1 proof pattern): if `p(Δt) = r Δt + o(Δt)` and
`q(Δt) = 1 - c Δt + o(Δt)`, then `p(Δt) q(Δt) = r Δt + o(Δt)`. -/
theorem mul_one_sub_linear_isLittleO {p q : ℝ → ℝ} {r c : ℝ}
    (hp : (fun dt ↦ p dt - r * dt) =o[𝓝 0] (fun dt ↦ dt))
    (hq : (fun dt ↦ q dt - (1 - c * dt)) =o[𝓝 0] (fun dt ↦ dt)) :
    (fun dt ↦ p dt * q dt - r * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  have hp0 : p 0 = 0 := by
    have hb := (hp.bound zero_lt_one).self_of_nhds
    simp only [mul_zero, sub_zero, norm_zero, norm_le_zero_iff] at hb
    exact hb
  have hq0 : q 0 = 1 := by
    have hb := (hq.bound zero_lt_one).self_of_nhds
    simp only [mul_zero, sub_zero, norm_zero, norm_le_zero_iff] at hb
    linarith
  have hdp : HasDerivAt p r 0 := by
    rw [hasDerivAt_iff_isLittleO]
    simpa [hp0, mul_comm] using hp
  have hdq : HasDerivAt q (-c) 0 := by
    rw [hasDerivAt_iff_isLittleO]
    have hq1 :
        (fun x' : ℝ ↦ q x' - q 0 - (x' - 0) • (-c)) =
        (fun dt : ℝ ↦ q dt - (1 - c * dt)) := by
      ext dt
      rw [hq0]
      simp only [sub_zero, smul_eq_mul]
      ring
    have hq2 : (fun x' : ℝ ↦ x' - 0) = (fun dt : ℝ ↦ dt) := by ext dt; ring
    rwa [hq1, hq2]
  have hmul : HasDerivAt (fun dt ↦ p dt * q dt) r 0 :=
    hasDerivAt_of_eq (hdp.mul hdq) (by ext dt; rfl) (by simp [hp0, hq0])
  simpa [hp0, hq0, mul_comm] using hmul.isLittleO

/-- First-order asymptotic of `transUpProb` deduced from Lemma 1 (`combinedEntryProb_sub_isLittleO`)
and `e^{-rOut Δt} = 1 - rOut Δt + o(Δt)`. -/
theorem transUpProb_sub_isLittleO (rInt rExt rOut : ℝ) :
    (fun dt ↦ transUpProb rInt rExt rOut dt - (rInt + rExt) * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  have hExp : (fun dt ↦ Real.exp (-rOut * dt) - (1 - rOut * dt)) =o[𝓝 0] (fun dt ↦ dt) := by
    have h := (hasDerivAt_exp_neg_mul_zero rOut).isLittleO
    have heq : (fun dt : ℝ ↦ Real.exp (-rOut * dt) - Real.exp (-rOut * 0) - (dt - 0) • (-rOut)) =
        (fun dt ↦ Real.exp (-rOut * dt) - (1 - rOut * dt)) := by
      ext dt; simp; ring
    have hid : (fun dt : ℝ ↦ dt - 0) = (fun dt ↦ dt) := by ext dt; ring
    rwa [heq, hid] at h
  simpa [transUpProb_def] using
    mul_one_sub_linear_isLittleO (combinedEntryProb_sub_isLittleO rInt rExt) hExp

/-- First-order asymptotic of `transDownProb` deduced from Lemma 1 (`expExitProb_sub_isLittleO` and
`combinedEntryProb_sub_isLittleO`). -/
theorem transDownProb_sub_isLittleO (rInt rExt rOut : ℝ) :
    (fun dt ↦ transDownProb rInt rExt rOut dt - rOut * dt) =o[𝓝 0] (fun dt ↦ dt) := by
  have h1m :
      (fun dt ↦ (1 - combinedEntryProb rInt rExt dt) - (1 - (rInt + rExt) * dt))
        =o[𝓝 0] (fun dt ↦ dt) := by
    have h := (combinedEntryProb_sub_isLittleO rInt rExt).neg_left
    have heq :
        (fun dt ↦ -(combinedEntryProb rInt rExt dt - (rInt + rExt) * dt)) =
        (fun dt ↦ (1 - combinedEntryProb rInt rExt dt) - (1 - (rInt + rExt) * dt)) := by
      ext dt; ring
    rwa [heq] at h
  simpa [transDownProb_def] using
    mul_one_sub_linear_isLittleO (expExitProb_sub_isLittleO rOut) h1m

/-- First-order asymptotic of `transStayProb` deduced from `transUpProb_sub_isLittleO` and
`transDownProb_sub_isLittleO` via total probability summing to `1`. -/
theorem transStayProb_sub_isLittleO (rInt rExt rOut : ℝ) :
    (fun dt ↦ transStayProb rInt rExt rOut dt - (1 - (rInt + rExt + rOut) * dt))
      =o[𝓝 0] (fun dt ↦ dt) := by
  have hadd := ((transUpProb_sub_isLittleO rInt rExt rOut).add
    (transDownProb_sub_isLittleO rInt rExt rOut)).neg_left
  have heq :
      (fun dt ↦ -((transUpProb rInt rExt rOut dt - (rInt + rExt) * dt) +
          (transDownProb rInt rExt rOut dt - rOut * dt))) =
      (fun dt ↦ transStayProb rInt rExt rOut dt - (1 - (rInt + rExt + rOut) * dt)) := by
    ext dt
    rw [transStayProb_def]
    ring
  rwa [heq] at hadd

/-- For non-negative rates and all sufficiently small `Δt ≥ 0`, `transUpProb`, `transDownProb`, and
`transStayProb` are all non-negative (and sum to `1`). -/
theorem transProbs_nonneg_eventually {rInt rExt rOut : ℝ}
    (hrInt : 0 ≤ rInt) (hrExt : 0 ≤ rExt) (hrOut : 0 ≤ rOut) :
    ∀ᶠ dt in 𝓝[≥] (0 : ℝ),
      0 ≤ transUpProb rInt rExt rOut dt ∧
      0 ≤ transDownProb rInt rExt rOut dt ∧
      0 ≤ transStayProb rInt rExt rOut dt := by
  have hstay_cont : ContinuousAt (transStayProb rInt rExt rOut) 0 := by
    have h1 : HasDerivAt (transUpProb rInt rExt rOut) (rInt + rExt) 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [transUpProb_zero, mul_comm] using transUpProb_sub_isLittleO rInt rExt rOut
    have h2 : HasDerivAt (transDownProb rInt rExt rOut) rOut 0 := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [transDownProb_zero, mul_comm] using transDownProb_sub_isLittleO rInt rExt rOut
    have h3 : HasDerivAt (transStayProb rInt rExt rOut) (-(rInt + rExt + rOut)) 0 :=
      hasDerivAt_of_eq (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1).sub h2)
        (by ext dt; exact (transStayProb_def _ _ _ _).symm) (by ring)
    exact h3.continuousAt
  have hstay_pos : ∀ᶠ dt in 𝓝 (0 : ℝ), 0 < transStayProb rInt rExt rOut dt :=
    hstay_cont.eventually (by rw [transStayProb_zero]; exact Ioi_mem_nhds zero_lt_one)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds hstay_pos, self_mem_nhdsWithin] with
    dt hstay hdt
  have hdt0 : 0 ≤ dt := hdt
  have hE := combinedEntryProb_mem_Icc hrInt hrExt hdt0
  have hX := expExitProb_mem_Icc hrOut hdt0
  refine ⟨?_, ?_, hstay.le⟩
  · rw [transUpProb_def]
    exact mul_nonneg hE.1 (Real.exp_pos _).le
  · rw [transDownProb_def]
    exact mul_nonneg hX.1 (by linarith)

/-- Probability `P^S_{m, m+1}(Δt)` that the susceptible population increases by `1` during `Δt`
(Equation 13, line 406 & Equation 16, line 440). -/
noncomputable def probSTransUp (p : SIRSQueueRates) (S I R k dt : ℝ) : ℝ :=
  transUpProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt

/-- Probability `P^S_{m, m-1}(Δt)` that the susceptible population decreases by `1` during `Δt`
(Equation 13, line 407 & Equation 17, line 449). -/
noncomputable def probSTransDown (p : SIRSQueueRates) (S I R k dt : ℝ) : ℝ :=
  transDownProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt

/-- Probability `P^S_{m, m}(Δt)` that the susceptible population remains unchanged during `Δt`
(Equation 13, line 408 & Equation 18, line 457). -/
noncomputable def probSTransStay (p : SIRSQueueRates) (S I R k dt : ℝ) : ℝ :=
  transStayProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt

/-- Transition kernel `P^S_{m, n}(Δt)` of the susceptible population size from `m` to `n` during
`Δt` (Equation 13). -/
noncomputable def probSTransition (p : SIRSQueueRates) (S I R k : ℝ) (m n : ℤ) (dt : ℝ) : ℝ :=
  if n = m + 1 then probSTransUp p S I R k dt
  else if n = m - 1 then probSTransDown p S I R k dt
  else if n = m then probSTransStay p S I R k dt
  else 0

/-- Probability `P^I_{m, m+1}(Δt)` that the infected population increases by `1` during `Δt`
(Equation 14, line 416 & Equation 19, line 464). -/
noncomputable def probITransUp (p : SIRSQueueRates) (S I k dt : ℝ) : ℝ :=
  transUpProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt

/-- Probability `P^I_{m, m-1}(Δt)` that the infected population decreases by `1` during `Δt`
(Equation 14, line 417 & Equation 20, line 472). -/
noncomputable def probITransDown (p : SIRSQueueRates) (S I k dt : ℝ) : ℝ :=
  transDownProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt

/-- Probability `P^I_{m, m}(Δt)` that the infected population remains unchanged during `Δt`
(Equation 14, line 418 & Equation 21, line 479). -/
noncomputable def probITransStay (p : SIRSQueueRates) (S I k dt : ℝ) : ℝ :=
  transStayProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt

/-- Transition kernel `P^I_{m, n}(Δt)` of the infected population size from `m` to `n` during `Δt`
(Equation 14). -/
noncomputable def probITransition (p : SIRSQueueRates) (S I k : ℝ) (m n : ℤ) (dt : ℝ) : ℝ :=
  if n = m + 1 then probITransUp p S I k dt
  else if n = m - 1 then probITransDown p S I k dt
  else if n = m then probITransStay p S I k dt
  else 0

/-- Probability `P^R_{m, m+1}(Δt)` that the recovered population increases by `1` during `Δt`
(Equation 15, line 426). -/
noncomputable def probRTransUp (p : SIRSQueueRates) (I R dt : ℝ) : ℝ :=
  transUpProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt

/-- Probability `P^R_{m, m-1}(Δt)` that the recovered population decreases by `1` during `Δt`
(Equation 15, line 427). -/
noncomputable def probRTransDown (p : SIRSQueueRates) (I R dt : ℝ) : ℝ :=
  transDownProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt

/-- Probability `P^R_{m, m}(Δt)` that the recovered population remains unchanged during `Δt`
(Equation 15, line 428). -/
noncomputable def probRTransStay (p : SIRSQueueRates) (I R dt : ℝ) : ℝ :=
  transStayProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt

/-- Transition kernel `P^R_{m, n}(Δt)` of the recovered population size from `m` to `n` during `Δt`
(Equation 15). -/
noncomputable def probRTransition (p : SIRSQueueRates) (I R : ℝ) (m n : ℤ) (dt : ℝ) : ℝ :=
  if n = m + 1 then probRTransUp p I R dt
  else if n = m - 1 then probRTransDown p I R dt
  else if n = m then probRTransStay p I R dt
  else 0

lemma probSTransUp_def (p : SIRSQueueRates) (S I R k dt : ℝ) :
    probSTransUp p S I R k dt =
      transUpProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt := by rfl

lemma probSTransDown_def (p : SIRSQueueRates) (S I R k dt : ℝ) :
    probSTransDown p S I R k dt =
      transDownProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt := by rfl

lemma probSTransStay_def (p : SIRSQueueRates) (S I R k dt : ℝ) :
    probSTransStay p S I R k dt =
      transStayProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt := by rfl

lemma probITransUp_def (p : SIRSQueueRates) (S I k dt : ℝ) :
    probITransUp p S I k dt =
      transUpProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt := by rfl

lemma probITransDown_def (p : SIRSQueueRates) (S I k dt : ℝ) :
    probITransDown p S I k dt =
      transDownProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt := by rfl

lemma probITransStay_def (p : SIRSQueueRates) (S I k dt : ℝ) :
    probITransStay p S I k dt =
      transStayProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt := by rfl

lemma probRTransUp_def (p : SIRSQueueRates) (I R dt : ℝ) :
    probRTransUp p I R dt =
      transUpProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt := by rfl

lemma probRTransDown_def (p : SIRSQueueRates) (I R dt : ℝ) :
    probRTransDown p I R dt =
      transDownProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt := by rfl

lemma probRTransStay_def (p : SIRSQueueRates) (I R dt : ℝ) :
    probRTransStay p I R dt =
      transStayProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt := by rfl

@[simp]
lemma probSTransition_up (p : SIRSQueueRates) (S I R k : ℝ) (m : ℤ) (dt : ℝ) :
    probSTransition p S I R k m (m + 1) dt = probSTransUp p S I R k dt := by
  simp [probSTransition]

@[simp]
lemma probSTransition_down (p : SIRSQueueRates) (S I R k : ℝ) (m : ℤ) (dt : ℝ) :
    probSTransition p S I R k m (m - 1) dt = probSTransDown p S I R k dt := by
  have hne : m - 1 ≠ m + 1 := by omega
  simp [probSTransition, hne]

@[simp]
lemma probSTransition_stay (p : SIRSQueueRates) (S I R k : ℝ) (m : ℤ) (dt : ℝ) :
    probSTransition p S I R k m m dt = probSTransStay p S I R k dt := by
  have h1 : m ≠ m + 1 := by omega
  have h2 : m ≠ m - 1 := by omega
  simp [probSTransition, h1, h2]

@[simp]
lemma probITransition_up (p : SIRSQueueRates) (S I k : ℝ) (m : ℤ) (dt : ℝ) :
    probITransition p S I k m (m + 1) dt = probITransUp p S I k dt := by
  simp [probITransition]

@[simp]
lemma probITransition_down (p : SIRSQueueRates) (S I k : ℝ) (m : ℤ) (dt : ℝ) :
    probITransition p S I k m (m - 1) dt = probITransDown p S I k dt := by
  have hne : m - 1 ≠ m + 1 := by omega
  simp [probITransition, hne]

@[simp]
lemma probITransition_stay (p : SIRSQueueRates) (S I k : ℝ) (m : ℤ) (dt : ℝ) :
    probITransition p S I k m m dt = probITransStay p S I k dt := by
  have h1 : m ≠ m + 1 := by omega
  have h2 : m ≠ m - 1 := by omega
  simp [probITransition, h1, h2]

@[simp]
lemma probRTransition_up (p : SIRSQueueRates) (I R : ℝ) (m : ℤ) (dt : ℝ) :
    probRTransition p I R m (m + 1) dt = probRTransUp p I R dt := by
  simp [probRTransition]

@[simp]
lemma probRTransition_down (p : SIRSQueueRates) (I R : ℝ) (m : ℤ) (dt : ℝ) :
    probRTransition p I R m (m - 1) dt = probRTransDown p I R dt := by
  have hne : m - 1 ≠ m + 1 := by omega
  simp [probRTransition, hne]

@[simp]
lemma probRTransition_stay (p : SIRSQueueRates) (I R : ℝ) (m : ℤ) (dt : ℝ) :
    probRTransition p I R m m dt = probRTransStay p I R dt := by
  have h1 : m ≠ m + 1 := by omega
  have h2 : m ≠ m - 1 := by omega
  simp [probRTransition, h1, h2]

/-- The three active branches `m - 1, m, m + 1` of `probSTransition` sum to `1`. -/
theorem sum_probSTransition (p : SIRSQueueRates) (S I R k : ℝ) (m : ℤ) (dt : ℝ) :
    probSTransition p S I R k m (m + 1) dt +
      probSTransition p S I R k m (m - 1) dt +
      probSTransition p S I R k m m dt = 1 := by
  simp only [probSTransition_up, probSTransition_down, probSTransition_stay,
    probSTransUp_def, probSTransDown_def, probSTransStay_def]
  exact transUpProb_add_transDownProb_add_transStayProb _ _ _ dt

/-- The three active branches `m - 1, m, m + 1` of `probITransition` sum to `1`. -/
theorem sum_probITransition (p : SIRSQueueRates) (S I k : ℝ) (m : ℤ) (dt : ℝ) :
    probITransition p S I k m (m + 1) dt +
      probITransition p S I k m (m - 1) dt +
      probITransition p S I k m m dt = 1 := by
  simp only [probITransition_up, probITransition_down, probITransition_stay,
    probITransUp_def, probITransDown_def, probITransStay_def]
  exact transUpProb_add_transDownProb_add_transStayProb _ _ _ dt

/-- The three active branches `m - 1, m, m + 1` of `probRTransition` sum to `1`. -/
theorem sum_probRTransition (p : SIRSQueueRates) (I R : ℝ) (m : ℤ) (dt : ℝ) :
    probRTransition p I R m (m + 1) dt +
      probRTransition p I R m (m - 1) dt +
      probRTransition p I R m m dt = 1 := by
  simp only [probRTransition_up, probRTransition_down, probRTransition_stay,
    probRTransUp_def, probRTransDown_def, probRTransStay_def]
  exact transUpProb_add_transDownProb_add_transStayProb _ _ _ dt

/-- Boundary consistency: at zero compartment population (`S = 0`, `I = 0`, or `R = 0`), the
corresponding downward transition probability vanishes identically. -/
theorem probTransDown_zero_pop (p : SIRSQueueRates) (S I R k dt : ℝ) :
    probSTransDown p 0 I R k dt = 0 ∧
    probITransDown p S 0 k dt = 0 ∧
    probRTransDown p I 0 dt = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [probSTransDown_def, rateSOut_def]
  · simp [probITransDown_def, rateIOut_def]
  · simp [probRTransDown_def, rateROut_def]

/-- Theorem 1 (`P^S_{m,n}(Δt)`, Equation 13): first-order asymptotic expansions of the susceptible
population transition probabilities `P^S_{m, m+1}(Δt)`, `P^S_{m, m-1}(Δt)`, and `P^S_{m, m}(Δt)` as
`Δt → 0`. -/
theorem thm1_susceptible_transition_asymptotics (p : SIRSQueueRates) (S I R k : ℝ) (m : ℤ) :
    ((fun dt ↦ probSTransition p S I R k m (m + 1) dt -
        (R * p.alpha + p.piSIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probSTransition p S I R k m (m - 1) dt -
        S * (I * p.beta * k + p.piSOut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probSTransition p S I R k m m dt -
        (1 - (R * p.alpha + p.piSIn * p.lam + S * I * p.beta * k + S * p.piSOut * p.mu) * dt))
      =o[𝓝 0] (fun dt ↦ dt)) := by
  simp only [probSTransition_up, probSTransition_down, probSTransition_stay]
  refine ⟨?_, ?_, ?_⟩
  · simpa [probSTransUp_def] using
      transUpProb_sub_isLittleO (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k)
  · simpa [probSTransDown_def, rateSOut_def] using
      transDownProb_sub_isLittleO (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k)
  · have h := transStayProb_sub_isLittleO (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k)
    have h_eq :
        (fun dt ↦ transStayProb (R * p.alpha) (p.piSIn * p.lam) (rateSOut p S I k) dt -
          (1 - (R * p.alpha + p.piSIn * p.lam + rateSOut p S I k) * dt)) =
        (fun dt ↦ probSTransStay p S I R k dt -
          (1 - (R * p.alpha + p.piSIn * p.lam +
            S * I * p.beta * k + S * p.piSOut * p.mu) * dt)) := by
      ext dt
      rw [probSTransStay_def, rateSOut_def]
      ring
    rwa [h_eq] at h

/-- Theorem 1 (`P^I_{m,n}(Δt)`, Equation 14): first-order asymptotic expansions of the infected
population transition probabilities `P^I_{m, m+1}(Δt)`, `P^I_{m, m-1}(Δt)`, and `P^I_{m, m}(Δt)` as
`Δt → 0`. -/
theorem thm1_infected_transition_asymptotics (p : SIRSQueueRates) (S I k : ℝ) (m : ℤ) :
    ((fun dt ↦ probITransition p S I k m (m + 1) dt -
        (S * I * p.beta * k + p.piIIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probITransition p S I k m (m - 1) dt -
        I * (p.gamma + p.piIOut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probITransition p S I k m m dt -
        (1 - (S * I * p.beta * k + p.piIIn * p.lam + I * p.gamma + I * p.piIOut * p.mu) * dt))
      =o[𝓝 0] (fun dt ↦ dt)) := by
  simp only [probITransition_up, probITransition_down, probITransition_stay]
  refine ⟨?_, ?_, ?_⟩
  · simpa [probITransUp_def] using
      transUpProb_sub_isLittleO (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I)
  · simpa [probITransDown_def, rateIOut_def] using
      transDownProb_sub_isLittleO (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I)
  · have h := transStayProb_sub_isLittleO (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I)
    have h_eq :
        (fun dt ↦ transStayProb (S * I * p.beta * k) (p.piIIn * p.lam) (rateIOut p I) dt -
          (1 - (S * I * p.beta * k + p.piIIn * p.lam + rateIOut p I) * dt)) =
        (fun dt ↦ probITransStay p S I k dt -
          (1 - (S * I * p.beta * k + p.piIIn * p.lam +
            I * p.gamma + I * p.piIOut * p.mu) * dt)) := by
      ext dt
      rw [probITransStay_def, rateIOut_def]
      ring
    rwa [h_eq] at h

/-- Theorem 1 (`P^R_{m,n}(Δt)`, Equation 15): first-order asymptotic expansions of the recovered
population transition probabilities `P^R_{m, m+1}(Δt)`, `P^R_{m, m-1}(Δt)`, and `P^R_{m, m}(Δt)` as
`Δt → 0`. -/
theorem thm1_recovered_transition_asymptotics (p : SIRSQueueRates) (I R : ℝ) (m : ℤ) :
    ((fun dt ↦ probRTransition p I R m (m + 1) dt -
        (I * p.gamma + p.piRIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probRTransition p I R m (m - 1) dt -
        R * (p.alpha + p.piROut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
    ((fun dt ↦ probRTransition p I R m m dt -
        (1 - (I * p.gamma + p.piRIn * p.lam + R * p.alpha + R * p.piROut * p.mu) * dt))
      =o[𝓝 0] (fun dt ↦ dt)) := by
  simp only [probRTransition_up, probRTransition_down, probRTransition_stay]
  refine ⟨?_, ?_, ?_⟩
  · simpa [probRTransUp_def] using
      transUpProb_sub_isLittleO (I * p.gamma) (p.piRIn * p.lam) (rateROut p R)
  · simpa [probRTransDown_def, rateROut_def] using
      transDownProb_sub_isLittleO (I * p.gamma) (p.piRIn * p.lam) (rateROut p R)
  · have h := transStayProb_sub_isLittleO (I * p.gamma) (p.piRIn * p.lam) (rateROut p R)
    have h_eq :
        (fun dt ↦ transStayProb (I * p.gamma) (p.piRIn * p.lam) (rateROut p R) dt -
          (1 - (I * p.gamma + p.piRIn * p.lam + rateROut p R) * dt)) =
        (fun dt ↦ probRTransStay p I R dt -
          (1 - (I * p.gamma + p.piRIn * p.lam +
            R * p.alpha + R * p.piROut * p.mu) * dt)) := by
      ext dt
      rw [probRTransStay_def, rateROut_def]
      ring
    rwa [h_eq] at h

/-- Theorem 1 (`\label{th:1}`, Equations 13–15): complete 9-branch asymptotic transition law for
the population sizes of compartments `S`, `I`, and `R`. -/
theorem thm1_population_transition_asymptotics (p : SIRSQueueRates) (S I R k : ℝ) (m : ℤ) :
    (((fun dt ↦ probSTransition p S I R k m (m + 1) dt -
        (R * p.alpha + p.piSIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
     ((fun dt ↦ probSTransition p S I R k m (m - 1) dt -
        S * (I * p.beta * k + p.piSOut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
     ((fun dt ↦ probSTransition p S I R k m m dt -
        (1 - (R * p.alpha + p.piSIn * p.lam + S * I * p.beta * k + S * p.piSOut * p.mu) * dt))
      =o[𝓝 0] (fun dt ↦ dt))) ∧
    (((fun dt ↦ probITransition p S I k m (m + 1) dt -
        (S * I * p.beta * k + p.piIIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
     ((fun dt ↦ probITransition p S I k m (m - 1) dt -
        I * (p.gamma + p.piIOut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
     ((fun dt ↦ probITransition p S I k m m dt -
        (1 - (S * I * p.beta * k + p.piIIn * p.lam + I * p.gamma + I * p.piIOut * p.mu) * dt))
      =o[𝓝 0] (fun dt ↦ dt))) ∧
    (((fun dt ↦ probRTransition p I R m (m + 1) dt -
        (I * p.gamma + p.piRIn * p.lam) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
     ((fun dt ↦ probRTransition p I R m (m - 1) dt -
        R * (p.alpha + p.piROut * p.mu) * dt) =o[𝓝 0] (fun dt ↦ dt)) ∧
     ((fun dt ↦ probRTransition p I R m m dt -
        (1 - (I * p.gamma + p.piRIn * p.lam + R * p.alpha + R * p.piROut * p.mu) * dt))
      =o[𝓝 0] (fun dt ↦ dt))) :=
  ⟨thm1_susceptible_transition_asymptotics p S I R k m,
   thm1_infected_transition_asymptotics p S I k m,
   thm1_recovered_transition_asymptotics p I R m⟩

end Papers.arxiv_2604_10742
