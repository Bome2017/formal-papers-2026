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

public import Mathlib.Basic.Real.Basic

/-!
# Shared Definitions for the Birth-Death Evolving Network SIRS Queueing Model

This module defines the rate structure, standing physical-parameter predicate, and instantaneous
compartmental entry/exit rates for the three-server Markovian SIRS queueing network on the
birth-death evolving network from Section 2.3 of Minyu Feng, Yuhan Li, and Jürgen Kurths,
*Epidemic Transmission Modelling on the Birth-death Evolving Network with Indirect Contacts*
(`arXiv:2604.10742v1`).

## Main declarations

- `Papers.arxiv_2604_10742.SIRSQueueRates`: rate and inflow/outflow-proportion parameters
  `(λ, μ, β, γ, α, π_S^{in}, π_I^{in}, π_R^{in}, π_S^{out}, π_I^{out}, π_R^{out})` of the
  three-server SIRS queueing network (Figure 2).
- `Papers.arxiv_2604_10742.SIRSQueueRates.IsPhysical`: standing positivity and proportion
  conditions on the model rates and compartment inflow/outflow weights.
- `Papers.arxiv_2604_10742.rateSIn`, `Papers.arxiv_2604_10742.rateIIn`,
  `Papers.arxiv_2604_10742.rateRIn`, `Papers.arxiv_2604_10742.rateSOut`,
  `Papers.arxiv_2604_10742.rateIOut`, `Papers.arxiv_2604_10742.rateROut`: instantaneous entry
  and exit rates of compartments `S`, `I`, and `R` (Section 2.3, Lemma 1 `\label{lm:1}`).

## Source correspondence

- `main_revised-2round.tex` (`arXiv:2604.10742v1`):
  - Section 2.3 (lines 261–275, Figure 2 `\label{fig:queueing}`): `SIRSQueueRates`,
    `SIRSQueueRates.IsPhysical`, `rateSIn`, `rateIIn`, `rateRIn`, `rateSOut`, `rateIOut`,
    `rateROut`.
-/

public section

namespace Papers.arxiv_2604_10742

/-- Rate and compartment-proportion parameters of the three-server Markovian SIRS queueing network
on the birth-death evolving network (Section 2.3, Figure 2 `\label{fig:queueing}`). -/
@[ext]
structure SIRSQueueRates where
  /-- Total external population inflow rate `λ`. -/
  lam : ℝ
  /-- Population outflow rate `μ`. -/
  mu : ℝ
  /-- Per-contact disease transmission rate `β` (`S → I`). -/
  beta : ℝ
  /-- Per-individual recovery rate `γ` (`I → R`). -/
  gamma : ℝ
  /-- Per-individual immunity-loss / reviving rate `α` (`R → S`). -/
  alpha : ℝ
  /-- Proportion `π_S^{in}` of external inflow entering state `S`. -/
  piSIn : ℝ
  /-- Proportion `π_I^{in}` of external inflow entering state `I`. -/
  piIIn : ℝ
  /-- Proportion `π_R^{in}` of external inflow entering state `R`. -/
  piRIn : ℝ
  /-- Outflow rate weight `π_S^{out}` for individuals leaving state `S`. -/
  piSOut : ℝ
  /-- Outflow rate weight `π_I^{out}` for individuals leaving state `I`. -/
  piIOut : ℝ
  /-- Outflow rate weight `π_R^{out}` for individuals leaving state `R`. -/
  piROut : ℝ

/-- Standing physical-domain predicate for the SIRS queueing network rates: strictly positive
epidemic and migration rates (`λ, μ, β, γ, α > 0`), non-negative compartment inflow/outflow
weights summing to `1`, and strictly positive susceptible inflow/outflow weights
(`π_S^{in}, π_S^{out} > 0`, Section 2.3, line 273). -/
def SIRSQueueRates.IsPhysical (p : SIRSQueueRates) : Prop :=
  0 < p.lam ∧ 0 < p.mu ∧ 0 < p.beta ∧ 0 < p.gamma ∧ 0 < p.alpha ∧
  0 < p.piSIn ∧ 0 ≤ p.piIIn ∧ 0 ≤ p.piRIn ∧ p.piSIn + p.piIIn + p.piRIn = 1 ∧
  0 < p.piSOut ∧ 0 ≤ p.piIOut ∧ 0 ≤ p.piROut ∧ p.piSOut + p.piIOut + p.piROut = 1

lemma SIRSQueueRates.isPhysical_iff (p : SIRSQueueRates) :
    p.IsPhysical ↔
      0 < p.lam ∧ 0 < p.mu ∧ 0 < p.beta ∧ 0 < p.gamma ∧ 0 < p.alpha ∧
      0 < p.piSIn ∧ 0 ≤ p.piIIn ∧ 0 ≤ p.piRIn ∧ p.piSIn + p.piIIn + p.piRIn = 1 ∧
      0 < p.piSOut ∧ 0 ≤ p.piIOut ∧ 0 ≤ p.piROut ∧ p.piSOut + p.piIOut + p.piROut = 1 :=
  Iff.rfl

/-- Under physical rates, the recovered-compartment exit denominator `α + π_R^{out} μ` is strictly
positive. -/
theorem SIRSQueueRates.IsPhysical.alpha_add_piROut_mul_mu_pos {p : SIRSQueueRates}
    (hp : p.IsPhysical) : 0 < p.alpha + p.piROut * p.mu := by
  rcases hp with ⟨_, hmu, _, _, halpha, _, _, _, _, _, _, hpiROut, _⟩
  exact add_pos_of_pos_of_nonneg halpha (mul_nonneg hpiROut hmu.le)

/-- Under physical rates, the susceptible outflow denominator `π_S^{out} μ` is strictly positive. -/
theorem SIRSQueueRates.IsPhysical.piSOut_mul_mu_pos {p : SIRSQueueRates}
    (hp : p.IsPhysical) : 0 < p.piSOut * p.mu := by
  rcases hp with ⟨_, hmu, _, _, _, _, _, _, _, hpiSOut, _, _, _⟩
  exact mul_pos hpiSOut hmu

/-- Under physical rates, the infected-compartment exit denominator `γ + π_I^{out} μ` is strictly
positive. -/
theorem SIRSQueueRates.IsPhysical.gamma_add_piIOut_mul_mu_pos {p : SIRSQueueRates}
    (hp : p.IsPhysical) : 0 < p.gamma + p.piIOut * p.mu := by
  rcases hp with ⟨_, hmu, _, hgamma, _, _, _, _, _, _, hpiIOut, _, _⟩
  exact add_pos_of_pos_of_nonneg hgamma (mul_nonneg hpiIOut hmu.le)

/-- Instantaneous entry rate `R(t) α + π_S^{in} λ` into susceptible state `S` (Lemma 1). -/
def rateSIn (p : SIRSQueueRates) (R : ℝ) : ℝ :=
  R * p.alpha + p.piSIn * p.lam

lemma rateSIn_def (p : SIRSQueueRates) (R : ℝ) :
    rateSIn p R = R * p.alpha + p.piSIn * p.lam := by rfl

/-- Instantaneous entry rate `S(t) I(t) β k(t) + π_I^{in} λ` into infected state `I` (Lemma 1). -/
def rateIIn (p : SIRSQueueRates) (S I k : ℝ) : ℝ :=
  S * I * p.beta * k + p.piIIn * p.lam

lemma rateIIn_def (p : SIRSQueueRates) (S I k : ℝ) :
    rateIIn p S I k = S * I * p.beta * k + p.piIIn * p.lam := by rfl

/-- Instantaneous entry rate `I(t) γ + π_R^{in} λ` into recovered state `R` (Lemma 1). -/
def rateRIn (p : SIRSQueueRates) (I : ℝ) : ℝ :=
  I * p.gamma + p.piRIn * p.lam

lemma rateRIn_def (p : SIRSQueueRates) (I : ℝ) :
    rateRIn p I = I * p.gamma + p.piRIn * p.lam := by rfl

/-- Instantaneous exit rate `S(t) [I(t) β k(t) + π_S^{out} μ]` from susceptible state `S`
(Lemma 1). -/
def rateSOut (p : SIRSQueueRates) (S I k : ℝ) : ℝ :=
  S * (I * p.beta * k + p.piSOut * p.mu)

lemma rateSOut_def (p : SIRSQueueRates) (S I k : ℝ) :
    rateSOut p S I k = S * (I * p.beta * k + p.piSOut * p.mu) := by rfl

/-- Instantaneous exit rate `I(t) [γ + π_I^{out} μ]` from infected state `I` (Lemma 1). -/
def rateIOut (p : SIRSQueueRates) (I : ℝ) : ℝ :=
  I * (p.gamma + p.piIOut * p.mu)

lemma rateIOut_def (p : SIRSQueueRates) (I : ℝ) :
    rateIOut p I = I * (p.gamma + p.piIOut * p.mu) := by rfl

/-- Instantaneous exit rate `R(t) (α + π_R^{out} μ)` from recovered state `R` (Lemma 1). -/
def rateROut (p : SIRSQueueRates) (R : ℝ) : ℝ :=
  R * (p.alpha + p.piROut * p.mu)

lemma rateROut_def (p : SIRSQueueRates) (R : ℝ) :
    rateROut p R = R * (p.alpha + p.piROut * p.mu) := by rfl

end Papers.arxiv_2604_10742
