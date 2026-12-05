module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Sanchez, "When Self-Protection
   Backfires: Adaptive Contact Behavior Expands the Endemic Basin in an Addiction Model with
   Nonlinear Relapse", arXiv:2607.00421v1, https://arxiv.org/abs/2607.00421v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_00421.Model
public import Papers.arxiv_2607_00421.DynamicProgram
public import Papers.arxiv_2607_00421.BifurcationComparison
public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Mechanistic Decomposition, Kernel Co-Movement, and Finite-Population CTMC

This module formalizes Section 7 ("Why Self-Protection Sustains Addiction", Subsection 7.1
on mixing-kernel co-movement) and Subsection 6.5 ("Stochastic establishment in finite populations")
of Fabio Sanchez, *"When Self-Protection Backfires: Adaptive Contact Behavior Expands the Endemic
Basin in an Addiction Model with Nonlinear Relapse"* (`arXiv:2607.00421v1`):

1. **Mechanistic decomposition (`sec:mechanism`)**:
   - *Sub-linear effectiveness of contact reduction*: `mixingFactor_sublinear_reduction`,
     `forceOfAddiction_sublinear_reduction`, `contactElasticity`, and `contactElasticity_eq`
     proving that cutting susceptible contact `C^s` by fraction `α ∈ (0, 1)` shrinks the
     shared contact pool `C̄` and reduces `λ` by strictly less than `α`, with contact elasticity
     `ε_{C^s} = (a C^a + s̃ C^r) / C̄ ∈ (0, 1)`.
   - *Off-equilibrium proportional-mixing premium*: `frequencyForceOfAddiction` and
     `proportional_mixing_static_premium` proving that even at the static optimum `C^s = C^{s*}`,
     conditional proportional mixing exceeds frequency-dependent transmission by the factor
     `M_static(a) = 1 / (1 - a (1 - ρ)) > 1` whenever `b^a < b^s` and `a ∈ (0, 1)`.
2. **Kernel co-movement ordering (`subsec:mixingform`)**:
   - `one_lt_mixingFactor_optimalContact` and `kernel_comovement_ordering` contrasting
     frequency-dependent coupling (`λ_freq / (β g(s̃) a) = C^s / C^{s*} ≤ 1`) against conditional
     proportional mixing (`λ / (β g(s̃) a) = M > 1`).
3. **Finite-population continuous-time Markov chain (`subsec:stochastic`)**:
   - Genuine finite-population compartmental state space `CTMCState N0` (`S + A + R = N0`),
     normalized simplex embedding `CTMCState.toSimplex`, and conservative five-transition
     generator `ctmcGenerator` specialized to `classicalCTMCGenerator` and
     `adaptiveCTMCGenerator`.
   - Generator conservation and canonical Markov-generator/semigroup bridges:
     `ctmcGenerator_offdiag_nonneg`, `ctmcGenerator_row_sum_zero`,
     `isMarkovGenerator_ctmcGenerator`, `isMarkovGenerator_classicalCTMCGenerator`,
     `isMarkovGenerator_adaptiveCTMCGenerator`, `ctmcTransitionMatrix`,
     `ctmcTransitionMatrix_add`, `ctmcTransitionMatrix_zero`, `hasDerivAt_ctmcTransitionMatrix`,
     `ctmcTransitionMatrix_row_sum_one`, `ctmcTransitionMatrix_nonneg`,
     `isStochasticMatrix_ctmcTransitionMatrix`, and
     `isMatrixTransitionSemigroup_ctmcTransitionMatrix`.
   - Exact mean-field drift identity `ctmc_expected_drift_eq` (with specializations
     `classicalCTMC_expected_drift_eq`, `adaptiveCTMC_expected_drift_eq`, and
     `tendsto_classicalCTMC_expected_drift` as `N₀ → ∞`) and stochastic initiation jump-rate and
     next-jump probability dominance `adaptiveInitJumpRate_gt_classical`.

## Main declarations

- `Papers.arxiv_2607_00421.forceOfAddiction_sublinear_reduction`,
  `Papers.arxiv_2607_00421.contactElasticity`,
  `Papers.arxiv_2607_00421.contactElasticity_eq`
- `Papers.arxiv_2607_00421.frequencyForceOfAddiction`,
  `Papers.arxiv_2607_00421.proportional_mixing_static_premium`,
  `Papers.arxiv_2607_00421.kernel_comovement_ordering`
- `Papers.arxiv_2607_00421.CTMCState`, `Papers.arxiv_2607_00421.CTMCState.S`,
  `Papers.arxiv_2607_00421.CTMCState.A`, `Papers.arxiv_2607_00421.CTMCState.R`,
  `Papers.arxiv_2607_00421.CTMCState.toSimplex`,
  `Papers.arxiv_2607_00421.CTMCState.toSimplex_mem_simplex3`
- `Papers.arxiv_2607_00421.ctmcGenerator`,
  `Papers.arxiv_2607_00421.classicalCTMCGenerator`,
  `Papers.arxiv_2607_00421.adaptiveCTMCGenerator`,
  `Papers.arxiv_2607_00421.ctmcGenerator_offdiag_nonneg`,
  `Papers.arxiv_2607_00421.ctmcGenerator_row_sum_zero`,
  `Papers.arxiv_2607_00421.isMarkovGenerator_ctmcGenerator`,
  `Papers.arxiv_2607_00421.isMarkovGenerator_classicalCTMCGenerator`,
  `Papers.arxiv_2607_00421.isMarkovGenerator_adaptiveCTMCGenerator`
- `Papers.arxiv_2607_00421.ctmcTransitionMatrix`,
  `Papers.arxiv_2607_00421.ctmcTransitionMatrix_add`,
  `Papers.arxiv_2607_00421.ctmcTransitionMatrix_zero`,
  `Papers.arxiv_2607_00421.hasDerivAt_ctmcTransitionMatrix`,
  `Papers.arxiv_2607_00421.ctmcTransitionMatrix_row_sum_one`,
  `Papers.arxiv_2607_00421.ctmcTransitionMatrix_nonneg`,
  `Papers.arxiv_2607_00421.isStochasticMatrix_ctmcTransitionMatrix`,
  `Papers.arxiv_2607_00421.isMatrixTransitionSemigroup_ctmcTransitionMatrix`
- `Papers.arxiv_2607_00421.ctmc_expected_drift_eq`,
  `Papers.arxiv_2607_00421.tendsto_classicalCTMC_expected_drift`,
  `Papers.arxiv_2607_00421.adaptiveInitJumpRate_gt_classical`

## Source correspondence

- `adaptive_sar_model.tex`:
  - Section `\label{sec:mechanism}` (i): `mixingFactor_sublinear_reduction`,
    `forceOfAddiction_sublinear_reduction`, `contactElasticity`, `contactElasticity_eq`.
  - Section `\label{sec:mechanism}` (ii): `frequencyForceOfAddiction`,
    `proportional_mixing_static_premium`.
  - Subsection `\label{subsec:mixingform}`: `one_lt_mixingFactor_optimalContact`,
    `kernel_comovement_ordering`.
  - Subsection `\label{subsec:stochastic}`: `CTMCState`, `ctmcGenerator`,
    `classicalCTMCGenerator`, `adaptiveCTMCGenerator`, `ctmcGenerator_offdiag_nonneg`,
    `ctmcGenerator_row_sum_zero`, `isMarkovGenerator_ctmcGenerator`,
    `ctmcTransitionMatrix`, `ctmcTransitionMatrix_add`,
    `ctmcTransitionMatrix_zero`, `hasDerivAt_ctmcTransitionMatrix`,
    `ctmcTransitionMatrix_row_sum_one`, `ctmcTransitionMatrix_nonneg`,
    `isStochasticMatrix_ctmcTransitionMatrix`, `isMatrixTransitionSemigroup_ctmcTransitionMatrix`,
    `ctmc_expected_drift_eq`, `tendsto_classicalCTMC_expected_drift`,
    `adaptiveInitJumpRate_gt_classical`.

## Formalization Notes

None for the results in this module.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2607_00421

/-! ### Finite-population compartmental CTMC state space -/

/-- Finite-population compartmental state `(S, A, R)` with constant total population
`S + A + R = N₀`. -/
@[ext]
structure CTMCState (N0 : ℕ) where
  /-- Number of susceptible individuals `S` in finite-population state `x`. -/
  S : ℕ
  /-- Number of addicted individuals `A` in finite-population state `x`. -/
  A : ℕ
  /-- Number of reformed individuals `R` in finite-population state `x`. -/
  R : ℕ
  /-- Total population conservation `S + A + R = N₀`. -/
  sum_eq : S + A + R = N0
  deriving DecidableEq

/-- Finite ambient grid `(S, A, R) ∈ {0, ..., N₀}³` with `S + A + R = N₀`. -/
def ctmcFinset (N0 : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range (N0 + 1) ×ˢ Finset.range (N0 + 1) ×ˢ Finset.range (N0 + 1)).filter
    fun x ↦ x.1 + x.2.1 + x.2.2 = N0)

lemma mem_ctmcFinset {N0 : ℕ} (x : ℕ × ℕ × ℕ) :
    x ∈ ctmcFinset N0 ↔ x.1 + x.2.1 + x.2.2 = N0 := by
  simp only [ctmcFinset, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨⟨by omega, by omega, by omega⟩, h⟩

instance instFintypeCTMCState (N0 : ℕ) : Fintype (CTMCState N0) :=
  Fintype.ofEquiv (ctmcFinset N0)
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2, (mem_ctmcFinset x.1).mp x.2⟩
      invFun := fun x ↦ ⟨(x.S, x.A, x.R), (mem_ctmcFinset _).mpr x.sum_eq⟩
      left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }

instance instNonemptyCTMCState (N0 : ℕ) : Nonempty (CTMCState N0) :=
  ⟨⟨N0, 0, 0, by simp⟩⟩

/-- Post-jump state `(S - 1, A + 1, R)` following a susceptible initiation event when `S > 0`. -/
def CTMCState.initJump {N0 : ℕ} (x : CTMCState N0) (hS : 0 < x.S) : CTMCState N0 :=
  ⟨x.S - 1, x.A + 1, x.R, by have := x.sum_eq; omega⟩

@[simp, grind =]
lemma CTMCState.initJump_S {N0 : ℕ} (x : CTMCState N0) (hS : 0 < x.S) :
    (x.initJump hS).S = x.S - 1 := rfl

@[simp, grind =]
lemma CTMCState.initJump_A {N0 : ℕ} (x : CTMCState N0) (hS : 0 < x.S) :
    (x.initJump hS).A = x.A + 1 := rfl

@[simp, grind =]
lemma CTMCState.initJump_R {N0 : ℕ} (x : CTMCState N0) (hS : 0 < x.S) :
    (x.initJump hS).R = x.R := rfl

lemma CTMCState.ne_initJump {N0 : ℕ} (x : CTMCState N0) (hS : 0 < x.S) :
    x ≠ x.initJump hS := by
  intro h
  have h1 : x.S = (x.initJump hS).S := congrArg CTMCState.S h
  rw [CTMCState.initJump_S] at h1
  omega

noncomputable section

/-! ### Section 7: Mechanistic decomposition & kernel co-movement -/

/-- Derivative of `C^s ↦ λ(C^s; s, a, s̃)` with respect to `C^s`. -/
theorem hasDerivAt_forceOfAddiction (p : EpidemiologicalParams) {q : BehavioralParams}
    (hq : q.IsAdmissible) {s a st Cs : ℝ} (hmean : meanContact q s a st Cs ≠ 0) :
    HasDerivAt (fun c ↦ forceOfAddiction p q c s a st)
      (p.β * reducingFn p st * a *
        ((a * staticAddictedContact q + st * staticReformedContact q) /
          (meanContact q s a st Cs) ^ 2)) Cs := by
  have hfun : (fun c ↦ forceOfAddiction p q c s a st) =
      fun c ↦ p.β * reducingFn p st * a * mixingFactor q c s a st := by
    ext c
    exact forceOfAddiction_eq_classical_mul_mixingFactor p hq c s a st
  rw [hfun]
  exact (hasDerivAt_mixingFactor q hmean).const_mul (p.β * reducingFn p st * a)

/-- **Sub-linear reduction of the mixing factor**: cutting susceptible contact `C^s` by fraction
`α ∈ (0, 1)` reduces `M(C^s; s, a, s̃)` by
`α (a C^a + s̃ C^r) / (s (1 - α) C^s + a C^a + s̃ C^r) < α`. -/
theorem mixingFactor_sublinear_reduction {q : BehavioralParams} {s a st Cs α : ℝ} (hs : 0 < s)
    (hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q)
    (hCs : 0 < Cs) (hα0 : 0 < α) (hα1 : α < 1) :
    (mixingFactor q Cs s a st - mixingFactor q ((1 - α) * Cs) s a st) /
        mixingFactor q Cs s a st =
      α * (a * staticAddictedContact q + st * staticReformedContact q) /
        (s * ((1 - α) * Cs) + (a * staticAddictedContact q + st * staticReformedContact q)) ∧
    (mixingFactor q Cs s a st - mixingFactor q ((1 - α) * Cs) s a st) /
        mixingFactor q Cs s a st < α := by
  set A0 := a * staticAddictedContact q + st * staticReformedContact q
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hmean1 : 0 < meanContact q s a st Cs := by
    rw [meanContact_def]
    have hsCs : 0 < s * Cs := mul_pos hs hCs
    linarith
  have hmean2 : 0 < meanContact q s a st ((1 - α) * Cs) := by
    rw [meanContact_def]
    have hsCs : 0 < s * ((1 - α) * Cs) := mul_pos hs (mul_pos h1α hCs)
    linarith
  have heq : (mixingFactor q Cs s a st - mixingFactor q ((1 - α) * Cs) s a st) /
      mixingFactor q Cs s a st =
      α * A0 / (s * ((1 - α) * Cs) + A0) := by
    rw [mixingFactor_def, mixingFactor_def]
    have hm1 : meanContact q s a st Cs = s * Cs + A0 := by
      rw [meanContact_def]
      ring
    have hm2 : meanContact q s a st ((1 - α) * Cs) = s * ((1 - α) * Cs) + A0 := by
      rw [meanContact_def]
      ring
    have hm1_ne : s * Cs + A0 ≠ 0 := by linarith
    have hm2_ne : s * ((1 - α) * Cs) + A0 ≠ 0 := by linarith
    rw [hm1, hm2]
    field_simp [hCs.ne', hm1_ne, hm2_ne]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsCs : 0 < s * ((1 - α) * Cs) := mul_pos hs (mul_pos h1α hCs)
  have hden_pos : 0 < s * ((1 - α) * Cs) + A0 := by linarith
  have hfrac_lt : A0 / (s * ((1 - α) * Cs) + A0) < 1 :=
    (div_lt_one hden_pos).mpr (by linarith)
  calc
    α * A0 / (s * ((1 - α) * Cs) + A0) = α * (A0 / (s * ((1 - α) * Cs) + A0)) := by ring
    _ < α * 1 := mul_lt_mul_of_pos_left hfrac_lt hα0
    _ = α := mul_one α

private lemma weightedStaticContact_pos {q : BehavioralParams} (hq : q.IsAdmissible)
    {a st : ℝ} (ha : 0 < a) (hst : 0 ≤ st) :
    0 < a * staticAddictedContact q + st * staticReformedContact q := by
  have h1 : 0 < a * staticAddictedContact q := mul_pos ha (staticAddictedContact_pos hq)
  have h2 : 0 ≤ st * staticReformedContact q :=
    mul_nonneg hst
      (by rw [staticReformedContact_eq hq]; exact (staticSusceptibleContact_pos hq).le)
  linarith

/-- **Sub-linear effectiveness of contact reduction**: when `0 < a` and `0 < s`, reducing
susceptible contact `C^s` by fraction `α ∈ (0, 1)` lowers the force of addiction
`λ(C^s; s, a, s̃)` by relative fraction
`α (a C^a + s̃ C^r) / (s (1 - α) C^s + a C^a + s̃ C^r)`, which is strictly less than `α`. -/
theorem forceOfAddiction_sublinear_reduction {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st Cs α : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hst : 0 ≤ st) (hCs : 0 < Cs)
    (hα0 : 0 < α) (hα1 : α < 1) :
    (forceOfAddiction p q Cs s a st - forceOfAddiction p q ((1 - α) * Cs) s a st) /
        forceOfAddiction p q Cs s a st =
      α * (a * staticAddictedContact q + st * staticReformedContact q) /
        (s * ((1 - α) * Cs) + (a * staticAddictedContact q + st * staticReformedContact q)) ∧
    (forceOfAddiction p q Cs s a st - forceOfAddiction p q ((1 - α) * Cs) s a st) /
        forceOfAddiction p q Cs s a st < α := by
  have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q :=
    weightedStaticContact_pos hq ha hst
  have hK : 0 < p.β * reducingFn p st * a :=
    mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha
  have hratio : (forceOfAddiction p q Cs s a st - forceOfAddiction p q ((1 - α) * Cs) s a st) /
      forceOfAddiction p q Cs s a st =
      (mixingFactor q Cs s a st - mixingFactor q ((1 - α) * Cs) s a st) /
        mixingFactor q Cs s a st := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq Cs s a st,
      forceOfAddiction_eq_classical_mul_mixingFactor p hq ((1 - α) * Cs) s a st,
      ← mul_sub, mul_div_mul_left _ _ hK.ne']
  rw [hratio]
  exact mixingFactor_sublinear_reduction hs hA0 hCs hα0 hα1

/-- Contact elasticity of the force of addiction,
`ε_{C^s} = (C^s / λ) (∂λ / ∂C^s) = (a C^a + s̃ C^r) / C̄`. -/
def contactElasticity (q : BehavioralParams) (Cs s a st : ℝ) : ℝ :=
  (a * staticAddictedContact q + st * staticReformedContact q) / meanContact q s a st Cs

/-- Definitional expansion of `contactElasticity`. -/
lemma contactElasticity_def (q : BehavioralParams) (Cs s a st : ℝ) :
    contactElasticity q Cs s a st =
      (a * staticAddictedContact q + st * staticReformedContact q) /
        meanContact q s a st Cs := rfl

/-- **Contact elasticity identity and strict sub-unit bound**: when `0 < s`, `0 < a`, `0 ≤ s̃`,
and `0 < C^s`, the logarithmic derivative `(C^s / λ) (∂λ / ∂C^s)` equals
`contactElasticity q Cs s a st` and lies strictly in `(0, 1)`. -/
theorem contactElasticity_eq {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {Cs s a st : ℝ}
    (hs : 0 < s) (ha : 0 < a) (hst : 0 ≤ st) (hCs : 0 < Cs) :
    Cs * ((p.β * reducingFn p st * a) *
      ((a * staticAddictedContact q + st * staticReformedContact q) /
        (meanContact q s a st Cs) ^ 2)) / forceOfAddiction p q Cs s a st =
      contactElasticity q Cs s a st ∧
    0 < contactElasticity q Cs s a st ∧
    contactElasticity q Cs s a st < 1 := by
  have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q :=
    weightedStaticContact_pos hq ha hst
  have hsCs : 0 < s * Cs := mul_pos hs hCs
  have hmean : 0 < meanContact q s a st Cs := by
    rw [meanContact_def]
    linarith
  have hK : p.β * reducingFn p st * a ≠ 0 :=
    (mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha).ne'
  have heq : Cs * ((p.β * reducingFn p st * a) *
      ((a * staticAddictedContact q + st * staticReformedContact q) /
        (meanContact q s a st Cs) ^ 2)) / forceOfAddiction p q Cs s a st =
      contactElasticity q Cs s a st := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq Cs s a st, mixingFactor_def,
      contactElasticity_def, ← mul_assoc Cs, mul_comm Cs (p.β * reducingFn p st * a),
      mul_assoc (p.β * reducingFn p st * a), mul_div_mul_left _ _ hK]
    field_simp [hCs.ne', hmean.ne']
  refine ⟨heq, div_pos hA0 hmean, ?_⟩
  rw [contactElasticity_def, div_lt_one hmean, meanContact_def]
  linarith

/-- Frequency-dependent force of addiction `λ_freq(C^s; s̃, a) = β g(s̃) a (C^s / C^{s*})`
without mean-contact denominator renormalization. -/
def frequencyForceOfAddiction (p : EpidemiologicalParams) (q : BehavioralParams)
    (Cs st a : ℝ) : ℝ :=
  p.β * reducingFn p st * a * (Cs / staticSusceptibleContact q)

/-- Definitional expansion of `frequencyForceOfAddiction`. -/
lemma frequencyForceOfAddiction_def (p : EpidemiologicalParams) (q : BehavioralParams)
    (Cs st a : ℝ) :
    frequencyForceOfAddiction p q Cs st a =
      p.β * reducingFn p st * a * (Cs / staticSusceptibleContact q) := rfl

/-- **Off-equilibrium proportional-mixing premium**: even at the static contact optimum
`C^s = C^{s*}`, conditional proportional mixing amplifies transmission over frequency-dependent
coupling by `M_static(a) = 1 / (1 - a (1 - ρ)) > 1` whenever `b^a < b^s` and `a ∈ (0, 1)`. -/
theorem proportional_mixing_static_premium {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (hba : q.ba < q.bs)
    {s a st : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hst : 0 ≤ st)
    (hsum : s + a + st = 1) :
    forceOfAddiction p q (staticSusceptibleContact q) s a st =
      frequencyForceOfAddiction p q (staticSusceptibleContact q) st a *
        (1 / (1 - a * (1 - activityRatio q))) ∧
    frequencyForceOfAddiction p q (staticSusceptibleContact q) st a <
      forceOfAddiction p q (staticSusceptibleContact q) s a st := by
  set c0 := staticSusceptibleContact q
  have hc0_ne : c0 ≠ 0 := (staticSusceptibleContact_pos hq).ne'
  have hfreq : frequencyForceOfAddiction p q c0 st a = p.β * reducingFn p st * a := by
    rw [frequencyForceOfAddiction_def, div_self hc0_ne, mul_one]
  have heq : forceOfAddiction p q c0 s a st =
      frequencyForceOfAddiction p q c0 st a * (1 / (1 - a * (1 - activityRatio q))) := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq c0 s a st,
      staticMixingFactor_eq hq hsum, hfreq]
  refine ⟨heq, ?_⟩
  have hK : 0 < frequencyForceOfAddiction p q c0 st a := by
    rw [hfreq]
    exact mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha0
  have hM : 1 < 1 / (1 - a * (1 - activityRatio q)) := by
    rw [← staticMixingFactor_eq hq hsum]
    exact one_lt_staticMixingFactor hq hba ha0 ha1 hsum
  calc
    frequencyForceOfAddiction p q c0 st a = frequencyForceOfAddiction p q c0 st a * 1 :=
      (mul_one _).symm
    _ < frequencyForceOfAddiction p q c0 st a * (1 / (1 - a * (1 - activityRatio q))) :=
      mul_lt_mul_of_pos_left hM hK
    _ = forceOfAddiction p q c0 s a st := heq.symm

/-- Sufficient condition from the rigorous contact reduction bound ensuring `M > 1` at the
optimal contact policy `C^{s*}(s, a, s̃; τ)` whenever `b^a < b^s` and `a > 0`. -/
theorem one_lt_mixingFactor_optimalContact {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) (hba : q.ba < q.bs)
    {s a st : ℝ} (hs : 0 ≤ s) (ha : 0 < a) (hst : 0 ≤ st) (hsum : s + a + st = 1)
    (hbound : 2 * valueDiffUpperBound p q q.τ * addictionProbLipschitzBound p q a st /
      flowUtilityStrongConcavity q <
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st)) :
    1 < mixingFactor q (optimalContact p q s a st q.τ) s a st := by
  have hA : 0 < a + st := by linarith
  have hmem := optimalContact_mem_Icc p hq hs ha.le hst hsum q.τ
  rw [one_lt_mixingFactor_iff hq hs ha.le hst hsum hA hmem.1]
  have hA0 : 0 < a * staticAddictedContact q + st * staticReformedContact q :=
    weightedStaticContact_pos hq ha hst
  have hLp_nonneg : 0 ≤ addictionProbLipschitzBound p q a st := by
    rw [addictionProbLipschitzBound_def]
    exact div_nonneg (mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha.le)
      hA0.le
  have hLp : addictionProb p q (staticSusceptibleContact q) s a st -
      addictionProb p q (optimalContact p q s a st q.τ) s a st ≤
      addictionProbLipschitzBound p q a st *
        (staticSusceptibleContact q - optimalContact p q s a st q.τ) := by
    have h1 := addictionProb_sub_le hp hq hs ha.le hst hA0 hmem.1 hmem.2
    have h2 := addictionProbIntervalLipschitz_le_bound hp hq hmem.1 hs ha.le hst hA0
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hmem.2))
  have hred : staticSusceptibleContact q - optimalContact p q s a st q.τ <
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) := by
    generalize hτ : q.τ = τ at hmem hLp hbound ⊢
    cases τ with
    | zero =>
      rw [optimalContact_zero, sub_self]
      have hrho : activityRatio q < 1 := (activityRatio_lt_one_iff hq).mpr hba
      exact div_pos (mul_pos (mul_pos (staticSusceptibleContact_pos hq) ha) (sub_pos.mpr hrho)) hA
    | succ k =>
      have hk : k ≤ k + 1 := Nat.le_succ k
      have hmax := isMaxOn_optimalContact p hq hs ha.le hst hsum k
      have hle := contactReduction_le hp hq hs ha.le hst hsum hk hmem hmax hLp_nonneg hLp
      exact hle.trans_lt hbound
  have hgap : staticSusceptibleContact q - criticalSusceptibleContact q a st =
      staticSusceptibleContact q * a * (1 - activityRatio q) / (a + st) := by
    rw [criticalSusceptibleContact_def]
    field_simp [hA.ne']
    ring
  linarith

/-- **Kernel co-movement ordering**: for any susceptible contact `C^s ≤ C^{s*}` with
`M(C^s; s, a, s̃) > 1`, frequency-dependent transmission scales at most at unity relative to the
classical baseline (`λ_freq / (β g(s̃) a) ≤ 1`), whereas conditional proportional mixing strictly
exceeds unity (`λ / (β g(s̃) a) > 1`), so `λ_freq < λ`. -/
theorem kernel_comovement_ordering {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {q : BehavioralParams} (hq : q.IsAdmissible) {s a st Cs : ℝ}
    (ha : 0 < a) (hst : 0 ≤ st) (hCs_le : Cs ≤ staticSusceptibleContact q)
    (hM : 1 < mixingFactor q Cs s a st) :
    frequencyForceOfAddiction p q Cs st a / (p.β * reducingFn p st * a) ≤ 1 ∧
    1 < forceOfAddiction p q Cs s a st / (p.β * reducingFn p st * a) ∧
    frequencyForceOfAddiction p q Cs st a < forceOfAddiction p q Cs s a st := by
  have hc0 : 0 < staticSusceptibleContact q := staticSusceptibleContact_pos hq
  have hK : 0 < p.β * reducingFn p st * a :=
    mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hst)) ha
  have h1 : frequencyForceOfAddiction p q Cs st a / (p.β * reducingFn p st * a) ≤ 1 := by
    rw [frequencyForceOfAddiction_def, mul_div_cancel_left₀ _ hK.ne']
    exact (div_le_one hc0).mpr hCs_le
  have h2 : 1 < forceOfAddiction p q Cs s a st / (p.β * reducingFn p st * a) := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq Cs s a st,
      mul_div_cancel_left₀ _ hK.ne']
    exact hM
  refine ⟨h1, h2, ?_⟩
  exact (div_lt_div_iff_of_pos_right hK).mp (lt_of_le_of_lt h1 h2)

/-! ### Subsection 6.5: Finite-population continuous-time Markov chain (CTMC) -/

/-- Normalized simplex vector `(S/N₀, A/N₀, R/N₀)` in `EuclideanSpace ℝ (Fin 3)` for a
finite-population state `x : CTMCState N0`. -/
def CTMCState.toSimplex {N0 : ℕ} (x : CTMCState N0) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(x.S : ℝ) / (N0 : ℝ), (x.A : ℝ) / (N0 : ℝ), (x.R : ℝ) / (N0 : ℝ)]

/-- Definitional expansion of `CTMCState.toSimplex`. -/
lemma CTMCState.toSimplex_def {N0 : ℕ} (x : CTMCState N0) :
    x.toSimplex = !₂[(x.S : ℝ) / (N0 : ℝ), (x.A : ℝ) / (N0 : ℝ), (x.R : ℝ) / (N0 : ℝ)] := rfl

@[simp, grind =]
lemma CTMCState.toSimplex_zero {N0 : ℕ} (x : CTMCState N0) :
    x.toSimplex 0 = (x.S : ℝ) / (N0 : ℝ) := rfl

@[simp, grind =]
lemma CTMCState.toSimplex_one {N0 : ℕ} (x : CTMCState N0) :
    x.toSimplex 1 = (x.A : ℝ) / (N0 : ℝ) := rfl

@[simp, grind =]
lemma CTMCState.toSimplex_two {N0 : ℕ} (x : CTMCState N0) :
    x.toSimplex 2 = (x.R : ℝ) / (N0 : ℝ) := rfl

/-- For any positive population size `N₀ > 0`, `x.toSimplex` belongs to `simplex3`. -/
lemma CTMCState.toSimplex_mem_simplex3 {N0 : ℕ} (hN : 0 < N0) (x : CTMCState N0) :
    x.toSimplex ∈ simplex3 := by
  rw [mem_simplex3_iff]
  simp only [CTMCState.toSimplex_zero, CTMCState.toSimplex_one, CTMCState.toSimplex_two]
  refine ⟨by positivity, by positivity, by positivity, ?_⟩
  have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : (x.S : ℝ) + (x.A : ℝ) + (x.R : ℝ) = (N0 : ℝ) := by
    exact_mod_cast x.sum_eq
  field_simp [hN_ne]
  exact hsum

/-- Initiation jump `S → A` on `CTMCState N0` (`(S, A, R) ↦ (S - 1, A + 1, R)` when `S > 0`). -/
def jumpInit {N0 : ℕ} (x : CTMCState N0) : CTMCState N0 :=
  if h : 0 < x.S then ⟨x.S - 1, x.A + 1, x.R, by have := x.sum_eq; omega⟩ else x

/-- Recovery jump `A → R` on `CTMCState N0` (`(S, A, R) ↦ (S, A - 1, R + 1)` when `A > 0`). -/
def jumpRec {N0 : ℕ} (x : CTMCState N0) : CTMCState N0 :=
  if h : 0 < x.A then ⟨x.S, x.A - 1, x.R + 1, by have := x.sum_eq; omega⟩ else x

/-- Relapse jump `R → A` on `CTMCState N0` (`(S, A, R) ↦ (S, A + 1, R - 1)` when `R > 0`). -/
def jumpRel {N0 : ℕ} (x : CTMCState N0) : CTMCState N0 :=
  if h : 0 < x.R then ⟨x.S, x.A + 1, x.R - 1, by have := x.sum_eq; omega⟩ else x

/-- Addicted turnover jump `A → S` on `CTMCState N0`
(`(S, A, R) ↦ (S + 1, A - 1, R)` when `A > 0`). -/
def jumpDeathA {N0 : ℕ} (x : CTMCState N0) : CTMCState N0 :=
  if h : 0 < x.A then ⟨x.S + 1, x.A - 1, x.R, by have := x.sum_eq; omega⟩ else x

/-- Reformed turnover jump `R → S` on `CTMCState N0`
(`(S, A, R) ↦ (S + 1, A, R - 1)` when `R > 0`). -/
def jumpDeathR {N0 : ℕ} (x : CTMCState N0) : CTMCState N0 :=
  if h : 0 < x.R then ⟨x.S + 1, x.A, x.R - 1, by have := x.sum_eq; omega⟩ else x

private lemma jumpInit_S {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.S) :
    (jumpInit x).S = x.S - 1 := by
  rw [jumpInit, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpInit_A {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.S) :
    (jumpInit x).A = x.A + 1 := by
  rw [jumpInit, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpInit_R {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.S) :
    (jumpInit x).R = x.R := by
  rw [jumpInit, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpRec_S {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.A) :
    (jumpRec x).S = x.S := by
  rw [jumpRec, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpRec_A {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.A) :
    (jumpRec x).A = x.A - 1 := by
  rw [jumpRec, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpRec_R {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.A) :
    (jumpRec x).R = x.R + 1 := by
  rw [jumpRec, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpRel_S {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.R) :
    (jumpRel x).S = x.S := by
  rw [jumpRel, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpRel_A {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.R) :
    (jumpRel x).A = x.A + 1 := by
  rw [jumpRel, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpRel_R {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.R) :
    (jumpRel x).R = x.R - 1 := by
  rw [jumpRel, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpDeathA_S {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.A) :
    (jumpDeathA x).S = x.S + 1 := by
  rw [jumpDeathA, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpDeathA_A {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.A) :
    (jumpDeathA x).A = x.A - 1 := by
  rw [jumpDeathA, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpDeathA_R {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.A) :
    (jumpDeathA x).R = x.R := by
  rw [jumpDeathA, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpDeathR_S {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.R) :
    (jumpDeathR x).S = x.S + 1 := by
  rw [jumpDeathR, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpDeathR_A {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.R) :
    (jumpDeathR x).A = x.A := by
  rw [jumpDeathR, dite_eq_left_of_eq_true (eq_true h)]

private lemma jumpDeathR_R {N0 : ℕ} {x : CTMCState N0} (h : 0 < x.R) :
    (jumpDeathR x).R = x.R - 1 := by
  rw [jumpDeathR, dite_eq_left_of_eq_true (eq_true h)]

/-- Post-jump target state `y_k(x)` for each of the five SAR CTMC transition channels. -/
def ctmcJumpTarget {N0 : ℕ} (x : CTMCState N0) : Fin 5 → CTMCState N0
  | 0 => jumpInit x
  | 1 => jumpRec x
  | 2 => jumpRel x
  | 3 => jumpDeathA x
  | 4 => jumpDeathR x

/-- Transition rate `q_k(x)` for each of the five SAR CTMC transition channels. -/
def ctmcJumpRate (N0 : ℕ) (p : EpidemiologicalParams) (lamRate : ℝ → ℝ → ℝ → ℝ)
    (x : CTMCState N0) : Fin 5 → ℝ
  | 0 => if 0 < x.S then lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * (x.S : ℝ)
         else 0
  | 1 => if 0 < x.A then p.γ * (x.A : ℝ) else 0
  | 2 => if 0 < x.R then p.φ * (x.toSimplex 2) * (x.A : ℝ) else 0
  | 3 => if 0 < x.A then p.μ * (x.A : ℝ) else 0
  | 4 => if 0 < x.R then p.μ * (x.R : ℝ) else 0

private lemma ctmcJumpRate_nonneg {N0 : ℕ} {p : EpidemiologicalParams} (hp : p.IsAdmissible)
    {lamRate : ℝ → ℝ → ℝ → ℝ}
    (hRate : ∀ s a st, 0 ≤ s → 0 ≤ a → 0 ≤ st → s + a + st = 1 → 0 ≤ lamRate s a st)
    (x : CTMCState N0) (k : Fin 5) :
    0 ≤ ctmcJumpRate N0 p lamRate x k := by
  fin_cases k
  · simp only [ctmcJumpRate]
    split_ifs with hS
    · have hN : 0 < N0 := by have := x.sum_eq; omega
      have hx := CTMCState.toSimplex_mem_simplex3 hN x
      exact mul_nonneg (hRate _ _ _ hx.1 hx.2.1 hx.2.2.1 hx.2.2.2) (Nat.cast_nonneg _)
    · exact le_rfl
  · simp only [ctmcJumpRate]
    split_ifs
    · exact mul_nonneg hp.gamma_pos.le (Nat.cast_nonneg _)
    · exact le_rfl
  · simp only [ctmcJumpRate]
    split_ifs with hR
    · have hN : 0 < N0 := by have := x.sum_eq; omega
      have hx := CTMCState.toSimplex_mem_simplex3 hN x
      exact mul_nonneg (mul_nonneg hp.phi_pos.le hx.2.2.1) (Nat.cast_nonneg _)
    · exact le_rfl
  · simp only [ctmcJumpRate]
    split_ifs
    · exact mul_nonneg hp.mu_pos.le (Nat.cast_nonneg _)
    · exact le_rfl
  · simp only [ctmcJumpRate]
    split_ifs
    · exact mul_nonneg hp.mu_pos.le (Nat.cast_nonneg _)
    · exact le_rfl

private lemma ctmcJumpRate_eq_zero_of_target_eq {N0 : ℕ} (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) {x : CTMCState N0} {k : Fin 5}
    (hk : ctmcJumpTarget x k = x) :
    ctmcJumpRate N0 p lamRate x k = 0 := by
  fin_cases k
  · simp only [ctmcJumpTarget] at hk
    simp only [ctmcJumpRate]
    split_ifs with hS
    · have h1 : (jumpInit x).S = x.S := congrArg CTMCState.S hk
      rw [jumpInit_S hS] at h1
      omega
    · rfl
  · simp only [ctmcJumpTarget] at hk
    simp only [ctmcJumpRate]
    split_ifs with hA
    · have h1 : (jumpRec x).A = x.A := congrArg CTMCState.A hk
      rw [jumpRec_A hA] at h1
      omega
    · rfl
  · simp only [ctmcJumpTarget] at hk
    simp only [ctmcJumpRate]
    split_ifs with hR
    · have h1 : (jumpRel x).R = x.R := congrArg CTMCState.R hk
      rw [jumpRel_R hR] at h1
      omega
    · rfl
  · simp only [ctmcJumpTarget] at hk
    simp only [ctmcJumpRate]
    split_ifs with hA
    · have h1 : (jumpDeathA x).S = x.S := congrArg CTMCState.S hk
      rw [jumpDeathA_S hA] at h1
      omega
    · rfl
  · simp only [ctmcJumpTarget] at hk
    simp only [ctmcJumpRate]
    split_ifs with hR
    · have h1 : (jumpDeathR x).S = x.S := congrArg CTMCState.S hk
      rw [jumpDeathR_S hR] at h1
      omega
    · rfl

/-- Conservative CTMC generator matrix on `CTMCState N0` for an arbitrary force-of-addiction rate
function `lamRate : ℝ → ℝ → ℝ → ℝ`, with the five population-conserving transitions: initiation
`S → A`, recovery `A → R`, relapse `R → A`, addicted death with susceptible replacement `A → S`,
and reformed death with susceptible replacement `R → S`. -/
def ctmcGenerator (N0 : ℕ) (p : EpidemiologicalParams) (lamRate : ℝ → ℝ → ℝ → ℝ) :
    Matrix (CTMCState N0) (CTMCState N0) ℝ :=
  fun x y ↦
    if x = y then -(∑ k : Fin 5, ctmcJumpRate N0 p lamRate x k)
    else ∑ k : Fin 5, if ctmcJumpTarget x k = y then ctmcJumpRate N0 p lamRate x k else 0

/-- Definitional expansion of `ctmcGenerator`. -/
lemma ctmcGenerator_def (N0 : ℕ) (p : EpidemiologicalParams) (lamRate : ℝ → ℝ → ℝ → ℝ) :
    ctmcGenerator N0 p lamRate = fun x y ↦
      if x = y then -(∑ k : Fin 5, ctmcJumpRate N0 p lamRate x k)
      else ∑ k : Fin 5, if ctmcJumpTarget x k = y then ctmcJumpRate N0 p lamRate x k else 0 := rfl

/-- Classical SAR CTMC generator with frequency-dependent initiation rate `β g(s̃) a`. -/
def classicalCTMCGenerator (p : EpidemiologicalParams) (N0 : ℕ) :
    Matrix (CTMCState N0) (CTMCState N0) ℝ :=
  ctmcGenerator N0 p fun _ a st ↦ p.β * reducingFn p st * a

/-- Adaptive behavioral SAR CTMC generator with conditional proportional-mixing initiation rate
`λ(C^{s*}(s, a, s̃; τ); s, a, s̃)`. -/
def adaptiveCTMCGenerator (p : EpidemiologicalParams) (q : BehavioralParams) (N0 : ℕ) :
    Matrix (CTMCState N0) (CTMCState N0) ℝ :=
  ctmcGenerator N0 p fun s a st ↦
    forceOfAddiction p q (optimalContact p q s a st q.τ) s a st

/-- **Off-diagonal nonnegativity**: for `x ≠ y`, every off-diagonal transition rate
`ctmcGenerator N0 p lamRate x y` is nonnegative whenever `lamRate ≥ 0` on `simplex3`. -/
theorem ctmcGenerator_offdiag_nonneg {N0 : ℕ} {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {lamRate : ℝ → ℝ → ℝ → ℝ}
    (hRate : ∀ s a st, 0 ≤ s → 0 ≤ a → 0 ≤ st → s + a + st = 1 → 0 ≤ lamRate s a st)
    {x y : CTMCState N0} (hxy : x ≠ y) :
    0 ≤ ctmcGenerator N0 p lamRate x y := by
  rw [ctmcGenerator_def]
  dsimp only
  split_ifs
  · exact absurd ‹x = y› hxy
  · refine Finset.sum_nonneg fun k _ ↦ ?_
    split_ifs
    · exact ctmcJumpRate_nonneg hp hRate x k
    · exact le_rfl

/-- **Conservative row-sum zero property**: for every state `x : CTMCState N0`, the row sum of
`ctmcGenerator N0 p lamRate` vanishes identically. -/
theorem ctmcGenerator_row_sum_zero (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ∑ y : CTMCState N0, ctmcGenerator N0 p lamRate x y = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hdiag : ctmcGenerator N0 p lamRate x x =
      -(∑ k : Fin 5, ctmcJumpRate N0 p lamRate x k) := by
    simp [ctmcGenerator]
  have hoff : ∑ y ∈ Finset.univ.erase x, ctmcGenerator N0 p lamRate x y =
      ∑ k : Fin 5, ctmcJumpRate N0 p lamRate x k := by
    have h1 : ∑ y ∈ Finset.univ.erase x, ctmcGenerator N0 p lamRate x y =
        ∑ y ∈ Finset.univ.erase x,
          ∑ k : Fin 5, if ctmcJumpTarget x k = y then ctmcJumpRate N0 p lamRate x k else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp [ctmcGenerator, hyx]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ctmcJumpTarget x k = x
    · have hzero : ∀ y ∈ Finset.univ.erase x,
          (if ctmcJumpTarget x k = y then ctmcJumpRate N0 p lamRate x k else 0) = 0 := by
        intro y hy
        have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        rw [hk]
        split_ifs with h
        · exact absurd h hyx
        · rfl
      rw [Finset.sum_eq_zero hzero, ctmcJumpRate_eq_zero_of_target_eq p lamRate hk]
    · have hmem : ctmcJumpTarget x k ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (ctmcJumpTarget x k)]
      · simp
      · intro y _ hyk
        split_ifs with h
        · exact absurd h.symm hyk
        · rfl
      · intro hnot
        exact absurd hmem hnot
  rw [hdiag, hoff, neg_add_cancel]

/-- **Canonical Markov generator**: whenever `lamRate ≥ 0` on `simplex3`,
`ctmcGenerator N0 p lamRate` is a `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_ctmcGenerator {N0 : ℕ} {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {lamRate : ℝ → ℝ → ℝ → ℝ}
    (hRate : ∀ s a st, 0 ≤ s → 0 ≤ a → 0 ≤ st → s + a + st = 1 → 0 ≤ lamRate s a st) :
    (ctmcGenerator N0 p lamRate).IsMarkovGenerator := by
  rw [Matrix.isMarkovGenerator_iff, Matrix.isMetzler_iff]
  exact ⟨fun _ _ hxy ↦ ctmcGenerator_offdiag_nonneg hp hRate hxy,
    ctmcGenerator_row_sum_zero N0 p lamRate⟩

/-- The classical SAR CTMC generator is a canonical `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_classicalCTMCGenerator {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) (N0 : ℕ) :
    (classicalCTMCGenerator p N0).IsMarkovGenerator :=
  isMarkovGenerator_ctmcGenerator hp fun _ _ _ _ ha hst _ ↦
    mul_nonneg (mul_nonneg hp.beta_pos.le (reducingFn_pos hp hst).le) ha

/-- The adaptive behavioral SAR CTMC generator is a canonical `Matrix.IsMarkovGenerator`. -/
theorem isMarkovGenerator_adaptiveCTMCGenerator {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible) (N0 : ℕ) :
    (adaptiveCTMCGenerator p q N0).IsMarkovGenerator :=
  isMarkovGenerator_ctmcGenerator hp fun _ _ _ hs ha hst hsum ↦
    forceOfAddiction_nonneg hp hq
      (optimalContact_mem_Icc p hq hs ha hst hsum q.τ).1 hs ha hst

/-- Continuous-time Markov transition semigroup `P(t) = exp(t Q)` associated with
`ctmcGenerator N0 p lamRate`. -/
def ctmcTransitionMatrix (N0 : ℕ) (p : EpidemiologicalParams) (lamRate : ℝ → ℝ → ℝ → ℝ)
    (t : ℝ) : Matrix (CTMCState N0) (CTMCState N0) ℝ :=
  NormedSpace.exp (t • ctmcGenerator N0 p lamRate)

/-- Definitional expansion of `ctmcTransitionMatrix`. -/
lemma ctmcTransitionMatrix_def (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    ctmcTransitionMatrix N0 p lamRate t = NormedSpace.exp (t • ctmcGenerator N0 p lamRate) := rfl

/-- **Chapman–Kolmogorov semigroup property**: `P(t + s) = P(t) * P(s)`. -/
theorem ctmcTransitionMatrix_add (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (t s : ℝ) :
    ctmcTransitionMatrix N0 p lamRate (t + s) =
      ctmcTransitionMatrix N0 p lamRate t * ctmcTransitionMatrix N0 p lamRate s := by
  rw [ctmcTransitionMatrix_def, ctmcTransitionMatrix_def, ctmcTransitionMatrix_def, add_smul]
  exact Matrix.exp_add_of_commute _ _
    (((Commute.refl (ctmcGenerator N0 p lamRate)).smul_left t).smul_right s)

/-- **Initial condition**: `P(0) = I`. -/
@[simp]
theorem ctmcTransitionMatrix_zero (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) :
    ctmcTransitionMatrix N0 p lamRate 0 = 1 := by
  rw [ctmcTransitionMatrix_def, zero_smul, NormedSpace.exp_zero]

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- **Kolmogorov forward differential equation**: `d/dt P(t) = P(t) * Q`. -/
theorem hasDerivAt_ctmcTransitionMatrix (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ctmcTransitionMatrix N0 p lamRate u)
      (ctmcTransitionMatrix N0 p lamRate t * ctmcGenerator N0 p lamRate) t :=
  hasDerivAt_exp_smul_const (𝕂 := ℝ) (ctmcGenerator N0 p lamRate) t

private def matrixEntryCLM {S : Type*} [Fintype S] (i j : S) : Matrix S S ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖
      rw [one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm A i j

/-- Entrywise Kolmogorov forward differential equation `d/dt P(t)_{x,y} = (P(t) Q)_{x,y}`. -/
theorem hasDerivAt_ctmcTransitionMatrix_apply (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x y : CTMCState N0) :
    HasDerivAt (fun u : ℝ ↦ ctmcTransitionMatrix N0 p lamRate u x y)
      ((ctmcTransitionMatrix N0 p lamRate t * ctmcGenerator N0 p lamRate) x y) t :=
  ((matrixEntryCLM x y).hasFDerivAt
    (x := ctmcTransitionMatrix N0 p lamRate t)).comp_hasDerivAt t
    (hasDerivAt_ctmcTransitionMatrix N0 p lamRate t)

/-- **Probability mass conservation**: every row of `P(t)` sums to `1` for all `t : ℝ`. -/
theorem ctmcTransitionMatrix_row_sum_one (N0 : ℕ) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (t : ℝ) (x : CTMCState N0) :
    ∑ y : CTMCState N0, ctmcTransitionMatrix N0 p lamRate t x y = 1 := by
  let f : ℝ → ℝ := fun u ↦ ∑ y : CTMCState N0, ctmcTransitionMatrix N0 p lamRate u x y
  have hderiv : ∀ u : ℝ, HasDerivAt f 0 u := by
    intro u
    have hsum : HasDerivAt f
        (∑ y : CTMCState N0,
          (ctmcTransitionMatrix N0 p lamRate u * ctmcGenerator N0 p lamRate) x y) u :=
      HasDerivAt.fun_sum fun y _ ↦ hasDerivAt_ctmcTransitionMatrix_apply N0 p lamRate u x y
    have hzero : ∑ y : CTMCState N0,
        (ctmcTransitionMatrix N0 p lamRate u * ctmcGenerator N0 p lamRate) x y = 0 := by
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [← Finset.mul_sum, ctmcGenerator_row_sum_zero N0 p lamRate z, mul_zero]
    exact hzero ▸ hsum
  have hdiff : Differentiable ℝ f := fun u ↦ (hderiv u).differentiableAt
  have hconst : f t = f 0 :=
    is_const_of_deriv_eq_zero hdiff (fun u ↦ (hderiv u).deriv) t 0
  change f t = 1
  rw [hconst]
  simp only [f, ctmcTransitionMatrix_zero]
  rw [Finset.sum_eq_single x]
  · exact Matrix.one_apply_eq x
  · intro y _ hyx
    exact Matrix.one_apply_ne hyx.symm
  · intro hx
    exact absurd (Finset.mem_univ x) hx

private lemma matrix_pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {B : Matrix S S ℝ} (hB : ∀ i j, 0 ≤ B i j) (k : ℕ) (i j : S) :
    0 ≤ (B ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (ih i m) (hB m j)

private lemma matrix_exp_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {B : Matrix S S ℝ} (hB : ∀ i j, 0 ≤ B i j) (i j : S) :
    0 ≤ NormedSpace.exp B i j := by
  have hsum : HasSum (fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • B ^ n) (NormedSpace.exp B) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) B
  have hmap := hsum.map (matrixEntryCLM i j).toAddMonoidHom (matrixEntryCLM i j).continuous
  have hentry : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * (B ^ n) i j)
      (NormedSpace.exp B i j) := by
    refine hmap.congr_fun fun n ↦ ?_
    change (matrixEntryCLM i j) (((n.factorial : ℝ)⁻¹) • B ^ n) =
      (n.factorial : ℝ)⁻¹ * (B ^ n) i j
    rw [map_smul, smul_eq_mul]
    rfl
  exact hentry.nonneg fun n ↦ mul_nonneg (by positivity) (matrix_pow_nonneg hB n i j)

/-- **Entrywise nonnegativity of transition probabilities**: for all `t ≥ 0` and all states
`x, y : CTMCState N0`, `0 ≤ P(t)_{x,y}` whenever `lamRate ≥ 0` on `simplex3`. -/
theorem ctmcTransitionMatrix_nonneg {N0 : ℕ} {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {lamRate : ℝ → ℝ → ℝ → ℝ}
    (hRate : ∀ s a st, 0 ≤ s → 0 ≤ a → 0 ≤ st → s + a + st = 1 → 0 ≤ lamRate s a st)
    {t : ℝ} (ht : 0 ≤ t) (x y : CTMCState N0) :
    0 ≤ ctmcTransitionMatrix N0 p lamRate t x y := by
  set Q := ctmcGenerator N0 p lamRate
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : CTMCState N0 ↦ |Q z z|)
  have hM_ge : ∀ z : CTMCState N0, -M ≤ Q z z := by
    intro z
    have hle : |Q z z| ≤ M :=
      Finset.le_sup' (fun w : CTMCState N0 ↦ |Q w w|) (Finset.mem_univ z)
    linarith [neg_abs_le (Q z z)]
  set B : Matrix (CTMCState N0) (CTMCState N0) ℝ := t • Q + (t * M) • (1 : Matrix _ _ ℝ)
  have hB_nonneg : ∀ z w : CTMCState N0, 0 ≤ B z w := by
    intro z w
    by_cases hzw : z = w
    · subst hzw
      simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq,
        mul_one]
      have hsum : 0 ≤ Q z z + M := by linarith [hM_ge z]
      nlinarith
    · simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply_ne hzw, mul_zero, add_zero]
      exact mul_nonneg ht (ctmcGenerator_offdiag_nonneg hp hRate hzw)
  have hsplit : t • Q = (-(t * M)) • (1 : Matrix (CTMCState N0) (CTMCState N0) ℝ) + B := by
    ext z w
    simp [B]
  have hcomm : Commute ((-(t * M)) • (1 : Matrix (CTMCState N0) (CTMCState N0) ℝ)) B :=
    (Commute.one_left B).smul_left (-(t * M))
  rw [ctmcTransitionMatrix_def, hsplit, Matrix.exp_add_of_commute _ _ hcomm]
  have hdiag : (-(t * M)) • (1 : Matrix (CTMCState N0) (CTMCState N0) ℝ) =
      Matrix.diagonal (fun _ : CTMCState N0 ↦ -(t * M)) := by
    ext z w
    by_cases hzw : z = w <;> simp [hzw]
  rw [hdiag, Matrix.exp_diagonal, Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [Matrix.diagonal_apply_eq]
    have hpi : NormedSpace.exp (fun _ : CTMCState N0 ↦ -(t * M)) x =
        NormedSpace.exp (-(t * M)) :=
      NormedSpace.map_exp (Pi.evalRingHom (fun _ : CTMCState N0 ↦ ℝ) x) (continuous_apply x) _
    rw [hpi, ← Real.exp_eq_exp_ℝ]
    exact mul_nonneg (Real.exp_pos _).le (matrix_exp_nonneg hB_nonneg x y)
  · intro z _ hzx
    simp [Matrix.diagonal_apply_ne' _ hzx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

end OperatorNorm

/-- **Canonical row-stochastic transition matrix**: for every `t ≥ 0` and `lamRate ≥ 0` on
`simplex3`, `ctmcTransitionMatrix N0 p lamRate t` is a `ProbabilityTheory.IsStochasticMatrix`. -/
theorem isStochasticMatrix_ctmcTransitionMatrix {N0 : ℕ} {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {lamRate : ℝ → ℝ → ℝ → ℝ}
    (hRate : ∀ s a st, 0 ≤ s → 0 ≤ a → 0 ≤ st → s + a + st = 1 → 0 ≤ lamRate s a st)
    {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.IsStochasticMatrix (ctmcTransitionMatrix N0 p lamRate t) :=
  Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_ctmcGenerator hp hRate) ht

/-- **Canonical matrix transition semigroup**: `t : ℝ≥0 ↦ ctmcTransitionMatrix N0 p lamRate t` is
a `ProbabilityTheory.IsMatrixTransitionSemigroup`. -/
theorem isMatrixTransitionSemigroup_ctmcTransitionMatrix {N0 : ℕ} {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {lamRate : ℝ → ℝ → ℝ → ℝ}
    (hRate : ∀ s a st, 0 ≤ s → 0 ≤ a → 0 ≤ st → s + a + st = 1 → 0 ≤ lamRate s a st) :
    ProbabilityTheory.IsMatrixTransitionSemigroup
      (fun t : NNReal ↦ ctmcTransitionMatrix N0 p lamRate t) :=
  (isMarkovGenerator_ctmcGenerator hp hRate).isMatrixTransitionSemigroup_exp_smul

private lemma jumpDrift_zero {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ctmcJumpRate N0 p lamRate x 0 • ((ctmcJumpTarget x 0).toSimplex - x.toSimplex) =
      !₂[-(lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0),
        lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0, 0] := by
  have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  by_cases hS : 0 < x.S
  · have hr : ctmcJumpRate N0 p lamRate x 0 =
        lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * (x.S : ℝ) := by
      simp only [ctmcJumpRate]
      split_ifs
      rfl
    have hd0 : (ctmcJumpTarget x 0).toSimplex 0 - x.toSimplex 0 = -1 / (N0 : ℝ) := by
      simp only [ctmcJumpTarget, CTMCState.toSimplex_zero, jumpInit_S hS,
        Nat.cast_sub hS, Nat.cast_one]
      field_simp [hN_ne]
      ring
    have hd1 : (ctmcJumpTarget x 0).toSimplex 1 - x.toSimplex 1 = 1 / (N0 : ℝ) := by
      simp only [ctmcJumpTarget, CTMCState.toSimplex_one, jumpInit_A hS,
        Nat.cast_add, Nat.cast_one]
      field_simp [hN_ne]
      ring
    have hd2 : (ctmcJumpTarget x 0).toSimplex 2 - x.toSimplex 2 = 0 := by
      simp only [ctmcJumpTarget, CTMCState.toSimplex_two, jumpInit_R hS, sub_self]
    rw [PiLp.ext_iff]
    intro i
    fin_cases i
    · change ctmcJumpRate N0 p lamRate x 0 * ((ctmcJumpTarget x 0).toSimplex 0 - x.toSimplex 0) =
        -(lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0)
      rw [hr, hd0, CTMCState.toSimplex_zero]
      field_simp [hN_ne]
    · change ctmcJumpRate N0 p lamRate x 0 * ((ctmcJumpTarget x 0).toSimplex 1 - x.toSimplex 1) =
        lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0
      rw [hr, hd1, CTMCState.toSimplex_zero]
      field_simp [hN_ne]
    · change ctmcJumpRate N0 p lamRate x 0 * ((ctmcJumpTarget x 0).toSimplex 2 - x.toSimplex 2) = 0
      rw [hr, hd2, mul_zero]
  · have hS0 : x.S = 0 := Nat.eq_zero_of_not_pos hS
    ext i
    fin_cases i <;> dsimp <;> simp [ctmcJumpRate, hS0]

private lemma jumpDrift_one {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ctmcJumpRate N0 p lamRate x 1 • ((ctmcJumpTarget x 1).toSimplex - x.toSimplex) =
      !₂[0, -(p.γ * x.toSimplex 1), p.γ * x.toSimplex 1] := by
  have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ctmcJumpRate, ctmcJumpTarget, CTMCState.toSimplex_one]
  ext i
  fin_cases i <;> dsimp <;> split_ifs with hA
  · simp [jumpRec_S hA]
  · simp
  · rw [jumpRec_A hA, Nat.cast_sub hA, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.A = 0 := Nat.eq_zero_of_not_pos hA; simp [h0]
  · rw [jumpRec_R hA, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.A = 0 := Nat.eq_zero_of_not_pos hA; simp [h0]

private lemma jumpDrift_two {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ctmcJumpRate N0 p lamRate x 2 • ((ctmcJumpTarget x 2).toSimplex - x.toSimplex) =
      !₂[0, p.φ * x.toSimplex 2 * x.toSimplex 1, -(p.φ * x.toSimplex 2 * x.toSimplex 1)] := by
  have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ctmcJumpRate, ctmcJumpTarget, CTMCState.toSimplex_one, CTMCState.toSimplex_two]
  ext i
  fin_cases i <;> dsimp <;> split_ifs with hR
  · simp [jumpRel_S hR]
  · simp
  · rw [jumpRel_A hR, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.R = 0 := Nat.eq_zero_of_not_pos hR; simp [h0]
  · rw [jumpRel_R hR, Nat.cast_sub hR, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.R = 0 := Nat.eq_zero_of_not_pos hR; simp [h0]

private lemma jumpDrift_three {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ctmcJumpRate N0 p lamRate x 3 • ((ctmcJumpTarget x 3).toSimplex - x.toSimplex) =
      !₂[p.μ * x.toSimplex 1, -(p.μ * x.toSimplex 1), 0] := by
  have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ctmcJumpRate, ctmcJumpTarget, CTMCState.toSimplex_one]
  ext i
  fin_cases i <;> dsimp <;> split_ifs with hA
  · rw [jumpDeathA_S hA, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.A = 0 := Nat.eq_zero_of_not_pos hA; simp [h0]
  · rw [jumpDeathA_A hA, Nat.cast_sub hA, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.A = 0 := Nat.eq_zero_of_not_pos hA; simp [h0]
  · simp [jumpDeathA_R hA]
  · simp

private lemma jumpDrift_four {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ctmcJumpRate N0 p lamRate x 4 • ((ctmcJumpTarget x 4).toSimplex - x.toSimplex) =
      !₂[p.μ * x.toSimplex 2, 0, -(p.μ * x.toSimplex 2)] := by
  have hN_ne : (N0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [ctmcJumpRate, ctmcJumpTarget, CTMCState.toSimplex_two]
  ext i
  fin_cases i <;> dsimp <;> split_ifs with hR
  · rw [jumpDeathR_S hR, Nat.cast_add, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.R = 0 := Nat.eq_zero_of_not_pos hR; simp [h0]
  · simp [jumpDeathR_A hR]
  · simp
  · rw [jumpDeathR_R hR, Nat.cast_sub hR, Nat.cast_one]
    field_simp [hN_ne]; ring
  · have h0 : x.R = 0 := Nat.eq_zero_of_not_pos hR; simp [h0]

/-- **Exact mean-field drift identity**: for every population size `N₀ > 0` and every state
`x : CTMCState N0`, the expected infinitesimal drift vector of `ctmcGenerator N0 p lamRate`
on the normalized simplex `x.toSimplex = (s, a, s̃)` equals the mean-field SAR ODE vector field
identically. -/
theorem ctmc_expected_drift_eq {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) :
    ∑ y : CTMCState N0, ctmcGenerator N0 p lamRate x y • (y.toSimplex - x.toSimplex) =
      !₂[
        p.μ - lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 -
          p.μ * x.toSimplex 0,
        lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 +
          p.φ * x.toSimplex 2 * x.toSimplex 1 - (p.μ + p.γ) * x.toSimplex 1,
        p.γ * x.toSimplex 1 - p.φ * x.toSimplex 2 * x.toSimplex 1 - p.μ * x.toSimplex 2
      ] := by
  have hsplit : ∑ y : CTMCState N0,
      ctmcGenerator N0 p lamRate x y • (y.toSimplex - x.toSimplex) =
      ∑ k : Fin 5,
        ctmcJumpRate N0 p lamRate x k • ((ctmcJumpTarget x k).toSimplex - x.toSimplex) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), sub_self, smul_zero, zero_add]
    have h1 : ∑ y ∈ Finset.univ.erase x,
        ctmcGenerator N0 p lamRate x y • (y.toSimplex - x.toSimplex) =
        ∑ y ∈ Finset.univ.erase x, ∑ k : Fin 5,
          if ctmcJumpTarget x k = y then
            ctmcJumpRate N0 p lamRate x k • ((ctmcJumpTarget x k).toSimplex - x.toSimplex)
          else 0 := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      rw [ctmcGenerator_def]
      dsimp only
      split_ifs
      · exact absurd ‹x = y› hyx
      · rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs with hk
        · rw [hk]
        · simp
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : ctmcJumpTarget x k = x
    · have hzero : ∀ y ∈ Finset.univ.erase x,
          (if ctmcJumpTarget x k = y then
            ctmcJumpRate N0 p lamRate x k • ((ctmcJumpTarget x k).toSimplex - x.toSimplex)
          else 0) = 0 := by
        intro y hy
        have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
        rw [hk]
        split_ifs with h
        · exact absurd h hyx
        · rfl
      rw [Finset.sum_eq_zero hzero, hk, sub_self, smul_zero]
    · have hmem : ctmcJumpTarget x k ∈ Finset.univ.erase x :=
        Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (ctmcJumpTarget x k)]
      · simp
      · intro y _ hyk
        split_ifs with h
        · exact absurd h.symm hyk
        · rfl
      · intro hnot
        exact absurd hmem hnot
  rw [hsplit, Fin.sum_univ_five, jumpDrift_zero hN, jumpDrift_one hN, jumpDrift_two hN,
    jumpDrift_three hN, jumpDrift_four hN]
  have hsum : x.toSimplex 0 + x.toSimplex 1 + x.toSimplex 2 = 1 :=
    (CTMCState.toSimplex_mem_simplex3 hN x).2.2.2
  ext i
  fin_cases i
  · change -(lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0) +
        0 + 0 + p.μ * x.toSimplex 1 + p.μ * x.toSimplex 2 =
      p.μ - lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 -
        p.μ * x.toSimplex 0
    linear_combination p.μ * hsum
  · change lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 +
        -(p.γ * x.toSimplex 1) + p.φ * x.toSimplex 2 * x.toSimplex 1 +
        -(p.μ * x.toSimplex 1) + 0 =
      lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 +
        p.φ * x.toSimplex 2 * x.toSimplex 1 - (p.μ + p.γ) * x.toSimplex 1
    ring
  · change 0 + p.γ * x.toSimplex 1 + -(p.φ * x.toSimplex 2 * x.toSimplex 1) + 0 +
        -(p.μ * x.toSimplex 2) =
      p.γ * x.toSimplex 1 - p.φ * x.toSimplex 2 * x.toSimplex 1 - p.μ * x.toSimplex 2
    ring

/-- Exact mean-field drift identity for the classical SAR CTMC: the expected infinitesimal drift
at `x : CTMCState N0` (`N₀ > 0`) equals `classicalVectorField p x.toSimplex`. -/
theorem classicalCTMC_expected_drift_eq {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (x : CTMCState N0) :
    ∑ y : CTMCState N0, classicalCTMCGenerator p N0 x y • (y.toSimplex - x.toSimplex) =
      classicalVectorField p x.toSimplex := by
  rw [classicalCTMCGenerator, ctmc_expected_drift_eq hN]
  ext i
  fin_cases i <;>
    simp [classicalVectorField_zero, classicalVectorField_one, classicalVectorField_two] <;> ring

/-- Exact mean-field drift identity for the adaptive behavioral SAR CTMC at `x : CTMCState N0`
(`N₀ > 0`). -/
theorem adaptiveCTMC_expected_drift_eq {N0 : ℕ} (hN : 0 < N0) (p : EpidemiologicalParams)
    (q : BehavioralParams) (x : CTMCState N0) :
    ∑ y : CTMCState N0, adaptiveCTMCGenerator p q N0 x y • (y.toSimplex - x.toSimplex) =
      !₂[
        p.μ - forceOfAddiction p q
          (optimalContact p q (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) q.τ)
          (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 - p.μ * x.toSimplex 0,
        forceOfAddiction p q
          (optimalContact p q (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) q.τ)
          (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * x.toSimplex 0 +
          p.φ * x.toSimplex 2 * x.toSimplex 1 - (p.μ + p.γ) * x.toSimplex 1,
        p.γ * x.toSimplex 1 - p.φ * x.toSimplex 2 * x.toSimplex 1 - p.μ * x.toSimplex 2
      ] :=
  ctmc_expected_drift_eq hN p _ x

/-- **Mean-field drift convergence as `N₀ → ∞`**: along any sequence of population sizes
`N₀(k) → ∞` and states `x(k) : CTMCState (N₀ k)` with `(x k).toSimplex → z`, the expected
infinitesimal drift of the classical CTMC converges to `classicalVectorField p z`. -/
theorem tendsto_classicalCTMC_expected_drift (p : EpidemiologicalParams)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (x : ∀ k, CTMCState (N k))
    {z : EuclideanSpace ℝ (Fin 3)} (hz : Tendsto (fun k ↦ (x k).toSimplex) atTop (𝓝 z))
    (hz2 : 1 + p.ν * z 2 ≠ 0) :
    Tendsto (fun k ↦ ∑ y : CTMCState (N k),
        classicalCTMCGenerator p (N k) (x k) y • (y.toSimplex - (x k).toSimplex))
      atTop (𝓝 (classicalVectorField p z)) := by
  have hev : (fun k ↦ ∑ y : CTMCState (N k),
      classicalCTMCGenerator p (N k) (x k) y • (y.toSimplex - (x k).toSimplex)) =ᶠ[atTop]
      fun k ↦ classicalVectorField p (x k).toSimplex := by
    filter_upwards [hN.eventually_gt_atTop 0] with k hk
    exact classicalCTMC_expected_drift_eq hk p (x k)
  refine Tendsto.congr' hev.symm ?_
  have hz0 : Tendsto (fun k ↦ (x k).toSimplex 0) atTop (𝓝 (z 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).tendsto z |>.comp hz
  have hz1 : Tendsto (fun k ↦ (x k).toSimplex 1) atTop (𝓝 (z 1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).tendsto z |>.comp hz
  have hz2' : Tendsto (fun k ↦ (x k).toSimplex 2) atTop (𝓝 (z 2)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).tendsto z |>.comp hz
  have hg : Tendsto (fun k ↦ reducingFn p ((x k).toSimplex 2)) atTop (𝓝 (reducingFn p (z 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add (tendsto_const_nhds.mul hz2')) hz2
  have hc0 : Tendsto (fun k ↦ classicalVectorField p (x k).toSimplex 0) atTop
      (𝓝 (classicalVectorField p z 0)) := by
    simp only [classicalVectorField_zero]
    exact (tendsto_const_nhds.sub (((tendsto_const_nhds.mul hg).mul hz0).mul hz1)).sub
      (tendsto_const_nhds.mul hz0)
  have hc1 : Tendsto (fun k ↦ classicalVectorField p (x k).toSimplex 1) atTop
      (𝓝 (classicalVectorField p z 1)) := by
    simp only [classicalVectorField_one]
    exact ((((tendsto_const_nhds.mul hg).mul hz0).mul hz1).add
      ((tendsto_const_nhds.mul hz2').mul hz1)).sub (tendsto_const_nhds.mul hz1)
  have hc2 : Tendsto (fun k ↦ classicalVectorField p (x k).toSimplex 2) atTop
      (𝓝 (classicalVectorField p z 2)) := by
    simp only [classicalVectorField_two]
    exact ((tendsto_const_nhds.mul hz1).sub ((tendsto_const_nhds.mul hz2').mul hz1)).sub
      (tendsto_const_nhds.mul hz2')
  have hpi : Tendsto
      (fun k ↦ (EuclideanSpace.equiv (Fin 3) ℝ) (classicalVectorField p (x k).toSimplex))
      atTop (𝓝 ((EuclideanSpace.equiv (Fin 3) ℝ) (classicalVectorField p z))) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact hc2
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _).comp hpi

private lemma ctmcGenerator_initJump_eq {N0 : ℕ} (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) (hS : 0 < x.S) :
    ctmcGenerator N0 p lamRate x (x.initJump hS) =
      lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * (x.S : ℝ) := by
  have hne : x ≠ x.initJump hS := x.ne_initJump hS
  rw [ctmcGenerator_def]
  dsimp only
  split_ifs
  · exact absurd ‹x = x.initJump hS› hne
  · rw [Fin.sum_univ_five]
    have h0 : (if ctmcJumpTarget x 0 = x.initJump hS then
        ctmcJumpRate N0 p lamRate x 0 else 0) =
        lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * (x.S : ℝ) := by
      have ht : ctmcJumpTarget x 0 = x.initJump hS := by
        change jumpInit x = x.initJump hS
        ext
        · exact (jumpInit_S hS).trans (CTMCState.initJump_S x hS).symm
        · exact (jumpInit_A hS).trans (CTMCState.initJump_A x hS).symm
        · exact (jumpInit_R hS).trans (CTMCState.initJump_R x hS).symm
      split_ifs
      simp only [ctmcJumpRate]
      split_ifs
      rfl
    have h1 : (if ctmcJumpTarget x 1 = x.initJump hS then
        ctmcJumpRate N0 p lamRate x 1 else 0) = 0 := by
      split_ifs with ht
      · by_cases hA : 0 < x.A
        · have hS1 : (jumpRec x).S = (x.initJump hS).S := congrArg CTMCState.S ht
          rw [jumpRec_S hA, CTMCState.initJump_S] at hS1
          omega
        · simp [ctmcJumpRate, hA]
      · rfl
    have h2 : (if ctmcJumpTarget x 2 = x.initJump hS then
        ctmcJumpRate N0 p lamRate x 2 else 0) = 0 := by
      split_ifs with ht
      · by_cases hR : 0 < x.R
        · have hS1 : (jumpRel x).S = (x.initJump hS).S := congrArg CTMCState.S ht
          rw [jumpRel_S hR, CTMCState.initJump_S] at hS1
          omega
        · simp [ctmcJumpRate, hR]
      · rfl
    have h3 : (if ctmcJumpTarget x 3 = x.initJump hS then
        ctmcJumpRate N0 p lamRate x 3 else 0) = 0 := by
      split_ifs with ht
      · by_cases hA : 0 < x.A
        · have hS1 : (jumpDeathA x).S = (x.initJump hS).S := congrArg CTMCState.S ht
          rw [jumpDeathA_S hA, CTMCState.initJump_S] at hS1
          omega
        · simp [ctmcJumpRate, hA]
      · rfl
    have h4 : (if ctmcJumpTarget x 4 = x.initJump hS then
        ctmcJumpRate N0 p lamRate x 4 else 0) = 0 := by
      split_ifs with ht
      · by_cases hR : 0 < x.R
        · have hS1 : (jumpDeathR x).S = (x.initJump hS).S := congrArg CTMCState.S ht
          rw [jumpDeathR_S hR, CTMCState.initJump_S] at hS1
          omega
        · simp [ctmcJumpRate, hR]
      · rfl
    rw [h0, h1, h2, h3, h4, add_zero, add_zero, add_zero, add_zero]

private lemma neg_ctmcGenerator_diag_eq {N0 : ℕ} (p : EpidemiologicalParams)
    (lamRate : ℝ → ℝ → ℝ → ℝ) (x : CTMCState N0) (hS : 0 < x.S) :
    -ctmcGenerator N0 p lamRate x x =
      lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * (x.S : ℝ) +
        (ctmcJumpRate N0 p lamRate x 1 + ctmcJumpRate N0 p lamRate x 2 +
          ctmcJumpRate N0 p lamRate x 3 + ctmcJumpRate N0 p lamRate x 4) := by
  rw [ctmcGenerator_def]
  dsimp only
  split_ifs with hxx
  · rw [neg_neg, Fin.sum_univ_five]
    have h0 : ctmcJumpRate N0 p lamRate x 0 =
        lamRate (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) * (x.S : ℝ) := by
      simp only [ctmcJumpRate]
      split_ifs
      rfl
    rw [h0]
    ring
  · exact absurd rfl hxx

/-- **Stochastic initiation jump-rate and next-jump probability dominance**: for any state
`x : CTMCState N0` with `S > 0` and `A > 0`, whenever `M(C^{s*}; s, a, s̃) > 1`, both the
initiation jump rate `Q_adap(x, y_init)` and the next-jump initiation probability
`Q_adap(x, y_init) / (-Q_adap(x, x))` strictly exceed those of the classical chain. -/
theorem adaptiveInitJumpRate_gt_classical {N0 : ℕ} {p : EpidemiologicalParams}
    (hp : p.IsAdmissible) {q : BehavioralParams} (hq : q.IsAdmissible)
    (x : CTMCState N0) (hS : 0 < x.S) (hA : 0 < x.A)
    (hM : 1 < mixingFactor q
      (optimalContact p q (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) q.τ)
      (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2)) :
    classicalCTMCGenerator p N0 x (x.initJump hS) <
      adaptiveCTMCGenerator p q N0 x (x.initJump hS) ∧
    classicalCTMCGenerator p N0 x (x.initJump hS) / (-classicalCTMCGenerator p N0 x x) <
      adaptiveCTMCGenerator p q N0 x (x.initJump hS) / (-adaptiveCTMCGenerator p q N0 x x) := by
  have hN : 0 < N0 := by have := x.sum_eq; omega
  have hx := CTMCState.toSimplex_mem_simplex3 hN x
  set s := x.toSimplex 0
  set a := x.toSimplex 1
  set st := x.toSimplex 2
  set Cs := optimalContact p q s a st q.τ
  have ha_pos : 0 < a := div_pos (Nat.cast_pos.mpr hA) (Nat.cast_pos.mpr hN)
  have hxS_pos : (0 : ℝ) < x.S := Nat.cast_pos.mpr hS
  have hrate_cl_pos : 0 < (p.β * reducingFn p st * a) * (x.S : ℝ) :=
    mul_pos (mul_pos (mul_pos hp.beta_pos (reducingFn_pos hp hx.2.2.1)) ha_pos) hxS_pos
  have hrate_ad_eq : forceOfAddiction p q Cs s a st * (x.S : ℝ) =
      ((p.β * reducingFn p st * a) * (x.S : ℝ)) * mixingFactor q Cs s a st := by
    rw [forceOfAddiction_eq_classical_mul_mixingFactor p hq Cs s a st]
    ring
  have hrate_lt : (p.β * reducingFn p st * a) * (x.S : ℝ) <
      forceOfAddiction p q Cs s a st * (x.S : ℝ) := by
    rw [hrate_ad_eq]
    exact lt_mul_of_one_lt_right hrate_cl_pos hM
  have hcl_jump : classicalCTMCGenerator p N0 x (x.initJump hS) =
      (p.β * reducingFn p st * a) * (x.S : ℝ) :=
    ctmcGenerator_initJump_eq p _ x hS
  have had_jump : adaptiveCTMCGenerator p q N0 x (x.initJump hS) =
      forceOfAddiction p q Cs s a st * (x.S : ℝ) :=
    ctmcGenerator_initJump_eq p _ x hS
  refine ⟨by rw [hcl_jump, had_jump]; exact hrate_lt, ?_⟩
  set D : ℝ := ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 1 +
    ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 2 +
    ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 3 +
    ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 4
  have hD_pos : 0 < D := by
    have h1 : 0 < ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 1 := by
      simp only [ctmcJumpRate]
      split_ifs
      exact mul_pos hp.gamma_pos (Nat.cast_pos.mpr hA)
    have h2 : 0 ≤ ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 2 :=
      ctmcJumpRate_nonneg hp (fun _ _ _ _ _ _ _ ↦ le_rfl) x 2
    have h3 : 0 ≤ ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 3 :=
      ctmcJumpRate_nonneg hp (fun _ _ _ _ _ _ _ ↦ le_rfl) x 3
    have h4 : 0 ≤ ctmcJumpRate N0 p (fun _ _ _ ↦ 0) x 4 :=
      ctmcJumpRate_nonneg hp (fun _ _ _ _ _ _ _ ↦ le_rfl) x 4
    linarith
  have hcl_diag : -classicalCTMCGenerator p N0 x x =
      (p.β * reducingFn p st * a) * (x.S : ℝ) + D := by
    rw [classicalCTMCGenerator, neg_ctmcGenerator_diag_eq p _ x hS]
    rfl
  have had_diag : -adaptiveCTMCGenerator p q N0 x x =
      forceOfAddiction p q Cs s a st * (x.S : ℝ) + D := by
    rw [adaptiveCTMCGenerator, neg_ctmcGenerator_diag_eq p _ x hS]
    rfl
  rw [hcl_jump, had_jump, hcl_diag, had_diag]
  have hden1 : 0 < (p.β * reducingFn p st * a) * (x.S : ℝ) + D := by linarith
  have hden2 : 0 < forceOfAddiction p q Cs s a st * (x.S : ℝ) + D := by linarith
  rw [div_lt_div_iff₀ hden1 hden2]
  have hcross : (p.β * reducingFn p st * a) * (x.S : ℝ) * D <
      forceOfAddiction p q Cs s a st * (x.S : ℝ) * D :=
    mul_lt_mul_of_pos_right hrate_lt hD_pos
  linarith

/-- Non-vacuity witness at the baseline parameterization (`β = 0.009`, `κ = 0.285`, `γ = 0.0027`,
`φ = 0.0044`, `μ = 0.00015`, `ν = 0.8`, `b^s = b^r = 10`, `b^a = 6.67`, `γ_u = 0.25`, `δ = 0.9999`,
`τ = 12`, `N₀ = 1500`, `(S, A, R) = (384, 322, 794)`): verifies joint hypothesis satisfiability
for the mechanistic decomposition and finite-population CTMC theorems. -/
theorem baseline_mechanism_and_ctmc_witness :
    let p : EpidemiologicalParams := ⟨0.009, 0.285, 0.0027, 0.0044, 0.00015, 0.8⟩
    let q : BehavioralParams := ⟨10.0, 6.67, 10.0, 0.25, 0.9999, 12⟩
    let x : CTMCState 1500 := ⟨384, 322, 794, by norm_num⟩
    p.IsAdmissible ∧ q.IsAdmissible ∧ q.ba < q.bs ∧
      0 < x.S ∧ 0 < x.A ∧
      1 < mixingFactor q (staticSusceptibleContact q)
        (x.toSimplex 0) (x.toSimplex 1) (x.toSimplex 2) := by
  intro p q x
  have hp : p.IsAdmissible := by simp [p]; norm_num
  have hq : q.IsAdmissible := by simp [q]; norm_num
  have hba : q.ba < q.bs := by simp [q]; norm_num
  have hS : 0 < x.S := by simp [x]
  have hA : 0 < x.A := by simp [x]
  have hsum : x.toSimplex 0 + x.toSimplex 1 + x.toSimplex 2 = 1 :=
    (CTMCState.toSimplex_mem_simplex3 (by norm_num) x).2.2.2
  have ha0 : 0 < x.toSimplex 1 := by
    change 0 < ((322 : ℕ) : ℝ) / ((1500 : ℕ) : ℝ)
    norm_num
  have ha1 : x.toSimplex 1 < 1 := by
    change ((322 : ℕ) : ℝ) / ((1500 : ℕ) : ℝ) < 1
    norm_num
  exact ⟨hp, hq, hba, hS, hA, one_lt_staticMixingFactor hq hba ha0 ha1 hsum⟩

end

end Papers.arxiv_2607_00421
