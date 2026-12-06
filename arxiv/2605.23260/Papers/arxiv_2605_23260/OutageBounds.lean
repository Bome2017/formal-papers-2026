module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, "MISO
   Downlink with Fluid Antenna Multiple Access", arXiv:2605.23260 (v1),
   https://arxiv.org/abs/2605.23260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_23260.StatisticalSIR

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Independence.Basic

/-!
# FAMA Port Selection, Outage Bounds, and Large-Port Exponential Scaling

This module formalizes the $N$-port FAMA port-selection mechanism, outage probability, upper and
lower outage bounds under arbitrary cross-port dependence, limiting benchmarks (single-port,
fully correlated, and independent ports), and the large-$N$ exponential approximation from
Section IV.B, Section IV.D, Section IV.E.1, and Appendices D–F of Papazafeiropoulos,
*"MISO Downlink with Fluid Antenna Multiple Access"* (`arXiv:2605.23260v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2605_23260.famaEffectiveSIR` and
  `Papers.arxiv_2605_23260.famaOutageProb`:
  effective FAMA SIR $\Gamma_u = \max_{1 \le k \le N} X_{u,k}$ and outage probability
  $P_{\mathrm{out}}(\gamma) = \Pr\{\Gamma_u < \gamma\}$.
* `Papers.arxiv_2605_23260.famaOutageProb_le_inf`,
  `Papers.arxiv_2605_23260.famaOutageProb_le_of_eq_marginal`:
  general intersection upper bound $P_{\mathrm{out}}(\gamma) \le \min_k \Pr\{X_{u,k} < \gamma\}$
  and identical-marginal specialization $P_{\mathrm{out}}(\gamma) \le F_X(\gamma)$.
* `Papers.arxiv_2605_23260.famaOutageProb_ge_sub_sum`,
  `Papers.arxiv_2605_23260.famaOutageProb_ge_of_eq_marginal`:
  union-bound lower bound
  $P_{\mathrm{out}}(\gamma) \ge 1 - \sum_{k=1}^N (1 - \Pr\{X_{u,k} < \gamma\})$ and
  identical-marginal specialization $P_{\mathrm{out}}(\gamma) \ge 1 - N (1 - F_X(\gamma))$.
* `Papers.arxiv_2605_23260.famaOutageProb_bounds_betaPrime`,
  `Papers.arxiv_2605_23260.famaOutageProb_bounds_scheme`:
  two-sided outage bounds for Beta-prime per-port SIR under MRT and ZF.
* `Papers.arxiv_2605_23260.famaOutageProb_finOne`,
  `Papers.arxiv_2605_23260.famaOutageProb_eq_of_ae_eq`,
  `Papers.arxiv_2605_23260.famaOutageProb_eq_pow_of_iIndepFun`:
  limiting benchmarks (single-port $N=1$, fully correlated ports attaining $F_X(\gamma)$, and
  independent ports yielding $F_X(\gamma)^N$).
* `Papers.arxiv_2605_23260.famaLargeNExpApprox`,
  `Papers.arxiv_2605_23260.mrtLargeNExpApprox`,
  `Papers.arxiv_2605_23260.zfLargeNExpApprox`,
  `Papers.arxiv_2605_23260.one_sub_mul_one_sub_le_famaLargeNExpApprox`,
  `Papers.arxiv_2605_23260.famaLargeNExpApprox_sub_linear_le`,
  `Papers.arxiv_2605_23260.pow_le_famaLargeNExpApprox`,
  `Papers.arxiv_2605_23260.mrtLargeNExpApprox_lt_zfLargeNExpApprox`:
  large-$N$ exponential approximation and regime comparisons.

## Source correspondence

* Section IV.B, Eqs. (40)–(41): `famaEffectiveSIR`, `famaOutageProb`,
  `famaOutageProb_eq_prob_iInter`.
* Section IV.D, Theorem 1 (`Prop1`) & Appendix D: `famaOutageProb_le_marginal`,
  `famaOutageProb_le_inf`, `famaOutageProb_le_of_eq_marginal`,
  `famaOutageProb_le_singlePortOutage`.
* Section IV.D, Theorem 2 (`Prop2`) & Appendix E: `famaOutageProb_ge_sub_sum`,
  `famaOutageProb_ge_of_eq_marginal`, `famaOutageProb_ge_singlePortOutage`.
* Section IV.D, Corollary 1 & Remarks 2–3: `famaOutageProb_bounds_betaPrime`,
  `famaOutageProb_bounds_scheme`, `famaOutageProb_finOne`, `famaOutageProb_eq_of_ae_eq`,
  `famaOutageProb_eq_pow_of_iIndepFun`, `one_sub_mul_one_sub_le_pow`,
  `counterexample_indep_gt_lower_bound`.
* Section IV.E.1, Proposition 1 (`lem1`), Corollaries 2–3 & Appendix F:
  `famaLargeNExpApprox`, `exp_neg_sub_one_sub_bounds`, `isEquivalent_exp_neg_one_sub`,
  `one_sub_mul_one_sub_le_famaLargeNExpApprox`, `famaLargeNExpApprox_sub_linear_le`,
  `pow_le_famaLargeNExpApprox`, `mrtLargeNExpApprox_lt_zfLargeNExpApprox`,
  `counterexample_fully_correlated_gt_famaLargeNExpApprox`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

namespace Papers.arxiv_2605_23260

/-! ### 1. FAMA Port Selection and Effective SIR (Section IV.B) -/

/-- Effective FAMA SIR $\Gamma_u = \max_{1 \le k \le N} X_{u,k}$ obtained by selecting the port
with the strongest instantaneous SIR across $N \ge 1$ ports. -/
@[expose, nolint defsWithUnderscore]
def famaEffectiveSIR {Ω : Type*} {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun k ↦ X k ω)

/-- Definitional unfolding of `famaEffectiveSIR`. -/
theorem famaEffectiveSIR_def {Ω : Type*} {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) :
    famaEffectiveSIR X = fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ X k ω) := rfl

/-- Pointwise evaluation of `famaEffectiveSIR`. -/
@[simp]
theorem famaEffectiveSIR_apply {Ω : Type*} {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (ω : Ω) :
    famaEffectiveSIR X ω = Finset.univ.sup' Finset.univ_nonempty (fun k ↦ X k ω) := rfl

/-- Each per-port SIR is bounded above by the selected effective SIR $\Gamma_u$. -/
theorem le_famaEffectiveSIR {Ω : Type*} {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (k : Fin N)
    (ω : Ω) : X k ω ≤ famaEffectiveSIR X ω :=
  Finset.le_sup' (fun j ↦ X j ω) (Finset.mem_univ k)

/-- The event $\{\Gamma_u < \gamma\}$ holds at $\omega$ if and only if every port $k$ satisfies
$X_{u,k}(\omega) < \gamma$. -/
theorem famaEffectiveSIR_lt_iff {Ω : Type*} {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (ω : Ω)
    (gamma : ℝ) : famaEffectiveSIR X ω < gamma ↔ ∀ k : Fin N, X k ω < gamma := by
  simp

/-- The complementary event $\{\gamma \le \Gamma_u\}$ holds at $\omega$ if and only if at least
one port $k$ satisfies $\gamma \le X_{u,k}(\omega)$. -/
theorem le_famaEffectiveSIR_iff {Ω : Type*} {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (ω : Ω)
    (gamma : ℝ) : gamma ≤ famaEffectiveSIR X ω ↔ ∃ k : Fin N, gamma ≤ X k ω := by
  simp

/-- For a single-port antenna ($N = 1$), `famaEffectiveSIR` reduces to `X 0`. -/
theorem famaEffectiveSIR_finOne {Ω : Type*} (X : Fin 1 → Ω → ℝ) (ω : Ω) :
    famaEffectiveSIR X ω = X 0 ω := by
  simp

/-- If every per-port SIR $X_{u,k}$ is measurable, then $\Gamma_u = \max_k X_{u,k}$ is
measurable. -/
theorem measurable_famaEffectiveSIR {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {X : Fin N → Ω → ℝ} (hX : ∀ k, Measurable (X k)) : Measurable (famaEffectiveSIR X) := by
  refine measurable_of_Iio fun gamma ↦ ?_
  have hpre : famaEffectiveSIR X ⁻¹' Iio gamma = ⋂ k : Fin N, {ω | X k ω < gamma} := by
    ext ω
    simp
  rw [hpre]
  exact MeasurableSet.iInter fun k ↦ measurableSet_lt (hX k) measurable_const

/-- If every per-port SIR $X_{u,k}$ is a.e.-measurable with respect to $P$, then
$\Gamma_u = \max_k X_{u,k}$ is null-measurable with respect to $P$. -/
theorem nullMeasurable_famaEffectiveSIR {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) :
    NullMeasurable (famaEffectiveSIR X) P := by
  refine nullMeasurable_of_Iio fun gamma ↦ ?_
  have hpre : famaEffectiveSIR X ⁻¹' Iio gamma = ⋂ k : Fin N, {ω | X k ω < gamma} := by
    ext ω
    simp
  rw [hpre]
  exact NullMeasurableSet.iInter fun k ↦
    (hX k).nullMeasurable (measurableSet_Iio : MeasurableSet (Iio gamma))

/-- FAMA outage probability $P_{\mathrm{out}}(\gamma) = \Pr\{\Gamma_u < \gamma\}$ over $N \ge 1$
fluid-antenna ports. -/
@[expose, nolint defsWithUnderscore]
def famaOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ} [NeZero N]
    (X : Fin N → Ω → ℝ) (gamma : ℝ) : ℝ :=
  P.real {ω | famaEffectiveSIR X ω < gamma}

/-- Definitional unfolding of `famaOutageProb`. -/
theorem famaOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ} [NeZero N]
    (X : Fin N → Ω → ℝ) (gamma : ℝ) :
    famaOutageProb P X gamma = P.real {ω | famaEffectiveSIR X ω < gamma} := rfl

/-- The FAMA outage probability is nonnegative. -/
theorem famaOutageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ} [NeZero N]
    (X : Fin N → Ω → ℝ) (gamma : ℝ) : 0 ≤ famaOutageProb P X gamma :=
  measureReal_nonneg

/-- On a probability space, the FAMA outage probability is at most $1$. -/
theorem famaOutageProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (gamma : ℝ) :
    famaOutageProb P X gamma ≤ 1 :=
  measureReal_le_one

/-- Monotonicity of the FAMA outage probability in the SIR threshold $\gamma$. -/
theorem famaOutageProb_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) {gamma₁ gamma₂ : ℝ}
    (hgam : gamma₁ ≤ gamma₂) :
    famaOutageProb P X gamma₁ ≤ famaOutageProb P X gamma₂ :=
  measureReal_mono fun _ hω ↦ lt_of_lt_of_le hω hgam

/-- Intersection-event formula for the FAMA outage probability:
$P_{\mathrm{out}}(\gamma) = \Pr\left(\bigcap_{k=1}^N \{X_{u,k} < \gamma\}\right)$. -/
theorem famaOutageProb_eq_prob_iInter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {N : ℕ}
    [NeZero N] (X : Fin N → Ω → ℝ) (gamma : ℝ) :
    famaOutageProb P X gamma = P.real (⋂ k : Fin N, {ω | X k ω < gamma}) := by
  have heq : {ω | famaEffectiveSIR X ω < gamma} = ⋂ k : Fin N, {ω | X k ω < gamma} := by
    ext ω
    simp
  rw [famaOutageProb, heq]

/-- Complementary non-outage probability identity:
$1 - P_{\mathrm{out}}(\gamma) = \Pr\left(\bigcup_{k=1}^N \{X_{u,k} \ge \gamma\}\right)$. -/
theorem one_sub_famaOutageProb_eq_prob_iUnion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (gamma : ℝ) :
    1 - famaOutageProb P X gamma = P.real (⋃ k : Fin N, {ω | gamma ≤ X k ω}) := by
  have hnull : NullMeasurableSet {ω | famaEffectiveSIR X ω < gamma} P :=
    (nullMeasurable_famaEffectiveSIR hX) measurableSet_Iio
  have hcompl : {ω | famaEffectiveSIR X ω < gamma}ᶜ = ⋃ k : Fin N, {ω | gamma ≤ X k ω} := by
    ext ω
    simp
  rw [famaOutageProb, ← probReal_compl_eq_one_sub₀ hnull, hcompl]

/-! ### 2. Upper and Lower Outage Bounds (Section IV.D & Appendices D–E) -/

/-- For any single port $j$, $P_{\mathrm{out}}(\gamma) \le \Pr\{X_{u,j} < \gamma\}$. -/
theorem famaOutageProb_le_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (gamma : ℝ) (j : Fin N) :
    famaOutageProb P X gamma ≤ P.real {ω | X j ω < gamma} := by
  rw [famaOutageProb_eq_prob_iInter]
  exact measureReal_mono (Set.iInter_subset _ j)

/-- General intersection upper bound on the FAMA outage probability: for arbitrary dependence
across ports, $P_{\mathrm{out}}(\gamma) \le \min_{1 \le k \le N} \Pr\{X_{u,k} < \gamma\}$. -/
theorem famaOutageProb_le_inf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (gamma : ℝ) :
    famaOutageProb P X gamma ≤
      Finset.univ.inf' Finset.univ_nonempty (fun k ↦ P.real {ω | X k ω < gamma}) :=
  Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ famaOutageProb_le_marginal P X gamma j

/-- Identical-marginal upper bound on the FAMA outage probability: if every port has common outage
probability $F_X$ at threshold $\gamma$, then $P_{\mathrm{out}}(\gamma) \le F_X$. -/
theorem famaOutageProb_le_of_eq_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {N : ℕ} [NeZero N] (X : Fin N → Ω → ℝ) (gamma F_X : ℝ)
    (hFX : ∀ k : Fin N, P.real {ω | X k ω < gamma} = F_X) :
    famaOutageProb P X gamma ≤ F_X := by
  have h := famaOutageProb_le_marginal P X gamma 0
  rwa [hFX 0] at h

/-- Upper bound on the FAMA outage probability for per-port Beta-prime laws $\beta'(a, b)$ at
threshold $\gamma > 0$. -/
theorem famaOutageProb_le_singlePortOutage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : ∀ k : Fin N, HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure a b) P) :
    famaOutageProb P X gamma ≤ singlePortOutage a b gamma :=
  famaOutageProb_le_of_eq_marginal P X gamma (singlePortOutage a b gamma) fun k ↦
    prob_lt_eq_singlePortOutage ha hb hgamma (hX k)

/-- General union-bound lower bound on the FAMA outage probability: for arbitrary dependence across
ports, $P_{\mathrm{out}}(\gamma) \ge 1 - \sum_{k=1}^N (1 - \Pr\{X_{u,k} < \gamma\})$. -/
theorem famaOutageProb_ge_sub_sum {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (gamma : ℝ) :
    1 - ∑ k : Fin N, (1 - P.real {ω | X k ω < gamma}) ≤ famaOutageProb P X gamma := by
  have hUnion :
      P.real (⋃ k : Fin N, {ω | gamma ≤ X k ω}) ≤ ∑ k : Fin N, P.real {ω | gamma ≤ X k ω} :=
    measureReal_iUnion_fintype_le (μ := P) fun k ↦ {ω | gamma ≤ X k ω}
  have hcompl (k : Fin N) : P.real {ω | gamma ≤ X k ω} = 1 - P.real {ω | X k ω < gamma} := by
    have hnull : NullMeasurableSet {ω | X k ω < gamma} P :=
      (hX k).nullMeasurable (measurableSet_Iio : MeasurableSet (Iio gamma))
    have hset : {ω | X k ω < gamma}ᶜ = {ω | gamma ≤ X k ω} := by
      ext ω
      simp
    rw [← hset, probReal_compl_eq_one_sub₀ hnull]
  simp_rw [hcompl] at hUnion
  rw [← one_sub_famaOutageProb_eq_prob_iUnion P hX gamma] at hUnion
  linarith

/-- Identical-marginal union-bound lower bound on the FAMA outage probability: if every port has
common outage probability $F_X$ at threshold $\gamma$, then
$P_{\mathrm{out}}(\gamma) \ge 1 - N (1 - F_X)$. -/
theorem famaOutageProb_ge_of_eq_marginal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (X k) P) (gamma F_X : ℝ)
    (hFX : ∀ k : Fin N, P.real {ω | X k ω < gamma} = F_X) :
    1 - (N : ℝ) * (1 - F_X) ≤ famaOutageProb P X gamma := by
  have h := famaOutageProb_ge_sub_sum P hX gamma
  simp_rw [hFX, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h

/-- Union-bound lower bound on the FAMA outage probability for per-port Beta-prime laws
$\beta'(a, b)$ at threshold $\gamma > 0$. -/
theorem famaOutageProb_ge_singlePortOutage {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : ∀ k : Fin N, HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure a b) P) :
    1 - (N : ℝ) * (1 - singlePortOutage a b gamma) ≤ famaOutageProb P X gamma :=
  famaOutageProb_ge_of_eq_marginal P (fun k ↦ (hX k).aemeasurable) gamma
    (singlePortOutage a b gamma) fun k ↦ prob_lt_eq_singlePortOutage ha hb hgamma (hX k)

/-- Two-sided bounds on the FAMA outage probability for any SIR threshold $\gamma > 0$ and
identically distributed Beta-prime per-port SIRs $X_{u,k} \sim \beta'(a, b)$:
$1 - N (1 - I_{\gamma / (1 + \gamma)}(a, b)) \le P_{\mathrm{out}}(\gamma) \le
I_{\gamma / (1 + \gamma)}(a, b)$. -/
theorem famaOutageProb_bounds_betaPrime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hX : ∀ k : Fin N, HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure a b) P) :
    1 - (N : ℝ) * (1 - singlePortOutage a b gamma) ≤ famaOutageProb P X gamma ∧
      famaOutageProb P X gamma ≤ singlePortOutage a b gamma :=
  ⟨famaOutageProb_ge_singlePortOutage P ha hb hgamma hX,
    famaOutageProb_le_singlePortOutage P ha hb hgamma hX⟩

/-- Unified two-sided FAMA outage bounds across MRT and ZF precoding via `schemeSirCdf`. -/
theorem famaOutageProb_bounds_scheme {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (scheme : PrecoderScheme) {M U L N : ℕ} [NeZero N]
    (hU : 1 ≤ U) (hUM : U ≤ M) (hL : 1 ≤ L) {gamma : ℝ} (hgamma : 0 < gamma)
    {X : Fin N → Ω → ℝ}
    (hX : ∀ k : Fin N,
      HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure (effectiveDim scheme M U : ℝ) (L : ℝ)) P) :
    1 - (N : ℝ) * (1 - schemeSirCdf scheme M U L gamma) ≤ famaOutageProb P X gamma ∧
      famaOutageProb P X gamma ≤ schemeSirCdf scheme M U L gamma := by
  have ha : (0 : ℝ) < (effectiveDim scheme M U : ℝ) := by
    exact_mod_cast effectiveDim_pos scheme hU hUM
  have hb : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  simpa only [schemeSirCdf_def] using famaOutageProb_bounds_betaPrime P ha hb hgamma hX

/-! ### 3. Limiting Benchmarks: Single-Port, Fully Correlated, and Independent Ports -/

/-- Single-port baseline: for $N = 1$, the FAMA outage probability coincides with the single-port
outage probability. -/
theorem famaOutageProb_finOne {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Fin 1 → Ω → ℝ) (gamma : ℝ) :
    famaOutageProb P X gamma = P.real {ω | X 0 ω < gamma} := by
  simp [famaOutageProb]

/-- Fully correlated benchmark: when all ports agree almost surely with the reference port, the
FAMA outage probability attains the single-port upper bound $\Pr\{X_{u,0} < \gamma\}$. -/
theorem famaOutageProb_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ}
    (hcorr : ∀ k : Fin N, X k =ᵐ[P] X 0) (gamma : ℝ) :
    famaOutageProb P X gamma = P.real {ω | X 0 ω < gamma} := by
  have hae : {ω | famaEffectiveSIR X ω < gamma} =ᵐ[P] {ω | X 0 ω < gamma} := by
    have hall : ∀ᵐ ω ∂P, ∀ k : Fin N, X k ω = X 0 ω := ae_all_iff.mpr hcorr
    filter_upwards [hall] with ω hω
    exact ⟨fun h ↦ (famaEffectiveSIR_lt_iff X ω gamma).mp h 0,
      fun h ↦ (famaEffectiveSIR_lt_iff X ω gamma).mpr fun k ↦ by rwa [hω k]⟩
  rw [famaOutageProb, measureReal_congr hae]

/-- Independent-port benchmark: if the per-port SIRs $\{X_{u,k}\}_{k=1}^N$ are mutually independent
(`iIndepFun X P`), then $P_{\mathrm{out}}(\gamma) = \prod_{k=1}^N \Pr\{X_{u,k} < \gamma\}$. -/
theorem famaOutageProb_eq_prod_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (gamma : ℝ) :
    famaOutageProb P X gamma = ∏ k : Fin N, P.real {ω | X k ω < gamma} := by
  have hs : ∀ k : Fin N,
      MeasurableSet[(inferInstance : MeasurableSpace ℝ).comap (X k)] {ω | X k ω < gamma} :=
    fun k ↦ ⟨Iio gamma, measurableSet_Iio, rfl⟩
  have hmeas : P (⋂ k : Fin N, {ω | X k ω < gamma}) = ∏ k : Fin N, P {ω | X k ω < gamma} :=
    hIndep.meas_iInter hs
  rw [famaOutageProb_eq_prob_iInter, measureReal_def, hmeas, ENNReal.toReal_prod]
  rfl

/-- Under mutual independence and identical marginal outage probability $F_X$, the FAMA outage
probability equals $F_X^N$. -/
theorem famaOutageProb_eq_pow_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P) (gamma F_X : ℝ)
    (hFX : ∀ k : Fin N, P.real {ω | X k ω < gamma} = F_X) :
    famaOutageProb P X gamma = F_X ^ N := by
  rw [famaOutageProb_eq_prod_of_iIndepFun P hIndep gamma]
  simp [hFX]

/-- Independent-port Beta-prime benchmark: $P_{\mathrm{out}}^{\mathrm{ind}}(\gamma) =
[I_{\gamma / (1 + \gamma)}(a, b)]^N$. -/
theorem famaOutageProb_eq_pow_singlePortOutage_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} {a b gamma : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hgamma : 0 < gamma)
    (hIndep : iIndepFun X P)
    (hX : ∀ k : Fin N, HasLaw (X k) (TauCeti.Probability.betaPrimeMeasure a b) P) :
    famaOutageProb P X gamma = singlePortOutage a b gamma ^ N :=
  famaOutageProb_eq_pow_of_iIndepFun P hIndep gamma (singlePortOutage a b gamma) fun k ↦
    prob_lt_eq_singlePortOutage ha hb hgamma (hX k)

/-- Bernoulli inequality placing the independent-port benchmark $F_X^N$ between the union-bound
lower bound $1 - N (1 - F_X)$ and the single-port upper bound $F_X$ whenever $F_X \in [0, 1]$ and
$N \ge 1$. -/
theorem one_sub_mul_one_sub_le_pow {N : ℕ} (hN : 1 ≤ N) {F_X : ℝ} (hF0 : 0 ≤ F_X)
    (hF1 : F_X ≤ 1) : 1 - (N : ℝ) * (1 - F_X) ≤ F_X ^ N ∧ F_X ^ N ≤ F_X := by
  have h1 : ∀ n : ℕ, 1 - (n : ℝ) * (1 - F_X) ≤ F_X ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul : (1 - (k : ℝ) * (1 - F_X)) * F_X ≤ F_X ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih hF0
      have hsq : 0 ≤ (k : ℝ) * (1 - F_X) ^ 2 := mul_nonneg hk (sq_nonneg _)
      push_cast
      nlinarith
  have h2 : F_X ^ N ≤ F_X := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [pow_add, pow_one]
    exact mul_le_of_le_one_left hF0 (pow_le_one₀ hF0 hF1)
  exact ⟨h1 N, h2⟩

/-- Strict separation at $N = 2$ and $F_X = 1/2$: the independent-port benchmark $F_X^N = 1/4$ lies
strictly between the linear union-bound lower bound $0$ and the single-port upper bound $1/2$. -/
theorem counterexample_indep_gt_lower_bound :
    1 - (2 : ℝ) * (1 - (1 / 2 : ℝ)) < (1 / 2 : ℝ) ^ 2 ∧ (1 / 2 : ℝ) ^ 2 < (1 / 2 : ℝ) := by
  norm_num

/-! ### 4. Large-$N$ Exponential Approximation (Section IV.E.1 & Appendix F) -/

/-- Large-$N$ exponential FAMA outage approximation $\exp(-N (1 - F_X(\gamma)))$. -/
@[expose, nolint defsWithUnderscore]
def famaLargeNExpApprox (N : ℕ) (F_X : ℝ) : ℝ :=
  Real.exp (-(N : ℝ) * (1 - F_X))

/-- Definitional unfolding of `famaLargeNExpApprox`. -/
theorem famaLargeNExpApprox_def (N : ℕ) (F_X : ℝ) :
    famaLargeNExpApprox N F_X = Real.exp (-(N : ℝ) * (1 - F_X)) := rfl

/-- The large-$N$ exponential approximation is strictly positive. -/
theorem famaLargeNExpApprox_pos (N : ℕ) (F_X : ℝ) : 0 < famaLargeNExpApprox N F_X :=
  Real.exp_pos _

/-- Whenever $F_X \le 1$, `famaLargeNExpApprox N F_X ≤ 1`. -/
theorem famaLargeNExpApprox_le_one (N : ℕ) {F_X : ℝ} (hF : F_X ≤ 1) :
    famaLargeNExpApprox N F_X ≤ 1 := by
  rw [famaLargeNExpApprox, Real.exp_le_one_iff]
  nlinarith [show (0 : ℝ) ≤ (N : ℝ) from Nat.cast_nonneg N]

/-- Large-$N$ FAMA outage approximation under MRT precoding:
$\exp(-N (1 - I_{\gamma/(1+\gamma)}(M, L)))$. -/
@[expose, nolint defsWithUnderscore]
def mrtLargeNExpApprox (M L N : ℕ) (gamma : ℝ) : ℝ :=
  famaLargeNExpApprox N (mrtSirCdf M L gamma)

/-- Definitional unfolding of `mrtLargeNExpApprox`. -/
theorem mrtLargeNExpApprox_def (M L N : ℕ) (gamma : ℝ) :
    mrtLargeNExpApprox M L N gamma = famaLargeNExpApprox N (mrtSirCdf M L gamma) := rfl

/-- Large-$N$ FAMA outage approximation under ZF precoding:
$\exp(-N (1 - I_{\gamma/(1+\gamma)}(M - U + 1, L)))$. -/
@[expose, nolint defsWithUnderscore]
def zfLargeNExpApprox (M U L N : ℕ) (gamma : ℝ) : ℝ :=
  famaLargeNExpApprox N (zfSirCdf M U L gamma)

/-- Definitional unfolding of `zfLargeNExpApprox`. -/
theorem zfLargeNExpApprox_def (M U L N : ℕ) (gamma : ℝ) :
    zfLargeNExpApprox M U L N gamma = famaLargeNExpApprox N (zfSirCdf M U L gamma) := rfl

private lemma one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  linarith [Real.add_one_le_exp (-x)]

/-- Quantitative second-order exponential error bound: for every $x \ge 0$,
$0 \le \exp(-x) - (1 - x) \le x^2 / 2$. -/
theorem exp_neg_sub_one_sub_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.exp (-x) - (1 - x) ∧ Real.exp (-x) - (1 - x) ≤ x ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (one_sub_le_exp_neg x), ?_⟩
  let h : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt h (t - 1 + Real.exp (-t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        (((hasDerivAt_id t).pow 2).div_const 2)
      refine hp.congr_deriv ?_
      simp [sub_eq_add_neg]
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    convert h1.sub h2 using 1
    ring
  have hmono : MonotoneOn h (Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun t _ ↦ ?_) (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · exact (((continuous_const.sub continuous_id).add
        ((continuous_pow 2).div_const 2)).sub
          (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
    · exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · have ht0 := interior_subset ht
      rw [(hderiv t ht0).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0x : h 0 ≤ h x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [h, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0x
  linarith

/-- First-order equivalence $\exp(-x) \sim 1 - x$ as $x \to 0$. -/
theorem isEquivalent_exp_neg_one_sub :
    (fun x : ℝ ↦ Real.exp (-x)) ~[𝓝 0] (fun x : ℝ ↦ 1 - x) := by
  have hne : ∀ᶠ x : ℝ in 𝓝 0, (1 - x) ≠ 0 := by
    have hlt : ∀ᶠ x : ℝ in 𝓝 0, x < 1 :=
      (continuous_id.tendsto 0).eventually (Iio_mem_nhds one_pos)
    filter_upwards [hlt] with x hx using sub_ne_zero.mpr hx.ne'
  have hlim : Tendsto (fun x : ℝ ↦ Real.exp (-x) / (1 - x)) (𝓝 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-x) / (1 - x)) 0 :=
      (Real.continuous_exp.comp continuous_neg).continuousAt.div
        (continuous_const.sub continuous_id).continuousAt (by norm_num)
    simpa using hcont.tendsto
  exact Asymptotics.isEquivalent_iff_tendsto_one hne |>.mpr hlim

/-- For any $N$ and single-port CDF $F_X$, the linear union-bound lower bound
$1 - N (1 - F_X)$ is bounded above by the exponential approximation $\exp(-N (1 - F_X))$. -/
theorem one_sub_mul_one_sub_le_famaLargeNExpApprox (N : ℕ) (F_X : ℝ) :
    1 - (N : ℝ) * (1 - F_X) ≤ famaLargeNExpApprox N F_X := by
  simpa only [famaLargeNExpApprox, neg_mul] using one_sub_le_exp_neg ((N : ℝ) * (1 - F_X))

/-- Quadratic accuracy bound between the exponential approximation and linear lower bound: when
$F_X \le 1$, $0 \le \exp(-N (1 - F_X)) - (1 - N (1 - F_X)) \le (N (1 - F_X))^2 / 2$. -/
theorem famaLargeNExpApprox_sub_linear_le (N : ℕ) {F_X : ℝ} (hF : F_X ≤ 1) :
    0 ≤ famaLargeNExpApprox N F_X - (1 - (N : ℝ) * (1 - F_X)) ∧
      famaLargeNExpApprox N F_X - (1 - (N : ℝ) * (1 - F_X)) ≤
        ((N : ℝ) * (1 - F_X)) ^ 2 / 2 := by
  have hx : 0 ≤ (N : ℝ) * (1 - F_X) := mul_nonneg (Nat.cast_nonneg N) (sub_nonneg.mpr hF)
  simpa only [famaLargeNExpApprox, neg_mul] using exp_neg_sub_one_sub_bounds hx

/-- In the independent-port regime, $[F_X(\gamma)]^N \le \exp(-N (1 - F_X(\gamma)))$ for all
$F_X(\gamma) \ge 0$ and $N \in \mathbb{N}$. -/
theorem pow_le_famaLargeNExpApprox (N : ℕ) {F_X : ℝ} (hF0 : 0 ≤ F_X) :
    F_X ^ N ≤ famaLargeNExpApprox N F_X := by
  have h1 : F_X ^ N ≤ (Real.exp (-(1 - F_X))) ^ N :=
    pow_le_pow_left₀ hF0 (by linarith [one_sub_le_exp_neg (1 - F_X)]) N
  refine h1.trans_eq ?_
  rw [← Real.exp_nat_mul, famaLargeNExpApprox]
  ring_nf

/-- Under independent ports, the exact FAMA outage probability is bounded above by the large-$N$
exponential approximation: $P_{\mathrm{out}}(\gamma) \le \exp(-N(1 - F_X(\gamma)))$. -/
theorem famaOutageProb_le_famaLargeNExpApprox_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : ℕ} [NeZero N] {X : Fin N → Ω → ℝ} (hIndep : iIndepFun X P)
    (gamma F_X : ℝ) (hF0 : 0 ≤ F_X)
    (hFX : ∀ k : Fin N, P.real {ω | X k ω < gamma} = F_X) :
    famaOutageProb P X gamma ≤ famaLargeNExpApprox N F_X := by
  rw [famaOutageProb_eq_pow_of_iIndepFun P hIndep gamma F_X hFX]
  exact pow_le_famaLargeNExpApprox N hF0

/-- For multiuser transmission $1 < U \le M$, $L \ge 1$, $N \ge 1$, and positive threshold
$\gamma > 0$, the large-$N$ exponential approximation under MRT is strictly smaller than under ZF:
$\exp(-N(1 - F_X^{\mathrm{MRT}}(\gamma))) < \exp(-N(1 - F_X^{\mathrm{ZF}}(\gamma)))$. -/
theorem mrtLargeNExpApprox_lt_zfLargeNExpApprox {M U L N : ℕ} [NeZero N]
    (hU : 1 < U) (hUM : U ≤ M) (hL : 1 ≤ L) {gamma : ℝ} (hgamma : 0 < gamma) :
    mrtLargeNExpApprox M L N gamma < zfLargeNExpApprox M U L N gamma := by
  rw [mrtLargeNExpApprox, zfLargeNExpApprox, famaLargeNExpApprox, famaLargeNExpApprox,
    Real.exp_lt_exp]
  have hlt : mrtSirCdf M L gamma < zfSirCdf M U L gamma :=
    mrtSirCdf_lt_zfSirCdf hU hUM hL hgamma
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  nlinarith

/-- While independent ports satisfy $P_{\mathrm{out}}^{\mathrm{ind}} = F_X^N \le
\exp(-N(1 - F_X))$, in the fully correlated regime ($X_k = X_0$ a.s.) with $N \ge 2$ and
$0 < 1 - F_X < (N - 1) / N$, the true outage $P_{\mathrm{out}} = F_X$ strictly exceeds
$\exp(-N(1 - F_X))$. -/
theorem counterexample_fully_correlated_gt_famaLargeNExpApprox {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {X : Fin N → Ω → ℝ} (hcorr : ∀ k : Fin N, X k =ᵐ[P] X 0) (gamma : ℝ)
    (hpos : 0 < 1 - P.real {ω | X 0 ω < gamma})
    (hlt : 1 - P.real {ω | X 0 ω < gamma} < ((N : ℝ) - 1) / (N : ℝ)) :
    famaLargeNExpApprox N (P.real {ω | X 0 ω < gamma}) <
      famaOutageProb P X gamma := by
  rw [famaOutageProb_eq_of_ae_eq P hcorr gamma, famaLargeNExpApprox]
  set eps := 1 - P.real {ω | X 0 ω < gamma}
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hexp : Real.exp (-(N : ℝ) * eps) ≤ (1 + (N : ℝ) * eps)⁻¹ := by
    have hle : 1 + (N : ℝ) * eps ≤ Real.exp ((N : ℝ) * eps) := by
      linarith [Real.add_one_le_exp ((N : ℝ) * eps)]
    have hpos_den : 0 < 1 + (N : ℝ) * eps := by nlinarith
    rw [show -(N : ℝ) * eps = -((N : ℝ) * eps) by ring, Real.exp_neg]
    exact inv_anti₀ hpos_den hle
  have hstrict : (1 + (N : ℝ) * eps)⁻¹ < 1 - eps := by
    have hpos_den : 0 < 1 + (N : ℝ) * eps := by nlinarith
    rw [inv_lt_iff_one_lt_mul₀ hpos_den]
    have hepsN : eps * (N : ℝ) < (N : ℝ) - 1 := by
      rwa [lt_div_iff₀ hNpos] at hlt
    nlinarith
  have hlt' : Real.exp (-(N : ℝ) * eps) < 1 - eps := hexp.trans_lt hstrict
  have h1 : 1 - eps = P.real {ω | X 0 ω < gamma} := by dsimp [eps]; ring
  rwa [h1] at hlt'

end Papers.arxiv_2605_23260
