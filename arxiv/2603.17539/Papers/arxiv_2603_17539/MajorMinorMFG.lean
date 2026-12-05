module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustín Muñoz González,
   "Complex Markets and Mean Field Games: Beyond Basic Models", arXiv:2603.17539 (v1),
   https://arxiv.org/abs/2603.17539. Original paper copyright (c) 2026 Agustín Muñoz González,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical definitions, derivations, and statements translated and
   formalized in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Kernel.Condexp
public import Papers.arxiv_2603_17539.CompleteGame
public import Papers.arxiv_2603_17539.Interactions
public import Papers.arxiv_2603_17539.LossVersusRebalancing
public import Papers.arxiv_2603_17539.WorkingSpaces
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import Mathlib.Probability.ConditionalExpectation
import TauCeti.Probability.Process.TimeIntegral

/-!
# Major-Minor Mean Field Game with Dominating Liquidity Provider

This module formalizes Section 5 (`MFG_with_Dominating_Player.tex`) and integrates the coupled
three-agent system of Agustín Muñoz González, *Complex Markets and Mean Field Games: Beyond Basic
Models* (`arXiv:2603.17539v1`):

1. **Conditional joint state--control law $\Pi_t$ and marginals $(\mu_t, q_t)$**:
   * conditional joint probability measure `Papers.«arxiv-2603.17539».condJointProb` and finite
     second-moment Wasserstein realization `Papers.«arxiv-2603.17539».condJointLaw` in
     $\mathcal{P}_2(\mathbb{R}^{n_1} \times A)$, built from Mathlib's
     `ProbabilityTheory.condExpKernel` on a `[StandardBorelSpace Ω]` probability space and
     `TauCeti.WassersteinSpace 2`;
   * almost-everywhere finite second-moment verification
     `Papers.«arxiv-2603.17539».ae_hasFiniteMoment_condJointProb` under $L^2(\mathbb{P})$ state
     regularity and bounded control set $A \subseteq \mathbb{R}$;
   * pushforward marginals `Papers.«arxiv-2603.17539».jointLawStateMarginal`
     ($\mu_t = (\mathrm{pr}_X)_{\#}\Pi_t$) and `Papers.«arxiv-2603.17539».jointLawControlMarginal`
     ($q_t = (\mathrm{pr}_U)_{\#}\Pi_t$), conditional expectation identity
     `Papers.«arxiv-2603.17539».condExp_ae_eq_integral_condJointProb`, and 1D trader-state embedding
     `Papers.«arxiv-2603.17539».realToEuclidOne`.
2. **Mean-field pool reserves and Problem 1 (representative trader control)**:
   * mean-field pool ETH reserve `Papers.«arxiv-2603.17539».meanFieldPoolEthReserve`
     ($X_t^{pool} = X_t^{adj} + H^q(t)$);
   * representative agent running cost `Papers.«arxiv-2603.17539».repAgentRunningCost` ($f_1$),
     terminal cost `Papers.«arxiv-2603.17539».repAgentTerminalCost` ($h_1 = l(x_1(T))$), expected
     costs `Papers.«arxiv-2603.17539».repAgentExpectedCost` and
     `Papers.«arxiv-2603.17539».repAgentTrueExpectedCost` ($J_1$), and optimality predicates
     `Papers.«arxiv-2603.17539».IsRepAgentOptimal` and
     `Papers.«arxiv-2603.17539».IsRepAgentTrueOptimal`.
3. **Problem 2 (mean-field consistency) and Problem 3 (dominating player control)**:
   * conditional state law operator `Papers.«arxiv-2603.17539».condStateLaw`, finite-moment proof
     `Papers.«arxiv-2603.17539».ae_hasFiniteMoment_condStateProb`, and consistency predicates
     `Papers.«arxiv-2603.17539».IsMeanFieldConsistency` and
     `Papers.«arxiv-2603.17539».IsMeanFieldTrueConsistency` ($\mathcal{M}(\mu) = \mu$,
     $q_t = \mathcal{L}(u_1(t) \mid \mathcal{F}_t^0)$);
   * dominating LP objectives `Papers.«arxiv-2603.17539».lpMajorCost` and
     `Papers.«arxiv-2603.17539».lpTrueMajorCost` ($J_0$), endogenous Problem 3 optimality predicates
     `Papers.«arxiv-2603.17539».IsMajorPlayerOptimal` and
     `Papers.«arxiv-2603.17539».IsMajorPlayerTrueOptimal`, fixed mean-field Problem 3 optimality
     predicates `Papers.«arxiv-2603.17539».IsMajorPlayerOptimalFixed` and
     `Papers.«arxiv-2603.17539».IsMajorPlayerTrueOptimalFixed`, and coupled equilibrium predicates
     `Papers.«arxiv-2603.17539».IsMajorMinorEquilibrium` and
     `Papers.«arxiv-2603.17539».IsMajorMinorTrueEquilibrium` (formulated as an open research
     proposal per Sections 1, 5, 6, and 7).

Intended-domain witnesses live in `Papers.«arxiv-2603.17539».MajorMinorWitnessSetup`,
`Papers.«arxiv-2603.17539».MajorMinorTraderWitnesses`, and
`Papers.«arxiv-2603.17539».MajorMinorLpWitnesses`.

## Main declarations

* `Papers.«arxiv-2603.17539».realToEuclidOne`, `Papers.«arxiv-2603.17539».admissibleControlSubtype`,
  `Papers.«arxiv-2603.17539».measurable_admissibleControlSubtype`
* `Papers.«arxiv-2603.17539».condJointProb`,
  `Papers.«arxiv-2603.17539».ae_hasFiniteMoment_condJointProb`,
  `Papers.«arxiv-2603.17539».condJointLaw`,
  `Papers.«arxiv-2603.17539».condJointLaw_ae_eq_condJointProb`,
  `Papers.«arxiv-2603.17539».condExp_ae_eq_integral_condJointProb`,
  `Papers.«arxiv-2603.17539».jointLawStateMarginal`,
  `Papers.«arxiv-2603.17539».jointLawControlMarginal`
* `Papers.«arxiv-2603.17539».meanFieldPoolEthReserve`,
  `Papers.«arxiv-2603.17539».repAgentRunningCost`,
  `Papers.«arxiv-2603.17539».repAgentTerminalCost`,
  `Papers.«arxiv-2603.17539».repAgentExpectedCost`,
  `Papers.«arxiv-2603.17539».IsRepAgentOptimal`,
  `Papers.«arxiv-2603.17539».repAgentTrueExpectedCost`,
  `Papers.«arxiv-2603.17539».IsRepAgentTrueOptimal`
* `Papers.«arxiv-2603.17539».condStateProb`,
  `Papers.«arxiv-2603.17539».ae_hasFiniteMoment_condStateProb`,
  `Papers.«arxiv-2603.17539».condStateLaw`,
  `Papers.«arxiv-2603.17539».IsMeanFieldConsistency`,
  `Papers.«arxiv-2603.17539».IsMeanFieldConsistency.ae_eq_condStateLaw`,
  `Papers.«arxiv-2603.17539».IsMeanFieldTrueConsistency`,
  `Papers.«arxiv-2603.17539».IsMeanFieldTrueConsistency.ae_eq_condStateLaw`,
  `Papers.«arxiv-2603.17539».lpMajorCost`,
  `Papers.«arxiv-2603.17539».IsMajorPlayerOptimal`,
  `Papers.«arxiv-2603.17539».IsMajorPlayerOptimalFixed`,
  `Papers.«arxiv-2603.17539».lpTrueMajorCost`,
  `Papers.«arxiv-2603.17539».IsMajorPlayerTrueOptimal`,
  `Papers.«arxiv-2603.17539».IsMajorPlayerTrueOptimalFixed`,
  `Papers.«arxiv-2603.17539».IsMajorMinorEquilibrium`,
  `Papers.«arxiv-2603.17539».IsMajorMinorTrueEquilibrium`

## Source correspondence

* `Parts/MFG_with_Dominating_Player.tex` (`arXiv:2603.17539v1`,
  `\label{sec:mfg_major_minor}`):
  * Conditional joint law $\Pi_t$ and marginals $\mu_t, q_t$ (lines 8--16): `condJointProb`,
    `condJointLaw`, `jointLawStateMarginal`, `jointLawControlMarginal`.
  * `\label{Problema final 1}` (lines 18--33): `meanFieldPoolEthReserve`,
    `repAgentRunningCost`, `repAgentTerminalCost`, `repAgentExpectedCost`, `IsRepAgentOptimal`,
    `repAgentTrueExpectedCost`, `IsRepAgentTrueOptimal`.
  * `\label{Problema final 2}` (lines 34--38): `condStateProb`, `condStateLaw`,
    `IsMeanFieldConsistency`, `IsMeanFieldConsistency.ae_eq_condStateLaw`,
    `IsMeanFieldTrueConsistency`, `IsMeanFieldTrueConsistency.ae_eq_condStateLaw`.
  * `\label{Problema final 3}` (lines 39--56): `lpMajorCost`, `IsMajorPlayerOptimal`,
    `IsMajorPlayerOptimalFixed`, `lpTrueMajorCost`, `IsMajorPlayerTrueOptimal`,
    `IsMajorPlayerTrueOptimalFixed`, `IsMajorMinorEquilibrium`, `IsMajorMinorTrueEquilibrium`.

## Formalization notes

1. Section 5's `f_1` and `f^{LP}` reuse the formulas of Sections 4.1--4.2 directly (whose
   running-drift discrepancies relative to inventory dynamics are recorded in
   `Papers/arxiv-2603.17539/CompleteGame.lean` and `Papers/arxiv-2603.17539/README.md` under
   `## Formalization Notes`); `repAgentTrueExpectedCost`, `IsRepAgentTrueOptimal`,
   `IsMeanFieldTrueConsistency`, `lpTrueMajorCost`, `IsMajorPlayerTrueOptimal`,
   `IsMajorPlayerTrueOptimalFixed`, and `IsMajorMinorTrueEquilibrium` provide the corresponding
   repaired Section 5 objectives and predicates.
2. While Section 4 maximizes $\mathbb{E}[\int_0^T f\,dt - l(X_T)]$ and
   $\mathbb{E}[\int_0^T f^{LP}\,dt - l(X_T, Z_T)]$, Section 5 (`MFG_with_Dominating_Player.tex`,
   lines 21--32 and 42--52) switches to Bensoussan-style minimization of
   $J_1 = \mathbb{E}[\int_0^T f_1\,dt + l(x_1(T))]$ and
   $J_0 = \mathbb{E}[\int_0^T f_0\,dt + h_0(x_0(T), \mu(T))]$, flipping the sign on the terminal
   cost ($-l \to +l$) while copying $f_1 = f$ and $f^{LP}$ verbatim without negation; the
   definitions here faithfully follow Section 5's literal expressions.

Intended-domain witnesses live in `Papers.«arxiv-2603.17539».MajorMinorWitnessSetup`,
`Papers.«arxiv-2603.17539».MajorMinorTraderWitnesses`, and
`Papers.«arxiv-2603.17539».MajorMinorLpWitnesses`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2603_17539

/-! ### Private Measure-Theoretic, Wasserstein, and Analytic Helpers -/

section PrivateHelpers

private lemma exists_dist_bound_of_isBounded {A : Set ℝ} (hA : Bornology.IsBounded A) (a₀ : A) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ a : A, dist a a₀ ≤ R := by
  obtain ⟨r, hr⟩ := hA.subset_closedBall (a₀ : ℝ)
  refine ⟨max r 0, le_max_right r 0, fun a ↦ ?_⟩
  have ha : (a : ℝ) ∈ Metric.closedBall (a₀ : ℝ) r := hr a.2
  exact (Metric.mem_closedBall.mp ha).trans (le_max_left r 0)

private lemma hasFiniteMoment_prod_of_memLp_and_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] (n₁ : ℕ) {A : Set ℝ} (a₀ : A)
    (hA : Bornology.IsBounded A) {f : Ω → EuclideanSpace ℝ (Fin n₁)} {g : Ω → A}
    (hf_meas : Measurable f) (hg_meas : Measurable g) (hf_mem : MemLp f 2 ν) :
    HasFiniteMoment 2 (ν.map (fun ω ↦ (f ω, g ω))) := by
  rw [hasFiniteMoment_map_iff_memLp_edist (hf_meas.prodMk hg_meas).aemeasurable (0, a₀)]
  obtain ⟨R, hR0, hR⟩ := exists_dist_bound_of_isBounded hA a₀
  have hnorm_mem : MemLp (fun ω ↦ dist (f ω) 0 + R) 2 ν := by
    have hf0 : MemLp (fun ω ↦ dist (f ω) 0) 2 ν := by
      simpa only [dist_zero_right] using hf_mem.norm
    exact hf0.add (memLp_const R)
  have hdist_meas : Measurable (fun ω ↦ dist (f ω, g ω) (0, a₀)) :=
    continuous_dist.measurable.comp ((hf_meas.prodMk hg_meas).prodMk measurable_const)
  have hdist_mem : MemLp (fun ω ↦ dist (f ω, g ω) (0, a₀)) 2 ν := by
    refine hnorm_mem.mono' hdist_meas.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    have hprod : dist (f ω, g ω) (0, a₀) = max (dist (f ω) 0) (dist (g ω) a₀) := rfl
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg, hprod]
    exact max_le (le_add_of_nonneg_right hR0)
      ((hR (g ω)).trans (le_add_of_nonneg_left dist_nonneg))
  have hed_meas : AEStronglyMeasurable (fun ω ↦ edist (f ω, g ω) (0, a₀)) ν :=
    (continuous_edist.measurable.comp
      ((hf_meas.prodMk hg_meas).prodMk measurable_const)).aestronglyMeasurable
  exact (memLp_congr_eNorm hdist_mem.aestronglyMeasurable hed_meas (.of_forall fun ω ↦ by
    simp only [eNorm_eq_self, Real.eNorm_eq_ofReal dist_nonneg, edist_dist])).mp hdist_mem

private lemma hasFiniteMoment_of_memLp_euclid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ν : Measure Ω} [IsProbabilityMeasure ν] (n₁ : ℕ)
    {f : Ω → EuclideanSpace ℝ (Fin n₁)} (hf_meas : Measurable f) (hf_mem : MemLp f 2 ν) :
    HasFiniteMoment 2 (ν.map f) := by
  rw [hasFiniteMoment_map_iff_memLp_edist hf_meas.aemeasurable 0]
  have hed_meas : AEStronglyMeasurable (fun ω ↦ edist (f ω) (0 : EuclideanSpace ℝ (Fin n₁))) ν :=
    (continuous_edist.measurable.comp (hf_meas.prodMk measurable_const)).aestronglyMeasurable
  exact (memLp_congr_eNorm hf_mem.aestronglyMeasurable hed_meas (.of_forall fun ω ↦ by
    simp [eDist_eq_eNorm_sub])).mp hf_mem

end PrivateHelpers

/-! ### 1. Conditional Joint Law $\Pi_t$ and Marginals $(\mu_t, q_t)$ -/

section ConditionalLaws

/-- Canonical isometric embedding $\mathbb{R} \hookrightarrow \mathbb{R}^1$
(`EuclideanSpace ℝ (Fin 1)`). -/
def realToEuclidOne (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ : Fin 1 ↦ x)

/-- Coordinate evaluation of `Papers.«arxiv-2603.17539».realToEuclidOne`. -/
@[simp, grind =]
theorem realToEuclidOne_apply (x : ℝ) (i : Fin 1) : realToEuclidOne x i = x := rfl

/-- Norm of `Papers.«arxiv-2603.17539».realToEuclidOne x` equals `|x|`. -/
@[simp, grind =]
theorem norm_realToEuclidOne (x : ℝ) : ‖realToEuclidOne x‖ = |x| := by
  rw [EuclideanSpace.norm_eq]
  simp [realToEuclidOne_apply, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Measurability of `Papers.«arxiv-2603.17539».realToEuclidOne`. -/
@[fun_prop]
theorem measurable_realToEuclidOne : Measurable realToEuclidOne :=
  ((PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp
    (continuous_pi fun _ ↦ continuous_id)).measurable

/-- Embedding an admissible real-valued control `α : ℝ≥0 → Ω → ℝ` taking values in `A` into a
subtype-valued process `ℝ≥0 → Ω → A`. -/
def admissibleControlSubtype {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {A : Set ℝ} {α : ℝ≥0 → Ω → ℝ} (hα : IsAdmissibleControl ℱ A α)
    (t : ℝ≥0) (ω : Ω) : A :=
  ⟨α t ω, hα.2 t ω⟩

/-- At each fixed time `t`, an admissible control's subtype embedding `admissibleControlSubtype` is
measurable with respect to the ambient measurable space. -/
theorem measurable_admissibleControlSubtype {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {A : Set ℝ} {α : ℝ≥0 → Ω → ℝ}
    (hα : IsAdmissibleControl ℱ A α) (t : ℝ≥0) :
    Measurable (admissibleControlSubtype hα t) :=
  ((hα.1.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl).subtype_mk

/-- Conditional joint distribution $\Pi_t = \mathcal{L}(X_t^1, U_t^1 \mid \mathcal{F}_t^0)$ as a
probability measure on $\mathbb{R}^{n_1} \times A$, constructed via Mathlib's `condExpKernel` on a
standard Borel probability space. -/
def condJointProb {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ} {A : Set ℝ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (_hX : ∀ t, Measurable (X₁ t)) (_hU : ∀ t, Measurable (U₁ t))
    (t : ℝ≥0) (ω : Ω) :
    ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A) :=
  ⟨(condExpKernel P (ℱ₀ t) ω).map (fun ω' ↦ (X₁ t ω', U₁ t ω')), inferInstance⟩

/-- Definitional unfolding of the underlying measure of `Papers.«arxiv-2603.17539».condJointProb`.
-/
theorem condJointProb_toMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ} {A : Set ℝ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (t : ℝ≥0) (ω : Ω) :
    ((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A)) =
      (condExpKernel P (ℱ₀ t) ω).map (fun ω' ↦ (X₁ t ω', U₁ t ω')) := rfl

/-- When `X₁ t ∈ L²(P)` and the control set `A ⊆ ℝ` is bounded and nonempty, the conditional joint
distribution `condJointProb` has finite second moment `P`-almost everywhere. -/
theorem ae_hasFiniteMoment_condJointProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} {A : Set ℝ} (a₀ : A) (hA : Bornology.IsBounded A)
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (hXL2 : ∀ t, MemLp (X₁ t) 2 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, HasFiniteMoment 2
      ((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A)) := by
  have hint_sq : Integrable (fun ω' ↦ ‖X₁ t ω'‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hX t).aestronglyMeasurable).mp (hXL2 t)
  filter_upwards [hint_sq.condExpKernel_ae (m := ℱ₀ t)] with ω hω
  rw [condJointProb_toMeasure]
  have hmem : MemLp (X₁ t) 2 (condExpKernel P (ℱ₀ t) ω) :=
    (memLp_two_iff_integrable_sq_norm (hX t).aestronglyMeasurable).mpr hω
  exact hasFiniteMoment_prod_of_memLp_and_bounded n₁ a₀ hA (hX t) (hU t) hmem

/-- Conditional joint state--control law
$\Pi_t = \mathcal{L}(X_t^1, U_t^1 \mid \mathcal{F}_t^0)
  \in \mathcal{P}_2(\mathbb{R}^{n_1} \times A)$
packaged in `TauCeti.WassersteinSpace 2`. On the $P$-a.e. full-measure event where
`condJointProb` has finite second moment it coincides exactly with `condJointProb`. -/
def condJointLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ}
    {A : Set ℝ} (a₀ : A) (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (t : ℝ≥0) (ω : Ω) :
    WassersteinSpace 2 (EuclideanSpace ℝ (Fin n₁) × A) := by
  classical
  exact if h : HasFiniteMoment 2
      ((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A)) then
    WassersteinSpace.mk (condJointProb P ℱ₀ X₁ U₁ hX hU t ω) h
  else
    WassersteinSpace.mk (diracProba (0, a₀))
      (show HasFiniteMoment 2
          ((diracProba (0, a₀) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
            Measure (EuclideanSpace ℝ (Fin n₁) × A)) from
        hasFiniteMoment_dirac 2 (0, a₀))

/-- Whenever `condJointProb` has finite second moment at `(t, ω)`, `condJointLaw` recovers
`condJointProb` identically. -/
theorem condJointLaw_of_hasFiniteMoment {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} {A : Set ℝ} (a₀ : A) (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)) (t : ℝ≥0) (ω : Ω)
    (h : HasFiniteMoment 2
      ((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A))) :
    (condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) =
      condJointProb P ℱ₀ X₁ U₁ hX hU t ω := by
  classical
  rw [condJointLaw, dite_eq_left h, WassersteinSpace.coe_mk]

/-- Under `X₁ t ∈ L²(P)` and bounded `A`, `condJointLaw` agrees with `condJointProb`
`P`-almost everywhere. -/
theorem condJointLaw_ae_eq_condJointProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} {A : Set ℝ} (a₀ : A) (hA : Bornology.IsBounded A)
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (hXL2 : ∀ t, MemLp (X₁ t) 2 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      (condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU t ω :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) =
        condJointProb P ℱ₀ X₁ U₁ hX hU t ω := by
  filter_upwards [ae_hasFiniteMoment_condJointProb P ℱ₀ a₀ hA X₁ U₁ hX hU hXL2 t] with ω h
  exact condJointLaw_of_hasFiniteMoment P ℱ₀ a₀ X₁ U₁ hX hU t ω h

/-- Conditional expectation identity for the joint conditional law $\Pi_t$:
$\mathbb{E}[g(X_t^1, U_t^1) \mid \mathcal{F}_t^0]
  =_{\mathrm{a.s.}} \int_{\mathbb{R}^{n_1} \times A} g(x, a)\,d\Pi_t(x, a)$
for any measurable test function $g$ with `g(X₁ t ·, U₁ t ·) ∈ L¹(P)`. -/
theorem condExp_ae_eq_integral_condJointProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} {A : Set ℝ} (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)) (t : ℝ≥0)
    {g : EuclideanSpace ℝ (Fin n₁) × A → ℝ} (hg_meas : Measurable g)
    (hg_int : Integrable (fun ω ↦ g (X₁ t ω, U₁ t ω)) P) :
    P[fun ω ↦ g (X₁ t ω, U₁ t ω) | ℱ₀ t] =ᵐ[P] fun ω ↦
      ∫ p, g p ∂((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A)) := by
  refine (condExp_ae_eq_integral_condExpKernel (ℱ₀.le t) hg_int).trans ?_
  filter_upwards with ω
  rw [condJointProb_toMeasure,
    integral_map ((hX t).prodMk (hU t)).aemeasurable hg_meas.aestronglyMeasurable]

/-- State marginal $\mu_t = (\mathrm{pr}_X)_{\#}\Pi_t \in \mathcal{P}_2(\mathbb{R}^{n_1})$ obtained
as the Wasserstein pushforward along `Prod.fst`. -/
def jointLawStateMarginal {n₁ : ℕ} {A : Set ℝ}
    (jointLaw : WassersteinSpace 2 (EuclideanSpace ℝ (Fin n₁) × A)) :
    WassersteinSpace 2 (EuclideanSpace ℝ (Fin n₁)) :=
  WassersteinSpace.map Prod.fst (fun _ ↦ measurable_edist_right) measurable_fst
    LipschitzWith.prod_fst jointLaw

/-- Control marginal $q_t = (\mathrm{pr}_U)_{\#}\Pi_t \in \mathcal{P}(A)$ obtained as the underlying
probability measure of the Wasserstein pushforward along `Prod.snd`. -/
def jointLawControlMarginal {n₁ : ℕ} {A : Set ℝ}
    (jointLaw : WassersteinSpace 2 (EuclideanSpace ℝ (Fin n₁) × A)) :
    ProbabilityMeasure A :=
  (WassersteinSpace.map Prod.snd (fun _ ↦ measurable_edist_right) measurable_snd
    LipschitzWith.prod_snd jointLaw : ProbabilityMeasure A)

/-- The state marginal of `condJointProb` recovers the conditional law
`(condExpKernel P (ℱ₀ t) ω).map (X₁ t)`. -/
theorem map_fst_condJointProb_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ} {A : Set ℝ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)) (t : ℝ≥0) (ω : Ω) :
    ((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A)).map Prod.fst =
      (condExpKernel P (ℱ₀ t) ω).map (X₁ t) := by
  rw [condJointProb_toMeasure, Measure.map_map measurable_fst ((hX t).prodMk (hU t))]
  rfl

/-- The control marginal of `condJointProb` recovers the conditional law
`(condExpKernel P (ℱ₀ t) ω).map (U₁ t)`. -/
theorem map_snd_condJointProb_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ} {A : Set ℝ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t)) (t : ℝ≥0) (ω : Ω) :
    ((condJointProb P ℱ₀ X₁ U₁ hX hU t ω :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁) × A)) :
        Measure (EuclideanSpace ℝ (Fin n₁) × A)).map Prod.snd =
      (condExpKernel P (ℱ₀ t) ω).map (U₁ t) := by
  rw [condJointProb_toMeasure, Measure.map_map measurable_snd ((hX t).prodMk (hU t))]
  rfl

/-- Under `X₁ t ∈ L²(P)` and bounded `A`, `jointLawStateMarginal (condJointLaw ... t ω)` equals
`(condExpKernel P (ℱ₀ t) ω).map (X₁ t)` `P`-almost everywhere. -/
theorem jointLawStateMarginal_condJointLaw_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} {A : Set ℝ} (a₀ : A) (hA : Bornology.IsBounded A)
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (hXL2 : ∀ t, MemLp (X₁ t) 2 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ((jointLawStateMarginal (condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU t ω) :
          ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁))) :
          Measure (EuclideanSpace ℝ (Fin n₁))) =
        (condExpKernel P (ℱ₀ t) ω).map (X₁ t) := by
  filter_upwards [condJointLaw_ae_eq_condJointProb P ℱ₀ a₀ hA X₁ U₁ hX hU hXL2 t] with ω hω
  rw [jointLawStateMarginal, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map, hω,
    map_fst_condJointProb_eq]

/-- Under `X₁ t ∈ L²(P)` and bounded `A`, `jointLawControlMarginal (condJointLaw ... t ω)` equals
`(condExpKernel P (ℱ₀ t) ω).map (U₁ t)` `P`-almost everywhere. -/
theorem jointLawControlMarginal_condJointLaw_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} {A : Set ℝ} (a₀ : A) (hA : Bornology.IsBounded A)
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (hXL2 : ∀ t, MemLp (X₁ t) 2 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      ((jointLawControlMarginal (condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU t ω) :
          ProbabilityMeasure A) : Measure A) =
        (condExpKernel P (ℱ₀ t) ω).map (U₁ t) := by
  filter_upwards [condJointLaw_ae_eq_condJointProb P ℱ₀ a₀ hA X₁ U₁ hX hU hXL2 t] with ω hω
  rw [jointLawControlMarginal, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map, hω,
    map_snd_condJointProb_eq]

end ConditionalLaws

/-! ### 2. Problem 1: Representative Agent Control -/

section ProblemOne

/-- Mean-field pool ETH reserve
$X_t^{pool} = X_t^{adj} + H^q(t) = X_0 + \int_0^t \alpha_s^{LP}\,ds + H^q(t)$
combining LP provision, arbitrageur LVR displacement, and the limiting trader control mean. -/
def meanFieldPoolEthReserve {Ω : Type*} (A : Set ℝ) (X₀ σ : ℝ) (V : ℝ → ℝ)
    (u₀ price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  lpAdjustedEthReserve X₀ u₀ t ω + meanFieldReserveImpact A σ V price q t ω

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».meanFieldPoolEthReserve`. -/
theorem meanFieldPoolEthReserve_def {Ω : Type*} (A : Set ℝ) (X₀ σ : ℝ) (V : ℝ → ℝ)
    (u₀ price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A)
    (t : ℝ≥0) (ω : Ω) :
    meanFieldPoolEthReserve A X₀ σ V u₀ price q t ω =
      lpAdjustedEthReserve X₀ u₀ t ω + meanFieldReserveImpact A σ V price q t ω := rfl

/-- At time $t = 0$, `meanFieldPoolEthReserve` equals `X₀`. -/
@[simp, grind =]
theorem meanFieldPoolEthReserve_zero {Ω : Type*} (A : Set ℝ) (X₀ σ : ℝ) (V : ℝ → ℝ)
    (u₀ price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A) (ω : Ω) :
    meanFieldPoolEthReserve A X₀ σ V u₀ price q 0 ω = X₀ := by
  simp [meanFieldPoolEthReserve]

/-- Representative agent running cost $f_1 : [0, T] \times \mathcal{C} \times
\mathcal{P}_\psi(\mathcal{C}) \times \mathcal{P}(A) \times A \to \mathbb{R}$
(`MFG_with_Dominating_Player.tex:25–31`), coinciding with `traderGameRunningPayoff`. -/
def repAgentRunningCost {T : ℝ} (k₀ φ : ℝ) (ψ : C(Set.Icc (0 : ℝ) T, ℝ) → ℝ)
    (A : Set ℝ) (xadj H poolEth : ℝ≥0 → ℝ) (αLP : ℝ≥0 → ℝ) (t : Set.Icc (0 : ℝ) T)
    (x : C(Set.Icc (0 : ℝ) T, ℝ)) (μ : ProbPsi ψ) (q : ProbabilityMeasure A) (a : A) : ℝ :=
  traderGameRunningPayoff k₀ φ ψ A xadj H poolEth αLP t x μ q a

/-- Terminal cost $h_1(x_1(T), x_0(T), \nu(T)) = l(x_1(T))$ (`MFG_with_Dominating_Player.tex:32`).
-/
def repAgentTerminalCost {E : Type*} (l : ℝ → ℝ) (x₁T _x₀T : ℝ) (_νT : E) : ℝ :=
  l x₁T

/-- Definitional unfolding of `Papers.«arxiv-2603.17539».repAgentTerminalCost`. -/
@[simp, grind =]
theorem repAgentTerminalCost_def {E : Type*} (l : ℝ → ℝ) (x₁T x₀T : ℝ) (νT : E) :
    repAgentTerminalCost l x₁T x₀T νT = l x₁T := rfl

/-- Expected representative agent cost functional (`MFG_with_Dominating_Player.tex:23`)
$$J_1(u_1) = \mathbb{E}\Biggl[\int_0^T f_1\bigl(x_1(t), x_0(t), \nu(t), u_1(t)\bigr)\,dt
  + l(x_1(T))\Biggr]$$
evaluated along the trader ETH trajectory `X₁ = baseTraderEth x₁₀ u₁ σ₁ W₁`, LP reserves
`lpAdjustedEthReserve X₀ u₀`, and mean-field pool reserves `meanFieldPoolEthReserve`. -/
def repAgentExpectedCost {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (x₁₀ : Ω → ℝ) (σ₁ : ℝ) (W₁ : ℝ≥0 → Ω → ℝ)
    (u₀ price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A) (l : ℝ → ℝ)
    (u₁ : ℝ≥0 → Ω → ℝ) : ℝ :=
  let X₁ := baseTraderEth x₁₀ u₁ σ₁ W₁
  let Xadj := lpAdjustedEthReserve X₀ u₀
  let H := meanFieldReserveImpact A σ V price q
  let poolEth := meanFieldPoolEthReserve A X₀ σ V u₀ price q
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    traderPrintedRunningPayoff k₀ φ (X₁ t ω) (Xadj t ω) (u₀ t ω) (H t ω)
      (controlMean A (q t ω)) (u₁ t ω) (ammSlippage (u₁ t ω) (poolEth t ω)) ∂nnvolume) +
    l (X₁ T ω)) ∂P

/-- **Problem 1 optimality** (`\label{Problema final 1}`, `MFG_with_Dominating_Player.tex:18–33`):
control `u₁` is admissible (`IsAdmissibleControl ℱ A u₁`) and minimizes `repAgentExpectedCost`
over all admissible trader controls `u₁' ∈ IsAdmissibleControl ℱ A`. -/
def IsRepAgentOptimal {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ)
    (x₁₀ : Ω → ℝ) (σ₁ : ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (u₀ price : ℝ≥0 → Ω → ℝ)
    (q : ℝ≥0 → Ω → ProbabilityMeasure A) (l : ℝ → ℝ) (u₁ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissibleControl ℱ A u₁ ∧
    ∀ u₁', IsAdmissibleControl ℱ A u₁' →
      repAgentExpectedCost P T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price q l u₁ ≤
        repAgentExpectedCost P T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price q l u₁'

/-- Repaired representative agent expected cost functional using `traderTrueRunningPayoff`
(incorporating the slippage factor $S$ and true price drift with instantaneous $\mathrm{LVR}$
intensity `fun t ω ↦ lvrIntensity σ V (price t ω)`). -/
def repAgentTrueExpectedCost {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (x₁₀ : Ω → ℝ) (σ₁ : ℝ) (W₁ : ℝ≥0 → Ω → ℝ)
    (u₀ price : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → Ω → ProbabilityMeasure A) (l : ℝ → ℝ)
    (u₁ : ℝ≥0 → Ω → ℝ) : ℝ :=
  let X₁ := baseTraderEth x₁₀ u₁ σ₁ W₁
  let Xadj := lpAdjustedEthReserve X₀ u₀
  let H := meanFieldReserveImpact A σ V price q
  let poolEth := meanFieldPoolEthReserve A X₀ σ V u₀ price q
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    traderTrueRunningPayoff k₀ φ (X₁ t ω) (Xadj t ω) (u₀ t ω) (H t ω)
      (controlMean A (q t ω)) (lvrIntensity σ V (price t ω)) (u₁ t ω)
      (ammSlippage (u₁ t ω) (poolEth t ω)) ∂nnvolume) +
    l (X₁ T ω)) ∂P

/-- Problem 1 optimality for the repaired representative agent objective
`repAgentTrueExpectedCost`. -/
def IsRepAgentTrueOptimal {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ)
    (x₁₀ : Ω → ℝ) (σ₁ : ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (u₀ price : ℝ≥0 → Ω → ℝ)
    (q : ℝ≥0 → Ω → ProbabilityMeasure A) (l : ℝ → ℝ) (u₁ : ℝ≥0 → Ω → ℝ) : Prop :=
  IsAdmissibleControl ℱ A u₁ ∧
    ∀ u₁', IsAdmissibleControl ℱ A u₁' →
      repAgentTrueExpectedCost P T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price q l u₁ ≤
        repAgentTrueExpectedCost P T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price q l u₁'

end ProblemOne

/-! ### 3. Problem 2 (Consistency), Problem 3 (Dominating Player), and Coupled Equilibrium -/

section ProblemsTwoThree

/-- Conditional state probability measure $\mathcal{L}(X_t^1 \mid \mathcal{F}_t^0)$ on
$\mathbb{R}^{n_1}$. -/
def condStateProb {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (_hX : ∀ t, Measurable (X₁ t))
    (t : ℝ≥0) (ω : Ω) : ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁)) :=
  ⟨(condExpKernel P (ℱ₀ t) ω).map (X₁ t), inferInstance⟩

/-- Definitional unfolding of the underlying measure of `Papers.«arxiv-2603.17539».condStateProb`.
-/
theorem condStateProb_toMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (hX : ∀ t, Measurable (X₁ t))
    (t : ℝ≥0) (ω : Ω) :
    ((condStateProb P ℱ₀ X₁ hX t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁))) :
        Measure (EuclideanSpace ℝ (Fin n₁))) =
      (condExpKernel P (ℱ₀ t) ω).map (X₁ t) := rfl

/-- When `X₁ t ∈ L²(P)`, `condStateProb` has finite second moment `P`-almost everywhere. -/
theorem ae_hasFiniteMoment_condStateProb {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ)
    {n₁ : ℕ} (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (hX : ∀ t, Measurable (X₁ t))
    (hXL2 : ∀ t, MemLp (X₁ t) 2 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, HasFiniteMoment 2
      ((condStateProb P ℱ₀ X₁ hX t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁))) :
        Measure (EuclideanSpace ℝ (Fin n₁))) := by
  have hint_sq : Integrable (fun ω' ↦ ‖X₁ t ω'‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hX t).aestronglyMeasurable).mp (hXL2 t)
  filter_upwards [hint_sq.condExpKernel_ae (m := ℱ₀ t)] with ω hω
  rw [condStateProb_toMeasure]
  exact hasFiniteMoment_of_memLp_euclid n₁ (hX t)
    ((memLp_two_iff_integrable_sq_norm (hX t).aestronglyMeasurable).mpr hω)

/-- Conditional state distribution $\mathcal{L}(X_t^1 \mid \mathcal{F}_t^0) \in
\mathcal{P}_2(\mathbb{R}^{n_1})$ packaged in `TauCeti.WassersteinSpace 2`. -/
def condStateLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ}
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (hX : ∀ t, Measurable (X₁ t))
    (t : ℝ≥0) (ω : Ω) : WassersteinSpace 2 (EuclideanSpace ℝ (Fin n₁)) := by
  classical
  exact if h : HasFiniteMoment 2
      ((condStateProb P ℱ₀ X₁ hX t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁))) :
        Measure (EuclideanSpace ℝ (Fin n₁))) then
    WassersteinSpace.mk (condStateProb P ℱ₀ X₁ hX t ω) h
  else
    WassersteinSpace.mk (diracProba 0)
      (show HasFiniteMoment 2
          ((diracProba (0 : EuclideanSpace ℝ (Fin n₁)) :
              ProbabilityMeasure (EuclideanSpace ℝ (Fin n₁))) :
            Measure (EuclideanSpace ℝ (Fin n₁))) from
        hasFiniteMoment_dirac 2 0)

/-- The state marginal of `condJointLaw` agrees `P`-almost everywhere with `condStateLaw`. -/
theorem jointLawStateMarginal_condJointLaw_ae_eq_condStateLaw {Ω : Type*}
    {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (ℱ₀ : Filtration ℝ≥0 mΩ) {n₁ : ℕ} {A : Set ℝ} (a₀ : A) (hA : Bornology.IsBounded A)
    (X₁ : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n₁)) (U₁ : ℝ≥0 → Ω → A)
    (hX : ∀ t, Measurable (X₁ t)) (hU : ∀ t, Measurable (U₁ t))
    (hXL2 : ∀ t, MemLp (X₁ t) 2 P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      jointLawStateMarginal (condJointLaw P ℱ₀ a₀ X₁ U₁ hX hU t ω) =
        condStateLaw P ℱ₀ X₁ hX t ω := by
  classical
  filter_upwards [jointLawStateMarginal_condJointLaw_ae_eq P ℱ₀ a₀ hA X₁ U₁ hX hU hXL2 t,
    ae_hasFiniteMoment_condStateProb P ℱ₀ X₁ hX hXL2 t] with ω hmarg hmom
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  rw [hmarg, condStateLaw, dite_eq_left hmom, WassersteinSpace.coe_mk, condStateProb_toMeasure]

/-- **Problem 2 mean-field consistency condition** (`\label{Problema final 2}`,
`MFG_with_Dominating_Player.tex:34–38`): given an LP control `u₀` and a candidate conditional joint
law flow `jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)`, `u₁` solves
Problem 1 against the control marginal `q_t = (pr_U)_# (jointLaw t ω)` and reproduces `jointLaw` as
the $\mathcal{F}_t^0$-conditional joint law $\mathcal{L}(X_t^1, u_1(t) \mid \mathcal{F}_t^0)$
`P`-a.e. for every $t \ge 0$ (thereby fixing the state marginal operator $\mathcal{M}(\mu) = \mu$).
-/
def IsMeanFieldConsistency {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (x₁₀ : Ω → ℝ) (σ₁ : ℝ)
    (W₁ : ℝ≥0 → Ω → ℝ) (u₀ price : ℝ≥0 → Ω → ℝ) (l : ℝ → ℝ)
    (u₁ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  let q : ℝ≥0 → Ω → ProbabilityMeasure A := fun t ω ↦ jointLawControlMarginal (jointLaw t ω)
  let X₁ := baseTraderEth x₁₀ u₁ σ₁ W₁
  IsRepAgentOptimal P ℱ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price q l u₁ ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      (((jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A)) :
          Measure (EuclideanSpace ℝ (Fin 1) × A)).map (Prod.map id Subtype.val)) =
        (condExpKernel P (ℱ₀ t) ω).map (fun ω' ↦ (realToEuclidOne (X₁ t ω'), u₁ t ω'))

/-- Whenever `(u₁, jointLaw)` satisfies `IsMeanFieldConsistency` and
`X₁ = baseTraderEth x₁₀ u₁ σ₁ W₁` is measurable and in `L²(P)`, the state marginal
$\mu_t = (\mathrm{pr}_X)_{\#}\Pi_t$ satisfies Problem 2's fixed-point equation
$\mathcal{M}(\mu)(t) = \mu(t)$ `P`-almost everywhere. -/
theorem IsMeanFieldConsistency.ae_eq_condStateLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {ℱ ℱ₀ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {k₀ X₀ φ σ : ℝ} {V : ℝ → ℝ} {A : Set ℝ} {x₁₀ : Ω → ℝ} {σ₁ : ℝ}
    {W₁ : ℝ≥0 → Ω → ℝ} {u₀ price : ℝ≥0 → Ω → ℝ} {l : ℝ → ℝ} {u₁ : ℝ≥0 → Ω → ℝ}
    {jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)}
    (hcons : IsMeanFieldConsistency P ℱ ℱ₀ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price l u₁ jointLaw)
    (hX : ∀ t, Measurable (fun ω ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ t ω)))
    (hXL2 : ∀ t, MemLp (fun ω ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ t ω)) 2 P)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      jointLawStateMarginal (jointLaw t ω) =
        condStateLaw P ℱ₀ (fun s ω' ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ s ω'))
          hX t ω := by
  classical
  filter_upwards [hcons.2 t,
    ae_hasFiniteMoment_condStateProb P ℱ₀
      (fun s ω' ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ s ω')) hX hXL2 t]
    with ω hmap hmom
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  have h1 : (((jointLawStateMarginal (jointLaw t ω) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))) =
      (((jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A)) :
        Measure (EuclideanSpace ℝ (Fin 1) × A)).map (Prod.map id Subtype.val)).map Prod.fst := by
    rw [jointLawStateMarginal, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_subtype_coe)]
    rfl
  rw [h1, hmap,
    Measure.map_map measurable_fst
      ((hX t).prodMk ((hcons.1.1.1.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl)),
    condStateLaw, dite_eq_left hmom, WassersteinSpace.coe_mk, condStateProb_toMeasure]
  rfl

/-- **Repaired Problem 2 mean-field consistency condition**: given an LP control `u₀` and a
candidate conditional joint law flow
`jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)`, `u₁` solves repaired
Problem 1 (`IsRepAgentTrueOptimal`) against the control marginal `q_t = (pr_U)_# (jointLaw t ω)`
and reproduces `jointLaw` as the $\mathcal{F}_t^0$-conditional joint law
$\mathcal{L}(X_t^1, u_1(t) \mid \mathcal{F}_t^0)$ `P`-a.e. for every $t \ge 0$ (thereby fixing the
state marginal operator $\mathcal{M}(\mu) = \mu$). -/
def IsMeanFieldTrueConsistency {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (x₁₀ : Ω → ℝ) (σ₁ : ℝ)
    (W₁ : ℝ≥0 → Ω → ℝ) (u₀ price : ℝ≥0 → Ω → ℝ) (l : ℝ → ℝ)
    (u₁ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  let q : ℝ≥0 → Ω → ProbabilityMeasure A := fun t ω ↦ jointLawControlMarginal (jointLaw t ω)
  let X₁ := baseTraderEth x₁₀ u₁ σ₁ W₁
  IsRepAgentTrueOptimal P ℱ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price q l u₁ ∧
    ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      (((jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A)) :
          Measure (EuclideanSpace ℝ (Fin 1) × A)).map (Prod.map id Subtype.val)) =
        (condExpKernel P (ℱ₀ t) ω).map (fun ω' ↦ (realToEuclidOne (X₁ t ω'), u₁ t ω'))

/-- Whenever `(u₁, jointLaw)` satisfies `IsMeanFieldTrueConsistency` and
`X₁ = baseTraderEth x₁₀ u₁ σ₁ W₁` is measurable and in `L²(P)`, the state marginal
$\mu_t = (\mathrm{pr}_X)_{\#}\Pi_t$ satisfies Problem 2's fixed-point equation
$\mathcal{M}(\mu)(t) = \mu(t)$ `P`-almost everywhere. -/
theorem IsMeanFieldTrueConsistency.ae_eq_condStateLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {ℱ ℱ₀ : Filtration ℝ≥0 mΩ}
    {T : ℝ≥0} {k₀ X₀ φ σ : ℝ} {V : ℝ → ℝ} {A : Set ℝ} {x₁₀ : Ω → ℝ} {σ₁ : ℝ}
    {W₁ : ℝ≥0 → Ω → ℝ} {u₀ price : ℝ≥0 → Ω → ℝ} {l : ℝ → ℝ} {u₁ : ℝ≥0 → Ω → ℝ}
    {jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)}
    (hcons :
      IsMeanFieldTrueConsistency P ℱ ℱ₀ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price l u₁ jointLaw)
    (hX : ∀ t, Measurable (fun ω ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ t ω)))
    (hXL2 : ∀ t, MemLp (fun ω ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ t ω)) 2 P)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P,
      jointLawStateMarginal (jointLaw t ω) =
        condStateLaw P ℱ₀ (fun s ω' ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ s ω'))
          hX t ω := by
  classical
  filter_upwards [hcons.2 t,
    ae_hasFiniteMoment_condStateProb P ℱ₀
      (fun s ω' ↦ realToEuclidOne (baseTraderEth x₁₀ u₁ σ₁ W₁ s ω')) hX hXL2 t]
    with ω hmap hmom
  refine WassersteinSpace.ext (ProbabilityMeasure.toMeasure_injective ?_)
  have h1 : (((jointLawStateMarginal (jointLaw t ω) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
      Measure (EuclideanSpace ℝ (Fin 1)))) =
      (((jointLaw t ω : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1) × A)) :
        Measure (EuclideanSpace ℝ (Fin 1) × A)).map (Prod.map id Subtype.val)).map Prod.fst := by
    rw [jointLawStateMarginal, WassersteinSpace.coe_map, ProbabilityMeasure.toMeasure_map,
      Measure.map_map measurable_fst (measurable_id.prodMap measurable_subtype_coe)]
    rfl
  rw [h1, hmap,
    Measure.map_map measurable_fst
      ((hX t).prodMk ((hcons.1.1.1.stronglyAdapted t).measurable.mono (ℱ.le t) le_rfl)),
    condStateLaw, dite_eq_left hmom, WassersteinSpace.coe_mk, condStateProb_toMeasure]
  rfl

/-- Expected dominating player (LP) cost functional (`MFG_with_Dominating_Player.tex:44–55`)
$$J_0(u_0) = \mathbb{E}\Biggl[\int_0^T f^{LP}(t, x_0(t), u_0(t))\,dt
  + h_0\bigl(x_0(T), \mu(T)\bigr)\Biggr]$$
against the LP state `lpEthProcess x₀_init u₀ σX W_lp`, LP-adjusted reserve
`lpAdjustedEthReserve X₀ u₀`, and mean-field flow `(μ, q)` recovered from `jointLaw`. -/
def lpMajorCost {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (x₀_init : Ω → ℝ) (σX : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : ℝ :=
  let x₀ := lpEthProcess x₀_init u₀ σX W_lp
  let Xadj := lpAdjustedEthReserve X₀ u₀
  let q : ℝ≥0 → Ω → ProbabilityMeasure A := fun t ω ↦ jointLawControlMarginal (jointLaw t ω)
  let H := meanFieldReserveImpact A σ V price q
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    lpPrintedRunningPayoff k₀ φ (x₀ t ω) (Xadj t ω) (u₀ t ω) (H t ω)
      (controlMean A (q t ω)) ∂nnvolume) +
    h₀ (x₀ T ω) (jointLawStateMarginal (jointLaw T ω))) ∂P

/-- **Problem 3 optimality (endogenous Major–Minor form)** (`\label{Problema final 3}`,
`MFG_with_Dominating_Player.tex:39–56`): dominating control `u₀` is $\mathcal{F}^0$-admissible
(`IsAdmissibleControl ℱ₀ A₀ u₀`) and minimizes `lpMajorCost` over all pairs `(u₀', jointLaw')`
where `u₀'` is $\mathcal{F}^0$-admissible and `(u₁', jointLaw')` solves Problem 2 consistency at
`u₀'`. -/
def IsMajorPlayerOptimal {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A₀ A : Set ℝ) (x₀_init x₁₀ : Ω → ℝ) (σX σ₁ : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (l : ℝ → ℝ) (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  IsAdmissibleControl ℱ₀ A₀ u₀ ∧
    ∀ u₀' u₁' jointLaw', IsAdmissibleControl ℱ₀ A₀ u₀' →
      IsMeanFieldConsistency P ℱ ℱ₀ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀' price l u₁' jointLaw' →
      lpMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀ jointLaw ≤
        lpMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀' jointLaw'

/-- **Problem 3 optimality against a fixed mean-field flow**: dominating control `u₀` is
$\mathcal{F}^0$-admissible and minimizes `lpMajorCost` with exogenous `jointLaw` held fixed across
deviations `u₀' ∈ IsAdmissibleControl ℱ₀ A₀`. -/
def IsMajorPlayerOptimalFixed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A₀ A : Set ℝ) (x₀_init : Ω → ℝ) (σX : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  IsAdmissibleControl ℱ₀ A₀ u₀ ∧
    ∀ u₀', IsAdmissibleControl ℱ₀ A₀ u₀' →
      lpMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀ jointLaw ≤
        lpMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀' jointLaw

/-- Repaired dominating player (LP) cost functional using `lpTrueRunningPayoff` (incorporating the
$\mathrm{LVR}$ drift terms and true trader-rate sign with instantaneous $\mathrm{LVR}$ intensity
`fun t ω ↦ lvrIntensity σ V (price t ω)`). -/
def lpTrueMajorCost {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A : Set ℝ) (x₀_init : Ω → ℝ) (σX : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : ℝ :=
  let x₀ := lpEthProcess x₀_init u₀ σX W_lp
  let Xadj := lpAdjustedEthReserve X₀ u₀
  let q : ℝ≥0 → Ω → ProbabilityMeasure A := fun t ω ↦ jointLawControlMarginal (jointLaw t ω)
  let H := meanFieldReserveImpact A σ V price q
  ∫ ω, ((∫ t in Set.Ioc 0 T,
    lpTrueRunningPayoff k₀ φ (x₀ t ω) (Xadj t ω) (u₀ t ω) (H t ω)
      (controlMean A (q t ω)) (lvrIntensity σ V (price t ω)) ∂nnvolume) +
    h₀ (x₀ T ω) (jointLawStateMarginal (jointLaw T ω))) ∂P

/-- **Repaired Problem 3 optimality (endogenous Major–Minor form)**: dominating control `u₀` is
$\mathcal{F}^0$-admissible (`IsAdmissibleControl ℱ₀ A₀ u₀`) and minimizes `lpTrueMajorCost` over
all pairs `(u₀', jointLaw')` where `u₀'` is $\mathcal{F}^0$-admissible and `(u₁', jointLaw')`
solves repaired Problem 2 consistency (`IsMeanFieldTrueConsistency`) at `u₀'`. -/
def IsMajorPlayerTrueOptimal {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A₀ A : Set ℝ) (x₀_init x₁₀ : Ω → ℝ) (σX σ₁ : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (l : ℝ → ℝ) (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  IsAdmissibleControl ℱ₀ A₀ u₀ ∧
    ∀ u₀' u₁' jointLaw', IsAdmissibleControl ℱ₀ A₀ u₀' →
      IsMeanFieldTrueConsistency P ℱ ℱ₀ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀' price l u₁' jointLaw' →
      lpTrueMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀ jointLaw ≤
        lpTrueMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀' jointLaw'

/-- Problem 3 optimality against a fixed mean-field flow for the repaired LP cost
`lpTrueMajorCost`. -/
def IsMajorPlayerTrueOptimalFixed {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A₀ A : Set ℝ) (x₀_init : Ω → ℝ) (σX : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  IsAdmissibleControl ℱ₀ A₀ u₀ ∧
    ∀ u₀', IsAdmissibleControl ℱ₀ A₀ u₀' →
      lpTrueMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀ jointLaw ≤
        lpTrueMajorCost P T k₀ X₀ φ σ V A x₀_init σX W_lp price h₀ u₀' jointLaw

/-- **Coupled Major–Minor MFG equilibrium** (`MFG_with_Dominating_Player.tex:4–56`): a triple
`(u₀, u₁, jointLaw)` simultaneously satisfying Problem 1 (representative trader optimality),
Problem 2 (mean-field consistency $\mathcal{M}(\mu) = \mu$,
$q_t = \mathcal{L}(u_1(t) \mid \mathcal{F}_t^0)$), and Problem 3 (dominating LP optimality).
Existence in general remains open (`Difficulties.tex`, `Conclusion.tex`). -/
def IsMajorMinorEquilibrium {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A₀ A : Set ℝ) (x₀_init x₁₀ : Ω → ℝ) (σX σ₁ : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (l : ℝ → ℝ) (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ u₁ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  IsMeanFieldConsistency P ℱ ℱ₀ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price l u₁ jointLaw ∧
    IsMajorPlayerOptimal P ℱ ℱ₀ T k₀ X₀ φ σ V A₀ A x₀_init x₁₀ σX σ₁ W_lp W₁ price l h₀ u₀
      jointLaw

/-- **Repaired coupled Major–Minor MFG equilibrium**: a triple `(u₀, u₁, jointLaw)` simultaneously
satisfying repaired Problem 1 (representative trader optimality under `repAgentTrueExpectedCost`),
repaired Problem 2 (mean-field consistency `IsMeanFieldTrueConsistency`), and repaired Problem 3
(dominating LP optimality `IsMajorPlayerTrueOptimal` under `lpTrueMajorCost`). -/
def IsMajorMinorTrueEquilibrium {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (ℱ ℱ₀ : Filtration ℝ≥0 mΩ) (T : ℝ≥0)
    (k₀ X₀ φ σ : ℝ) (V : ℝ → ℝ) (A₀ A : Set ℝ) (x₀_init x₁₀ : Ω → ℝ) (σX σ₁ : ℝ)
    (W_lp : Fin 3 → ℝ≥0 → Ω → ℝ) (W₁ : ℝ≥0 → Ω → ℝ) (price : ℝ≥0 → Ω → ℝ)
    (l : ℝ → ℝ) (h₀ : ℝ → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)) → ℝ)
    (u₀ u₁ : ℝ≥0 → Ω → ℝ)
    (jointLaw : ℝ≥0 → Ω → WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1) × A)) : Prop :=
  IsMeanFieldTrueConsistency P ℱ ℱ₀ T k₀ X₀ φ σ V A x₁₀ σ₁ W₁ u₀ price l u₁ jointLaw ∧
    IsMajorPlayerTrueOptimal P ℱ ℱ₀ T k₀ X₀ φ σ V A₀ A x₀_init x₁₀ σX σ₁ W_lp W₁ price l h₀ u₀
      jointLaw

end ProblemsTwoThree

end Papers.arxiv_2603_17539

end
end
