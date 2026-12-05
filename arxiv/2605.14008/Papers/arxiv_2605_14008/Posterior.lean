module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.StandardBorelProbability
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2605_14008.ConditionalLaw

/-!
# Bayesian Posterior Regular Conditional Distributions

This module formalizes the nonparametric Bayesian posterior interpretation from Section 1 of
T. Hilbert, *Predictive Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`, lines
101–102), under standard Lean axioms.

Because `ProbabilityMeasure E` is a standard Borel space whenever `E` is a Polish Borel space
(`MeasureTheory.ProbabilityMeasure.instStandardBorelSpace`), the measurable limiting random
probability measures $P =$ `kdeLimitProbMeasure K h Y M` and $\tilde{P} =$
`recursiveLimitProbMeasure K h Y M` admit regular conditional probability distributions
$P \mid X_{1:n}$ and $\tilde{P} \mid \tilde{X}_{1:n}$ given the first $n$ observations, realized as
Markov kernels from `Fin n → E` to `ProbabilityMeasure E`.

As emphasized in Section 1 of the paper, the KDE predictive process is not conditionally
identically distributed (CID), so we do not claim that $\mathbb{E}[P(B) \mid X_{1:n}] = P_n(B)$;
instead, the posterior expectation $\mathbb{E}[f(P) \mid X_{1:n}]$ equals the Bochner integral of
$f$ against the regular conditional distribution kernel almost surely.

## Main declarations

- `Papers.arxiv_2605_14008.kdeObsPrefix`, `Papers.arxiv_2605_14008.recursiveObsPrefix`:
  the observation prefix maps $\omega \mapsto (X_1(\omega), \ldots, X_n(\omega))$ and
  $\omega \mapsto (\tilde{X}_1(\omega), \ldots, \tilde{X}_n(\omega))$ into `Fin n → E`, with
  `comap_kdeObsPrefix_eq_dataHistorySigma` and `comap_recursiveObsPrefix_eq_dataHistorySigma`
  identifying their pullback $\sigma$-algebras with `dataHistorySigma`.
- `Papers.arxiv_2605_14008.kdePosteriorKernel`,
  `Papers.arxiv_2605_14008.recursivePosteriorKernel`: the Markov kernels realizing the regular
  conditional distributions $P \mid X_{1:n}$ and $\tilde{P} \mid \tilde{X}_{1:n}$ on
  `ProbabilityMeasure E`.
- `Papers.arxiv_2605_14008.kdePosteriorKernel_ae_eq_condExp`,
  `Papers.arxiv_2605_14008.recursivePosteriorKernel_ae_eq_condExp`: regular conditional
  probability characterization for every measurable event
  $S \subseteq \mathrm{ProbabilityMeasure}\ E$ with respect to `dataHistorySigma`.
- `Papers.arxiv_2605_14008.condExp_ae_eq_integral_kdePosteriorKernel`,
  `Papers.arxiv_2605_14008.condExp_ae_eq_integral_recursivePosteriorKernel`: posterior expectation
  representation for integrable strongly measurable functionals of $P$ and $\tilde{P}$.
- `Papers.arxiv_2605_14008.condExp_kdeLimitMeasure_real_ae_eq_integral`,
  `Papers.arxiv_2605_14008.condExp_recursiveLimitMeasure_real_ae_eq_integral`:
  posterior predictive mean formulas for measurable sets $B \subseteq E$.
- `Papers.arxiv_2605_14008.kdePosteriorKernel_comp_map`,
  `Papers.arxiv_2605_14008.recursivePosteriorKernel_comp_map`: Bayesian marginalization
  (disintegration) identities recovering the prior law of $P$ and $\tilde{P}$.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 1 (`\label{sec-intro}`, lines 101–102): regular conditional distribution
    $P \mid X_{1:n}$ (and analogously $\tilde{P} \mid \tilde{X}_{1:n}$) as a Bayesian posterior
    distribution over probability measures given the first $n$ observations.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory ENNReal

namespace Papers.arxiv_2605_14008

/-! ### Section 1: Observation Prefixes and Data-History σ-Algebras -/

section ObservationPrefix

/-- The pullback σ-algebra of the length-$n$ observation prefix
$\omega \mapsto (X_1(\omega), \ldots, X_n(\omega))$ into `Fin n → E` equals
`dataHistorySigma X n`. -/
theorem comap_obsPrefix_eq_dataHistorySigma {Ω E : Type*} [MeasurableSpace E]
    (X : ℕ → Ω → E) (n : ℕ) :
    MeasurableSpace.comap (fun ω (i : Fin n) ↦ X (i.val + 1) ω) inferInstance =
      dataHistorySigma X n := by
  rw [dataHistorySigma_def]
  change MeasurableSpace.comap (fun ω (i : Fin n) ↦ X (i.val + 1) ω)
      (⨆ i : Fin n, MeasurableSpace.comap (fun f : Fin n → E ↦ f i) inferInstance) =
    ⨆ k ∈ Icc 1 n, MeasurableSpace.comap (X k) inferInstance
  rw [MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  dsimp only [Function.comp_def]
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    have hi : i.val + 1 ∈ Icc 1 n := mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), i.isLt⟩
    exact le_biSup (fun k ↦ MeasurableSpace.comap (X k) inferInstance) hi
  · refine iSup₂_le fun k hk ↦ ?_
    rcases mem_Icc.mp hk with ⟨hk1, hkn⟩
    have hlt : k - 1 < n := by omega
    have hsucc : (⟨k - 1, hlt⟩ : Fin n).val + 1 = k := by simp; omega
    simpa only [hsucc] using
      le_iSup (fun i : Fin n ↦ MeasurableSpace.comap (X (i.val + 1)) inferInstance) ⟨k - 1, hlt⟩

/-- The length-$n$ observation prefix $X_{1:n}(\omega) = (X_1(\omega), \ldots, X_n(\omega))$
of the classic KDE process, valued in `Fin n → E`. -/
def kdeObsPrefix {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Fin n → E :=
  fun i ↦ kdeProcess h Y M (i.val + 1) ω

theorem kdeObsPrefix_def {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    kdeObsPrefix h Y M n = fun ω i ↦ kdeProcess h Y M (i.val + 1) ω := by
  rfl

@[simp]
theorem kdeObsPrefix_apply {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (i : Fin n) :
    kdeObsPrefix h Y M n ω i = kdeProcess h Y M (i.val + 1) ω := by
  rfl

/-- The length-$n$ observation prefix
$\tilde{X}_{1:n}(\omega) = (\tilde{X}_1(\omega), \ldots, \tilde{X}_n(\omega))$
of the recursive kernel process, valued in `Fin n → E`. -/
def recursiveObsPrefix {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : Fin n → E :=
  fun i ↦ recursiveProcess h Y M (i.val + 1) ω

theorem recursiveObsPrefix_def {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    recursiveObsPrefix h Y M n = fun ω i ↦ recursiveProcess h Y M (i.val + 1) ω := by
  rfl

@[simp]
theorem recursiveObsPrefix_apply {Ω E : Type*} [Zero E] [Add E] [SMul ℝ E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) (i : Fin n) :
    recursiveObsPrefix h Y M n ω i = recursiveProcess h Y M (i.val + 1) ω := by
  rfl

/-- The σ-algebra pulled back by `kdeObsPrefix h Y M n` is `dataHistorySigma (kdeProcess h Y M) n`.
-/
theorem comap_kdeObsPrefix_eq_dataHistorySigma {Ω E : Type*}
    [Zero E] [Add E] [SMul ℝ E] [MeasurableSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    MeasurableSpace.comap (kdeObsPrefix h Y M n) inferInstance =
      dataHistorySigma (kdeProcess h Y M) n := by
  rw [kdeObsPrefix_def]
  exact comap_obsPrefix_eq_dataHistorySigma (kdeProcess h Y M) n

/-- The σ-algebra pulled back by `recursiveObsPrefix h Y M n` is
`dataHistorySigma (recursiveProcess h Y M) n`. -/
theorem comap_recursiveObsPrefix_eq_dataHistorySigma {Ω E : Type*}
    [Zero E] [Add E] [SMul ℝ E] [MeasurableSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) :
    MeasurableSpace.comap (recursiveObsPrefix h Y M n) inferInstance =
      dataHistorySigma (recursiveProcess h Y M) n := by
  rw [recursiveObsPrefix_def]
  exact comap_obsPrefix_eq_dataHistorySigma (recursiveProcess h Y M) n

/-- The KDE observation prefix $X_{1:n}$ is measurable whenever the driving variables
$(Y_k, M_k)$ are measurable. -/
theorem measurable_kdeObsPrefix {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    Measurable (kdeObsPrefix h Y M n) := by
  rw [kdeObsPrefix_def, measurable_pi_iff]
  intro i
  exact (stronglyMeasurable_kdeProcess_processSigma h Y M i.isLt).measurable.mono
    (processSigma_le hY_meas hM_meas n) le_rfl

/-- The recursive observation prefix $\tilde{X}_{1:n}$ is measurable whenever the driving variables
$(Y_k, M_k)$ are measurable. -/
theorem measurable_recursiveObsPrefix {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    Measurable (recursiveObsPrefix h Y M n) := by
  rw [recursiveObsPrefix_def, measurable_pi_iff]
  intro i
  exact (stronglyMeasurable_recursiveProcess_processSigma h Y M i.isLt).measurable.mono
    (processSigma_le hY_meas hM_meas n) le_rfl

end ObservationPrefix

/-! ### Section 2: Regular Conditional Posterior Kernels -/

section PosteriorKernels

/-- For any measurable set $B \subseteq E$, evaluating a probability measure on $B$ as a real
number is strongly measurable on `ProbabilityMeasure E`. -/
private theorem stronglyMeasurable_eval_real {E : Type*} [MeasurableSpace E]
    {B : Set E} (hB : MeasurableSet B) :
    StronglyMeasurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E).real B) := by
  have hmeas : Measurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E) B) :=
    (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp measurable_id) B hB
  exact (ENNReal.measurable_toReal.comp hmeas).stronglyMeasurable

local instance instNonemptyProbabilityMeasureOfZero {E : Type*} [Zero E] [MeasurableSpace E] :
    Nonempty (ProbabilityMeasure E) :=
  ⟨⟨Measure.dirac 0, inferInstance⟩⟩

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [PolishSpace E]

/-- Regular conditional distribution kernel $P \mid X_{1:n}$ of the limiting KDE random
probability measure `kdeLimitProbMeasure K h Y M` given the first $n$ observations
`kdeObsPrefix h Y M n`, viewed as a Bayesian posterior on `ProbabilityMeasure E`. -/
noncomputable def kdePosteriorKernel
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    Kernel (Fin n → E) (ProbabilityMeasure E) :=
  condDistrib (kdeLimitProbMeasure K h Y M) (kdeObsPrefix h Y M n) P

theorem kdePosteriorKernel_def
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    kdePosteriorKernel K h Y M P n =
      condDistrib (kdeLimitProbMeasure K h Y M) (kdeObsPrefix h Y M n) P := by
  rfl

/-- Regular conditional distribution kernel $\tilde{P} \mid \tilde{X}_{1:n}$ of the limiting
recursive random probability measure `recursiveLimitProbMeasure K h Y M` given the first $n$
observations `recursiveObsPrefix h Y M n`, viewed as a Bayesian posterior on
`ProbabilityMeasure E`. -/
noncomputable def recursivePosteriorKernel
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    Kernel (Fin n → E) (ProbabilityMeasure E) :=
  condDistrib (recursiveLimitProbMeasure K h Y M) (recursiveObsPrefix h Y M n) P

theorem recursivePosteriorKernel_def
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    recursivePosteriorKernel K h Y M P n =
      condDistrib (recursiveLimitProbMeasure K h Y M) (recursiveObsPrefix h Y M n) P := by
  rfl

/-- The KDE posterior kernel $P \mid X_{1:n}$ is a Markov kernel. -/
instance isMarkovKernel_kdePosteriorKernel
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    IsMarkovKernel (kdePosteriorKernel K h Y M P n) := by
  rw [kdePosteriorKernel_def]
  infer_instance

/-- The recursive posterior kernel $\tilde{P} \mid \tilde{X}_{1:n}$ is a Markov kernel. -/
instance isMarkovKernel_recursivePosteriorKernel
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    IsMarkovKernel (recursivePosteriorKernel K h Y M P n) := by
  rw [recursivePosteriorKernel_def]
  infer_instance

/-- Regular conditional probability characterization of `kdePosteriorKernel`: for every measurable
set $S \subseteq \mathrm{ProbabilityMeasure}\ E$, the posterior mass assigned to $S$ given
$X_{1:n}$ equals the conditional probability $P(P_{\lim} \in S \mid X_{1:n})$ almost surely. -/
theorem kdePosteriorKernel_ae_eq_condExp
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (n : ℕ) {S : Set (ProbabilityMeasure E)} (hS : MeasurableSet S) :
    (fun ω ↦ (kdePosteriorKernel K h Y M P n (kdeObsPrefix h Y M n ω)).real S) =ᵐ[P]
      P⟦(kdeLimitProbMeasure K h Y M) ⁻¹' S | dataHistorySigma (kdeProcess h Y M) n⟧ := by
  rw [← comap_kdeObsPrefix_eq_dataHistorySigma h Y M n, kdePosteriorKernel_def]
  exact condDistrib_ae_eq_condExp
    (measurable_kdeObsPrefix h hY_meas hM_meas n)
    (measurable_kdeLimitProbMeasure K h hY_meas hM_meas) hS

/-- Regular conditional expectation representation for the KDE posterior: for any strongly
measurable functional $f : \mathrm{ProbabilityMeasure}\ E \to F$ such that
$\omega \mapsto f(P(\omega))$ is $P$-integrable,
$\mathbb{E}[f(P) \mid X_{1:n}] = \int f(\mu) \, \mathrm{d}(P \mid X_{1:n})(\mu)$ almost surely. -/
theorem condExp_ae_eq_integral_kdePosteriorKernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (n : ℕ) {f : ProbabilityMeasure E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (kdeLimitProbMeasure K h Y M ω)) P) :
    P[fun ω ↦ f (kdeLimitProbMeasure K h Y M ω) | dataHistorySigma (kdeProcess h Y M) n] =ᵐ[P]
      fun ω ↦ ∫ μ, f μ ∂(kdePosteriorKernel K h Y M P n (kdeObsPrefix h Y M n ω)) := by
  rw [← comap_kdeObsPrefix_eq_dataHistorySigma h Y M n, kdePosteriorKernel_def]
  exact condExp_ae_eq_integral_condDistrib
    (measurable_kdeObsPrefix h hY_meas hM_meas n)
    (measurable_kdeLimitProbMeasure K h hY_meas hM_meas).aemeasurable hf hf_int

/-- Regular conditional probability characterization of `recursivePosteriorKernel`: for every
measurable set $S \subseteq \mathrm{ProbabilityMeasure}\ E$, the posterior mass assigned to $S$
given $\tilde{X}_{1:n}$ equals the conditional probability
$P(\tilde{P} \in S \mid \tilde{X}_{1:n})$ almost surely. -/
theorem recursivePosteriorKernel_ae_eq_condExp
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (n : ℕ) {S : Set (ProbabilityMeasure E)} (hS : MeasurableSet S) :
    (fun ω ↦ (recursivePosteriorKernel K h Y M P n (recursiveObsPrefix h Y M n ω)).real S) =ᵐ[P]
      P⟦(recursiveLimitProbMeasure K h Y M) ⁻¹' S |
        dataHistorySigma (recursiveProcess h Y M) n⟧ := by
  rw [← comap_recursiveObsPrefix_eq_dataHistorySigma h Y M n, recursivePosteriorKernel_def]
  exact condDistrib_ae_eq_condExp
    (measurable_recursiveObsPrefix h hY_meas hM_meas n)
    (measurable_recursiveLimitProbMeasure K h hY_meas hM_meas) hS

/-- Regular conditional expectation representation for the recursive posterior: for any strongly
measurable functional $f : \mathrm{ProbabilityMeasure}\ E \to F$ such that
$\omega \mapsto f(\tilde{P}(\omega))$ is $P$-integrable,
$\mathbb{E}[f(\tilde{P}) \mid \tilde{X}_{1:n}] =
\int f(\mu) \, \mathrm{d}(\tilde{P} \mid \tilde{X}_{1:n})(\mu)$ almost surely. -/
theorem condExp_ae_eq_integral_recursivePosteriorKernel
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (n : ℕ) {f : ProbabilityMeasure E → F} (hf : StronglyMeasurable f)
    (hf_int : Integrable (fun ω ↦ f (recursiveLimitProbMeasure K h Y M ω)) P) :
    P[fun ω ↦ f (recursiveLimitProbMeasure K h Y M ω) |
        dataHistorySigma (recursiveProcess h Y M) n] =ᵐ[P]
      fun ω ↦ ∫ μ, f μ ∂(recursivePosteriorKernel K h Y M P n (recursiveObsPrefix h Y M n ω)) := by
  rw [← comap_recursiveObsPrefix_eq_dataHistorySigma h Y M n, recursivePosteriorKernel_def]
  exact condExp_ae_eq_integral_condDistrib
    (measurable_recursiveObsPrefix h hY_meas hM_meas n)
    (measurable_recursiveLimitProbMeasure K h hY_meas hM_meas).aemeasurable hf hf_int

/-- Posterior predictive mean for the KDE limit measure: for any measurable set $B \subseteq E$,
$\mathbb{E}[P(B) \mid X_{1:n}] = \int \mu(B) \, \mathrm{d}(P \mid X_{1:n})(\mu)$ almost surely.
Because the KDE process is not conditionally identically distributed, this posterior mean is in
general distinct from the one-step predictive measure $P_n(B)$. -/
theorem condExp_kdeLimitMeasure_real_ae_eq_integral
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (n : ℕ) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ (kdeLimitMeasure K h Y M ω).real B | dataHistorySigma (kdeProcess h Y M) n] =ᵐ[P]
      fun ω ↦ ∫ μ, (μ : Measure E).real B ∂(kdePosteriorKernel K h Y M P n
        (kdeObsPrefix h Y M n ω)) := by
  have hf : StronglyMeasurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E).real B) :=
    stronglyMeasurable_eval_real hB
  have hf_int : Integrable (fun ω ↦ (kdeLimitProbMeasure K h Y M ω : Measure E).real B) P := by
    refine Integrable.of_bound
      (hf.comp_measurable (measurable_kdeLimitProbMeasure K h hY_meas hM_meas)).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := (kdeLimitProbMeasure K h Y M ω : Measure E)) (s := B))
  simpa only [kdeLimitMeasure_def] using
    condExp_ae_eq_integral_kdePosteriorKernel K h hY_meas hM_meas n hf hf_int

/-- Posterior predictive mean for the recursive limit measure: for any measurable set
$B \subseteq E$,
$\mathbb{E}[\tilde{P}(B) \mid \tilde{X}_{1:n}] =
\int \mu(B) \, \mathrm{d}(\tilde{P} \mid \tilde{X}_{1:n})(\mu)$ almost surely. -/
theorem condExp_recursiveLimitMeasure_real_ae_eq_integral
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (n : ℕ) {B : Set E} (hB : MeasurableSet B) :
    P[fun ω ↦ (recursiveLimitMeasure K h Y M ω).real B |
        dataHistorySigma (recursiveProcess h Y M) n] =ᵐ[P]
      fun ω ↦ ∫ μ, (μ : Measure E).real B ∂(recursivePosteriorKernel K h Y M P n
        (recursiveObsPrefix h Y M n ω)) := by
  have hf : StronglyMeasurable (fun μ : ProbabilityMeasure E ↦ (μ : Measure E).real B) :=
    stronglyMeasurable_eval_real hB
  have hf_int :
      Integrable (fun ω ↦ (recursiveLimitProbMeasure K h Y M ω : Measure E).real B) P := by
    refine Integrable.of_bound
      (hf.comp_measurable
        (measurable_recursiveLimitProbMeasure K h hY_meas hM_meas)).aestronglyMeasurable
      1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one
      (by simpa using prob_le_one (μ := (recursiveLimitProbMeasure K h Y M ω : Measure E)) (s := B))
  simpa only [recursiveLimitMeasure_def] using
    condExp_ae_eq_integral_recursivePosteriorKernel K h hY_meas hM_meas n hf hf_int

/-- Bayesian marginalization (law of total probability) for the KDE posterior kernel:
integrating `kdePosteriorKernel K h Y M P n` against the marginal law of $X_{1:n}$ recovers the
prior law of the limiting random probability measure `kdeLimitProbMeasure K h Y M`. -/
theorem kdePosteriorKernel_comp_map
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    kdePosteriorKernel K h Y M P n ∘ₘ P.map (kdeObsPrefix h Y M n) =
      P.map (kdeLimitProbMeasure K h Y M) := by
  rw [kdePosteriorKernel_def]
  exact condDistrib_comp_map
    (measurable_kdeObsPrefix h hY_meas hM_meas n).aemeasurable
    (measurable_kdeLimitProbMeasure K h hY_meas hM_meas).aemeasurable

/-- Bayesian marginalization (law of total probability) for the recursive posterior kernel:
integrating `recursivePosteriorKernel K h Y M P n` against the marginal law of $\tilde{X}_{1:n}$
recovers the prior law of `recursiveLimitProbMeasure K h Y M`. -/
theorem recursivePosteriorKernel_comp_map
    (K : Measure E) [IsProbabilityMeasure K] (h : ℕ → ℝ)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k)) (n : ℕ) :
    recursivePosteriorKernel K h Y M P n ∘ₘ P.map (recursiveObsPrefix h Y M n) =
      P.map (recursiveLimitProbMeasure K h Y M) := by
  rw [recursivePosteriorKernel_def]
  exact condDistrib_comp_map
    (measurable_recursiveObsPrefix h hY_meas hM_meas n).aemeasurable
    (measurable_recursiveLimitProbMeasure K h hY_meas hM_meas).aemeasurable

end PosteriorKernels

end Papers.arxiv_2605_14008
