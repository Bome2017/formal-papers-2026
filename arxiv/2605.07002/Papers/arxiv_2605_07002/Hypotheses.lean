module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyu Zhou, Patrick Vossler, Venkatesh
   Sivaraman, Yifan Mai, Jean Feng, "Adaptive auditing of AI systems with anytime-valid
   guarantees", arXiv:2605.07002 (v1), https://arxiv.org/abs/2605.07002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dueling Hypothesis Tests for AI Robustness Auditing

This module formalizes the probability-space model of subgroup robustness auditing, the model's
and auditor's dueling hypothesis tests, asymptotic consistency of an auditing strategy, and
the asymptotic complementarity theorem from Section 3.1 and Appendix A of
`arXiv:2605.07002v1`.

## Main declarations

- `Papers.arxiv_2605_07002.subgroupFamily`: measurable subgroups $\mathcal{S}_\epsilon$ of
  prevalence at least $\epsilon$.
- `Papers.arxiv_2605_07002.subgroupAccuracy`: expected subgroup performance
  $V(S) = \mu(S)^{-1} \int_S v \, d\mu$.
- `Papers.arxiv_2605_07002.IsFailureMode`: predicate for a subgroup $S \in \mathcal{S}_\epsilon$
  with $V(S) < q$.
- `Papers.arxiv_2605_07002.ModelNull`, `Papers.arxiv_2605_07002.ModelAlt`: the model's
  omnibus robustness null $H_0^{\mathrm{mod}}$ and failure-mode alternative $H_1^{\mathrm{mod}}$.
- `Papers.arxiv_2605_07002.AuditorNullFinite`, `Papers.arxiv_2605_07002.AuditorAltFinite`,
  `Papers.arxiv_2605_07002.AuditorNullInf`, `Papers.arxiv_2605_07002.AuditorAltInf`,
  `Papers.arxiv_2605_07002.AuditorNullSimple`, `Papers.arxiv_2605_07002.AuditorAltSimple`:
  the auditor's budget-$m$, limiting, and simplified null and alternative hypotheses.
- `Papers.arxiv_2605_07002.IsAsymptoticallyConsistent`: asymptotic consistency of an auditing
  strategy $\pi$.
- `Papers.arxiv_2605_07002.duality_model_auditor`,
  `Papers.arxiv_2605_07002.duality_model_auditor_null`,
  `Papers.arxiv_2605_07002.duality_model_auditor_ae`: asymptotic complementarity of the model's
  and auditor's hypotheses.

## Source correspondence

From `neurips_2026.tex` and `appendix.tex` (`arXiv:2605.07002v1`):

- Section 3 (Notation, `neurips_2026.tex:160-166`): `subgroupFamily`, `subgroupAccuracy`,
  `IsFailureMode`.
- Equation `\ref{eq:mod_hypo}` (`neurips_2026.tex:186-191`): `ModelNull`, `ModelAlt`.
- Equation `\ref{eq:aud_hypo}` (`neurips_2026.tex:205-211`): `AuditorNullFinite`,
  `AuditorAltFinite`.
- Definition 1 (`neurips_2026.tex:231-234`): `IsAsymptoticallyConsistent`.
- Theorem 1 (`\label{thm:duality}`, `neurips_2026.tex:236-247`, proof `appendix.tex:5-75`):
  `duality_model_auditor`, `duality_model_auditor_null`, `duality_model_auditor_ae`.
- Equation `\ref{eq:simple_aud}` (`neurips_2026.tex:346-351`): `AuditorNullSimple`,
  `AuditorAltSimple`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal MeasureTheory

namespace Papers.arxiv_2605_07002

/-! ### Subgroup family, subgroup accuracy, and failure modes -/

section Subgroups

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The family $\mathcal{S}_\epsilon = \{S \in \mathcal{F} : \mu(S) \geq \epsilon\}$ of
measurable subgroups of prevalence at least $\epsilon$. -/
def subgroupFamily (μ : Measure 𝒳) (ε : ℝ) : Set (Set 𝒳) :=
  {S : Set 𝒳 | MeasurableSet S ∧ ENNReal.ofReal ε ≤ μ S}

/-- Definitional expansion of `subgroupFamily`. -/
lemma subgroupFamily_def (μ : Measure 𝒳) (ε : ℝ) :
    subgroupFamily μ ε = {S : Set 𝒳 | MeasurableSet S ∧ ENNReal.ofReal ε ≤ μ S} :=
  rfl

/-- Membership characterization for `subgroupFamily`. -/
@[simp]
lemma mem_subgroupFamily_iff {μ : Measure 𝒳} {ε : ℝ} {S : Set 𝒳} :
    S ∈ subgroupFamily μ ε ↔ MeasurableSet S ∧ ENNReal.ofReal ε ≤ μ S :=
  Iff.rfl

/-- Any subgroup in `subgroupFamily μ ε` has strictly positive measure when `0 < ε`. -/
lemma measure_pos_of_mem_subgroupFamily {μ : Measure 𝒳} {ε : ℝ} {S : Set 𝒳}
    (hε : 0 < ε) (hS : S ∈ subgroupFamily μ ε) : 0 < μ S :=
  (ENNReal.ofReal_pos.mpr hε).trans_le hS.2

/-- Any subgroup in `subgroupFamily μ ε` has finite measure under a probability measure `μ`. -/
lemma measure_ne_top_of_mem_subgroupFamily {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {ε : ℝ} {S : Set 𝒳} (_hS : S ∈ subgroupFamily μ ε) : μ S ≠ ⊤ :=
  measure_ne_top μ S

/-- Any subgroup in `subgroupFamily μ ε` under a probability measure `μ` satisfies
`ε ≤ μ.real S`. -/
lemma le_measureReal_of_mem_subgroupFamily {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {ε : ℝ} {S : Set 𝒳} (hS : S ∈ subgroupFamily μ ε) : ε ≤ μ.real S := by
  have h1 : ENNReal.ofReal ε ≤ ENNReal.ofReal (μ.real S) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ S)]
    exact hS.2
  exact (ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp h1

/-- Any subgroup in `subgroupFamily μ ε` under a probability measure `μ` has `0 < μ.real S` when
`0 < ε`. -/
lemma measureReal_pos_of_mem_subgroupFamily {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {ε : ℝ} {S : Set 𝒳} (hε : 0 < ε) (hS : S ∈ subgroupFamily μ ε) : 0 < μ.real S :=
  hε.trans_le (le_measureReal_of_mem_subgroupFamily hS)

/-- The whole input space `Set.univ` belongs to `subgroupFamily μ ε` under a probability measure
`μ` whenever `ε ≤ 1`. -/
lemma univ_mem_subgroupFamily (μ : Measure 𝒳) [IsProbabilityMeasure μ] {ε : ℝ} (hε : ε ≤ 1) :
    Set.univ ∈ subgroupFamily μ ε := by
  refine ⟨MeasurableSet.univ, ?_⟩
  rw [measure_univ]
  exact ENNReal.ofReal_le_one.mpr hε

/-- The AI system's average score on subgroup `S`, defined as
$V(S) = \mu(S)^{-1} \int_S v(x) \, d\mu(x)$ where $v(x) = \mathbb{E}[Y \mid X = x]$. -/
noncomputable def subgroupAccuracy (μ : Measure 𝒳) (v : 𝒳 → ℝ) (S : Set 𝒳) : ℝ :=
  (μ.real S)⁻¹ * ∫ x in S, v x ∂μ

/-- Definitional expansion of `subgroupAccuracy`. -/
lemma subgroupAccuracy_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (S : Set 𝒳) :
    subgroupAccuracy μ v S = (μ.real S)⁻¹ * ∫ x in S, v x ∂μ :=
  rfl

/-- On the full input space under a probability measure `μ`, `subgroupAccuracy` equals the
unconditional expectation $\int v \, d\mu$. -/
@[simp]
lemma subgroupAccuracy_univ (μ : Measure 𝒳) [IsProbabilityMeasure μ] (v : 𝒳 → ℝ) :
    subgroupAccuracy μ v Set.univ = ∫ x, v x ∂μ := by
  rw [subgroupAccuracy, measureReal_def, measure_univ, ENNReal.toReal_one, inv_one, one_mul,
    Measure.restrict_univ]

/-- Law of total expectation bridge: when `μ = P.map X` and `v` disintegrates `Y` given `X` on
measurable subsets `S`, `subgroupAccuracy μ v S` equals the conditional expectation
$\mathbb{E}_P[Y \mid X \in S] = P(X^{-1}(S))^{-1} \int_{X^{-1}(S)} Y \, dP$. -/
theorem subgroupAccuracy_eq_setIntegral_preimage {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → 𝒳} (hX : Measurable X)
    {Y : Ω → ℝ} {v : 𝒳 → ℝ}
    (hdis : ∀ S : Set 𝒳, MeasurableSet S → ∫ ω in X ⁻¹' S, Y ω ∂P = ∫ x in S, v x ∂(P.map X))
    {S : Set 𝒳} (hS : MeasurableSet S) :
    subgroupAccuracy (P.map X) v S = (P.real (X ⁻¹' S))⁻¹ * ∫ ω in X ⁻¹' S, Y ω ∂P := by
  rw [subgroupAccuracy, map_measureReal_apply hX hS, hdis S hS]

/-- A subgroup $S \in \mathcal{S}_\epsilon$ is a *failure mode* at threshold $q$ if
$V(S) < q$. -/
def IsFailureMode (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ) (S : Set 𝒳) : Prop :=
  S ∈ subgroupFamily μ ε ∧ subgroupAccuracy μ v S < q

/-- Definitional expansion of `IsFailureMode`. -/
lemma isFailureMode_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ) (S : Set 𝒳) :
    IsFailureMode μ v ε q S = (S ∈ subgroupFamily μ ε ∧ subgroupAccuracy μ v S < q) :=
  rfl

/-- Characterization of `IsFailureMode`. -/
lemma isFailureMode_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ} {S : Set 𝒳} :
    IsFailureMode μ v ε q S ↔ S ∈ subgroupFamily μ ε ∧ subgroupAccuracy μ v S < q :=
  Iff.rfl

end Subgroups

/-! ### Dueling hypothesis tests: model's null/alternative and auditor's null/alternative -/

section DuelingHypotheses

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The model's null hypothesis $H_0^{\mathrm{mod}} : \forall S \in \mathcal{S}_\epsilon,
V(S) \geq q$, asserting that no failure mode of prevalence at least $\epsilon$ exists. -/
def ModelNull (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ) : Prop :=
  ∀ S ∈ subgroupFamily μ ε, q ≤ subgroupAccuracy μ v S

/-- Definitional expansion of `ModelNull`. -/
lemma modelNull_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ) :
    ModelNull μ v ε q = ∀ S ∈ subgroupFamily μ ε, q ≤ subgroupAccuracy μ v S :=
  rfl

/-- Characterization of `ModelNull`. -/
lemma modelNull_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ} :
    ModelNull μ v ε q ↔ ∀ S ∈ subgroupFamily μ ε, q ≤ subgroupAccuracy μ v S :=
  Iff.rfl

/-- The model's alternative hypothesis $H_1^{\mathrm{mod}} : \exists S \in \mathcal{S}_\epsilon,
V(S) < q$, asserting the existence of at least one failure mode. -/
def ModelAlt (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ) : Prop :=
  ∃ S ∈ subgroupFamily μ ε, subgroupAccuracy μ v S < q

/-- Definitional expansion of `ModelAlt`. -/
lemma modelAlt_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ) :
    ModelAlt μ v ε q = ∃ S ∈ subgroupFamily μ ε, subgroupAccuracy μ v S < q :=
  rfl

/-- Characterization of `ModelAlt`. -/
lemma modelAlt_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ} :
    ModelAlt μ v ε q ↔ ∃ S ∈ subgroupFamily μ ε, subgroupAccuracy μ v S < q :=
  Iff.rfl

/-- `ModelAlt` is the exact logical negation of `ModelNull`. -/
theorem modelAlt_iff_not_modelNull {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ} :
    ModelAlt μ v ε q ↔ ¬ ModelNull μ v ε q := by
  unfold ModelAlt ModelNull
  push Not
  rfl

/-- `ModelNull` is the exact logical negation of `ModelAlt`. -/
theorem modelNull_iff_not_modelAlt {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ} :
    ModelNull μ v ε q ↔ ¬ ModelAlt μ v ε q := by
  rw [modelAlt_iff_not_modelNull, not_not]

/-- The auditor's budget-$m$ null hypothesis
$H_0^{\mathrm{aud}, [m]} : \exists \tau \in \{1, \dots, m\}, \forall t \geq \tau,
V(S_t^\pi) < q$, asserting that the auditor identifies and remains in a failure mode
starting within budget $m$. -/
def AuditorNullFinite (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) : Prop :=
  ∃ τ ∈ Finset.Icc 1 m, ∀ t ≥ τ, subgroupAccuracy μ v (S t) < q

/-- Definitional expansion of `AuditorNullFinite`. -/
lemma auditorNullFinite_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) :
    AuditorNullFinite μ v q S m =
      ∃ τ ∈ Finset.Icc 1 m, ∀ t ≥ τ, subgroupAccuracy μ v (S t) < q :=
  rfl

/-- Characterization of `AuditorNullFinite`. -/
lemma auditorNullFinite_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} {m : ℕ} :
    AuditorNullFinite μ v q S m ↔
      ∃ τ ∈ Finset.Icc 1 m, ∀ t ≥ τ, subgroupAccuracy μ v (S t) < q :=
  Iff.rfl

/-- The auditor's budget-$m$ alternative hypothesis
$H_1^{\mathrm{aud}, [m]} : \forall \tau \in \{1, \dots, m\}, \exists t \geq \tau,
V(S_t^\pi) \geq q$. -/
def AuditorAltFinite (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) : Prop :=
  ∀ τ ∈ Finset.Icc 1 m, ∃ t ≥ τ, q ≤ subgroupAccuracy μ v (S t)

/-- Definitional expansion of `AuditorAltFinite`. -/
lemma auditorAltFinite_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) :
    AuditorAltFinite μ v q S m =
      ∀ τ ∈ Finset.Icc 1 m, ∃ t ≥ τ, q ≤ subgroupAccuracy μ v (S t) :=
  rfl

/-- Characterization of `AuditorAltFinite`. -/
lemma auditorAltFinite_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} {m : ℕ} :
    AuditorAltFinite μ v q S m ↔
      ∀ τ ∈ Finset.Icc 1 m, ∃ t ≥ τ, q ≤ subgroupAccuracy μ v (S t) :=
  Iff.rfl

/-- `AuditorAltFinite` is the exact logical negation of `AuditorNullFinite`. -/
theorem auditorAltFinite_iff_not_auditorNullFinite {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ}
    {S : ℕ → Set 𝒳} {m : ℕ} :
    AuditorAltFinite μ v q S m ↔ ¬ AuditorNullFinite μ v q S m := by
  unfold AuditorAltFinite AuditorNullFinite
  push Not
  rfl

/-- The simplified auditor null hypothesis starting at time $m$:
$H_0^{\mathrm{aud}, m} : \forall t \geq m, V(S_t^\pi) < q$. -/
def AuditorNullSimple (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) : Prop :=
  ∀ t ≥ m, subgroupAccuracy μ v (S t) < q

/-- Definitional expansion of `AuditorNullSimple`. -/
lemma auditorNullSimple_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) :
    AuditorNullSimple μ v q S m = ∀ t ≥ m, subgroupAccuracy μ v (S t) < q :=
  rfl

/-- Characterization of `AuditorNullSimple`. -/
lemma auditorNullSimple_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} {m : ℕ} :
    AuditorNullSimple μ v q S m ↔ ∀ t ≥ m, subgroupAccuracy μ v (S t) < q :=
  Iff.rfl

/-- The simplified auditor alternative hypothesis starting at time $m$:
$H_1^{\mathrm{aud}, m} : \exists t \geq m, V(S_t^\pi) \geq q$. -/
def AuditorAltSimple (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) : Prop :=
  ∃ t ≥ m, q ≤ subgroupAccuracy μ v (S t)

/-- Definitional expansion of `AuditorAltSimple`. -/
lemma auditorAltSimple_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) (m : ℕ) :
    AuditorAltSimple μ v q S m = ∃ t ≥ m, q ≤ subgroupAccuracy μ v (S t) :=
  rfl

/-- Characterization of `AuditorAltSimple`. -/
lemma auditorAltSimple_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} {m : ℕ} :
    AuditorAltSimple μ v q S m ↔ ∃ t ≥ m, q ≤ subgroupAccuracy μ v (S t) :=
  Iff.rfl

/-- `AuditorAltSimple` is the exact logical negation of `AuditorNullSimple`. -/
theorem auditorAltSimple_iff_not_auditorNullSimple {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ}
    {S : ℕ → Set 𝒳} {m : ℕ} :
    AuditorAltSimple μ v q S m ↔ ¬ AuditorNullSimple μ v q S m := by
  unfold AuditorAltSimple AuditorNullSimple
  push Not
  rfl

/-- `AuditorNullFinite` implies `AuditorNullSimple` at the budget endpoint `m`. -/
lemma AuditorNullFinite.to_simple {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} {m : ℕ}
    (h : AuditorNullFinite μ v q S m) : AuditorNullSimple μ v q S m := by
  obtain ⟨τ, hτ, hlt⟩ := h
  rw [Finset.mem_Icc] at hτ
  exact fun t ht ↦ hlt t (hτ.2.trans ht)

/-- For `1 ≤ m`, `AuditorNullSimple` implies `AuditorNullFinite` by taking $\tau = m$. -/
lemma AuditorNullSimple.to_finite {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} {m : ℕ}
    (hm : 1 ≤ m) (h : AuditorNullSimple μ v q S m) : AuditorNullFinite μ v q S m :=
  ⟨m, Finset.mem_Icc.mpr ⟨hm, le_rfl⟩, h⟩

/-- Mutual exclusivity of `ModelNull` and `AuditorNullFinite`: if every subgroup in
$\mathcal{S}_\epsilon$ has accuracy at least $q$ and the auditor selects subgroups in
$\mathcal{S}_\epsilon$ at all steps $t \geq 1$, then $H_0^{\mathrm{mod}}$ and
$H_0^{\mathrm{aud}, [m]}$ cannot hold simultaneously. -/
theorem not_modelNull_and_auditorNullFinite {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ}
    {S : ℕ → Set 𝒳} {m : ℕ} (hm : 1 ≤ m) (hS : ∀ t ≥ 1, S t ∈ subgroupFamily μ ε) :
    ¬ (ModelNull μ v ε q ∧ AuditorNullFinite μ v q S m) := by
  rintro ⟨hmod, haud⟩
  obtain ⟨τ, hτ, hlt⟩ := haud
  rw [Finset.mem_Icc] at hτ
  have hge := hmod (S m) (hS m hm)
  have hlt_m := hlt m hτ.2
  linarith

/-- Mutual exclusivity of `ModelNull` and `AuditorNullSimple`: for $m \geq 1$ and an
$\mathcal{S}_\epsilon$-valued strategy, $H_0^{\mathrm{mod}}$ and $H_0^{\mathrm{aud}, m}$ cannot
hold simultaneously. -/
theorem not_modelNull_and_auditorNullSimple {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ}
    {S : ℕ → Set 𝒳} {m : ℕ} (hm : 1 ≤ m) (hS : ∀ t ≥ 1, S t ∈ subgroupFamily μ ε) :
    ¬ (ModelNull μ v ε q ∧ AuditorNullSimple μ v q S m) := by
  rintro ⟨hmod, haud⟩
  exact not_modelNull_and_auditorNullFinite hm hS ⟨hmod, haud.to_finite hm⟩

/-- The limiting auditor null hypothesis
$H_0^{\mathrm{aud}, \mathbb{N}} : \exists \tau \geq 1, \forall t \geq \tau, V(S_t^\pi) < q$. -/
def AuditorNullInf (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) : Prop :=
  ∃ τ ≥ 1, ∀ t ≥ τ, subgroupAccuracy μ v (S t) < q

/-- Definitional expansion of `AuditorNullInf`. -/
lemma auditorNullInf_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) :
    AuditorNullInf μ v q S = ∃ τ ≥ 1, ∀ t ≥ τ, subgroupAccuracy μ v (S t) < q :=
  rfl

/-- Characterization of `AuditorNullInf`. -/
lemma auditorNullInf_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} :
    AuditorNullInf μ v q S ↔ ∃ τ ≥ 1, ∀ t ≥ τ, subgroupAccuracy μ v (S t) < q :=
  Iff.rfl

/-- The limiting auditor alternative hypothesis
$H_1^{\mathrm{aud}, \mathbb{N}} : \forall \tau \geq 1, \exists t \geq \tau,
V(S_t^\pi) \geq q$. -/
def AuditorAltInf (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) : Prop :=
  ∀ τ ≥ 1, ∃ t ≥ τ, q ≤ subgroupAccuracy μ v (S t)

/-- Definitional expansion of `AuditorAltInf`. -/
lemma auditorAltInf_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (q : ℝ) (S : ℕ → Set 𝒳) :
    AuditorAltInf μ v q S = ∀ τ ≥ 1, ∃ t ≥ τ, q ≤ subgroupAccuracy μ v (S t) :=
  rfl

/-- Characterization of `AuditorAltInf`. -/
lemma auditorAltInf_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ} {S : ℕ → Set 𝒳} :
    AuditorAltInf μ v q S ↔ ∀ τ ≥ 1, ∃ t ≥ τ, q ≤ subgroupAccuracy μ v (S t) :=
  Iff.rfl

/-- `AuditorAltInf` is the exact logical negation of `AuditorNullInf`. -/
theorem auditorAltInf_iff_not_auditorNullInf {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ}
    {S : ℕ → Set 𝒳} :
    AuditorAltInf μ v q S ↔ ¬ AuditorNullInf μ v q S := by
  unfold AuditorAltInf AuditorNullInf
  push Not
  rfl

/-- $H_0^{\mathrm{aud}, \mathbb{N}}$ is the increasing union $\bigcup_{m \geq 1}
H_0^{\mathrm{aud}, [m]}$. -/
theorem auditorNullInf_iff_exists_auditorNullFinite {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ}
    {S : ℕ → Set 𝒳} :
    AuditorNullInf μ v q S ↔ ∃ m ≥ 1, AuditorNullFinite μ v q S m := by
  constructor
  · rintro ⟨τ, hτ1, hlt⟩
    exact ⟨τ, hτ1, τ, Finset.mem_Icc.mpr ⟨hτ1, le_rfl⟩, hlt⟩
  · rintro ⟨m, _, τ, hτ, hlt⟩
    rw [Finset.mem_Icc] at hτ
    exact ⟨τ, hτ.1, hlt⟩

/-- $H_1^{\mathrm{aud}, \mathbb{N}}$ is the decreasing intersection $\bigcap_{m \geq 1}
H_1^{\mathrm{aud}, [m]}$. -/
theorem auditorAltInf_iff_forall_auditorAltFinite {μ : Measure 𝒳} {v : 𝒳 → ℝ} {q : ℝ}
    {S : ℕ → Set 𝒳} :
    AuditorAltInf μ v q S ↔ ∀ m ≥ 1, AuditorAltFinite μ v q S m := by
  rw [auditorAltInf_iff_not_auditorNullInf, auditorNullInf_iff_exists_auditorNullFinite]
  push Not
  simp only [auditorAltFinite_iff_not_auditorNullFinite]

end DuelingHypotheses

/-! ### Asymptotic consistency and duality of the model's and auditor's nulls -/

section Duality

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- An auditing strategy selecting subgroups $(S_t^\pi)_{t \geq 1}$ is *asymptotically
consistent* if whenever a failure mode $S^* \in \mathcal{S}_\epsilon$ with $V(S^*) < q$ exists,
the performance of the selected subgroups converges to a limit strictly below $q$:
$\lim_{t \to \infty} V(S_t^\pi) < q$. -/
def IsAsymptoticallyConsistent (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ)
    (S : ℕ → Set 𝒳) : Prop :=
  ModelAlt μ v ε q → ∃ L < q, Tendsto (fun t ↦ subgroupAccuracy μ v (S t)) atTop (𝓝 L)

/-- Definitional expansion of `IsAsymptoticallyConsistent`. -/
lemma isAsymptoticallyConsistent_def (μ : Measure 𝒳) (v : 𝒳 → ℝ) (ε q : ℝ)
    (S : ℕ → Set 𝒳) :
    IsAsymptoticallyConsistent μ v ε q S =
      (ModelAlt μ v ε q → ∃ L < q, Tendsto (fun t ↦ subgroupAccuracy μ v (S t)) atTop (𝓝 L)) :=
  rfl

/-- Characterization of `IsAsymptoticallyConsistent`. -/
lemma isAsymptoticallyConsistent_iff {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ}
    {S : ℕ → Set 𝒳} :
    IsAsymptoticallyConsistent μ v ε q S ↔
      (ModelAlt μ v ε q → ∃ L < q, Tendsto (fun t ↦ subgroupAccuracy μ v (S t)) atTop (𝓝 L)) :=
  Iff.rfl

/-- Under an asymptotically consistent auditing strategy, the existence of a failure mode
(`ModelAlt`) implies that $V(S_t^\pi) < q$ for all sufficiently large $t \geq 1$. -/
theorem IsAsymptoticallyConsistent.auditorNullInf {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ}
    {S : ℕ → Set 𝒳} (hcons : IsAsymptoticallyConsistent μ v ε q S)
    (halt : ModelAlt μ v ε q) : AuditorNullInf μ v q S := by
  obtain ⟨L, hLq, ht⟩ := hcons halt
  have hev : ∀ᶠ t in atTop, subgroupAccuracy μ v (S t) < q :=
    ht.eventually (Iio_mem_nhds hLq)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  exact ⟨max N 1, le_max_right N 1, fun t ht' ↦ hN t ((le_max_left N 1).trans ht')⟩

/-- **Duality of the model's alternative and the auditor's limiting null (`\label{thm:duality}`,
second equivalence)**: under an asymptotically consistent auditing strategy selecting subgroups
$S_t^\pi \in \mathcal{S}_\epsilon$ for all $t \geq 1$,
$$(\exists m \geq 1,\, H_0^{\mathrm{aud}, [m]}) \iff H_0^{\mathrm{aud}, \mathbb{N}} \iff
H_1^{\mathrm{mod}}.$$ -/
theorem duality_model_auditor_null {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ}
    {S : ℕ → Set 𝒳} (hS : ∀ t ≥ 1, S t ∈ subgroupFamily μ ε)
    (hcons : IsAsymptoticallyConsistent μ v ε q S) :
    (∃ m ≥ 1, AuditorNullFinite μ v q S m) ↔ ModelAlt μ v ε q := by
  rw [← auditorNullInf_iff_exists_auditorNullFinite]
  constructor
  · rintro ⟨τ, hτ1, hlt⟩
    exact ⟨S τ, hS τ hτ1, hlt τ le_rfl⟩
  · exact hcons.auditorNullInf

/-- **Duality of the model's null and the auditor's limiting alternative (`\label{thm:duality}`,
first equivalence)**: under an asymptotically consistent auditing strategy selecting subgroups
$S_t^\pi \in \mathcal{S}_\epsilon$ for all $t \geq 1$,
$$(\forall m \geq 1,\, H_1^{\mathrm{aud}, [m]}) \iff H_1^{\mathrm{aud}, \mathbb{N}} \iff
H_0^{\mathrm{mod}}.$$ -/
theorem duality_model_auditor {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ}
    {S : ℕ → Set 𝒳} (hS : ∀ t ≥ 1, S t ∈ subgroupFamily μ ε)
    (hcons : IsAsymptoticallyConsistent μ v ε q S) :
    (∀ m ≥ 1, AuditorAltFinite μ v q S m) ↔ ModelNull μ v ε q := by
  rw [← auditorAltInf_iff_forall_auditorAltFinite, auditorAltInf_iff_not_auditorNullInf,
    modelNull_iff_not_modelAlt, auditorNullInf_iff_exists_auditorNullFinite]
  exact not_congr (duality_model_auditor_null hS hcons)

/-- **Almost-sure duality for adaptive random auditing strategies**:
on a probability space $(\Omega, P)$, if $S_t^\pi(\omega) \in \mathcal{S}_\epsilon$ for all
$t \geq 1$ and $\pi$ is asymptotically consistent $P$-almost surely, then $P$-almost surely
both $(\forall m \geq 1,\, H_1^{\mathrm{aud}, [m]}(\omega)) \iff H_0^{\mathrm{mod}}$ and
$(\exists m \geq 1,\, H_0^{\mathrm{aud}, [m]}(\omega)) \iff H_1^{\mathrm{mod}}$. -/
theorem duality_model_auditor_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure 𝒳} {v : 𝒳 → ℝ} {ε q : ℝ} {S : ℕ → Ω → Set 𝒳}
    (hS : ∀ᵐ ω ∂P, ∀ t ≥ 1, S t ω ∈ subgroupFamily μ ε)
    (hcons : ∀ᵐ ω ∂P, IsAsymptoticallyConsistent μ v ε q (fun t ↦ S t ω)) :
    ∀ᵐ ω ∂P,
      ((∀ m ≥ 1, AuditorAltFinite μ v q (fun t ↦ S t ω) m) ↔ ModelNull μ v ε q) ∧
      ((∃ m ≥ 1, AuditorNullFinite μ v q (fun t ↦ S t ω) m) ↔ ModelAlt μ v ε q) := by
  filter_upwards [hS, hcons] with ω hSω hconsω
  exact ⟨duality_model_auditor hSω hconsω, duality_model_auditor_null hSω hconsω⟩

end Duality

end Papers.arxiv_2605_07002
