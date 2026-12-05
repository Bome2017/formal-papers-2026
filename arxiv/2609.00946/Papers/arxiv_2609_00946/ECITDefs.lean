module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00946.SampleLifting
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Embedded Conditional Independence Tests: Definitions, Hypotheses, and Null Classes

Measure-theoretic setup of Section 3 (`sec:theory`) of `cit_for_llms.tex`:
* Single-observation and `n`-sample embedding maps `embedSample`, `embedSampleX`, `embedSampleZ`.
* Sample null and alternative classes `TextNullClass` ($\mathcal{P}_0$), `TextAltClass`
  ($\mathcal{P}_1$), `EmbeddedNullClass` ($\mathcal{P}_0^\omega$, Eq. (2) `eq:P0omega`),
  `XEmbeddedNullClass` ($\mathcal{P}_0^{\omega_X}$, Eq. (3) `eq:P0omegaX`),
  `EmbeddedProductNullClass` ($\mathcal{P}_0^{\omega,\otimes}$, L435),
  `EmbeddedMeanNullClass` ($\mathcal{P}_0^{\omega,\mathrm{mean}}$, Eq. (7) `eq:mean-hyp`),
  `XEmbeddedMeanNullClass` ($\mathcal{P}_0^{\omega_X,\mathrm{mean}}$, Eq. (8)
  `eq:mean-embedding_X`), `EmbeddedMeanProductNullClass`
  ($\mathcal{P}_0^{\omega,\mathrm{mean},\otimes}$, L691).
* Embedded conditional independence test `ecitTest` ($\varphi_\omega$, Eq. (5) `eq:ecit`), test
  statistic `ecitStat` ($T_{\varphi_\omega}$, L245), fixed Markov estimation procedure `estKernel`
  and induced joint law `ecitJointLaw` on `𝒮 × (ℬ × 𝒞) × ℝ` (L247-252), and level-`α` validity
  predicates `IsValidCIT` and `IsValidECIT` (Definition 4, `def:validity`).
* Hypotheses and assumptions on general probability spaces `(Ω, P)` (`HasCondDistrib`):
  `TextNull` / `TextAlt` (Eq. (1) `equ:hypothesis_text`), `EmbeddedNull` / `EmbeddedAlt`
  (Eq. (4) `equ:hypothesis_embedding`), `XEmbeddedNull` / `XEmbeddedAlt` (Eq. (6)
  `equ:hypothesis_embedding_X`), `GammaNoCondDep` (Assumption 1, `ass:gamma_no_cond_dep`),
  `GammaConverse` (Assumption 8, `ass:gamma_converse`), `EmbeddedMeanNull` / `EmbeddedMeanAlt`
  (Eq. (7) `eq:mean-hyp`), `XEmbeddedMeanNull` / `XEmbeddedMeanAlt`
  (Eq. (8) `eq:mean-embedding_X`), `BetaMeanNoCondDep` (Assumption 11, `ass:beta-mean`),
  `MeanGammaNoCondDep` (Assumption 13, `ass:mean-gamma`), `MeanSufficientZ` (condition `(ii')` of
  Theorem 14, `thm:mean-transfer`), plus sufficient null classes `SufficientNullClass`
  ($\mathcal{P}_0^{\mathrm{suff}}$, L351-354) and `MeanSufficientNullClass`
  ($\mathcal{P}_0^{\mathrm{suff,mean}}$, L693-695).

## Main declarations

* `Papers.arxiv_2609_00946.embedSample`, `embedSampleX`, `embedSampleZ`
* `Papers.arxiv_2609_00946.TextNullClass`, `TextAltClass`, `EmbeddedNullClass`,
  `XEmbeddedNullClass`, `EmbeddedProductNullClass`
* `Papers.arxiv_2609_00946.ecitTest`, `ecitStat`, `uniformMeasure_zero_one_Iic`,
  `ecitJointLaw`, `citRejectProb`, `ecitRejectProb`, `IsValidCIT`, `IsValidECIT`
* `Papers.arxiv_2609_00946.GammaNoCondDep`, `GammaConverse`, `BetaMeanNoCondDep`,
  `MeanGammaNoCondDep`, `MeanSufficientZ`, `SufficientNullClass`, `MeanSufficientNullClass`
* `Papers.arxiv_2609_00946.ecitRejectProb_le_of_ae_mem`: Step 3 class-parametric validity
  bridge.

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Eq. (1) (`\label{equ:hypothesis_text}`, L158-160),
  Section 3 (`\label{sec:theory}`, L188-257, Eqs. (2)-(5)), Subsections 3.1
  (`\label{subsec:suff_embedding_maps}`, L259-514, Eq. (6)) and 3.2
  (`\label{subsec:cond_mean_indep}`, L515-744, Eqs. (7)-(8)).

## Formalization Notes

None in definitions.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section SampleEmbeddings

/-- Joint sample embedding map $\bar\omega : \mathcal{S} \times \mathcal{B} \times \mathcal{C}
\to \mathcal{S}^\omega$ taking $(s, b, c)$ to
$i \mapsto (\omega_X(x_i, b), y_i, \omega_Z(z_i, c))$ (Eq. (5), `eq:ecit`, L196, L240). -/
@[expose]
def embedSample {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (b : ℬ) (c : 𝒞) : Fin n → 𝔛 × 𝒴 × 𝔗 :=
  fun i ↦ (ωX ((s i).1, b), (s i).2.1, ωZ ((s i).2.2, c))

@[simp]
lemma embedSample_apply {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (b : ℬ) (c : 𝒞) (i : Fin n) :
    embedSample ωX ωZ s b c i = (ωX ((s i).1, b), (s i).2.1, ωZ ((s i).2.2, c)) :=
  rfl

/-- Partial sample embedding $S^{\omega_X} = (\omega_X(X_i, \hat\beta), Y_i, Z_i)_{i=1}^n$
embedding only $X$ (L196). -/
@[expose]
def embedSampleX {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝔛 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (s : Fin n → 𝒳 × 𝒴 × 𝒵) (b : ℬ) : Fin n → 𝔛 × 𝒴 × 𝒵 :=
  fun i ↦ (ωX ((s i).1, b), (s i).2.1, (s i).2.2)

@[simp]
lemma embedSampleX_apply {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝔛 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (s : Fin n → 𝒳 × 𝒴 × 𝒵) (b : ℬ) (i : Fin n) :
    embedSampleX ωX s b i = (ωX ((s i).1, b), (s i).2.1, (s i).2.2) :=
  rfl

/-- Partial sample embedding $S^{\omega_Z} = (X_i, Y_i, \omega_Z(Z_i, \hat\gamma))_{i=1}^n$
embedding only $Z$ (L196). -/
@[expose]
def embedSampleZ {n : ℕ} {𝒳 𝒴 𝒵 𝒞 𝔗 : Type*}
    (ωZ : 𝒵 × 𝒞 → 𝔗) (s : Fin n → 𝒳 × 𝒴 × 𝒵) (c : 𝒞) : Fin n → 𝒳 × 𝒴 × 𝔗 :=
  fun i ↦ ((s i).1, (s i).2.1, ωZ ((s i).2.2, c))

@[simp]
lemma embedSampleZ_apply {n : ℕ} {𝒳 𝒴 𝒵 𝒞 𝔗 : Type*}
    (ωZ : 𝒵 × 𝒞 → 𝔗) (s : Fin n → 𝒳 × 𝒴 × 𝒵) (c : 𝒞) (i : Fin n) :
    embedSampleZ ωZ s c i = ((s i).1, (s i).2.1, ωZ ((s i).2.2, c)) :=
  rfl

/-- Joint measurability of `embedSample` when `ωX` and `ωZ` are measurable. -/
lemma measurable_embedSample {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    (hωX : Measurable ωX) (hωZ : Measurable ωZ) :
    Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ × 𝒞 ↦
      embedSample ωX ωZ p.1 p.2.1 p.2.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hsi : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ × 𝒞 ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  have hb : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ × 𝒞 ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hc : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ × 𝒞 ↦ p.2.2 :=
    measurable_snd.comp measurable_snd
  exact (hωX.comp ((measurable_fst.comp hsi).prodMk hb)).prodMk
    (((measurable_fst.comp measurable_snd).comp hsi).prodMk
      (hωZ.comp (((measurable_snd.comp measurable_snd).comp hsi).prodMk hc)))

/-- Joint measurability of `embedSampleX` when `ωX` is measurable. -/
lemma measurable_embedSampleX {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝔛 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝔛]
    {ωX : 𝒳 × ℬ → 𝔛} (hωX : Measurable ωX) :
    Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ ↦ embedSampleX ωX p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hsi : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × ℬ ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  exact (hωX.comp ((measurable_fst.comp hsi).prodMk measurable_snd)).prodMk
    (((measurable_fst.comp measurable_snd).comp hsi).prodMk
      ((measurable_snd.comp measurable_snd).comp hsi))

/-- Joint measurability of `embedSampleZ` when `ωZ` is measurable. -/
lemma measurable_embedSampleZ {n : ℕ} {𝒳 𝒴 𝒵 𝒞 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒞] [MeasurableSpace 𝔗]
    {ωZ : 𝒵 × 𝒞 → 𝔗} (hωZ : Measurable ωZ) :
    Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × 𝒞 ↦ embedSampleZ ωZ p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  have hsi : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × 𝒞 ↦ p.1 i :=
    (measurable_pi_apply i).comp measurable_fst
  exact (measurable_fst.comp hsi).prodMk
    (((measurable_fst.comp measurable_snd).comp hsi).prodMk
      (hωZ.comp (((measurable_snd.comp measurable_snd).comp hsi).prodMk measurable_snd)))

end SampleEmbeddings

section NullAndAltClasses

/-- Text-level `n`-sample null class $\mathcal{P}_0 = \{P_0^{\otimes n} : X \perp Y \mid Z
\text{ under } P_0\}$ (L200). -/
@[expose]
def TextNullClass (n : ℕ) (𝒳 𝒴 𝒵 : Type*)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] :
    Set (Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  {PS | ∃ P0 : Measure (𝒳 × 𝒴 × 𝒵),
    P0 ∈ CondIndepNullSet 𝒳 𝒴 𝒵 ∧ PS = Measure.pi fun _ : Fin n ↦ P0}

@[simp]
lemma mem_textNullClass_iff {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)} :
    PS ∈ TextNullClass n 𝒳 𝒴 𝒵 ↔
      ∃ P0 : Measure (𝒳 × 𝒴 × 𝒵),
        P0 ∈ CondIndepNullSet 𝒳 𝒴 𝒵 ∧ PS = Measure.pi fun _ : Fin n ↦ P0 :=
  Iff.rfl

/-- Text-level `n`-sample alternative class
$\mathcal{P}_1 = \{P_0^{\otimes n} : X \not\perp Y \mid Z \text{ under } P_0\}$ for probability
measures $P_0$ (L200). -/
@[expose]
def TextAltClass (n : ℕ) (𝒳 𝒴 𝒵 : Type*)
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] :
    Set (Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  {PS | ∃ P0 : Measure (𝒳 × 𝒴 × 𝒵),
    IsProbabilityMeasure P0 ∧ P0 ∉ CondIndepNullSet 𝒳 𝒴 𝒵 ∧
      PS = Measure.pi fun _ : Fin n ↦ P0}

@[simp]
lemma mem_textAltClass_iff {n : ℕ} {𝒳 𝒴 𝒵 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)} :
    PS ∈ TextAltClass n 𝒳 𝒴 𝒵 ↔
      ∃ P0 : Measure (𝒳 × 𝒴 × 𝒵),
        IsProbabilityMeasure P0 ∧ P0 ∉ CondIndepNullSet 𝒳 𝒴 𝒵 ∧
          PS = Measure.pi fun _ : Fin n ↦ P0 :=
  Iff.rfl

/-- Embedded sample null class $\mathcal{P}_0^\omega$ on $\mathcal{S}^\omega$ (Eq. (2),
`eq:P0omega`, L205-208); elements need not be product measures. -/
abbrev EmbeddedNullClass (n : ℕ) (𝔛 𝒴 𝔗 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗] :
    Set (Measure (Fin n → 𝔛 × 𝒴 × 𝔗)) :=
  SampleCondIndepNullSet n 𝔛 𝒴 𝔗

/-- Partial `X`-embedded sample null class $\mathcal{P}_0^{\omega_X}$ on $\mathcal{S}^{\omega_X}$
(Eq. (3), `eq:P0omegaX`, L210-213). -/
abbrev XEmbeddedNullClass (n : ℕ) (𝔛 𝒴 𝒵 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵] :
    Set (Measure (Fin n → 𝔛 × 𝒴 × 𝒵)) :=
  SampleCondIndepNullSet n 𝔛 𝒴 𝒵

/-- Product embedded sample null class $\mathcal{P}_0^{\omega,\otimes} = \{M^{\otimes n} :
M \in \mathrm{CondIndepNullSet}\;\mathfrak{X}\;\mathcal{Y}\;\mathfrak{Z}\}$ (L435). -/
@[expose]
def EmbeddedProductNullClass (n : ℕ) (𝔛 𝒴 𝔗 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗] :
    Set (Measure (Fin n → 𝔛 × 𝒴 × 𝔗)) :=
  {Q | ∃ M : Measure (𝔛 × 𝒴 × 𝔗),
    M ∈ CondIndepNullSet 𝔛 𝒴 𝔗 ∧ Q = Measure.pi fun _ : Fin n ↦ M}

@[simp]
lemma mem_embeddedProductNullClass_iff {n : ℕ} {𝔛 𝒴 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    {Q : Measure (Fin n → 𝔛 × 𝒴 × 𝔗)} :
    Q ∈ EmbeddedProductNullClass n 𝔛 𝒴 𝔗 ↔
      ∃ M : Measure (𝔛 × 𝒴 × 𝔗),
        M ∈ CondIndepNullSet 𝔛 𝒴 𝔗 ∧ Q = Measure.pi fun _ : Fin n ↦ M :=
  Iff.rfl

/-- By Lemma 19 (`lem:lift`), every `n`-fold product null measure lies in
`EmbeddedNullClass` ($\mathcal{P}_0^{\omega,\otimes} \subseteq \mathcal{P}_0^\omega$, L435). -/
theorem embeddedProductNullClass_subset_embeddedNullClass (n : ℕ) (𝔛 𝒴 𝔗 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗] :
    EmbeddedProductNullClass n 𝔛 𝒴 𝔗 ⊆ EmbeddedNullClass n 𝔛 𝒴 𝔗 := by
  rintro _ ⟨M, hM, rfl⟩
  exact pi_mem_sampleCondIndepNullSet_of_mem_condIndepNullSet hM

/-- Embedded conditional mean independence null class $\mathcal{P}_0^{\omega,\mathrm{mean}}$ on
$\mathcal{S}^\omega = (\mathfrak{X} \times \mathbb{R}^K \times \mathfrak{Z})^n$ (Eq. (7),
`eq:mean-hyp`, L535-536). -/
noncomputable abbrev EmbeddedMeanNullClass (n K : ℕ) (𝔛 𝔗 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗] :
    Set (Measure (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)) :=
  CondExpMeanSampleNullSet n 𝔛 (EuclideanSpace ℝ (Fin K)) 𝔗

/-- `X`-embedded conditional mean independence null class
$\mathcal{P}_0^{\omega_X,\mathrm{mean}}$ on
$\mathcal{S}^{\omega_X} = (\mathfrak{X} \times \mathbb{R}^K \times \mathcal{Z})^n$
(Eq. (8), `eq:mean-embedding_X`, L553-554). -/
noncomputable abbrev XEmbeddedMeanNullClass (n K : ℕ) (𝔛 𝒵 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒵] :
    Set (Measure (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵)) :=
  CondExpMeanSampleNullSet n 𝔛 (EuclideanSpace ℝ (Fin K)) 𝒵

/-- Product embedded conditional mean independence null class
$\mathcal{P}_0^{\omega,\mathrm{mean},\otimes}$ (L691). -/
@[expose]
noncomputable def EmbeddedMeanProductNullClass (n K : ℕ) (𝔛 𝔗 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗] :
    Set (Measure (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)) :=
  {Q | ∃ M : Measure (𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗),
    M ∈ CondExpMeanNullSet 𝔛 (EuclideanSpace ℝ (Fin K)) 𝔗 K id ∧
      Q = Measure.pi fun _ : Fin n ↦ M}

@[simp]
lemma mem_embeddedMeanProductNullClass_iff {n K : ℕ} {𝔛 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {Q : Measure (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗)} :
    Q ∈ EmbeddedMeanProductNullClass n K 𝔛 𝔗 ↔
      ∃ M : Measure (𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗),
        M ∈ CondExpMeanNullSet 𝔛 (EuclideanSpace ℝ (Fin K)) 𝔗 K id ∧
          Q = Measure.pi fun _ : Fin n ↦ M :=
  Iff.rfl

/-- By Lemma 20 (`lem:lifting-mean`), $\mathcal{P}_0^{\omega,\mathrm{mean},\otimes} \subseteq
\mathcal{P}_0^{\omega,\mathrm{mean}}$ (L691). -/
theorem embeddedMeanProductNullClass_subset_embeddedMeanNullClass (n K : ℕ) (𝔛 𝔗 : Type*)
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗] :
    EmbeddedMeanProductNullClass n K 𝔛 𝔗 ⊆ EmbeddedMeanNullClass n K 𝔛 𝔗 := by
  rintro _ ⟨M, hM, rfl⟩
  exact pi_mem_condExpMeanSampleNullSet_of_mem_condExpMeanNullSet hM

end NullAndAltClasses

section TestsAndJointLaw

/-- The embedded conditional independence test $\varphi_\omega(s, b, c, u) =
\psi(\bar\omega(s, b, c), u) \in \mathrm{Bool}$ (Eq. (5), `eq:ecit`, L237-239, with `false = 0`
for $H_0$ and `true = 1` for $H_1$). -/
@[expose]
def ecitTest {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool)
    (p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) × ℝ) : Bool :=
  ψ (embedSample ωX ωZ p.1 p.2.1.1 p.2.1.2, p.2.2)

@[simp]
lemma ecitTest_apply {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (b : ℬ) (c : 𝒞) (u : ℝ) :
    ecitTest ωX ωZ ψ (s, (b, c), u) = ψ (embedSample ωX ωZ s b c, u) :=
  rfl

/-- Test statistic $T_{\varphi_\omega}(s, b, c, u) = T_\psi(\bar\omega(s, b, c), u)$ of the eCIT
(L245). -/
@[expose]
def ecitStat {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (Tψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → ℝ)
    (p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) × ℝ) : ℝ :=
  Tψ (embedSample ωX ωZ p.1 p.2.1.1 p.2.1.2, p.2.2)

@[simp]
lemma ecitStat_apply {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (Tψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → ℝ)
    (s : Fin n → 𝒳 × 𝒴 × 𝒵) (b : ℬ) (c : 𝒞) (u : ℝ) :
    ecitStat ωX ωZ Tψ (s, (b, c), u) = Tψ (embedSample ωX ωZ s b c, u) :=
  rfl

/-- Measurability of `ecitTest` (Eq. (5), `eq:ecit`). -/
lemma measurable_ecitTest {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool}
    (hωX : Measurable ωX) (hωZ : Measurable ωZ) (hψ : Measurable ψ) :
    Measurable (ecitTest ωX ωZ ψ) := by
  have hemb : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) × ℝ ↦
      embedSample ωX ωZ p.1 p.2.1.1 p.2.1.2 :=
    (measurable_embedSample hωX hωZ).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact hψ.comp (hemb.prodMk (measurable_snd.comp measurable_snd))

/-- Measurability of `ecitStat`. -/
lemma measurable_ecitStat {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {Tψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → ℝ}
    (hωX : Measurable ωX) (hωZ : Measurable ωZ) (hTψ : Measurable Tψ) :
    Measurable (ecitStat ωX ωZ Tψ) := by
  have hemb : Measurable fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) × ℝ ↦
      embedSample ωX ωZ p.1 p.2.1.1 p.2.1.2 :=
    (measurable_embedSample hωX hωZ).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  exact hTψ.comp (hemb.prodMk (measurable_snd.comp measurable_snd))

/-- Lower-tail evaluation `(TauCeti.Probability.uniformMeasure 0 1) {u : ℝ | u ≤ α} =
ENNReal.ofReal α` for `α ≤ 1`. -/
@[simp]
lemma uniformMeasure_zero_one_Iic {α : ℝ} (h1 : α ≤ 1) :
    TauCeti.Probability.uniformMeasure 0 1 {u : ℝ | u ≤ α} = ENNReal.ofReal α := by
  have h_inter : {u : ℝ | u ≤ α} ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 α := by
    ext u
    exact ⟨fun ⟨huα, hu0, _⟩ ↦ ⟨hu0, huα⟩, fun ⟨hu0, huα⟩ ↦ ⟨huα, hu0, huα.trans h1⟩⟩
  rw [TauCeti.Probability.uniformMeasure_apply, h_inter, Real.volume_Ioc, sub_zero, sub_zero,
    ENNReal.ofReal_one, inv_one, one_mul]

/-- Joint probability law of $(S, (\hat\beta, \hat\gamma), U)$ on
$\mathcal{S} \times (\mathcal{B} \times \mathcal{C}) \times \mathbb{R}$ induced by a sample law
`PS`, a fixed Markov estimation procedure `estKernel : Kernel 𝒮 (ℬ × 𝒞)`, and independent
randomization $U \sim \mathrm{Unif}[0, 1]$ (L247-252). Explicitly reassociated from
`(PS ⊗ₘ estKernel).prod (TauCeti.Probability.uniformMeasure 0 1)` onto `𝒮 × ((ℬ × 𝒞) × ℝ)`. -/
@[expose]
noncomputable def ecitJointLaw {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    (PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵))
    (estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)) :
    Measure ((Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) × ℝ) :=
  ((PS ⊗ₘ estKernel).prod (TauCeti.Probability.uniformMeasure 0 1)).map
    (MeasurableEquiv.prodAssoc :
      ((Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞)) × ℝ ≃ᵐ (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) × ℝ)

instance instIsProbabilityMeasureEcitJointLaw {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    (PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) [IsProbabilityMeasure PS]
    (estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)) [IsMarkovKernel estKernel] :
    IsProbabilityMeasure (ecitJointLaw PS estKernel) :=
  (Measure.isProbabilityMeasure_map_iff MeasurableEquiv.prodAssoc.measurable.aemeasurable).mpr
    inferInstance

/-- Rejection probability
$Q(\psi = 1) := (Q \otimes \mathrm{Unif}[0, 1])(\{\psi = \mathrm{true}\})$ of a randomized CIT
$\psi$ on the embedded sample space (L243-244). -/
@[expose]
noncomputable def citRejectProb {n : ℕ} {𝔛 𝒴 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    (ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool)
    (Q : Measure (Fin n → 𝔛 × 𝒴 × 𝔗)) : ℝ :=
  (Q.prod (TauCeti.Probability.uniformMeasure 0 1)).real {p | ψ p = true}

/-- Rejection probability $\mathbb{P}^S(\varphi_\omega = 1)$ of the eCIT under the joint law
induced by `PS` and `estKernel` (L251-252). -/
@[expose]
noncomputable def ecitRejectProb {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool)
    (estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞))
    (PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) : ℝ :=
  (ecitJointLaw PS estKernel).real {p | ecitTest ωX ωZ ψ p = true}

/-- **Definition 4 (`def:validity`, embedded CIT)**: a CIT $\psi$ is valid for a class
$\mathcal{Q}$ of probability measures on $\mathcal{S}^\omega$ at level $\alpha$ if
$\sup_{Q \in \mathcal{Q}} Q(\psi = 1) \le \alpha$, equivalently $\forall Q \in \mathcal{Q},\;
Q(\psi = 1) \le \alpha$ (including when $\mathcal{Q}$ is empty). -/
@[expose]
def IsValidCIT {n : ℕ} {𝔛 𝒴 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    (ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool)
    (𝒬 : Set (Measure (Fin n → 𝔛 × 𝒴 × 𝔗))) (α : ℝ) : Prop :=
  ∀ Q ∈ 𝒬, citRejectProb ψ Q ≤ α

@[simp]
lemma isValidCIT_iff {n : ℕ} {𝔛 𝒴 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool}
    {𝒬 : Set (Measure (Fin n → 𝔛 × 𝒴 × 𝔗))} {α : ℝ} :
    IsValidCIT ψ 𝒬 α ↔ ∀ Q ∈ 𝒬, citRejectProb ψ Q ≤ α :=
  Iff.rfl

/-- Equivalence between `IsValidCIT` and the conditional `sSup` inequality of Definition 4 on
nonempty classes $\mathcal{Q}$. -/
lemma isValidCIT_iff_sSup_le {n : ℕ} {𝔛 𝒴 𝔗 : Type*}
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool}
    {𝒬 : Set (Measure (Fin n → 𝔛 × 𝒴 × 𝔗))} (h𝒬 : 𝒬.Nonempty)
    (hQ_prob : ∀ Q ∈ 𝒬, IsProbabilityMeasure Q) {α : ℝ} :
    IsValidCIT ψ 𝒬 α ↔ sSup (citRejectProb ψ '' 𝒬) ≤ α := by
  have h_bdd : BddAbove (citRejectProb ψ '' 𝒬) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    have : IsProbabilityMeasure Q := hQ_prob Q hQ
    exact measureReal_le_one
  rw [csSup_le_iff h_bdd (h𝒬.image _), Set.forall_mem_image]
  rfl

/-- **Definition 4 (`def:validity`, eCIT)**: the eCIT $\varphi_\omega = \psi \circ \bar\omega$
with fixed estimation kernel `estKernel` is valid for $\mathcal{P}$ at level $\alpha$ if
$\sup_{P^S \in \mathcal{P}} P^S(\varphi_\omega = 1) \le \alpha$ (L358-362). -/
@[expose]
def IsValidECIT {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool)
    (estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞))
    (Pset : Set (Measure (Fin n → 𝒳 × 𝒴 × 𝒵))) (α : ℝ) : Prop :=
  ∀ PS ∈ Pset, ecitRejectProb ωX ωZ ψ estKernel PS ≤ α

@[simp]
lemma isValidECIT_iff {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool}
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)}
    {Pset : Set (Measure (Fin n → 𝒳 × 𝒴 × 𝒵))} {α : ℝ} :
    IsValidECIT ωX ωZ ψ estKernel Pset α ↔
      ∀ PS ∈ Pset, ecitRejectProb ωX ωZ ψ estKernel PS ≤ α :=
  Iff.rfl

/-- Equivalence between `IsValidECIT` and the conditional `sSup` inequality of Definition 4 on
nonempty classes $\mathcal{P}$ of probability measures. -/
lemma isValidECIT_iff_sSup_le {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool}
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel]
    {Pset : Set (Measure (Fin n → 𝒳 × 𝒴 × 𝒵))} (hPset : Pset.Nonempty)
    (hP_prob : ∀ PS ∈ Pset, IsProbabilityMeasure PS) {α : ℝ} :
    IsValidECIT ωX ωZ ψ estKernel Pset α ↔
      sSup (ecitRejectProb ωX ωZ ψ estKernel '' Pset) ≤ α := by
  have h_bdd : BddAbove (ecitRejectProb ωX ωZ ψ estKernel '' Pset) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨PS, hPS, rfl⟩
    have : IsProbabilityMeasure PS := hP_prob PS hPS
    exact measureReal_le_one
  rw [csSup_le_iff h_bdd (hPset.image _), Set.forall_mem_image]
  rfl

end TestsAndJointLaw

section HypothesesAndAssumptions

/-- Text-level conditional independence null hypothesis $H_0 : Y \perp X \mid Z$
(`equ:hypothesis_text`, L158-160; symmetric to $X \perp Y \mid Z$). -/
@[expose]
def TextNull {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω]
    [m𝒳 : MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (Z : Ω → 𝒵) (P : Measure Ω) : Prop :=
  SubsigmaCondIndep (m𝒵.comap Z) (m𝒴.comap Y) (m𝒳.comap X) P

/-- Text-level conditional dependence alternative $H_1 : Y \not\perp X \mid Z$
(`equ:hypothesis_text`, L158-160). -/
@[expose]
def TextAlt {Ω 𝒳 𝒴 𝒵 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (X : Ω → 𝒳) (Y : Ω → 𝒴) (Z : Ω → 𝒵) (P : Measure Ω) : Prop :=
  ¬ TextNull X Y Z P

/-- Embedded null hypothesis $H_0^\omega : \mathbb{P}^{S^\omega \mid \hat\theta} \in
\mathcal{P}_0^\omega$ $\mathbb{P}^{\hat\theta}$-a.s. (`equ:hypothesis_embedding`, L227-228),
parameterized by a regular conditional distribution `κ`. -/
@[expose]
def EmbeddedNull {n : ℕ} {Ω Θ 𝔛 𝒴 𝔗 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    (κ : Kernel Θ (Fin n → 𝔛 × 𝒴 × 𝔗)) (θ_hat : Ω → Θ) (P : Measure Ω) : Prop :=
  ∀ᵐ θ ∂(P.map θ_hat), κ θ ∈ EmbeddedNullClass n 𝔛 𝒴 𝔗

/-- Embedded alternative hypothesis $H_1^\omega : \mathbb{P}^{\hat\theta}
(\mathbb{P}^{S^\omega \mid \hat\theta} \in \mathcal{P}_0^\omega) < 1$
(`equ:hypothesis_embedding`, L230-231). -/
@[expose]
def EmbeddedAlt {n : ℕ} {Ω Θ 𝔛 𝒴 𝔗 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝔗]
    (κ : Kernel Θ (Fin n → 𝔛 × 𝒴 × 𝔗)) (θ_hat : Ω → Θ) (P : Measure Ω) : Prop :=
  (P.map θ_hat) {θ | κ θ ∈ EmbeddedNullClass n 𝔛 𝒴 𝔗} < 1

/-- Partial `X`-embedded null hypothesis $H_0^{\omega_X} :
\mathbb{P}^{S^{\omega_X} \mid \hat\beta} \in \mathcal{P}_0^{\omega_X}$
$\mathbb{P}^{\hat\beta}$-a.s. (`equ:hypothesis_embedding_X`, L265). -/
@[expose]
def XEmbeddedNull {n : ℕ} {Ω ℬ 𝔛 𝒴 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace ℬ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (κX : Kernel ℬ (Fin n → 𝔛 × 𝒴 × 𝒵)) (β_hat : Ω → ℬ) (P : Measure Ω) : Prop :=
  ∀ᵐ b ∂(P.map β_hat), κX b ∈ XEmbeddedNullClass n 𝔛 𝒴 𝒵

/-- Partial `X`-embedded alternative hypothesis $H_1^{\omega_X}$
(`equ:hypothesis_embedding_X`, L267). -/
@[expose]
def XEmbeddedAlt {n : ℕ} {Ω ℬ 𝔛 𝒴 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace ℬ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    (κX : Kernel ℬ (Fin n → 𝔛 × 𝒴 × 𝒵)) (β_hat : Ω → ℬ) (P : Measure Ω) : Prop :=
  (P.map β_hat) {b | κX b ∈ XEmbeddedNullClass n 𝔛 𝒴 𝒵} < 1

/-- **Assumption 1 (`ass:gamma_no_cond_dep`, L275-277)**: either
(a) $\hat\gamma \perp Y^n \mid ((X^{\omega_X}, Z)^n, \hat\beta)$ or
(b) $\hat\gamma \perp X^{\omega_X, n} \mid ((Y, Z)^n, \hat\beta)$. -/
@[expose]
def GammaNoCondDep {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*} [MeasurableSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    (ωX : 𝒳 × ℬ → 𝔛) (S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵)
    (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  SubsigmaCondIndep
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
        (fun ω i ↦ ωX ((S ω i).1, β_hat ω)) ⊔
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
      mℬ.comap β_hat)
    (m𝒞.comap γ_hat)
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
    P ∨
  SubsigmaCondIndep
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap (fun ω i ↦ (S ω i).2.1) ⊔
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
      mℬ.comap β_hat)
    (m𝒞.comap γ_hat)
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun ω i ↦ ωX ((S ω i).1, β_hat ω))
    P

/-- Sufficient condition `(i) ∨ (ii)` of **Theorem 3 (`thm:text0_implies_emb0_Z`, L311)**:
either $X^{\omega_X,n} \perp Z^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n})$ or
$Y^n \perp Z^n \mid (\hat\gamma, \hat\beta, Z^{\omega_Z,n})$. -/
@[expose]
def SufficientEmbeddingZ {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*} [MeasurableSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    [m𝔛 : MeasurableSpace 𝔛] [m𝔗 : MeasurableSpace 𝔗]
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗) (S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵)
    (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  let mC₀ : MeasurableSpace Ω :=
    m𝒞.comap γ_hat ⊔ mℬ.comap β_hat ⊔
      (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
        fun ω i ↦ ωZ ((S ω i).2.2, γ_hat ω)
  SubsigmaCondIndep mC₀
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun ω i ↦ ωX ((S ω i).1, β_hat ω))
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2)
    P ∨
  SubsigmaCondIndep mC₀
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap fun ω i ↦ (S ω i).2.2)
    P

/-- **Assumption 8 (`ass:gamma_converse`, L455-458)**, branch (a):
$\hat\gamma \perp Y^n \mid (Z^n, \hat\beta)$. -/
@[expose]
def GammaConverseA {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 : Type*} [MeasurableSpace Ω]
    [m𝒴 : MeasurableSpace 𝒴] [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞]
    (S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵) (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  SubsigmaCondIndep
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
      mℬ.comap β_hat)
    (m𝒞.comap γ_hat)
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun ω i ↦ (S ω i).2.1)
    P

/-- Branch (b) of **Assumption 8 (`ass:gamma_converse`, L457)**:
$\hat\gamma \perp X^{\omega_X,n} \mid (Z^n, \hat\beta)$. -/
@[expose]
def GammaConverseB {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*} [MeasurableSpace Ω]
    [m𝒵 : MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [m𝒞 : MeasurableSpace 𝒞] [m𝔛 : MeasurableSpace 𝔛]
    (ωX : 𝒳 × ℬ → 𝔛) (S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵)
    (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  SubsigmaCondIndep
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω i ↦ (S ω i).2.2) ⊔
      mℬ.comap β_hat)
    (m𝒞.comap γ_hat)
    ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
      fun ω i ↦ ωX ((S ω i).1, β_hat ω))
    P

/-- **Assumption 8 (`ass:gamma_converse`, L455-458)**: disjunction of branches (a) and (b). -/
@[expose]
def GammaConverse {n : ℕ} {Ω 𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛]
    (ωX : 𝒳 × ℬ → 𝔛) (S : Ω → Fin n → 𝒳 × 𝒴 × 𝒵)
    (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  GammaConverseA S β_hat γ_hat P ∨ GammaConverseB ωX S β_hat γ_hat P

/-- Embedded conditional mean independence null hypothesis $H_0^{\omega,\mathrm{mean}}$
(`eq:mean-hyp`, L525-527). -/
@[expose]
def EmbeddedMeanNull {n K : ℕ} {Ω Θ 𝔛 𝔗 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    (κ : Kernel Θ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗))
    (θ_hat : Ω → Θ) (P : Measure Ω) : Prop :=
  ∀ᵐ θ ∂(P.map θ_hat), κ θ ∈ EmbeddedMeanNullClass n K 𝔛 𝔗

/-- Embedded conditional mean independence alternative hypothesis $H_1^{\omega,\mathrm{mean}}$
(`eq:mean-hyp`, L529-531). -/
@[expose]
def EmbeddedMeanAlt {n K : ℕ} {Ω Θ 𝔛 𝔗 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    (κ : Kernel Θ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝔗))
    (θ_hat : Ω → Θ) (P : Measure Ω) : Prop :=
  (P.map θ_hat) {θ | κ θ ∈ EmbeddedMeanNullClass n K 𝔛 𝔗} < 1

/-- Partial `X`-embedded conditional mean independence null hypothesis
$H_0^{\omega_X,\mathrm{mean}}$ (`eq:mean-embedding_X`, L543-545). -/
@[expose]
def XEmbeddedMeanNull {n K : ℕ} {Ω ℬ 𝔛 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace ℬ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒵]
    (κX : Kernel ℬ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵))
    (β_hat : Ω → ℬ) (P : Measure Ω) : Prop :=
  ∀ᵐ b ∂(P.map β_hat), κX b ∈ XEmbeddedMeanNullClass n K 𝔛 𝒵

/-- Partial `X`-embedded conditional mean independence alternative hypothesis
$H_1^{\omega_X,\mathrm{mean}}$ (`eq:mean-embedding_X`, L547-549). -/
@[expose]
def XEmbeddedMeanAlt {n K : ℕ} {Ω ℬ 𝔛 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace ℬ]
    [MeasurableSpace 𝔛] [MeasurableSpace 𝒵]
    (κX : Kernel ℬ (Fin n → 𝔛 × EuclideanSpace ℝ (Fin K) × 𝒵))
    (β_hat : Ω → ℬ) (P : Measure Ω) : Prop :=
  (P.map β_hat) {b | κX b ∈ XEmbeddedMeanNullClass n K 𝔛 𝒵} < 1

/-- **Assumption 11 (`ass:beta-mean`, L557-560)**:
$\mathbb{E}[Y_i \mid X^n, Z^n, \hat\beta] = \mathbb{E}[Y_i \mid X^n, Z^n]$ a.s. for all $i$. -/
@[expose]
def BetaMeanNoCondDep {n K : ℕ} {Ω 𝒳 𝒵 ℬ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    (S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)
    (β_hat : Ω → ℬ) (P : Measure Ω) : Prop :=
  ∀ i : Fin n,
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun ω j ↦ (S ω j).1) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]
      =ᵐ[P]
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun ω j ↦ (S ω j).1) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2)]

/-- **Assumption 13 (`ass:mean-gamma`, L612-615)**:
$\mathbb{E}[Y_i \mid X^{\omega_X,n}, Z^n, \hat\theta] =
\mathbb{E}[Y_i \mid X^{\omega_X,n}, Z^n, \hat\beta]$ a.s. for all $i$. -/
@[expose]
def MeanGammaNoCondDep {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔛 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔛]
    (ωX : 𝒳 × ℬ → 𝔛) (S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)
    (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  ∀ i : Fin n,
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)]
      =ᵐ[P]
    P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔛)).comap
            (fun ω j ↦ ωX ((S ω j).1, β_hat ω)) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]

/-- Mean sufficiency condition `(ii')` of **Theorem 14 (`thm:mean-transfer`, L605, L623-625)**:
with $m_i := \mathbb{E}[Y_i \mid Z^n, \hat\beta]$, $m_i = \mathbb{E}[m_i \mid Z^{\omega_Z,n},
\hat\theta]$ a.s. for all $i \in \mathrm{Fin}\;n$. -/
@[expose]
def MeanSufficientZ {n K : ℕ} {Ω 𝒳 𝒵 ℬ 𝒞 𝔗 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒵] [mℬ : MeasurableSpace ℬ]
    [m𝒞 : MeasurableSpace 𝒞] [MeasurableSpace 𝔗]
    (ωZ : 𝒵 × 𝒞 → 𝔗) (S : Ω → Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)
    (β_hat : Ω → ℬ) (γ_hat : Ω → 𝒞) (P : Measure Ω) : Prop :=
  ∀ i : Fin n,
    let m_i : Ω → EuclideanSpace ℝ (Fin K) :=
      P[fun ω ↦ (S ω i).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun ω j ↦ (S ω j).2.2) ⊔
          mℬ.comap β_hat]
    m_i =ᵐ[P]
      P[m_i |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝔗)).comap
            (fun ω j ↦ ωZ ((S ω j).2.2, γ_hat ω)) ⊔
          (mℬ.comap β_hat ⊔ m𝒞.comap γ_hat)]

/-- Sufficient text-level sample null class $\mathcal{P}_0^{\mathrm{suff}}$ (L351-354), evaluated
under the canonical joint law `PS ⊗ₘ estKernel` on `(Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞)`. -/
@[expose]
def SufficientNullClass (n : ℕ) {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [m𝒴 : MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [mℬ : MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)) :
    Set (Measure (Fin n → 𝒳 × 𝒴 × 𝒵)) :=
  {PS | PS ∈ TextNullClass n 𝒳 𝒴 𝒵 ∧
    let Pjoint : Measure ((Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞)) := PS ⊗ₘ estKernel
    SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒳)).comap (fun p i ↦ (p.1 i).1) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒵)).comap (fun p i ↦ (p.1 i).2.2))
      (mℬ.comap fun p ↦ p.2.1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → 𝒴)).comap fun p i ↦ (p.1 i).2.1)
      Pjoint ∧
    GammaNoCondDep ωX Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) Pjoint ∧
    SufficientEmbeddingZ ωX ωZ Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) Pjoint}

/-- Mean-sufficient sample null class $\mathcal{P}_0^{\mathrm{suff,mean}}$ (L520, L693-695),
requiring `PS ∈ TextNullClass`, coordinatewise integrability $\mathbb{E}_{P^S}\|Y_i\| < \infty$
(standing integrability assumption of Section 3.2, L520), Assumptions 11 and 13, and `(ii')`. -/
@[expose]
noncomputable def MeanSufficientNullClass (n K : ℕ) {𝒳 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    (ωX : 𝒳 × ℬ → 𝔛) (ωZ : 𝒵 × 𝒞 → 𝔗)
    (estKernel : Kernel (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵) (ℬ × 𝒞)) :
    Set (Measure (Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵)) :=
  {PS | PS ∈ TextNullClass n 𝒳 (EuclideanSpace ℝ (Fin K)) 𝒵 ∧
    (∀ i : Fin n, Integrable (fun s : Fin n → 𝒳 × EuclideanSpace ℝ (Fin K) × 𝒵 ↦ (s i).2.1) PS) ∧
    let Pjoint := PS ⊗ₘ estKernel
    BetaMeanNoCondDep Prod.fst (fun p ↦ p.2.1) Pjoint ∧
    MeanGammaNoCondDep ωX Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) Pjoint ∧
    MeanSufficientZ ωZ Prod.fst (fun p ↦ p.2.1) (fun p ↦ p.2.2) Pjoint}

end HypothesesAndAssumptions

section Step3ValidityBridge

/-- **Step 3 of Theorem 5 (`thm:ecit-valid`, L395-418), class-parametric form**: for any class
$\mathcal{Q}$ of probability measures on $\mathcal{S}^\omega$, if a measurable CIT $\psi$ is valid
for $\mathcal{Q}$ at level $\alpha$ and a regular conditional distribution `κ` of the embedded
sample $S^\omega = \bar\omega(S, \hat\theta)$ given $\hat\theta$ under `PS ⊗ₘ estKernel` lies in
$\mathcal{Q}$ almost surely, then $\mathbb{P}^S(\varphi_\omega = 1) \le \alpha$.

Used directly in Theorem 5 ($\mathcal{Q} = \mathcal{P}_0^\omega$), Corollary 7
($\mathcal{Q} = \mathcal{P}_0^{\omega,\otimes}$), Section 3.2 validity
($\mathcal{Q} = \mathcal{P}_0^{\omega,\mathrm{mean}}$), Corollary 15
($\mathcal{Q} = \mathcal{P}_0^{\omega,\mathrm{mean},\otimes}$), and L741-743 (uniform asymptotic
validity transfer). -/
theorem ecitRejectProb_le_of_ae_mem
    {n : ℕ} {𝒳 𝒴 𝒵 ℬ 𝒞 𝔛 𝔗 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] [MeasurableSpace 𝒵]
    [MeasurableSpace ℬ] [MeasurableSpace 𝒞] [MeasurableSpace 𝔛] [MeasurableSpace 𝔗]
    {ωX : 𝒳 × ℬ → 𝔛} {ωZ : 𝒵 × 𝒞 → 𝔗}
    (hωX : Measurable ωX) (hωZ : Measurable ωZ)
    {ψ : (Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ → Bool} (hψ : Measurable ψ)
    {estKernel : Kernel (Fin n → 𝒳 × 𝒴 × 𝒵) (ℬ × 𝒞)} [IsMarkovKernel estKernel]
    {PS : Measure (Fin n → 𝒳 × 𝒴 × 𝒵)} [IsProbabilityMeasure PS]
    {κ : Kernel (ℬ × 𝒞) (Fin n → 𝔛 × 𝒴 × 𝔗)} [IsMarkovKernel κ]
    (hκ : HasCondDistrib
      (fun p : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2)
      Prod.snd κ (PS ⊗ₘ estKernel))
    {𝒬 : Set (Measure (Fin n → 𝔛 × 𝒴 × 𝔗))} {α : ℝ}
    (h_valid : IsValidCIT ψ 𝒬 α)
    (h_ae : ∀ᵐ θ ∂((PS ⊗ₘ estKernel).map Prod.snd), κ θ ∈ 𝒬) :
    ecitRejectProb ωX ωZ ψ estKernel PS ≤ α := by
  let P0 := PS ⊗ₘ estKernel
  let Sω : (Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞) → Fin n → 𝔛 × 𝒴 × 𝔗 :=
    fun p ↦ embedSample ωX ωZ p.1 p.2.1 p.2.2
  have hSω : Measurable Sω :=
    (measurable_embedSample hωX hωZ).comp
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
        (measurable_snd.comp measurable_snd)))
  let R : Set ((Fin n → 𝔛 × 𝒴 × 𝔗) × ℝ) := ψ ⁻¹' {true}
  have hR : MeasurableSet R := hψ (measurableSet_singleton true)
  have h_eq_prob : ecitRejectProb ωX ωZ ψ estKernel PS =
      (P0.prod (TauCeti.Probability.uniformMeasure 0 1)).real
        {q | ψ (Sω q.1, q.2) = true} := by
    unfold ecitRejectProb ecitJointLaw
    have h_ev : {p | ecitTest ωX ωZ ψ p = true} = ecitTest ωX ωZ ψ ⁻¹' {true} := rfl
    have h_pre : MeasurableEquiv.prodAssoc ⁻¹' (ecitTest ωX ωZ ψ ⁻¹' {true}) =
        {q : ((Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞)) × ℝ | ψ (Sω q.1, q.2) = true} := rfl
    rw [measureReal_def, h_ev, Measure.map_apply MeasurableEquiv.prodAssoc.measurable
        ((measurable_ecitTest hωX hωZ hψ) (measurableSet_singleton true)),
      h_pre, ← measureReal_def]
  rw [h_eq_prob]
  have h_prod_apply :
      (P0.prod (TauCeti.Probability.uniformMeasure 0 1)) {q | ψ (Sω q.1, q.2) = true} =
        ∫⁻ p, (TauCeti.Probability.uniformMeasure 0 1) {u | ψ (Sω p, u) = true} ∂P0 := by
    let Qset : Set (((Fin n → 𝒳 × 𝒴 × 𝒵) × (ℬ × 𝒞)) × ℝ) :=
      {q | ψ (Sω q.1, q.2) = true}
    have hQset : MeasurableSet Qset :=
      ((hSω.comp measurable_fst).prodMk measurable_snd) hR
    exact Measure.prod_apply hQset
  let g : (Fin n → 𝔛 × 𝒴 × 𝔗) → ℝ≥0∞ :=
    fun sω ↦ (TauCeti.Probability.uniformMeasure 0 1) (Prod.mk sω ⁻¹' R)
  have hg_meas : Measurable g := measurable_measure_prodMk_left hR
  have h_comp : ∫⁻ p, g (Sω p) ∂P0 =
      ∫⁻ θ, ∫⁻ sω, g sω ∂(κ θ) ∂(P0.map Prod.snd) := by
    have h1 : ∫⁻ p, g (Sω p) ∂P0 =
        ∫⁻ w : (ℬ × 𝒞) × (Fin n → 𝔛 × 𝒴 × 𝔗), g w.2 ∂(P0.map fun p ↦ (p.2, Sω p)) :=
      (lintegral_map (hg_meas.comp measurable_snd) (measurable_snd.prodMk hSω)).symm
    have h_map_eq : P0.map (fun p ↦ (p.2, Sω p)) = (P0.map Prod.snd) ⊗ₘ κ := hκ.map_eq
    rw [h1, h_map_eq]
    exact Measure.lintegral_compProd (f := fun w : (ℬ × 𝒞) × (Fin n → 𝔛 × 𝒴 × 𝔗) ↦ g w.2)
      (hg_meas.comp measurable_snd)
  have h_fiber : ∀ θ,
      ∫⁻ sω, g sω ∂(κ θ) = ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)) R := fun θ ↦
    (Measure.prod_apply hR).symm
  have h_enn :
      (P0.prod (TauCeti.Probability.uniformMeasure 0 1)) {q | ψ (Sω q.1, q.2) = true} =
        ∫⁻ θ, ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)) R ∂(P0.map Prod.snd) := by
    rw [h_prod_apply]
    change ∫⁻ p, g (Sω p) ∂P0 = _
    rw [h_comp]
    exact lintegral_congr h_fiber
  have hα_nn : 0 ≤ α := by
    by_cases hne : ((P0.map Prod.snd) {θ | κ θ ∉ 𝒬} < 1)
    · have hex : ∃ θ, κ θ ∈ 𝒬 := by
        by_contra h_none
        push Not at h_none
        have huniv : {θ | κ θ ∉ 𝒬} = Set.univ := Set.eq_univ_of_forall h_none
        rw [huniv, measure_univ] at hne
        exact lt_irrefl _ hne
      rcases hex with ⟨θ₀, hθ₀⟩
      exact measureReal_nonneg.trans (h_valid (κ θ₀) hθ₀)
    · have h_zero : (P0.map Prod.snd) Set.univ = 0 := by
        have h_compl_zero : (P0.map Prod.snd) {θ | κ θ ∉ 𝒬} = 0 := h_ae
        rw [h_compl_zero] at hne
        exact absurd zero_lt_one hne
      have h1 : (P0.map Prod.snd) Set.univ = 1 := measure_univ
      rw [h1] at h_zero
      exact absurd h_zero one_ne_zero
  have h_le_enn :
      ∫⁻ θ, ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)) R ∂(P0.map Prod.snd) ≤
        ENNReal.ofReal α := by
    calc ∫⁻ θ, ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)) R ∂(P0.map Prod.snd)
        ≤ ∫⁻ _θ, ENNReal.ofReal α ∂(P0.map Prod.snd) := by
          refine lintegral_mono_ae ?_
          filter_upwards [h_ae] with θ hθ
          have h_le_real : ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)).real R ≤ α :=
            h_valid (κ θ) hθ
          have h_fin : ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)) R ≠ ∞ :=
            measure_ne_top _ _
          rw [← ENNReal.ofReal_toReal h_fin]
          exact ENNReal.ofReal_le_ofReal h_le_real
      _ = ENNReal.ofReal α := by simp [measure_univ]
  rw [measureReal_def, h_enn]
  calc (∫⁻ θ, ((κ θ).prod (TauCeti.Probability.uniformMeasure 0 1)) R
          ∂(P0.map Prod.snd)).toReal
      ≤ (ENNReal.ofReal α).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_enn
    _ = α := ENNReal.toReal_ofReal hα_nn

/-- Canonical existence of a regular conditional distribution `condDistrib Y X P` as a
`HasCondDistrib` witness on a nonempty standard Borel target space. -/
lemma hasCondDistrib_condDistrib {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → β} {X : Ω → α}
    (hY : Measurable Y) (hX : Measurable X) :
    HasCondDistrib Y X (condDistrib Y X P) P where
  aemeasurable := (hX.prodMk hY).aemeasurable
  map_eq := (compProd_map_condDistrib hX.aemeasurable hY.aemeasurable).symm

end Step3ValidityBridge

end Papers.arxiv_2609_00946
