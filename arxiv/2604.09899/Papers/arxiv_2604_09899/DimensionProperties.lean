module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kathryn E. Hare, Franklin Mendivil, "The
   attainable almost sure large dimensions", arXiv:2604.09899, https://arxiv.org/abs/2604.09899.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.PhiDimension.Basic
public import PaperLib.Topology.MetricSpace.PhiDimension.MeasureHausdorffMinkowski
public import PaperLib.Topology.MetricSpace.PhiDimension.Properties

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Assouad-like $\Phi$-Dimensions: Section 2 Propositions and Examples

This module brings all results of Section 2 (`\label{sec:phidim}`) of Hare and Mendivil
(`arXiv:2604.09899v1`) inside `namespace Papers.«arxiv-2604.09899»`, on top of the canonical
carriers in `PaperLib.Topology.MetricSpace.PhiDimension`:

- **Proposition 1** (`prop_phi_mono_set`, `prop_phi_mono_measure`): monotonicity and antitonicity
  of lower and upper $\Phi$-dimensions of sets and measures in $\Phi$.
- **Proposition 2(i)–(iv)** (`\label{prop:dimensionproperties}`): full set and measure comparison
  chains (`prop2_i_set`, `prop2_i_set_of_isBounded`, `prop2_i_measure`,
  `prop2_i_measure_of_isProbability`), doubling measure--support inequality (`prop2_ii`,
  `prop2_ii_of_isUnifLocDoubling`), $\Phi(t) \to 0$ quasi-Assouad bounds (`prop2_iii_set`,
  `prop2_iii_set_of_isBounded`, `prop2_iii_measure`), and $\Phi(t) \to \infty$ upper box and
  upper Minkowski limits (`prop2_iv_set`, `prop2_iv_set_of_isBounded`, `prop2_iv_measure`,
  `prop2_iv_measure_of_isBounded`).
- **Concrete witnesses & Section 2 erratum**:
  - `absLog_tendsto_atTop` and `prop2_iv_absLog_witness_Icc`: non-vacuity check instantiating
    Proposition 2(iv) with $\Phi(t) = |\log t|$ on $[0, 1]$ and $\mathrm{vol}|_{[0,1]}$.
- `cantorSet_union_Icc_lowerBoxDim_eq_one`, `cantorSet_union_Icc_lowerPhiDimSet_ne_lowerBoxDim`:
  Section 2 example $E = C \cup [2, 3]$ showing Proposition 2(iv) fails for lower dimensions.
  - `errata_prop2_iv_doubling_vacuous`: formal proof that Definition 1's doubling condition
    precludes $\Phi(t) \to \infty$ as $t \to 0^+$.

## Main declarations

- `prop_phi_mono_set`, `prop_phi_mono_measure`
- `prop2_i_set`, `prop2_i_measure`, `prop2_ii`, `prop2_iii_set`, `prop2_iii_measure`,
  `prop2_iv_set`, `prop2_iv_measure`
- `errata_prop2_iv_doubling_vacuous`, `cantorSet_union_Icc_lowerPhiDimSet_ne_lowerBoxDim`

## Source correspondence

Formalizes Section 2 (`\label{sec:phidim}`, Definition `\label{def:phi}`, Proposition 1 at
lines 277–282, Proposition `\label{prop:dimensionproperties}` parts (i)–(iv) at lines 287–314,
and the $E = C \cup [2, 3]$ counterexample at lines 316–318) of
`RangeLargeDimFunc_arxiv.tex` (`arXiv:2604.09899v1`).

## Formalization notes

In Definition 1 (`\label{def:phi}`, lines 189–193 of `arXiv:2604.09899v1`), the doubling
condition $(2t)^{1 + \Phi(2t)} \le C t^{1 + \Phi(t)}$ near $t = 0$ is incompatible with
$\lim_{t \to 0^+} \Phi(t) = \infty$ in Proposition 2(iv) (line 313), proved formally in
`errata_prop2_iv_doubling_vacuous`. Dropping the doubling axiom in Proposition 2(iv) yields the
exact, non-vacuous statements `prop2_iv_set` and `prop2_iv_measure` (witnessed by
$\Phi(t) = |\log t|$).
-/

public section

open scoped ENNReal NNReal Topology
open Bornology Filter MeasureTheory Metric Set

namespace Papers.arxiv_2604_09899

/-! ### Proposition 1: Monotonicity in $\Phi$ -/

section Proposition1

variable {X : Type*} [PseudoMetricSpace X]

/-- Proposition 1 (sets): if $\Phi(t) \le \Psi(t)$ on $(0, 1)$, then
$\overline{\dim}_{\Psi}(E) \le \overline{\dim}_{\Phi}(E)$ and
$\underline{\dim}_{\Phi}(E) \le \underline{\dim}_{\Psi}(E)$. -/
theorem prop_phi_mono_set {Φ Ψ : ℝ → ℝ} (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t) (E : Set X) :
    upperPhiDimSet Ψ E ≤ upperPhiDimSet Φ E ∧ lowerPhiDimSet Φ E ≤ lowerPhiDimSet Ψ E :=
  ⟨upperPhiDimSet_anti hΦΨ E, lowerPhiDimSet_mono hΦΨ E⟩

/-- Proposition 1 (measures): if $\Phi(t) \le \Psi(t)$ on $(0, 1)$, then
$\overline{\dim}_{\Psi}(\mu) \le \overline{\dim}_{\Phi}(\mu)$ and
$\underline{\dim}_{\Phi}(\mu) \le \underline{\dim}_{\Psi}(\mu)$. -/
theorem prop_phi_mono_measure [MeasurableSpace X] {Φ Ψ : ℝ → ℝ}
    (hΦΨ : ∀ t ∈ Ioo (0 : ℝ) 1, Φ t ≤ Ψ t) (μ : Measure X) :
    upperPhiDimMeasure Ψ μ ≤ upperPhiDimMeasure Φ μ ∧
      lowerPhiDimMeasure Φ μ ≤ lowerPhiDimMeasure Ψ μ :=
  ⟨upperPhiDimMeasure_anti hΦΨ μ, lowerPhiDimMeasure_mono hΦΨ μ⟩

end Proposition1

/-! ### Proposition 2 (`\label{prop:dimensionproperties}`) -/

section Proposition2

/-- Proposition 2(i) (sets, general totally bounded case): for any dimension function $\Phi$ and
any totally bounded $E \subseteq X$,
$\dim_{\mathrm{L}}(E) \le \underline{\dim}_{\Phi}(E) \le \underline{\dim}_{\mathrm{B}}(E) \le
\overline{\dim}_{\mathrm{B}}(E) \le \overline{\dim}_{\Phi}(E) \le \dim_{\mathrm{A}}(E)$. -/
theorem prop2_i_set {X : Type*} [PseudoMetricSpace X] {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    {E : Set X} (hE : TotallyBounded E) :
    lowerDim E ≤ lowerPhiDimSet Φ E ∧
      lowerPhiDimSet Φ E ≤ lowerBoxDim E ∧
      lowerBoxDim E ≤ upperBoxDim E ∧
      upperBoxDim E ≤ upperPhiDimSet Φ E ∧
      upperPhiDimSet Φ E ≤ assouadDim E :=
  ⟨lowerDim_le_lowerPhiDimSet hΦ E,
   lowerPhiDimSet_le_lowerBoxDim hΦ E,
   lowerBoxDim_le_upperBoxDim E,
   upperBoxDim_le_upperPhiDimSet hΦ hE,
   upperPhiDimSet_le_assouadDim hΦ E⟩

/-- Proposition 2(i) (sets, bounded specialization on a doubling space). -/
theorem prop2_i_set_of_isBounded {X : Type*} [PseudoMetricSpace X] [IsDoubling X]
    {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {E : Set X} (hE : Bornology.IsBounded E) :
    lowerDim E ≤ lowerPhiDimSet Φ E ∧
      lowerPhiDimSet Φ E ≤ lowerBoxDim E ∧
      lowerBoxDim E ≤ upperBoxDim E ∧
      upperBoxDim E ≤ upperPhiDimSet Φ E ∧
      upperPhiDimSet Φ E ≤ assouadDim E :=
  prop2_i_set hΦ (Metric.IsBounded.totallyBounded_of_isDoubling hE)

/-- Proposition 2(i) (measures, general case): for any dimension function $\Phi$ and nonzero finite
Borel measure $\mu$ on a metric space with $\mu((\mathrm{supp}\,\mu)^c) = 0$ and totally bounded
support,
$\dim_{\mathrm{L}}(\mu) \le \underline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{H}}(\mu) \le
\dim_{\mathrm{H}}(\mathrm{supp}\,\mu) \le \overline{\dim}_{\Phi}(\mathrm{supp}\,\mu) \le
\overline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{A}}(\mu)$. -/
theorem prop2_i_measure {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) {μ : Measure Y} (hμ : μ ≠ 0) [IsFiniteMeasure μ]
    (hcompl : μ μ.supportᶜ = 0) (hsupp : TotallyBounded μ.support) :
    lowerAssouadDimMeasure μ ≤ lowerPhiDimMeasure Φ μ ∧
      lowerPhiDimMeasure Φ μ ≤ hausdorffDimMeasure μ ∧
      hausdorffDimMeasure μ ≤ dimH μ.support ∧
      dimH μ.support ≤ upperPhiDimSet Φ μ.support ∧
      upperPhiDimSet Φ μ.support ≤ upperPhiDimMeasure Φ μ ∧
      upperPhiDimMeasure Φ μ ≤ upperAssouadDimMeasure μ :=
  ⟨lowerAssouadDimMeasure_le_lowerPhiDimMeasure hΦ μ,
   lowerPhiDimMeasure_le_hausdorffDimMeasure hΦ hcompl,
   hausdorffDimMeasure_le_dimH_support hμ hcompl,
   dimH_le_upperPhiDimSet hΦ hsupp,
   upperPhiDimSet_support_le_upperPhiDimMeasure hΦ μ,
   upperPhiDimMeasure_le_upperAssouadDimMeasure hΦ μ⟩

/-- Proposition 2(i) (measures, Borel probability specialization on a second-countable doubling
metric space). -/
theorem prop2_i_measure_of_isProbability {Y : Type*} [MetricSpace Y] [SecondCountableTopology Y]
    [IsDoubling Y] [MeasurableSpace Y] [BorelSpace Y] {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ)
    (μ : Measure Y) [IsProbabilityMeasure μ] (hsupp : Bornology.IsBounded μ.support) :
    lowerAssouadDimMeasure μ ≤ lowerPhiDimMeasure Φ μ ∧
      lowerPhiDimMeasure Φ μ ≤ hausdorffDimMeasure μ ∧
      hausdorffDimMeasure μ ≤ dimH μ.support ∧
      dimH μ.support ≤ upperPhiDimSet Φ μ.support ∧
      upperPhiDimSet Φ μ.support ≤ upperPhiDimMeasure Φ μ ∧
      upperPhiDimMeasure Φ μ ≤ upperAssouadDimMeasure μ :=
  prop2_i_measure hΦ (IsProbabilityMeasure.ne_zero μ) Measure.measure_compl_support
    (Metric.IsBounded.totallyBounded_of_isDoubling hsupp)

/-- Proposition 2(ii): if $\mu$ is locally doubling on its support with
$\mu((\mathrm{supp}\,\mu)^c) = 0$ and $\Phi$ is a dimension function, then
$\underline{\dim}_{\Phi}(\mu) \le \underline{\dim}_{\Phi}(\mathrm{supp}\,\mu)$. -/
theorem prop2_ii {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {Φ : ℝ → ℝ}
    (hΦ : IsDimFunction Φ) {μ : Measure X} [IsFiniteMeasure μ] (hdoub : IsSupportDoubling μ)
    (hcompl : μ μ.supportᶜ = 0) :
    lowerPhiDimMeasure Φ μ ≤ lowerPhiDimSet Φ μ.support :=
  lowerPhiDimMeasure_le_lowerPhiDimSet_support hΦ hdoub hcompl

/-- Proposition 2(ii) specialized to uniformly locally doubling Borel measures on a
second-countable space. -/
theorem prop2_ii_of_isUnifLocDoubling {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] {Φ : ℝ → ℝ} (hΦ : IsDimFunction Φ) (μ : Measure X) [IsFiniteMeasure μ]
    [IsUnifLocDoublingMeasure μ] :
    lowerPhiDimMeasure Φ μ ≤ lowerPhiDimSet Φ μ.support :=
  prop2_ii hΦ (isSupportDoubling_of_isUnifLocDoublingMeasure μ) Measure.measure_compl_support

/-- Proposition 2(iii) (sets): if $\Phi(t) \to 0$ as $t \to 0^+$ and $E$ is totally bounded, then
$\underline{\dim}_{\Phi}(E) \le \dim_{\mathrm{qL}}(E)$ and
$\dim_{\mathrm{qA}}(E) \le \overline{\dim}_{\Phi}(E)$. -/
theorem prop2_iii_set {X : Type*} [PseudoMetricSpace X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) {E : Set X} (hE : TotallyBounded E) :
    lowerPhiDimSet Φ E ≤ quasiLowerDimSet E ∧ quasiAssouadDim E ≤ upperPhiDimSet Φ E :=
  ⟨lowerPhiDimSet_le_quasiLowerDimSet hlim E, quasiAssouadDim_le_upperPhiDimSet hlim hE⟩

/-- Proposition 2(iii) (sets, bounded specialization on a doubling space). -/
theorem prop2_iii_set_of_isBounded {X : Type*} [PseudoMetricSpace X] [IsDoubling X]
    {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) {E : Set X} (hE : Bornology.IsBounded E) :
    lowerPhiDimSet Φ E ≤ quasiLowerDimSet E ∧ quasiAssouadDim E ≤ upperPhiDimSet Φ E :=
  prop2_iii_set hlim (Metric.IsBounded.totallyBounded_of_isDoubling hE)

/-- Proposition 2(iii) (measures): if $\Phi(t) \to 0$ as $t \to 0^+$, then
$\underline{\dim}_{\Phi}(\mu) \le \dim_{\mathrm{qL}}(\mu)$ and
$\dim_{\mathrm{qA}}(\mu) \le \overline{\dim}_{\Phi}(\mu)$. -/
theorem prop2_iii_measure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) (𝓝 0)) (μ : Measure X) :
    lowerPhiDimMeasure Φ μ ≤ quasiLowerDimMeasure μ ∧
      quasiAssouadDimMeasure μ ≤ upperPhiDimMeasure Φ μ :=
  ⟨lowerPhiDimMeasure_le_quasiLowerDimMeasure hlim μ,
   quasiAssouadDimMeasure_le_upperPhiDimMeasure hlim μ⟩

/-- Proposition 2(iv) (sets): if $\Phi(t) \to \infty$ as $t \to 0^+$ and $E$ is totally bounded,
then $\overline{\dim}_{\Phi}(E) = \overline{\dim}_{\mathrm{B}}(E)$. -/
theorem prop2_iv_set {X : Type*} [PseudoMetricSpace X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) atTop) {E : Set X} (hE : TotallyBounded E) :
    upperPhiDimSet Φ E = upperBoxDim E :=
  upperPhiDimSet_eq_upperBoxDim_of_tendsto_atTop hlim hE

/-- Proposition 2(iv) (sets, bounded specialization on a doubling space). -/
theorem prop2_iv_set_of_isBounded {X : Type*} [PseudoMetricSpace X] [IsDoubling X]
    {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) atTop) {E : Set X} (hE : Bornology.IsBounded E) :
    upperPhiDimSet Φ E = upperBoxDim E :=
  upperPhiDimSet_eq_upperBoxDim_of_isBounded_of_tendsto_atTop hlim hE

/-- Proposition 2(iv) (measures): if $\Phi(t) \to \infty$ as $t \to 0^+$ and $\mu$ is a finite
measure with totally bounded support, then
$\overline{\dim}_{\Phi}(\mu) = \overline{\dim}_{\mathrm{M}}(\mu)$. -/
theorem prop2_iv_measure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {Φ : ℝ → ℝ}
    (hlim : Tendsto Φ (𝓝[>] 0) atTop) {μ : Measure X} [IsFiniteMeasure μ]
    (hsupp : TotallyBounded μ.support) :
    upperPhiDimMeasure Φ μ = upperMinkowskiDimMeasure μ :=
  upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_tendsto_atTop hlim hsupp

/-- Proposition 2(iv) (measures, bounded specialization on a doubling space). -/
theorem prop2_iv_measure_of_isBounded {X : Type*} [PseudoMetricSpace X] [IsDoubling X]
    [MeasurableSpace X] {Φ : ℝ → ℝ} (hlim : Tendsto Φ (𝓝[>] 0) atTop) {μ : Measure X}
    [IsFiniteMeasure μ] (hsupp : Bornology.IsBounded μ.support) :
    upperPhiDimMeasure Φ μ = upperMinkowskiDimMeasure μ :=
  upperPhiDimMeasure_eq_upperMinkowskiDimMeasure_of_isBounded_of_tendsto_atTop hlim hsupp

end Proposition2

/-! ### Non-Vacuity Witness for Proposition 2(iv) and Doubling-Condition Erratum -/

section Prop2ivWitnessAndErrata

/-- As $t \to 0^+$, $|\log t| \to \infty$. -/
theorem absLog_tendsto_atTop : Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop := by
  have hneg : Tendsto (fun t : ℝ ↦ -Real.log t) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine hneg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [abs_of_neg (Real.log_neg ht.1 ht.2)]

/-- Non-vacuity witness for `prop2_iv_set` and `prop2_iv_measure`: $\Phi(t) = |\log t|$ satisfies
nonnegativity on $(0, 1)$, monotonicity and vanishing of $t \mapsto t^{1 + \Phi(t)}$, and
$\Phi(t) \to \infty$ as $t \to 0^+$, yielding
$\overline{\dim}_{|\log|}([0, 1]) = \overline{\dim}_{\mathrm{B}}([0, 1]) = 1$ and
$\overline{\dim}_{|\log|}(\mathrm{vol}|_{[0,1]}) =
\overline{\dim}_{\mathrm{M}}(\mathrm{vol}|_{[0,1]}) = 1$. -/
theorem prop2_iv_absLog_witness_Icc :
    (∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ |Real.log t|) ∧
    MonotoneOn (fun t : ℝ ↦ t ^ (1 + |Real.log t|)) (Ioo 0 1) ∧
    Tendsto (fun t : ℝ ↦ t ^ (1 + |Real.log t|)) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ |Real.log t|) (𝓝[>] 0) atTop ∧
    upperPhiDimSet (fun t : ℝ ↦ |Real.log t|) (Icc (0 : ℝ) 1) = 1 ∧
    upperPhiDimMeasure (fun t : ℝ ↦ |Real.log t|)
      ((volume : Measure ℝ).restrict (Icc 0 1)) = 1 := by
  let Φ : ℝ → ℝ := fun t ↦ |Real.log t|
  have hnonneg : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ Φ t := fun _ _ ↦ abs_nonneg _
  have hmono : MonotoneOn (fun t : ℝ ↦ t ^ (1 + Φ t)) (Ioo 0 1) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    have hlog_lt : Real.log a < Real.log b := Real.log_lt_log ha.1 hlt
    have hlog_a : Real.log a < 0 := Real.log_neg ha.1 ha.2
    have hlog_b : Real.log b < 0 := Real.log_neg hb.1 hb.2
    have ha_eq : (fun t : ℝ ↦ t ^ (1 + Φ t)) a = Real.exp (Real.log a - (Real.log a) ^ 2) := by
      dsimp only
      rw [Real.rpow_def_of_pos ha.1, show Φ a = -Real.log a from abs_of_neg hlog_a]
      congr 1; ring
    have hb_eq : (fun t : ℝ ↦ t ^ (1 + Φ t)) b = Real.exp (Real.log b - (Real.log b) ^ 2) := by
      dsimp only
      rw [Real.rpow_def_of_pos hb.1, show Φ b = -Real.log b from abs_of_neg hlog_b]
      congr 1; ring
    rw [ha_eq, hb_eq, Real.exp_le_exp]
    have hdiff : (Real.log b - Real.log b ^ 2) - (Real.log a - Real.log a ^ 2) =
        (Real.log b - Real.log a) * (1 - (Real.log a + Real.log b)) := by ring
    linarith [mul_pos (sub_pos.mpr hlog_lt) (by linarith : 0 < 1 - (Real.log a + Real.log b))]
  have htend0 : Tendsto (fun t : ℝ ↦ t ^ (1 + Φ t)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_rpow_one_add_zero hnonneg
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure ν :=
    ⟨by dsimp [ν]; rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hsupp_bdd : Bornology.IsBounded ν.support :=
    (Metric.isBounded_Icc (0 : ℝ) 1).subset
      (Measure.support_subset_of_isClosed isClosed_Icc (ae_restrict_mem measurableSet_Icc))
  refine ⟨hnonneg, hmono, htend0, absLog_tendsto_atTop, ?_, ?_⟩
  · exact (prop2_iv_set_of_isBounded absLog_tendsto_atTop
      (Metric.isBounded_Icc (0 : ℝ) 1)).trans upperBoxDim_Icc_zero_one
  · exact (prop2_iv_measure_of_isBounded absLog_tendsto_atTop hsupp_bdd).trans
      upperMinkowskiDimMeasure_volume_restrict_Icc

/-- Formal erratum witness for Section 2 (`def:phi` and Proposition 2(iv) of `arXiv:2604.09899v1`):
no function $\Phi : \mathbb{R} \to \mathbb{R}$ can satisfy both the doubling condition in
`Metric.IsDimFunction` and $\Phi(t) \to \infty$ as $t \to 0^+$. -/
theorem errata_prop2_iv_doubling_vacuous (Φ : ℝ → ℝ) (hΦ : IsDimFunction Φ) :
    ¬ Tendsto Φ (𝓝[>] 0) atTop := by
  intro hlim
  rcases hΦ.exists_doubling with ⟨T, hT, C, hC, hdoub⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hk_pow : C < (2 : ℝ) ^ (1 + (k : ℝ)) := by
    have : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (1 + (k : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact hk.trans_le this
  obtain ⟨δ, hδ0, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hlim.eventually (eventually_ge_atTop (k : ℝ)))
  let t₀ : ℝ := min (min T δ) 1 / 2
  have ht₀_pos : 0 < t₀ := half_pos (lt_min (lt_min hT hδ0) one_pos)
  have ht₀_lt_T : t₀ < T :=
    (half_lt_self (lt_min (lt_min hT hδ0) one_pos)).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have ht₀_le_δ : t₀ ≤ δ :=
    (half_lt_self (lt_min (lt_min hT hδ0) one_pos)).le.trans
      ((min_le_left _ _).trans (min_le_right _ _))
  have ht₀_lt_one : t₀ < 1 := by
    dsimp only [t₀]; linarith [min_le_right (min T δ) 1]
  have hind : ∀ n : ℕ,
      t₀ ^ (1 + Φ t₀) ≤ C ^ n * (t₀ / (2 : ℝ) ^ n) ^ (1 + Φ (t₀ / (2 : ℝ) ^ n)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      let tn : ℝ := t₀ / (2 : ℝ) ^ n
      let tn1 : ℝ := t₀ / (2 : ℝ) ^ (n + 1)
      have h2tn1 : 2 * tn1 = tn := by
        dsimp [tn, tn1]; rw [pow_succ']; ring
      have htn1_pos : 0 < tn1 := by dsimp [tn1]; positivity
      have htn1_lt_T : tn1 < T := by
        have hle : tn1 ≤ t₀ := div_le_self ht₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        exact hle.trans_lt ht₀_lt_T
      have h2tn1_lt_one : 2 * tn1 < 1 := by
        rw [h2tn1]
        have hle : tn ≤ t₀ := div_le_self ht₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        exact hle.trans_lt ht₀_lt_one
      have hstep := hdoub tn1 htn1_pos htn1_lt_T h2tn1_lt_one
      rw [h2tn1] at hstep
      calc t₀ ^ (1 + Φ t₀)
          ≤ C ^ n * tn ^ (1 + Φ tn) := ih
        _ ≤ C ^ n * (C * tn1 ^ (1 + Φ tn1)) := mul_le_mul_of_nonneg_left hstep (pow_nonneg hC.le n)
        _ = C ^ (n + 1) * tn1 ^ (1 + Φ tn1) := by rw [pow_succ']; ring
  let q : ℝ := C / (2 : ℝ) ^ (1 + (k : ℝ))
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one (Real.rpow_pos_of_pos zero_lt_two _)).mpr hk_pow
  have htend_q : Tendsto (fun n : ℕ ↦ t₀ ^ (1 + (k : ℝ)) * q ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  have ht₀_pow_pos : 0 < t₀ ^ (1 + Φ t₀) := Real.rpow_pos_of_pos ht₀_pos _
  obtain ⟨n, hn⟩ := (htend_q.eventually (gt_mem_nhds ht₀_pow_pos)).exists
  let tn : ℝ := t₀ / (2 : ℝ) ^ n
  have htn_pos : 0 < tn := by dsimp [tn]; positivity
  have htn_le_δ : tn ≤ δ :=
    (div_le_self ht₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans ht₀_le_δ
  have htn_lt_one : tn < 1 :=
    (div_le_self ht₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt ht₀_lt_one
  have hΦ_ge : (k : ℝ) ≤ Φ tn := hδ ⟨htn_pos, htn_le_δ⟩
  have htn_pow : tn ^ (1 + Φ tn) ≤ tn ^ (1 + (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge htn_pos htn_lt_one.le (by linarith)
  have hpow_split : tn ^ (1 + (k : ℝ)) = t₀ ^ (1 + (k : ℝ)) / ((2 : ℝ) ^ (1 + (k : ℝ))) ^ n := by
    dsimp [tn]
    rw [div_eq_mul_inv, Real.mul_rpow ht₀_pos.le (inv_nonneg.mpr (by positivity)),
      Real.inv_rpow (by positivity), div_eq_mul_inv]
    congr 1
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + (k : ℝ))) n, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul zero_le_two, mul_comm]
  have hbound : t₀ ^ (1 + Φ t₀) ≤ t₀ ^ (1 + (k : ℝ)) * q ^ n := by
    calc t₀ ^ (1 + Φ t₀)
        ≤ C ^ n * tn ^ (1 + Φ tn) := hind n
      _ ≤ C ^ n * tn ^ (1 + (k : ℝ)) := mul_le_mul_of_nonneg_left htn_pow (pow_nonneg hC.le n)
      _ = t₀ ^ (1 + (k : ℝ)) * q ^ n := by
          rw [hpow_split, div_pow, mul_div_assoc']; ring
  linarith

end Prop2ivWitnessAndErrata

/-! ### Section 2 Counterexample: $E = C \cup [2, 3]$ for Lower Dimensions -/

section LowerDimCounterexample

/-- Level-`n` closed approximation to the standard middle-thirds Cantor set `C ⊆ [0, 1]`. -/
noncomputable def cantorApprox : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun x ↦ x / 3) '' cantorApprox n ∪ (fun x ↦ x / 3 + 2 / 3) '' cantorApprox n

/-- The standard middle-thirds Cantor set `C ⊆ [0, 1]`. -/
noncomputable def middleCantorSet : Set ℝ := ⋂ n : ℕ, cantorApprox n

private lemma cantorApprox_subset_Icc : ∀ n : ℕ, cantorApprox n ⊆ Icc (0 : ℝ) 1
  | 0 => Subset.rfl
  | n + 1 => by
    rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have h := cantorApprox_subset_Icc n hx; constructor <;> linarith [h.1, h.2]
    · have h := cantorApprox_subset_Icc n hx; constructor <;> linarith [h.1, h.2]

private lemma zero_mem_cantorApprox : ∀ n : ℕ, (0 : ℝ) ∈ cantorApprox n
  | 0 => ⟨le_rfl, zero_le_one⟩
  | n + 1 => Or.inl ⟨0, zero_mem_cantorApprox n, by norm_num⟩

/-- `0 ∈ middleCantorSet`. -/
theorem zero_mem_middleCantorSet : (0 : ℝ) ∈ middleCantorSet :=
  mem_iInter.mpr zero_mem_cantorApprox

/-- `middleCantorSet ⊆ Icc 0 1`. -/
theorem middleCantorSet_subset_Icc : middleCantorSet ⊆ Icc (0 : ℝ) 1 :=
  (iInter_subset cantorApprox 0).trans (cantorApprox_subset_Icc 0)

private lemma cantorApprox_inter_lt_pow {n k : ℕ} {x : ℝ}
    (hx : x ∈ cantorApprox (n + k)) (hx_lt : x < (1 / 3 : ℝ) ^ n) :
    x ∈ (fun y : ℝ ↦ y / (3 : ℝ) ^ n) '' cantorApprox k := by
  induction n generalizing x with
  | zero =>
    refine ⟨x, by simpa using hx, by simp⟩
  | succ n ih =>
    have hx_sub : x ∈ cantorApprox (n + k + 1) := by
      simpa [Nat.succ_add, Nat.add_assoc] using hx
    rcases hx_sub with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hy_lt : y < (1 / 3 : ℝ) ^ n := by
        rw [pow_succ'] at hx_lt; linarith
      rcases ih hy hy_lt with ⟨z, hz, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [pow_succ']; ring
    · exfalso
      have hy0 : 0 ≤ y := (cantorApprox_subset_Icc (n + k) hy).1
      have hpow_le : (1 / 3 : ℝ) ^ (n + 1) ≤ 1 / 3 := by
        calc (1 / 3 : ℝ) ^ (n + 1) ≤ (1 / 3 : ℝ) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
          _ = 1 / 3 := pow_one _
      linarith

private lemma cantorApprox_coveringNumber_le (k : ℕ) :
    openBallCoveringNumber ⟨(1 / 3 : ℝ) ^ k, by positivity⟩ (cantorApprox k) ≤ 2 ^ k := by
  induction k with
  | zero =>
    have hcov : cantorApprox 0 ⊆
        ⋃ x ∈ ({(1 / 2 : ℝ)} : Set ℝ), ball x (⟨(1 / 3 : ℝ) ^ 0, by positivity⟩ : ℝ≥0) := by
      intro y hy
      refine mem_iUnion₂.mpr ⟨1 / 2, rfl, ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : ((⟨(1 / 3 : ℝ) ^ 0, by positivity⟩ : ℝ≥0) : ℝ) = 1 := by simp
      rw [h1]
      constructor <;> linarith [hy.1, hy.2]
    calc openBallCoveringNumber ⟨(1 / 3 : ℝ) ^ 0, by positivity⟩ (cantorApprox 0)
        ≤ ({(1 / 2 : ℝ)} : Set ℝ).encard := openBallCoveringNumber_le_encard hcov
      _ = 1 := encard_singleton _
      _ = 2 ^ 0 := by norm_num
  | succ k ih =>
    let r : ℝ≥0 := ⟨(1 / 3 : ℝ) ^ k, by positivity⟩
    let r' : ℝ≥0 := ⟨(1 / 3 : ℝ) ^ (k + 1), by positivity⟩
    by_cases htop : openBallCoveringNumber r (cantorApprox k) = ⊤
    · have hbad : (⊤ : ℕ∞) ≤ 2 ^ k := htop ▸ ih
      exact absurd hbad (by simp)
    obtain ⟨D, hD_fin, hD_cov, hD_card⟩ := exists_set_encard_eq_openBallCoveringNumber htop
    let D₁ : Set ℝ := (fun x ↦ x / 3) '' D
    let D₂ : Set ℝ := (fun x ↦ x / 3 + 2 / 3) '' D
    have h3pos : (0 : ℝ) < 3 := by norm_num
    have hr' : (r' : ℝ) = (r : ℝ) / 3 := by
      change (1 / 3 : ℝ) ^ (k + 1) = (1 / 3 : ℝ) ^ k / 3
      rw [pow_succ']; ring
    have hcov' : cantorApprox (k + 1) ⊆ ⋃ c ∈ D₁ ∪ D₂, ball c (r' : ℝ) := by
      rintro y (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rcases mem_iUnion₂.mp (hD_cov hx) with ⟨c, hcD, hxc⟩
        refine mem_iUnion₂.mpr ⟨c / 3, Or.inl ⟨c, hcD, rfl⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hxc ⊢
        rw [hr', show x / 3 - c / 3 = (x - c) / 3 by ring, abs_div, abs_of_pos h3pos]
        exact div_lt_div_of_pos_right hxc h3pos
      · rcases mem_iUnion₂.mp (hD_cov hx) with ⟨c, hcD, hxc⟩
        refine mem_iUnion₂.mpr ⟨c / 3 + 2 / 3, Or.inr ⟨c, hcD, rfl⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hxc ⊢
        rw [hr', show x / 3 + 2 / 3 - (c / 3 + 2 / 3) = (x - c) / 3 by ring, abs_div,
          abs_of_pos h3pos]
        exact div_lt_div_of_pos_right hxc h3pos
    have hD12 : (D₁ ∪ D₂).encard ≤ 2 * D.encard := by
      have h1 : D₁.encard ≤ D.encard := encard_image_le _ _
      have h2 : D₂.encard ≤ D.encard := encard_image_le _ _
      calc (D₁ ∪ D₂).encard ≤ D₁.encard + D₂.encard := encard_union_le D₁ D₂
        _ ≤ D.encard + D.encard := add_le_add h1 h2
        _ = 2 * D.encard := (two_mul _).symm
    calc openBallCoveringNumber r' (cantorApprox (k + 1))
        ≤ (D₁ ∪ D₂).encard := openBallCoveringNumber_le_encard hcov'
      _ ≤ 2 * D.encard := hD12
      _ = 2 * openBallCoveringNumber r (cantorApprox k) := by rw [hD_card]
      _ ≤ 2 * (2 ^ k : ℕ∞) := mul_le_mul_of_nonneg_left ih zero_le
      _ = (2 ^ (k + 1) : ℕ∞) := by simp [pow_succ']

/-- Section 2 counterexample (`arXiv:2604.09899v1`, lines 316–318):
$\underline{\dim}_{\mathrm{B}}(C \cup [2, 3]) = 1$. -/
theorem cantorSet_union_Icc_lowerBoxDim_eq_one :
    lowerBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3) = 1 := by
  have hI23 : Icc (2 : ℝ) 3 = (fun x : ℝ ↦ x + 2) '' Icc 0 1 := by
    ext y; simp only [mem_image, mem_Icc]; constructor
    · intro ⟨h2, h3⟩; exact ⟨y - 2, ⟨by linarith, by linarith⟩, by ring⟩
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  have hbi23 : BiLipschitzOnWith 1 1 (fun x : ℝ ↦ x + 2) (Icc (0 : ℝ) 1) := by
    refine ⟨?_, ?_⟩
    · intro x _ y _; simp [edist_dist, Real.dist_eq]
    · intro x _ y _; simp [edist_dist, Real.dist_eq]
  have hlo : (1 : ℝ≥0∞) ≤ lowerBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3) := by
    calc (1 : ℝ≥0∞) = lowerBoxDim (Icc (0 : ℝ) 1) := lowerBoxDim_Icc_zero_one.symm
      _ = lowerBoxDim (Icc (2 : ℝ) 3) := by rw [hI23, hbi23.lowerBoxDim_image]
      _ ≤ lowerBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3) := lowerBoxDim_mono subset_union_right
  have hI03 : Icc (0 : ℝ) 3 = (fun x : ℝ ↦ 3 * x) '' Icc 0 1 := by
    ext y; simp only [mem_image, mem_Icc]; constructor
    · intro ⟨h0, h3⟩; exact ⟨y / 3, ⟨by linarith, by linarith⟩, by ring⟩
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
  have hbi03 : BiLipschitzOnWith 3 3 (fun x : ℝ ↦ 3 * x) (Icc (0 : ℝ) 1) := by
    have h3pos : (0 : ℝ) < 3 := by norm_num
    refine ⟨?_, ?_⟩
    · intro x _ y _
      simp only [edist_dist, Real.dist_eq]
      rw [show 3 * x - 3 * y = 3 * (x - y) by ring, abs_mul, abs_of_pos h3pos,
        ← ENNReal.ofReal_coe_nnreal]
      push_cast
      rw [← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [abs_nonneg (x - y)])
    · intro x _ y _
      simp only [edist_dist, Real.dist_eq]
      rw [show 3 * x - 3 * y = 3 * (x - y) by ring, abs_mul, abs_of_pos h3pos,
        ← ENNReal.ofReal_coe_nnreal]
      push_cast
      rw [← ENNReal.ofReal_mul (by positivity)]
  have hsub03 : middleCantorSet ∪ Icc (2 : ℝ) 3 ⊆ Icc (0 : ℝ) 3 := by
    rintro x (hx | ⟨hx2, hx3⟩)
    · have h := middleCantorSet_subset_Icc hx; exact ⟨h.1, by linarith [h.2]⟩
    · exact ⟨by linarith, hx3⟩
  have hhi : lowerBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3) ≤ 1 := by
    calc lowerBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3)
        ≤ upperBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3) := lowerBoxDim_le_upperBoxDim _
      _ ≤ upperBoxDim (Icc (0 : ℝ) 3) := upperBoxDim_mono hsub03
      _ = upperBoxDim (Icc (0 : ℝ) 1) := by rw [hI03, hbi03.upperBoxDim_image]
      _ = 1 := upperBoxDim_Icc_zero_one
  exact le_antisymm hhi hlo

/-- Section 2 counterexample (`arXiv:2604.09899v1`, lines 316–318): for any
$\Phi : \mathbb{R} \to \mathbb{R}$, $\underline{\dim}_{\Phi}(C \cup [2, 3]) \le \ln(2)/\ln(3) < 1
= \underline{\dim}_{\mathrm{B}}(C \cup [2, 3])$, showing Proposition 2(iv) fails for lower
dimensions. -/
theorem cantorSet_union_Icc_lowerPhiDimSet_ne_lowerBoxDim {Φ : ℝ → ℝ} :
    lowerPhiDimSet Φ (middleCantorSet ∪ Icc (2 : ℝ) 3) ≤
        ENNReal.ofReal (Real.log 2 / Real.log 3) ∧
      lowerPhiDimSet Φ (middleCantorSet ∪ Icc (2 : ℝ) 3) ≠
        lowerBoxDim (middleCantorSet ∪ Icc (2 : ℝ) 3) := by
  let E : Set ℝ := middleCantorSet ∪ Icc (2 : ℝ) 3
  have hs_pos : 0 < Real.log 2 / Real.log 3 :=
    div_pos (Real.log_pos one_lt_two) (Real.log_pos (by norm_num))
  have hle : lowerPhiDimSet Φ E ≤ ENNReal.ofReal (Real.log 2 / Real.log 3) := by
    refine iSup₂_le fun d ⟨_, C₁, hC₁, C₂, hC₂, hlow⟩ ↦ ?_
    by_contra! hgt
    have hd_gt : Real.log 2 / Real.log 3 < (d : ℝ) := by
      by_contra! hle'
      rw [← ENNReal.ofReal_coe_nnreal] at hgt
      exact absurd (ENNReal.ofReal_le_ofReal hle') (not_le_of_gt hgt)
    have hlim_pow : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨n₀, hn₀⟩ := (hlim_pow.eventually (gt_mem_nhds (lt_min hC₁ one_pos))).exists
    let n : ℕ := max n₀ 1
    have hn_lt : (1 / 3 : ℝ) ^ n < min C₁ 1 :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) (by norm_num) (le_max_left n₀ 1)) hn₀
    let R : ℝ≥0 := ⟨(1 / 3 : ℝ) ^ n, by positivity⟩
    have hR0 : 0 < R := by change (0 : ℝ) < (1 / 3 : ℝ) ^ n; positivity
    have hR_lt : (R : ℝ) < min C₁ 1 := hn_lt
    have hR_pow0 : 0 < (R : ℝ) ^ (1 + Φ R) := Real.rpow_pos_of_pos (by positivity) _
    have hsub_pos : 0 < (d : ℝ) - Real.log 2 / Real.log 3 := sub_pos.mpr hd_gt
    have htend_big :
        Tendsto (fun m : ℕ ↦ ((3 : ℝ) ^ ((d : ℝ) - Real.log 2 / Real.log 3)) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt
        (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 3) hsub_pos)
    obtain ⟨m₀, hm₀⟩ := (hlim_pow.eventually (gt_mem_nhds hR_pow0)).exists
    obtain ⟨m₁, hm₁⟩ := (htend_big.eventually (eventually_gt_atTop (1 / C₂))).exists
    let m : ℕ := max m₀ m₁
    let k : ℕ := n + m
    have hkn : n ≤ k := Nat.le_add_right n m
    let r : ℝ≥0 := ⟨(1 / 3 : ℝ) ^ k, by positivity⟩
    have hr0 : 0 < r := by change (0 : ℝ) < (1 / 3 : ℝ) ^ k; positivity
    have hr_le_pow : (r : ℝ) ≤ (R : ℝ) ^ (1 + Φ R) :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num)
        (le_trans (le_max_left m₀ m₁) (Nat.le_add_left m n))).trans hm₀.le
    have hz0 : (0 : ℝ) ∈ E := Or.inl zero_mem_middleCantorSet
    have hcov_ball := hlow hz0 hr0 hR0 hr_le_pow hR_lt
    have hE_ball_sub : E ∩ ball (0 : ℝ) R ⊆
        (fun y : ℝ ↦ y / (3 : ℝ) ^ n) '' cantorApprox (k - n) := by
      rintro x ⟨hxE, hxball⟩
      have hx_abs : |x| < (1 / 3 : ℝ) ^ n := by
        change |x| < (R : ℝ)
        simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hxball
      have hx_lt : x < (1 / 3 : ℝ) ^ n := (abs_lt.mp hx_abs).2
      rcases hxE with hxC | ⟨hx2, _⟩
      · have hxnk : x ∈ cantorApprox (n + (k - n)) := mem_iInter.mp hxC _
        exact cantorApprox_inter_lt_pow hxnk hx_lt
      · exfalso
        have hR_le1 : (1 / 3 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        linarith
    have hcov_img :
        openBallCoveringNumber r ((fun y : ℝ ↦ y / (3 : ℝ) ^ n) '' cantorApprox (k - n)) ≤
          openBallCoveringNumber ⟨(1 / 3 : ℝ) ^ (k - n), by positivity⟩ (cantorApprox (k - n)) := by
      let rkn : ℝ≥0 := ⟨(1 / 3 : ℝ) ^ (k - n), by positivity⟩
      have h3npos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
      refine le_iInf₂ fun D hD ↦ ?_
      have hD_img : (fun y : ℝ ↦ y / (3 : ℝ) ^ n) '' cantorApprox (k - n) ⊆
          ⋃ c ∈ (fun z : ℝ ↦ z / (3 : ℝ) ^ n) '' D, ball c r := by
        rintro _ ⟨y, hy, rfl⟩
        rcases mem_iUnion₂.mp (hD hy) with ⟨c, hcD, hyc⟩
        refine mem_iUnion₂.mpr ⟨c / (3 : ℝ) ^ n, ⟨c, hcD, rfl⟩, ?_⟩
        rw [Metric.mem_ball, Real.dist_eq] at hyc ⊢
        have hr_eq : (r : ℝ) = (rkn : ℝ) / (3 : ℝ) ^ n := by
          change (1 / 3 : ℝ) ^ k = (1 / 3 : ℝ) ^ (k - n) / (3 : ℝ) ^ n
          rw [show (1 / 3 : ℝ) ^ k = (1 / 3 : ℝ) ^ (n + (k - n)) by congr 1; omega, pow_add,
            one_div, inv_pow, div_eq_mul_inv]
          ring
        rw [hr_eq, ← sub_div, abs_div, abs_of_pos h3npos]
        exact div_lt_div_of_pos_right hyc h3npos
      exact (openBallCoveringNumber_le_encard hD_img).trans (encard_image_le _ _)
    have hcov_2kn : (openBallCoveringNumber r (E ∩ ball (0 : ℝ) R) : ℝ≥0∞) ≤
        ((2 ^ (k - n) : ℕ) : ℝ≥0∞) := by
      have h1 : openBallCoveringNumber r (E ∩ ball (0 : ℝ) R) ≤ (2 ^ (k - n) : ℕ) :=
        (openBallCoveringNumber_mono_set hE_ball_sub).trans
          (hcov_img.trans (cantorApprox_coveringNumber_le (k - n)))
      simpa using ENat.toENNReal_mono h1
    have hchain := hcov_ball.trans hcov_2kn
    have hRr_eq : (R : ℝ) / r = (3 : ℝ) ^ (k - n) := by
      change (1 / 3 : ℝ) ^ n / (1 / 3 : ℝ) ^ k = (3 : ℝ) ^ (k - n)
      rw [show (1 / 3 : ℝ) ^ k = (1 / 3 : ℝ) ^ n * (1 / 3 : ℝ) ^ (k - n) by
        rw [← pow_add]; congr 1; omega, div_mul_eq_div_div,
        div_self (by positivity), one_div, one_div, inv_pow, inv_inv]
    have hlhs_eq : ENNReal.ofReal C₂ * ((R : ℝ≥0∞) / r) ^ (d : ℝ) =
        ENNReal.ofReal (C₂ * ((3 : ℝ) ^ (k - n)) ^ (d : ℝ)) := by
      rw [← ENNReal.ofReal_coe_nnreal (p := R), ← ENNReal.ofReal_coe_nnreal (p := r),
        ← ENNReal.ofReal_div_of_pos (NNReal.coe_pos.mpr hr0),
        ENNReal.ofReal_rpow_of_nonneg (div_nonneg R.coe_nonneg r.coe_nonneg) d.coe_nonneg,
        ← ENNReal.ofReal_mul hC₂.le, hRr_eq]
    rw [hlhs_eq, ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hchain
    push_cast at hchain
    have h2_eq : (2 : ℝ) ^ (k - n) = ((3 : ℝ) ^ (k - n)) ^ (Real.log 2 / Real.log 3) := by
      have h3 : (3 : ℝ) ^ (Real.log 2 / Real.log 3) = 2 := by
        rw [Real.rpow_def_of_pos zero_lt_three, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
          Real.exp_log zero_lt_two]
      rw [← Real.rpow_natCast (2 : ℝ) (k - n), ← Real.rpow_natCast (3 : ℝ) (k - n),
        ← Real.rpow_mul zero_le_three]
      nth_rw 1 [← h3]
      rw [← Real.rpow_mul zero_le_three, mul_comm]
    rw [h2_eq] at hchain
    have hpow_div : ((3 : ℝ) ^ ((d : ℝ) - Real.log 2 / Real.log 3)) ^ (k - n) ≤ 1 / C₂ := by
      have h3kn_pos : 0 < ((3 : ℝ) ^ (k - n)) ^ (Real.log 2 / Real.log 3) := by positivity
      have h1 : ((3 : ℝ) ^ (k - n)) ^ (d : ℝ) / ((3 : ℝ) ^ (k - n)) ^ (Real.log 2 / Real.log 3) ≤
          1 / C₂ := by
        rw [div_le_div_iff₀ h3kn_pos hC₂]; linarith
      have h2 : ((3 : ℝ) ^ ((d : ℝ) - Real.log 2 / Real.log 3)) ^ (k - n) =
          ((3 : ℝ) ^ (k - n)) ^ (d : ℝ) / ((3 : ℝ) ^ (k - n)) ^ (Real.log 2 / Real.log 3) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ _), ← Real.rpow_mul zero_le_three,
          ← Real.rpow_natCast (3 : ℝ) (k - n), ← Real.rpow_mul zero_le_three,
          ← Real.rpow_mul zero_le_three, ← Real.rpow_sub zero_lt_three]
        congr 1; ring
      rwa [h2]
    have hbase : (1 : ℝ) ≤ (3 : ℝ) ^ ((d : ℝ) - Real.log 2 / Real.log 3) :=
      Real.one_le_rpow (by norm_num) hsub_pos.le
    have hkn_eq : k - n = max m₀ m₁ := Nat.add_sub_cancel_left n m
    have hpow_big : 1 / C₂ < ((3 : ℝ) ^ ((d : ℝ) - Real.log 2 / Real.log 3)) ^ (k - n) :=
      lt_of_lt_of_le hm₁ (by rw [hkn_eq]; exact pow_le_pow_right₀ hbase (le_max_right m₀ m₁))
    linarith
  refine ⟨hle, fun heq ↦ ?_⟩
  rw [heq, cantorSet_union_Icc_lowerBoxDim_eq_one, ← ENNReal.ofReal_one] at hle
  have h1 : (1 : ℝ) ≤ Real.log 2 / Real.log 3 :=
    (ENNReal.ofReal_le_ofReal_iff hs_pos.le).mp hle
  have h2 : Real.log 3 ≤ Real.log 2 := by
    rwa [one_le_div (Real.log_pos (by norm_num))] at h1
  linarith [Real.log_lt_log zero_lt_two (by norm_num : (2 : ℝ) < 3)]

end LowerDimCounterexample

end Papers.arxiv_2604_09899
