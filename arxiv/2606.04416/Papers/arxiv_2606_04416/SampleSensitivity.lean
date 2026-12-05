module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Bekerman, Anurag Mehta, Rebecca E.
   Hasson, Leah E. Robinson, Dylan S. Small, Colin B. Fogarty, "Powerful Multivariate
   Sensitivity Analysis via Sample Splitting in an Observational Study of the Effects of Poverty
   on Cardiovascular Disease Risk Factors", arXiv:2606.04416 (v1),
   https://arxiv.org/abs/2606.04416. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_04416.CaratheodorySelection
public import Papers.arxiv_2606_04416.StochasticCriterion

/-!
# Sample Sensitivity Values, Measurable Sample Maximizers, and Uniform Root Consistency

Formalization of the sample sensitivity value $\widehat{\Gamma}_s(\lambda)$, its existence,
uniqueness, sign characterizations, samplewise continuity, and Borel measurability, the Borel
measurable lexicographic sample maximizer $\widehat{\lambda}_s$, and uniform stochastic root
consistency $\sup_{\lambda \in \Delta_+} |\widehat{\Gamma}_s(\lambda) - \widetilde{\Gamma}(\lambda)|
\xrightarrow{p} 0$ from Section 4.3 and Appendix B of Bekerman, Mehta, Hasson, Robinson, Small,
and Fogarty (`arXiv:2606.04416v1`), proved under standard Lean axioms.

## Main declarations

- **Sample sensitivity values and measurable sample maximizer** (`sampleSensitivityValue`,
  `existsUnique_sampleSensitivityValue_of_mem_goodSampleEvent`,
  `sampleCriterion_sampleSensitivityValue_eq_zero`, `lt_sampleSensitivityValue_iff_pos`,
  `sampleSensitivityValue_lt_iff_neg`, `continuousOn_sampleSensitivityValue`,
  `measurable_sampleSensitivityValue`, `lexSampleMaximizer`, `measurable_lexSampleMaximizer`):
  existence, uniqueness, sign equivalences, continuity, and Borel measurability of
  $\widehat{\Gamma}_s(\lambda)$ and $\widehat{\lambda}_s$.
- **Uniform root consistency** (`tendstoInMeasure_sSup_sampleSensitivityValue_sub_pop`):
  $\sup_{\lambda \in \Delta_+} |\widehat{\Gamma}_s(\lambda) - \widetilde{\Gamma}(\lambda)|
  \xrightarrow{p} 0$ under Assumptions `(A1)` and `(A2)`.

## Source correspondence

- `main.tex` (`arXiv:2606.04416v1`), Section 4.3 (lines 476--503)
  and Appendix B (lines 1185--1236, 1310--1370, 1718--1760).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2606_04416

@[expose] public section

open Filter Finset MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BigOperators InnerProductSpace

/-! ### 1. Sample Sensitivity Value $\widehat{\Gamma}_s(\lambda)$ and Uniform Root Consistency -/

section SampleSensitivityRoot

/-- Sample sensitivity value $\widehat{\Gamma}_s(\lambda)$, defined for $\omega \in E_s$ and
$\lambda \in \Delta_+$ as the unique root of $\Psi_s(\lambda, \Gamma) = 0$ in
$[\Gamma_L, \Gamma_U]$, and defaulting to $\Gamma_L$ otherwise. -/
noncomputable def sampleSensitivityValue {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (w : EuclideanSpace ℝ (Fin K)) : ℝ :=
  abstractCriterionRoot (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) Γ_L Γ_U
    (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n) ω w

/-- Definitional unfolding of `sampleSensitivityValue`. -/
theorem sampleSensitivityValue_def {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (w : EuclideanSpace ℝ (Fin K)) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w =
      abstractCriterionRoot (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) Γ_L Γ_U
        (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n) ω w := rfl

/-- Off `goodSampleEvent`, `sampleSensitivityValue` takes the fallback value `Γ_L`. -/
theorem sampleSensitivityValue_of_notMem_goodSampleEvent {Ω ι : Type*} (S : ℕ → Finset ι)
    {K : ℕ} (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) {n : ℕ} {ω : Ω}
    (hω : ω ∉ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    (w : EuclideanSpace ℝ (Fin K)) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w = Γ_L :=
  abstractCriterionRoot_of_notMem hω w

/-- `sampleSensitivityValue` always lies in `Set.Icc Γ_L Γ_U` whenever `Γ_L ≤ Γ_U`. -/
theorem sampleSensitivityValue_mem_Icc {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    {Γ_L Γ_U : ℝ} (hΓ : Γ_L ≤ Γ_U) (c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (w : EuclideanSpace ℝ (Fin K)) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w ∈ Set.Icc Γ_L Γ_U :=
  abstractCriterionRoot_mem_Icc _ hΓ _ ω w

/-- On `goodSampleEvent` and `w ∈ probSimplex K`, there exists a unique root
$\widehat{\Gamma}_s(w) \in [\Gamma_L, \Gamma_U]$ of $\Psi_s(w, \Gamma) = 0$. -/
theorem existsUnique_sampleSensitivityValue_of_mem_goodSampleEvent {Ω ι : Type*}
    (S : ℕ → Finset ι) {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hμ_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hω : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    ∃! Γhat ∈ Set.Icc Γ_L Γ_U, sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γhat = 0 :=
  existsUnique_abstractRoot hΓ
    (continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω hμ_cont hν_cont)
    hω.2.1 hω.2.2.1 hω.2.2.2 hw

/-- On `goodSampleEvent` and `w ∈ probSimplex K`, $\Psi_s(w, \widehat{\Gamma}_s(w)) = 0$. -/
theorem sampleCriterion_sampleSensitivityValue_eq_zero {Ω ι : Type*}
    (S : ℕ → Finset ι) {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hμ_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hω : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w
      (sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w) = 0 :=
  abstractRoot_eq_zero hΓ hω
    (continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω hμ_cont hν_cont)
    hω.2.1 hω.2.2.1 hω.2.2.2 hw

/-- Uniqueness characterization of `sampleSensitivityValue` on `goodSampleEvent`. -/
theorem sampleSensitivityValue_eq_of_eq_zero {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    {Γ_L Γ_U c_crit : ℝ} {T_i : ι → Ω → EuclideanSpace ℝ (Fin K)}
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hω : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓ : Γ ∈ Set.Icc Γ_L Γ_U)
    (hzero : sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ = 0) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w = Γ :=
  abstractRoot_eq_of_eq_zero hω hω.2.1 hw hΓ hzero

/-- Sign characterization on `goodSampleEvent`: $\Gamma < \widehat{\Gamma}_s(w) \iff
\Psi_s(w, \Gamma) > 0$. -/
theorem lt_sampleSensitivityValue_iff_pos {Ω ι : Type*}
    (S : ℕ → Finset ι) {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hμ_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hω : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓm : Γ ∈ Set.Icc Γ_L Γ_U) :
    Γ < sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w ↔
      0 < sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ :=
  lt_abstractRoot_iff_pos hΓ hω
    (continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω hμ_cont hν_cont)
    hω.2.1 hω.2.2.1 hω.2.2.2 hw hΓm

/-- Sign characterization on `goodSampleEvent`: $\widehat{\Gamma}_s(w) < \Gamma \iff
\Psi_s(w, \Gamma) < 0$. -/
theorem sampleSensitivityValue_lt_iff_neg {Ω ι : Type*}
    (S : ℕ → Finset ι) {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hμ_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hω : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K)
    {Γ : ℝ} (hΓm : Γ ∈ Set.Icc Γ_L Γ_U) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w < Γ ↔
      sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γ < 0 :=
  abstractRoot_lt_iff_neg hΓ hω
    (continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω hμ_cont hν_cont)
    hω.2.1 hω.2.2.1 hω.2.2.2 hw hΓm

/-- On `goodSampleEvent` and `w ∈ probSimplex K`, `sampleSensitivityValue` lies in
`Set.Ioo Γ_L Γ_U`. -/
theorem sampleSensitivityValue_mem_Ioo_of_mem_goodSampleEvent {Ω ι : Type*}
    (S : ℕ → Finset ι) {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} {ω : Ω}
    (hμ_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hω : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w ∈ Set.Ioo Γ_L Γ_U :=
  abstractRoot_mem_Ioo hΓ hω
    (continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω hμ_cont hν_cont)
    hω.2.1 hω.2.2.1 hω.2.2.2 hw

/-- Samplewise continuity of `w ↦ sampleSensitivityValue ... n ω w` on `probSimplex K`. -/
theorem continuousOn_sampleSensitivityValue {Ω ι : Type*}
    (S : ℕ → Finset ι) {K : ℕ} {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ} (ω : Ω)
    (hμ_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    ContinuousOn (sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω) (probSimplex K) :=
  continuousOn_abstractRoot (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) hΓ
    (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n) ω
    (continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω hμ_cont hν_cont) fun hω ↦ hω.2

/-- Pointwise Borel measurability of `ω ↦ sampleSensitivityValue ... n ω w` for $w \in \Delta_+$. -/
theorem measurable_sampleSensitivityValue {Ω ι : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset ι) {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    {T_i : ι → Ω → EuclideanSpace ℝ (Fin K)}
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} (n : ℕ)
    (hT_meas : ∀ i ∈ S n, Measurable (T_i i))
    (hμ_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (μ_i i w Γ))
    (hν_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (νSq_i i w Γ))
    (hμ_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    {w : EuclideanSpace ℝ (Fin K)} (hw : w ∈ probSimplex K) :
    Measurable (fun ω ↦ sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w) :=
  measurable_abstractRoot (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)
    (measurableSet_goodSampleEvent S hK hΓ.le c_crit n hT_meas hμ_meas hν_meas hμ_cont hν_cont) hΓ
    (sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n) hw
    (fun _ hΓm ↦
      measurable_sampleCriterion S hK hΓ.le c_crit n hT_meas hμ_meas hν_meas hν_cont hw hΓm)
    (fun ω _ ↦ continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
      (fun i hi ↦ hμ_cont i hi ω) (fun i hi ↦ hν_cont i hi ω))
    (fun _ hω ↦ hω.2)

/-- Canonical Borel measurable sample maximizer $\widehat{\lambda}_s \in \arg\max_{\lambda \in
\Delta_+} \widehat{\Gamma}_s(\lambda)$ constructed via lexicographic coordinate selection. -/
noncomputable def lexSampleMaximizer {Ω ι : Type*} (S : ℕ → Finset ι) {K : ℕ}
    (Γ_L Γ_U c_crit : ℝ) (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    (μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Fin K) :=
  lexSimplexMaximizer (sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n) ω

/-- Membership `lexSampleMaximizer ... n ω ∈ probSimplex K`. -/
theorem lexSampleMaximizer_mem_probSimplex {Ω ι : Type*} (S : ℕ → Finset ι)
    {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ}
    (hμ_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) (ω : Ω) :
    lexSampleMaximizer S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω ∈ probSimplex K :=
  lexSimplexMaximizer_mem_probSimplex hK
    (fun ω' ↦ continuousOn_sampleSensitivityValue S hΓ c_crit T_i ω'
      (fun i hi ↦ hμ_cont i hi ω') (fun i hi ↦ hν_cont i hi ω')) ω

/-- Samplewise optimality `sampleSensitivityValue ... (lexSampleMaximizer ...) = sSup ...`. -/
theorem lexSampleMaximizer_eq_sSup {Ω ι : Type*} (S : ℕ → Finset ι)
    {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    (T_i : ι → Ω → EuclideanSpace ℝ (Fin K))
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} {n : ℕ}
    (hμ_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) (ω : Ω) :
    sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω
        (lexSampleMaximizer S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω) =
      sSup ((sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω) '' probSimplex K) :=
  lexSimplexMaximizer_eq_sSup hK
    (fun ω' ↦ continuousOn_sampleSensitivityValue S hΓ c_crit T_i ω'
      (fun i hi ↦ hμ_cont i hi ω') (fun i hi ↦ hν_cont i hi ω')) ω

/-- Borel measurability of `lexSampleMaximizer`. -/
theorem measurable_lexSampleMaximizer {Ω ι : Type*} [MeasurableSpace Ω]
    (S : ℕ → Finset ι) {K : ℕ} (hK : 0 < K) {Γ_L Γ_U : ℝ} (hΓ : Γ_L < Γ_U) (c_crit : ℝ)
    {T_i : ι → Ω → EuclideanSpace ℝ (Fin K)}
    {μ_i νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ} (n : ℕ)
    (hT_meas : ∀ i ∈ S n, Measurable (T_i i))
    (hμ_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (μ_i i w Γ))
    (hν_meas : ∀ i ∈ S n, ∀ w ∈ probSimplex K, ∀ Γ ∈ Set.Icc Γ_L Γ_U, Measurable (νSq_i i w Γ))
    (hμ_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ μ_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U))
    (hν_cont : ∀ i ∈ S n, ∀ ω, ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦ νSq_i i p.1 p.2 ω)
      (probSimplex K ×ˢ Set.Icc Γ_L Γ_U)) :
    Measurable (lexSampleMaximizer S Γ_L Γ_U c_crit T_i μ_i νSq_i n) :=
  measurable_lexSimplexMaximizer hK
    (fun _ hw ↦ measurable_sampleSensitivityValue S hK hΓ c_crit n hT_meas hμ_meas hν_meas
      hμ_cont hν_cont hw)
    fun ω ↦ continuousOn_sampleSensitivityValue S hΓ c_crit T_i ω
      (fun i hi ↦ hμ_cont i hi ω) (fun i hi ↦ hν_cont i hi ω)

/-- **Uniform root consistency**: under `DesignSensitivityRegularity` and
`SampleSensitivityRegularity`,
$\sup_{\lambda \in \Delta_+} |\widehat{\Gamma}_s(\lambda) - \widetilde{\Gamma}(\lambda)|
\xrightarrow{p} 0$. -/
theorem tendstoInMeasure_sSup_sampleSensitivityValue_sub_pop
    {Ω ι : Type*} [MeasurableSpace Ω] {Ξ : ι → Type*} [∀ i, MeasurableSpace (Ξ i)]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {S : ℕ → Finset ι} {K : ℕ} {Γ_L Γ_U c_crit : ℝ}
    {ξ : ∀ i : ι, Ω → Ξ i}
    {scoreMap : ∀ i : ι, Ξ i → EuclideanSpace ℝ (Fin K)}
    {meanMap varMap : ∀ i : ι, EuclideanSpace ℝ (Fin K) → ℝ → Ξ i → ℝ}
    {θ : EuclideanSpace ℝ (Fin K) → ℝ} {μ νSq : EuclideanSpace ℝ (Fin K) → ℝ → ℝ}
    (hA1 : DesignSensitivityRegularity P S Γ_L Γ_U
      (fun i ω ↦ scoreMap i (ξ i ω))
      (fun i w Γ ω ↦ meanMap i w Γ (ξ i ω))
      (fun i w Γ ω ↦ varMap i w Γ (ξ i ω)) θ μ νSq)
    (hA2 : SampleSensitivityRegularity P S Γ_L Γ_U c_crit ξ scoreMap meanMap varMap νSq) :
    TendstoInMeasure P
      (fun n ω ↦ sSup ((fun w ↦
        |sampleSensitivityValue S Γ_L Γ_U c_crit
          (fun i ω' ↦ scoreMap i (ξ i ω'))
          (fun i w' Γ' ω' ↦ meanMap i w' Γ' (ξ i ω'))
          (fun i w' Γ' ω' ↦ varMap i w' Γ' (ξ i ω')) n ω w -
          popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K))
      atTop (fun _ ↦ 0) := by
  let T_i : ι → Ω → EuclideanSpace ℝ (Fin K) := fun i ω ↦ scoreMap i (ξ i ω)
  let μ_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ meanMap i w Γ (ξ i ω)
  let νSq_i : ι → EuclideanSpace ℝ (Fin K) → ℝ → Ω → ℝ := fun i w Γ ω ↦ varMap i w Γ (ξ i ω)
  let D : Set (EuclideanSpace ℝ (Fin K) × ℝ) := probSimplex K ×ˢ Set.Icc Γ_L Γ_U
  have hD_comp : IsCompact D := (isCompact_probSimplex K).prod isCompact_Icc
  have hD_ne : D.Nonempty := (probSimplex_nonempty hA1.hK).prod ⟨Γ_L, left_mem_Icc.mpr hA1.hΓ_lt.le⟩
  have hcont_tilde := continuousOn_popDesignSensitivity hA1.hΓ_lt hA1.hgap_cont hA1.hgap_anti
    hA1.hgap_L hA1.hgap_U
  obtain ⟨w₀, hw₀⟩ := id (probSimplex_nonempty hA1.hK)
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  let B_sep : Set (EuclideanSpace ℝ (Fin K) × ℝ) :=
    {p : EuclideanSpace ℝ (Fin K) × ℝ |
      p ∈ D ∧ ε / 2 ≤ |p.2 - popDesignSensitivity θ μ Γ_L Γ_U p.1|}
  by_cases hBne : B_sep.Nonempty
  · obtain ⟨δ_ε, hδ_pos, hmargin⟩ := exists_offRoot_margin_pos hA1.hΓ_lt hA1.hgap_cont
      hA1.hgap_anti hA1.hgap_L hA1.hgap_U hA2.hν_cont hA2.hν_pos (half_pos hε) hBne
    have hgood_meas : ∀ n,
        MeasurableSet (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) := fun n ↦
      measurableSet_goodSampleEvent S hA1.hK hA1.hΓ_lt.le c_crit n
        (fun i _ ↦ (hA2.hscore_meas i).comp (hA2.hξ_meas i))
        (fun i _ w _ Γ _ ↦ (hA2.hmean_meas i w Γ).comp (hA2.hξ_meas i))
        (fun i _ w _ Γ _ ↦ (hA2.hvar_meas i w Γ).comp (hA2.hξ_meas i))
        (fun i _ ω ↦ hA2.hmean_cont i (ξ i ω))
        (fun i _ ω ↦ hA2.hvar_cont i (ξ i ω))
    have huniv : P.real Set.univ = 1 := by simp [Measure.real]
    have hE_compl : Tendsto
        (fun n ↦ P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ) atTop (nhds 0) := by
      have heq : (fun n ↦ P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ) =
          fun n ↦ 1 - P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n) :=
        funext fun n ↦ by rw [measureReal_compl (hgood_meas n), huniv]
      rw [heq]
      have hprob := tendsto_probReal_goodSampleEvent P hA1 hA2
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hprob
      rwa [sub_self] at h1
    have hΨ_conv := (tendstoInMeasure_iff_measureReal_norm.mp
      (tendstoInMeasure_sSup_sampleCriterion_sub_pop P hA1 hA2)) (δ_ε / 2) (half_pos hδ_pos)
    have hsum0 : Tendsto (fun n ↦
        P.real (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ +
          P.real {ω | δ_ε / 2 ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
            |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
              popCriterion θ μ νSq p.1 p.2|) '' D) - 0‖}) atTop (nhds 0) := by
      have h := hE_compl.add hΨ_conv
      rwa [add_zero] at h
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum0
    have hsub : {ω | ε ≤ ‖sSup ((fun w ↦
        |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
          popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) - 0‖} ⊆
        (goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n)ᶜ ∪
          {ω | δ_ε / 2 ≤ ‖sSup ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
            |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
              popCriterion θ μ νSq p.1 p.2|) '' D) - 0‖} := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, sub_zero, not_or,
        not_le] at hnot hω
      rcases hnot with ⟨hωE_not, hltΨ⟩
      have hωE : ω ∈ goodSampleEvent S Γ_L Γ_U c_crit T_i μ_i νSq_i n :=
        Classical.not_not.mp hωE_not
      have hbdd_Ψ : BddAbove ((fun p : EuclideanSpace ℝ (Fin K) × ℝ ↦
          |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω p.1 p.2 -
            popCriterion θ μ νSq p.1 p.2|) '' D) :=
        hD_comp.bddAbove_image (((continuousOn_sampleCriterion S Γ_L Γ_U c_crit T_i ω
          (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub
          (continuousOn_popCriterion hA1.hgap_cont hA2.hν_cont hA2.hν_pos)).abs)
      obtain ⟨p₀, hp₀⟩ := id hD_ne
      rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd_Ψ ⟨p₀, hp₀, rfl⟩))] at hltΨ
      have hall : ∀ w ∈ probSimplex K,
          |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
            popDesignSensitivity θ μ Γ_L Γ_U w| ≤ ε / 2 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        set Γhat := sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w
        have hΓhat_m := sampleSensitivityValue_mem_Icc S hA1.hΓ_lt.le c_crit T_i μ_i νSq_i n ω w
        have hz := sampleCriterion_sampleSensitivityValue_eq_zero S hA1.hΓ_lt c_crit T_i
          (fun i _ ↦ hA2.hmean_cont i (ξ i ω)) (fun i _ ↦ hA2.hvar_cont i (ξ i ω)) hωE hw
        have hge_δ := hmargin w hw Γhat hΓhat_m hgt.le
        have hlt_δ : |sampleCriterion S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w Γhat -
            popCriterion θ μ νSq w Γhat| < δ_ε / 2 :=
          (le_csSup hbdd_Ψ ⟨(w, Γhat), ⟨hw, hΓhat_m⟩, rfl⟩).trans_lt hltΨ
        rw [hz, zero_sub, abs_neg] at hlt_δ
        linarith
      have hbdd_root : BddAbove ((fun w ↦
          |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
            popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) :=
        (isCompact_probSimplex K).bddAbove_image
          (((continuousOn_sampleSensitivityValue S hA1.hΓ_lt c_crit T_i ω
            (fun i _ ↦ hA2.hmean_cont i (ξ i ω))
            (fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub hcont_tilde).abs)
      have h0_root : 0 ≤ sSup ((fun w ↦
          |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
            popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) :=
        (abs_nonneg _).trans (le_csSup hbdd_root ⟨w₀, hw₀, rfl⟩)
      rw [Real.norm_of_nonneg h0_root] at hω
      have hsup_le : sSup ((fun w ↦
          |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
            popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) ≤ ε / 2 :=
        csSup_le ((probSimplex_nonempty hA1.hK).image _) fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hall w hw
      linarith
    exact (measureReal_mono (μ := P) hsub).trans (measureReal_union_le (μ := P) _ _)
  · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) tendsto_const_nhds
    have hemp : {ω | ε ≤ ‖sSup ((fun w ↦
        |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
          popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) - 0‖} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, sub_zero, Set.mem_empty_iff_false, iff_false, not_le]
      have hall : ∀ w ∈ probSimplex K,
          |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
            popDesignSensitivity θ μ Γ_L Γ_U w| ≤ ε / 2 := by
        intro w hw
        by_contra hgt
        push Not at hgt
        exact hBne ⟨(w, sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w),
          ⟨hw, sampleSensitivityValue_mem_Icc S hA1.hΓ_lt.le c_crit T_i μ_i νSq_i n ω w⟩, hgt.le⟩
      have hbdd_root : BddAbove ((fun w ↦
          |sampleSensitivityValue S Γ_L Γ_U c_crit T_i μ_i νSq_i n ω w -
            popDesignSensitivity θ μ Γ_L Γ_U w|) '' probSimplex K) :=
        (isCompact_probSimplex K).bddAbove_image
          (((continuousOn_sampleSensitivityValue S hA1.hΓ_lt c_crit T_i ω
            (fun i _ ↦ hA2.hmean_cont i (ξ i ω))
            (fun i _ ↦ hA2.hvar_cont i (ξ i ω))).sub hcont_tilde).abs)
      rw [Real.norm_of_nonneg ((abs_nonneg _).trans (le_csSup hbdd_root ⟨w₀, hw₀, rfl⟩))]
      exact (csSup_le ((probSimplex_nonempty hA1.hK).image _)
        fun _ ⟨w, hw, hy⟩ ↦ hy ▸ hall w hw).trans_lt (half_lt_self hε)
    rw [hemp]
    simp

end SampleSensitivityRoot

end

end Papers.arxiv_2606_04416
