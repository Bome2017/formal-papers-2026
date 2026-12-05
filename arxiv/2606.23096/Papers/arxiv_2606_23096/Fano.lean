module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Amirreza Zamani, Tobias J.
   Oechtering, Mikael Skoglund, "Minimax Quantile Lower Bounds for Interactive Statistical
   Decision Making with Privacy", arXiv:2606.23096 (v1), https://arxiv.org/abs/2606.23096.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23096.BinaryFDivergence
public import Papers.arxiv_2606_23096.Defs
import Mathlib.MeasureTheory.Measure.Prod

/-!
# High-Probability Interactive Fano's Method in ISDM

This module formalizes Section IV.B of Raghav Bongole,
Amirreza Zamani, Tobias J. Oechtering, and Mikael Skoglund, *"Minimax Quantile Lower Bounds for
Interactive Statistical Decision Making with Privacy"* (`arXiv:2606.23096v1`), building on the
binary $f$-divergence contractions in `Papers.arxiv_2606_23096.BinaryFDivergence`:

1. **Prior-averaged reference and algorithm success probabilities**:
   - Reference success probability `refSuccessProb μ L Δ Q`
     (`\bar{\rho}_{\Delta, Q_{\mathrm{ALG}}}`) and product-measure representation
     `refSuccessProb_eq_prod_measureReal`.
   - Algorithm success probability `algSuccessProb P μ L Δ alg` (`\rho_{\Delta, \mathrm{ALG}}`).
2. **High-probability interactive Fano converse**:
   - Prior-averaged binary $f$-divergence contraction
     `fDiv_bernoulliLaw_algSuccessProb_le_lintegral_fDiv`.
   - Single-algorithm Fano step `lt_one_sub_algSuccessProb_of_lintegral_fDiv_lt`.
   - Pointwise and uniform-supremum Fano admissibility predicates `IsFanoAdmissibleLevel` and
     `IsFanoSupAdmissibleLevel`, with optimal thresholds `fanoOptEpsilon` and `fanoSupOptEpsilon`
     (`\epsilon^\star`).
   - High-probability interactive Fano theorems `hp_interactive_fano`, `hp_interactive_fano_sup`,
     and `hp_interactive_fano_of_uniform_bound`.

## Main declarations

- `Papers.arxiv_2606_23096.refSuccessProb`: reference success probability
  `\bar{\rho}_{\Delta, Q}`.
- `Papers.arxiv_2606_23096.algSuccessProb`: algorithm success probability
  `\rho_{\Delta, \mathrm{ALG}}`.
- `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_algSuccessProb_le_lintegral_fDiv`: prior-averaged
  data-processing inequality for binary $f$-divergences.
- `Papers.arxiv_2606_23096.lt_one_sub_algSuccessProb_of_lintegral_fDiv_lt`: single-algorithm Fano
  tail bound `\rho_{\Delta, \mathrm{ALG}} < 1 - \epsilon`.
- `Papers.arxiv_2606_23096.IsFanoAdmissibleLevel`,
  `Papers.arxiv_2606_23096.IsFanoSupAdmissibleLevel`: pointwise and uniform-margin Fano
  admissibility predicates.
- `Papers.arxiv_2606_23096.fanoOptEpsilon`, `Papers.arxiv_2606_23096.fanoSupOptEpsilon`:
  optimal Fano thresholds `\epsilon^\star`.
- `Papers.arxiv_2606_23096.hp_interactive_fano`,
  `Papers.arxiv_2606_23096.hp_interactive_fano_sup`,
  `Papers.arxiv_2606_23096.hp_interactive_fano_of_uniform_bound`: high-probability interactive
  Fano method.

## Source correspondence

- `\label{thm:hp-interactive-fano}` → `Papers.arxiv_2606_23096.hp_interactive_fano`,
  `Papers.arxiv_2606_23096.hp_interactive_fano_sup`,
  `Papers.arxiv_2606_23096.hp_interactive_fano_of_uniform_bound`,
  `Papers.arxiv_2606_23096.fanoOptEpsilon`, `Papers.arxiv_2606_23096.fanoSupOptEpsilon`,
  `Papers.arxiv_2606_23096.IsFanoAdmissibleLevel`,
  `Papers.arxiv_2606_23096.IsFanoSupAdmissibleLevel`,
  `Papers.arxiv_2606_23096.refSuccessProb`,
  `Papers.arxiv_2606_23096.algSuccessProb`,
  `Papers.arxiv_2606_23096.fDiv_bernoulliLaw_algSuccessProb_le_lintegral_fDiv`,
  `Papers.arxiv_2606_23096.lt_one_sub_algSuccessProb_of_lintegral_fDiv_lt`

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_23096

variable {𝓜 𝓓 𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma measureReal_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  simp

private lemma measurable_measureReal_le [MeasurableSpace 𝓜]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    Measurable (fun M ↦ Q.real {x | L M x ≤ Δ}) := by
  have hS : MeasurableSet {p : 𝓜 × 𝒳 | L p.1 p.2 ≤ Δ} := measurableSet_le hL measurable_const
  exact (measurable_measure_prodMk_left hS).ennreal_toReal

/-! ### Prior-averaged success probabilities -/

/-- The prior-averaged reference success probability
`\bar{\rho}_{\Delta, Q} := \int M, Q(\{x : L(M, x) \le \Delta\})\,d\mu`. -/
noncomputable def refSuccessProb [MeasurableSpace 𝓜]
    (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (Q : Measure 𝒳) : ℝ :=
  ∫ M, Q.real {x | L M x ≤ Δ} ∂μ

theorem refSuccessProb_def [MeasurableSpace 𝓜]
    (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (Q : Measure 𝒳) :
    refSuccessProb μ L Δ Q = ∫ M, Q.real {x | L M x ≤ Δ} ∂μ := by
  rfl

/-- The reference success probability `refSuccessProb μ L Δ Q` is always nonnegative. -/
theorem refSuccessProb_nonneg [MeasurableSpace 𝓜]
    (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (Q : Measure 𝒳) :
    0 ≤ refSuccessProb μ L Δ Q :=
  integral_nonneg fun _ ↦ measureReal_nonneg

/-- Under probability measures `μ` and `Q`, `refSuccessProb μ L Δ Q ≤ 1`. -/
theorem refSuccessProb_le_one [MeasurableSpace 𝓜]
    (μ : Measure 𝓜) [IsProbabilityMeasure μ] (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞)
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    refSuccessProb μ L Δ Q ≤ 1 := by
  by_cases hint : Integrable (fun M ↦ Q.real {x | L M x ≤ Δ}) μ
  · calc
      refSuccessProb μ L Δ Q ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const 1) fun _ ↦ measureReal_le_one Q _
      _ = 1 := by simp
  · rw [refSuccessProb_def, integral_undef hint]
    exact zero_le_one

/-- When `L` is jointly measurable on `𝓜 × 𝒳` and `μ, Q` are probability measures,
`refSuccessProb μ L Δ Q` coincides with the product-measure probability
`(\mu \times Q)(\{(M, x) : L(M, x) \le \Delta\})`. -/
theorem refSuccessProb_eq_prod_measureReal [MeasurableSpace 𝓜]
    (μ : Measure 𝓜) [IsProbabilityMeasure μ] {L : 𝓜 → 𝒳 → ℝ≥0∞}
    (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] :
    refSuccessProb μ L Δ Q = (μ.prod Q).real {p : 𝓜 × 𝒳 | L p.1 p.2 ≤ Δ} := by
  set S : Set (𝓜 × 𝒳) := {p : 𝓜 × 𝒳 | L p.1 p.2 ≤ Δ}
  have hS : MeasurableSet S := measurableSet_le hL measurable_const
  have hreal_meas : Measurable (fun M ↦ Q.real {x | L M x ≤ Δ}) :=
    measurable_measureReal_le hL Δ Q
  have hint : Integrable (fun M ↦ Q.real {x | L M x ≤ Δ}) μ :=
    (integrable_const (1 : ℝ)).mono' hreal_meas.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one Q _)
  rw [refSuccessProb_def, Measure.real_def, Measure.prod_apply hS]
  have h_ofReal :
      (∫⁻ M, Q (Prod.mk M ⁻¹' S) ∂μ) =
        ENNReal.ofReal (∫ M, Q.real {x | L M x ≤ Δ} ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    refine lintegral_congr fun M ↦ ?_
    exact (ofReal_measureReal (μ := Q) (s := {x | L M x ≤ Δ})).symm
  rw [h_ofReal, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]

/-- The prior-averaged algorithm success probability
`\rho_{\Delta, \mathrm{ALG}} := \int M, P^{M,\mathrm{ALG}}(\{x : L(M, x) \le \Delta\})\,d\mu`. -/
noncomputable def algSuccessProb [MeasurableSpace 𝓜]
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (alg : 𝓓) : ℝ :=
  ∫ M, (P M alg).real {x | L M x ≤ Δ} ∂μ

theorem algSuccessProb_def [MeasurableSpace 𝓜]
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (alg : 𝓓) :
    algSuccessProb P μ L Δ alg = ∫ M, (P M alg).real {x | L M x ≤ Δ} ∂μ := by
  rfl

/-- The algorithm success probability `algSuccessProb P μ L Δ alg` is always nonnegative. -/
theorem algSuccessProb_nonneg [MeasurableSpace 𝓜]
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (alg : 𝓓) :
    0 ≤ algSuccessProb P μ L Δ alg :=
  integral_nonneg fun _ ↦ measureReal_nonneg

/-- Under probability measures `μ` and `P M alg`, `algSuccessProb P μ L Δ alg ≤ 1`. -/
theorem algSuccessProb_le_one [MeasurableSpace 𝓜]
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) (alg : 𝓓) [∀ M, IsProbabilityMeasure (P M alg)] :
    algSuccessProb P μ L Δ alg ≤ 1 := by
  by_cases hint : Integrable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}) μ
  · calc
      algSuccessProb P μ L Δ alg ≤ ∫ _, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const 1) fun M ↦ measureReal_le_one (P M alg) _
      _ = 1 := by simp
  · rw [algSuccessProb_def, integral_undef hint]
    exact zero_le_one

/-! ### High-probability interactive Fano converse -/

/-- Prior-averaged data-processing inequality for interactive Fano:
`D_f(\mathrm{Bern}(\rho_{\Delta, \mathrm{ALG}}) \Vert \mathrm{Bern}(\bar{\rho}_{\Delta, Q})) \le`
`\int^{-} M, D_f(P^{M, \mathrm{ALG}} \Vert Q)\,d\mu`. -/
theorem fDiv_bernoulliLaw_algSuccessProb_le_lintegral_fDiv [MeasurableSpace 𝓜]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (alg : 𝓓) [∀ M, IsProbabilityMeasure (P M alg)] (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (hP_meas : Measurable (fun M ↦ (P M alg).real {x | L M x ≤ Δ})) :
    fDiv f (bernoulliLaw (algSuccessProb P μ L Δ alg))
        (bernoulliLaw (refSuccessProb μ L Δ Q)) ≤
      ∫⁻ M, fDiv f (P M alg) Q ∂μ := by
  calc
    fDiv f (bernoulliLaw (algSuccessProb P μ L Δ alg))
        (bernoulliLaw (refSuccessProb μ L Δ Q))
      ≤ ∫⁻ M, fDiv f (bernoulliLaw ((P M alg).real {x | L M x ≤ Δ}))
          (bernoulliLaw (Q.real {x | L M x ≤ Δ})) ∂μ :=
        fDiv_bernoulliLaw_integral_le μ hf hf1
          (fun M ↦ ⟨measureReal_nonneg, measureReal_le_one (P M alg) _⟩)
          (fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one Q _⟩)
          hP_meas (measurable_measureReal_le hL Δ Q)
    _ ≤ ∫⁻ M, fDiv f (P M alg) Q ∂μ := by
        refine lintegral_mono fun M ↦ ?_
        exact fDiv_bernoulliLaw_measureReal_le_fDiv hf hf1 (P M alg) Q
          (measurableSet_le hL.of_uncurry_left measurable_const)

/-- Single-algorithm Fano core step: if
`\int^{-} M, D_f(P^{M, \mathrm{ALG}} \Vert Q)\,d\mu < d_{f, \epsilon}(\bar{\rho}_{\Delta, Q})`,
then `\rho_{\Delta, \mathrm{ALG}} < 1 - \epsilon`. -/
theorem lt_one_sub_algSuccessProb_of_lintegral_fDiv_lt [MeasurableSpace 𝓜]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (alg : 𝓓) [∀ M, IsProbabilityMeasure (P M alg)] (Q : Measure 𝒳) [IsProbabilityMeasure Q]
    (hP_meas : Measurable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}))
    {ε : ℝ}
    (h_lt : ∫⁻ M, fDiv f (P M alg) Q ∂μ < fanoBinaryDiv f ε (refSuccessProb μ L Δ Q)) :
    algSuccessProb P μ L Δ alg < 1 - ε := by
  set ρ := algSuccessProb P μ L Δ alg
  set ρbar := refSuccessProb μ L Δ Q
  have h_dp : fDiv f (bernoulliLaw ρ) (bernoulliLaw ρbar) < fanoBinaryDiv f ε ρbar :=
    lt_of_le_of_lt
      (fDiv_bernoulliLaw_algSuccessProb_le_lintegral_fDiv hf hf1 P μ hL Δ alg Q hP_meas)
      h_lt
  have h_pos : 0 < fanoBinaryDiv f ε ρbar := lt_of_le_of_lt zero_le h_dp
  have h_ρbar_le : ρbar ≤ 1 - ε := by
    by_contra! hgt
    rw [fanoBinaryDiv_of_gt f hgt] at h_pos
    exact lt_irrefl 0 h_pos
  rw [fanoBinaryDiv_of_le f h_ρbar_le] at h_dp
  by_contra! h_ge
  have h_mono :
      fDiv f (bernoulliLaw (1 - ε)) (bernoulliLaw ρbar) ≤
        fDiv f (bernoulliLaw ρ) (bernoulliLaw ρbar) :=
    fDiv_bernoulliLaw_mono_left_of_ge hf hf1
      (refSuccessProb_nonneg μ L Δ Q) h_ρbar_le h_ge (algSuccessProb_le_one P μ L Δ alg)
  exact h_dp.not_ge h_mono

private lemma ofReal_le_iSup_tail_of_algSuccessProb_lt [MeasurableSpace 𝓜]
    (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : ∀ M, Measurable (L M)) (Δ : ℝ≥0∞)
    (alg : 𝓓) [∀ M, IsProbabilityMeasure (P M alg)]
    (hP_meas : Measurable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}))
    {ε : ℝ} (h_lt : algSuccessProb P μ L Δ alg < 1 - ε) :
    ENNReal.ofReal ε ≤ ⨆ M : 𝓜, P M alg {x | Δ < L M x} := by
  have h_int : Integrable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}) μ :=
    (integrable_const (1 : ℝ)).mono' hP_meas.aestronglyMeasurable
      (ae_of_all _ fun M ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact measureReal_le_one (P M alg) _)
  have h_tail_eq : ∀ M : 𝓜,
      (P M alg).real {x | Δ < L M x} = 1 - (P M alg).real {x | L M x ≤ Δ} := by
    intro M
    have h_compl : {x : 𝒳 | Δ < L M x} = {x : 𝒳 | L M x ≤ Δ}ᶜ := by
      ext x
      simp
    rw [h_compl, probReal_compl_eq_one_sub (measurableSet_le (hL M) measurable_const)]
  have h_tail_int : Integrable (fun M ↦ (P M alg).real {x | Δ < L M x}) μ := by
    simp_rw [h_tail_eq]
    exact (integrable_const 1).sub h_int
  have h_eps_le : ε ≤ ∫ M, (P M alg).real {x | Δ < L M x} ∂μ := by
    simp_rw [h_tail_eq]
    rw [integral_sub (integrable_const 1) h_int, integral_const, probReal_univ, smul_eq_mul,
      mul_one]
    change ε ≤ 1 - algSuccessProb P μ L Δ alg
    linarith
  calc
    ENNReal.ofReal ε ≤ ENNReal.ofReal (∫ M, (P M alg).real {x | Δ < L M x} ∂μ) :=
      ENNReal.ofReal_le_ofReal h_eps_le
    _ = ∫⁻ M, P M alg {x | Δ < L M x} ∂μ := by
        rw [ofReal_integral_eq_lintegral_ofReal h_tail_int
          (ae_of_all _ fun _ ↦ measureReal_nonneg)]
        refine lintegral_congr fun M ↦ ?_
        exact ofReal_measureReal
    _ ≤ ∫⁻ _, (⨆ M : 𝓜, P M alg {x | Δ < L M x}) ∂μ :=
        lintegral_mono fun M ↦ le_iSup (fun M' ↦ P M' alg {x | Δ < L M' x}) M
    _ = ⨆ M : 𝓜, P M alg {x | Δ < L M x} := by simp

/-- Pointwise admissibility predicate for confidence level `\epsilon` in High-Probability
Interactive Fano: `\epsilon \in [0, 1]` and there exists a reference family `Q : 𝓓 → Measure 𝒳`
of probability measures such that for every algorithm `alg : 𝓓`,
`\mathbb{E}_{M \sim \mu}[D_f(P^{M, \mathrm{ALG}} \Vert Q_{\mathrm{ALG}})] <`
`d_{f, \epsilon}(\bar{\rho}_{\Delta, Q_{\mathrm{ALG}}})`. -/
def IsFanoAdmissibleLevel [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞)
    (ε : ℝ) : Prop :=
  ε ∈ Icc (0 : ℝ) 1 ∧
    ∃ Q : 𝓓 → Measure 𝒳,
      (∀ alg : 𝓓, IsProbabilityMeasure (Q alg)) ∧
      (∀ alg : 𝓓,
        ∫⁻ M, fDiv f (P M alg) (Q alg) ∂μ <
          fanoBinaryDiv f ε (refSuccessProb μ L Δ (Q alg)))

/-- Uniform-supremum admissibility predicate for confidence level `\epsilon`: `\epsilon \in [0, 1]`
and there exist a reference family `Q : 𝓓 → Measure 𝒳` of probability measures and a positive
margin `η > 0` such that
`\sup_{\mathrm{ALG}} [\mathbb{E}_{M \sim \mu}[D_f(P^{M, \mathrm{ALG}} \Vert Q_{\mathrm{ALG}})] -`
`d_{f, \epsilon}(\bar{\rho}_{\Delta, Q_{\mathrm{ALG}}})] \le -\eta < 0`. -/
def IsFanoSupAdmissibleLevel [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞)
    (ε : ℝ) : Prop :=
  ε ∈ Icc (0 : ℝ) 1 ∧
    ∃ (Q : 𝓓 → Measure 𝒳) (η : ℝ),
      0 < η ∧
      (∀ alg : 𝓓, IsProbabilityMeasure (Q alg)) ∧
      (∀ alg : 𝓓, ∫⁻ M, fDiv f (P M alg) (Q alg) ∂μ ≠ ⊤) ∧
      (∀ alg : 𝓓,
        ∫⁻ M, fDiv f (P M alg) (Q alg) ∂μ + ENNReal.ofReal η ≤
          fanoBinaryDiv f ε (refSuccessProb μ L Δ (Q alg)))

/-- Every uniform-supremum admissible Fano level is pointwise admissible. -/
theorem IsFanoSupAdmissibleLevel.isFanoAdmissibleLevel [MeasurableSpace 𝓜]
    {f : ℝ → ℝ} {P : 𝓜 → 𝓓 → Measure 𝒳} {μ : Measure 𝓜} {L : 𝓜 → 𝒳 → ℝ≥0∞} {Δ : ℝ≥0∞}
    {ε : ℝ} (h : IsFanoSupAdmissibleLevel f P μ L Δ ε) :
    IsFanoAdmissibleLevel f P μ L Δ ε := by
  rcases h with ⟨hε, Q, η, hη, hQ, hfin, hgap⟩
  refine ⟨hε, Q, hQ, fun alg ↦ ?_⟩
  exact lt_of_lt_of_le
    (ENNReal.lt_add_right (hfin alg) (ENNReal.ofReal_pos.mpr hη).ne') (hgap alg)

/-- Optimal Fano threshold
`\epsilon^\star := \sup \{\epsilon \in [0, 1] : \mathrm{IsFanoAdmissibleLevel}(\epsilon)\}`. -/
noncomputable def fanoOptEpsilon [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) : ℝ :=
  sSup {ε : ℝ | IsFanoAdmissibleLevel f P μ L Δ ε}

theorem fanoOptEpsilon_def [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) :
    fanoOptEpsilon f P μ L Δ = sSup {ε : ℝ | IsFanoAdmissibleLevel f P μ L Δ ε} := by
  rfl

/-- Uniform-supremum optimal Fano threshold
`\epsilon^\star_{\sup} :=`
`\sup \{\epsilon \in [0, 1] : \mathrm{IsFanoSupAdmissibleLevel}(\epsilon)\}`. -/
noncomputable def fanoSupOptEpsilon [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) : ℝ :=
  sSup {ε : ℝ | IsFanoSupAdmissibleLevel f P μ L Δ ε}

theorem fanoSupOptEpsilon_def [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) :
    fanoSupOptEpsilon f P μ L Δ = sSup {ε : ℝ | IsFanoSupAdmissibleLevel f P μ L Δ ε} := by
  rfl

/-- The uniform-supremum optimal Fano threshold is bounded above by `fanoOptEpsilon`, provided the
admissible set is nonempty or trivial at `0`. -/
theorem fanoSupOptEpsilon_le_fanoOptEpsilon [MeasurableSpace 𝓜]
    (f : ℝ → ℝ) (P : 𝓜 → 𝓓 → Measure 𝒳) (μ : Measure 𝓜) (L : 𝓜 → 𝒳 → ℝ≥0∞) (Δ : ℝ≥0∞) :
    fanoSupOptEpsilon f P μ L Δ ≤ max 0 (fanoOptEpsilon f P μ L Δ) := by
  set S₁ := {ε : ℝ | IsFanoSupAdmissibleLevel f P μ L Δ ε}
  set S₂ := {ε : ℝ | IsFanoAdmissibleLevel f P μ L Δ ε}
  rcases S₁.eq_empty_or_nonempty with h_empty | h_ne
  · rw [fanoSupOptEpsilon_def]
    change sSup S₁ ≤ _
    rw [h_empty, Real.sSup_empty]
    exact le_max_left 0 _
  · have h_sub : S₁ ⊆ S₂ := fun _ h ↦ h.isFanoAdmissibleLevel
    have h_bdd : BddAbove S₂ := ⟨1, fun _ hε ↦ hε.1.2⟩
    exact (csSup_le_csSup h_bdd h_ne h_sub).trans (le_max_right 0 _)

/-- High-probability interactive Fano's method: for every `\delta \in [0, \epsilon^\star)`,
the lower minimax quantile and strict minimax quantile satisfy
`\mathfrak{M}_{-}(\delta) \ge \Delta` and `\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_fano [MeasurableSpace 𝓜]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P : 𝓜 → 𝓓 → Measure 𝒳) [∀ M alg, IsProbabilityMeasure (P M alg)]
    (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (hP_meas : ∀ alg : 𝓓, Measurable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}))
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) (fanoOptEpsilon f P μ L Δ)) :
    Δ ≤ lowerMinimaxQuantile P L δ ∧ Δ ≤ strictMinimaxQuantile P L δ := by
  set S : Set ℝ := {ε : ℝ | IsFanoAdmissibleLevel f P μ L Δ ε}
  have hS_bdd : BddAbove S := ⟨1, fun ε hε ↦ hε.1.2⟩
  have hS_nonempty : S.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have h_sup0 : fanoOptEpsilon f P μ L Δ = 0 := by
      rw [fanoOptEpsilon_def]
      change sSup S = 0
      rw [h_empty, Real.sSup_empty]
    exact (lt_of_le_of_lt hδ.1 hδ.2).ne' h_sup0
  obtain ⟨ε, hεS, hδε⟩ := (lt_csSup_iff hS_bdd hS_nonempty).mp hδ.2
  rcases hεS with ⟨_, Q, hQ_prob, h_fdiv_lt⟩
  have h_iInf : ENNReal.ofReal δ < ⨅ alg : 𝓓, ⨆ M : 𝓜, P M alg {x | Δ < L M x} := by
    have h_ofReal_lt : ENNReal.ofReal δ < ENNReal.ofReal ε :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hδ.1 hδε)).mpr hδε
    refine lt_of_lt_of_le h_ofReal_lt (le_iInf fun alg ↦ ?_)
    have : IsProbabilityMeasure (Q alg) := hQ_prob alg
    have h_alg_lt : algSuccessProb P μ L Δ alg < 1 - ε :=
      lt_one_sub_algSuccessProb_of_lintegral_fDiv_lt hf hf1 P μ hL Δ alg (Q alg)
        (hP_meas alg) (h_fdiv_lt alg)
    exact ofReal_le_iSup_tail_of_algSuccessProb_lt P μ (fun _ ↦ hL.of_uncurry_left)
      Δ alg (hP_meas alg) h_alg_lt
  exact ⟨le_lowerMinimaxQuantile_of_lt_iInf_iSup h_iInf,
    le_strictMinimaxQuantile_of_lt_iInf_iSup h_iInf⟩

/-- Uniform-supremum form of High-Probability Interactive Fano's method: for every
`\delta \in [0, \epsilon^\star_{\sup})`, `\mathfrak{M}_{-}(\delta) \ge \Delta` and
`\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_fano_sup [MeasurableSpace 𝓜]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P : 𝓜 → 𝓓 → Measure 𝒳) [∀ M alg, IsProbabilityMeasure (P M alg)]
    (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (hP_meas : ∀ alg : 𝓓, Measurable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}))
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) (fanoSupOptEpsilon f P μ L Δ)) :
    Δ ≤ lowerMinimaxQuantile P L δ ∧ Δ ≤ strictMinimaxQuantile P L δ := by
  have h_pos : 0 < fanoSupOptEpsilon f P μ L Δ := lt_of_le_of_lt hδ.1 hδ.2
  have h_le := fanoSupOptEpsilon_le_fanoOptEpsilon f P μ L Δ
  have h_lt_opt : δ < fanoOptEpsilon f P μ L Δ := by
    rcases max_choice 0 (fanoOptEpsilon f P μ L Δ) with hmax | hmax
    · rw [hmax] at h_le
      exact absurd h_le h_pos.not_ge
    · rw [hmax] at h_le
      exact lt_of_lt_of_le hδ.2 h_le
  exact hp_interactive_fano hf hf1 P μ hL Δ hP_meas ⟨hδ.1, h_lt_opt⟩

/-- Direct reference-family corollary of High-Probability Interactive Fano: if for some
`\epsilon \in [0, 1]` and reference family `Q : 𝓓 → Measure 𝒳`,
`\int^{-} M, D_f(P^{M, \mathrm{ALG}} \Vert Q_{\mathrm{ALG}})\,d\mu <`
`d_{f, \epsilon}(\bar{\rho}_{\Delta, Q_{\mathrm{ALG}}})`
for all `alg : 𝓓`, then for every `\delta \in [0, \epsilon)`,
`\mathfrak{M}_{-}(\delta) \ge \Delta` and `\mathfrak{M}(\delta) \ge \Delta`. -/
theorem hp_interactive_fano_of_uniform_bound [MeasurableSpace 𝓜]
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ioi 0) f) (hf1 : f 1 = 0)
    (P : 𝓜 → 𝓓 → Measure 𝒳) [∀ M alg, IsProbabilityMeasure (P M alg)]
    (μ : Measure 𝓜) [IsProbabilityMeasure μ]
    {L : 𝓜 → 𝒳 → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) (Δ : ℝ≥0∞)
    (hP_meas : ∀ alg : 𝓓, Measurable (fun M ↦ (P M alg).real {x | L M x ≤ Δ}))
    (Q : 𝓓 → Measure 𝒳) [∀ alg, IsProbabilityMeasure (Q alg)]
    {ε : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1)
    (h_lt : ∀ alg : 𝓓,
      ∫⁻ M, fDiv f (P M alg) (Q alg) ∂μ < fanoBinaryDiv f ε (refSuccessProb μ L Δ (Q alg)))
    {δ : ℝ} (hδ : δ ∈ Ico (0 : ℝ) ε) :
    Δ ≤ lowerMinimaxQuantile P L δ ∧ Δ ≤ strictMinimaxQuantile P L δ := by
  have h_adm : IsFanoAdmissibleLevel f P μ L Δ ε := ⟨hε, Q, inferInstance, h_lt⟩
  have hS_bdd : BddAbove {ε' : ℝ | IsFanoAdmissibleLevel f P μ L Δ ε'} :=
    ⟨1, fun _ hε' ↦ hε'.1.2⟩
  have hε_le : ε ≤ fanoOptEpsilon f P μ L Δ := le_csSup hS_bdd h_adm
  exact hp_interactive_fano hf hf1 P μ hL Δ hP_meas ⟨hδ.1, lt_of_lt_of_le hδ.2 hε_le⟩

end Papers.arxiv_2606_23096
