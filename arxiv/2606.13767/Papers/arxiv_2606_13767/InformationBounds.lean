module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2606_13767.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.Moments.Pi

/-!
# Information-Theoretic Generalization Bounds for PEFT Variants

Formalization under standard Lean axioms of the information-theoretic generalization analysis for
`arXiv:2606.13767v1` ("Beyond LoRA: Is Sparsity-Induced Adaptation Better?"):

* Appendix inequalities (`\label{eq:rank_inequality}`, `\label{eq:information_inequality}`):
  matrix rank subadditivity for finite sums, one-sided Data Processing Inequality (DPI), and exact
  mutual-information preservation under measurable left-invertible maps and equivalences.
* Xu--Raginsky generalization bound (`\label{Theorem:Information_Generalization_Error}`) via
  Donsker--Varadhan duality (`TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv`) and product
  sub-Gaussian concentration, with a genuine non-vacuity witness.
* Finite `q`-bit quantized support bound (`\label{lemma:information_inequality}`) and
  parameter-count generalization bounds (`\S 3` Table 1, `\S 6.4.1(a)-(f)`) for LoRA, LoRA+,
  Asymmetric LoRA, cLA, $c^3$LA, CoLA, RAC-LoRA, and PaCA, plus an additive `\Phi_{\mathbf{W}_0}`
  wrapper.
* Concrete 1-sample counterexample `paca_missing_sqrt_counterexample` to the missing square
  root in the literal PaCA bound of `Sections/6-Appendix.tex:1396`.

## Source correspondence

* `Sections/3-Theoretical_Insights.tex:8-44` (`\label{tab:upperbounds}`): Table 1 summary.
* `Sections/6-Appendix.tex:660-668` (`\label{eq:rank_inequality}`,
  `\label{eq:information_inequality}`): finite-sum rank subadditivity and DPI invariance.
* `Sections/6-Appendix.tex:1356-1398` (`\label{Theorem:Information_Generalization_Error}`,
  `\label{lemma:information_inequality}`, `(a)`--`(f)`): PEFT information-theoretic bounds.

## Formalization notes

In `Sections/6-Appendix.tex:1396` (item `(f)`), the literal PaCA bound omits the square root
around `2 r q \sigma^2 \ln 2 \sum_{i=1}^L n_i / |N|`. `paca_missing_sqrt_counterexample` refutes
the un-square-rooted claim on a 1-sample, 1-layer, 1-bit PaCA instance (`\sigma^2 = 1/4`,
`\int G = 1/2 > \ln(2)/2`), while `paca_generalizationError_bound` establishes the repaired
square-root bound matching Table 1 (`\sqrt{\ln(2)/2} \ge 1/2`).
-/

public section

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2606_13767

/-! ### 1. Matrix Rank Subadditivity and Data Processing Inequalities -/

section RankAndDPI

/-- Subadditivity of matrix rank over a `Finset` of matrices (`\label{eq:rank_inequality}`). -/
theorem rank_finset_sum_le {ι m n K : Type*} [Fintype n] [Field K] (s : Finset ι)
    (A : ι → Matrix m n K) : (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Matrix.rank_add_le (A a) (∑ i ∈ s, A i)).trans (Nat.add_le_add_left ih _)

/-- Subadditivity of matrix rank over a finite index type (`\label{eq:rank_inequality}`). -/
theorem rank_sum_le {ι m n K : Type*} [Fintype ι] [Fintype n] [Field K]
    (A : ι → Matrix m n K) : (∑ i : ι, A i).rank ≤ ∑ i : ι, (A i).rank :=
  rank_finset_sum_le Finset.univ A

/-- One-sided Data Processing Inequality for random-variable mutual information
(`\label{eq:information_inequality}`). -/
theorem mutualInfoRV_map_le {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α}
    {N : Ω → β} (hA : AEMeasurable A P) (hN : AEMeasurable N P) {T : α → γ}
    (hT : Measurable T) : mutualInfoRV (fun ω ↦ T (A ω)) N P ≤ mutualInfoRV A N P :=
  mutualInfoRV_comp_le hA hN hT measurable_id

/-- Mutual information is preserved under any measurable map admitting a measurable left inverse
(`\label{eq:information_inequality}`). -/
theorem mutualInfoRV_leftInverse_eq {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α}
    {N : Ω → β} (hA : AEMeasurable A P) (hN : AEMeasurable N P) {T : α → γ} {S : γ → α}
    (hT : Measurable T) (hS : Measurable S) (hST : Function.LeftInverse S T) :
    mutualInfoRV (fun ω ↦ T (A ω)) N P = mutualInfoRV A N P := by
  refine le_antisymm (mutualInfoRV_map_le hA hN hT) ?_
  nth_rw 1 [show A = fun ω ↦ S (T (A ω)) from funext fun ω ↦ (hST (A ω)).symm]
  exact mutualInfoRV_map_le (hT.comp_aemeasurable hA) hN hS
/-- Mutual information is preserved under a measurable equivalence
(`\label{eq:information_inequality}`). -/
theorem mutualInfoRV_equiv_eq {Ω α β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → α}
    {N : Ω → β} (hA : AEMeasurable A P) (hN : AEMeasurable N P) (e : α ≃ᵐ γ) :
    mutualInfoRV (fun ω ↦ e (A ω)) N P = mutualInfoRV A N P :=
  mutualInfoRV_leftInverse_eq hA hN e.measurable e.symm.measurable e.left_inv

end RankAndDPI

/-! ### 2. Xu--Raginsky Information-Theoretic Generalization Bound -/

section XuRaginsky

private lemma generalizationError_eq_sum_centered {Θ 𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n) (ℓ : 𝒴 → 𝒴 → ℝ) (model : Θ → 𝒳 → 𝒴)
    (ν : Measure (𝒳 × 𝒴)) (w : Θ) (z : Fin n → 𝒳 × 𝒴) :
    generalizationError ℓ (model w) ν z = ∑ i : Fin n,
      -(n : ℝ)⁻¹ * (ℓ (model w (z i).1) (z i).2 - ∫ q, ℓ (model w q.1) q.2 ∂ν) := by
  rw [generalizationError_def, trueRisk_def, empiricalRisk_def]
  simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring
private lemma hasSubgaussianMGF_generalizationError_pi {Θ 𝒳 𝒴 : Type*} [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n) {σ2 : ℝ≥0} {ℓ : 𝒴 → 𝒴 → ℝ}
    {model : Θ → 𝒳 → 𝒴} {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    (hSubG : IsModelLossSubgaussian σ2 ℓ model ν) (w : Θ) :
    HasSubgaussianMGF (fun z : Fin n → 𝒳 × 𝒴 ↦ generalizationError ℓ (model w) ν z)
      ((n : ℝ≥0)⁻¹ * σ2) (Measure.pi fun _ : Fin n ↦ ν) := by
  set g : 𝒳 × 𝒴 → ℝ := fun q ↦ ℓ (model w q.1) q.2 - ∫ r, ℓ (model w r.1) r.2 ∂ν
  have hg_scaled := ((isModelLossSubgaussian_iff σ2 ℓ model ν).mp hSubG w).const_mul (-(n : ℝ)⁻¹)
  set c₁ : ℝ≥0 := ⟨(-(n : ℝ)⁻¹) ^ 2, sq_nonneg _⟩ * σ2
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ)
    (iIndepFun_pi (μ := fun _ : Fin n ↦ ν) fun _ ↦ hg_scaled.aemeasurable) fun i _ ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin n ↦ ν) i
      exact HasSubgaussianMGF.of_map (Y := Function.eval i) (X := fun q ↦ -(n : ℝ)⁻¹ * g q)
        hmp.aemeasurable (by rwa [hmp.map_eq])
  have hc_eq : (∑ _i : Fin n, c₁) = (n : ℝ≥0)⁻¹ * σ2 := NNReal.eq <| by
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul,
      NNReal.coe_natCast, NNReal.coe_inv]
    change (n : ℝ) * (((-(n : ℝ)⁻¹) ^ 2) * (σ2 : ℝ)) = (n : ℝ)⁻¹ * (σ2 : ℝ)
    field_simp [Nat.cast_ne_zero.mpr hn.ne']
  rwa [show (fun z : Fin n → 𝒳 × 𝒴 ↦ ∑ i : Fin n, -(n : ℝ)⁻¹ * g (z i)) = fun z ↦
    generalizationError ℓ (model w) ν z from
    funext fun z ↦ (generalizationError_eq_sum_centered hn ℓ model ν w z).symm, hc_eq] at hsum
private lemma integrable_and_integral_exp_prod_le {Θ 𝒳 𝒴 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n) {σ2 : ℝ≥0} {ℓ : 𝒴 → 𝒴 → ℝ}
    {model : Θ → 𝒳 → 𝒴} {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν] {μW : Measure Θ}
    [IsProbabilityMeasure μW] {μN : Measure (Fin n → 𝒳 × 𝒴)}
    (hN_pi : μN = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (hF_prod : AEStronglyMeasurable (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦
      generalizationError ℓ (model p.1) ν p.2) (μW.prod μN)) (t : ℝ) :
    Integrable (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦
        Real.exp (t * generalizationError ℓ (model p.1) ν p.2)) (μW.prod μN) ∧
      ∫ p, Real.exp (t * generalizationError ℓ (model p.1) ν p.2) ∂(μW.prod μN) ≤
        Real.exp ((σ2 : ℝ) / n * t ^ 2 / 2) := by
  have : IsProbabilityMeasure μN := by rw [hN_pi]; infer_instance
  set F : Θ × (Fin n → 𝒳 × 𝒴) → ℝ := fun p ↦ generalizationError ℓ (model p.1) ν p.2
  have hexp : AEStronglyMeasurable (fun p ↦ Real.exp (t * F p)) (μW.prod μN) :=
    continuous_exp.comp_aestronglyMeasurable (hF_prod.const_mul t)
  have hinner : ∀ w : Θ, ∫⁻ z, ENNReal.ofReal (Real.exp (t * F (w, z))) ∂μN ≤
      ENNReal.ofReal (Real.exp ((σ2 : ℝ) / n * t ^ 2 / 2)) := fun w ↦ by
    have hsub := hN_pi ▸ hasSubgaussianMGF_generalizationError_pi hn hSubG w
    rw [← ofReal_integral_eq_lintegral_ofReal (hsub.integrable_exp_mul t)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal ?_; have hle := hsub.mgf_le t
    simp only [mgf, NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast] at hle
    rwa [show ((n : ℝ)⁻¹ * (σ2 : ℝ)) * t ^ 2 / 2 = (σ2 : ℝ) / n * t ^ 2 / 2 by ring] at hle
  have hlint : ∫⁻ p, ENNReal.ofReal (Real.exp (t * F p)) ∂(μW.prod μN) ≤
      ENNReal.ofReal (Real.exp ((σ2 : ℝ) / n * t ^ 2 / 2)) :=
    (lintegral_prod _ hexp.aemeasurable.ennreal_ofReal).trans_le
      ((lintegral_mono hinner).trans_eq (by simp [measure_univ]))
  have hfin : ∫⁻ p, ‖Real.exp (t * F p)‖ₑ ∂(μW.prod μN) < ∞ := by
    rw [show (fun p ↦ ‖Real.exp (t * F p)‖ₑ) = fun p ↦ ENNReal.ofReal (Real.exp (t * F p)) from
      funext fun p ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.exp_pos _)]]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨⟨hexp, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hexp]
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hlint

/-- **Xu--Raginsky mutual-information generalization bound**
(`\label{Theorem:Information_Generalization_Error}`, Xu & Raginsky 2017 Theorem 1):
for an algorithm `W` trained on `n` i.i.d. samples `N ~ ν^⊗n` with `σ2`-sub-Gaussian loss,
`|\mathbb{E}[\mathcal{G}(W)]| \le \sqrt{2 \sigma^2 I(W; N) / n}`. -/
theorem information_generalization_error {Ω Θ 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Θ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n)
    {σ2 : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure ν] {W : Ω → Θ} {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ}
    {model : Θ → 𝒳 → 𝒴} (hW : AEMeasurable W P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (hF_prod : AEStronglyMeasurable (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦
      generalizationError ℓ (model p.1) ν p.2) ((P.map W).prod (P.map N)))
    (hF_joint : AEStronglyMeasurable (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦
      generalizationError ℓ (model p.1) ν p.2) (P.map fun ω ↦ (W ω, N ω)))
    (h_int : Integrable (fun ω ↦ generalizationError ℓ (model (W ω)) ν (N ω)) P)
    (hMI : mutualInfoRV W N P ≠ ∞) : |∫ ω, generalizationError ℓ (model (W ω)) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (σ2 : ℝ) * (mutualInfoRV W N P).toReal / n) := by
  set ρ : Measure (Θ × (Fin n → 𝒳 × 𝒴)) := P.map fun ω ↦ (W ω, N ω)
  have hWN : AEMeasurable (fun ω ↦ (W ω, N ω)) P := hW.prodMk hN
  set μ : ℝ := ∫ ω, generalizationError ℓ (model (W ω)) ν (N ω) ∂P
  set I : ℝ := (mutualInfoRV W N P).toReal
  have hquad : ∀ t : ℝ, t * μ - ((σ2 : ℝ) / n / 2) * t ^ 2 ≤ I := fun t ↦ by
    have hprod := integrable_and_integral_exp_prod_le hn h_iid hSubG hF_prod t
    rw [← Measure.fst_map_prodMk₀ hW hN, ← Measure.snd_map_prodMk₀ hW hN] at hprod
    have hdv := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := ρ)
      (ν := ρ.fst.prod ρ.snd) (((integrable_map_measure hF_joint hWN).mpr h_int).const_mul t)
      hprod.1
    rw [← mutualInfo_def, ← mutualInfoRV_def, ← ENNReal.ofReal_toReal hMI] at hdv
    have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hdv
    rw [integral_const_mul, integral_map hWN hF_joint] at hle
    have hlog := (Real.log_le_log (integral_exp_pos hprod.1) hprod.2).trans_eq (Real.log_exp _)
    linarith
  have hsq : μ ^ 2 ≤ 2 * (σ2 : ℝ) * I / n := by
    by_cases hσ : (σ2 : ℝ) = 0
    · have hμ0 : μ = 0 := by
        by_contra hne; have h1 := hquad ((I + 1) / μ)
        rw [hσ, zero_div, zero_div, zero_mul, sub_zero, div_mul_cancel₀ _ hne] at h1; linarith
      simp [hμ0, hσ]
    · have hσ_pos : 0 < (σ2 : ℝ) := lt_of_le_of_ne σ2.coe_nonneg (Ne.symm hσ)
      have hne : (σ2 : ℝ) / n ≠ 0 := (div_pos hσ_pos (Nat.cast_pos.mpr hn)).ne'
      have h1 := hquad (μ / ((σ2 : ℝ) / n))
      rw [show μ / ((σ2 : ℝ) / n) * μ - ((σ2 : ℝ) / n / 2) * (μ / ((σ2 : ℝ) / n)) ^ 2 =
          μ ^ 2 / (2 * ((σ2 : ℝ) / n)) by field_simp [hne]; ring] at h1
      have h2 := (div_le_iff₀ (by positivity : 0 < 2 * ((σ2 : ℝ) / n))).mp h1
      linarith [show I * (2 * ((σ2 : ℝ) / n)) = 2 * (σ2 : ℝ) * I / n by ring]
  exact (Real.sqrt_sq_eq_abs μ).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma integral_uniformBool_prod_dirac {f : Unit × Bool → ℝ} :
    ∫ p, f p ∂((Measure.dirac ()).prod uniformBoolMeasure) =
      (2 : ℝ)⁻¹ * f ((), false) + (2 : ℝ)⁻¹ * f ((), true) := by
  have hmeas : (Measure.dirac ()).prod uniformBoolMeasure =
      (2⁻¹ : ℝ≥0) • Measure.dirac ((), false) + (2⁻¹ : ℝ≥0) • Measure.dirac ((), true) := by
    rw [uniformBoolMeasure_def, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right, Measure.dirac_prod_dirac, Measure.dirac_prod_dirac]
  rw [hmeas, integral_add_measure _ _]
  · rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac,
      integral_dirac, NNReal.smul_def, NNReal.smul_def]; simp [smul_eq_mul]
  all_goals exact (integrable_dirac (hfa := eNorm_lt_top)).smul_measure ENNReal.coe_ne_top

/-- Joint non-vacuity witness for `information_generalization_error`: on a 1-sample Boolean
classification task with uniform labels and ERM learner `W(z) = z₀.2`, every hypothesis holds
simultaneously with `σ² = 1/4`, `I(W; N) = ln 2 ∈ (0, ∞)`, and `|𝔼[G]| = 1/2`. -/
theorem information_generalization_error_nonvacuous :
    ∃ (n : ℕ) (σ2 : ℝ≥0) (P : Measure (Fin 1 → Unit × Bool)) (ν : Measure (Unit × Bool))
      (W : (Fin 1 → Unit × Bool) → Bool) (N : (Fin 1 → Unit × Bool) → Fin 1 → Unit × Bool)
      (ℓ : Bool → Bool → ℝ) (model : Bool → Unit → Bool),
      0 < n ∧ IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ AEMeasurable W P ∧
      AEMeasurable N P ∧ P.map N = Measure.pi (fun _ : Fin 1 ↦ ν) ∧
      IsModelLossSubgaussian σ2 ℓ model ν ∧
      AEStronglyMeasurable (fun p : Bool × (Fin 1 → Unit × Bool) ↦
        generalizationError ℓ (model p.1) ν p.2) ((P.map W).prod (P.map N)) ∧
      AEStronglyMeasurable (fun p : Bool × (Fin 1 → Unit × Bool) ↦
        generalizationError ℓ (model p.1) ν p.2) (P.map fun ω ↦ (W ω, N ω)) ∧
      Integrable (fun ω ↦ generalizationError ℓ (model (W ω)) ν (N ω)) P ∧
      mutualInfoRV W N P ≠ ∞ ∧ 0 < (mutualInfoRV W N P).toReal ∧
      0 < |∫ ω, generalizationError ℓ (model (W ω)) ν (N ω) ∂P| ∧
      |∫ ω, generalizationError ℓ (model (W ω)) ν (N ω) ∂P| ≤
        Real.sqrt (2 * (σ2 : ℝ) * (mutualInfoRV W N P).toReal / n) := by
  let ν : Measure (Unit × Bool) := (Measure.dirac ()).prod uniformBoolMeasure
  let P : Measure (Fin 1 → Unit × Bool) := Measure.pi fun _ : Fin 1 ↦ ν
  let W : (Fin 1 → Unit × Bool) → Bool := fun ω ↦ (ω 0).2
  let N : (Fin 1 → Unit × Bool) → Fin 1 → Unit × Bool := id
  let ℓ : Bool → Bool → ℝ := fun z y ↦ if z = y then 0 else 1
  let model : Bool → Unit → Bool := fun b _ ↦ b
  have hW_meas : Measurable W := measurable_snd.comp (measurable_pi_apply (0 : Fin 1))
  have hSubG : IsModelLossSubgaussian (1 / 4 : ℝ≥0) ℓ model ν := by
    rw [isModelLossSubgaussian_iff]; intro b
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
      (Measurable.of_discrete).aemeasurable (ae_of_all ν fun p ↦ by
        dsimp only [ℓ, model]; split_ifs <;> constructor <;> norm_num :
        ∀ᵐ p ∂ν, ℓ (model b p.1) p.2 ∈ Set.Icc (0 : ℝ) 1)
    rwa [show (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) by ext; norm_num] at hsg
  have hMI_eq : mutualInfoRV W N P = ENNReal.ofReal (Real.log 2) := by
    let g : Bool → Fin 1 → Unit × Bool := fun b _ ↦ ((), b)
    have hN_eq : N = g ∘ W := funext fun ω ↦ funext fun i ↦ by fin_cases i; rfl
    have hmap_W : P.map W = uniformBoolMeasure := by
      have hev := (measurePreserving_eval (fun _ : Fin 1 ↦ ν) (0 : Fin 1)).map_eq
      rw [show W = Prod.snd ∘ Function.eval (0 : Fin 1) from rfl,
        ← Measure.map_map measurable_snd (measurable_pi_apply (0 : Fin 1)), hev]; simp [ν]
    have hg_meas : Measurable g := Measurable.of_discrete
    have hg2 : Measurable (fun b : Bool ↦ (b, b)) := measurable_id.prodMk measurable_id
    have h1 : (P.map fun ω ↦ (W ω, N ω)) = (P.map W).map (fun b ↦ (b, g b)) := by
      have hbg : Measurable fun b ↦ (b, g b) := Measurable.of_discrete
      rw [Measure.map_map hbg hW_meas, hN_eq]; rfl
    have h2 : diagonalBoolMeasure.map (Prod.map id g) =
        uniformBoolMeasure.map (fun b ↦ (b, g b)) := by
      rw [diagonalBoolMeasure_def, Measure.map_map (measurable_id.prodMap hg_meas) hg2]; rfl
    have hmap_joint : (P.map fun ω ↦ (W ω, N ω)) = diagonalBoolMeasure.map (Prod.map id g) := by
      rw [h1, hmap_W, h2]
    rw [mutualInfoRV_def]
    change mutualInfo (P.map fun ω ↦ (W ω, N ω)) = ENNReal.ofReal (Real.log 2)
    rw [hmap_joint]; refine le_antisymm ((mutualInfo_map_prodMap_le diagonalBoolMeasure
      measurable_id hg_meas).trans_eq mutualInfo_diagonalBoolMeasure) ?_
    have hback : (diagonalBoolMeasure.map (Prod.map id g)).map (Prod.map id W) =
        diagonalBoolMeasure := by
      rw [Measure.map_map (measurable_id.prodMap hW_meas) (measurable_id.prodMap hg_meas),
        show Prod.map (id : Bool → Bool) W ∘ Prod.map id g = id by ext p <;> simp [W, g],
        Measure.map_id]
    rw [← mutualInfo_diagonalBoolMeasure]; nth_rw 1 [← hback]
    exact mutualInfo_map_prodMap_le _ measurable_id hW_meas
  have hMI_ne : mutualInfoRV W N P ≠ ∞ := hMI_eq ▸ ENNReal.ofReal_ne_top
  have hMI_pos : 0 < (mutualInfoRV W N P).toReal := by
    rw [hMI_eq, ENNReal.toReal_ofReal (Real.log_pos one_lt_two).le]; exact Real.log_pos one_lt_two
  have htrue : ∀ b : Bool, trueRisk ℓ (model b) ν = (1 / 2 : ℝ) := fun b ↦ by
    rw [trueRisk_def, integral_uniformBool_prod_dirac]; cases b <;> simp [ℓ, model]
  have hF_prod : AEStronglyMeasurable (fun p : Bool × (Fin 1 → Unit × Bool) ↦
      generalizationError ℓ (model p.1) ν p.2) ((P.map W).prod (P.map N)) :=
    (StronglyMeasurable.of_discrete).aestronglyMeasurable
  have hF_joint : AEStronglyMeasurable (fun p : Bool × (Fin 1 → Unit × Bool) ↦
      generalizationError ℓ (model p.1) ν p.2) (P.map fun ω ↦ (W ω, N ω)) :=
    (StronglyMeasurable.of_discrete).aestronglyMeasurable
  have h_int : Integrable (fun ω ↦ generalizationError ℓ (model (W ω)) ν (N ω)) P :=
    Integrable.of_finite
  have hint_val : ∫ ω, generalizationError ℓ (model (W ω)) ν (N ω) ∂P = 1 / 2 := by
    simp [fun ω ↦ show generalizationError ℓ (model (W ω)) ν (N ω) = 1 / 2 by
      rw [generalizationError_def, htrue, empiricalRisk_def]; simp [W, N, ℓ, model]]
  refine ⟨1, 1 / 4, P, ν, W, N, ℓ, model, Nat.one_pos, inferInstance, inferInstance,
    hW_meas.aemeasurable, measurable_id.aemeasurable, Measure.map_id, hSubG, hF_prod, hF_joint,
    h_int, hMI_ne, hMI_pos, by rw [hint_val]; norm_num,
    information_generalization_error Nat.one_pos hW_meas.aemeasurable measurable_id.aemeasurable
      Measure.map_id hSubG hF_prod hF_joint h_int hMI_ne⟩

end XuRaginsky

/-! ### 3. Finite-Support Mutual Information and Generalization Bounds -/

section FiniteSupport

private lemma sum_dirac_prod_apply {Θ β : Type*} [MeasurableSpace Θ] [MeasurableSpace β]
    (S : Finset Θ) (μ : Measure β) [IsFiniteMeasure μ] {A : Set (Θ × β)} (hA : MeasurableSet A) :
    ((∑ s ∈ S, Measure.dirac s).prod μ) A = ∑ s ∈ S, μ (Prod.mk s ⁻¹' A) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, add_apply,
        Measure.dirac_prod, Measure.map_apply measurable_prodMk_left hA, ih]
private lemma map_prodMk_le_sum_dirac_prod {Ω Θ β : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Θ} {N : Ω → β}
    (hWN : AEMeasurable (fun ω ↦ (W ω, N ω)) P) (S : Finset Θ)
    (hsupp : ∀ᵐ ω ∂P, W ω ∈ (S : Set Θ)) :
    let ρ := P.map fun ω ↦ (W ω, N ω); ρ ≤ (∑ s ∈ S, Measure.dirac s).prod ρ.snd := by
  intro ρ; refine Measure.le_iff.mpr fun A hA ↦ ?_; rw [sum_dirac_prod_apply S ρ.snd hA]
  have hsub : (fun ω ↦ (W ω, N ω)) ⁻¹' A ⊆
      {ω | W ω ∉ (S : Set Θ)} ∪ ⋃ s ∈ S, N ⁻¹' (Prod.mk s ⁻¹' A) := fun ω hω ↦ by
    by_cases hw : W ω ∈ (S : Set Θ)
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨W ω, hw, hω⟩)
    · exact Or.inl hw
  have hmeas_slice : ∀ s ∈ S, P (N ⁻¹' (Prod.mk s ⁻¹' A)) = ρ.snd (Prod.mk s ⁻¹' A) := by
    intro s _; have hAs : MeasurableSet (Prod.mk s ⁻¹' A) := hA.preimage measurable_prodMk_left
    rw [Measure.snd_apply hAs,
      Measure.map_apply_of_aemeasurable hWN (hAs.preimage measurable_snd)]; rfl
  calc
    ρ A = P ((fun ω ↦ (W ω, N ω)) ⁻¹' A) := Measure.map_apply_of_aemeasurable hWN hA
    _ ≤ P ({ω | W ω ∉ (S : Set Θ)} ∪ ⋃ s ∈ S, N ⁻¹' (Prod.mk s ⁻¹' A)) := measure_mono hsub
    _ ≤ P {ω | W ω ∉ (S : Set Θ)} + P (⋃ s ∈ S, N ⁻¹' (Prod.mk s ⁻¹' A)) := measure_union_le _ _
    _ = P (⋃ s ∈ S, N ⁻¹' (Prod.mk s ⁻¹' A)) := by rw [ae_iff.mp hsupp, zero_add]
    _ ≤ ∑ s ∈ S, P (N ⁻¹' (Prod.mk s ⁻¹' A)) := measure_biUnion_finset_le S _
    _ = ∑ s ∈ S, ρ.snd (Prod.mk s ⁻¹' A) := Finset.sum_congr rfl hmeas_slice

/-- **Finite-support mutual information bound** (`\label{lemma:information_inequality}`):
if `W` is almost surely supported in a nonempty finite set `S : Finset Θ`, then
`I(W; N) \le \ln |S|`. -/
theorem mutualInfoRV_le_of_ae_mem_finset {Ω Θ β : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Θ} {N : Ω → β}
    (S : Finset Θ) (hS : S.Nonempty) (hsupp : ∀ᵐ ω ∂P, W ω ∈ (S : Set Θ)) :
    mutualInfoRV W N P ≤ ENNReal.ofReal (Real.log (S.card : ℝ)) := by
  by_cases hWN : AEMeasurable (fun ω ↦ (W ω, N ω)) P
  · set ρ : Measure (Θ × β) := P.map fun ω ↦ (W ω, N ω)
    set μCnt : Measure Θ := ∑ s ∈ S, Measure.dirac s
    set ν₁ : Measure Θ := ((S.card : ℝ≥0∞)⁻¹) • μCnt
    have hcard_ne0 : (S.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
    have hcard_ne_top : (S.card : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top S.card
    have : IsProbabilityMeasure ν₁ := ⟨by
      simp only [ν₁, μCnt, smul_apply, smul_eq_mul]
      rw [show (∑ s ∈ S, Measure.dirac s) Set.univ = (S.card : ℝ≥0∞) by simp]
      exact ENNReal.inv_mul_cancel hcard_ne0 hcard_ne_top⟩
    have hsmul : (S.card : ℝ≥0∞) • ν₁ = μCnt := by
      simp only [ν₁, smul_smul, ENNReal.mul_inv_cancel hcard_ne0 hcard_ne_top, one_smul]
    have hρ_le : ρ ≤ (S.card : ℝ≥0∞) • (ν₁.prod ρ.snd) := by
      have h1 : ρ ≤ μCnt.prod ρ.snd := map_prodMk_le_sum_dirac_prod hWN S hsupp
      rwa [← hsmul, Measure.prod_smul_left] at h1
    have hkl_le : klDiv ρ (ν₁.prod ρ.snd) ≤ ENNReal.ofReal (Real.log (S.card : ℝ)) := by
      rw [TauCeti.klDiv_eq_iSup_integral_sub_log_integral_exp]
      refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun ⟨C, hC⟩ ↦ ?_
      have hint_ρ : Integrable f ρ :=
        Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)
      have hexp_b : ∀ p, |Real.exp (f p)| ≤ Real.exp C := fun p ↦
        (abs_of_pos (Real.exp_pos _)).trans_le (Real.exp_le_exp.mpr (le_of_abs_le (hC p)))
      have hint_exp_ρ : Integrable (fun p ↦ Real.exp (f p)) ρ :=
        Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ hexp_b)
      have hint_exp_prod : Integrable (fun p ↦ Real.exp (f p)) (ν₁.prod ρ.snd) :=
        Integrable.of_bound hf.exp.aestronglyMeasurable (Real.exp C) (ae_of_all _ hexp_b)
      have hjensen : Real.exp (∫ p, f p ∂ρ) ≤ ∫ p, Real.exp (f p) ∂ρ :=
        convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ
          (ae_of_all _ fun _ ↦ Set.mem_univ _) hint_ρ hint_exp_ρ
      have hmono : ∫ p, Real.exp (f p) ∂ρ ≤
          (S.card : ℝ) * ∫ p, Real.exp (f p) ∂(ν₁.prod ρ.snd) :=
        (integral_mono_measure hρ_le (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          (hint_exp_prod.smul_measure hcard_ne_top)).trans_eq
          (by rw [integral_smul_measure, ENNReal.toReal_natCast, smul_eq_mul])
      have hlog := (Real.log_exp _).symm.trans_le
        (Real.log_le_log (Real.exp_pos _) (hjensen.trans hmono))
      rw [Real.log_mul (Nat.cast_pos.mpr hS.card_pos).ne'
        (integral_exp_pos hint_exp_prod).ne'] at hlog
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [mutualInfoRV_def]; refine le_trans ?_ hkl_le
    rw [klDiv_prod_snd_eq_mutualInfo_add ρ ν₁]; exact le_self_add
  · have : Nonempty (Θ × β) := Measure.nonempty_of_not_aemeasurable hWN
    rw [mutualInfoRV_def, Measure.map_of_not_aemeasurable_of_ne_zero hWN
      (IsProbabilityMeasure.ne_zero P), mutualInfo_def, Measure.fst, Measure.snd,
      Measure.map_dirac' measurable_fst, Measure.map_dirac' measurable_snd,
      Measure.dirac_prod_dirac, klDiv_self]; exact bot_le

/-- Mutual information bound by bitwidth `q` and parameter count `p` when `|S| \le 2^{qp}`
(`\label{lemma:information_inequality}`). -/
theorem mutualInfoRV_le_mul_log_two {Ω Θ β : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → Θ} {N : Ω → β}
    (S : Finset Θ) (hS : S.Nonempty) (hsupp : ∀ᵐ ω ∂P, W ω ∈ (S : Set Θ)) {q p : ℕ}
    (hcard : S.card ≤ 2 ^ (q * p)) :
    mutualInfoRV W N P ≤ ENNReal.ofReal (((q * p : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_le_of_ae_mem_finset (N := N) S hS hsupp).trans (ENNReal.ofReal_le_ofReal
    ((Real.log_le_log (Nat.cast_pos.mpr hS.card_pos) (by exact_mod_cast hcard)).trans_eq
      (Real.log_pow 2 (q * p))))
private lemma aestronglyMeasurable_generalizationError_of_finset_support {Ω Θ 𝒳 𝒴 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Θ] [MeasurableSingletonClass Θ] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n) {σ2 : ℝ≥0} {P : Measure Ω} {ν : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure ν] {W : Ω → Θ}
    {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ} {model : Θ → 𝒳 → 𝒴} (hW : AEMeasurable W P)
    (hN : AEMeasurable N P) (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν)
    (hSubG : IsModelLossSubgaussian σ2 ℓ model ν) (S : Finset Θ)
    (hsupp : ∀ᵐ ω ∂P, W ω ∈ (S : Set Θ)) :
    AEStronglyMeasurable (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦
      generalizationError ℓ (model p.1) ν p.2) ((P.map W).prod (P.map N)) ∧
    AEStronglyMeasurable (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦
      generalizationError ℓ (model p.1) ν p.2) (P.map fun ω ↦ (W ω, N ω)) ∧
    Integrable (fun ω ↦ generalizationError ℓ (model (W ω)) ν (N ω)) P := by
  classical
  set F : Θ × (Fin n → 𝒳 × 𝒴) → ℝ := fun p ↦ generalizationError ℓ (model p.1) ν p.2
  set F_S : Θ × (Fin n → 𝒳 × 𝒴) → ℝ := fun p ↦ ∑ s ∈ S, if p.1 = s then F (s, p.2) else 0
  have hWN : AEMeasurable (fun ω ↦ (W ω, N ω)) P := hW.prodMk hN
  have h_sub_N : ∀ s : Θ, HasSubgaussianMGF (fun z ↦ F (s, z)) ((n : ℝ≥0)⁻¹ * σ2) (P.map N) :=
    fun s ↦ h_iid ▸ hasSubgaussianMGF_generalizationError_pi hn hSubG s
  have h_slice : ∀ ξ : Measure (Θ × (Fin n → 𝒳 × 𝒴)),
      QuasiMeasurePreserving Prod.snd ξ (P.map N) → AEStronglyMeasurable F_S ξ := fun ξ hq ↦ by
    rw [show F_S = ∑ s ∈ S, fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦ if p.1 = s then F (s, p.2) else 0 by
      ext p; simp [F_S]]
    refine Finset.aestronglyMeasurable_sum S fun s _ ↦ ?_
    rw [show (fun p : Θ × (Fin n → 𝒳 × 𝒴) ↦ if p.1 = s then F (s, p.2) else 0) =
        ({s} ×ˢ (Set.univ : Set (Fin n → 𝒳 × 𝒴))).indicator (fun p ↦ F (s, p.2)) by
      ext p; simp [Set.indicator_apply]]
    exact ((h_sub_N s).aestronglyMeasurable.comp_quasiMeasurePreserving hq).indicator
      ((measurableSet_singleton s).prod MeasurableSet.univ)
  have hS_meas : MeasurableSet (S : Set Θ) := Finset.measurableSet S
  have hFS_eq : ∀ p : Θ × (Fin n → 𝒳 × 𝒴), p.1 ∈ (S : Set Θ) → F_S p = F p :=
    fun p hp ↦ by simp [F_S, Finset.mem_coe.mp hp]
  have hF_prod : AEStronglyMeasurable F ((P.map W).prod (P.map N)) :=
    (h_slice _ Measure.quasiMeasurePreserving_snd).congr <| by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((ae_map_iff hW hS_meas).mpr hsupp)]
        with p hp using hFS_eq p hp
  have hF_ρ : AEStronglyMeasurable F (P.map fun ω ↦ (W ω, N ω)) :=
    (h_slice _ ⟨measurable_snd.aemeasurable, (Measure.snd_map_prodMk₀ hW hN) ▸
      Measure.AbsolutelyContinuous.rfl⟩).congr <| by
    filter_upwards [(ae_map_iff hWN (hS_meas.preimage measurable_fst)).mpr hsupp] with p hp
    exact hFS_eq p hp
  refine ⟨hF_prod, hF_ρ, (integrable_finsetSum S fun s _ ↦ ((integrable_map_measure
    (h_sub_N s).aestronglyMeasurable hN).mp (h_sub_N s).integrable).norm).mono'
    (hF_ρ.comp_aemeasurable hWN) ?_⟩
  filter_upwards [hsupp] with ω hω
  exact Finset.single_le_sum (f := fun s ↦ ‖F (s, N ω)‖) (fun _ _ ↦ norm_nonneg _) hω

/-- **Finite-support information-theoretic generalization bound**
(`\label{lemma:information_inequality}` + `\label{Theorem:Information_Generalization_Error}`):
when `W` is almost surely supported on a nonempty finite set `S` with `|S| \le 2^{qp}`,
`|\mathbb{E}[\mathcal{G}(W)]| \le \sqrt{2 \sigma^2 q p \ln 2 / n}`. -/
theorem information_gen_bound_of_card {Ω Θ 𝒳 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace Θ]
    [MeasurableSingletonClass Θ] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} (hn : 0 < n)
    {σ2 : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)}
    [IsProbabilityMeasure ν] {W : Ω → Θ} {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ}
    {model : Θ → 𝒳 → 𝒴} (hW : AEMeasurable W P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (S : Finset Θ) (hS : S.Nonempty) (hsupp : ∀ᵐ ω ∂P, W ω ∈ (S : Set Θ)) {q p : ℕ}
    (hcard : S.card ≤ 2 ^ (q * p)) : |∫ ω, generalizationError ℓ (model (W ω)) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (σ2 : ℝ) * (((q * p : ℕ) : ℝ) * Real.log 2) / n) := by
  have hMI_le := mutualInfoRV_le_mul_log_two (N := N) S hS hsupp hcard
  have hMI_ne : mutualInfoRV W N P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hMI_le
  obtain ⟨hF_prod, hF_joint, h_int⟩ :=
    aestronglyMeasurable_generalizationError_of_finset_support hn hW hN h_iid hSubG S hsupp
  have hgen := information_generalization_error hn hW hN h_iid hSubG hF_prod hF_joint h_int hMI_ne
  have hMI_real : (mutualInfoRV W N P).toReal ≤ ((q * p : ℕ) : ℝ) * Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two)) hMI_le
  exact hgen.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hMI_real (by positivity)) (Nat.cast_nonneg n)))

end FiniteSupport

/-! ### 4. Quantized Parameter Sets, Structural Properties, and Table 1 Bounds -/

section PeftBounds

/-! #### 4.1 Quantized Codeword Support Sets and Network Update Operators -/

/-- `Finset` of `n × m` matrices whose entries lie in a `q`-bit quantized scalar codebook `Q`. -/
def quantizedMatrixSet (n m : ℕ) (Q : Finset ℝ) : Finset (Matrix (Fin n) (Fin m) ℝ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun _ : Fin m ↦ Q).map
    ⟨Matrix.of, Matrix.of.injective⟩
/-- Definitional unfolding of `quantizedMatrixSet`. -/
theorem quantizedMatrixSet_def (n m : ℕ) (Q : Finset ℝ) : quantizedMatrixSet n m Q =
    (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun _ : Fin m ↦ Q).map
      ⟨Matrix.of, Matrix.of.injective⟩ := (rfl)
/-- Membership criterion for `quantizedMatrixSet`. -/
@[simp] theorem mem_quantizedMatrixSet {n m : ℕ} {Q : Finset ℝ} {A : Matrix (Fin n) (Fin m) ℝ} :
    A ∈ quantizedMatrixSet n m Q ↔ ∀ i j, A i j ∈ Q := by
  simp only [quantizedMatrixSet, Finset.mem_map, Function.Embedding.coeFn_mk,
    Fintype.mem_piFinset]
  exact ⟨fun ⟨f, hf, hEq⟩ i j ↦ hEq ▸ hf i j, fun hA ↦ ⟨fun i j ↦ A i j, hA, rfl⟩⟩
/-- Nonemptiness of `quantizedMatrixSet` when `Q` is nonempty. -/
theorem quantizedMatrixSet_nonempty (n m : ℕ) {Q : Finset ℝ} (hQ : Q.Nonempty) :
    (quantizedMatrixSet n m Q).Nonempty :=
  ⟨Matrix.of fun _ _ ↦ hQ.choose, mem_quantizedMatrixSet.mpr fun _ _ ↦ hQ.choose_spec⟩
/-- Exact cardinality `|Q|^{nm}` of `quantizedMatrixSet n m Q`. -/
theorem quantizedMatrixSet_card (n m : ℕ) (Q : Finset ℝ) :
    (quantizedMatrixSet n m Q).card = Q.card ^ (n * m) := by
  simp only [quantizedMatrixSet, Finset.card_map, Fintype.card_piFinset, Finset.prod_const,
    Finset.card_fin, ← pow_mul, mul_comm m n]

/-- `Finset` of `n × m` matrices supported on columns `cols` with entries in `Q`. -/
def quantizedMaskedColsMatrixSet {n m : ℕ} (cols : Finset (Fin m)) (Q : Finset ℝ) :
    Finset (Matrix (Fin n) (Fin m) ℝ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Fintype.piFinset fun j : Fin m ↦
    if j ∈ cols then Q else {0}).map ⟨Matrix.of, Matrix.of.injective⟩
/-- Definitional unfolding of `quantizedMaskedColsMatrixSet`. -/
theorem quantizedMaskedColsMatrixSet_def {n m : ℕ} (cols : Finset (Fin m)) (Q : Finset ℝ) :
    quantizedMaskedColsMatrixSet (n := n) cols Q = (Fintype.piFinset fun _ : Fin n ↦
      Fintype.piFinset fun j : Fin m ↦ if j ∈ cols then Q else {0}).map
      ⟨Matrix.of, Matrix.of.injective⟩ := (rfl)
/-- Membership criterion for `quantizedMaskedColsMatrixSet`. -/
@[simp] theorem mem_quantizedMaskedColsMatrixSet {n m : ℕ} {cols : Finset (Fin m)}
    {Q : Finset ℝ} {A : Matrix (Fin n) (Fin m) ℝ} : A ∈ quantizedMaskedColsMatrixSet cols Q ↔
      ∀ i : Fin n, ∀ j : Fin m, (j ∈ cols → A i j ∈ Q) ∧ (j ∉ cols → A i j = 0) := by
  simp only [quantizedMaskedColsMatrixSet, Finset.mem_map, Function.Embedding.coeFn_mk,
    Fintype.mem_piFinset]
  constructor
  · rintro ⟨f, hf, rfl⟩ i j; by_cases hj : j ∈ cols
    · exact ⟨fun _ ↦ by simpa [hj] using hf i j, fun hnot ↦ absurd hj hnot⟩
    · exact ⟨fun hin ↦ absurd hin hj, fun _ ↦ by simpa [hj] using hf i j⟩
  · intro hA; refine ⟨fun i j ↦ A i j, fun i j ↦ ?_, rfl⟩
    by_cases hj : j ∈ cols <;> simp [hj, (hA i j).1, (hA i j).2]
/-- Nonemptiness of `quantizedMaskedColsMatrixSet` when `Q` is nonempty. -/
theorem quantizedMaskedColsMatrixSet_nonempty {n m : ℕ} (cols : Finset (Fin m))
    {Q : Finset ℝ} (hQ : Q.Nonempty) : (quantizedMaskedColsMatrixSet (n := n) cols Q).Nonempty :=
  ⟨Matrix.of fun _ j ↦ if j ∈ cols then hQ.choose else 0, mem_quantizedMaskedColsMatrixSet.mpr
    fun _ j ↦ by by_cases hj : j ∈ cols <;> simp [hj, hQ.choose_spec]⟩
/-- Exact cardinality `|Q|^{|cols| \cdot n}` of `quantizedMaskedColsMatrixSet`. -/
theorem quantizedMaskedColsMatrixSet_card {n m : ℕ} (cols : Finset (Fin m)) (Q : Finset ℝ) :
    (quantizedMaskedColsMatrixSet (n := n) cols Q).card = Q.card ^ (cols.card * n) := by
  simp only [quantizedMaskedColsMatrixSet, Finset.card_map, Fintype.card_piFinset]
  have hrow : (∏ j : Fin m, (if j ∈ cols then Q else {0}).card) = Q.card ^ cols.card := by
    simp_rw [apply_ite Finset.card, Finset.card_singleton, Finset.prod_ite_mem,
      Finset.univ_inter, Finset.prod_const]
  simp_rw [hrow, Finset.prod_const, Finset.card_fin, ← pow_mul]

/-- `Finset` of layer-indexed matrix families with per-layer dimensions `(rows i, cols i)`. -/
def quantizedLayerSet {L : ℕ} (rows cols : Fin L → ℕ) (Q : Finset ℝ) :
    Finset (∀ i : Fin L, Matrix (Fin (rows i)) (Fin (cols i)) ℝ) :=
  Fintype.piFinset fun i : Fin L ↦ quantizedMatrixSet (rows i) (cols i) Q
/-- Definitional unfolding of `quantizedLayerSet`. -/
theorem quantizedLayerSet_def {L : ℕ} (rows cols : Fin L → ℕ) (Q : Finset ℝ) :
    quantizedLayerSet rows cols Q =
      Fintype.piFinset fun i : Fin L ↦ quantizedMatrixSet (rows i) (cols i) Q := (rfl)
/-- Membership criterion for `quantizedLayerSet`. -/
@[simp] theorem mem_quantizedLayerSet {L : ℕ} {rows cols : Fin L → ℕ} {Q : Finset ℝ}
    {W : ∀ i : Fin L, Matrix (Fin (rows i)) (Fin (cols i)) ℝ} :
    W ∈ quantizedLayerSet rows cols Q ↔ ∀ i, W i ∈ quantizedMatrixSet (rows i) (cols i) Q := by
  simp [quantizedLayerSet, Fintype.mem_piFinset]
/-- Nonemptiness of `quantizedLayerSet` when `Q` is nonempty. -/
theorem quantizedLayerSet_nonempty {L : ℕ} (rows cols : Fin L → ℕ) {Q : Finset ℝ}
    (hQ : Q.Nonempty) : (quantizedLayerSet rows cols Q).Nonempty :=
  ⟨fun i ↦ (quantizedMatrixSet_nonempty (rows i) (cols i) hQ).choose, mem_quantizedLayerSet.mpr
    fun i ↦ (quantizedMatrixSet_nonempty (rows i) (cols i) hQ).choose_spec⟩
/-- Exact cardinality of `quantizedLayerSet`. -/
theorem quantizedLayerSet_card {L : ℕ} (rows cols : Fin L → ℕ) (Q : Finset ℝ) :
    (quantizedLayerSet rows cols Q).card = Q.card ^ (∑ i : Fin L, rows i * cols i) := by
  simp only [quantizedLayerSet, Fintype.card_piFinset, quantizedMatrixSet_card,
    Finset.prod_pow_eq_pow_sum]

/-- `Finset` of chained (`k`-step) layer-indexed matrix families with entries in `Q`. -/
def quantizedChainedLayerSet {L : ℕ} (k : ℕ) (rows cols : Fin L → ℕ) (Q : Finset ℝ) :
    Finset (∀ i : Fin L, Fin k → Matrix (Fin (rows i)) (Fin (cols i)) ℝ) :=
  Fintype.piFinset fun i : Fin L ↦ Fintype.piFinset fun _ : Fin k ↦
    quantizedMatrixSet (rows i) (cols i) Q
/-- Definitional unfolding of `quantizedChainedLayerSet`. -/
theorem quantizedChainedLayerSet_def {L : ℕ} (k : ℕ) (rows cols : Fin L → ℕ) (Q : Finset ℝ) :
    quantizedChainedLayerSet k rows cols Q = Fintype.piFinset fun i : Fin L ↦
      Fintype.piFinset fun _ : Fin k ↦ quantizedMatrixSet (rows i) (cols i) Q := (rfl)
/-- Membership criterion for `quantizedChainedLayerSet`. -/
@[simp] theorem mem_quantizedChainedLayerSet {L : ℕ} {k : ℕ} {rows cols : Fin L → ℕ}
    {Q : Finset ℝ} {W : ∀ i : Fin L, Fin k → Matrix (Fin (rows i)) (Fin (cols i)) ℝ} :
    W ∈ quantizedChainedLayerSet k rows cols Q ↔
      ∀ i s, W i s ∈ quantizedMatrixSet (rows i) (cols i) Q := by
  simp [quantizedChainedLayerSet, Fintype.mem_piFinset]
/-- Nonemptiness of `quantizedChainedLayerSet` when `Q` is nonempty. -/
theorem quantizedChainedLayerSet_nonempty {L : ℕ} (k : ℕ) (rows cols : Fin L → ℕ)
    {Q : Finset ℝ} (hQ : Q.Nonempty) : (quantizedChainedLayerSet k rows cols Q).Nonempty :=
  ⟨fun i _ ↦ (quantizedMatrixSet_nonempty (rows i) (cols i) hQ).choose,
    mem_quantizedChainedLayerSet.mpr fun i _ ↦
      (quantizedMatrixSet_nonempty (rows i) (cols i) hQ).choose_spec⟩
/-- Exact cardinality of `quantizedChainedLayerSet`. -/
theorem quantizedChainedLayerSet_card {L : ℕ} (k : ℕ) (rows cols : Fin L → ℕ) (Q : Finset ℝ) :
    (quantizedChainedLayerSet k rows cols Q).card =
      Q.card ^ (k * ∑ i : Fin L, rows i * cols i) := by
  simp only [quantizedChainedLayerSet, Fintype.card_piFinset, quantizedMatrixSet_card,
    Finset.prod_const, Finset.card_fin, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Layerwise LoRA network update for an `L`-layer network. -/
noncomputable def loraNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ)
    (A : ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ) : LayerWeights L d :=
  fun i ↦ loraLayerUpdate α (B i) (A i)
/-- Definitional unfolding of `loraNetworkUpdate`. -/
theorem loraNetworkUpdate_def {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ)
    (A : ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ) :
    loraNetworkUpdate α B A = fun i ↦ loraLayerUpdate α (B i) (A i) := (rfl)
/-- Layerwise evaluation of `loraNetworkUpdate`. -/
@[simp] theorem loraNetworkUpdate_apply {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ)
    (A : ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ) (i : Fin L) :
    loraNetworkUpdate α B A i = loraLayerUpdate α (B i) (A i) := (rfl)

/-- Layerwise cLA network update for an `L`-layer network. -/
noncomputable def claNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ) : LayerWeights L d :=
  fun i ↦ claLayerUpdate α (B i)
/-- Definitional unfolding of `claNetworkUpdate`. -/
theorem claNetworkUpdate_def {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ) :
    claNetworkUpdate α B = fun i ↦ claLayerUpdate α (B i) := (rfl)
/-- Layerwise evaluation of `claNetworkUpdate`. -/
@[simp] theorem claNetworkUpdate_apply {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ) (i : Fin L) :
    claNetworkUpdate α B i = claLayerUpdate α (B i) := (rfl)

/-- Layerwise $c^3$LA network update for an `L`-layer network of chain length `k`. -/
noncomputable def c3laNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ) : LayerWeights L d :=
  fun i ↦ c3laLayerUpdate α (B i)
/-- Definitional unfolding of `c3laNetworkUpdate`. -/
theorem c3laNetworkUpdate_def {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ) :
    c3laNetworkUpdate α B = fun i ↦ c3laLayerUpdate α (B i) := (rfl)
/-- Layerwise evaluation of `c3laNetworkUpdate`. -/
@[simp] theorem c3laNetworkUpdate_apply {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ) (i : Fin L) :
    c3laNetworkUpdate α B i = c3laLayerUpdate α (B i) := (rfl)

/-- Layerwise CoLA / RAC-LoRA chained network update for an `L`-layer network. -/
noncomputable def colaNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ)
    (A : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ) : LayerWeights L d :=
  fun i ↦ colaLayerUpdate α (B i) (A i)
/-- Definitional unfolding of `colaNetworkUpdate`. -/
theorem colaNetworkUpdate_def {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ)
    (A : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ) :
    colaNetworkUpdate α B A = fun i ↦ colaLayerUpdate α (B i) (A i) := (rfl)
/-- Layerwise evaluation of `colaNetworkUpdate`. -/
@[simp] theorem colaNetworkUpdate_apply {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ)
    (B : ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ)
    (A : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ) (i : Fin L) :
    colaNetworkUpdate α B A i = colaLayerUpdate α (B i) (A i) := (rfl)

private lemma measurable_loraLayerUpdate {γ : Type*} [MeasurableSpace γ] {n m r : ℕ} (α : ℝ)
    {B : γ → Matrix (Fin n) (Fin r) ℝ} {A : γ → Matrix (Fin r) (Fin m) ℝ}
    (hB : Measurable B) (hA : Measurable A) :
    Measurable (fun x ↦ loraLayerUpdate α (B x) (A x)) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ by
    simp only [loraLayerUpdate_apply, Matrix.mul_apply]
    exact (Finset.measurable_sum Finset.univ fun _ _ ↦
      (Matrix.measurable_apply.comp hB).mul (Matrix.measurable_apply.comp hA)).const_mul _
private lemma measurable_loraNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ) :
    Measurable (fun p : (∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ) ×
        (∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ) ↦ loraNetworkUpdate α p.1 p.2) :=
  Measurable.of_eval fun i ↦ by
    simp_rw [loraNetworkUpdate_apply]; exact measurable_loraLayerUpdate α
      ((measurable_pi_apply i).comp measurable_fst) ((measurable_pi_apply i).comp measurable_snd)
private lemma measurable_claNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r : ℕ} (α : ℝ) :
    Measurable (claNetworkUpdate (d := d) (r := r) α) := Measurable.of_eval fun i ↦ by
  simp_rw [claNetworkUpdate_apply, claLayerUpdate_def]
  exact measurable_loraLayerUpdate α (measurable_pi_apply i) measurable_const
private lemma measurable_colaNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ) :
    Measurable (fun p : (∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ) ×
        (∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ) ↦
      colaNetworkUpdate α p.1 p.2) :=
  Measurable.of_eval fun i ↦ Matrix.measurable_iff.mpr fun _ _ ↦ by
    simp only [colaNetworkUpdate_def, colaLayerUpdate_def, Matrix.sum_apply]
    exact Finset.measurable_sum Finset.univ fun s _ ↦ Matrix.measurable_apply.comp
      (measurable_loraLayerUpdate α
        ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_fst))
        ((measurable_pi_apply s).comp ((measurable_pi_apply i).comp measurable_snd)))
private lemma measurable_c3laNetworkUpdate {L : ℕ} {d : Fin (L + 1) → ℕ} {r k : ℕ} (α : ℝ) :
    Measurable (c3laNetworkUpdate (d := d) (r := r) (k := k) α) :=
  Measurable.of_eval fun i ↦ Matrix.measurable_iff.mpr fun _ _ ↦ by
    simp only [c3laNetworkUpdate_def, c3laLayerUpdate_def, Matrix.sum_apply]
    exact Finset.measurable_sum Finset.univ fun s _ ↦ Matrix.measurable_apply.comp
      (measurable_loraLayerUpdate α ((measurable_pi_apply s).comp (measurable_pi_apply i))
        measurable_const)

private lemma loraLayerUpdate_rank_le {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ)
    (A : Matrix (Fin r) (Fin m) ℝ) : (loraLayerUpdate α B A).rank ≤ r := by
  rw [loraLayerUpdate_def]; by_cases hc : α / (r : ℝ) = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_iff_ne_zero.mpr hc)]
    exact (Matrix.rank_mul_le_left B A).trans (Matrix.rank_le_width B)

private lemma singleLayer_card_le {L r q : ℕ} (d : Fin (L + 1) → ℕ) {Q : Finset ℝ}
    (hQ_card : Q.card ≤ 2 ^ q) : (quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q).card ≤
      2 ^ (q * (r * ∑ i : Fin L, d i.succ)) := by
  rw [quantizedLayerSet_card, show (∑ i : Fin L, d i.succ * r) = r * ∑ i : Fin L, d i.succ from
    (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)]
  exact (Nat.pow_le_pow_left hQ_card _).trans_eq (pow_mul 2 q _).symm
private lemma loraPair_card_le {L r q : ℕ} (d : Fin (L + 1) → ℕ) {Q : Finset ℝ}
    (hQ_card : Q.card ≤ 2 ^ q) : (quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q ×ˢ
        quantizedLayerSet (fun _ ↦ r) (fun i ↦ d i.castSucc) Q).card ≤
      2 ^ (q * (r * ∑ i : Fin L, (d i.castSucc + d i.succ))) := by
  rw [Finset.card_product, quantizedLayerSet_card, quantizedLayerSet_card, ← pow_add,
    show (∑ i : Fin L, d i.succ * r) + (∑ i : Fin L, r * d i.castSucc) =
        r * ∑ i : Fin L, (d i.castSucc + d i.succ) from (by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)]
  exact (Nat.pow_le_pow_left hQ_card _).trans_eq (pow_mul 2 q _).symm
private lemma chainedLayer_card_le {L r k q : ℕ} (d : Fin (L + 1) → ℕ) {Q : Finset ℝ}
    (hQ_card : Q.card ≤ 2 ^ q) :
    (quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q).card ≤
      2 ^ (q * (r * k * ∑ i : Fin L, d i.succ)) := by
  rw [quantizedChainedLayerSet_card, show k * ∑ i : Fin L, d i.succ * r =
      r * k * ∑ i : Fin L, d i.succ from
    (by simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)]
  exact (Nat.pow_le_pow_left hQ_card _).trans_eq (pow_mul 2 q _).symm
private lemma chainedPair_card_le {L r k q : ℕ} (d : Fin (L + 1) → ℕ) {Q : Finset ℝ}
    (hQ_card : Q.card ≤ 2 ^ q) :
    (quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q ×ˢ
        quantizedChainedLayerSet k (fun _ ↦ r) (fun i ↦ d i.castSucc) Q).card ≤
      2 ^ (q * (r * k * ∑ i : Fin L, (d i.castSucc + d i.succ))) := by
  rw [Finset.card_product, quantizedChainedLayerSet_card, quantizedChainedLayerSet_card,
    ← pow_add, show k * ∑ i : Fin L, d i.succ * r + k * ∑ i : Fin L, r * d i.castSucc =
        r * k * ∑ i : Fin L, (d i.castSucc + d i.succ) from (by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)]
  exact (Nat.pow_le_pow_left hQ_card _).trans_eq (pow_mul 2 q _).symm

private lemma genBound_of_mapped_finset {Ω Θ₀ 𝒳 𝒴 : Type*} {L q p n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Θ₀] [MeasurableSingletonClass Θ₀] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν] (T : Θ₀ → LayerWeights L d) {X : Ω → Θ₀}
    {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴}
    (hX : AEMeasurable X P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (S : Finset Θ₀) (hS : S.Nonempty) (hsupp : ∀ᵐ ω ∂P, X ω ∈ (S : Set Θ₀))
    (hcard : S.card ≤ 2 ^ (q * p)) {rhs : ℝ}
    (hrhs : 2 * (σ2 : ℝ) * (((q * p : ℕ) : ℝ) * Real.log 2) / n = rhs) :
    |∫ ω, generalizationError ℓ (model (T (X ω))) ν (N ω) ∂P| ≤ Real.sqrt rhs := by
  rw [← hrhs]
  exact information_gen_bound_of_card hn hX hN h_iid ((isModelLossSubgaussian_iff _ _ _ _).mpr
    fun x ↦ (isModelLossSubgaussian_iff _ _ _ _).mp hSubG _) S hS hsupp hcard

/-! #### 4.2 LoRA, LoRA+, and Asymmetric LoRA Bounds (`\S 6.4.1(a)`, Table 1) -/

/-- Mutual-information bound for `q`-bit quantized **LoRA** and **LoRA+**
(`p = r \sum_i (m_i + n_i)`). -/
theorem lora_mutualInfoRV_le {Ω β : Type*} {L r q : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ}
    {A : Ω → ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hA : AEMeasurable A P) (hN : AEMeasurable N P) (Q : Finset ℝ)
    (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q)
    (hsuppA : ∀ᵐ ω ∂P, A ω ∈ quantizedLayerSet (fun _ ↦ r) (fun i ↦ d i.castSucc) Q) :
    mutualInfoRV (fun ω ↦ loraNetworkUpdate α (B ω) (A ω)) N P ≤ ENNReal.ofReal
      (((q * (r * ∑ i : Fin L, (d i.castSucc + d i.succ)) : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_map_le (hB.prodMk hA) hN (measurable_loraNetworkUpdate α)).trans
    (mutualInfoRV_le_mul_log_two _
      ((quantizedLayerSet_nonempty _ _ hQ_ne).product (quantizedLayerSet_nonempty _ _ hQ_ne))
      ((hsuppB.and hsuppA).mono fun _ h ↦ Finset.mem_product.mpr h) (loraPair_card_le d hQ_card))
/-- Generalization error bound for `q`-bit quantized **LoRA** and **LoRA+**
(`Sections/6-Appendix.tex:1378`, Table 1). -/
theorem lora_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    {α : ℝ} {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ}
    {A : Ω → ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ} {N : Ω → Fin n → 𝒳 × 𝒴}
    {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴} (hB : AEMeasurable B P)
    (hA : AEMeasurable A P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (Q : Finset ℝ) (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q)
    (hsuppA : ∀ᵐ ω ∂P, A ω ∈ quantizedLayerSet (fun _ ↦ r) (fun i ↦ d i.castSucc) Q) :
    |∫ ω, generalizationError ℓ (model (loraNetworkUpdate α (B ω) (A ω))) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * Real.log 2 *
        ((∑ i : Fin L, (d i.castSucc + d i.succ) : ℕ) : ℝ) / n) := by
  refine genBound_of_mapped_finset hn (fun p ↦ loraNetworkUpdate α p.1 p.2) (hB.prodMk hA) hN
    h_iid hSubG _ ((quantizedLayerSet_nonempty _ _ hQ_ne).product
      (quantizedLayerSet_nonempty _ _ hQ_ne))
    ((hsuppB.and hsuppA).mono fun _ h ↦ Finset.mem_product.mpr h) (loraPair_card_le d hQ_card) ?_
  push_cast; ring

/-- Mutual-information bound for `q`-bit quantized **Asymmetric LoRA** (and the `\gamma_A = 0`
frozen-`A` reduction of **LoRA+**, `Sections/6-Appendix.tex:1378`). -/
theorem asymLora_mutualInfoRV_le {Ω β : Type*} {L r q : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ}
    (A₀ : ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ) {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    mutualInfoRV (fun ω ↦ loraNetworkUpdate α (B ω) A₀) N P ≤
      ENNReal.ofReal (((q * (r * ∑ i : Fin L, d i.succ) : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_map_le hB hN ((measurable_loraNetworkUpdate α).comp
      (measurable_id.prodMk measurable_const))).trans (mutualInfoRV_le_mul_log_two _
    (quantizedLayerSet_nonempty _ _ hQ_ne) hsuppB (singleLayer_card_le d hQ_card))
/-- Generalization error bound for `q`-bit quantized **Asymmetric LoRA** and the `\gamma_A = 0`
frozen-`A` limit of **LoRA+** (`Sections/6-Appendix.tex:1378`, Table 1). -/
theorem asymLora_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    {α : ℝ} {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ}
    (A₀ : ∀ i : Fin L, Matrix (Fin r) (Fin (d i.castSucc)) ℝ) {N : Ω → Fin n → 𝒳 × 𝒴}
    {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴} (hB : AEMeasurable B P)
    (hN : AEMeasurable N P) (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν)
    (hSubG : IsModelLossSubgaussian σ2 ℓ model ν) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    |∫ ω, generalizationError ℓ (model (loraNetworkUpdate α (B ω) A₀)) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * Real.log 2 *
        ((∑ i : Fin L, d i.succ : ℕ) : ℝ) / n) := by
  refine genBound_of_mapped_finset hn (fun B₀ ↦ loraNetworkUpdate α B₀ A₀) hB hN h_iid hSubG _
    (quantizedLayerSet_nonempty _ _ hQ_ne) hsuppB (singleLayer_card_le d hQ_card) ?_
  push_cast; ring

/-! #### 4.3 cLA Structural Injectivity, Exact DPI, and Bounds (`\S 6.4.1(b)`) -/

/-- Entrywise evaluation of `claLayerUpdate` (`(\alpha/r)[B \mid 0]`). -/
theorem claLayerUpdate_apply {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ) (u : Fin n)
    (j : Fin m) : claLayerUpdate α B u j =
      if h : (j : ℕ) < r then (α / (r : ℝ)) * B u ⟨j.1, h⟩ else 0 := by
  rw [claLayerUpdate_def, loraLayerUpdate_apply, Matrix.mul_apply]; simp_rw [claMaskMatrix_apply]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp
    · intro t _ ht; simp [show (j : ℕ) ≠ (t : ℕ) from fun h ↦ ht (Fin.ext h.symm)]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero (fun t _ ↦ by simp [show (j : ℕ) ≠ (t : ℕ) by omega]), mul_zero]

/-- Measurable left-inverse slicing the first `r` columns and scaling by `r / \alpha`. -/
noncomputable def claLeftInverse (α : ℝ) (r m : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Matrix (Fin n) (Fin r) ℝ :=
  Matrix.of fun u t ↦ if h : (t : ℕ) < m then ((r : ℝ) / α) * W u ⟨t.1, h⟩ else 0
/-- Entrywise evaluation of `claLeftInverse`. -/
@[simp] theorem claLeftInverse_apply (α : ℝ) (r m : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (u : Fin n) (t : Fin r) : claLeftInverse α r m W u t =
      if h : (t : ℕ) < m then ((r : ℝ) / α) * W u ⟨t.1, h⟩ else 0 := (rfl)

private lemma measurable_claLeftInverse (α : ℝ) (r m n : ℕ) :
    Measurable (claLeftInverse (n := n) α r m) :=
  Matrix.measurable_iff.mpr fun _ t ↦ by
    by_cases h : (t : ℕ) < m
    · simp only [claLeftInverse_apply, h, ↓reduceDIte]
      exact Matrix.measurable_apply.const_mul _
    · simp only [claLeftInverse_apply, h, ↓reduceDIte]; exact measurable_const

/-- `claLeftInverse` is a left inverse to `claLayerUpdate` when `\alpha \ne 0`, `0 < r`,
and `r \le m`. -/
theorem claLayerUpdate_leftInverse {n m r : ℕ} {α : ℝ} (hα : α ≠ 0) (hr : 0 < r) (hrm : r ≤ m)
    (B : Matrix (Fin n) (Fin r) ℝ) : claLeftInverse α r m (claLayerUpdate α B) = B := by
  ext u t; have htm : (t : ℕ) < m := lt_of_lt_of_le t.2 hrm
  simp only [claLeftInverse_apply, claLayerUpdate_apply,
    dite_eq_left_of_eq_true (eq_true htm), dite_eq_left_of_eq_true (eq_true t.2)]
  field_simp [hα, Nat.cast_ne_zero.mpr hr.ne']
/-- Injectivity of `B \mapsto (\alpha/r) B [I_r \mid 0]` when `\alpha \ne 0`, `0 < r`,
and `r \le m`. -/
theorem claLayerUpdate_injective {n m r : ℕ} {α : ℝ} (hα : α ≠ 0) (hr : 0 < r) (hrm : r ≤ m) :
    Function.Injective (claLayerUpdate (n := n) (m := m) (r := r) α) :=
  Function.LeftInverse.injective (claLayerUpdate_leftInverse hα hr hrm)
/-- Rank bound `rank(claLayerUpdate α B) \le r`. -/
theorem claLayerUpdate_rank_le {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    (claLayerUpdate (m := m) α B).rank ≤ r := by
  rw [claLayerUpdate_def]; exact loraLayerUpdate_rank_le α B (claMaskMatrix r m)

/-- Exact mutual-information preservation for **cLA** (`Sections/6-Appendix.tex:1380`). -/
theorem cla_mutualInfoRV_eq {Ω β : Type*} {L r : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (hrm : ∀ i : Fin L, r ≤ d i.castSucc)
    {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) :
    mutualInfoRV (fun ω ↦ claNetworkUpdate α (B ω)) N P = mutualInfoRV B N P :=
  mutualInfoRV_leftInverse_eq hB hN (measurable_claNetworkUpdate α) (Measurable.of_eval fun i ↦
      (measurable_claLeftInverse α r (d i.castSucc) (d i.succ)).comp (measurable_pi_apply i))
    fun B₀ ↦ funext fun i ↦ claLayerUpdate_leftInverse hα hr (hrm i) (B₀ i)
/-- Mutual-information upper bound for `q`-bit quantized **cLA**
(`Sections/6-Appendix.tex:1380`). -/
theorem cla_mutualInfoRV_le {Ω β : Type*} {L r q : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    mutualInfoRV (fun ω ↦ claNetworkUpdate α (B ω)) N P ≤
      ENNReal.ofReal (((q * (r * ∑ i : Fin L, d i.succ) : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_map_le hB hN (measurable_claNetworkUpdate α)).trans (mutualInfoRV_le_mul_log_two _
    (quantizedLayerSet_nonempty _ _ hQ_ne) hsuppB (singleLayer_card_le d hQ_card))
/-- Generalization error bound for `q`-bit quantized **cLA**
(`Sections/6-Appendix.tex:1380`, Table 1). -/
theorem cla_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    {α : ℝ} {B : Ω → ∀ i : Fin L, Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → Fin n → 𝒳 × 𝒴}
    {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴} (hB : AEMeasurable B P)
    (hN : AEMeasurable N P) (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν)
    (hSubG : IsModelLossSubgaussian σ2 ℓ model ν) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedLayerSet (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    |∫ ω, generalizationError ℓ (model (claNetworkUpdate α (B ω))) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * Real.log 2 *
        ((∑ i : Fin L, d i.succ : ℕ) : ℝ) / n) := by
  refine genBound_of_mapped_finset hn (claNetworkUpdate α) hB hN h_iid hSubG _
    (quantizedLayerSet_nonempty _ _ hQ_ne) hsuppB (singleLayer_card_le d hQ_card) ?_
  push_cast; ring

/-! #### 4.4 $c^3$LA Block Concatenation, Rank, Exact DPI, and Bounds (`\S 6.4.1(c)`) -/

/-- Block concatenation `[B^0 \mid B^1 \mid \cdots \mid B^{k-1} \mid 0]` (`\S 6.4.1(c)`): for
`0 < r` and `k * r \le m`, `c3laLayerUpdate α B` equals `(α/r) * [B^0 | ... | B^{k-1} | 0]`. -/
theorem c3laLayerUpdate_apply_lt {n m r k : ℕ} (hr : 0 < r) (_hkr : k * r ≤ m) (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) (u : Fin n) (j : Fin m) (hj : (j : ℕ) < k * r) :
    c3laLayerUpdate α B u j = (α / (r : ℝ)) *
      B ⟨j.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr hj⟩ u ⟨j.1 % r, Nat.mod_lt _ hr⟩ := by
  rw [c3laLayerUpdate_def, Matrix.sum_apply]
  let s₀ : Fin k := ⟨j.1 / r, (Nat.div_lt_iff_lt_mul hr).mpr hj⟩
  let t₀ : Fin r := ⟨j.1 % r, Nat.mod_lt _ hr⟩
  have hdiv : s₀.1 * r + t₀.1 = j.1 := by
    dsimp [s₀, t₀]; simpa [mul_comm] using Nat.div_add_mod j.1 r
  rw [Finset.sum_eq_single s₀ (fun s _ hs ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h),
    loraLayerUpdate_apply, Matrix.mul_apply, Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  · simp_rw [c3laMaskMatrix_apply]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdiv.symm h), mul_one]
  · simp [c3laMaskMatrix_apply,
      show (j : ℕ) ≠ s₀.1 * r + t.1 from fun h ↦ ht (Fin.ext (by omega))]
  · rw [loraLayerUpdate_apply, Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]; intro t _
    have hne : (j : ℕ) ≠ s.1 * r + t.1 := fun heq ↦ hs (Fin.ext (by
      have h1 : (s.1 * r + t.1) / r = s.1 := by
        rw [add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt t.2, zero_add]
      exact (heq ▸ h1).symm))
    simp [c3laMaskMatrix_apply, hne]
/-- Outside the first `k * r` columns, `c3laLayerUpdate` vanishes identically. -/
theorem c3laLayerUpdate_apply_ge {n m r k : ℕ} (α : ℝ) (B : Fin k → Matrix (Fin n) (Fin r) ℝ)
    (u : Fin n) (j : Fin m) (hj : k * r ≤ (j : ℕ)) : c3laLayerUpdate α B u j = 0 := by
  rw [c3laLayerUpdate_def, Matrix.sum_apply, Finset.sum_eq_zero]; intro s _
  rw [loraLayerUpdate_apply, Matrix.mul_apply, Finset.sum_eq_zero, mul_zero]; intro t _
  have hlt : s.1 * r + t.1 < k * r := (Nat.add_lt_add_left t.2 _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r s.2)
  simp [show (j : ℕ) ≠ s.1 * r + t.1 by omega]

/-- Measurable left-inverse slicing the `k` blocks of `r` columns and scaling by `r / \alpha`. -/
noncomputable def c3laLeftInverse (α : ℝ) (r k m : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Fin k → Matrix (Fin n) (Fin r) ℝ :=
  fun s ↦ Matrix.of fun u t ↦
    if h : s.1 * r + t.1 < m then ((r : ℝ) / α) * W u ⟨s.1 * r + t.1, h⟩ else 0
/-- Entrywise evaluation of `c3laLeftInverse`. -/
@[simp] theorem c3laLeftInverse_apply (α : ℝ) (r k m : ℕ) {n : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (s : Fin k) (u : Fin n) (t : Fin r) : c3laLeftInverse α r k m W s u t =
      if h : s.1 * r + t.1 < m then ((r : ℝ) / α) * W u ⟨s.1 * r + t.1, h⟩ else 0 := (rfl)

private lemma measurable_c3laLeftInverse (α : ℝ) (r k m n : ℕ) :
    Measurable (c3laLeftInverse (n := n) α r k m) :=
  Measurable.of_eval fun s ↦ Matrix.measurable_iff.mpr fun _ t ↦ by
    by_cases h : s.1 * r + t.1 < m
    · simp only [c3laLeftInverse_apply, h, ↓reduceDIte]
      exact Matrix.measurable_apply.const_mul _
    · simp only [c3laLeftInverse_apply, h, ↓reduceDIte]; exact measurable_const

/-- `c3laLeftInverse` is a left inverse to `c3laLayerUpdate` when `\alpha \ne 0`, `0 < r`,
and `k * r \le m`. -/
theorem c3laLayerUpdate_leftInverse {n m r k : ℕ} {α : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (hkr : k * r ≤ m) (B : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    c3laLeftInverse α r k m (c3laLayerUpdate α B) = B := by
  ext s u t
  have hlt_kr : s.1 * r + t.1 < k * r := (Nat.add_lt_add_left t.2 _).trans_le
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r s.2)
  have hlt_m : s.1 * r + t.1 < m := lt_of_lt_of_le hlt_kr hkr
  simp only [c3laLeftInverse_apply, dite_eq_left_of_eq_true (eq_true hlt_m)]
  rw [c3laLayerUpdate_apply_lt hr hkr α B u ⟨s.1 * r + t.1, hlt_m⟩ hlt_kr,
    show (⟨(s.1 * r + t.1) / r, (Nat.div_lt_iff_lt_mul hr).mpr hlt_kr⟩ : Fin k) = s from
      Fin.ext (by simp [add_comm (s.1 * r) t.1, Nat.add_mul_div_right _ _ hr,
        Nat.div_eq_of_lt t.2]),
    show (⟨(s.1 * r + t.1) % r, Nat.mod_lt _ hr⟩ : Fin r) = t from
      Fin.ext (by simp [add_comm (s.1 * r) t.1, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt t.2])]
  field_simp [hα, Nat.cast_ne_zero.mpr hr.ne']
/-- Injectivity of `c3laLayerUpdate` when `\alpha \ne 0`, `0 < r`, and `k * r \le m`. -/
theorem c3laLayerUpdate_injective {n m r k : ℕ} {α : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (hkr : k * r ≤ m) :
    Function.Injective (c3laLayerUpdate (n := n) (m := m) (r := r) (k := k) α) :=
  Function.LeftInverse.injective (c3laLayerUpdate_leftInverse hα hr hkr)
/-- Rank bound `rank(c3laLayerUpdate α B) \le k * r` via `rank_sum_le`
(`Sections/6-Appendix.tex:1383`). -/
theorem c3laLayerUpdate_rank_le {n m r k : ℕ} (α : ℝ) (B : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    (c3laLayerUpdate (m := m) α B).rank ≤ k * r := by
  rw [c3laLayerUpdate_def]; exact (rank_sum_le _).trans ((Finset.sum_le_sum fun s _ ↦
    loraLayerUpdate_rank_le α (B s) (c3laMaskMatrix r m s.1)).trans_eq (by simp))

/-- Exact mutual-information preservation for **$c^3$LA** (`Sections/6-Appendix.tex:1383`). -/
theorem c3la_mutualInfoRV_eq {Ω β : Type*} {L r k : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (hkr : ∀ i : Fin L, k * r ≤ d i.castSucc)
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) :
    mutualInfoRV (fun ω ↦ c3laNetworkUpdate α (B ω)) N P = mutualInfoRV B N P :=
  mutualInfoRV_leftInverse_eq hB hN (measurable_c3laNetworkUpdate α) (Measurable.of_eval fun i ↦
      (measurable_c3laLeftInverse α r k (d i.castSucc) (d i.succ)).comp (measurable_pi_apply i))
    fun B₀ ↦ funext fun i ↦ c3laLayerUpdate_leftInverse hα hr (hkr i) (B₀ i)
/-- Mutual-information upper bound for `q`-bit quantized **$c^3$LA**
(`Sections/6-Appendix.tex:1384`). -/
theorem c3la_mutualInfoRV_le {Ω β : Type*} {L r k q : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    mutualInfoRV (fun ω ↦ c3laNetworkUpdate α (B ω)) N P ≤
      ENNReal.ofReal (((q * (r * k * ∑ i : Fin L, d i.succ) : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_map_le hB hN (measurable_c3laNetworkUpdate α)).trans
    (mutualInfoRV_le_mul_log_two _ (quantizedChainedLayerSet_nonempty k _ _ hQ_ne) hsuppB
      (chainedLayer_card_le d hQ_card))
/-- Generalization error bound for `q`-bit quantized **$c^3$LA**
(`Sections/6-Appendix.tex:1384`, Table 1). -/
theorem c3la_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r k q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    {α : ℝ} {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ}
    {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (Q : Finset ℝ) (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    |∫ ω, generalizationError ℓ (model (c3laNetworkUpdate α (B ω))) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * (k : ℝ) * Real.log 2 *
        ((∑ i : Fin L, d i.succ : ℕ) : ℝ) / n) := by
  refine genBound_of_mapped_finset hn (c3laNetworkUpdate α) hB hN h_iid hSubG _
    (quantizedChainedLayerSet_nonempty k _ _ hQ_ne) hsuppB (chainedLayer_card_le d hQ_card) ?_
  push_cast; ring

/-! #### 4.5 CoLA Rank and Bounds (`\S 6.4.1(d)`) -/

/-- Rank bound `rank(colaLayerUpdate α B A) \le k * r` (`Sections/6-Appendix.tex:1386`). -/
theorem colaLayerUpdate_rank_le {n m r k : ℕ} (α : ℝ) (B : Fin k → Matrix (Fin n) (Fin r) ℝ)
    (A : Fin k → Matrix (Fin r) (Fin m) ℝ) : (colaLayerUpdate α B A).rank ≤ k * r := by
  rw [colaLayerUpdate_def]; exact (rank_sum_le _).trans ((Finset.sum_le_sum fun s _ ↦
    loraLayerUpdate_rank_le α (B s) (A s)).trans_eq (by simp))

/-- Mutual-information bound for `q`-bit quantized **CoLA** (`Sections/6-Appendix.tex:1386`). -/
theorem cola_mutualInfoRV_le {Ω β : Type*} {L r k q : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ}
    {A : Ω → ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hA : AEMeasurable A P) (hN : AEMeasurable N P) (Q : Finset ℝ)
    (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q)
    (hsuppA : ∀ᵐ ω ∂P, A ω ∈ quantizedChainedLayerSet k (fun _ ↦ r) (fun i ↦ d i.castSucc) Q) :
    mutualInfoRV (fun ω ↦ colaNetworkUpdate α (B ω) (A ω)) N P ≤ ENNReal.ofReal
      (((q * (r * k * ∑ i : Fin L, (d i.castSucc + d i.succ)) : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_map_le (hB.prodMk hA) hN (measurable_colaNetworkUpdate α)).trans
    (mutualInfoRV_le_mul_log_two _
      ((quantizedChainedLayerSet_nonempty k _ _ hQ_ne).product
        (quantizedChainedLayerSet_nonempty k _ _ hQ_ne))
      ((hsuppB.and hsuppA).mono fun _ h ↦ Finset.mem_product.mpr h)
      (chainedPair_card_le d hQ_card))
/-- Generalization error bound for `q`-bit quantized **CoLA**
(`Sections/6-Appendix.tex:1386`, Table 1). -/
theorem cola_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r k q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    {α : ℝ} {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ}
    {A : Ω → ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ}
    {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴}
    (hB : AEMeasurable B P) (hA : AEMeasurable A P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (Q : Finset ℝ) (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q)
    (hsuppA : ∀ᵐ ω ∂P, A ω ∈ quantizedChainedLayerSet k (fun _ ↦ r) (fun i ↦ d i.castSucc) Q) :
    |∫ ω, generalizationError ℓ (model (colaNetworkUpdate α (B ω) (A ω))) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * (k : ℝ) * Real.log 2 *
        ((∑ i : Fin L, (d i.castSucc + d i.succ) : ℕ) : ℝ) / n) := by
  refine genBound_of_mapped_finset hn (fun p ↦ colaNetworkUpdate α p.1 p.2) (hB.prodMk hA) hN
    h_iid hSubG _ ((quantizedChainedLayerSet_nonempty k _ _ hQ_ne).product
      (quantizedChainedLayerSet_nonempty k _ _ hQ_ne))
    ((hsuppB.and hsuppA).mono fun _ h ↦ Finset.mem_product.mpr h)
    (chainedPair_card_le d hQ_card) ?_
  push_cast; ring

/-! #### 4.6 RAC-LoRA Stacked Matrices, Exact DPI, and Bounds (`\S 6.4.1(e)`) -/

/-- Horizontal block concatenation `[B^0 \mid \cdots \mid B^{k-1}]` in
`Matrix (Fin n) (Fin k × Fin r) ℝ`. -/
def racStackB {n r k : ℕ} (B : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    Matrix (Fin n) (Fin k × Fin r) ℝ := Matrix.of fun u p ↦ B p.1 u p.2
/-- Entrywise evaluation of `racStackB`. -/
@[simp] theorem racStackB_apply {n r k : ℕ} (B : Fin k → Matrix (Fin n) (Fin r) ℝ) (u : Fin n)
    (p : Fin k × Fin r) : racStackB B u p = B p.1 u p.2 := (rfl)

/-- Vertical block concatenation `[Q^0; \cdots; Q^{k-1}]` (`[Q^1 | \cdots | Q^k]^T` in
`\S 6.4.1(e)`). -/
def racStackQ {r m k : ℕ} (Q : Fin k → Matrix (Fin r) (Fin m) ℝ) :
    Matrix (Fin k × Fin r) (Fin m) ℝ := Matrix.of fun p j ↦ Q p.1 p.2 j
/-- Entrywise evaluation of `racStackQ`. -/
@[simp] theorem racStackQ_apply {r m k : ℕ} (Q : Fin k → Matrix (Fin r) (Fin m) ℝ)
    (p : Fin k × Fin r) (j : Fin m) : racStackQ Q p j = Q p.1 p.2 j := (rfl)

/-- Stacked factorization
`\sum_{s=0}^{k-1} (\alpha / r) B^s Q^s = (\alpha / r) B_{\mathrm{stack}} Q_{\mathrm{stack}}`. -/
theorem colaLayerUpdate_eq_smul_racStack {n m r k : ℕ} (α : ℝ)
    (B : Fin k → Matrix (Fin n) (Fin r) ℝ) (Q : Fin k → Matrix (Fin r) (Fin m) ℝ) :
    colaLayerUpdate α B Q = (α / (r : ℝ)) • (racStackB B * racStackQ Q) := by
  ext u j
  rw [colaLayerUpdate_def, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
    Fintype.sum_prod_type]
  simp only [loraLayerUpdate_apply, Matrix.mul_apply, ← Finset.mul_sum, racStackB_apply,
    racStackQ_apply]

/-- Measurable left inverse to `B \mapsto colaLayerUpdate α B Q` given a right inverse `R` to
`racStackQ Q`. -/
noncomputable def racLeftInverse {n m k : ℕ} (α : ℝ) (r : ℕ)
    (R : Matrix (Fin m) (Fin k × Fin r) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) :
    Fin k → Matrix (Fin n) (Fin r) ℝ :=
  fun s ↦ Matrix.of fun u t ↦ ((r : ℝ) / α) * (W * R) u (s, t)
/-- Entrywise evaluation of `racLeftInverse`. -/
@[simp] theorem racLeftInverse_apply {n m k : ℕ} (α : ℝ) (r : ℕ)
    (R : Matrix (Fin m) (Fin k × Fin r) ℝ) (W : Matrix (Fin n) (Fin m) ℝ) (s : Fin k)
    (u : Fin n) (t : Fin r) :
    racLeftInverse α r R W s u t = ((r : ℝ) / α) * (W * R) u (s, t) := (rfl)

private lemma measurable_racLeftInverse {n m r k : ℕ} (α : ℝ)
    (R : Matrix (Fin m) (Fin k × Fin r) ℝ) : Measurable (racLeftInverse (n := n) α r R) :=
  Measurable.of_eval fun _ ↦ Matrix.measurable_iff.mpr fun _ _ ↦ by
    simp only [racLeftInverse_apply, Matrix.mul_apply]
    exact (Finset.measurable_sum Finset.univ
      fun _ _ ↦ Matrix.measurable_apply.mul_const _).const_mul _

/-- `racLeftInverse` recovers `B` whenever `\alpha \ne 0`, `0 < r`, and `racStackQ Q * R = 1`. -/
theorem racLayerUpdate_leftInverse {n m r k : ℕ} {α : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (Q : Fin k → Matrix (Fin r) (Fin m) ℝ) (R : Matrix (Fin m) (Fin k × Fin r) ℝ)
    (hQR : racStackQ Q * R = 1) (B : Fin k → Matrix (Fin n) (Fin r) ℝ) :
    racLeftInverse α r R (colaLayerUpdate α B Q) = B := by
  ext s u t; rw [racLeftInverse_apply, colaLayerUpdate_eq_smul_racStack, Matrix.smul_mul,
    Matrix.mul_assoc, hQR, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul, racStackB_apply]
  field_simp [hα, Nat.cast_ne_zero.mpr hr.ne']

/-- Exact mutual-information preservation for **RAC-LoRA** when each stacked `Q` admits a right
inverse (`Sections/6-Appendix.tex:1388`, e.g., `racStackQ (Q i) * (racStackQ (Q i))ᵀ = 1`). -/
theorem rac_mutualInfoRV_eq_of_rightInverse {Ω β : Type*} {L r k : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (hα : α ≠ 0) (hr : 0 < r) (Q : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ)
    (R : ∀ i : Fin L, Matrix (Fin (d i.castSucc)) (Fin k × Fin r) ℝ)
    (hQR : ∀ i : Fin L, racStackQ (Q i) * R i = 1)
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) :
    mutualInfoRV (fun ω ↦ colaNetworkUpdate α (B ω) Q) N P = mutualInfoRV B N P :=
  mutualInfoRV_leftInverse_eq hB hN
    ((measurable_colaNetworkUpdate α).comp (measurable_id.prodMk measurable_const))
    (Measurable.of_eval fun i ↦ (measurable_racLeftInverse α (R i)).comp (measurable_pi_apply i))
    fun B₀ ↦ funext fun i ↦ racLayerUpdate_leftInverse hα hr (Q i) (R i) (hQR i) (B₀ i)
/-- Exact mutual-information preservation for **RAC-LoRA** when `Q_stack` has orthonormal rows
(`Q_stack * Q_stackᵀ = 1`). -/
theorem rac_mutualInfoRV_eq {Ω β : Type*} {L r k : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} (hα : α ≠ 0) (hr : 0 < r)
    (Q : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ)
    (hQ_orth : ∀ i : Fin L, racStackQ (Q i) * (racStackQ (Q i))ᵀ = 1)
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) :
    mutualInfoRV (fun ω ↦ colaNetworkUpdate α (B ω) Q) N P = mutualInfoRV B N P :=
  rac_mutualInfoRV_eq_of_rightInverse hα hr Q (fun i ↦ (racStackQ (Q i))ᵀ) hQ_orth hB hN
/-- One-sided DPI mutual-information bound for `q`-bit quantized **RAC-LoRA** with arbitrary
frozen `Q` (`Sections/6-Appendix.tex:1388-1391`). -/
theorem rac_mutualInfoRV_le {Ω β : Type*} {L r k q : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ}
    (Q_frozen : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ)
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → β}
    (hB : AEMeasurable B P) (hN : AEMeasurable N P) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    mutualInfoRV (fun ω ↦ colaNetworkUpdate α (B ω) Q_frozen) N P ≤
      ENNReal.ofReal (((q * (r * k * ∑ i : Fin L, d i.succ) : ℕ) : ℝ) * Real.log 2) :=
  (mutualInfoRV_map_le hB hN ((measurable_colaNetworkUpdate α).comp
      (measurable_id.prodMk measurable_const))).trans (mutualInfoRV_le_mul_log_two _
    (quantizedChainedLayerSet_nonempty k _ _ hQ_ne) hsuppB (chainedLayer_card_le d hQ_card))
/-- Generalization error bound for `q`-bit quantized **RAC-LoRA**
(`Sections/6-Appendix.tex:1392`, Table 1). -/
theorem rac_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r k q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    {α : ℝ} (Q_frozen : ∀ i : Fin L, Fin k → Matrix (Fin r) (Fin (d i.castSucc)) ℝ)
    {B : Ω → ∀ i : Fin L, Fin k → Matrix (Fin (d i.succ)) (Fin r) ℝ} {N : Ω → Fin n → 𝒳 × 𝒴}
    {ℓ : 𝒴 → 𝒴 → ℝ} {model : LayerWeights L d → 𝒳 → 𝒴} (hB : AEMeasurable B P)
    (hN : AEMeasurable N P) (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν)
    (hSubG : IsModelLossSubgaussian σ2 ℓ model ν) (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q)
    (hsuppB : ∀ᵐ ω ∂P, B ω ∈ quantizedChainedLayerSet k (fun i ↦ d i.succ) (fun _ ↦ r) Q) :
    |∫ ω, generalizationError ℓ (model (colaNetworkUpdate α (B ω) Q_frozen)) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * (k : ℝ) * Real.log 2 *
        ((∑ i : Fin L, d i.succ : ℕ) : ℝ) / n) := by
  refine genBound_of_mapped_finset hn (fun B₀ ↦ colaNetworkUpdate α B₀ Q_frozen) hB hN h_iid hSubG
    _ (quantizedChainedLayerSet_nonempty k _ _ hQ_ne) hsuppB (chainedLayer_card_le d hQ_card) ?_
  push_cast; ring

/-! #### 4.7 PaCA Support Bounds, Prefix Equivalence, Additive Wrapper, and Counterexample -/

/-- `Finset` of `q`-bit quantized PaCA layer-weight updates restricted to masked columns
`cols i`. -/
def quantizedPacaSet {L : ℕ} (d : Fin (L + 1) → ℕ)
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) (Q : Finset ℝ) :
    Finset (LayerWeights L d) :=
  Fintype.piFinset fun i : Fin L ↦ quantizedMaskedColsMatrixSet (cols i) Q
/-- Definitional unfolding of `quantizedPacaSet`. -/
theorem quantizedPacaSet_def {L : ℕ} (d : Fin (L + 1) → ℕ)
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) (Q : Finset ℝ) : quantizedPacaSet d cols Q =
      Fintype.piFinset fun i : Fin L ↦ quantizedMaskedColsMatrixSet (cols i) Q := (rfl)
/-- Membership criterion for `quantizedPacaSet`. -/
@[simp] theorem mem_quantizedPacaSet {L : ℕ} {d : Fin (L + 1) → ℕ}
    {cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))} {Q : Finset ℝ} {W : LayerWeights L d} :
    W ∈ quantizedPacaSet d cols Q ↔ ∀ i, W i ∈ quantizedMaskedColsMatrixSet (cols i) Q := by
  simp [quantizedPacaSet, Fintype.mem_piFinset]
/-- Exact cardinality of `quantizedPacaSet`. -/
theorem quantizedPacaSet_card {L : ℕ} (d : Fin (L + 1) → ℕ)
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) (Q : Finset ℝ) :
    (quantizedPacaSet d cols Q).card = Q.card ^ (∑ i : Fin L, (cols i).card * d i.succ) := by
  simp only [quantizedPacaSet, Fintype.card_piFinset, quantizedMaskedColsMatrixSet_card,
    Finset.prod_pow_eq_pow_sum]
/-- Nonemptiness of `quantizedPacaSet` when `Q` is nonempty. -/
theorem quantizedPacaSet_nonempty {L : ℕ} (d : Fin (L + 1) → ℕ)
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) {Q : Finset ℝ} (hQ : Q.Nonempty) :
    (quantizedPacaSet d cols Q).Nonempty :=
  ⟨fun i ↦ (quantizedMaskedColsMatrixSet_nonempty (cols i) hQ).choose, mem_quantizedPacaSet.mpr
    fun i ↦ (quantizedMaskedColsMatrixSet_nonempty (cols i) hQ).choose_spec⟩

private lemma pacaSet_card_le {L r q : ℕ} {d : Fin (L + 1) → ℕ}
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) (hcols : ∀ i, (cols i).card ≤ r)
    {Q : Finset ℝ} (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q) :
    (quantizedPacaSet d cols Q).card ≤ 2 ^ (q * (r * ∑ i : Fin L, d i.succ)) := by
  rw [quantizedPacaSet_card]
  have hsum : ∑ i : Fin L, (cols i).card * d i.succ ≤ r * ∑ i : Fin L, d i.succ :=
    (Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hcols i)).trans_eq
      (by rw [Finset.mul_sum])
  exact (Nat.pow_le_pow_right hQ_ne.card_pos hsum).trans
    ((Nat.pow_le_pow_left hQ_card _).trans_eq (pow_mul 2 q _).symm)

/-- Subset-column mask invariance: `A * Matrix.rowBlockProj (Fin m) cols = A` iff `A` vanishes
outside `cols`. -/
theorem mul_rowBlockProj_eq_self_iff {n m : ℕ} (cols : Finset (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ) :
    A * Matrix.rowBlockProj (Fin m) cols = A ↔ ∀ u j, j ∉ cols → A u j = 0 := by
  refine ⟨fun h u j hj ↦ ?_, fun h ↦ ?_⟩
  · have he := congrArg (fun M ↦ M u j) h
    rw [Matrix.mul_apply] at he; simp_rw [Matrix.rowBlockProj_apply] at he
    rw [Finset.sum_eq_zero fun k _ ↦ by
      split_ifs with hkj hk
      · exact absurd (hkj ▸ hk) hj
      all_goals simp] at he
    exact he.symm
  · ext u j; rw [Matrix.mul_apply]; simp_rw [Matrix.rowBlockProj_apply]
    rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    by_cases hj : j ∈ cols <;> simp [hj, h u j]

/-- First `r` column indices in `Fin m`. -/
def prefixCols (r m : ℕ) : Finset (Fin m) := Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < r
/-- Membership criterion for `prefixCols`. -/
@[simp] theorem mem_prefixCols {r m : ℕ} {j : Fin m} : j ∈ prefixCols r m ↔ (j : ℕ) < r := by
  simp [prefixCols]
/-- Cardinality of `prefixCols r m` is `r` when `r ≤ m`. -/
theorem prefixCols_card {r m : ℕ} (hrm : r ≤ m) : (prefixCols r m).card = r := by
  simpa using Finset.card_nbij (fun j : Fin m ↦ (j : ℕ)) (s := prefixCols r m)
    (t := Finset.range r) (fun _ hj ↦ Finset.mem_range.mpr (mem_prefixCols.mp hj))
    (fun _ _ _ _ h ↦ Fin.ext h) fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hrm⟩,
      mem_prefixCols.mpr (Finset.mem_range.mp hk), rfl⟩

/-- PaCA--cLA equivalence (`Sections/6-Appendix.tex:1396`): `claLayerUpdate` is invariant under
right-multiplication by `prefixColumnMask r m`. -/
theorem claLayerUpdate_mul_prefixColumnMask {n m r : ℕ} (α : ℝ) (B : Matrix (Fin n) (Fin r) ℝ) :
    claLayerUpdate (m := m) α B * prefixColumnMask r m = claLayerUpdate α B := by
  ext u j; rw [Matrix.mul_apply]; simp_rw [prefixColumnMask_apply, claLayerUpdate_apply]
  rw [Finset.sum_eq_single j (fun _ _ hkj ↦ by simp [hkj])
    (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  by_cases hj : (j : ℕ) < r <;> simp [hj]

/-- With `\alpha = r > 0`, `claLayerUpdate r B` equals `B` on the first `r` columns and `0`
elsewhere, so it lies in the PaCA quantized masked set on `prefixCols r m`. -/
theorem claLayerUpdate_mem_quantizedMaskedCols {n m r : ℕ} (hr : 0 < r) (Q : Finset ℝ)
    {B : Matrix (Fin n) (Fin r) ℝ} (hB : B ∈ quantizedMatrixSet n r Q) :
    claLayerUpdate (m := m) (r : ℝ) B ∈ quantizedMaskedColsMatrixSet (prefixCols r m) Q := by
  rw [mem_quantizedMaskedColsMatrixSet]; intro u j; rw [claLayerUpdate_apply]
  simp only [mem_prefixCols]
  refine ⟨fun hj ↦ ?_, fun hj ↦ by rw [dite_eq_right_of_eq_false (eq_false hj)]⟩
  rw [dite_eq_left_of_eq_true (eq_true hj), div_self (Nat.cast_ne_zero.mpr hr.ne'), one_mul]
  exact mem_quantizedMatrixSet.mp hB u ⟨j.1, hj⟩

/-- Mutual-information bound for `q`-bit quantized **PaCA** (`Sections/6-Appendix.tex:1396`). -/
theorem paca_mutualInfoRV_le {Ω β : Type*} {L r q : ℕ} {d : Fin (L + 1) → ℕ} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) (hcols : ∀ i, (cols i).card ≤ r)
    {ΔW : Ω → LayerWeights L d} {N : Ω → β} (Q : Finset ℝ) (hQ_ne : Q.Nonempty)
    (hQ_card : Q.card ≤ 2 ^ q) (hsupp : ∀ᵐ ω ∂P, ΔW ω ∈ quantizedPacaSet d cols Q) :
    mutualInfoRV ΔW N P ≤
      ENNReal.ofReal (((q * (r * ∑ i : Fin L, d i.succ) : ℕ) : ℝ) * Real.log 2) :=
  mutualInfoRV_le_mul_log_two (N := N) (quantizedPacaSet d cols Q)
    (quantizedPacaSet_nonempty d cols hQ_ne) hsupp (pacaSet_card_le cols hcols hQ_ne hQ_card)

/-- Repaired generalization error bound for `q`-bit quantized **PaCA**
(`Sections/6-Appendix.tex:1396` with the missing square root restored, matching Table 1). -/
theorem paca_generalizationError_bound {Ω 𝒳 𝒴 : Type*} {L r q n : ℕ} {d : Fin (L + 1) → ℕ}
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] (hn : 0 < n) {σ2 : ℝ≥0}
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (𝒳 × 𝒴)} [IsProbabilityMeasure ν]
    (cols : ∀ i : Fin L, Finset (Fin (d i.castSucc))) (hcols : ∀ i, (cols i).card ≤ r)
    {ΔW : Ω → LayerWeights L d} {N : Ω → Fin n → 𝒳 × 𝒴} {ℓ : 𝒴 → 𝒴 → ℝ}
    {model : LayerWeights L d → 𝒳 → 𝒴} (hΔW : AEMeasurable ΔW P) (hN : AEMeasurable N P)
    (h_iid : P.map N = Measure.pi fun _ : Fin n ↦ ν) (hSubG : IsModelLossSubgaussian σ2 ℓ model ν)
    (Q : Finset ℝ) (hQ_ne : Q.Nonempty) (hQ_card : Q.card ≤ 2 ^ q)
    (hsupp : ∀ᵐ ω ∂P, ΔW ω ∈ quantizedPacaSet d cols Q) :
    |∫ ω, generalizationError ℓ (model (ΔW ω)) ν (N ω) ∂P| ≤
      Real.sqrt (2 * (r : ℝ) * (q : ℝ) * (σ2 : ℝ) * Real.log 2 *
        ((∑ i : Fin L, d i.succ : ℕ) : ℝ) / n) :=
  genBound_of_mapped_finset hn id hΔW hN h_iid hSubG (quantizedPacaSet d cols Q)
    (quantizedPacaSet_nonempty d cols hQ_ne) hsupp (pacaSet_card_le cols hcols hQ_ne hQ_card)
    (by push_cast; ring)

/-- **Additive `\Phi_{\mathbf{W}_0}` Table 1 wrapper**: given
`\mathcal{G}(\mathbf{W}_0 + \Delta\mathbf{W}) \le \mathcal{G}(\Delta\mathbf{W}) + \Phi` a.e.
and `|\mathbb{E}[\mathcal{G}(\Delta\mathbf{W})]| \le B`, we obtain
`\mathbb{E}[\mathcal{G}(\mathbf{W}_0 + \Delta\mathbf{W})] \le \mathbb{E}[\Phi] + B`. -/
theorem expected_generalizationError_add_le_of_pointwise {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} {P : Measure Ω} {ν : Measure (𝒳 × 𝒴)}
    {ℓ : 𝒴 → 𝒴 → ℝ} {model modelΔ : Ω → 𝒳 → 𝒴}
    {N : Ω → Fin n → 𝒳 × 𝒴} {Φ : Ω → ℝ} {B : ℝ}
    (h_pw : ∀ᵐ ω ∂P, generalizationError ℓ (model ω) ν (N ω) ≤
      generalizationError ℓ (modelΔ ω) ν (N ω) + Φ ω)
    (h_int_ft : Integrable (fun ω ↦ generalizationError ℓ (model ω) ν (N ω)) P)
    (h_int_Δ : Integrable (fun ω ↦ generalizationError ℓ (modelΔ ω) ν (N ω)) P)
    (h_int_Φ : Integrable Φ P)
    (h_bound : |∫ ω, generalizationError ℓ (modelΔ ω) ν (N ω) ∂P| ≤ B) :
    ∫ ω, generalizationError ℓ (model ω) ν (N ω) ∂P ≤ (∫ ω, Φ ω ∂P) + B := by
  have h1 := (integral_mono_ae h_int_ft (h_int_Δ.add h_int_Φ) h_pw).trans_eq
    (integral_add h_int_Δ h_int_Φ)
  linarith [le_abs_self (∫ ω, generalizationError ℓ (modelΔ ω) ν (N ω) ∂P)]

/-- Constant-`Φ₀` specialization of `expected_generalizationError_add_le_of_pointwise`. -/
theorem expected_generalizationError_add_le_of_const {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {n : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {ν : Measure (𝒳 × 𝒴)} {ℓ : 𝒴 → 𝒴 → ℝ} {model modelΔ : Ω → 𝒳 → 𝒴}
    {N : Ω → Fin n → 𝒳 × 𝒴} {Φ₀ B : ℝ}
    (h_pw : ∀ᵐ ω ∂P, generalizationError ℓ (model ω) ν (N ω) ≤
      generalizationError ℓ (modelΔ ω) ν (N ω) + Φ₀)
    (h_int_ft : Integrable (fun ω ↦ generalizationError ℓ (model ω) ν (N ω)) P)
    (h_int_Δ : Integrable (fun ω ↦ generalizationError ℓ (modelΔ ω) ν (N ω)) P)
    (h_bound : |∫ ω, generalizationError ℓ (modelΔ ω) ν (N ω) ∂P| ≤ B) :
    ∫ ω, generalizationError ℓ (model ω) ν (N ω) ∂P ≤ Φ₀ + B := by
  simpa using expected_generalizationError_add_le_of_pointwise h_pw h_int_ft h_int_Δ
    (integrable_const Φ₀) h_bound

/-- **Case-1 counterexample to missing square root in `Sections/6-Appendix.tex:1396`**:
on a 1-sample (`n = 1`), 1-layer (`L = 1`, `n_0 = 1`), rank-1 (`r = 1`), 1-bit (`q = 1`) PaCA
instance with `1/4`-sub-Gaussian loss (`\sigma^2 = 1/4`), the expected generalization error equals
`1/2`, which satisfies the repaired bound `\sqrt{\ln(2)/2}` yet strictly exceeds the literal
un-square-rooted formula `2 r q \sigma^2 \ln(2) (\sum_i n_i) / |N| = \ln(2)/2 < 1/2`. -/
theorem paca_missing_sqrt_counterexample :
    let d : Fin 2 → ℕ := fun _ ↦ 1; let Q : Finset ℝ := {0, 1}
    let cols : ∀ i : Fin 1, Finset (Fin (d i.castSucc)) := fun _ ↦ Finset.univ
    ∃ (P : Measure (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))
      (ΔW : (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → LayerWeights 1 d)
      (N : (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
        Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
      (ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ) (σ : LayerActivations 1 d),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure ν ∧ AEMeasurable ΔW P ∧ AEMeasurable N P ∧
      P.map N = Measure.pi (fun _ : Fin 1 ↦ ν) ∧ (∀ z y, 0 ≤ ℓ z y) ∧
      IsModelLossSubgaussian (1 / 4 : ℝ≥0) ℓ (fun W x ↦ ffnEval 1 d W σ x) ν ∧
      Q.Nonempty ∧ Q.card ≤ 2 ^ 1 ∧ (∀ i, (cols i).card ≤ 1) ∧
      (∀ᵐ ω ∂P, ΔW ω ∈ quantizedPacaSet d cols Q) ∧
      ∫ ω, generalizationError ℓ (ffnEval 1 d (ΔW ω) σ) ν (N ω) ∂P = 1 / 2 ∧
      (2 * (1 : ℝ) * (1 : ℝ) * ((1 / 4 : ℝ≥0) : ℝ) * Real.log 2 *
        ((∑ i : Fin 1, d i.succ : ℕ) : ℝ) / (1 : ℕ)) <
          ∫ ω, generalizationError ℓ (ffnEval 1 d (ΔW ω) σ) ν (N ω) ∂P ∧
      |∫ ω, generalizationError ℓ (ffnEval 1 d (ΔW ω) σ) ν (N ω) ∂P| ≤
        Real.sqrt (2 * (1 : ℝ) * (1 : ℝ) * ((1 / 4 : ℝ≥0) : ℝ) * Real.log 2 *
          ((∑ i : Fin 1, d i.succ : ℕ) : ℝ) / (1 : ℕ)) := by
  let d : Fin 2 → ℕ := fun _ ↦ 1; let Q : Finset ℝ := {0, 1}
  let cols : ∀ i : Fin 1, Finset (Fin (d i.castSucc)) := fun _ ↦ Finset.univ
  let e₀ : EuclideanSpace ℝ (Fin 1) := 0
  let e₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (e₁, e₀) + (2⁻¹ : ℝ≥0) • Measure.dirac (e₁, e₁)
  let P := Measure.pi fun _ : Fin 1 ↦ ν; let σ : LayerActivations 1 d := fun _ u ↦ u
  let ΔW : (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → LayerWeights 1 d :=
    fun ω _ ↦ Matrix.of fun _ _ ↦ (ω 0).2.ofLp 0
  let N : (Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →
      Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := id
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ min 1 (dist z y)
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, ENNReal.smul_def, smul_eq_mul, mul_one, ← ENNReal.coe_add]
    norm_num⟩
  have hΔW_meas : Measurable ΔW := Measurable.of_eval fun _ ↦ Matrix.measurable_iff.mpr fun _ _ ↦
    (EuclideanSpace.proj 0).continuous.measurable.comp
      (measurable_snd.comp (measurable_pi_apply (0 : Fin 1)))
  have hSubG : IsModelLossSubgaussian (1 / 4 : ℝ≥0) ℓ (fun W x ↦ ffnEval 1 d W σ x) ν := by
    rw [isModelLossSubgaussian_iff]; intro W
    have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        ℓ (ffnEval 1 d W σ p.1) p.2) :=
      continuous_const.min ((((continuous_ffnEval (σ := σ) fun _ ↦ continuous_id).comp
        (continuous_const.prodMk continuous_id)).comp continuous_fst).dist continuous_snd)
    have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hcont.measurable.aemeasurable
      (ae_of_all ν fun p ↦ ⟨le_min zero_le_one dist_nonneg, min_le_left 1 _⟩)
    rwa [show (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) by ext; norm_num] at hsg
  have he₀ : e₀.ofLp 0 = 0 := rfl; have he₁ : e₁.ofLp 0 = 1 := rfl
  have hdist01 : dist e₀ e₁ = 1 := by rw [PiLp.dist_eq_of_L2]; simp [e₀, e₁]
  have hint_ν (f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ) :
      ∫ p, f p ∂ν = (2 : ℝ)⁻¹ * f (e₁, e₀) + (2 : ℝ)⁻¹ * f (e₁, e₁) := by
    rw [integral_add_measure _ _]
    · rw [integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac,
        integral_dirac, NNReal.smul_def, NNReal.smul_def]; simp [smul_eq_mul]
    all_goals exact (integrable_dirac (hfa := eNorm_lt_top)).smul_measure ENNReal.coe_ne_top
  have heval_W (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
      (ffnEval 1 d (fun _ ↦ Matrix.of fun _ _ ↦ c) σ x).ofLp 0 = c * x.ofLp 0 := by
    rw [ffnEval_def, ffnEvalUpTo_succ, ffnEvalUpTo_zero]
    simp [σ, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have htrue : ∀ c ∈ Q, trueRisk ℓ (ffnEval 1 d (fun _ ↦ Matrix.of fun _ _ ↦ c) σ) ν = 1 / 2 := by
    intro c hc; rw [trueRisk_def, hint_ν]
    have h0 : ffnEval 1 d (fun _ ↦ Matrix.of fun _ _ ↦ c) σ e₁ = WithLp.toLp 2 (fun _ ↦ c) := by
      ext i; fin_cases i; dsimp; rw [heval_W, he₁, mul_one]
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · rw [h0, show WithLp.toLp 2 (fun _ : Fin 1 ↦ (0 : ℝ)) = e₀ from rfl]; simp [ℓ, hdist01]
    · rw [Finset.mem_singleton] at hc'; subst hc'
      rw [h0, show WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) = e₁ from rfl]
      simp [ℓ, dist_comm, hdist01]
  have hsupp_0 : ∀ᵐ ω ∂P, (ω 0) = (e₁, e₀) ∨ (ω 0) = (e₁, e₁) :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0).quasiMeasurePreserving.ae <| by
      rw [ae_iff, show {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
          ¬ (p = (e₁, e₀) ∨ p = (e₁, e₁))} = ({(e₁, e₀), (e₁, e₁)} : Set _)ᶜ by ext p; simp]
      simp [ν, add_apply, smul_apply]
  have hsupp_paca : ∀ᵐ ω ∂P, ΔW ω ∈ quantizedPacaSet d cols Q := by
    filter_upwards [hsupp_0] with ω hω
    rw [mem_quantizedPacaSet]; intro _; rw [mem_quantizedMaskedColsMatrixSet]; intro _ j
    exact ⟨fun _ ↦ by (rcases hω with h₀ | h₀) <;> simp [ΔW, h₀, he₀, he₁, Q],
      fun hj ↦ absurd (Finset.mem_univ j) hj⟩
  have hint_eq : ∫ ω, generalizationError ℓ (ffnEval 1 d (ΔW ω) σ) ν (N ω) ∂P = 1 / 2 := by
    have hG_ae : ∀ᵐ ω ∂P, generalizationError ℓ (ffnEval 1 d (ΔW ω) σ) ν (N ω) = 1 / 2 := by
      filter_upwards [hsupp_0] with ω hω
      have hc_mem : (ω 0).2.ofLp 0 ∈ Q := by (rcases hω with h₀ | h₀) <;> simp [h₀, he₀, he₁, Q]
      have hemp : empiricalRisk ℓ (ffnEval 1 d (ΔW ω) σ) (N ω) = 0 := by
        rw [empiricalRisk_def]; simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
        have hpred : ffnEval 1 d (ΔW ω) σ (N ω 0).1 = (ω 0).2 := by
          ext i; fin_cases i; dsimp [N]
          rw [show (ω 0).1 = e₁ by (rcases hω with h₀ | h₀) <;> simp [h₀]]
          simpa [he₁] using heval_W ((ω 0).2.ofLp 0) e₁
        rw [hpred]; simp [N, ℓ]
      rw [generalizationError_def, htrue _ hc_mem, hemp, sub_zero]
    rw [integral_congr_ae hG_ae, integral_const]; simp
  have hQ_ne : Q.Nonempty := ⟨0, by simp [Q]⟩
  have hQ_card : Q.card ≤ 2 ^ 1 := Finset.card_le_two.trans_eq (by norm_num)
  have hcols : ∀ i : Fin 1, (cols i).card ≤ 1 := fun _ ↦ by simp [cols, d]
  refine ⟨P, ν, ΔW, N, ℓ, σ, inferInstance, this, hΔW_meas.aemeasurable,
    measurable_id.aemeasurable, Measure.map_id, fun _ _ ↦ le_min zero_le_one dist_nonneg,
    hSubG, hQ_ne, hQ_card, hcols, hsupp_paca, hint_eq, ?_, ?_⟩
  · rw [hint_eq, show (∑ i : Fin 1, d i.succ) = 1 by simp [d]]
    have hlog2 := Real.log_two_lt_d9; norm_num at *; linarith
  · simpa [d] using paca_generalizationError_bound (P := P) (N := N)
      (model := fun W x ↦ ffnEval 1 d W σ x) Nat.one_pos cols hcols hΔW_meas.aemeasurable
      measurable_id.aemeasurable Measure.map_id hSubG Q hQ_ne hQ_card hsupp_paca

end PeftBounds

end Papers.arxiv_2606_13767
