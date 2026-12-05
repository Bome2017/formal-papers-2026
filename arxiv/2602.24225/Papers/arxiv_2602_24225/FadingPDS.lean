module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adeel Mahmood, "Weighted Unequal Error
   Protection over a Rayleigh Fading Channel", arXiv:2602.24225 (v2),
   https://arxiv.org/abs/2602.24225v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_24225.GaussianNormalApprox
public import Papers.arxiv_2602_24225.PDSOptimization
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Quasi-Static Rayleigh Fading Channel, PDS Ensemble, and Transmit Power Identity

This module formalizes the quasi-static Rayleigh flat fading channel, the power-domain
superposition (PDS) random-coding ensemble, Lemma 1, Complex
Gaussian interference-plus-noise linear-combination and genie-normalization laws, and the canonical
measurable Euclidean minimum-distance decoder from Section I and Appendix A of Adeel Mahmood,
*"Weighted Unequal Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`), proved
under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2602.24225v2`):
  - Section I (lines 494--563): `\label{operational_obj}`, Lemma 1.
  - Appendix A (`\label{power_cons_satisfied_proof}`, lines 2445--2462).
-/

public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Quasi-static Rayleigh flat fading channel, PDS ensemble, and Lemma 1 -/

section FadingAndPower

/-- Scalar centered proper complex Gaussian fading law $H \sim \mathcal{CN}(0, \sigma^2)$ on
`Fin 1 → ℂ` (`main.tex:513`). -/
def fadingCoeffMeasure (σSq : ℝ) : Measure (Fin 1 → ℂ) := awgnInputMeasure 1 σSq

theorem fadingCoeffMeasure_def (σSq : ℝ) : fadingCoeffMeasure σSq = awgnInputMeasure 1 σSq := by
  rfl

instance isProbabilityMeasure_fadingCoeffMeasure (σSq : ℝ) :
    IsProbabilityMeasure (fadingCoeffMeasure σSq) := by
  rw [fadingCoeffMeasure_def]; infer_instance

private lemma posSemidef_smul_one_mat {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  have heq : (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    ext i j; simp [Complex.real_smul]
  rw [heq]; exact (Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef).smul hc

/-- Squared fading amplitude $|H_0|^2 = \|H\,0\|^2$ under $H \sim \mathcal{CN}(0, \sigma^2)$
(`0 < σSq`) has exponential law `expMeasure (1 / σSq)` with mean $\sigma^2$ (`main.tex:739`). -/
theorem map_norm_sq_fadingCoeffMeasure {σSq : ℝ} (hσ : 0 < σSq) :
    (fadingCoeffMeasure σSq).map (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) = expMeasure (1 / σSq) := by
  rw [fadingCoeffMeasure_def, awgnInputMeasure_def,
    show (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) = fun h ↦ ‖h 0 - (0 : Fin 1 → ℂ) 0‖ ^ 2 by ext; simp,
    map_norm_sq_sub_eval_properComplexGaussianMeasure 0 (posSemidef_smul_one_mat hσ.le) 0]
  simpa using expMeasure_map_const_mul (r := 1) hσ

/-- Fading amplitude $|H_0| = \|H\,0\|$ under $H \sim \mathcal{CN}(0, \sigma^2)$ (`0 < σSq`) has
Rayleigh distribution `chiMeasure 2 (Real.sqrt (σSq / 2))` (`main.tex:513`). -/
theorem map_norm_fadingCoeffMeasure {σSq : ℝ} (hσ : 0 < σSq) :
    (fadingCoeffMeasure σSq).map (fun h : Fin 1 → ℂ ↦ ‖h 0‖) =
      chiMeasure 2 (Real.sqrt (σSq / 2)) := by
  rw [fadingCoeffMeasure_def, awgnInputMeasure_def]
  have hre : 0 < ((((σSq : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 0)).re := by simpa using hσ
  simpa [show (fun h : Fin 1 → ℂ ↦ ‖h 0‖) = fun h ↦ ‖h 0 - (0 : Fin 1 → ℂ) 0‖ by ext; simp]
    using map_norm_sub_eval_properComplexGaussianMeasure 0 (posSemidef_smul_one_mat hσ.le) 0 hre

/-- Uniform probability distribution on `Fin (2 ^ m)` (`main.tex:499`). -/
def unifMsgMeasure (m : ℕ) : Measure (Fin (2 ^ m)) := ((2 ^ m : ℝ≥0∞)⁻¹) • Measure.count

theorem unifMsgMeasure_def (m : ℕ) :
    unifMsgMeasure m = ((2 ^ m : ℝ≥0∞)⁻¹) • Measure.count := by rfl

instance isProbabilityMeasure_unifMsgMeasure (m : ℕ) :
    IsProbabilityMeasure (unifMsgMeasure m) := by
  constructor
  rw [unifMsgMeasure_def, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]; push_cast
  exact ENNReal.inv_mul_cancel (pow_ne_zero m two_ne_zero)
    (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)

/-- Uniform message-tuple distribution on `Fin K → Fin (2 ^ m)` (`main.tex:499`). -/
def unifMsgTupleMeasure (K m : ℕ) : Measure (Fin K → Fin (2 ^ m)) :=
  Measure.pi fun _ : Fin K ↦ unifMsgMeasure m

theorem unifMsgTupleMeasure_def (K m : ℕ) :
    unifMsgTupleMeasure K m = Measure.pi fun _ : Fin K ↦ unifMsgMeasure m := by rfl

instance isProbabilityMeasure_unifMsgTupleMeasure (K m : ℕ) :
    IsProbabilityMeasure (unifMsgTupleMeasure K m) := by
  rw [unifMsgTupleMeasure_def]; infer_instance

/-- Joint law of $K$ independent random codebooks of size $2^m$ with i.i.d.
$\mathcal{CN}(\mathbf{0}, \mathbf{I}_n)$ codewords (`main.tex:522–523`). -/
def pdsCodebooksMeasure (K m n : ℕ) : Measure (Fin K → Fin (2 ^ m) → Fin n → ℂ) :=
  Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure n 1

theorem pdsCodebooksMeasure_def (K m n : ℕ) :
    pdsCodebooksMeasure K m n =
      Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure n 1 := by rfl

instance isProbabilityMeasure_pdsCodebooksMeasure (K m n : ℕ) :
    IsProbabilityMeasure (pdsCodebooksMeasure K m n) := by
  rw [pdsCodebooksMeasure_def]; infer_instance

/-- Sample tuple `(B, C, H, Z)` for the $K$-layer PDS random-coding ensemble. -/
abbrev PDSSample (K m n : ℕ) : Type :=
  (Fin K → Fin (2 ^ m)) × (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin 1 → ℂ) × (Fin n → ℂ)

/-- Product ensemble probability law for PDS (`main.tex:499, 513, 522`). -/
def pdsEnsembleMeasure (K m n : ℕ) (σSq : ℝ) : Measure (PDSSample K m n) :=
  (unifMsgTupleMeasure K m).prod
    ((pdsCodebooksMeasure K m n).prod ((fadingCoeffMeasure σSq).prod (awgnInputMeasure n 1)))

theorem pdsEnsembleMeasure_def (K m n : ℕ) (σSq : ℝ) :
    pdsEnsembleMeasure K m n σSq = (unifMsgTupleMeasure K m).prod
      ((pdsCodebooksMeasure K m n).prod ((fadingCoeffMeasure σSq).prod (awgnInputMeasure n 1))) :=
  by rfl

instance isProbabilityMeasure_pdsEnsembleMeasure (K m n : ℕ) (σSq : ℝ) :
    IsProbabilityMeasure (pdsEnsembleMeasure K m n σSq) := by
  rw [pdsEnsembleMeasure_def]; infer_instance

private lemma measurePreserving_fading_pdsEnsemble (K m n : ℕ) (σSq : ℝ) :
    MeasurePreserving (fun ω : PDSSample K m n ↦ ω.2.2.1)
      (pdsEnsembleMeasure K m n σSq) (fadingCoeffMeasure σSq) := by
  rw [pdsEnsembleMeasure_def]
  exact measurePreserving_fst.comp (measurePreserving_snd.comp measurePreserving_snd)

theorem hasLaw_fadingGain_pdsEnsembleMeasure (K m n : ℕ) {σSq : ℝ} (hσ : 0 < σSq) :
    HasLaw (fun ω : PDSSample K m n ↦ ‖ω.2.2.1 0‖ ^ 2) (expMeasure (1 / σSq))
      (pdsEnsembleMeasure K m n σSq) := by
  have hmp := measurePreserving_fading_pdsEnsemble K m n σSq
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun ω : PDSSample K m n ↦ ‖ω.2.2.1 0‖ ^ 2) =
    (fun h : Fin 1 → ℂ ↦ ‖h 0‖ ^ 2) ∘ (fun ω : PDSSample K m n ↦ ω.2.2.1) from rfl,
    ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq, map_norm_sq_fadingCoeffMeasure hσ]

theorem hasLaw_fadingNorm_pdsEnsembleMeasure (K m n : ℕ) {σSq : ℝ} (hσ : 0 < σSq) :
    HasLaw (fun ω : PDSSample K m n ↦ ‖ω.2.2.1 0‖) (chiMeasure 2 (Real.sqrt (σSq / 2)))
      (pdsEnsembleMeasure K m n σSq) := by
  have hmp := measurePreserving_fading_pdsEnsemble K m n σSq
  refine ⟨by fun_prop, ?_⟩
  rw [show (fun ω : PDSSample K m n ↦ ‖ω.2.2.1 0‖) =
    (fun h : Fin 1 → ℂ ↦ ‖h 0‖) ∘ (fun ω : PDSSample K m n ↦ ω.2.2.1) from rfl,
    ← Measure.map_map (by fun_prop) hmp.measurable, hmp.map_eq, map_norm_fadingCoeffMeasure hσ]

/-- Quasi-static flat fading channel relation $\mathbf{Y} = H_0 \mathbf{X} + \mathbf{Z}$
(`\label{channel_model}`, `main.tex:511`). -/
def fadingChannelOutput {n : ℕ} (H : Fin 1 → ℂ) (X Z : Fin n → ℂ) : Fin n → ℂ := H 0 • X + Z

theorem fadingChannelOutput_def {n : ℕ} (H : Fin 1 → ℂ) (X Z : Fin n → ℂ) :
    fadingChannelOutput H X Z = H 0 • X + Z := by rfl

@[simp] theorem fadingChannelOutput_apply {n : ℕ} (H : Fin 1 → ℂ) (X Z : Fin n → ℂ) (t : Fin n) :
    fadingChannelOutput H X Z t = H 0 * X t + Z t := by simp [fadingChannelOutput_def]

/-- Operational weighted marginal block-recovery objective
$\sum_{i=1}^K \mathbb{P}(B_i^m = \widehat{B}_i^m) d_i$. -/
def weightedBlockSuccessObj {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ} (μ : Measure Ω)
    (B Bhat : Ω → Fin K → Fin M) (d : Fin K → ℝ) : ℝ :=
  ∑ i : Fin K, μ.real {ω | B ω i = Bhat ω i} * d i

theorem weightedBlockSuccessObj_def {Ω : Type*} [MeasurableSpace Ω] {K M : ℕ} (μ : Measure Ω)
    (B Bhat : Ω → Fin K → Fin M) (d : Fin K → ℝ) :
    weightedBlockSuccessObj μ B Bhat d = ∑ i : Fin K, μ.real {ω | B ω i = Bhat ω i} * d i := by rfl

/-- Ensemble-average operational objective (`\label{operational_obj}`, `main.tex:505, 737`). -/
def pdsOperationalObj {K m n : ℕ} (σSq : ℝ) (d : Fin K → ℝ)
    (Bhat : PDSSample K m n → Fin K → Fin (2 ^ m)) : ℝ :=
  weightedBlockSuccessObj (pdsEnsembleMeasure K m n σSq) Prod.fst Bhat d

theorem pdsOperationalObj_def {K m n : ℕ} (σSq : ℝ) (d : Fin K → ℝ)
    (Bhat : PDSSample K m n → Fin K → Fin (2 ^ m)) :
    pdsOperationalObj σSq d Bhat =
      ∑ i : Fin K, (pdsEnsembleMeasure K m n σSq).real {ω | ω.1 i = Bhat ω i} * d i := by rfl

/-- Expected block transmit energy $\mathbb{E}[\sum_{t=1}^n |X_t|^2]$
(`\label{expected_cost_constraint}`, `main.tex:515`). -/
def expectedBlockEnergy {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X : Ω → Fin n → ℂ) : ℝ := ∫ ω, (∑ t : Fin n, ‖X ω t‖ ^ 2) ∂μ

theorem expectedBlockEnergy_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X : Ω → Fin n → ℂ) : expectedBlockEnergy μ X = ∫ ω, (∑ t : Fin n, ‖X ω t‖ ^ 2) ∂μ := by rfl

/-- PDS superposition transmit signal $\mathbf{X} = \sum_{i=1}^K \sqrt{\alpha_i P}\,
\mathcal{C}_i(B_i^m)$ (`\label{xcons}`, `main.tex:533–535`). -/
def pdsTransmitSignal {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (B : Fin K → Fin (2 ^ m)) : Fin n → ℂ :=
  ∑ i : Fin K, ((Real.sqrt (α i * P) : ℝ) : ℂ) • C i (B i)

theorem pdsTransmitSignal_def {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (B : Fin K → Fin (2 ^ m)) :
    pdsTransmitSignal P α C B = ∑ i : Fin K, ((Real.sqrt (α i * P) : ℝ) : ℂ) • C i (B i) := by rfl

@[simp] theorem pdsTransmitSignal_apply {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ)
    (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (B : Fin K → Fin (2 ^ m)) (t : Fin n) :
    pdsTransmitSignal P α C B t =
      ∑ i : Fin K, ((Real.sqrt (α i * P) : ℝ) : ℂ) * C i (B i) t := by simp [pdsTransmitSignal_def]

private lemma measurable_eval_fin {M : ℕ} {X : Type*} [MeasurableSpace X] :
    Measurable fun cb : (Fin M → X) × Fin M ↦ cb.1 cb.2 := fun S hS ↦ by
  rw [show (fun cb : (Fin M → X) × Fin M ↦ cb.1 cb.2) ⁻¹' S =
    ⋃ b : Fin M, (Function.eval b ⁻¹' S) ×ˢ ({b} : Set (Fin M)) by ext ⟨c, b⟩; simp]
  exact MeasurableSet.iUnion fun b ↦ (measurable_pi_apply b hS).prod (measurableSet_singleton b)

theorem measurable_eval_code {Ω : Type*} [MeasurableSpace Ω] {M : ℕ} {X : Type*}
    [MeasurableSpace X] {f : Ω → Fin M → X} {g : Ω → Fin M} (hf : Measurable f)
    (hg : Measurable g) : Measurable fun ω ↦ f ω (g ω) := by
  change Measurable ((fun cb : (Fin M → X) × Fin M ↦ cb.1 cb.2) ∘ fun ω ↦ (f ω, g ω))
  exact measurable_eval_fin.comp (hf.prodMk hg)

theorem measurable_selectedCodeword_pds {K m n : ℕ} (i : Fin K) :
    Measurable fun ω : PDSSample K m n ↦ ω.2.1 i (ω.1 i) :=
  measurable_eval_code (f := fun ω : PDSSample K m n ↦ ω.2.1 i)
    (g := fun ω : PDSSample K m n ↦ ω.1 i)
    ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
    ((measurable_pi_apply i).comp measurable_fst)

theorem measurable_pdsChannelOut {K m n : ℕ} (P : ℝ) (α : Fin K → ℝ) :
    Measurable fun ω : PDSSample K m n ↦
      fadingChannelOutput ω.2.2.1 (pdsTransmitSignal P α ω.2.1 ω.1) ω.2.2.2 := by
  have hx : Measurable fun ω : PDSSample K m n ↦ pdsTransmitSignal P α ω.2.1 ω.1 :=
    measurable_pi_iff.mpr fun t ↦ by
      simp only [pdsTransmitSignal_apply]
      exact Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply t).comp (measurable_selectedCodeword_pds i))
  exact (((measurable_pi_apply 0).comp
    (measurable_fst.comp (measurable_snd.comp measurable_snd))).smul hx).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd))

private lemma map_eval_pdsCodebooksMeasure {K m n : ℕ} (b : Fin K → Fin (2 ^ m)) :
    (pdsCodebooksMeasure K m n).map (fun C i ↦ C i (b i)) =
      Measure.pi fun _ : Fin K ↦ awgnInputMeasure n 1 := by
  rw [pdsCodebooksMeasure_def,
    show (fun (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (i : Fin K) ↦ C i (b i)) =
      fun (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) (i : Fin K) ↦ Function.eval (b i) (C i) from rfl,
    Measure.pi_map_pi fun i ↦ (measurable_pi_apply (b i)).aemeasurable]
  congr 1; ext i : 1
  exact (measurePreserving_eval (fun _ : Fin (2 ^ m) ↦ awgnInputMeasure n 1) (b i)).map_eq

/-- Under `pdsEnsembleMeasure`, the tuple of transmitted per-layer codewords `i ↦ C i (B i)` has
i.i.d. $\mathcal{CN}(\mathbf{0}, \mathbf{I}_n)$ product law (`main.tex:524, 2462`). -/
theorem map_pdsSelectedCodewords (K m n : ℕ) (σSq : ℝ) :
    (pdsEnsembleMeasure K m n σSq).map
      (fun ω : PDSSample K m n ↦ fun i : Fin K ↦ ω.2.1 i (ω.1 i)) =
      Measure.pi fun _ : Fin K ↦ awgnInputMeasure n 1 := by
  let selBC : (Fin K → Fin (2 ^ m)) × (Fin K → Fin (2 ^ m) → Fin n → ℂ) → (Fin K → Fin n → ℂ) :=
    fun bc i ↦ bc.2 i (bc.1 i)
  have hsel_meas : Measurable selBC := measurable_pi_iff.mpr fun i ↦
    measurable_eval_code (f := fun bc : (Fin K → Fin (2 ^ m)) ×
        (Fin K → Fin (2 ^ m) → Fin n → ℂ) ↦ bc.2 i) (g := fun bc ↦ bc.1 i)
      ((measurable_pi_apply i).comp measurable_snd)
      ((measurable_pi_apply i).comp measurable_fst)
  have hproj : MeasurePreserving (fun ω : PDSSample K m n ↦ (ω.1, ω.2.1))
      (pdsEnsembleMeasure K m n σSq)
      ((unifMsgTupleMeasure K m).prod (pdsCodebooksMeasure K m n)) := by
    rw [pdsEnsembleMeasure_def]
    exact (MeasurePreserving.id (unifMsgTupleMeasure K m)).prod measurePreserving_fst
  rw [show (fun ω : PDSSample K m n ↦ fun i : Fin K ↦ ω.2.1 i (ω.1 i)) =
    selBC ∘ (fun ω : PDSSample K m n ↦ (ω.1, ω.2.1)) from rfl,
    ← Measure.map_map hsel_meas hproj.measurable, hproj.map_eq]
  ext S hS
  rw [Measure.map_apply hsel_meas hS, Measure.prod_apply (hS.preimage hsel_meas)]
  have hslice : ∀ b : Fin K → Fin (2 ^ m),
      pdsCodebooksMeasure K m n (Prod.mk b ⁻¹' (selBC ⁻¹' S)) =
        (Measure.pi fun _ : Fin K ↦ awgnInputMeasure n 1) S := fun b ↦ by
    have heval_meas : Measurable (fun C : Fin K → Fin (2 ^ m) → Fin n → ℂ ↦ fun i ↦ C i (b i)) :=
      measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (b i)).comp (measurable_pi_apply i)
    rw [← map_eval_pdsCodebooksMeasure b]; exact (Measure.map_apply heval_meas hS).symm
  simp_rw [hslice, lintegral_const, measure_univ, mul_one]

theorem hasLaw_pdsLayerCodeword (K m n : ℕ) (σSq : ℝ) (i : Fin K) :
    HasLaw (fun ω : PDSSample K m n ↦ ω.2.1 i (ω.1 i)) (awgnInputMeasure n 1)
      (pdsEnsembleMeasure K m n σSq) := by
  have hm_all := measurable_pi_iff.mpr (measurable_selectedCodeword_pds (K := K) (m := m) (n := n))
  refine ⟨(measurable_selectedCodeword_pds i).aemeasurable, ?_⟩
  rw [show (fun ω : PDSSample K m n ↦ ω.2.1 i (ω.1 i)) =
    Function.eval i ∘ (fun ω : PDSSample K m n ↦ fun j : Fin K ↦ ω.2.1 j (ω.1 j)) from rfl,
    ← Measure.map_map (measurable_pi_apply i) hm_all, map_pdsSelectedCodewords,
    (measurePreserving_eval _ i).map_eq]

private lemma integral_eval_awgnInputMeasure_one (n : ℕ) (t : Fin n) :
    (∫ z, z t ∂awgnInputMeasure n 1) = 0 := by
  have h1 : ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by simp
  have hid := integral_id_properComplexGaussianMeasure (0 : Fin n → ℂ) 1
  have hint : Integrable (fun z : Fin n → ℂ ↦ z) (properComplexGaussianMeasure 0 1) :=
    integrable_pi_iff.mpr fun j ↦
      (memLp_apply_properComplexGaussianMeasure 0 1 j 1 ENNReal.one_ne_top).integrable le_rfl
  have hcomm :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) t).integral_comp_comm hint
  rw [awgnInputMeasure_def, h1]
  change (∫ z : Fin n → ℂ, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n ↦ ℂ) t) z
    ∂properComplexGaussianMeasure 0 1) = 0
  rw [hcomm, hid]; rfl

/-- Appendix A cross-term orthogonality (`main.tex:2458–2459`):
$\mathbb{E}[X_{i,t} \overline{X_{j,t}}] = \delta_{i,j}$ under `pdsEnsembleMeasure`. -/
theorem integral_pdsLayerCodeword_inner (K m n : ℕ) (σSq : ℝ) (i j : Fin K) (t : Fin n) :
    (∫ ω, (ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)
      ∂pdsEnsembleMeasure K m n σSq) = if i = j then 1 else 0 := by
  let μ := pdsEnsembleMeasure K m n σSq
  let μPi := Measure.pi fun _ : Fin K ↦ awgnInputMeasure n 1
  have hm_vec : Measurable fun ω : PDSSample K m n ↦ fun k : Fin K ↦ ω.2.1 k (ω.1 k) :=
    measurable_pi_iff.mpr measurable_selectedCodeword_pds
  let f : (Fin K → Fin n → ℂ) → ℂ := fun u ↦ u i t * star (u j t)
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hmap := integral_map (μ := μ) hm_vec.aemeasurable hf_meas.aestronglyMeasurable
  rw [map_pdsSelectedCodewords] at hmap
  change (∫ ω, f (fun k ↦ ω.2.1 k (ω.1 k)) ∂μ) = _; rw [← hmap]
  rcases eq_or_ne i j with rfl | hij
  · simp only [↓reduceIte]
    let mp := measurePreserving_eval (fun _ : Fin K ↦ awgnInputMeasure n 1) i
    let gDiag : (Fin n → ℂ) → ℂ :=
      fun z ↦ (z t - (0 : Fin n → ℂ) t) * star (z t - (0 : Fin n → ℂ) t)
    have hg_meas : Measurable gDiag := by dsimp [gDiag]; fun_prop
    rw [show (∫ u, f u ∂μPi) = ∫ u, gDiag (Function.eval i u) ∂μPi from
        integral_congr_ae (ae_of_all _ fun u ↦ by simp [f, gDiag]),
      ← integral_map mp.measurable.aemeasurable
        (by rw [mp.map_eq]; exact hg_meas.aestronglyMeasurable), mp.map_eq, awgnInputMeasure_def,
      show ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 by simp]
    change (∫ z, (z t - (0 : Fin n → ℂ) t) * star (z t - (0 : Fin n → ℂ) t)
      ∂properComplexGaussianMeasure 0 1) = 1
    rw [integral_mul_conj_sub_properComplexGaussianMeasure 0 Matrix.PosSemidef.one t t]; simp
  · simp only [hij, ↓reduceIte]
    have hiid : iIndepFun (fun (k : Fin K) (u : Fin K → Fin n → ℂ) ↦ u k) μPi :=
      iIndepFun_pi fun _ ↦ aemeasurable_id
    have hm_ut : Measurable fun u : Fin K → Fin n → ℂ ↦ u i t :=
      (measurable_pi_apply t).comp (measurable_pi_apply i)
    have hm_star : Measurable fun z : Fin n → ℂ ↦ star (z t) :=
      continuous_star.measurable.comp (measurable_pi_apply t)
    have hind : IndepFun (fun u : Fin K → Fin n → ℂ ↦ u i t) (fun u ↦ star (u j t)) μPi :=
      (hiid.indepFun hij).comp (measurable_pi_apply t) hm_star
    rw [show (∫ x, f x ∂μPi) = ∫ u, (u i t) * star (u j t) ∂μPi from rfl,
      hind.integral_fun_mul_eq_mul_integral hm_ut.aestronglyMeasurable
        (hm_star.comp (measurable_pi_apply j)).aestronglyMeasurable]
    let mp := measurePreserving_eval (fun _ : Fin K ↦ awgnInputMeasure n 1) i
    have hi0 : (∫ u, u i t ∂μPi) = 0 := by
      have hmap_i : (∫ z : Fin n → ℂ, z t ∂μPi.map (Function.eval i)) = ∫ u, u i t ∂μPi :=
        integral_map mp.measurable.aemeasurable
          (by rw [mp.map_eq]; exact (measurable_pi_apply t).aestronglyMeasurable)
      rw [mp.map_eq, integral_eval_awgnInputMeasure_one] at hmap_i
      exact hmap_i.symm
    rw [hi0, zero_mul]

/-- **Lemma 1 (`\label{power_cons_satisfied}`, `main.tex:537–540, 2445–2462`)**: Under the PDS
ensemble (`P ≥ 0`, `α ∈ probSimplex K`), $\mathbb{E}[\sum_{t=1}^n \|\mathbf{X}_t\|^2] = n P$. -/
theorem integral_norm_sq_pdsTransmitSignal {K m n : ℕ} {P : ℝ} (hP : 0 ≤ P) (σSq : ℝ)
    {α : Fin K → ℝ} (hα : α ∈ probSimplex K) :
    (∫ ω : PDSSample K m n, (∑ t : Fin n, ‖pdsTransmitSignal P α ω.2.1 ω.1 t‖ ^ 2)
      ∂pdsEnsembleMeasure K m n σSq) = (n : ℝ) * P := by
  obtain ⟨hα_nn, hα_sum⟩ := mem_probSimplex_iff.mp hα
  let μ := pdsEnsembleMeasure K m n σSq
  have hlp : ∀ (i : Fin K) (t : Fin n),
      MemLp (fun ω : PDSSample K m n ↦ ω.2.1 i (ω.1 i) t) 2 μ := fun i t ↦ by
    have hlaw := hasLaw_pdsLayerCodeword K m n σSq i
    have hmem : MemLp (fun z : Fin n → ℂ ↦ z t) 2 (awgnInputMeasure n 1) := by
      rw [awgnInputMeasure_def, show ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 by simp]
      exact memLp_apply_properComplexGaussianMeasure 0 1 t 2 ENNReal.ofNat_ne_top
    exact hmem.comp_measurePreserving (hlaw.measurePreserving (measurable_selectedCodeword_pds i))
  have hint_pair : ∀ (i j : Fin K) (t : Fin n),
      Integrable (fun ω : PDSSample K m n ↦ Real.sqrt (α i * P) * Real.sqrt (α j * P) *
        ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)).re) μ := fun i j t ↦
    (Complex.reCLM.integrable_comp ((hlp i t).integrable_mul (hlp j t).star)).const_mul _
  have hexpand : ∀ ω : PDSSample K m n, ∑ t : Fin n, ‖pdsTransmitSignal P α ω.2.1 ω.1 t‖ ^ 2 =
      ∑ i : Fin K, ∑ j : Fin K, ∑ t : Fin n, Real.sqrt (α i * P) * Real.sqrt (α j * P) *
        ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)).re := fun ω ↦ by
    have ht : ∀ t : Fin n, ‖pdsTransmitSignal P α ω.2.1 ω.1 t‖ ^ 2 =
        ∑ i : Fin K, ∑ j : Fin K, Real.sqrt (α i * P) * Real.sqrt (α j * P) *
          ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)).re := fun t ↦ by
      rw [show ‖pdsTransmitSignal P α ω.2.1 ω.1 t‖ ^ 2 =
          ((pdsTransmitSignal P α ω.2.1 ω.1 t) * star (pdsTransmitSignal P α ω.2.1 ω.1 t)).re by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq],
        pdsTransmitSignal_apply, star_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      rw [show (((Real.sqrt (α i * P) : ℝ) : ℂ) * ω.2.1 i (ω.1 i) t *
          (((Real.sqrt (α j * P) : ℝ) : ℂ) * (starRingEnd ℂ) (ω.2.1 j (ω.1 j) t))) =
          ((Real.sqrt (α i * P) * Real.sqrt (α j * P) : ℝ) : ℂ) *
            (ω.2.1 i (ω.1 i) t * (starRingEnd ℂ) (ω.2.1 j (ω.1 j) t)) by
        simp only [Complex.ofReal_mul]; ring, Complex.re_ofReal_mul]
    simp_rw [ht]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hterm : ∀ (i j : Fin K) (t : Fin n),
      (∫ ω, Real.sqrt (α i * P) * Real.sqrt (α j * P) *
        ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)).re ∂μ) =
        if i = j then α i * P else 0 := fun i j t ↦ by
    rw [integral_const_mul]
    have hint_c : Integrable
        (fun ω : PDSSample K m n ↦ (ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)) μ :=
      (hlp i t).integrable_mul (hlp j t).star
    have hre_int := Complex.reCLM.integral_comp_comm hint_c
    change Real.sqrt (α i * P) * Real.sqrt (α j * P) *
        (∫ ω, Complex.reCLM ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)) ∂μ) = _
    rw [hre_int]; dsimp only [μ]; rw [integral_pdsLayerCodeword_inner]
    rcases eq_or_ne i j with rfl | hij
    · simp [Real.mul_self_sqrt (mul_nonneg (hα_nn i) hP)]
    · simp [hij]
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ ↦
    integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun t _ ↦ hint_pair i j t]
  have hrow : ∀ i : Fin K,
      (∫ ω, (∑ j : Fin K, ∑ t : Fin n, Real.sqrt (α i * P) * Real.sqrt (α j * P) *
        ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)).re) ∂μ) = (n : ℝ) * (α i * P) := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun t _ ↦ hint_pair i j t]
    have hcol : ∀ j : Fin K,
        (∫ ω, (∑ t : Fin n, Real.sqrt (α i * P) * Real.sqrt (α j * P) *
          ((ω.2.1 i (ω.1 i) t) * star (ω.2.1 j (ω.1 j) t)).re) ∂μ) =
          if i = j then (n : ℝ) * (α i * P) else 0 := fun j ↦ by
      rw [integral_finsetSum _ fun t _ ↦ hint_pair i j t]; simp_rw [hterm i j]
      rcases eq_or_ne i j with rfl | hij <;> simp [*]
    simp_rw [hcol]; simp
  simp_rw [hrow, mul_comm (α _) P, ← mul_assoc, ← Finset.mul_sum, hα_sum, mul_one]

theorem expectedBlockEnergy_pdsTransmitSignal {K m n : ℕ} {P : ℝ} (hP : 0 ≤ P) (σSq : ℝ)
    {α : Fin K → ℝ} (hα : α ∈ probSimplex K) :
    expectedBlockEnergy (pdsEnsembleMeasure K m n σSq)
      (fun ω ↦ pdsTransmitSignal P α ω.2.1 ω.1) = (n : ℝ) * P :=
  integral_norm_sq_pdsTransmitSignal hP σSq hα

theorem expectedBlockEnergy_pdsTransmitSignal_le {K m n : ℕ} {P : ℝ} (hP : 0 ≤ P) (σSq : ℝ)
    {α : Fin K → ℝ} (hα : α ∈ probSimplex K) :
    expectedBlockEnergy (pdsEnsembleMeasure K m n σSq)
      (fun ω ↦ pdsTransmitSignal P α ω.2.1 ω.1) ≤ (n : ℝ) * P :=
  (expectedBlockEnergy_pdsTransmitSignal hP σSq hα).le

/-- Fubini disintegration of `pdsEnsembleMeasure` conditioned on the fading realization `h`. -/
theorem probReal_pdsEnsemble_eq_integral_fading {K m n : ℕ} (σSq : ℝ)
    {E : Set (PDSSample K m n)} (hE : MeasurableSet E) :
    (pdsEnsembleMeasure K m n σSq).real E =
      ∫ h : Fin 1 → ℂ,
        ((unifMsgTupleMeasure K m).prod
          ((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1))).real
          {bcz | (bcz.1, (bcz.2.1, (h, bcz.2.2))) ∈ E} ∂fadingCoeffMeasure σSq := by
  let μB := unifMsgTupleMeasure K m
  let μC := pdsCodebooksMeasure K m n
  let μH := fadingCoeffMeasure σSq
  let μZ := awgnInputMeasure n 1
  let e1 : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × ((Fin 1 → ℂ) × (Fin n → ℂ)) ≃ᵐ
      (Fin 1 → ℂ) × ((Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ)) :=
    MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (.refl _)).trans MeasurableEquiv.prodAssoc)
  have hmp1 : MeasurePreserving e1 (μC.prod (μH.prod μZ)) (μH.prod (μC.prod μZ)) :=
    (measurePreserving_prodAssoc (μa := μH) (μb := μC) (μc := μZ)).comp
      (((Measure.measurePreserving_swap (μ := μC) (ν := μH)).prod
        (MeasurePreserving.id μZ)).comp
          (measurePreserving_prodAssoc (μa := μC) (μb := μH) (μc := μZ)).symm)
  let eSwap : PDSSample K m n ≃ᵐ (Fin 1 → ℂ) × ((Fin K → Fin (2 ^ m)) ×
      ((Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ))) :=
    ((MeasurableEquiv.refl _).prodCongr e1).trans (MeasurableEquiv.prodAssoc.symm.trans
      ((MeasurableEquiv.prodComm.prodCongr (.refl _)).trans MeasurableEquiv.prodAssoc))
  have hmp_swap : MeasurePreserving eSwap (pdsEnsembleMeasure K m n σSq)
      (μH.prod (μB.prod (μC.prod μZ))) := by
    rw [pdsEnsembleMeasure_def]
    exact (measurePreserving_prodAssoc (μa := μH) (μb := μB) (μc := μC.prod μZ)).comp
      (((Measure.measurePreserving_swap (μ := μB) (ν := μH)).prod
        (MeasurePreserving.id (μC.prod μZ))).comp
          ((measurePreserving_prodAssoc (μa := μB) (μb := μH) (μc := μC.prod μZ)).symm.comp
            ((MeasurePreserving.id μB).prod hmp1)))
  let E' := eSwap.symm ⁻¹' E
  have hE' : MeasurableSet E' := hE.preimage eSwap.symm.measurable
  have hpre : eSwap ⁻¹' E' = E := by ext ω; simp [E']
  have hmeas_eq : (pdsEnsembleMeasure K m n σSq).real E =
      (μH.prod (μB.prod (μC.prod μZ))).real E' := by
    rw [← hpre]; exact hmp_swap.measureReal_preimage hE'.nullMeasurableSet
  rw [hmeas_eq, Measure.real, Measure.prod_apply hE',
    ← integral_toReal (measurable_measure_prodMk_left hE').aemeasurable
      (ae_of_all _ fun _ ↦ measure_lt_top _ _)]
  rfl

end FadingAndPower

/-! ### 2. Complex Gaussian linear-combination laws and canonical minimum-distance decoder -/

section GaussianLawsAndMinDist

theorem map_smul_awgnInputMeasure (n : ℕ) {r : ℝ} (hr : 0 ≤ r) (a : ℂ) :
    (awgnInputMeasure n r).map (fun z : Fin n → ℂ ↦ a • z) = awgnInputMeasure n (‖a‖ ^ 2 * r) := by
  let L : Matrix (Fin n) (Fin n) ℂ := a • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [awgnInputMeasure_def, awgnInputMeasure_def,
    show (fun z : Fin n → ℂ ↦ a • z) = fun z ↦ L *ᵥ z + 0 by ext z t; simp [L, Matrix.smul_mulVec],
    map_affine_properComplexGaussianMeasure 0 (posSemidef_smul_one_mat hr) L 0]
  have hLH : Lᴴ = (star a) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    simp [L, Matrix.conjTranspose_smul]
  rw [Matrix.mulVec_zero, add_zero, hLH]; dsimp only [L]
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, mul_one, smul_smul, smul_smul]
  congr 2
  rw [Complex.star_def, mul_comm _ a, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul]

theorem map_add_awgnInputMeasure_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ((awgnInputMeasure n r).prod (awgnInputMeasure n 1)).map
      (fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) = awgnInputMeasure n (r + 1) := by
  rw [add_comm r 1, ← outputMeasure_awgn hr]
  have hadd_meas : Measurable fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2 := by fun_prop
  have hw := isChannelDensity_awgnChannelDensity n
  ext S hS
  rw [Measure.map_apply hadd_meas hS, Measure.prod_apply (hS.preimage hadd_meas)]
  have hslice : ∀ x : Fin n → ℂ,
      awgnInputMeasure n 1
          (Prod.mk x ⁻¹' ((fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) ⁻¹' S)) =
        ∫⁻ y, S.indicator (fun y ↦ ENNReal.ofReal (awgnChannelDensity n x y)) y ∂volume :=
    fun x ↦ by
      rw [awgnInputMeasure_def, show ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 by simp,
        properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
        properComplexGaussianPDF_eq_ofReal,
        withDensity_apply _ ((hS.preimage hadd_meas).preimage measurable_prodMk_left),
        ← lintegral_indicator ((hS.preimage hadd_meas).preimage measurable_prodMk_left)]
      let g : (Fin n → ℂ) → ℝ≥0∞ := S.indicator fun y ↦ ENNReal.ofReal (awgnChannelDensity n x y)
      have hpt : ∀ z : Fin n → ℂ,
          (Prod.mk x ⁻¹' ((fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) ⁻¹' S)).indicator
            (fun z ↦ ENNReal.ofReal (properComplexGaussianPDFReal 0 1 z)) z = g (x + z) :=
        fun z ↦ by
          have hpdf : properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) z =
              awgnChannelDensity n x (x + z) := by
            rw [awgnChannelDensity_def, properComplexGaussianPDFReal_one 0 z,
              properComplexGaussianPDFReal_one x (x + z)]; simp
          dsimp only [g]
          by_cases hmem : x + z ∈ S
          · have hm' : z ∈ Prod.mk x ⁻¹'
                ((fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) ⁻¹' S) := hmem
            rw [indicator_of_mem hm', indicator_of_mem hmem, hpdf]
          · have hm' : z ∉ Prod.mk x ⁻¹'
                ((fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) ⁻¹' S) := hmem
            rw [indicator_of_notMem hm', indicator_of_notMem hmem]
      simp_rw [hpt]; exact lintegral_add_left_eq_self g x
  simp_rw [hslice]
  have hind_meas : Measurable fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
      S.indicator (fun y ↦ ENNReal.ofReal (awgnChannelDensity n xy.1 y)) xy.2 := by
    have heq : (fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦
        S.indicator (fun y ↦ ENNReal.ofReal (awgnChannelDensity n xy.1 y)) xy.2) =
        (Set.univ ×ˢ S).indicator fun xy ↦
          ENNReal.ofReal (Function.uncurry (awgnChannelDensity n) xy) := by
      ext ⟨x, y⟩; by_cases hy : y ∈ S <;> simp [hy]
    exact heq ▸ hw.1.ennreal_ofReal.indicator (MeasurableSet.univ.prod hS)
  rw [lintegral_lintegral_swap hind_meas.aemeasurable, outputMeasure_def, withDensity_apply _ hS,
    ← lintegral_indicator hS]
  have hw_int : Integrable (Function.uncurry (awgnChannelDensity n))
      ((awgnInputMeasure n r).prod volume) := by
    rw [integrable_prod_iff hw.1.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall hw.2.2.1, ?_⟩
    have heq : (fun x ↦ ∫ y, ‖awgnChannelDensity n x y‖ ∂(volume : Measure (Fin n → ℂ))) =
        fun _ ↦ (1 : ℝ) := by
      ext x; simp_rw [Real.norm_of_nonneg (hw.2.1 x _)]; exact hw.2.2.2 x
    exact heq ▸ integrable_const 1
  have hw_swap := hw_int.swap
  have hae := ((integrable_prod_iff hw_swap.aestronglyMeasurable).mp hw_swap).1
  refine lintegral_congr_ae (hae.mono fun y hint_y ↦ ?_)
  by_cases hy : y ∈ S
  · have hint_y' : Integrable (fun x ↦ awgnChannelDensity n x y) (awgnInputMeasure n r) := hint_y
    dsimp only; simp_rw [indicator_of_mem hy]
    rw [outputDensity_def,
      ← ofReal_integral_eq_lintegral_ofReal hint_y' (ae_of_all _ fun x ↦ hw.2.1 x y)]
  · simp [hy]

theorem map_add_awgnInputMeasure (n : ℕ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    ((awgnInputMeasure n c₁).prod (awgnInputMeasure n c₂)).map
      (fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) = awgnInputMeasure n (c₁ + c₂) := by
  have hadd_meas : Measurable fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2 := by fun_prop
  rcases hc₁.eq_or_lt with rfl | hc₁_pos
  · rw [show awgnInputMeasure n 0 = Measure.dirac 0 by
      rw [awgnInputMeasure_def, Complex.ofReal_zero, zero_smul, properComplexGaussianMeasure_zero],
      zero_add]
    ext S hS
    rw [Measure.map_apply hadd_meas hS, Measure.prod_apply (hS.preimage hadd_meas), lintegral_dirac]
    congr 1; ext z; simp [zero_add]
  · set r : ℝ := c₁ / c₂
    have hr : 0 < r := div_pos hc₁_pos hc₂
    let s : ℂ := ((Real.sqrt c₂ : ℝ) : ℂ)
    have hs_norm : ‖s‖ ^ 2 = c₂ := by
      dsimp [s]
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc₂.le]
    have hm1 : (awgnInputMeasure n r).map (s • ·) = awgnInputMeasure n c₁ := by
      rw [map_smul_awgnInputMeasure n hr.le s, hs_norm]; congr 1; exact mul_div_cancel₀ c₁ hc₂.ne'
    have hm2 : (awgnInputMeasure n 1).map (s • ·) = awgnInputMeasure n c₂ := by
      rw [map_smul_awgnInputMeasure n zero_le_one s, hs_norm, mul_one]
    have hcomp : ((fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) ∘
        Prod.map (s • ·) (s • ·)) =
        (s • ·) ∘ (fun uv : (Fin n → ℂ) × (Fin n → ℂ) ↦ uv.1 + uv.2) := by
      ext ⟨u, v⟩ t; simp [mul_add]
    rw [← hm1, ← hm2, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
      Measure.map_map hadd_meas (by fun_prop), hcomp,
      ← Measure.map_map (by fun_prop) hadd_meas, map_add_awgnInputMeasure_one n hr,
      map_smul_awgnInputMeasure n (by positivity) s, hs_norm]
    congr 1; dsimp [r]; field_simp [hc₂.ne']

theorem map_linear_sum_awgnInputMeasure {ι : Type*} [Fintype ι] (n : ℕ)
    (S : Finset ι) (a : ι → ℂ) :
    (Measure.pi fun _ : ι ↦ awgnInputMeasure n 1).map
      (fun u : ι → Fin n → ℂ ↦ ∑ i ∈ S, a i • u i) =
      awgnInputMeasure n (∑ i ∈ S, ‖a i‖ ^ 2) := by
  classical
  let μU := Measure.pi fun _ : ι ↦ awgnInputMeasure n 1
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul, awgnInputMeasure_def, Complex.ofReal_zero,
      zero_smul, properComplexGaussianMeasure_zero]
  | @insert i₀ S hi₀ ih =>
    let f : ι → (ι → Fin n → ℂ) → (Fin n → ℂ) := fun i u ↦ a i • u i
    have hf_meas : ∀ i, Measurable (f i) := fun i ↦
      (measurable_const_smul (a i)).comp (measurable_pi_apply i)
    have hiid : iIndepFun f μU := iIndepFun_pi fun i ↦ (measurable_const_smul (a i)).aemeasurable
    have hind : IndepFun (∑ i ∈ S, f i) (f i₀) μU :=
      hiid.indepFun_finsetSum_of_notMem hf_meas hi₀
    have hsum_eq : (∑ i ∈ S, f i) = fun u : ι → Fin n → ℂ ↦ ∑ i ∈ S, a i • u i := by
      ext u t; simp [f]
    have hsum_meas : Measurable (∑ i ∈ S, f i) :=
      hsum_eq.symm ▸ Finset.measurable_sum S fun i _ ↦ hf_meas i
    have hlaw_i0 : μU.map (f i₀) = awgnInputMeasure n (‖a i₀‖ ^ 2) := by
      have hmp := measurePreserving_eval (fun _ : ι ↦ awgnInputMeasure n 1) i₀
      rw [show f i₀ = (a i₀ • ·) ∘ Function.eval i₀ from rfl,
        ← Measure.map_map (measurable_const_smul (a i₀)) hmp.measurable, hmp.map_eq,
        map_smul_awgnInputMeasure n zero_le_one (a i₀), mul_one]
    have hpair : μU.map (fun u ↦ ((∑ i ∈ S, f i) u, f i₀ u)) =
        (awgnInputMeasure n (∑ i ∈ S, ‖a i‖ ^ 2)).prod (awgnInputMeasure n (‖a i₀‖ ^ 2)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hsum_meas.aemeasurable
        (hf_meas i₀).aemeasurable).mp hind, hsum_eq, ih, hlaw_i0]
    have hadd_eq : (fun u : ι → Fin n → ℂ ↦ ∑ i ∈ insert i₀ S, a i • u i) =
        (fun xz : (Fin n → ℂ) × (Fin n → ℂ) ↦ xz.1 + xz.2) ∘
          fun u ↦ ((∑ i ∈ S, f i) u, f i₀ u) := by
      ext u t; simp [f, Finset.sum_insert hi₀, add_comm]
    rcases eq_or_ne (‖a i₀‖ ^ 2) 0 with ha0 | ha_pos
    · have ha_zero : a i₀ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp ha0)
      simp only [Finset.sum_insert hi₀, ha_zero, zero_smul, zero_add, norm_zero,
        zero_pow two_ne_zero]
      exact ih
    · have ha_gt : 0 < ‖a i₀‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha_pos)
      rw [hadd_eq, ← Measure.map_map (by fun_prop) (hsum_meas.prodMk (hf_meas i₀)), hpair,
        map_add_awgnInputMeasure n (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) ha_gt,
        Finset.sum_insert hi₀, add_comm]

/-- Joint law of codebook `C j` and independent Gaussian interference-plus-noise
`(∑ k ∈ S, ak k • C k (b k)) + Z` when `j ∉ S`. -/
theorem map_codeAndInterference {K m n : ℕ} (b : Fin K → Fin (2 ^ m)) (j : Fin K)
    {S : Finset (Fin K)} (hjS : j ∉ S) (ak : Fin K → ℂ) :
    ((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)).map
      (fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
        (cz.1 j, (∑ k ∈ S, ak k • cz.1 k (b k)) + cz.2)) =
      (Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure n 1).prod
        (awgnInputMeasure n (1 + ∑ k ∈ S, ‖ak k‖ ^ 2)) := by
  let μCode := Measure.pi fun _ : Fin (2 ^ m) ↦ awgnInputMeasure n 1
  let μAll := pdsCodebooksMeasure K m n
  have hiid : iIndepFun (fun (k : Fin K) (C : Fin K → Fin (2 ^ m) → Fin n → ℂ) ↦ C k) μAll := by
    rw [show μAll = Measure.pi fun _ : Fin K ↦ μCode from pdsCodebooksMeasure_def K m n]
    exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hind_set := hiid.indepFun_finset {j} S (Finset.disjoint_singleton_left.mpr hjS)
    (fun k ↦ measurable_pi_apply k)
  let jSub : ({j} : Finset (Fin K)) := ⟨j, Finset.mem_singleton_self j⟩
  let r1 : (∀ _ : ({j} : Finset (Fin K)), Fin (2 ^ m) → Fin n → ℂ) → (Fin (2 ^ m) → Fin n → ℂ) :=
    fun p ↦ p jSub
  let r2 : (∀ _ : S, Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) :=
    fun p ↦ ∑ x : S, ak x.1 • p x (b x.1)
  have hr1_meas : Measurable r1 := measurable_pi_apply jSub
  have hr2_meas : Measurable r2 := Finset.measurable_sum Finset.univ fun x _ ↦
    (measurable_const_smul (ak x.1)).comp
      ((measurable_pi_apply (b x.1)).comp (measurable_pi_apply x))
  let h1 : (Fin K → Fin (2 ^ m) → Fin n → ℂ) → (Fin (2 ^ m) → Fin n → ℂ) := fun C ↦ C j
  let h2 : (Fin K → Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) := fun C ↦ ∑ k ∈ S, ak k • C k (b k)
  have hh1_meas : Measurable h1 := measurable_pi_apply j
  have hh2_meas : Measurable h2 := Finset.measurable_sum S fun k _ ↦
    (measurable_const_smul (ak k)).comp ((measurable_pi_apply (b k)).comp (measurable_pi_apply k))
  have hind12 : IndepFun h1 h2 μAll := by
    have hc := hind_set.comp hr1_meas hr2_meas
    have heq2 : (r2 ∘ fun C (x : S) ↦ C x.1) = h2 := by
      ext C t; dsimp [r2, h2]
      simpa using congr_arg (fun f : Fin n → ℂ ↦ f t)
        (Finset.sum_coe_sort S fun k ↦ ak k • C k (b k))
    rwa [show (r1 ∘ fun C (x : ({j} : Finset (Fin K))) ↦ C x.1) = h1 from rfl, heq2] at hc
  have hlaw1 : μAll.map h1 = μCode := by
    rw [show μAll = Measure.pi fun _ : Fin K ↦ μCode from pdsCodebooksMeasure_def K m n]
    exact (measurePreserving_eval (fun _ : Fin K ↦ μCode) j).map_eq
  have hlaw2 : μAll.map h2 = awgnInputMeasure n (∑ k ∈ S, ‖ak k‖ ^ 2) := by
    have hsel_meas : Measurable
        fun C : Fin K → Fin (2 ^ m) → Fin n → ℂ ↦ fun k : Fin K ↦ C k (b k) :=
      measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply (b k)).comp (measurable_pi_apply k)
    have hsum_meas : Measurable (fun u : Fin K → Fin n → ℂ ↦ ∑ k ∈ S, ak k • u k) :=
      Finset.measurable_sum S fun k _ ↦
        (measurable_const_smul (ak k)).comp (measurable_pi_apply k)
    rw [show h2 = (fun u : Fin K → Fin n → ℂ ↦ ∑ k ∈ S, ak k • u k) ∘
        fun C : Fin K → Fin (2 ^ m) → Fin n → ℂ ↦ fun k ↦ C k (b k) from rfl,
      ← Measure.map_map hsum_meas hsel_meas,
      map_eval_pdsCodebooksMeasure b, map_linear_sum_awgnInputMeasure]
  have hpairC : μAll.map (fun C ↦ (h1 C, h2 C)) =
      μCode.prod (awgnInputMeasure n (∑ k ∈ S, ‖ak k‖ ^ 2)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hh1_meas.aemeasurable hh2_meas.aemeasurable).mp
      hind12, hlaw1, hlaw2]
  let stepA := Prod.map (fun C ↦ (h1 C, h2 C)) (id : (Fin n → ℂ) → (Fin n → ℂ))
  let stepB : ((Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ)) × (Fin n → ℂ) ≃ᵐ
      (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) × (Fin n → ℂ) := MeasurableEquiv.prodAssoc
  let stepC := Prod.map (id : (Fin (2 ^ m) → Fin n → ℂ) → (Fin (2 ^ m) → Fin n → ℂ))
    (fun wz : (Fin n → ℂ) × (Fin n → ℂ) ↦ wz.1 + wz.2)
  have hmA : Measurable stepA := (hh1_meas.prodMk hh2_meas).prodMap measurable_id
  have hmB : Measurable stepB := stepB.measurable
  have hmC : Measurable stepC := measurable_id.prodMap (by fun_prop)
  rw [show (fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
      (cz.1 j, (∑ k ∈ S, ak k • cz.1 k (b k)) + cz.2)) = stepC ∘ stepB ∘ stepA from rfl,
    ← Measure.map_map hmC (hmB.comp hmA), ← Measure.map_map hmB hmA]
  dsimp only [stepA, stepB, stepC]
  rw [← Measure.map_prod_map _ _ (hh1_meas.prodMk hh2_meas) measurable_id, hpairC, Measure.map_id,
    (measurePreserving_prodAssoc (μa := μCode)
      (μb := awgnInputMeasure n (∑ k ∈ S, ‖ak k‖ ^ 2)) (μc := awgnInputMeasure n 1)).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    map_add_awgnInputMeasure n (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) one_pos, add_comm]

theorem map_addSmulCode_eq_jointCodeOutMeasure {M n : ℕ} (Pbar : Measure (Fin n → ℂ))
    (c : ℂ) (b₀ : Fin M) :
    ((Measure.pi fun _ : Fin M ↦ Pbar).prod (awgnInputMeasure n 1)).map
      (fun cz : (Fin M → Fin n → ℂ) × (Fin n → ℂ) ↦ (cz.1, c • cz.1 b₀ + cz.2)) =
      jointCodeOutMeasure M Pbar volume (fun x y ↦ awgnChannelDensity n (c • x) y) b₀ := by
  let addC : (Fin M → Fin n → ℂ) × (Fin n → ℂ) → (Fin M → Fin n → ℂ) × (Fin n → ℂ) :=
    fun cz ↦ (cz.1, c • cz.1 b₀ + cz.2)
  have hadd_meas : Measurable addC :=
    measurable_fst.prodMk
      (((measurable_const_smul c).comp ((measurable_pi_apply b₀).comp measurable_fst)).add
        measurable_snd)
  have hw := isChannelDensity_awgnChannelDensity n
  ext S hS
  rw [Measure.map_apply hadd_meas hS, Measure.prod_apply (hS.preimage hadd_meas),
    jointCodeOutMeasure_def, withDensity_apply _ hS, ← lintegral_indicator hS]
  have hind_meas : Measurable (S.indicator fun cy : (Fin M → Fin n → ℂ) × (Fin n → ℂ) ↦
      ENNReal.ofReal (awgnChannelDensity n (c • cy.1 b₀) cy.2)) := by
    refine Measurable.indicator (Measurable.ennreal_ofReal ?_) hS
    change Measurable (Function.uncurry (awgnChannelDensity n) ∘
      fun cy : (Fin M → Fin n → ℂ) × (Fin n → ℂ) ↦ (c • cy.1 b₀, cy.2))
    exact hw.1.comp
      (((measurable_const_smul c).comp ((measurable_pi_apply b₀).comp measurable_fst)).prodMk
        measurable_snd)
  rw [lintegral_prod _ hind_meas.aemeasurable]
  refine lintegral_congr fun C ↦ ?_
  rw [awgnInputMeasure_def, show ((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = 1 by simp,
    properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one,
    properComplexGaussianPDF_eq_ofReal,
    withDensity_apply _ ((hS.preimage hadd_meas).preimage measurable_prodMk_left),
    ← lintegral_indicator ((hS.preimage hadd_meas).preimage measurable_prodMk_left)]
  let g : (Fin n → ℂ) → ℝ≥0∞ :=
    (Prod.mk C ⁻¹' S).indicator fun y ↦ ENNReal.ofReal (awgnChannelDensity n (c • C b₀) y)
  have hpt : ∀ z : Fin n → ℂ,
      (Prod.mk C ⁻¹' (addC ⁻¹' S)).indicator
        (fun z ↦ ENNReal.ofReal (properComplexGaussianPDFReal 0 1 z)) z = g (c • C b₀ + z) :=
    fun z ↦ by
      have hpdf : properComplexGaussianPDFReal 0 (1 : Matrix (Fin n) (Fin n) ℂ) z =
          awgnChannelDensity n (c • C b₀) (c • C b₀ + z) := by
        rw [awgnChannelDensity_def, properComplexGaussianPDFReal_one 0 z,
          properComplexGaussianPDFReal_one (c • C b₀) (c • C b₀ + z)]; simp
      dsimp only [g, addC]
      by_cases hmem : (C, c • C b₀ + z) ∈ S
      · have hm1 : z ∈ Prod.mk C ⁻¹' (addC ⁻¹' S) := hmem
        have hm2 : c • C b₀ + z ∈ Prod.mk C ⁻¹' S := hmem
        rw [indicator_of_mem hm1, indicator_of_mem hm2, hpdf]
      · have hm1 : z ∉ Prod.mk C ⁻¹' (addC ⁻¹' S) := hmem
        have hm2 : c • C b₀ + z ∉ Prod.mk C ⁻¹' S := hmem
        rw [indicator_of_notMem hm1, indicator_of_notMem hm2]
  simp_rw [hpt]; rw [lintegral_add_left_eq_self g (c • C b₀)]
  refine lintegral_congr fun y ↦ ?_
  dsimp only [g]
  by_cases hy : (C, y) ∈ S
  · have hy' : y ∈ Prod.mk C ⁻¹' S := hy; rw [indicator_of_mem hy', indicator_of_mem hy]
  · have hy' : y ∉ Prod.mk C ⁻¹' S := hy; rw [indicator_of_notMem hy', indicator_of_notMem hy]

/-- Shared Gaussian normalization of
`(C j, sC⁻¹ • (aj • C j b₀ + ((∑ k ∈ S, ak k • C k (b k)) + Z)))` when `j ∉ S`. -/
theorem map_genieNormalizedCodeOut {K m n : ℕ} (b : Fin K → Fin (2 ^ m)) (j : Fin K)
    {S : Finset (Fin K)} (hjS : j ∉ S) (aj : ℂ) (ak : Fin K → ℂ) (b₀ : Fin (2 ^ m)) :
    let σW : ℝ := 1 + ∑ k ∈ S, ‖ak k‖ ^ 2
    let sC : ℂ := ((Real.sqrt σW : ℝ) : ℂ)
    let c : ℂ := aj / sC
    ((pdsCodebooksMeasure K m n).prod (awgnInputMeasure n 1)).map
      (fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
        (cz.1 j, sC⁻¹ • (aj • cz.1 j b₀ + ((∑ k ∈ S, ak k • cz.1 k (b k)) + cz.2)))) =
      jointCodeOutMeasure (2 ^ m) (awgnInputMeasure n 1) volume
        (fun x y ↦ awgnChannelDensity n (c • x) y) b₀ := by
  intro σW sC c
  have hσW_pos : 0 < σW :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsR_pos : 0 < Real.sqrt σW := Real.sqrt_pos.mpr hσW_pos
  let step1 : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
      (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) :=
    fun cz ↦ (cz.1 j, (∑ k ∈ S, ak k • cz.1 k (b k)) + cz.2)
  let step2 : (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
      (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) := Prod.map id (sC⁻¹ • ·)
  let step3 : (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) →
      (Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) := fun cw ↦ (cw.1, c • cw.1 b₀ + cw.2)
  have hm1 : Measurable step1 :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk
      ((Finset.measurable_sum _ fun k _ ↦ (measurable_const_smul (ak k)).comp
        ((measurable_pi_apply (b k)).comp ((measurable_pi_apply k).comp measurable_fst))).add
          measurable_snd)
  have hm2 : Measurable step2 := measurable_id.prodMap (measurable_const_smul sC⁻¹)
  have hm3 : Measurable step3 :=
    measurable_fst.prodMk (((measurable_const_smul c).comp
      ((measurable_pi_apply b₀).comp measurable_fst)).add measurable_snd)
  have hfun : (fun cz : (Fin K → Fin (2 ^ m) → Fin n → ℂ) × (Fin n → ℂ) ↦
      (cz.1 j, sC⁻¹ • (aj • cz.1 j b₀ + ((∑ k ∈ S, ak k • cz.1 k (b k)) + cz.2)))) =
      step3 ∘ step2 ∘ step1 := by
    ext cz : 1; dsimp [step3, step2, step1]
    congr 1; rw [smul_add, smul_smul, inv_mul_eq_div]
  have hinv_sq : ‖sC⁻¹‖ ^ 2 * σW = 1 := by
    dsimp [sC]; rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsR_pos.le, inv_pow,
      Real.sq_sqrt hσW_pos.le, inv_mul_cancel₀ hσW_pos.ne']
  rw [hfun, ← Measure.map_map hm3 (hm2.comp hm1), ← Measure.map_map hm2 hm1,
    map_codeAndInterference b j hjS ak]
  dsimp only [step2]
  rw [← Measure.map_prod_map _ _ measurable_id (measurable_const_smul sC⁻¹), Measure.map_id,
    map_smul_awgnInputMeasure n hσW_pos.le sC⁻¹, hinv_sq, map_addSmulCode_eq_jointCodeOutMeasure]

private def codeDistSq {M n : ℕ} (a : ℂ) (C : Fin M → Fin n → ℂ) (y : Fin n → ℂ) (b : Fin M) :
    ℝ := ∑ t : Fin n, ‖y t - a * C b t‖ ^ 2

/-- Canonical Euclidean minimum-distance decoder on `Fin M` (`[NeZero M]`, `main.tex:527`). -/
def minDistDecoder {M n : ℕ} [NeZero M] (a : ℂ) (C : Fin M → Fin n → ℂ) (y : Fin n → ℂ) :
    Fin M :=
  let mval := Finset.univ.inf' Finset.univ_nonempty (codeDistSq a C y)
  let S := Finset.univ.filter fun b : Fin M ↦ codeDistSq a C y b ≤ mval
  have hS : S.Nonempty := by
    obtain ⟨b₀, hb₀, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (codeDistSq a C y)
    exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, heq.ge⟩⟩
  S.min' hS

private lemma minDistDecoder_eq_iff {M n : ℕ} [NeZero M] (a : ℂ) (C : Fin M → Fin n → ℂ)
    (y : Fin n → ℂ) (b : Fin M) :
    minDistDecoder a C y = b ↔
      (∀ b' : Fin M, codeDistSq a C y b ≤ codeDistSq a C y b') ∧
        (∀ b' : Fin M, b' < b → codeDistSq a C y b < codeDistSq a C y b') := by
  let mval := Finset.univ.inf' Finset.univ_nonempty (codeDistSq a C y)
  let S := Finset.univ.filter fun b' : Fin M ↦ codeDistSq a C y b' ≤ mval
  have hS : S.Nonempty := by
    obtain ⟨b₀, hb₀, heq⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (codeDistSq a C y)
    exact ⟨b₀, Finset.mem_filter.mpr ⟨hb₀, heq.ge⟩⟩
  change S.min' hS = b ↔ _
  constructor
  · rintro rfl
    have hle_m := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    refine ⟨fun b' ↦ hle_m.trans (Finset.inf'_le _ (Finset.mem_univ b')), fun b' hlt ↦ ?_⟩
    by_contra hnot
    exact not_le_of_gt hlt (Finset.min'_le S b'
      (Finset.mem_filter.mpr ⟨Finset.mem_univ b', (not_lt.mp hnot).trans hle_m⟩))
  · rintro ⟨hle, hlt⟩
    have hb_mem : b ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ b, Finset.le_inf' Finset.univ_nonempty _ fun b' _ ↦ hle b'⟩
    rcases (Finset.min'_le S b hb_mem).eq_or_lt with heq | hstrict
    · exact heq
    · have h1 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2.trans
        (Finset.inf'_le _ (Finset.mem_univ b))
      exact absurd (hlt _ hstrict) (not_lt_of_ge h1)

theorem measurable_uncurry_minDistDecoder {M n : ℕ} [NeZero M] :
    Measurable fun acy : ℂ × (Fin M → Fin n → ℂ) × (Fin n → ℂ) ↦
      minDistDecoder acy.1 acy.2.1 acy.2.2 := by
  classical
  let f : ℂ × (Fin M → Fin n → ℂ) × (Fin n → ℂ) → Fin M :=
    fun acy ↦ minDistDecoder acy.1 acy.2.1 acy.2.2
  have hd_meas : ∀ b' : Fin M, Measurable fun acy : ℂ × (Fin M → Fin n → ℂ) × (Fin n → ℂ) ↦
      codeDistSq acy.1 acy.2.1 acy.2.2 b' := fun _ ↦ by dsimp [codeDistSq]; fun_prop
  have hsing : ∀ b : Fin M, MeasurableSet (f ⁻¹' {b}) := fun b ↦ by
    rw [show f ⁻¹' {b} =
      (⋂ b' : Fin M, {acy | codeDistSq acy.1 acy.2.1 acy.2.2 b ≤
        codeDistSq acy.1 acy.2.1 acy.2.2 b'}) ∩
      (⋂ b' ∈ Finset.univ.filter (· < b), {acy | codeDistSq acy.1 acy.2.1 acy.2.2 b <
        codeDistSq acy.1 acy.2.1 acy.2.2 b'}) by ext acy; simp [f, minDistDecoder_eq_iff]]
    exact (MeasurableSet.iInter fun b' ↦ measurableSet_le (hd_meas b) (hd_meas b')).inter
      (Finset.measurableSet_biInter _ fun b' _ ↦ measurableSet_lt (hd_meas b) (hd_meas b'))
  intro T _
  rw [show f ⁻¹' T = ⋃ b ∈ Finset.univ.filter (· ∈ T), f ⁻¹' {b} by ext; simp]
  exact Finset.measurableSet_biUnion _ fun b _ ↦ hsing b

theorem isMinDistDecoder_minDistDecoder {M n : ℕ} [NeZero M] (a : ℂ) :
    IsMinDistDecoder a (minDistDecoder (M := M) (n := n) a) := by
  refine ⟨?_, fun C y b ↦ ((minDistDecoder_eq_iff a C y (minDistDecoder a C y)).mp rfl).1 b⟩
  change Measurable ((fun acy : ℂ × (Fin M → Fin n → ℂ) × (Fin n → ℂ) ↦
    minDistDecoder acy.1 acy.2.1 acy.2.2) ∘ fun cy ↦ (a, cy))
  exact measurable_uncurry_minDistDecoder.comp (measurable_const.prodMk measurable_id)

end GaussianLawsAndMinDist

end Papers.arxiv_2602_24225
