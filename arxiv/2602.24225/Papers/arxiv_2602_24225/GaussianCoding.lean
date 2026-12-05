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

public import Papers.arxiv_2602_24225.ErrorBounds
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Random Coding Bounds and Complex AWGN Error Exponent

This module formalizes the continuous-density random channel coding model, maximum-likelihood (ML)
decoding, Gallager's random-coding bound, Shannon's information-density achievability bound, and
their specialization to the complex additive white Gaussian noise (AWGN) channel — proving the
Euclidean minimum-distance ML decoder equivalence, completed-square isotropic complex Gaussian
integrals, induced AWGN output density and measure, and the non-asymptotic error-exponent bound
under standard Lean axioms, following Sections I–II and Appendix B of Adeel Mahmood, *"Weighted
Unequal Error Protection over a Rayleigh Fading Channel"* (`arXiv:2602.24225v2`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_24225

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. General continuous-density random coding, Gallager bound, and Shannon bound -/

section GeneralRandomCoding

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable nonnegative channel transition density `w : X → Y → ℝ` whose slices are
`ν`-integrable and integrate to `1`. -/
def IsChannelDensity (ν : Measure Y) (w : X → Y → ℝ) : Prop :=
  Measurable (Function.uncurry w) ∧ (∀ x y, 0 ≤ w x y) ∧
    (∀ x, Integrable (w x) ν) ∧ ∀ x, ∫ y, w x y ∂ν = 1

@[simp]
theorem isChannelDensity_iff (ν : Measure Y) (w : X → Y → ℝ) :
    IsChannelDensity ν w ↔
      Measurable (Function.uncurry w) ∧ (∀ x y, 0 ≤ w x y) ∧
        (∀ x, Integrable (w x) ν) ∧ ∀ x, ∫ y, w x y ∂ν = 1 := Iff.rfl

/-- Channel transition law `W(· | x)` with density `w x` relative to `ν`. -/
def channelLaw (ν : Measure Y) (w : X → Y → ℝ) (x : X) : Measure Y :=
  ν.withDensity fun y ↦ ENNReal.ofReal (w x y)

omit [MeasurableSpace X] in
theorem channelLaw_def (ν : Measure Y) (w : X → Y → ℝ) (x : X) :
    channelLaw ν w x = ν.withDensity fun y ↦ ENNReal.ofReal (w x y) := rfl

/-- Induced output density `(Pbar W)(y) = ∫ x, w x y ∂Pbar` (`main.tex:637`). -/
def outputDensity (Pbar : Measure X) (w : X → Y → ℝ) (y : Y) : ℝ :=
  ∫ x, w x y ∂Pbar

omit [MeasurableSpace Y] in
theorem outputDensity_def (Pbar : Measure X) (w : X → Y → ℝ) (y : Y) :
    outputDensity Pbar w y = ∫ x, w x y ∂Pbar := rfl

omit [MeasurableSpace Y] in
theorem outputDensity_nonneg (Pbar : Measure X) {w : X → Y → ℝ} (hw : ∀ x y, 0 ≤ w x y) (y : Y) :
    0 ≤ outputDensity Pbar w y :=
  integral_nonneg fun x ↦ hw x y

/-- Joint input-output distribution `Pbar ∘ W` on `X × Y` (`main.tex:637`). -/
def jointInputOutputMeasure (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ) :
    Measure (X × Y) :=
  (Pbar.prod ν).withDensity fun xy ↦ ENNReal.ofReal (w xy.1 xy.2)

theorem jointInputOutputMeasure_def (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ) :
    jointInputOutputMeasure Pbar ν w =
      (Pbar.prod ν).withDensity fun xy ↦ ENNReal.ofReal (w xy.1 xy.2) := rfl

/-- Induced output distribution `Pbar W` on `Y` (`main.tex:637`). -/
def outputMeasure (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ) : Measure Y :=
  ν.withDensity fun y ↦ ENNReal.ofReal (outputDensity Pbar w y)

theorem outputMeasure_def (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ) :
    outputMeasure Pbar ν w = ν.withDensity fun y ↦ ENNReal.ofReal (outputDensity Pbar w y) := rfl

/-- Joint distribution of an i.i.d. `Pbar` codebook `C : Fin M → X` and channel output `Y`
when message `b : Fin M` is transmitted. -/
def jointCodeOutMeasure (M : ℕ) (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ)
    (b : Fin M) : Measure ((Fin M → X) × Y) :=
  ((Measure.pi fun _ : Fin M ↦ Pbar).prod ν).withDensity
    fun cy ↦ ENNReal.ofReal (w (cy.1 b) cy.2)

theorem jointCodeOutMeasure_def (M : ℕ) (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ)
    (b : Fin M) :
    jointCodeOutMeasure M Pbar ν w b =
      ((Measure.pi fun _ : Fin M ↦ Pbar).prod ν).withDensity
        fun cy ↦ ENNReal.ofReal (w (cy.1 b) cy.2) := rfl

/-- A measurable maximum-likelihood (ML) channel decoder `g : (Fin M → X) → Y → Fin M` chooses a
message index maximizing `w (C b) y`. -/
def IsChannelMLDecoder {M : ℕ} (w : X → Y → ℝ) (g : (Fin M → X) → Y → Fin M) : Prop :=
  Measurable (Function.uncurry g) ∧
    ∀ (C : Fin M → X) (y : Y) (b : Fin M), w (C b) y ≤ w (C (g C y)) y

@[simp]
theorem isChannelMLDecoder_iff {M : ℕ} (w : X → Y → ℝ) (g : (Fin M → X) → Y → Fin M) :
    IsChannelMLDecoder w g ↔
      Measurable (Function.uncurry g) ∧
        ∀ (C : Fin M → X) (y : Y) (b : Fin M), w (C b) y ≤ w (C (g C y)) y := Iff.rfl

/-- Ensemble-average ML decoding error probability of an `M`-codeword i.i.d. `Pbar` random code
under uniform message selection on `Fin M`. -/
def avgRandomCodeErrProb (M : ℕ) (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ)
    (g : (Fin M → X) → Y → Fin M) : ℝ :=
  (1 / (M : ℝ)) * ∑ b : Fin M, (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b}

theorem avgRandomCodeErrProb_def (M : ℕ) (Pbar : Measure X) (ν : Measure Y) (w : X → Y → ℝ)
    (g : (Fin M → X) → Y → Fin M) :
    avgRandomCodeErrProb M Pbar ν w g =
      (1 / (M : ℝ)) * ∑ b : Fin M, (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b} :=
  rfl

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 :=
  (measureReal_mono (Set.subset_univ s)).trans_eq probReal_univ

private lemma isProbabilityMeasure_withDensity_ofReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {f : α → ℝ} (hf_nn : ∀ a, 0 ≤ f a) (hf_int : Integrable f μ)
    (hf1 : ∫ a, f a ∂μ = 1) :
    IsProbabilityMeasure (μ.withDensity fun a ↦ ENNReal.ofReal (f a)) := by
  constructor
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn), hf1, ENNReal.ofReal_one]

private lemma measurable_outputDensity (Pbar : Measure X) [SFinite Pbar] {w : X → Y → ℝ}
    (hw : Measurable (Function.uncurry w)) : Measurable (outputDensity Pbar w) :=
  hw.stronglyMeasurable.integral_prod_left.measurable

private lemma integrable_uncurry_of_isChannelDensity (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w) :
    Integrable (Function.uncurry w) (Pbar.prod ν) := by
  rw [integrable_prod_iff hw.1.aestronglyMeasurable]
  refine ⟨Eventually.of_forall hw.2.2.1, ?_⟩
  have heq : (fun x ↦ ∫ y, ‖w x y‖ ∂ν) = fun _ ↦ (1 : ℝ) := by
    ext x; simp_rw [Real.norm_of_nonneg (hw.2.1 x _)]; exact hw.2.2.2 x
  exact heq ▸ integrable_const 1

private lemma integrable_code_uncurry {M : ℕ} (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w) (b : Fin M) :
    Integrable (fun cy : (Fin M → X) × Y ↦ w (cy.1 b) cy.2)
      ((Measure.pi fun _ : Fin M ↦ Pbar).prod ν) := by
  have hm : Measurable fun cy : (Fin M → X) × Y ↦ w (cy.1 b) cy.2 := by
    change Measurable (Function.uncurry w ∘ fun cy : (Fin M → X) × Y ↦ (cy.1 b, cy.2))
    exact hw.1.comp (((measurable_pi_apply b).comp measurable_fst).prodMk measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun C ↦ hw.2.2.1 (C b), ?_⟩
  have heq : (fun C : Fin M → X ↦ ∫ y, ‖w (C b) y‖ ∂ν) = fun _ ↦ (1 : ℝ) := by
    ext C; simp_rw [Real.norm_of_nonneg (hw.2.1 (C b) _)]; exact hw.2.2.2 (C b)
  exact heq ▸ integrable_const 1

private lemma integrable_outputDensity (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w) :
    Integrable (outputDensity Pbar w) ν :=
  (integrable_uncurry_of_isChannelDensity Pbar ν hw).integral_prod_right

private lemma integral_outputDensity_eq_one (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w) :
    ∫ y, outputDensity Pbar w y ∂ν = 1 := by
  have hint := integrable_uncurry_of_isChannelDensity Pbar ν hw
  change (∫ y, ∫ x, Function.uncurry w (x, y) ∂Pbar ∂ν) = 1
  rw [← integral_prod_symm (Function.uncurry w) hint, integral_prod _ hint]
  simp_rw [Function.uncurry_apply_pair, hw.2.2.2, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

theorem isProbabilityMeasure_channelLaw {ν : Measure Y} {w : X → Y → ℝ}
    (hw : IsChannelDensity ν w) (x : X) : IsProbabilityMeasure (channelLaw ν w x) :=
  isProbabilityMeasure_withDensity_ofReal ν (hw.2.1 x) (hw.2.2.1 x) (hw.2.2.2 x)

theorem isProbabilityMeasure_outputMeasure (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w) :
    IsProbabilityMeasure (outputMeasure Pbar ν w) :=
  isProbabilityMeasure_withDensity_ofReal ν (outputDensity_nonneg Pbar hw.2.1)
    (integrable_outputDensity Pbar ν hw) (integral_outputDensity_eq_one Pbar ν hw)

theorem isProbabilityMeasure_jointInputOutputMeasure (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w) :
    IsProbabilityMeasure (jointInputOutputMeasure Pbar ν w) := by
  have hint := integrable_uncurry_of_isChannelDensity Pbar ν hw
  refine isProbabilityMeasure_withDensity_ofReal (Pbar.prod ν) (fun xy ↦ hw.2.1 xy.1 xy.2) hint ?_
  rw [show (fun a : X × Y ↦ w a.1 a.2) = Function.uncurry w from rfl, integral_prod _ hint]
  simp_rw [Function.uncurry_apply_pair, hw.2.2.2, integral_const, probReal_univ, smul_eq_mul,
    one_mul]

theorem isProbabilityMeasure_jointCodeOutMeasure (M : ℕ) (Pbar : Measure X)
    [IsProbabilityMeasure Pbar] (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ}
    (hw : IsChannelDensity ν w) (b : Fin M) :
    IsProbabilityMeasure (jointCodeOutMeasure M Pbar ν w b) := by
  have hint := integrable_code_uncurry Pbar ν hw b
  refine isProbabilityMeasure_withDensity_ofReal _ (fun cy ↦ hw.2.1 (cy.1 b) cy.2) hint ?_
  rw [integral_prod _ hint]
  simp_rw [hw.2.2.2, integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma avgRandomCodeErrProb_le_of_forall {M : ℕ} (hM : 0 < M) (Pbar : Measure X)
    (ν : Measure Y) (w : X → Y → ℝ) (g : (Fin M → X) → Y → Fin M) {B : ℝ}
    (hB : ∀ b : Fin M, (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b} ≤ B) :
    avgRandomCodeErrProb M Pbar ν w g ≤ B := by
  rw [avgRandomCodeErrProb, one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr hM)]
  refine (Finset.sum_le_sum fun b _ ↦ hB b).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma natCast_two_pow_sub_one_le (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((m : ℝ) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans_eq ?_
  rw [mul_div_cancel₀ _ hn_pos.ne', Real.rpow_natCast]
  push_cast; rfl

theorem avgRandomCodeErrProb_le_one (M : ℕ) (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w)
    (g : (Fin M → X) → Y → Fin M) :
    avgRandomCodeErrProb M Pbar ν w g ≤ 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [avgRandomCodeErrProb]
  · refine avgRandomCodeErrProb_le_of_forall hM Pbar ν w g fun b ↦ ?_
    have := isProbabilityMeasure_jointCodeOutMeasure M Pbar ν hw b
    exact measureReal_le_one_of_prob _ _

private def rivalSet {M : ℕ} (w : X → Y → ℝ) (b : Fin M) :
    Set ((X × Y) × (∀ _ : {i : Fin M // ¬ i = b}, X)) :=
  {xyr | ∃ i : {i : Fin M // ¬ i = b}, w xyr.1.1 xyr.1.2 ≤ w (xyr.2 i) xyr.1.2}

private lemma measurableSet_rivalSet {M : ℕ} {w : X → Y → ℝ} (hw : Measurable (Function.uncurry w))
    (b : Fin M) : MeasurableSet (rivalSet w b) := by
  have heq : rivalSet w b = ⋃ i : {i : Fin M // ¬ i = b},
      {xyr : (X × Y) × (∀ _ : {i : Fin M // ¬ i = b}, X) |
        w xyr.1.1 xyr.1.2 ≤ w (xyr.2 i) xyr.1.2} := by ext xyr; simp [rivalSet]
  rw [heq]
  refine MeasurableSet.iUnion fun i ↦ measurableSet_le ?_ ?_
  · change Measurable (Function.uncurry w ∘ Prod.fst)
    exact hw.comp measurable_fst
  · change Measurable
      (Function.uncurry w ∘ fun xyr : (X × Y) × ({i : Fin M // ¬ i = b} → X) ↦ (xyr.2 i, xyr.1.2))
    exact hw.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
      (measurable_snd.comp measurable_fst))

private def rivalTailProb {M : ℕ} (Pbar : Measure X) (w : X → Y → ℝ) (b : Fin M) (xy : X × Y) :
    ℝ :=
  (Measure.pi fun _ : {i : Fin M // ¬ i = b} ↦ Pbar).real
    {Cr | ∃ i : {i : Fin M // ¬ i = b}, w xy.1 xy.2 ≤ w (Cr i) xy.2}

private lemma measurable_rivalTailProb {M : ℕ} (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    {w : X → Y → ℝ} (hw : Measurable (Function.uncurry w)) (b : Fin M) :
    Measurable (rivalTailProb Pbar w b) :=
  (measurable_measure_prodMk_left (measurableSet_rivalSet hw b)).ennreal_toReal

private lemma codeErr_le_integral_rivalProb {M : ℕ} (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w)
    {g : (Fin M → X) → Y → Fin M} (hg : IsChannelMLDecoder w g) (b : Fin M) :
    (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b} ≤
      ∫ xy, rivalTailProb Pbar w b xy ∂(jointInputOutputMeasure Pbar ν w) := by
  have := isProbabilityMeasure_jointCodeOutMeasure M Pbar ν hw b
  let pEq : Fin M → Prop := (· = b)
  let μEq := @Measure.pi {i : Fin M // pEq i} (fun _ ↦ X) (Subtype.fintype pEq) _ fun _ ↦ Pbar
  let μRest := Measure.pi fun _ : {i : Fin M // ¬ pEq i} ↦ Pbar
  have hR_meas := measurableSet_rivalSet hw.1 b
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ X) pEq
  let eU : (∀ _ : {i : Fin M // pEq i}, X) ≃ᵐ X :=
    MeasurableEquiv.piUnique (fun _ : {i : Fin M // pEq i} ↦ X)
  let eCode : (Fin M → X) ≃ᵐ X × (∀ _ : {i : Fin M // ¬ pEq i}, X) :=
    e1.trans (eU.prodCongr (.refl _))
  let eSwap : ((X × (∀ _ : {i : Fin M // ¬ pEq i}, X)) × Y) ≃ᵐ
      ((X × Y) × (∀ _ : {i : Fin M // ¬ pEq i}, X)) :=
    MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl X).prodCongr MeasurableEquiv.prodComm)
      |>.trans MeasurableEquiv.prodAssoc.symm
  let eAll : ((Fin M → X) × Y) ≃ᵐ ((X × Y) × (∀ _ : {i : Fin M // ¬ pEq i}, X)) :=
    (eCode.prodCongr (.refl Y)).trans eSwap
  have hmp_u : MeasurePreserving eU μEq Pbar := by
    let : Fintype {i : Fin M // pEq i} := Subtype.fintype pEq
    exact measurePreserving_piUnique (fun _ : {i : Fin M // pEq i} ↦ Pbar)
  have hmp_code : MeasurePreserving eCode (Measure.pi fun _ : Fin M ↦ Pbar) (Pbar.prod μRest) :=
    (hmp_u.prod (MeasurePreserving.id μRest)).comp
      (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin M ↦ Pbar) pEq)
  have hmp_swap : MeasurePreserving eSwap ((Pbar.prod μRest).prod ν) ((Pbar.prod ν).prod μRest) :=
    (measurePreserving_prodAssoc (μa := Pbar) (μb := ν) (μc := μRest)).symm.comp
      (((MeasurePreserving.id Pbar).prod
        (Measure.measurePreserving_swap (μ := μRest) (ν := ν))).comp
        (measurePreserving_prodAssoc (μa := Pbar) (μb := μRest) (μc := ν)))
  have hmp_all : MeasurePreserving eAll
      ((Measure.pi fun _ : Fin M ↦ Pbar).prod ν) ((Pbar.prod ν).prod μRest) :=
    hmp_swap.comp (hmp_code.prod (MeasurePreserving.id ν))
  let E : Set ((Fin M → X) × Y) := eAll ⁻¹' rivalSet w b
  have hE_meas : MeasurableSet E := hR_meas.preimage eAll.measurable
  have hsub : {cy : (Fin M → X) × Y | g cy.1 cy.2 ≠ b} ⊆ E := fun cy hne ↦
    ⟨⟨g cy.1 cy.2, hne⟩, hg.2 cy.1 cy.2 b⟩
  refine (measureReal_mono hsub).trans (le_of_eq ?_)
  rw [jointCodeOutMeasure,
    measureReal_withDensity_ofReal (ae_of_all _ fun cy ↦ hw.2.1 (cy.1 b) cy.2)
      hE_meas (integrable_code_uncurry Pbar ν hw b).aemeasurable.restrict,
      ← integral_indicator hE_meas]
  let φ : ((X × Y) × (∀ _ : {i : Fin M // ¬ pEq i}, X)) → ℝ :=
    (rivalSet w b).indicator fun xyr ↦ w xyr.1.1 xyr.1.2
  have he1 : ∀ (C : Fin M → X) (y : Y), (eAll (C, y)).1 = (C b, y) := fun _ _ ↦ rfl
  have hcomp_φ : (fun cy ↦ E.indicator (fun cy ↦ w (cy.1 b) cy.2) cy) = fun cy ↦ φ (eAll cy) := by
    ext ⟨C, y⟩
    dsimp only [φ]
    by_cases hmem : eAll (C, y) ∈ rivalSet w b
    · have hmE : (C, y) ∈ E := hmem
      rw [indicator_of_mem hmE, indicator_of_mem hmem, he1]
    · have hmE : (C, y) ∉ E := hmem
      rw [indicator_of_notMem hmE, indicator_of_notMem hmem]
  rw [hcomp_φ, hmp_all.integral_comp eAll.measurableEmbedding φ]
  have hφ_int : Integrable φ ((Pbar.prod ν).prod μRest) := by
    refine Integrable.indicator ?_ hR_meas
    have hm2 : Measurable fun xyr : (X × Y) × (∀ _ : {i : Fin M // ¬ pEq i}, X) ↦
        w xyr.1.1 xyr.1.2 := by
      change Measurable (Function.uncurry w ∘ Prod.fst)
      exact hw.1.comp measurable_fst
    rw [integrable_prod_iff hm2.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun xy ↦ integrable_const (w xy.1 xy.2), ?_⟩
    have heq : (fun xy : X × Y ↦ ∫ _Cr, ‖w xy.1 xy.2‖ ∂μRest) = Function.uncurry w := by
      ext ⟨x, y⟩; simp [Real.norm_of_nonneg (hw.2.1 x y)]
    exact heq ▸ integrable_uncurry_of_isChannelDensity Pbar ν hw
  rw [integral_prod _ hφ_int]
  have hslice : ∀ xy : X × Y,
      (∫ Cr, φ (xy, Cr) ∂μRest) = w xy.1 xy.2 * rivalTailProb Pbar w b xy := by
    intro xy
    let Sxy : Set (∀ _ : {i : Fin M // ¬ pEq i}, X) := Prod.mk xy ⁻¹' rivalSet w b
    have hSxy_meas : MeasurableSet Sxy := hR_meas.preimage measurable_prodMk_left
    have hind : (fun Cr ↦ φ (xy, Cr)) = Sxy.indicator fun _ ↦ w xy.1 xy.2 := by
      ext Cr
      dsimp only [φ]
      by_cases hCr : (xy, Cr) ∈ rivalSet w b
      · have hCr' : Cr ∈ Sxy := hCr
        rw [indicator_of_mem hCr, indicator_of_mem hCr']
      · have hCr' : Cr ∉ Sxy := hCr
        rw [indicator_of_notMem hCr, indicator_of_notMem hCr']
    rw [hind, integral_indicator hSxy_meas, setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  simp_rw [hslice]
  rw [jointInputOutputMeasure, show (fun xy : X × Y ↦ ENNReal.ofReal (w xy.1 xy.2)) =
    (fun xy ↦ ENNReal.ofReal (Function.uncurry w xy)) from rfl,
    integral_withDensity_ofReal hw.1.aemeasurable (ae_of_all _ fun xy ↦ hw.2.1 xy.1 xy.2)]
  simp only [Function.uncurry, smul_eq_mul]

private lemma rivalProb_le_card_mul {M : ℕ} (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    {w : X → Y → ℝ} (hw : Measurable (Function.uncurry w)) (b : Fin M) (x : X) (y : Y) :
    rivalTailProb Pbar w b (x, y) ≤ ((M - 1 : ℕ) : ℝ) * Pbar.real {x' : X | w x y ≤ w x' y} := by
  let S : {i : Fin M // ¬ i = b} → Set (∀ _ : {i : Fin M // ¬ i = b}, X) :=
    fun i ↦ {Cr | w x y ≤ w (Cr i) y}
  have hU : {Cr : ∀ _ : {i : Fin M // ¬ i = b}, X | ∃ i, w x y ≤ w (Cr i) y} =
      ⋃ i ∈ (Finset.univ : Finset {i : Fin M // ¬ i = b}), S i := by ext Cr; simp [S]
  rw [rivalTailProb, hU]
  refine (measureReal_biUnion_finset_le _ _).trans (le_of_eq ?_)
  have hms : MeasurableSet {x' : X | w x y ≤ w x' y} := by
    refine measurableSet_le measurable_const ?_
    change Measurable (Function.uncurry w ∘ fun x' : X ↦ (x', y))
    exact hw.comp (measurable_id.prodMk measurable_const)
  have hterm : ∀ i : {i : Fin M // ¬ i = b},
      (Measure.pi fun _ : {j : Fin M // ¬ j = b} ↦ Pbar).real (S i) =
        Pbar.real {x' : X | w x y ≤ w x' y} := fun i ↦ by
    simp only [Measure.real, S]
    rw [← (measurePreserving_eval (fun _ : {j : Fin M // ¬ j = b} ↦ Pbar) i).measure_preimage
      hms.nullMeasurableSet]
    rfl
  have hcard : Fintype.card {i : Fin M // ¬ i = b} = M - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]

private lemma rpow_le_one_add_mul {u θ : ℝ} (hu : 0 ≤ u) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    u ^ θ ≤ (1 - θ) + θ * u := by
  simpa using Real.geom_mean_le_arith_mean2_weighted (by linarith : 0 ≤ 1 - θ) hθ0 zero_le_one hu
    (by ring)

/-- Per-message Gallager bound for any continuous-density channel (`IsChannelDensity ν w`), any
measurable ML decoder `g`, any `λ ∈ [0, 1]`, and `(M - 1 : ℝ) ≤ 2 ^ (n * R)`. -/
theorem gallager_bound_msg_rpow {M n : ℕ} (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w)
    {g : (Fin M → X) → Y → Fin M} (hg : IsChannelMLDecoder w g)
    {R lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) (hM : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    (b : Fin M) :
    (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b} ≤
      (2 : ℝ) ^ ((n : ℝ) * lam * R) *
        ∫ y, (∫ x, (w x y / outputDensity Pbar w y) ^ (1 / (1 + lam)) ∂Pbar) ^ (1 + lam)
          ∂(outputMeasure Pbar ν w) := by
  set θ : ℝ := 1 / (1 + lam)
  have h1lam_pos : 0 < 1 + lam := by linarith [hlam.1]
  have hθ_pos : 0 < θ := div_pos one_pos h1lam_pos
  have hθ_le_one : θ ≤ 1 := div_le_one_of_le₀ (by linarith [hlam.1]) h1lam_pos.le
  let pFun := rivalTailProb Pbar w b
  have hp_meas : Measurable pFun := measurable_rivalTailProb Pbar hw.1 b
  have hp_nn : ∀ xy, 0 ≤ pFun xy := fun _ ↦ measureReal_nonneg
  have hp_le1 : ∀ xy, pFun xy ≤ 1 := fun _ ↦ measureReal_le_one_of_prob _ _
  have hw_int_prod := integrable_uncurry_of_isChannelDensity Pbar ν hw
  have hwp_int : Integrable (fun xy : X × Y ↦ w xy.1 xy.2 * pFun xy) (Pbar.prod ν) :=
    hw_int_prod.mono' (hw.1.mul hp_meas).aestronglyMeasurable (ae_of_all _ fun xy ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw.2.1 xy.1 xy.2) (hp_nn xy))]
      exact mul_le_of_le_one_right (hw.2.1 xy.1 xy.2) (hp_le1 xy))
  have hstep1 : (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b} ≤
      ∫ y, (∫ x, w x y * pFun (x, y) ∂Pbar) ∂ν := by
    refine (codeErr_le_integral_rivalProb Pbar ν hw hg b).trans (le_of_eq ?_)
    rw [jointInputOutputMeasure, show (fun xy : X × Y ↦ ENNReal.ofReal (w xy.1 xy.2)) =
      (fun xy ↦ ENNReal.ofReal (Function.uncurry w xy)) from rfl,
      integral_withDensity_ofReal hw.1.aemeasurable (ae_of_all _ fun xy ↦ hw.2.1 xy.1 xy.2)]
    simp only [Function.uncurry, smul_eq_mul]
    exact integral_prod_symm _ hwp_int
  let gy : Y → ℝ := fun y ↦ (∫ x, (w x y / outputDensity Pbar w y) ^ θ ∂Pbar) ^ (1 + lam)
  have hgy_meas : Measurable gy :=
    (((hw.1.div ((measurable_outputDensity Pbar hw.1).comp measurable_snd)).pow_const
      θ).stronglyMeasurable.integral_prod_left.measurable).pow_const (1 + lam)
  have hae_slice : ∀ᵐ y ∂ν, Integrable (fun x ↦ w x y) Pbar :=
    (integrable_prod_iff hw_int_prod.swap.aestronglyMeasurable).mp hw_int_prod.swap |>.1
  have hgy_bound_ae : ∀ᵐ y ∂ν,
      outputDensity Pbar w y * gy y ≤ outputDensity Pbar w y ∧
        (∫ x, w x y * pFun (x, y) ∂Pbar) ≤
          (2 : ℝ) ^ ((n : ℝ) * lam * R) * (outputDensity Pbar w y * gy y) := by
    filter_upwards [hae_slice] with y hint_y
    set qy : ℝ := outputDensity Pbar w y
    have hqy_nn : 0 ≤ qy := outputDensity_nonneg Pbar hw.2.1 y
    rcases hqy_nn.eq_or_lt with hqy0 | hqy_pos
    · have hz : ∀ᵐ x ∂Pbar, w x y = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x ↦ hw.2.1 x y) hint_y).mp hqy0.symm
      refine ⟨by rw [← hqy0]; simp, ?_⟩
      rw [integral_eq_zero_of_ae (hz.mono fun x hx ↦ by simp [hx]), ← hqy0]; simp
    · have hw_slice_meas : Measurable fun x : X ↦ w x y := by
        change Measurable (Function.uncurry w ∘ fun x : X ↦ (x, y))
        exact hw.1.comp (measurable_id.prodMk measurable_const)
      let uFun : X → ℝ := fun x ↦ (w x y / qy) ^ θ
      have hu_meas : Measurable uFun := (hw_slice_meas.div measurable_const).pow_const θ
      have hdom_int : Integrable (fun x ↦ (1 - θ) + θ * (w x y / qy)) Pbar :=
        (integrable_const (1 - θ)).add ((hint_y.div_const qy).const_mul θ)
      have hu_int : Integrable uFun Pbar :=
        hdom_int.mono' hu_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ by
          have hu_nn : 0 ≤ w x y / qy := div_nonneg (hw.2.1 x y) hqy_pos.le
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hu_nn θ)]
          exact rpow_le_one_add_mul hu_nn hθ_pos.le hθ_le_one)
      set Iy : ℝ := ∫ x, uFun x ∂Pbar
      have hIy_nn : 0 ≤ Iy := integral_nonneg fun x ↦
        Real.rpow_nonneg (div_nonneg (hw.2.1 x y) hqy_pos.le) θ
      have hIy_le_one : Iy ≤ 1 := by
        refine (integral_mono hu_int hdom_int fun x ↦
          rpow_le_one_add_mul (div_nonneg (hw.2.1 x y) hqy_pos.le) hθ_pos.le hθ_le_one).trans_eq ?_
        rw [integral_add (integrable_const _) ((hint_y.div_const qy).const_mul θ), integral_const,
          probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_div,
          show (∫ a, w a y ∂Pbar) = qy from rfl, div_self hqy_pos.ne']
        ring
      refine ⟨mul_le_of_le_one_right hqy_pos.le
        ((Real.rpow_le_rpow hIy_nn hIy_le_one h1lam_pos.le).trans_eq (Real.one_rpow _)), ?_⟩
      have hpt : ∀ x : X, w x y * pFun (x, y) ≤
          ((2 : ℝ) ^ ((n : ℝ) * lam * R) * qy * Iy ^ lam) * uFun x := by
        intro x
        rcases (hw.2.1 x y).eq_or_lt with hwx0 | hwx_pos
        · rw [← hwx0, zero_mul]; positivity
        · have hux_pos : 0 < uFun x := Real.rpow_pos_of_pos (div_pos hwx_pos hqy_pos) θ
          have hS_meas : MeasurableSet {x' : X | w x y ≤ w x' y} :=
            measurableSet_le measurable_const hw_slice_meas
          have hmarkov : Pbar.real {x' : X | w x y ≤ w x' y} ≤ Iy / uFun x := by
            rw [le_div_iff₀ hux_pos]
            calc Pbar.real {x' : X | w x y ≤ w x' y} * uFun x
                = ∫ _x' in {x' : X | w x y ≤ w x' y}, uFun x ∂Pbar := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ ∫ x' in {x' : X | w x y ≤ w x' y}, uFun x' ∂Pbar :=
                  setIntegral_mono_on (integrable_const _).integrableOn hu_int.integrableOn hS_meas
                    fun x' hx' ↦ Real.rpow_le_rpow (div_nonneg hwx_pos.le hqy_pos.le)
                      (div_le_div_of_nonneg_right hx' hqy_pos.le) hθ_pos.le
              _ ≤ Iy := setIntegral_le_integral hu_int
                  (ae_of_all _ fun x' ↦ Real.rpow_nonneg (div_nonneg (hw.2.1 x' y) hqy_pos.le) θ)
          have hrival : pFun (x, y) ≤ (2 : ℝ) ^ ((n : ℝ) * R) * (Iy / uFun x) :=
            (rivalProb_le_card_mul Pbar hw.1 b x y).trans <|
              (mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg _)).trans
                (mul_le_mul_of_nonneg_right hM (div_nonneg hIy_nn hux_pos.le))
          have hp_pow : pFun (x, y) ≤ ((2 : ℝ) ^ ((n : ℝ) * R) * (Iy / uFun x)) ^ lam := by
            rcases (hp_nn (x, y)).eq_or_lt with hp0 | hp_pos
            · rw [← hp0]; positivity
            · calc pFun (x, y) = pFun (x, y) ^ (1 - lam) * pFun (x, y) ^ lam := by
                    rw [← Real.rpow_add hp_pos]; ring_nf; exact (Real.rpow_one _).symm
                _ ≤ 1 ^ (1 - lam) * ((2 : ℝ) ^ ((n : ℝ) * R) * (Iy / uFun x)) ^ lam :=
                    mul_le_mul (Real.rpow_le_rpow (hp_nn _) (hp_le1 _) (sub_nonneg.mpr hlam.2))
                      (Real.rpow_le_rpow (hp_nn _) hrival hlam.1) (Real.rpow_nonneg (hp_nn _) _)
                      (by positivity)
                _ = ((2 : ℝ) ^ ((n : ℝ) * R) * (Iy / uFun x)) ^ lam := by
                    rw [Real.one_rpow, one_mul]
          have h2pow : ((2 : ℝ) ^ ((n : ℝ) * R)) ^ lam = (2 : ℝ) ^ ((n : ℝ) * lam * R) := by
            rw [← Real.rpow_mul zero_le_two]; congr 1; ring
          have hu_cancel : (w x y / qy) / (uFun x) ^ lam = uFun x := by
            have hbase_pos : 0 < w x y / qy := div_pos hwx_pos hqy_pos
            rw [div_eq_iff (Real.rpow_pos_of_pos hux_pos lam).ne']
            dsimp only [uFun]
            rw [← Real.rpow_mul hbase_pos.le, ← Real.rpow_add hbase_pos,
              show θ + θ * lam = 1 by dsimp [θ]; field_simp [h1lam_pos.ne'], Real.rpow_one]
          calc w x y * pFun (x, y)
              ≤ w x y * ((2 : ℝ) ^ ((n : ℝ) * R) * (Iy / uFun x)) ^ lam :=
                mul_le_mul_of_nonneg_left hp_pow hwx_pos.le
            _ = w x y * (((2 : ℝ) ^ ((n : ℝ) * R)) ^ lam * (Iy ^ lam / (uFun x) ^ lam)) := by
                rw [Real.mul_rpow (by positivity) (div_nonneg hIy_nn hux_pos.le),
                  Real.div_rpow hIy_nn hux_pos.le]
            _ = ((2 : ℝ) ^ ((n : ℝ) * lam * R) * qy * Iy ^ lam) *
                  ((w x y / qy) / (uFun x) ^ lam) := by
                rw [h2pow]; field_simp [hqy_pos.ne', (Real.rpow_pos_of_pos hux_pos lam).ne']
            _ = ((2 : ℝ) ^ ((n : ℝ) * lam * R) * qy * Iy ^ lam) * uFun x := by rw [hu_cancel]
      have hwp_slice : Integrable (fun x ↦ w x y * pFun (x, y)) Pbar :=
        hint_y.mono'
          ((hw_slice_meas.mul
            (hp_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg (hw.2.1 x y) (hp_nn (x, y)))]
            exact mul_le_of_le_one_right (hw.2.1 x y) (hp_le1 (x, y)))
      refine (integral_mono hwp_slice (hu_int.const_mul _) hpt).trans_eq ?_
      rw [integral_const_mul]
      have hIy_pow : Iy ^ lam * Iy = gy y := by
        change Iy ^ lam * Iy = Iy ^ (1 + lam)
        rcases hIy_nn.eq_or_lt with hIy0 | hIy_pos
        · rw [← hIy0, mul_zero, Real.zero_rpow h1lam_pos.ne']
        · rw [← Real.rpow_add_one hIy_pos.ne', add_comm]
      calc ((2 : ℝ) ^ ((n : ℝ) * lam * R) * qy * Iy ^ lam) * Iy
          = (2 : ℝ) ^ ((n : ℝ) * lam * R) * (qy * (Iy ^ lam * Iy)) := by ring
        _ = (2 : ℝ) ^ ((n : ℝ) * lam * R) * (qy * gy y) := by rw [hIy_pow]
  have hqgy_int : Integrable (fun y ↦ outputDensity Pbar w y * gy y) ν :=
    (integrable_outputDensity Pbar ν hw).mono'
      ((measurable_outputDensity Pbar hw.1).mul hgy_meas).aestronglyMeasurable
      (by filter_upwards [hgy_bound_ae] with y hy
          have hnn : 0 ≤ outputDensity Pbar w y * gy y :=
            mul_nonneg (outputDensity_nonneg Pbar hw.2.1 y) (Real.rpow_nonneg (integral_nonneg
              fun x ↦ Real.rpow_nonneg (div_nonneg (hw.2.1 x y)
                (outputDensity_nonneg Pbar hw.2.1 y)) θ) _)
          rw [Real.norm_of_nonneg hnn]
          exact hy.1)
  have hInt1 : Integrable (fun y ↦ ∫ x, w x y * pFun (x, y) ∂Pbar) ν := hwp_int.integral_prod_right
  refine hstep1.trans ?_
  refine (integral_mono_ae hInt1 (hqgy_int.const_mul _)
    (hgy_bound_ae.mono fun _ hy ↦ hy.2)).trans_eq ?_
  rw [integral_const_mul, outputMeasure, integral_withDensity_ofReal
    (measurable_outputDensity Pbar hw.1).aemeasurable
    (ae_of_all _ (outputDensity_nonneg Pbar hw.2.1))]
  simp_rw [smul_eq_mul]
  rfl

/-- **Lemma 14 (`\label{gallager_bound}`, `main.tex:2467–2474`)**: Ensemble-average random-coding
Gallager upper bound for a positive channel transition density `w` (`M = 2 ^ m`, `R = m / n`,
`1 ≤ n`, `λ ∈ [0, 1]`). -/
theorem gallager_bound {m n : ℕ} (hn : 1 ≤ n) (Pbar : Measure X) [IsProbabilityMeasure Pbar]
    (ν : Measure Y) [SigmaFinite ν] {w : X → Y → ℝ} (hw : IsChannelDensity ν w)
    (hw_pos : ∀ x y, 0 < w x y) {g : (Fin (2 ^ m) → X) → Y → Fin (2 ^ m)}
    (hg : IsChannelMLDecoder w g) {lam : ℝ} (hlam : lam ∈ Icc (0 : ℝ) 1) :
    let R : ℝ := (m : ℝ) / (n : ℝ)
    avgRandomCodeErrProb (2 ^ m) Pbar ν w g ≤
      (2 : ℝ) ^ ((n : ℝ) * lam * R) *
        ∫ y, (∫ x, Real.exp ((1 / (1 + lam)) * Real.log (w x y / outputDensity Pbar w y))
          ∂Pbar) ^ (1 + lam) ∂(outputMeasure Pbar ν w) := by
  intro R
  refine avgRandomCodeErrProb_le_of_forall (Nat.pos_of_ne_zero (by positivity)) Pbar ν w g
    fun b ↦ ?_
  refine (gallager_bound_msg_rpow Pbar ν hw hg hlam (natCast_two_pow_sub_one_le m hn) b).trans
    (le_of_eq ?_)
  congr 1
  have hw_swap := (integrable_uncurry_of_isChannelDensity Pbar ν hw).swap
  have hae_out : ∀ᵐ y ∂(outputMeasure Pbar ν w), Integrable (fun x ↦ w x y) Pbar :=
    withDensity_absolutelyContinuous ν _ ((integrable_prod_iff hw_swap.aestronglyMeasurable).mp
      hw_swap).1
  refine integral_congr_ae (hae_out.mono fun y hint_y ↦ ?_)
  have hqy_pos : 0 < outputDensity Pbar w y := by
    rw [outputDensity, integral_pos_iff_support_of_nonneg (fun x ↦ (hw_pos x y).le) hint_y]
    have hsupp : Function.support (fun x ↦ w x y) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun x ↦ (hw_pos x y).ne'
    rw [hsupp, measure_univ]
    exact zero_lt_one
  have hint_eq : (∫ x, (w x y / outputDensity Pbar w y) ^ (1 / (1 + lam)) ∂Pbar) =
      ∫ x, Real.exp ((1 / (1 + lam)) * Real.log (w x y / outputDensity Pbar w y)) ∂Pbar :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [Real.rpow_def_of_pos (div_pos (hw_pos x y) hqy_pos), mul_comm])
  dsimp only
  rw [hint_eq]

/-- Per-message Shannon achievability bound (`1 ≤ n`, `(M - 1 : ℝ) ≤ 2 ^ (n * R)`, any `κ : ℝ`). -/
theorem shannon_achievability_bound_msg {M n : ℕ} (hn : 1 ≤ n)
    (Pbar : Measure X) [IsProbabilityMeasure Pbar] (ν : Measure Y) [SigmaFinite ν]
    {w : X → Y → ℝ} (hw : IsChannelDensity ν w) {g : (Fin M → X) → Y → Fin M}
    (hg : IsChannelMLDecoder w g) {R : ℝ} (hM : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    (κ : ℝ) (b : Fin M) :
    (jointCodeOutMeasure M Pbar ν w b).real {cy | g cy.1 cy.2 ≠ b} ≤
      (jointInputOutputMeasure Pbar ν w).real
        {xy | (1 / (n : ℝ)) * Real.logb 2 (w xy.1 xy.2 / outputDensity Pbar w xy.2) ≤ R + κ} +
        (2 : ℝ) ^ (-(n : ℝ) * κ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have := isProbabilityMeasure_jointInputOutputMeasure Pbar ν hw
  let pFun := rivalTailProb Pbar w b
  let Low : Set (X × Y) :=
    {xy | (1 / (n : ℝ)) * Real.logb 2 (w xy.1 xy.2 / outputDensity Pbar w xy.2) ≤ R + κ}
  have hLow_meas : MeasurableSet Low := by
    refine measurableSet_le (measurable_const.mul ?_) measurable_const
    simp only [Real.logb]
    exact ((hw.1.div ((measurable_outputDensity Pbar hw.1).comp measurable_snd)).log).div_const _
  have hw_swap := (integrable_uncurry_of_isChannelDensity Pbar ν hw).swap
  have hae_y : ∀ᵐ y ∂ν, Integrable (fun x ↦ w x y) Pbar :=
    ((integrable_prod_iff hw_swap.aestronglyMeasurable).mp hw_swap).1
  have hae_jio : ∀ᵐ xy ∂(jointInputOutputMeasure Pbar ν w),
      Integrable (fun x ↦ w x xy.2) Pbar ∧ 0 < w xy.1 xy.2 ∧ 0 < outputDensity Pbar w xy.2 := by
    have hae1 : ∀ᵐ xy ∂(jointInputOutputMeasure Pbar ν w), Integrable (fun x ↦ w x xy.2) Pbar :=
      withDensity_absolutelyContinuous (Pbar.prod ν) _ (Measure.quasiMeasurePreserving_snd.ae hae_y)
    have hnull_w0 : (jointInputOutputMeasure Pbar ν w) {xy | ¬ 0 < w xy.1 xy.2} = 0 := by
      have hm0 : MeasurableSet {xy : X × Y | ¬ 0 < w xy.1 xy.2} :=
        (measurableSet_lt measurable_const hw.1).compl
      rw [jointInputOutputMeasure, show (fun xy : X × Y ↦ ENNReal.ofReal (w xy.1 xy.2)) =
        (fun xy ↦ ENNReal.ofReal (Function.uncurry w xy)) from rfl,
        withDensity_apply _ hm0, lintegral_eq_zero_iff hw.1.ennreal_ofReal]
      filter_upwards [ae_restrict_mem hm0] with xy hxy
      exact ENNReal.ofReal_eq_zero.mpr (not_lt.mp hxy)
    have hnull_q0 :
        (jointInputOutputMeasure Pbar ν w) {xy | ¬ 0 < outputDensity Pbar w xy.2} = 0 := by
      let Sq : Set Y := {y | ¬ 0 < outputDensity Pbar w y}
      have hSq_meas : MeasurableSet Sq :=
        (measurableSet_lt measurable_const (measurable_outputDensity Pbar hw.1)).compl
      have hpre : {xy : X × Y | ¬ 0 < outputDensity Pbar w xy.2} = Set.univ ×ˢ Sq := by
        ext ⟨x, y⟩; simp [Sq]
      rw [hpre, jointInputOutputMeasure, show (fun xy : X × Y ↦ ENNReal.ofReal (w xy.1 xy.2)) =
        (fun xy ↦ ENNReal.ofReal (Function.uncurry w xy)) from rfl,
        withDensity_apply _ (MeasurableSet.univ.prod hSq_meas),
        ← Measure.prod_restrict, Measure.restrict_univ,
        lintegral_prod_symm _ hw.1.ennreal_ofReal.aemeasurable,
        lintegral_eq_zero_iff (hw.1.ennreal_ofReal.lintegral_prod_left')]
      filter_upwards [ae_restrict_of_ae hae_y, ae_restrict_mem hSq_meas] with y hint_y hy0
      simp only [Function.uncurry_apply_pair]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun x ↦ hw.2.1 x y)]
      exact ENNReal.ofReal_eq_zero.mpr (not_lt.mp hy0)
    exact hae1.and ((ae_iff.mpr hnull_w0).and (ae_iff.mpr hnull_q0))
  have hp_int : Integrable pFun (jointInputOutputMeasure Pbar ν w) :=
    (integrable_const (1 : ℝ)).mono' (measurable_rivalTailProb Pbar hw.1 b).aestronglyMeasurable
      (ae_of_all _ fun xy ↦ by
        rw [Real.norm_of_nonneg (by dsimp [pFun, rivalTailProb]; exact measureReal_nonneg)]
        exact measureReal_le_one_of_prob _ _)
  have hbound_ae : ∀ᵐ xy ∂(jointInputOutputMeasure Pbar ν w),
      pFun xy ≤ Low.indicator (fun _ ↦ (1 : ℝ)) xy + (2 : ℝ) ^ (-(n : ℝ) * κ) := by
    filter_upwards [hae_jio] with ⟨x, y⟩ ⟨hint_y, hwx_pos, hqy_pos⟩
    by_cases hmem : (x, y) ∈ Low
    · simp only [hmem, indicator_of_mem]
      dsimp only [pFun, rivalTailProb]
      linarith [measureReal_le_one_of_prob (Measure.pi fun _ : {i : Fin M // ¬ i = b} ↦ Pbar)
        {Cr | ∃ i : {i : Fin M // ¬ i = b}, w x y ≤ w (Cr i) y},
        Real.rpow_pos_of_pos two_pos (-(n : ℝ) * κ)]
    · simp only [hmem, not_false_eq_true, indicator_of_notMem, zero_add]
      have hgt : R + κ < (1 / (n : ℝ)) * Real.logb 2 (w x y / outputDensity Pbar w y) :=
        not_le.mp hmem
      have hlog_gt : (n : ℝ) * (R + κ) < Real.logb 2 (w x y / outputDensity Pbar w y) := by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ hn_pos] at hgt; linarith
      have hw_gt : (2 : ℝ) ^ ((n : ℝ) * (R + κ)) * outputDensity Pbar w y < w x y :=
        (lt_div_iff₀ hqy_pos).mp
          ((Real.lt_logb_iff_rpow_lt (by norm_num) (div_pos hwx_pos hqy_pos)).mp hlog_gt)
      have hS_meas : MeasurableSet {x' : X | w x y ≤ w x' y} := by
        refine measurableSet_le measurable_const ?_
        change Measurable (Function.uncurry w ∘ fun x' : X ↦ (x', y))
        exact hw.1.comp (measurable_id.prodMk measurable_const)
      have hmarkov : Pbar.real {x' : X | w x y ≤ w x' y} ≤ (2 : ℝ) ^ (-(n : ℝ) * (R + κ)) := by
        have hpos_thr : 0 < (2 : ℝ) ^ ((n : ℝ) * (R + κ)) * outputDensity Pbar w y :=
          mul_pos (by positivity) hqy_pos
        have hmul_le : Pbar.real {x' : X | w x y ≤ w x' y} *
            ((2 : ℝ) ^ ((n : ℝ) * (R + κ)) * outputDensity Pbar w y) ≤ outputDensity Pbar w y :=
          calc Pbar.real {x' : X | w x y ≤ w x' y} *
                ((2 : ℝ) ^ ((n : ℝ) * (R + κ)) * outputDensity Pbar w y)
              = ∫ _x' in {x' : X | w x y ≤ w x' y},
                  ((2 : ℝ) ^ ((n : ℝ) * (R + κ)) * outputDensity Pbar w y) ∂Pbar := by
                rw [setIntegral_const, smul_eq_mul]
            _ ≤ ∫ x' in {x' : X | w x y ≤ w x' y}, w x' y ∂Pbar :=
                setIntegral_mono_on (integrable_const _).integrableOn hint_y.integrableOn hS_meas
                  fun x' hx' ↦ hw_gt.le.trans hx'
            _ ≤ outputDensity Pbar w y :=
                setIntegral_le_integral hint_y (ae_of_all _ fun x' ↦ hw.2.1 x' y)
        refine ((le_div_iff₀ hpos_thr).mpr hmul_le).trans_eq ?_
        have hdiv : outputDensity Pbar w y /
            ((2 : ℝ) ^ ((n : ℝ) * (R + κ)) * outputDensity Pbar w y) =
            ((2 : ℝ) ^ ((n : ℝ) * (R + κ)))⁻¹ := by field_simp [hqy_pos.ne']
        rw [hdiv, ← Real.rpow_neg zero_le_two]; congr 1; ring
      calc pFun (x, y)
          ≤ ((M - 1 : ℕ) : ℝ) * Pbar.real {x' : X | w x y ≤ w x' y} :=
            rivalProb_le_card_mul Pbar hw.1 b x y
        _ ≤ ((M - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * (R + κ)) :=
            mul_le_mul_of_nonneg_left hmarkov (Nat.cast_nonneg _)
        _ ≤ (2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ (-(n : ℝ) * (R + κ)) :=
            mul_le_mul_of_nonneg_right hM (by positivity)
        _ = (2 : ℝ) ^ (-(n : ℝ) * κ) := by rw [← Real.rpow_add two_pos]; congr 1; ring
  have hDom_int : Integrable (fun xy ↦ Low.indicator (fun _ ↦ (1 : ℝ)) xy +
      (2 : ℝ) ^ (-(n : ℝ) * κ)) (jointInputOutputMeasure Pbar ν w) :=
    ((integrable_const (1 : ℝ)).indicator hLow_meas).add (integrable_const _)
  refine (codeErr_le_integral_rivalProb Pbar ν hw hg b).trans ?_
  refine (integral_mono_ae hp_int hDom_int hbound_ae).trans_eq ?_
  rw [integral_add ((integrable_const (1 : ℝ)).indicator hLow_meas) (integrable_const _),
    integral_indicator hLow_meas, setIntegral_const, smul_eq_mul, mul_one, integral_const,
    probReal_univ, smul_eq_mul, one_mul]

/-- **Lemma 15 (`\label{stillaaron}`, `main.tex:2525–2532`)**: Shannon's random-coding
information-density achievability bound (`M = 2 ^ m`, `R = m / n`, `1 ≤ n`, any `κ : ℝ`). -/
theorem shannon_achievability_bound {m n : ℕ} (hn : 1 ≤ n)
    (Pbar : Measure X) [IsProbabilityMeasure Pbar] (ν : Measure Y) [SigmaFinite ν]
    {w : X → Y → ℝ} (hw : IsChannelDensity ν w)
    {g : (Fin (2 ^ m) → X) → Y → Fin (2 ^ m)} (hg : IsChannelMLDecoder w g) (κ : ℝ) :
    let R : ℝ := (m : ℝ) / (n : ℝ)
    avgRandomCodeErrProb (2 ^ m) Pbar ν w g ≤
      (jointInputOutputMeasure Pbar ν w).real
        {xy | (1 / (n : ℝ)) * Real.logb 2 (w xy.1 xy.2 / outputDensity Pbar w xy.2) ≤ R + κ} +
        (2 : ℝ) ^ (-(n : ℝ) * κ) := by
  intro R
  exact avgRandomCodeErrProb_le_of_forall (Nat.pos_of_ne_zero (by positivity)) Pbar ν w g fun b ↦
    shannon_achievability_bound_msg hn Pbar ν hw hg (natCast_two_pow_sub_one_le m hn) κ b

end GeneralRandomCoding

/-! ### 2. Complex AWGN specialization, Euclidean ML equivalence, and Lemma 2 (error exponent) -/

section ComplexAWGN

/-- Isotropic centered proper complex Gaussian law `CN(0, c I_n)` on `Fin n → ℂ`. -/
abbrev awgnInputMeasure (n : ℕ) (c : ℝ) : Measure (Fin n → ℂ) :=
  properComplexGaussianMeasure 0 ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))

theorem awgnInputMeasure_def (n : ℕ) (c : ℝ) :
    awgnInputMeasure n c =
      properComplexGaussianMeasure 0 ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) := rfl

/-- Unit-noise complex AWGN transition density `W(y | x) = CN(x, I_n)(y)` on `Fin n → ℂ`. -/
abbrev awgnChannelDensity (n : ℕ) (x y : Fin n → ℂ) : ℝ :=
  properComplexGaussianPDFReal x (1 : Matrix (Fin n) (Fin n) ℂ) y

theorem awgnChannelDensity_def (n : ℕ) (x y : Fin n → ℂ) :
    awgnChannelDensity n x y =
      properComplexGaussianPDFReal x (1 : Matrix (Fin n) (Fin n) ℂ) y := rfl

private lemma complex_smul_one_eq_real_smul (n : ℕ) (c : ℝ) :
    (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) = c • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j; simp [Complex.real_smul]

private lemma posDef_smul_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosDef := by
  rw [complex_smul_one_eq_real_smul]
  exact (Matrix.PosDef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosDef).smul hc

private lemma posSemidef_smul_one {n : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
  rw [complex_smul_one_eq_real_smul]
  exact (Matrix.PosSemidef.one : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef).smul hc

/-- Closed-form isotropic proper complex Gaussian density on `Fin n → ℂ` for variance `c > 0`:
`π⁻ⁿ c⁻ⁿ exp(-∑ i, ‖z i - m i‖² / c)` (`main.tex:2536–2537`). -/
theorem properComplexGaussianPDFReal_smul_one {n : ℕ} (m z : Fin n → ℂ) {c : ℝ} (hc : 0 < c) :
    properComplexGaussianPDFReal m ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) z =
      Real.exp (-(∑ i : Fin n, ‖z i - m i‖ ^ 2) / c) / (Real.pi ^ n * c ^ n) := by
  rw [properComplexGaussianPDFReal_of_posDef m z (posDef_smul_one hc), Fintype.card_fin]
  have hinv : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      ((c⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  have hdet : ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).det.re = c ^ n := by
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hquad : (star (z - m) ⬝ᵥ ((c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *ᵥ (z - m)).re =
      (∑ i : Fin n, ‖z i - m i‖ ^ 2) / c := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul]
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Complex.star_def, smul_eq_mul]
    have hsum : ∑ i : Fin n, (starRingEnd ℂ) (z i - m i) * (z i - m i) =
        ((∑ i : Fin n, ‖z i - m i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re, inv_mul_eq_div]
  rw [hdet, hquad, neg_div]

theorem properComplexGaussianPDFReal_one {n : ℕ} (m z : Fin n → ℂ) :
    properComplexGaussianPDFReal m (1 : Matrix (Fin n) (Fin n) ℂ) z =
      Real.exp (-∑ i : Fin n, ‖z i - m i‖ ^ 2) / Real.pi ^ n := by
  simpa using properComplexGaussianPDFReal_smul_one m z one_pos

/-- Complex AWGN transition density `(x, y) ↦ properComplexGaussianPDFReal x (σZ • 1) y` (`σZ > 0`)
is a valid continuous channel density relative to Lebesgue `volume` on `Fin n → ℂ`. -/
theorem isChannelDensity_properComplexGaussianPDFReal {n : ℕ} {σZ : ℝ} (hσ : 0 < σZ) :
    IsChannelDensity (volume : Measure (Fin n → ℂ))
      fun x y ↦ properComplexGaussianPDFReal x ((σZ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) y := by
  let C : Matrix (Fin n) (Fin n) ℂ := (σZ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  refine ⟨?_, fun x y ↦ properComplexGaussianPDFReal_nonneg x C y,
    fun x ↦ integrable_properComplexGaussianPDFReal x C,
    fun x ↦ integral_properComplexGaussianPDFReal_eq_one x (posDef_smul_one hσ)⟩
  have heq : (Function.uncurry fun x y : Fin n → ℂ ↦ properComplexGaussianPDFReal x C y) =
      properComplexGaussianPDFReal 0 C ∘ fun xy : (Fin n → ℂ) × (Fin n → ℂ) ↦ xy.2 - xy.1 := by
    ext ⟨x, y⟩
    dsimp only [Function.uncurry, Function.comp_apply]
    rw [properComplexGaussianPDFReal_smul_one x y hσ,
      properComplexGaussianPDFReal_smul_one 0 (y - x) hσ]
    simp
  rw [heq]
  exact (measurable_properComplexGaussianPDFReal 0 C).comp (measurable_snd.sub measurable_fst)

theorem isChannelDensity_awgnChannelDensity (n : ℕ) :
    IsChannelDensity (volume : Measure (Fin n → ℂ)) (awgnChannelDensity n) := by
  have heq : awgnChannelDensity n = fun x y ↦
      properComplexGaussianPDFReal x (((1 : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) y := by
    ext x y; simp [awgnChannelDensity_def]
  rw [heq]
  exact isChannelDensity_properComplexGaussianPDFReal (n := n) one_pos

theorem properComplexGaussianPDFReal_le_iff_norm_sq_le {n : ℕ} (m₁ m₂ y : Fin n → ℂ)
    {σZ : ℝ} (hσ : 0 < σZ) :
    properComplexGaussianPDFReal m₁ ((σZ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) y ≤
      properComplexGaussianPDFReal m₂ ((σZ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) y ↔
        ∑ i : Fin n, ‖y i - m₂ i‖ ^ 2 ≤ ∑ i : Fin n, ‖y i - m₁ i‖ ^ 2 := by
  have hden : 0 < Real.pi ^ n * σZ ^ n := by positivity
  rw [properComplexGaussianPDFReal_smul_one m₁ y hσ, properComplexGaussianPDFReal_smul_one m₂ y hσ,
    div_le_div_iff_of_pos_right hden, Real.exp_le_exp, neg_div, neg_div, neg_le_neg_iff,
    div_le_div_iff_of_pos_right hσ]

/-- A measurable Euclidean minimum-distance decoder for complex channel gain `a : ℂ` chooses a
codeword index minimizing `∑ i : Fin n, ‖y i - a * C b i‖ ^ 2` (`main.tex:527, 571`). -/
def IsMinDistDecoder {M n : ℕ} (a : ℂ) (dec : (Fin M → Fin n → ℂ) → (Fin n → ℂ) → Fin M) :
    Prop :=
  Measurable (Function.uncurry dec) ∧
    ∀ (C : Fin M → Fin n → ℂ) (y : Fin n → ℂ) (b : Fin M),
      ∑ i : Fin n, ‖y i - a * C (dec C y) i‖ ^ 2 ≤ ∑ i : Fin n, ‖y i - a * C b i‖ ^ 2

@[simp]
theorem isMinDistDecoder_iff {M n : ℕ} (a : ℂ)
    (dec : (Fin M → Fin n → ℂ) → (Fin n → ℂ) → Fin M) :
    IsMinDistDecoder a dec ↔
      Measurable (Function.uncurry dec) ∧
        ∀ (C : Fin M → Fin n → ℂ) (y : Fin n → ℂ) (b : Fin M),
          ∑ i : Fin n, ‖y i - a * C (dec C y) i‖ ^ 2 ≤ ∑ i : Fin n, ‖y i - a * C b i‖ ^ 2 :=
  Iff.rfl

/-- **Complex-AWGN Euclidean minimum-distance ML decoder equivalence** (`main.tex:527, 571`):
for any complex channel gain `a : ℂ` and noise variance `σZ > 0`, a measurable decoder `dec`
maximizes `properComplexGaussianPDFReal (a • C b) (σZ • 1) y` iff it minimizes
`∑ i : Fin n, ‖y i - a * C b i‖ ^ 2`. -/
theorem isChannelMLDecoder_properComplexGaussian_iff_isMinDistDecoder {M n : ℕ} (a : ℂ) {σZ : ℝ}
    (hσ : 0 < σZ) (dec : (Fin M → Fin n → ℂ) → (Fin n → ℂ) → Fin M) :
    IsChannelMLDecoder
      (fun x y : Fin n → ℂ ↦
        properComplexGaussianPDFReal (a • x) ((σZ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) y)
      dec ↔ IsMinDistDecoder a dec := by
  simp only [isChannelMLDecoder_iff, isMinDistDecoder_iff,
    properComplexGaussianPDFReal_le_iff_norm_sq_le _ _ _ hσ, Pi.smul_apply, smul_eq_mul]

/-- Completed-square Gaussian integral over `CN(0, c I_n)` (`c > 0`, `t ≥ 0`, `main.tex:2490–2510`):
`∫ x, exp(-t ∑ i, ‖x i - y i‖²) ∂CN(0, c I_n) = (1 + c t)⁻ⁿ exp(-(t / (1 + c t)) ∑ i, ‖y i‖²)`. -/
theorem integral_exp_neg_mul_norm_sq_properComplexGaussianMeasure {n : ℕ} {c t : ℝ} (hc : 0 < c)
    (ht : 0 ≤ t) (y : Fin n → ℂ) :
    (∫ x, Real.exp (-t * ∑ i : Fin n, ‖x i - y i‖ ^ 2) ∂awgnInputMeasure n c) =
      (1 / (1 + c * t)) ^ n * Real.exp (-(t / (1 + c * t)) * ∑ i : Fin n, ‖y i‖ ^ 2) := by
  have h1ct : 0 < 1 + c * t := by positivity
  set σ : ℝ := c / (1 + c * t)
  have hσ : 0 < σ := div_pos hc h1ct
  let m : Fin n → ℂ := fun i ↦ ((c * t / (1 + c * t) : ℝ) : ℂ) * y i
  let C : Matrix (Fin n) (Fin n) ℂ := (c : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  let Cσ : Matrix (Fin n) (Fin n) ℂ := (σ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  rw [awgnInputMeasure, properComplexGaussianMeasure_eq_withDensity 0 (posDef_smul_one hc),
    properComplexGaussianPDF_eq_ofReal,
    integral_withDensity_ofReal (measurable_properComplexGaussianPDFReal 0 C).aemeasurable
      (ae_of_all _ (properComplexGaussianPDFReal_nonneg 0 C))]
  have hpt : ∀ x : Fin n → ℂ,
      properComplexGaussianPDFReal 0 C x • Real.exp (-t * ∑ i : Fin n, ‖x i - y i‖ ^ 2) =
        ((1 / (1 + c * t)) ^ n * Real.exp (-(t / (1 + c * t)) * ∑ i : Fin n, ‖y i‖ ^ 2)) *
          properComplexGaussianPDFReal m Cσ x := by
    intro x
    rw [smul_eq_mul, properComplexGaussianPDFReal_smul_one 0 x hc,
      properComplexGaussianPDFReal_smul_one m x hσ]
    have hcoord : ∀ i : Fin n, ‖x i - (0 : Fin n → ℂ) i‖ ^ 2 / c + t * ‖x i - y i‖ ^ 2 =
        ‖x i - m i‖ ^ 2 / σ + (t / (1 + c * t)) * ‖y i‖ ^ 2 := by
      intro i
      dsimp only [m, σ]
      simp only [Pi.zero_apply, sub_zero, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul]
      field_simp [hc.ne', h1ct.ne']; ring
    have hexp : -(∑ i : Fin n, ‖x i - (0 : Fin n → ℂ) i‖ ^ 2) / c +
        (-t * ∑ i : Fin n, ‖x i - y i‖ ^ 2) =
        -(t / (1 + c * t)) * ∑ i : Fin n, ‖y i‖ ^ 2 +
          -(∑ i : Fin n, ‖x i - m i‖ ^ 2) / σ := by
      have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hcoord i
      rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
        ← Finset.sum_div, ← Finset.mul_sum] at hsum
      rw [neg_div, neg_div]; linarith
    have hpow : (1 / (1 + c * t)) ^ n / (Real.pi ^ n * σ ^ n) = 1 / (Real.pi ^ n * c ^ n) := by
      have hmul : (1 / (1 + c * t)) ^ n * c ^ n = σ ^ n := by
        rw [← mul_pow]; congr 1; dsimp [σ]; ring
      have hπ : Real.pi ^ n ≠ 0 := by positivity
      field_simp [hc.ne', hσ.ne', hπ]
      linear_combination Real.pi ^ n * hmul
    calc Real.exp (-(∑ i : Fin n, ‖x i - (0 : Fin n → ℂ) i‖ ^ 2) / c) / (Real.pi ^ n * c ^ n) *
            Real.exp (-t * ∑ i : Fin n, ‖x i - y i‖ ^ 2)
        = Real.exp (-(∑ i : Fin n, ‖x i - (0 : Fin n → ℂ) i‖ ^ 2) / c +
            (-t * ∑ i : Fin n, ‖x i - y i‖ ^ 2)) * (1 / (Real.pi ^ n * c ^ n)) := by
          rw [Real.exp_add]; ring
      _ = ((1 / (1 + c * t)) ^ n * Real.exp (-(t / (1 + c * t)) * ∑ i : Fin n, ‖y i‖ ^ 2)) *
            (Real.exp (-(∑ i : Fin n, ‖x i - m i‖ ^ 2) / σ) / (Real.pi ^ n * σ ^ n)) := by
          rw [hexp, Real.exp_add, ← hpow]; ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_properComplexGaussianPDFReal_eq_one m (posDef_smul_one hσ),
    mul_one]

/-- Induced output density of the unit-noise complex AWGN channel under `CN(0, ρ I_n)` input
(`ρ > 0`, `main.tex:2537`). -/
theorem outputDensity_awgn {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (y : Fin n → ℂ) :
    outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y =
      properComplexGaussianPDFReal 0 (((1 + ρ : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)) y := by
  rw [outputDensity, properComplexGaussianPDFReal_smul_one 0 y (by linarith : 0 < 1 + ρ)]
  have hrew : (fun x : Fin n → ℂ ↦ awgnChannelDensity n x y) =
      fun x ↦ (Real.pi ^ n)⁻¹ * Real.exp (-1 * ∑ i : Fin n, ‖x i - y i‖ ^ 2) := by
    ext x
    rw [awgnChannelDensity, properComplexGaussianPDFReal_one x y]
    have hns : ∑ i : Fin n, ‖y i - x i‖ ^ 2 = ∑ i : Fin n, ‖x i - y i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
    rw [hns]; ring_nf
  rw [hrew, integral_const_mul,
    integral_exp_neg_mul_norm_sq_properComplexGaussianMeasure hρ zero_le_one y]
  simp only [mul_one, one_div, inv_pow, Pi.zero_apply, sub_zero]
  have h1ρ : (1 + ρ) ^ n ≠ 0 := by positivity
  have hπ : Real.pi ^ n ≠ 0 := by positivity
  have hexp : -(1 + ρ)⁻¹ * ∑ i : Fin n, ‖y i‖ ^ 2 = -(∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ) := by
    ring
  rw [hexp, neg_div]; field_simp [h1ρ, hπ]

/-- Induced output measure of the unit-noise complex AWGN channel under `CN(0, ρ I_n)` input is
`CN(0, (1 + ρ) I_n)` (`ρ > 0`, `main.tex:2534`). -/
theorem outputMeasure_awgn {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ) :
    outputMeasure (awgnInputMeasure n ρ) volume (awgnChannelDensity n) =
      awgnInputMeasure n (1 + ρ) := by
  dsimp only [outputMeasure, awgnInputMeasure]
  rw [properComplexGaussianMeasure_eq_withDensity 0 (posDef_smul_one (by linarith : 0 < 1 + ρ)),
    properComplexGaussianPDF_eq_ofReal]
  simp_rw [outputDensity_awgn hρ]

/-- Per-message complex AWGN error-exponent bound (`(M - 1 : ℝ) ≤ 2 ^ (n * R)`, `0 ≤ ρ`). -/
theorem codeErr_awgn_le_expErrorBound {M n : ℕ} {R ρ : ℝ} (hρ : 0 ≤ ρ)
    (hM : ((M - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R))
    {g : (Fin M → Fin n → ℂ) → (Fin n → ℂ) → Fin M}
    (hg : IsChannelMLDecoder (awgnChannelDensity n) g) (b : Fin M) :
    (jointCodeOutMeasure M (awgnInputMeasure n ρ) volume (awgnChannelDensity n) b).real
      {cy | g cy.1 cy.2 ≠ b} ≤ expErrorBound (n : ℝ) R ρ := by
  have hw : IsChannelDensity volume (awgnChannelDensity n) := by
    simpa [awgnChannelDensity] using isChannelDensity_properComplexGaussianPDFReal (n := n) one_pos
  have := isProbabilityMeasure_jointCodeOutMeasure M (awgnInputMeasure n ρ) volume hw b
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [expErrorBound_def]; split_ifs
    · exact measureReal_le_one_of_prob _ _
    · exfalso; simp at *
  · rcases hρ.eq_or_lt with rfl | hρ_pos
    · rw [expErrorBound_def]; split_ifs with h
      · exact measureReal_le_one_of_prob _ _
      · exact absurd (Or.inr le_rfl) h
    · rw [expErrorBound_of_pos (Nat.cast_pos.mpr hn_pos) hρ_pos]
      obtain ⟨lam, hlam, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (⟨0, le_rfl, zero_le_one⟩ : (Icc (0 : ℝ) 1).Nonempty) (continuousOn_gallagerObj R hρ)
      have hsup : gallagerExp R ρ = gallagerObj R ρ lam :=
        le_antisymm (csSup_le ⟨gallagerObj R ρ 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
          (by rintro _ ⟨l, hl, rfl⟩; exact hmax hl)) (gallagerObj_le_gallagerExp hρ hlam)
      rw [hsup]
      refine (gallager_bound_msg_rpow (awgnInputMeasure n ρ) volume hw hg hlam hM b).trans
        (le_of_eq ?_)
      set s : ℝ := 1 + lam
      have hlam0 : 0 ≤ lam := hlam.1
      have hs : 0 < s := by linarith
      have h1ρ : 0 < 1 + ρ := by linarith
      have hsρ : 0 < s + ρ := by linarith
      have hinner : ∀ y : Fin n → ℂ,
          (∫ x, (awgnChannelDensity n x y /
            outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y) ^ (1 / s)
              ∂awgnInputMeasure n ρ) ^ s =
            (1 + ρ) ^ n * ((s / (s + ρ)) ^ n) ^ s *
              Real.exp (-(lam * ρ / ((1 + ρ) * (s + ρ))) * ∑ i : Fin n, ‖y i‖ ^ 2) := by
        intro y
        have hquot : ∀ x : Fin n → ℂ,
            (awgnChannelDensity n x y /
              outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y) ^ (1 / s) =
            ((1 + ρ) ^ n) ^ (1 / s) * Real.exp ((∑ i : Fin n, ‖y i‖ ^ 2) / ((1 + ρ) * s)) *
              Real.exp (-(1 / s) * ∑ i : Fin n, ‖x i - y i‖ ^ 2) := by
          intro x
          rw [outputDensity_awgn hρ_pos y, awgnChannelDensity, properComplexGaussianPDFReal_one x y,
            properComplexGaussianPDFReal_smul_one 0 y h1ρ]
          simp only [Pi.zero_apply, sub_zero]
          have hns : ∑ i : Fin n, ‖y i - x i‖ ^ 2 = ∑ i : Fin n, ‖x i - y i‖ ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
          have hπ : (0 : ℝ) < Real.pi ^ n := by positivity
          have hdiv : Real.exp (-∑ i : Fin n, ‖x i - y i‖ ^ 2) / Real.pi ^ n /
              (Real.exp (-(∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ)) / (Real.pi ^ n * (1 + ρ) ^ n)) =
              (1 + ρ) ^ n * Real.exp ((∑ i : Fin n, ‖y i‖ ^ 2) / (1 + ρ) +
                (-∑ i : Fin n, ‖x i - y i‖ ^ 2)) := by
            rw [neg_div, Real.exp_add, Real.exp_neg, Real.exp_neg]
            field_simp [hπ.ne', (pow_pos h1ρ n).ne', (Real.exp_pos _).ne']
          rw [hns, hdiv, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
            add_mul, Real.exp_add, ← mul_assoc]
          congr 1
          · congr 2; field_simp [h1ρ.ne', hs.ne']
          · congr 1; ring
        simp_rw [hquot]
        rw [integral_const_mul,
          integral_exp_neg_mul_norm_sq_properComplexGaussianMeasure hρ_pos (by positivity) y]
        have h1s : 1 / (1 + ρ * (1 / s)) = s / (s + ρ) := by field_simp [hs.ne', hsρ.ne']
        have hts : 1 / s / (1 + ρ * (1 / s)) = 1 / (s + ρ) := by field_simp [hs.ne', hsρ.ne']
        rw [h1s, hts]
        have hprod_eq : ((1 + ρ) ^ n) ^ (1 / s) * Real.exp ((∑ i : Fin n, ‖y i‖ ^ 2) /
            ((1 + ρ) * s)) * ((s / (s + ρ)) ^ n *
              Real.exp (-(1 / (s + ρ)) * ∑ i : Fin n, ‖y i‖ ^ 2)) =
            ((1 + ρ) ^ n) ^ (1 / s) * (s / (s + ρ)) ^ n *
              Real.exp (-(lam * ρ / ((1 + ρ) * s * (s + ρ))) * ∑ i : Fin n, ‖y i‖ ^ 2) := by
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 1; congr 1
          have hlam_s : lam = s - 1 := by dsimp [s]; ring
          rw [hlam_s]
          field_simp [h1ρ.ne', hs.ne', hsρ.ne']; ring
        rw [hprod_eq, Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
          one_div_mul_cancel hs.ne', Real.rpow_one, ← Real.exp_mul]
        congr 2; field_simp [hs.ne']
      rw [outputMeasure_awgn hρ_pos]
      change (2 : ℝ) ^ ((n : ℝ) * lam * R) *
          (∫ y, (∫ x, (awgnChannelDensity n x y /
            outputDensity (awgnInputMeasure n ρ) (awgnChannelDensity n) y) ^ (1 / s)
              ∂awgnInputMeasure n ρ) ^ s ∂awgnInputMeasure n (1 + ρ)) = _
      simp_rw [hinner]
      rw [integral_const_mul]
      have hy_zero : (fun y : Fin n → ℂ ↦
          Real.exp (-(lam * ρ / ((1 + ρ) * (s + ρ))) * ∑ i : Fin n, ‖y i‖ ^ 2)) =
          fun y ↦ Real.exp (-(lam * ρ / ((1 + ρ) * (s + ρ))) *
            ∑ i : Fin n, ‖y i - (0 : Fin n → ℂ) i‖ ^ 2) := by
        ext y; congr 2; exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [hy_zero, integral_exp_neg_mul_norm_sq_properComplexGaussianMeasure h1ρ (by positivity) 0]
      simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, mul_zero, Real.exp_zero, mul_one]
      have hout_base : 1 / (1 + (1 + ρ) * (lam * ρ / ((1 + ρ) * (s + ρ)))) =
          (s + ρ) / (s * (1 + ρ)) := by
        have h1 : (1 + ρ) * (lam * ρ / ((1 + ρ) * (s + ρ))) = lam * ρ / (s + ρ) := by
          field_simp [h1ρ.ne', hsρ.ne']
        have hden : s + ρ + lam * ρ ≠ 0 := (add_pos_of_pos_of_nonneg hsρ (by positivity)).ne'
        have hs1 : s = 1 + lam := rfl
        rw [h1, one_add_div hsρ.ne', one_div_div,
          div_eq_div_iff hden (mul_ne_zero hs.ne' h1ρ.ne'), hs1]
        ring
      rw [hout_base]
      have hbase_pos : 0 < s / (s + ρ) := div_pos hs hsρ
      have hcancel : (1 + ρ) ^ n * ((s / (s + ρ)) ^ n) ^ s * ((s + ρ) / (s * (1 + ρ))) ^ n =
          (s / (s + ρ)) ^ ((n : ℝ) * lam) := by
        have hp1 : (1 + ρ) ^ n * ((s + ρ) / (s * (1 + ρ))) ^ n = ((s / (s + ρ)) ^ n)⁻¹ := by
          rw [← mul_pow, ← inv_pow]; congr 1; field_simp [h1ρ.ne', hs.ne', hsρ.ne']
        calc (1 + ρ) ^ n * ((s / (s + ρ)) ^ n) ^ s * ((s + ρ) / (s * (1 + ρ))) ^ n
            = ((s / (s + ρ)) ^ n) ^ s * ((s / (s + ρ)) ^ n)⁻¹ := by rw [← hp1]; ring
          _ = ((s / (s + ρ)) ^ n) ^ (s - 1) := by
              rw [← Real.rpow_neg_one ((s / (s + ρ)) ^ n),
                ← Real.rpow_add (pow_pos hbase_pos n), sub_eq_add_neg]
          _ = (s / (s + ρ)) ^ ((n : ℝ) * lam) := by
              have hs1 : s - 1 = lam := by dsimp [s]; ring
              rw [hs1, ← Real.rpow_natCast (s / (s + ρ)) n, ← Real.rpow_mul hbase_pos.le]
      rw [hcancel, Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hbase_pos, ← Real.exp_add,
        gallagerObj_def]
      congr 1
      have hlog_eq : Real.log (s / (s + ρ)) = -Real.log (1 + ρ / (1 + lam)) := by
        have hinv : s / (s + ρ) = (1 + ρ / s)⁻¹ := by field_simp [hs.ne', hsρ.ne']
        rw [hinv, Real.log_inv]
      rw [hlog_eq]; ring

/-- **Lemma 2 (`\label{error_exp_iid}`, `main.tex:661–667, 2478–2519`)**: Ensemble-average ML
decoding error probability of an i.i.d. `CN(0, ρ I_n)` random code of size `2 ^ m` (`R = m / n`)
over the unit-noise complex AWGN channel is bounded by `expErrorBound (n : ℝ) R ρ`. -/
theorem avgRandomCodeErrProb_awgn_le_expErrorBound {m n : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g : (Fin (2 ^ m) → Fin n → ℂ) → (Fin n → ℂ) → Fin (2 ^ m)}
    (hg : IsChannelMLDecoder (awgnChannelDensity n) g) :
    let R : ℝ := (m : ℝ) / (n : ℝ)
    avgRandomCodeErrProb (2 ^ m) (awgnInputMeasure n ρ) volume (awgnChannelDensity n) g ≤
      expErrorBound (n : ℝ) R ρ := by
  intro R
  have hw : IsChannelDensity volume (awgnChannelDensity n) := by
    simpa [awgnChannelDensity] using isChannelDensity_properComplexGaussianPDFReal (n := n) one_pos
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [expErrorBound_def]; split_ifs
    · exact avgRandomCodeErrProb_le_one (2 ^ m) (awgnInputMeasure 0 ρ) volume hw g
    · exfalso; simp at *
  · refine avgRandomCodeErrProb_le_of_forall (Nat.pos_of_ne_zero (by positivity))
      (awgnInputMeasure n ρ) volume (awgnChannelDensity n) g
      fun b ↦ codeErr_awgn_le_expErrorBound hρ (natCast_two_pow_sub_one_le m hn_pos) hg b

end ComplexAWGN

end Papers.arxiv_2602_24225

