module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Geng, Wenyi Zhang, "Sensing with Random
   Signals: The Role of Time Sharing", arXiv:2605.31353 (v1), https://arxiv.org/abs/2605.31353v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_31353.BPSKDefs
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Mutual Information Invariance, AWGN Mutual Information, and Vector MRC Reduction

Reusable probability and information-theoretic infrastructure for the Rayleigh-fading and i.i.d.
SIMO-BPSK reduction (`arXiv:2605.31353v1`, §IV-A–B, App. C):

1. **Random-variable mutual information invariance and tensorization**: invariance under
   left-invertible maps and measurable equivalences, dropping independent auxiliary variables
   (`mutualInfoRV_eq_of_indepFun_snd`), and tensorization (`mutualInfoRV_pi_of_iIndepFun`,
   `mutualInfoRV_prod_pi`).
2. **Real and complex AWGN mutual information**: closed-form mutual informations for scalar real
   AWGN (`mutualInfoRV_gaussianReal_awgn`), scalar circularly symmetric complex AWGN
   (`mutualInfoRV_complexCSCG_awgn`), product identification
   `properComplexGaussianMeasure_smul_one_eq_pi`, and vector i.i.d. complex AWGN
   (`mutualInfoRV_properComplexGaussianMeasure_smul_one_awgn`).
3. **Vector MRC orthogonal projection and Gaussian independence**: unit-direction inner product
   `mrcDot`, orthogonal split `mrcSplit` with left inverse `mrcRecombine`, marginal law
   `map_mrcDot_properComplexGaussianMeasure`, independence of parallel and orthogonal noise
   components `indepFun_mrcSplit_properComplexGaussianMeasure`, and exact mutual-information
   equivalence `mutualInfoRV_simo_awgn_eq_scalar`.

All results are proved under standard Lean axioms.

## Source correspondence

`full_v1.tex` (`arXiv:2605.31353v1`):
- §IV-A–B (L351–654): Rayleigh and i.i.d. SIMO-BPSK MRC reduction.
- App. C (L985–1110): scalar communication and sensing AWGN mutual-information derivations.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_31353

open scoped BigOperators ENNReal NNReal Matrix ComplexOrder
open MeasureTheory ProbabilityTheory InformationTheory TauCeti TauCeti.Probability

/-! ### 1. Conditional and Random-Variable Mutual Information Infrastructure -/

section MutualInfoInfrastructure

private lemma klDiv_map_measurableEquiv' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

private def prodProdProdCommME (α₁ β₁ α₂ β₂ : Type*) [MeasurableSpace α₁]
    [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂] :
    (α₁ × β₁) × (α₂ × β₂) ≃ᵐ (α₁ × α₂) × (β₁ × β₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
  measurable_toFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)
  measurable_invFun :=
    (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
      (measurable_fst.snd.prodMk measurable_snd.snd)

private lemma measurePreserving_prodProdProdComm {α₁ β₁ α₂ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace β₁] [MeasurableSpace α₂] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [SFinite μ₁] [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] :
    MeasurePreserving (prodProdProdCommME α₁ β₁ α₂ β₂)
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  have hmid : MeasurePreserving (fun q : (α₁ × β₁) × α₂ ↦ ((q.1.1, q.2), q.1.2))
      ((μ₁.prod ν₁).prod μ₂) ((μ₁.prod μ₂).prod ν₁) :=
    (measurePreserving_prodAssoc μ₁ μ₂ ν₁).symm.comp
      (((MeasurePreserving.id μ₁).prod
        (Measure.measurePreserving_swap (μ := ν₁) (ν := μ₂))).comp
        (measurePreserving_prodAssoc μ₁ ν₁ μ₂))
  have hcomp := (measurePreserving_prodAssoc (μ₁.prod μ₂) ν₁ ν₂).comp
    ((hmid.prod (MeasurePreserving.id ν₂)).comp
      (measurePreserving_prodAssoc (μ₁.prod ν₁) μ₂ ν₂).symm)
  exact ⟨(prodProdProdCommME α₁ β₁ α₂ β₂).measurable, hcomp.map_eq⟩

/-- Mutual information is invariant under applying a measurable equivalence to each coordinate. -/
theorem mutualInfo_map_prodCongr {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  refine le_antisymm (mutualInfo_map_prodMap_le ρ e₁.measurable e₂.measurable) ?_
  have h := mutualInfo_map_prodMap_le (ρ.map (Prod.map e₁ e₂)) e₁.symm.measurable e₂.symm.measurable
  rwa [Measure.map_map (e₁.symm.measurable.prodMap e₂.symm.measurable)
    (e₁.measurable.prodMap e₂.measurable), show Prod.map (⇑e₁.symm) (⇑e₂.symm) ∘
    Prod.map (⇑e₁) (⇑e₂) = id from by ext p <;> simp, Measure.map_id] at h

/-- Random-variable mutual information is invariant under left-invertible measurable maps. -/
theorem mutualInfoRV_comp_of_leftInverse {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f₁ : α → γ} {g₁ : γ → α} (hf₁ : Measurable f₁) (hg₁ : Measurable g₁)
    (hinv₁ : Function.LeftInverse g₁ f₁) {f₂ : β → δ} {g₂ : δ → β}
    (hf₂ : Measurable f₂) (hg₂ : Measurable g₂) (hinv₂ : Function.LeftInverse g₂ f₂) :
    mutualInfoRV (f₁ ∘ X) (f₂ ∘ Y) P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY hf₁ hf₂) ?_
  have h := mutualInfoRV_comp_le (hf₁.comp_aemeasurable hX) (hf₂.comp_aemeasurable hY) hg₁ hg₂
  rwa [show g₁ ∘ (f₁ ∘ X) = X from funext fun ω ↦ hinv₁ (X ω),
    show g₂ ∘ (f₂ ∘ Y) = Y from funext fun ω ↦ hinv₂ (Y ω)] at h

/-- Invariance of `mutualInfoRV` under a left-invertible measurable map on the left argument. -/
theorem mutualInfoRV_comp_left_of_leftInverse {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : α → γ} {g : γ → α} (hf : Measurable f) (hg : Measurable g)
    (hinv : Function.LeftInverse g f) :
    mutualInfoRV (f ∘ X) Y P = mutualInfoRV X Y P :=
  mutualInfoRV_comp_of_leftInverse hX hY hf hg hinv measurable_id measurable_id (fun _ ↦ rfl)

/-- Invariance of `mutualInfoRV` under a left-invertible measurable map on the right argument. -/
theorem mutualInfoRV_comp_right_of_leftInverse {Ω α β δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    {f : β → δ} {g : δ → β} (hf : Measurable f) (hg : Measurable g)
    (hinv : Function.LeftInverse g f) :
    mutualInfoRV X (f ∘ Y) P = mutualInfoRV X Y P :=
  mutualInfoRV_comp_of_leftInverse hX hY measurable_id measurable_id (fun _ ↦ rfl) hf hg hinv

/-- Invariance of `mutualInfoRV` under measurable equivalences on both arguments. -/
theorem mutualInfoRV_comp_equiv {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {X : Ω → α} {Y : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfoRV (e₁ ∘ X) (e₂ ∘ Y) P = mutualInfoRV X Y P :=
  mutualInfoRV_comp_of_leftInverse hX hY e₁.measurable e₁.symm.measurable e₁.left_inv
    e₂.measurable e₂.symm.measurable e₂.left_inv

/-- Mutual information under a pushforward measure equals mutual information of composed maps. -/
theorem mutualInfoRV_map {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSpace β] {Q : Measure Ω'} {φ : Ω' → Ω}
    (hφ : AEMeasurable φ Q) {X : Ω → α} {Y : Ω → β} (hX : Measurable X) (hY : Measurable Y) :
    mutualInfoRV X Y (Q.map φ) = mutualInfoRV (X ∘ φ) (Y ∘ φ) Q := by
  rw [mutualInfoRV_def, mutualInfoRV_def,
    AEMeasurable.map_map_of_aemeasurable (hX.prodMk hY).aemeasurable hφ]; rfl

/-- Dropping an auxiliary random variable `U` that is independent of `(X, Y)`. -/
theorem mutualInfoRV_eq_of_indepFun_snd {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    (hind : U ⟂ᵢ[P] fun ω ↦ (X ω, Y ω)) :
    mutualInfoRV X (fun ω ↦ (Y ω, U ω)) P = mutualInfoRV X Y P := by
  have hjoint : P.map (fun ω ↦ ((X ω, Y ω), U ω)) =
      (P.map (fun ω ↦ (X ω, Y ω))).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hY) hU).1 hind.symm
  have hYU : P.map (fun ω ↦ (Y ω, U ω)) = (P.map Y).prod (P.map U) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY hU).1 (hind.symm.comp measurable_snd measurable_id)
  let e : (α × β) × γ ≃ᵐ α × (β × γ) := MeasurableEquiv.prodAssoc
  have h1 : P.map (fun ω ↦ (X ω, (Y ω, U ω))) =
      ((P.map (fun ω ↦ (X ω, Y ω))).prod (P.map U)).map e := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      ((hX.prodMk hY).prodMk hU)]; rfl
  have h2 : (P.map X).prod (P.map (fun ω ↦ (Y ω, U ω))) =
      (((P.map X).prod (P.map Y)).prod (P.map U)).map e := by
    rw [hYU, Measure.prodAssoc_prod]
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ hX (hY.prodMk hU),
    Measure.snd_map_prodMk₀ hX (hY.prodMk hU), h1, h2, klDiv_map_measurableEquiv' _ _ e,
    Measure.klDiv_prod_left, measure_univ, one_mul, ← Measure.fst_map_prodMk₀ hX hY,
    ← Measure.snd_map_prodMk₀ hX hY, ← mutualInfo_def, ← mutualInfoRV_def]

/-- On a product probability space `μ.prod ν`, a variable `Z₂ p.2` independent of `Z₁ p.2` under
`ν` is independent of `(p.1, Z₁ p.2)` under `μ.prod ν`. -/
theorem indepFun_snd_comp_prod {Ω₁ Ω₂ α β : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω₁} {ν : Measure Ω₂}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z₁ : Ω₂ → α} {Z₂ : Ω₂ → β} (hZ₁ : AEMeasurable Z₁ ν) (hZ₂ : AEMeasurable Z₂ ν)
    (hind : Z₁ ⟂ᵢ[ν] Z₂) :
    (fun p : Ω₁ × Ω₂ ↦ Z₂ p.2) ⟂ᵢ[μ.prod ν] (fun p : Ω₁ × Ω₂ ↦ (p.1, Z₁ p.2)) := by
  let Z₁' := hZ₁.mk Z₁; let Z₂' := hZ₂.mk Z₂
  have hν : ν.map (fun ω₂ ↦ (Z₂' ω₂, Z₁' ω₂)) = (ν.map Z₂').prod (ν.map Z₁') :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ₂.measurable_mk.aemeasurable
      hZ₁.measurable_mk.aemeasurable).1 (hind.congr hZ₁.ae_eq_mk hZ₂.ae_eq_mk).symm
  let e : Ω₁ × (β × α) ≃ᵐ β × (Ω₁ × α) :=
    { toEquiv :=
        { toFun := fun q ↦ (q.2.1, (q.1, q.2.2))
          invFun := fun q ↦ (q.2.1, (q.1, q.2.2))
          left_inv := fun ⟨_, _, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
      measurable_toFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)
      measurable_invFun := measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd) }
  have he_map : (μ.prod ((ν.map Z₂').prod (ν.map Z₁'))).map e =
      (ν.map Z₂').prod (μ.prod (ν.map Z₁')) :=
    ((measurePreserving_prodAssoc (ν.map Z₂') μ (ν.map Z₁')).comp
      (((Measure.measurePreserving_swap (μ := μ) (ν := ν.map Z₂')).prod
        (MeasurePreserving.id (ν.map Z₁'))).comp
        (measurePreserving_prodAssoc μ (ν.map Z₂') (ν.map Z₁')).symm)).map_eq
  have h_prod' : (fun p : Ω₁ × Ω₂ ↦ Z₂' p.2) ⟂ᵢ[μ.prod ν]
      (fun p : Ω₁ × Ω₂ ↦ (p.1, Z₁' p.2)) := by
    refine (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).2 ?_
    have hprod_map : μ.prod (ν.map fun ω₂ ↦ (Z₂' ω₂, Z₁' ω₂)) =
        (μ.prod ν).map (Prod.map id fun ω₂ ↦ (Z₂' ω₂, Z₁' ω₂)) := by
      rw [← Measure.map_prod_map μ ν measurable_id
        (hZ₂.measurable_mk.prodMk hZ₁.measurable_mk), Measure.map_id]
    have h1 : (μ.prod ν).map (fun p : Ω₁ × Ω₂ ↦ (Z₂' p.2, (p.1, Z₁' p.2))) =
        (ν.map Z₂').prod (μ.prod (ν.map Z₁')) := by
      rw [← he_map, ← hν, hprod_map, Measure.map_map e.measurable (by fun_prop)]; rfl
    have h2 : (μ.prod ν).map (fun p : Ω₁ × Ω₂ ↦ Z₂' p.2) = ν.map Z₂' := by
      rw [show (fun p : Ω₁ × Ω₂ ↦ Z₂' p.2) = Z₂' ∘ Prod.snd from rfl,
        ← Measure.map_map hZ₂.measurable_mk measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
    have h3 : (μ.prod ν).map (fun p : Ω₁ × Ω₂ ↦ (p.1, Z₁' p.2)) = μ.prod (ν.map Z₁') := by
      rw [show (fun p : Ω₁ × Ω₂ ↦ (p.1, Z₁' p.2)) = Prod.map id Z₁' from rfl,
        ← Measure.map_prod_map μ ν measurable_id hZ₁.measurable_mk, Measure.map_id]
    rw [h1, h2, h3]
  have hZ₂_ae : (fun p : Ω₁ × Ω₂ ↦ Z₂' p.2) =ᵐ[μ.prod ν] (fun p ↦ Z₂ p.2) :=
    ae_eq_comp measurable_snd.aemeasurable
      (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hZ₂.ae_eq_mk.symm)
  have hZ₁_ae : (fun p : Ω₁ × Ω₂ ↦ Z₁' p.2) =ᵐ[μ.prod ν] (fun p ↦ Z₁ p.2) :=
    ae_eq_comp measurable_snd.aemeasurable
      (by rw [Measure.map_snd_prod, measure_univ, one_smul]; exact hZ₁.ae_eq_mk.symm)
  exact h_prod'.congr hZ₂_ae (hZ₁_ae.mono fun p hp ↦ Prod.ext rfl hp)

/-- Two-pair tensorization: if `(X₁, Y₁)` and `(X₂, Y₂)` are independent under `P`, then
$I_P((X_1, X_2); (Y_1, Y_2)) = I_P(X_1; Y_1) + I_P(X_2; Y_2)$. -/
theorem mutualInfoRV_prodMk_prodMk_of_indepFun {Ω α₁ α₂ β₁ β₂ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {X₁ : Ω → α₁} {Y₁ : Ω → β₁} {X₂ : Ω → α₂} {Y₂ : Ω → β₂} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX₁ : AEMeasurable X₁ P) (hY₁ : AEMeasurable Y₁ P)
    (hX₂ : AEMeasurable X₂ P) (hY₂ : AEMeasurable Y₂ P)
    (hind : (fun ω ↦ (X₁ ω, Y₁ ω)) ⟂ᵢ[P] (fun ω ↦ (X₂ ω, Y₂ ω))) :
    mutualInfoRV (fun ω ↦ (X₁ ω, X₂ ω)) (fun ω ↦ (Y₁ ω, Y₂ ω)) P =
      mutualInfoRV X₁ Y₁ P + mutualInfoRV X₂ Y₂ P := by
  have hjoint : P.map (fun ω ↦ ((X₁ ω, Y₁ ω), (X₂ ω, Y₂ ω))) =
      (P.map (fun ω ↦ (X₁ ω, Y₁ ω))).prod (P.map (fun ω ↦ (X₂ ω, Y₂ ω))) :=
    (indepFun_iff_map_prod_eq_prod_map_map (hX₁.prodMk hY₁) (hX₂.prodMk hY₂)).1 hind
  have hXind : P.map (fun ω ↦ (X₁ ω, X₂ ω)) = (P.map X₁).prod (P.map X₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).1 (hind.comp measurable_fst measurable_fst)
  have hYind : P.map (fun ω ↦ (Y₁ ω, Y₂ ω)) = (P.map Y₁).prod (P.map Y₂) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY₁ hY₂).1 (hind.comp measurable_snd measurable_snd)
  let e := prodProdProdCommME α₁ β₁ α₂ β₂
  have h1 : P.map (fun ω ↦ ((X₁ ω, X₂ ω), (Y₁ ω, Y₂ ω))) =
      ((P.map (fun ω ↦ (X₁ ω, Y₁ ω))).prod (P.map (fun ω ↦ (X₂ ω, Y₂ ω)))).map e := by
    rw [← hjoint, AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      ((hX₁.prodMk hY₁).prodMk (hX₂.prodMk hY₂))]; rfl
  have h2 : (P.map (fun ω ↦ (X₁ ω, X₂ ω))).prod (P.map (fun ω ↦ (Y₁ ω, Y₂ ω))) =
      (((P.map X₁).prod (P.map Y₁)).prod ((P.map X₂).prod (P.map Y₂))).map e := by
    rw [hXind, hYind]; exact (measurePreserving_prodProdProdComm _ _ _ _).map_eq.symm
  rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ (hX₁.prodMk hX₂) (hY₁.prodMk hY₂),
    Measure.snd_map_prodMk₀ (hX₁.prodMk hX₂) (hY₁.prodMk hY₂), h1, h2,
    klDiv_map_measurableEquiv' _ _ e, TauCeti.klDiv_prod_prod]
  simp_rw [← Measure.fst_map_prodMk₀ hX₁ hY₁, ← Measure.snd_map_prodMk₀ hX₁ hY₁,
    ← Measure.fst_map_prodMk₀ hX₂ hY₂, ← Measure.snd_map_prodMk₀ hX₂ hY₂,
    ← mutualInfo_def, ← mutualInfoRV_def]

private lemma mutualInfo_map_pi_eval_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} (ρ : Fin N → Measure (α × β)) [∀ i, IsProbabilityMeasure (ρ i)],
      mutualInfo ((Measure.pi ρ).map fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
        ∑ i : Fin N, mutualInfo (ρ i)
  | 0, ρ, _ => by
    let z := (fun f : Fin 0 → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) isEmptyElim
    have hprod : (Measure.dirac z.1).prod (Measure.dirac z.2) = Measure.dirac z :=
      Measure.dirac_prod_dirac
    rw [Measure.pi_of_empty ρ, Measure.map_dirac' (by fun_prop), Finset.univ_eq_empty,
      Finset.sum_empty, mutualInfo_def, Measure.fst, Measure.map_dirac' measurable_fst,
      Measure.snd, Measure.map_dirac' measurable_snd, hprod, klDiv_self]
  | n + 1, ρ, _ => by
    let e_split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α × β) 0
    let e_a := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let e_b := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ β) 0
    have hcomm : (Prod.map (⇑e_a) (⇑e_b)) ∘
        (fun f : Fin (n + 1) → α × β ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) =
        (fun q : (α × β) × (Fin n → α × β) ↦
          ((q.1.1, fun j ↦ (q.2 j).1), (q.1.2, fun j ↦ (q.2 j).2))) ∘ e_split := by ext f <;> rfl
    rw [← mutualInfo_map_prodCongr _ e_a e_b,
      Measure.map_map (e_a.measurable.prodMap e_b.measurable) (by fun_prop), hcomm,
      ← Measure.map_map (by fun_prop) e_split.measurable,
      (measurePreserving_piFinSuccAbove ρ 0).map_eq, ← mutualInfoRV_def]
    simp_rw [Fin.succAbove_zero]
    have htail₁ : Measurable (fun f : Fin n → α × β ↦ fun j ↦ (f j).1) :=
      Measurable.of_eval fun j ↦ measurable_fst.comp (measurable_pi_apply j)
    have htail₂ : Measurable (fun f : Fin n → α × β ↦ fun j ↦ (f j).2) :=
      Measurable.of_eval fun j ↦ measurable_snd.comp (measurable_pi_apply j)
    have hind : (fun q : (α × β) × (Fin n → α × β) ↦ (q.1.1, q.1.2)) ⟂ᵢ[(ρ 0).prod
        (Measure.pi fun j : Fin n ↦ ρ (Fin.succ j))]
        (fun q ↦ (fun j ↦ (q.2 j).1, fun j ↦ (q.2 j).2)) :=
      (indepFun_prod measurable_id measurable_id).comp
        (measurable_fst.prodMk measurable_snd) (htail₁.prodMk htail₂)
    have hrew := mutualInfoRV_prodMk_prodMk_of_indepFun
      (P := (ρ 0).prod (Measure.pi fun j : Fin n ↦ ρ (Fin.succ j)))
      (X₁ := fun q ↦ q.1.1) (Y₁ := fun q ↦ q.1.2)
      (X₂ := fun q ↦ fun j ↦ (q.2 j).1) (Y₂ := fun q ↦ fun j ↦ (q.2 j).2)
      measurable_fst.fst.aemeasurable measurable_fst.snd.aemeasurable
      (htail₁.comp measurable_snd).aemeasurable (htail₂.comp measurable_snd).aemeasurable hind
    change mutualInfoRV (fun q ↦ (q.1.1, fun j ↦ (q.2 j).1))
      (fun q ↦ (q.1.2, fun j ↦ (q.2 j).2))
      ((ρ 0).prod (Measure.pi fun j : Fin n ↦ ρ (Fin.succ j))) = _
    rw [hrew, Fin.sum_univ_succ]
    congr 1
    · rw [mutualInfoRV_def]; congr 1
      change ((ρ 0).prod (Measure.pi fun j : Fin n ↦ ρ (Fin.succ j))).map Prod.fst = ρ 0
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    · rw [← mutualInfo_map_pi_eval_prod (fun j : Fin n ↦ ρ (Fin.succ j)), mutualInfoRV_def]; congr 1
      rw [show (fun q : (α × β) × (Fin n → α × β) ↦ (fun j ↦ (q.2 j).1, fun j ↦ (q.2 j).2)) =
          (fun f : Fin n → α × β ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2)) ∘ Prod.snd from rfl,
        ← Measure.map_map (htail₁.prodMk htail₂) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]

/-- **Tensorization of mutual information**: for mutually independent pairs `(X i, Y i)` over
`i : Fin N`, $I_P((X_i)_i; (Y_i)_i) = \sum_i I_P(X_i; Y_i)$. -/
theorem mutualInfoRV_pi_of_iIndepFun {Ω α β : Type*} {N : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {X : Fin N → Ω → α} {Y : Fin N → Ω → β}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ i, AEMeasurable (Y i) P)
    (hind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P) :
    mutualInfoRV (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P =
      ∑ i : Fin N, mutualInfoRV (X i) (Y i) P := by
  have hpi := hind.map_fun_eq_pi_map fun i ↦ (hX i).prodMk (hY i)
  have hjoint : P.map (fun ω ↦ (fun i ↦ X i ω, fun i ↦ Y i ω)) =
      (Measure.pi fun i ↦ P.map (fun ω ↦ (X i ω, Y i ω))).map
        (fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) := by
    rw [← hpi, AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (AEMeasurable.of_eval fun i ↦ (hX i).prodMk (hY i))]; rfl
  rw [mutualInfoRV_def, hjoint, mutualInfo_map_pi_eval_prod]
  simp_rw [← mutualInfoRV_def]

private lemma map_prod_pi_eq_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    ∀ {N : ℕ} (μ : Fin N → Measure α) (ν : Fin N → Measure β)
      [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
      ((Measure.pi μ).prod (Measure.pi ν)).map (fun p : (Fin N → α) × (Fin N → β) ↦
        fun i ↦ (p.1 i, p.2 i)) = Measure.pi (fun i ↦ (μ i).prod (ν i))
  | 0, μ, ν, _, _ => by
    rw [Measure.pi_of_empty μ, Measure.pi_of_empty ν,
      Measure.pi_of_empty (fun i ↦ (μ i).prod (ν i)),
      Measure.map_congr (ae_of_all _ fun p ↦ Subsingleton.elim _ _), Measure.map_const,
      measure_univ, one_smul]
  | n + 1, μ, ν, _, _ => by
    have hih : MeasurePreserving
        (fun p : (Fin n → α) × (Fin n → β) ↦ fun j : Fin n ↦ (p.1 j, p.2 j))
        ((Measure.pi fun j : Fin n ↦ μ j.succ).prod (Measure.pi fun j : Fin n ↦ ν j.succ))
        (Measure.pi fun j : Fin n ↦ (μ j.succ).prod (ν j.succ)) :=
      ⟨Measurable.of_eval fun j ↦
        ((measurable_pi_apply j).comp measurable_fst).prodMk
          ((measurable_pi_apply j).comp measurable_snd),
        map_prod_pi_eq_pi (fun j : Fin n ↦ μ j.succ) (fun j : Fin n ↦ ν j.succ)⟩
    have htot :=
      (measurePreserving_piFinSuccAbove (fun i : Fin (n + 1) ↦ (μ i).prod (ν i)) 0).symm.comp
      (((MeasurePreserving.id _).prod hih).comp
        ((measurePreserving_prodProdProdComm (μ 0) (Measure.pi fun j : Fin n ↦ μ j.succ)
          (ν 0) (Measure.pi fun j : Fin n ↦ ν j.succ)).comp
          ((measurePreserving_piFinSuccAbove μ 0).prod (measurePreserving_piFinSuccAbove ν 0))))
    convert htot.map_eq using 2
    ext p i <;> refine Fin.cases rfl (fun _ ↦ rfl) i

/-- Tensorization of mutual information for coordinatewise maps on a product of `Measure.pi`
probability measures. -/
theorem mutualInfoRV_prod_pi {α β γ : Type*} {N : ℕ} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Fin N → Measure α) (ν : Fin N → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : Fin N → α × β → γ) (hf : ∀ i, Measurable (f i)) :
    mutualInfoRV (fun p : (Fin N → α) × (Fin N → β) ↦ p.1)
      (fun p : (Fin N → α) × (Fin N → β) ↦ fun i ↦ f i (p.1 i, p.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) =
      ∑ i : Fin N, mutualInfoRV Prod.fst (f i) ((μ i).prod (ν i)) := by
  let P := (Measure.pi μ).prod (Measure.pi ν)
  let ρ : Fin N → Measure (α × β) := fun i ↦ (μ i).prod (ν i)
  have hjoint : P.map (fun p ↦ (p.1, fun i ↦ f i (p.1 i, p.2 i))) =
      (Measure.pi fun i ↦ (ρ i).map (fun q ↦ (q.1, f i q))).map
        (fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)) := by
    rw [← Measure.pi_map_pi (fun i ↦ (measurable_fst.prodMk (hf i)).aemeasurable),
      ← map_prod_pi_eq_pi μ ν,
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [mutualInfoRV_def, hjoint, mutualInfo_map_pi_eval_prod]
  simp_rw [← mutualInfoRV_def, ρ]

end MutualInfoInfrastructure

/-! ### 2. Scalar Real and Complex AWGN Mutual Information -/

section GaussianChannels

/-- Closed-form mutual information for the scalar real AWGN channel $Y = a X + N$ with independent
$X \sim \mathcal{N}(0, v_X)$ and $N \sim \mathcal{N}(0, v_N)$ ($v_N \ne 0$). -/
theorem mutualInfoRV_gaussianReal_awgn (vX vN : ℝ≥0) (hvN : vN ≠ 0) (a : ℝ) :
    mutualInfoRV Prod.fst (fun p : ℝ × ℝ ↦ a * p.1 + p.2)
        ((gaussianReal 0 vX).prod (gaussianReal 0 vN)) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + a ^ 2 * (vX : ℝ) / (vN : ℝ))) := by
  let μ := gaussianReal 0 vX; let ν := gaussianReal 0 vN; let P := μ.prod ν
  let Y : ℝ × ℝ → ℝ := fun p ↦ a * p.1 + p.2
  let vY : ℝ≥0 := ⟨a ^ 2, sq_nonneg a⟩ * vX + vN
  have hvY : vY ≠ 0 := fun h0 ↦ hvN (add_eq_zero.mp h0).2
  let κ : Kernel ℝ ℝ :=
    ⟨fun x ↦ gaussianReal (a * x) vN,
      measurable_gaussianReal.comp ((measurable_const_mul a).prodMk measurable_const)⟩
  have : IsMarkovKernel κ :=
    ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (a * x) vN))⟩
  have hjoint : P.map (fun p ↦ (p.1, Y p)) = μ ⊗ₘ κ := by
    ext s hs
    rw [Measure.map_apply (measurable_fst.prodMk (by fun_prop)) hs,
      Measure.prod_apply ((measurable_fst.prodMk (by fun_prop)) hs), Measure.compProd_apply hs]
    refine lintegral_congr fun x ↦ ?_
    change ν ((fun y ↦ a * x + y) ⁻¹' (Prod.mk x ⁻¹' s)) =
      (gaussianReal (a * x) vN) (Prod.mk x ⁻¹' s)
    rw [← Measure.map_apply (by fun_prop) (measurable_prodMk_left hs),
      gaussianReal_map_const_add, zero_add]
  have hmargY : P.map Y = gaussianReal 0 vY := by
    have hprod : (μ.map (fun x ↦ a * x)).prod ν = P.map (Prod.map (fun x ↦ a * x) id) := by
      rw [← Measure.map_prod_map μ ν (measurable_const_mul a) measurable_id, Measure.map_id]
    have hconv : P.map Y = (μ.map (fun x ↦ a * x)) ∗ ν := by
      rw [Measure.conv, hprod, Measure.map_map (by fun_prop) (by fun_prop)]; rfl
    rw [hconv, gaussianReal_map_const_mul, mul_zero, gaussianReal_conv_gaussianReal, zero_add]; rfl
  have hfst : (P.map (fun p ↦ (p.1, Y p))).fst = μ := by
    rw [Measure.fst_map_prodMk₀ measurable_fst.aemeasurable (by fun_prop),
      Measure.map_fst_prod, measure_univ, one_smul]
  have hsnd : (P.map (fun p ↦ (p.1, Y p))).snd = gaussianReal 0 vY := by
    rw [Measure.snd_map_prodMk₀ measurable_fst.aemeasurable (by fun_prop), hmargY]
  rw [mutualInfoRV_def, mutualInfo_def, hfst, hsnd, hjoint,
    show μ.prod (gaussianReal 0 vY) = μ ⊗ₘ Kernel.const ℝ (gaussianReal 0 vY) from
      Measure.compProd_const.symm,
    TauCeti.klDiv_compProd_right]
  have hintegrand : ∀ x : ℝ, klDiv (κ x) (Kernel.const ℝ (gaussianReal 0 vY) x) =
      ENNReal.ofReal (2⁻¹ * (Real.log ((vY : ℝ) / vN) +
        ((vN : ℝ) + (a * x) ^ 2) / vY - 1)) := fun x ↦ by
    change klDiv (gaussianReal (a * x) vN) (gaussianReal 0 vY) = _
    simpa [sub_zero] using klDiv_gaussianReal (a * x) 0 hvN hvY
  simp_rw [hintegrand]
  have hvN_pos : (0 : ℝ) < vN := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hvY_pos : (0 : ℝ) < vY := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvY)
  have hnonneg : ∀ x : ℝ,
      0 ≤ 2⁻¹ * (Real.log ((vY : ℝ) / vN) + ((vN : ℝ) + (a * x) ^ 2) / vY - 1) := fun x ↦ by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hvN_pos hvY_pos)
    rw [Real.log_div hvN_pos.ne' hvY_pos.ne'] at hlog
    rw [Real.log_div hvY_pos.ne' hvN_pos.ne', add_div]
    have hsq : 0 ≤ (a * x) ^ 2 / vY := by positivity
    linarith
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa only [sub_zero] using integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) 0
  have hform : (fun x : ℝ ↦ 2⁻¹ * (Real.log ((vY : ℝ) / vN) +
      ((vN : ℝ) + (a * x) ^ 2) / vY - 1)) =
      fun x ↦ 2⁻¹ * (Real.log ((vY : ℝ) / vN) + (vN : ℝ) / vY - 1) +
        (2⁻¹ * a ^ 2 / vY) * x ^ 2 := by ext x; ring
  have hint : Integrable
      (fun x ↦ 2⁻¹ * (Real.log ((vY : ℝ) / vN) + ((vN : ℝ) + (a * x) ^ 2) / vY - 1)) μ := by
    rw [hform]; exact (integrable_const _).add (hsq_int.const_mul _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnonneg)]
  congr 1
  have hint_sq : ∫ x : ℝ, x ^ 2 ∂μ = vX := by
    simpa [μ] using
      integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal (μ := 0) (v := vX) 2) 0
  rw [hform, integral_add (integrable_const _) (hsq_int.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hint_sq]
  have hvY_coe : (vY : ℝ) = a ^ 2 * vX + vN := by dsimp only [vY]; push_cast; rfl
  have hratio : (vY : ℝ) / vN = 1 + a ^ 2 * (vX : ℝ) / (vN : ℝ) := by
    rw [hvY_coe]; field_simp [hvN_pos.ne']; ring
  have hcancel : (vN : ℝ) / vY + a ^ 2 * vX / vY - 1 = 0 := by
    rw [← add_div, add_comm (vN : ℝ), ← hvY_coe, div_self hvY_pos.ne', sub_self]
  rw [← hratio]; linear_combination 2⁻¹ * hcancel

private def complexEquivRealProd : ℂ ≃ᵐ ℝ × ℝ where
  toFun z := (z.re, z.im)
  invFun p := (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  left_inv z := Complex.re_add_im z
  right_inv p := by ext <;> simp
  measurable_toFun := Complex.continuous_re.measurable.prodMk Complex.continuous_im.measurable
  measurable_invFun :=
    ((Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).measurable

private lemma smul_one_complex_posSemidef {ι : Type*} [DecidableEq ι]
    {v : ℝ} (hv : 0 ≤ v) : ((v : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  have hdiag : (v : ℂ) • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ ↦ (v : ℂ)) := by
    ext i j; simp [Matrix.one_apply, Matrix.diagonal]
  rw [hdiag]
  exact Matrix.posSemidef_diagonal_iff.2 fun _ ↦ Complex.zero_le_real.mpr hv

private lemma map_complexEquivRealProd_complexCSCG {v : ℝ} (hv : 0 ≤ v) :
    (complexCSCG v).map complexEquivRealProd =
      (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal) := by
  have h := map_re_im_sub_eval_properComplexGaussianMeasure (0 : Fin 1 → ℂ)
    (smul_one_complex_posSemidef (ι := Fin 1) hv) 0
  rw [complexCSCG_def, Measure.map_map complexEquivRealProd.measurable (measurable_pi_apply 0)]
  simpa [complexEquivRealProd, sub_zero, Function.comp_def] using h

/-- Centered scalar complex Gaussian `complexCSCG v` is invariant under unit-modulus rotations. -/
theorem complexCSCG_rotation (v : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    (complexCSCG v).map (fun z ↦ u * z) = complexCSCG v := by
  rw [complexCSCG_def, Measure.map_map (measurable_const_mul u) (measurable_pi_apply 0)]
  have hrot := properComplexGaussianMeasure_centered_rotation
    ((v : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) hu
  have heq : (fun x : ℂ ↦ u * x) ∘ (fun z : Fin 1 → ℂ ↦ z 0) =
      (fun z : Fin 1 → ℂ ↦ z 0) ∘ (fun z ↦ u • z) := rfl
  rw [heq, ← Measure.map_map (measurable_pi_apply 0) (by fun_prop), hrot]

/-- Centered scalar complex Gaussian `complexCSCG v` is invariant under negation. -/
theorem complexCSCG_neg (v : ℝ) : (complexCSCG v).map (fun z : ℂ ↦ -z) = complexCSCG v := by
  simpa using complexCSCG_rotation v (u := -1) (by simp)

/-- Closed-form mutual information for the scalar circularly symmetric complex AWGN channel
$Y = a S + N$ with independent $S \sim \mathcal{CN}(0, \Omega)$ and
$N \sim \mathcal{CN}(0, \sigma^2)$. -/
theorem mutualInfoRV_complexCSCG_awgn {Ω σ : ℝ} (hΩ : 0 ≤ Ω) (hσ : 0 < σ) (a : ℂ) :
    mutualInfoRV Prod.fst (fun p : ℂ × ℂ ↦ a * p.1 + p.2)
        ((complexCSCG Ω).prod (complexCSCG (σ ^ 2))) =
      ENNReal.ofReal (Real.log (1 + ‖a‖ ^ 2 * Ω / σ ^ 2)) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_mul, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, add_zero, Real.log_one, ENNReal.ofReal_zero]
    rw [mutualInfoRV_eq_zero_iff_indepFun measurable_fst.aemeasurable measurable_snd.aemeasurable]
    exact indepFun_prod measurable_id measurable_id
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  let u : ℂ := a / (‖a‖ : ℂ)
  have hu : ‖u‖ = 1 := by simp [u, ha_pos.ne']
  have hua : (‖a‖ : ℂ) * u = a := by dsimp [u]; field_simp [Complex.ofReal_ne_zero.mpr ha_pos.ne']
  let P := (complexCSCG Ω).prod (complexCSCG (σ ^ 2))
  let e_rot : ℂ ≃ᵐ ℂ :=
    { toEquiv := Equiv.mulLeft₀ u (fun h0 ↦ by simp [h0] at hu)
      measurable_toFun := measurable_const_mul u
      measurable_invFun := measurable_const_mul u⁻¹ }
  have hP_rot : P.map (Prod.map (fun z ↦ u * z) id) = P := by
    dsimp only [P]
    rw [← Measure.map_prod_map _ _ (measurable_const_mul u) measurable_id,
      complexCSCG_rotation Ω hu, Measure.map_id]
  have hstep1 : mutualInfoRV Prod.fst (fun p : ℂ × ℂ ↦ a * p.1 + p.2) P =
      mutualInfoRV Prod.fst (fun p : ℂ × ℂ ↦ (‖a‖ : ℂ) * p.1 + p.2) P := by
    have hcomp := mutualInfoRV_comp_left_of_leftInverse (P := P)
      (X := Prod.fst) (Y := fun p ↦ a * p.1 + p.2)
      measurable_fst.aemeasurable (by fun_prop) e_rot.measurable e_rot.symm.measurable
      e_rot.left_inv
    rw [← hcomp, show (fun p : ℂ × ℂ ↦ a * p.1 + p.2) =
        fun p : ℂ × ℂ ↦ (‖a‖ : ℂ) * (u * p.1) + p.2 from by ext p; rw [← mul_assoc, hua]]
    conv_rhs => rw [← hP_rot]
    rw [mutualInfoRV_map (by fun_prop) measurable_fst (by fun_prop)]; rfl
  rw [hstep1]
  let vX : ℝ≥0 := (Ω / 2).toNNReal; let vN : ℝ≥0 := (σ ^ 2 / 2).toNNReal
  have hvN : vN ≠ 0 :=
    (NNReal.coe_pos.mp (by rw [Real.coe_toNNReal _ (by positivity)]; positivity)).ne'
  let μ₀ := gaussianReal 0 vX; let ν₀ := gaussianReal 0 vN
  let Q := (μ₀.prod ν₀).prod (μ₀.prod ν₀)
  let e_swap := prodProdProdCommME ℝ ℝ ℝ ℝ
  have hP_eq : P =
      Q.map (Prod.map complexEquivRealProd.symm complexEquivRealProd.symm ∘ e_swap) := by
    have hS : complexCSCG Ω = (μ₀.prod μ₀).map complexEquivRealProd.symm := by
      rw [← map_complexEquivRealProd_complexCSCG hΩ,
        Measure.map_map complexEquivRealProd.symm.measurable complexEquivRealProd.measurable]; simp
    have hN : complexCSCG (σ ^ 2) = (ν₀.prod ν₀).map complexEquivRealProd.symm := by
      rw [← map_complexEquivRealProd_complexCSCG (sq_nonneg σ),
        Measure.map_map complexEquivRealProd.symm.measurable complexEquivRealProd.measurable]; simp
    dsimp only [P, e_swap]
    rw [← Measure.map_map
        (complexEquivRealProd.symm.measurable.prodMap complexEquivRealProd.symm.measurable)
        (prodProdProdCommME ℝ ℝ ℝ ℝ).measurable,
      (measurePreserving_prodProdProdComm μ₀ ν₀ μ₀ ν₀).map_eq,
      ← Measure.map_prod_map _ _ complexEquivRealProd.symm.measurable
        complexEquivRealProd.symm.measurable, ← hS, ← hN]
  let r := ‖a‖
  rw [hP_eq, mutualInfoRV_map (by fun_prop) measurable_fst (by fun_prop),
    ← mutualInfoRV_comp_equiv (P := Q) (by fun_prop) (by fun_prop)
      complexEquivRealProd complexEquivRealProd]
  have hlin_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1, r * p.1 + p.2)) :=
    measurable_fst.prodMk (((measurable_const_mul r).comp measurable_fst).add measurable_snd)
  have hsplit := mutualInfoRV_prodMk_prodMk_of_indepFun (P := Q)
    (X₁ := fun q ↦ q.1.1) (Y₁ := fun q ↦ r * q.1.1 + q.1.2)
    (X₂ := fun q ↦ q.2.1) (Y₂ := fun q ↦ r * q.2.1 + q.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    ((indepFun_prod measurable_id measurable_id).comp hlin_meas hlin_meas)
  have heq_fn : mutualInfoRV
      (complexEquivRealProd ∘ (Prod.fst ∘ (Prod.map (⇑complexEquivRealProd.symm)
        (⇑complexEquivRealProd.symm) ∘ ⇑e_swap)))
      (complexEquivRealProd ∘ ((fun p : ℂ × ℂ ↦ (‖a‖ : ℂ) * p.1 + p.2) ∘
        (Prod.map (⇑complexEquivRealProd.symm) (⇑complexEquivRealProd.symm) ∘ ⇑e_swap))) Q =
      mutualInfoRV (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (q.1.1, q.2.1))
        (fun q : (ℝ × ℝ) × (ℝ × ℝ) ↦ (r * q.1.1 + q.1.2, r * q.2.1 + q.2.2)) Q := by
    congr 1 <;> ext q <;> simp [complexEquivRealProd, r, e_swap, prodProdProdCommME]
  have hcoord : ∀ (π : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ),
      MeasurePreserving π Q (μ₀.prod ν₀) →
      mutualInfoRV (fun q ↦ (π q).1) (fun q ↦ r * (π q).1 + (π q).2) Q =
        ENNReal.ofReal (2⁻¹ * Real.log (1 + r ^ 2 * (vX : ℝ) / (vN : ℝ))) := fun π hπ ↦ by
    rw [show (fun q ↦ (π q).1) = Prod.fst ∘ π from rfl,
      show (fun q ↦ r * (π q).1 + (π q).2) = (fun p : ℝ × ℝ ↦ r * p.1 + p.2) ∘ π from rfl,
      ← mutualInfoRV_map hπ.measurable.aemeasurable measurable_fst (by fun_prop), hπ.map_eq]
    exact mutualInfoRV_gaussianReal_awgn vX vN hvN r
  have hpos_log : 0 ≤ 2⁻¹ * Real.log (1 + r ^ 2 * (vX : ℝ) / (vN : ℝ)) := by
    refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
    have : 0 ≤ r ^ 2 * (vX : ℝ) / (vN : ℝ) := by positivity
    linarith
  rw [heq_fn, hsplit, hcoord Prod.fst measurePreserving_fst, hcoord Prod.snd measurePreserving_snd,
    ← ENNReal.ofReal_add hpos_log hpos_log,
    Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  congr 1
  have hdiv : (Ω / 2) / (σ ^ 2 / 2) = Ω / σ ^ 2 := by field_simp
  rw [mul_div_assoc, hdiv]; dsimp only [r]; ring_nf

/-- An i.i.d. proper complex Gaussian vector `properComplexGaussianMeasure 0 ((v : ℂ) • 1)`
equals the finite product measure `Measure.pi (fun _ ↦ complexCSCG v)`. -/
theorem properComplexGaussianMeasure_smul_one_eq_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {v : ℝ} (hv : 0 ≤ v) :
    properComplexGaussianMeasure (0 : ι → ℂ) ((v : ℂ) • (1 : Matrix ι ι ℂ)) =
      Measure.pi (fun _ : ι ↦ complexCSCG v) := by
  let r := Real.sqrt (v / 2)
  have hr_sq : r ^ 2 = v / 2 := Real.sq_sqrt (by positivity)
  have hcov : complexGaussianRealCovariance ((v : ℂ) • (1 : Matrix ι ι ℂ)) =
      r ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := by
    rw [hr_sq]; ext a b; cases a <;> cases b <;>
      simp [complexGaussianRealCovariance_inl_inl, complexGaussianRealCovariance_inl_inr,
        complexGaussianRealCovariance_inr_inl, complexGaussianRealCovariance_inr_inr,
        Matrix.one_apply] <;>
      split_ifs <;> simp
  have hstd : multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (r ^ 2 • (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) =
      ((Measure.pi fun _ : ι ⊕ ι ↦ gaussianReal 0 1).map
        (fun x : ι ⊕ ι → ℝ ↦ r • WithLp.toLp 2 x)) := by
    have hsmul := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (ι ⊕ ι))
      (Matrix.PosSemidef.one (n := ι ⊕ ι) (R := ℝ)) 0 r
    rw [smul_zero, add_zero] at hsmul
    rw [← hsmul, multivariateGaussian_one_eq_map_pi, Measure.map_map (by fun_prop) (by fun_prop)]
    simp only [zero_add]; rfl
  let μ₀ := gaussianReal 0 1; let ν₀ := μ₀.prod μ₀
  let eProd : (ι → ℝ × ℝ) ≃ᵐ (ι ⊕ ι → ℝ) :=
    { toEquiv :=
        { toFun := fun f ↦ Sum.elim (fun i ↦ (f i).1) (fun i ↦ (f i).2)
          invFun := fun x i ↦ (x (Sum.inl i), x (Sum.inr i))
          left_inv := fun f ↦ by ext i <;> rfl
          right_inv := fun x ↦ by ext k; cases k <;> rfl }
      measurable_toFun := Measurable.of_eval fun k ↦ by
        cases k with
        | inl i => exact measurable_fst.comp (measurable_pi_apply i)
        | inr i => exact measurable_snd.comp (measurable_pi_apply i)
      measurable_invFun := Measurable.of_eval fun i ↦
        (measurable_pi_apply (Sum.inl i)).prodMk (measurable_pi_apply (Sum.inr i)) }
  have hpi_sum : (Measure.pi fun _ : ι ↦ ν₀).map eProd = Measure.pi fun _ : ι ⊕ ι ↦ μ₀ := by
    refine (Measure.pi_eq fun t ht ↦ ?_).symm
    rw [Measure.map_apply eProd.measurable (MeasurableSet.univ_pi ht)]
    have hpre : eProd ⁻¹' (Set.univ.pi t) =
        Set.univ.pi (fun i ↦ t (Sum.inl i) ×ˢ t (Sum.inr i)) := by
      ext f; simp only [Set.mem_preimage, Set.mem_univ_pi, eProd, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, Sum.forall, Sum.elim_inl, Sum.elim_inr, Set.mem_prod]
      exact ⟨fun ⟨h1, h2⟩ i ↦ ⟨h1 i, h2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    rw [hpre, Measure.pi_pi]
    simp only [ν₀, Measure.prod_prod, Finset.prod_mul_distrib, Fintype.prod_sum_type]
  have hsingle : ν₀.map (fun p : ℝ × ℝ ↦ ((r * p.1 : ℝ) : ℂ) + ((r * p.2 : ℝ) : ℂ) * Complex.I) =
      complexCSCG v := by
    have hgauss : μ₀.map (fun x : ℝ ↦ r * x) = gaussianReal 0 (v / 2).toNNReal := by
      rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, mul_one, hr_sq,
        Real.coe_toNNReal _ (by positivity)]
    have hprod_map : ν₀.map (fun p : ℝ × ℝ ↦ (r * p.1, r * p.2)) =
        (gaussianReal 0 (v / 2).toNNReal).prod (gaussianReal 0 (v / 2).toNNReal) := by
      change (μ₀.prod μ₀).map (Prod.map (fun x ↦ r * x) (fun x ↦ r * x)) = _
      rw [← hgauss, ← Measure.map_prod_map _ _ (measurable_const_mul r) (measurable_const_mul r)]
    rw [show (fun p : ℝ × ℝ ↦ ((r * p.1 : ℝ) : ℂ) + ((r * p.2 : ℝ) : ℂ) * Complex.I) =
        (⇑complexEquivRealProd.symm) ∘ (fun p : ℝ × ℝ ↦ (r * p.1, r * p.2)) from by
          ext p; simp [complexEquivRealProd],
      ← Measure.map_map complexEquivRealProd.symm.measurable (by fun_prop), hprod_map,
      ← map_complexEquivRealProd_complexCSCG hv,
      Measure.map_map complexEquivRealProd.symm.measurable complexEquivRealProd.measurable]; simp
  rw [properComplexGaussianMeasure_def, map_zero, hcov, hstd,
    Measure.map_map (by fun_prop) (by fun_prop), ← hpi_sum,
    Measure.map_map (by fun_prop) eProd.measurable, Function.comp_assoc]
  have hcomp : (⇑(complexToRealEuclidean ι).symm) ∘
      ((fun x : ι ⊕ ι → ℝ ↦ r • WithLp.toLp 2 x) ∘ ⇑eProd) =
      fun f i ↦ ((r * (f i).1 : ℝ) : ℂ) + ((r * (f i).2 : ℝ) : ℂ) * Complex.I := by
    ext f i; simp [complexToRealEuclidean_symm_apply, eProd]
  rw [hcomp, Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) ↦
    ((r * p.1 : ℝ) : ℂ) + ((r * p.2 : ℝ) : ℂ) * Complex.I) (fun _ ↦ by fun_prop)]
  simp only [hsingle]

/-- Closed-form mutual information for the vector i.i.d. complex AWGN channel
$\bm{Y} = a \bm{S} + \bm{N}$ with independent $\bm{S} \sim \mathcal{CN}(0, \Omega I_N)$ and
$\bm{N} \sim \mathcal{CN}(0, \sigma^2 I_N)$. -/
theorem mutualInfoRV_properComplexGaussianMeasure_smul_one_awgn (N : ℕ) {Ω σ : ℝ}
    (hΩ : 0 ≤ Ω) (hσ : 0 < σ) (a : ℂ) :
    mutualInfoRV Prod.fst (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ fun i ↦ a * p.1 i + p.2 i)
        ((properComplexGaussianMeasure 0 ((Ω : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).prod
          (properComplexGaussianMeasure 0
            (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) =
      ENNReal.ofReal ((N : ℝ) * Real.log (1 + ‖a‖ ^ 2 * Ω / σ ^ 2)) := by
  rw [properComplexGaussianMeasure_smul_one_eq_pi hΩ,
    properComplexGaussianMeasure_smul_one_eq_pi (sq_nonneg σ),
    mutualInfoRV_prod_pi _ _ (fun _ q ↦ a * q.1 + q.2) (fun _ ↦ by fun_prop),
    Finset.sum_congr rfl fun _ _ ↦ mutualInfoRV_complexCSCG_awgn hΩ hσ a,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]

end GaussianChannels

/-! ### 3. Vector MRC Orthogonal Projection and Gaussian Independence -/

section MRCProjection

/-- Complex Hermitian inner product $\langle u, y \rangle = \sum_i u_i^* y_i$ on `Fin N → ℂ`. -/
def mrcDot {N : ℕ} (u y : Fin N → ℂ) : ℂ := ∑ i, star (u i) * y i

lemma mrcDot_def {N : ℕ} (u y : Fin N → ℂ) : mrcDot u y = ∑ i, star (u i) * y i := by rfl

@[simp]
theorem mrcDot_apply {N : ℕ} (u y : Fin N → ℂ) : mrcDot u y = ∑ i, star (u i) * y i := by rfl

@[fun_prop]
theorem continuous_mrcDot {N : ℕ} (u : Fin N → ℂ) : Continuous (mrcDot u) := by
  rw [show mrcDot u = fun y ↦ ∑ i, star (u i) * y i from funext (mrcDot_apply u)]
  fun_prop

@[fun_prop]
theorem measurable_mrcDot {N : ℕ} (u : Fin N → ℂ) : Measurable (mrcDot u) :=
  (continuous_mrcDot u).measurable

/-- Unit-norm direction vector $u = \|h\|_2^{-1} h$ for $h : \mathrm{Fin}\,N \to \mathbb{C}$. -/
def mrcUnitVec {N : ℕ} (h : Fin N → ℂ) : Fin N → ℂ :=
  ((Real.sqrt (∑ i, ‖h i‖ ^ 2))⁻¹ : ℂ) • h

lemma mrcUnitVec_def {N : ℕ} (h : Fin N → ℂ) :
    mrcUnitVec h = ((Real.sqrt (∑ i, ‖h i‖ ^ 2))⁻¹ : ℂ) • h := by rfl

theorem mrcUnitVec_norm_sq_pos {N : ℕ} {h : Fin N → ℂ} (hh : h ≠ 0) :
    0 < ∑ i, ‖h i‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hh
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

/-- A nonzero vector's direction `mrcUnitVec h` has unit complex inner product with itself. -/
theorem mrcDot_mrcUnitVec_self {N : ℕ} {h : Fin N → ℂ} (hh : h ≠ 0) :
    mrcDot (mrcUnitVec h) (mrcUnitVec h) = 1 := by
  have hpos := mrcUnitVec_norm_sq_pos hh
  simp only [mrcDot_apply, mrcUnitVec_def, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  calc ∑ i : Fin N, (starRingEnd ℂ) (h i) * (↑√(∑ j, ‖h j‖ ^ 2))⁻¹ *
        ((↑√(∑ j, ‖h j‖ ^ 2))⁻¹ * h i)
    _ = ((Real.sqrt (∑ j, ‖h j‖ ^ 2) ^ 2 : ℝ)⁻¹ : ℂ) * ∑ i, ((‖h i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast; rw [← Complex.conj_mul']; ring
    _ = 1 := by
      rw [Real.sq_sqrt hpos.le, ← Complex.ofReal_sum]
      exact_mod_cast inv_mul_cancel₀ hpos.ne'

/-- Taking `mrcDot (mrcUnitVec h) h` recovers the Euclidean norm `Real.sqrt (∑ i, ‖h i‖ ^ 2)`. -/
theorem mrcDot_mrcUnitVec_left {N : ℕ} {h : Fin N → ℂ} (hh : h ≠ 0) :
    mrcDot (mrcUnitVec h) h = (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) := by
  have hpos := mrcUnitVec_norm_sq_pos hh
  have hsqrt : Real.sqrt (∑ i, ‖h i‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  simp only [mrcDot_apply, mrcUnitVec_def, Pi.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
    map_inv₀, Complex.conj_ofReal]
  calc ∑ i : Fin N, (starRingEnd ℂ) (h i) * (↑√(∑ j, ‖h j‖ ^ 2))⁻¹ * h i
    _ = ((Real.sqrt (∑ j, ‖h j‖ ^ 2))⁻¹ : ℂ) * ∑ i, ((‖h i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_comm ((starRingEnd ℂ) (h i)), mul_assoc, Complex.conj_mul']; push_cast; rfl
    _ = (Real.sqrt (∑ j, ‖h j‖ ^ 2) : ℂ) := by
      rw [← Complex.ofReal_sum]
      conv_lhs => rhs; rw [← Real.sq_sqrt hpos.le]
      exact_mod_cast (by field_simp [hsqrt] :
        (Real.sqrt (∑ j, ‖h j‖ ^ 2))⁻¹ * (Real.sqrt (∑ j, ‖h j‖ ^ 2)) ^ 2 =
          Real.sqrt (∑ j, ‖h j‖ ^ 2))

/-- Orthogonal decomposition $\Phi_u(y) = (\langle u, y \rangle,\, y - \langle u, y \rangle u)$. -/
def mrcSplit {N : ℕ} (u y : Fin N → ℂ) : ℂ × (Fin N → ℂ) := (mrcDot u y, y - mrcDot u y • u)

lemma mrcSplit_def {N : ℕ} (u y : Fin N → ℂ) :
    mrcSplit u y = (mrcDot u y, y - mrcDot u y • u) := by rfl

@[simp]
theorem mrcSplit_apply {N : ℕ} (u y : Fin N → ℂ) :
    mrcSplit u y = (mrcDot u y, y - mrcDot u y • u) := by rfl

@[fun_prop]
theorem measurable_mrcSplit {N : ℕ} (u : Fin N → ℂ) : Measurable (mrcSplit u) := by
  rw [show mrcSplit u = fun y ↦ (mrcDot u y, y - mrcDot u y • u) from funext (mrcSplit_apply u)]
  exact (measurable_mrcDot u).prodMk (measurable_id.sub ((measurable_mrcDot u).smul_const u))

/-- Left inverse $\Psi_u(z, w) = z u + w$ of `mrcSplit u`. -/
def mrcRecombine {N : ℕ} (u : Fin N → ℂ) (p : ℂ × (Fin N → ℂ)) : Fin N → ℂ := p.1 • u + p.2

lemma mrcRecombine_def {N : ℕ} (u : Fin N → ℂ) (p : ℂ × (Fin N → ℂ)) :
    mrcRecombine u p = p.1 • u + p.2 := by rfl

@[simp]
theorem mrcRecombine_apply {N : ℕ} (u : Fin N → ℂ) (p : ℂ × (Fin N → ℂ)) :
    mrcRecombine u p = p.1 • u + p.2 := by rfl

@[fun_prop]
theorem measurable_mrcRecombine {N : ℕ} (u : Fin N → ℂ) : Measurable (mrcRecombine u) := by
  rw [show mrcRecombine u = fun p ↦ p.1 • u + p.2 from funext (mrcRecombine_apply u)]
  exact (measurable_fst.smul_const u).add measurable_snd

theorem mrcRecombine_mrcSplit {N : ℕ} (u : Fin N → ℂ) :
    Function.LeftInverse (mrcRecombine u) (mrcSplit u) := fun y ↦ by
  simp [mrcRecombine_apply, mrcSplit_apply]

theorem mrcSplit_injective {N : ℕ} (u : Fin N → ℂ) : Function.Injective (mrcSplit u) :=
  (mrcRecombine_mrcSplit u).injective

/-- Action of `mrcSplit (mrcUnitVec h)` on a rank-one signal plus noise $h x + z$. -/
theorem mrcSplit_signal_add_noise {N : ℕ} {h : Fin N → ℂ} (hh : h ≠ 0) (x : ℂ) (z : Fin N → ℂ) :
    mrcSplit (mrcUnitVec h) (fun i ↦ h i * x + z i) =
      ((Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * x + mrcDot (mrcUnitVec h) z,
        z - mrcDot (mrcUnitVec h) z • mrcUnitVec h) := by
  let u := mrcUnitVec h
  have hsqrt : Real.sqrt (∑ i, ‖h i‖ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (mrcUnitVec_norm_sq_pos hh)).ne'
  have hu_h : h = (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) • u := by
    ext i; simp [u, mrcUnitVec_def, Complex.ofReal_ne_zero.mpr hsqrt]
  have hdot : mrcDot u (fun i ↦ h i * x + z i) =
      (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * x + mrcDot u z := by
    calc mrcDot u (fun i ↦ h i * x + z i)
      _ = (∑ i, star (u i) * h i) * x + ∑ i, star (u i) * z i := by
        simp only [mrcDot_apply, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
      _ = (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * x + mrcDot u z := by
        rw [← mrcDot_apply, mrcDot_mrcUnitVec_left hh]; rfl
  rw [mrcSplit_apply, hdot]
  congr 1; ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : h i * x = ((Real.sqrt (∑ j, ‖h j‖ ^ 2) : ℂ) * x) * u i := by
    conv_lhs => rw [hu_h]
    simp [mul_left_comm, mul_comm]
  rw [hterm]; ring

/-- Along any unit vector `u` (`mrcDot u u = 1`), `mrcDot u Z` of
$Z \sim \mathcal{CN}(0, \sigma^2 I_N)$ has law `complexCSCG (σ ^ 2)`. -/
theorem map_mrcDot_properComplexGaussianMeasure {N : ℕ} {u : Fin N → ℂ} (hu : mrcDot u u = 1)
    (σ : ℝ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ)
      (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))).map (mrcDot u) =
      complexCSCG (σ ^ 2) := by
  let C : Matrix (Fin N) (Fin N) ℂ := ((σ ^ 2 : ℝ) : ℂ) • 1
  have hC : C.PosSemidef := smul_one_complex_posSemidef (ι := Fin N) (sq_nonneg σ)
  let L : Matrix (Fin 1) (Fin N) ℂ := Matrix.of (fun _ i ↦ star (u i))
  have hcov : L * C * Lᴴ = ((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    dsimp only [C]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    congr 1; ext a b; fin_cases a; fin_cases b
    simp only [L, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_star,
      Matrix.one_apply_eq]
    exact hu
  have haff := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hC L 0
  simp only [Matrix.mulVec_zero, add_zero] at haff
  rw [hcov] at haff
  have heval : mrcDot u = (fun w : Fin 1 → ℂ ↦ w 0) ∘ (fun z ↦ L *ᵥ z) := by
    ext z; simp [L, Matrix.mulVec, dotProduct, mrcDot_apply]
  rw [heval, ← Measure.map_map (measurable_pi_apply 0) (by fun_prop), haff, complexCSCG_def]

/-- For any unit vector `u` (`mrcDot u u = 1`) and $Z \sim \mathcal{CN}(0, \sigma^2 I_N)$, the
parallel component `mrcDot u Z` and orthogonal component `Z - mrcDot u Z • u` are independent. -/
theorem indepFun_mrcSplit_properComplexGaussianMeasure {N : ℕ} {u : Fin N → ℂ}
    (hu : mrcDot u u = 1) (σ : ℝ) :
    IndepFun (mrcDot u) (fun z ↦ z - mrcDot u z • u)
      (properComplexGaussianMeasure (0 : Fin N → ℂ)
        (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) := by
  let C : Matrix (Fin N) (Fin N) ℂ := ((σ ^ 2 : ℝ) : ℂ) • 1
  have hC := smul_one_complex_posSemidef (ι := Fin N) (sq_nonneg σ)
  let M : Matrix (Fin 1 ⊕ Fin N) (Fin N) ℂ := Matrix.of fun a i ↦
    match a with
    | Sum.inl _ => star (u i)
    | Sum.inr j => (1 : Matrix (Fin N) (Fin N) ℂ) j i - u j * star (u i)
  have hMz : ∀ z : Fin N → ℂ, M *ᵥ z = Sum.elim (fun _ ↦ mrcDot u z) (z - mrcDot u z • u) := by
    intro z; ext a; cases a with
    | inl a => simp [M, Matrix.mulVec, dotProduct, mrcDot_apply]
    | inr j =>
      simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, mrcDot_apply, sub_mul, Finset.sum_sub_distrib,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
  let D : Matrix (Fin 1 ⊕ Fin N) (Fin 1 ⊕ Fin N) ℂ := M * C * Mᴴ
  have hD : D.PosSemidef := hC.mul_mul_conjTranspose_same M
  have hD_cross : ∀ (a : Fin 1) (b : Fin N), D (Sum.inl a) (Sum.inr b) = 0 := by
    intro a b
    have h1 : ∑ i : Fin N, star (u i) *
        (star ((1 : Matrix (Fin N) (Fin N) ℂ) b i) - star (star (u i)) * star (u b)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, star_star, Matrix.one_apply]
      have hfst : ∑ i : Fin N, star (u i) * star (if b = i then (1 : ℂ) else 0) = star (u b) := by
        simp [apply_ite]
      have hsnd : ∑ i : Fin N, star (u i) * (u i * star (u b)) = star (u b) := by
        calc ∑ i : Fin N, star (u i) * (u i * star (u b))
          _ = (∑ i : Fin N, star (u i) * u i) * star (u b) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = 1 * star (u b) := by rw [← mrcDot_apply, hu]
          _ = star (u b) := one_mul _
      rw [hfst, hsnd, sub_self]
    have hmul := congrArg (((σ ^ 2 : ℝ) : ℂ) * ·) h1
    simp only [Finset.mul_sum, mul_zero] at hmul
    simpa [D, C, M, Matrix.mul_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul, mul_assoc] using hmul
  let P := properComplexGaussianMeasure (0 : Fin N → ℂ) C
  have haff : P.map (fun z ↦ M *ᵥ z) = properComplexGaussianMeasure 0 D := by
    have h := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) hC M 0
    simp_rw [Matrix.mulVec_zero, add_zero] at h
    exact h
  let S := complexGaussianRealCovariance D
  have hS : S.PosSemidef := (posSemidef_complexGaussianRealCovariance_iff D).2 hD
  let e : (Fin 1 ⊕ Fin 1) ⊕ (Fin N ⊕ Fin N) ≃ (Fin 1 ⊕ Fin N) ⊕ (Fin 1 ⊕ Fin N) :=
    Equiv.sumSumSumComm (Fin 1) (Fin 1) (Fin N) (Fin N)
  let S' := S.submatrix e e
  have hS' : S'.PosSemidef := hS.submatrix e
  have hS'_zero : S'.submatrix Sum.inl Sum.inr = 0 := by
    ext i j; cases i <;> cases j <;> simp [S', S, e, hD_cross]
  have hind_gauss := (indepFun_sumEquivProd_multivariateGaussian_iff (0 : EuclideanSpace ℝ _) hS').2
    hS'_zero
  let reidx : EuclideanSpace ℝ ((Fin 1 ⊕ Fin N) ⊕ (Fin 1 ⊕ Fin N)) →
      EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin N ⊕ Fin N)) :=
    fun x ↦ WithLp.toLp 2 (fun k ↦ x (e k))
  have hreidx_meas : Measurable reidx :=
    (PiLp.continuous_toLp 2 _).measurable.comp
      (Measurable.of_eval fun k ↦ (EuclideanSpace.proj (e k)).continuous.measurable)
  let φ : (Fin N → ℂ) → EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin N ⊕ Fin N)) :=
    fun z ↦ reidx (complexToRealEuclidean (Fin 1 ⊕ Fin N) (M *ᵥ z))
  have hφ_meas : Measurable φ :=
    hreidx_meas.comp ((complexToRealEuclidean _).continuous.measurable.comp (by fun_prop))
  have h0 : (WithLp.toLp 2 fun _ : (Fin 1 ⊕ Fin 1) ⊕ (Fin N ⊕ Fin N) ↦ (0 : ℝ)) = 0 := rfl
  have hmap_S' : P.map φ = multivariateGaussian 0 S' := by
    rw [show φ = (reidx ∘ complexToRealEuclidean _) ∘ (fun z ↦ M *ᵥ z) from rfl,
      ← Measure.map_map (hreidx_meas.comp (complexToRealEuclidean _).continuous.measurable)
        (by fun_prop), haff,
      ← Measure.map_map hreidx_meas (complexToRealEuclidean _).continuous.measurable,
      map_complexToRealEuclidean_properComplexGaussianMeasure, map_zero]
    simpa [S', S, reidx, h0] using map_comp_multivariateGaussian (0 : EuclideanSpace ℝ _) hS e
  have hsep_meas : Measurable (EuclideanSpace.sumEquivProd :
      EuclideanSpace ℝ ((Fin 1 ⊕ Fin 1) ⊕ (Fin N ⊕ Fin N)) →
        EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) × EuclideanSpace ℝ (Fin N ⊕ Fin N)) :=
    EuclideanSpace.sumEquivProd.continuous.measurable
  have hind_comp : IndepFun (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).1)
      (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).2) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp (hsep_meas.comp hφ_meas)).aemeasurable
      (measurable_snd.comp (hsep_meas.comp hφ_meas)).aemeasurable).2 ?_
    have h1 : P.map (fun z ↦ ((EuclideanSpace.sumEquivProd (φ z)).1,
        (EuclideanSpace.sumEquivProd (φ z)).2)) =
        (multivariateGaussian 0 S').map (fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
          (EuclideanSpace.sumEquivProd x).2)) := by
      rw [← hmap_S', Measure.map_map hsep_meas hφ_meas]; rfl
    have h2 : P.map (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).1) =
        (multivariateGaussian 0 S').map (fun x ↦ (EuclideanSpace.sumEquivProd x).1) := by
      rw [show (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).1) =
          (Prod.fst ∘ EuclideanSpace.sumEquivProd) ∘ φ from rfl,
        ← Measure.map_map (measurable_fst.comp hsep_meas) hφ_meas, hmap_S']; rfl
    have h3 : P.map (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).2) =
        (multivariateGaussian 0 S').map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) := by
      rw [show (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).2) =
          (Prod.snd ∘ EuclideanSpace.sumEquivProd) ∘ φ from rfl,
        ← Measure.map_map (measurable_snd.comp hsep_meas) hφ_meas, hmap_S']; rfl
    change P.map (fun z ↦ ((EuclideanSpace.sumEquivProd (φ z)).1,
        (EuclideanSpace.sumEquivProd (φ z)).2)) =
      (P.map (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).1)).prod
        (P.map (fun z ↦ (EuclideanSpace.sumEquivProd (φ z)).2))
    rw [h1, h2, h3]
    exact (indepFun_iff_map_prod_eq_prod_map_map
      (measurable_fst.comp hsep_meas).aemeasurable
      (measurable_snd.comp hsep_meas).aemeasurable).1 hind_gauss
  let g₁ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → ℂ := fun x ↦ (complexToRealEuclidean (Fin 1)).symm x 0
  let g₂ : EuclideanSpace ℝ (Fin N ⊕ Fin N) → Fin N → ℂ := (complexToRealEuclidean (Fin N)).symm
  have hind_g := hind_comp.comp (by fun_prop : Measurable g₁) (by fun_prop : Measurable g₂)
  convert hind_g using 1 <;> ext z
  · apply Complex.ext
    · change (mrcDot u z).re =
        ((complexToRealEuclidean (Fin 1)).symm (EuclideanSpace.sumEquivProd (φ z)).1 0).re
      rw [complexToRealEuclidean_symm_apply_re]
      change (mrcDot u z).re =
        (complexToRealEuclidean (Fin 1 ⊕ Fin N) (M *ᵥ z)) (e (Sum.inl (Sum.inl 0)))
      rw [complexToRealEuclidean_apply, hMz]; rfl
    · change (mrcDot u z).im =
        ((complexToRealEuclidean (Fin 1)).symm (EuclideanSpace.sumEquivProd (φ z)).1 0).im
      rw [complexToRealEuclidean_symm_apply_im]
      change (mrcDot u z).im =
        (complexToRealEuclidean (Fin 1 ⊕ Fin N) (M *ᵥ z)) (e (Sum.inl (Sum.inr 0)))
      rw [complexToRealEuclidean_apply, hMz]; rfl
  · apply Complex.ext
    · change ((z - mrcDot u z • u) _).re =
        ((complexToRealEuclidean (Fin N)).symm (EuclideanSpace.sumEquivProd (φ z)).2 _).re
      rw [complexToRealEuclidean_symm_apply_re]
      change ((z - mrcDot u z • u) _).re =
        (complexToRealEuclidean (Fin 1 ⊕ Fin N) (M *ᵥ z)) (e (Sum.inr (Sum.inl _)))
      rw [complexToRealEuclidean_apply, hMz]; rfl
    · change ((z - mrcDot u z • u) _).im =
        ((complexToRealEuclidean (Fin N)).symm (EuclideanSpace.sumEquivProd (φ z)).2 _).im
      rw [complexToRealEuclidean_symm_apply_im]
      change ((z - mrcDot u z • u) _).im =
        (complexToRealEuclidean (Fin 1 ⊕ Fin N) (M *ᵥ z)) (e (Sum.inr (Sum.inr _)))
      rw [complexToRealEuclidean_apply, hMz]; rfl

/-- **SIMO-to-scalar AWGN mutual information reduction**: for any antenna vector
$h : \mathrm{Fin}\,N \to \mathbb{C}$, measurable $X : \Omega_1 \to \mathbb{C}$, and white noise
$Z \sim \mathcal{CN}(0, \sigma^2 I_N)$ independent of $X$,
$I(X; h X + Z) =
  I(X; \|h\|_2 X + \widetilde{Z})$ where $\widetilde{Z} \sim \mathcal{CN}(0, \sigma^2)$. -/
theorem mutualInfoRV_simo_awgn_eq_scalar {N : ℕ} (h : Fin N → ℂ) (σ : ℝ)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {μ : Measure Ω₁} [IsProbabilityMeasure μ]
    {X : Ω₁ → ℂ} (hX : Measurable X) :
    mutualInfoRV (fun p : Ω₁ × (Fin N → ℂ) ↦ X p.1) (fun p i ↦ h i * X p.1 + p.2 i)
        (μ.prod (properComplexGaussianMeasure (0 : Fin N → ℂ)
          (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)))) =
      mutualInfoRV (fun p : Ω₁ × ℂ ↦ X p.1)
        (fun p ↦ (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * X p.1 + p.2)
        (μ.prod (complexCSCG (σ ^ 2))) := by
  let ν := properComplexGaussianMeasure (0 : Fin N → ℂ)
    (((σ ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))
  by_cases hh : h = 0
  · subst hh
    simp only [Pi.zero_apply, zero_mul, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, Real.sqrt_zero, Complex.ofReal_zero]
    change mutualInfoRV (X ∘ Prod.fst) Prod.snd (μ.prod ν) =
      mutualInfoRV (X ∘ Prod.fst) Prod.snd (μ.prod (complexCSCG (σ ^ 2)))
    rw [(mutualInfoRV_eq_zero_iff_indepFun (hX.comp measurable_fst).aemeasurable
          measurable_snd.aemeasurable).2
          ((indepFun_prod measurable_id measurable_id).comp hX measurable_id),
        (mutualInfoRV_eq_zero_iff_indepFun (hX.comp measurable_fst).aemeasurable
          measurable_snd.aemeasurable).2
          ((indepFun_prod measurable_id measurable_id).comp hX measurable_id)]
  let u := mrcUnitVec h
  have hu : mrcDot u u = 1 := mrcDot_mrcUnitVec_self hh
  rw [← mutualInfoRV_comp_right_of_leftInverse (P := μ.prod ν)
      (X := fun p ↦ X p.1) (Y := fun p i ↦ h i * X p.1 + p.2 i)
      (hX.comp measurable_fst).aemeasurable (by fun_prop)
      (measurable_mrcSplit u) (measurable_mrcRecombine u) (mrcRecombine_mrcSplit u)]
  have hsplit_eq : mrcSplit u ∘ (fun p : Ω₁ × (Fin N → ℂ) ↦ fun i ↦ h i * X p.1 + p.2 i) =
      fun p ↦ ((Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * X p.1 + mrcDot u p.2,
        p.2 - mrcDot u p.2 • u) := by
    ext p
    · exact congrArg Prod.fst (mrcSplit_signal_add_noise hh (X p.1) p.2)
    · exact congrFun (congrArg Prod.snd (mrcSplit_signal_add_noise hh (X p.1) p.2)) _
  rw [hsplit_eq]
  have hind_U : (fun p : Ω₁ × (Fin N → ℂ) ↦ p.2 - mrcDot u p.2 • u) ⟂ᵢ[μ.prod ν]
      (fun p ↦ (X p.1, (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * X p.1 + mrcDot u p.2)) :=
    (indepFun_snd_comp_prod (μ := μ) (ν := ν) (measurable_mrcDot u).aemeasurable (by fun_prop)
      (indepFun_mrcSplit_properComplexGaussianMeasure hu σ)).comp measurable_id
      ((hX.comp measurable_fst).prodMk
        (((measurable_const_mul _).comp (hX.comp measurable_fst)).add measurable_snd))
  have hY_meas : AEMeasurable (fun p : Ω₁ × (Fin N → ℂ) ↦
      (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * X p.1 + mrcDot u p.2) (μ.prod ν) :=
    (((measurable_const_mul (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ)).comp
      (hX.comp measurable_fst)).add ((measurable_mrcDot u).comp measurable_snd)).aemeasurable
  rw [mutualInfoRV_eq_of_indepFun_snd (X := fun p ↦ X p.1)
      (Y := fun p : Ω₁ × (Fin N → ℂ) ↦
        (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * X p.1 + mrcDot u p.2)
      (U := fun p : Ω₁ × (Fin N → ℂ) ↦ p.2 - mrcDot u p.2 • u)
      (hX.comp measurable_fst).aemeasurable hY_meas (by fun_prop) hind_U]
  have hmap_prod : (μ.prod ν).map (Prod.map id (mrcDot u)) = μ.prod (complexCSCG (σ ^ 2)) := by
    rw [← Measure.map_prod_map _ _ measurable_id (measurable_mrcDot u), Measure.map_id,
      map_mrcDot_properComplexGaussianMeasure hu σ]
  rw [← hmap_prod]
  exact (mutualInfoRV_map (Q := μ.prod ν) (φ := Prod.map id (mrcDot u))
    (measurable_id.prodMap (measurable_mrcDot u)).aemeasurable
    (X := fun p : Ω₁ × ℂ ↦ X p.1)
    (Y := fun p : Ω₁ × ℂ ↦ (Real.sqrt (∑ i, ‖h i‖ ^ 2) : ℂ) * X p.1 + p.2)
    (hX.comp measurable_fst) (by fun_prop)).symm

end MRCProjection

end Papers.arxiv_2605_31353

end
