module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.MeasureTheory.Measure.ProductKernel

/-!
# Distillation Hierarchy of Null Hypotheses and Conditional Exchangeability

This module formalizes the six-level information-distillation hierarchy of null hypotheses and its
structural bridges in Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence
Testing with Machine Learning Models* (`arXiv:2610.11388v1`).

## Main declarations

- `modelXNull`, `modelXDummyNull`, `extendModelXDummy`, `mem_modelXNull_iff_compProd`,
  `mem_modelXNull_iff_exists_mem_modelXDummyNull`: the model-X conditional independence null, its
  disintegration characterization, and its conditional-exchangeability equivalence under
  dummy-feature augmentation.
- `pushForwardKernel`, `pfxCINull`, `condExchNull`, `bExchNull`, `exchNull`, `symNull`:
  push-forward kernel and intermediate null hypotheses down to symmetry.
- `map_mem_pfxCINull_of_mem_modelXDummyNull`, `iidResampleKernel`, `resamplePFXCI`,
  `resamplePFXCI_mem_condExchNull`, `map_fst_mem_bExchNull`, `map_pair_mem_exchNull`,
  `map_finTwoArrow_mem_exchNull_iff`, `map_sub_mem_symNull`,
  `exists_mem_exchNull_not_induced_by_modelXDummyNull`: push-forward and marginalization bridges
  across the hierarchy and strictness of null enlargement.

## Source correspondence

- Section 2:
  `modelXNull`, `modelXDummyNull`, `exchNull`.
- Section 3.3 and Appendix B: `extendModelXDummy`, `pushForwardKernel`, `pfxCINull`,
  `condExchNull`, `bExchNull`, `symNull`, conditional-exchangeability equivalence, and push-forward
  distillation bridges.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### Distillation hierarchy of null hypotheses and conditional exchangeability -/

section NullHierarchy

section ModelX

variable {𝓧 𝓨 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]

/-- **Model-X Conditional Independence Null** (`\mathcal{P}^{\textnormal{X-CI}}_K`): probability
measures `P` on `𝓧 × 𝓨 × 𝓩` (coordinates `(X, Y, Z)`) under which `X` and `Y` are conditionally
independent given `Z` and the conditional distribution of `X` given `Z` agrees `P.map Z`-almost
everywhere with `K`. -/
def modelXNull [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨]
    [StandardBorelSpace 𝓩] (K : Kernel 𝓩 𝓧) : Set (Measure (𝓧 × 𝓨 × 𝓩)) :=
  {P | ∃ _ : IsProbabilityMeasure P,
    CondIndepFun (MeasurableSpace.comap (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.2.2) inferInstance)
      (measurable_snd.comp measurable_snd).comap_le (fun p ↦ p.1) (fun p ↦ p.2.1) P ∧
      condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.2) P =ᵐ[P.map (fun p ↦ p.2.2)] K}

/-- Definitional expansion of `modelXNull`. -/
lemma modelXNull_def [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨]
    [StandardBorelSpace 𝓩] (K : Kernel 𝓩 𝓧) :
    modelXNull (𝓨 := 𝓨) K =
      {P | ∃ _ : IsProbabilityMeasure P,
        CondIndepFun (MeasurableSpace.comap (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.2.2) inferInstance)
          (measurable_snd.comp measurable_snd).comap_le (fun p ↦ p.1) (fun p ↦ p.2.1) P ∧
          condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.2) P =ᵐ[P.map (fun p ↦ p.2.2)] K} :=
  rfl

/-- Membership characterization for `modelXNull`. -/
@[simp, grind =]
lemma mem_modelXNull_iff [StandardBorelSpace 𝓧] [Nonempty 𝓧] [StandardBorelSpace 𝓨]
    [StandardBorelSpace 𝓩] {K : Kernel 𝓩 𝓧} {P : Measure (𝓧 × 𝓨 × 𝓩)} :
    P ∈ modelXNull K ↔
      ∃ _ : IsProbabilityMeasure P,
        CondIndepFun (MeasurableSpace.comap (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.2.2) inferInstance)
          (measurable_snd.comp measurable_snd).comap_le (fun p ↦ p.1) (fun p ↦ p.2.1) P ∧
          condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ p.2.2) P =ᵐ[P.map (fun p ↦ p.2.2)] K :=
  Iff.rfl

/-- Every measure in `modelXNull K` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_modelXNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [StandardBorelSpace 𝓩] {K : Kernel 𝓩 𝓧}
    {P : Measure (𝓧 × 𝓨 × 𝓩)} (hP : P ∈ modelXNull K) : IsProbabilityMeasure P :=
  let ⟨h, _⟩ := hP; h

/-- **Disintegration characterization of `modelXNull`**: on standard Borel spaces `𝓧, 𝓨, 𝓩`, a
measure `P` belongs to `modelXNull K` (for a Markov kernel `K`) if and only if `P` is a probability
measure and the joint law of `((Y, Z), X)` disintegrates as `(P.map (Y, Z)) ⊗ₘ K.prodMkLeft 𝓨`. -/
theorem mem_modelXNull_iff_compProd [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {P : Measure (𝓧 × 𝓨 × 𝓩)} :
    P ∈ modelXNull K ↔
      IsProbabilityMeasure P ∧
        P.map (fun p ↦ ((p.2.1, p.2.2), p.1)) =
          (P.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K := by
  let fX : 𝓧 × 𝓨 × 𝓩 → 𝓧 := fun p ↦ p.1
  let fY : 𝓧 × 𝓨 × 𝓩 → 𝓨 := fun p ↦ p.2.1
  let fZ : 𝓧 × 𝓨 × 𝓩 → 𝓩 := fun p ↦ p.2.2
  have hfX : Measurable fX := measurable_fst
  have hfY : Measurable fY := measurable_fst.comp measurable_snd
  have hfZ : Measurable fZ := measurable_snd.comp measurable_snd
  have hcomp_iff : ∀ (κ₁ κ₂ : Kernel 𝓩 𝓧) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂],
      κ₁ =ᵐ[P.map fZ] κ₂ →
        P.map (fun p ↦ (fZ p, fY p)) ⊗ₘ κ₁.prodMkRight 𝓨 =
          P.map (fun p ↦ (fZ p, fY p)) ⊗ₘ κ₂.prodMkRight 𝓨 := fun κ₁ κ₂ _ _ hκ ↦ by
    have hmap_fst : (P.map (fun p ↦ (fZ p, fY p))).map Prod.fst = P.map fZ := by
      rw [Measure.map_map measurable_fst (hfZ.prodMk hfY)]; rfl
    have hae_zero : ∀ᵐ z ∂P.map fZ, κ₁ z ≠ κ₂ z → False := by
      filter_upwards [hκ] with z hz hne using hne hz
    have hpull : ∀ᵐ zy ∂P.map (fun p ↦ (fZ p, fY p)), κ₁ zy.1 = κ₂ zy.1 := by
      rw [ae_iff] at hae_zero ⊢
      have hpre : {zy : 𝓩 × 𝓨 | ¬ κ₁ zy.1 = κ₂ zy.1} =
          Prod.fst ⁻¹' {z : 𝓩 | ¬ (κ₁ z ≠ κ₂ z → False)} := by ext zy; simp
      rw [hpre]
      have hm_le : (P.map (fun p ↦ (fZ p, fY p)))
            (Prod.fst ⁻¹' {z : 𝓩 | ¬ (κ₁ z ≠ κ₂ z → False)}) ≤
          ((P.map (fun p ↦ (fZ p, fY p))).map Prod.fst)
            (toMeasurable (P.map fZ) {z : 𝓩 | ¬ (κ₁ z ≠ κ₂ z → False)}) := by
        rw [Measure.map_apply measurable_fst (measurableSet_toMeasurable _ _)]
        exact measure_mono (preimage_mono (subset_toMeasurable _ _))
      rw [hmap_fst, measure_toMeasurable, hae_zero] at hm_le
      exact le_bot_iff.mp hm_le
    refine Measure.compProd_congr ?_
    filter_upwards [hpull] with zy hzy; ext s _; simp [hzy]
  constructor
  · rintro ⟨hprob, hci, hK⟩
    refine ⟨hprob, ?_⟩
    have hcd_zy := (condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hfX hfY hfZ).mp hci.symm
    have hcomp_zy : P.map (fun p ↦ ((fZ p, fY p), fX p)) =
        P.map (fun p ↦ (fZ p, fY p)) ⊗ₘ K.prodMkRight 𝓨 := by
      rw [(condDistrib_ae_eq_iff_measure_eq_compProd (hfZ.prodMk hfY).aemeasurable hfX.aemeasurable
        ((condDistrib fX fZ P).prodMkRight 𝓨)).mp hcd_zy]
      exact hcomp_iff (condDistrib fX fZ P) K hK
    have h1 : P.map (fun p ↦ ((p.2.1, p.2.2), p.1)) =
        (P.map (fun p ↦ ((fZ p, fY p), fX p))).map (Prod.map Prod.swap id) := by
      rw [Measure.map_map (measurable_swap.prodMap measurable_id) (by fun_prop)]; rfl
    rw [h1, hcomp_zy]; ext s hs
    rw [Measure.map_apply (measurable_swap.prodMap measurable_id) hs,
      Measure.compProd_apply (hs.preimage (measurable_swap.prodMap measurable_id)),
      Measure.compProd_apply hs,
      show P.map (fun p ↦ (p.2.1, p.2.2)) = (P.map (fun p ↦ (fZ p, fY p))).map Prod.swap by
        rw [Measure.map_map measurable_swap (hfZ.prodMk hfY)]; rfl,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_swap]; rfl
  · rintro ⟨hprob, hcomp⟩
    refine ⟨hprob, ?_⟩
    have h1 : P.map (fun p ↦ ((fZ p, fY p), fX p)) =
        (P.map (fun p ↦ ((p.2.1, p.2.2), p.1))).map (Prod.map Prod.swap id) := by
      rw [Measure.map_map (measurable_swap.prodMap measurable_id) (by fun_prop)]; rfl
    have hcomp_zy : P.map (fun p ↦ ((fZ p, fY p), fX p)) =
        P.map (fun p ↦ (fZ p, fY p)) ⊗ₘ K.prodMkRight 𝓨 := by
      rw [h1, hcomp]; ext s hs
      rw [Measure.map_apply (measurable_swap.prodMap measurable_id) hs,
        Measure.compProd_apply (hs.preimage (measurable_swap.prodMap measurable_id)),
        Measure.compProd_apply hs,
        show P.map (fun p ↦ (p.2.1, p.2.2)) = (P.map (fun p ↦ (fZ p, fY p))).map Prod.swap by
          rw [Measure.map_map measurable_swap (hfZ.prodMk hfY)]; rfl,
        lintegral_map (Kernel.measurable_kernel_prodMk_left
          (hs.preimage (measurable_swap.prodMap measurable_id))) measurable_swap]; rfl
    have hcomp_z : P.map (fun p ↦ (fZ p, fX p)) = P.map fZ ⊗ₘ K := by
      have hpush : P.map (fun p ↦ (fZ p, fX p)) =
          (P.map (fun p ↦ ((fZ p, fY p), fX p))).map (Prod.map Prod.fst id) := by
        rw [Measure.map_map (measurable_fst.prodMap measurable_id) (by fun_prop)]; rfl
      rw [hpush, hcomp_zy]; ext s hs
      rw [Measure.map_apply (measurable_fst.prodMap measurable_id) hs,
        Measure.compProd_apply (hs.preimage (measurable_fst.prodMap measurable_id)),
        Measure.compProd_apply hs,
        show P.map fZ = (P.map (fun p ↦ (fZ p, fY p))).map Prod.fst by
          rw [Measure.map_map measurable_fst (hfZ.prodMk hfY)]; rfl,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_fst]; rfl
    have hK : condDistrib fX fZ P =ᵐ[P.map fZ] K :=
      (condDistrib_ae_eq_iff_measure_eq_compProd hfZ.aemeasurable hfX.aemeasurable K).mpr hcomp_z
    have hcd_zy :=
      (condDistrib_ae_eq_iff_measure_eq_compProd (hfZ.prodMk hfY).aemeasurable hfX.aemeasurable
        ((condDistrib fX fZ P).prodMkRight 𝓨)).mpr
        (hcomp_zy.trans (hcomp_iff K (condDistrib fX fZ P) hK.symm))
    exact ⟨((condIndepFun_iff_condDistrib_prod_ae_eq_prodMkRight hfX hfY hfZ).mpr hcd_zy).symm, hK⟩

/-- Under any `P ∈ modelXNull K`, the conditional distribution of `X` given `(Y, Z)` agrees almost
everywhere with `K Z`. -/
theorem condDistrib_yz_of_mem_modelXNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {P : Measure (𝓧 × 𝓨 × 𝓩)} :
    ∀ hP : P ∈ modelXNull K,
      have := isProbabilityMeasure_of_mem_modelXNull hP
      condDistrib (fun p : 𝓧 × 𝓨 × 𝓩 ↦ p.1) (fun p ↦ (p.2.1, p.2.2)) P
        =ᵐ[P.map (fun p ↦ (p.2.1, p.2.2))] Kernel.prodMkLeft 𝓨 K := fun hP ↦ by
  obtain ⟨hprob, hcomp⟩ := mem_modelXNull_iff_compProd.mp hP
  exact (condDistrib_ae_eq_iff_measure_eq_compProd (by fun_prop) measurable_fst.aemeasurable
    (Kernel.prodMkLeft 𝓨 K)).mpr hcomp

/-- Reconstructs `P ∈ modelXNull K` as the pushforward of `(P.map (Y, Z)) ⊗ₘ K.prodMkLeft 𝓨`
along `((y, z), x) ↦ (x, y, z)`. -/
theorem eq_map_compProd_of_mem_modelXNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {P : Measure (𝓧 × 𝓨 × 𝓩)} (hP : P ∈ modelXNull K) :
    P = ((P.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K).map
      (fun q ↦ (q.2, q.1.1, q.1.2)) := by
  obtain ⟨_, hcomp⟩ := mem_modelXNull_iff_compProd.mp hP
  rw [← hcomp, Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id.symm

/-- **Model-X Dummy Conditional-Exchangeability Null** (`\mathcal{P}^{\textnormal{X-CI}}_K` on
`(X̃, X, Y, Z)`): probability measures `P'` on `𝓧 × 𝓧 × 𝓨 × 𝓩` invariant under swapping `X̃`
and `X` whose conditional law of `X̃` given `(X, Y, Z)` equals `K Z` almost everywhere. -/
def modelXDummyNull [StandardBorelSpace 𝓧] [Nonempty 𝓧] (K : Kernel 𝓩 𝓧) :
    Set (Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)) :=
  {P' | ∃ _ : IsProbabilityMeasure P',
    P'.map (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P' ∧
      condDistrib (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P'
        =ᵐ[P'.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)}

/-- Definitional expansion of `modelXDummyNull`. -/
lemma modelXDummyNull_def [StandardBorelSpace 𝓧] [Nonempty 𝓧] (K : Kernel 𝓩 𝓧) :
    modelXDummyNull (𝓨 := 𝓨) K =
      {P' | ∃ _ : IsProbabilityMeasure P',
        P'.map (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P' ∧
          condDistrib (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P'
            =ᵐ[P'.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)} := rfl

/-- Membership characterization for `modelXDummyNull`. -/
@[simp, grind =]
lemma mem_modelXDummyNull_iff [StandardBorelSpace 𝓧] [Nonempty 𝓧] {K : Kernel 𝓩 𝓧}
    {P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)} :
    P' ∈ modelXDummyNull K ↔
      ∃ _ : IsProbabilityMeasure P',
        P'.map (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P' ∧
          condDistrib (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P'
            =ᵐ[P'.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K) := Iff.rfl

/-- Every measure in `modelXDummyNull K` is a probability measure. -/
theorem isProbabilityMeasure_of_mem_modelXDummyNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    {K : Kernel 𝓩 𝓧} {P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)} (hP' : P' ∈ modelXDummyNull K) :
    IsProbabilityMeasure P' := let ⟨h, _⟩ := hP'; h

/-- Adjoins a conditionally independent dummy feature `X̃ ~ K Z` given `(X, Y, Z)` to `P`. -/
noncomputable def extendModelXDummy (K : Kernel 𝓩 𝓧) (P : Measure (𝓧 × 𝓨 × 𝓩)) :
    Measure (𝓧 × 𝓧 × 𝓨 × 𝓩) :=
  (P ⊗ₘ Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)).map Prod.swap

/-- Definitional expansion of `extendModelXDummy`. -/
lemma extendModelXDummy_def (K : Kernel 𝓩 𝓧) (P : Measure (𝓧 × 𝓨 × 𝓩)) :
    extendModelXDummy K P =
      (P ⊗ₘ Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)).map Prod.swap := rfl

/-- When `P` is a probability measure and `K` is Markov, `extendModelXDummy K P` is a probability
measure. -/
instance isProbabilityMeasure_extendModelXDummy (K : Kernel 𝓩 𝓧) [IsMarkovKernel K]
    (P : Measure (𝓧 × 𝓨 × 𝓩)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (extendModelXDummy K P) := by rw [extendModelXDummy_def]; infer_instance

/-- Projecting `extendModelXDummy K P` onto `(X, Y, Z)` (`Prod.snd`) recovers `P`. -/
@[simp, grind =]
theorem map_snd_extendModelXDummy (K : Kernel 𝓩 𝓧) [IsMarkovKernel K]
    (P : Measure (𝓧 × 𝓨 × 𝓩)) [SFinite P] :
    (extendModelXDummy K P).map Prod.snd = P := by
  rw [extendModelXDummy_def, Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd P _

/-- Extending any `P ∈ modelXNull K` by `X̃ ~ K Z` yields a member of `modelXDummyNull K`. -/
theorem extendModelXDummy_mem_modelXDummyNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {P : Measure (𝓧 × 𝓨 × 𝓩)} (hP : P ∈ modelXNull K) :
    extendModelXDummy K P ∈ modelXDummyNull K := by
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_modelXNull hP
  let P' := extendModelXDummy K P
  have hprobP' : IsProbabilityMeasure P' := isProbabilityMeasure_extendModelXDummy K P
  let κ : Kernel (𝓧 × 𝓨 × 𝓩) 𝓧 := Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)
  have hmap_pair : P'.map Prod.swap = (P'.map Prod.snd) ⊗ₘ κ := by
    dsimp only [P']
    rw [map_snd_extendModelXDummy, extendModelXDummy_def,
      Measure.map_map measurable_swap measurable_swap]; exact Measure.map_id
  have hcd := (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
    measurable_fst.aemeasurable κ).mpr hmap_pair
  have hswap : P'.map (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P' := by
    have hP_eq := eq_map_compProd_of_mem_modelXNull hP
    let μYZ := P.map (fun p ↦ (p.2.1, p.2.2))
    ext s hs
    have hswap_m : Measurable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) := by
      fun_prop
    rw [Measure.map_apply hswap_m hs]
    have heval : ∀ t : Set (𝓧 × 𝓧 × 𝓨 × 𝓩), MeasurableSet t →
        P' t = ∫⁻ yz, ∫⁻ x, ∫⁻ xtilde, t.indicator 1 (xtilde, x, yz.1, yz.2) ∂K yz.2 ∂K yz.2
          ∂μYZ := fun t ht ↦ by
      let α : (𝓨 × 𝓩) × 𝓧 → 𝓧 × 𝓨 × 𝓩 := fun q ↦ (q.2, q.1.1, q.1.2)
      have hα : Measurable α := by fun_prop
      have hgm : Measurable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ κ p (Prod.mk p ⁻¹' (Prod.swap ⁻¹' t))) :=
        Kernel.measurable_kernel_prodMk_left (ht.preimage measurable_swap)
      dsimp only [P']
      rw [extendModelXDummy_def, Measure.map_apply measurable_swap ht,
        Measure.compProd_apply (ht.preimage measurable_swap)]
      conv_lhs => rw [hP_eq]
      rw [lintegral_map hgm hα,
        Measure.lintegral_compProd (f := fun a ↦ κ (α a) (Prod.mk (α a) ⁻¹' (Prod.swap ⁻¹' t)))
          (hgm.comp hα)]
      refine lintegral_congr fun yz ↦ lintegral_congr fun x ↦ ?_
      change κ (x, yz.1, yz.2) (Prod.mk (x, yz.1, yz.2) ⁻¹' (Prod.swap ⁻¹' t)) = _
      rw [Kernel.prodMkLeft_apply, Kernel.prodMkLeft_apply,
        ← lintegral_indicator_one (measurable_prodMk_left (ht.preimage measurable_swap))]; rfl
    rw [heval _ (hs.preimage hswap_m), heval _ hs]
    refine lintegral_congr fun yz ↦ ?_
    rw [lintegral_lintegral_swap]
    · rfl
    · exact ((measurable_const.indicator hs).comp (by fun_prop)).aemeasurable
  exact ⟨hprobP', hswap, hcd⟩

/-- Marginalizing any `P' ∈ modelXDummyNull K` onto `(X, Y, Z)` (`Prod.snd`) yields a member of
`modelXNull K`. -/
theorem map_snd_mem_modelXNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)}
    (hP' : P' ∈ modelXDummyNull K) : P'.map Prod.snd ∈ modelXNull K := by
  obtain ⟨hprobP', hswap, hcd⟩ := hP'
  let P := P'.map Prod.snd
  let κ : Kernel (𝓧 × 𝓨 × 𝓩) 𝓧 := Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)
  have hcomp_full : P'.map Prod.swap = P ⊗ₘ κ :=
    (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable κ).mp hcd
  refine mem_modelXNull_iff_compProd.mpr ⟨inferInstance, ?_⟩
  have hP_swap : P = P'.map (fun q ↦ (q.1, q.2.2.1, q.2.2.2)) := by
    dsimp only [P]; conv_lhs => rw [← hswap]
    rw [Measure.map_map measurable_snd (by fun_prop)]; rfl
  have hlhs : P.map (fun p ↦ ((p.2.1, p.2.2), p.1)) =
      (P'.map Prod.swap).map (fun r ↦ ((r.1.2.1, r.1.2.2), r.2)) := by
    conv_lhs => rw [hP_swap]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) measurable_swap]
    rfl
  rw [hlhs, hcomp_full]; ext s hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
    Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (by fun_prop)]; rfl

/-- **Conditional-exchangeability characterization of the Model-X null**: `P ∈ modelXNull K` iff
`P` is the `(X, Y, Z)`-marginal of some
`P' ∈ modelXDummyNull K`. -/
theorem mem_modelXNull_iff_exists_mem_modelXDummyNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {P : Measure (𝓧 × 𝓨 × 𝓩)} :
    P ∈ modelXNull K ↔ ∃ P' ∈ modelXDummyNull K, P'.map Prod.snd = P := by
  refine ⟨fun hP ↦ ?_, fun ⟨P', hP', hmap⟩ ↦ hmap ▸ map_snd_mem_modelXNull hP'⟩
  have := isProbabilityMeasure_of_mem_modelXNull hP
  exact ⟨extendModelXDummy K P, extendModelXDummy_mem_modelXDummyNull hP,
    map_snd_extendModelXDummy K P⟩

end ModelX

section IntermediateNulls

variable {𝓧 𝓨 𝓩 𝓣 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓩]
  [MeasurableSpace 𝓣]

/-- Push-forward conditional kernel `K^# : Kernel (𝓨 × 𝓩) 𝓣` sending `(y, z)` to the distribution
of `T (X̃, y, z)` when `X̃ ~ K z`. -/
noncomputable def pushForwardKernel (K : Kernel 𝓩 𝓧) [IsSFiniteKernel K]
    (T : 𝓧 × 𝓨 × 𝓩 → 𝓣) (hT : Measurable T) : Kernel (𝓨 × 𝓩) 𝓣 where
  toFun yz := (K yz.2).map (fun x ↦ T (x, yz.1, yz.2))
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hpre : ∀ yz : 𝓨 × 𝓩, ((K yz.2).map (fun x ↦ T (x, yz.1, yz.2))) s =
        (Kernel.prodMkLeft 𝓨 K) yz (Prod.mk yz ⁻¹' ((fun q : (𝓨 × 𝓩) × 𝓧 ↦
          T (q.2, q.1.1, q.1.2)) ⁻¹' s)) := fun yz ↦ by
      have hm : Measurable (fun x : 𝓧 ↦ T (x, yz.1, yz.2)) := by fun_prop
      rw [Measure.map_apply hm hs]; rfl
    simp_rw [hpre]
    exact Kernel.measurable_kernel_prodMk_left (hs.preimage (hT.comp (by fun_prop)))

/-- Definitional evaluation of `pushForwardKernel` at `(y, z)`. -/
@[simp, grind =]
lemma pushForwardKernel_apply (K : Kernel 𝓩 𝓧) [IsSFiniteKernel K]
    (T : 𝓧 × 𝓨 × 𝓩 → 𝓣) (hT : Measurable T) (yz : 𝓨 × 𝓩) :
    pushForwardKernel K T hT yz = (K yz.2).map (fun x ↦ T (x, yz.1, yz.2)) := rfl

/-- Pushing forward a Markov kernel `K` through a measurable statistic `T` yields a Markov kernel.
-/
instance isMarkovKernel_pushForwardKernel (K : Kernel 𝓩 𝓧) [IsMarkovKernel K]
    (T : 𝓧 × 𝓨 × 𝓩 → 𝓣) (hT : Measurable T) : IsMarkovKernel (pushForwardKernel K T hT) :=
  ⟨fun yz ↦ by rw [pushForwardKernel_apply]; infer_instance⟩

/-- **Push-Forward Model-X Conditional Independence Null**
(`\mathcal{P}^{\textnormal{PFX-CI}}_{K^\#}`): probability measures `P` on `𝓣 × 𝓣 × 𝓨 × 𝓩`
invariant under swapping `T̃` and `T` with `P(T̃ ∣ T, Y, Z) = Ksharp (Y, Z)` a.e. -/
def pfxCINull [StandardBorelSpace 𝓣] [Nonempty 𝓣] (Ksharp : Kernel (𝓨 × 𝓩) 𝓣) :
    Set (Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)) :=
  {P | ∃ _ : IsProbabilityMeasure P,
    P.map (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P ∧
      condDistrib (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P
        =ᵐ[P.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓣 Ksharp}

/-- Definitional expansion of `pfxCINull`. -/
lemma pfxCINull_def [StandardBorelSpace 𝓣] [Nonempty 𝓣] (Ksharp : Kernel (𝓨 × 𝓩) 𝓣) :
    pfxCINull Ksharp =
      {P | ∃ _ : IsProbabilityMeasure P,
        P.map (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P ∧
          condDistrib (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P
            =ᵐ[P.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓣 Ksharp} := rfl

/-- Membership characterization for `pfxCINull`. -/
@[simp, grind =]
lemma mem_pfxCINull_iff [StandardBorelSpace 𝓣] [Nonempty 𝓣] {Ksharp : Kernel (𝓨 × 𝓩) 𝓣}
    {P : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)} :
    P ∈ pfxCINull Ksharp ↔
      ∃ _ : IsProbabilityMeasure P,
        P.map (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) = P ∧
          condDistrib (fun q : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ q.1) (fun q ↦ q.2) P
            =ᵐ[P.map (fun q ↦ q.2)] Kernel.prodMkLeft 𝓣 Ksharp := Iff.rfl

/-- **`B`-Conditional Exchangeability Null** (`\mathcal{P}^{\textnormal{cond exch}}_B`):
probability measures on `(Fin (B + 1) → 𝓣) × 𝓨 × 𝓩` invariant under every permutation of the
`B + 1` statistic coordinates while keeping `(Y, Z)` fixed. -/
def condExchNull (B : ℕ) : Set (Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩)) :=
  {P | IsProbabilityMeasure P ∧
    ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (fun p ↦ (p.1 ∘ σ, p.2)) = P}

/-- Definitional expansion of `condExchNull`. -/
lemma condExchNull_def (B : ℕ) :
    condExchNull (𝓨 := 𝓨) (𝓩 := 𝓩) (𝓣 := 𝓣) B =
      {P | IsProbabilityMeasure P ∧
        ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (fun p ↦ (p.1 ∘ σ, p.2)) = P} := rfl

/-- Membership characterization for `condExchNull`. -/
@[simp, grind =]
lemma mem_condExchNull_iff {B : ℕ} {P : Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩)} :
    P ∈ condExchNull B ↔
      IsProbabilityMeasure P ∧
        ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (fun p ↦ (p.1 ∘ σ, p.2)) = P := Iff.rfl

/-- **`B`-Exchangeability Null** (`\mathcal{P}^{\textnormal{exch}}_B`): probability measures on
`Fin (B + 1) → 𝓣` invariant under every coordinate permutation in `Equiv.Perm (Fin (B + 1))`. -/
def bExchNull (B : ℕ) : Set (Measure (Fin (B + 1) → 𝓣)) :=
  {P | IsProbabilityMeasure P ∧ ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (· ∘ σ) = P}

/-- Definitional expansion of `bExchNull`. -/
lemma bExchNull_def (B : ℕ) :
    bExchNull (𝓣 := 𝓣) B =
      {P | IsProbabilityMeasure P ∧ ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (· ∘ σ) = P} := rfl

/-- Membership characterization for `bExchNull`. -/
@[simp, grind =]
lemma mem_bExchNull_iff {B : ℕ} {P : Measure (Fin (B + 1) → 𝓣)} :
    P ∈ bExchNull B ↔
      IsProbabilityMeasure P ∧ ∀ σ : Equiv.Perm (Fin (B + 1)), P.map (· ∘ σ) = P := Iff.rfl

/-- **Pairwise Exchangeability Null** (`\mathcal{P}^{\mathrm{exch}}`): probability measures on
`𝓣 × 𝓣` invariant under `Prod.swap`. -/
def exchNull : Set (Measure (𝓣 × 𝓣)) := {P | IsProbabilityMeasure P ∧ P.map Prod.swap = P}

/-- Definitional expansion of `exchNull`. -/
lemma exchNull_def : exchNull (𝓣 := 𝓣) = {P | IsProbabilityMeasure P ∧ P.map Prod.swap = P} := rfl

/-- Membership characterization for `exchNull`. -/
@[simp, grind =]
lemma mem_exchNull_iff {P : Measure (𝓣 × 𝓣)} :
    P ∈ exchNull ↔ IsProbabilityMeasure P ∧ P.map Prod.swap = P := Iff.rfl

/-- **Symmetry Null** (`\mathcal{P}^{\mathrm{sym}}`): probability measures on `ℝ` invariant under
negation (`x ↦ -x`). -/
def symNull : Set (Measure ℝ) := {P | IsProbabilityMeasure P ∧ P.map Neg.neg = P}

/-- Definitional expansion of `symNull`. -/
lemma symNull_def : symNull = {P | IsProbabilityMeasure P ∧ P.map Neg.neg = P} := rfl

/-- Membership characterization for `symNull`. -/
@[simp, grind =]
lemma mem_symNull_iff {P : Measure ℝ} :
    P ∈ symNull ↔ IsProbabilityMeasure P ∧ P.map Neg.neg = P := Iff.rfl

/-! #### Push-forward and marginalization bridges down the distillation hierarchy -/

/-- **Bridge 1 (`modelXDummyNull → pfxCINull`)**: pushing `P' ∈ modelXDummyNull K` forward along
`(x̃, x, y, z) ↦ (T (x̃, y, z), T (x, y, z), y, z)` produces a member of
`pfxCINull (pushForwardKernel K T hT)`. -/
theorem map_mem_pfxCINull_of_mem_modelXDummyNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓣] [Nonempty 𝓣] {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {T : 𝓧 × 𝓨 × 𝓩 → 𝓣} (hT : Measurable T) {P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)}
    (hP' : P' ∈ modelXDummyNull K) :
    P'.map (fun q ↦ (T (q.1, q.2.2.1, q.2.2.2), T (q.2.1, q.2.2.1, q.2.2.2), q.2.2.1, q.2.2.2)) ∈
      pfxCINull (pushForwardKernel K T hT) := by
  obtain ⟨hprobP', hswap, hcd⟩ := hP'
  let Φ : 𝓧 × 𝓧 × 𝓨 × 𝓩 → 𝓣 × 𝓣 × 𝓨 × 𝓩 :=
    fun q ↦ (T (q.1, q.2.2.1, q.2.2.2), T (q.2.1, q.2.2.1, q.2.2.2), q.2.2.1, q.2.2.2)
  have hΦ : Measurable Φ := by fun_prop
  let Q := P'.map Φ
  have hswapQ : Q.map (fun r : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (r.2.1, r.1, r.2.2.1, r.2.2.2)) = Q := by
    dsimp only [Q]; rw [Measure.map_map (by fun_prop) hΦ]
    have hcomm : ((fun r : 𝓣 × 𝓣 × 𝓨 × 𝓩 ↦ (r.2.1, r.1, r.2.2.1, r.2.2.2)) ∘ Φ) =
        Φ ∘ (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) := rfl
    rw [hcomm, ← Measure.map_map hΦ (by fun_prop), hswap]
  let κ : Kernel (𝓧 × 𝓨 × 𝓩) 𝓧 := Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)
  have hcomp_full : P'.map Prod.swap = (P'.map Prod.snd) ⊗ₘ κ :=
    (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable κ).mp hcd
  let Ksharp := pushForwardKernel K T hT
  let κsharp : Kernel (𝓣 × 𝓨 × 𝓩) 𝓣 := Kernel.prodMkLeft 𝓣 Ksharp
  have hcompQ : Q.map Prod.swap = (Q.map Prod.snd) ⊗ₘ κsharp := by
    let ψ : (𝓧 × 𝓨 × 𝓩) × 𝓧 → (𝓣 × 𝓨 × 𝓩) × 𝓣 :=
      fun r ↦ ((T r.1, r.1.2.1, r.1.2.2), T (r.2, r.1.2.1, r.1.2.2))
    have hψ : Measurable ψ := by fun_prop
    have hlhs : Q.map Prod.swap = (P'.map Prod.swap).map ψ := by
      dsimp only [Q]; rw [Measure.map_map measurable_swap hΦ, Measure.map_map hψ measurable_swap]
      rfl
    have hQsnd : Q.map Prod.snd =
        (P'.map Prod.snd).map (fun p : 𝓧 × 𝓨 × 𝓩 ↦ (T p, p.2.1, p.2.2)) := by
      dsimp only [Q]; rw [Measure.map_map measurable_snd hΦ, Measure.map_map (by fun_prop)
        measurable_snd]; rfl
    rw [hlhs, hcomp_full, hQsnd]; ext s hs
    rw [Measure.map_apply hψ hs, Measure.compProd_apply (hs.preimage hψ),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (by fun_prop)]
    refine lintegral_congr fun p ↦ ?_
    change κ p (Prod.mk p ⁻¹' (ψ ⁻¹' s)) =
      (pushForwardKernel K T hT (p.2.1, p.2.2)) (Prod.mk (T p, p.2.1, p.2.2) ⁻¹' s)
    have hm : Measurable (fun x : 𝓧 ↦ T (x, p.2.1, p.2.2)) := by fun_prop
    rw [pushForwardKernel_apply, Measure.map_apply hm (measurable_prodMk_left hs)]; rfl
  exact ⟨inferInstance, hswapQ,
    (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable κsharp).mpr hcompQ⟩

/-- Markov kernel sending `K : Kernel α 𝓣` and `B` to its `B`-fold conditionally i.i.d. product
`Kernel α (Fin B → 𝓣)`. -/
noncomputable def iidResampleKernel {α : Type*} [MeasurableSpace α] (K : Kernel α 𝓣)
    [IsMarkovKernel K] (B : ℕ) : Kernel α (Fin B → 𝓣) where
  toFun a := Measure.pi fun _ : Fin B ↦ K a
  measurable' := by
    have hp : Measurable (fun a ↦ (⟨K a, inferInstance⟩ : ProbabilityMeasure 𝓣)) :=
      K.measurable.subtype_mk
    have hm := TauCeti.MeasureTheory.measurable_probabilityMeasure_pi_const_toMeasure (m := B) _ hp
    convert hm using 1
    funext a
    exact (ProbabilityMeasure.toMeasure_pi (fun _ : Fin B ↦ ⟨K a, inferInstance⟩)).symm

/-- Evaluation of `iidResampleKernel` at `a`. -/
@[simp, grind =]
lemma iidResampleKernel_apply {α : Type*} [MeasurableSpace α] (K : Kernel α 𝓣) [IsMarkovKernel K]
    (B : ℕ) (a : α) : iidResampleKernel K B a = Measure.pi fun _ : Fin B ↦ K a := rfl

/-- `iidResampleKernel` of a Markov kernel is a Markov kernel. -/
instance isMarkovKernel_iidResampleKernel {α : Type*} [MeasurableSpace α] (K : Kernel α 𝓣)
    [IsMarkovKernel K] (B : ℕ) : IsMarkovKernel (iidResampleKernel K B) :=
  ⟨fun a ↦ by rw [iidResampleKernel_apply]; infer_instance⟩

/-- Adjoins `B` conditionally i.i.d. dummy resamples `(T̃_1, ..., T̃_B) ~ (Ksharp (Y, Z))^{⊗ B}` to
the `(T, Y, Z)`-marginal of `P` via `Fin.cons`. -/
noncomputable def resamplePFXCI (Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel Ksharp] (B : ℕ)
    (P : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)) : Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩) :=
  ((P.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓣 (iidResampleKernel Ksharp B)).map
    (fun r ↦ (@Fin.cons B (fun _ ↦ 𝓣) r.1.1 r.2, r.1.2))

/-- Definitional expansion of `resamplePFXCI`. -/
lemma resamplePFXCI_def (Ksharp : Kernel (𝓨 × 𝓩) 𝓣) [IsMarkovKernel Ksharp] (B : ℕ)
    (P : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)) :
    resamplePFXCI Ksharp B P =
      ((P.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓣 (iidResampleKernel Ksharp B)).map
        (fun r ↦ (@Fin.cons B (fun _ ↦ 𝓣) r.1.1 r.2, r.1.2)) := rfl

/-- **Bridge 2 (`pfxCINull → condExchNull`)**: for any `P ∈ pfxCINull Ksharp`, adjoining `B`
conditionally i.i.d. draws from `Ksharp (Y, Z)` produces a member of `condExchNull B`. -/
theorem resamplePFXCI_mem_condExchNull [StandardBorelSpace 𝓣] [Nonempty 𝓣]
    {Ksharp : Kernel (𝓨 × 𝓩) 𝓣} [IsMarkovKernel Ksharp] (B : ℕ)
    {P : Measure (𝓣 × 𝓣 × 𝓨 × 𝓩)} (hP : P ∈ pfxCINull Ksharp) :
    resamplePFXCI Ksharp B P ∈ condExchNull B := by
  obtain ⟨hprobP, hswapP, hcdP⟩ := hP
  have hdis : (P.map Prod.snd).map (fun r : 𝓣 × 𝓨 × 𝓩 ↦ (r.2, r.1)) =
      (P.map (fun q ↦ q.2.2)) ⊗ₘ Ksharp := by
    have hcomp_full : P.map Prod.swap = (P.map Prod.snd) ⊗ₘ Kernel.prodMkLeft 𝓣 Ksharp :=
      (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
        measurable_fst.aemeasurable (Kernel.prodMkLeft 𝓣 Ksharp)).mp hcdP
    have hPsnd_swap : P.map Prod.snd = P.map (fun q ↦ (q.1, q.2.2)) := by
      conv_lhs => rw [← hswapP]
      rw [Measure.map_map measurable_snd (by fun_prop)]; congr 1
    have hlhs : (P.map Prod.snd).map (fun r : 𝓣 × 𝓨 × 𝓩 ↦ (r.2, r.1)) =
        (P.map Prod.swap).map (fun r : (𝓣 × 𝓨 × 𝓩) × 𝓣 ↦ (r.1.2, r.2)) := by
      conv_lhs => rw [hPsnd_swap]
      rw [Measure.map_map (by fun_prop) (by fun_prop),
        Measure.map_map (by fun_prop) measurable_swap]
      rfl
    have hyz : P.map (fun q ↦ q.2.2) = (P.map Prod.snd).map Prod.snd := by
      rw [Measure.map_map measurable_snd measurable_snd]; rfl
    rw [hlhs, hcomp_full, hyz]; ext s hs
    rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
      Measure.compProd_apply hs,
      lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]; rfl
  have hPsnd_eq : P.map Prod.snd =
      ((P.map (fun q ↦ q.2.2)) ⊗ₘ Ksharp).map (fun u : (𝓨 × 𝓩) × 𝓣 ↦ (u.2, u.1)) := by
    rw [← hdis, Measure.map_map (by fun_prop) (by fun_prop)]; exact Measure.map_id.symm
  let μYZ := P.map (fun q ↦ q.2.2)
  have hcons_id : Measurable (fun p : 𝓣 × (Fin B → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) p.1 p.2) :=
    Measurable.comp_finCons (β := 𝓣) (n := B) (F := id) measurable_id
  have hcons_m : Measurable (fun r : (𝓣 × 𝓨 × 𝓩) × (Fin B → 𝓣) ↦
      (@Fin.cons B (fun _ ↦ 𝓣) r.1.1 r.2, r.1.2)) :=
    (hcons_id.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have heq_iid : resamplePFXCI Ksharp B P =
      (μYZ ⊗ₘ iidResampleKernel Ksharp (B + 1)).map Prod.swap := by
    ext s hs
    rw [resamplePFXCI_def, Measure.map_apply hcons_m hs,
      Measure.compProd_apply (hs.preimage hcons_m), Measure.map_apply measurable_swap hs,
      Measure.compProd_apply (hs.preimage measurable_swap)]
    let uMap : (𝓨 × 𝓩) × 𝓣 → 𝓣 × 𝓨 × 𝓩 := fun u ↦ (u.2, u.1)
    have huMap : Measurable uMap := by fun_prop
    have hgm : Measurable (fun a : 𝓣 × 𝓨 × 𝓩 ↦
        (Kernel.prodMkLeft 𝓣 (iidResampleKernel Ksharp B)) a
          (Prod.mk a ⁻¹' ((fun r : (𝓣 × 𝓨 × 𝓩) × (Fin B → 𝓣) ↦
            (@Fin.cons B (fun _ ↦ 𝓣) r.1.1 r.2, r.1.2)) ⁻¹' s))) :=
      Kernel.measurable_kernel_prodMk_left (hs.preimage hcons_m)
    conv_lhs => rw [hPsnd_eq]
    rw [lintegral_map hgm huMap,
      Measure.lintegral_compProd (f := fun u ↦
        (Kernel.prodMkLeft 𝓣 (iidResampleKernel Ksharp B)) (uMap u)
          (Prod.mk (uMap u) ⁻¹' ((fun r : (𝓣 × 𝓨 × 𝓩) × (Fin B → 𝓣) ↦
            (@Fin.cons B (fun _ ↦ 𝓣) r.1.1 r.2, r.1.2)) ⁻¹' s))) (hgm.comp huMap)]
    refine lintegral_congr fun yz ↦ ?_
    have hpi_split := measurePreserving_piFinSuccAbove (fun _ : Fin (B + 1) ↦ Ksharp yz) 0
    have hpi_cons : ((Ksharp yz).prod (Measure.pi fun _ : Fin B ↦ Ksharp yz)).map
        (fun p : 𝓣 × (Fin B → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) p.1 p.2) =
        Measure.pi fun _ : Fin (B + 1) ↦ Ksharp yz := by
      have hsymm := hpi_split.symm (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B + 1) ↦ 𝓣) 0)
      have hfn : (fun p : 𝓣 × (Fin B → 𝓣) ↦ @Fin.cons B (fun _ ↦ 𝓣) p.1 p.2) =
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (B + 1) ↦ 𝓣) 0).symm := by
        funext p
        exact (MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons p.1 p.2).symm
      rw [hfn]
      exact hsymm.map_eq
    have hmeas_sec : MeasurableSet (Prod.mk yz ⁻¹' (Prod.swap ⁻¹' s)) :=
      measurable_prodMk_left (hs.preimage measurable_swap)
    rw [iidResampleKernel_apply, ← hpi_cons, Measure.map_apply hcons_id hmeas_sec,
      Measure.prod_apply (hmeas_sec.preimage hcons_id)]; rfl
  refine ⟨by rw [heq_iid]; infer_instance, fun σ ↦ ?_⟩
  rw [heq_iid]
  have hperm_m : Measurable (fun p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ (p.1 ∘ σ, p.2)) :=
    (Measurable.of_eval fun i ↦ (measurable_pi_apply (σ i)).comp measurable_fst).prodMk
      measurable_snd
  rw [Measure.map_map hperm_m measurable_swap]; ext s hs
  rw [Measure.map_apply (hperm_m.comp measurable_swap) hs, Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (hs.preimage (hperm_m.comp measurable_swap)),
    Measure.compProd_apply (hs.preimage measurable_swap)]
  refine lintegral_congr fun yz ↦ ?_
  rw [iidResampleKernel_apply]
  have hmp : MeasurePreserving (fun v : Fin (B + 1) → 𝓣 ↦ v ∘ σ)
      (Measure.pi fun _ : Fin (B + 1) ↦ Ksharp yz)
      (Measure.pi fun _ : Fin (B + 1) ↦ Ksharp yz) := by
    have hmp0 := measurePreserving_piCongrLeft (fun _ : Fin (B + 1) ↦ Ksharp yz) σ.symm
    have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin (B + 1) ↦ 𝓣) σ.symm :
        (Fin (B + 1) → 𝓣) → Fin (B + 1) → 𝓣) = fun v ↦ v ∘ σ := by
      funext v i; simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    rwa [hfn] at hmp0
  exact hmp.measure_preimage
    (measurable_prodMk_left (hs.preimage measurable_swap)).nullMeasurableSet

/-- **Bridge 3 (`condExchNull → bExchNull`)**: taking the `(Fin (B + 1) → 𝓣)`-marginal (`Prod.fst`)
maps `condExchNull B` into `bExchNull B`. -/
theorem map_fst_mem_bExchNull {B : ℕ} {P : Measure ((Fin (B + 1) → 𝓣) × 𝓨 × 𝓩)}
    (hP : P ∈ condExchNull B) : P.map Prod.fst ∈ bExchNull B := by
  obtain ⟨hprob, hexch⟩ := hP
  refine ⟨inferInstance, fun σ ↦ ?_⟩
  have hm1 : Measurable (fun v : Fin (B + 1) → 𝓣 ↦ v ∘ σ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  have hm2 : Measurable (fun p : (Fin (B + 1) → 𝓣) × 𝓨 × 𝓩 ↦ (p.1 ∘ σ, p.2)) :=
    (hm1.comp measurable_fst).prodMk measurable_snd
  rw [Measure.map_map hm1 measurable_fst]
  conv_rhs => rw [← hexch σ]
  rw [Measure.map_map measurable_fst hm2]; rfl

/-- **Bridge 4 (`bExchNull (B + 1) → exchNull`)**: projecting any `(B + 1)`-exchangeable measure on
`Fin (B + 2) → 𝓣` onto `(v 0, v 1)` yields a pairwise exchangeable measure in `exchNull`. -/
theorem map_pair_mem_exchNull {B : ℕ} {P : Measure (Fin (B + 2) → 𝓣)}
    (hP : P ∈ bExchNull (B + 1)) : P.map (fun v ↦ (v 0, v 1)) ∈ exchNull := by
  obtain ⟨hprob, hexch⟩ := hP
  have hpair_m : Measurable (fun v : Fin (B + 2) → 𝓣 ↦ (v 0, v 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  refine ⟨inferInstance, ?_⟩
  let σ : Equiv.Perm (Fin (B + 2)) := Equiv.swap 0 1
  have hmσ : Measurable (fun v : Fin (B + 2) → 𝓣 ↦ v ∘ σ) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (σ i)
  rw [Measure.map_map measurable_swap hpair_m]
  conv_rhs => rw [← hexch σ]
  rw [Measure.map_map hpair_m hmσ]; rfl

/-- Measurable equivalence `(Fin 2 → 𝓣) ≃ᵐ 𝓣 × 𝓣` sending `v` to `(v 0, v 1)`. -/
def finTwoArrowMeasurableEquiv : (Fin 2 → 𝓣) ≃ᵐ 𝓣 × 𝓣 := MeasurableEquiv.finTwoArrow

/-- Under `finTwoArrowMeasurableEquiv`, `bExchNull 1` corresponds bijectively to `exchNull`. -/
theorem map_finTwoArrow_mem_exchNull_iff {P : Measure (Fin 2 → 𝓣)} :
    P.map (finTwoArrowMeasurableEquiv (𝓣 := 𝓣)) ∈ exchNull ↔ P ∈ bExchNull 1 := by
  constructor
  · rintro ⟨hprob_map, hswap⟩
    have hprob : IsProbabilityMeasure P :=
      Measure.isProbabilityMeasure_of_map finTwoArrowMeasurableEquiv.measurable.aemeasurable
    refine ⟨hprob, fun σ ↦ ?_⟩
    have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
    have hσ_cases : σ = 1 ∨ σ = Equiv.swap 0 1 := by
      rcases hfin2 (σ 0) with h0 | h0
      · left; ext i; fin_cases i
        · exact congrArg Fin.val h0
        · rcases hfin2 (σ 1) with h1 | h1
          · exact absurd (σ.injective (h1.trans h0.symm)) (by decide)
          · exact congrArg Fin.val h1
      · right; ext i; fin_cases i
        · exact congrArg Fin.val h0
        · rcases hfin2 (σ 1) with h1 | h1
          · exact congrArg Fin.val h1
          · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    rcases hσ_cases with rfl | rfl
    · exact Measure.map_id
    · let e := finTwoArrowMeasurableEquiv (𝓣 := 𝓣)
      have hmσ : Measurable (fun v : Fin 2 → 𝓣 ↦ v ∘ Equiv.swap 0 1) :=
        Measurable.of_eval fun i ↦ measurable_pi_apply _
      have hmap_e : (P.map (fun v : Fin 2 → 𝓣 ↦ v ∘ Equiv.swap 0 1)).map e = P.map e := by
        rw [Measure.map_map e.measurable hmσ]
        have hcomm : (e ∘ fun v : Fin 2 → 𝓣 ↦ v ∘ Equiv.swap 0 1) = Prod.swap ∘ e := by
          ext v <;> simp [e, finTwoArrowMeasurableEquiv]
        rw [hcomm, ← Measure.map_map measurable_swap e.measurable, hswap]
      calc P.map (fun v : Fin 2 → 𝓣 ↦ v ∘ Equiv.swap 0 1)
          = ((P.map (fun v : Fin 2 → 𝓣 ↦ v ∘ Equiv.swap 0 1)).map e).map e.symm := by
            rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
        _ = (P.map e).map e.symm := by rw [hmap_e]
        _ = P := by
            rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]
  · exact map_pair_mem_exchNull (B := 0)

/-- **Bridge 5 (`exchNull → symNull`)**: pushing any `P ∈ exchNull` on `ℝ × ℝ` forward along
`(t₁, t₂) ↦ t₂ - t₁` yields a symmetric measure in `symNull`. -/
theorem map_sub_mem_symNull {P : Measure (ℝ × ℝ)} (hP : P ∈ exchNull) :
    P.map (fun p : ℝ × ℝ ↦ p.2 - p.1) ∈ symNull := by
  obtain ⟨hprob, hswap⟩ := hP
  have hsub_m : Measurable (fun p : ℝ × ℝ ↦ p.2 - p.1) := measurable_snd.sub measurable_fst
  refine ⟨inferInstance, ?_⟩
  rw [Measure.map_map measurable_neg hsub_m]
  conv_rhs => rw [← hswap]
  rw [Measure.map_map hsub_m measurable_swap]; congr 1; ext p; simp

/-- **Strictness of null enlargement (`exchNull` vs `modelXDummyNull`)**: there exists a fair
Bernoulli kernel `K` on `Unit → Bool` and a correlated exchangeable distribution `Q ∈ exchNull` on
`Bool × Bool` that is not the push-forward along `(x̃, x, y, z) ↦ (x̃, x)` of any
`P' ∈ modelXDummyNull K`. -/
theorem exists_mem_exchNull_not_induced_by_modelXDummyNull :
    ∃ (K : Kernel Unit Bool) (_ : IsMarkovKernel K) (Q : Measure (Bool × Bool)),
      Q ∈ exchNull ∧
        ¬ ∃ P' ∈ modelXDummyNull (𝓨 := Unit) K, P'.map (fun q ↦ (q.1, q.2.1)) = Q := by
  let fairCoin : Measure Bool :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hprob_fc : IsProbabilityMeasure fairCoin := ⟨by
    change ((2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false) univ = 1
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _), indicator_of_mem (mem_univ _), Pi.one_apply, mul_one,
      Pi.one_apply, mul_one, ← two_mul,
      ENNReal.mul_inv_cancel two_ne_zero (ENNReal.natCast_ne_top 2)]⟩
  let K : Kernel Unit Bool := Kernel.const Unit fairCoin
  let Q : Measure (Bool × Bool) := fairCoin.map (fun b ↦ (b, b))
  have hdiag_m : Measurable (fun b : Bool ↦ (b, b)) := measurable_id.prodMk measurable_id
  have hQ_exch : Q ∈ exchNull := ⟨inferInstance, by
    dsimp only [Q]; rw [Measure.map_map measurable_swap hdiag_m]; rfl⟩
  refine ⟨K, inferInstance, Q, hQ_exch, ?_⟩
  rintro ⟨P', hP', hmapQ⟩
  have hP_null : P'.map Prod.snd ∈ modelXNull (𝓨 := Unit) K := map_snd_mem_modelXNull hP'
  obtain ⟨hprobP', _, hcdP'⟩ := hP'
  let κ : Kernel (Bool × Unit × Unit) Bool := Kernel.prodMkLeft Bool (Kernel.prodMkLeft Unit K)
  have hcomp_full : P'.map Prod.swap = (P'.map Prod.snd) ⊗ₘ κ :=
    (condDistrib_ae_eq_iff_measure_eq_compProd measurable_snd.aemeasurable
      measurable_fst.aemeasurable κ).mp hcdP'
  have hQ_tf : Q {(true, false)} = 0 := by
    dsimp only [Q]; rw [Measure.map_apply hdiag_m (measurableSet_singleton _)]
    have hemp : (fun b : Bool ↦ (b, b)) ⁻¹' {(true, false)} = ∅ := by ext b; cases b <;> simp
    simp [hemp]
  have hP'_tf : (P'.map (fun q ↦ (q.1, q.2.1))) {(true, false)} = 2⁻¹ * 2⁻¹ := by
    have hP_eq := eq_map_compProd_of_mem_modelXNull hP_null
    have hdirac_uu : (P'.map Prod.snd).map (fun p : Bool × Unit × Unit ↦ (p.2.1, p.2.2)) =
        Measure.dirac ((), ()) := by
      ext s hs
      by_cases hmem : ((), ()) ∈ s
      · have hsu : s = univ := eq_univ_of_forall fun u ↦ by cases u; exact hmem
        rw [hsu, measure_univ, measure_univ]
      · have hse : s = ∅ := eq_empty_of_forall_notMem fun u ↦ by cases u; exact hmem
        rw [hse, measure_empty, measure_empty]
    have hP_snd_eq : P'.map Prod.snd = fairCoin.map (fun b ↦ (b, (), ())) := by
      rw [hP_eq, hdirac_uu]; ext s hs
      rw [Measure.map_apply (by fun_prop) hs, Measure.compProd_apply (hs.preimage (by fun_prop)),
        lintegral_dirac, Measure.map_apply (by fun_prop) hs]; rfl
    have hlhs : P'.map (fun q ↦ (q.1, q.2.1)) =
        (P'.map Prod.swap).map (fun r : (Bool × Unit × Unit) × Bool ↦ (r.2, r.1.1)) := by
      rw [Measure.map_map (by fun_prop) measurable_swap]; rfl
    rw [hlhs, hcomp_full, hP_snd_eq,
      Measure.map_apply (by fun_prop) (measurableSet_singleton _),
      Measure.compProd_apply ((measurableSet_singleton _).preimage (by fun_prop)),
      lintegral_map (Kernel.measurable_kernel_prodMk_left
        ((measurableSet_singleton _).preimage (by fun_prop))) (by fun_prop)]
    have hval : ∀ b : Bool,
        κ (b, (), ()) (Prod.mk (b, (), ()) ⁻¹'
          ((fun r : (Bool × Unit × Unit) × Bool ↦ (r.2, r.1.1)) ⁻¹' {(true, false)})) =
          ({false} : Set Bool).indicator (fun _ ↦ (2⁻¹ : ℝ≥0∞)) b := fun b ↦ by
      cases b
      · have hset : Prod.mk (false, (), ()) ⁻¹'
            ((fun r : (Bool × Unit × Unit) × Bool ↦ (r.2, r.1.1)) ⁻¹' {(true, false)}) = {true} :=
          by ext x; cases x <;> simp
        change fairCoin _ = _; rw [hset]; simp [fairCoin]
      · have hset : Prod.mk (true, (), ()) ⁻¹'
            ((fun r : (Bool × Unit × Unit) × Bool ↦ (r.2, r.1.1)) ⁻¹' {(true, false)}) = ∅ := by
          ext x; simp
        change fairCoin _ = _; rw [hset, measure_empty]; simp
    simp_rw [hval, lintegral_indicator_const (measurableSet_singleton false)]
    simp [fairCoin]
  rw [hmapQ, hQ_tf] at hP'_tf
  have h2ne : (2⁻¹ : ℝ≥0∞) ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top 2)
  exact mul_ne_zero h2ne h2ne hP'_tf.symm

end IntermediateNulls

end NullHierarchy

end Papers.arxiv_2610_11388
