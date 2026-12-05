module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Fanny Yang, Thomas Icard,
   "Counterfactual Spaces", arXiv:2601.00507 (v1), https://arxiv.org/abs/2601.00507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00507.CounterfactualCausal
public import Papers.arxiv_2601_00507.ExamCausalExample
public import Papers.arxiv_2601_00507.StructuralCausalModel

/-!
# Counterfactual Causal Spaces Induced by Structural Causal Models

This module formalizes the canonical construction of a `CounterfactualCausalSpace` from an
arbitrary uniquely solvable structural causal model (`UniquelySolvableSCM`) at full
measure-theoretic generality — without countability, finiteness, or Borel restrictions — from
Section 6.1 (, lines 42–56 of
`Sections/Related.tex`) of Junhyung Park, Fanny Yang, and Thomas
Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `scmResponseMap`, `measurable_scmResponseMap`, `scmCausalKernel`, `scmCausalKernel_apply`:
  jointly cylinder-measurable twin-submodel response map and Markov causal kernel family.
- `UniquelySolvableSCM.toCounterfactualCausalSpace`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_obs_rect`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_kernel_rect`,
  `UniquelySolvableSCM.eq_toCounterfactualCausalSpace_of_rect`: canonical
  `CounterfactualCausalSpace V V` induced by an SCM, rectangle indicator-integral formulas, and
  uniqueness.
- `UniquelySolvableSCM.toCounterfactualCausalSpace_toCounterfactualProbSpace`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_isSymmetric`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_obs_snd`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_kernel_inr_snd`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_twinResponseLaw`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_setIntegral_abductionActionPrediction`:
  symmetry, pre-intervention synchronisation, and recovery of observational, interventional,
  twin-submodel counterfactual, and abduction–action–prediction laws.
- `concreteBinarySCM_toCounterfactualCausalSpace_nonvacuity`,
  `not_exists_scm_toCounterfactualCausalSpace_eq_examCausalSpace`: concrete non-vacuity on
  `concreteBinarySCM` and strict generalisation showing that `examCausalSpace` does not arise as
  `M.toCounterfactualCausalSpace` for any (cyclic or acyclic) `UniquelySolvableSCM`.

## Source correspondence

Corresponds to `Sections/Related.tex`:
- Product space and observational rectangle formula (lines 42–49):
  `UniquelySolvableSCM.toCounterfactualCausalSpace`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_obs_rect`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_toCounterfactualProbSpace`.
- Twin-submodel causal kernel rectangle formula (lines 50–55): `scmResponseMap`,
  `measurable_scmResponseMap`, `scmCausalKernel`, `scmCausalKernel_apply`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_kernel_rect`.
- Uniqueness, recovery of SCM laws, and strict generalisation (line 3 & line 56):
  `UniquelySolvableSCM.eq_toCounterfactualCausalSpace_of_rect`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_isSymmetric`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_obs_fst`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_obs_snd`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_kernel_inl_fst`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_kernel_inr_snd`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_twinResponseLaw`,
  `UniquelySolvableSCM.toCounterfactualCausalSpace_setIntegral_abductionActionPrediction`,
  `concreteBinarySCM_toCounterfactualCausalSpace_nonvacuity`,
  `not_exists_scm_toCounterfactualCausalSpace_eq_examCausalSpace`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Twin-World Response Map and Causal Kernel Without Countability/Borel Restrictions -/

section KernelConstruction
variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

@[simp] private lemma sumPiEquivProdPi_symm_inl (p : (∀ i, V i) × (∀ i, V i)) (i : ιV) :
    (sumPiEquivProdPi V V).symm p (.inl i) = p.1 i := rfl
@[simp] private lemma sumPiEquivProdPi_symm_inr (p : (∀ i, V i) × (∀ i, V i)) (i : ιV) :
    (sumPiEquivProdPi V V).symm p (.inr i) = p.2 i := rfl

private lemma measurable_fst_sumPi_cylinderEvents (S : Set (ιV ⊕ ιV)) :
    @Measurable (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ i, V i)
      (cylinderEvents S) (cylinderEvents (Sum.inl ⁻¹' S)) (fun ω ↦ (sumPiEquivProdPi V V ω).1) :=
  measurable_cylinderEvents_iff.mpr fun i hi ↦
    measurable_cylinderEvent_apply (i := (Sum.inl i : ιV ⊕ ιV)) hi

private lemma measurable_snd_sumPi_cylinderEvents (S : Set (ιV ⊕ ιV)) :
    @Measurable (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ i, V i)
      (cylinderEvents S) (cylinderEvents (Sum.inr ⁻¹' S)) (fun ω ↦ (sumPiEquivProdPi V V ω).2) :=
  measurable_cylinderEvents_iff.mpr fun i hi ↦
    measurable_cylinderEvent_apply (i := (Sum.inr i : ιV ⊕ ιV)) hi

/-- Coupled factual and counterfactual potential response map evaluating sub-models on
`Sum.inl ⁻¹' S` and `Sum.inr ⁻¹' S` under shared exogenous noise. -/
def scmResponseMap (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV))
    (p : (∀ s : ιV ⊕ ιV, Sum.elim V V s) × (∀ k, U k)) : ∀ s : ιV ⊕ ιV, Sum.elim V V s :=
  (sumPiEquivProdPi V V).symm
    (M.response (Sum.inl ⁻¹' S) (sumPiEquivProdPi V V p.1).1 p.2,
     M.response (Sum.inr ⁻¹' S) (sumPiEquivProdPi V V p.1).2 p.2)

/-- Definitional equation for `scmResponseMap`. -/
theorem scmResponseMap_def (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV)) :
    scmResponseMap M S = fun p ↦ (sumPiEquivProdPi V V).symm
      (M.response (Sum.inl ⁻¹' S) (sumPiEquivProdPi V V p.1).1 p.2,
       M.response (Sum.inr ⁻¹' S) (sumPiEquivProdPi V V p.1).2 p.2) := by rfl

/-- Pointwise evaluation of `scmResponseMap`. -/
@[simp] theorem scmResponseMap_apply (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV))
    (p : (∀ s : ιV ⊕ ιV, Sum.elim V V s) × (∀ k, U k)) :
    scmResponseMap M S p = (sumPiEquivProdPi V V).symm
      (M.response (Sum.inl ⁻¹' S) (sumPiEquivProdPi V V p.1).1 p.2,
       M.response (Sum.inr ⁻¹' S) (sumPiEquivProdPi V V p.1).2 p.2) := by rfl

/-- Joint measurability of `scmResponseMap M S` from `(cylinderEvents S).prod MeasurableSpace.pi`
into `MeasurableSpace.pi` without countability or Borel hypotheses. -/
theorem measurable_scmResponseMap (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV)) :
    @Measurable ((∀ s : ιV ⊕ ιV, Sum.elim V V s) × (∀ k, U k)) (∀ s : ιV ⊕ ιV, Sum.elim V V s)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi (scmResponseMap M S) := by
  have hfst := @measurable_fst (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ k, U k)
    (cylinderEvents S) MeasurableSpace.pi
  have hsnd := @measurable_snd (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ k, U k)
    (cylinderEvents S) MeasurableSpace.pi
  have hF := (M.measurable_response (Sum.inl ⁻¹' S)).comp
    (((measurable_fst_sumPi_cylinderEvents (V := V) S).comp hfst).prodMk hsnd)
  have hCF := (M.measurable_response (Sum.inr ⁻¹' S)).comp
    (((measurable_snd_sumPi_cylinderEvents (V := V) S).comp hfst).prodMk hsnd)
  exact (sumPiEquivProdPi V V).symm.measurable.comp (hF.prodMk hCF)

/-- Causal Markov kernel `K_S` on `∀ s : ιV ⊕ ιV, Sum.elim V V s` induced by a uniquely solvable
structural causal model `M` for an arbitrary intervention set `S : Set (ιV ⊕ ιV)`. -/
noncomputable def scmCausalKernel (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV)) :
    @Kernel (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ s : ιV ⊕ ιV, Sum.elim V V s)
      (cylinderEvents S) MeasurableSpace.pi :=
  Kernel.map (@Kernel.id (∀ s : ιV ⊕ ιV, Sum.elim V V s) (cylinderEvents S) ×ₖ
    @Kernel.const (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ k, U k)
      (cylinderEvents S) MeasurableSpace.pi M.exoMeasure) (scmResponseMap M S)

/-- Definitional equation for `scmCausalKernel`. -/
theorem scmCausalKernel_def (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV)) :
    scmCausalKernel M S = Kernel.map
      (@Kernel.id (∀ s : ιV ⊕ ιV, Sum.elim V V s) (cylinderEvents S) ×ₖ
        @Kernel.const (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ k, U k)
          (cylinderEvents S) MeasurableSpace.pi M.exoMeasure) (scmResponseMap M S) := by rfl

instance instIsMarkovKernelScmCausalKernel (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV)) :
    IsMarkovKernel (scmCausalKernel M S) :=
  Kernel.IsMarkovKernel.map _ (measurable_scmResponseMap M S)

/-- Pointwise evaluation of `scmCausalKernel M S ω` as the pushforward of `M.exoMeasure` through
the intervened factual and counterfactual sub-model response maps. -/
@[simp] theorem scmCausalKernel_apply (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV))
    (ω : ∀ s : ιV ⊕ ιV, Sum.elim V V s) :
    scmCausalKernel M S ω = M.exoMeasure.map (fun u ↦ (sumPiEquivProdPi V V).symm
      (M.response (Sum.inl ⁻¹' S) (sumPiEquivProdPi V V ω).1 u,
       M.response (Sum.inr ⁻¹' S) (sumPiEquivProdPi V V ω).2 u)) := by
  let κid := @Kernel.id (∀ s : ιV ⊕ ιV, Sum.elim V V s) (cylinderEvents S)
  let κexo := @Kernel.const (∀ s : ιV ⊕ ιV, Sum.elim V V s) (∀ k, U k)
    (cylinderEvents S) MeasurableSpace.pi M.exoMeasure
  have hmk : @Measurable (∀ k, U k) ((∀ s : ιV ⊕ ιV, Sum.elim V V s) × (∀ k, U k))
      MeasurableSpace.pi ((cylinderEvents S).prod MeasurableSpace.pi) (Prod.mk ω) :=
    @measurable_prodMk_left _ _ (cylinderEvents S) MeasurableSpace.pi ω
  rw [scmCausalKernel_def, Kernel.map_apply _ (measurable_scmResponseMap M S) ω,
    Kernel.prod_apply κid κexo ω, Kernel.id_apply, Kernel.const_apply,
    @Measure.dirac_prod _ _ (cylinderEvents S) MeasurableSpace.pi M.exoMeasure inferInstance ω,
    Measure.map_map (measurable_scmResponseMap M S) hmk]; rfl
end KernelConstruction

/-! ### 2. Counterfactual Causal Space Induced by a Uniquely Solvable SCM -/

namespace UniquelySolvableSCM
variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

private lemma measurable_obsTwinMap (M : UniquelySolvableSCM U V) :
    Measurable (fun u : ∀ k, U k ↦
      (sumPiEquivProdPi V V).symm (M.obsResponse u, M.obsResponse u)) :=
  (sumPiEquivProdPi V V).symm.measurable.comp
    (M.measurable_obsResponse.prodMk M.measurable_obsResponse)

private lemma measurable_scmKernelMap (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV))
    (x x_star : ∀ i, V i) : Measurable (fun u : ∀ k, U k ↦ (sumPiEquivProdPi V V).symm
      (M.response (Sum.inl ⁻¹' S) x u, M.response (Sum.inr ⁻¹' S) x_star u)) :=
  (sumPiEquivProdPi V V).symm.measurable.comp
    ((M.measurable_response_noise (Sum.inl ⁻¹' S) x).prodMk
      (M.measurable_response_noise (Sum.inr ⁻¹' S) x_star))

private lemma scmKernelMap_eq_on_cylinder (M : UniquelySolvableSCM U V) (S : Set (ιV ⊕ ιV))
    (ω : ∀ s : ιV ⊕ ιV, Sum.elim V V s) (u : ∀ k, U k) {s : ιV ⊕ ιV} (hs : s ∈ S) :
    (sumPiEquivProdPi V V).symm
      (M.response (Sum.inl ⁻¹' S) (sumPiEquivProdPi V V ω).1 u,
       M.response (Sum.inr ⁻¹' S) (sumPiEquivProdPi V V ω).2 u) s = ω s := by
  cases s with
  | inl i => exact M.response_apply_of_mem hs (sumPiEquivProdPi V V ω).1 u
  | inr i => exact M.response_apply_of_mem hs (sumPiEquivProdPi V V ω).2 u

/-- Canonical `CounterfactualCausalSpace` induced by a uniquely solvable structural causal model
`M`: pre-intervention worlds share exogenous noise via `(M.obsResponse u, M.obsResponse u)`, and
interventions `S` push `M.exoMeasure` forward through the intervened sub-models. -/
noncomputable def toCounterfactualCausalSpace (M : UniquelySolvableSCM U V) :
    CounterfactualCausalSpace V V where
  obs := M.exoMeasure.map (fun u ↦
    (sumPiEquivProdPi V V).symm (M.obsResponse u, M.obsResponse u))
  isProbabilityMeasure_obs := ⟨by
    rw [Measure.map_apply M.measurable_obsTwinMap .univ, Set.preimage_univ, measure_univ]⟩
  kernel := scmCausalKernel M
  isMarkovKernel_kernel _ := inferInstance
  kernel_empty ω := by rw [scmCausalKernel_apply]; simp only [Set.preimage_empty, M.response_empty]
  kernel_inter_eq_indicator_mul S ω {A B} hA hB := by
    let g := fun u ↦ (sumPiEquivProdPi V V).symm
      (M.response (Sum.inl ⁻¹' S) (sumPiEquivProdPi V V ω).1 u,
       M.response (Sum.inr ⁻¹' S) (sumPiEquivProdPi V V ω).2 u)
    have hgm : Measurable g := M.measurable_scmKernelMap S _ _
    rw [scmCausalKernel_apply, Measure.map_apply hgm ((cylinderEvents_le_pi A hA).inter hB),
      Measure.map_apply hgm hB]
    have hmem : ∀ u, g u ∈ A ↔ ω ∈ A := fun u ↦
      mem_of_measurableSet_cylinderEvents hA fun s hs ↦ M.scmKernelMap_eq_on_cylinder S ω u hs
    by_cases hω : ω ∈ A
    · have hpre : g ⁻¹' A = Set.univ := Set.eq_univ_of_forall fun u ↦ (hmem u).mpr hω
      simp [Set.preimage_inter, hpre, hω]
    · have hpre : g ⁻¹' A = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ hω ((hmem u).mp hu)
      simp [Set.preimage_inter, hpre, hω]
  kernel_factual ω S {A} hA := by
    have hAm : MeasurableSet A := causalFactualSigma_le_pi V V A hA
    have hpre_inl : Sum.inl ⁻¹' (S ∩ factualCoords ιV ιV) = Sum.inl ⁻¹' S := by ext i; simp
    rw [scmCausalKernel_apply, scmCausalKernel_apply,
      Measure.map_apply (M.measurable_scmKernelMap S _ _) hAm,
      Measure.map_apply (M.measurable_scmKernelMap (S ∩ factualCoords ιV ιV) _ _) hAm]
    congr 1; ext u; refine mem_of_measurableSet_cylinderEvents hA fun s hs ↦ ?_
    rcases hs with ⟨i, rfl⟩; simp [hpre_inl]
  kernel_counterfactual ω S {B} hB := by
    have hBm : MeasurableSet B := causalCounterfactualSigma_le_pi V V B hB
    have hpre_inr : Sum.inr ⁻¹' (S ∩ counterfactualCoords ιV ιV) = Sum.inr ⁻¹' S := by ext i; simp
    rw [scmCausalKernel_apply, scmCausalKernel_apply,
      Measure.map_apply (M.measurable_scmKernelMap S _ _) hBm,
      Measure.map_apply (M.measurable_scmKernelMap (S ∩ counterfactualCoords ιV ιV) _ _) hBm]
    congr 1; ext u; refine mem_of_measurableSet_cylinderEvents hB fun s hs ↦ ?_
    rcases hs with ⟨i, rfl⟩; simp [hpre_inr]

/-- Observational measure of `M.toCounterfactualCausalSpace`. -/
@[simp] theorem toCounterfactualCausalSpace_obs (M : UniquelySolvableSCM U V) :
    M.toCounterfactualCausalSpace.obs = M.exoMeasure.map (fun u ↦
      (sumPiEquivProdPi V V).symm (M.obsResponse u, M.obsResponse u)) := by rfl

/-- Causal kernel family of `M.toCounterfactualCausalSpace`. -/
@[simp] theorem toCounterfactualCausalSpace_kernel (M : UniquelySolvableSCM U V)
    (S : Set (ιV ⊕ ιV)) : M.toCounterfactualCausalSpace.kernel S = scmCausalKernel M S := by rfl

/-! ### 3. Rectangle Integral Formulas, Uniqueness, Symmetry, and Law Recovery -/

private lemma map_sumPiSymm_rect_eq_lintegral (μ : Measure (∀ k, U k))
    {f g : (∀ k, U k) → ∀ i, V i} (hf : Measurable f) (hg : Measurable g)
    {A B : Set (∀ i, V i)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.map (fun u ↦ (sumPiEquivProdPi V V).symm (f u, g u)))
        (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B)) =
      ∫⁻ u, A.indicator 1 (f u) * B.indicator 1 (g u) ∂μ := by
  let e := sumPiEquivProdPi V V
  have hfg : Measurable (fun u ↦ e.symm (f u, g u)) := e.symm.measurable.comp (hf.prodMk hg)
  have hpre : (fun u ↦ e.symm (f u, g u)) ⁻¹' (e ⁻¹' (A ×ˢ B)) =
      (fun u ↦ (f u, g u)) ⁻¹' (A ×ˢ B) := by ext u; simp [e, e.apply_symm_apply]
  rw [Measure.map_apply hfg (e.measurable (hA.prod hB)), hpre,
    ← lintegral_indicator_one ((hf.prodMk hg) (hA.prod hB))]
  exact lintegral_congr fun u ↦ by
    by_cases huA : f u ∈ A <;> by_cases huB : g u ∈ B <;> simp [huA, huB]

private lemma measure_sumPi_eq_of_forall_rect
    {μ₁ μ₂ : Measure (∀ s : ιV ⊕ ιV, Sum.elim V V s)} [IsProbabilityMeasure μ₁]
    (hrect : ∀ ⦃A B : Set (∀ i, V i)⦄, MeasurableSet A → MeasurableSet B →
      μ₁ (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B)) = μ₂ (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B))) :
    μ₁ = μ₂ := by
  let e := sumPiEquivProdPi V V
  have hinv : ∀ μ : Measure (∀ s : ιV ⊕ ιV, Sum.elim V V s), (μ.map e).map e.symm = μ := fun μ ↦
    by rw [Measure.map_map e.symm.measurable e.measurable,
         show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]
  have hmap : μ₁.map e = μ₂.map e := Measure.ext_prod_iff.mpr fun {A B} hA hB ↦ by
    rw [Measure.map_apply e.measurable (hA.prod hB), Measure.map_apply e.measurable (hA.prod hB)]
    exact hrect hA hB
  rw [← hinv μ₁, hmap, hinv μ₂]

/-- Pre-intervention observational rectangle formula on measurable `A, B : Set (∀ i, V i)`. -/
theorem toCounterfactualCausalSpace_obs_rect (M : UniquelySolvableSCM U V)
    {A B : Set (∀ i, V i)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    M.toCounterfactualCausalSpace.obs (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B)) =
      ∫⁻ u, A.indicator 1 (M.obsResponse u) * B.indicator 1 (M.obsResponse u) ∂M.exoMeasure :=
  map_sumPiSymm_rect_eq_lintegral M.exoMeasure M.measurable_obsResponse M.measurable_obsResponse
    hA hB

/-- Causal kernel rectangle formula for any `S : Set (ιV ⊕ ιV)`, `x, x_star : ∀ i, V i`, and
measurable `A, B : Set (∀ i, V i)`. -/
theorem toCounterfactualCausalSpace_kernel_rect (M : UniquelySolvableSCM U V)
    (S : Set (ιV ⊕ ιV)) (x x_star : ∀ i, V i) {A B : Set (∀ i, V i)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    M.toCounterfactualCausalSpace.kernel S ((sumPiEquivProdPi V V).symm (x, x_star))
        (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B)) =
      ∫⁻ u, A.indicator 1 (M.response (Sum.inl ⁻¹' S) x u) *
        B.indicator 1 (M.response (Sum.inr ⁻¹' S) x_star u) ∂M.exoMeasure := by
  rw [toCounterfactualCausalSpace_kernel, scmCausalKernel_apply,
    (sumPiEquivProdPi V V).apply_symm_apply]
  exact map_sumPiSymm_rect_eq_lintegral M.exoMeasure
    (M.measurable_response_noise (Sum.inl ⁻¹' S) x)
    (M.measurable_response_noise (Sum.inr ⁻¹' S) x_star) hA hB

/-- Uniqueness of the counterfactual causal space determined by a structural causal model: any
`C : CounterfactualCausalSpace V V` satisfying the rectangle indicator-integral formulas equals
`M.toCounterfactualCausalSpace`. -/
theorem eq_toCounterfactualCausalSpace_of_rect (M : UniquelySolvableSCM U V)
    (C : CounterfactualCausalSpace V V)
    (hobs : ∀ ⦃A B : Set (∀ i, V i)⦄, MeasurableSet A → MeasurableSet B →
      C.obs (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B)) =
        ∫⁻ u, A.indicator 1 (M.obsResponse u) * B.indicator 1 (M.obsResponse u) ∂M.exoMeasure)
    (hker : ∀ (S : Set (ιV ⊕ ιV)) (x x_star : ∀ i, V i) ⦃A B : Set (∀ i, V i)⦄,
      MeasurableSet A → MeasurableSet B →
      C.kernel S ((sumPiEquivProdPi V V).symm (x, x_star))
          (sumPiEquivProdPi V V ⁻¹' (A ×ˢ B)) =
        ∫⁻ u, A.indicator 1 (M.response (Sum.inl ⁻¹' S) x u) *
          B.indicator 1 (M.response (Sum.inr ⁻¹' S) x_star u) ∂M.exoMeasure) :
    C = M.toCounterfactualCausalSpace := by
  let e := sumPiEquivProdPi V V
  refine CounterfactualCausalSpace.ext ?_ (funext fun S ↦ Kernel.ext fun ω ↦ ?_)
  · exact measure_sumPi_eq_of_forall_rect fun A B hA hB ↦
      (hobs hA hB).trans (M.toCounterfactualCausalSpace_obs_rect hA hB).symm
  · refine measure_sumPi_eq_of_forall_rect fun A B hA hB ↦ ?_
    have hω : ω = e.symm ((e ω).1, (e ω).2) := (e.symm_apply_apply ω).symm
    rw [hω, hker S (e ω).1 (e ω).2 hA hB,
      ← M.toCounterfactualCausalSpace_kernel_rect S (e ω).1 (e ω).2 hA hB]

/-- Projecting `M.toCounterfactualCausalSpace` to its underlying `CounterfactualProbSpace`
recovers `M.toObsCounterfactualProbSpace`. -/
@[simp] theorem toCounterfactualCausalSpace_toCounterfactualProbSpace
    (M : UniquelySolvableSCM U V) :
    M.toCounterfactualCausalSpace.toCounterfactualProbSpace = M.toObsCounterfactualProbSpace := by
  let e := sumPiEquivProdPi V V
  ext A hA
  change (M.toCounterfactualCausalSpace.obs.map e) A =
    (M.exoMeasure.map (fun u ↦ (M.obsResponse u, M.obsResponse u))) A
  rw [toCounterfactualCausalSpace_obs, Measure.map_map e.measurable M.measurable_obsTwinMap]
  congr 2

/-- Pre-intervention worlds of `M.toCounterfactualCausalSpace` are synchronised. -/
theorem toCounterfactualCausalSpace_worldsSynchronised (M : UniquelySolvableSCM U V) :
    M.toCounterfactualCausalSpace.toCounterfactualProbSpace.WorldsSynchronised := by
  rw [M.toCounterfactualCausalSpace_toCounterfactualProbSpace]
  exact M.toObsCounterfactualProbSpace_worldsSynchronised.1

/-- Every `UniquelySolvableSCM` induces a world-symmetric `CounterfactualCausalSpace`. -/
theorem toCounterfactualCausalSpace_isSymmetric (M : UniquelySolvableSCM U V) :
    M.toCounterfactualCausalSpace.IsSymmetric := by
  refine ⟨fun A B hA hB ↦ ?_, fun A B hA hB S S' ω' ω'' ↦ ?_⟩
  · rw [M.toCounterfactualCausalSpace_obs_rect hA hB, M.toCounterfactualCausalSpace_obs_rect hB hA]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  · have hinl : ∀ U₁ U₂ : Set ιV, Sum.inl ⁻¹' (Sum.inl '' U₁ ∪ Sum.inr '' U₂) = U₁ :=
      fun _ _ ↦ by ext i; simp
    have hinr : ∀ U₁ U₂ : Set ιV, Sum.inr ⁻¹' (Sum.inl '' U₁ ∪ Sum.inr '' U₂) = U₂ :=
      fun _ _ ↦ by ext i; simp
    rw [M.toCounterfactualCausalSpace_kernel_rect _ ω' ω'' hA hB,
      M.toCounterfactualCausalSpace_kernel_rect _ ω'' ω' hB hA,
      hinl S S', hinr S S', hinl S' S, hinr S' S]
    exact lintegral_congr fun _ ↦ mul_comm _ _

/-- Recovery of `M.obsLaw` as the factual-world marginal of `M.toCounterfactualCausalSpace.obs`. -/
theorem toCounterfactualCausalSpace_obs_fst (M : UniquelySolvableSCM U V) :
    M.toCounterfactualCausalSpace.obs.map (Prod.fst ∘ sumPiEquivProdPi V V) = M.obsLaw := by
  rw [toCounterfactualCausalSpace_obs,
    Measure.map_map (measurable_fst.comp (sumPiEquivProdPi V V).measurable)
      M.measurable_obsTwinMap]; rfl

/-- Recovery of `M.obsLaw` as the counterfactual-world marginal of
`M.toCounterfactualCausalSpace.obs`. -/
theorem toCounterfactualCausalSpace_obs_snd (M : UniquelySolvableSCM U V) :
    M.toCounterfactualCausalSpace.obs.map (Prod.snd ∘ sumPiEquivProdPi V V) = M.obsLaw := by
  rw [toCounterfactualCausalSpace_obs,
    Measure.map_map (measurable_snd.comp (sumPiEquivProdPi V V).measurable)
      M.measurable_obsTwinMap]; rfl

/-- Recovery of the single-world interventional law `do(X = x)` from `kernel (Sum.inl '' X)`. -/
theorem toCounterfactualCausalSpace_kernel_inl_fst (M : UniquelySolvableSCM U V)
    (X : Set ιV) (x x_star : ∀ i, V i) :
    (M.toCounterfactualCausalSpace.kernel (Sum.inl '' X)
        ((sumPiEquivProdPi V V).symm (x, x_star))).map (Prod.fst ∘ sumPiEquivProdPi V V) =
      M.exoMeasure.map (M.response X x) := by
  have hinl : Sum.inl ⁻¹' (Sum.inl '' X : Set (ιV ⊕ ιV)) = X := by ext i; simp
  rw [toCounterfactualCausalSpace_kernel, scmCausalKernel_apply,
    (sumPiEquivProdPi V V).apply_symm_apply,
    Measure.map_map (measurable_fst.comp (sumPiEquivProdPi V V).measurable)
      (M.measurable_scmKernelMap (Sum.inl '' X) x x_star)]
  congr 1; ext u; simp [hinl]

/-- Recovery of the single-world interventional law `do(X_star = x_star)` from
`kernel (Sum.inr '' X_star)`. -/
theorem toCounterfactualCausalSpace_kernel_inr_snd (M : UniquelySolvableSCM U V)
    (X_star : Set ιV) (x x_star : ∀ i, V i) :
    (M.toCounterfactualCausalSpace.kernel (Sum.inr '' X_star)
        ((sumPiEquivProdPi V V).symm (x, x_star))).map (Prod.snd ∘ sumPiEquivProdPi V V) =
      M.exoMeasure.map (M.response X_star x_star) := by
  have hinr : Sum.inr ⁻¹' (Sum.inr '' X_star : Set (ιV ⊕ ιV)) = X_star := by ext i; simp
  rw [toCounterfactualCausalSpace_kernel, scmCausalKernel_apply,
    (sumPiEquivProdPi V V).apply_symm_apply,
    Measure.map_map (measurable_snd.comp (sumPiEquivProdPi V V).measurable)
      (M.measurable_scmKernelMap (Sum.inr '' X_star) x x_star)]
  congr 1; ext u; simp [hinr]

/-- Recovery of the joint counterfactual law `M.twinResponseLaw Y_star X_star x_star Z W w` from
`M.toCounterfactualCausalSpace.kernel (Sum.inl '' W ∪ Sum.inr '' X_star)`. -/
theorem toCounterfactualCausalSpace_twinResponseLaw (M : UniquelySolvableSCM U V)
    (Y_star X_star : Set ιV) (x_star : ∀ i, V i) (Z W : Set ιV) (w : ∀ i, V i) :
    (M.toCounterfactualCausalSpace.kernel (Sum.inl '' W ∪ Sum.inr '' X_star)
        ((sumPiEquivProdPi V V).symm (w, x_star))).map
      (fun ω ↦ (Y_star.domRestrict (sumPiEquivProdPi V V ω).2,
        Z.domRestrict (sumPiEquivProdPi V V ω).1)) =
      M.twinResponseLaw Y_star X_star x_star Z W w := by
  have hinl : Sum.inl ⁻¹' (Sum.inl '' W ∪ Sum.inr '' X_star) = W := by ext i; simp
  have hinr : Sum.inr ⁻¹' (Sum.inl '' W ∪ Sum.inr '' X_star) = X_star := by ext i; simp
  have hm_proj : Measurable (fun ω : ∀ s : ιV ⊕ ιV, Sum.elim V V s ↦
      (Y_star.domRestrict (sumPiEquivProdPi V V ω).2,
        Z.domRestrict (sumPiEquivProdPi V V ω).1)) :=
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i.1 : ιV ⊕ ιV)).prodMk
      (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inl j.1 : ιV ⊕ ιV)))
  rw [toCounterfactualCausalSpace_kernel, scmCausalKernel_apply,
    (sumPiEquivProdPi V V).apply_symm_apply,
    Measure.map_map hm_proj
      (M.measurable_scmKernelMap (Sum.inl '' W ∪ Sum.inr '' X_star) w x_star)]
  change M.exoMeasure.map _ = M.exoMeasure.map
    (fun u ↦ (Y_star.domRestrict (M.response X_star x_star u),
      Z.domRestrict (M.response W w u)))
  congr 1; ext u <;> simp [Function.comp_apply, (sumPiEquivProdPi V V).apply_symm_apply,
    hinl, hinr]

/-- Recovery of abduction–action–prediction set integrals from the counterfactual causal kernel
`M.toCounterfactualCausalSpace.kernel (Sum.inr '' X_star)`. -/
theorem toCounterfactualCausalSpace_setIntegral_abductionActionPrediction
    (M : UniquelySolvableSCM U V) (Z Y_star X_star : Set ιV) (x x_star : ∀ i, V i)
    {A : Set (∀ i : Y_star, V i.1)} (hA : MeasurableSet A)
    {B : Set (∀ i : Z, V i.1)} (hB : MeasurableSet B) :
    ∫ u in {u | Z.domRestrict (M.obsResponse u) ∈ B},
        M.abductionActionPrediction Z Y_star X_star x_star A u ∂M.exoMeasure =
      (M.toCounterfactualCausalSpace.kernel (Sum.inr '' X_star)
        ((sumPiEquivProdPi V V).symm (x, x_star))).real
          ({ω | Y_star.domRestrict (sumPiEquivProdPi V V ω).2 ∈ A} ∩
            {ω | Z.domRestrict (sumPiEquivProdPi V V ω).1 ∈ B}) := by
  have hBm_sub : MeasurableSet[M.obsSubsigma Z] {u | Z.domRestrict (M.obsResponse u) ∈ B} :=
    ⟨B, hB, rfl⟩
  have hinl : Sum.inl ⁻¹' (Sum.inr '' X_star : Set (ιV ⊕ ιV)) = ∅ := by ext i; simp
  have hinr : Sum.inr ⁻¹' (Sum.inr '' X_star : Set (ιV ⊕ ιV)) = X_star := by ext i; simp
  have hmE : MeasurableSet ({ω : ∀ s : ιV ⊕ ιV, Sum.elim V V s |
      Y_star.domRestrict (sumPiEquivProdPi V V ω).2 ∈ A} ∩
      {ω | Z.domRestrict (sumPiEquivProdPi V V ω).1 ∈ B}) :=
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Sum.inr i.1 : ιV ⊕ ιV)) hA).inter
      ((measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (Sum.inl j.1 : ιV ⊕ ιV)) hB)
  rw [M.setIntegral_abductionActionPrediction Z Y_star X_star x_star hA hBm_sub,
    toCounterfactualCausalSpace_kernel, scmCausalKernel_apply,
    (sumPiEquivProdPi V V).apply_symm_apply, Measure.real_def, Measure.real_def,
    Measure.map_apply (M.measurable_scmKernelMap (Sum.inr '' X_star) x x_star) hmE]
  change (M.exoMeasure {u | Y_star.domRestrict (M.response X_star x_star u) ∈ A ∧
    Z.domRestrict (M.obsResponse u) ∈ B}).toReal = _
  congr 2; ext u; simp [(sumPiEquivProdPi V V).apply_symm_apply, hinl, hinr]

end UniquelySolvableSCM

/-! ### 4. Concrete Instantiation and Non-Vacuity on `concreteBinarySCM` -/

section ConcreteNonVacuity

private lemma concreteBinarySCM_obs_eq :
    concreteBinarySCM.toCounterfactualCausalSpace.obs = fairCoinPairMeasure.map (fun u ↦
      (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
        (boolPairConfig (u false) (u false && u true),
         boolPairConfig (u false) (u false && u true))) := by
  rw [UniquelySolvableSCM.toCounterfactualCausalSpace_obs]; change fairCoinPairMeasure.map _ = _
  congr 1; ext u; have hu : u = boolPairConfig (u false) (u true) := by ext (_ | _) <;> rfl
  conv_lhs => rw [hu, concreteBinarySCM_obsResponse]

private lemma concreteBinarySCM_kernel_doCF (x₀ : Bool) :
    concreteBinarySCM.toCounterfactualCausalSpace.kernel {.inr false}
      ((sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
        (boolPairConfig false false, boolPairConfig x₀ false)) = fairCoinPairMeasure.map (fun u ↦
      (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
        (boolPairConfig (u false) (u false && u true), boolPairConfig x₀ (x₀ && u true))) := by
  have hinl : Sum.inl ⁻¹' ({Sum.inr false} : Set (Bool ⊕ Bool)) = ∅ := by ext b; simp
  have hinr : Sum.inr ⁻¹' ({Sum.inr false} : Set (Bool ⊕ Bool)) = {false} := by ext b; simp
  rw [UniquelySolvableSCM.toCounterfactualCausalSpace_kernel, scmCausalKernel_apply,
    (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).apply_symm_apply, hinl, hinr,
    concreteBinarySCM.response_empty]
  change fairCoinPairMeasure.map _ = _; congr 1; ext u
  have hu : u = boolPairConfig (u false) (u true) := by ext (_ | _) <;> rfl
  conv_lhs => rw [hu, concreteBinarySCM_obsResponse, concreteBinarySCM_doFirst]

/-- Concrete non-vacuity and active unconditional/conditional counterfactual causal effects on
`concreteBinarySCM.toCounterfactualCausalSpace`:
1. Observationally $\mathbb{P}(V_1^{\mathrm{CF}} = \mathrm{true}) = 1/4$, while intervening on
   `{.inr false}` shifts it to $1/2$ under $\mathrm{do}(V_0^{\mathrm{CF}} = \mathrm{true})$ and
   $0$ under $\mathrm{do}(V_0^{\mathrm{CF}} = \mathrm{false})$, witnessing `HasActiveCausalEffect`.
2. Conditioning on $V_0^{\mathrm{F}} = \mathrm{false} \land V_1^{\mathrm{F}} = \mathrm{false}$,
   $V_1^{\mathrm{CF}} = \mathrm{true}$ has observational conditional probability $0$ and
   interventional conditional probability $1/2$ under $\mathrm{do}(V_0^{\mathrm{CF}} =
   \mathrm{true})$, witnessing `HasActiveCondCausalEffect`. -/
theorem concreteBinarySCM_toCounterfactualCausalSpace_nonvacuity :
    let C := concreteBinarySCM.toCounterfactualCausalSpace
    let ω_true := (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
      (boolPairConfig false false, boolPairConfig true false)
    let ω_false := (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
      (boolPairConfig false false, boolPairConfig false false)
    C.obs {ω | ω (.inr true) = true} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      C.kernel {.inr false} ω_true {ω | ω (.inr true) = true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      C.kernel {.inr false} ω_false {ω | ω (.inr true) = true} = 0 ∧
      C.toCausalSpace.HasActiveCausalEffect {.inr false} {ω | ω (.inr true) = true} ∧
      C.obs[{ω | ω (.inr true) = true} |
        {ω | ω (.inl false) = false ∧ ω (.inl true) = false}] = 0 ∧
      (C.kernel {.inr false} ω_true)[{ω | ω (.inr true) = true} |
        {ω | ω (.inl false) = false ∧ ω (.inl true) = false}] = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      C.toCausalSpace.HasActiveCondCausalEffect {.inr false} {ω | ω (.inr true) = true}
        {ω | ω (.inl false) = false ∧ ω (.inl true) = false} := by
  classical
  let C := concreteBinarySCM.toCounterfactualCausalSpace
  let ω_true := (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
    (boolPairConfig false false, boolPairConfig true false)
  let ω_false := (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
    (boolPairConfig false false, boolPairConfig false false)
  have h24 : (4 : ℝ≥0∞)⁻¹ * (1 + 1) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [one_add_one_eq_two, ← ENNReal.coe_ofNat, ← ENNReal.coe_ofNat,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]; congr 1; norm_num
  have heval {f : (Bool → Bool) →
      ∀ s : Bool ⊕ Bool, Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) s} (hf : Measurable f)
      {D : Set (∀ s : Bool ⊕ Bool, Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) s)}
      (hD : MeasurableSet D) : (fairCoinPairMeasure.map f) D = ((1 / 4 : ℝ≥0) : ℝ≥0∞) *
        ((if f (boolPairConfig false false) ∈ D then 1 else 0) +
          (if f (boolPairConfig false true) ∈ D then 1 else 0) +
          (if f (boolPairConfig true false) ∈ D then 1 else 0) +
          (if f (boolPairConfig true true) ∈ D then 1 else 0)) := by
    rw [Measure.map_apply hf hD]
    change (((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig false false) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig false true) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig true false) +
      ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig true true)) (f ⁻¹' D) = _
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hf hD),
      Set.indicator_apply, Set.mem_preimage, Pi.one_apply, smul_eq_mul]; ring
  have hmE : MeasurableSet {ω : ∀ s : Bool ⊕ Bool,
      Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) s | ω (.inr true) = true} :=
    @measurable_pi_apply (Bool ⊕ Bool) (Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)) _
      (.inr true) {true} (measurableSet_singleton true)
  have hmG : MeasurableSet {ω : ∀ s : Bool ⊕ Bool,
      Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) s |
        ω (.inl false) = false ∧ ω (.inl true) = false} :=
    (@measurable_pi_apply (Bool ⊕ Bool) (Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)) _
      (.inl false) {false} (measurableSet_singleton false)).inter
      (@measurable_pi_apply (Bool ⊕ Bool) (Sum.elim (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)) _
        (.inl true) {false} (measurableSet_singleton false))
  have hm_obs : Measurable (fun u : Bool → Bool ↦
      (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
        (boolPairConfig (u false) (u false && u true),
         boolPairConfig (u false) (u false && u true))) := Measurable.of_discrete
  have hm_do (x₀ : Bool) : Measurable (fun u : Bool → Bool ↦
      (sumPiEquivProdPi (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool)).symm
        (boolPairConfig (u false) (u false && u true), boolPairConfig x₀ (x₀ && u true))) :=
    Measurable.of_discrete
  have hobs_E : C.obs {ω | ω (.inr true) = true} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [show C.obs = _ from concreteBinarySCM_obs_eq, heval hm_obs hmE]; simp
  have hobs_G : C.obs {ω | ω (.inl false) = false ∧ ω (.inl true) = false} =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show C.obs = _ from concreteBinarySCM_obs_eq, heval hm_obs hmG]; simp [h24]
  have hobs_GE : C.obs ({ω | ω (.inl false) = false ∧ ω (.inl true) = false} ∩
      {ω | ω (.inr true) = true}) = 0 := by
    rw [show C.obs = _ from concreteBinarySCM_obs_eq, heval hm_obs (hmG.inter hmE)]; simp
  have hker_true_E : C.kernel {.inr false} ω_true {ω | ω (.inr true) = true} =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show C.kernel {.inr false} ω_true = _ from concreteBinarySCM_kernel_doCF true,
      heval (hm_do true) hmE]; simp [h24]
  have hker_false_E : C.kernel {.inr false} ω_false {ω | ω (.inr true) = true} = 0 := by
    rw [show C.kernel {.inr false} ω_false = _ from concreteBinarySCM_kernel_doCF false,
      heval (hm_do false) hmE]; simp
  have hker_true_G : C.kernel {.inr false} ω_true
      {ω | ω (.inl false) = false ∧ ω (.inl true) = false} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [show C.kernel {.inr false} ω_true = _ from concreteBinarySCM_kernel_doCF true,
      heval (hm_do true) hmG]; simp [h24]
  have hker_true_GE : C.kernel {.inr false} ω_true
      ({ω | ω (.inl false) = false ∧ ω (.inl true) = false} ∩
        {ω | ω (.inr true) = true}) = ((1 / 4 : ℝ≥0) : ℝ≥0∞) := by
    rw [show C.kernel {.inr false} ω_true = _ from concreteBinarySCM_kernel_doCF true,
      heval (hm_do true) (hmG.inter hmE)]; simp
  have hcond_obs : C.obs[{ω | ω (.inr true) = true} |
      {ω | ω (.inl false) = false ∧ ω (.inl true) = false}] = 0 := by
    rw [ProbabilityTheory.cond_apply hmG, hobs_GE, mul_zero]
  have hcond_ker : (C.kernel {.inr false} ω_true)[{ω | ω (.inr true) = true} |
      {ω | ω (.inl false) = false ∧ ω (.inl true) = false}] = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [ProbabilityTheory.cond_apply hmG, hker_true_G, hker_true_GE,
      ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_mul]; congr 1; norm_num
  have hG_ne_obs : C.obs {ω | ω (.inl false) = false ∧ ω (.inl true) = false} ≠ 0 := by
    rw [hobs_G]; exact ENNReal.coe_ne_zero.mpr (by norm_num)
  have hG_ne_ker : C.kernel {.inr false} ω_true
      {ω | ω (.inl false) = false ∧ ω (.inl true) = false} ≠ 0 := by
    rw [hker_true_G]; exact ENNReal.coe_ne_zero.mpr (by norm_num)
  refine ⟨hobs_E, hker_true_E, hker_false_E,
    CausalSpace.hasActiveCausalEffect_iff.mpr ⟨ω_true, ?_⟩, hcond_obs, hcond_ker,
    CausalSpace.hasActiveCondCausalEffect_iff.mpr ⟨ω_true, hG_ne_obs, hG_ne_ker, ?_⟩⟩
  · change C.kernel {.inr false} ω_true {ω | ω (.inr true) = true} ≠
      C.obs {ω | ω (.inr true) = true}
    rw [hker_true_E, hobs_E]; exact ENNReal.coe_ne_coe.mpr (by norm_num)
  · change (C.kernel {.inr false} ω_true)[{ω | ω (.inr true) = true} |
        {ω | ω (.inl false) = false ∧ ω (.inl true) = false}] ≠
      C.obs[{ω | ω (.inr true) = true} | {ω | ω (.inl false) = false ∧ ω (.inl true) = false}]
    rw [hcond_ker, hcond_obs]; exact ENNReal.coe_ne_zero.mpr (by norm_num)

/-- **Strict generalisation over structural causal models**: over any exogenous noise index `ιU`
and measurable spaces `U`, no `UniquelySolvableSCM U ExamFiber` (cyclic or acyclic) has induced
counterfactual causal space `M.toCounterfactualCausalSpace` equal to `examCausalSpace`. -/
theorem not_exists_scm_toCounterfactualCausalSpace_eq_examCausalSpace {ιU : Type*}
    {U : ιU → Type*} [∀ k, MeasurableSpace (U k)] :
    ¬ ∃ M : UniquelySolvableSCM U ExamFiber, M.toCounterfactualCausalSpace = examCausalSpace := by
  rintro ⟨M, hM⟩
  let x_P : ∀ v : ExamVar, ExamFiber v := examConfigEquivWorld.symm (.yes, .pass)
  let ω_pass : ExamOutcome := (sumPiEquivProdPi ExamFiber ExamFiber).symm (x_P, x_P)
  have hpass : ω_pass (.inr .examRes) = .pass := rfl
  refine not_exists_scm_realising_examCausalSpace (ιU := ιU) (U := U) hpass ⟨M, x_P, rfl, ?_, ?_⟩
  · rw [← M.toCounterfactualCausalSpace_obs_snd, hM]; rfl
  · rw [← M.toCounterfactualCausalSpace_kernel_inr_snd {.examRes} x_P x_P, hM, Set.image_singleton]
    rfl

end ConcreteNonVacuity

end Papers.arxiv_2601_00507
