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

public import Papers.arxiv_2601_00507.CounterfactualProbability
public import Papers.arxiv_2601_00507.MultipleWorlds

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Counterfactual Causal Spaces, Interventions, Symmetry, and Cross-World Conditional Effects

Formalizes Section 4.1, Figure 1, the $2$-way bridges to Section 5, and Proposition 4.8 of
Junhyung Park, Fanny Yang, and Thomas Icard,
*Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `factualCoords`, `counterfactualCoords`, `causalFactualSigma`, `causalCounterfactualSigma`,
  `sumPiEquivProdPi`, `CounterfactualCausalSpace`, `CounterfactualCausalSpace.ofObs`,
  `noCrossWorldEffect_iff_hasNoCausalEffectSigma`, `CounterfactualCausalSpace.intervene`,
  `CounterfactualCausalSpace.toCounterfactualProbSpace`, `thm_intervention`,
  `CounterfactualProbSpace.toCounterfactualCausalSpace`, `toCounterfactualCausalSpace_of_obs_map`,
  `counterfactualProbSpaceEquivBoolNWay`, `counterfactualCausalSpaceEquivBoolNWay`,
  `finTwoEquivBool`, `finTwoCounterfactualProbSpaceEquiv`, `finTwoWorldFiber`,
  `finTwoCounterfactualCausalSpaceEquiv`, `CounterfactualCausalSpace.swap`,
  `CounterfactualCausalSpace.marginalize`,
  `CounterfactualCausalSpace.hasNoCausalEffect_marginalize`,
  `CounterfactualCausalSpace.IsSymmetric`,
  `CounterfactualCausalSpace.no_cross_world_condCausalEffect_factual_to_counterfactual`,
  `CounterfactualCausalSpace.no_cross_world_condCausalEffect_counterfactual_to_factual`.

## Source correspondence

- , , , ,
  `Sections/Multiple.tex` (ll. 16, 49): `factualCoords`, `counterfactualCoords`,
  `causalFactualSigma`, `causalCounterfactualSigma`, `sumPiEquivProdPi`,
  `CounterfactualCausalSpace`, `noCrossWorldEffect_iff_hasNoCausalEffectSigma`,
  `CounterfactualCausalSpace.interveneObs_trim_eq`, `CounterfactualCausalSpace.ofObs`,
  `CounterfactualCausalSpace.toCounterfactualProbSpace`,
  `CounterfactualProbSpace.toCounterfactualCausalSpace`, `toCounterfactualCausalSpace_of_obs_map`,
  `counterfactualProbSpaceEquivBoolNWay`, `counterfactualCausalSpaceEquivBoolNWay`,
  `finTwoEquivBool`, `finTwoCounterfactualProbSpaceEquiv`, `finTwoWorldFiber`,
  `finTwoCounterfactualCausalSpaceEquiv`.
- , ,
  , ,
  : `CounterfactualCausalSpace.intervene`,
  `thm_intervention`, `CounterfactualCausalSpace.swap`, `CounterfactualCausalSpace.marginalize`,
  `CounterfactualCausalSpace.hasNoCausalEffect_marginalize`,
  `CounterfactualCausalSpace.IsSymmetric`, `CounterfactualCausalSpace.isSymmetric_iff_swap_eq`,
  `CounterfactualCausalSpace.IsSymmetric.marginalize`,
  `CounterfactualCausalSpace.no_cross_world_condCausalEffect_factual_to_counterfactual`,
  `CounterfactualCausalSpace.no_cross_world_condCausalEffect_counterfactual_to_factual`.

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2601_00507
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal
universe u₁ u₂ u v

/-! ### 1. Product Coordinate Space and World Sub-$\sigma$-Algebras -/
/-- Scoped measurable-space instance on combined fibers `Sum.elim EF ECF`. -/
@[instance_reducible] scoped instance instMeasurableSpaceSumElim {TF : Type u₁} {TCF : Type u₂}
    {EF : TF → Type v} {ECF : TCF → Type v} [mF : ∀ t, MeasurableSpace (EF t)]
    [mCF : ∀ t, MeasurableSpace (ECF t)] : ∀ s : TF ⊕ TCF, MeasurableSpace (Sum.elim EF ECF s)
  | .inl t => mF t | .inr t => mCF t

section WorldCoordinates
/-- Factual coordinate subset `Set.range Sum.inl` in `TF ⊕ TCF`. -/
def factualCoords (TF : Type u₁) (TCF : Type u₂) : Set (TF ⊕ TCF) := Set.range Sum.inl
/-- Counterfactual coordinate subset `Set.range Sum.inr` in `TF ⊕ TCF`. -/
def counterfactualCoords (TF : Type u₁) (TCF : Type u₂) : Set (TF ⊕ TCF) := Set.range Sum.inr
@[simp, grind =] theorem mem_factualCoords {TF : Type u₁} {TCF : Type u₂} {s : TF ⊕ TCF} :
    s ∈ factualCoords TF TCF ↔ ∃ t : TF, Sum.inl t = s := Iff.rfl
@[simp, grind =] theorem mem_counterfactualCoords {TF : Type u₁} {TCF : Type u₂} {s : TF ⊕ TCF} :
    s ∈ counterfactualCoords TF TCF ↔ ∃ t : TCF, Sum.inr t = s := Iff.rfl
theorem inl_mem_factualCoords {TF : Type u₁} {TCF : Type u₂} (t : TF) :
    Sum.inl t ∈ factualCoords TF TCF := ⟨t, rfl⟩
theorem inr_mem_counterfactualCoords {TF : Type u₁} {TCF : Type u₂} (t : TCF) :
    Sum.inr t ∈ counterfactualCoords TF TCF := ⟨t, rfl⟩
theorem factualCoords_union_counterfactualCoords (TF : Type u₁) (TCF : Type u₂) :
    factualCoords TF TCF ∪ counterfactualCoords TF TCF = Set.univ := by ext (t | t) <;> simp
theorem disjoint_factualCoords_counterfactualCoords (TF : Type u₁) (TCF : Type u₂) :
    Disjoint (factualCoords TF TCF) (counterfactualCoords TF TCF) :=
  Set.disjoint_left.mpr fun _ ⟨_, h₁⟩ ⟨_, h₂⟩ ↦ Sum.inl_ne_inr (h₁.trans h₂.symm)
@[simp] theorem compl_factualCoords (TF : Type u₁) (TCF : Type u₂) :
    (factualCoords TF TCF)ᶜ = counterfactualCoords TF TCF := by ext (t | t) <;> simp
@[simp] theorem compl_counterfactualCoords (TF : Type u₁) (TCF : Type u₂) :
    (counterfactualCoords TF TCF)ᶜ = factualCoords TF TCF := by ext (t | t) <;> simp
variable {TF : Type u₁} {TCF : Type u₂} (EF : TF → Type v) (ECF : TCF → Type v)
  [mF : ∀ t, MeasurableSpace (EF t)] [mCF : ∀ t, MeasurableSpace (ECF t)]
/-- Factual cylinder sub-$\sigma$-algebra on `∀ s : TF ⊕ TCF, Sum.elim EF ECF s`. -/
@[instance_reducible] def causalFactualSigma :
    MeasurableSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) := cylinderEvents (factualCoords TF TCF)
/-- Counterfactual cylinder sub-$\sigma$-algebra on `∀ s : TF ⊕ TCF, Sum.elim EF ECF s`. -/
@[instance_reducible] def causalCounterfactualSigma :
    MeasurableSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) :=
  cylinderEvents (counterfactualCoords TF TCF)
theorem causalFactualSigma_le_pi : causalFactualSigma EF ECF ≤ MeasurableSpace.pi :=
  cylinderEvents_le_pi
theorem causalCounterfactualSigma_le_pi : causalCounterfactualSigma EF ECF ≤ MeasurableSpace.pi :=
  cylinderEvents_le_pi
/-- Measurable equivalence decomposing `∀ s : TF ⊕ TCF, Sum.elim EF ECF s` into world products. -/
def sumPiEquivProdPi :
    (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) ≃ᵐ ((∀ t : TF, EF t) × (∀ t : TCF, ECF t)) :=
  MeasurableEquiv.sumPiEquivProdPi (Sum.elim EF ECF)
private lemma cylinderEvents_range_eq_comap_pi {ι α : Type*} {X : α → Type v}
    [∀ a, MeasurableSpace (X a)] (k : ι → α) : cylinderEvents (X := X) (Set.range k) =
      MeasurableSpace.comap (fun ω : ∀ a, X a ↦ fun i : ι ↦ ω (k i)) MeasurableSpace.pi := by
  rw [cylinderEvents, MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  refine le_antisymm (iSup₂_le fun _ ⟨i, h⟩ ↦ ?_) (iSup_le fun i ↦ ?_)
  · subst h; exact le_iSup_of_le i (by rw [MeasurableSpace.comap_comp]; exact le_rfl)
  · rw [MeasurableSpace.comap_comp]; exact le_iSup₂_of_le (k i) ⟨i, rfl⟩ le_rfl
theorem causalFactualSigma_eq_comap_fst : causalFactualSigma EF ECF =
    MeasurableSpace.comap (Prod.fst ∘ sumPiEquivProdPi EF ECF) MeasurableSpace.pi :=
  cylinderEvents_range_eq_comap_pi Sum.inl
theorem causalFactualSigma_eq_comap_factualSigma : causalFactualSigma EF ECF =
    MeasurableSpace.comap (sumPiEquivProdPi EF ECF) (factualSigma (∀ t, EF t) (∀ t, ECF t)) := by
  rw [causalFactualSigma_eq_comap_fst, ← MeasurableSpace.comap_comp]; rfl
theorem causalCounterfactualSigma_eq_comap_snd : causalCounterfactualSigma EF ECF =
    MeasurableSpace.comap (Prod.snd ∘ sumPiEquivProdPi EF ECF) MeasurableSpace.pi :=
  cylinderEvents_range_eq_comap_pi Sum.inr
theorem causalCounterfactualSigma_eq_comap_counterfactualSigma :
    causalCounterfactualSigma EF ECF = MeasurableSpace.comap (sumPiEquivProdPi EF ECF)
      (counterfactualSigma (∀ t, EF t) (∀ t, ECF t)) := by
  rw [causalCounterfactualSigma_eq_comap_snd, ← MeasurableSpace.comap_comp]; rfl
end WorldCoordinates

/-! ### 2. Counterfactual Causal Spaces, Orthogonal Square, and $2$-Way Bridges -/
section MapTransport
variable {T₁ : Type u₁} {T₂ : Type u₂} {E₁ : T₁ → Type v} {E₂ : T₂ → Type u}
  [∀ t, MeasurableSpace (E₁ t)] [∀ s, MeasurableSpace (E₂ s)]
/-- Pushforward-comap transport of a `CausalSpace` along `f` with right-inverse `g`. -/
noncomputable def mapCausalSpace (emb : Set T₂ → Set T₁) (hemb₀ : emb ∅ = ∅)
    {f : (∀ t, E₁ t) → ∀ s, E₂ s} (hfm : Measurable f) {g : (∀ s, E₂ s) → ∀ t, E₁ t}
    (hfg : ∀ x, f (g x) = x)
    (hf : ∀ S : Set T₂, @Measurable _ _ (cylinderEvents (emb S)) (cylinderEvents S) f)
    (hg : ∀ S : Set T₂, @Measurable _ _ (cylinderEvents S) (cylinderEvents (emb S)) g)
    (C : CausalSpace E₁) : CausalSpace E₂ where
  obs := C.obs.map f
  isProbabilityMeasure_obs := ⟨by
    rw [Measure.map_apply hfm .univ, Set.preimage_univ, measure_univ]⟩
  kernel S := (Kernel.comap (C.kernel (emb S)) g (hg S)).map f
  isMarkovKernel_kernel _ := Kernel.IsMarkovKernel.map _ hfm
  kernel_empty x := by ext D hD; rw [Kernel.map_apply' _ hfm x hD, Kernel.comap_apply,
    C.kernel_eq_of_eq hemb₀ _, C.kernel_empty_apply, Measure.map_apply hfm hD]
  kernel_inter_eq_indicator_mul S x {A B} hA hB := by
    rw [Kernel.map_apply' _ hfm x ((cylinderEvents_le_pi A hA).inter hB),
      Kernel.map_apply' _ hfm x hB, Kernel.comap_apply, Set.preimage_inter,
      C.kernel_inter_eq_indicator_mul _ _ (hf S hA) (hfm hB)]
    by_cases hx : x ∈ A <;> simp [hfg x, hx]
section MapTransportLemmas
variable (emb : Set T₂ → Set T₁) (hemb₀ : emb ∅ = ∅) {f : (∀ t, E₁ t) → ∀ s, E₂ s}
  (hfm : Measurable f) {g : (∀ s, E₂ s) → ∀ t, E₁ t} (hfg : ∀ x, f (g x) = x)
  (hf : ∀ S : Set T₂, @Measurable _ _ (cylinderEvents (emb S)) (cylinderEvents S) f)
  (hg : ∀ S : Set T₂, @Measurable _ _ (cylinderEvents S) (cylinderEvents (emb S)) g)
lemma mapCausalSpace_kernel_apply (C : CausalSpace E₁) (S : Set T₂) (x : ∀ s, E₂ s) :
    (mapCausalSpace emb hemb₀ hfm hfg hf hg C).kernel S x = (C.kernel (emb S) (g x)).map f := by
  change ((Kernel.comap (C.kernel (emb S)) g (hg S)).map f) x = _
  rw [Kernel.map_apply _ hfm, Kernel.comap_apply]
lemma mapCausalSpace_kernel_inter (C : CausalSpace E₁) {W₁ : Set T₁} {W₂ : Set T₂}
    (hsub : emb W₂ ⊆ W₁) (hinter : ∀ S, emb S ∩ W₁ = emb (S ∩ W₂))
    (hC : ∀ ω S {A}, MeasurableSet[cylinderEvents W₁] A → C.kernel S ω A = C.kernel (S ∩ W₁) ω A)
    (x : ∀ s, E₂ s) (S : Set T₂) {B : Set (∀ s, E₂ s)} (hB : MeasurableSet[cylinderEvents W₂] B) :
    (mapCausalSpace emb hemb₀ hfm hfg hf hg C).kernel S x B =
      (mapCausalSpace emb hemb₀ hfm hfg hf hg C).kernel (S ∩ W₂) x B := by
  have hBm : MeasurableSet B := cylinderEvents_le_pi B hB
  rw [mapCausalSpace_kernel_apply, mapCausalSpace_kernel_apply, Measure.map_apply hfm hBm,
    Measure.map_apply hfm hBm, hC (g x) _ (cylinderEvents_mono hsub _ (hf W₂ hB)),
    C.kernel_eq_of_eq (hinter S) _]
end MapTransportLemmas
lemma mapCausalSpace_leftInv (emb₁ : Set T₂ → Set T₁) (hemb₁ : emb₁ ∅ = ∅)
    (emb₂ : Set T₁ → Set T₂) (hemb₂ : emb₂ ∅ = ∅) (hemb : ∀ S, emb₁ (emb₂ S) = S)
    {f : (∀ t, E₁ t) → ∀ s, E₂ s} (hfm : Measurable f) {g : (∀ s, E₂ s) → ∀ t, E₁ t}
    (hgm : Measurable g) (hfg : ∀ x, f (g x) = x) (hgf : ∀ ω, g (f ω) = ω)
    (hf₁ : ∀ S, @Measurable _ _ (cylinderEvents (emb₁ S)) (cylinderEvents S) f)
    (hg₁ : ∀ S, @Measurable _ _ (cylinderEvents S) (cylinderEvents (emb₁ S)) g)
    (hg₂ : ∀ S, @Measurable _ _ (cylinderEvents (emb₂ S)) (cylinderEvents S) g)
    (hf₂ : ∀ S, @Measurable _ _ (cylinderEvents S) (cylinderEvents (emb₂ S)) f)
    (C : CausalSpace E₁) :
    mapCausalSpace emb₂ hemb₂ hgm hgf hg₂ hf₂ (mapCausalSpace emb₁ hemb₁ hfm hfg hf₁ hg₁ C) =
      C := CausalSpace.ext (by
    change (C.obs.map f).map g = C.obs
    rw [Measure.map_map hgm hfm, show g ∘ f = id from funext hgf, Measure.map_id])
  (funext fun S ↦ Kernel.ext fun ω ↦ by
    rw [mapCausalSpace_kernel_apply, mapCausalSpace_kernel_apply, hgf ω,
      C.kernel_eq_of_eq (hemb S) ω, Measure.map_map hgm hfm,
      show g ∘ f = id from funext hgf, Measure.map_id])
end MapTransport

/-- A **counterfactual causal space** over factual spaces `EF` and counterfactual spaces `ECF`:
a `CausalSpace (Sum.elim EF ECF)` with no cross-world causal effect between the two worlds. -/
@[ext] structure CounterfactualCausalSpace {TF : Type u₁} {TCF : Type u₂}
    (EF : TF → Type v) (ECF : TCF → Type v) [∀ t, MeasurableSpace (EF t)]
    [∀ t, MeasurableSpace (ECF t)] extends CausalSpace (Sum.elim EF ECF) where
  /-- No cross-world causal effect on factual events in `causalFactualSigma EF ECF`. -/
  kernel_factual : ∀ ω S {A}, MeasurableSet[causalFactualSigma EF ECF] A →
    toCausalSpace.kernel S ω A = toCausalSpace.kernel (S ∩ factualCoords TF TCF) ω A
  /-- No cross-world causal effect on counterfactual events in `causalCounterfactualSigma`. -/
  kernel_counterfactual : ∀ ω S {B}, MeasurableSet[causalCounterfactualSigma EF ECF] B →
    toCausalSpace.kernel S ω B = toCausalSpace.kernel (S ∩ counterfactualCoords TF TCF) ω B

section MainTheory
variable {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
/-- Equality of `CounterfactualCausalSpace` structures from equality of `toCausalSpace`. -/
theorem CounterfactualCausalSpace.ext_toCausalSpace {C₁ C₂ : CounterfactualCausalSpace EF ECF}
    (h : C₁.toCausalSpace = C₂.toCausalSpace) : C₁ = C₂ := by cases C₁; cases C₂; congr
/-- Equivalence between the no-cross-world-effect kernel equations and `HasNoCausalEffectSigma`
across factual and counterfactual world sub-$\sigma$-algebras. -/
theorem noCrossWorldEffect_iff_hasNoCausalEffectSigma (C₀ : CausalSpace (Sum.elim EF ECF)) :
    ((∀ ω S {A}, MeasurableSet[causalFactualSigma EF ECF] A →
        C₀.kernel S ω A = C₀.kernel (S ∩ factualCoords TF TCF) ω A) ∧
      (∀ ω S {B}, MeasurableSet[causalCounterfactualSigma EF ECF] B →
        C₀.kernel S ω B = C₀.kernel (S ∩ counterfactualCoords TF TCF) ω B)) ↔
      (∀ U ⊆ factualCoords TF TCF,
        C₀.HasNoCausalEffectSigma U (causalCounterfactualSigma EF ECF)) ∧
      (∀ U ⊆ counterfactualCoords TF TCF,
        C₀.HasNoCausalEffectSigma U (causalFactualSigma EF ECF)) := by
  have key : ∀ W : Set (TF ⊕ TCF),
      (∀ ω S {A}, MeasurableSet[cylinderEvents W] A → C₀.kernel S ω A = C₀.kernel (S ∩ W) ω A) ↔
        ∀ U ⊆ Wᶜ, C₀.HasNoCausalEffectSigma U (cylinderEvents W) := fun W ↦
    ⟨fun h U hU ↦ CausalSpace.hasNoCausalEffectSigma_iff.mpr fun A hA ↦
        CausalSpace.hasNoCausalEffect_iff.mpr fun S ω ↦ by
      rw [h ω S hA, h ω (S \ U) hA, C₀.kernel_eq_of_eq (show (S \ U) ∩ W = S ∩ W by
        ext s; simp only [Set.mem_inter_iff, Set.mem_sdiff]
        exact ⟨fun ⟨⟨hs, _⟩, hw⟩ ↦ ⟨hs, hw⟩, fun ⟨hs, hw⟩ ↦ ⟨⟨hs, fun hu ↦ hU hu hw⟩, hw⟩⟩) ω],
     fun h ω S {_} hA ↦ by
      rw [CausalSpace.hasNoCausalEffect_iff.mp
          ((CausalSpace.hasNoCausalEffectSigma_iff.mp (h Wᶜ Subset.rfl)) hA) S ω,
        C₀.kernel_eq_of_eq (show S \ Wᶜ = S ∩ W by ext s; simp) ω]⟩
  rw [causalFactualSigma, causalCounterfactualSigma, key (factualCoords TF TCF),
    key (counterfactualCoords TF TCF), compl_factualCoords, compl_counterfactualCoords, and_comm]

namespace CounterfactualCausalSpace
section BasicAPI
variable (C : CounterfactualCausalSpace EF ECF)
/-- Any factual coordinate subset `U` has no causal effect on `causalCounterfactualSigma`. -/
theorem hasNoCausalEffectSigma_counterfactual_of_subset_factual {U : Set (TF ⊕ TCF)}
    (hU : U ⊆ factualCoords TF TCF) :
    C.toCausalSpace.HasNoCausalEffectSigma U (causalCounterfactualSigma EF ECF) :=
  ((noCrossWorldEffect_iff_hasNoCausalEffectSigma C.toCausalSpace).mp
    ⟨C.kernel_factual, C.kernel_counterfactual⟩).1 U hU
/-- Any counterfactual coordinate subset `U` has no causal effect on `causalFactualSigma`. -/
theorem hasNoCausalEffectSigma_factual_of_subset_counterfactual {U : Set (TF ⊕ TCF)}
    (hU : U ⊆ counterfactualCoords TF TCF) :
    C.toCausalSpace.HasNoCausalEffectSigma U (causalFactualSigma EF ECF) :=
  ((noCrossWorldEffect_iff_hasNoCausalEffectSigma C.toCausalSpace).mp
    ⟨C.kernel_factual, C.kernel_counterfactual⟩).2 U hU
/-- After intervening on `U` via `Q`, the restriction of `interveneObs U Q` to `cylinderEvents U`
coincides with `Q`. -/
theorem interveneObs_trim_eq (U : Set (TF ⊕ TCF))
    (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U)) :
    (C.toCausalSpace.interveneObs U Q).trim cylinderEvents_le_pi = Q :=
  C.toCausalSpace.interveneObs_trim_eq U Q
/-- Forgetful projection from a `CounterfactualCausalSpace` to its `CounterfactualProbSpace`. -/
noncomputable def toCounterfactualProbSpace :
    CounterfactualProbSpace (∀ t : TF, EF t) (∀ t : TCF, ECF t) :=
  ⟨C.obs.map (sumPiEquivProdPi EF ECF), inferInstance⟩
@[simp, grind =] theorem toCounterfactualProbSpace_obs :
    C.toCounterfactualProbSpace.obs = C.toCausalSpace.obs.map (sumPiEquivProdPi EF ECF) := rfl
end BasicAPI
lemma measurable_patchConfig_pi {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (S : Set ι) (ω : ∀ i, X i) : Measurable (patchConfig S ω) := by
  rw [measurable_pi_iff]
  intro i
  by_cases hi : i ∈ S
  · have h : (fun ω' : ∀ j, X j ↦ patchConfig S ω ω' i) = fun _ ↦ ω i :=
      funext fun ω' ↦ patchConfig_of_mem ω ω' hi
    rw [h]
    exact measurable_const
  · have h : (fun ω' : ∀ j, X j ↦ patchConfig S ω ω' i) = fun ω' ↦ ω' i :=
      funext fun ω' ↦ patchConfig_of_notMem ω ω' hi
    rw [h]
    exact measurable_pi_apply i
lemma ofObs_kernel_inter {ι : Type u} {X : ι → Type v} [∀ i, MeasurableSpace (X i)]
    (P : Measure (∀ i, X i)) [IsProbabilityMeasure P] (W S : Set ι) (ω : ∀ i, X i)
    {A : Set (∀ i, X i)} (hA : MeasurableSet[cylinderEvents W] A) :
    (CausalSpace.ofObs P).kernel S ω A = (CausalSpace.ofObs P).kernel (S ∩ W) ω A := by
  have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
  rw [CausalSpace.ofObs_kernel_apply, CausalSpace.ofObs_kernel_apply,
    Measure.map_apply (measurable_patchConfig_pi S ω) hAm,
    Measure.map_apply (measurable_patchConfig_pi (S ∩ W) ω) hAm]
  congr 1; ext ω'; refine mem_of_measurableSet_cylinderEvents hA fun i hi ↦ ?_
  by_cases hiS : i ∈ S
  · rw [patchConfig_of_mem ω ω' hiS, patchConfig_of_mem ω ω' (⟨hiS, hi⟩ : i ∈ S ∩ W)]
  · rw [patchConfig_of_notMem ω ω' hiS,
      patchConfig_of_notMem ω ω' (fun h : i ∈ S ∩ W ↦ hiS h.1)]
/-- Canonical clamp-and-resample `CounterfactualCausalSpace` induced by a measure `P`. -/
noncomputable def ofObs (P : Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s))
    [IsProbabilityMeasure P] : CounterfactualCausalSpace EF ECF :=
  ⟨CausalSpace.ofObs P, fun ω S {_} hA ↦ ofObs_kernel_inter P (factualCoords TF TCF) S ω hA,
    fun ω S {_} hB ↦ ofObs_kernel_inter P (counterfactualCoords TF TCF) S ω hB⟩
@[simp] theorem ofObs_obs (P : Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s))
    [IsProbabilityMeasure P] : (ofObs (EF := EF) (ECF := ECF) P).obs = P := rfl
end CounterfactualCausalSpace
/-- Canonical clamp-and-resample section from `CounterfactualProbSpace` to
`CounterfactualCausalSpace`. -/
noncomputable def CounterfactualProbSpace.toCounterfactualCausalSpace
    (P : CounterfactualProbSpace (∀ t : TF, EF t) (∀ t : TCF, ECF t)) :
    CounterfactualCausalSpace EF ECF :=
  CounterfactualCausalSpace.ofObs (P.obs.map (sumPiEquivProdPi EF ECF).symm)
@[simp] theorem CounterfactualProbSpace.toCounterfactualCausalSpace_toCounterfactualProbSpace
    (P : CounterfactualProbSpace (∀ t : TF, EF t) (∀ t : TCF, ECF t)) :
    P.toCounterfactualCausalSpace.toCounterfactualProbSpace = P := by
  let e := sumPiEquivProdPi EF ECF
  ext A hA; simp only [CounterfactualCausalSpace.toCounterfactualProbSpace_obs,
    CounterfactualProbSpace.toCounterfactualCausalSpace, CounterfactualCausalSpace.ofObs_obs]
  rw [Measure.map_map e.measurable e.symm.measurable,
    show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Measure.map_id]
/-- Commutativity of Figure 1: pushing `P` along `sumPiEquivProdPi` to a `CounterfactualProbSpace`
and applying `toCounterfactualCausalSpace` equals `CounterfactualCausalSpace.ofObs P`. -/
theorem toCounterfactualCausalSpace_of_obs_map
    (P : Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)) [IsProbabilityMeasure P] :
    (CounterfactualProbSpace.mk (P.map (sumPiEquivProdPi EF ECF))).toCounterfactualCausalSpace =
      CounterfactualCausalSpace.ofObs P := by
  let e := sumPiEquivProdPi EF ECF
  refine CounterfactualCausalSpace.ext_toCausalSpace ?_
  dsimp only [CounterfactualProbSpace.toCounterfactualCausalSpace, CounterfactualCausalSpace.ofObs]
  congr 1
  rw [Measure.map_map e.symm.measurable e.measurable,
    show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]
end MainTheory

section TwoWayBridges
/-- Two-world `Bool`-indexed outcome family (`true` = factual, `false` = counterfactual). -/
abbrev twoWorldSpace (ΩF ΩCF : Type u) : Bool → Type u := Bool.rec ΩCF ΩF
/-- Scoped measurable-space instance on `twoWorldSpace ΩF ΩCF b`. -/
@[instance_reducible] scoped instance instMeasurableSpaceTwoWorldSpace {ΩF ΩCF : Type u}
    [mF : MeasurableSpace ΩF] [mCF : MeasurableSpace ΩCF] :
    ∀ b : Bool, MeasurableSpace (twoWorldSpace ΩF ΩCF b) | false => mCF | true => mF
/-- Measurable equivalence `(∀ b : Bool, twoWorldSpace ΩF ΩCF b) ≃ᵐ (ΩF × ΩCF)`. -/
def boolPiEquivProd (ΩF ΩCF : Type u) [MeasurableSpace ΩF] [MeasurableSpace ΩCF] :
    (∀ b : Bool, twoWorldSpace ΩF ΩCF b) ≃ᵐ (ΩF × ΩCF) :=
  ⟨⟨fun ω ↦ (ω true, ω false), fun p ↦ Bool.rec p.2 p.1,
    fun _ ↦ funext fun b ↦ by cases b <;> rfl, fun _ ↦ rfl⟩,
    (measurable_pi_apply true).prodMk (measurable_pi_apply false),
    measurable_pi_iff.mpr fun b ↦ by cases b <;> [exact measurable_snd; exact measurable_fst]⟩
/-- Equivalence between `CounterfactualProbSpace ΩF ΩCF` and $2$-way
`NWayCounterfactualProbSpace (twoWorldSpace ΩF ΩCF)`. -/
noncomputable def counterfactualProbSpaceEquivBoolNWay (ΩF ΩCF : Type u)
    [MeasurableSpace ΩF] [MeasurableSpace ΩCF] :
    CounterfactualProbSpace ΩF ΩCF ≃ NWayCounterfactualProbSpace (twoWorldSpace ΩF ΩCF) :=
  let e := boolPiEquivProd ΩF ΩCF
  ⟨fun P ↦ ⟨P.obs.map e.symm, inferInstance⟩, fun P ↦ ⟨P.obs.map e, inferInstance⟩,
    fun P ↦ by ext A hA; dsimp only; rw [Measure.map_map e.measurable e.symm.measurable,
      show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Measure.map_id],
    fun P ↦ by ext A hA; dsimp only; rw [Measure.map_map e.symm.measurable e.measurable,
      show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]⟩
/-- Two-world coordinate fiber family on `Bool` (`true ↦ EF`, `false ↦ ECF`). -/
def twoWorldFiber {TF TCF : Type u} (EF : TF → Type v) (ECF : TCF → Type v) :
    ∀ b : Bool, twoWorldSpace TF TCF b → Type v | false => ECF | true => EF
/-- Scoped measurable-space instance on `twoWorldFiber EF ECF b t`. -/
@[instance_reducible] scoped instance instMeasurableSpaceTwoWorldFiber {TF TCF : Type u}
    {EF : TF → Type v} {ECF : TCF → Type v} [mF : ∀ t, MeasurableSpace (EF t)]
    [mCF : ∀ t, MeasurableSpace (ECF t)] :
    ∀ (b : Bool) (t : twoWorldSpace TF TCF b), MeasurableSpace (twoWorldFiber EF ECF b t)
  | false, t => mCF t | true, t => mF t
/-- Coordinate equivalence `NWayCoord (twoWorldSpace TF TCF) ≃ TF ⊕ TCF`. -/
def twoWorldCoordEquiv (TF TCF : Type u) : NWayCoord (twoWorldSpace TF TCF) ≃ TF ⊕ TCF where
  toFun | ⟨true, t⟩ => .inl t | ⟨false, t⟩ => .inr t
  invFun | .inl t => ⟨true, t⟩ | .inr t => ⟨false, t⟩
  left_inv := fun ⟨b, _⟩ ↦ by cases b <;> rfl
  right_inv := fun s ↦ by cases s <;> rfl
@[simp] lemma twoWorldCoordEquiv_true {TF TCF : Type u} (t : TF) :
    twoWorldCoordEquiv TF TCF ⟨true, t⟩ = .inl t := rfl
@[simp] lemma twoWorldCoordEquiv_false {TF TCF : Type u} (t : TCF) :
    twoWorldCoordEquiv TF TCF ⟨false, t⟩ = .inr t := rfl
@[simp] lemma twoWorldCoordEquiv_symm_inl {TF TCF : Type u} (t : TF) :
    (twoWorldCoordEquiv TF TCF).symm (.inl t) = ⟨true, t⟩ := rfl
@[simp] lemma twoWorldCoordEquiv_symm_inr {TF TCF : Type u} (t : TCF) :
    (twoWorldCoordEquiv TF TCF).symm (.inr t) = ⟨false, t⟩ := rfl
/-- Measurable equivalence between $2$-way `Bool` causal configurations and `TF ⊕ TCF`. -/
def twoWorldConfigEquiv {TF TCF : Type u} (EF : TF → Type v) (ECF : TCF → Type v)
    [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)] :
    (∀ p : NWayCoord (twoWorldSpace TF TCF), NWayFiber (twoWorldFiber EF ECF) p) ≃ᵐ
      (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) where
  toFun | ω, .inl t => ω ⟨true, t⟩ | ω, .inr t => ω ⟨false, t⟩
  invFun | x, ⟨true, t⟩ => x (.inl t) | x, ⟨false, t⟩ => x (.inr t)
  left_inv ω := funext fun ⟨b, _⟩ ↦ by cases b <;> rfl
  right_inv x := funext fun s ↦ by cases s <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun s ↦ by
    cases s <;> [exact measurable_pi_apply (⟨true, _⟩ : NWayCoord _);
      exact measurable_pi_apply (⟨false, _⟩ : NWayCoord _)]
  measurable_invFun := measurable_pi_iff.mpr fun ⟨b, t⟩ ↦ by
    cases b <;> [exact measurable_pi_apply (Sum.inr t : TF ⊕ TCF);
      exact measurable_pi_apply (Sum.inl t : TF ⊕ TCF)]
section TwoWorldCyl
variable {TF TCF : Type u} (EF : TF → Type v) (ECF : TCF → Type v)
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
lemma measurable_twoWorld_cyl (S : Set (TF ⊕ TCF)) :
    @Measurable _ _ (cylinderEvents (twoWorldCoordEquiv TF TCF ⁻¹' S)) (cylinderEvents S)
      (twoWorldConfigEquiv EF ECF) := measurable_cylinderEvents_iff.mpr fun s hs ↦ by
  cases s <;> [exact measurable_cylinderEvent_apply (i := (⟨true, _⟩ : NWayCoord _)) hs;
    exact measurable_cylinderEvent_apply (i := (⟨false, _⟩ : NWayCoord _)) hs]
lemma measurable_twoWorld_cyl' (S : Set (NWayCoord (twoWorldSpace TF TCF))) :
    @Measurable _ _ (cylinderEvents S) (cylinderEvents ((twoWorldCoordEquiv TF TCF).symm ⁻¹' S))
      (twoWorldConfigEquiv EF ECF) := measurable_cylinderEvents_iff.mpr fun s hs ↦ by
  cases s <;> [exact measurable_cylinderEvent_apply (i := (⟨true, _⟩ : NWayCoord _)) hs;
    exact measurable_cylinderEvent_apply (i := (⟨false, _⟩ : NWayCoord _)) hs]
lemma measurable_twoWorld_symm_cyl (S : Set (NWayCoord (twoWorldSpace TF TCF))) :
    @Measurable _ _ (cylinderEvents ((twoWorldCoordEquiv TF TCF).symm ⁻¹' S)) (cylinderEvents S)
      (twoWorldConfigEquiv EF ECF).symm := measurable_cylinderEvents_iff.mpr fun ⟨b, t⟩ hp ↦ by
  cases b <;> [exact measurable_cylinderEvent_apply (i := (Sum.inr t : TF ⊕ TCF)) hp;
    exact measurable_cylinderEvent_apply (i := (Sum.inl t : TF ⊕ TCF)) hp]
lemma measurable_twoWorld_symm_cyl' (S : Set (TF ⊕ TCF)) :
    @Measurable _ _ (cylinderEvents S) (cylinderEvents (twoWorldCoordEquiv TF TCF ⁻¹' S))
      (twoWorldConfigEquiv EF ECF).symm := measurable_cylinderEvents_iff.mpr fun ⟨b, t⟩ hp ↦ by
  cases b <;> [exact measurable_cylinderEvent_apply (i := (Sum.inr t : TF ⊕ TCF)) hp;
    exact measurable_cylinderEvent_apply (i := (Sum.inl t : TF ⊕ TCF)) hp]
end TwoWorldCyl
/-- Equivalence between `CounterfactualCausalSpace EF ECF` and $2$-way
`NWayCounterfactualCausalSpace (twoWorldFiber EF ECF)`. -/
noncomputable def counterfactualCausalSpaceEquivBoolNWay {TF TCF : Type u} (EF : TF → Type v)
    (ECF : TCF → Type v) [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)] :
    CounterfactualCausalSpace EF ECF ≃ NWayCounterfactualCausalSpace (twoWorldFiber EF ECF) :=
  let e := twoWorldConfigEquiv EF ECF
  let hm := measurable_twoWorld_cyl EF ECF; let hm' := measurable_twoWorld_cyl' EF ECF
  let hms := measurable_twoWorld_symm_cyl EF ECF; let hms' := measurable_twoWorld_symm_cyl' EF ECF
  { toFun := fun C ↦ ⟨mapCausalSpace ((twoWorldCoordEquiv TF TCF).symm ⁻¹' ·) Set.preimage_empty
        e.symm.measurable e.symm_apply_apply hms hm' C.toCausalSpace, fun b ω S {_} hA ↦ by
      cases b <;> [exact mapCausalSpace_kernel_inter _ _ e.symm.measurable e.symm_apply_apply
          hms hm' C.toCausalSpace (by rintro (t | t) h <;> simp at h ⊢)
          (fun _ ↦ by ext (t | t) <;> simp) C.kernel_counterfactual ω S hA;
        exact mapCausalSpace_kernel_inter _ _ e.symm.measurable e.symm_apply_apply hms hm'
          C.toCausalSpace (by rintro (t | t) h <;> simp at h ⊢)
          (fun _ ↦ by ext (t | t) <;> simp) C.kernel_factual ω S hA]⟩
    invFun := fun N ↦ ⟨mapCausalSpace (twoWorldCoordEquiv TF TCF ⁻¹' ·) Set.preimage_empty
        e.measurable e.apply_symm_apply hm hms' N.toCausalSpace,
      fun x S {_} hA ↦ mapCausalSpace_kernel_inter _ _ e.measurable e.apply_symm_apply hm hms'
        N.toCausalSpace (by rintro ⟨j, _⟩ h; cases j <;> simp at h ⊢)
        (fun _ ↦ by ext ⟨j, _⟩; cases j <;> simp) (N.no_cross_world_effect true) x S hA,
      fun x S {_} hB ↦ mapCausalSpace_kernel_inter _ _ e.measurable e.apply_symm_apply hm hms'
        N.toCausalSpace (by rintro ⟨j, _⟩ h; cases j <;> simp at h ⊢)
        (fun _ ↦ by ext ⟨j, _⟩; cases j <;> simp) (N.no_cross_world_effect false) x S hB⟩
    left_inv := fun C ↦ CounterfactualCausalSpace.ext_toCausalSpace
      (mapCausalSpace_leftInv _ Set.preimage_empty _ Set.preimage_empty (fun _ ↦ by ext s; simp)
        e.symm.measurable e.measurable e.symm_apply_apply e.apply_symm_apply hms hm' hm hms' _)
    right_inv := fun ⟨C₀, _⟩ ↦ by
      dsimp only; congr 1
      exact mapCausalSpace_leftInv _ Set.preimage_empty _ Set.preimage_empty
        (fun _ ↦ by ext p; simp) e.measurable e.symm.measurable e.apply_symm_apply
        e.symm_apply_apply hm hms' hms hm' C₀ }
/-- Equivalence identifying `Fin 2` with `Bool` (`0 ↦ true`, `1 ↦ false`). -/
def finTwoEquivBool : Fin 2 ≃ Bool where
  toFun i := decide (i = 0)
  invFun b := cond b 0 1
  left_inv i := by fin_cases i <;> rfl
  right_inv b := by cases b <;> rfl
@[simp] lemma finTwoEquivBool_zero : finTwoEquivBool 0 = true := rfl
@[simp] lemma finTwoEquivBool_one : finTwoEquivBool 1 = false := rfl
@[simp] lemma finTwoEquivBool_symm_true : finTwoEquivBool.symm true = 0 := rfl
@[simp] lemma finTwoEquivBool_symm_false : finTwoEquivBool.symm false = 1 := rfl
/-- Scoped measurable-space instance on `Fin.cases ΩF (fun _ ↦ ΩCF) i`. -/
@[instance_reducible] scoped instance instMeasurableSpaceFinTwoCases {ΩF ΩCF : Type u}
    [mF : MeasurableSpace ΩF] [mCF : MeasurableSpace ΩCF] :
    ∀ i : Fin 2, MeasurableSpace (Fin.cases (n := 1) ΩF (fun _ ↦ ΩCF) i) :=
  Fin.cases mF (fun _ ↦ mCF)
/-- Measurable equivalence `(∀ i : Fin 2, Fin.cases ΩF (fun _ ↦ ΩCF) i) ≃ᵐ (ΩF × ΩCF)`. -/
def finTwoPiEquivProd (ΩF ΩCF : Type u) [MeasurableSpace ΩF] [MeasurableSpace ΩCF] :
    (∀ i : Fin 2, Fin.cases (n := 1) ΩF (fun _ ↦ ΩCF) i) ≃ᵐ (ΩF × ΩCF) where
  toFun ω := (ω 0, ω 1)
  invFun p := Fin.cases p.1 (fun _ ↦ p.2)
  left_inv ω := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> [exact measurable_fst; exact measurable_snd]
/-- Equivalence between `CounterfactualProbSpace ΩF ΩCF` and $2$-way
`FinNWayCounterfactualProbSpace 2 (Fin.cases ΩF (fun _ ↦ ΩCF))`. -/
noncomputable def finTwoCounterfactualProbSpaceEquiv (ΩF ΩCF : Type u)
    [MeasurableSpace ΩF] [MeasurableSpace ΩCF] :
    CounterfactualProbSpace ΩF ΩCF ≃
      FinNWayCounterfactualProbSpace 2 (Fin.cases ΩF (fun _ ↦ ΩCF)) :=
  let e := finTwoPiEquivProd ΩF ΩCF
  ⟨fun P ↦ ⟨P.obs.map e.symm, inferInstance⟩, fun P ↦ ⟨P.obs.map e, inferInstance⟩,
    fun P ↦ by ext A hA; dsimp only; rw [Measure.map_map e.measurable e.symm.measurable,
      show ⇑e ∘ ⇑e.symm = id from funext e.apply_symm_apply, Measure.map_id],
    fun P ↦ by ext A hA; dsimp only; rw [Measure.map_map e.symm.measurable e.measurable,
      show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]⟩
/-- Two-world coordinate fiber family on `Fin 2` (`0 ↦ EF`, `1 ↦ ECF`). -/
def finTwoWorldFiber {TF TCF : Type u} (EF : TF → Type v) (ECF : TCF → Type v) :
    ∀ i : Fin 2, Fin.cases TF (fun _ ↦ TCF) i → Type v :=
  Fin.cases EF (fun _ ↦ ECF)
/-- Scoped measurable-space instance on `finTwoWorldFiber EF ECF i t`. -/
@[instance_reducible] scoped instance instMeasurableSpaceFinTwoWorldFiber {TF TCF : Type u}
    {EF : TF → Type v} {ECF : TCF → Type v} [mF : ∀ t, MeasurableSpace (EF t)]
    [mCF : ∀ t, MeasurableSpace (ECF t)] :
    ∀ (i : Fin 2) (t : Fin.cases TF (fun _ ↦ TCF) i),
      MeasurableSpace (finTwoWorldFiber EF ECF i t) :=
  Fin.cases mF (fun _ ↦ mCF)
/-- Coordinate equivalence `NWayCoord (Fin.cases TF (fun _ ↦ TCF)) ≃ TF ⊕ TCF`. -/
def finTwoCoordEquiv (TF TCF : Type u) :
    NWayCoord (Fin.cases (n := 1) TF (fun _ ↦ TCF)) ≃ TF ⊕ TCF where
  toFun
    | ⟨⟨0, _⟩, t⟩ => .inl t
    | ⟨⟨_ + 1, _⟩, t⟩ => .inr t
  invFun
    | .inl t => ⟨(0 : Fin 2), t⟩
    | .inr t => ⟨(1 : Fin 2), t⟩
  left_inv := fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
  right_inv := fun s ↦ by cases s <;> rfl
/-- Measurable equivalence between $2$-way `Fin 2` causal configurations and `TF ⊕ TCF`. -/
def finTwoConfigEquiv {TF TCF : Type u} (EF : TF → Type v) (ECF : TCF → Type v)
    [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)] :
    (∀ p : NWayCoord (Fin.cases (n :=
      1) TF (fun _ ↦ TCF)), NWayFiber (finTwoWorldFiber EF ECF) p) ≃ᵐ
      (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) where
  toFun
    | ω, .inl t => ω ⟨(0 : Fin 2), t⟩
    | ω, .inr t => ω ⟨(1 : Fin 2), t⟩
  invFun
    | x, ⟨⟨0, _⟩, t⟩ => x (.inl t)
    | x, ⟨⟨_ + 1, _⟩, t⟩ => x (.inr t)
  left_inv ω := funext fun ⟨i, _⟩ ↦ by fin_cases i <;> rfl
  right_inv x := funext fun s ↦ by cases s <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun s ↦ by
    cases s <;> [exact measurable_pi_apply (⟨(0 : Fin 2), _⟩ : NWayCoord _);
      exact measurable_pi_apply (⟨(1 : Fin 2), _⟩ : NWayCoord _)]
  measurable_invFun := measurable_pi_iff.mpr fun ⟨i, t⟩ ↦ by
    fin_cases i <;> [exact measurable_pi_apply (Sum.inl t : TF ⊕ TCF);
      exact measurable_pi_apply (Sum.inr t : TF ⊕ TCF)]
section FinTwoCyl
variable {TF TCF : Type u} (EF : TF → Type v) (ECF : TCF → Type v)
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
lemma measurable_finTwo_cyl (S : Set (TF ⊕ TCF)) :
    @Measurable _ _ (cylinderEvents (finTwoCoordEquiv TF TCF ⁻¹' S)) (cylinderEvents S)
      (finTwoConfigEquiv EF ECF) := measurable_cylinderEvents_iff.mpr fun s hs ↦ by
  cases s <;> [exact measurable_cylinderEvent_apply (i := (⟨(0 : Fin 2), _⟩ : NWayCoord _)) hs;
    exact measurable_cylinderEvent_apply (i := (⟨(1 : Fin 2), _⟩ : NWayCoord _)) hs]
lemma measurable_finTwo_cyl' (S : Set (NWayCoord (Fin.cases (n := 1) TF (fun _ ↦ TCF)))) :
    @Measurable _ _ (cylinderEvents S) (cylinderEvents ((finTwoCoordEquiv TF TCF).symm ⁻¹' S))
      (finTwoConfigEquiv EF ECF) := measurable_cylinderEvents_iff.mpr fun s hs ↦ by
  cases s <;> [exact measurable_cylinderEvent_apply (i := (⟨(0 : Fin 2), _⟩ : NWayCoord _)) hs;
    exact measurable_cylinderEvent_apply (i := (⟨(1 : Fin 2), _⟩ : NWayCoord _)) hs]
lemma measurable_finTwo_symm_cyl (S : Set (NWayCoord (Fin.cases (n := 1) TF (fun _ ↦ TCF)))) :
    @Measurable _ _ (cylinderEvents ((finTwoCoordEquiv TF TCF).symm ⁻¹' S)) (cylinderEvents S)
      (finTwoConfigEquiv EF ECF).symm := measurable_cylinderEvents_iff.mpr fun ⟨i, t⟩ hp ↦ by
  fin_cases i <;> [exact measurable_cylinderEvent_apply (i := (Sum.inl t : TF ⊕ TCF)) hp;
    exact measurable_cylinderEvent_apply (i := (Sum.inr t : TF ⊕ TCF)) hp]
lemma measurable_finTwo_symm_cyl' (S : Set (TF ⊕ TCF)) :
    @Measurable _ _ (cylinderEvents S) (cylinderEvents (finTwoCoordEquiv TF TCF ⁻¹' S))
      (finTwoConfigEquiv EF ECF).symm := measurable_cylinderEvents_iff.mpr fun ⟨i, t⟩ hp ↦ by
  fin_cases i <;> [exact measurable_cylinderEvent_apply (i := (Sum.inl t : TF ⊕ TCF)) hp;
    exact measurable_cylinderEvent_apply (i := (Sum.inr t : TF ⊕ TCF)) hp]
end FinTwoCyl
lemma finTwoCoordEquiv_symm_preimage_zero_sub (TF TCF : Type u) :
    (finTwoCoordEquiv TF TCF).symm ⁻¹'
        nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 0 ⊆
      factualCoords TF TCF := by
  rintro (t | t) h <;> simp [finTwoCoordEquiv] at h ⊢
lemma finTwoCoordEquiv_symm_preimage_one_sub (TF TCF : Type u) :
    (finTwoCoordEquiv TF TCF).symm ⁻¹'
        nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 1 ⊆
      counterfactualCoords TF TCF := by
  rintro (t | t) h <;> simp [finTwoCoordEquiv] at h ⊢
lemma finTwoCoordEquiv_symm_preimage_inter_zero (TF TCF : Type u)
    (S : Set (NWayCoord (Fin.cases (n := 1) TF (fun _ ↦ TCF)))) :
    ((finTwoCoordEquiv TF TCF).symm ⁻¹' S) ∩ factualCoords TF TCF =
      (finTwoCoordEquiv TF TCF).symm ⁻¹'
        (S ∩ nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 0) := by
  ext (t | t) <;> simp [finTwoCoordEquiv]
lemma finTwoCoordEquiv_symm_preimage_inter_one (TF TCF : Type u)
    (S : Set (NWayCoord (Fin.cases (n := 1) TF (fun _ ↦ TCF)))) :
    ((finTwoCoordEquiv TF TCF).symm ⁻¹' S) ∩ counterfactualCoords TF TCF =
      (finTwoCoordEquiv TF TCF).symm ⁻¹'
        (S ∩ nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 1) := by
  ext (t | t) <;> simp [finTwoCoordEquiv]
lemma finTwoCoordEquiv_preimage_factual_sub (TF TCF : Type u) :
    finTwoCoordEquiv TF TCF ⁻¹' factualCoords TF TCF ⊆
      nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 0 := by
  rintro ⟨j, _⟩ h; fin_cases j <;> simp [finTwoCoordEquiv] at h ⊢
lemma finTwoCoordEquiv_preimage_counterfactual_sub (TF TCF : Type u) :
    finTwoCoordEquiv TF TCF ⁻¹' counterfactualCoords TF TCF ⊆
      nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 1 := by
  rintro ⟨j, _⟩ h; fin_cases j <;> simp [finTwoCoordEquiv] at h ⊢
lemma finTwoCoordEquiv_preimage_inter_factual (TF TCF : Type u) (S : Set (TF ⊕ TCF)) :
    (finTwoCoordEquiv TF TCF ⁻¹' S) ∩
        nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 0 =
      finTwoCoordEquiv TF TCF ⁻¹' (S ∩ factualCoords TF TCF) := by
  ext ⟨j, _⟩
  fin_cases j
  · simp only [Set.mem_inter_iff, Set.mem_preimage, mem_nwayWorldCoords, finTwoCoordEquiv,
      Equiv.coe_fn_mk, mem_factualCoords]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨h, _, rfl⟩, fun ⟨h, _⟩ ↦ ⟨h, rfl⟩⟩
  · simp [finTwoCoordEquiv]
lemma finTwoCoordEquiv_preimage_inter_counterfactual (TF TCF : Type u) (S : Set (TF ⊕ TCF)) :
    (finTwoCoordEquiv TF TCF ⁻¹' S) ∩
        nwayWorldCoords (Fin.cases (n := 1) TF (fun _ ↦ TCF)) 1 =
      finTwoCoordEquiv TF TCF ⁻¹' (S ∩ counterfactualCoords TF TCF) := by
  ext ⟨j, _⟩
  fin_cases j
  · simp [finTwoCoordEquiv]
  · simp only [Set.mem_inter_iff, Set.mem_preimage, mem_nwayWorldCoords, finTwoCoordEquiv,
      Equiv.coe_fn_mk, mem_counterfactualCoords]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨h, _, rfl⟩, fun ⟨h, _⟩ ↦ ⟨h, rfl⟩⟩
/-- Equivalence between `CounterfactualCausalSpace EF ECF` and $2$-way
`FinNWayCounterfactualCausalSpace 2 (finTwoWorldFiber EF ECF)`. -/
noncomputable def finTwoCounterfactualCausalSpaceEquiv {TF TCF : Type u} (EF : TF → Type v)
    (ECF : TCF → Type v) [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)] :
    CounterfactualCausalSpace EF ECF ≃
      FinNWayCounterfactualCausalSpace 2 (finTwoWorldFiber EF ECF) :=
  let e := finTwoConfigEquiv EF ECF
  let hm := measurable_finTwo_cyl EF ECF; let hm' := measurable_finTwo_cyl' EF ECF
  let hms := measurable_finTwo_symm_cyl EF ECF; let hms' := measurable_finTwo_symm_cyl' EF ECF
  { toFun := fun C ↦ ⟨mapCausalSpace ((finTwoCoordEquiv TF TCF).symm ⁻¹' ·) Set.preimage_empty
        e.symm.measurable e.symm_apply_apply hms hm' C.toCausalSpace, fun i ω S {_} hA ↦ by
      fin_cases i
      · exact mapCausalSpace_kernel_inter _ _ e.symm.measurable e.symm_apply_apply hms hm'
          C.toCausalSpace (finTwoCoordEquiv_symm_preimage_zero_sub TF TCF)
          (finTwoCoordEquiv_symm_preimage_inter_zero TF TCF) C.kernel_factual ω S hA
      · exact mapCausalSpace_kernel_inter _ _ e.symm.measurable e.symm_apply_apply hms hm'
          C.toCausalSpace (finTwoCoordEquiv_symm_preimage_one_sub TF TCF)
          (finTwoCoordEquiv_symm_preimage_inter_one TF TCF) C.kernel_counterfactual ω S hA⟩
    invFun := fun N ↦ ⟨mapCausalSpace (finTwoCoordEquiv TF TCF ⁻¹' ·) Set.preimage_empty
        e.measurable e.apply_symm_apply hm hms' N.toCausalSpace,
      fun x S {_} hA ↦ mapCausalSpace_kernel_inter _ _ e.measurable e.apply_symm_apply hm hms'
        N.toCausalSpace (finTwoCoordEquiv_preimage_factual_sub TF TCF)
        (finTwoCoordEquiv_preimage_inter_factual TF TCF) (N.no_cross_world_effect 0) x S hA,
      fun x S {_} hB ↦ mapCausalSpace_kernel_inter _ _ e.measurable e.apply_symm_apply hm hms'
        N.toCausalSpace (finTwoCoordEquiv_preimage_counterfactual_sub TF TCF)
        (finTwoCoordEquiv_preimage_inter_counterfactual TF TCF) (N.no_cross_world_effect 1) x S hB⟩
    left_inv := fun C ↦ CounterfactualCausalSpace.ext_toCausalSpace
      (mapCausalSpace_leftInv _ Set.preimage_empty _ Set.preimage_empty
        (fun S ↦ by ext s; simp)
        e.symm.measurable e.measurable e.symm_apply_apply e.apply_symm_apply hms hm' hm hms' _)
    right_inv := fun ⟨C₀, _⟩ ↦ by
      dsimp only; congr 1
      exact mapCausalSpace_leftInv _ Set.preimage_empty _ Set.preimage_empty
        (fun S ↦ by ext p; simp) e.measurable e.symm.measurable e.apply_symm_apply
        e.symm_apply_apply hm hms' hms hm' C₀ }
end TwoWayBridges

/-! ### 3. Interventions, World Swap, Marginalisation, and Conditional Effects -/
section InterventionsAndOps
variable {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
  [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
namespace CounterfactualCausalSpace
section Interventions
variable (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
  (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
  [@IsProbabilityMeasure _ (cylinderEvents U) Q]
lemma interveneKernel_eq_inter_world (W : Set (TF ⊕ TCF))
    {A : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)} (hAm : MeasurableSet A)
    (hW : ∀ ω S, C.toCausalSpace.kernel S ω A = C.toCausalSpace.kernel (S ∩ W) ω A)
    (ω : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (S : Set (TF ⊕ TCF)) :
    C.toCausalSpace.interveneKernel U Q S ω A =
      C.toCausalSpace.interveneKernel U Q (S ∩ W) ω A := by
  rw [C.toCausalSpace.interveneKernel_apply U Q S ω hAm,
    C.toCausalSpace.interveneKernel_apply U Q (S ∩ W) ω hAm]
  have hset : (S ∪ U) ∩ W = ((S ∩ W) ∪ U) ∩ W := by
    ext s; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  refine lintegral_congr fun ω' ↦ ?_
  rw [hW _ (S ∪ U), hW _ ((S ∩ W) ∪ U), C.toCausalSpace.kernel_eq_of_eq hset _]
  refine congrArg (· A) (C.toCausalSpace.kernel_congr fun s hs ↦ ?_)
  by_cases hsS : s ∈ S
  · rw [patchConfig_of_mem ω ω' hsS, patchConfig_of_mem ω ω' (⟨hsS, hs.2⟩ : s ∈ S ∩ W)]
  · rw [patchConfig_of_notMem ω ω' hsS,
      patchConfig_of_notMem ω ω' (fun h : s ∈ S ∩ W ↦ hsS h.1)]
/-- **Intervention on $\mathscr{H}_U$ via $\mathbb{Q}$** in a counterfactual causal space. -/
noncomputable def intervene : CounterfactualCausalSpace EF ECF :=
  ⟨C.toCausalSpace.intervene U Q,
    fun ω S {_} hA ↦ C.interveneKernel_eq_inter_world U Q _ (cylinderEvents_le_pi _ hA)
      (fun ω' S' ↦ C.kernel_factual ω' S' hA) ω S,
    fun ω S {_} hB ↦ C.interveneKernel_eq_inter_world U Q _ (cylinderEvents_le_pi _ hB)
      (fun ω' S' ↦ C.kernel_counterfactual ω' S' hB) ω S⟩
@[simp, grind =] theorem intervene_toCausalSpace :
    (C.intervene U Q).toCausalSpace = C.toCausalSpace.intervene U Q := rfl
@[simp, grind =] theorem intervene_obs :
    (C.intervene U Q).obs = C.toCausalSpace.interveneObs U Q := rfl
@[simp, grind =] theorem intervene_kernel (S : Set (TF ⊕ TCF)) :
    (C.intervene U Q).kernel S = C.toCausalSpace.interveneKernel U Q S := rfl
end Interventions
end CounterfactualCausalSpace

/-- Intervention causal mechanism `interveneKernel U Q` satisfies all axioms of a counterfactual
causal space (trivial intervention, no cross-world causal effect, interventional determinism). -/
theorem thm_intervention (C : CounterfactualCausalSpace EF ECF) (U : Set (TF ⊕ TCF))
    (Q : @Measure (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (∀ ω, C.toCausalSpace.interveneKernel U Q ∅ ω = C.toCausalSpace.interveneObs U Q) ∧
    (∀ ω S {A}, MeasurableSet[causalFactualSigma EF ECF] A →
      C.toCausalSpace.interveneKernel U Q S ω A =
        C.toCausalSpace.interveneKernel U Q (S ∩ factualCoords TF TCF) ω A) ∧
    (∀ ω S {B}, MeasurableSet[causalCounterfactualSigma EF ECF] B →
      C.toCausalSpace.interveneKernel U Q S ω B =
        C.toCausalSpace.interveneKernel U Q (S ∩ counterfactualCoords TF TCF) ω B) ∧
    (∀ S ω {A B}, MeasurableSet[cylinderEvents S] A → MeasurableSet B →
      C.toCausalSpace.interveneKernel U Q S ω (A ∩ B) =
        A.indicator 1 ω * C.toCausalSpace.interveneKernel U Q S ω B) :=
  ⟨(C.intervene U Q).kernel_empty, (C.intervene U Q).kernel_factual,
   (C.intervene U Q).kernel_counterfactual, (C.intervene U Q).kernel_inter_eq_indicator_mul⟩

/-- Measurable equivalence exchanging factual and counterfactual coordinates on `TF ⊕ TCF`. -/
def swapSumConfigEquiv (EF : TF → Type v) (ECF : TCF → Type v)
    [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)] :
    (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) ≃ᵐ (∀ s : TCF ⊕ TF, Sum.elim ECF EF s) where
  toFun | ω, .inl t => ω (.inr t) | ω, .inr t => ω (.inl t)
  invFun | ω, .inl t => ω (.inr t) | ω, .inr t => ω (.inl t)
  left_inv ω := funext fun s ↦ by cases s <;> rfl
  right_inv ω := funext fun s ↦ by cases s <;> rfl
  measurable_toFun := measurable_pi_iff.mpr fun s ↦ by
    cases s <;> [exact measurable_pi_apply (Sum.inr _ : TF ⊕ TCF);
      exact measurable_pi_apply (Sum.inl _ : TF ⊕ TCF)]
  measurable_invFun := measurable_pi_iff.mpr fun s ↦ by
    cases s <;> [exact measurable_pi_apply (Sum.inr _ : TCF ⊕ TF);
      exact measurable_pi_apply (Sum.inl _ : TCF ⊕ TF)]
lemma measurable_swapSum_cyl {TF : Type u₁} {TCF : Type u₂} (EF : TF → Type v)
    (ECF : TCF → Type v) [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
    (S : Set (TCF ⊕ TF)) : @Measurable _ _ (cylinderEvents (Sum.swap ⁻¹' S)) (cylinderEvents S)
      (swapSumConfigEquiv EF ECF) := measurable_cylinderEvents_iff.mpr fun s hs ↦ by
  cases s <;> [exact measurable_cylinderEvent_apply (i := (Sum.inr _ : TF ⊕ TCF)) hs;
    exact measurable_cylinderEvent_apply (i := (Sum.inl _ : TF ⊕ TCF)) hs]
lemma measurable_swapSum_cyl' {TF : Type u₁} {TCF : Type u₂} (EF : TF → Type v)
    (ECF : TCF → Type v) [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
    (S : Set (TF ⊕ TCF)) : @Measurable _ _ (cylinderEvents S) (cylinderEvents (Sum.swap ⁻¹' S))
      (swapSumConfigEquiv EF ECF) := measurable_cylinderEvents_iff.mpr fun s hs ↦ by
  cases s <;> [exact measurable_cylinderEvent_apply (i := (Sum.inr _ : TF ⊕ TCF)) hs;
    exact measurable_cylinderEvent_apply (i := (Sum.inl _ : TF ⊕ TCF)) hs]

namespace CounterfactualCausalSpace
/-- Auxiliary world-swap map exchanging factual and counterfactual worlds. -/
noncomputable def swapAux {TF : Type u₁} {TCF : Type u₂} {EF : TF → Type v} {ECF : TCF → Type v}
    [∀ t, MeasurableSpace (EF t)] [∀ t, MeasurableSpace (ECF t)]
    (C : CounterfactualCausalSpace EF ECF) : CounterfactualCausalSpace ECF EF :=
  have hinv : ∀ ω, swapSumConfigEquiv EF ECF (swapSumConfigEquiv ECF EF ω) = ω :=
    fun _ ↦ funext fun s ↦ by cases s <;> rfl
  ⟨mapCausalSpace (Sum.swap ⁻¹' ·) Set.preimage_empty (swapSumConfigEquiv EF ECF).measurable hinv
      (measurable_swapSum_cyl EF ECF) (measurable_swapSum_cyl' ECF EF) C.toCausalSpace,
    fun ω S {_} hA ↦ mapCausalSpace_kernel_inter _ _ (swapSumConfigEquiv EF ECF).measurable hinv
      (measurable_swapSum_cyl EF ECF) (measurable_swapSum_cyl' ECF EF) C.toCausalSpace
      (by rintro (t | t) h <;> simp at h ⊢) (fun _ ↦ by ext (t | t) <;> simp)
      C.kernel_counterfactual ω S hA,
    fun ω S {_} hB ↦ mapCausalSpace_kernel_inter _ _ (swapSumConfigEquiv EF ECF).measurable hinv
      (measurable_swapSum_cyl EF ECF) (measurable_swapSum_cyl' ECF EF) C.toCausalSpace
      (by rintro (t | t) h <;> simp at h ⊢) (fun _ ↦ by ext (t | t) <;> simp)
      C.kernel_factual ω S hB⟩
/-- Applying `swapAux` twice recovers the original counterfactual causal space. -/
lemma swapAux_swapAux {T₁ T₂ : Type*} {G₁ : T₁ → Type v} {G₂ : T₂ → Type v}
    [∀ t, MeasurableSpace (G₁ t)] [∀ t, MeasurableSpace (G₂ t)]
    (C : CounterfactualCausalSpace G₁ G₂) : swapAux (swapAux C) = C :=
  ext_toCausalSpace (mapCausalSpace_leftInv _ Set.preimage_empty _ Set.preimage_empty
    (fun _ ↦ by ext s; simp) (swapSumConfigEquiv _ _).measurable
    (swapSumConfigEquiv _ _).measurable (fun _ ↦ funext fun s ↦ by cases s <;> rfl)
    (fun _ ↦ funext fun s ↦ by cases s <;> rfl) (measurable_swapSum_cyl _ _)
    (measurable_swapSum_cyl' _ _) (measurable_swapSum_cyl _ _) (measurable_swapSum_cyl' _ _) _)
/-- World-swap equivalence exchanging the factual and counterfactual worlds. -/
noncomputable def swap : CounterfactualCausalSpace EF ECF ≃ CounterfactualCausalSpace ECF EF :=
  ⟨swapAux, swapAux, swapAux_swapAux, swapAux_swapAux⟩
@[simp] theorem swap_obs (C : CounterfactualCausalSpace EF ECF) :
    (swap C).obs = C.obs.map (swapSumConfigEquiv EF ECF) := rfl
@[simp] theorem swap_kernel_apply (C : CounterfactualCausalSpace EF ECF) (S : Set (TCF ⊕ TF))
    (ω : ∀ s : TCF ⊕ TF, Sum.elim ECF EF s) : (swap C).kernel S ω =
      (C.kernel (Sum.swap ⁻¹' S) (swapSumConfigEquiv ECF EF ω)).map (swapSumConfigEquiv EF ECF) :=
  by change (swapAux C).kernel S ω = _; dsimp only [swapAux]; rw [mapCausalSpace_kernel_apply]

section Marginalisation
variable (RF : Set TF) (RCF : Set TCF)
/-- Restriction map onto coordinate subsets `RF : Set TF` and `RCF : Set TCF`. -/
def marginalRestrict (ω : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s) :
    ∀ u : RF ⊕ RCF, Sum.elim (fun r : RF ↦ EF r.1) (fun r : RCF ↦ ECF r.1) u
  | .inl r => ω (.inl r.1) | .inr r => ω (.inr r.1)
lemma measurable_marginalRestrict :
    Measurable (marginalRestrict (EF := EF) (ECF := ECF) RF RCF) :=
  measurable_pi_iff.mpr fun u ↦ by
    cases u <;> [exact measurable_pi_apply (Sum.inl _ : TF ⊕ TCF);
      exact measurable_pi_apply (Sum.inr _ : TF ⊕ TCF)]
lemma measurable_marginalRestrict_cyl (S : Set (RF ⊕ RCF)) :
    @Measurable _ _ (cylinderEvents (Sum.map Subtype.val Subtype.val '' S)) (cylinderEvents S)
      (marginalRestrict (EF := EF) (ECF := ECF) RF RCF) :=
  measurable_cylinderEvents_iff.mpr fun u hu ↦ by cases u with
    | inl r => exact measurable_cylinderEvent_apply (i := (Sum.inl r.1 : TF ⊕ TCF)) ⟨_, hu, rfl⟩
    | inr r => exact measurable_cylinderEvent_apply (i := (Sum.inr r.1 : TF ⊕ TCF)) ⟨_, hu, rfl⟩
/-- Extension of a restricted configuration on `RF ⊕ RCF` by `ω₀` outside `RF, RCF`. -/
noncomputable def marginalExtend (ω₀ : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s)
    (x : ∀ u : RF ⊕ RCF, Sum.elim (fun r : RF ↦ EF r.1) (fun r : RCF ↦ ECF r.1) u) :
    ∀ s : TF ⊕ TCF, Sum.elim EF ECF s
  | .inl t => by classical exact if ht : t ∈ RF then x (.inl ⟨t, ht⟩) else ω₀ (.inl t)
  | .inr t => by classical exact if ht : t ∈ RCF then x (.inr ⟨t, ht⟩) else ω₀ (.inr t)
lemma measurable_marginalExtend_cyl (ω₀ : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s)
    (S : Set (RF ⊕ RCF)) :
    @Measurable _ _ (cylinderEvents S) (cylinderEvents (Sum.map Subtype.val Subtype.val '' S))
      (marginalExtend RF RCF ω₀) := by
  rw [measurable_cylinderEvents_iff]; rintro _ ⟨u, huS, rfl⟩; cases u with
  | inl r =>
    change @Measurable _ (EF r.1) (cylinderEvents S) _
      (fun a ↦ marginalExtend RF RCF ω₀ a (.inl r.1))
    rw [show (fun a ↦ marginalExtend RF RCF ω₀ a (.inl r.1)) = fun a ↦ a (.inl r) from
      funext fun _ ↦ dite_eq_left r.2]; exact measurable_cylinderEvent_apply huS
  | inr r =>
    change @Measurable _ (ECF r.1) (cylinderEvents S) _
      (fun a ↦ marginalExtend RF RCF ω₀ a (.inr r.1))
    rw [show (fun a ↦ marginalExtend RF RCF ω₀ a (.inr r.1)) = fun a ↦ a (.inr r) from
      funext fun _ ↦ dite_eq_left r.2]; exact measurable_cylinderEvent_apply huS
end Marginalisation
/-- **Coordinate marginalisation** of a counterfactual causal space onto `RF` and `RCF`. -/
noncomputable def marginalize (C : CounterfactualCausalSpace EF ECF) (RF : Set TF)
    (RCF : Set TCF) : CounterfactualCausalSpace (fun r : RF ↦ EF r.1) (fun r : RCF ↦ ECF r.1) :=
  let ω₀ := Classical.choice C.toCausalSpace.nonempty_space
  have hrx : ∀ x, marginalRestrict RF RCF (marginalExtend RF RCF ω₀ x) = x := fun _ ↦
    funext fun u ↦ by
      cases u with | inl r => exact dite_eq_left r.2 | inr r => exact dite_eq_left r.2
  ⟨mapCausalSpace (Sum.map Subtype.val Subtype.val '' ·) (Set.image_empty _)
      (measurable_marginalRestrict RF RCF) hrx (measurable_marginalRestrict_cyl RF RCF)
      (measurable_marginalExtend_cyl RF RCF ω₀) C.toCausalSpace,
    fun x S {_} hA ↦ mapCausalSpace_kernel_inter _ _ (measurable_marginalRestrict RF RCF) hrx
      (measurable_marginalRestrict_cyl RF RCF) (measurable_marginalExtend_cyl RF RCF ω₀)
      C.toCausalSpace (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r.1, rfl⟩)
      (fun _ ↦ by ext (t | t) <;> simp) C.kernel_factual x S hA,
    fun x S {_} hB ↦ mapCausalSpace_kernel_inter _ _ (measurable_marginalRestrict RF RCF) hrx
      (measurable_marginalRestrict_cyl RF RCF) (measurable_marginalExtend_cyl RF RCF ω₀)
      C.toCausalSpace (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact ⟨r.1, rfl⟩)
      (fun _ ↦ by ext (t | t) <;> simp) C.kernel_counterfactual x S hB⟩
@[simp] theorem marginalize_obs (C : CounterfactualCausalSpace EF ECF) (RF : Set TF)
    (RCF : Set TCF) : (C.marginalize RF RCF).obs = C.obs.map (marginalRestrict RF RCF) := rfl
theorem marginalize_kernel_apply (C : CounterfactualCausalSpace EF ECF) (RF : Set TF)
    (RCF : Set TCF) (S : Set (RF ⊕ RCF))
    (x : ∀ u : RF ⊕ RCF, Sum.elim (fun r : RF ↦ EF r.1) (fun r : RCF ↦ ECF r.1) u)
    (ω : ∀ s : TF ⊕ TCF, Sum.elim EF ECF s) (hω : ∀ u ∈ S, marginalRestrict RF RCF ω u = x u) :
    (C.marginalize RF RCF).kernel S x =
      (C.kernel (Sum.map Subtype.val Subtype.val '' S) ω).map (marginalRestrict RF RCF) := by
  dsimp only [marginalize]; rw [mapCausalSpace_kernel_apply]
  refine congrArg (Measure.map _) (C.kernel_congr fun _ ⟨u, huS, h⟩ ↦ ?_); subst h
  cases u with
  | inl r => exact (dite_eq_left r.2).trans (hω (.inl r) huS).symm
  | inr r => exact (dite_eq_left r.2).trans (hω (.inr r) huS).symm
/-- Bridge from restricted configurations on `Sum.inl '' RF ∪ Sum.inr '' RCF` to `RF ⊕ RCF`. -/
def marginalDomBridge (RF : Set TF) (RCF : Set TCF)
    (y : ∀ q : ↥(Sum.inl '' RF ∪ Sum.inr '' RCF), Sum.elim EF ECF q.1) :
    ∀ u : RF ⊕ RCF, Sum.elim (fun r : RF ↦ EF r.1) (fun r : RCF ↦ ECF r.1) u
  | .inl r => y ⟨.inl r.1, Or.inl ⟨r.1, r.2, rfl⟩⟩
  | .inr r => y ⟨.inr r.1, Or.inr ⟨r.1, r.2, rfl⟩⟩
theorem marginalize_obs_eq_causalSpace_marginalize (C : CounterfactualCausalSpace EF ECF)
    (RF : Set TF) (RCF : Set TCF) : (C.marginalize RF RCF).obs =
      (C.toCausalSpace.marginalize (Sum.inl '' RF ∪ Sum.inr '' RCF)).obs.map
        (marginalDomBridge RF RCF) := by
  let D : Set (TF ⊕ TCF) := Sum.inl '' RF ∪ Sum.inr '' RCF
  have hrm : Measurable (D.domRestrict : (∀ s : TF ⊕ TCF, Sum.elim EF ECF s) → _) :=
    (measurable_restrict_cylinderEvents D).mono cylinderEvents_le_pi le_rfl
  have htr : Measurable (marginalDomBridge (EF := EF) (ECF := ECF) RF RCF) :=
    measurable_pi_iff.mpr fun u ↦ by cases u with
      | inl r => exact measurable_pi_apply (⟨.inl r.1, Or.inl ⟨r.1, r.2, rfl⟩⟩ : ↥D)
      | inr r => exact measurable_pi_apply (⟨.inr r.1, Or.inr ⟨r.1, r.2, rfl⟩⟩ : ↥D)
  rw [marginalize_obs, CausalSpace.marginalize_obs, Measure.map_map htr hrm]; rfl
/-- Marginalisation preserves the absence of causal effects (Remark 4.5(iii)): if
`Sum.map Subtype.val Subtype.val '' U` has no causal effect on `marginalRestrict RF RCF ⁻¹' A` in
`C`, then `U` has no causal effect on `A` in `C.marginalize RF RCF`. -/
theorem hasNoCausalEffect_marginalize (C : CounterfactualCausalSpace EF ECF)
    (RF : Set TF) (RCF : Set TCF) (U : Set (RF ⊕ RCF))
    {A : Set (∀ u : RF ⊕ RCF, Sum.elim (fun r : RF ↦ EF r.1) (fun r : RCF ↦ ECF r.1) u)}
    (hA : MeasurableSet A)
    (hno : C.toCausalSpace.HasNoCausalEffect (Sum.map Subtype.val Subtype.val '' U)
      (marginalRestrict RF RCF ⁻¹' A)) :
    (C.marginalize RF RCF).toCausalSpace.HasNoCausalEffect U A := by
  rw [CausalSpace.hasNoCausalEffect_iff] at hno ⊢
  intro S x
  let ω₀ := Classical.choice C.toCausalSpace.nonempty_space
  let ω := marginalExtend RF RCF ω₀ x
  have hω : ∀ (W : Set (RF ⊕ RCF)), ∀ u ∈ W, marginalRestrict RF RCF ω u = x u := by
    intro W u _
    cases u with
    | inl r => exact dite_eq_left r.2
    | inr r => exact dite_eq_left r.2
  have hres := measurable_marginalRestrict (EF := EF) (ECF := ECF) RF RCF
  have himg : Sum.map (Subtype.val : RF → TF) (Subtype.val : RCF → TCF) '' (S \ U) =
      (Sum.map Subtype.val Subtype.val '' S) \ (Sum.map Subtype.val Subtype.val '' U) := by
    refine Set.image_sdiff ?_ S U
    rintro (r₁ | r₁) (r₂ | r₂) h
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj h))
    · exact nomatch h
    · exact nomatch h
    · exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj h))
  change (C.marginalize RF RCF).kernel S x A = (C.marginalize RF RCF).kernel (S \ U) x A
  rw [C.marginalize_kernel_apply RF RCF S x ω (hω S),
    C.marginalize_kernel_apply RF RCF (S \ U) x ω (hω (S \ U)),
    Measure.map_apply hres hA, Measure.map_apply hres hA,
    hno (Sum.map Subtype.val Subtype.val '' S) ω,
    C.kernel_eq_of_eq himg ω]

section CondNoEffect
private lemma hasNoCondCausalEffect_of_hasNoCausalEffectSigma
    {C₀ : CausalSpace (Sum.elim EF ECF)} {U : Set (TF ⊕ TCF)}
    {mW : MeasurableSpace (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)} (hmW : mW ≤ MeasurableSpace.pi)
    (hno : C₀.HasNoCausalEffectSigma U mW) {A G : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
    (hA : MeasurableSet[mW] A) (hG : MeasurableSet[mW] G) : C₀.HasNoCondCausalEffect U A G := by
  have hGm : @MeasurableSet _ MeasurableSpace.pi G := hmW G hG
  rw [CausalSpace.hasNoCondCausalEffect_iff]; intro S ω _ _
  rw [@ProbabilityTheory.cond_apply _ MeasurableSpace.pi _ hGm,
    @ProbabilityTheory.cond_apply _ MeasurableSpace.pi _ hGm,
    CausalSpace.hasNoCausalEffect_iff.mp ((CausalSpace.hasNoCausalEffectSigma_iff.mp hno) hG) S ω,
    CausalSpace.hasNoCausalEffect_iff.mp
      ((CausalSpace.hasNoCausalEffectSigma_iff.mp hno) (hG.inter hA)) S ω]
variable (C : CounterfactualCausalSpace EF ECF) {U : Set (TF ⊕ TCF)}
  {A G : Set (∀ s : TF ⊕ TCF, Sum.elim EF ECF s)}
/-- Any factual coordinate subset `U` has no conditional causal effect on any counterfactual event
`A` conditioned on any counterfactual event `G`. -/
theorem no_cross_world_condCausalEffect_factual_to_counterfactual (hU : U ⊆ factualCoords TF TCF)
    (hA : MeasurableSet[causalCounterfactualSigma EF ECF] A)
    (hG : MeasurableSet[causalCounterfactualSigma EF ECF] G) :
    C.toCausalSpace.HasNoCondCausalEffect U A G :=
  hasNoCondCausalEffect_of_hasNoCausalEffectSigma (causalCounterfactualSigma_le_pi EF ECF)
    (C.hasNoCausalEffectSigma_counterfactual_of_subset_factual hU) hA hG
/-- Any factual coordinate subset `U` cannot have an active conditional causal effect on a
counterfactual event `A` conditioned on a counterfactual event `G`. -/
theorem not_hasActiveCondCausalEffect_factual_to_counterfactual (hU : U ⊆ factualCoords TF TCF)
    (hA : MeasurableSet[causalCounterfactualSigma EF ECF] A)
    (hG : MeasurableSet[causalCounterfactualSigma EF ECF] G) :
    ¬ C.toCausalSpace.HasActiveCondCausalEffect U A G :=
  CausalSpace.HasNoCondCausalEffect.not_hasActiveCondCausalEffect
    (C.no_cross_world_condCausalEffect_factual_to_counterfactual hU hA hG)
/-- Any counterfactual coordinate subset `U` has no conditional causal effect on any factual event
`A` conditioned on any factual event `G`. -/
theorem no_cross_world_condCausalEffect_counterfactual_to_factual
    (hU : U ⊆ counterfactualCoords TF TCF) (hA : MeasurableSet[causalFactualSigma EF ECF] A)
    (hG : MeasurableSet[causalFactualSigma EF ECF] G) :
    C.toCausalSpace.HasNoCondCausalEffect U A G :=
  hasNoCondCausalEffect_of_hasNoCausalEffectSigma (causalFactualSigma_le_pi EF ECF)
    (C.hasNoCausalEffectSigma_factual_of_subset_counterfactual hU) hA hG
/-- Any counterfactual coordinate subset `U` cannot have an active conditional causal effect on a
factual event `A` conditioned on a factual event `G`. -/
theorem not_hasActiveCondCausalEffect_counterfactual_to_factual
    (hU : U ⊆ counterfactualCoords TF TCF) (hA : MeasurableSet[causalFactualSigma EF ECF] A)
    (hG : MeasurableSet[causalFactualSigma EF ECF] G) :
    ¬ C.toCausalSpace.HasActiveCondCausalEffect U A G :=
  CausalSpace.HasNoCondCausalEffect.not_hasActiveCondCausalEffect
    (C.no_cross_world_condCausalEffect_counterfactual_to_factual hU hA hG)
end CondNoEffect
end CounterfactualCausalSpace
end InterventionsAndOps

/-! ### 4. Symmetric Counterfactual Causal Spaces -/
namespace CounterfactualCausalSpace
section Symmetry
variable {T₀ : Type u} {E₀ : T₀ → Type v} [∀ t, MeasurableSpace (E₀ t)]
/-- Symmetry of `obs` and all causal kernels under exchanging the two worlds. -/
def IsSymmetric (C : CounterfactualCausalSpace E₀ E₀) : Prop :=
  (∀ ⦃A B : Set (∀ t : T₀, E₀ t)⦄, MeasurableSet A → MeasurableSet B →
    C.obs (sumPiEquivProdPi E₀ E₀ ⁻¹' (A ×ˢ B)) = C.obs (sumPiEquivProdPi E₀ E₀ ⁻¹' (B ×ˢ A))) ∧
  (∀ ⦃A B : Set (∀ t : T₀, E₀ t)⦄, MeasurableSet A → MeasurableSet B →
    ∀ (S S' : Set T₀) (ω' ω'' : ∀ t : T₀, E₀ t),
      C.kernel (Sum.inl '' S ∪ Sum.inr '' S')
        ((sumPiEquivProdPi E₀ E₀).symm (ω', ω'')) (sumPiEquivProdPi E₀ E₀ ⁻¹' (A ×ˢ B)) =
      C.kernel (Sum.inl '' S' ∪ Sum.inr '' S)
        ((sumPiEquivProdPi E₀ E₀).symm (ω'', ω')) (sumPiEquivProdPi E₀ E₀ ⁻¹' (B ×ˢ A)))
private lemma measure_sumPi_eq_iff (μ₁ μ₂ : Measure (∀ s : T₀ ⊕ T₀, Sum.elim E₀ E₀ s))
    [IsProbabilityMeasure μ₁] :
    μ₁ = μ₂ ↔ ∀ ⦃A B : Set (∀ t : T₀, E₀ t)⦄, MeasurableSet A → MeasurableSet B →
      μ₁ (sumPiEquivProdPi E₀ E₀ ⁻¹' (A ×ˢ B)) = μ₂ (sumPiEquivProdPi E₀ E₀ ⁻¹' (A ×ˢ B)) := by
  let e := sumPiEquivProdPi E₀ E₀
  have hinv : ∀ μ : Measure (∀ s : T₀ ⊕ T₀, Sum.elim E₀ E₀ s), (μ.map e).map e.symm = μ := fun μ ↦
    by rw [Measure.map_map e.symm.measurable e.measurable,
         show ⇑e.symm ∘ ⇑e = id from funext e.symm_apply_apply, Measure.map_id]
  rw [show (μ₁ = μ₂) ↔ μ₁.map e = μ₂.map e from
    ⟨fun h ↦ by rw [h], fun h ↦ by rw [← hinv μ₁, h, hinv μ₂]⟩, Measure.ext_prod_iff]
  refine forall₄_congr fun A B hA hB ↦ ?_
  rw [Measure.map_apply e.measurable (hA.prod hB), Measure.map_apply e.measurable (hA.prod hB)]
/-- `C.IsSymmetric` holds if and only if `swap C = C`. -/
theorem isSymmetric_iff_swap_eq (C : CounterfactualCausalSpace E₀ E₀) :
    C.IsSymmetric ↔ swap C = C := by
  let e := sumPiEquivProdPi E₀ E₀; let sw := swapSumConfigEquiv E₀ E₀
  have hpre : ∀ A B : Set (∀ t : T₀, E₀ t), sw ⁻¹' (e ⁻¹' (A ×ˢ B)) = e ⁻¹' (B ×ˢ A) :=
    fun _ _ ↦ by ext ω; exact and_comm
  rw [CounterfactualCausalSpace.ext_iff]
  refine ⟨fun ⟨hobs, hker⟩ ↦ ⟨?_, funext fun U ↦ Kernel.ext fun ω ↦ ?_⟩,
    fun ⟨hobs, hker⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [measure_sumPi_eq_iff]; intro A B hA hB
    rw [swap_obs, Measure.map_apply sw.measurable (e.measurable (hA.prod hB)), hpre, hobs hB hA]
  · rw [measure_sumPi_eq_iff]; intro A B hA hB
    rw [swap_kernel_apply, Measure.map_apply sw.measurable (e.measurable (hA.prod hB)), hpre]
    let S : Set T₀ := Sum.inl ⁻¹' U; let S' : Set T₀ := Sum.inr ⁻¹' U
    have hU : U = Sum.inl '' S ∪ Sum.inr '' S' := by ext (t | t) <;> simp [S, S']
    have hU' : Sum.swap ⁻¹' U = Sum.inl '' S' ∪ Sum.inr '' S := by ext (t | t) <;> simp [S, S']
    rw [C.kernel_eq_of_eq hU' _, show sw ω = e.symm ((e ω).2, (e ω).1) from
      funext fun s ↦ by cases s <;> rfl, C.kernel_eq_of_eq hU ω]
    conv_rhs => rw [show ω = e.symm ((e ω).1, (e ω).2) from (e.symm_apply_apply ω).symm]
    exact hker hB hA S' S (e ω).2 (e ω).1
  · intro A B hA hB; have h := congrArg (· (e ⁻¹' (B ×ˢ A))) hobs
    rwa [swap_obs, Measure.map_apply sw.measurable (e.measurable (hB.prod hA)), hpre] at h
  · intro A B hA hB S S' ω' ω''
    let U : Set (T₀ ⊕ T₀) := Sum.inl '' S' ∪ Sum.inr '' S
    have hU' : Sum.swap ⁻¹' U = Sum.inl '' S ∪ Sum.inr '' S' := by ext (t | t) <;> simp [U]
    have h := congrArg (fun κ ↦ κ U (e.symm (ω'', ω')) (e ⁻¹' (B ×ˢ A))) hker
    rwa [swap_kernel_apply, Measure.map_apply sw.measurable (e.measurable (hB.prod hA)), hpre,
      C.kernel_eq_of_eq hU' _,
      show sw (e.symm (ω'', ω')) = e.symm (ω', ω'') from funext fun s ↦ by cases s <;> rfl] at h
/-- Marginalising a symmetric counterfactual causal space onto identical coordinate subsets `R` in
both worlds preserves `IsSymmetric`. -/
theorem IsSymmetric.marginalize {C : CounterfactualCausalSpace E₀ E₀} (hC : C.IsSymmetric)
    (R : Set T₀) : (C.marginalize R R).IsSymmetric := by
  have hrm : Measurable (R.domRestrict : (∀ t : T₀, E₀ t) → ∀ r : R, E₀ r.1) :=
    (measurable_restrict_cylinderEvents R).mono cylinderEvents_le_pi le_rfl
  have hres := measurable_marginalRestrict (EF := E₀) (ECF := E₀) R R
  have hpre : ∀ A B : Set (∀ r : R, E₀ r.1), marginalRestrict (EF := E₀) (ECF := E₀) R R ⁻¹'
      (sumPiEquivProdPi (fun r : R ↦ E₀ r.1) (fun r : R ↦ E₀ r.1) ⁻¹' (A ×ˢ B)) =
      sumPiEquivProdPi E₀ E₀ ⁻¹' ((R.domRestrict ⁻¹' A) ×ˢ (R.domRestrict ⁻¹' B)) := fun _ _ ↦ rfl
  refine ⟨fun A B hA hB ↦ ?_, fun A B hA hB S S' x' x'' ↦ ?_⟩
  · rw [marginalize_obs, Measure.map_apply hres ((sumPiEquivProdPi _ _).measurable (hA.prod hB)),
      Measure.map_apply hres ((sumPiEquivProdPi _ _).measurable (hB.prod hA)), hpre, hpre,
      hC.1 (hrm hA) (hrm hB)]
  · obtain ⟨z₀⟩ := C.toCausalSpace.nonempty_space; classical
    let ext0 : (∀ r : R, E₀ r.1) → ∀ t : T₀, E₀ t := fun x t ↦
      if ht : t ∈ R then x ⟨t, ht⟩ else z₀ (.inl t)
    have hagree : ∀ (U₁ U₂ : Set R) (y₁ y₂ : ∀ r : R, E₀ r.1)
        (u : R ⊕ R), u ∈ (Sum.inl '' U₁ ∪ Sum.inr '' U₂ : Set (R ⊕ R)) →
        marginalRestrict R R ((sumPiEquivProdPi E₀ E₀).symm (ext0 y₁, ext0 y₂)) u =
          (sumPiEquivProdPi _ _).symm (y₁, y₂) u := by
      rintro _ _ _ _ (r | r) _ <;> exact dite_eq_left r.2
    have himg : ∀ U₁ U₂ : Set R, Sum.map (Subtype.val : R → T₀) (Subtype.val : R → T₀) ''
        (Sum.inl '' U₁ ∪ Sum.inr '' U₂) =
        Sum.inl '' (Subtype.val '' U₁) ∪ Sum.inr '' (Subtype.val '' U₂) :=
      fun _ _ ↦ by ext (t | t) <;> simp
    rw [C.marginalize_kernel_apply R R _ _ _ (hagree S S' x' x''),
      C.marginalize_kernel_apply R R _ _ _ (hagree S' S x'' x'),
      Measure.map_apply hres ((sumPiEquivProdPi _ _).measurable (hA.prod hB)),
      Measure.map_apply hres ((sumPiEquivProdPi _ _).measurable (hB.prod hA)), hpre, hpre,
      C.kernel_eq_of_eq (himg S S') _, C.kernel_eq_of_eq (himg S' S) _,
      hC.2 (hrm hA) (hrm hB) (Subtype.val '' S) (Subtype.val '' S') (ext0 x') (ext0 x'')]
end Symmetry
end CounterfactualCausalSpace

end Papers.arxiv_2601_00507
