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

public import PaperLib.Statistics.Causal.RecursiveSCM
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2601_00507.CounterfactualProbability

/-!
# Structural Causal Models, Unique Solvability, and Backtracking Counterfactuals

This module formalizes structural causal models (SCMs), sub-model potential responses,
twin-submodel counterfactual laws, abduction–action–prediction, canonical unique solvability of
acyclic SCMs, interoperability with `ProbabilityTheory.RecursiveSCM`, and backtracking SCMs from
Section 6.1 (, lines 9–49, 58–69 of
`Sections/Related.tex`) of Junhyung Park, Fanny Yang, and Thomas
Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `StructuralCausalModel`, `StructuralCausalModel.IsSolution`: measure-theoretic SCM specification
  $(\mathbf{U}, \mathbf{V}, \mathbf{F}, \mathbb{P}^{\mathbf{U}})$ and sub-model solutions.
- `UniquelySolvableSCM`, `UniquelySolvableSCM.response_congr`,
  `UniquelySolvableSCM.obsResponse_eq_response_of_agree`, `UniquelySolvableSCM.obsLaw`,
  `UniquelySolvableSCM.twinResponseLaw`, `UniquelySolvableSCM.abductionActionPrediction`,
  `UniquelySolvableSCM.toObsCounterfactualProbSpace`: uniquely solvable SCMs, interventional
  consistency, observational law, twin-submodel counterfactual law, abduction–action–prediction,
  and pre-intervention world synchronisation.
- `StructuralCausalModel.toUniquelySolvableOfWellFounded`,
  `StructuralCausalModel.ofRecursiveSCM`,
  `StructuralCausalModel.toUniquelySolvableOfRecursiveSCM`: canonical unique solvability of
  acyclic SCMs and interoperability bridges from `ProbabilityTheory.RecursiveSCM`.
- `BacktrackingSCM`, `BacktrackingSCM.toCounterfactualProbSpace`,
  `BacktrackingSCM.eq_toCounterfactualProbSpace_of_prod`,
  `UniquelySolvableSCM.toDiagonalBacktrackingSCM`,
  `UniquelySolvableSCM.toDiagonalBacktrackingSCM_toCounterfactualProbSpace`,
  `UniquelySolvableSCM.toIndepBacktrackingSCM`, `concreteBinarySCM`,
  `concreteIndepBacktrackingSCM_properties`: backtracking SCMs, rectangle uniqueness, diagonal
  backtracking recovery, concrete two-variable binary acyclic SCM, and independent-noise
  backtracking SCM relaxing world synchronisation.

## Source correspondence

Corresponds to `Sections/Related.tex`:
- SCMs, observational law, and sub-model potential responses (lines 22–28):
  `StructuralCausalModel`, `StructuralCausalModel.IsSolution`, `UniquelySolvableSCM`,
  `UniquelySolvableSCM.obsLaw_apply_eq_lintegral`,
  `StructuralCausalModel.toUniquelySolvableOfWellFounded`,
  `StructuralCausalModel.ofRecursiveSCM`,
  `StructuralCausalModel.toUniquelySolvableOfRecursiveSCM`, `concreteBinarySCM`.
- Counterfactual joint responses and abduction–action–prediction (lines 30–41):
  `UniquelySolvableSCM.twinResponseLaw_prod`, `UniquelySolvableSCM.obsSubsigma`,
  `UniquelySolvableSCM.abductionActionPrediction_eq_condExp`,
  `UniquelySolvableSCM.setIntegral_abductionActionPrediction`.
- Pre-intervention synchronisation and backtracking SCMs (lines 45–49, 58–69):
  `UniquelySolvableSCM.toObsCounterfactualProbSpace_worldsSynchronised`, `BacktrackingSCM`,
  `BacktrackingSCM.toCounterfactualProbSpace_obs_prod`,
  `BacktrackingSCM.eq_toCounterfactualProbSpace_of_prod`,
  `UniquelySolvableSCM.toDiagonalBacktrackingSCM`,
  `UniquelySolvableSCM.toDiagonalBacktrackingSCM_toCounterfactualProbSpace`,
  `concreteIndepBacktrackingSCM_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private lemma map_prod_eq_lintegral_indicator_mul {α β γ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α)
    {f : α → β} {g : α → γ} (hf : Measurable f) (hg : Measurable g)
    {A : Set β} {B : Set γ} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (μ.map (fun x ↦ (f x, g x))) (A ×ˢ B) =
      ∫⁻ x, A.indicator (1 : β → ℝ≥0∞) (f x) * B.indicator (1 : γ → ℝ≥0∞) (g x) ∂μ := by
  have hfg : Measurable (fun x ↦ (f x, g x)) := hf.prodMk hg
  rw [Measure.map_apply hfg (hA.prod hB), ← lintegral_indicator_one (hfg (hA.prod hB))]
  exact lintegral_congr fun x ↦ by
    by_cases hxA : f x ∈ A <;> by_cases hxB : g x ∈ B <;> simp [hxA, hxB]

/-! ### 1. Structural Causal Models and Sub-Model Solutions -/

/-- A probabilistic **structural causal model** $(\mathbf{U}, \mathbf{V}, \mathbf{F},
\mathbb{P}^{\mathbf{U}})$ over exogenous spaces `U` and endogenous spaces `V`. -/
structure StructuralCausalModel {ιU ιV : Type*} (U : ιU → Type*) (V : ιV → Type*)
    [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)] where
  /-- Endogenous parent set $\mathbf{PA}_i \subseteq \mathbf{V} \setminus \{V_i\}$ of `i`. -/
  pa : ιV → Set ιV
  /-- Self-loops of length `1` are excluded ($i \notin \mathbf{PA}_i$). -/
  irrefl_pa : ∀ i, i ∉ pa i
  /-- Exogenous input set $\mathbf{U}_i \subseteq \mathbf{U}$ entering structural equation `i`. -/
  exoIn : ιV → Set ιU
  /-- Structural equation assigning endogenous variable `i` from parents and exogenous inputs. -/
  structEq : ∀ i : ιV, (∀ j : pa i, V j.1) → (∀ k : exoIn i, U k.1) → V i
  /-- Joint measurability of each structural equation $f_i$. -/
  measurable_structEq : ∀ i : ιV,
    Measurable (fun p : (∀ j : pa i, V j.1) × (∀ k : exoIn i, U k.1) ↦ structEq i p.1 p.2)
  /-- Exogenous noise probability measure $\mathbb{P}^{\mathbf{U}}$ on `∀ k, U k`. -/
  exoMeasure : Measure (∀ k, U k)
  /-- `exoMeasure` is a probability measure. -/
  isProbabilityMeasure_exoMeasure : IsProbabilityMeasure exoMeasure := by infer_instance

namespace StructuralCausalModel
variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

instance instIsProbabilityMeasureExoMeasure (M : StructuralCausalModel U V) :
    IsProbabilityMeasure M.exoMeasure := M.isProbabilityMeasure_exoMeasure

/-- `M.IsSolution S x u v` states that `v` solves the sub-model on `S` under noise `u`. -/
def IsSolution (M : StructuralCausalModel U V) (S : Set ιV) (x : ∀ i, V i) (u : ∀ k, U k)
    (v : ∀ i, V i) : Prop :=
  (∀ i ∈ S, v i = x i) ∧
    (∀ i ∉ S, v i = M.structEq i ((M.pa i).domRestrict v) ((M.exoIn i).domRestrict u))

@[simp] theorem isSolution_iff (M : StructuralCausalModel U V) (S : Set ιV) (x : ∀ i, V i)
    (u : ∀ k, U k) (v : ∀ i, V i) : M.IsSolution S x u v ↔ (∀ i ∈ S, v i = x i) ∧
      (∀ i ∉ S, v i = M.structEq i ((M.pa i).domRestrict v) ((M.exoIn i).domRestrict u)) :=
  Iff.rfl

/-- `IsSolution S x u v` depends on `x` only through its coordinates in `S`. -/
theorem isSolution_congr (M : StructuralCausalModel U V) {S : Set ιV} {x₁ x₂ : ∀ i, V i}
    (hx : ∀ i ∈ S, x₁ i = x₂ i) (u : ∀ k, U k) (v : ∀ i, V i) :
    M.IsSolution S x₁ u v ↔ M.IsSolution S x₂ u v :=
  and_congr_left' ⟨fun h i hi ↦ (h i hi).trans (hx i hi),
    fun h i hi ↦ (h i hi).trans (hx i hi).symm⟩

/-- For `S = ∅`, `IsSolution ∅ x u v` is independent of `x`. -/
theorem isSolution_empty_iff (M : StructuralCausalModel U V) (x : ∀ i, V i) (u : ∀ k, U k)
    (v : ∀ i, V i) : M.IsSolution ∅ x u v ↔
      ∀ i, v i = M.structEq i ((M.pa i).domRestrict v) ((M.exoIn i).domRestrict u) := by simp

end StructuralCausalModel

/-! ### 2. Uniquely Solvable SCMs, Potential Responses, and Abduction–Action–Prediction -/

/-- A **uniquely solvable structural causal model** equipping a `StructuralCausalModel` with
unique, measurable endogenous solution maps pre-intervention (`obsResponse`) and under every hard
intervention `do(S = x)` (`response S x`). -/
structure UniquelySolvableSCM {ιU ιV : Type*} (U : ιU → Type*) (V : ιV → Type*)
    [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)] extends
    StructuralCausalModel U V where
  /-- Pre-intervention observational endogenous solution $\mathbf{V}(\boldsymbol{u})$. -/
  obsResponse : (∀ k, U k) → ∀ i, V i
  /-- `obsResponse u` solves the un-intervened structural equations (`S = ∅`). -/
  isSolution_obsResponse : ∀ (x : ∀ i, V i) (u : ∀ k, U k),
    toStructuralCausalModel.IsSolution ∅ x u (obsResponse u)
  /-- Measurability of `obsResponse`. -/
  measurable_obsResponse : Measurable obsResponse
  /-- Potential response map $\mathbf{V}_{\mathbf{X} = \boldsymbol{x}}(\boldsymbol{u})$ of the
  intervened sub-model $\mathcal{M}_{\mathbf{X} = \boldsymbol{x}}$. -/
  response : ∀ _ : Set ιV, (∀ i, V i) → (∀ k, U k) → ∀ i, V i
  /-- `response S x u` solves the sub-model on `S`. -/
  isSolution_response : ∀ S x u, toStructuralCausalModel.IsSolution S x u (response S x u)
  /-- Every solution of the sub-model on `S` equals `response S x u`. -/
  response_unique : ∀ S x u v, toStructuralCausalModel.IsSolution S x u v → v = response S x u
  /-- Joint measurability of `(x, u) ↦ response S x u` with respect to
  `(cylinderEvents S).prod MeasurableSpace.pi`. -/
  measurable_response : ∀ S : Set ιV,
    @Measurable ((∀ i, V i) × (∀ k, U k)) (∀ i, V i)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi (fun p ↦ response S p.1 p.2)

namespace UniquelySolvableSCM
variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

/-- For any fixed intervention value `x`, `u ↦ M.response S x u` is measurable. -/
theorem measurable_response_noise (M : UniquelySolvableSCM U V) (S : Set ιV) (x : ∀ i, V i) :
    Measurable (M.response S x) := by
  have hconst : @Measurable (∀ k, U k) (∀ i, V i) MeasurableSpace.pi (cylinderEvents S)
      (fun _ ↦ x) := @measurable_const _ _ (cylinderEvents S) MeasurableSpace.pi x
  exact (M.measurable_response S).comp (hconst.prodMk measurable_id)

/-- Under the empty intervention `S = ∅`, `M.response ∅ x u` agrees with `M.obsResponse u`. -/
theorem response_empty_eq_obsResponse (M : UniquelySolvableSCM U V) (x : ∀ i, V i)
    (u : ∀ k, U k) : M.response ∅ x u = M.obsResponse u :=
  (M.response_unique ∅ x u (M.obsResponse u) (M.isSolution_obsResponse x u)).symm

@[simp] theorem response_empty (M : UniquelySolvableSCM U V) (x : ∀ i, V i) :
    M.response ∅ x = M.obsResponse := funext (M.response_empty_eq_obsResponse x)

/-- Every coordinate of `M.obsResponse u` satisfies its structural equation. -/
theorem obsResponse_apply (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (i : ιV) :
    M.obsResponse u i =
      M.structEq i ((M.pa i).domRestrict (M.obsResponse u)) ((M.exoIn i).domRestrict u) :=
  (M.isSolution_obsResponse (M.obsResponse u) u).2 i (Set.notMem_empty i)

/-- Coordinate invariance: `M.response S x u` depends on `x` only through coordinates in `S`. -/
theorem response_congr (M : UniquelySolvableSCM U V) {S : Set ιV} {x₁ x₂ : ∀ i, V i}
    (hx : ∀ i ∈ S, x₁ i = x₂ i) (u : ∀ k, U k) : M.response S x₁ u = M.response S x₂ u :=
  M.response_unique S x₂ u (M.response S x₁ u)
    ((M.isSolution_congr hx u _).mp (M.isSolution_response S x₁ u))

/-- On an intervened coordinate `i ∈ S`, `M.response S x u i = x i`. -/
theorem response_apply_of_mem (M : UniquelySolvableSCM U V) {S : Set ιV} {i : ιV} (hi : i ∈ S)
    (x : ∀ i, V i) (u : ∀ k, U k) : M.response S x u i = x i :=
  (M.isSolution_response S x u).1 i hi

/-- Outside `S`, `M.response S x u i` satisfies the `i`-th structural equation. -/
theorem response_apply_of_notMem (M : UniquelySolvableSCM U V) {S : Set ιV} {i : ιV}
    (hi : i ∉ S) (x : ∀ i, V i) (u : ∀ k, U k) : M.response S x u i =
      M.structEq i ((M.pa i).domRestrict (M.response S x u)) ((M.exoIn i).domRestrict u) :=
  (M.isSolution_response S x u).2 i hi

/-- Interventional consistency: if `M.obsResponse u` already matches `x` on `S`, then intervening
with `do(S = x)` leaves all endogenous variables unchanged under noise `u`. -/
theorem obsResponse_eq_response_of_agree (M : UniquelySolvableSCM U V) {S : Set ιV}
    {x : ∀ i, V i} {u : ∀ k, U k} (h : ∀ i ∈ S, M.obsResponse u i = x i) :
    M.response S x u = M.obsResponse u :=
  (M.response_unique S x u (M.obsResponse u) ⟨h, fun i _ ↦ M.obsResponse_apply u i⟩).symm

/-- Potential response $\mathbf{Y}_{\mathbf{X} = \boldsymbol{x}}(\boldsymbol{u}) \in
\Omega_{\mathbf{Y}}$ of a subset `Y` of endogenous variables to `do(X = x)`. -/
def submodelResponse (M : UniquelySolvableSCM U V) (Y X : Set ιV) (x : ∀ i, V i) (u : ∀ k, U k) :
    ∀ i : Y, V i.1 := Y.domRestrict (M.response X x u)

/-- `M.submodelResponse Y X x` is measurable from exogenous noise to `∀ i : Y, V i.1`. -/
theorem measurable_submodelResponse (M : UniquelySolvableSCM U V) (Y X : Set ιV) (x : ∀ i, V i) :
    Measurable (M.submodelResponse Y X x) :=
  measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp (M.measurable_response_noise X x)

/-- Observational endogenous law $\mathbb{P} = \mathbb{P}^{\mathbf{U}} \circ \mathbf{V}^{-1}$. -/
noncomputable def obsLaw (M : UniquelySolvableSCM U V) : Measure (∀ i, V i) :=
  M.exoMeasure.map M.obsResponse

instance instIsProbabilityMeasureObsLaw (M : UniquelySolvableSCM U V) :
    IsProbabilityMeasure M.obsLaw :=
  ⟨by rw [obsLaw, Measure.map_apply M.measurable_obsResponse .univ, Set.preimage_univ,
    measure_univ]⟩

/-- Pushforward indicator-integral formula for the observational endogenous distribution. -/
theorem obsLaw_apply_eq_lintegral (M : UniquelySolvableSCM U V) {A : Set (∀ i, V i)}
    (hA : MeasurableSet A) :
    M.obsLaw A = ∫⁻ u, A.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse u) ∂M.exoMeasure := by
  rw [obsLaw, Measure.map_apply M.measurable_obsResponse hA,
    ← lintegral_indicator_one (M.measurable_obsResponse hA)]; rfl

/-- Joint counterfactual law of potential responses $(\mathbf{Y}^*_{\mathbf{X}^* =
\boldsymbol{x}^*}, \mathbf{Z}_{\mathbf{W} = \boldsymbol{w}})$ sharing exogenous noise. -/
noncomputable def twinResponseLaw (M : UniquelySolvableSCM U V) (Y_star X_star : Set ιV)
    (x_star : ∀ i, V i) (Z W : Set ιV) (w : ∀ i, V i) :
    Measure ((∀ i : Y_star, V i.1) × (∀ i : Z, V i.1)) :=
  M.exoMeasure.map (fun u ↦ (M.submodelResponse Y_star X_star x_star u,
    M.submodelResponse Z W w u))

instance instIsProbabilityMeasureTwinResponseLaw (M : UniquelySolvableSCM U V)
    (Y_star X_star : Set ιV) (x_star : ∀ i, V i) (Z W : Set ιV) (w : ∀ i, V i) :
    IsProbabilityMeasure (M.twinResponseLaw Y_star X_star x_star Z W w) := ⟨by
  have hm : Measurable (fun u ↦ (M.submodelResponse Y_star X_star x_star u,
      M.submodelResponse Z W w u)) :=
    (M.measurable_submodelResponse Y_star X_star x_star).prodMk
      (M.measurable_submodelResponse Z W w)
  rw [twinResponseLaw, Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩

/-- Twin-submodel counterfactual joint probability formula on measurable rectangles `A ×ˢ B`. -/
theorem twinResponseLaw_prod (M : UniquelySolvableSCM U V) (Y_star X_star : Set ιV)
    (x_star : ∀ i, V i) (Z W : Set ιV) (w : ∀ i, V i)
    {A : Set (∀ i : Y_star, V i.1)} {B : Set (∀ i : Z, V i.1)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    M.twinResponseLaw Y_star X_star x_star Z W w (A ×ˢ B) =
      ∫⁻ u, A.indicator (1 : (∀ i : Y_star, V i.1) → ℝ≥0∞)
          (M.submodelResponse Y_star X_star x_star u) *
        B.indicator (1 : (∀ i : Z, V i.1) → ℝ≥0∞)
          (M.submodelResponse Z W w u) ∂M.exoMeasure :=
  map_prod_eq_lintegral_indicator_mul M.exoMeasure
    (M.measurable_submodelResponse Y_star X_star x_star) (M.measurable_submodelResponse Z W w)
    hA hB

/-- Sub-$\sigma$-algebra $\sigma\mathbf{Z}$ on exogenous noise generated by observing endogenous
subset `Z`. -/
@[instance_reducible]
def obsSubsigma (M : UniquelySolvableSCM U V) (Z : Set ιV) : MeasurableSpace (∀ k, U k) :=
  MeasurableSpace.comap (fun u ↦ Z.domRestrict (M.obsResponse u)) MeasurableSpace.pi

/-- `M.obsSubsigma Z` is a sub-$\sigma$-algebra of `MeasurableSpace.pi`. -/
theorem obsSubsigma_le (M : UniquelySolvableSCM U V) (Z : Set ιV) :
    M.obsSubsigma Z ≤ MeasurableSpace.pi :=
  (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp M.measurable_obsResponse).comap_le

/-- **Abduction–action–prediction** conditional probability $\mathbb{P}_{\sigma\mathbf{Z}}
(\mathbf{Y}^*_{\mathbf{X}^* = \boldsymbol{x}^*} \in A)$ given $\sigma\mathbf{Z}$. -/
noncomputable def abductionActionPrediction (M : UniquelySolvableSCM U V)
    (Z Y_star X_star : Set ιV) (x_star : ∀ i, V i) (A : Set (∀ i : Y_star, V i.1)) :
    (∀ k, U k) → ℝ :=
  condProbSigma (M.obsSubsigma Z) M.exoMeasure {u | M.submodelResponse Y_star X_star x_star u ∈ A}

/-- Conditional expectation representation of `M.abductionActionPrediction`. -/
theorem abductionActionPrediction_eq_condExp (M : UniquelySolvableSCM U V)
    (Z Y_star X_star : Set ιV) (x_star : ∀ i, V i) (A : Set (∀ i : Y_star, V i.1)) :
    M.abductionActionPrediction Z Y_star X_star x_star A =
      M.exoMeasure[(fun u ↦ A.indicator (fun _ ↦ (1 : ℝ))
        (M.submodelResponse Y_star X_star x_star u)) | M.obsSubsigma Z] := by
  rw [abductionActionPrediction, condProbSigma_def]; rfl

/-- `M.abductionActionPrediction` is measurable with respect to `M.obsSubsigma Z`. -/
theorem measurable_abductionActionPrediction (M : UniquelySolvableSCM U V)
    (Z Y_star X_star : Set ιV) (x_star : ∀ i, V i) (A : Set (∀ i : Y_star, V i.1)) :
    Measurable[M.obsSubsigma Z] (M.abductionActionPrediction Z Y_star X_star x_star A) :=
  measurable_condProbSigma _ _ _

/-- Set-integral identity for abduction–action–prediction over `M.obsSubsigma Z` events. -/
theorem setIntegral_abductionActionPrediction (M : UniquelySolvableSCM U V)
    (Z Y_star X_star : Set ιV) (x_star : ∀ i, V i)
    {A : Set (∀ i : Y_star, V i.1)} (hA : MeasurableSet A)
    {B : Set (∀ k, U k)} (hB : MeasurableSet[M.obsSubsigma Z] B) :
    ∫ u in B, M.abductionActionPrediction Z Y_star X_star x_star A u ∂M.exoMeasure =
      M.exoMeasure.real ({u | M.submodelResponse Y_star X_star x_star u ∈ A} ∩ B) := by
  have hAm : MeasurableSet {u | M.submodelResponse Y_star X_star x_star u ∈ A} :=
    M.measurable_submodelResponse Y_star X_star x_star hA
  rw [measureReal_inter_eq_setIntegral_condProbSigma M.exoMeasure (M.obsSubsigma_le Z) hAm hB,
    ← integral_indicator (M.obsSubsigma_le Z B hB)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ B <;> simp [abductionActionPrediction, hu]

/-- Pre-intervention two-world `CounterfactualProbSpace` induced by a standard SCM sharing
exogenous noise across worlds. -/
noncomputable def toObsCounterfactualProbSpace (M : UniquelySolvableSCM U V) :
    CounterfactualProbSpace (∀ i, V i) (∀ i, V i) where
  obs := M.exoMeasure.map (fun u ↦ (M.obsResponse u, M.obsResponse u))
  isProbabilityMeasure_obs := ⟨by
    have hm : Measurable (fun u ↦ (M.obsResponse u, M.obsResponse u)) :=
      M.measurable_obsResponse.prodMk M.measurable_obsResponse
    rw [Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩

/-- Pre-intervention rectangle integral formula for `M.toObsCounterfactualProbSpace`. -/
theorem toObsCounterfactualProbSpace_obs_prod (M : UniquelySolvableSCM U V)
    {A B : Set (∀ i, V i)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    M.toObsCounterfactualProbSpace.obs (A ×ˢ B) =
      ∫⁻ u, A.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse u) *
        B.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse u) ∂M.exoMeasure :=
  map_prod_eq_lintegral_indicator_mul M.exoMeasure M.measurable_obsResponse
    M.measurable_obsResponse hA hB

/-- Standard SCMs force the pre-intervention worlds to be synchronised and symmetric. -/
theorem toObsCounterfactualProbSpace_worldsSynchronised (M : UniquelySolvableSCM U V) :
    M.toObsCounterfactualProbSpace.WorldsSynchronised ∧
      M.toObsCounterfactualProbSpace.IsSymmetric := by
  have hm : Measurable (fun u ↦ (M.obsResponse u, M.obsResponse u)) :=
    M.measurable_obsResponse.prodMk M.measurable_obsResponse
  refine ⟨?_, (M.toObsCounterfactualProbSpace.isSymmetric_iff).mpr fun A B hA hB ↦ ?_⟩
  · rw [CounterfactualProbSpace.worldsSynchronised_iff, sigmaSynchronised_iff]
    refine ⟨sigmaDeterminedBy_iff.mpr fun E hE ↦ ?_, sigmaDeterminedBy_iff.mpr fun F hF ↦ ?_⟩
    · obtain ⟨A, hA, rfl⟩ := measurableSet_factualSigma_iff.mp hE
      refine ⟨Set.univ ×ˢ A, measurableSet_counterfactualSigma_iff.mpr ⟨A, hA, rfl⟩, ?_⟩
      rw [almostSureEq_iff]; dsimp only [toObsCounterfactualProbSpace]
      rw [Measure.map_apply hm ((hA.prod .univ).symmDiff (MeasurableSet.univ.prod hA))]
      suffices h0 : (fun u ↦ (M.obsResponse u, M.obsResponse u)) ⁻¹'
          symmDiff (A ×ˢ Set.univ) (Set.univ ×ˢ A) = ∅ by rw [h0, measure_empty]
      ext u; simp [Set.mem_symmDiff]
    · obtain ⟨B, hB, rfl⟩ := measurableSet_counterfactualSigma_iff.mp hF
      refine ⟨B ×ˢ Set.univ, measurableSet_factualSigma_iff.mpr ⟨B, hB, rfl⟩, ?_⟩
      rw [almostSureEq_iff]; dsimp only [toObsCounterfactualProbSpace]
      rw [Measure.map_apply hm ((MeasurableSet.univ.prod hB).symmDiff (hB.prod .univ))]
      suffices h0 : (fun u ↦ (M.obsResponse u, M.obsResponse u)) ⁻¹'
          symmDiff (Set.univ ×ˢ B) (B ×ˢ Set.univ) = ∅ by rw [h0, measure_empty]
      ext u; simp [Set.mem_symmDiff]
  · rw [M.toObsCounterfactualProbSpace_obs_prod hA hB,
      M.toObsCounterfactualProbSpace_obs_prod hB hA]
    exact lintegral_congr fun u ↦ mul_comm _ _

end UniquelySolvableSCM

/-! ### 3. Canonical Unique Solvability of Acyclic (Recursive) SCMs -/

namespace StructuralCausalModel
variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

/-- Recursive pre-intervention endogenous evaluation along a well-founded parent relation. -/
noncomputable def acyclicObsResp (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (u : ∀ k, U k) (i : ιV) : V i :=
  hwf.fix (fun i rec ↦ M.structEq i (fun j ↦ rec j.1 j.2) ((M.exoIn i).domRestrict u)) i

/-- Recursive intervened potential response along a well-founded parent relation. -/
noncomputable def acyclicResp (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (S : Set ιV) (x : ∀ i, V i) (u : ∀ k, U k)
    (i : ιV) : V i :=
  hwf.fix (fun i rec ↦ by
    classical
    exact if i ∈ S then x i else M.structEq i (fun j ↦ rec j.1 j.2) ((M.exoIn i).domRestrict u)) i

theorem acyclicObsResp_eq (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (u : ∀ k, U k) (i : ιV) :
    M.acyclicObsResp hwf u i = M.structEq i ((M.pa i).domRestrict (M.acyclicObsResp hwf u))
      ((M.exoIn i).domRestrict u) := by rw [acyclicObsResp, hwf.fix_eq]; rfl

theorem acyclicResp_of_mem (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) {S : Set ιV} (x : ∀ i, V i) (u : ∀ k, U k)
    {i : ιV} (hi : i ∈ S) : M.acyclicResp hwf S x u i = x i := by
  rw [acyclicResp, hwf.fix_eq]; simp [hi]

theorem acyclicResp_of_notMem (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) {S : Set ιV} (x : ∀ i, V i) (u : ∀ k, U k)
    {i : ιV} (hi : i ∉ S) : M.acyclicResp hwf S x u i =
      M.structEq i ((M.pa i).domRestrict (M.acyclicResp hwf S x u))
        ((M.exoIn i).domRestrict u) := by rw [acyclicResp, hwf.fix_eq]; simp [hi]; rfl

theorem isSolution_acyclicObsResp (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (x : ∀ i, V i) (u : ∀ k, U k) :
    M.IsSolution ∅ x u (M.acyclicObsResp hwf u) :=
  ⟨fun _ h ↦ False.elim h, fun i _ ↦ M.acyclicObsResp_eq hwf u i⟩

theorem isSolution_acyclicResp (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (S : Set ιV) (x : ∀ i, V i) (u : ∀ k, U k) :
    M.IsSolution S x u (M.acyclicResp hwf S x u) :=
  ⟨fun _ hi ↦ M.acyclicResp_of_mem hwf x u hi, fun _ hi ↦ M.acyclicResp_of_notMem hwf x u hi⟩

theorem acyclicResp_unique (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (S : Set ιV) (x : ∀ i, V i) (u : ∀ k, U k)
    (v : ∀ i, V i) (hv : M.IsSolution S x u v) : v = M.acyclicResp hwf S x u := by
  funext i; refine hwf.induction (C := fun i ↦ v i = M.acyclicResp hwf S x u i) i fun i ih ↦ ?_
  by_cases hi : i ∈ S
  · rw [hv.1 i hi, M.acyclicResp_of_mem hwf x u hi]
  · rw [hv.2 i hi, M.acyclicResp_of_notMem hwf x u hi,
      show (M.pa i).domRestrict v = (M.pa i).domRestrict (M.acyclicResp hwf S x u) from
        funext fun j ↦ ih j.1 j.2]

theorem measurable_acyclicObsResp (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) : Measurable (M.acyclicObsResp hwf) := by
  refine measurable_pi_iff.mpr fun i ↦
    hwf.induction (C := fun i ↦ Measurable fun u ↦ M.acyclicObsResp hwf u i) i fun i ih ↦ ?_
  rw [show (fun u ↦ M.acyclicObsResp hwf u i) = fun u ↦
      M.structEq i ((M.pa i).domRestrict (M.acyclicObsResp hwf u))
        ((M.exoIn i).domRestrict u) from funext fun u ↦ M.acyclicObsResp_eq hwf u i]
  exact (M.measurable_structEq i).comp ((measurable_pi_iff.mpr fun j ↦ ih j.1 j.2).prodMk
    (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1))

theorem measurable_acyclicResp (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) (S : Set ιV) :
    @Measurable ((∀ i, V i) × (∀ k, U k)) (∀ i, V i)
      ((cylinderEvents S).prod MeasurableSpace.pi) MeasurableSpace.pi
      (fun p ↦ M.acyclicResp hwf S p.1 p.2) := by
  let mProd : MeasurableSpace ((∀ i, V i) × (∀ k, U k)) :=
    (cylinderEvents S).prod MeasurableSpace.pi
  have hdom : @Measurable (∀ i, V i) (∀ i : S, V i.1) (cylinderEvents S) MeasurableSpace.pi
      S.domRestrict := by
    rw [ProbabilityTheory.cylinderEvents_eq_comap_domRestrict]
    exact measurable_iff_comap_le.mpr le_rfl
  have hfst := @measurable_fst (∀ i, V i) (∀ k, U k) (cylinderEvents S) MeasurableSpace.pi
  have hsnd := @measurable_snd (∀ i, V i) (∀ k, U k) (cylinderEvents S) MeasurableSpace.pi
  refine (@measurable_pi_iff _ _ _ mProd _).mpr fun i ↦
    hwf.induction (C := fun i ↦ @Measurable _ _ mProd _ (fun p ↦ M.acyclicResp hwf S p.1 p.2 i))
      i fun i ih ↦ ?_
  by_cases hi : i ∈ S
  · rw [show (fun p : (∀ i, V i) × (∀ k, U k) ↦ M.acyclicResp hwf S p.1 p.2 i) =
        (fun y : (∀ j : S, V j.1) ↦ y ⟨i, hi⟩) ∘ S.domRestrict ∘ Prod.fst from
        funext fun p ↦ M.acyclicResp_of_mem hwf p.1 p.2 hi]
    exact (measurable_pi_apply ⟨i, hi⟩).comp (hdom.comp hfst)
  · rw [show (fun p : (∀ i, V i) × (∀ k, U k) ↦ M.acyclicResp hwf S p.1 p.2 i) =
        fun p ↦ M.structEq i ((M.pa i).domRestrict (M.acyclicResp hwf S p.1 p.2))
          ((M.exoIn i).domRestrict p.2) from
        funext fun p ↦ M.acyclicResp_of_notMem hwf p.1 p.2 hi]
    exact (M.measurable_structEq i).comp
      (((@measurable_pi_iff _ _ _ mProd _).mpr fun j ↦ ih j.1 j.2).prodMk
        ((@measurable_pi_iff _ _ _ mProd _).mpr fun k ↦ (measurable_pi_apply k.1).comp hsnd))

/-- Every acyclic `StructuralCausalModel` canonically extends to a `UniquelySolvableSCM`. -/
noncomputable def toUniquelySolvableOfWellFounded (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) : UniquelySolvableSCM U V where
  toStructuralCausalModel := M
  obsResponse := M.acyclicObsResp hwf
  isSolution_obsResponse := M.isSolution_acyclicObsResp hwf
  measurable_obsResponse := M.measurable_acyclicObsResp hwf
  response := M.acyclicResp hwf
  isSolution_response := M.isSolution_acyclicResp hwf
  response_unique := M.acyclicResp_unique hwf
  measurable_response := M.measurable_acyclicResp hwf

/-- Canonical bridge converting a `ProbabilityTheory.RecursiveSCM` equipped with an exogenous
probability measure `μ` and jointly measurable mechanisms into a `StructuralCausalModel`. -/
noncomputable def ofRecursiveSCM {ι U : Type*} {Val : ι → Type*} [MeasurableSpace U]
    [∀ i, MeasurableSpace (Val i)] (M : ProbabilityTheory.RecursiveSCM ι Val U)
    (μ : Measure U) [IsProbabilityMeasure μ]
    (hmeas : ∀ i, Measurable (fun p : (∀ j : {j // j ∈ M.parents i}, Val j.1) × U ↦
      M.mech i (fun j hj ↦ p.1 ⟨j, hj⟩) p.2)) :
    StructuralCausalModel (fun _ : Unit ↦ U) Val where
  pa := M.parents
  irrefl_pa := M.notMem_parents_self
  exoIn := fun _ ↦ Set.univ
  structEq i vPa uLoc := M.mech i (fun j hj ↦ vPa ⟨j, hj⟩) (uLoc ⟨(), trivial⟩)
  measurable_structEq i :=
    (hmeas i).comp (measurable_fst.prodMk
      ((measurable_pi_apply (⟨(), trivial⟩ : (Set.univ : Set Unit))).comp measurable_snd))
  exoMeasure := μ.map (fun u (_ : Unit) ↦ u)
  isProbabilityMeasure_exoMeasure := ⟨by
    have hm : Measurable (fun (u : U) (_ : Unit) ↦ u) := measurable_pi_iff.mpr fun _ ↦ measurable_id
    rw [Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩

/-- Canonical `UniquelySolvableSCM` induced from a `ProbabilityTheory.RecursiveSCM` via its
well-founded parent relation `M.hwf`. -/
noncomputable def toUniquelySolvableOfRecursiveSCM {ι U : Type*} {Val : ι → Type*}
    [MeasurableSpace U] [∀ i, MeasurableSpace (Val i)]
    (M : ProbabilityTheory.RecursiveSCM ι Val U) (μ : Measure U) [IsProbabilityMeasure μ]
    (hmeas : ∀ i, Measurable (fun p : (∀ j : {j // j ∈ M.parents i}, Val j.1) × U ↦
      M.mech i (fun j hj ↦ p.1 ⟨j, hj⟩) p.2)) :
    UniquelySolvableSCM (fun _ : Unit ↦ U) Val :=
  (ofRecursiveSCM M μ hmeas).toUniquelySolvableOfWellFounded M.hwf

/-- Observational endogenous solution of `toUniquelySolvableOfRecursiveSCM` agrees with `M.sol`. -/
theorem toUniquelySolvableOfRecursiveSCM_obsResponse {ι U : Type*} {Val : ι → Type*}
    [MeasurableSpace U] [∀ i, MeasurableSpace (Val i)]
    (M : ProbabilityTheory.RecursiveSCM ι Val U) (μ : Measure U) [IsProbabilityMeasure μ]
    (hmeas : ∀ i, Measurable (fun p : (∀ j : {j // j ∈ M.parents i}, Val j.1) × U ↦
      M.mech i (fun j hj ↦ p.1 ⟨j, hj⟩) p.2)) (u : U) :
    (toUniquelySolvableOfRecursiveSCM M μ hmeas).obsResponse (fun _ ↦ u) = M.sol u := by
  let S := toUniquelySolvableOfRecursiveSCM M μ hmeas
  rw [← S.response_empty_eq_obsResponse (M.sol u) (fun _ ↦ u)]
  exact (S.response_unique ∅ (M.sol u) (fun _ ↦ u) (M.sol u)
    ⟨fun _ h ↦ False.elim h, fun i _ ↦ M.sol_eq u i⟩).symm

end StructuralCausalModel

/-! ### 4. Backtracking SCMs -/

/-- A **backtracking structural causal model** pairing a `UniquelySolvableSCM` with a joint
backtracking measure $\mathbb{P}^{\mathrm{B}}$ over exogenous noise $(\boldsymbol{u},
\boldsymbol{u}^*)$. -/
structure BacktrackingSCM {ιU ιV : Type*} (U : ιU → Type*) (V : ιV → Type*)
    [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)] extends
    UniquelySolvableSCM U V where
  /-- Joint backtracking measure $\mathbb{P}^{\mathrm{B}}$ on `(∀ k, U k) × (∀ k, U k)`. -/
  backtrackingMeasure : Measure ((∀ k, U k) × (∀ k, U k))
  /-- `backtrackingMeasure` is a probability measure. -/
  isProbabilityMeasure_backtrackingMeasure :
    IsProbabilityMeasure backtrackingMeasure := by infer_instance

namespace BacktrackingSCM
variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

instance instIsProbabilityMeasureBacktrackingMeasure (M : BacktrackingSCM U V) :
    IsProbabilityMeasure M.backtrackingMeasure := M.isProbabilityMeasure_backtrackingMeasure

/-- Canonical `CounterfactualProbSpace` constructed from a `BacktrackingSCM` by pushing
`M.backtrackingMeasure` forward along `(u, u*) ↦ (M.obsResponse u, M.obsResponse u*)`. -/
noncomputable def toCounterfactualProbSpace (M : BacktrackingSCM U V) :
    CounterfactualProbSpace (∀ i, V i) (∀ i, V i) where
  obs := M.backtrackingMeasure.map (fun p ↦ (M.obsResponse p.1, M.obsResponse p.2))
  isProbabilityMeasure_obs := ⟨by
    have hm : Measurable (fun p : (∀ k, U k) × (∀ k, U k) ↦
        (M.obsResponse p.1, M.obsResponse p.2)) :=
      (M.measurable_obsResponse.comp measurable_fst).prodMk
        (M.measurable_obsResponse.comp measurable_snd)
    rw [Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩

/-- Rectangle integral formula for `M.toCounterfactualProbSpace` under a backtracking SCM. -/
theorem toCounterfactualProbSpace_obs_prod (M : BacktrackingSCM U V)
    {A B : Set (∀ i, V i)} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    M.toCounterfactualProbSpace.obs (A ×ˢ B) =
      ∫⁻ p, A.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse p.1) *
        B.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse p.2) ∂M.backtrackingMeasure :=
  map_prod_eq_lintegral_indicator_mul M.backtrackingMeasure
    (M.measurable_obsResponse.comp measurable_fst)
    (M.measurable_obsResponse.comp measurable_snd) hA hB

/-- Uniqueness of `M.toCounterfactualProbSpace` from the rectangle integral formula on measurable
rectangles `A ×ˢ B`. -/
theorem eq_toCounterfactualProbSpace_of_prod (M : BacktrackingSCM U V)
    (P : CounterfactualProbSpace (∀ i, V i) (∀ i, V i))
    (hrect : ∀ {A B : Set (∀ i, V i)}, MeasurableSet A → MeasurableSet B →
      P.obs (A ×ˢ B) =
        ∫⁻ p, A.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse p.1) *
          B.indicator (1 : (∀ i, V i) → ℝ≥0∞) (M.obsResponse p.2) ∂M.backtrackingMeasure) :
    P = M.toCounterfactualProbSpace := by
  ext : 1
  refine Measure.ext_prod_iff.mpr fun {A B} hA hB ↦ ?_
  rw [hrect hA hB, M.toCounterfactualProbSpace_obs_prod hA hB]

end BacktrackingSCM

/-- Diagonal-noise backtracking SCM embedding of a standard `UniquelySolvableSCM`. -/
noncomputable def UniquelySolvableSCM.toDiagonalBacktrackingSCM {ιU ιV : Type*}
    {U : ιU → Type*} {V : ιV → Type*} [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]
    (M : UniquelySolvableSCM U V) : BacktrackingSCM U V where
  toUniquelySolvableSCM := M
  backtrackingMeasure := M.exoMeasure.map (fun u ↦ (u, u))
  isProbabilityMeasure_backtrackingMeasure := ⟨by
    have hm : Measurable (fun u : ∀ k, U k ↦ (u, u)) := measurable_id.prodMk measurable_id
    rw [Measure.map_apply hm .univ, Set.preimage_univ, measure_univ]⟩

/-- Pushing `M.toDiagonalBacktrackingSCM` to a `CounterfactualProbSpace` recovers
`M.toObsCounterfactualProbSpace`. -/
theorem UniquelySolvableSCM.toDiagonalBacktrackingSCM_toCounterfactualProbSpace
    {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
    [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]
    (M : UniquelySolvableSCM U V) :
    (M.toDiagonalBacktrackingSCM).toCounterfactualProbSpace =
      M.toObsCounterfactualProbSpace := by
  ext : 1
  dsimp only [BacktrackingSCM.toCounterfactualProbSpace,
    UniquelySolvableSCM.toDiagonalBacktrackingSCM,
    UniquelySolvableSCM.toObsCounterfactualProbSpace]
  have hdiag : Measurable (fun u : ∀ k, U k ↦ (u, u)) := measurable_id.prodMk measurable_id
  have hresp : Measurable (fun p : (∀ k, U k) × (∀ k, U k) ↦
      (M.obsResponse p.1, M.obsResponse p.2)) :=
    (M.measurable_obsResponse.comp measurable_fst).prodMk
      (M.measurable_obsResponse.comp measurable_snd)
  rw [Measure.map_map hresp hdiag]
  rfl

/-- Independent-noise backtracking SCM coupling `M.exoMeasure.prod M.exoMeasure` across worlds. -/
noncomputable def UniquelySolvableSCM.toIndepBacktrackingSCM {ιU ιV : Type*}
    {U : ιU → Type*} {V : ιV → Type*} [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]
    (M : UniquelySolvableSCM U V) : BacktrackingSCM U V where
  toUniquelySolvableSCM := M
  backtrackingMeasure := M.exoMeasure.prod M.exoMeasure

/-- Under independent backtracking noise `M.exoMeasure.prod M.exoMeasure`, both world marginals
equal `M.obsLaw`, the worlds are independent, and the joint space is symmetric. -/
theorem UniquelySolvableSCM.toIndepBacktrackingSCM_worldsIndep {ιU ιV : Type*}
    {U : ιU → Type*} {V : ιV → Type*} [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]
    (M : UniquelySolvableSCM U V) :
    M.toIndepBacktrackingSCM.toCounterfactualProbSpace.factualMarginal = M.obsLaw ∧
      M.toIndepBacktrackingSCM.toCounterfactualProbSpace.counterfactualMarginal = M.obsLaw ∧
      M.toIndepBacktrackingSCM.toCounterfactualProbSpace.WorldsIndep ∧
      M.toIndepBacktrackingSCM.toCounterfactualProbSpace.IsSymmetric := by
  let P := M.toIndepBacktrackingSCM.toCounterfactualProbSpace
  have hm : Measurable (fun p : (∀ k, U k) × (∀ k, U k) ↦
      (M.obsResponse p.1, M.obsResponse p.2)) :=
    (M.measurable_obsResponse.comp measurable_fst).prodMk
      (M.measurable_obsResponse.comp measurable_snd)
  have hrect : ∀ ⦃A B : Set (∀ i, V i)⦄, MeasurableSet A → MeasurableSet B →
      P.obs (A ×ˢ B) = M.obsLaw A * M.obsLaw B := by
    intro A B hA hB
    dsimp only [P, BacktrackingSCM.toCounterfactualProbSpace,
      UniquelySolvableSCM.toIndepBacktrackingSCM, UniquelySolvableSCM.obsLaw]
    rw [Measure.map_apply hm (hA.prod hB),
      show (fun p : (∀ k, U k) × (∀ k, U k) ↦ (M.obsResponse p.1, M.obsResponse p.2)) ⁻¹'
        (A ×ˢ B) = (M.obsResponse ⁻¹' A) ×ˢ (M.obsResponse ⁻¹' B) from rfl,
      Measure.prod_prod, Measure.map_apply M.measurable_obsResponse hA,
      Measure.map_apply M.measurable_obsResponse hB]
  have hfact : P.factualMarginal = M.obsLaw := by
    ext A hA; rw [← P.obs_prod_univ hA, hrect hA .univ, measure_univ, mul_one]
  have hcfact : P.counterfactualMarginal = M.obsLaw := by
    ext B hB; rw [← P.obs_univ_prod hB, hrect .univ hB, measure_univ, one_mul]
  refine ⟨hfact, hcfact, (P.worldsIndep_iff_forall_prod).mpr fun A hA B hB ↦ ?_,
    (P.isSymmetric_iff).mpr fun A B hA hB ↦ ?_⟩
  · rw [hfact, hcfact, hrect hA hB]
  · rw [hrect hA hB, hrect hB hA, mul_comm]

/-! ### 5. Concrete Two-Variable Binary Acyclic SCM and Non-Synchronised Backtracking Witness -/

/-- Binary pair configuration encoding `(b₀, b₁)` as a function `Bool → Bool`. -/
def boolPairConfig (b₀ b₁ : Bool) : Bool → Bool | false => b₀ | true => b₁
@[simp] theorem boolPairConfig_false (b₀ b₁ : Bool) : boolPairConfig b₀ b₁ false = b₀ := rfl
@[simp] theorem boolPairConfig_true (b₀ b₁ : Bool) : boolPairConfig b₀ b₁ true = b₁ := rfl

/-- Uniform exogenous noise measure over the four independent fair-coin outcomes `Bool → Bool`. -/
noncomputable def fairCoinPairMeasure : Measure (Bool → Bool) :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig false false) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig false true) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig true false) +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac (boolPairConfig true true)

instance instIsProbabilityMeasureFairCoinPairMeasure :
    IsProbabilityMeasure fairCoinPairMeasure := ⟨by
  simp only [fairCoinPairMeasure, add_apply, smul_apply, Measure.dirac_apply' _ .univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  norm_cast; norm_num⟩

/-- Concrete two-variable conjunctive binary `StructuralCausalModel` ($V_0 = U_0$,
$V_1 = V_0 \land U_1$) under independent fair-coin exogenous noise. -/
noncomputable def concreteBinarySCMModel :
    StructuralCausalModel (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) where
  pa | false => ∅ | true => {false}
  irrefl_pa := by rintro (_ | _) <;> simp
  exoIn | false => {false} | true => {true}
  structEq
    | false, _, uLoc => uLoc ⟨false, rfl⟩
    | true, vPa, uLoc => vPa ⟨false, rfl⟩ && uLoc ⟨true, rfl⟩
  measurable_structEq
    | false =>
      (measurable_pi_apply (⟨false, Set.mem_singleton false⟩ : ({false} : Set Bool))).comp
        measurable_snd
    | true => by
      let iF : ({false} : Set Bool) := ⟨false, Set.mem_singleton false⟩
      let iT : ({true} : Set Bool) := ⟨true, Set.mem_singleton true⟩
      change Measurable ((fun q : Bool × Bool ↦ q.1 && q.2) ∘
        fun p : (∀ _ : ({false} : Set Bool), Bool) × (∀ _ : ({true} : Set Bool), Bool) ↦
          (((fun f ↦ f iF) ∘ Prod.fst) p, ((fun g ↦ g iT) ∘ Prod.snd) p))
      exact Measurable.of_discrete.comp
        (((measurable_pi_apply iF).comp measurable_fst).prodMk
          ((measurable_pi_apply iT).comp measurable_snd))
  exoMeasure := fairCoinPairMeasure

/-- Acyclicity (well-founded parent relation) of `concreteBinarySCMModel`. -/
theorem wellFounded_concreteBinarySCMModel :
    WellFounded (fun j i ↦ j ∈ concreteBinarySCMModel.pa i) := by
  have hfalse : Acc (fun j i ↦ j ∈ concreteBinarySCMModel.pa i) false :=
    Acc.intro false fun j hj ↦ by simp [concreteBinarySCMModel] at hj
  refine ⟨fun i ↦ ?_⟩; cases i with
  | false => exact hfalse
  | true => exact Acc.intro true fun j hj ↦
      (show j = false by simpa [concreteBinarySCMModel] using hj) ▸ hfalse

/-- Canonical `UniquelySolvableSCM` instantiated from `concreteBinarySCMModel`. -/
noncomputable def concreteBinarySCM :
    UniquelySolvableSCM (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) :=
  concreteBinarySCMModel.toUniquelySolvableOfWellFounded wellFounded_concreteBinarySCMModel

theorem concreteBinarySCM_obsResponse (b₀ b₁ : Bool) :
    concreteBinarySCM.obsResponse (boolPairConfig b₀ b₁) = boolPairConfig b₀ (b₀ && b₁) := by
  have h0 : concreteBinarySCM.obsResponse (boolPairConfig b₀ b₁) false = b₀ := by
    rw [concreteBinarySCM.obsResponse_apply]; rfl
  ext (_ | _)
  · exact h0
  · rw [concreteBinarySCM.obsResponse_apply]; exact congrArg (· && b₁) h0

theorem concreteBinarySCM_doFirst (x₀ b₀ b₁ : Bool) :
    concreteBinarySCM.response {false} (boolPairConfig x₀ false) (boolPairConfig b₀ b₁) =
      boolPairConfig x₀ (x₀ && b₁) := by
  have h0 := concreteBinarySCM.response_apply_of_mem (Set.mem_singleton false)
    (boolPairConfig x₀ false) (boolPairConfig b₀ b₁)
  ext (_ | _)
  · exact h0
  · rw [concreteBinarySCM.response_apply_of_notMem
      (by decide : (true : Bool) ∉ ({false} : Set Bool))]
    exact congrArg (· && b₁) h0

/-- Non-vacuity and active interventional shift on `concreteBinarySCM`: observationally
$\mathbb{P}(V_1 = \mathrm{true}) = 1/4$, $\mathrm{do}(V_0 = \mathrm{true})$ shifts it to $1/2$,
$\mathrm{do}(V_0 = \mathrm{false})$ shifts it to $0$, and pre-intervention worlds are
synchronised. -/
theorem concreteBinarySCM_properties :
    concreteBinarySCM.obsLaw {v | v true = true} = ((1 / 4 : ℝ≥0) : ℝ≥0∞) ∧
      (concreteBinarySCM.exoMeasure.map
        (concreteBinarySCM.response {false} (boolPairConfig true false)))
          {v | v true = true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      (concreteBinarySCM.exoMeasure.map
        (concreteBinarySCM.response {false} (boolPairConfig false false)))
          {v | v true = true} = 0 ∧
      concreteBinarySCM.toObsCounterfactualProbSpace.WorldsSynchronised := by
  classical
  have hmE : MeasurableSet {v : Bool → Bool | v true = true} :=
    @measurable_pi_apply Bool (fun _ ↦ Bool) _ true {true} (measurableSet_singleton true)
  have heval (f : (Bool → Bool) → Bool → Bool) (hf : Measurable f) :
      (concreteBinarySCM.exoMeasure.map f) {v | v true = true} =
        ((1 / 4 : ℝ≥0) : ℝ≥0∞) *
          ((if f (boolPairConfig false false) true = true then 1 else 0) +
            (if f (boolPairConfig false true) true = true then 1 else 0) +
            (if f (boolPairConfig true false) true = true then 1 else 0) +
            (if f (boolPairConfig true true) true = true then 1 else 0)) := by
    rw [Measure.map_apply hf hmE]; change fairCoinPairMeasure _ = _
    simp only [fairCoinPairMeasure, add_apply, smul_apply, Measure.dirac_apply' _ (hf hmE),
      Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, Pi.one_apply, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, concreteBinarySCM.toObsCounterfactualProbSpace_worldsSynchronised.1⟩
  · rw [UniquelySolvableSCM.obsLaw, heval _ concreteBinarySCM.measurable_obsResponse]
    simp only [concreteBinarySCM_obsResponse, boolPairConfig_true, Bool.and_self, Bool.false_and,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
    norm_cast; norm_num
  · rw [heval _ (concreteBinarySCM.measurable_response_noise {false} (boolPairConfig true false))]
    simp only [concreteBinarySCM_doFirst, boolPairConfig_true, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte]
    norm_cast; norm_num
  · rw [heval _
      (concreteBinarySCM.measurable_response_noise {false} (boolPairConfig false false))]
    simp [concreteBinarySCM_doFirst]

/-- Concrete independent-noise backtracking SCM built over `concreteBinarySCM`. -/
noncomputable def concreteIndepBacktrackingSCM :
    BacktrackingSCM (fun _ : Bool ↦ Bool) (fun _ : Bool ↦ Bool) :=
  concreteBinarySCM.toIndepBacktrackingSCM

/-- `concreteIndepBacktrackingSCM` induces a symmetric counterfactual probability space with
independent worlds that are **not** synchronised. -/
theorem concreteIndepBacktrackingSCM_properties :
    concreteIndepBacktrackingSCM.toCounterfactualProbSpace.WorldsIndep ∧
      ¬ concreteIndepBacktrackingSCM.toCounterfactualProbSpace.WorldsSynchronised ∧
      concreteIndepBacktrackingSCM.toCounterfactualProbSpace.IsSymmetric := by
  let P₀ := concreteBinarySCM.toIndepBacktrackingSCM.toCounterfactualProbSpace
  obtain ⟨hfact, hcfact, hindep, hsymm⟩ := concreteBinarySCM.toIndepBacktrackingSCM_worldsIndep
  refine ⟨hindep, ?_, hsymm⟩
  let u₁ := boolPairConfig false false
  let u₂ := boolPairConfig true true
  have hsing (w : Bool → Bool) : MeasurableSet ({w} : Set (Bool → Bool)) := by
    convert MeasurableSet.univ_pi fun b : Bool ↦ measurableSet_singleton (w b)
    ext v; simp [funext_iff, Bool.forall_bool]
  have hlaw_ne (w : Bool → Bool) (hw : concreteBinarySCM.obsResponse w = w) :
      concreteBinarySCM.obsLaw {w} ≠ 0 := by
    rw [UniquelySolvableSCM.obsLaw,
      Measure.map_apply concreteBinarySCM.measurable_obsResponse (hsing w)]
    intro h0; change fairCoinPairMeasure _ = 0 at h0
    have hd0 : fairCoinPairMeasure {w} = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr (by simpa using hw)) h0
    have hd_pos : fairCoinPairMeasure {w} ≠ 0 := by
      have hweq : w = boolPairConfig (w false) (w true) := by ext (_ | _) <;> rfl
      rcases Bool.dichotomy (w false) with hf | hf <;>
        rcases Bool.dichotomy (w true) with ht | ht <;>
        (rw [hweq, hf, ht]
         simp [fairCoinPairMeasure, add_apply, smul_apply, Measure.dirac_apply' _ (hsing _)])
    exact hd_pos hd0
  have hlaw₁ := hlaw_ne u₁ (by simp [u₁, concreteBinarySCM_obsResponse])
  have hlaw₂ := hlaw_ne u₂ (by simp [u₂, concreteBinarySCM_obsResponse])
  have hp₁ : concreteIndepBacktrackingSCM.toCounterfactualProbSpace.obs {(u₁, u₁)} ≠ 0 := by
    dsimp only [concreteIndepBacktrackingSCM]
    rw [← Set.singleton_prod_singleton,
      P₀.worldsIndep_iff_forall_prod.mp hindep (hsing u₁) (hsing u₁), hfact, hcfact]
    exact mul_ne_zero hlaw₁ hlaw₁
  have hp₂ : concreteIndepBacktrackingSCM.toCounterfactualProbSpace.obs {(u₂, u₁)} ≠ 0 := by
    dsimp only [concreteIndepBacktrackingSCM]
    rw [← Set.singleton_prod_singleton,
      P₀.worldsIndep_iff_forall_prod.mp hindep (hsing u₂) (hsing u₁), hfact, hcfact]
    exact mul_ne_zero hlaw₂ hlaw₁
  have hA0 : MeasurableSet {v : Bool → Bool | v false = false} :=
    @measurable_pi_apply Bool (fun _ ↦ Bool) _ false {false} (measurableSet_singleton false)
  exact CounterfactualProbSpace.not_worldsSynchronised_of_pos_fiber hA0 u₁ u₂ u₁ rfl
    (by simp [u₂]) hp₁ hp₂

end Papers.arxiv_2601_00507
