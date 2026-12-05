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

public import PaperLib.Statistics.Causal.PotentialOutcome
public import Papers.arxiv_2601_00507.CounterfactualProbability
public import Papers.arxiv_2601_00507.MultipleWorlds

/-!
# Potential Outcomes Models and $(N + 1)$-Way Counterfactual Probability Spaces

This module formalizes Section 6.2 (, lines 140–162 of
`Sections/Related.tex`) of Junhyung Park, Fanny Yang, and Thomas
Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `PotentialOutcomesModel`, `PotentialOutcomesModel.ofRegimeSubscripts`,
  `PotentialOutcomesModel.poWorldSpace`, `PotentialOutcomesModel.poJointMap`,
  `PotentialOutcomesModel.toNWayCounterfactualProbSpace`,
  `PotentialOutcomesModel.toTwoWorldSpace`: potential outcomes specification (with explicit
  regime treatment subsets and assignments) and induced $(N + 1)$-way counterfactual probability
  space.
- `PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs_pi`,
  `PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs_coordRect`,
  `PotentialOutcomesModel.eq_toNWayCounterfactualProbSpace_of_pi`,
  `PotentialOutcomesModel.eq_toNWayCounterfactualProbSpace_of_coordRect`,
  `PotentialOutcomesModel.worldMarginal_last_map`,
  `PotentialOutcomesModel.worldMarginal_castSucc_map`: rectangular event integral formulas,
  $\pi$-$\lambda$ uniqueness of the $(N + 1)$-way measure from product and coordinate rectangles,
  and world marginal characterizations.
- `BinaryPOVar`, `BinaryPOFiber`, `PotentialOutcomesModel.ofBinaryTreatment`,
  `ofBinaryTreatment_consistency`, `ofBinaryTreatment_avgTreatmentEffect`,
  `concreteFourUnitPOModel`, `concreteFourUnitPOModel_properties`: $3$-way binary-treatment
  specialization, SUTVA consistency, ATE identity, and concrete four-unit population witness.

## Source correspondence

Corresponds to `Sections/Related.tex` (,
lines 140–162):
- Specification $(\mathcal{U}, \mathbf{V}, \mathcal{D}, \mathbf{F}, \mathbb{P}^{\mathcal{U}})$ and
  $(N + 1)$-way counterfactual probability space construction and uniqueness (lines 146–160):
  `PotentialOutcomesModel`, `PotentialOutcomesModel.ofRegimeSubscripts`,
  `PotentialOutcomesModel.poWorldSpace`, `PotentialOutcomesModel.poJointMap`,
  `PotentialOutcomesModel.toNWayCounterfactualProbSpace`,
  `PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs_pi`,
  `PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs_coordRect`,
  `PotentialOutcomesModel.eq_toNWayCounterfactualProbSpace_of_pi`,
  `PotentialOutcomesModel.eq_toNWayCounterfactualProbSpace_of_coordRect`,
  `PotentialOutcomesModel.worldMarginal_last_map`,
  `PotentialOutcomesModel.worldMarginal_castSucc_map`.
- Binary-treatment $3$-way specialization and reading causal effects off the joint measure
  (lines 150–153, 162): `BinaryPOVar`, `BinaryPOFiber`,
  `PotentialOutcomesModel.ofBinaryTreatment`, `ofBinaryTreatment_consistency`,
  `ofBinaryTreatment_avgTreatmentEffect`, `concreteFourUnitPOModel`,
  `concreteFourUnitPOModel_properties`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

universe u

/-! ### 1. General Potential Outcomes Specification and $(N + 1)$-World Construction -/

private lemma indicator_univ_pi_one {ι : Type*} [Fintype ι] {X : ι → Type*}
    (s : ∀ i, Set (X i)) (x : ∀ i, X i) :
    (Set.univ.pi s).indicator (1 : (∀ i, X i) → ℝ≥0∞) x =
      ∏ i : ι, (s i).indicator (1 : X i → ℝ≥0∞) (x i) := by
  classical
  by_cases hx : ∀ i, x i ∈ s i
  · rw [Set.indicator_of_mem (by simpa using hx), Pi.one_apply]
    exact (Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hx i) _).symm
  · rw [Set.indicator_of_notMem (by simpa using hx)]
    push Not at hx; obtain ⟨i₀, hi₀⟩ := hx
    exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm

/-- A **potential outcomes specification** $(\mathcal{U}, \mathbf{V}, \mathcal{D}, \mathbf{F},
\mathbb{P}^{\mathcal{U}})$ (Rubin causal model) over unit space `𝒰`, endogenous outcome spaces
`Ω : I → Type*`, and `N` distinct treatment regimes in $\mathcal{D}$. -/
structure PotentialOutcomesModel (𝒰 : Type*) [MeasurableSpace 𝒰] {I : Type*}
    (Ω : I → Type*) [∀ i, MeasurableSpace (Ω i)] (N : ℕ) where
  /-- Probability measure $\mathbb{P}^{\mathcal{U}}$ on the unit space `𝒰`. -/
  unitMeasure : Measure 𝒰
  /-- `unitMeasure` is a probability measure. -/
  isProbabilityMeasure_unitMeasure : IsProbabilityMeasure unitMeasure := by infer_instance
  /-- Endogenous outcome functions $f_i : \mathcal{U} \to \Omega_i$ in the observed world. -/
  obsOutcome : ∀ i : I, 𝒰 → Ω i
  /-- Measurability of each observed outcome function $f_i$. -/
  measurable_obsOutcome : ∀ i : I, Measurable (obsOutcome i)
  /-- Subset $S^j = \{i \in I \mid V_{i, \boldsymbol{x}^j} \in \mathcal{D}\}$ of endogenous
  variables having a potential outcome under treatment regime $j$. -/
  targetVars : Fin N → Set I
  /-- Potential outcome functions $f_{i, \boldsymbol{x}^j} : \mathcal{U} \to \Omega_i$ for regime
  $j$ and variable $i \in S^j$. -/
  potOutcome : ∀ (j : Fin N) (i : targetVars j), 𝒰 → Ω i.1
  /-- Measurability of each potential outcome function $f_{i, \boldsymbol{x}^j}$. -/
  measurable_potOutcome : ∀ (j : Fin N) (i : targetVars j), Measurable (potOutcome j i)

namespace PotentialOutcomesModel

section General
variable {𝒰 I : Type*} [MeasurableSpace 𝒰] {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)] {N : ℕ}

instance instIsProbabilityMeasureUnitMeasure (M : PotentialOutcomesModel 𝒰 Ω N) :
    IsProbabilityMeasure M.unitMeasure := M.isProbabilityMeasure_unitMeasure

/-- Joint observed endogenous evaluation $u \mapsto (f_i(u))_{i \in I}$. -/
def obsJointMap (M : PotentialOutcomesModel 𝒰 Ω N) (u : 𝒰) : ∀ i : I, Ω i :=
  fun i ↦ M.obsOutcome i u
/-- `M.obsJointMap` is measurable into `∀ i : I, Ω i`. -/
theorem measurable_obsJointMap (M : PotentialOutcomesModel 𝒰 Ω N) : Measurable M.obsJointMap :=
  Measurable.of_eval M.measurable_obsOutcome

/-- Joint regime-`j` potential-outcome evaluation
$u \mapsto (f_{i, \boldsymbol{x}^j}(u))_{i \in S^j}$. -/
def potJointMap (M : PotentialOutcomesModel 𝒰 Ω N) (j : Fin N) (u : 𝒰) :
    ∀ i : M.targetVars j, Ω i.1 := fun i ↦ M.potOutcome j i u
/-- Each `M.potJointMap j` is measurable into `∀ i : M.targetVars j, Ω i.1`. -/
theorem measurable_potJointMap (M : PotentialOutcomesModel 𝒰 Ω N) (j : Fin N) :
    Measurable (M.potJointMap j) := Measurable.of_eval (M.measurable_potOutcome j)

/-- Per-world outcome space family: world `Fin.last N` is the observed space $\prod_{i \in I}
\Omega_i$, and world `Fin.castSucc j` is the regime-$j$ space $\prod_{i \in S^j} \Omega_i$. -/
def poWorldSpace (M : PotentialOutcomesModel 𝒰 Ω N) : Fin (N + 1) → Type _ :=
  Fin.lastCases (∀ i : I, Ω i) (fun j ↦ ∀ i : M.targetVars j, Ω i.1)
/-- Identification of world `Fin.last N` with `∀ i : I, Ω i`. -/
theorem poWorldSpace_last (M : PotentialOutcomesModel 𝒰 Ω N) :
    M.poWorldSpace (Fin.last N) = (∀ i : I, Ω i) := Fin.lastCases_last
/-- Identification of world `Fin.castSucc j` with `∀ i : M.targetVars j, Ω i.1`. -/
theorem poWorldSpace_castSucc (M : PotentialOutcomesModel 𝒰 Ω N) (j : Fin N) :
    M.poWorldSpace (Fin.castSucc j) = (∀ i : M.targetVars j, Ω i.1) := Fin.lastCases_castSucc j

instance instMeasurableSpacePoWorldSpace (M : PotentialOutcomesModel 𝒰 Ω N) :
    ∀ k : Fin (N + 1), MeasurableSpace (M.poWorldSpace k) :=
  Fin.lastCases (MeasurableSpace.comap (Equiv.cast M.poWorldSpace_last) inferInstance)
    (fun j ↦ MeasurableSpace.comap (Equiv.cast (M.poWorldSpace_castSucc j)) inferInstance)

/-- Measurable equivalence between world `Fin.last N` and `∀ i : I, Ω i`. -/
def poWorldLastMeasurableEquiv (M : PotentialOutcomesModel 𝒰 Ω N) :
    M.poWorldSpace (Fin.last N) ≃ᵐ (∀ i : I, Ω i) where
  toEquiv := Equiv.cast M.poWorldSpace_last
  measurable_toFun := by
    change @Measurable _ _ (M.instMeasurableSpacePoWorldSpace (Fin.last N)) inferInstance _
    rw [show M.instMeasurableSpacePoWorldSpace (Fin.last N) =
      MeasurableSpace.comap (Equiv.cast M.poWorldSpace_last) inferInstance from
      Fin.lastCases_last]
    exact fun s hs ↦ ⟨s, hs, rfl⟩
  measurable_invFun := by
    change @Measurable _ _ inferInstance (M.instMeasurableSpacePoWorldSpace (Fin.last N)) _
    rw [show M.instMeasurableSpacePoWorldSpace (Fin.last N) =
      MeasurableSpace.comap (Equiv.cast M.poWorldSpace_last) inferInstance from
      Fin.lastCases_last]
    rintro _ ⟨s, hs, rfl⟩; convert hs using 1; ext x; simp

/-- Measurable equivalence between world `Fin.castSucc j` and `∀ i : M.targetVars j, Ω i.1`. -/
def poWorldCastSuccMeasurableEquiv (M : PotentialOutcomesModel 𝒰 Ω N) (j : Fin N) :
    M.poWorldSpace (Fin.castSucc j) ≃ᵐ (∀ i : M.targetVars j, Ω i.1) where
  toEquiv := Equiv.cast (M.poWorldSpace_castSucc j)
  measurable_toFun := by
    change @Measurable _ _ (M.instMeasurableSpacePoWorldSpace (Fin.castSucc j)) inferInstance _
    rw [show M.instMeasurableSpacePoWorldSpace (Fin.castSucc j) =
      MeasurableSpace.comap (Equiv.cast (M.poWorldSpace_castSucc j)) inferInstance from
      Fin.lastCases_castSucc j]
    exact fun s hs ↦ ⟨s, hs, rfl⟩
  measurable_invFun := by
    change @Measurable _ _ inferInstance (M.instMeasurableSpacePoWorldSpace (Fin.castSucc j)) _
    rw [show M.instMeasurableSpacePoWorldSpace (Fin.castSucc j) =
      MeasurableSpace.comap (Equiv.cast (M.poWorldSpace_castSucc j)) inferInstance from
      Fin.lastCases_castSucc j]
    rintro _ ⟨s, hs, rfl⟩; convert hs using 1; ext x; simp

/-- Joint $(N + 1)$-world evaluation map sending each unit `u : 𝒰` to its observed tuple at
`Fin.last N` and its regime-$j$ potential-outcome tuple at `Fin.castSucc j`. -/
def poJointMap (M : PotentialOutcomesModel 𝒰 Ω N) (u : 𝒰) : ∀ k : Fin (N + 1), M.poWorldSpace k :=
  Fin.lastCases (M.poWorldLastMeasurableEquiv.symm (M.obsJointMap u))
    (fun j ↦ (M.poWorldCastSuccMeasurableEquiv j).symm (M.potJointMap j u))
@[simp] theorem poWorldLastMeasurableEquiv_poJointMap (M : PotentialOutcomesModel 𝒰 Ω N) (u : 𝒰) :
    M.poWorldLastMeasurableEquiv (M.poJointMap u (Fin.last N)) = M.obsJointMap u := by
  rw [poJointMap, Fin.lastCases_last, MeasurableEquiv.apply_symm_apply]
@[simp] theorem poWorldCastSuccMeasurableEquiv_poJointMap (M : PotentialOutcomesModel 𝒰 Ω N)
    (j : Fin N) (u : 𝒰) :
    M.poWorldCastSuccMeasurableEquiv j (M.poJointMap u (Fin.castSucc j)) = M.potJointMap j u := by
  rw [poJointMap, Fin.lastCases_castSucc, MeasurableEquiv.apply_symm_apply]

/-- `M.poJointMap` is measurable with respect to `MeasurableSpace.pi`. -/
theorem measurable_poJointMap (M : PotentialOutcomesModel 𝒰 Ω N) : Measurable M.poJointMap := by
  refine Measurable.of_eval (Fin.lastCases ?_ fun j ↦ ?_)
  · rw [show (fun u ↦ M.poJointMap u (Fin.last N)) =
        M.poWorldLastMeasurableEquiv.symm ∘ M.obsJointMap from funext fun _ ↦ Fin.lastCases_last]
    exact M.poWorldLastMeasurableEquiv.symm.measurable.comp M.measurable_obsJointMap
  · rw [show (fun u ↦ M.poJointMap u (Fin.castSucc j)) =
        (M.poWorldCastSuccMeasurableEquiv j).symm ∘ M.potJointMap j from
        funext fun _ ↦ Fin.lastCases_castSucc j]
    exact (M.poWorldCastSuccMeasurableEquiv j).symm.measurable.comp (M.measurable_potJointMap j)

/-- Canonical $(N + 1)$-way counterfactual probability space constructed from `M` by pushing
`M.unitMeasure` forward along `M.poJointMap`. -/
noncomputable def toNWayCounterfactualProbSpace (M : PotentialOutcomesModel 𝒰 Ω N) :
    FinNWayCounterfactualProbSpace (N + 1) M.poWorldSpace where
  obs := M.unitMeasure.map M.poJointMap
  isProbabilityMeasure_obs :=
    ⟨by rw [Measure.map_apply M.measurable_poJointMap .univ, Set.preimage_univ, measure_univ]⟩
theorem toNWayCounterfactualProbSpace_obs (M : PotentialOutcomesModel 𝒰 Ω N) :
    M.toNWayCounterfactualProbSpace.obs = M.unitMeasure.map M.poJointMap := rfl

/-- Two-world projection `CounterfactualProbSpace` induced on any pair of worlds `(k₁, k₂)`. -/
noncomputable def toTwoWorldSpace (M : PotentialOutcomesModel 𝒰 Ω N) (k₁ k₂ : Fin (N + 1)) :
    CounterfactualProbSpace (M.poWorldSpace k₁) (M.poWorldSpace k₂) where
  obs := M.toNWayCounterfactualProbSpace.obs.map (fun ω ↦ (ω k₁, ω k₂))
  isProbabilityMeasure_obs := ⟨by
    rw [Measure.map_apply ((measurable_pi_apply k₁).prodMk (measurable_pi_apply k₂)) .univ,
      Set.preimage_univ, measure_univ]⟩

/-! ### 2. Rectangular Event Integral Formulas and World Marginals -/

/-- World-rectangle integral formula: on any measurable product of per-world events
`Set.univ.pi E`, `M.toNWayCounterfactualProbSpace.obs` integrates the product of world indicators
against `M.unitMeasure`. -/
theorem toNWayCounterfactualProbSpace_obs_pi (M : PotentialOutcomesModel 𝒰 Ω N)
    {E : ∀ k : Fin (N + 1), Set (M.poWorldSpace k)} (hE : ∀ k, MeasurableSet (E k)) :
    M.toNWayCounterfactualProbSpace.obs (Set.univ.pi E) =
      ∫⁻ u, (∏ k : Fin (N + 1),
        (E k).indicator (1 : M.poWorldSpace k → ℝ≥0∞) (M.poJointMap u k)) ∂M.unitMeasure := by
  have hpi : MeasurableSet (Set.univ.pi E) := MeasurableSet.univ_pi hE
  rw [toNWayCounterfactualProbSpace_obs, Measure.map_apply M.measurable_poJointMap hpi,
    ← lintegral_indicator_one (M.measurable_poJointMap hpi)]
  refine lintegral_congr fun u ↦ ?_
  exact indicator_univ_pi_one E (M.poJointMap u)

/-- Per-world coordinate rectangle family assigning `Set.univ.pi A_obs` to world `Fin.last N` and
`Set.univ.pi (A_pot j)` to world `Fin.castSucc j`. -/
def worldRectFamily (M : PotentialOutcomesModel 𝒰 Ω N) (A_obs : ∀ i : I, Set (Ω i))
    (A_pot : ∀ (j : Fin N) (i : M.targetVars j), Set (Ω i.1)) :
    ∀ k : Fin (N + 1), Set (M.poWorldSpace k) :=
  Fin.lastCases (M.poWorldLastMeasurableEquiv ⁻¹' Set.univ.pi A_obs)
    (fun j ↦ M.poWorldCastSuccMeasurableEquiv j ⁻¹' Set.univ.pi (A_pot j))

/-- Rectangular event $\prod_{j=1}^{N+1} \prod_{i \in S^j} A^j_i$ across all $(N + 1)$ worlds. -/
def coordRect (M : PotentialOutcomesModel 𝒰 Ω N) (A_obs : ∀ i : I, Set (Ω i))
    (A_pot : ∀ (j : Fin N) (i : M.targetVars j), Set (Ω i.1)) :
    Set (∀ k : Fin (N + 1), M.poWorldSpace k) :=
  Set.univ.pi (M.worldRectFamily A_obs A_pot)

/-- Pointwise unit characterization of membership in `M.coordRect A_obs A_pot`. -/
theorem poJointMap_mem_coordRect_iff (M : PotentialOutcomesModel 𝒰 Ω N)
    (A_obs : ∀ i : I, Set (Ω i)) (A_pot : ∀ (j : Fin N) (i : M.targetVars j), Set (Ω i.1))
    (u : 𝒰) : M.poJointMap u ∈ M.coordRect A_obs A_pot ↔
      (∀ j : Fin N, ∀ i : M.targetVars j, M.potOutcome j i u ∈ A_pot j i) ∧
        (∀ i : I, M.obsOutcome i u ∈ A_obs i) := by
  simp only [coordRect, Set.mem_pi, Set.mem_univ, forall_true_left, Fin.forall_fin_succ']
  simp_rw [worldRectFamily, poJointMap, Fin.lastCases_castSucc, Fin.lastCases_last,
    Set.mem_preimage, MeasurableEquiv.apply_symm_apply, Set.mem_pi, Set.mem_univ,
    forall_true_left]
  rfl

/-- Exact coordinate-rectangle Lebesgue integral formula: on $\prod_{j=1}^{N+1} \prod_{i \in S^j}
A^j_i$, the $(N + 1)$-way probability measure equals the unit-measure integral of the product of
coordinate indicators across all potential-outcome regimes and observed endogenous variables. -/
theorem toNWayCounterfactualProbSpace_obs_coordRect (M : PotentialOutcomesModel 𝒰 Ω N)
    [Fintype I] [∀ j, Fintype (M.targetVars j)]
    {A_obs : ∀ i : I, Set (Ω i)} (hA_obs : ∀ i, MeasurableSet (A_obs i))
    {A_pot : ∀ (j : Fin N) (i : M.targetVars j), Set (Ω i.1)}
    (hA_pot : ∀ j i, MeasurableSet (A_pot j i)) :
    M.toNWayCounterfactualProbSpace.obs (M.coordRect A_obs A_pot) =
      ∫⁻ u, ((∏ j : Fin N, ∏ i : M.targetVars j,
          (A_pot j i).indicator (1 : Ω i.1 → ℝ≥0∞) (M.potOutcome j i u)) *
        (∏ i : I, (A_obs i).indicator (1 : Ω i → ℝ≥0∞) (M.obsOutcome i u))) ∂M.unitMeasure := by
  have hrect : ∀ k, MeasurableSet (M.worldRectFamily A_obs A_pot k) :=
    Fin.lastCases (by rw [worldRectFamily, Fin.lastCases_last]; exact
        M.poWorldLastMeasurableEquiv.measurable (MeasurableSet.univ_pi hA_obs))
      (fun j ↦ by rw [worldRectFamily, Fin.lastCases_castSucc]; exact
        (M.poWorldCastSuccMeasurableEquiv j).measurable (MeasurableSet.univ_pi (hA_pot j)))
  rw [coordRect, M.toNWayCounterfactualProbSpace_obs_pi hrect]
  refine lintegral_congr fun u ↦ ?_
  rw [Fin.prod_univ_castSucc]
  have hlast : (M.worldRectFamily A_obs A_pot (Fin.last N)).indicator
      (1 : M.poWorldSpace (Fin.last N) → ℝ≥0∞) (M.poJointMap u (Fin.last N)) =
        ∏ i : I, (A_obs i).indicator (1 : Ω i → ℝ≥0∞) (M.obsOutcome i u) := by
    rw [worldRectFamily, poJointMap, Fin.lastCases_last, Fin.lastCases_last]
    trans (Set.univ.pi A_obs).indicator (1 : (∀ i, Ω i) → ℝ≥0∞) (M.obsJointMap u)
    · by_cases h : M.obsJointMap u ∈ Set.univ.pi A_obs <;> simp [h]
    · exact indicator_univ_pi_one A_obs (M.obsJointMap u)
  have hcast (j : Fin N) : (M.worldRectFamily A_obs A_pot (Fin.castSucc j)).indicator
      (1 : M.poWorldSpace (Fin.castSucc j) → ℝ≥0∞) (M.poJointMap u (Fin.castSucc j)) =
        ∏ i : M.targetVars j, (A_pot j i).indicator (1 : Ω i.1 → ℝ≥0∞) (M.potOutcome j i u) := by
    rw [worldRectFamily, poJointMap, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
    trans (Set.univ.pi (A_pot j)).indicator (1 : (∀ i : M.targetVars j, Ω i.1) → ℝ≥0∞)
      (M.potJointMap j u)
    · by_cases h : M.potJointMap j u ∈ Set.univ.pi (A_pot j) <;> simp [h]
    · exact indicator_univ_pi_one (A_pot j) (M.potJointMap j u)
  simp_rw [hcast, hlast]

/-- The marginal of `M.toNWayCounterfactualProbSpace` on world `Fin.last N` recovers the joint
observed endogenous distribution `M.unitMeasure.map M.obsJointMap`. -/
theorem worldMarginal_last_map (M : PotentialOutcomesModel 𝒰 Ω N) :
    (M.toNWayCounterfactualProbSpace.worldMarginal (Fin.last N)).map
        M.poWorldLastMeasurableEquiv = M.unitMeasure.map M.obsJointMap := by
  ext s hs
  have hm₁ := M.poWorldLastMeasurableEquiv.measurable hs
  rw [Measure.map_apply M.poWorldLastMeasurableEquiv.measurable hs,
    NWayCounterfactualProbSpace.worldMarginal_apply _ _ hm₁, toNWayCounterfactualProbSpace_obs,
    Measure.map_apply M.measurable_poJointMap (measurable_pi_apply _ hm₁),
    Measure.map_apply M.measurable_obsJointMap hs]
  congr 1; ext u; simp

/-- The marginal of `M.toNWayCounterfactualProbSpace` on world `Fin.castSucc j` recovers the joint
regime-$j$ potential-outcome distribution `M.unitMeasure.map (M.potJointMap j)`. -/
theorem worldMarginal_castSucc_map (M : PotentialOutcomesModel 𝒰 Ω N) (j : Fin N) :
    (M.toNWayCounterfactualProbSpace.worldMarginal (Fin.castSucc j)).map
        (M.poWorldCastSuccMeasurableEquiv j) = M.unitMeasure.map (M.potJointMap j) := by
  ext s hs
  have hm₁ := (M.poWorldCastSuccMeasurableEquiv j).measurable hs
  rw [Measure.map_apply (M.poWorldCastSuccMeasurableEquiv j).measurable hs,
    NWayCounterfactualProbSpace.worldMarginal_apply _ _ hm₁, toNWayCounterfactualProbSpace_obs,
    Measure.map_apply M.measurable_poJointMap (measurable_pi_apply _ hm₁),
    Measure.map_apply (M.measurable_potJointMap j) hs]
  congr 1; ext u; simp

/-- Uniqueness of `M.toNWayCounterfactualProbSpace` among $(N + 1)$-way counterfactual probability
spaces agreeing on all measurable per-world product rectangles `Set.univ.pi E`. -/
theorem eq_toNWayCounterfactualProbSpace_of_pi (M : PotentialOutcomesModel 𝒰 Ω N)
    (P : FinNWayCounterfactualProbSpace (N + 1) M.poWorldSpace)
    (hpi : ∀ {E : ∀ k : Fin (N + 1), Set (M.poWorldSpace k)},
      (∀ k, MeasurableSet (E k)) →
      P.obs (Set.univ.pi E) = M.toNWayCounterfactualProbSpace.obs (Set.univ.pi E)) :
    P = M.toNWayCounterfactualProbSpace := by
  let C : Set (Set (∀ k : Fin (N + 1), M.poWorldSpace k)) :=
    Set.univ.pi '' Set.univ.pi fun k : Fin (N + 1) ↦
      {s : Set (M.poWorldSpace k) | MeasurableSet s}
  have hgen : (MeasurableSpace.pi : MeasurableSpace (∀ k : Fin (N + 1), M.poWorldSpace k)) =
      MeasurableSpace.generateFrom C := generateFrom_pi.symm
  have hC : IsPiSystem C := by
    rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ _
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq] at hE₁ hE₂
    refine ⟨fun k ↦ E₁ k ∩ E₂ k, ?_, ?_⟩
    · simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
      exact fun k ↦ (hE₁ k).inter (hE₂ k)
    · ext ω; simp [forall_and]
  ext : 1
  refine MeasureTheory.ext_of_generate_finite C hgen hC (fun S hS ↦ ?_)
    (by rw [measure_univ, measure_univ])
  rcases hS with ⟨E, hE, rfl⟩
  simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq] at hE
  exact hpi hE

private lemma pi_coord_step_eq {α : Type*} [Finite α] {Y : α → Type*}
    [∀ a, MeasurableSpace (Y a)] {Z : Type*} [MeasurableSpace Z]
    (e : Z ≃ᵐ (∀ a : α, Y a)) {μ ν : Measure Z} [IsFiniteMeasure μ]
    (hrect : ∀ A : ∀ a : α, Set (Y a), (∀ a, MeasurableSet (A a)) →
      μ (e ⁻¹' Set.univ.pi A) = ν (e ⁻¹' Set.univ.pi A)) :
    ∀ {B : Set Z}, MeasurableSet B → μ B = ν B := by
  let S : Set (Set Z) :=
    (fun A : ∀ a : α, Set (Y a) ↦ e ⁻¹' Set.univ.pi A) ''
      Set.univ.pi fun a : α ↦ {s : Set (Y a) | MeasurableSet s}
  have hgen : (inferInstance : MeasurableSpace Z) = MeasurableSpace.generateFrom S := by
    refine le_antisymm (fun B hB ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · let f : Z → ∀ a : α, Y a := e
      have hf :
          @Measurable Z (∀ a : α, Y a) (MeasurableSpace.generateFrom S) MeasurableSpace.pi f := by
        let _ : MeasurableSpace Z := MeasurableSpace.generateFrom S
        rw [← generateFrom_pi]
        refine measurable_generateFrom ?_
        rintro _ ⟨A, hA, rfl⟩
        exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩
      have hBeq : B = f ⁻¹' (e.symm ⁻¹' B) := by ext z; simp [f]
      rw [hBeq]
      exact hf (e.symm.measurable hB)
    · rintro _ ⟨A, hA, rfl⟩
      simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq] at hA
      exact e.measurable (MeasurableSet.univ_pi hA)
  have hSpi : IsPiSystem S := by
    rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq] at hA₁ hA₂
    refine ⟨fun a ↦ A₁ a ∩ A₂ a, ?_, ?_⟩
    · simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq]
      exact fun a ↦ (hA₁ a).inter (hA₂ a)
    · ext z; simp [forall_and]
  have huniv : μ Set.univ = ν Set.univ := by
    have h := hrect (fun _ ↦ Set.univ) (fun _ ↦ MeasurableSet.univ)
    have hp : e ⁻¹' Set.univ.pi (fun _ : α ↦ (Set.univ : Set (Y _))) = Set.univ := by ext z; simp
    rwa [hp] at h
  intro B hB
  have hmeas : μ = ν := MeasureTheory.ext_of_generate_finite S hgen hSpi (by
    rintro _ ⟨A, hA, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_ofPred_eq] at hA
    exact hrect A hA) huniv
  rw [hmeas]

/-- Uniqueness of `M.toNWayCounterfactualProbSpace` from the coordinate-rectangle integral formula
on `M.coordRect A_obs A_pot`. -/
theorem eq_toNWayCounterfactualProbSpace_of_coordRect (M : PotentialOutcomesModel 𝒰 Ω N)
    [Fintype I] [∀ j, Fintype (M.targetVars j)]
    (P : FinNWayCounterfactualProbSpace (N + 1) M.poWorldSpace)
    (hrect : ∀ {A_obs : ∀ i : I, Set (Ω i)} (_ : ∀ i, MeasurableSet (A_obs i))
        {A_pot : ∀ (j : Fin N) (i : M.targetVars j), Set (Ω i.1)}
        (_ : ∀ j i, MeasurableSet (A_pot j i)),
      P.obs (M.coordRect A_obs A_pot) =
        ∫⁻ u, ((∏ j : Fin N, ∏ i : M.targetVars j,
            (A_pot j i).indicator (1 : Ω i.1 → ℝ≥0∞) (M.potOutcome j i u)) *
          (∏ i : I, (A_obs i).indicator (1 : Ω i → ℝ≥0∞) (M.obsOutcome i u))) ∂M.unitMeasure) :
    P = M.toNWayCounterfactualProbSpace := by
  have hcoord : ∀ {A_obs : ∀ i : I, Set (Ω i)} (_ : ∀ i, MeasurableSet (A_obs i))
      {A_pot : ∀ (j : Fin N) (i : M.targetVars j), Set (Ω i.1)}
      (_ : ∀ j i, MeasurableSet (A_pot j i)),
      P.obs (M.coordRect A_obs A_pot) =
        M.toNWayCounterfactualProbSpace.obs (M.coordRect A_obs A_pot) :=
    fun {A_obs} hA_obs {A_pot} hA_pot ↦ by
      rw [hrect hA_obs hA_pot, M.toNWayCounterfactualProbSpace_obs_coordRect hA_obs hA_pot]
  let slice (μ : Measure (∀ k : Fin (N + 1), M.poWorldSpace k))
      (E : ∀ k : Fin (N + 1), Set (M.poWorldSpace k)) (hE : ∀ k, MeasurableSet (E k))
      (k : Fin (N + 1)) : Measure (M.poWorldSpace k) :=
    Measure.ofMeasurable
      (fun B _ ↦ μ (Set.univ.pi (Function.update E k B)))
      (by
        have hempty : Set.univ.pi (Function.update E k (∅ : Set (M.poWorldSpace k))) = ∅ := by
          ext ω; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_empty_iff_false,
            iff_false, not_forall]
          exact ⟨k, by simp⟩
        rw [hempty, measure_empty])
      (fun f hf hdisj ↦ by
        have hpi_eq : Set.univ.pi (Function.update E k (⋃ n, f n)) =
            ⋃ n, Set.univ.pi (Function.update E k (f n)) := by
          ext ω; simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_iUnion]
          refine ⟨fun h ↦ ?_, fun ⟨n, h⟩ i ↦ ?_⟩
          · obtain ⟨n, hn⟩ := by simpa using h k
            refine ⟨n, fun i ↦ ?_⟩
            by_cases hik : i = k
            · subst hik; simpa using hn
            · simpa [hik] using h i
          · by_cases hik : i = k
            · subst hik
              rw [Function.update_self, Set.mem_iUnion]
              exact ⟨n, by simpa using h i⟩
            · simpa [hik] using h i
        have hpi_disj :
            Pairwise fun m n ↦
              Disjoint (Set.univ.pi (Function.update E k (f m)))
                (Set.univ.pi (Function.update E k (f n))) := by
          intro m n hmn
          refine Set.disjoint_left.mpr fun ω hm hn ↦ ?_
          have hkm : ω k ∈ f m := by simpa using hm k
          have hkn : ω k ∈ f n := by simpa using hn k
          exact Set.disjoint_left.mp (hdisj hmn) hkm hkn
        rw [hpi_eq, measure_iUnion hpi_disj fun n ↦ MeasurableSet.univ_pi fun i ↦ by
          by_cases hik : i = k
          · subst hik; simpa using hf n
          · simpa [hik] using hE i])
  have hslice_finite (μ : Measure (∀ k : Fin (N + 1), M.poWorldSpace k)) [IsFiniteMeasure μ]
      (E : ∀ k : Fin (N + 1), Set (M.poWorldSpace k)) (hE : ∀ k, MeasurableSet (E k))
      (k : Fin (N + 1)) : IsFiniteMeasure (slice μ E hE k) :=
    ⟨by
      rw [Measure.ofMeasurable_apply _ MeasurableSet.univ]
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (measure_lt_top μ _)⟩
  have hlast_step (E : ∀ k : Fin (N + 1), Set (M.poWorldSpace k)) (hE : ∀ k, MeasurableSet (E k))
      (hbase : ∀ A_obs : ∀ i : I, Set (Ω i), (∀ i, MeasurableSet (A_obs i)) →
        P.obs (Set.univ.pi (Function.update E (Fin.last N)
          (M.poWorldLastMeasurableEquiv ⁻¹' Set.univ.pi A_obs))) =
        M.toNWayCounterfactualProbSpace.obs (Set.univ.pi (Function.update E (Fin.last N)
          (M.poWorldLastMeasurableEquiv ⁻¹' Set.univ.pi A_obs)))) :
      P.obs (Set.univ.pi E) = M.toNWayCounterfactualProbSpace.obs (Set.univ.pi E) := by
    have := hslice_finite P.obs E hE (Fin.last N)
    have h := pi_coord_step_eq M.poWorldLastMeasurableEquiv
      (μ := slice P.obs E hE (Fin.last N))
      (ν := slice M.toNWayCounterfactualProbSpace.obs E hE (Fin.last N))
      (fun A_obs hA_obs ↦ by
        have hm := M.poWorldLastMeasurableEquiv.measurable (MeasurableSet.univ_pi hA_obs)
        rw [Measure.ofMeasurable_apply _ hm, Measure.ofMeasurable_apply _ hm]
        exact hbase A_obs hA_obs) (hE (Fin.last N))
    rw [Measure.ofMeasurable_apply _ (hE (Fin.last N)),
      Measure.ofMeasurable_apply _ (hE (Fin.last N))] at h
    simpa [Function.update_eq_self] using h
  have hcast_step (E : ∀ k : Fin (N + 1), Set (M.poWorldSpace k)) (hE : ∀ k, MeasurableSet (E k))
      (j : Fin N)
      (hbase : ∀ A_pot_j : ∀ i : M.targetVars j, Set (Ω i.1),
        (∀ i, MeasurableSet (A_pot_j i)) →
        P.obs (Set.univ.pi (Function.update E (Fin.castSucc j)
          ((M.poWorldCastSuccMeasurableEquiv j) ⁻¹' Set.univ.pi A_pot_j))) =
        M.toNWayCounterfactualProbSpace.obs (Set.univ.pi (Function.update E (Fin.castSucc j)
          ((M.poWorldCastSuccMeasurableEquiv j) ⁻¹' Set.univ.pi A_pot_j)))) :
      P.obs (Set.univ.pi E) = M.toNWayCounterfactualProbSpace.obs (Set.univ.pi E) := by
    have := hslice_finite P.obs E hE (Fin.castSucc j)
    have h := pi_coord_step_eq (M.poWorldCastSuccMeasurableEquiv j)
      (μ := slice P.obs E hE (Fin.castSucc j))
      (ν := slice M.toNWayCounterfactualProbSpace.obs E hE (Fin.castSucc j))
      (fun A_pot_j hA_pot_j ↦ by
        have hm := (M.poWorldCastSuccMeasurableEquiv j).measurable
          (MeasurableSet.univ_pi hA_pot_j)
        rw [Measure.ofMeasurable_apply _ hm, Measure.ofMeasurable_apply _ hm]
        exact hbase A_pot_j hA_pot_j) (hE (Fin.castSucc j))
    rw [Measure.ofMeasurable_apply _ (hE (Fin.castSucc j)),
      Measure.ofMeasurable_apply _ (hE (Fin.castSucc j))] at h
    simpa [Function.update_eq_self] using h
  have h_ind : ∀ m : ℕ, m ≤ N →
      ∀ F : ∀ k : Fin (N + 1), Set (M.poWorldSpace k),
        (∀ k, MeasurableSet (F k)) →
        (∀ j : Fin N, m ≤ j.1 →
          ∃ A_j : ∀ i : M.targetVars j, Set (Ω i.1),
            (∀ i, MeasurableSet (A_j i)) ∧
            F (Fin.castSucc j) = (M.poWorldCastSuccMeasurableEquiv j) ⁻¹' Set.univ.pi A_j) →
        P.obs (Set.univ.pi F) = M.toNWayCounterfactualProbSpace.obs (Set.univ.pi F) := by
    intro m hm
    induction m with
    | zero =>
      intro F hF htail
      choose A_pot hA_pot hF_pot using fun j : Fin N ↦ htail j (Nat.zero_le j.1)
      refine hlast_step F hF fun A_obs hA_obs ↦ ?_
      have hfam : Function.update F (Fin.last N)
          (M.poWorldLastMeasurableEquiv ⁻¹' Set.univ.pi A_obs) =
          M.worldRectFamily A_obs A_pot := by
        funext k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp [worldRectFamily]
        · simp [worldRectFamily, hF_pot j]
      rw [hfam]
      exact hcoord hA_obs hA_pot
    | succ m ih =>
      intro F hF htail
      have hm' : m < N := Nat.lt_of_succ_le hm
      let j₀ : Fin N := ⟨m, hm'⟩
      refine hcast_step F hF j₀ fun A_pot_j hA_pot_j ↦ ?_
      let F' := Function.update F (Fin.castSucc j₀)
        ((M.poWorldCastSuccMeasurableEquiv j₀) ⁻¹' Set.univ.pi A_pot_j)
      refine ih (Nat.le_of_lt hm') F' (fun k ↦ by
        by_cases hk : k = Fin.castSucc j₀
        · subst hk
          simpa [F'] using (M.poWorldCastSuccMeasurableEquiv j₀).measurable
            (MeasurableSet.univ_pi hA_pot_j)
        · simpa [F', hk] using hF k) fun j hj ↦ ?_
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        exact ⟨A_pot_j, hA_pot_j, by simp [F']⟩
      · have hjgt : m + 1 ≤ j.1 :=
          Nat.succ_le_of_lt (lt_of_le_of_ne hj fun h ↦ hjj₀ (Fin.ext h.symm))
        obtain ⟨A_j, hA_j, hFj⟩ := htail j hjgt
        exact ⟨A_j, hA_j, by
          simp [F', Function.update_of_ne (Fin.castSucc_inj.not.mpr hjj₀), hFj]⟩
  refine M.eq_toNWayCounterfactualProbSpace_of_pi P fun {E} hE ↦ ?_
  exact h_ind N le_rfl E hE fun j hj ↦ absurd hj (not_le_of_gt j.isLt)

/-- Construct a `PotentialOutcomesModel` from explicit regime treatment variable subsets
`treatVars : Fin N → Set I`, regime treatment assignments `treatVal`, target variable subsets
`targetVars : Fin N → Set I`, observed outcomes `obsOutcome`, and potential outcome functions
`potOutcome`. -/
def ofRegimeSubscripts (μ : Measure 𝒰) [IsProbabilityMeasure μ]
    (obsOutcome : ∀ i : I, 𝒰 → Ω i) (measurable_obsOutcome : ∀ i : I, Measurable (obsOutcome i))
    (treatVars : Fin N → Set I) (treatVal : ∀ j : Fin N, ∀ i : treatVars j, Ω i.1)
    (targetVars : Fin N → Set I)
    (potOutcome : ∀ (j : Fin N), (∀ k : treatVars j, Ω k.1) → ∀ (i : targetVars j), 𝒰 → Ω i.1)
    (measurable_potOutcome : ∀ (j : Fin N) (i : targetVars j),
      Measurable (potOutcome j (treatVal j) i)) :
    PotentialOutcomesModel 𝒰 Ω N where
  unitMeasure := μ
  obsOutcome := obsOutcome
  measurable_obsOutcome := measurable_obsOutcome
  targetVars := targetVars
  potOutcome j i := potOutcome j (treatVal j) i
  measurable_potOutcome := measurable_potOutcome

@[simp] theorem ofRegimeSubscripts_obsOutcome (μ : Measure 𝒰) [IsProbabilityMeasure μ]
    (obsOutcome : ∀ i : I, 𝒰 → Ω i) (measurable_obsOutcome : ∀ i : I, Measurable (obsOutcome i))
    (treatVars : Fin N → Set I) (treatVal : ∀ j : Fin N, ∀ i : treatVars j, Ω i.1)
    (targetVars : Fin N → Set I)
    (potOutcome : ∀ (j : Fin N), (∀ k : treatVars j, Ω k.1) → ∀ (i : targetVars j), 𝒰 → Ω i.1)
    (measurable_potOutcome : ∀ (j : Fin N) (i : targetVars j),
      Measurable (potOutcome j (treatVal j) i)) :
    (ofRegimeSubscripts μ obsOutcome measurable_obsOutcome treatVars treatVal targetVars
      potOutcome measurable_potOutcome).obsOutcome = obsOutcome := rfl

@[simp] theorem ofRegimeSubscripts_potOutcome (μ : Measure 𝒰) [IsProbabilityMeasure μ]
    (obsOutcome : ∀ i : I, 𝒰 → Ω i) (measurable_obsOutcome : ∀ i : I, Measurable (obsOutcome i))
    (treatVars : Fin N → Set I) (treatVal : ∀ j : Fin N, ∀ i : treatVars j, Ω i.1)
    (targetVars : Fin N → Set I)
    (potOutcome : ∀ (j : Fin N), (∀ k : treatVars j, Ω k.1) → ∀ (i : targetVars j), 𝒰 → Ω i.1)
    (measurable_potOutcome : ∀ (j : Fin N) (i : targetVars j),
      Measurable (potOutcome j (treatVal j) i)) :
    (ofRegimeSubscripts μ obsOutcome measurable_obsOutcome treatVars treatVal targetVars
      potOutcome measurable_potOutcome).potOutcome =
        fun j i ↦ potOutcome j (treatVal j) i := rfl

end General

end PotentialOutcomesModel

/-! ### 3. Binary-Treatment $3$-Way Specialization and Concrete Population Witness -/

/-- Endogenous variable index (`treatment` or `outcome`) for binary-treatment models. -/
inductive BinaryPOVar | treatment | outcome deriving DecidableEq
instance instFintypeBinaryPOVar : Fintype BinaryPOVar :=
  ⟨{.treatment, .outcome}, fun x ↦ by cases x <;> simp⟩

/-- Endogenous fiber assigning `ULift Bool` to `treatment` and `β` to `outcome`. -/
abbrev BinaryPOFiber (β : Type u) : BinaryPOVar → Type u
  | .treatment => ULift.{u} Bool
  | .outcome => β
instance instMeasurableSpaceBinaryPOFiber {β : Type*} [MeasurableSpace β] :
    ∀ v : BinaryPOVar, MeasurableSpace (BinaryPOFiber β v)
  | .treatment => ⊤
  | .outcome => ‹MeasurableSpace β›

/-- Canonical $2$-regime ($3$-world) `PotentialOutcomesModel` associated with a binary treatment
`A : 𝒰 → Bool` and potential outcomes `Y : Bool → 𝒰 → β` under SUTVA consistency
(`obsOutcome .outcome = ProbabilityTheory.realizedOutcome A Y`). -/
def PotentialOutcomesModel.ofBinaryTreatment {𝒰 β : Type*} [MeasurableSpace 𝒰] [MeasurableSpace β]
    (μ : Measure 𝒰) [IsProbabilityMeasure μ] (A : 𝒰 → Bool) (Y : Bool → 𝒰 → β)
    (hA : Measurable A) (hY₀ : Measurable (Y false)) (hY₁ : Measurable (Y true)) :
    PotentialOutcomesModel 𝒰 (BinaryPOFiber β) 2 where
  unitMeasure := μ
  obsOutcome v := match v with
    | .treatment => fun u ↦ ULift.up (A u)
    | .outcome => ProbabilityTheory.realizedOutcome A Y
  measurable_obsOutcome v := match v with
    | .treatment => fun s _ ↦ hA (MeasurableSet.of_discrete (s := ULift.up ⁻¹' s))
    | .outcome => hA.realizedOutcome hY₀ hY₁
  targetVars := fun _ ↦ {.outcome}
  potOutcome j i := match i with | ⟨.outcome, _⟩ => Y (decide (j = 1))
  measurable_potOutcome j i := match i with | ⟨.outcome, _⟩ => by fin_cases j <;> simp [hY₀, hY₁]

section BinaryTreatmentAPI
variable {𝒰 β : Type*} [MeasurableSpace 𝒰] [MeasurableSpace β]

/-- Observed treatment value extracted from world `Fin.last 2` of `ofBinaryTreatment`. -/
def binaryObsTreatment {μ : Measure 𝒰} [IsProbabilityMeasure μ] {A : 𝒰 → Bool} {Y : Bool → 𝒰 → β}
    {hA : Measurable A} {hY₀ : Measurable (Y false)} {hY₁ : Measurable (Y true)}
    (ω : ∀ k : Fin 3,
      (PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poWorldSpace k) : Bool :=
  ((PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poWorldLastMeasurableEquiv
    (ω (Fin.last 2)) .treatment).down

/-- Observed outcome value extracted from world `Fin.last 2` of `ofBinaryTreatment`. -/
def binaryObsOutcome {μ : Measure 𝒰} [IsProbabilityMeasure μ] {A : 𝒰 → Bool} {Y : Bool → 𝒰 → β}
    {hA : Measurable A} {hY₀ : Measurable (Y false)} {hY₁ : Measurable (Y true)}
    (ω : ∀ k : Fin 3,
      (PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poWorldSpace k) : β :=
  (PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poWorldLastMeasurableEquiv
    (ω (Fin.last 2)) .outcome

/-- Potential outcome value under regime `j : Fin 2` (`0` = `false`, `1` = `true`) extracted from
world `Fin.castSucc j` of `ofBinaryTreatment`. -/
def binaryPotOutcome {μ : Measure 𝒰} [IsProbabilityMeasure μ] {A : 𝒰 → Bool} {Y : Bool → 𝒰 → β}
    {hA : Measurable A} {hY₀ : Measurable (Y false)} {hY₁ : Measurable (Y true)} (j : Fin 2)
    (ω : ∀ k : Fin 3,
      (PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poWorldSpace k) : β :=
  (PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poWorldCastSuccMeasurableEquiv j
    (ω (Fin.castSucc j)) ⟨.outcome, rfl⟩

@[simp] theorem binaryObsTreatment_poJointMap {μ : Measure 𝒰} [IsProbabilityMeasure μ]
    {A : 𝒰 → Bool} {Y : Bool → 𝒰 → β} {hA : Measurable A} {hY₀ : Measurable (Y false)}
    {hY₁ : Measurable (Y true)} (u : 𝒰) :
    binaryObsTreatment
        ((PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poJointMap u) = A u := by
  dsimp only [binaryObsTreatment]
  rw [PotentialOutcomesModel.poWorldLastMeasurableEquiv_poJointMap]; rfl

@[simp] theorem binaryObsOutcome_poJointMap {μ : Measure 𝒰} [IsProbabilityMeasure μ]
    {A : 𝒰 → Bool} {Y : Bool → 𝒰 → β} {hA : Measurable A} {hY₀ : Measurable (Y false)}
    {hY₁ : Measurable (Y true)} (u : 𝒰) :
    binaryObsOutcome
        ((PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poJointMap u) =
      ProbabilityTheory.realizedOutcome A Y u := by
  dsimp only [binaryObsOutcome]
  rw [PotentialOutcomesModel.poWorldLastMeasurableEquiv_poJointMap]; rfl

@[simp] theorem binaryPotOutcome_poJointMap {μ : Measure 𝒰} [IsProbabilityMeasure μ]
    {A : 𝒰 → Bool} {Y : Bool → 𝒰 → β} {hA : Measurable A} {hY₀ : Measurable (Y false)}
    {hY₁ : Measurable (Y true)} (j : Fin 2) (u : 𝒰) :
    binaryPotOutcome j
        ((PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁).poJointMap u) =
      Y (decide (j = 1)) u := by
  dsimp only [binaryPotOutcome]
  rw [PotentialOutcomesModel.poWorldCastSuccMeasurableEquiv_poJointMap]; rfl

/-- SUTVA consistency in the induced $3$-way counterfactual probability space: conditioning on
`{binaryObsTreatment = false}` (resp. `true`) makes the observed outcome event conditionally
almost surely equal to the world-`0` (resp. world-`1`) potential-outcome event whenever the
stratum has nonzero probability. -/
theorem ofBinaryTreatment_consistency (μ : Measure 𝒰) [IsProbabilityMeasure μ]
    (A : 𝒰 → Bool) (Y : Bool → 𝒰 → β) (hA : Measurable A) (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) {B : Set β} (hB : MeasurableSet B) :
    let M := PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁
    let P := M.toNWayCounterfactualProbSpace.obs
    (μ {u | A u = false} ≠ 0 →
      CondAlmostSureEq P {ω | binaryObsTreatment ω = false}
        {ω | binaryObsOutcome ω ∈ B} {ω | binaryPotOutcome 0 ω ∈ B}) ∧
    (μ {u | A u = true} ≠ 0 →
      CondAlmostSureEq P {ω | binaryObsTreatment ω = true}
        {ω | binaryObsOutcome ω ∈ B} {ω | binaryPotOutcome 1 ω ∈ B}) := by
  intro M P
  have hmULift : @Measurable (BinaryPOFiber β .treatment) Bool ⊤ inferInstance ULift.down :=
    fun _ _ ↦ trivial
  have hmTr : Measurable (binaryObsTreatment (μ := μ) (A := A) (Y := Y)
      (hA := hA) (hY₀ := hY₀) (hY₁ := hY₁)) :=
    hmULift.comp ((measurable_pi_apply BinaryPOVar.treatment).comp
      (M.poWorldLastMeasurableEquiv.measurable.comp (measurable_pi_apply (Fin.last 2))))
  have hmObs : MeasurableSet {ω | binaryObsOutcome (μ := μ) (A := A) (Y := Y)
      (hA := hA) (hY₀ := hY₀) (hY₁ := hY₁) ω ∈ B} :=
    ((measurable_pi_apply BinaryPOVar.outcome).comp
      (M.poWorldLastMeasurableEquiv.measurable.comp (measurable_pi_apply (Fin.last 2)))) hB
  have hgen (j : Fin 2) (hj : μ {u | A u = decide (j = 1)} ≠ 0) :
      CondAlmostSureEq P {ω | binaryObsTreatment ω = decide (j = 1)}
        {ω | binaryObsOutcome ω ∈ B} {ω | binaryPotOutcome j ω ∈ B} := by
    have hmG : MeasurableSet {ω | binaryObsTreatment (μ := μ) (A := A) (Y := Y)
        (hA := hA) (hY₀ := hY₀) (hY₁ := hY₁) ω = decide (j = 1)} :=
      hmTr (measurableSet_singleton _)
    have hmPot : MeasurableSet {ω | binaryPotOutcome (μ := μ) (A := A) (Y := Y)
        (hA := hA) (hY₀ := hY₀) (hY₁ := hY₁) j ω ∈ B} :=
      ((measurable_pi_apply (⟨BinaryPOVar.outcome, rfl⟩ : M.targetVars j)).comp
        ((M.poWorldCastSuccMeasurableEquiv j).measurable.comp
          (measurable_pi_apply (Fin.castSucc j)))) hB
    rw [condAlmostSureEq_iff_inter_eq_zero hmG]
    refine ⟨?_, ?_⟩
    · dsimp only [P]
      rw [PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs,
        Measure.map_apply M.measurable_poJointMap hmG]
      have hpreG : M.poJointMap ⁻¹' {ω | binaryObsTreatment ω = decide (j = 1)} =
          {u | A u = decide (j = 1)} := by ext u; simp [M]
      rw [hpreG]; exact hj
    · dsimp only [P]
      rw [PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs,
        Measure.map_apply M.measurable_poJointMap (hmG.inter (hmObs.symmDiff hmPot))]
      suffices hempty : M.poJointMap ⁻¹' ({ω | binaryObsTreatment ω = decide (j = 1)} ∩
          symmDiff {ω | binaryObsOutcome ω ∈ B} {ω | binaryPotOutcome j ω ∈ B}) = ∅ by
        rw [hempty, measure_empty]
      ext u; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hu
      have hAu : A u = decide (j = 1) := by simpa [M] using hu
      have heq : binaryObsOutcome (M.poJointMap u) = binaryPotOutcome j (M.poJointMap u) := by
        dsimp only [M]
        rw [binaryObsOutcome_poJointMap, binaryPotOutcome_poJointMap]
        fin_cases j
        · exact ProbabilityTheory.realizedOutcome_of_eq_false Y hAu
        · exact ProbabilityTheory.realizedOutcome_of_eq_true Y hAu
      simp [Set.mem_symmDiff, heq]
  exact ⟨hgen 0, hgen 1⟩

/-- Reading the average treatment effect directly off the single $3$-way counterfactual
probability measure without introducing interventional measure changes. -/
theorem ofBinaryTreatment_avgTreatmentEffect (μ : Measure 𝒰) [IsProbabilityMeasure μ]
    (A : 𝒰 → Bool) (Y : Bool → 𝒰 → ℝ) (hA : Measurable A) (hY₀ : Measurable (Y false))
    (hY₁ : Measurable (Y true)) :
    let M := PotentialOutcomesModel.ofBinaryTreatment μ A Y hA hY₀ hY₁
    ProbabilityTheory.avgTreatmentEffect Y μ =
      ∫ ω, (binaryPotOutcome 1 ω - binaryPotOutcome 0 ω)
        ∂M.toNWayCounterfactualProbSpace.obs := by
  intro M
  have hmPot (j : Fin 2) : Measurable (binaryPotOutcome (μ := μ) (A := A) (Y := Y)
      (hA := hA) (hY₀ := hY₀) (hY₁ := hY₁) j) :=
    (measurable_pi_apply (⟨BinaryPOVar.outcome, rfl⟩ : M.targetVars j)).comp
      ((M.poWorldCastSuccMeasurableEquiv j).measurable.comp
        (measurable_pi_apply (Fin.castSucc j)))
  have hdiff : Measurable (fun ω ↦ binaryPotOutcome (μ := μ) (A := A) (Y := Y)
      (hA := hA) (hY₀ := hY₀) (hY₁ := hY₁) 1 ω - binaryPotOutcome 0 ω) :=
    (hmPot 1).sub (hmPot 0)
  rw [ProbabilityTheory.avgTreatmentEffect_def,
    PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs,
    integral_map M.measurable_poJointMap.aemeasurable hdiff.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  simp [M]

end BinaryTreatmentAPI

/-- Uniform probability measure on the four-unit population `Fin 4`. -/
noncomputable def concreteFourUnitMeasure : Measure (Fin 4) :=
  ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0 + ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 1 +
    ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 2 + ((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac 3
instance instIsProbabilityMeasureConcreteFourUnitMeasure :
    IsProbabilityMeasure concreteFourUnitMeasure := ⟨by
  simp only [concreteFourUnitMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  norm_cast; norm_num⟩

/-- Binary treatment assignment on `Fin 4` (`false` on units `0, 1`, `true` on units `2, 3`). -/
def concreteFourUnitTreatment : Fin 4 → Bool | 0 | 1 => false | 2 | 3 => true

/-- Real-valued potential outcomes on `Fin 4` with heterogeneous unit effects. -/
def concreteFourUnitPotOutcome : Bool → Fin 4 → ℝ
  | false, 0 | false, 2 => 0 | false, 1 | false, 3 => 2
  | true, 0 => 1 | true, 1 => 5 | true, 2 => 3 | true, 3 => 7

/-- Concrete four-unit binary-treatment potential outcomes model inducing a $3$-way counterfactual
probability space. -/
noncomputable def concreteFourUnitPOModel :
    PotentialOutcomesModel (Fin 4) (BinaryPOFiber ℝ) 2 :=
  PotentialOutcomesModel.ofBinaryTreatment concreteFourUnitMeasure concreteFourUnitTreatment
    concreteFourUnitPotOutcome .of_discrete .of_discrete .of_discrete

/-- Non-vacuity and structural properties of `concreteFourUnitPOModel`: both treatment strata have
probability `1 / 2`, SUTVA conditional consistency holds in both strata, the average treatment
effect equals `3`, and the two potential-outcome worlds `(1, 0)` are not synchronised. -/
theorem concreteFourUnitPOModel_properties :
    concreteFourUnitMeasure {u | concreteFourUnitTreatment u = false} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      concreteFourUnitMeasure {u | concreteFourUnitTreatment u = true} = ((1 / 2 : ℝ≥0) : ℝ≥0∞) ∧
      (∀ ⦃B : Set ℝ⦄, MeasurableSet B →
        CondAlmostSureEq concreteFourUnitPOModel.toNWayCounterfactualProbSpace.obs
          {ω | binaryObsTreatment ω = false}
          {ω | binaryObsOutcome ω ∈ B} {ω | binaryPotOutcome 0 ω ∈ B}) ∧
      (∀ ⦃B : Set ℝ⦄, MeasurableSet B →
        CondAlmostSureEq concreteFourUnitPOModel.toNWayCounterfactualProbSpace.obs
          {ω | binaryObsTreatment ω = true}
          {ω | binaryObsOutcome ω ∈ B} {ω | binaryPotOutcome 1 ω ∈ B}) ∧
      ProbabilityTheory.avgTreatmentEffect concreteFourUnitPotOutcome
        concreteFourUnitMeasure = 3 ∧
      ¬ (concreteFourUnitPOModel.toTwoWorldSpace (Fin.castSucc 1)
          (Fin.castSucc 0)).WorldsSynchronised := by
  have hfalse : concreteFourUnitMeasure {u | concreteFourUnitTreatment u = false} =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simp only [concreteFourUnitMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ .of_discrete, Set.indicator_apply, Set.mem_ofPred_eq,
      concreteFourUnitTreatment, Pi.one_apply, smul_eq_mul, ↓reduceIte, Bool.true_eq_false]
    norm_cast; norm_num
  have htrue : concreteFourUnitMeasure {u | concreteFourUnitTreatment u = true} =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    simp only [concreteFourUnitMeasure, add_apply, smul_apply,
      Measure.dirac_apply' _ .of_discrete, Set.indicator_apply, Set.mem_ofPred_eq,
      concreteFourUnitTreatment, Pi.one_apply, smul_eq_mul, ↓reduceIte, Bool.false_eq_true]
    norm_cast; norm_num
  have hate : ProbabilityTheory.avgTreatmentEffect concreteFourUnitPotOutcome
      concreteFourUnitMeasure = 3 := by
    rw [ProbabilityTheory.avgTreatmentEffect_def, concreteFourUnitMeasure]
    have hfin (u : Fin 4) : IsFiniteMeasure (((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac u) :=
      ⟨by simp [smul_apply]⟩
    have hi (u : Fin 4) : Integrable (fun ω ↦ concreteFourUnitPotOutcome true ω -
        concreteFourUnitPotOutcome false ω) (((1 / 4 : ℝ≥0) : ℝ≥0∞) • Measure.dirac u) := by
      have := hfin u; exact Integrable.of_finite
    rw [integral_add_measure ((hi 0).add_measure (hi 1) |>.add_measure (hi 2)) (hi 3),
      integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
      integral_add_measure (hi 0) (hi 1)]
    simp only [integral_smul_measure, integral_dirac, ENNReal.coe_toReal, smul_eq_mul,
      concreteFourUnitPotOutcome]
    norm_num
  refine ⟨hfalse, htrue,
    fun B hB ↦ (ofBinaryTreatment_consistency _ _ _ _ _ _ hB).1
      (by rw [hfalse]; norm_cast; norm_num),
    fun B hB ↦ (ofBinaryTreatment_consistency _ _ _ _ _ _ hB).2
      (by rw [htrue]; norm_cast; norm_num),
    hate, fun hsync ↦ ?_⟩
  let M := concreteFourUnitPOModel
  let e₀ := M.poWorldCastSuccMeasurableEquiv 0
  let e₁ := M.poWorldCastSuccMeasurableEquiv 1
  let A₁ : Set (M.poWorldSpace (Fin.castSucc 1)) := {x | e₁ x ⟨.outcome, rfl⟩ = (1 : ℝ)}
  have hA₁m : MeasurableSet A₁ :=
    ((measurable_pi_apply (⟨BinaryPOVar.outcome, rfl⟩ : M.targetVars 1)).comp e₁.measurable)
      (measurableSet_singleton (1 : ℝ))
  obtain ⟨F, hF, hAE⟩ := sigmaDeterminedBy_iff.mp (sigmaSynchronised_iff.mp hsync).1
    (measurableSet_factualSigma_iff.mpr ⟨A₁, hA₁m, rfl⟩)
  obtain ⟨B₀, hB₀m, rfl⟩ := measurableSet_counterfactualSigma_iff.mp hF
  rw [almostSureEq_iff] at hAE
  let proj (ω : ∀ k : Fin 3, M.poWorldSpace k) :
      M.poWorldSpace (Fin.castSucc 1) × M.poWorldSpace (Fin.castSucc 0) :=
    (ω (Fin.castSucc 1), ω (Fin.castSucc 0))
  have hproj : Measurable proj := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have hsymm : MeasurableSet (symmDiff (A₁ ×ˢ (Set.univ : Set (M.poWorldSpace (Fin.castSucc 0))))
      ((Set.univ : Set (M.poWorldSpace (Fin.castSucc 1))) ×ˢ B₀)) :=
    (hA₁m.prod MeasurableSet.univ).symmDiff (MeasurableSet.univ.prod hB₀m)
  dsimp only [PotentialOutcomesModel.toTwoWorldSpace] at hAE
  rw [Measure.map_apply hproj hsymm, PotentialOutcomesModel.toNWayCounterfactualProbSpace_obs,
    Measure.map_apply M.measurable_poJointMap (hproj hsymm)] at hAE
  have hw0_eq : M.poJointMap 2 (Fin.castSucc 0) = M.poJointMap 0 (Fin.castSucc 0) := by
    apply e₀.injective; ext ⟨v, hv⟩; rcases v with _ | _
    · cases hv
    · dsimp only [e₀]
      rw [M.poWorldCastSuccMeasurableEquiv_poJointMap,
        M.poWorldCastSuccMeasurableEquiv_poJointMap]
      rfl
  have hu0 : M.poJointMap 0 (Fin.castSucc 1) ∈ A₁ := by
    change e₁ (M.poJointMap 0 (Fin.castSucc 1)) ⟨.outcome, rfl⟩ = (1 : ℝ)
    rw [M.poWorldCastSuccMeasurableEquiv_poJointMap]; rfl
  have hu2 : M.poJointMap 2 (Fin.castSucc 1) ∉ A₁ := by
    change e₁ (M.poJointMap 2 (Fin.castSucc 1)) ⟨.outcome, rfl⟩ ≠ (1 : ℝ)
    rw [M.poWorldCastSuccMeasurableEquiv_poJointMap]
    change concreteFourUnitPotOutcome true 2 ≠ 1
    norm_num [concreteFourUnitPotOutcome]
  have hpos (u : Fin 4) : concreteFourUnitMeasure {u} ≠ 0 := by
    fin_cases u <;>
      simp [concreteFourUnitMeasure, add_apply, smul_apply, Measure.dirac_apply' _ .of_discrete]
  by_cases hb : M.poJointMap 0 (Fin.castSucc 0) ∈ B₀
  · have hmem2 : (2 : Fin 4) ∈ M.poJointMap ⁻¹' (proj ⁻¹' symmDiff (A₁ ×ˢ Set.univ)
        (Set.univ ×ˢ B₀)) :=
      Or.inr ⟨⟨trivial, by dsimp only [proj]; rwa [hw0_eq]⟩, fun h ↦ hu2 h.1⟩
    exact hpos 2 (measure_mono_null (Set.singleton_subset_iff.mpr hmem2) hAE)
  · have hmem0 : (0 : Fin 4) ∈ M.poJointMap ⁻¹' (proj ⁻¹' symmDiff (A₁ ×ˢ Set.univ)
        (Set.univ ×ˢ B₀)) := Or.inl ⟨⟨hu0, trivial⟩, fun h ↦ hb h.2⟩
    exact hpos 0 (measure_mono_null (Set.singleton_subset_iff.mpr hmem0) hAE)

end Papers.arxiv_2601_00507
