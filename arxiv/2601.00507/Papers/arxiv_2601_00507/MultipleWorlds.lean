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

public import Papers.arxiv_2601_00507.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Multiple Worlds: $N$-Way Counterfactual Probability and Causal Spaces

This module formalizes Section 5 and the Appendix C proof of the $N$-way
intervention closure theorem (`Sections/Proofs.tex`, lines 49–80)
of Junhyung Park, Fanny Yang, and Thomas Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, on
canonical `Mathlib` product measurable spaces and `ProbabilityTheory.CausalSpace` carriers under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2601_00507.NWayCounterfactualProbSpace`,
  `Papers.arxiv_2601_00507.FinNWayCounterfactualProbSpace`,
  `Papers.arxiv_2601_00507.nwayProbWorldSigma`,
  `Papers.arxiv_2601_00507.NWayCounterfactualProbSpace.worldMarginal`,
  `Papers.arxiv_2601_00507.NWayCounterfactualProbSpace.uniqueEquiv`, and
  `Papers.arxiv_2601_00507.finOneCounterfactualProbSpaceEquiv`: $N$-way counterfactual
  probability spaces, world sub-$\sigma$-algebras $\mathscr{H}^j$, marginals, and $1$-way bridge.
- `Papers.arxiv_2601_00507.NWayCoord`, `Papers.arxiv_2601_00507.NWayFiber`,
  `Papers.arxiv_2601_00507.nwayWorldCoords`, `Papers.arxiv_2601_00507.nwayWorldSigma`,
  `Papers.arxiv_2601_00507.nwayCurryMeasurableEquiv`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace`,
  `Papers.arxiv_2601_00507.FinNWayCounterfactualCausalSpace`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.hasNoCausalEffectSigma_compl`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.toNWayCounterfactualProbSpace`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.uniqueEquivCausalSpace`, and
  `Papers.arxiv_2601_00507.finOneNWayConfigEquiv`: $N$-way counterfactual causal spaces,
  no-effect characterization, forgetful projection, and $1$-way bridge.
- `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.intervene`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.intervene_kernel_empty`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.intervene_no_cross_world_effect`,
`Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.intervene_kernel_inter_eq_indicator_mul`,
  and `Papers.arxiv_2601_00507.thm_nway_interventions`: stochastic interventions and closure.
- `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.ofObs`,
  `Papers.arxiv_2601_00507.NWayCounterfactualCausalSpace.ofWorldMechanisms`,
  `Papers.arxiv_2601_00507.binaryTwoWorldCausalSpace`, and
  `Papers.arxiv_2601_00507.binaryTwoWorldCausalSpace_hasActiveCausalEffect`: constructors and
  concrete binary two-world witness with active within-world causal effect.

## Source correspondence

Corresponds to `Sections/Multiple.tex` and
`Sections/Proofs.tex` (lines 49–80):
- ,
   (and line 16 $1$-way remark):
  `NWayCounterfactualProbSpace`, `FinNWayCounterfactualProbSpace`, `nwayProbWorldSigma`,
  `NWayCounterfactualProbSpace.worldMarginal`, `NWayCounterfactualProbSpace.uniqueEquiv`,
  `finOneCounterfactualProbSpaceEquiv`.
- ,
   (,
  , , and
  line 49 $1$-way remark): `NWayCoord`, `NWayFiber`, `nwayWorldCoords`, `nwayWorldSigma`,
  `nwayCurryMeasurableEquiv`, `NWayCounterfactualCausalSpace`, `FinNWayCounterfactualCausalSpace`,
  `NWayCounterfactualCausalSpace.hasNoCausalEffectSigma_compl`,
  `NWayCounterfactualCausalSpace.toNWayCounterfactualProbSpace`,
  `NWayCounterfactualCausalSpace.uniqueEquivCausalSpace`, `finOneNWayConfigEquiv`.
- , :
  `NWayCounterfactualCausalSpace.intervene`,
  `NWayCounterfactualCausalSpace.intervene_kernel_empty`,
  `NWayCounterfactualCausalSpace.intervene_no_cross_world_effect`,
  `NWayCounterfactualCausalSpace.intervene_kernel_inter_eq_indicator_mul`,
  `thm_nway_interventions`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. $N$-Way Counterfactual Probability Spaces -/

section NWayProbabilitySpaces

/-- An **$N$-way counterfactual probability space** $(\Omega, \mathscr{H}, \mathbb{P})$ over a
world-index type `J` and per-world measurable outcome spaces `Ω : J → Type*`, consisting of a
joint probability measure `obs` on `(∀ j : J, Ω j, MeasurableSpace.pi)`. -/
@[ext]
structure NWayCounterfactualProbSpace {J : Type*} (Ω : J → Type*)
    [∀ j, MeasurableSpace (Ω j)] where
  /-- Joint observational probability measure $\mathbb{P}$ across all worlds `∀ j, Ω j`. -/
  obs : Measure (∀ j, Ω j)
  /-- Proof that `obs` is a probability measure. -/
  isProbabilityMeasure_obs : IsProbabilityMeasure obs := by infer_instance

/-- Finite-world specialization of `NWayCounterfactualProbSpace` over `J = Fin N`. -/
abbrev FinNWayCounterfactualProbSpace (N : ℕ) (Ω : Fin N → Type*)
    [∀ j, MeasurableSpace (Ω j)] : Type _ :=
  NWayCounterfactualProbSpace Ω

section ProbWorldSigma

variable {J : Type*} (Ω : J → Type*) [m : ∀ j, MeasurableSpace (Ω j)]

/-- World-`j` cylinder sub-$\sigma$-algebra $\mathscr{H}^j$ on `∀ i : J, Ω i`. -/
@[instance_reducible]
def nwayProbWorldSigma (j : J) : MeasurableSpace (∀ i, Ω i) :=
  cylinderEvents {j}

/-- `nwayProbWorldSigma Ω j` equals the pullback of `m j` along projection `fun ω ↦ ω j`. -/
theorem nwayProbWorldSigma_eq_comap (j : J) :
    nwayProbWorldSigma Ω j = MeasurableSpace.comap (fun ω : ∀ i, Ω i ↦ ω j) (m j) := by
  simp [nwayProbWorldSigma, cylinderEvents]

/-- Every `nwayProbWorldSigma Ω j` is a sub-$\sigma$-algebra of `MeasurableSpace.pi`. -/
theorem nwayProbWorldSigma_le_pi (j : J) : nwayProbWorldSigma Ω j ≤ MeasurableSpace.pi :=
  cylinderEvents_le_pi

/-- Over a single world `[Unique J]`, `nwayProbWorldSigma Ω default` is `MeasurableSpace.pi`. -/
@[simp]
theorem nwayProbWorldSigma_unique [Unique J] :
    nwayProbWorldSigma Ω (default : J) = MeasurableSpace.pi := by
  have huniv : ({(default : J)} : Set J) = Set.univ := by ext j; simp [Unique.eq_default j]
  rw [nwayProbWorldSigma, huniv, cylinderEvents_univ]

end ProbWorldSigma

namespace NWayCounterfactualProbSpace

variable {J : Type*} {Ω : J → Type*} [∀ j, MeasurableSpace (Ω j)]

/-- `P.obs` is a probability measure on `∀ j, Ω j`. -/
instance instIsProbabilityMeasureObs (P : NWayCounterfactualProbSpace Ω) :
    IsProbabilityMeasure P.obs :=
  P.isProbabilityMeasure_obs

/-- Marginal probability measure of `P` on world `j`, pushing `P.obs` forward along `ω ↦ ω j`. -/
noncomputable def worldMarginal (P : NWayCounterfactualProbSpace Ω) (j : J) : Measure (Ω j) :=
  P.obs.map (fun ω ↦ ω j)

@[simp, grind =]
theorem worldMarginal_apply (P : NWayCounterfactualProbSpace Ω) (j : J) {A : Set (Ω j)}
    (hA : MeasurableSet A) :
    P.worldMarginal j A = P.obs ((fun ω : ∀ i, Ω i ↦ ω j) ⁻¹' A) :=
  Measure.map_apply (measurable_pi_apply j) hA

/-- Each world marginal `P.worldMarginal j` is a probability measure on `Ω j`. -/
instance instIsProbabilityMeasureWorldMarginal (P : NWayCounterfactualProbSpace Ω) (j : J) :
    IsProbabilityMeasure (P.worldMarginal j) := by
  dsimp only [worldMarginal]; infer_instance

variable (Ω) in
/-- Equivalence between $1$-way counterfactual probability spaces over `[Unique J]` and
unrestricted probability measures on `Ω default`. -/
noncomputable def uniqueEquiv [Unique J] :
    NWayCounterfactualProbSpace Ω ≃ {P : Measure (Ω default) // IsProbabilityMeasure P} where
  toFun P := ⟨P.worldMarginal default, inferInstance⟩
  invFun Q :=
    { obs := Q.1.map (MeasurableEquiv.piUnique Ω).symm
      isProbabilityMeasure_obs := by have : IsProbabilityMeasure Q.1 := Q.2; infer_instance }
  left_inv P := by
    ext A hA
    change (P.obs.map (MeasurableEquiv.piUnique Ω)).map
      (MeasurableEquiv.piUnique Ω).symm A = P.obs A
    rw [Measure.map_map (MeasurableEquiv.piUnique Ω).symm.measurable
      (MeasurableEquiv.piUnique Ω).measurable]
    have hid : (MeasurableEquiv.piUnique Ω).symm ∘ MeasurableEquiv.piUnique Ω = id :=
      funext (MeasurableEquiv.piUnique Ω).symm_apply_apply
    rw [hid, Measure.map_id]
  right_inv Q := by
    apply Subtype.ext
    change (Q.1.map (MeasurableEquiv.piUnique Ω).symm).map (MeasurableEquiv.piUnique Ω) = Q.1
    rw [Measure.map_map (MeasurableEquiv.piUnique Ω).measurable
      (MeasurableEquiv.piUnique Ω).symm.measurable]
    have hid : MeasurableEquiv.piUnique Ω ∘ (MeasurableEquiv.piUnique Ω).symm = id :=
      funext (MeasurableEquiv.piUnique Ω).apply_symm_apply
    rw [hid, Measure.map_id]

end NWayCounterfactualProbSpace

/-- Equivalence between `FinNWayCounterfactualProbSpace 1 (fun _ ↦ Ω₀)` and unrestricted
probability measures on `Ω₀`. -/
noncomputable def finOneCounterfactualProbSpaceEquiv (Ω₀ : Type*) [MeasurableSpace Ω₀] :
    FinNWayCounterfactualProbSpace 1 (fun _ ↦ Ω₀) ≃
      {P : Measure Ω₀ // IsProbabilityMeasure P} :=
  NWayCounterfactualProbSpace.uniqueEquiv (fun _ : Fin 1 ↦ Ω₀)

end NWayProbabilitySpaces

/-! ### 2. $N$-Way Counterfactual Causal Spaces -/

section NWayCausalSpaces

/-- Combined coordinate index type $\bigsqcup_{j : J} T_j$ across all worlds `j : J`. -/
abbrev NWayCoord {J : Type*} (T : J → Type*) : Type _ := Σ j : J, T j

/-- Coordinate outcome fiber $E(j, t)$ at combined coordinate `p = ⟨j, t⟩ : NWayCoord T`. -/
abbrev NWayFiber {J : Type*} {T : J → Type*} (E : ∀ j, T j → Type*) (p : NWayCoord T) : Type _ :=
  E p.1 p.2

section WorldCoordsSigma

variable {J : Type*} {T : J → Type*} (E : ∀ j, T j → Type*) [m : ∀ j t, MeasurableSpace (E j t)]

/-- Subset of combined coordinates $T^j = \{p \mid p.1 = j\}$ belonging to world `j`. -/
def nwayWorldCoords (T : J → Type*) (j : J) : Set (NWayCoord T) := {p | p.1 = j}

@[simp, grind =]
theorem mem_nwayWorldCoords {p : NWayCoord T} {j : J} :
    p ∈ nwayWorldCoords T j ↔ p.1 = j := Iff.rfl

/-- Distinct worlds have disjoint coordinate subsets. -/
theorem disjoint_nwayWorldCoords {j₁ j₂ : J} (hne : j₁ ≠ j₂) :
    Disjoint (nwayWorldCoords T j₁) (nwayWorldCoords T j₂) :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)

/-- The world coordinate sets partition `NWayCoord T`. -/
@[simp]
theorem iUnion_nwayWorldCoords (T : J → Type*) :
    (⋃ j : J, nwayWorldCoords T j) = Set.univ := by ext p; simp

/-- Over a single world `[Unique J]`, `nwayWorldCoords T default` is `Set.univ`. -/
@[simp]
theorem nwayWorldCoords_unique [Unique J] (T : J → Type*) :
    nwayWorldCoords T (default : J) = Set.univ := by ext p; simp [Unique.eq_default p.1]

/-- World-`j` cylinder sub-$\sigma$-algebra $\mathscr{H}^j = \mathscr{H}_{T^j}$ on the combined
product space `∀ p : NWayCoord T, NWayFiber E p`. -/
@[instance_reducible]
def nwayWorldSigma (j : J) : MeasurableSpace (∀ p : NWayCoord T, NWayFiber E p) :=
  cylinderEvents (nwayWorldCoords T j)

/-- Every `nwayWorldSigma E j` is a sub-$\sigma$-algebra of `MeasurableSpace.pi`. -/
theorem nwayWorldSigma_le_pi (j : J) : nwayWorldSigma E j ≤ MeasurableSpace.pi :=
  cylinderEvents_le_pi

/-- Over a single world `[Unique J]`, `nwayWorldSigma E default` equals `MeasurableSpace.pi`. -/
@[simp]
theorem nwayWorldSigma_unique [Unique J] :
    nwayWorldSigma E (default : J) = MeasurableSpace.pi := by
  rw [nwayWorldSigma, nwayWorldCoords_unique, cylinderEvents_univ]

/-- Canonical currying measurable equivalence between `∀ p : NWayCoord T, NWayFiber E p` and the
iterated world-by-component product space `∀ j : J, ∀ t : T j, E j t`. -/
def nwayCurryMeasurableEquiv :
    (∀ p : NWayCoord T, NWayFiber E p) ≃ᵐ (∀ j : J, ∀ t : T j, E j t) :=
  MeasurableEquiv.piCurry E

@[simp]
theorem nwayCurryMeasurableEquiv_apply (ω : ∀ p : NWayCoord T, NWayFiber E p) (j : J) (t : T j) :
    nwayCurryMeasurableEquiv E ω j t = ω ⟨j, t⟩ := rfl

@[simp]
theorem nwayCurryMeasurableEquiv_symm_apply (ω : ∀ j : J, ∀ t : T j, E j t) (p : NWayCoord T) :
    (nwayCurryMeasurableEquiv E).symm ω p = ω p.1 p.2 := rfl

/-- Pulling back `nwayProbWorldSigma` along `nwayCurryMeasurableEquiv E` recovers
`nwayWorldSigma E j`. -/
theorem comap_nwayCurryMeasurableEquiv_nwayProbWorldSigma (j : J) :
    MeasurableSpace.comap (nwayCurryMeasurableEquiv E)
      (nwayProbWorldSigma (fun i ↦ ∀ t : T i, E i t) j) = nwayWorldSigma E j := by
  rw [nwayProbWorldSigma_eq_comap, MeasurableSpace.comap_comp]
  change MeasurableSpace.comap
    (fun ω : ∀ p : NWayCoord T, NWayFiber E p ↦ fun t : T j ↦ ω ⟨j, t⟩)
    (⨆ t : T j, MeasurableSpace.comap (fun x : ∀ t' : T j, E j t' ↦ x t) (m j t)) =
    nwayWorldSigma E j
  rw [MeasurableSpace.comap_iSup, nwayWorldSigma, cylinderEvents]
  refine le_antisymm (iSup_le fun t ↦ ?_) (iSup₂_le fun p hp ↦ ?_)
  · rw [MeasurableSpace.comap_comp]
    exact le_iSup₂_of_le (⟨j, t⟩ : NWayCoord T) rfl le_rfl
  · cases p with
    | mk i t =>
      cases hp; dsimp only
      refine le_trans ?_ (le_iSup (fun t' : T i ↦
        MeasurableSpace.comap
          (fun ω : ∀ p : NWayCoord T, NWayFiber E p ↦ fun t₁ : T i ↦ ω ⟨i, t₁⟩)
          (MeasurableSpace.comap (fun x : ∀ t₁ : T i, E i t₁ ↦ x t') (m i t'))) t)
      rw [MeasurableSpace.comap_comp]; exact le_rfl

end WorldCoordsSigma

/-- An **$N$-way counterfactual causal space** $(\Omega, \mathscr{H}, \mathbb{P}, \mathbb{K})$
over a world-index type `J`, per-world coordinate index sets `T : J → Type*`, and coordinate
outcome spaces `E : ∀ j, T j → Type*`: a `ProbabilityTheory.CausalSpace (NWayFiber E)` satisfying
the **no cross-world causal effect** axiom. -/
@[ext]
structure NWayCounterfactualCausalSpace {J : Type*} {T : J → Type*}
    (E : ∀ j, T j → Type*) [∀ j t, MeasurableSpace (E j t)] extends
    CausalSpace (NWayFiber E) where
  /-- No cross-world causal effect: for every world `j`, configuration `ω`, intervention set `S`,
  and event `A` in `nwayWorldSigma E j`, `kernel S ω A = kernel (S ∩ nwayWorldCoords T j) ω A`. -/
  no_cross_world_effect :
    ∀ (j : J) (ω : ∀ p : NWayCoord T, NWayFiber E p) (S : Set (NWayCoord T))
      {A : Set (∀ p : NWayCoord T, NWayFiber E p)},
      MeasurableSet[nwayWorldSigma E j] A →
      toCausalSpace.kernel S ω A = toCausalSpace.kernel (S ∩ nwayWorldCoords T j) ω A

/-- Finite-world specialization of `NWayCounterfactualCausalSpace` over `J = Fin N`. -/
abbrev FinNWayCounterfactualCausalSpace (N : ℕ) {T : Fin N → Type*}
    (E : ∀ j, T j → Type*) [∀ j t, MeasurableSpace (E j t)] : Type _ :=
  NWayCounterfactualCausalSpace E

namespace NWayCounterfactualCausalSpace

section BasicAPI

variable {J : Type*} {T : J → Type*} {E : ∀ j, T j → Type*} [∀ j t, MeasurableSpace (E j t)]

/-- In any $N$-way counterfactual causal space, the coordinates `(nwayWorldCoords T j)ᶜ` outside
world `j` have no causal effect on `nwayWorldSigma E j`. -/
theorem hasNoCausalEffectSigma_compl (C : NWayCounterfactualCausalSpace E) (j : J) :
    C.toCausalSpace.HasNoCausalEffectSigma (nwayWorldCoords T j)ᶜ (nwayWorldSigma E j) := by
  rw [CausalSpace.hasNoCausalEffectSigma_iff]
  intro A hA
  rw [CausalSpace.hasNoCausalEffect_iff]
  intro S ω
  have hsdiff : S \ (nwayWorldCoords T j)ᶜ = S ∩ nwayWorldCoords T j := by ext p; simp
  rw [C.no_cross_world_effect j ω S hA, C.toCausalSpace.kernel_eq_of_eq hsdiff ω]

/-- Coordinates outside world `j` never have an active causal effect on `nwayWorldSigma E j`. -/
theorem not_hasActiveCausalEffectSigma_compl (C : NWayCounterfactualCausalSpace E) (j : J) :
    ¬ C.toCausalSpace.HasActiveCausalEffectSigma (nwayWorldCoords T j)ᶜ (nwayWorldSigma E j) :=
  (C.hasNoCausalEffectSigma_compl j).not_hasActiveCausalEffectSigma

/-- Equivalence between the no cross-world causal effect condition on `CausalSpace (NWayFiber E)`
and `HasNoCausalEffectSigma (nwayWorldCoords T j)ᶜ (nwayWorldSigma E j)` for every `j : J`. -/
theorem noCrossWorldEffect_iff_forall_hasNoCausalEffectSigma (C₀ : CausalSpace (NWayFiber E)) :
    (∀ (j : J) (ω : ∀ p : NWayCoord T, NWayFiber E p) (S : Set (NWayCoord T))
      {A : Set (∀ p : NWayCoord T, NWayFiber E p)},
      MeasurableSet[nwayWorldSigma E j] A →
      C₀.kernel S ω A = C₀.kernel (S ∩ nwayWorldCoords T j) ω A) ↔
      ∀ j : J, C₀.HasNoCausalEffectSigma (nwayWorldCoords T j)ᶜ (nwayWorldSigma E j) := by
  have hsdiff : ∀ (j : J) (S : Set (NWayCoord T)),
      S \ (nwayWorldCoords T j)ᶜ = S ∩ nwayWorldCoords T j := fun j S ↦ by ext p; simp
  refine ⟨fun h j ↦ ?_, fun h j ω S {A} hA ↦ ?_⟩
  · rw [CausalSpace.hasNoCausalEffectSigma_iff]; intro A hA
    rw [CausalSpace.hasNoCausalEffect_iff]; intro S ω
    rw [h j ω S hA, C₀.kernel_eq_of_eq (hsdiff j S) ω]
  · have hj := (CausalSpace.hasNoCausalEffectSigma_iff.mp (h j)) hA
    rw [CausalSpace.hasNoCausalEffect_iff.mp hj S ω, C₀.kernel_eq_of_eq (hsdiff j S) ω]

/-- Constructor building an `NWayCounterfactualCausalSpace` from `HasNoCausalEffectSigma` on the
complement of each world's coordinate set. -/
def ofHasNoCausalEffectSigma (C₀ : CausalSpace (NWayFiber E))
    (h : ∀ j : J, C₀.HasNoCausalEffectSigma (nwayWorldCoords T j)ᶜ (nwayWorldSigma E j)) :
    NWayCounterfactualCausalSpace E where
  toCausalSpace := C₀
  no_cross_world_effect := (noCrossWorldEffect_iff_forall_hasNoCausalEffectSigma C₀).mpr h

/-- Intervening on a coordinate set `S` disjoint from world `j` leaves probabilities of events in
`nwayWorldSigma E j` equal to `C.obs`. -/
theorem kernel_eq_obs_of_disjoint (C : NWayCounterfactualCausalSpace E) {j : J}
    {S : Set (NWayCoord T)} (hS : Disjoint S (nwayWorldCoords T j))
    (ω : ∀ p : NWayCoord T, NWayFiber E p) {A : Set (∀ p : NWayCoord T, NWayFiber E p)}
    (hA : MeasurableSet[nwayWorldSigma E j] A) :
    C.toCausalSpace.kernel S ω A = C.obs A := by
  rw [C.no_cross_world_effect j ω S hA,
    C.toCausalSpace.kernel_eq_of_eq hS.inter_eq ω, C.toCausalSpace.kernel_empty_apply]

/-- Forgetful projection from an $N$-way counterfactual causal space to its underlying $N$-way
counterfactual probability space by discarding the causal mechanism and currying coordinates. -/
noncomputable def toNWayCounterfactualProbSpace (C : NWayCounterfactualCausalSpace E) :
    NWayCounterfactualProbSpace (fun j ↦ ∀ t : T j, E j t) where
  obs := C.obs.map (nwayCurryMeasurableEquiv E)

@[simp, grind =]
theorem toNWayCounterfactualProbSpace_obs (C : NWayCounterfactualCausalSpace E) :
    C.toNWayCounterfactualProbSpace.obs = C.obs.map (nwayCurryMeasurableEquiv E) := rfl

/-- Over a single world `[Unique J]`, every `CausalSpace (NWayFiber E)` satisfies the no
cross-world causal effect axiom without further restrictions. -/
def ofUnique [Unique J] (C₀ : CausalSpace (NWayFiber E)) : NWayCounterfactualCausalSpace E where
  toCausalSpace := C₀
  no_cross_world_effect j ω S {_} _ := by
    have hj : j = default := Unique.eq_default j; subst hj
    rw [nwayWorldCoords_unique, C₀.kernel_eq_of_eq (Set.inter_univ S) ω]

variable (E) in
/-- Equivalence between $1$-way counterfactual causal spaces over `[Unique J]` and ordinary causal
spaces on `NWayFiber E`. -/
def uniqueEquivCausalSpace [Unique J] :
    NWayCounterfactualCausalSpace E ≃ CausalSpace (NWayFiber E) where
  toFun C := C.toCausalSpace
  invFun C₀ := ofUnique C₀
  left_inv C := by cases C; rfl
  right_inv _ := rfl

end BasicAPI

/-! ### 3. Interventions and Closure of $N$-Way Counterfactual Causal Spaces -/

section Interventions

variable {J : Type*} {T : J → Type*} {E : ∀ j, T j → Type*} [∀ j t, MeasurableSpace (E j t)]
  (C : NWayCounterfactualCausalSpace E) (U : Set (NWayCoord T))
  (Q : @Measure (∀ p : NWayCoord T, NWayFiber E p) (cylinderEvents U))
  [@IsProbabilityMeasure _ (cylinderEvents U) Q]

/-- Trivial-intervention axiom for the post-intervention causal mechanism: intervening on `∅`
after `(U, Q)` yields the intervention measure `C.toCausalSpace.interveneObs U Q`. -/
theorem intervene_kernel_empty (ω : ∀ p : NWayCoord T, NWayFiber E p) :
    C.toCausalSpace.interveneKernel U Q ∅ ω = C.toCausalSpace.interveneObs U Q :=
  (C.toCausalSpace.intervene U Q).kernel_empty ω

/-- Preservation of the no cross-world causal effect axiom under stochastic interventions:
for every world `j`, configuration `ω`, set `S`, and world-`j` event `A`,
`interveneKernel U Q S ω A = interveneKernel U Q (S ∩ nwayWorldCoords T j) ω A`. -/
theorem intervene_no_cross_world_effect (j : J) (ω : ∀ p : NWayCoord T, NWayFiber E p)
    (S : Set (NWayCoord T)) {A : Set (∀ p : NWayCoord T, NWayFiber E p)}
    (hA : MeasurableSet[nwayWorldSigma E j] A) :
    C.toCausalSpace.interveneKernel U Q S ω A =
      C.toCausalSpace.interveneKernel U Q (S ∩ nwayWorldCoords T j) ω A := by
  have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
  rw [C.toCausalSpace.interveneKernel_apply U Q S ω hAm,
    C.toCausalSpace.interveneKernel_apply U Q (S ∩ nwayWorldCoords T j) ω hAm]
  have hset : (S ∪ U) ∩ nwayWorldCoords T j =
      ((S ∩ nwayWorldCoords T j) ∪ U) ∩ nwayWorldCoords T j := by
    ext p; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
  have hcongr : ∀ ω' : ∀ p : NWayCoord T, NWayFiber E p,
      C.toCausalSpace.kernel (S ∪ U) (patchConfig S ω ω') A =
        C.toCausalSpace.kernel ((S ∩ nwayWorldCoords T j) ∪ U)
          (patchConfig (S ∩ nwayWorldCoords T j) ω ω') A := fun ω' ↦ by
    rw [C.no_cross_world_effect j (patchConfig S ω ω') (S ∪ U) hA,
      C.no_cross_world_effect j (patchConfig (S ∩ nwayWorldCoords T j) ω ω')
        ((S ∩ nwayWorldCoords T j) ∪ U) hA,
      C.toCausalSpace.kernel_eq_of_eq hset (patchConfig S ω ω')]
    refine congrArg (· A) (C.toCausalSpace.kernel_congr fun p hp ↦ ?_)
    by_cases hpS : p ∈ S
    · have hpSj : p ∈ S ∩ nwayWorldCoords T j := ⟨hpS, hp.2⟩
      rw [patchConfig_of_mem ω ω' hpS, patchConfig_of_mem ω ω' hpSj]
    · have hpnot : p ∉ S ∩ nwayWorldCoords T j := fun h ↦ hpS h.1
      rw [patchConfig_of_notMem ω ω' hpS, patchConfig_of_notMem ω ω' hpnot]
  simp_rw [hcongr]

/-- Interventional-determinism axiom for the post-intervention causal mechanism on
`cylinderEvents S` events `A` and measurable events `B`. -/
theorem intervene_kernel_inter_eq_indicator_mul (S : Set (NWayCoord T))
    (ω : ∀ p : NWayCoord T, NWayFiber E p) {A B : Set (∀ p : NWayCoord T, NWayFiber E p)}
    (hA : MeasurableSet[cylinderEvents S] A) (hB : MeasurableSet B) :
    C.toCausalSpace.interveneKernel U Q S ω (A ∩ B) =
      A.indicator 1 ω * C.toCausalSpace.interveneKernel U Q S ω B :=
  (C.toCausalSpace.intervene U Q).kernel_inter_eq_indicator_mul S ω hA hB

/-- **Intervention on $\mathscr{H}_U$ via $\mathbb{Q}$** in an $N$-way counterfactual causal
space, producing the intervened $N$-way counterfactual causal space. -/
noncomputable def intervene : NWayCounterfactualCausalSpace E where
  toCausalSpace := C.toCausalSpace.intervene U Q
  no_cross_world_effect j ω S {_} hA := C.intervene_no_cross_world_effect U Q j ω S hA

@[simp, grind =]
theorem intervene_toCausalSpace :
    (C.intervene U Q).toCausalSpace = C.toCausalSpace.intervene U Q := rfl

@[simp, grind =]
theorem intervene_obs : (C.intervene U Q).obs = C.toCausalSpace.interveneObs U Q := rfl

@[simp, grind =]
theorem intervene_kernel (S : Set (NWayCoord T)) :
    (C.intervene U Q).kernel S = C.toCausalSpace.interveneKernel U Q S := rfl

end Interventions

end NWayCounterfactualCausalSpace

/-- **Closure of $N$-way counterfactual causal mechanisms under interventions**: for any $N$-way
counterfactual causal space `C`, coordinate subset `U`, and probability measure `Q` on
`cylinderEvents U`, `C.toCausalSpace.interveneKernel U Q` satisfies all three axioms of $N$-way
counterfactual causal spaces with respect to `C.toCausalSpace.interveneObs U Q`. -/
theorem thm_nway_interventions {J : Type*} {T : J → Type*} {E : ∀ j, T j → Type*}
    [∀ j t, MeasurableSpace (E j t)] (C : NWayCounterfactualCausalSpace E) (U : Set (NWayCoord T))
    (Q : @Measure (∀ p : NWayCoord T, NWayFiber E p) (cylinderEvents U))
    [@IsProbabilityMeasure _ (cylinderEvents U) Q] :
    (∀ ω : ∀ p : NWayCoord T, NWayFiber E p,
      C.toCausalSpace.interveneKernel U Q ∅ ω = C.toCausalSpace.interveneObs U Q) ∧
    (∀ (j : J) (ω : ∀ p : NWayCoord T, NWayFiber E p) (S : Set (NWayCoord T))
      {A : Set (∀ p : NWayCoord T, NWayFiber E p)}, MeasurableSet[nwayWorldSigma E j] A →
      C.toCausalSpace.interveneKernel U Q S ω A =
        C.toCausalSpace.interveneKernel U Q (S ∩ nwayWorldCoords T j) ω A) ∧
    (∀ (S : Set (NWayCoord T)) (ω : ∀ p : NWayCoord T, NWayFiber E p)
      {A B : Set (∀ p : NWayCoord T, NWayFiber E p)},
      MeasurableSet[cylinderEvents S] A → MeasurableSet B →
      C.toCausalSpace.interveneKernel U Q S ω (A ∩ B) =
        A.indicator 1 ω * C.toCausalSpace.interveneKernel U Q S ω B) :=
  ⟨C.intervene_kernel_empty U Q, C.intervene_no_cross_world_effect U Q,
   C.intervene_kernel_inter_eq_indicator_mul U Q⟩

/-! ### 4. Multi-World Constructors and Concrete Non-Degenerate Binary Witness -/

/-- Measurable equivalence between `Fin 1`-world configurations and single-world configurations on
`∀ t : T₀, E₀ t`. -/
def finOneNWayConfigEquiv {T₀ : Type*} (E₀ : T₀ → Type*) [∀ t, MeasurableSpace (E₀ t)] :
    (∀ p : NWayCoord (fun _ : Fin 1 ↦ T₀), NWayFiber (fun _ : Fin 1 ↦ E₀) p) ≃ᵐ
      (∀ t : T₀, E₀ t) where
  toFun ω t := ω ⟨0, t⟩
  invFun x p := x p.2
  left_inv ω := funext fun ⟨j, _⟩ ↦ by fin_cases j; rfl
  right_inv _ := rfl
  measurable_toFun :=
    measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (⟨0, t⟩ : NWayCoord (fun _ : Fin 1 ↦ T₀))
  measurable_invFun := measurable_pi_iff.mpr fun p ↦ measurable_pi_apply p.2

private lemma measurable_patchConfig_pi_right {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (S : Set ι) (ω : ∀ i, X i) :
    Measurable (patchConfig S ω) := by
  rw [measurable_pi_iff]; intro i
  by_cases hi : i ∈ S
  · simp [funext fun ω' ↦ patchConfig_of_mem ω ω' hi]
  · simpa [funext fun ω' ↦ patchConfig_of_notMem ω ω' hi] using measurable_pi_apply i

section WorldMechanisms

variable {J : Type*} {T : J → Type*} {E : ∀ j, T j → Type*} [∀ j t, MeasurableSpace (E j t)]
  {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
  (mech : ∀ (j : J) (_ : Set (T j)), (∀ t : T j, E j t) → Ξ → ∀ t : T j, E j t)

/-- Joint interventional response map across all worlds induced by per-world mechanisms `mech`. -/
def nwayJointResp (S : Set (NWayCoord T)) (ω : ∀ p : NWayCoord T, NWayFiber E p) (ξ : Ξ)
    (p : NWayCoord T) : NWayFiber E p :=
  mech p.1 {t | (⟨p.1, t⟩ : NWayCoord T) ∈ S} (fun t ↦ ω ⟨p.1, t⟩) ξ p.2

/-- Joint measurability of `nwayJointResp mech S` from `(cylinderEvents S).prod mΞ` into `pi`. -/
lemma measurable_nwayJointResp
    (hmech_meas : ∀ (j : J) (R : Set (T j)) (t : T j),
      @Measurable ((∀ t', E j t') × Ξ) (E j t) ((cylinderEvents R).prod mΞ) _
        (fun q ↦ mech j R q.1 q.2 t))
    (S : Set (NWayCoord T)) :
    @Measurable ((∀ p : NWayCoord T, NWayFiber E p) × Ξ) (∀ p : NWayCoord T, NWayFiber E p)
      ((cylinderEvents S).prod mΞ) MeasurableSpace.pi (fun q ↦ nwayJointResp mech S q.1 q.2) := by
  refine (@measurable_pi_iff _ _ _ ((cylinderEvents S).prod mΞ) _ _).mpr fun ⟨j, t⟩ ↦ ?_
  let R : Set (T j) := {t' : T j | (⟨j, t'⟩ : NWayCoord T) ∈ S}
  have hm1 : @Measurable ((∀ p : NWayCoord T, NWayFiber E p) × Ξ) (∀ t', E j t')
      ((cylinderEvents S).prod mΞ) (cylinderEvents R) (fun q t' ↦ q.1 ⟨j, t'⟩) :=
    (@measurable_cylinderEvents_iff ((∀ p : NWayCoord T, NWayFiber E p) × Ξ) (T j) (E j)
      ((cylinderEvents S).prod mΞ) _ R _).mpr fun t' ht' _ hB ↦
      (@measurable_fst _ _ (cylinderEvents S) mΞ)
        (measurable_cylinderEvent_apply (i := (⟨j, t'⟩ : NWayCoord T)) ht' hB)
  have hproj : @Measurable ((∀ p : NWayCoord T, NWayFiber E p) × Ξ) ((∀ t', E j t') × Ξ)
      ((cylinderEvents S).prod mΞ) ((cylinderEvents R).prod mΞ)
      (fun q ↦ (fun t' ↦ q.1 ⟨j, t'⟩, q.2)) :=
    @Measurable.prodMk _ ((cylinderEvents S).prod mΞ) _ _ (cylinderEvents R) mΞ _ _
      hm1 (@measurable_snd _ _ (cylinderEvents S) mΞ)
  exact fun _ hB ↦ hproj (hmech_meas j R t hB)

/-- Markov causal kernel pushing an exogenous measure `μ` forward along `nwayJointResp mech S`. -/
noncomputable def nwayMechKernel (μ : Measure Ξ)
    (hmech_meas : ∀ (j : J) (R : Set (T j)) (t : T j),
      @Measurable ((∀ t', E j t') × Ξ) (E j t) ((cylinderEvents R).prod mΞ) _
        (fun q ↦ mech j R q.1 q.2 t))
    (S : Set (NWayCoord T)) :
    @Kernel (∀ p : NWayCoord T, NWayFiber E p) (∀ p : NWayCoord T, NWayFiber E p)
      (cylinderEvents S) MeasurableSpace.pi :=
  (@Kernel.deterministic _ _ ((cylinderEvents S).prod mΞ) MeasurableSpace.pi
    (fun q ↦ nwayJointResp mech S q.1 q.2) (measurable_nwayJointResp mech hmech_meas S)) ∘ₖ
    (@Kernel.id _ (cylinderEvents S) ×ₖ @Kernel.const _ _ (cylinderEvents S) mΞ μ)

theorem nwayMechKernel_apply (μ : Measure Ξ) [IsProbabilityMeasure μ]
    (hmech_meas : ∀ (j : J) (R : Set (T j)) (t : T j),
      @Measurable ((∀ t', E j t') × Ξ) (E j t) ((cylinderEvents R).prod mΞ) _
        (fun q ↦ mech j R q.1 q.2 t))
    (S : Set (NWayCoord T)) (ω : ∀ p : NWayCoord T, NWayFiber E p)
    {D : Set (∀ p : NWayCoord T, NWayFiber E p)} (hD : MeasurableSet D) :
    nwayMechKernel mech μ hmech_meas S ω D = μ (nwayJointResp mech S ω ⁻¹' D) := by
  let κdet := @Kernel.deterministic _ _ ((cylinderEvents S).prod mΞ) MeasurableSpace.pi
    (fun q ↦ nwayJointResp mech S q.1 q.2) (measurable_nwayJointResp mech hmech_meas S)
  let κμ := @Kernel.const (∀ p : NWayCoord T, NWayFiber E p) Ξ (cylinderEvents S) mΞ μ
  have : @IsMarkovKernel _ _ (cylinderEvents S) mΞ κμ := ⟨fun _ ↦ inferInstance⟩
  have hins : @Measurable Ξ ((∀ p : NWayCoord T, NWayFiber E p) × Ξ) mΞ
      ((cylinderEvents S).prod mΞ) (fun ξ ↦ (ω, ξ)) :=
    @measurable_prodMk_left _ _ (cylinderEvents S) mΞ ω
  have hright : Measurable (nwayJointResp mech S ω) :=
    fun _ hB ↦ hins (measurable_nwayJointResp mech hmech_meas S hB)
  change (κdet ∘ₖ (@Kernel.id _ (cylinderEvents S) ×ₖ κμ)) ω D = _
  rw [Kernel.comp_apply' _ _ _ hD, Kernel.lintegral_id_prod (Kernel.measurable_coe κdet hD) κμ ω]
  simp only [κdet, κμ, Kernel.const_apply, Kernel.deterministic_apply, Measure.dirac_apply' _ hD]
  exact lintegral_indicator_one (hright hD)

end WorldMechanisms

namespace NWayCounterfactualCausalSpace

section Constructors

variable {J : Type*} {T : J → Type*} {E : ∀ j, T j → Type*} [∀ j t, MeasurableSpace (E j t)]

/-- Canonical clamp-and-resample $N$-way counterfactual causal space induced by any observational
probability measure `P` on `∀ p : NWayCoord T, NWayFiber E p`. -/
noncomputable def ofObs (P : Measure (∀ p : NWayCoord T, NWayFiber E p))
    [IsProbabilityMeasure P] : NWayCounterfactualCausalSpace E where
  toCausalSpace := CausalSpace.ofObs P
  no_cross_world_effect j ω S {A} hA := by
    have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
    rw [CausalSpace.ofObs_kernel_apply, CausalSpace.ofObs_kernel_apply,
      Measure.map_apply (measurable_patchConfig_pi_right S ω) hAm,
      Measure.map_apply (measurable_patchConfig_pi_right (S ∩ nwayWorldCoords T j) ω) hAm]
    congr 1; ext ω'
    refine mem_of_measurableSet_cylinderEvents hA fun p hp ↦ ?_
    by_cases hpS : p ∈ S
    · have hpSj : p ∈ S ∩ nwayWorldCoords T j := ⟨hpS, hp⟩
      rw [patchConfig_of_mem ω ω' hpS, patchConfig_of_mem ω ω' hpSj]
    · have hpnot : p ∉ S ∩ nwayWorldCoords T j := fun h ↦ hpS h.1
      rw [patchConfig_of_notMem ω ω' hpS, patchConfig_of_notMem ω ω' hpnot]

@[simp]
theorem ofObs_obs (P : Measure (∀ p : NWayCoord T, NWayFiber E p)) [IsProbabilityMeasure P] :
    (ofObs (E := E) P).obs = P := rfl

/-- Multi-world structural-mechanism constructor: given an exogenous probability space `(Ξ, μ)`
and per-world interventional response maps `mech j R x ξ` clamping `R` to `x` and reducing at
`R = ∅` to `obsLaw j ξ`, pushing `μ` forward yields an $N$-way counterfactual causal space. -/
noncomputable def ofWorldMechanisms {Ξ : Type*} [mΞ : MeasurableSpace Ξ]
    (μ : Measure Ξ) [IsProbabilityMeasure μ] (obsLaw : ∀ j : J, Ξ → ∀ t : T j, E j t)
    (hobs_meas : ∀ (j : J) (t : T j), Measurable (fun ξ ↦ obsLaw j ξ t))
    (mech : ∀ (j : J) (_ : Set (T j)), (∀ t : T j, E j t) → Ξ → ∀ t : T j, E j t)
    (hmech_meas : ∀ (j : J) (R : Set (T j)) (t : T j),
      @Measurable ((∀ t', E j t') × Ξ) (E j t) ((cylinderEvents R).prod mΞ) _
        (fun q ↦ mech j R q.1 q.2 t))
    (hmech_empty : ∀ (j : J) (x : ∀ t : T j, E j t) (ξ : Ξ), mech j ∅ x ξ = obsLaw j ξ)
    (hmech_clamp : ∀ (j : J) (R : Set (T j)) (x : ∀ t : T j, E j t) (ξ : Ξ) {t : T j},
      t ∈ R → mech j R x ξ t = x t) :
    NWayCounterfactualCausalSpace E where
  obs := μ.map (fun ξ (p : NWayCoord T) ↦ obsLaw p.1 ξ p.2)
  kernel := nwayMechKernel mech μ hmech_meas
  isMarkovKernel_kernel S := by
    have : @IsMarkovKernel _ _ (cylinderEvents S) mΞ
        (@Kernel.const (∀ p : NWayCoord T, NWayFiber E p) Ξ (cylinderEvents S) mΞ μ) :=
      ⟨fun _ ↦ inferInstance⟩
    dsimp only [nwayMechKernel]; infer_instance
  kernel_empty ω := by
    ext D hD
    have hobs : Measurable (fun (ξ : Ξ) (p : NWayCoord T) ↦ obsLaw p.1 ξ p.2) :=
      measurable_pi_iff.mpr fun p ↦ hobs_meas p.1 p.2
    rw [nwayMechKernel_apply mech μ hmech_meas ∅ ω hD, Measure.map_apply hobs hD]
    have hresp : nwayJointResp mech ∅ ω = fun ξ (p : NWayCoord T) ↦ obsLaw p.1 ξ p.2 := by
      ext ξ p
      have hempty : ({t : T p.1 | (⟨p.1, t⟩ : NWayCoord T) ∈ (∅ : Set _)} : Set (T p.1)) = ∅ := by
        ext t; simp
      dsimp only [nwayJointResp]; rw [hempty, hmech_empty]
    rw [hresp]
  kernel_inter_eq_indicator_mul S ω {A B} hA hB := by
    rw [nwayMechKernel_apply mech μ hmech_meas S ω ((cylinderEvents_le_pi A hA).inter hB),
      nwayMechKernel_apply mech μ hmech_meas S ω hB]
    have hmem : ∀ ξ : Ξ, nwayJointResp mech S ω ξ ∈ A ↔ ω ∈ A := fun ξ ↦
      mem_of_measurableSet_cylinderEvents hA fun ⟨j, t⟩ hp ↦ by
        dsimp only [nwayJointResp]
        exact hmech_clamp j {t' | (⟨j, t'⟩ : NWayCoord T) ∈ S} (fun t' ↦ ω ⟨j, t'⟩) ξ hp
    by_cases hω : ω ∈ A
    · have hpre : nwayJointResp mech S ω ⁻¹' A = Set.univ := by ext ξ; simp [hmem ξ, hω]
      simp [Set.preimage_inter, hpre, hω]
    · have hpre : nwayJointResp mech S ω ⁻¹' A = ∅ := by ext ξ; simp [hmem ξ, hω]
      simp [Set.preimage_inter, hpre, hω]
  no_cross_world_effect j ω S {A} hA := by
    have hAm : MeasurableSet A := cylinderEvents_le_pi A hA
    rw [nwayMechKernel_apply mech μ hmech_meas S ω hAm,
      nwayMechKernel_apply mech μ hmech_meas (S ∩ nwayWorldCoords T j) ω hAm]
    congr 1; ext ξ
    refine mem_of_measurableSet_cylinderEvents hA fun ⟨i, t⟩ hp ↦ ?_
    cases hp
    have hset : ({t' : T i | (⟨i, t'⟩ : NWayCoord T) ∈ S ∩ nwayWorldCoords T i} :
        Set (T i)) = {t' : T i | (⟨i, t'⟩ : NWayCoord T) ∈ S} := by ext t'; simp
    dsimp only [nwayJointResp]; rw [hset]

end Constructors

end NWayCounterfactualCausalSpace

/-- Every $N$-way counterfactual probability space lifts canonically via clamp-and-resample to an
$N$-way counterfactual causal space whose underlying probability space is the original one. -/
noncomputable def NWayCounterfactualProbSpace.toCounterfactualCausalSpace {J : Type*}
    {T : J → Type*} {E : ∀ j, T j → Type*} [∀ j t, MeasurableSpace (E j t)]
    (P : NWayCounterfactualProbSpace (fun j ↦ ∀ t : T j, E j t)) :
    NWayCounterfactualCausalSpace E :=
  NWayCounterfactualCausalSpace.ofObs (P.obs.map (nwayCurryMeasurableEquiv E).symm)

@[simp]
theorem NWayCounterfactualProbSpace.toCounterfactualCausalSpace_toProbSpace {J : Type*}
    {T : J → Type*} {E : ∀ j, T j → Type*} [∀ j t, MeasurableSpace (E j t)]
    (P : NWayCounterfactualProbSpace (fun j ↦ ∀ t : T j, E j t)) :
    P.toCounterfactualCausalSpace.toNWayCounterfactualProbSpace = P := by
  ext A hA
  simp only [NWayCounterfactualCausalSpace.toNWayCounterfactualProbSpace_obs,
    NWayCounterfactualProbSpace.toCounterfactualCausalSpace,
    NWayCounterfactualCausalSpace.ofObs_obs]
  rw [Measure.map_map (nwayCurryMeasurableEquiv E).measurable
    (nwayCurryMeasurableEquiv E).symm.measurable,
    show nwayCurryMeasurableEquiv E ∘ (nwayCurryMeasurableEquiv E).symm = id from
      funext (nwayCurryMeasurableEquiv E).apply_symm_apply, Measure.map_id]

/-- Unbiased coin probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def fairCoinBoolMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false + ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true

/-- `fairCoinBoolMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinBoolMeasure :
    IsProbabilityMeasure fairCoinBoolMeasure := by
  refine ⟨?_⟩
  simp only [fairCoinBoolMeasure, add_apply, smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
    mul_one]
  norm_cast; norm_num

/-- Binary two-node causal chain mechanism (`false` $\to$ `true`) driven by exogenous bit `ξ`. -/
noncomputable def binaryChainMech (R : Set Bool) (x : Bool → Bool) (ξ : Bool) : Bool → Bool
  | false => by classical exact if false ∈ R then x false else ξ
  | true => by classical exact if true ∈ R then x true else if false ∈ R then x false else ξ

/-- Measurability of `binaryChainMech R` on `(cylinderEvents R).prod inferInstance`. -/
lemma measurable_binaryChainMech (R : Set Bool) (t : Bool) :
    @Measurable ((Bool → Bool) × Bool) Bool
      ((cylinderEvents (X := fun _ : Bool ↦ Bool) R).prod inferInstance) _
      (fun q ↦ binaryChainMech R q.1 q.2 t) := by
  classical
  have hcoord : ∀ b ∈ R, @Measurable ((Bool → Bool) × Bool) Bool
      ((cylinderEvents (X := fun _ : Bool ↦ Bool) R).prod inferInstance) _ (fun q ↦ q.1 b) :=
    fun b hb _ hB ↦ (@measurable_fst _ _ (cylinderEvents R) _)
      (measurable_cylinderEvent_apply (X := fun _ : Bool ↦ Bool) hb hB)
  cases t <;> by_cases ht : true ∈ R <;> by_cases hf : false ∈ R <;>
    simp only [binaryChainMech, ht, hf, ↓reduceIte]
  all_goals first | exact hcoord _ ‹_› | exact @measurable_snd _ _ (cylinderEvents R) _

/-- Concrete non-degenerate binary two-world counterfactual causal space (`J = Fin 2`, two binary
variables `false` $\to$ `true` per world driven by shared fair coin `fairCoinBoolMeasure`). -/
noncomputable def binaryTwoWorldCausalSpace :
    FinNWayCounterfactualCausalSpace 2 (fun _ : Fin 2 ↦ fun _ : Bool ↦ Bool) :=
  NWayCounterfactualCausalSpace.ofWorldMechanisms fairCoinBoolMeasure
    (fun _ ξ _ ↦ ξ) (fun _ _ ↦ measurable_id) (fun _ ↦ binaryChainMech)
    (fun _ ↦ measurable_binaryChainMech)
    (fun _ _ _ ↦ by ext t; cases t <;> simp [binaryChainMech])
    (fun _ _ _ _ {t} ht ↦ by cases t <;> simp [binaryChainMech, ht])

/-- In `binaryTwoWorldCausalSpace`, intervening on cause coordinate `⟨0, false⟩` in world `0` has
an active causal effect on effect coordinate `⟨0, true⟩` in world `0` (raising the probability of
`{ω | ω ⟨0, true⟩ = true}` from `1 / 2` to `1`), while leaving world `1` unaffected. -/
theorem binaryTwoWorldCausalSpace_hasActiveCausalEffect :
    binaryTwoWorldCausalSpace.toCausalSpace.HasActiveCausalEffect
      {(⟨0, false⟩ : NWayCoord (fun _ : Fin 2 ↦ Bool))} {ω | ω ⟨0, true⟩ = true} := by
  rw [CausalSpace.hasActiveCausalEffect_iff]
  refine ⟨fun _ ↦ true, ?_⟩
  let A : Set (∀ _ : NWayCoord (fun _ : Fin 2 ↦ Bool), Bool) := (fun ω ↦ ω ⟨0, true⟩) ⁻¹' {true}
  have hAm : MeasurableSet A :=
    measurable_pi_apply (⟨0, true⟩ : NWayCoord (fun _ : Fin 2 ↦ Bool)) (measurableSet_singleton _)
  change binaryTwoWorldCausalSpace.toCausalSpace.kernel {⟨0, false⟩} (fun _ ↦ true) A ≠
    binaryTwoWorldCausalSpace.obs A
  have hobs : binaryTwoWorldCausalSpace.obs A = ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    have hm : Measurable (fun (ξ : Bool) (_ : NWayCoord (fun _ : Fin 2 ↦ Bool)) ↦ ξ) :=
      measurable_pi_iff.mpr fun _ ↦ measurable_id
    change (fairCoinBoolMeasure.map (fun ξ _ ↦ ξ)) A = _
    rw [Measure.map_apply hm hAm]
    have hpre : (fun (ξ : Bool) (_ : NWayCoord (fun _ : Fin 2 ↦ Bool)) ↦ ξ) ⁻¹' A = {true} := by
      ext b; cases b <;> simp [A]
    simp [hpre, fairCoinBoolMeasure, Measure.dirac_apply' _ (measurableSet_singleton true)]
  have hker : binaryTwoWorldCausalSpace.toCausalSpace.kernel
      {(⟨0, false⟩ : NWayCoord (fun _ : Fin 2 ↦ Bool))} (fun _ ↦ true) A = 1 := by
    change nwayMechKernel (fun _ : Fin 2 ↦ binaryChainMech) fairCoinBoolMeasure
      (fun _ ↦ measurable_binaryChainMech) {⟨0, false⟩} (fun _ ↦ true) A = 1
    rw [nwayMechKernel_apply _ _ _ _ _ hAm]
    have hpre : nwayJointResp (fun _ : Fin 2 ↦ binaryChainMech) {⟨0, false⟩}
        (fun _ ↦ true) ⁻¹' A = Set.univ := by ext ξ; simp [A, nwayJointResp, binaryChainMech]
    rw [hpre, measure_univ]
  rw [hker, hobs]; norm_cast; norm_num

end NWayCausalSpaces

end Papers.arxiv_2601_00507
