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

public import Papers.arxiv_2601_00507.StructuralCausalModel

/-!
# Actual Causality in Structural Causal Models and Cyclic-Intervention Obstructions

This module formalizes Appendix A (,
`Sections/Actual_Causality.tex` lines 1–52 and the general SCM
consistency and acyclicity obstructions underlying lines 70–76) of Junhyung Park, Fanny Yang,
and Thomas Icard, *Counterfactual Spaces*, `arXiv:2601.00507v1`, under standard Lean axioms.

## Main declarations

- `SatisfiesAC1`, `IsActualCauseWith`: factual realisation condition AC1 and the parametric
  AC1–AC3 actual-cause schema with minimality over strict subsets.
- `SatisfiesAC2OriginalHP`, `IsActualCauseOriginalHP`, `SatisfiesAC2UpdatedHP`,
  `IsActualCauseUpdatedHP`, `SatisfiesAC2ModifiedHP`, `IsActualCauseModifiedHP`,
  `SatisfiesAC2Beckers`, `IsActualCauseBeckers`: the four prominent AC2 proposals (Original
  Halpern–Pearl, Updated Halpern–Pearl, Modified Halpern–Pearl, and Beckers' Definition 2).
- `satisfiesAC2OriginalHP_iff_sdiff_insert_target`, `SatisfiesAC2ModifiedHP.toUpdatedHP`,
  `SatisfiesAC2UpdatedHP.toOriginalHP`, `not_satisfiesAC2OriginalHP_empty`,
  `not_satisfiesAC2Beckers_empty_of_obsResponse_eq`: structural equivalences, logical hierarchy
  under AC1, and non-emptiness of actual causes across all four proposals.
- `concreteBinarySCM_actualCause_all_four`: simultaneous non-vacuity witness on
  `concreteBinarySCM` verifying that `{false}` is an actual cause under all four definitions
  while `∅` fails AC2 and `Set.univ` fails AC3 minimality.
- `UniquelySolvableSCM.obsLaw_inter_le_response_law`,
  `not_exists_scm_pos_obs_zero_intervene`, `StructuralCausalModel.two_var_acyclic_pa_empty_or`,
  `UniquelySolvableSCM.two_var_acyclic_one_dir_invariant`: general interventional-consistency
  and two-variable acyclicity obstructions showing why cyclic or uncoupled interventional kernels
  cannot be realised by an SCM.

## Source correspondence

Corresponds to `Sections/Actual_Causality.tex`:
-  (lines 14–21): `SatisfiesAC1`, `IsActualCauseWith`,
  `isActualCauseWith_iff_of_ac1`.
- Four AC2 proposals (lines 24–43): `SatisfiesAC2OriginalHP`, `IsActualCauseOriginalHP`,
  `satisfiesAC2OriginalHP_iff_sdiff_insert_target`, `SatisfiesAC2UpdatedHP`,
  `IsActualCauseUpdatedHP`, `SatisfiesAC2UpdatedHP.toOriginalHP`, `SatisfiesAC2ModifiedHP`,
  `IsActualCauseModifiedHP`, `SatisfiesAC2ModifiedHP.toUpdatedHP`, `SatisfiesAC2Beckers`,
  `IsActualCauseBeckers`, `concreteBinarySCM_actualCause_all_four`.
- Structural assumptions and SCM realisability obstructions in  (lines
  44–52, 70–76): `UniquelySolvableSCM.obsLaw_inter_le_response_law`,
  `not_exists_scm_pos_obs_zero_intervene`,
  `UniquelySolvableSCM.response_apply_eq_obsResponse_of_pa_empty`,
  `StructuralCausalModel.two_var_acyclic_pa_empty_or`,
  `UniquelySolvableSCM.two_var_acyclic_one_dir_invariant`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_00507

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### 1. Condition AC1 and the Generic AC1–AC3 Actual-Cause Schema -/

section ActualCausalityDefs

variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

/-- Condition **AC1**: under exogenous context `u`, the candidate cause variables `X` actually
take values `x` ($\mathbf{X}(\boldsymbol{u}) = \boldsymbol{x}$) and the outcome variable `Y`
actually takes value `y` ($Y(\boldsymbol{u}) = y$). -/
def SatisfiesAC1 (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV) (x : ∀ i, V i)
    (Y : ιV) (y : V Y) : Prop :=
  (∀ i ∈ X, M.obsResponse u i = x i) ∧ M.obsResponse u Y = y

@[simp] theorem satisfiesAC1_iff (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) :
    SatisfiesAC1 M u X x Y y ↔ (∀ i ∈ X, M.obsResponse u i = x i) ∧ M.obsResponse u Y = y :=
  Iff.rfl

/-- `SatisfiesAC1` is downward-closed with respect to subsets `X' ⊆ X`. -/
theorem SatisfiesAC1.mono {M : UniquelySolvableSCM U V} {u : ∀ k, U k} {X' X : Set ιV}
    {x : ∀ i, V i} {Y : ιV} {y : V Y} (hsub : X' ⊆ X) (h : SatisfiesAC1 M u X x Y y) :
    SatisfiesAC1 M u X' x Y y :=
  ⟨fun i hi ↦ h.1 i (hsub hi), h.2⟩

/-- Parametric **AC1–AC3 actual-cause schema**: `X = x` is an actual cause of `Y = y` under
context `u` with respect to an `ac2` predicate if AC1 holds, `ac2 X` holds, and no strict subset
`X' ⊂ X` satisfies both AC1 and `ac2 X'`. -/
def IsActualCauseWith (ac2 : Set ιV → Prop) (M : UniquelySolvableSCM U V) (u : ∀ k, U k)
    (X : Set ιV) (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  SatisfiesAC1 M u X x Y y ∧ ac2 X ∧
    ¬ ∃ X' : Set ιV, X' ⊂ X ∧ SatisfiesAC1 M u X' x Y y ∧ ac2 X'

/-- Since AC1 is inherited by every subset `X' ⊆ X`, minimality AC3 simplifies to the absence of
a strict subset `X' ⊂ X` satisfying `ac2 X'`. -/
theorem isActualCauseWith_iff_of_ac1 {ac2 : Set ιV → Prop} {M : UniquelySolvableSCM U V}
    {u : ∀ k, U k} {X : Set ιV} {x : ∀ i, V i} {Y : ιV} {y : V Y}
    (h1 : SatisfiesAC1 M u X x Y y) :
    IsActualCauseWith ac2 M u X x Y y ↔ ac2 X ∧ ¬ ∃ X' : Set ιV, X' ⊂ X ∧ ac2 X' :=
  ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h2, fun ⟨X', hss, h2'⟩ ↦ h3 ⟨X', hss, h1.mono hss.subset, h2'⟩⟩,
   fun ⟨h2, h3⟩ ↦ ⟨h1, h2, fun ⟨X', hss, _, h2'⟩ ↦ h3 ⟨X', hss, h2'⟩⟩⟩

/-- If the empty set fails `ac2`, then any singleton `{i₀}` satisfying AC1 and `ac2 {i₀}`
automatically satisfies AC3 minimality. -/
theorem isActualCauseWith_singleton_of_not_empty {ac2 : Set ιV → Prop}
    {M : UniquelySolvableSCM U V} {u : ∀ k, U k} {i₀ : ιV} {x : ∀ i, V i} {Y : ιV} {y : V Y}
    (h1 : SatisfiesAC1 M u {i₀} x Y y) (h2 : ac2 {i₀}) (h0 : ¬ ac2 ∅) :
    IsActualCauseWith ac2 M u {i₀} x Y y := by
  rw [isActualCauseWith_iff_of_ac1 h1]
  refine ⟨h2, fun ⟨X', hss, h2'⟩ ↦ ?_⟩
  have hempty : X' = ∅ := Set.ssubset_singleton_iff.mp hss
  exact h0 (hempty ▸ h2')

/-! ### 2. The Four Prominent AC2 Definitions and Their Structural Hierarchy -/

/-- **Original Halpern–Pearl AC2**: there exist disjoint `Z, W` partitioning `Set.univ` with
`X ⊆ Z` and settings `x', w` such that clamping `X = x', W = w` changes `Y` away from `y`
(necessity), while clamping `X = x, W = w` together with any `Z' ⊆ Z \ X` at its observed values
`M.obsResponse u` keeps `Y = y` (sufficiency). -/
def SatisfiesAC2OriginalHP (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  ∃ (Z W : Set ιV) (x' w : ∀ i, V i),
    Disjoint Z W ∧ Z ∪ W = Set.univ ∧ X ⊆ Z ∧
      M.response (X ∪ W) (patchConfig X x' w) u Y ≠ y ∧
      ∀ Z' ⊆ Z \ X,
        M.response (X ∪ W ∪ Z') (patchConfig X x (patchConfig W w (M.obsResponse u))) u Y = y

/-- Actual cause under the Original Halpern–Pearl definition. -/
def IsActualCauseOriginalHP (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  IsActualCauseWith (fun S ↦ SatisfiesAC2OriginalHP M u S x Y y) M u X x Y y

/-- Under `M.obsResponse u Y = y` (from AC1), quantifying sufficiency in `SatisfiesAC2OriginalHP`
over all `Z' ⊆ Z \ X` is equivalent to quantifying over `Z' ⊆ Z \ (X ∪ {Y})`. -/
theorem satisfiesAC2OriginalHP_iff_sdiff_insert_target {M : UniquelySolvableSCM U V}
    {u : ∀ k, U k} {X : Set ιV} {x : ∀ i, V i} {Y : ιV} {y : V Y}
    (hy : M.obsResponse u Y = y) :
    SatisfiesAC2OriginalHP M u X x Y y ↔
      ∃ (Z W : Set ιV) (x' w : ∀ i, V i),
        Disjoint Z W ∧ Z ∪ W = Set.univ ∧ X ⊆ Z ∧
          M.response (X ∪ W) (patchConfig X x' w) u Y ≠ y ∧
          ∀ Z' ⊆ Z \ (X ∪ {Y}),
            M.response (X ∪ W ∪ Z')
              (patchConfig X x (patchConfig W w (M.obsResponse u))) u Y = y := by
  refine ⟨fun ⟨Z, W, x', w, hZW, huniv, hXZ, hnec, hsuff⟩ ↦
    ⟨Z, W, x', w, hZW, huniv, hXZ, hnec,
      fun Z' hZ' ↦ hsuff Z' fun i hi ↦ ⟨(hZ' hi).1, fun hX ↦ (hZ' hi).2 (Or.inl hX)⟩⟩,
    fun ⟨Z, W, x', w, hZW, huniv, hXZ, hnec, hsuff⟩ ↦
      ⟨Z, W, x', w, hZW, huniv, hXZ, hnec, fun Z' hZ' ↦ ?_⟩⟩
  by_cases hY : Y ∈ Z'
  · have hYX : Y ∉ X := (hZ' hY).2
    have hYW : Y ∉ W := Disjoint.notMem_of_mem_left hZW (hZ' hY).1
    rw [M.response_apply_of_mem (Or.inr hY), patchConfig_of_notMem _ _ hYX,
      patchConfig_of_notMem _ _ hYW, hy]
  · exact hsuff Z' fun i hi ↦ ⟨(hZ' hi).1, fun hXuY ↦
      hXuY.elim (hZ' hi).2 fun hiY ↦ hY (hiY ▸ hi)⟩

/-- **Updated Halpern–Pearl AC2**: strengthens Original HP sufficiency to hold across all subsets
`W' ⊆ W` as well as all `Z' ⊆ Z \ X`. -/
def SatisfiesAC2UpdatedHP (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  ∃ (Z W : Set ιV) (x' w : ∀ i, V i),
    Disjoint Z W ∧ Z ∪ W = Set.univ ∧ X ⊆ Z ∧
      M.response (X ∪ W) (patchConfig X x' w) u Y ≠ y ∧
      ∀ W' ⊆ W, ∀ Z' ⊆ Z \ X,
        M.response (X ∪ W' ∪ Z') (patchConfig X x (patchConfig W' w (M.obsResponse u))) u Y = y

/-- Actual cause under the Updated Halpern–Pearl definition. -/
def IsActualCauseUpdatedHP (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  IsActualCauseWith (fun S ↦ SatisfiesAC2UpdatedHP M u S x Y y) M u X x Y y

/-- Updated HP AC2 implies Original HP AC2 by instantiating `W' = W`. -/
theorem SatisfiesAC2UpdatedHP.toOriginalHP {M : UniquelySolvableSCM U V} {u : ∀ k, U k}
    {X : Set ιV} {x : ∀ i, V i} {Y : ιV} {y : V Y}
    (h : SatisfiesAC2UpdatedHP M u X x Y y) : SatisfiesAC2OriginalHP M u X x Y y := by
  obtain ⟨Z, W, x', w, hZW, huniv, hXZ, hnec, hsuff⟩ := h
  exact ⟨Z, W, x', w, hZW, huniv, hXZ, hnec, hsuff W Subset.rfl⟩

/-- **Modified Halpern–Pearl AC2**: there exist `W` disjoint from `X` and a setting `x'` such
that clamping `X = x'` while holding `W` at its observed values `M.obsResponse u` changes `Y`
away from `y`. -/
def SatisfiesAC2ModifiedHP (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (Y : ιV) (y : V Y) : Prop :=
  ∃ (W : Set ιV) (x' : ∀ i, V i), Disjoint X W ∧
    M.response (X ∪ W) (patchConfig X x' (M.obsResponse u)) u Y ≠ y

/-- Actual cause under the Modified Halpern–Pearl definition. -/
def IsActualCauseModifiedHP (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  IsActualCauseWith (fun S ↦ SatisfiesAC2ModifiedHP M u S Y y) M u X x Y y

/-- Under AC1, Modified HP AC2 implies Updated HP AC2 by choosing `Z = Wᶜ` and `w = M.obsResponse
u` and invoking interventional consistency `obsResponse_eq_response_of_agree`. -/
theorem SatisfiesAC2ModifiedHP.toUpdatedHP {M : UniquelySolvableSCM U V} {u : ∀ k, U k}
    {X : Set ιV} {x : ∀ i, V i} {Y : ιV} {y : V Y}
    (h1 : SatisfiesAC1 M u X x Y y) (h2 : SatisfiesAC2ModifiedHP M u X Y y) :
    SatisfiesAC2UpdatedHP M u X x Y y := by
  obtain ⟨W, x', hXW, hnec⟩ := h2
  refine ⟨Wᶜ, W, x', M.obsResponse u, disjoint_compl_left, compl_union_self W,
    Disjoint.subset_compl_right hXW, hnec, fun W' _ Z' _ ↦ ?_⟩
  rw [patchConfig_self]
  have hagree : ∀ i ∈ X ∪ W' ∪ Z', M.obsResponse u i = patchConfig X x (M.obsResponse u) i := by
    intro i _
    by_cases hiX : i ∈ X
    · rw [patchConfig_of_mem _ _ hiX, h1.1 i hiX]
    · rw [patchConfig_of_notMem _ _ hiX]
  rw [M.obsResponse_eq_response_of_agree hagree, h1.2]

/-- **Beckers' Definition 2 AC2**: there exist pairwise disjoint sets `X, W, N` with `Y ∈ N` and
a setting `x'` satisfying subset contrastivity over `S ⊆ N` with `Y ∈ S` (necessity) and robust
production of `N` across arbitrary complements `C = (X ∪ W ∪ N)ᶜ` (sufficiency). -/
def SatisfiesAC2Beckers (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  ∃ (W N : Set ιV) (x' : ∀ i, V i),
    Y ∈ N ∧ Disjoint X W ∧ Disjoint X N ∧ Disjoint W N ∧
      (∀ S ⊆ N, Y ∈ S → ∀ s : ∀ i, V i, s Y = y →
        ∃ t : ∀ i, V i, ∃ i ∈ S,
          M.response (X ∪ W ∪ (X ∪ W ∪ S)ᶜ)
            (patchConfig X x' (patchConfig W (M.obsResponse u) t)) u i ≠ s i) ∧
      (∀ c : ∀ i, V i, ∀ i ∈ N,
        M.response (X ∪ W ∪ (X ∪ W ∪ N)ᶜ)
          (patchConfig X x (patchConfig W (M.obsResponse u) c)) u i = M.obsResponse u i)

/-- Actual cause under Beckers' Definition 2. -/
def IsActualCauseBeckers (M : UniquelySolvableSCM U V) (u : ∀ k, U k) (X : Set ιV)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : Prop :=
  IsActualCauseWith (fun S ↦ SatisfiesAC2Beckers M u S x Y y) M u X x Y y

/-- The empty variable set `∅` never satisfies `SatisfiesAC2OriginalHP`. -/
theorem not_satisfiesAC2OriginalHP_empty (M : UniquelySolvableSCM U V) (u : ∀ k, U k)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : ¬ SatisfiesAC2OriginalHP M u ∅ x Y y := by
  rintro ⟨Z, W, x', w, _, _, _, hnec, hsuff⟩
  have h0 := hsuff ∅ (Set.empty_subset _)
  simp only [Set.empty_union, Set.union_empty, patchConfig_empty] at hnec h0
  have heq : M.response W (patchConfig W w (M.obsResponse u)) u = M.response W w u :=
    M.response_congr (fun i hi ↦ patchConfig_of_mem _ _ hi) u
  exact hnec (heq ▸ h0)

/-- The empty variable set `∅` never satisfies `SatisfiesAC2UpdatedHP`. -/
theorem not_satisfiesAC2UpdatedHP_empty (M : UniquelySolvableSCM U V) (u : ∀ k, U k)
    (x : ∀ i, V i) (Y : ιV) (y : V Y) : ¬ SatisfiesAC2UpdatedHP M u ∅ x Y y :=
  fun h ↦ not_satisfiesAC2OriginalHP_empty M u x Y y h.toOriginalHP

/-- Whenever `M.obsResponse u Y = y`, `∅` never satisfies `SatisfiesAC2ModifiedHP`. -/
theorem not_satisfiesAC2ModifiedHP_empty_of_obsResponse_eq {M : UniquelySolvableSCM U V}
    {u : ∀ k, U k} {Y : ιV} {y : V Y} (hy : M.obsResponse u Y = y) :
    ¬ SatisfiesAC2ModifiedHP M u ∅ Y y := by
  intro h
  have h1 : SatisfiesAC1 M u ∅ (M.obsResponse u) Y y := ⟨fun _ hi ↦ False.elim hi, hy⟩
  exact not_satisfiesAC2UpdatedHP_empty M u (M.obsResponse u) Y y (h.toUpdatedHP h1)

/-- Whenever `M.obsResponse u Y = y`, `∅` never satisfies `SatisfiesAC2Beckers`. -/
theorem not_satisfiesAC2Beckers_empty_of_obsResponse_eq {M : UniquelySolvableSCM U V}
    {u : ∀ k, U k} {x : ∀ i, V i} {Y : ιV} {y : V Y} (hy : M.obsResponse u Y = y) :
    ¬ SatisfiesAC2Beckers M u ∅ x Y y := by
  rintro ⟨W, N, x', hYN, _, _, _, hnec, hsuff⟩
  obtain ⟨t, i, hiN, hne⟩ := hnec N Subset.rfl hYN (M.obsResponse u) hy
  have heq := hsuff t i hiN
  simp only [Set.empty_union, patchConfig_empty] at hne heq
  exact hne heq

end ActualCausalityDefs

/-! ### 3. Concrete Non-Vacuity Witness Across All Four Actual-Cause Proposals -/

/-- Under exogenous context `boolPairConfig true true` in `concreteBinarySCM` ($V_0 = U_0$,
$V_1 = V_0 \land U_1$), `{false}` is simultaneously an actual cause of `true = true` under all
four definitions (`OriginalHP`, `UpdatedHP`, `ModifiedHP`, `Beckers`), whereas `∅` fails AC2 and
`Set.univ` fails AC3 minimality under all four definitions. -/
theorem concreteBinarySCM_actualCause_all_four :
    let u₀ := boolPairConfig true true
    IsActualCauseOriginalHP concreteBinarySCM u₀ {false} u₀ true true ∧
      IsActualCauseUpdatedHP concreteBinarySCM u₀ {false} u₀ true true ∧
      IsActualCauseModifiedHP concreteBinarySCM u₀ {false} u₀ true true ∧
      IsActualCauseBeckers concreteBinarySCM u₀ {false} u₀ true true ∧
      ¬ IsActualCauseOriginalHP concreteBinarySCM u₀ ∅ u₀ true true ∧
      ¬ IsActualCauseBeckers concreteBinarySCM u₀ ∅ u₀ true true ∧
      ¬ IsActualCauseOriginalHP concreteBinarySCM u₀ Set.univ u₀ true true ∧
      ¬ IsActualCauseUpdatedHP concreteBinarySCM u₀ Set.univ u₀ true true ∧
      ¬ IsActualCauseModifiedHP concreteBinarySCM u₀ Set.univ u₀ true true ∧
      ¬ IsActualCauseBeckers concreteBinarySCM u₀ Set.univ u₀ true true := by
  intro u₀
  have hobs : concreteBinarySCM.obsResponse u₀ = u₀ := by
    simpa [u₀] using concreteBinarySCM_obsResponse true true
  have hac1 : SatisfiesAC1 concreteBinarySCM u₀ {false} u₀ true true := by
    simp [SatisfiesAC1, hobs, u₀]
  have hmod : SatisfiesAC2ModifiedHP concreteBinarySCM u₀ {false} true true := by
    refine ⟨∅, boolPairConfig false false, disjoint_empty _, ?_⟩
    rw [Set.union_empty,
      concreteBinarySCM.response_congr (x₂ := boolPairConfig false false)
        (fun i hi ↦ by rw [patchConfig_of_mem _ _ hi]) u₀,
      concreteBinarySCM_doFirst]
    decide
  have hupd : SatisfiesAC2UpdatedHP concreteBinarySCM u₀ {false} u₀ true true :=
    hmod.toUpdatedHP hac1
  have horig : SatisfiesAC2OriginalHP concreteBinarySCM u₀ {false} u₀ true true :=
    hupd.toOriginalHP
  have hbeck : SatisfiesAC2Beckers concreteBinarySCM u₀ {false} u₀ true true := by
    refine ⟨∅, {true}, boolPairConfig false false, Set.mem_singleton true, disjoint_empty _,
      by simp, empty_disjoint _, ?_, ?_⟩
    · intro S hSN hYS s hsY
      have hS : S = {true} := Set.Subset.antisymm hSN (Set.singleton_subset_iff.mpr hYS)
      have hcompl : ({false} ∪ ∅ ∪ S)ᶜ = (∅ : Set Bool) := by
        ext (_ | _) <;> simp [hS]
      refine ⟨boolPairConfig false false, true, hYS, ?_⟩
      rw [hcompl, Set.union_empty, Set.union_empty,
        concreteBinarySCM.response_congr (x₂ := boolPairConfig false false)
          (fun i hi ↦ by rw [patchConfig_of_mem _ _ hi]) u₀,
        concreteBinarySCM_doFirst, hsY]
      decide
    · intro c i hiN
      have hcompl : ({false} ∪ ∅ ∪ ({true} : Set Bool))ᶜ = (∅ : Set Bool) := by
        ext (_ | _) <;> simp
      rw [hcompl, Set.union_empty, Set.union_empty,
        concreteBinarySCM.obsResponse_eq_response_of_agree fun j hj ↦ by
          rw [patchConfig_of_mem _ _ hj, hobs]]
  have hy : concreteBinarySCM.obsResponse u₀ true = true := by simp [hobs, u₀]
  have hc_orig : IsActualCauseOriginalHP concreteBinarySCM u₀ {false} u₀ true true :=
    isActualCauseWith_singleton_of_not_empty
      (ac2 := fun S ↦ SatisfiesAC2OriginalHP concreteBinarySCM u₀ S u₀ true true)
      hac1 horig (not_satisfiesAC2OriginalHP_empty _ _ _ _ _)
  have hc_upd : IsActualCauseUpdatedHP concreteBinarySCM u₀ {false} u₀ true true :=
    isActualCauseWith_singleton_of_not_empty
      (ac2 := fun S ↦ SatisfiesAC2UpdatedHP concreteBinarySCM u₀ S u₀ true true)
      hac1 hupd (not_satisfiesAC2UpdatedHP_empty _ _ _ _ _)
  have hc_mod : IsActualCauseModifiedHP concreteBinarySCM u₀ {false} u₀ true true :=
    isActualCauseWith_singleton_of_not_empty
      (ac2 := fun S ↦ SatisfiesAC2ModifiedHP concreteBinarySCM u₀ S true true)
      hac1 hmod (not_satisfiesAC2ModifiedHP_empty_of_obsResponse_eq hy)
  have hc_beck : IsActualCauseBeckers concreteBinarySCM u₀ {false} u₀ true true :=
    isActualCauseWith_singleton_of_not_empty
      (ac2 := fun S ↦ SatisfiesAC2Beckers concreteBinarySCM u₀ S u₀ true true)
      hac1 hbeck (not_satisfiesAC2Beckers_empty_of_obsResponse_eq hy)
  have hss : ({false} : Set Bool) ⊂ Set.univ :=
    ⟨Set.subset_univ _, fun h ↦ by simpa using h (Set.mem_univ true)⟩
  exact ⟨hc_orig, hc_upd, hc_mod, hc_beck,
    fun h ↦ not_satisfiesAC2OriginalHP_empty _ _ _ _ _ h.2.1,
    fun h ↦ not_satisfiesAC2Beckers_empty_of_obsResponse_eq hy h.2.1,
    fun h ↦ h.2.2 ⟨{false}, hss, hac1, horig⟩,
    fun h ↦ h.2.2 ⟨{false}, hss, hac1, hupd⟩,
    fun h ↦ h.2.2 ⟨{false}, hss, hac1, hmod⟩,
    fun h ↦ h.2.2 ⟨{false}, hss, hac1, hbeck⟩⟩

/-! ### 4. General SCM Consistency and Two-Variable Acyclicity Obstructions -/

section SCMObstructions

variable {ιU ιV : Type*} {U : ιU → Type*} {V : ιV → Type*}
  [∀ k, MeasurableSpace (U k)] [∀ i, MeasurableSpace (V i)]

/-- **Interventional consistency monotonicity**: in any `UniquelySolvableSCM` (even cyclic), for
any variable `i₀`, value `v₀` with `x₀ i₀ = v₀`, and measurable event `E`, the observational
probability of `{v | v i₀ = v₀} ∩ E` is bounded above by the interventional probability of `E`
under `do({i₀} = x₀)`. -/
theorem UniquelySolvableSCM.obsLaw_inter_le_response_law (M : UniquelySolvableSCM U V)
    (i₀ : ιV) [MeasurableSingletonClass (V i₀)] (v₀ : V i₀) {x₀ : ∀ i, V i} (hx₀ : x₀ i₀ = v₀)
    {E : Set (∀ i, V i)} (hE : MeasurableSet E) :
    M.obsLaw ({v | v i₀ = v₀} ∩ E) ≤ (M.exoMeasure.map (M.response {i₀} x₀)) E := by
  have hi₀ : MeasurableSet {v : ∀ i, V i | v i₀ = v₀} :=
    @measurable_pi_apply ιV V _ i₀ {v₀} (measurableSet_singleton v₀)
  have hmR := M.measurable_response_noise {i₀} x₀
  rw [M.obsLaw_apply_eq_lintegral (hi₀.inter hE), Measure.map_apply hmR hE,
    ← lintegral_indicator_one (hmR hE)]
  refine lintegral_mono fun u ↦ ?_
  by_cases hu : M.obsResponse u ∈ {v : ∀ i, V i | v i₀ = v₀} ∩ E
  · have hagree : ∀ i ∈ ({i₀} : Set ιV), M.obsResponse u i = x₀ i := by
      intro i hi; rcases Set.mem_singleton_iff.mp hi with rfl; exact hu.1.trans hx₀.symm
    have hmem : u ∈ M.response {i₀} x₀ ⁻¹' E := by
      change M.response {i₀} x₀ u ∈ E
      rw [M.obsResponse_eq_response_of_agree hagree]; exact hu.2
    rw [Set.indicator_of_mem hu, Set.indicator_of_mem hmem]; exact le_rfl
  · rw [Set.indicator_of_notMem hu]; exact zero_le

/-- **SCM realisability obstruction**: if an observational measure `p_obs` assigns positive mass
to `{v | v i₀ = v₀} ∩ E` while a candidate interventional measure `p_do` for `do(i₀ = v₀)`
assigns zero mass to `E`, then no `UniquelySolvableSCM` (cyclic or acyclic, over any exogenous
noise space) can simultaneously realise `p_obs` and `p_do`. -/
theorem not_exists_scm_pos_obs_zero_intervene (i₀ : ιV) [MeasurableSingletonClass (V i₀)]
    (v₀ : V i₀) {E : Set (∀ i, V i)} (hE : MeasurableSet E)
    {p_obs p_do : Measure (∀ i, V i)} (hpos : p_obs ({v | v i₀ = v₀} ∩ E) ≠ 0)
    (hzero : p_do E = 0) :
    ¬ ∃ (M : UniquelySolvableSCM U V) (x₀ : ∀ i, V i),
      x₀ i₀ = v₀ ∧ M.obsLaw = p_obs ∧ M.exoMeasure.map (M.response {i₀} x₀) = p_do := by
  rintro ⟨M, x₀, hx₀, rfl, rfl⟩
  exact hpos (nonpos_iff_eq_zero.mp
    ((M.obsLaw_inter_le_response_law i₀ v₀ hx₀ hE).trans hzero.le))

/-- If endogenous variable `b` has empty parent set `M.pa b = ∅`, then any intervention on a set
`S` not containing `b` leaves `b` pointwise equal to `M.obsResponse u b`. -/
theorem UniquelySolvableSCM.response_apply_eq_obsResponse_of_pa_empty
    (M : UniquelySolvableSCM U V) {b : ιV} (hpa : M.pa b = ∅) {S : Set ιV} (hb : b ∉ S)
    (x : ∀ i, V i) (u : ∀ k, U k) : M.response S x u b = M.obsResponse u b := by
  rw [M.response_apply_of_notMem hb, M.obsResponse_apply]
  have hempty : (M.pa b).domRestrict (M.response S x u) =
      (M.pa b).domRestrict (M.obsResponse u) :=
    funext fun ⟨_, hj⟩ ↦ False.elim (by rw [hpa] at hj; exact hj)
  rw [hempty]

/-- In any two-variable acyclic `StructuralCausalModel` (`Set.univ = {i₁, i₂}`, `i₁ ≠ i₂`), at
least one of the two endogenous variables has an empty parent set. -/
theorem StructuralCausalModel.two_var_acyclic_pa_empty_or (M : StructuralCausalModel U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) {i₁ i₂ : ιV}
    (huniv : (Set.univ : Set ιV) = {i₁, i₂}) (hne : i₁ ≠ i₂) :
    M.pa i₁ = ∅ ∨ M.pa i₂ = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := h
  have ha_eq : a = i₂ := by
    have : a = i₁ ∨ a = i₂ := by simpa [huniv] using Set.mem_univ a
    exact this.resolve_left fun h' ↦ M.irrefl_pa i₁ (h' ▸ ha)
  have hb_eq : b = i₁ := by
    have : b = i₁ ∨ b = i₂ := by simpa [huniv] using Set.mem_univ b
    exact this.resolve_right fun h' ↦ M.irrefl_pa i₂ (h' ▸ hb)
  have hi₂₁ : i₂ ∈ M.pa i₁ := ha_eq ▸ ha
  have hi₁₂ : i₁ ∈ M.pa i₂ := hb_eq ▸ hb
  have hcyc : ∀ z : ιV, Acc (fun j i ↦ j ∈ M.pa i) z → (z = i₁ ∨ z = i₂) → False := by
    intro z hz
    induction hz with
    | intro z _ ih =>
      rintro (rfl | rfl)
      · exact ih i₂ hi₂₁ (.inr rfl)
      · exact ih i₁ hi₁₂ (.inl rfl)
  exact hcyc i₁ (hwf.apply i₁) (.inl rfl)

/-- **Two-variable acyclic SCM asymmetry**: in any two-variable `UniquelySolvableSCM` whose
underlying parent relation is well-founded, at least one direction of single-variable
interventions leaves the other variable's marginal distribution identically equal to its
observational marginal for every intervention configuration `x`. -/
theorem UniquelySolvableSCM.two_var_acyclic_one_dir_invariant (M : UniquelySolvableSCM U V)
    (hwf : WellFounded (fun j i ↦ j ∈ M.pa i)) {i₁ i₂ : ιV}
    (huniv : (Set.univ : Set ιV) = {i₁, i₂}) (hne : i₁ ≠ i₂) :
    (∀ x : ∀ i, V i,
      (M.exoMeasure.map (M.response {i₂} x)).map (fun v ↦ v i₁) =
        M.obsLaw.map (fun v ↦ v i₁)) ∨
    (∀ x : ∀ i, V i,
      (M.exoMeasure.map (M.response {i₁} x)).map (fun v ↦ v i₂) =
        M.obsLaw.map (fun v ↦ v i₂)) := by
  have hdir {a b : ιV} (hab : a ≠ b) (hpa : M.pa a = ∅) (x : ∀ i, V i) :
      (M.exoMeasure.map (M.response {b} x)).map (fun v ↦ v a) =
        M.obsLaw.map (fun v ↦ v a) := by
    ext s hs
    have hpre := measurable_pi_apply a hs
    have hmR := M.measurable_response_noise {b} x
    rw [Measure.map_apply (measurable_pi_apply a) hs,
      Measure.map_apply (measurable_pi_apply a) hs,
      Measure.map_apply hmR hpre, ← lintegral_indicator_one (hmR hpre),
      M.obsLaw_apply_eq_lintegral hpre]
    refine lintegral_congr fun u ↦ ?_
    have heq := M.response_apply_eq_obsResponse_of_pa_empty hpa (S := {b})
      (by simpa using hab) x u
    by_cases hu : M.obsResponse u a ∈ s
    · rw [Set.indicator_of_mem (show u ∈ M.response {b} x ⁻¹' ((fun v ↦ v a) ⁻¹' s) by
          simpa [heq] using hu),
        Set.indicator_of_mem (show M.obsResponse u ∈ (fun v ↦ v a) ⁻¹' s from hu)]; rfl
    · rw [Set.indicator_of_notMem (show u ∉ M.response {b} x ⁻¹' ((fun v ↦ v a) ⁻¹' s) by
          simpa [heq] using hu),
        Set.indicator_of_notMem (show M.obsResponse u ∉ (fun v ↦ v a) ⁻¹' s from hu)]
  rcases M.toStructuralCausalModel.two_var_acyclic_pa_empty_or hwf huniv hne with h₁ | h₂
  · exact .inl (hdir hne h₁)
  · exact .inr (hdir hne.symm h₂)

end SCMObstructions

end Papers.arxiv_2601_00507
