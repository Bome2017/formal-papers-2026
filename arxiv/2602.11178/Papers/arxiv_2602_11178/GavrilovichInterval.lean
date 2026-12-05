module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Maxton, "Normal Spaces via Urysohn's
   Lemma as a Lifting Property", arXiv:2602.11178, https://arxiv.org/abs/2602.11178. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Separation.PerfectlyNormal
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2602_11178.SpecializationSpaces

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Gavrilovich's Doubled-Endpoint Interval and Perfectly Normal Spaces

This module formalizes the doubled-endpoint interval `I↔` (`GavrilovichPoint`) with
indistinguishable endpoint pairs `0' ↔ 0` and `1 ↔ 1'`, Gavrilovich's continuous projection
`π↔ : I↔ → S₃` (`gavrilovichProjection`), and the lifting-property characterization of
perfectly normal spaces:

1. **The space `GavrilovichPoint`**: constructed by equipping `unitInterval ⊔ {0', 1'}` with
   the topology induced by the collapse map `gavrilovichCollapse : GavrilovichPoint → unitInterval`.
   In this topology, `0'` and `ofIcc 0` (resp. `1'` and `ofIcc 1`) are topologically
   indistinguishable, and the range of `ofIcc` is not open.
2. **Continuity failures**: sending all of `Set.range ofIcc` to the central point yields
   discontinuous maps into both `ThreePointReversed` and `ThreePointBase`.
3. **Gavrilovich's projection**: sending `0', ofIcc 0 ↦ zeroPrime`, `1', ofIcc 1 ↦ onePrime`,
   and `ofIcc t` for `t ∈ (0, 1)` to `center` produces a continuous map `gavrilovichProjection`,
   uniquely determined by its values on `{0', 1'}` and `(0, 1)`, with fibers equal to the
   collapse fibers over `0` and `1`.
4. **Perfect normality via lifting**: a topological space `X` is perfectly normal iff disjoint
   closed sets are precisely separated by a continuous function `X → [0, 1]`, iff `initial.to X`
   has the left lifting property against `gavrilovichProjection`.
5. **Separating witnesses**: `[0, 1]` satisfies the lifting property, whereas the one-point
   compactification of uncountable discrete `ℝ` (`OnePoint DiscreteReal`) is completely normal
   and `T₄` (`T5`) yet not perfectly normal, hence fails to lift against `gavrilovichProjection`.

## Main declarations

- `Papers.arxiv_2602_11178.GavrilovichPoint`
- `Papers.arxiv_2602_11178.gavrilovichCollapse`,
  `Papers.arxiv_2602_11178.gavrilovichCollapseMap`
- `Papers.arxiv_2602_11178.gavrilovichProjection`,
  `Papers.arxiv_2602_11178.eq_gavrilovichProjection_of_eqOn_Ioo`
- `Papers.arxiv_2602_11178.perfectlyNormalSpace_iff_forall_isClosed_unitInterval`
- `Papers.arxiv_2602_11178.perfectlyNormalSpace_iff_forall_lift_gavrilovichProjection`
- `Papers.arxiv_2602_11178.perfectlyNormalSpace_iff_hasLiftingProperty_gavrilovichProjection`
- `perfectlyNormalSpace_iff_hasLiftingProperty_gavrilovichProjection_typeZero`
  (under `Papers.arxiv_2602_11178`)
- `Papers.arxiv_2602_11178.hasLiftingProperty_unitInterval_gavrilovichProjection`
- `Papers.arxiv_2602_11178.DiscreteReal`,
  `Papers.arxiv_2602_11178.completelyNormalSpace_onePoint_discreteReal`,
  `Papers.arxiv_2602_11178.t4Space_onePoint_discreteReal`,
  `Papers.arxiv_2602_11178.not_perfectlyNormalSpace_onePoint_discreteReal`,
  `Papers.arxiv_2602_11178.not_hasLiftingProperty_onePoint_discreteReal_gavrilovichProjection`
-/

public section

noncomputable section

namespace Papers.arxiv_2602_11178

open CategoryTheory CategoryTheory.Limits Set Topology

universe u

section GavrilovichSpace

/-- The doubled-endpoint unit interval `I↔` obtained by adjoining extra endpoints `0'` and `1'`
to `unitInterval` so that `0'` is indistinguishable from `0` and `1'` from `1`. -/
inductive GavrilovichPoint : Type
  /-- The duplicated left endpoint `0'`. -/
  | zeroPrime
  /-- A point of the embedded unit interval `[0, 1]`. -/
  | ofIcc (t : unitInterval)
  /-- The duplicated right endpoint `1'`. -/
  | onePrime
  deriving DecidableEq

/-- The embedding constructor `GavrilovichPoint.ofIcc` is injective. -/
theorem GavrilovichPoint.ofIcc_injective : Function.Injective GavrilovichPoint.ofIcc :=
  fun _ _ h ↦ GavrilovichPoint.ofIcc.inj h

/-- The collapse map `GavrilovichPoint → unitInterval` identifying `0'` with `0` and `1'` with
`1`. -/
def gavrilovichCollapse : GavrilovichPoint → unitInterval
  | .zeroPrime => 0
  | .ofIcc t => t
  | .onePrime => 1

/-- Value of `gavrilovichCollapse` at `GavrilovichPoint.zeroPrime`. -/
@[simp]
theorem gavrilovichCollapse_zeroPrime : gavrilovichCollapse .zeroPrime = 0 := by rfl

/-- Value of `gavrilovichCollapse` at `GavrilovichPoint.ofIcc t`. -/
@[simp]
theorem gavrilovichCollapse_ofIcc (t : unitInterval) :
    gavrilovichCollapse (.ofIcc t) = t := by rfl

/-- Value of `gavrilovichCollapse` at `GavrilovichPoint.onePrime`. -/
@[simp]
theorem gavrilovichCollapse_onePrime : gavrilovichCollapse .onePrime = 1 := by rfl

/-- Topology on `GavrilovichPoint` induced by `gavrilovichCollapse : GavrilovichPoint → [0, 1]`.
-/
instance : TopologicalSpace GavrilovichPoint :=
  TopologicalSpace.induced gavrilovichCollapse inferInstance

/-- The collapse map `gavrilovichCollapse` is topologically inducing on `GavrilovichPoint`. -/
theorem isInducing_gavrilovichCollapse : IsInducing gavrilovichCollapse := ⟨rfl⟩

/-- The collapse map packaged as a continuous map `C(GavrilovichPoint, unitInterval)`. -/
def gavrilovichCollapseMap : C(GavrilovichPoint, unitInterval) :=
  ⟨gavrilovichCollapse, continuous_induced_dom⟩

/-- Pointwise evaluation of `gavrilovichCollapseMap`. -/
@[simp]
theorem gavrilovichCollapseMap_apply (x : GavrilovichPoint) :
    gavrilovichCollapseMap x = gavrilovichCollapse x := by rfl

/-- A map into `GavrilovichPoint` is continuous if and only if its composition with
`gavrilovichCollapse` is continuous. -/
theorem continuous_iff_gavrilovichCollapse {X : Type*} [TopologicalSpace X]
    {f : X → GavrilovichPoint} :
    Continuous f ↔ Continuous (gavrilovichCollapse ∘ f) :=
  isInducing_gavrilovichCollapse.continuous_iff

/-- Two points of `GavrilovichPoint` specialize `x ⤳ y` if and only if they have the same image
under `gavrilovichCollapse`. -/
@[simp]
theorem gavrilovichPoint_specializes_iff (x y : GavrilovichPoint) :
    x ⤳ y ↔ gavrilovichCollapse x = gavrilovichCollapse y := by
  rw [← isInducing_gavrilovichCollapse.specializes_iff, specializes_iff_eq]

/-- Openness characterization on `GavrilovichPoint`: a subset `U ⊆ I↔` is open if and only if
its trace on `[0, 1]` is open, `0' ∈ U ↔ 0 ∈ ofIcc ⁻¹' U`, and `1' ∈ U ↔ 1 ∈ ofIcc ⁻¹' U`. -/
@[simp]
theorem isOpen_gavrilovichPoint_iff (U : Set GavrilovichPoint) :
    IsOpen U ↔
      IsOpen (GavrilovichPoint.ofIcc ⁻¹' U) ∧
        (GavrilovichPoint.zeroPrime ∈ U ↔ (0 : unitInterval) ∈ GavrilovichPoint.ofIcc ⁻¹' U) ∧
        (GavrilovichPoint.onePrime ∈ U ↔ (1 : unitInterval) ∈ GavrilovichPoint.ofIcc ⁻¹' U) := by
  constructor
  · intro hU
    obtain ⟨O, hO, rfl⟩ := isInducing_gavrilovichCollapse.isOpen_iff.mp hU
    exact ⟨hO, Iff.rfl, Iff.rfl⟩
  · rintro ⟨hopen, hz, ho⟩
    refine isInducing_gavrilovichCollapse.isOpen_iff.mpr
      ⟨GavrilovichPoint.ofIcc ⁻¹' U, hopen, ?_⟩
    ext x
    cases x with
    | zeroPrime => exact hz.symm
    | ofIcc _ => rfl
    | onePrime => exact ho.symm

/-- Closedness characterization on `GavrilovichPoint`: a subset `F ⊆ I↔` is closed if and only if
its trace on `[0, 1]` is closed, `0' ∈ F ↔ 0 ∈ ofIcc ⁻¹' F`, and `1' ∈ F ↔ 1 ∈ ofIcc ⁻¹' F`. -/
@[simp]
theorem isClosed_gavrilovichPoint_iff (F : Set GavrilovichPoint) :
    IsClosed F ↔
      IsClosed (GavrilovichPoint.ofIcc ⁻¹' F) ∧
        (GavrilovichPoint.zeroPrime ∈ F ↔ (0 : unitInterval) ∈ GavrilovichPoint.ofIcc ⁻¹' F) ∧
        (GavrilovichPoint.onePrime ∈ F ↔ (1 : unitInterval) ∈ GavrilovichPoint.ofIcc ⁻¹' F) := by
  rw [← isOpen_compl_iff, isOpen_gavrilovichPoint_iff]
  simp only [preimage_compl, isOpen_compl_iff, mem_compl_iff, not_iff_not]

/-- The duplicated left endpoint `0'` and `ofIcc 0` are topologically indistinguishable. -/
theorem inseparable_zeroPrime_ofIcc_zero :
    Inseparable GavrilovichPoint.zeroPrime (GavrilovichPoint.ofIcc 0) :=
  inseparable_iff_specializes_and.mpr
    ⟨(gavrilovichPoint_specializes_iff _ _).mpr rfl,
      (gavrilovichPoint_specializes_iff _ _).mpr rfl⟩

/-- The duplicated right endpoint `1'` and `ofIcc 1` are topologically indistinguishable. -/
theorem inseparable_onePrime_ofIcc_one :
    Inseparable GavrilovichPoint.onePrime (GavrilovichPoint.ofIcc 1) :=
  inseparable_iff_specializes_and.mpr
    ⟨(gavrilovichPoint_specializes_iff _ _).mpr rfl,
      (gavrilovichPoint_specializes_iff _ _).mpr rfl⟩

/-- The copy `Set.range GavrilovichPoint.ofIcc` of `[0, 1]` inside `GavrilovichPoint` is not
open, since `zeroPrime` specializes to `ofIcc 0`. -/
theorem not_isOpen_range_ofIcc_gavrilovichPoint :
    ¬IsOpen (Set.range GavrilovichPoint.ofIcc) := by
  intro hopen
  have hspec : GavrilovichPoint.zeroPrime ⤳ GavrilovichPoint.ofIcc 0 :=
    (gavrilovichPoint_specializes_iff _ _).mpr rfl
  have hmem : GavrilovichPoint.zeroPrime ∈ Set.range GavrilovichPoint.ofIcc :=
    hspec.mem_open hopen (mem_range_self 0)
  rcases hmem with ⟨t, ht⟩
  exact GavrilovichPoint.noConfusion ht

end GavrilovichSpace

section ContinuityFailures

/-- Mapping `0' ↦ 0'`, `1' ↦ 1'`, and `[0, 1]` to `center` in `ThreePointReversed` is not
continuous because `{0'}` is open in `ThreePointReversed` whereas `{0'}` is not open in
`GavrilovichPoint`. -/
theorem not_continuous_gavrilovich_to_threePointReversed :
    ¬Continuous (fun x : GavrilovichPoint ↦ match x with
      | .zeroPrime => ThreePointReversed.zeroPrime
      | .onePrime => ThreePointReversed.onePrime
      | .ofIcc _ => ThreePointReversed.center) := by
  intro hc
  have hpre : IsOpen
      ((fun x : GavrilovichPoint ↦ match x with
        | .zeroPrime => ThreePointReversed.zeroPrime
        | .onePrime => ThreePointReversed.onePrime
        | .ofIcc _ => ThreePointReversed.center) ⁻¹' {ThreePointReversed.zeroPrime}) :=
    isOpen_singleton_zeroPrime_threePointReversed.preimage hc
  have hspec : GavrilovichPoint.ofIcc 0 ⤳ GavrilovichPoint.zeroPrime :=
    (gavrilovichPoint_specializes_iff _ _).mpr rfl
  have hmem : GavrilovichPoint.ofIcc 0 ∈
      (fun x : GavrilovichPoint ↦ match x with
        | .zeroPrime => ThreePointReversed.zeroPrime
        | .onePrime => ThreePointReversed.onePrime
        | .ofIcc _ => ThreePointReversed.center) ⁻¹' {ThreePointReversed.zeroPrime} :=
    hspec.mem_open hpre rfl
  exact ThreePointReversed.noConfusion hmem

/-- Mapping `0' ↦ 0'`, `1' ↦ 1'`, and all of `[0, 1]` (including `0` and `1`) to `center` in
`ThreePointBase` is not continuous because the preimage of `{center}` is
`Set.range GavrilovichPoint.ofIcc`, which is not open in `GavrilovichPoint`. -/
theorem not_continuous_gavrilovich_icc_to_threePointBase :
    ¬Continuous (fun x : GavrilovichPoint ↦ match x with
      | .zeroPrime => ThreePointBase.zeroPrime
      | .onePrime => ThreePointBase.onePrime
      | .ofIcc _ => ThreePointBase.center) := by
  intro hc
  have hpre : IsOpen
      ((fun x : GavrilovichPoint ↦ match x with
        | .zeroPrime => ThreePointBase.zeroPrime
        | .onePrime => ThreePointBase.onePrime
        | .ofIcc _ => ThreePointBase.center) ⁻¹' {ThreePointBase.center}) :=
    isOpen_singleton_center_threePointBase.preimage hc
  have heq :
      ((fun x : GavrilovichPoint ↦ match x with
        | .zeroPrime => ThreePointBase.zeroPrime
        | .onePrime => ThreePointBase.onePrime
        | .ofIcc _ => ThreePointBase.center) ⁻¹' {ThreePointBase.center}) =
      Set.range GavrilovichPoint.ofIcc := by
    ext x
    cases x <;> simp
  rw [heq] at hpre
  exact not_isOpen_range_ofIcc_gavrilovichPoint hpre

end ContinuityFailures

section GavrilovichProjection

/-- Gavrilovich's continuous projection `π↔ : I↔ → S₃` sending `{0', ofIcc 0}` to `zeroPrime`,
`{1', ofIcc 1}` to `onePrime`, and `ofIcc t` for `t ∈ (0, 1)` to `center`. -/
noncomputable def gavrilovichProjection : C(GavrilovichPoint, ThreePointBase) where
  toFun := by
    classical
    exact fun
      | .zeroPrime => ThreePointBase.zeroPrime
      | .onePrime => ThreePointBase.onePrime
      | .ofIcc t =>
        if t = 0 then ThreePointBase.zeroPrime
        else if t = 1 then ThreePointBase.onePrime
        else ThreePointBase.center
  continuous_toFun := by
    classical
    rw [continuous_def]
    intro U hU
    rw [isOpen_threePointBase_iff] at hU
    by_cases hc : ThreePointBase.center ∈ U
    · by_cases hz : ThreePointBase.zeroPrime ∈ U <;>
        by_cases ho : ThreePointBase.onePrime ∈ U
      · convert isOpen_univ
        ext x
        cases x with
        | zeroPrime => simp [hz]
        | onePrime => simp [ho]
        | ofIcc t =>
          simp only [mem_preimage, mem_univ, iff_true]
          split_ifs <;> simp [hc, hz, ho]
      · convert isOpen_induced (isOpen_compl_singleton (x := (1 : unitInterval)))
        ext x
        cases x with
        | zeroPrime => simp [hz]
        | onePrime => simp [ho]
        | ofIcc t =>
          simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, gavrilovichCollapse_ofIcc]
          split_ifs with ht0 ht1
          · simp [hz, ht0]
          · simp [ho, ht1]
          · simp [hc, ht1]
      · convert isOpen_induced (isOpen_compl_singleton (x := (0 : unitInterval)))
        ext x
        cases x with
        | zeroPrime => simp [hz]
        | onePrime => simp [ho]
        | ofIcc t =>
          simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, gavrilovichCollapse_ofIcc]
          split_ifs with ht0 ht1
          · simp [hz, ht0]
          · simp [ho, ht0]
          · simp [hc, ht0]
      · convert isOpen_induced
            (isOpen_compl_singleton (x := (0 : unitInterval)) |>.inter
              (isOpen_compl_singleton (x := (1 : unitInterval))))
        ext x
        cases x with
        | zeroPrime => simp [hz]
        | onePrime => simp [ho]
        | ofIcc t =>
          simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
            gavrilovichCollapse_ofIcc]
          split_ifs with ht0 ht1
          · simp [hz, ht0]
          · simp [ho, ht1]
          · simp [hc, ht0, ht1]
    · have hz : ThreePointBase.zeroPrime ∉ U := fun h ↦ hc (hU.1 h)
      have ho : ThreePointBase.onePrime ∉ U := fun h ↦ hc (hU.2 h)
      convert isOpen_empty
      ext x
      cases x with
      | zeroPrime => simp [hz]
      | onePrime => simp [ho]
      | ofIcc t =>
        simp only [mem_preimage, mem_empty_iff_false, iff_false]
        split_ifs <;> simp [hc, hz, ho]

/-- Value of `gavrilovichProjection` at `GavrilovichPoint.zeroPrime`. -/
@[simp]
theorem gavrilovichProjection_zeroPrime :
    gavrilovichProjection .zeroPrime = .zeroPrime := by rfl

/-- Value of `gavrilovichProjection` at `GavrilovichPoint.onePrime`. -/
@[simp]
theorem gavrilovichProjection_onePrime :
    gavrilovichProjection .onePrime = .onePrime := by rfl

/-- Value of `gavrilovichProjection` at `GavrilovichPoint.ofIcc 0`. -/
@[simp]
theorem gavrilovichProjection_ofIcc_zero :
    gavrilovichProjection (.ofIcc 0) = .zeroPrime := by
  classical
  change (if (0 : unitInterval) = 0 then ThreePointBase.zeroPrime
    else if (0 : unitInterval) = 1 then ThreePointBase.onePrime
    else ThreePointBase.center) = .zeroPrime
  simp

/-- Value of `gavrilovichProjection` at `GavrilovichPoint.ofIcc 1`. -/
@[simp]
theorem gavrilovichProjection_ofIcc_one :
    gavrilovichProjection (.ofIcc 1) = .onePrime := by
  classical
  change (if (1 : unitInterval) = 0 then ThreePointBase.zeroPrime
    else if (1 : unitInterval) = 1 then ThreePointBase.onePrime
    else ThreePointBase.center) = .onePrime
  simp

/-- Value of `gavrilovichProjection` at `GavrilovichPoint.ofIcc t` for `t ∈ (0, 1)`. -/
@[simp]
theorem gavrilovichProjection_ofIcc_of_ne {t : unitInterval} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    gavrilovichProjection (.ofIcc t) = .center := by
  classical
  change (if t = 0 then ThreePointBase.zeroPrime
    else if t = 1 then ThreePointBase.onePrime
    else ThreePointBase.center) = .center
  simp [ht0, ht1]

/-- The fiber of `gavrilovichProjection` over `zeroPrime` equals the collapse fiber over `0`. -/
theorem gavrilovichProjection_preimage_zeroPrime :
    gavrilovichProjection ⁻¹' {ThreePointBase.zeroPrime} = gavrilovichCollapseMap ⁻¹' {0} := by
  ext x
  cases x with
  | zeroPrime => simp
  | onePrime => simp
  | ofIcc t =>
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases ht1 : t = 1
      · subst ht1; simp
      · simp [ht0, ht1]

/-- The fiber of `gavrilovichProjection` over `onePrime` equals the collapse fiber over `1`. -/
theorem gavrilovichProjection_preimage_onePrime :
    gavrilovichProjection ⁻¹' {ThreePointBase.onePrime} = gavrilovichCollapseMap ⁻¹' {1} := by
  ext x
  cases x with
  | zeroPrime => simp
  | onePrime => simp
  | ofIcc t =>
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases ht1 : t = 1
      · subst ht1; simp
      · simp [ht0, ht1]

/-- The fiber of `gavrilovichProjection` over `center` is `ofIcc '' Set.Ioo 0 1`. -/
theorem gavrilovichProjection_preimage_center :
    gavrilovichProjection ⁻¹' {ThreePointBase.center} =
      GavrilovichPoint.ofIcc '' Set.Ioo (0 : unitInterval) 1 := by
  ext x
  cases x with
  | zeroPrime => simp
  | onePrime => simp
  | ofIcc t =>
    simp only [mem_preimage, mem_singleton_iff, mem_image, mem_Ioo,
      GavrilovichPoint.ofIcc_injective.eq_iff, exists_eq_right]
    by_cases ht0 : t = 0
    · subst ht0; simp
    · by_cases ht1 : t = 1
      · subst ht1; simp
      · simp [ht0, ht1, unitInterval.pos_iff_ne_zero.mpr ht0,
          unitInterval.lt_one_iff_ne_one.mpr ht1]

/-- Any continuous map `GavrilovichPoint → ThreePointBase` sending `zeroPrime ↦ zeroPrime`,
`onePrime ↦ onePrime`, and `(0, 1)` to `center` is forced by continuity to coincide with
`gavrilovichProjection`. -/
theorem eq_gavrilovichProjection_of_eqOn_Ioo (p : C(GavrilovichPoint, ThreePointBase))
    (h0 : p .zeroPrime = .zeroPrime) (h1 : p .onePrime = .onePrime)
    (hIoo : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → p (.ofIcc t) = .center) :
    p = gavrilovichProjection := by
  have hp0 : p (.ofIcc 0) = .zeroPrime := by
    have hsep := (inseparable_zeroPrime_ofIcc_zero.map p.continuous).specializes
    rw [h0, threePointBase_specializes_iff] at hsep
    rcases hsep with heq | hbad
    · exact heq.symm
    · exact False.elim (ThreePointBase.noConfusion hbad)
  have hp1 : p (.ofIcc 1) = .onePrime := by
    have hsep := (inseparable_onePrime_ofIcc_one.map p.continuous).specializes
    rw [h1, threePointBase_specializes_iff] at hsep
    rcases hsep with heq | hbad
    · exact heq.symm
    · exact False.elim (ThreePointBase.noConfusion hbad)
  ext x
  cases x with
  | zeroPrime => simp [h0]
  | onePrime => simp [h1]
  | ofIcc t =>
    by_cases ht0 : t = 0
    · subst ht0; simp [hp0]
    · by_cases ht1 : t = 1
      · subst ht1; simp [hp1]
      · simp [hIoo t ht0 ht1, ht0, ht1]

end GavrilovichProjection

section PerfectlyNormalCharacterization

/-- A topological space is perfectly normal if and only if every pair of disjoint closed sets
can be *precisely* separated as the `0`- and `1`-fibers of a continuous map into `[0, 1]`. -/
theorem perfectlyNormalSpace_iff_forall_isClosed_unitInterval
    {X : Type*} [TopologicalSpace X] :
    PerfectlyNormalSpace X ↔
      ∀ s t : Set X, IsClosed s → IsClosed t → Disjoint s t →
        ∃ f : C(X, unitInterval), f ⁻¹' {0} = s ∧ f ⁻¹' {1} = t := by
  constructor
  · intro hpn s t hs ht hst
    obtain ⟨f, hf, hfran⟩ :=
      (perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp hpn) s hs
    obtain ⟨g, hg, hgran⟩ :=
      (perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp hpn) t ht
    have hfg : ∀ x : X, f x + g x ≠ 0 := by
      intro x hsum
      have hf0 : f x = 0 := le_antisymm
        (by linarith [(hgran x).1]) (hfran x).1
      have hg0 : g x = 0 := by linarith
      have hxs : x ∈ s := hf.symm ▸ hf0
      have hxt : x ∈ t := hg.symm ▸ hg0
      exact hst.notMem_of_mem_left hxs hxt
    have hmem : ∀ x : X, f x / (f x + g x) ∈ unitInterval := fun x ↦
      ⟨div_nonneg (hfran x).1 (add_nonneg (hfran x).1 (hgran x).1),
        div_le_one_of_le₀ (le_add_of_nonneg_right (hgran x).1)
          (add_nonneg (hfran x).1 (hgran x).1)⟩
    refine ⟨⟨fun x ↦ ⟨f x / (f x + g x), hmem x⟩,
      Continuous.subtype_mk (f.continuous.div₀ (f.continuous.add g.continuous) hfg) hmem⟩,
      ?_, ?_⟩
    · ext x
      simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk, Subtype.ext_iff,
        Set.Icc.coe_zero, div_eq_zero_iff, hfg x, or_false]
      have hfx_iff : f x = 0 ↔ x ∈ s := by
        have hx : x ∈ s ↔ x ∈ f ⁻¹' {0} := by rw [hf]
        exact hx.symm
      exact hfx_iff
    · ext x
      simp only [mem_preimage, mem_singleton_iff, ContinuousMap.coe_mk, Subtype.ext_iff,
        Set.Icc.coe_one, div_eq_one_iff_eq (hfg x)]
      have hgx_iff : g x = 0 ↔ x ∈ t := by
        have hx : x ∈ t ↔ x ∈ g ⁻¹' {0} := by rw [hg]
        exact hx.symm
      exact ⟨fun hsum ↦ hgx_iff.mp (by linarith), fun hxt ↦ by rw [hgx_iff.mpr hxt, add_zero]⟩
  · intro h
    refine perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mpr fun s hs ↦ ?_
    obtain ⟨f, hf0, _⟩ := h s ∅ hs isClosed_empty (disjoint_empty s)
    refine ⟨⟨fun x ↦ (f x : ℝ), continuous_subtype_val.comp f.continuous⟩, ?_, fun x ↦ (f x).2⟩
    ext x
    have hiff : x ∈ s ↔ x ∈ f ⁻¹' {0} := by rw [hf0]
    simpa [Subtype.coe_inj] using hiff

/-- A topological space `X` is perfectly normal if and only if every continuous map
`X → ThreePointBase` lifts through `gavrilovichProjection`. -/
theorem perfectlyNormalSpace_iff_forall_lift_gavrilovichProjection
    {X : Type*} [TopologicalSpace X] :
    PerfectlyNormalSpace X ↔
      ∀ χ : C(X, ThreePointBase), ∃ l : C(X, GavrilovichPoint),
        gavrilovichProjection.comp l = χ := by
  rw [perfectlyNormalSpace_iff_forall_isClosed_unitInterval]
  constructor
  · intro h χ
    let p := continuousToThreePointBaseEquiv X χ
    have hp : p.1 = (χ ⁻¹' {ThreePointBase.zeroPrime}, χ ⁻¹' {ThreePointBase.onePrime}) :=
      continuousToThreePointBaseEquiv_apply χ
    have hp1 : p.1.1 = χ ⁻¹' {ThreePointBase.zeroPrime} := congrArg Prod.fst hp
    have hp2 : p.1.2 = χ ⁻¹' {ThreePointBase.onePrime} := congrArg Prod.snd hp
    obtain ⟨f, hf0, hf1⟩ := h p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    refine ⟨⟨fun x ↦ GavrilovichPoint.ofIcc (f x), ?_⟩, ?_⟩
    · rw [continuous_iff_gavrilovichCollapse]
      exact f.continuous
    · ext x
      dsimp [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      by_cases hx0 : f x = 0
      · have hxs : x ∈ χ ⁻¹' {ThreePointBase.zeroPrime} := by
          rw [← hp1, ← hf0]
          exact hx0
        rw [mem_preimage, mem_singleton_iff] at hxs
        simp [hx0, hxs]
      · by_cases hx1 : f x = 1
        · have hxt : x ∈ χ ⁻¹' {ThreePointBase.onePrime} := by
            rw [← hp2, ← hf1]
            exact hx1
          rw [mem_preimage, mem_singleton_iff] at hxt
          simp [hx1, hxt]
        · have hnot0 : χ x ≠ ThreePointBase.zeroPrime := by
            intro hbad
            have hmem : x ∈ f ⁻¹' {0} := by
              rw [hf0, hp1]
              exact hbad
            exact hx0 hmem
          have hnot1 : χ x ≠ ThreePointBase.onePrime := by
            intro hbad
            have hmem : x ∈ f ⁻¹' {1} := by
              rw [hf1, hp2]
              exact hbad
            exact hx1 hmem
          rw [gavrilovichProjection_ofIcc_of_ne hx0 hx1]
          cases hχ : χ x
          · exact False.elim (hnot0 hχ)
          · rfl
          · exact False.elim (hnot1 hχ)
  · intro h s t hs ht hst
    let χ : C(X, ThreePointBase) := (continuousToThreePointBaseEquiv X).symm ⟨(s, t), hs, ht, hst⟩
    obtain ⟨l, hl⟩ := h χ
    refine ⟨gavrilovichCollapseMap.comp l, ?_, ?_⟩
    · calc
        gavrilovichCollapseMap.comp l ⁻¹' {0}
            = l ⁻¹' (gavrilovichCollapseMap ⁻¹' {0}) := rfl
        _ = l ⁻¹' (gavrilovichProjection ⁻¹' {ThreePointBase.zeroPrime}) := by
            rw [← gavrilovichProjection_preimage_zeroPrime]
        _ = (gavrilovichProjection.comp l) ⁻¹' {ThreePointBase.zeroPrime} := rfl
        _ = χ ⁻¹' {ThreePointBase.zeroPrime} := by rw [hl]
        _ = s := continuousToThreePointBaseEquiv_symm_preimage_zeroPrime ⟨(s, t), hs, ht, hst⟩
    · calc
        gavrilovichCollapseMap.comp l ⁻¹' {1}
            = l ⁻¹' (gavrilovichCollapseMap ⁻¹' {1}) := rfl
        _ = l ⁻¹' (gavrilovichProjection ⁻¹' {ThreePointBase.onePrime}) := by
            rw [← gavrilovichProjection_preimage_onePrime]
        _ = (gavrilovichProjection.comp l) ⁻¹' {ThreePointBase.onePrime} := rfl
        _ = χ ⁻¹' {ThreePointBase.onePrime} := by rw [hl]
        _ = t := continuousToThreePointBaseEquiv_symm_preimage_onePrime ⟨(s, t), hs, ht, hst⟩

/-- Categorical lifting characterization of perfectly normal spaces in arbitrary universe `u`:
`X` is perfectly normal iff `initial.to (TopCat.of X)` has the left lifting property against
the universe-lifted `gavrilovichProjection`. -/
theorem perfectlyNormalSpace_iff_hasLiftingProperty_gavrilovichProjection
    {X : Type u} [TopologicalSpace X] :
    PerfectlyNormalSpace X ↔
      HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of X))
        (TopCat.uliftFunctor.{u, 0}.map (TopCat.ofHom gavrilovichProjection)) :=
  perfectlyNormalSpace_iff_forall_lift_gavrilovichProjection.trans
    (hasLiftingProperty_initial_to_uliftFunctor_iff gavrilovichProjection).symm

/-- Specialized `Type 0` lifting characterization of perfectly normal spaces without `uliftFunctor`.
-/
theorem perfectlyNormalSpace_iff_hasLiftingProperty_gavrilovichProjection_typeZero
    {X : Type 0} [TopologicalSpace X] :
    PerfectlyNormalSpace X ↔
      HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of X))
        (TopCat.ofHom gavrilovichProjection) :=
  perfectlyNormalSpace_iff_forall_lift_gavrilovichProjection.trans
    (hasLiftingProperty_initial_to_of_iff gavrilovichProjection).symm

end PerfectlyNormalCharacterization

section Witnesses

/-- The unit interval `unitInterval` is perfectly normal (being metrizable), hence lifts against
`gavrilovichProjection`. -/
theorem hasLiftingProperty_unitInterval_gavrilovichProjection :
    HasLiftingProperty (CategoryTheory.Limits.initial.to (TopCat.of unitInterval))
      (TopCat.ofHom gavrilovichProjection) :=
  (perfectlyNormalSpace_iff_hasLiftingProperty_gavrilovichProjection_typeZero
    (X := unitInterval)).mp inferInstance

/-- A copy of `ℝ` equipped with the discrete topology, whose one-point compactification is
completely normal (`T₅`) yet fails to be perfectly normal. -/
@[ext]
structure DiscreteReal : Type where
  /-- The underlying real number. -/
  val : ℝ

/-- Canonical equivalence between `DiscreteReal` and `ℝ`. -/
def discreteRealEquivReal : DiscreteReal ≃ ℝ where
  toFun := DiscreteReal.val
  invFun := DiscreteReal.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `discreteRealEquivReal`. -/
@[simp]
theorem discreteRealEquivReal_apply (x : DiscreteReal) :
    discreteRealEquivReal x = x.val := by rfl

/-- Inverse evaluation of `discreteRealEquivReal`. -/
@[simp]
theorem discreteRealEquivReal_symm_apply (r : ℝ) :
    discreteRealEquivReal.symm r = ⟨r⟩ := by rfl

/-- `DiscreteReal` is uncountable, being equivalent to `ℝ`. -/
instance : Uncountable DiscreteReal :=
  discreteRealEquivReal.uncountable_iff.mpr inferInstance

/-- Discrete topology on `DiscreteReal`. -/
instance : TopologicalSpace DiscreteReal := ⊥

/-- `DiscreteReal` carries the discrete topology. -/
instance : DiscreteTopology DiscreteReal := ⟨rfl⟩

/-- The one-point compactification of `DiscreteReal` is completely normal (hereditarily normal):
every open subset either contains `∞` (and is closed in a compact Hausdorff space, hence compact
Hausdorff and normal) or omits `∞` (and is discrete, hence normal). -/
theorem completelyNormalSpace_onePoint_discreteReal :
    CompletelyNormalSpace (OnePoint DiscreteReal) := by
  refine CompletelyNormalSpace.of_forall_isOpen_normalSpace fun U _ ↦ ?_
  by_cases hinf : OnePoint.infty ∈ U
  · have hUc : IsClosed U := by
      rw [← isOpen_compl_iff, OnePoint.isOpen_iff_of_notMem (by simp [hinf])]
      exact isOpen_discrete _
    have : CompactSpace U := isCompact_iff_compactSpace.mp hUc.isCompact
    exact NormalSpace.of_compactSpace_r1Space
  · have : DiscreteTopology U := by
      rw [discreteTopology_iff_isOpen_singleton]
      rintro ⟨x, hx⟩
      have hne : x ≠ OnePoint.infty := fun heq ↦ hinf (heq ▸ hx)
      obtain ⟨r, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hne
      have hopen : IsOpen ({(r : OnePoint DiscreteReal)} : Set (OnePoint DiscreteReal)) := by
        rw [← image_singleton, OnePoint.isOpen_image_coe]
        exact isOpen_discrete _
      convert hopen.preimage continuous_subtype_val
      ext y
      simp [Subtype.ext_iff]
    exact ⟨fun s t _ _ hst ↦
      ⟨s, t, isOpen_discrete _, isOpen_discrete _, subset_rfl, subset_rfl, hst⟩⟩

/-- The one-point compactification of `DiscreteReal` is a `T₄` space. -/
theorem t4Space_onePoint_discreteReal : T4Space (OnePoint DiscreteReal) :=
  have : CompletelyNormalSpace (OnePoint DiscreteReal) :=
    completelyNormalSpace_onePoint_discreteReal
  ⟨⟩

/-- The one-point compactification of `DiscreteReal` is not perfectly normal: the closed
singleton `{∞}` cannot be a countable intersection of open sets, because the complement of every
open neighborhood of `∞` is compact in discrete `DiscreteReal`, hence finite. -/
theorem not_perfectlyNormalSpace_onePoint_discreteReal :
    ¬PerfectlyNormalSpace (OnePoint DiscreteReal) := by
  intro hpn
  obtain ⟨T, hTopen, hTcount, hTinter⟩ :=
    (OnePoint.isClosed_infty (X := DiscreteReal)).isGδ
  have hfin : ∀ U ∈ T, (((↑) : DiscreteReal → OnePoint DiscreteReal) ⁻¹' U)ᶜ.Finite := by
    intro U hU
    have hinfU : OnePoint.infty ∈ U :=
      mem_sInter.mp (hTinter ▸ mem_singleton OnePoint.infty) U hU
    exact ((OnePoint.isOpen_iff_of_mem' hinfU).mp (hTopen U hU)).1.finite_of_discrete
  have hcount :
      (⋃ U ∈ T, (((↑) : DiscreteReal → OnePoint DiscreteReal) ⁻¹' U)ᶜ).Countable :=
    hTcount.biUnion fun U hU ↦ (hfin U hU).countable
  have huniv :
      (⋃ U ∈ T, (((↑) : DiscreteReal → OnePoint DiscreteReal) ⁻¹' U)ᶜ) = Set.univ := by
    ext r
    simp only [mem_iUnion, mem_compl_iff, mem_preimage, exists_prop, mem_univ, iff_true]
    by_contra hnot
    push Not at hnot
    have hmem : (r : OnePoint DiscreteReal) ∈ ⋂₀ T := mem_sInter.mpr hnot
    rw [← hTinter, mem_singleton_iff] at hmem
    exact OnePoint.coe_ne_infty r hmem
  rw [huniv] at hcount
  exact not_countable_univ hcount

/-- The one-point compactification of `DiscreteReal` fails to lift against
`gavrilovichProjection`, demonstrating that lifting against `gavrilovichProjection` captures
perfect normality rather than complete normality (`T₅`) or normality (`T₄`). -/
theorem not_hasLiftingProperty_onePoint_discreteReal_gavrilovichProjection :
    ¬HasLiftingProperty
      (CategoryTheory.Limits.initial.to (TopCat.of (OnePoint DiscreteReal)))
      (TopCat.ofHom gavrilovichProjection) :=
  mt (perfectlyNormalSpace_iff_hasLiftingProperty_gavrilovichProjection_typeZero
    (X := OnePoint DiscreteReal)).mpr not_perfectlyNormalSpace_onePoint_discreteReal

end Witnesses

end Papers.arxiv_2602_11178
