module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Chen, Fengkui Ju, Thomas Ågotnes,
   "Representation Theorems for Actual Powers over Two-Agent General Concurrent Game Frames",
   arXiv:2610.15476, https://arxiv.org/abs/2610.15476, DOI: https://doi.org/10.4204/EPTCS.454.6.
   Original paper copyright (c) 2026 Z. Chen, F. Ju & T. Ågotnes, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Data.Set.Restrict

/-!
# Action Frames, Actual Neighborhood Frames, and General Concurrent Game Frames

This module formalizes under standard Lean axioms Sections 2, 3, and 4.1 of `arXiv:2610.15476` at
full universe polymorphism over `AG : Type u`, `ST : Type v`, and `AC : Type w`: coalitions
(`Set AG`), joint actions (`JointAction`, `emptyJointAction`, `restrictJointAction`,
`unionJointAction`), action frames (`ActionFrame`), safe/tight sets, alpha and actual powers,
actual neighborhood frames (`ActualNeighborhoodFrame`), frame- and class-level
$\mathrm{AC}$-representation (`ActionFrame.IsACRepresentedBy`, `IsACRepresentedByClass`), general
concurrent game frames (`ActionFrame.IsGCGF`, `ActionFrame.ofGrandOutcome`), the eight frame
classes (`FrameClass`, `ActionFrame.IsXFrame`), $\mathrm{AC}$-representative neighborhood frames
(`ActualNeighborhoodFrame.IsACRepresentative`, `ActualNeighborhoodFrame.IsACXFrame`), and basic
structural facts.

## Main declarations

* `Papers.arxiv_2610_15476.JointAction`, `emptyJointAction`, `restrictJointAction`,
  `unionJointAction`, `ActionFrame`, `ActualNeighborhoodFrame`.
* `Papers.arxiv_2610_15476.ActionFrame.IsSafe`, `IsTight`, `IsAlphaPower`, `alphaEff`,
  `IsActualPower`, `PowerEnables`, `actualEff`, `toActualNeighborhoodFrame`, `IsACRepresentedBy`,
  `Papers.arxiv_2610_15476.IsACRepresentedByClass`,
  `Papers.arxiv_2610_15476.isACRepresentedByClass_of_havingness_and_enoughness`.
* `Papers.arxiv_2610_15476.FrameClass`, `ActionFrame.SatisfiesGCI`, `SatisfiesODA`, `IsGCGF`,
  `ofGrandOutcome`, `IsSerial`, `IsIndependent`, `IsDeterministic`, `IsXFrame`.
* `Papers.arxiv_2610_15476.ActualNeighborhoodFrame.HasEmptyCoalitionTriviality`, `IsLive`,
  `HasPowerInclusion`, `HasPowerDecomposition`, `IsACRepresentative`, `IsACSerial`,
  `IsACIndependent`, `IsACDeterministic`, `IsACXFrame`, and structural lemmas
  `sUnion_nbhd_eq_empty`, `nbhd_eq_empty_iff`, `nbhd_empty_eq_singleton_sUnion_univ`,
  `sUnion_subsets_eq`.

## Source correspondence

Formalizes Sections 2, 3, and 4.1 of `arXiv:2610.15476`:
* Section 2 (`\label{section: General settings}`, Subsections 2.1–2.4, Definitions 2.1, 2.3–2.6):
  `JointAction`, `emptyJointAction`, `restrictJointAction`, `unionJointAction`, `ActionFrame`,
  `ActionFrame.IsSafe`, `ActionFrame.IsTight`, `ActionFrame.IsAlphaPower`, `ActionFrame.alphaEff`,
  `ActionFrame.IsActualPower`, `ActionFrame.PowerEnables`, `ActualNeighborhoodFrame`,
  `ActionFrame.actualEff`, `ActionFrame.toActualNeighborhoodFrame`,
  `ActionFrame.IsACRepresentedBy`, `IsACRepresentedByClass`,
  `isACRepresentedByClass_of_havingness_and_enoughness`.
* Section 3 (`\label{section: Eight classes of general concurrent game frames}`, Definitions
  3.1–3.2, Fact 3.3 `\label{fact:gcgf-basic-consequences}`): `ActionFrame.SatisfiesGCI`,
  `ActionFrame.SatisfiesODA`, `ActionFrame.IsGCGF`, `ActionFrame.ofGrandOutcome`,
  `ActionFrame.IsGCGF.eq_of_out_univ_eq`, `ActionFrame.IsSerial`, `ActionFrame.IsIndependent`,
  `ActionFrame.IsDeterministic`, `FrameClass`, `ActionFrame.IsXFrame`,
  `ActionFrame.SatisfiesGCI.out_mono`, `ActionFrame.IsGCGF.out_mono`,
  `ActionFrame.IsGCGF.restrictJointAction_mem_av`, `ActionFrame.IsGCGF.out_eq_sUnion_av_univ`,
  `ActionFrame.IsGCGF.mem_out_iff_av_univ`.
* Subsection 4.1 (Definitions 4.1–4.2, Facts 4.3–4.6 `\label{fact: enabling the same
  successors}`): `ActualNeighborhoodFrame.HasEmptyCoalitionTriviality`,
  `ActualNeighborhoodFrame.IsLive`, `ActualNeighborhoodFrame.HasPowerInclusion`,
  `ActualNeighborhoodFrame.HasPowerDecomposition`, `ActualNeighborhoodFrame.IsACRepresentative`,
  `ActualNeighborhoodFrame.IsACSerial`, `ActualNeighborhoodFrame.IsACIndependent`,
  `ActualNeighborhoodFrame.IsACDeterministic`, `ActualNeighborhoodFrame.IsACXFrame`,
  `ActualNeighborhoodFrame.IsACRepresentative.sUnion_nbhd_eq_empty`,
  `ActualNeighborhoodFrame.IsACRepresentative.sUnion_nbhd_eq_univ`,
  `ActualNeighborhoodFrame.IsACRepresentative.nbhd_eq_empty_iff`,
  `ActualNeighborhoodFrame.IsACRepresentative.nbhd_nonempty_iff`,
  `ActualNeighborhoodFrame.IsACRepresentative.nbhd_empty_eq_singleton_sUnion_univ`,
  `ActualNeighborhoodFrame.IsACRepresentative.sUnion_subsets_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_15476

universe u v w

/-! ### Coalitions and joint actions -/

section JointActions

/-- A joint action of a coalition `C : Set AG` with action alphabet `AC` assigns an individual
action in `AC` to each agent in `C`. -/
abbrev JointAction {AG : Type u} (C : Set AG) (AC : Type w) : Type (max u w) := C → AC

/-- The canonical joint action of the empty coalition `∅`. -/
def emptyJointAction {AG : Type u} (AC : Type w) : JointAction (∅ : Set AG) AC :=
  fun x ↦ False.elim x.2

variable {AG : Type u} {AC : Type w}

/-- The empty coalition `∅` has a unique joint action, namely `emptyJointAction AC`. -/
instance instUniqueJointActionEmpty : Unique (JointAction (∅ : Set AG) AC) where
  default := emptyJointAction AC
  uniq _ := funext fun x ↦ False.elim x.2

/-- Every joint action of the empty coalition equals `emptyJointAction AC`. -/
theorem eq_emptyJointAction (σ : JointAction (∅ : Set AG) AC) : σ = emptyJointAction AC :=
  Subsingleton.elim σ (emptyJointAction AC)

/-- Restricts a joint action `σ` of coalition `D` to a subcoalition `C ⊆ D`. -/
def restrictJointAction {C D : Set AG} (hCD : C ⊆ D) (σ : JointAction D AC) : JointAction C AC :=
  Set.domRestrict₂ (π := fun _ ↦ AC) hCD σ

theorem restrictJointAction_def {C D : Set AG} (hCD : C ⊆ D) (σ : JointAction D AC) :
    restrictJointAction hCD σ = Set.domRestrict₂ (π := fun _ ↦ AC) hCD σ := rfl

@[simp, grind =]
theorem restrictJointAction_apply {C D : Set AG} (hCD : C ⊆ D) (σ : JointAction D AC) (x : C) :
    restrictJointAction hCD σ x = σ ⟨x.1, hCD x.2⟩ := rfl

@[simp]
theorem restrictJointAction_refl {C : Set AG} (hCC : C ⊆ C) (σ : JointAction C AC) :
    restrictJointAction hCC σ = σ := rfl

@[simp]
theorem restrictJointAction_restrictJointAction {B C D : Set AG}
    (hBC : B ⊆ C) (hCD : C ⊆ D) (σ : JointAction D AC) :
    restrictJointAction hBC (restrictJointAction hCD σ) =
      restrictJointAction (hBC.trans hCD) σ := rfl

/-- Restricting any joint action to the empty coalition yields `emptyJointAction AC`. -/
theorem restrictJointAction_empty {D : Set AG} (hD : (∅ : Set AG) ⊆ D) (σ : JointAction D AC) :
    restrictJointAction hD σ = emptyJointAction AC :=
  eq_emptyJointAction _

/-- Combines joint actions `σC` on `C` and `σD` on `D` into a joint action on `C ∪ D`, giving
priority to `σC` on `C` (which agrees with set-theoretic function union whenever `Disjoint C D`). -/
noncomputable def unionJointAction {C D : Set AG}
    (σC : JointAction C AC) (σD : JointAction D AC) : JointAction (C ∪ D) AC :=
  fun x ↦ by
    classical
    exact if hx : x.1 ∈ C then σC ⟨x.1, hx⟩ else σD ⟨x.1, x.2.resolve_left hx⟩

theorem unionJointAction_def {C D : Set AG} (σC : JointAction C AC) (σD : JointAction D AC)
    (x : ↑(C ∪ D)) [Decidable (x.1 ∈ C)] :
    unionJointAction σC σD x =
      if hx : x.1 ∈ C then σC ⟨x.1, hx⟩ else σD ⟨x.1, x.2.resolve_left hx⟩ := by
  unfold unionJointAction; congr

@[simp]
theorem unionJointAction_apply_left {C D : Set AG} (σC : JointAction C AC) (σD : JointAction D AC)
    {a : AG} {ha : a ∈ C ∪ D} (hx : a ∈ C) :
    unionJointAction σC σD ⟨a, ha⟩ = σC ⟨a, hx⟩ := by
  classical
  rw [unionJointAction_def]
  split_ifs with hC
  · rfl
  · exact False.elim (hC hx)

/-- Evaluates `unionJointAction σC σD` on an agent `a ∈ D` when `C` and `D` are disjoint. -/
theorem unionJointAction_apply_right {C D : Set AG} {σC : JointAction C AC} {σD : JointAction D AC}
    (hCD : Disjoint C D) {a : AG} {ha : a ∈ C ∪ D} (hx : a ∈ D) :
    unionJointAction σC σD ⟨a, ha⟩ = σD ⟨a, hx⟩ := by
  classical
  have hnotC : a ∉ C := Disjoint.notMem_of_mem_right hCD hx
  rw [unionJointAction_def]
  split_ifs with hC
  · exact False.elim (hnotC hC)
  · rfl

@[simp]
theorem restrictJointAction_unionJointAction_left {C D : Set AG}
    (σC : JointAction C AC) (σD : JointAction D AC) :
    restrictJointAction Set.subset_union_left (unionJointAction σC σD) = σC := by
  ext ⟨a, hx⟩; simp [hx]

/-- Restricting `unionJointAction σC σD` to `D` recovers `σD` whenever `Disjoint C D`. -/
theorem restrictJointAction_unionJointAction_right {C D : Set AG} (hCD : Disjoint C D)
    (σC : JointAction C AC) (σD : JointAction D AC) :
    restrictJointAction Set.subset_union_right (unionJointAction σC σD) = σD := by
  ext ⟨a, hx⟩
  simp only [restrictJointAction_apply]
  exact unionJointAction_apply_right hCD hx

end JointActions

/-! ### Action frames, alpha and actual powers, and actual neighborhood frames -/

/-- An action frame over agent type `AG`, state type `ST`, and action type `AC`, equipping each
coalition `C` with an availability function `av C` and an outcome function `out C`. -/
@[ext]
structure ActionFrame (AG : Type u) (ST : Type v) (AC : Type w) where
  /-- The set of joint actions available to coalition `C` at state `s`. -/
  av : (C : Set AG) → ST → Set (JointAction C AC)
  /-- The set of possible outcome states when coalition `C` performs joint action `σ` at `s`. -/
  out : (C : Set AG) → ST → JointAction C AC → Set ST

/-- An actual neighborhood frame over agent type `AG` and state type `ST`, assigning to each
coalition `C` and state `s` a collection `nbhd C s` of subsets of `ST`. -/
@[ext]
structure ActualNeighborhoodFrame (AG : Type u) (ST : Type v) where
  /-- The actual neighborhood function mapping a coalition `C` and state `s` to its family of
  actual powers at `s`. -/
  nbhd : Set AG → ST → Set (Set ST)

namespace ActionFrame

section Powers

variable {AG : Type u} {ST : Type v} {AC : Type w}

/-- A set of states `X` is safe for joint action `σ` at state `s` if `AF.out C s σ ⊆ X`, meaning
that performing `σ` at `s` guarantees the resulting outcome lies in `X`. -/
def IsSafe (AF : ActionFrame AG ST AC) (s : ST) {C : Set AG}
    (σ : JointAction C AC) (X : Set ST) : Prop := AF.out C s σ ⊆ X
theorem isSafe_def (AF : ActionFrame AG ST AC) (s : ST) {C : Set AG}
    (σ : JointAction C AC) (X : Set ST) : AF.IsSafe s σ X = (AF.out C s σ ⊆ X) := rfl
@[simp, grind =] theorem isSafe_iff (AF : ActionFrame AG ST AC) (s : ST) {C : Set AG}
    (σ : JointAction C AC) (X : Set ST) : AF.IsSafe s σ X ↔ AF.out C s σ ⊆ X := Iff.rfl

/-- A set of states `X` is tight for joint action `σ` at state `s` if `X ⊆ AF.out C s σ`, meaning
that every state in `X` can occur as an outcome compatible with performing `σ` at `s`. -/
def IsTight (AF : ActionFrame AG ST AC) (s : ST) {C : Set AG}
    (σ : JointAction C AC) (X : Set ST) : Prop := X ⊆ AF.out C s σ
theorem isTight_def (AF : ActionFrame AG ST AC) (s : ST) {C : Set AG}
    (σ : JointAction C AC) (X : Set ST) : AF.IsTight s σ X = (X ⊆ AF.out C s σ) := rfl
@[simp, grind =] theorem isTight_iff (AF : ActionFrame AG ST AC) (s : ST) {C : Set AG}
    (σ : JointAction C AC) (X : Set ST) : AF.IsTight s σ X ↔ X ⊆ AF.out C s σ := Iff.rfl

/-- A set of states `X` is an alpha power of coalition `C` at state `s` if `X` is safe for some
available joint action of `C` at `s`. -/
def IsAlphaPower (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) : Prop :=
  ∃ σ ∈ AF.av C s, AF.IsSafe s σ X
theorem isAlphaPower_def (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) :
    AF.IsAlphaPower C s X = (∃ σ ∈ AF.av C s, AF.IsSafe s σ X) := rfl
@[simp, grind =] theorem isAlphaPower_iff (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST)
    (X : Set ST) : AF.IsAlphaPower C s X ↔ ∃ σ ∈ AF.av C s, AF.out C s σ ⊆ X := Iff.rfl

/-- Alpha powers are upward closed under set inclusion. -/
theorem IsAlphaPower.mono {AF : ActionFrame AG ST AC} {C : Set AG} {s : ST} {X X' : Set ST}
    (hX : AF.IsAlphaPower C s X) (hXX' : X ⊆ X') : AF.IsAlphaPower C s X' := by
  rcases hX with ⟨σ, hσ, hsub⟩
  exact ⟨σ, hσ, hsub.trans hXX'⟩

/-- The alpha effectivity function assigning to coalition `C` and state `s` the set of all alpha
powers of `C` at `s`. -/
def alphaEff (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) : Set (Set ST) :=
  {X | AF.IsAlphaPower C s X}
theorem alphaEff_def (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) :
    AF.alphaEff C s = {X | AF.IsAlphaPower C s X} := rfl
@[simp, grind =] theorem mem_alphaEff_iff (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST)
    (X : Set ST) : X ∈ AF.alphaEff C s ↔ AF.IsAlphaPower C s X := Iff.rfl

/-- A set of states `X` is an actual power of coalition `C` at state `s` if `X` is both safe and
tight for some available joint action of `C` at `s`. -/
def IsActualPower (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) : Prop :=
  ∃ σ ∈ AF.av C s, AF.IsSafe s σ X ∧ AF.IsTight s σ X
theorem isActualPower_def (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) :
    AF.IsActualPower C s X = (∃ σ ∈ AF.av C s, AF.IsSafe s σ X ∧ AF.IsTight s σ X) := rfl

/-- Actual powers of `C` at `s` are precisely the exact outcome sets `AF.out C s σ` of available
joint actions `σ ∈ AF.av C s`. -/
theorem isActualPower_iff (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) :
    AF.IsActualPower C s X ↔ ∃ σ ∈ AF.av C s, AF.out C s σ = X := by
  unfold IsActualPower
  exact ⟨fun ⟨σ, hσ, hsafe, htight⟩ ↦ ⟨σ, hσ, Set.Subset.antisymm hsafe htight⟩,
    fun ⟨σ, hσ, hX⟩ ↦ ⟨σ, hσ, hX.le, hX.ge⟩⟩

/-- Every actual power of `C` at `s` is also an alpha power of `C` at `s`. -/
theorem IsActualPower.isAlphaPower {AF : ActionFrame AG ST AC} {C : Set AG} {s : ST} {X : Set ST}
    (hX : AF.IsActualPower C s X) : AF.IsAlphaPower C s X := by
  rcases hX with ⟨σ, hσ, hsafe, _⟩
  exact ⟨σ, hσ, hsafe⟩

/-- Alpha powers are precisely the supersets of actual powers. -/
theorem isAlphaPower_iff_exists_isActualPower_subset
    (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) :
    AF.IsAlphaPower C s X ↔ ∃ Y, AF.IsActualPower C s Y ∧ Y ⊆ X :=
  ⟨fun ⟨σ, hσ, hsafe⟩ ↦ ⟨AF.out C s σ, (isActualPower_iff AF C s _).mpr ⟨σ, hσ, rfl⟩, hsafe⟩,
    fun ⟨_, hY, hYX⟩ ↦ hY.isAlphaPower.mono hYX⟩

/-- A power `X : Set ST` enables a state `t : ST` if `t ∈ X`. -/
def PowerEnables (X : Set ST) (t : ST) : Prop := t ∈ X
theorem powerEnables_def (X : Set ST) (t : ST) : PowerEnables X t = (t ∈ X) := rfl
@[simp, grind =] theorem powerEnables_iff (X : Set ST) (t : ST) : PowerEnables X t ↔ t ∈ X :=
  Iff.rfl

/-- The actual effectivity function of an action frame `AF`, mapping coalition `C` and state `s`
to `{AF.out C s σ | σ ∈ AF.av C s}`. -/
def actualEff (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) : Set (Set ST) :=
  {X | ∃ σ ∈ AF.av C s, AF.out C s σ = X}
theorem actualEff_def (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) :
    AF.actualEff C s = {X | ∃ σ ∈ AF.av C s, AF.out C s σ = X} := rfl
@[simp, grind =] theorem mem_actualEff_iff (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST)
    (X : Set ST) : X ∈ AF.actualEff C s ↔ ∃ σ ∈ AF.av C s, AF.out C s σ = X := Iff.rfl

/-- Membership in `AF.actualEff C s` coincides with `AF.IsActualPower C s`. -/
theorem mem_actualEff_iff_isActualPower
    (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) :
    X ∈ AF.actualEff C s ↔ AF.IsActualPower C s X :=
  (isActualPower_iff AF C s X).symm

/-- The outcome set of any available joint action belongs to `AF.actualEff C s`. -/
theorem out_mem_actualEff {AF : ActionFrame AG ST AC} {C : Set AG} {s : ST}
    {σ : JointAction C AC} (hσ : σ ∈ AF.av C s) : AF.out C s σ ∈ AF.actualEff C s :=
  ⟨σ, hσ, rfl⟩

/-- The induced actual neighborhood frame `(ST, AF.actualEff)` of an action frame `AF`. -/
def toActualNeighborhoodFrame (AF : ActionFrame AG ST AC) : ActualNeighborhoodFrame AG ST where
  nbhd := AF.actualEff
theorem toActualNeighborhoodFrame_def (AF : ActionFrame AG ST AC) :
    AF.toActualNeighborhoodFrame = ⟨AF.actualEff⟩ := rfl
@[simp, grind =] theorem toActualNeighborhoodFrame_nbhd (AF : ActionFrame AG ST AC) :
    AF.toActualNeighborhoodFrame.nbhd = AF.actualEff := rfl

/-- An action frame `AF` is $\mathrm{AC}$-represented by an actual neighborhood frame `NF` if
`AF.actualEff C = NF.nbhd C` for every coalition `C`. -/
def IsACRepresentedBy (AF : ActionFrame AG ST AC) (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ C : Set AG, AF.actualEff C = NF.nbhd C
theorem isACRepresentedBy_def (AF : ActionFrame AG ST AC) (NF : ActualNeighborhoodFrame AG ST) :
    AF.IsACRepresentedBy NF = ∀ C : Set AG, AF.actualEff C = NF.nbhd C := rfl
theorem isACRepresentedBy_iff (AF : ActionFrame AG ST AC) (NF : ActualNeighborhoodFrame AG ST) :
    AF.IsACRepresentedBy NF ↔ ∀ C : Set AG, AF.actualEff C = NF.nbhd C := Iff.rfl

/-- Pointwise characterization of $\mathrm{AC}$-representation across all coalitions and states. -/
theorem isACRepresentedBy_iff_forall
    (AF : ActionFrame AG ST AC) (NF : ActualNeighborhoodFrame AG ST) :
    AF.IsACRepresentedBy NF ↔ ∀ (C : Set AG) (s : ST), AF.actualEff C s = NF.nbhd C s :=
  ⟨fun h C s ↦ congrFun (h C) s, fun h C ↦ funext (h C)⟩

@[simp] theorem isACRepresentedBy_toActualNeighborhoodFrame (AF : ActionFrame AG ST AC) :
    AF.IsACRepresentedBy AF.toActualNeighborhoodFrame := fun _ ↦ rfl

/-- Pointwise equality `AF.actualEff C s = NF.nbhd C s` extracted from `AF.IsACRepresentedBy NF`. -/
theorem IsACRepresentedBy.actualEff_eq {AF : ActionFrame AG ST AC}
    {NF : ActualNeighborhoodFrame AG ST} (h : AF.IsACRepresentedBy NF) (C : Set AG) (s : ST) :
    AF.actualEff C s = NF.nbhd C s :=
  congrFun (h C) s

/-- Membership characterization in `NF.nbhd C s` when `AF` is $\mathrm{AC}$-represented by `NF`. -/
theorem IsACRepresentedBy.mem_nbhd_iff {AF : ActionFrame AG ST AC}
    {NF : ActualNeighborhoodFrame AG ST} (h : AF.IsACRepresentedBy NF)
    {C : Set AG} {s : ST} {X : Set ST} :
    X ∈ NF.nbhd C s ↔ ∃ σ ∈ AF.av C s, AF.out C s σ = X := by
  rw [← h.actualEff_eq, mem_actualEff_iff]

end Powers

end ActionFrame

section ClassRepresentation

/-- A class of action frames `AFClass` (over nonempty state and action types in `Type v`) is
$\mathrm{AC}$-represented by a class of actual neighborhood frames `NFClass` if every action frame
in `AFClass` is $\mathrm{AC}$-represented by some frame in `NFClass`, and every actual neighborhood
frame in `NFClass` $\mathrm{AC}$-represents some action frame in `AFClass`. -/
def IsACRepresentedByClass {AG : Type u}
    (AFClass : ∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC],
      ActionFrame AG ST AC → Prop)
    (NFClass : ∀ (ST : Type v) [Nonempty ST], ActualNeighborhoodFrame AG ST → Prop) : Prop :=
  (∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC] (AF : ActionFrame AG ST AC),
    AFClass ST AC AF → ∃ NF, NFClass ST NF ∧ AF.IsACRepresentedBy NF) ∧
  (∀ (ST : Type v) [Nonempty ST] (NF : ActualNeighborhoodFrame AG ST),
    NFClass ST NF → ∃ (AC : Type v) (_ : Nonempty AC),
      ∃ AF : ActionFrame AG ST AC, AFClass ST AC AF ∧ AF.IsACRepresentedBy NF)

theorem isACRepresentedByClass_def {AG : Type u}
    (AFClass : ∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC],
      ActionFrame AG ST AC → Prop)
    (NFClass : ∀ (ST : Type v) [Nonempty ST], ActualNeighborhoodFrame AG ST → Prop) :
    IsACRepresentedByClass AFClass NFClass =
      ((∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC] (AF : ActionFrame AG ST AC),
        AFClass ST AC AF → ∃ NF, NFClass ST NF ∧ AF.IsACRepresentedBy NF) ∧
      (∀ (ST : Type v) [Nonempty ST] (NF : ActualNeighborhoodFrame AG ST),
        NFClass ST NF → ∃ (AC : Type v) (_ : Nonempty AC),
          ∃ AF : ActionFrame AG ST AC, AFClass ST AC AF ∧ AF.IsACRepresentedBy NF)) := rfl

theorem isACRepresentedByClass_iff {AG : Type u}
    (AFClass : ∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC],
      ActionFrame AG ST AC → Prop)
    (NFClass : ∀ (ST : Type v) [Nonempty ST], ActualNeighborhoodFrame AG ST → Prop) :
    IsACRepresentedByClass AFClass NFClass ↔
      (∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC] (AF : ActionFrame AG ST AC),
        AFClass ST AC AF → ∃ NF, NFClass ST NF ∧ AF.IsACRepresentedBy NF) ∧
      (∀ (ST : Type v) [Nonempty ST] (NF : ActualNeighborhoodFrame AG ST),
        NFClass ST NF → ∃ (AC : Type v) (_ : Nonempty AC),
          ∃ AF : ActionFrame AG ST AC, AFClass ST AC AF ∧ AF.IsACRepresentedBy NF) := Iff.rfl

/-- Establishes `IsACRepresentedByClass AFClass NFClass` from havingness (necessity: every actual
neighborhood frame $\mathrm{AC}$-representing a frame in `AFClass` belongs to `NFClass`) and
enoughness (sufficiency: every frame in `NFClass` $\mathrm{AC}$-represents some frame in
`AFClass`). -/
theorem isACRepresentedByClass_of_havingness_and_enoughness {AG : Type u}
    {AFClass : ∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC],
      ActionFrame AG ST AC → Prop}
    {NFClass : ∀ (ST : Type v) [Nonempty ST], ActualNeighborhoodFrame AG ST → Prop}
    (hHaving : ∀ (ST : Type v) [Nonempty ST] (AC : Type v) [Nonempty AC]
      (AF : ActionFrame AG ST AC) (NF : ActualNeighborhoodFrame AG ST),
      AFClass ST AC AF → AF.IsACRepresentedBy NF → NFClass ST NF)
    (hEnough : ∀ (ST : Type v) [Nonempty ST] (NF : ActualNeighborhoodFrame AG ST),
      NFClass ST NF → ∃ (AC : Type v) (_ : Nonempty AC),
        ∃ AF : ActionFrame AG ST AC, AFClass ST AC AF ∧ AF.IsACRepresentedBy NF) :
    IsACRepresentedByClass AFClass NFClass :=
  ⟨fun ST hST AC hAC AF hAF ↦ ⟨AF.toActualNeighborhoodFrame,
    @hHaving ST hST AC hAC AF AF.toActualNeighborhoodFrame hAF
      AF.isACRepresentedBy_toActualNeighborhoodFrame,
    AF.isACRepresentedBy_toActualNeighborhoodFrame⟩, hEnough⟩

end ClassRepresentation

/-! ### Eight frame-class labels $\mathrm{ES}$ -/

/-- The eight labels in $\mathrm{ES} = \{\epsilon, \mathtt{S}, \mathtt{I}, \mathtt{D},
\mathtt{SI}, \mathtt{SD}, \mathtt{ID}, \mathtt{SID}\}$ encoding all subsets of seriality
($\mathtt{S}$), independence ($\mathtt{I}$), and determinism ($\mathtt{D}$). -/
inductive FrameClass : Type
  /-- The empty combination $\epsilon$. -/ | eps
  /-- Seriality ($\mathtt{S}$) only. -/ | S
  /-- Independence ($\mathtt{I}$) only. -/ | I
  /-- Determinism ($\mathtt{D}$) only. -/ | D
  /-- Seriality and independence ($\mathtt{SI}$). -/ | SI
  /-- Seriality and determinism ($\mathtt{SD}$). -/ | SD
  /-- Independence and determinism ($\mathtt{ID}$). -/ | ID
  /-- Seriality, independence, and determinism ($\mathtt{SID}$). -/ | SID
  deriving DecidableEq, Repr

namespace FrameClass

/-- Finite enumeration of all eight frame-class labels in $\mathrm{ES}$. -/
instance instFintype : Fintype FrameClass where
  elems := {.eps, .S, .I, .D, .SI, .SD, .ID, .SID}
  complete x := by cases x <;> decide

/-- Whether the frame-class label includes seriality ($\mathtt{S}$). -/
def hasS : FrameClass → Bool
  | .eps | .I | .D | .ID => false | .S | .SI | .SD | .SID => true

/-- Whether the frame-class label includes independence ($\mathtt{I}$). -/
def hasI : FrameClass → Bool
  | .eps | .S | .D | .SD => false | .I | .SI | .ID | .SID => true

/-- Whether the frame-class label includes determinism ($\mathtt{D}$). -/
def hasD : FrameClass → Bool
  | .eps | .S | .I | .SI => false | .D | .SD | .ID | .SID => true

@[simp] theorem hasS_eps : eps.hasS = false := rfl
@[simp] theorem hasS_S : S.hasS = true := rfl
@[simp] theorem hasS_I : I.hasS = false := rfl
@[simp] theorem hasS_D : D.hasS = false := rfl
@[simp] theorem hasS_SI : SI.hasS = true := rfl
@[simp] theorem hasS_SD : SD.hasS = true := rfl
@[simp] theorem hasS_ID : ID.hasS = false := rfl
@[simp] theorem hasS_SID : SID.hasS = true := rfl
@[simp] theorem hasI_eps : eps.hasI = false := rfl
@[simp] theorem hasI_S : S.hasI = false := rfl
@[simp] theorem hasI_I : I.hasI = true := rfl
@[simp] theorem hasI_D : D.hasI = false := rfl
@[simp] theorem hasI_SI : SI.hasI = true := rfl
@[simp] theorem hasI_SD : SD.hasI = false := rfl
@[simp] theorem hasI_ID : ID.hasI = true := rfl
@[simp] theorem hasI_SID : SID.hasI = true := rfl
@[simp] theorem hasD_eps : eps.hasD = false := rfl
@[simp] theorem hasD_S : S.hasD = false := rfl
@[simp] theorem hasD_I : I.hasD = false := rfl
@[simp] theorem hasD_D : D.hasD = true := rfl
@[simp] theorem hasD_SI : SI.hasD = false := rfl
@[simp] theorem hasD_SD : SD.hasD = true := rfl
@[simp] theorem hasD_ID : ID.hasD = true := rfl
@[simp] theorem hasD_SID : SID.hasD = true := rfl

/-- Reconstructs a `FrameClass` label from its `(hasS, hasI, hasD)` Boolean flags. -/
def ofBoolTriple : Bool × Bool × Bool → FrameClass
  | (false, false, false) => .eps | (true, false, false) => .S
  | (false, true, false) => .I | (false, false, true) => .D
  | (true, true, false) => .SI | (true, false, true) => .SD
  | (false, true, true) => .ID | (true, true, true) => .SID

/-- Equivalence between `FrameClass` and triples of Booleans `(hasS, hasI, hasD)`. -/
def equivBoolTriple : FrameClass ≃ Bool × Bool × Bool where
  toFun X := (X.hasS, X.hasI, X.hasD)
  invFun := ofBoolTriple
  left_inv X := by cases X <;> rfl
  right_inv | (bS, bI, bD) => by cases bS <;> cases bI <;> cases bD <;> rfl

@[simp] theorem equivBoolTriple_apply (X : FrameClass) :
    equivBoolTriple X = (X.hasS, X.hasI, X.hasD) := rfl
@[simp] theorem equivBoolTriple_symm_apply (t : Bool × Bool × Bool) :
    equivBoolTriple.symm t = ofBoolTriple t := rfl

end FrameClass

/-- There are exactly eight frame-class labels in `FrameClass`. -/
@[simp] theorem card_frameClass : Fintype.card FrameClass = 8 := rfl

/-! ### General concurrent game frames and eight classes -/

namespace ActionFrame

section GCGF

variable {AG : Type u} {ST : Type v} {AC : Type w}

/-- The grand-coalition-induced outcome condition (`GCI`): for every coalition `C`, state `s`, and
joint action `σC` of `C`, `AF.out C s σC` is the union of `AF.out Set.univ s σ` over all grand
joint actions `σ` restricting to `σC` on `C`. -/
def SatisfiesGCI (AF : ActionFrame AG ST AC) : Prop :=
  ∀ (C : Set AG) (s : ST) (σC : JointAction C AC),
    AF.out C s σC = ⋃₀ {Y : Set ST | ∃ σ : JointAction Set.univ AC,
      restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y}
theorem satisfiesGCI_def (AF : ActionFrame AG ST AC) :
    AF.SatisfiesGCI = ∀ (C : Set AG) (s : ST) (σC : JointAction C AC),
      AF.out C s σC = ⋃₀ {Y : Set ST | ∃ σ : JointAction Set.univ AC,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y} := rfl
theorem satisfiesGCI_iff (AF : ActionFrame AG ST AC) :
    AF.SatisfiesGCI ↔ ∀ (C : Set AG) (s : ST) (σC : JointAction C AC),
      AF.out C s σC = ⋃₀ {Y : Set ST | ∃ σ : JointAction Set.univ AC,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y} := Iff.rfl

/-- Elementwise characterization of outcomes under `SatisfiesGCI`: `t ∈ AF.out C s σC` if and only
if some grand joint action `σ` extending `σC` yields `t ∈ AF.out Set.univ s σ`. -/
theorem SatisfiesGCI.mem_out_iff {AF : ActionFrame AG ST AC} (hGCI : AF.SatisfiesGCI)
    {C : Set AG} {s t : ST} {σC : JointAction C AC} :
    t ∈ AF.out C s σC ↔ ∃ σ : JointAction Set.univ AC,
      restrictJointAction (Set.subset_univ C) σ = σC ∧ t ∈ AF.out Set.univ s σ := by
  rw [hGCI C s σC, Set.mem_sUnion]
  exact ⟨fun ⟨_, ⟨σ, hres, rfl⟩, ht⟩ ↦ ⟨σ, hres, ht⟩,
    fun ⟨σ, hres, ht⟩ ↦ ⟨AF.out Set.univ s σ, ⟨σ, hres, rfl⟩, ht⟩⟩

/-- Outcome monotonicity under `SatisfiesGCI`: if `C ⊆ D` and `σD` restricts to `σC`, then
`AF.out D s σD ⊆ AF.out C s σC`. -/
theorem SatisfiesGCI.out_mono {AF : ActionFrame AG ST AC} (hGCI : AF.SatisfiesGCI)
    {s : ST} {C D : Set AG} (hCD : C ⊆ D) {σC : JointAction C AC} {σD : JointAction D AC}
    (hres : restrictJointAction hCD σD = σC) :
    AF.out D s σD ⊆ AF.out C s σC := by
  intro t ht
  rcases hGCI.mem_out_iff.mp ht with ⟨σ, hσD, htσ⟩
  refine hGCI.mem_out_iff.mpr ⟨σ, ?_, htσ⟩
  rw [← hres, ← hσD, restrictJointAction_restrictJointAction]

/-- Outcome monotonicity specialized to `restrictJointAction hCD σD`. -/
theorem SatisfiesGCI.out_subset_out_restrictJointAction {AF : ActionFrame AG ST AC}
    (hGCI : AF.SatisfiesGCI) {s : ST} {C D : Set AG} (hCD : C ⊆ D) (σD : JointAction D AC) :
    AF.out D s σD ⊆ AF.out C s (restrictJointAction hCD σD) :=
  hGCI.out_mono hCD rfl

/-- The outcome-driven availability condition (`ODA`): at every state `s` and coalition `C`, a
joint action `σC` is available if and only if its outcome set `AF.out C s σC` is nonempty. -/
def SatisfiesODA (AF : ActionFrame AG ST AC) : Prop :=
  ∀ (C : Set AG) (s : ST), AF.av C s = {σC : JointAction C AC | (AF.out C s σC).Nonempty}
theorem satisfiesODA_def (AF : ActionFrame AG ST AC) :
    AF.SatisfiesODA = ∀ (C : Set AG) (s : ST),
      AF.av C s = {σC : JointAction C AC | (AF.out C s σC).Nonempty} := rfl
theorem satisfiesODA_iff (AF : ActionFrame AG ST AC) :
    AF.SatisfiesODA ↔ ∀ (C : Set AG) (s : ST),
      AF.av C s = {σC : JointAction C AC | (AF.out C s σC).Nonempty} := Iff.rfl

/-- Under `SatisfiesODA`, `σC ∈ AF.av C s` if and only if `(AF.out C s σC).Nonempty`. -/
theorem SatisfiesODA.mem_av_iff {AF : ActionFrame AG ST AC} (hODA : AF.SatisfiesODA)
    {C : Set AG} {s : ST} {σC : JointAction C AC} :
    σC ∈ AF.av C s ↔ (AF.out C s σC).Nonempty := by rw [hODA C s]; rfl

/-- Under `SatisfiesODA`, every available joint action has a nonempty outcome set. -/
theorem SatisfiesODA.out_nonempty_of_mem_av {AF : ActionFrame AG ST AC} (hODA : AF.SatisfiesODA)
    {C : Set AG} {s : ST} {σC : JointAction C AC} (hσC : σC ∈ AF.av C s) :
    (AF.out C s σC).Nonempty :=
  hODA.mem_av_iff.mp hσC

/-- Under `SatisfiesODA`, every unavailable joint action has an empty outcome set. -/
theorem SatisfiesODA.out_eq_empty_of_notMem_av {AF : ActionFrame AG ST AC} (hODA : AF.SatisfiesODA)
    {C : Set AG} {s : ST} {σC : JointAction C AC} (hσC : σC ∉ AF.av C s) :
    AF.out C s σC = ∅ :=
  Set.not_nonempty_iff_eq_empty.mp (mt hODA.mem_av_iff.mpr hσC)

/-- Under `SatisfiesODA`, `SatisfiesGCI` is equivalent to expressing `AF.out C s σC` as the union
of `AF.out Set.univ s σ` over *available* grand joint actions `σ ∈ AF.av Set.univ s` restricting to
`σC`. -/
theorem SatisfiesODA.satisfiesGCI_iff_av_univ {AF : ActionFrame AG ST AC} (hODA : AF.SatisfiesODA) :
    AF.SatisfiesGCI ↔ ∀ (C : Set AG) (s : ST) (σC : JointAction C AC),
      AF.out C s σC = ⋃₀ {Y : Set ST | ∃ σ ∈ AF.av Set.univ s,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y} := by
  have hsUnionEq : ∀ (C : Set AG) (s : ST) (σC : JointAction C AC),
      ⋃₀ {Y : Set ST | ∃ σ : JointAction Set.univ AC,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y} =
      ⋃₀ {Y : Set ST | ∃ σ ∈ AF.av Set.univ s,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y} := by
    intro C s σC; ext t
    simp only [Set.mem_sUnion, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, ⟨σ, hres, rfl⟩, ht⟩ ↦
        ⟨AF.out Set.univ s σ, ⟨σ, hODA.mem_av_iff.mpr ⟨t, ht⟩, hres, rfl⟩, ht⟩,
      fun ⟨_, ⟨σ, _, hres, rfl⟩, ht⟩ ↦ ⟨AF.out Set.univ s σ, ⟨σ, hres, rfl⟩, ht⟩⟩
  simp only [satisfiesGCI_iff, hsUnionEq]

/-- An action frame is a general concurrent game frame (`GCGF`) if it satisfies both the
grand-coalition-induced outcome condition (`SatisfiesGCI`) and the outcome-driven availability
condition (`SatisfiesODA`). -/
def IsGCGF (AF : ActionFrame AG ST AC) : Prop := AF.SatisfiesGCI ∧ AF.SatisfiesODA
theorem isGCGF_def (AF : ActionFrame AG ST AC) :
    AF.IsGCGF = (AF.SatisfiesGCI ∧ AF.SatisfiesODA) := rfl
@[simp, grind =] theorem isGCGF_iff (AF : ActionFrame AG ST AC) :
    AF.IsGCGF ↔ AF.SatisfiesGCI ∧ AF.SatisfiesODA := Iff.rfl

/-- Extracts `SatisfiesGCI` from `IsGCGF`. -/
theorem IsGCGF.satisfiesGCI {AF : ActionFrame AG ST AC} (h : AF.IsGCGF) : AF.SatisfiesGCI := h.1

/-- Extracts `SatisfiesODA` from `IsGCGF`. -/
theorem IsGCGF.satisfiesODA {AF : ActionFrame AG ST AC} (h : AF.IsGCGF) : AF.SatisfiesODA := h.2

/-- Constructs the canonical general concurrent game frame determined by a grand-coalition outcome
function `outUniv : ST → JointAction Set.univ AC → Set ST`. -/
def ofGrandOutcome (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST) :
    ActionFrame AG ST AC :=
  let outFn : (C : Set AG) → ST → JointAction C AC → Set ST := fun C s σC ↦
    ⋃₀ {Y : Set ST | ∃ σ : JointAction Set.univ AC,
      restrictJointAction (Set.subset_univ C) σ = σC ∧ outUniv s σ = Y}
  { av := fun C s ↦ {σC : JointAction C AC | (outFn C s σC).Nonempty}, out := outFn }

@[simp]
theorem ofGrandOutcome_out_univ (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST)
    (s : ST) (σ : JointAction (Set.univ : Set AG) AC) :
    (ofGrandOutcome outUniv).out Set.univ s σ = outUniv s σ := by
  ext t
  simp only [ofGrandOutcome, Set.mem_sUnion, restrictJointAction_refl]
  exact ⟨fun ⟨_, ⟨_, rfl, rfl⟩, ht⟩ ↦ ht, fun ht ↦ ⟨outUniv s σ, ⟨σ, rfl, rfl⟩, ht⟩⟩

/-- Every action frame built via `ofGrandOutcome` is a general concurrent game frame. -/
theorem isGCGF_ofGrandOutcome (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST) :
    (ofGrandOutcome outUniv).IsGCGF := by
  refine ⟨fun C s σC ↦ ?_, fun _ _ ↦ rfl⟩
  simp only [ofGrandOutcome_out_univ]; rfl

/-- A general concurrent game frame is uniquely determined by its grand-coalition outcome function
`AF.out Set.univ`. -/
theorem IsGCGF.eq_of_out_univ_eq {AF₁ AF₂ : ActionFrame AG ST AC}
    (h₁ : AF₁.IsGCGF) (h₂ : AF₂.IsGCGF) (hout : AF₁.out Set.univ = AF₂.out Set.univ) :
    AF₁ = AF₂ := by
  have houtAll : AF₁.out = AF₂.out := by
    ext C s σC t
    rw [h₁.satisfiesGCI.mem_out_iff, h₂.satisfiesGCI.mem_out_iff, hout]
  ext C s x
  · rw [h₁.satisfiesODA.mem_av_iff, h₂.satisfiesODA.mem_av_iff, houtAll]
  · rw [houtAll]

/-- Outcome monotonicity for general concurrent game frames: if `C ⊆ D` and `σD` restricts to `σC`,
then `AF.out D s σD ⊆ AF.out C s σC`. -/
theorem IsGCGF.out_mono {AF : ActionFrame AG ST AC} (h : AF.IsGCGF)
    {s : ST} {C D : Set AG} (hCD : C ⊆ D) {σC : JointAction C AC} {σD : JointAction D AC}
    (hres : restrictJointAction hCD σD = σC) :
    AF.out D s σD ⊆ AF.out C s σC :=
  h.satisfiesGCI.out_mono hCD hres

/-- Availability monotonicity under restriction in a general concurrent game frame: if `C ⊆ D` and
`σD ∈ AF.av D s`, then `restrictJointAction hCD σD ∈ AF.av C s`. -/
theorem IsGCGF.restrictJointAction_mem_av {AF : ActionFrame AG ST AC} (h : AF.IsGCGF)
    {s : ST} {C D : Set AG} (hCD : C ⊆ D) {σD : JointAction D AC} (hσD : σD ∈ AF.av D s) :
    restrictJointAction hCD σD ∈ AF.av C s :=
  h.satisfiesODA.mem_av_iff.mpr
    ((h.satisfiesODA.out_nonempty_of_mem_av hσD).mono (h.out_mono hCD rfl))

/-- Alternative `GCI` characterization for general concurrent game frames: `AF.out C s σC` is the
union of `AF.out Set.univ s σ` over available grand joint actions `σ ∈ AF.av Set.univ s`
restricting to `σC`. -/
theorem IsGCGF.out_eq_sUnion_av_univ {AF : ActionFrame AG ST AC} (h : AF.IsGCGF)
    (C : Set AG) (s : ST) (σC : JointAction C AC) :
    AF.out C s σC = ⋃₀ {Y : Set ST | ∃ σ ∈ AF.av Set.univ s,
      restrictJointAction (Set.subset_univ C) σ = σC ∧ AF.out Set.univ s σ = Y} :=
  (h.satisfiesODA.satisfiesGCI_iff_av_univ.mp h.satisfiesGCI) C s σC

/-- Elementwise form of the alternative `GCI` characterization for general concurrent game frames:
`t ∈ AF.out C s σC` if and only if some `σ ∈ AF.av Set.univ s` restricting to `σC` satisfies
`t ∈ AF.out Set.univ s σ`. -/
theorem IsGCGF.mem_out_iff_av_univ {AF : ActionFrame AG ST AC} (h : AF.IsGCGF)
    {C : Set AG} {s t : ST} {σC : JointAction C AC} :
    t ∈ AF.out C s σC ↔ ∃ σ ∈ AF.av Set.univ s,
      restrictJointAction (Set.subset_univ C) σ = σC ∧ t ∈ AF.out Set.univ s σ := by
  rw [h.out_eq_sUnion_av_univ C s σC, Set.mem_sUnion]
  exact ⟨fun ⟨_, ⟨σ, hσ, hres, rfl⟩, ht⟩ ↦ ⟨σ, hσ, hres, ht⟩,
    fun ⟨σ, hσ, hres, ht⟩ ↦ ⟨AF.out Set.univ s σ, ⟨σ, hσ, hres, rfl⟩, ht⟩⟩

/-- Seriality of an action frame: every coalition has at least one available joint action at every
state. -/
def IsSerial (AF : ActionFrame AG ST AC) : Prop := ∀ (C : Set AG) (s : ST), (AF.av C s).Nonempty
theorem isSerial_def (AF : ActionFrame AG ST AC) :
    AF.IsSerial = ∀ (C : Set AG) (s : ST), (AF.av C s).Nonempty := rfl
theorem isSerial_iff (AF : ActionFrame AG ST AC) :
    AF.IsSerial ↔ ∀ (C : Set AG) (s : ST), (AF.av C s).Nonempty := Iff.rfl

/-- Independence of agents in an action frame: at every state `s`, available joint actions of
disjoint coalitions `C` and `D` combine into an available joint action `unionJointAction σC σD` of
`C ∪ D`. -/
def IsIndependent (AF : ActionFrame AG ST AC) : Prop :=
  ∀ (s : ST) ⦃C D : Set AG⦄, Disjoint C D →
    ∀ ⦃σC : JointAction C AC⦄, σC ∈ AF.av C s →
    ∀ ⦃σD : JointAction D AC⦄, σD ∈ AF.av D s → unionJointAction σC σD ∈ AF.av (C ∪ D) s
theorem isIndependent_def (AF : ActionFrame AG ST AC) :
    AF.IsIndependent = ∀ (s : ST) ⦃C D : Set AG⦄, Disjoint C D →
      ∀ ⦃σC : JointAction C AC⦄, σC ∈ AF.av C s →
      ∀ ⦃σD : JointAction D AC⦄, σD ∈ AF.av D s → unionJointAction σC σD ∈ AF.av (C ∪ D) s := rfl
theorem isIndependent_iff (AF : ActionFrame AG ST AC) :
    AF.IsIndependent ↔ ∀ (s : ST) ⦃C D : Set AG⦄, Disjoint C D →
      ∀ ⦃σC : JointAction C AC⦄, σC ∈ AF.av C s →
      ∀ ⦃σD : JointAction D AC⦄, σD ∈ AF.av D s → unionJointAction σC σD ∈ AF.av (C ∪ D) s :=
  Iff.rfl

/-- Determinism of an action frame: at every state `s`, every available grand-coalition action
`σ ∈ AF.av Set.univ s` has a singleton outcome set. -/
def IsDeterministic (AF : ActionFrame AG ST AC) : Prop :=
  ∀ (s : ST) ⦃σ : JointAction Set.univ AC⦄, σ ∈ AF.av Set.univ s →
    ∃ t : ST, AF.out Set.univ s σ = {t}
theorem isDeterministic_def (AF : ActionFrame AG ST AC) :
    AF.IsDeterministic = ∀ (s : ST) ⦃σ : JointAction Set.univ AC⦄, σ ∈ AF.av Set.univ s →
      ∃ t : ST, AF.out Set.univ s σ = {t} := rfl
theorem isDeterministic_iff (AF : ActionFrame AG ST AC) :
    AF.IsDeterministic ↔ ∀ (s : ST) ⦃σ : JointAction Set.univ AC⦄, σ ∈ AF.av Set.univ s →
      ∃ t : ST, AF.out Set.univ s σ = {t} := Iff.rfl

/-- An action frame `AF` is a general concurrent game `X`-frame (for `X : FrameClass`) if it is a
general concurrent game frame satisfying the combination of seriality, independence, and
determinism specified by `X`. -/
def IsXFrame (AF : ActionFrame AG ST AC) (X : FrameClass) : Prop :=
  AF.IsGCGF ∧ (X.hasS = true → AF.IsSerial) ∧
    (X.hasI = true → AF.IsIndependent) ∧ (X.hasD = true → AF.IsDeterministic)
theorem isXFrame_def (AF : ActionFrame AG ST AC) (X : FrameClass) :
    AF.IsXFrame X = (AF.IsGCGF ∧ (X.hasS = true → AF.IsSerial) ∧
      (X.hasI = true → AF.IsIndependent) ∧ (X.hasD = true → AF.IsDeterministic)) := rfl
theorem isXFrame_iff (AF : ActionFrame AG ST AC) (X : FrameClass) :
    AF.IsXFrame X ↔ AF.IsGCGF ∧ (X.hasS = true → AF.IsSerial) ∧
      (X.hasI = true → AF.IsIndependent) ∧ (X.hasD = true → AF.IsDeterministic) := Iff.rfl

/-- Extracts `IsGCGF` from `IsXFrame`. -/
theorem IsXFrame.isGCGF {AF : ActionFrame AG ST AC} {X : FrameClass} (h : AF.IsXFrame X) :
    AF.IsGCGF := h.1

@[simp] theorem isXFrame_eps (AF : ActionFrame AG ST AC) : AF.IsXFrame .eps ↔ AF.IsGCGF := by
  simp [IsXFrame]
@[simp] theorem isXFrame_S (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .S ↔ AF.IsGCGF ∧ AF.IsSerial := by simp [IsXFrame]
@[simp] theorem isXFrame_I (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .I ↔ AF.IsGCGF ∧ AF.IsIndependent := by simp [IsXFrame]
@[simp] theorem isXFrame_D (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .D ↔ AF.IsGCGF ∧ AF.IsDeterministic := by simp [IsXFrame]
@[simp] theorem isXFrame_SI (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .SI ↔ AF.IsGCGF ∧ AF.IsSerial ∧ AF.IsIndependent := by simp [IsXFrame]
@[simp] theorem isXFrame_SD (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .SD ↔ AF.IsGCGF ∧ AF.IsSerial ∧ AF.IsDeterministic := by simp [IsXFrame]
@[simp] theorem isXFrame_ID (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .ID ↔ AF.IsGCGF ∧ AF.IsIndependent ∧ AF.IsDeterministic := by simp [IsXFrame]
@[simp] theorem isXFrame_SID (AF : ActionFrame AG ST AC) :
    AF.IsXFrame .SID ↔ AF.IsGCGF ∧ AF.IsSerial ∧ AF.IsIndependent ∧ AF.IsDeterministic := by
  simp [IsXFrame]

end GCGF

end ActionFrame

/-! ### $\mathrm{AC}$-representative actual neighborhood frames and basic facts -/

namespace ActualNeighborhoodFrame

section ACRepresentative

variable {AG : Type u} {ST : Type v}

/-- Actual triviality of the empty coalition: at every state `s`, if `NF.nbhd ∅ s` is nonempty,
then it is a singleton. -/
def HasEmptyCoalitionTriviality (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ s : ST, (NF.nbhd ∅ s).Nonempty → ∃ X : Set ST, NF.nbhd ∅ s = {X}
theorem hasEmptyCoalitionTriviality_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.HasEmptyCoalitionTriviality =
      ∀ s : ST, (NF.nbhd ∅ s).Nonempty → ∃ X : Set ST, NF.nbhd ∅ s = {X} := rfl
theorem hasEmptyCoalitionTriviality_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.HasEmptyCoalitionTriviality ↔
      ∀ s : ST, (NF.nbhd ∅ s).Nonempty → ∃ X : Set ST, NF.nbhd ∅ s = {X} := Iff.rfl

/-- Liveness of an actual neighborhood frame: the empty set of states is never an actual power of
any coalition at any state. -/
def IsLive (NF : ActualNeighborhoodFrame AG ST) : Prop := ∀ (s : ST) (C : Set AG), ∅ ∉ NF.nbhd C s
theorem isLive_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsLive = ∀ (s : ST) (C : Set AG), ∅ ∉ NF.nbhd C s := rfl
theorem isLive_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsLive ↔ ∀ (s : ST) (C : Set AG), ∅ ∉ NF.nbhd C s := Iff.rfl

/-- Under liveness, every actual power `X ∈ NF.nbhd C s` is nonempty. -/
theorem IsLive.nonempty_of_mem {NF : ActualNeighborhoodFrame AG ST} (hLive : NF.IsLive)
    {s : ST} {C : Set AG} {X : Set ST} (hX : X ∈ NF.nbhd C s) : X.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  rintro rfl
  exact hLive s C hX

/-- Actual power inclusion: whenever `C ⊆ D`, every actual power `X ∈ NF.nbhd D s` of the larger
coalition is contained in some actual power `Y ∈ NF.nbhd C s` of the smaller coalition. -/
def HasPowerInclusion (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ (s : ST) ⦃C D : Set AG⦄, C ⊆ D → ∀ X ∈ NF.nbhd D s, ∃ Y ∈ NF.nbhd C s, X ⊆ Y
theorem hasPowerInclusion_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.HasPowerInclusion =
      ∀ (s : ST) ⦃C D : Set AG⦄, C ⊆ D → ∀ X ∈ NF.nbhd D s, ∃ Y ∈ NF.nbhd C s, X ⊆ Y := rfl
theorem hasPowerInclusion_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.HasPowerInclusion ↔
      ∀ (s : ST) ⦃C D : Set AG⦄, C ⊆ D → ∀ X ∈ NF.nbhd D s, ∃ Y ∈ NF.nbhd C s, X ⊆ Y := Iff.rfl

/-- Actual power decomposition: whenever `C ⊆ D`, every actual power `X ∈ NF.nbhd C s` of the
smaller coalition decomposes as `⋃₀ Δ` for some subfamily `Δ ⊆ NF.nbhd D s` of actual powers of the
larger coalition. -/
def HasPowerDecomposition (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ (s : ST) ⦃C D : Set AG⦄, C ⊆ D → ∀ X ∈ NF.nbhd C s, ∃ Δ ⊆ NF.nbhd D s, X = ⋃₀ Δ
theorem hasPowerDecomposition_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.HasPowerDecomposition =
      ∀ (s : ST) ⦃C D : Set AG⦄, C ⊆ D → ∀ X ∈ NF.nbhd C s, ∃ Δ ⊆ NF.nbhd D s, X = ⋃₀ Δ := rfl
theorem hasPowerDecomposition_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.HasPowerDecomposition ↔
      ∀ (s : ST) ⦃C D : Set AG⦄, C ⊆ D → ∀ X ∈ NF.nbhd C s, ∃ Δ ⊆ NF.nbhd D s, X = ⋃₀ Δ := Iff.rfl

/-- An actual neighborhood frame is $\mathrm{AC}$-representative if it satisfies actual triviality
of the empty coalition, liveness, actual power inclusion, and actual power decomposition. -/
def IsACRepresentative (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  NF.HasEmptyCoalitionTriviality ∧ NF.IsLive ∧ NF.HasPowerInclusion ∧ NF.HasPowerDecomposition
theorem isACRepresentative_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACRepresentative =
      (NF.HasEmptyCoalitionTriviality ∧ NF.IsLive ∧
        NF.HasPowerInclusion ∧ NF.HasPowerDecomposition) := rfl
theorem isACRepresentative_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACRepresentative ↔
      NF.HasEmptyCoalitionTriviality ∧ NF.IsLive ∧
        NF.HasPowerInclusion ∧ NF.HasPowerDecomposition := Iff.rfl

/-- Extracts `HasEmptyCoalitionTriviality` from `IsACRepresentative`. -/
theorem IsACRepresentative.hasEmptyCoalitionTriviality {NF : ActualNeighborhoodFrame AG ST}
    (h : NF.IsACRepresentative) : NF.HasEmptyCoalitionTriviality := h.1

/-- Extracts `IsLive` from `IsACRepresentative`. -/
theorem IsACRepresentative.isLive {NF : ActualNeighborhoodFrame AG ST}
    (h : NF.IsACRepresentative) : NF.IsLive := h.2.1

/-- Extracts `HasPowerInclusion` from `IsACRepresentative`. -/
theorem IsACRepresentative.hasPowerInclusion {NF : ActualNeighborhoodFrame AG ST}
    (h : NF.IsACRepresentative) : NF.HasPowerInclusion := h.2.2.1

/-- Extracts `HasPowerDecomposition` from `IsACRepresentative`. -/
theorem IsACRepresentative.hasPowerDecomposition {NF : ActualNeighborhoodFrame AG ST}
    (h : NF.IsACRepresentative) : NF.HasPowerDecomposition := h.2.2.2

/-- $\mathrm{AC}$-seriality of an actual neighborhood frame: every coalition has at least one actual
power at every state. -/
def IsACSerial (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ (s : ST) (C : Set AG), (NF.nbhd C s).Nonempty
theorem isACSerial_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACSerial = ∀ (s : ST) (C : Set AG), (NF.nbhd C s).Nonempty := rfl
theorem isACSerial_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACSerial ↔ ∀ (s : ST) (C : Set AG), (NF.nbhd C s).Nonempty := Iff.rfl

/-- $\mathrm{AC}$-independence of an actual neighborhood frame: at every state `s`, actual powers
`X ∈ NF.nbhd C s` and `Y ∈ NF.nbhd D s` of disjoint coalitions `C` and `D` admit a common
refinement `Z ∈ NF.nbhd (C ∪ D) s` with `Z ⊆ X ∩ Y`. -/
def IsACIndependent (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ (s : ST) ⦃C D : Set AG⦄, Disjoint C D →
    ∀ X ∈ NF.nbhd C s, ∀ Y ∈ NF.nbhd D s, ∃ Z ∈ NF.nbhd (C ∪ D) s, Z ⊆ X ∩ Y
theorem isACIndependent_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACIndependent = ∀ (s : ST) ⦃C D : Set AG⦄, Disjoint C D →
      ∀ X ∈ NF.nbhd C s, ∀ Y ∈ NF.nbhd D s, ∃ Z ∈ NF.nbhd (C ∪ D) s, Z ⊆ X ∩ Y := rfl
theorem isACIndependent_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACIndependent ↔ ∀ (s : ST) ⦃C D : Set AG⦄, Disjoint C D →
      ∀ X ∈ NF.nbhd C s, ∀ Y ∈ NF.nbhd D s, ∃ Z ∈ NF.nbhd (C ∪ D) s, Z ⊆ X ∩ Y := Iff.rfl

/-- $\mathrm{AC}$-determinism of an actual neighborhood frame: at every state `s`, every actual
power `X ∈ NF.nbhd Set.univ s` of the grand coalition is a singleton. -/
def IsACDeterministic (NF : ActualNeighborhoodFrame AG ST) : Prop :=
  ∀ (s : ST), ∀ X ∈ NF.nbhd Set.univ s, ∃ t : ST, X = {t}
theorem isACDeterministic_def (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACDeterministic = ∀ (s : ST), ∀ X ∈ NF.nbhd Set.univ s, ∃ t : ST, X = {t} := rfl
theorem isACDeterministic_iff (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACDeterministic ↔ ∀ (s : ST), ∀ X ∈ NF.nbhd Set.univ s, ∃ t : ST, X = {t} := Iff.rfl

/-- An actual neighborhood frame `NF` is an $\mathrm{AC}$-representative `X`-frame (for
`X : FrameClass`) if it is $\mathrm{AC}$-representative and satisfies the combination of
$\mathrm{AC}$-seriality, $\mathrm{AC}$-independence, and $\mathrm{AC}$-determinism specified by
`X`. -/
def IsACXFrame (NF : ActualNeighborhoodFrame AG ST) (X : FrameClass) : Prop :=
  NF.IsACRepresentative ∧ (X.hasS = true → NF.IsACSerial) ∧
    (X.hasI = true → NF.IsACIndependent) ∧ (X.hasD = true → NF.IsACDeterministic)
theorem isACXFrame_def (NF : ActualNeighborhoodFrame AG ST) (X : FrameClass) :
    NF.IsACXFrame X = (NF.IsACRepresentative ∧ (X.hasS = true → NF.IsACSerial) ∧
      (X.hasI = true → NF.IsACIndependent) ∧ (X.hasD = true → NF.IsACDeterministic)) := rfl
theorem isACXFrame_iff (NF : ActualNeighborhoodFrame AG ST) (X : FrameClass) :
    NF.IsACXFrame X ↔ NF.IsACRepresentative ∧ (X.hasS = true → NF.IsACSerial) ∧
      (X.hasI = true → NF.IsACIndependent) ∧ (X.hasD = true → NF.IsACDeterministic) := Iff.rfl

/-- Extracts `IsACRepresentative` from `IsACXFrame`. -/
theorem IsACXFrame.isACRepresentative {NF : ActualNeighborhoodFrame AG ST} {X : FrameClass}
    (h : NF.IsACXFrame X) : NF.IsACRepresentative := h.1

@[simp] theorem isACXFrame_eps (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .eps ↔ NF.IsACRepresentative := by simp [IsACXFrame]
@[simp] theorem isACXFrame_S (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .S ↔ NF.IsACRepresentative ∧ NF.IsACSerial := by simp [IsACXFrame]
@[simp] theorem isACXFrame_I (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .I ↔ NF.IsACRepresentative ∧ NF.IsACIndependent := by simp [IsACXFrame]
@[simp] theorem isACXFrame_D (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .D ↔ NF.IsACRepresentative ∧ NF.IsACDeterministic := by simp [IsACXFrame]
@[simp] theorem isACXFrame_SI (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .SI ↔ NF.IsACRepresentative ∧ NF.IsACSerial ∧ NF.IsACIndependent := by
  simp [IsACXFrame]
@[simp] theorem isACXFrame_SD (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .SD ↔ NF.IsACRepresentative ∧ NF.IsACSerial ∧ NF.IsACDeterministic := by
  simp [IsACXFrame]
@[simp] theorem isACXFrame_ID (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .ID ↔ NF.IsACRepresentative ∧ NF.IsACIndependent ∧ NF.IsACDeterministic := by
  simp [IsACXFrame]
@[simp] theorem isACXFrame_SID (NF : ActualNeighborhoodFrame AG ST) :
    NF.IsACXFrame .SID ↔
      NF.IsACRepresentative ∧ NF.IsACSerial ∧ NF.IsACIndependent ∧ NF.IsACDeterministic := by
  simp [IsACXFrame]

private lemma sUnion_nbhd_eq_of_subset {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) (s : ST) {C D : Set AG} (hCD : C ⊆ D) :
    ⋃₀ NF.nbhd C s = ⋃₀ NF.nbhd D s := by
  apply Set.Subset.antisymm
  · refine Set.sUnion_subset fun X hX ↦ ?_
    rcases hNF.hasPowerDecomposition s hCD X hX with ⟨Δ, hΔ, rfl⟩
    exact Set.sUnion_mono hΔ
  · refine Set.sUnion_subset fun X hX ↦ ?_
    rcases hNF.hasPowerInclusion s hCD X hX with ⟨Y, hY, hXY⟩
    exact hXY.trans (Set.subset_sUnion_of_mem hY)

/-- All coalitions enable the same set of successor states as the empty coalition:
`⋃₀ NF.nbhd C s = ⋃₀ NF.nbhd ∅ s` in any $\mathrm{AC}$-representative actual neighborhood frame. -/
theorem IsACRepresentative.sUnion_nbhd_eq_empty {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) (s : ST) (C : Set AG) :
    ⋃₀ NF.nbhd C s = ⋃₀ NF.nbhd ∅ s :=
  (sUnion_nbhd_eq_of_subset hNF s (Set.empty_subset C)).symm

/-- All coalitions enable the same set of successor states as the grand coalition:
`⋃₀ NF.nbhd C s = ⋃₀ NF.nbhd Set.univ s` in any $\mathrm{AC}$-representative actual neighborhood
frame. -/
theorem IsACRepresentative.sUnion_nbhd_eq_univ {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) (s : ST) (C : Set AG) :
    ⋃₀ NF.nbhd C s = ⋃₀ NF.nbhd Set.univ s :=
  sUnion_nbhd_eq_of_subset hNF s (Set.subset_univ C)

/-- At any state `s` of an $\mathrm{AC}$-representative actual neighborhood frame, `NF.nbhd C s` is
nonempty if and only if `NF.nbhd ∅ s` is nonempty. -/
theorem IsACRepresentative.nbhd_nonempty_iff {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) (s : ST) (C : Set AG) :
    (NF.nbhd C s).Nonempty ↔ (NF.nbhd ∅ s).Nonempty := by
  constructor
  · rintro ⟨X, hX⟩
    rcases hNF.hasPowerInclusion s (Set.empty_subset C) X hX with ⟨Y, hY, _⟩
    exact ⟨Y, hY⟩
  · rintro ⟨X, hX⟩
    obtain ⟨t, ht⟩ := hNF.isLive.nonempty_of_mem hX
    have htC : t ∈ ⋃₀ NF.nbhd C s := by
      rw [hNF.sUnion_nbhd_eq_empty s C]
      exact Set.mem_sUnion_of_mem ht hX
    rcases Set.mem_sUnion.mp htC with ⟨Y, hY, _⟩
    exact ⟨Y, hY⟩

/-- At any state `s` of an $\mathrm{AC}$-representative actual neighborhood frame, either every
coalition has an empty actual neighborhood or none does: `NF.nbhd C s = ∅ ↔ NF.nbhd ∅ s = ∅`. -/
theorem IsACRepresentative.nbhd_eq_empty_iff {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) (s : ST) (C : Set AG) :
    NF.nbhd C s = ∅ ↔ NF.nbhd ∅ s = ∅ := by
  simpa only [← Set.not_nonempty_iff_eq_empty] using (hNF.nbhd_nonempty_iff s C).not

/-- Whenever the empty coalition has an actual power at `s` in an $\mathrm{AC}$-representative
actual neighborhood frame, its actual neighborhood is `{⋃₀ NF.nbhd Set.univ s}`. -/
theorem IsACRepresentative.nbhd_empty_eq_singleton_sUnion_univ {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) {s : ST} (hs : (NF.nbhd ∅ s).Nonempty) :
    NF.nbhd ∅ s = {⋃₀ NF.nbhd Set.univ s} := by
  obtain ⟨X, hX⟩ := hNF.hasEmptyCoalitionTriviality s hs
  have hXeq : X = ⋃₀ NF.nbhd Set.univ s := by
    calc
      X = ⋃₀ ({X} : Set (Set ST)) := (Set.sUnion_singleton X).symm
      _ = ⋃₀ NF.nbhd ∅ s := by rw [hX]
      _ = ⋃₀ NF.nbhd Set.univ s := hNF.sUnion_nbhd_eq_univ s ∅
  rwa [hXeq] at hX

/-- Whenever `C ⊆ D` in an $\mathrm{AC}$-representative actual neighborhood frame, every actual
power `X ∈ NF.nbhd C s` equals the union of all actual powers `Z ∈ NF.nbhd D s` contained in `X`. -/
theorem IsACRepresentative.sUnion_subsets_eq {NF : ActualNeighborhoodFrame AG ST}
    (hNF : NF.IsACRepresentative) {s : ST} {C D : Set AG} (hCD : C ⊆ D)
    {X : Set ST} (hX : X ∈ NF.nbhd C s) :
    ⋃₀ {Z ∈ NF.nbhd D s | Z ⊆ X} = X := by
  apply Set.Subset.antisymm
  · exact Set.sUnion_subset fun _ hZ ↦ hZ.2
  · rcases hNF.hasPowerDecomposition s hCD X hX with ⟨Δ, hΔD, hXΔ⟩
    rw [hXΔ]
    exact Set.sUnion_mono fun Z hZ ↦ ⟨hΔD hZ, Set.subset_sUnion_of_mem hZ⟩

end ACRepresentative

end ActualNeighborhoodFrame

end Papers.arxiv_2610_15476
