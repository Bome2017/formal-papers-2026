module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liron Cohen, Tomer Samara,
   "Evidence-Tracked Tape Semantics for Probabilistic Computation", arXiv:2605.07259,
   https://arxiv.org/abs/2605.07259. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Computability.PartrecCode

/-!
# Background: Monadic Cores, Evidenced Frames, and Realizability Triposes

This module formalizes Section 2 of Liron Cohen and Tomer Samara,
*Evidence-Tracked Tape Semantics for Probabilistic Computation* (`arXiv:2605.07259`), in Lean with
standard axioms. It establishes the semantic pipeline from effectful combinatory computation and
truth-value modalities to proof-relevant evidenced frames and their induced realizability triposes,
together with divergence-extended discrete outcome spaces and quantitative crisp indicators.

## Main declarations

* `Papers.«arxiv-2605.07259».CompleteHeytingPrealgebra` and
  `Papers.«arxiv-2605.07259».TaggedBool`: complete Heyting prealgebras `(Ω, ≤)` equipped with
  arbitrary joins and meets and Heyting implication satisfying the residuation adjunction
  `a ⊓ b ≤ c ↔ a ≤ b ⇨ c` without requiring antisymmetry, instantiated both canonically for any
  `Order.Frame` (including `unitInterval`, `Bool`, and function spaces `R → unitInterval`) and on
  the genuinely non-antisymmetric carrier `TaggedBool` (`TaggedBool.not_antisymm`).
* `Papers.«arxiv-2605.07259».unitInterval_himp_eq`: characterization of the Heyting implication on
  `unitInterval` (`Set.Icc (0 : ℝ) 1`) as Gödel implication `if a ≤ b then 1 else b`.
* `Papers.«arxiv-2605.07259».WithDiv`: divergence-extended outcome carrier `X_⊥ = X ⊎ {⊥}` equipped
  with its equivalence to `Option X`, discrete `σ`-algebra, functorial map, and strict predicate
  extension `WithDiv.liftPred`.
* `Papers.«arxiv-2605.07259».MModality`, `Papers.«arxiv-2605.07259».CountableMonad`, and
  `Papers.«arxiv-2605.07259».CountableMModality`: weakest-precondition style `M`-modalities valued
  in any `CompleteHeytingPrealgebra Ω` satisfying naturality, After-Return, After-Bind, and
  Internal Monotonicity, both on unrestricted monads and on monads over countable outcome spaces,
  together with partiality lifting to `WithDiv` (`PartialMonad`, `MModality.liftWithDiv`,
  `MModality.toPartialModality`).
* `Papers.«arxiv-2605.07259».EvidencedFrame`, `Papers.«arxiv-2605.07259».MonadicCore`,
  `Papers.«arxiv-2605.07259».IsMonadicCombinatoryAlgebra`, and
  `Papers.«arxiv-2605.07259».IsCountableMonadicCombinatoryAlgebra`: monadic cores, induced
  evidenced frames, combinatory completeness over arbitrary code types (`[Monad M]`) as well as
  countable code types (`[CountableMonad M]`), derived identity (`idComb`) and Kleisli composition
  (`compComb`) realizers, reflexivity and transitivity of the induced evidenced frame, and a
  concrete Turing-complete instantiation via Kleene's partial recursive codes on `ℕ`.
* `Papers.«arxiv-2605.07259».EvidencedFrame.TriposFiber`,
  `Papers.«arxiv-2605.07259».EvidencedFrame.TriposLe`, and
  `Papers.«arxiv-2605.07259».EvidencedFrame.triposReindex`: fiberwise predicates, uniform evidenced
  entailment, contravariant reindexing, closed-proposition (`PUnit`) correspondence, and induced
  fiber preorders.
* `Papers.«arxiv-2605.07259».crispIndicator`: `[0, 1]`-valued characteristic function of a subset
  `P : Set X` and its measurability when `P` is measurable.

## Source correspondence

* `\label{sec:background}` — Section 2 overview.
* `\label{sec:monadic-cores}` and `\label{def:m-modality}` — `CompleteHeytingPrealgebra`,
  `TaggedBool`, `unitInterval_himp_eq`, `WithDiv`, `MModality`, `CountableMonad`,
  `CountableMModality`, `PartialMonad`, `MModality.liftWithDiv`, `IsMonadicCombinatoryAlgebra`,
  `IsCountableMonadicCombinatoryAlgebra`, and `MonadicCore`.
* `\label{sec:mc-to-ef}` — `EvidencedFrame`, `MonadicCore.toEvidencedFrame`,
  `IsMonadicCombinatoryAlgebra.idComb`, `IsMonadicCombinatoryAlgebra.compComb`,
  `MonadicCore.instIsPreorderEvidencedFrameOfMModality`,
  `MonadicCore.instIsPreorderEvidencedFrameOfPartialMModality`, and
  `MonadicCore.instIsPreorderEvidencedFrameOfCountableMModality`.
* `\label{sec:ef-to-tripos}` — `EvidencedFrame.TriposFiber`, `EvidencedFrame.TriposLe`,
  `EvidencedFrame.triposReindex`, `EvidencedFrame.triposLe_punit_iff`, and
  `EvidencedFrame.instPreorderTriposFiber`.
* `\label{sec:meas-theory}` — Mathlib's `MeasurableSpace`, `MeasureTheory.Measure`,
  `MeasureTheory.IsProbabilityMeasure`, and `MeasureTheory.Measure.map`, together with
  `crispIndicator` and `measurable_crispIndicator`.
-/

@[expose] public section

namespace Papers.arxiv_2605_07259

universe u v w z

/-! ### 1. Complete Heyting prealgebras and Gödel truth values -/

/-- The top element of the unit interval `[0, 1]` is `1`. -/
@[simp, grind =]
theorem unitInterval_top_eq_one : (⊤ : unitInterval) = 1 := rfl

/-- The bottom element of the unit interval `[0, 1]` is `0`. -/
@[simp, grind =]
theorem unitInterval_bot_eq_zero : (⊥ : unitInterval) = 0 := rfl

/-- Heyting implication on `unitInterval` coincides with the Gödel implication
`I_G(a, b) = 1` if `a ≤ b` and `b` otherwise. -/
theorem unitInterval_himp_eq (a b : unitInterval) :
    a ⇨ b = if a ≤ b then 1 else b := rfl

/-- Real-valued coercion of the Gödel implication on `unitInterval`. -/
@[simp]
theorem coe_unitInterval_himp (a b : unitInterval) :
    ((a ⇨ b : unitInterval) : ℝ) = if a ≤ b then 1 else (b : ℝ) := by
  rw [unitInterval_himp_eq]; split_ifs <;> rfl

/-- A complete Heyting prealgebra is a preorder equipped with top, bottom, binary meets and joins,
arbitrary meets and joins, and a Heyting implication satisfying the residuation adjunction
`a ⊓ b ≤ c ↔ a ≤ b ⇨ c` without requiring antisymmetry of `≤`. -/
class CompleteHeytingPrealgebra (Ω : Type u) extends
    Preorder Ω, Top Ω, Bot Ω, Min Ω, Max Ω, HImp Ω, SupSet Ω, InfSet Ω where
  /-- Every element is bounded above by `⊤`. -/
  le_top : ∀ a : Ω, a ≤ ⊤
  /-- Every element is bounded below by `⊥`. -/
  bot_le : ∀ a : Ω, ⊥ ≤ a
  /-- Universal property of binary meets in the preorder. -/
  le_inf_iff : ∀ a b c : Ω, a ≤ b ⊓ c ↔ a ≤ b ∧ a ≤ c
  /-- Universal property of binary joins in the preorder. -/
  sup_le_iff : ∀ a b c : Ω, a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c
  /-- Universal property of arbitrary infima in the preorder. -/
  le_sInf_iff : ∀ (S : Set Ω) (a : Ω), a ≤ sInf S ↔ ∀ b ∈ S, a ≤ b
  /-- Universal property of arbitrary suprema in the preorder. -/
  sSup_le_iff : ∀ (S : Set Ω) (a : Ω), sSup S ≤ a ↔ ∀ b ∈ S, b ≤ a
  /-- Heyting residuation adjunction relating binary meet and implication. -/
  inf_le_iff_le_himp : ∀ a b c : Ω, a ⊓ b ≤ c ↔ a ≤ b ⇨ c

/-- Every frame (complete Heyting algebra) is canonically a complete Heyting prealgebra. -/
instance instCompleteHeytingPrealgebraOfFrame {Ω : Type u} [Order.Frame Ω] :
    CompleteHeytingPrealgebra Ω where
  le_top := by exact fun a ↦ _root_.le_top
  bot_le := by exact fun a ↦ _root_.bot_le
  le_inf_iff := by exact fun a b c ↦ _root_.le_inf_iff
  sup_le_iff := by exact fun a b c ↦ _root_.sup_le_iff
  le_sInf_iff := by exact fun S a ↦ _root_.le_sInf_iff
  sSup_le_iff := by exact fun S a ↦ _root_.sSup_le_iff
  inf_le_iff_le_himp := by exact fun a b c ↦ _root_.le_himp_iff.symm

/-- Pointwise product of complete Heyting prealgebras is a complete Heyting prealgebra. -/
instance instCompleteHeytingPrealgebraPi {ι : Type u} {Ω : ι → Type v}
    [∀ i, CompleteHeytingPrealgebra (Ω i)] : CompleteHeytingPrealgebra (∀ i, Ω i) where
  top _ := ⊤
  bot _ := ⊥
  min f g i := f i ⊓ g i
  max f g i := f i ⊔ g i
  himp f g i := f i ⇨ g i
  sSup S i := sSup ((fun f : ∀ j, Ω j ↦ f i) '' S)
  sInf S i := sInf ((fun f : ∀ j, Ω j ↦ f i) '' S)
  le_top := by exact fun f i ↦ CompleteHeytingPrealgebra.le_top (f i)
  bot_le := by exact fun f i ↦ CompleteHeytingPrealgebra.bot_le (f i)
  le_inf_iff f g h := by simp only [Pi.le_def, CompleteHeytingPrealgebra.le_inf_iff, forall_and]
  sup_le_iff f g h := by simp only [Pi.le_def, CompleteHeytingPrealgebra.sup_le_iff, forall_and]
  le_sInf_iff S f := by
    simp only [Pi.le_def, CompleteHeytingPrealgebra.le_sInf_iff, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h b hb i ↦ h i b hb, fun h i b hb ↦ h b hb i⟩
  sSup_le_iff S f := by
    simp only [Pi.le_def, CompleteHeytingPrealgebra.sSup_le_iff, Set.mem_image,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact ⟨fun h b hb i ↦ h i b hb, fun h i b hb ↦ h b hb i⟩
  inf_le_iff_le_himp f g h := by simp only [Pi.le_def, CompleteHeytingPrealgebra.inf_le_iff_le_himp]

namespace CompleteHeytingPrealgebra

section PrealgebraLaws

variable {Ω : Type u} [CompleteHeytingPrealgebra Ω]

/-- Symmetric form of the Heyting residuation adjunction in a complete Heyting prealgebra. -/
theorem le_himp_iff (a b c : Ω) : a ≤ b ⇨ c ↔ a ⊓ b ≤ c := (inf_le_iff_le_himp a b c).symm

/-- Forward implication of Heyting residuation: `a ⊓ b ≤ c → a ≤ b ⇨ c`. -/
theorem le_himp_of_inf_le {a b c : Ω} (h : a ⊓ b ≤ c) : a ≤ b ⇨ c := (inf_le_iff_le_himp a b c).mp h

/-- Backward implication of Heyting residuation: `a ≤ b ⇨ c → a ⊓ b ≤ c`. -/
theorem inf_le_of_le_himp {a b c : Ω} (h : a ≤ b ⇨ c) : a ⊓ b ≤ c :=
  (inf_le_iff_le_himp a b c).mpr h

/-- First projection from binary meet in a complete Heyting prealgebra. -/
theorem inf_le_left (a b : Ω) : a ⊓ b ≤ a := ((le_inf_iff (a ⊓ b) a b).mp le_rfl).1

/-- Second projection from binary meet in a complete Heyting prealgebra. -/
theorem inf_le_right (a b : Ω) : a ⊓ b ≤ b := ((le_inf_iff (a ⊓ b) a b).mp le_rfl).2

/-- Left meet with `⊤` is bounded above by the right operand. -/
theorem top_inf_le (a : Ω) : ⊤ ⊓ a ≤ a := inf_le_right ⊤ a

/-- Every element is bounded above by its left meet with `⊤`. -/
theorem le_top_inf (a : Ω) : a ≤ ⊤ ⊓ a := (le_inf_iff a ⊤ a).mpr ⟨le_top a, le_rfl⟩

/-- Self-implication `a ⇨ a` lies above `⊤` in a complete Heyting prealgebra. -/
theorem himp_self (a : Ω) : ⊤ ≤ a ⇨ a := le_himp_of_inf_le (top_inf_le a)

/-- Modus ponens inequality `(a ⇨ b) ⊓ a ≤ b` in a complete Heyting prealgebra. -/
theorem himp_inf_le (a b : Ω) : (a ⇨ b) ⊓ a ≤ b := (inf_le_iff_le_himp (a ⇨ b) a b).mpr le_rfl

/-- Internal validity `⊤ ≤ a ⇨ b` implies external preorder inequality `a ≤ b`. -/
theorem le_of_top_le_himp {a b : Ω} (h : ⊤ ≤ a ⇨ b) : a ≤ b :=
  (le_top_inf a).trans (inf_le_of_le_himp h)

/-- Greatest-lower-bound property for the infimum of the range of an indexed family. -/
theorem le_iInf_range {ι : Type*} {f : ι → Ω} {a : Ω} (h : ∀ i, a ≤ f i) :
    a ≤ sInf (Set.range f) :=
  (le_sInf_iff (Set.range f) a).mpr (by rintro _ ⟨i, rfl⟩; exact h i)

/-- Projection inequality from the infimum of the range of an indexed family. -/
theorem sInf_range_le {ι : Type*} (f : ι → Ω) (i : ι) :
    sInf (Set.range f) ≤ f i :=
  (le_sInf_iff (Set.range f) (sInf (Set.range f))).mp le_rfl (f i) ⟨i, rfl⟩

end PrealgebraLaws

end CompleteHeytingPrealgebra

/-- Concrete non-antisymmetric truth-value carrier consisting of a semantic truth bit `val : Bool`
paired with an auxiliary annotation bit `tag : Bool` ignored by the entailment preorder. -/
structure TaggedBool where
  /-- Underlying Boolean truth value governing logical entailment. -/
  val : Bool
  /-- Auxiliary annotation bit demonstrating lack of antisymmetry prior to quotienting. -/
  tag : Bool
  deriving DecidableEq

namespace TaggedBool

/-- Complete Heyting prealgebra structure on `TaggedBool` ordered solely by `TaggedBool.val`,
providing a concrete non-antisymmetric model of `CompleteHeytingPrealgebra`. -/
noncomputable instance instCompleteHeytingPrealgebra : CompleteHeytingPrealgebra TaggedBool where
  le a b := a.val ≤ b.val
  lt a b := a.val ≤ b.val ∧ ¬ b.val ≤ a.val
  le_refl := by exact fun a ↦ le_refl a.val
  le_trans := by exact fun _ _ _ ↦ le_trans
  lt_iff_le_not_ge := by exact fun _ _ ↦ Iff.rfl
  top := ⟨true, false⟩
  bot := ⟨false, false⟩
  min a b := ⟨a.val ⊓ b.val, false⟩
  max a b := ⟨a.val ⊔ b.val, false⟩
  himp a b := ⟨a.val ⇨ b.val, false⟩
  sSup S := ⟨sSup (TaggedBool.val '' S), false⟩
  sInf S := ⟨sInf (TaggedBool.val '' S), false⟩
  le_top := by exact fun a ↦ _root_.le_top (a := a.val)
  bot_le := by exact fun a ↦ _root_.bot_le (a := a.val)
  le_inf_iff := by exact fun _ _ _ ↦ _root_.le_inf_iff
  sup_le_iff := by exact fun _ _ _ ↦ _root_.sup_le_iff
  le_sInf_iff S a := by
    change a.val ≤ sInf (TaggedBool.val '' S) ↔ ∀ b ∈ S, a.val ≤ b.val
    simp only [_root_.le_sInf_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  sSup_le_iff S a := by
    change sSup (TaggedBool.val '' S) ≤ a.val ↔ ∀ b ∈ S, b.val ≤ a.val
    simp only [_root_.sSup_le_iff, Set.mem_image, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
  inf_le_iff_le_himp := by exact fun _ _ _ ↦ _root_.le_himp_iff.symm

@[simp, grind =]
theorem le_iff (a b : TaggedBool) : a ≤ b ↔ a.val ≤ b.val := Iff.rfl

/-- `TaggedBool` is genuinely non-antisymmetric: `⟨true, false⟩` and `⟨true, true⟩` are mutually
entailed (`x ≤ y` and `y ≤ x`) yet distinct (`x ≠ y`). -/
theorem not_antisymm : ∃ x y : TaggedBool, x ≤ y ∧ y ≤ x ∧ x ≠ y :=
  ⟨⟨true, false⟩, ⟨true, true⟩, le_refl true, le_refl true,
    fun h ↦ Bool.noConfusion (congrArg TaggedBool.tag h)⟩

end TaggedBool

/-! ### 2. Divergence-extended outcomes `WithDiv` -/

/-- The divergence-extended outcome type `X_⊥ = X ⊎ {⊥}`, adjoining an explicit divergence
element `bot` to a type `X` of observable values. -/
inductive WithDiv (X : Type u) : Type u
  /-- Divergent (non-terminating) outcome `⊥`. -/
  | bot : WithDiv X
  /-- Convergent outcome carrying a value `x : X`. -/
  | val (x : X) : WithDiv X

namespace WithDiv

/-- Canonical default element of `WithDiv X`, given by divergence `bot`. -/
instance instInhabited (X : Type u) : Inhabited (WithDiv X) := ⟨.bot⟩

@[simp, grind =]
theorem default_eq_bot (X : Type u) : (default : WithDiv X) = .bot := rfl

/-- Canonical equivalence between `WithDiv X` and `Option X` mapping `bot` to `none` and
`val x` to `some x`. -/
def equivOption {X : Type u} : WithDiv X ≃ Option X where
  toFun | .bot => none | .val x => some x
  invFun | none => .bot | some x => .val x
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

@[simp, grind =]
theorem equivOption_apply_bot {X : Type u} : equivOption (.bot : WithDiv X) = none := rfl

@[simp, grind =]
theorem equivOption_apply_val {X : Type u} (x : X) : equivOption (.val x) = some x := rfl

/-- Unfolding formula for `WithDiv.equivOption`. -/
theorem equivOption_apply {X : Type u} (z : WithDiv X) :
    equivOption z = match z with | .bot => none | .val x => some x := by
  cases z <;> rfl

@[simp, grind =]
theorem equivOption_symm_apply_none {X : Type u} :
    (equivOption (X := X)).symm none = .bot := rfl

@[simp, grind =]
theorem equivOption_symm_apply_some {X : Type u} (x : X) :
    (equivOption (X := X)).symm (some x) = .val x := rfl

/-- Unfolding formula for `WithDiv.equivOption.symm`. -/
theorem equivOption_symm_apply {X : Type u} (o : Option X) :
    (equivOption (X := X)).symm o = match o with | none => .bot | some x => .val x := by
  cases o <;> rfl

/-- Decidable equality on `WithDiv X` inherited from `DecidableEq X`. -/
instance instDecidableEq {X : Type u} [DecidableEq X] : DecidableEq (WithDiv X) :=
  equivOption.injective.decidableEq

/-- Countability of `WithDiv X` inherited from `Countable X`. -/
instance instCountable {X : Type u} [Countable X] : Countable (WithDiv X) :=
  equivOption.injective.countable

/-- Canonical discrete `σ`-algebra `⊤` on `WithDiv X`. -/
instance instMeasurableSpace (X : Type u) : MeasurableSpace (WithDiv X) := ⊤

/-- `WithDiv X` carries a discrete measurable space structure. -/
instance instDiscreteMeasurableSpace (X : Type u) : DiscreteMeasurableSpace (WithDiv X) :=
  ⟨fun _ ↦ trivial⟩

/-- Every singleton in `WithDiv X` is measurable. -/
instance instMeasurableSingletonClass (X : Type u) : MeasurableSingletonClass (WithDiv X) :=
  DiscreteMeasurableSpace.toMeasurableSingletonClass

/-- Functorial action on `WithDiv`, preserving `bot` and mapping convergent values via `g`. -/
def map {X : Type u} {Y : Type v} (g : X → Y) : WithDiv X → WithDiv Y
  | .bot => .bot
  | .val x => .val (g x)

@[simp, grind =]
theorem map_bot {X : Type u} {Y : Type v} (g : X → Y) : map g (.bot : WithDiv X) = .bot := rfl

@[simp, grind =]
theorem map_val {X : Type u} {Y : Type v} (g : X → Y) (x : X) :
    map g (.val x) = .val (g x) := rfl

@[simp, grind =]
theorem map_id {X : Type u} : map (id : X → X) = id := by ext (_ | _) <;> rfl

/-- Functorial composition law for `WithDiv.map`. -/
theorem map_comp {X : Type u} {Y : Type v} {Z : Type w} (h : Y → Z) (g : X → Y) :
    map (h ∘ g) = map h ∘ map g := by ext (_ | _) <;> rfl

@[simp, grind =]
theorem map_map {X : Type u} {Y : Type v} {Z : Type w} (h : Y → Z) (g : X → Y) (z : WithDiv X) :
    map h (map g z) = map (h ∘ g) z := by cases z <;> rfl

/-- Any outcome map `WithDiv.map g` is measurable with respect to the discrete `σ`-algebras. -/
theorem measurable_map {X : Type u} {Y : Type v} (g : X → Y) : Measurable (map g) :=
  Measurable.of_discrete

/-- Strict extension of an `Ω`-valued postcondition `φ : X → Ω` to `WithDiv X`, sending
divergence `bot` to `⊥` and `val x` to `φ x`. -/
def liftPred {X : Type u} {Ω : Type v} [Bot Ω] (φ : X → Ω) : WithDiv X → Ω
  | .bot => ⊥
  | .val x => φ x

@[simp, grind =]
theorem liftPred_bot {X : Type u} {Ω : Type v} [Bot Ω] (φ : X → Ω) :
    liftPred φ (.bot : WithDiv X) = ⊥ := rfl

@[simp, grind =]
theorem liftPred_val {X : Type u} {Ω : Type v} [Bot Ω] (φ : X → Ω) (x : X) :
    liftPred φ (.val x) = φ x := rfl

@[simp, grind =]
theorem liftPred_comp_map {X : Type u} {Y : Type v} {Ω : Type w} [Bot Ω]
    (g : X → Y) (ψ : Y → Ω) :
    liftPred ψ ∘ map g = liftPred (ψ ∘ g) := by ext (_ | _) <;> rfl

/-- Pointwise monotonicity of `WithDiv.liftPred`. -/
theorem liftPred_mono {X : Type u} {Ω : Type v} [Preorder Ω] [Bot Ω]
    {φ₁ φ₂ : X → Ω} (h : ∀ x : X, φ₁ x ≤ φ₂ x) (z : WithDiv X) :
    liftPred φ₁ z ≤ liftPred φ₂ z := by
  cases z with
  | bot => exact le_rfl
  | val x => exact h x

end WithDiv

/-! ### 3. Monads, `M`-modalities, countable-outcome monads, and partiality lifting -/

/-- An `M`-modality over a complete Heyting prealgebra `Ω` for a monad `M`, providing a natural
predicate transformer `diamond` satisfying After-Return, After-Bind, and Internal Monotonicity. -/
structure MModality (M : Type u → Type v) [Monad M] (Ω : Type w)
    [CompleteHeytingPrealgebra Ω] where
  /-- Predicate transformer `⋄_X : M X → (X → Ω) → Ω` evaluating postconditions after running an
  effectful computation. -/
  diamond : ∀ {X : Type u}, M X → (X → Ω) → Ω
  /-- Naturality of `diamond` in the outcome type `X`. -/
  diamond_map : ∀ {A B : Type u} (g : A → B) (m : M A) (ψ : B → Ω),
    diamond (g <$> m) ψ = diamond m (ψ ∘ g)
  /-- After-Return axiom: pure computations satisfy their postconditions. -/
  after_return : ∀ {A : Type u} (φ : A → Ω) (a : A),
    φ a ≤ diamond (pure a) φ
  /-- After-Bind axiom: sequential composition respects nested postconditions. -/
  after_bind : ∀ {A B : Type u} (m : M A) (f : A → M B) (φ : B → Ω),
    diamond m (fun x ↦ diamond (f x) φ) ≤ diamond (m >>= f) φ
  /-- Internal monotonicity: internal Heyting implication lifts across `diamond`. -/
  internal_mono : ∀ {A : Type u} (m : M A) (φ₁ φ₂ : A → Ω),
    (⨅ x : A, φ₁ x ⇨ φ₂ x) ≤ (diamond m φ₁ ⇨ diamond m φ₂)

namespace MModality

section Basic

variable {M : Type u → Type v} [Monad M] {Ω : Type w} [CompleteHeytingPrealgebra Ω]

/-- Two `M`-modalities are equal if their underlying predicate transformers agree. -/
@[ext]
theorem ext {D₁ D₂ : MModality M Ω}
    (h : ∀ {X : Type u} (m : M X) (φ : X → Ω), D₁.diamond m φ = D₂.diamond m φ) :
    D₁ = D₂ := by
  cases D₁
  cases D₂
  congr
  ext X m φ
  exact h m φ

/-- Derived external monotonicity of an `M`-modality from its internal monotonicity axiom. -/
theorem mono (D : MModality M Ω) {A : Type u} (m : M A) {φ₁ φ₂ : A → Ω}
    (h : ∀ x : A, φ₁ x ≤ φ₂ x) :
    D.diamond m φ₁ ≤ D.diamond m φ₂ := by
  have htop : (⊤ : Ω) ≤ ⨅ x : A, φ₁ x ⇨ φ₂ x :=
    CompleteHeytingPrealgebra.le_iInf_range fun x ↦
      CompleteHeytingPrealgebra.le_himp_of_inf_le
        ((CompleteHeytingPrealgebra.top_inf_le (φ₁ x)).trans (h x))
  exact CompleteHeytingPrealgebra.le_of_top_le_himp (htop.trans (D.internal_mono m φ₁ φ₂))

/-- Preorder equivalence of `MModality.diamond` under pointwise mutual inequality of
postconditions. -/
theorem diamond_equiv (D : MModality M Ω) {A : Type u} (m : M A) {φ₁ φ₂ : A → Ω}
    (h₁ : ∀ x : A, φ₁ x ≤ φ₂ x) (h₂ : ∀ x : A, φ₂ x ≤ φ₁ x) :
    D.diamond m φ₁ ≤ D.diamond m φ₂ ∧ D.diamond m φ₂ ≤ D.diamond m φ₁ :=
  ⟨D.mono m h₁, D.mono m h₂⟩

/-- Congruence of `MModality.diamond` under pointwise equality of postconditions. -/
theorem diamond_congr (D : MModality M Ω) {A : Type u} (m : M A) {φ₁ φ₂ : A → Ω}
    (h : ∀ x : A, φ₁ x = φ₂ x) :
    D.diamond m φ₁ = D.diamond m φ₂ := by
  rw [funext h]

end Basic

/-- Canonical identity `M`-modality on `Id`, evaluating `φ` directly at the pure outcome `x`. -/
def idModality (Ω : Type w) [CompleteHeytingPrealgebra Ω] : MModality Id Ω where
  diamond x φ := φ x
  diamond_map _ _ _ := by rfl
  after_return _ _ := by exact le_rfl
  after_bind _ _ _ := by exact le_rfl
  internal_mono x φ₁ φ₂ := by
    exact CompleteHeytingPrealgebra.sInf_range_le (fun a ↦ φ₁ a ⇨ φ₂ a) x

@[simp, grind =]
theorem idModality_diamond {Ω : Type w} [CompleteHeytingPrealgebra Ω] {X : Type u}
    (x : Id X) (φ : X → Ω) : (idModality Ω).diamond x φ = φ x := rfl

end MModality

/-- Partial monadic unit embedding `x : X` as `pure (WithDiv.val x)` in `M (WithDiv X)`. -/
def partialPure {M : Type u → Type v} [Monad M] {X : Type u} (x : X) : M (WithDiv X) :=
  pure (.val x)

/-- Partial Kleisli bind propagating `WithDiv.bot` as `pure WithDiv.bot` and sequencing convergent
outcomes through `f`. -/
def partialBind {M : Type u → Type v} [Monad M] {X Y : Type u}
    (m : M (WithDiv X)) (f : X → M (WithDiv Y)) : M (WithDiv Y) :=
  m >>= fun | .bot => pure .bot | .val x => f x

/-- Partial functorial map applying `WithDiv.map g` inside `M`. -/
def partialMap {M : Type u → Type v} [Monad M] {X Y : Type u}
    (g : X → Y) (m : M (WithDiv X)) : M (WithDiv Y) :=
  WithDiv.map g <$> m

section PartialMonadLaws

variable {M : Type u → Type v} [Monad M] [LawfulMonad M]

/-- Compatibility of `partialMap` with `partialBind` and `partialPure`. -/
theorem partialMap_eq_partialBind_partialPure {X Y : Type u} (g : X → Y) (m : M (WithDiv X)) :
    partialMap g m = partialBind m (fun x ↦ partialPure (g x)) := by
  rw [partialMap, map_eq_pure_bind, partialBind]
  congr 1; ext (_ | _) <;> rfl

/-- Left unit law for `partialBind` and `partialPure`. -/
@[simp, grind =]
theorem partialPure_partialBind {X Y : Type u} (x : X) (f : X → M (WithDiv Y)) :
    partialBind (partialPure x) f = f x :=
  pure_bind (WithDiv.val x) _

/-- Right unit law for `partialBind` and `partialPure`. -/
@[simp, grind =]
theorem partialBind_partialPure {X : Type u} (m : M (WithDiv X)) :
    partialBind m partialPure = m := by
  have hfun :
      (fun z : WithDiv X ↦ match z with | .bot => pure .bot | .val x => partialPure x) =
        (pure : WithDiv X → M (WithDiv X)) := by ext (_ | _) <;> rfl
  simpa only [partialBind, hfun] using bind_pure m

/-- Associativity law for `partialBind`. -/
theorem partialBind_assoc {X Y Z : Type u}
    (m : M (WithDiv X)) (f : X → M (WithDiv Y)) (g : Y → M (WithDiv Z)) :
    partialBind (partialBind m f) g = partialBind m (fun x ↦ partialBind (f x) g) := by
  simp only [partialBind, bind_assoc]
  congr 1; ext (_ | x)
  · simp
  · rfl

end PartialMonadLaws

/-- The partiality monad transformer `PartialMonad M X := M (WithDiv X)`, equipping
divergence-lifted computations with a canonical `Monad` structure. -/
def PartialMonad (M : Type u → Type v) (X : Type u) : Type v := M (WithDiv X)

/-- `Monad` structure on `PartialMonad M` induced by `partialPure`, `partialBind`, and
`partialMap`. -/
instance instMonadPartialMonad {M : Type u → Type v} [Monad M] : Monad (PartialMonad M) where
  pure := partialPure
  bind := partialBind
  map := partialMap

/-- `LawfulMonad` structure on `PartialMonad M` inherited from `LawfulMonad M`. -/
instance instLawfulMonadPartialMonad {M : Type u → Type v} [Monad M] [LawfulMonad M] :
    LawfulMonad (PartialMonad M) :=
  LawfulMonad.mk' (PartialMonad M)
    (id_map := fun {α} (m : M (WithDiv α)) ↦ by
      change WithDiv.map id <$> m = m; rw [WithDiv.map_id, id_map])
    (pure_bind := fun x f ↦ partialPure_partialBind x f)
    (bind_assoc := fun m f g ↦ partialBind_assoc m f g)
    (bind_pure_comp := fun g m ↦ (partialMap_eq_partialBind_partialPure g m).symm)

namespace MModality

section LiftWithDiv

variable {M : Type u → Type v} [Monad M] {Ω : Type w} [CompleteHeytingPrealgebra Ω]

/-- Partiality lifting of an `M`-modality to divergence-extended computations `M (WithDiv X)`,
evaluating `φ` strictly on convergent outcomes and assigning `⊥` to `WithDiv.bot`. -/
def liftWithDiv (D : MModality M Ω) {X : Type u} (m : M (WithDiv X)) (φ : X → Ω) : Ω :=
  D.diamond m (WithDiv.liftPred φ)

/-- Unfolding equation for `MModality.liftWithDiv`. -/
theorem liftWithDiv_def (D : MModality M Ω) {X : Type u} (m : M (WithDiv X)) (φ : X → Ω) :
    D.liftWithDiv m φ = D.diamond m (WithDiv.liftPred φ) := rfl

/-- Naturality of `MModality.liftWithDiv` along `partialMap`. -/
theorem liftWithDiv_diamond_map (D : MModality M Ω) {A B : Type u}
    (g : A → B) (m : M (WithDiv A)) (ψ : B → Ω) :
    D.liftWithDiv (partialMap g m) ψ = D.liftWithDiv m (ψ ∘ g) := by
  simp only [liftWithDiv, partialMap, D.diamond_map, WithDiv.liftPred_comp_map]

/-- After-Return law for `MModality.liftWithDiv` with respect to `partialPure`. -/
theorem liftWithDiv_after_return (D : MModality M Ω) {A : Type u} (φ : A → Ω) (a : A) :
    φ a ≤ D.liftWithDiv (partialPure a) φ := by
  simpa only [liftWithDiv, partialPure, WithDiv.liftPred_val] using
    D.after_return (WithDiv.liftPred φ) (.val a)

/-- After-Bind law for `MModality.liftWithDiv` with respect to `partialBind`. -/
theorem liftWithDiv_after_bind (D : MModality M Ω) {A B : Type u}
    (m : M (WithDiv A)) (f : A → M (WithDiv B)) (φ : B → Ω) :
    D.liftWithDiv m (fun x ↦ D.liftWithDiv (f x) φ) ≤
      D.liftWithDiv (partialBind m f) φ := by
  refine (D.mono m ?_).trans
    (D.after_bind m (fun | .bot => pure .bot | .val x => f x) (WithDiv.liftPred φ))
  rintro (_ | x)
  · exact CompleteHeytingPrealgebra.bot_le _
  · exact le_rfl

/-- Internal monotonicity law for `MModality.liftWithDiv`. -/
theorem liftWithDiv_internal_mono (D : MModality M Ω) {A : Type u}
    (m : M (WithDiv A)) (φ₁ φ₂ : A → Ω) :
    (⨅ x : A, φ₁ x ⇨ φ₂ x) ≤ (D.liftWithDiv m φ₁ ⇨ D.liftWithDiv m φ₂) := by
  refine (CompleteHeytingPrealgebra.le_iInf_range ?_).trans
    (D.internal_mono m (WithDiv.liftPred φ₁) (WithDiv.liftPred φ₂))
  rintro (_ | x)
  · exact (CompleteHeytingPrealgebra.le_top _).trans (CompleteHeytingPrealgebra.himp_self ⊥)
  · exact CompleteHeytingPrealgebra.sInf_range_le (fun a : A ↦ φ₁ a ⇨ φ₂ a) x

/-- External monotonicity of `MModality.liftWithDiv`. -/
theorem liftWithDiv_mono (D : MModality M Ω) {A : Type u}
    (m : M (WithDiv A)) {φ₁ φ₂ : A → Ω} (h : ∀ x : A, φ₁ x ≤ φ₂ x) :
    D.liftWithDiv m φ₁ ≤ D.liftWithDiv m φ₂ :=
  D.mono m (WithDiv.liftPred_mono h)

/-- Bundled `MModality` on `PartialMonad M` induced by `MModality.liftWithDiv`. -/
def toPartialModality (D : MModality M Ω) : MModality (PartialMonad M) Ω where
  diamond := D.liftWithDiv
  diamond_map := by exact fun g m ψ ↦ D.liftWithDiv_diamond_map g m ψ
  after_return := by exact fun φ a ↦ D.liftWithDiv_after_return φ a
  after_bind := by exact fun m f φ ↦ D.liftWithDiv_after_bind m f φ
  internal_mono := by exact fun m φ₁ φ₂ ↦ D.liftWithDiv_internal_mono m φ₁ φ₂

@[simp, grind =]
theorem toPartialModality_diamond (D : MModality M Ω) {X : Type u}
    (m : PartialMonad M X) (φ : X → Ω) :
    D.toPartialModality.diamond m φ = D.liftWithDiv m φ := rfl

end LiftWithDiv

end MModality

/-- A monad whose Kleisli bind and monad laws are restricted to countable intermediate outcome
types `[Countable X]`, capturing measurable tape computations where measurability of sequential
composition relies on countable unions over outcomes. -/
class CountableMonad (M : Type u → Type v) where
  /-- Monadic unit embedding a pure value into `M X`. -/
  pure : ∀ {X : Type u}, X → M X
  /-- Kleisli bind over a countable outcome space `[Countable X]`. -/
  bind : ∀ {X Y : Type u} [Countable X], M X → (X → M Y) → M Y
  /-- Functorial action on outcomes. -/
  map : ∀ {X Y : Type u}, (X → Y) → M X → M Y
  /-- Compatibility of `map` with `bind` and `pure` on countable outcome spaces. -/
  map_eq_bind_pure : ∀ {X Y : Type u} [Countable X] (g : X → Y) (m : M X),
    map g m = bind m (fun x ↦ pure (g x))
  /-- Left unit law for Kleisli bind on countable outcome spaces. -/
  pure_bind : ∀ {X Y : Type u} [Countable X] (x : X) (f : X → M Y),
    bind (pure x) f = f x
  /-- Right unit law for Kleisli bind on countable outcome spaces. -/
  bind_pure : ∀ {X : Type u} [Countable X] (m : M X),
    bind m pure = m
  /-- Associativity of Kleisli bind across countable intermediate outcome spaces. -/
  bind_assoc : ∀ {X Y Z : Type u} [Countable X] [Countable Y]
    (m : M X) (f : X → M Y) (g : Y → M Z),
    bind (bind m f) g = bind m (fun x ↦ bind (f x) g)

attribute [simp, grind =] CountableMonad.pure_bind CountableMonad.bind_pure

namespace CountableMonad

/-- Every lawful `Monad` canonically restricts to a `CountableMonad`. -/
instance (priority := 100) ofLawfulMonad (M : Type u → Type v) [Monad M] [LawfulMonad M] :
    CountableMonad M where
  pure := Pure.pure
  bind {_ _} _ := Bind.bind
  map := Functor.map
  map_eq_bind_pure := by exact fun g m ↦ map_eq_pure_bind g m
  pure_bind := by exact fun x f ↦ LawfulMonad.pure_bind x f
  bind_pure := by exact fun m ↦ _root_.bind_pure m
  bind_assoc := by exact fun m f g ↦ LawfulMonad.bind_assoc m f g

/-- Identity functor law for `CountableMonad.map` on countable outcome types. -/
@[simp, grind =]
theorem map_id {M : Type u → Type v} [CountableMonad M] {X : Type u} [Countable X] (m : M X) :
    CountableMonad.map (id : X → X) m = m := by
  rw [CountableMonad.map_eq_bind_pure]; exact CountableMonad.bind_pure m

/-- Action of `CountableMonad.map` on `CountableMonad.pure` for countable outcome types. -/
@[simp, grind =]
theorem map_pure {M : Type u → Type v} [CountableMonad M] {X Y : Type u} [Countable X]
    (g : X → Y) (x : X) :
    CountableMonad.map g (CountableMonad.pure x : M X) = CountableMonad.pure (g x) := by
  rw [CountableMonad.map_eq_bind_pure, CountableMonad.pure_bind]

/-- Composition law for `CountableMonad.map` across countable outcome types. -/
theorem map_map {M : Type u → Type v} [CountableMonad M] {X Y Z : Type u}
    [Countable X] [Countable Y] (h : Y → Z) (g : X → Y) (m : M X) :
    CountableMonad.map h (CountableMonad.map g m) = CountableMonad.map (h ∘ g) m := by
  rw [CountableMonad.map_eq_bind_pure h, CountableMonad.map_eq_bind_pure g,
    CountableMonad.bind_assoc]
  simp only [CountableMonad.map_pure, ← CountableMonad.map_eq_bind_pure]; rfl

end CountableMonad

/-- An `M`-modality over a complete Heyting prealgebra `Ω` for a `CountableMonad M`, acting on
countable outcome spaces `[Countable X]` and satisfying naturality, After-Return, After-Bind, and
Internal Monotonicity. -/
structure CountableMModality (M : Type u → Type v) [CountableMonad M]
    (Ω : Type w) [CompleteHeytingPrealgebra Ω] where
  /-- Predicate transformer `⋄_X : M X → (X → Ω) → Ω` on countable outcome types. -/
  diamond : ∀ {X : Type u} [Countable X], M X → (X → Ω) → Ω
  /-- Naturality of `diamond` with respect to maps between countable outcome types. -/
  diamond_map : ∀ {A B : Type u} [Countable A] [Countable B]
    (g : A → B) (m : M A) (ψ : B → Ω),
    diamond (CountableMonad.map g m) ψ = diamond m (ψ ∘ g)
  /-- After-Return axiom for countable outcome types. -/
  after_return : ∀ {A : Type u} [Countable A] (φ : A → Ω) (a : A),
    φ a ≤ diamond (CountableMonad.pure a) φ
  /-- After-Bind axiom across countable intermediate outcome types. -/
  after_bind : ∀ {A B : Type u} [Countable A] [Countable B]
    (m : M A) (f : A → M B) (φ : B → Ω),
    diamond m (fun x ↦ diamond (f x) φ) ≤ diamond (CountableMonad.bind m f) φ
  /-- Internal monotonicity axiom on countable outcome types. -/
  internal_mono : ∀ {A : Type u} [Countable A] (m : M A) (φ₁ φ₂ : A → Ω),
    (⨅ x : A, φ₁ x ⇨ φ₂ x) ≤ (diamond m φ₁ ⇨ diamond m φ₂)

namespace CountableMModality

section Basic

variable {M : Type u → Type v} [CountableMonad M] {Ω : Type w} [CompleteHeytingPrealgebra Ω]

/-- Extensionality for countable-outcome `M`-modalities. -/
@[ext]
theorem ext {D₁ D₂ : CountableMModality M Ω}
    (h : ∀ {X : Type u} [Countable X] (m : M X) (φ : X → Ω),
      D₁.diamond m φ = D₂.diamond m φ) :
    D₁ = D₂ := by
  cases D₁; cases D₂; congr; ext X _ m φ; exact h m φ

/-- Derived external monotonicity of a `CountableMModality` from its internal monotonicity axiom. -/
theorem mono (D : CountableMModality M Ω) {A : Type u} [Countable A] (m : M A)
    {φ₁ φ₂ : A → Ω} (h : ∀ x : A, φ₁ x ≤ φ₂ x) :
    D.diamond m φ₁ ≤ D.diamond m φ₂ := by
  have htop : (⊤ : Ω) ≤ ⨅ x : A, φ₁ x ⇨ φ₂ x :=
    CompleteHeytingPrealgebra.le_iInf_range fun x ↦
      CompleteHeytingPrealgebra.le_himp_of_inf_le
        ((CompleteHeytingPrealgebra.top_inf_le (φ₁ x)).trans (h x))
  exact CompleteHeytingPrealgebra.le_of_top_le_himp (htop.trans (D.internal_mono m φ₁ φ₂))

/-- Preorder equivalence of `CountableMModality.diamond` under pointwise mutual inequality of
postconditions. -/
theorem diamond_equiv (D : CountableMModality M Ω) {A : Type u} [Countable A] (m : M A)
    {φ₁ φ₂ : A → Ω} (h₁ : ∀ x : A, φ₁ x ≤ φ₂ x) (h₂ : ∀ x : A, φ₂ x ≤ φ₁ x) :
    D.diamond m φ₁ ≤ D.diamond m φ₂ ∧ D.diamond m φ₂ ≤ D.diamond m φ₁ :=
  ⟨D.mono m h₁, D.mono m h₂⟩

/-- Congruence of `CountableMModality.diamond` under pointwise equality of postconditions. -/
theorem diamond_congr (D : CountableMModality M Ω) {A : Type u} [Countable A] (m : M A)
    {φ₁ φ₂ : A → Ω} (h : ∀ x : A, φ₁ x = φ₂ x) :
    D.diamond m φ₁ = D.diamond m φ₂ := by rw [funext h]

end Basic

end CountableMModality

/-- Restrict an `MModality` over a lawful monad `M` to a `CountableMModality`. -/
def MModality.toCountableMModality {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (D : MModality M Ω) : CountableMModality M Ω where
  diamond {_} _ m φ := D.diamond m φ
  diamond_map := by exact fun g m ψ ↦ D.diamond_map g m ψ
  after_return := by exact fun φ a ↦ D.after_return φ a
  after_bind := by exact fun m f φ ↦ D.after_bind m f φ
  internal_mono := by exact fun m φ₁ φ₂ ↦ D.internal_mono m φ₁ φ₂

@[simp, grind =]
theorem MModality.toCountableMModality_diamond {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (D : MModality M Ω) {X : Type u} [Countable X]
    (m : M X) (φ : X → Ω) :
    D.toCountableMModality.diamond m φ = D.diamond m φ := rfl

/-! ### 4. Evidenced frames, monadic cores, and monadic combinatory algebras -/

/-- An evidenced frame `(Φ, E, · -[·]-> ·)` consisting of semantic propositions `PropType`,
evidence terms `Evidence`, and a ternary proof-relevant entailment relation `Entails`. -/
structure EvidencedFrame : Type (max u v + 1) where
  /-- Carrier type `Φ` of propositions. -/
  PropType : Type u
  /-- Carrier type `E` of evidence terms (realizers). -/
  Evidence : Type v
  /-- Ternary proof-relevant entailment relation `φ -[e]-> ψ`. -/
  Entails : PropType → Evidence → PropType → Prop

/-- A monadic core `(Code, Ω, ⋄)` packaging effectful code application `app` together with a
postcondition modality `afterApp` valued in a preordered truth-value carrier `Ω`. -/
structure MonadicCore (Code : Type u) (Comp : Type v) (Ω : Type w) [Preorder Ω] where
  /-- Effectful application `e · c` of an evidence/program code `e` to an argument code `c`. -/
  app : Code → Code → Comp
  /-- Modality evaluating a postcondition `Code → Ω` on the computation produced by `app`. -/
  afterApp : Comp → (Code → Ω) → Ω

namespace MonadicCore

/-- Extensionality for monadic cores. -/
@[ext]
theorem ext {Code : Type u} {Comp : Type v} {Ω : Type w} [Preorder Ω]
    {MC₁ MC₂ : MonadicCore Code Comp Ω}
    (happ : MC₁.app = MC₂.app) (hafter : MC₁.afterApp = MC₂.afterApp) : MC₁ = MC₂ := by
  cases MC₁; cases MC₂; cases happ; cases hafter; rfl

/-- Construct a `MonadicCore` from a monadic application `Code → Code → M Code` and an
`MModality M Ω`. -/
def ofMModality {Code : Type u} {M : Type u → Type v} [Monad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M Code) (D : MModality M Ω) : MonadicCore Code (M Code) Ω where
  app := app
  afterApp := D.diamond

@[simp, grind =]
theorem ofMModality_app {Code : Type u} {M : Type u → Type v} [Monad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code) (D : MModality M Ω)
    (e c : Code) : (ofMModality app D).app e c = app e c := rfl

@[simp, grind =]
theorem ofMModality_afterApp {Code : Type u} {M : Type u → Type v} [Monad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code) (D : MModality M Ω)
    (m : M Code) (ψ : Code → Ω) : (ofMModality app D).afterApp m ψ = D.diamond m ψ := rfl

/-- Construct a `MonadicCore` from a partial monadic application `Code → Code → M (WithDiv Code)`
and an `MModality M Ω` via `MModality.liftWithDiv`. -/
def ofPartialMModality {Code : Type u} {M : Type u → Type v} [Monad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M (WithDiv Code)) (D : MModality M Ω) :
    MonadicCore Code (M (WithDiv Code)) Ω where
  app := app
  afterApp := D.liftWithDiv

@[simp, grind =]
theorem ofPartialMModality_app {Code : Type u} {M : Type u → Type v} [Monad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M (WithDiv Code)) (D : MModality M Ω) (e c : Code) :
    (ofPartialMModality app D).app e c = app e c := rfl

@[simp, grind =]
theorem ofPartialMModality_afterApp {Code : Type u} {M : Type u → Type v} [Monad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M (WithDiv Code)) (D : MModality M Ω)
    (m : M (WithDiv Code)) (ψ : Code → Ω) :
    (ofPartialMModality app D).afterApp m ψ = D.liftWithDiv m ψ := rfl

/-- Construct a `MonadicCore` on a countable code space from `app : Code → Code → M Code` and a
`CountableMModality M Ω`. -/
def ofCountableMModality {Code : Type u} [Countable Code]
    {M : Type u → Type v} [CountableMonad M] {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M Code) (D : CountableMModality M Ω) : MonadicCore Code (M Code) Ω where
  app := app
  afterApp := D.diamond

@[simp, grind =]
theorem ofCountableMModality_app {Code : Type u} [Countable Code]
    {M : Type u → Type v} [CountableMonad M] {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M Code) (D : CountableMModality M Ω) (e c : Code) :
    (ofCountableMModality app D).app e c = app e c := rfl

@[simp, grind =]
theorem ofCountableMModality_afterApp {Code : Type u} [Countable Code]
    {M : Type u → Type v} [CountableMonad M] {Ω : Type w} [CompleteHeytingPrealgebra Ω]
    (app : Code → Code → M Code) (D : CountableMModality M Ω) (m : M Code) (ψ : Code → Ω) :
    (ofCountableMModality app D).afterApp m ψ = D.diamond m ψ := rfl

/-- The evidenced frame `EF_MC` induced by a monadic core `MC`, with propositions `Code → Ω`,
evidence terms `Code`, and tracked refinement entailment
`∀ c : Code, φ c ≤ MC.afterApp (MC.app e c) ψ`. -/
def toEvidencedFrame {Code : Type u} {Comp : Type v} {Ω : Type w} [Preorder Ω]
    (MC : MonadicCore Code Comp Ω) : EvidencedFrame.{max u w, u} where
  PropType := Code → Ω
  Evidence := Code
  Entails φ e ψ := ∀ c : Code, φ c ≤ MC.afterApp (MC.app e c) ψ

/-- Propositions of `MC.toEvidencedFrame` are `Ω`-valued predicates on `Code`. -/
theorem propType_toEvidencedFrame {Code : Type u} {Comp : Type v} {Ω : Type w} [Preorder Ω]
    (MC : MonadicCore Code Comp Ω) : MC.toEvidencedFrame.PropType = (Code → Ω) := rfl

/-- Evidence terms of `MC.toEvidencedFrame` are codes in `Code`. -/
theorem evidence_toEvidencedFrame {Code : Type u} {Comp : Type v} {Ω : Type w} [Preorder Ω]
    (MC : MonadicCore Code Comp Ω) : MC.toEvidencedFrame.Evidence = Code := rfl

/-- Unfolding characterization of evidenced entailment in `MC.toEvidencedFrame`. -/
@[simp, grind =]
theorem entails_toEvidencedFrame_iff {Code : Type u} {Comp : Type v} {Ω : Type w} [Preorder Ω]
    (MC : MonadicCore Code Comp Ω) (φ : Code → Ω) (e : Code) (ψ : Code → Ω) :
    MC.toEvidencedFrame.Entails φ e ψ ↔
      ∀ c : Code, φ c ≤ MC.afterApp (MC.app e c) ψ := Iff.rfl

end MonadicCore

/-- Combinatory completeness for an `M`-combinatory algebra `(Code, ·)` over a monad `M`,
expressed via internalized `K` and `S` combinators sequenced through `M` without any countability
restriction on `Code`. -/
class IsMonadicCombinatoryAlgebra (Code : Type u)
    (M : Type u → Type v) [Monad M] (app : Code → Code → M Code) : Prop where
  /-- Existence of an internalized `K` combinator returning the first of two code arguments. -/
  exists_k : ∃ kComb : Code, ∃ k₁ : Code → Code,
    (∀ a : Code, app kComb a = pure (k₁ a)) ∧
    (∀ a b : Code, app (k₁ a) b = pure a)
  /-- Existence of an internalized `S` combinator sequencing monadic evaluation of function and
  argument codes. -/
  exists_s : ∃ sComb : Code, ∃ s₁ : Code → Code, ∃ s₂ : Code → Code → Code,
    (∀ a : Code, app sComb a = pure (s₁ a)) ∧
    (∀ a b : Code, app (s₁ a) b = pure (s₂ a b)) ∧
    (∀ a b c : Code, app (s₂ a b) c =
      (app a c) >>= fun x ↦ (app b c) >>= fun y ↦ app x y)

namespace IsMonadicCombinatoryAlgebra

section Combinators

variable {Code : Type u} (M : Type u → Type v) [Monad M] [LawfulMonad M]
  (app : Code → Code → M Code) [IsMonadicCombinatoryAlgebra Code M app]

/-- Every monadic combinatory algebra over a lawful monad admits an identity combinator `idComb`
(`S K K`) satisfying `app idComb c = pure c` for all codes `c`. -/
theorem exists_idComb : ∃ idComb : Code, ∀ c : Code, app idComb c = pure c := by
  obtain ⟨kComb, k₁, hk₀, hk₁⟩ := IsMonadicCombinatoryAlgebra.exists_k (M := M) (app := app)
  obtain ⟨_, _, s₂, _, _, hs₂⟩ := IsMonadicCombinatoryAlgebra.exists_s (M := M) (app := app)
  refine ⟨s₂ kComb kComb, fun c ↦ ?_⟩
  rw [hs₂, hk₀, pure_bind, pure_bind, hk₁]

/-- Chosen identity combinator code `e_id` in a monadic combinatory algebra. -/
noncomputable def idComb : Code := (exists_idComb M app).choose

/-- Specification of the identity combinator `idComb`: applying `idComb` to `c` yields `pure c`. -/
theorem app_idComb (c : Code) : app (idComb M app) c = pure c :=
  (exists_idComb M app).choose_spec c

/-- Every monadic combinatory algebra over a lawful monad admits a Kleisli composition combinator
`compComb e₁ e₂` (`S (K e₂) e₁`) sequencing `e₁` followed by `e₂` on the same input code `c`. -/
theorem exists_compComb (e₁ e₂ : Code) :
    ∃ eComp : Code, ∀ c : Code, app eComp c = app e₁ c >>= app e₂ := by
  obtain ⟨_, k₁, _, hk₁⟩ := IsMonadicCombinatoryAlgebra.exists_k (M := M) (app := app)
  obtain ⟨_, _, s₂, _, _, hs₂⟩ := IsMonadicCombinatoryAlgebra.exists_s (M := M) (app := app)
  refine ⟨s₂ (k₁ e₂) e₁, fun c ↦ ?_⟩
  rw [hs₂, hk₁, pure_bind]

/-- Chosen Kleisli composition combinator `e₁ ; e₂` in a monadic combinatory algebra. -/
noncomputable def compComb (e₁ e₂ : Code) : Code := (exists_compComb M app e₁ e₂).choose

/-- Specification of the Kleisli composition combinator `compComb`. -/
theorem app_compComb (e₁ e₂ c : Code) : app (compComb M app e₁ e₂) c = app e₁ c >>= app e₂ :=
  (exists_compComb M app e₁ e₂).choose_spec c

end Combinators

end IsMonadicCombinatoryAlgebra

/-- Combinatory completeness for a monadic combinatory algebra `(Code, ·)` over a
countable-outcome monad `M` (`CountableMonad M`), expressed via internalized `K` and `S`
combinators sequenced through `CountableMonad.bind`. -/
class IsCountableMonadicCombinatoryAlgebra (Code : Type u) [Countable Code]
    (M : Type u → Type v) [CountableMonad M] (app : Code → Code → M Code) : Prop where
  /-- Existence of an internalized `K` combinator returning the first of two code arguments. -/
  exists_k : ∃ kComb : Code, ∃ k₁ : Code → Code,
    (∀ a : Code, app kComb a = CountableMonad.pure (k₁ a)) ∧
    (∀ a b : Code, app (k₁ a) b = CountableMonad.pure a)
  /-- Existence of an internalized `S` combinator sequencing monadic evaluation of function and
  argument codes. -/
  exists_s : ∃ sComb : Code, ∃ s₁ : Code → Code, ∃ s₂ : Code → Code → Code,
    (∀ a : Code, app sComb a = CountableMonad.pure (s₁ a)) ∧
    (∀ a b : Code, app (s₁ a) b = CountableMonad.pure (s₂ a b)) ∧
    (∀ a b c : Code, app (s₂ a b) c =
      CountableMonad.bind (app a c) (fun x ↦ CountableMonad.bind (app b c) (fun y ↦ app x y)))

/-- Every `IsMonadicCombinatoryAlgebra` over a lawful `Monad M` on a countable code space
canonically restricts to an `IsCountableMonadicCombinatoryAlgebra`. -/
instance (priority := 100) instIsCountableMonadicCombinatoryAlgebraOfGeneral
    {Code : Type u} [Countable Code] {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {app : Code → Code → M Code} [IsMonadicCombinatoryAlgebra Code M app] :
    IsCountableMonadicCombinatoryAlgebra Code M app where
  exists_k := IsMonadicCombinatoryAlgebra.exists_k (M := M) (app := app)
  exists_s := IsMonadicCombinatoryAlgebra.exists_s (M := M) (app := app)

namespace IsCountableMonadicCombinatoryAlgebra

section Combinators

variable {Code : Type u} [Countable Code] (M : Type u → Type v) [CountableMonad M]
  (app : Code → Code → M Code) [IsCountableMonadicCombinatoryAlgebra Code M app]

/-- Every countable-code monadic combinatory algebra admits an identity combinator `idComb`
(`S K K`) satisfying `app idComb c = CountableMonad.pure c` for all codes `c`. -/
theorem exists_idComb : ∃ idComb : Code, ∀ c : Code, app idComb c = CountableMonad.pure c := by
  obtain ⟨kComb, k₁, hk₀, hk₁⟩ :=
    IsCountableMonadicCombinatoryAlgebra.exists_k (M := M) (app := app)
  obtain ⟨_, _, s₂, _, _, hs₂⟩ :=
    IsCountableMonadicCombinatoryAlgebra.exists_s (M := M) (app := app)
  refine ⟨s₂ kComb kComb, fun c ↦ ?_⟩
  rw [hs₂, hk₀, CountableMonad.pure_bind, CountableMonad.pure_bind, hk₁]

/-- Chosen identity combinator code `e_id` in a countable-code monadic combinatory algebra. -/
noncomputable def idComb : Code := (exists_idComb M app).choose

/-- Specification of `IsCountableMonadicCombinatoryAlgebra.idComb`. -/
theorem app_idComb (c : Code) : app (idComb M app) c = CountableMonad.pure c :=
  (exists_idComb M app).choose_spec c

/-- Every countable-code monadic combinatory algebra admits a Kleisli composition combinator
`compComb e₁ e₂` (`S (K e₂) e₁`) sequencing `e₁` followed by `e₂` on the same input code `c`. -/
theorem exists_compComb (e₁ e₂ : Code) :
    ∃ eComp : Code, ∀ c : Code, app eComp c = CountableMonad.bind (app e₁ c) (app e₂) := by
  obtain ⟨_, k₁, _, hk₁⟩ := IsCountableMonadicCombinatoryAlgebra.exists_k (M := M) (app := app)
  obtain ⟨_, _, s₂, _, _, hs₂⟩ :=
    IsCountableMonadicCombinatoryAlgebra.exists_s (M := M) (app := app)
  refine ⟨s₂ (k₁ e₂) e₁, fun c ↦ ?_⟩
  rw [hs₂, hk₁, CountableMonad.pure_bind]

/-- Chosen Kleisli composition combinator `e₁ ; e₂` in a countable-code monadic combinatory
algebra. -/
noncomputable def compComb (e₁ e₂ : Code) : Code := (exists_compComb M app e₁ e₂).choose

/-- Specification of `IsCountableMonadicCombinatoryAlgebra.compComb`. -/
theorem app_compComb (e₁ e₂ c : Code) :
    app (compComb M app e₁ e₂) c = CountableMonad.bind (app e₁ c) (app e₂) :=
  (exists_compComb M app e₁ e₂).choose_spec c

end Combinators

end IsCountableMonadicCombinatoryAlgebra

/-! ### 5. From evidenced frames to realizability triposes -/

namespace EvidencedFrame

/-- Typeclass predicate asserting that an evidenced frame supports reflexive and transitive
entailments via uniform identity and composition realizers. -/
class IsPreorderEvidencedFrame (EF : EvidencedFrame.{u, v}) : Prop where
  /-- Existence of an identity evidence term witnessing reflexivity of entailment. -/
  exists_id : ∃ eId : EF.Evidence, ∀ φ : EF.PropType, EF.Entails φ eId φ
  /-- Existence of a composed evidence term witnessing transitivity of entailment. -/
  exists_comp : ∀ e₁ e₂ : EF.Evidence, ∃ eComp : EF.Evidence,
    ∀ φ ψ χ : EF.PropType, EF.Entails φ e₁ ψ → EF.Entails ψ e₂ χ → EF.Entails φ eComp χ

/-- Fiber `P_EF(X)` of the realizability tripos over an indexing type `X`, consisting of
`EF.PropType`-valued predicates on `X`. -/
def TriposFiber (EF : EvidencedFrame.{u, v}) (X : Type z) : Type (max z u) := X → EF.PropType

/-- Uniform pointwise evidenced entailment on `EF.TriposFiber X`, requiring a single evidence
term `e : EF.Evidence` that witnesses `EF.Entails (α x) e (β x)` uniformly across all `x : X`. -/
def TriposLe (EF : EvidencedFrame.{u, v}) {X : Type z} (α β : EF.TriposFiber X) : Prop :=
  ∃ e : EF.Evidence, ∀ x : X, EF.Entails (α x) e (β x)

/-- Unfolding characterization of `EvidencedFrame.TriposLe`. -/
theorem triposLe_def (EF : EvidencedFrame.{u, v}) {X : Type z} (α β : EF.TriposFiber X) :
    EF.TriposLe α β ↔ ∃ e : EF.Evidence, ∀ x : X, EF.Entails (α x) e (β x) := Iff.rfl

/-- Contravariant tripos reindexing along `f : X → Y` by precomposition `α ↦ α ∘ f`. -/
def triposReindex (EF : EvidencedFrame.{u, v}) {X Y : Type z}
    (f : X → Y) (α : EF.TriposFiber Y) : EF.TriposFiber X := α ∘ f

@[simp, grind =]
theorem triposReindex_apply (EF : EvidencedFrame.{u, v}) {X Y : Type z}
    (f : X → Y) (α : EF.TriposFiber Y) (x : X) :
    EF.triposReindex f α x = α (f x) := rfl

/-- Contravariant functoriality on identities: reindexing along `id` is the identity on fibers. -/
@[simp, grind =]
theorem triposReindex_id (EF : EvidencedFrame.{u, v}) {X : Type z} (α : EF.TriposFiber X) :
    EF.triposReindex (id : X → X) α = α := rfl

/-- Contravariant functoriality on compositions: reindexing along `g ∘ f` factors as reindexing
along `g` followed by reindexing along `f`. -/
@[simp, grind =]
theorem triposReindex_comp (EF : EvidencedFrame.{u, v}) {X Y Z : Type z}
    (g : Y → Z) (f : X → Y) (α : EF.TriposFiber Z) :
    EF.triposReindex (g ∘ f) α = EF.triposReindex f (EF.triposReindex g α) := rfl

/-- Reindexing along `f : X → Y` preserves uniform evidence: the very same realizer `e`
witnessing `α y -[e]-> β y` for all `y : Y` witnesses the reindexed entailment over `X`. -/
theorem entails_triposReindex (EF : EvidencedFrame.{u, v}) {X Y : Type z}
    (f : X → Y) {α β : EF.TriposFiber Y} {e : EF.Evidence}
    (h : ∀ y : Y, EF.Entails (α y) e (β y)) (x : X) :
    EF.Entails (EF.triposReindex f α x) e (EF.triposReindex f β x) := h (f x)

/-- Monotonicity of contravariant reindexing `triposReindex f` with respect to `TriposLe`. -/
theorem triposReindex_mono (EF : EvidencedFrame.{u, v}) {X Y : Type z}
    (f : X → Y) {α β : EF.TriposFiber Y} (h : EF.TriposLe α β) :
    EF.TriposLe (EF.triposReindex f α) (EF.triposReindex f β) := by
  rcases h with ⟨e, he⟩
  exact ⟨e, EF.entails_triposReindex f he⟩

/-- Over the terminal index type `PUnit`, uniform tripos entailment between constant predicates
coincides with existence of an evidence term in the underlying evidenced frame. -/
@[simp]
theorem triposLe_punit_iff (EF : EvidencedFrame.{u, v}) (φ ψ : EF.PropType) :
    EF.TriposLe (fun _ : PUnit.{z + 1} ↦ φ) (fun _ : PUnit.{z + 1} ↦ ψ) ↔
      ∃ e : EF.Evidence, EF.Entails φ e ψ :=
  ⟨fun ⟨e, he⟩ ↦ ⟨e, he PUnit.unit⟩, fun ⟨e, he⟩ ↦ ⟨e, fun _ ↦ he⟩⟩

/-- Reflexivity of `TriposLe` when `EF` is a preorder evidenced frame. -/
theorem triposLe_refl (EF : EvidencedFrame.{u, v}) [EF.IsPreorderEvidencedFrame]
    {X : Type z} (α : EF.TriposFiber X) : EF.TriposLe α α := by
  obtain ⟨eId, heId⟩ := IsPreorderEvidencedFrame.exists_id (EF := EF)
  exact ⟨eId, fun x ↦ heId (α x)⟩

/-- Transitivity of `TriposLe` when `EF` is a preorder evidenced frame. -/
theorem triposLe_trans (EF : EvidencedFrame.{u, v}) [EF.IsPreorderEvidencedFrame]
    {X : Type z} {α β γ : EF.TriposFiber X}
    (h₁ : EF.TriposLe α β) (h₂ : EF.TriposLe β γ) : EF.TriposLe α γ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  obtain ⟨eComp, heComp⟩ := IsPreorderEvidencedFrame.exists_comp (EF := EF) e₁ e₂
  exact ⟨eComp, fun x ↦ heComp (α x) (β x) (γ x) (he₁ x) (he₂ x)⟩

/-- Genuine `Preorder` structure on every tripos fiber `EF.TriposFiber X` induced by a reflexive
and transitive evidenced frame `EF`. -/
instance instPreorderTriposFiber (EF : EvidencedFrame.{u, v}) [EF.IsPreorderEvidencedFrame]
    (X : Type z) : Preorder (EF.TriposFiber X) where
  le := EF.TriposLe
  lt α β := EF.TriposLe α β ∧ ¬ EF.TriposLe β α
  le_refl := by exact fun α ↦ EF.triposLe_refl α
  le_trans := by exact fun _ _ _ h₁ h₂ ↦ EF.triposLe_trans h₁ h₂
  lt_iff_le_not_ge := by exact fun _ _ ↦ Iff.rfl

@[simp, grind =]
theorem triposFiber_le_iff (EF : EvidencedFrame.{u, v}) [EF.IsPreorderEvidencedFrame]
    {X : Type z} (α β : EF.TriposFiber X) : (α ≤ β) ↔ EF.TriposLe α β := Iff.rfl

/-- Reindexing along `f : X → Y` is a monotone map between preordered tripos fibers. -/
theorem triposReindex_monotone (EF : EvidencedFrame.{u, v}) [EF.IsPreorderEvidencedFrame]
    {X Y : Type z} (f : X → Y) : Monotone (EF.triposReindex f) :=
  fun _ _ h ↦ EF.triposReindex_mono f h

end EvidencedFrame

section InducedEvidencedFrameLaws

/-- In the evidenced frame induced by a general `IsMonadicCombinatoryAlgebra` and an `MModality`
over a `CompleteHeytingPrealgebra`, `idComb` witnesses reflexivity `φ -[idComb]-> φ`. -/
theorem IsMonadicCombinatoryAlgebra.entails_idComb
    {Code : Type u} {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code)
    [IsMonadicCombinatoryAlgebra Code M app] (D : MModality M Ω) (φ : Code → Ω) :
    (MonadicCore.ofMModality app D).toEvidencedFrame.Entails
      φ (IsMonadicCombinatoryAlgebra.idComb M app : Code) φ := by
  intro c
  rw [MonadicCore.ofMModality_app, MonadicCore.ofMModality_afterApp,
    IsMonadicCombinatoryAlgebra.app_idComb M app c]
  exact D.after_return φ c

/-- In the evidenced frame induced by a general `IsMonadicCombinatoryAlgebra` and an `MModality`
over a `CompleteHeytingPrealgebra`, `compComb e₁ e₂` witnesses transitivity of entailments. -/
theorem IsMonadicCombinatoryAlgebra.entails_compComb
    {Code : Type u} {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code)
    [IsMonadicCombinatoryAlgebra Code M app] (D : MModality M Ω)
    {e₁ e₂ : Code} {φ ψ χ : Code → Ω}
    (h₁ : (MonadicCore.ofMModality app D).toEvidencedFrame.Entails φ e₁ ψ)
    (h₂ : (MonadicCore.ofMModality app D).toEvidencedFrame.Entails ψ e₂ χ) :
    (MonadicCore.ofMModality app D).toEvidencedFrame.Entails
      φ (IsMonadicCombinatoryAlgebra.compComb M app e₁ e₂ : Code) χ := by
  intro c
  rw [MonadicCore.ofMModality_app, MonadicCore.ofMModality_afterApp,
    IsMonadicCombinatoryAlgebra.app_compComb M app e₁ e₂ c]
  exact (h₁ c).trans ((D.mono (app e₁ c) h₂).trans (D.after_bind (app e₁ c) (app e₂) χ))

/-- Every `IsMonadicCombinatoryAlgebra` over a lawful `Monad M` equipped with an `MModality M Ω`
valued in a `CompleteHeytingPrealgebra Ω` induces a `IsPreorderEvidencedFrame` without any
countability restriction on `Code`. -/
instance MonadicCore.instIsPreorderEvidencedFrameOfMModality
    {Code : Type u} {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code)
    [IsMonadicCombinatoryAlgebra Code M app] (D : MModality M Ω) :
    (MonadicCore.ofMModality app D).toEvidencedFrame.IsPreorderEvidencedFrame where
  exists_id := by
    exact ⟨(IsMonadicCombinatoryAlgebra.idComb M app : Code),
      IsMonadicCombinatoryAlgebra.entails_idComb app D⟩
  exists_comp := by
    exact fun e₁ e₂ ↦ ⟨(IsMonadicCombinatoryAlgebra.compComb M app e₁ e₂ : Code),
      fun _ _ _ h₁ h₂ ↦ IsMonadicCombinatoryAlgebra.entails_compComb app D h₁ h₂⟩

/-- Every partial `IsMonadicCombinatoryAlgebra` over `PartialMonad M` equipped with an
`MModality M Ω` induces a `IsPreorderEvidencedFrame` via `MonadicCore.ofPartialMModality` without
any countability restriction on `Code`. -/
instance MonadicCore.instIsPreorderEvidencedFrameOfPartialMModality
    {Code : Type u} {M : Type u → Type v} [Monad M] [LawfulMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M (WithDiv Code))
    [IsMonadicCombinatoryAlgebra Code (PartialMonad M) app] (D : MModality M Ω) :
    (MonadicCore.ofPartialMModality app D).toEvidencedFrame.IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfMModality (M := PartialMonad M) app D.toPartialModality

/-- In the evidenced frame induced by an `IsCountableMonadicCombinatoryAlgebra` and a
`CountableMModality`, `idComb` witnesses reflexivity `φ -[idComb]-> φ`. -/
theorem IsCountableMonadicCombinatoryAlgebra.entails_idComb
    {Code : Type u} [Countable Code] {M : Type u → Type v} [CountableMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code)
    [IsCountableMonadicCombinatoryAlgebra Code M app] (D : CountableMModality M Ω)
    (φ : Code → Ω) :
    (MonadicCore.ofCountableMModality app D).toEvidencedFrame.Entails
      φ (IsCountableMonadicCombinatoryAlgebra.idComb M app : Code) φ := by
  intro c
  rw [MonadicCore.ofCountableMModality_app, MonadicCore.ofCountableMModality_afterApp,
    IsCountableMonadicCombinatoryAlgebra.app_idComb M app c]
  exact D.after_return φ c

/-- In the evidenced frame induced by an `IsCountableMonadicCombinatoryAlgebra` and a
`CountableMModality`, `compComb e₁ e₂` witnesses transitivity of evidenced entailments. -/
theorem IsCountableMonadicCombinatoryAlgebra.entails_compComb
    {Code : Type u} [Countable Code] {M : Type u → Type v} [CountableMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code)
    [IsCountableMonadicCombinatoryAlgebra Code M app] (D : CountableMModality M Ω)
    {e₁ e₂ : Code} {φ ψ χ : Code → Ω}
    (h₁ : (MonadicCore.ofCountableMModality app D).toEvidencedFrame.Entails φ e₁ ψ)
    (h₂ : (MonadicCore.ofCountableMModality app D).toEvidencedFrame.Entails ψ e₂ χ) :
    (MonadicCore.ofCountableMModality app D).toEvidencedFrame.Entails
      φ (IsCountableMonadicCombinatoryAlgebra.compComb M app e₁ e₂ : Code) χ := by
  intro c
  rw [MonadicCore.ofCountableMModality_app, MonadicCore.ofCountableMModality_afterApp,
    IsCountableMonadicCombinatoryAlgebra.app_compComb M app e₁ e₂ c]
  exact (h₁ c).trans ((D.mono (app e₁ c) h₂).trans (D.after_bind (app e₁ c) (app e₂) χ))

/-- Every `IsCountableMonadicCombinatoryAlgebra` equipped with a `CountableMModality` valued in a
`CompleteHeytingPrealgebra` induces a `IsPreorderEvidencedFrame`, and hence a preordered
realizability tripos on all fibers. -/
instance MonadicCore.instIsPreorderEvidencedFrameOfCountableMModality
    {Code : Type u} [Countable Code] {M : Type u → Type v} [CountableMonad M]
    {Ω : Type w} [CompleteHeytingPrealgebra Ω] (app : Code → Code → M Code)
    [IsCountableMonadicCombinatoryAlgebra Code M app] (D : CountableMModality M Ω) :
    (MonadicCore.ofCountableMModality app D).toEvidencedFrame.IsPreorderEvidencedFrame where
  exists_id := by
    exact ⟨(IsCountableMonadicCombinatoryAlgebra.idComb M app : Code),
      IsCountableMonadicCombinatoryAlgebra.entails_idComb app D⟩
  exists_comp := by
    exact fun e₁ e₂ ↦ ⟨(IsCountableMonadicCombinatoryAlgebra.compComb M app e₁ e₂ : Code),
      fun _ _ _ h₁ h₂ ↦ IsCountableMonadicCombinatoryAlgebra.entails_compComb app D h₁ h₂⟩

end InducedEvidencedFrameLaws

/-! ### 6. Measure-theoretic conventions and crisp indicators -/

/-- The `[0, 1]`-valued crisp indicator `1_P : X → unitInterval` of a subset `P : Set X`, taking
value `1` on `P` and `0` outside `P`. -/
noncomputable def crispIndicator {X : Type u} (P : Set X) : X → unitInterval :=
  P.indicator (fun _ ↦ 1)

/-- Unfolding equation for `crispIndicator` in terms of `Set.indicator`. -/
theorem crispIndicator_def {X : Type u} (P : Set X) :
    crispIndicator P = P.indicator (fun _ ↦ (1 : unitInterval)) :=
  rfl

@[simp, grind =]
theorem crispIndicator_of_mem {X : Type u} {P : Set X} {x : X} (hx : x ∈ P) :
    crispIndicator P x = 1 :=
  Set.indicator_of_mem hx _

@[simp, grind =]
theorem crispIndicator_of_notMem {X : Type u} {P : Set X} {x : X} (hx : x ∉ P) :
    crispIndicator P x = 0 :=
  Set.indicator_of_notMem hx _

/-- Coercing `crispIndicator P x` to `ℝ` yields the standard real indicator of `P`. -/
@[simp, norm_cast]
theorem coe_crispIndicator {X : Type u} (P : Set X) (x : X) :
    ((crispIndicator P x : unitInterval) : ℝ) = P.indicator (fun _ ↦ (1 : ℝ)) x := by
  by_cases hx : x ∈ P <;> simp [hx]

/-- Measurability of `crispIndicator P` when `P` is a measurable set. -/
theorem measurable_crispIndicator {X : Type u} [MeasurableSpace X] {P : Set X}
    (hP : MeasurableSet P) :
    Measurable (crispIndicator P) :=
  measurable_const.indicator hP

end Papers.arxiv_2605_07259

end

/-! ### 7. Concrete Turing-complete instantiation: Kleene's partial combinatory algebra -/

public section

namespace Papers.arxiv_2605_07259

universe u

private noncomputable def partToWithDiv {X : Type u} (p : Part X) : WithDiv X := by
  classical
  exact if h : p.Dom then .val (p.get h) else .bot

private theorem partToWithDiv_some {X : Type u} (x : X) :
    partToWithDiv (Part.some x) = .val x := by
  simp [partToWithDiv]

private theorem partToWithDiv_bind {X Y : Type u} (p : Part X) (f : X → Part Y) :
    partToWithDiv (p >>= f) =
      partialBind (M := Id) (partToWithDiv p) (fun x ↦ partToWithDiv (f x)) := by
  classical
  by_cases hp : p.Dom
  · obtain ⟨x, hx⟩ := Part.dom_iff_mem.mp hp
    have hpeq : p = Part.some x := Part.eq_some_iff.mpr hx
    have hpure : Part.some x = (pure x : Part X) := rfl
    rw [hpeq, partToWithDiv_some, hpure, pure_bind]
    rfl
  · have hpeq : p = Part.none := Part.eq_none_iff'.mpr hp
    have hnone : (Part.none >>= f : Part Y) = Part.none := Part.eq_none_iff'.mpr (by simp)
    have hbot : partToWithDiv (Part.none : Part X) = .bot := by simp [partToWithDiv]
    have hbotY : partToWithDiv (Part.none : Part Y) = .bot := by simp [partToWithDiv]
    rw [hpeq, hnone, hbot, hbotY]
    rfl

/-- Kleene partial recursive code application `{e}(n)` on `ℕ`, valued in the partiality monad
`PartialMonad Id ℕ = WithDiv ℕ`. -/
noncomputable def kleenePartialApp (e n : ℕ) : PartialMonad Id ℕ :=
  partToWithDiv ((Denumerable.ofNat Nat.Partrec.Code e).eval n)

/-- Kleene's first partial combinatory algebra `(ℕ, {·}(·))` forms a genuine, infinite,
Turing-complete `IsMonadicCombinatoryAlgebra` over `PartialMonad Id`. -/
instance instIsMonadicCombinatoryAlgebraKleene :
    IsMonadicCombinatoryAlgebra ℕ (PartialMonad Id) kleenePartialApp where
  exists_k := by
    let k₁ : ℕ → ℕ := fun a ↦ Encodable.encode (Nat.Partrec.Code.const a)
    have hk₁_comp : Computable k₁ :=
      (Primrec.encode.comp Nat.Partrec.Code.primrec_const).to_comp
    obtain ⟨ck, hck⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hk₁_comp)
    refine ⟨Encodable.encode ck, k₁, fun a ↦ ?_, fun a b ↦ ?_⟩
    · change partToWithDiv _ = WithDiv.val (k₁ a)
      have hcka : ck.eval a = Part.some (k₁ a) := by simp [hck]
      rw [Denumerable.ofNat_encode, hcka, partToWithDiv_some]
    · change partToWithDiv _ = WithDiv.val a
      rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_const, partToWithDiv_some]
  exists_s := by
    let sEval : ℕ → ℕ →. ℕ := fun p c ↦
      (Denumerable.ofNat Nat.Partrec.Code p.unpair.1).eval c >>= fun x ↦
        (Denumerable.ofNat Nat.Partrec.Code p.unpair.2).eval c >>= fun y ↦
          (Denumerable.ofNat Nat.Partrec.Code x).eval y
    have hOfNat : Computable (Denumerable.ofNat Nat.Partrec.Code) :=
      Computable.ofNat Nat.Partrec.Code
    have hsEval : Partrec₂ sEval := by
      have h1 : Partrec fun q : ℕ × ℕ ↦
          (Denumerable.ofNat Nat.Partrec.Code q.1.unpair.1).eval q.2 :=
        Nat.Partrec.Code.eval_part.comp
          (hOfNat.comp (Computable.fst.comp (Computable.unpair.comp Computable.fst)))
          Computable.snd
      have h2 : Partrec fun r : (ℕ × ℕ) × ℕ ↦
          (Denumerable.ofNat Nat.Partrec.Code r.1.1.unpair.2).eval r.1.2 :=
        Nat.Partrec.Code.eval_part.comp
          (hOfNat.comp
            (Computable.snd.comp (Computable.unpair.comp (Computable.fst.comp Computable.fst))))
          (Computable.snd.comp Computable.fst)
      have h3 : Partrec fun t : ((ℕ × ℕ) × ℕ) × ℕ ↦
          (Denumerable.ofNat Nat.Partrec.Code t.1.2).eval t.2 :=
        Nat.Partrec.Code.eval_part.comp
          (hOfNat.comp (Computable.snd.comp Computable.fst)) Computable.snd
      exact h1.bind (h2.bind h3.to₂).to₂
    obtain ⟨cs, hcs⟩ := Nat.Partrec.Code.exists_code.mp hsEval
    let s₂ : ℕ → ℕ → ℕ := fun a b ↦
      Encodable.encode (Nat.Partrec.Code.curry cs (Nat.pair a b))
    have hs₂_prim : Primrec₂ s₂ :=
      Primrec.encode.comp
        (Nat.Partrec.Code.primrec₂_curry.comp
          (_root_.Primrec.const cs) Primrec₂.natPair)
    obtain ⟨cs₁, hcs₁⟩ := Nat.Partrec.Code.exists_code.mp hs₂_prim.to_comp
    let s₁ : ℕ → ℕ := fun a ↦
      Encodable.encode (Nat.Partrec.Code.curry cs₁ a)
    have hs₁_prim : Primrec s₁ :=
      Primrec.encode.comp
        (Nat.Partrec.Code.primrec₂_curry.comp
          (_root_.Primrec.const cs₁) _root_.Primrec.id)
    obtain ⟨cs₀, hcs₀⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hs₁_prim.to_comp)
    refine ⟨Encodable.encode cs₀, s₁, s₂,
      fun a ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_⟩
    · change partToWithDiv _ = WithDiv.val (s₁ a)
      have hcs₀a : cs₀.eval a = Part.some (s₁ a) := by simp [hcs₀]
      rw [Denumerable.ofNat_encode, hcs₀a, partToWithDiv_some]
    · change partToWithDiv _ = WithDiv.val (s₂ a b)
      have hcs₁ab : cs₁.eval (Nat.pair a b) = Part.some (s₂ a b) := by simp [hcs₁]
      rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry, hcs₁ab, partToWithDiv_some]
    · change partToWithDiv ((Denumerable.ofNat Nat.Partrec.Code (s₂ a b)).eval c) =
        partialBind (M := Id) (kleenePartialApp a c)
          (fun x ↦ partialBind (M := Id) (kleenePartialApp b c) (fun y ↦ kleenePartialApp x y))
      have heval : (Denumerable.ofNat Nat.Partrec.Code (s₂ a b)).eval c =
          ((Denumerable.ofNat Nat.Partrec.Code a).eval c >>= fun x ↦
            (Denumerable.ofNat Nat.Partrec.Code b).eval c >>= fun y ↦
              (Denumerable.ofNat Nat.Partrec.Code x).eval y) := by
        dsimp only [s₂]
        rw [Denumerable.ofNat_encode, Nat.Partrec.Code.eval_curry]
        have hcs_app := congrFun hcs (Nat.pair (Nat.pair a b) c)
        simpa [sEval, Nat.unpair_pair, Part.map_id', Part.bind_eq_bind] using hcs_app
      rw [heval, partToWithDiv_bind]
      congr 1
      ext x
      exact partToWithDiv_bind _ _

/-- Deterministic partial-computation `M`-modality valued in the Gödel unit interval
`unitInterval`. -/
noncomputable def partialUnitIntervalModality : MModality (PartialMonad Id) unitInterval :=
  (MModality.idModality unitInterval).toPartialModality

/-- Deterministic partial-computation `M`-modality valued in Boolean truth values `Bool`. -/
noncomputable def partialBoolModality : MModality (PartialMonad Id) Bool :=
  (MModality.idModality Bool).toPartialModality

/-- Deterministic partial-computation `M`-modality valued in the non-antisymmetric complete
Heyting prealgebra `TaggedBool`. -/
noncomputable def partialTaggedBoolModality : MModality (PartialMonad Id) TaggedBool :=
  (MModality.idModality TaggedBool).toPartialModality

/-- Concrete quantitative `MonadicCore` on `ℕ` combining Kleene partial recursive application with
`MModality.idModality unitInterval` via `MonadicCore.ofPartialMModality`. -/
noncomputable def kleeneUnitIntervalCore :
    MonadicCore ℕ (PartialMonad Id ℕ) unitInterval :=
  MonadicCore.ofPartialMModality (M := Id) kleenePartialApp (MModality.idModality unitInterval)

/-- Canonical `IsPreorderEvidencedFrame` instance on `kleeneUnitIntervalCore.toEvidencedFrame`. -/
instance instIsPreorderEvidencedFrameKleeneUnitIntervalCore :
    kleeneUnitIntervalCore.toEvidencedFrame.IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfPartialMModality (M := Id)
    kleenePartialApp (MModality.idModality unitInterval)

/-- Concrete non-vacuity witness for `kleeneUnitIntervalCore`: the Kleene identity combinator
witnesses `φ -[idComb]-> φ` for every quantitative predicate `φ : ℕ → unitInterval`. -/
theorem entails_kleeneUnitIntervalCore_id (φ : ℕ → unitInterval) :
    kleeneUnitIntervalCore.toEvidencedFrame.Entails
      φ (IsMonadicCombinatoryAlgebra.idComb (PartialMonad Id) kleenePartialApp : ℕ) φ :=
  IsMonadicCombinatoryAlgebra.entails_idComb (M := PartialMonad Id)
    kleenePartialApp partialUnitIntervalModality φ

/-- Concrete Boolean `MonadicCore` on `ℕ` combining Kleene partial recursive application with
`MModality.idModality Bool` via `MonadicCore.ofPartialMModality`. -/
noncomputable def kleeneBoolCore :
    MonadicCore ℕ (PartialMonad Id ℕ) Bool :=
  MonadicCore.ofPartialMModality (M := Id) kleenePartialApp (MModality.idModality Bool)

/-- Canonical `IsPreorderEvidencedFrame` instance on `kleeneBoolCore.toEvidencedFrame`. -/
instance instIsPreorderEvidencedFrameKleeneBoolCore :
    kleeneBoolCore.toEvidencedFrame.IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfPartialMModality (M := Id)
    kleenePartialApp (MModality.idModality Bool)

/-- Concrete `MonadicCore` on `ℕ` valued in the non-antisymmetric complete Heyting prealgebra
`TaggedBool`, witnessing that the monadic-core-to-evidenced-frame pipeline requires no
antisymmetry on `Ω`. -/
noncomputable def kleeneTaggedBoolCore :
    MonadicCore ℕ (PartialMonad Id ℕ) TaggedBool :=
  MonadicCore.ofPartialMModality (M := Id) kleenePartialApp (MModality.idModality TaggedBool)

/-- Canonical `IsPreorderEvidencedFrame` instance on `kleeneTaggedBoolCore.toEvidencedFrame`. -/
instance instIsPreorderEvidencedFrameKleeneTaggedBoolCore :
    kleeneTaggedBoolCore.toEvidencedFrame.IsPreorderEvidencedFrame :=
  MonadicCore.instIsPreorderEvidencedFrameOfPartialMModality (M := Id)
    kleenePartialApp (MModality.idModality TaggedBool)

end Papers.arxiv_2605_07259

end
