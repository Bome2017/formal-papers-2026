module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Duo Xu, Faramarz Fekri,
   "Goal-Oriented Logic-based Semantic Communication for Neuro-Symbolic Reasoning with
   Applications onto Autonomous Driving", arXiv:2608.00878 (v1),
   https://arxiv.org/abs/2608.00878. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.ModelTheory.Basic
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Order.Closure

/-!
# Collaborative Deductive Closure, Relational FOL Language, and Q-Sentences
This module formalizes the collaborative perception pipeline and First-Order Logic (FOL) semantic
representation from Sections II and III of Saz, Xu, and Fekri (arXiv:2608.00878v1).
## Source correspondence
- , ,
  : `IsFeasibleUplinkSelection`, `rsuAggregatedEvidence`,
  `rsuDeductiveClosure`, `IsFeasibleDownlinkSelection`, `localDeductiveClosure`,
  `localDeductiveClosure_subset_of_downlink`, `localDeductiveClosure_eq_rsuDeductiveClosure`.
- , : `folLanguage`,
  `isRelational_folLanguage`, `mkFolStructure`, `pedestrianStopRuleSentence`,
  `realize_pedestrianStopRuleSentence`, `folSemanticClosure`, `mem_folSemanticClosure_iff`,
  `pedestrianStopRuleSentence_mem_rsuDeductiveClosure`, `PredicateSlot`, `predicateSlotEquiv`,
  `card_predicateSlot`, `PredicateSlot.toFormula`, `PredicateSlot.toFormula_injective`.
- , : `QConfig`, `card_qConfig`,
  `card_qConfig_explicit`, `slotLiteralFormula`, `qSentenceFormula`,
  `realize_qSentenceFormula_iff`, `instantiatedQConfig`, `canonicalTwoEntityStructure`,
  `realize_qSentenceFormula_canonicalTwoEntityStructure`, `exampleVehicleApproachConfig`.
- , , :
  `existsUnique_realize_qSentenceFormula`, `exists_realize_qSentenceFormula`,
  `qSentenceTotalDisjunction`, `realize_qSentenceTotalDisjunction`,
  `not_realize_qSentenceFormula_and_of_ne`, `realize_qSentenceFormula_inf_iff_bot_of_ne`.
- , : `qSentenceEntails`, `observationCube`,
  `observationCube_top`, `observationCube_inf`, `dnfOverQSentences`, `IsSlotDetermined`,
  `SlotFormula`, `isSlotDetermined_slotFormula`, `realize_iff_realize_dnfOverQSentences`,
  `realize_iff_instantiatedQConfig_mem_observationCube`.
- , : `StateDescription`,
  `card_stateDescription`, `RealizesStateDescription`, `instantiatedStateDescription`,
  `existsUnique_realizesStateDescription`, `qSentenceCount`, `sum_qSentenceCount`.
- : `fixedSlotsFormula`, `mem_observationCube_fixedSlotsFormula`,
  `card_observationCube_fixedSlots`, `card_observationCube_singleSlot`,
  `card_observationCube_slotLiteralFormula`, `card_observationCube_univ`.
- , , ,
  , : `activeQSupport`,
  `RealizesConstituentGeneralization`, `realizesConstituentGeneralization_iff_eq_activeQSupport`,
  `not_realizesConstituentGeneralization_and_of_ne`,
  `existsUnique_realizesConstituentGeneralization`, `forallFormulaSentence`,
  `realize_forallFormulaSentence`, `existsFormulaSentence`, `realize_existsFormulaSentence`,
  `qSentenceExistsSentence`, `realize_qSentenceExistsSentence`,
  `constituentGeneralizationSentence`, `realize_constituentGeneralizationSentence`,
  `forall_realize_iff_exists_constituentGeneralization`,
  `exists_realize_iff_exists_constituentGeneralization`,
  `SlotFormula.realize_forallFormulaSentence_iff_iSup_constituent`,
  `SlotFormula.realize_existsFormulaSentence_iff_iSup_constituent`, `forbiddenSet`,
  `mem_forbiddenSet`, `SlotFormula.realize_forallFormulaSentence_iff_disjoint_forbiddenSet`,
  `forbiddenSet_not_fixedSlotsFormula`, `card_forbiddenSet_not_fixedSlotsFormula`.
- , , ,
  : `cubeLogicalProb`, `formulaLogicalProb`, `condLogicalProb`,
  `degreeOfConfirmation`, `degreeOfConfirmation_univ`, `degreeOfConfirmation_self`,
  `degreeOfConfirmation_nonneg`, `degreeOfConfirmation_le_one`, `formulaDegreeOfConfirmation`,
  `formulaDegreeOfConfirmation_eq_degreeOfConfirmation`, `formulaDegreeOfConfirmation_top`.
-/

@[expose] public section

namespace Papers.arxiv_2608_00878
open FirstOrder FirstOrder.Language
open scoped BigOperators Matrix
universe u w

/-! ### Section II: Collaborative Perception and Deductive Closure -/

/-- Feasibility of an uplink evidence subset `eHat` selected from `e` under `len` and `budget`. -/
def IsFeasibleUplinkSelection {α : Type*} (len : Finset α → ℝ) (budget : ℝ)
    (e eHat : Finset α) : Prop := eHat ⊆ e ∧ len eHat ≤ budget
/-- Characterization of feasible uplink evidence selection by inclusion and budget bound. -/
@[simp] theorem isFeasibleUplinkSelection_iff {α : Type*} (len : Finset α → ℝ) (budget : ℝ)
    (e eHat : Finset α) :
    IsFeasibleUplinkSelection len budget e eHat ↔ eHat ⊆ e ∧ len eHat ≤ budget := Iff.rfl
/-- The empty evidence subset is a feasible uplink selection whenever `len ∅ ≤ budget`. -/
theorem isFeasibleUplinkSelection_empty {α : Type*} (len : Finset α → ℝ) (budget : ℝ)
    (e : Finset α) (h : len ∅ ≤ budget) : IsFeasibleUplinkSelection len budget e ∅ :=
  ⟨Finset.empty_subset e, h⟩
/-- A feasible uplink selection is a subset of the local vehicle evidence set. -/
theorem IsFeasibleUplinkSelection.subset {α : Type*} {len : Finset α → ℝ} {budget : ℝ}
    {e eHat : Finset α} (h : IsFeasibleUplinkSelection len budget e eHat) : eHat ⊆ e := h.1
/-- A feasible uplink selection obeys the uplink message-length budget. -/
theorem IsFeasibleUplinkSelection.len_le {α : Type*} {len : Finset α → ℝ} {budget : ℝ}
    {e eHat : Finset α} (h : IsFeasibleUplinkSelection len budget e eHat) : len eHat ≤ budget := h.2
/-- Aggregated uplink evidence $e_{\mathrm{R}} = \bigcup_{n \in \mathcal{N}} \hat{e}_n$ at RSU. -/
def rsuAggregatedEvidence {ι α : Type*} [DecidableEq α] (N : Finset ι)
    (eHat : ι → Finset α) : Finset α := N.biUnion eHat
/-- Membership in the RSU aggregated evidence `rsuAggregatedEvidence N eHat`. -/
@[simp] theorem mem_rsuAggregatedEvidence {ι α : Type*} [DecidableEq α] {N : Finset ι}
    {eHat : ι → Finset α} {x : α} :
    x ∈ rsuAggregatedEvidence N eHat ↔ ∃ n ∈ N, x ∈ eHat n := Finset.mem_biUnion
/-- Monotonicity of RSU evidence aggregation under vehicle-wise subset selection. -/
theorem rsuAggregatedEvidence_subset {ι α : Type*} [DecidableEq α] {N : Finset ι}
    {eHat e : ι → Finset α} (h : ∀ n ∈ N, eHat n ⊆ e n) :
    rsuAggregatedEvidence N eHat ⊆ rsuAggregatedEvidence N e := Finset.biUnion_mono h
/-- Under feasible uplink selection at each vehicle, RSU evidence is a subset of full union. -/
theorem rsuAggregatedEvidence_subset_of_feasible {ι α : Type*} [DecidableEq α]
    {len : ι → Finset α → ℝ} {budget : ι → ℝ} {N : Finset ι} {e eHat : ι → Finset α}
    (h : ∀ n ∈ N, IsFeasibleUplinkSelection (len n) (budget n) (e n) (eHat n)) :
    rsuAggregatedEvidence N eHat ⊆ rsuAggregatedEvidence N e :=
  rsuAggregatedEvidence_subset (fun n hn ↦ (h n hn).subset)
/-- RSU deductive closure $d_{\mathrm{R}} = \mathrm{Cn}(e_{\mathrm{R}} \cup R)$. -/
def rsuDeductiveClosure {α : Type*} (Cn : ClosureOperator (Set α)) (rules eR : Set α) : Set α :=
  Cn (eR ∪ rules)
/-- Local vehicle deductive closure $d_{\mathrm{L}} = \mathrm{Cn}(y_n \cup \hat{d}_n \cup R)$. -/
def localDeductiveClosure {α : Type*} (Cn : ClosureOperator (Set α))
    (rules y dHat : Set α) : Set α := Cn (y ∪ dHat ∪ rules)
/-- Feasibility of a downlink deduction subset `dHat` selected from RSU closure `dR`. -/
def IsFeasibleDownlinkSelection {α : Type*} (len : Finset α → ℝ) (budget : ℝ)
    (dR : Set α) (dHat : Finset α) : Prop := (dHat : Set α) ⊆ dR ∧ len dHat ≤ budget
/-- Characterization of feasible downlink deduction selection. -/
@[simp] theorem isFeasibleDownlinkSelection_iff {α : Type*} (len : Finset α → ℝ) (budget : ℝ)
    (dR : Set α) (dHat : Finset α) :
    IsFeasibleDownlinkSelection len budget dR dHat ↔ (dHat : Set α) ⊆ dR ∧ len dHat ≤ budget :=
  Iff.rfl
/-- Monotonicity of the RSU deductive closure with respect to the aggregated evidence set. -/
theorem rsuDeductiveClosure_mono {α : Type*} (Cn : ClosureOperator (Set α)) (rules : Set α)
    {eR₁ eR₂ : Set α} (h : eR₁ ⊆ eR₂) :
    rsuDeductiveClosure Cn rules eR₁ ⊆ rsuDeductiveClosure Cn rules eR₂ :=
  Cn.monotone (Set.union_subset_union_left rules h)
/-- Extensivity of the RSU deductive closure with respect to aggregated evidence. -/
theorem subset_rsuDeductiveClosure_left {α : Type*} (Cn : ClosureOperator (Set α))
    (rules eR : Set α) : eR ⊆ rsuDeductiveClosure Cn rules eR :=
  Set.subset_union_left.trans (Cn.le_closure (eR ∪ rules))
/-- Extensivity of the RSU deductive closure with respect to the traffic-rule set. -/
theorem subset_rsuDeductiveClosure_right {α : Type*} (Cn : ClosureOperator (Set α))
    (rules eR : Set α) : rules ⊆ rsuDeductiveClosure Cn rules eR :=
  Set.subset_union_right.trans (Cn.le_closure (eR ∪ rules))
/-- Idempotence absorption for downlink deductions when `y ⊆ eR` and `dHat ⊆ dR`. -/
theorem localDeductiveClosure_subset_of_downlink {α : Type*} (Cn : ClosureOperator (Set α))
    (rules y dHat eR : Set α) (hy : y ⊆ eR) (hd : dHat ⊆ rsuDeductiveClosure Cn rules eR) :
    localDeductiveClosure Cn rules y dHat ⊆ rsuDeductiveClosure Cn rules eR := by
  unfold localDeductiveClosure rsuDeductiveClosure at *; rw [← Cn.le_closure_iff]
  refine Set.union_subset (Set.union_subset ?_ hd) (subset_rsuDeductiveClosure_right Cn rules eR)
  exact hy.trans (subset_rsuDeductiveClosure_left Cn rules eR)
/-- Fusing full evidence `eR` with any subset `dHat` of RSU deductions recovers the RSU closure. -/
theorem localDeductiveClosure_eq_rsuDeductiveClosure {α : Type*} (Cn : ClosureOperator (Set α))
    (rules dHat eR : Set α) (hd : dHat ⊆ rsuDeductiveClosure Cn rules eR) :
    localDeductiveClosure Cn rules eR dHat = rsuDeductiveClosure Cn rules eR := by
  refine Set.Subset.antisymm
    (localDeductiveClosure_subset_of_downlink Cn rules eR dHat eR Set.Subset.rfl hd) ?_
  exact Cn.monotone (Set.union_subset
    (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right)

/-! ### Section III: Function-Free Relational FOL Language and Traffic Rules -/

/-- Function-free relational FOL language $\mathcal{L}$ with monadic `P₁` and dyadic `P₂`. -/
def folLanguage (P₁ P₂ : Type u) : FirstOrder.Language.{0, u} where
  Functions := fun _ ↦ Empty
  Relations | 1 => P₁ | 2 => P₂ | _ => PEmpty
/-- The FOL language `folLanguage P₁ P₂` is purely relational (function-free). -/
instance isRelational_folLanguage (P₁ P₂ : Type u) : (folLanguage P₁ P₂).IsRelational :=
  fun _ ↦ by dsimp [folLanguage]; infer_instance
/-- First-order structure for `folLanguage P₁ P₂` on `M` from `unary` and `binary` predicates. -/
@[instance_reducible]
def mkFolStructure {P₁ P₂ : Type u} {M : Type w}
    (unary : P₁ → M → Prop) (binary : P₂ → M → M → Prop) : (folLanguage P₁ P₂).Structure M where
  funMap := fun f ↦ f.elim
  RelMap := fun {n} ↦ match n with
    | 1 => fun p xs ↦ unary p (xs 0)
    | 2 => fun r xs ↦ binary r (xs 0) (xs 1)
    | 0 => fun r ↦ r.elim
    | _ + 3 => fun r ↦ r.elim
/-- Interpretation of a monadic relation symbol in `mkFolStructure`. -/
@[simp] theorem relMap_mkFolStructure_one {P₁ P₂ : Type u} {M : Type w}
    (unary : P₁ → M → Prop) (binary : P₂ → M → M → Prop) (p : P₁) (xs : Fin 1 → M) :
    @Structure.RelMap (folLanguage P₁ P₂) M (mkFolStructure unary binary) 1 p xs =
      unary p (xs 0) := rfl
/-- Interpretation of a dyadic relation symbol in `mkFolStructure`. -/
@[simp] theorem relMap_mkFolStructure_two {P₁ P₂ : Type u} {M : Type w}
    (unary : P₁ → M → Prop) (binary : P₂ → M → M → Prop) (r : P₂) (xs : Fin 2 → M) :
    @Structure.RelMap (folLanguage P₁ P₂) M (mkFolStructure unary binary) 2 r xs =
      binary r (xs 0) (xs 1) := rfl
/-- Pedestrian-intersection stopping traffic rule sentence in `folLanguage P₁ P₂`. -/
def pedestrianStopRuleSentence {P₁ P₂ : Type u}
    (isVehicle isPedestrian stop : P₁) (inIntersection : P₂) : (folLanguage P₁ P₂).Sentence :=
  BoundedFormula.all <| (Relations.boundedFormula₁ (L := folLanguage P₁ P₂) isVehicle
        (Term.var (Sum.inr (0 : Fin 1))) ⊓ BoundedFormula.ex
        (Relations.boundedFormula₁ (L := folLanguage P₁ P₂) isPedestrian
          (Term.var (Sum.inr (1 : Fin 2))) ⊓
        Relations.boundedFormula₂ (L := folLanguage P₁ P₂) inIntersection
          (Term.var (Sum.inr (0 : Fin 2))) (Term.var (Sum.inr (1 : Fin 2))))).imp
      (Relations.boundedFormula₁ (L := folLanguage P₁ P₂) stop (Term.var (Sum.inr (0 : Fin 1))))
/-- Semantic realization of `pedestrianStopRuleSentence` in any structure `M`. -/
theorem realize_pedestrianStopRuleSentence {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (isVehicle isPedestrian stop : P₁) (inIntersection : P₂) :
    M ⊨ pedestrianStopRuleSentence isVehicle isPedestrian stop inIntersection ↔ ∀ x₁ : M,
        Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) isVehicle ![x₁] ∧ (∃ x₂ : M,
            Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) isPedestrian ![x₂] ∧
              Structure.RelMap (L := folLanguage P₁ P₂) (n := 2) inIntersection ![x₁, x₂]) →
          Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) stop ![x₁] := by
  simp only [pedestrianStopRuleSentence, Sentence.Realize, Formula.Realize,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex]
  refine forall_congr' (fun x₁ ↦ imp_congr
    (and_congr (BoundedFormula.realize_rel₁ (L := folLanguage P₁ P₂))
      (exists_congr (fun x₂ ↦ and_congr (BoundedFormula.realize_rel₁ (L := folLanguage P₁ P₂))
        (BoundedFormula.realize_rel₂ (L := folLanguage P₁ P₂)))))
    (BoundedFormula.realize_rel₁ (L := folLanguage P₁ P₂)))
/-- Semantic realization of `pedestrianStopRuleSentence` in `mkFolStructure unary binary`. -/
theorem realize_pedestrianStopRuleSentence_mkFolStructure {P₁ P₂ : Type u} {M : Type w}
    (unary : P₁ → M → Prop) (binary : P₂ → M → M → Prop)
    (isVehicle isPedestrian stop : P₁) (inIntersection : P₂) :
    @Sentence.Realize (folLanguage P₁ P₂) M (mkFolStructure unary binary)
      (pedestrianStopRuleSentence isVehicle isPedestrian stop inIntersection) ↔ ∀ x₁ : M,
        unary isVehicle x₁ ∧ (∃ x₂ : M, unary isPedestrian x₂ ∧ binary inIntersection x₁ x₂) →
          unary stop x₁ := by
  let _ : (folLanguage P₁ P₂).Structure M := mkFolStructure unary binary
  simpa using realize_pedestrianStopRuleSentence (M := M) isVehicle isPedestrian stop inIntersection
/-- Concrete soundness check: a structure satisfying `pedestrianStopRuleSentence` forces any
vehicle sharing an intersection with a pedestrian to stop. -/
theorem stop_of_realize_pedestrianStopRuleSentence {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] {isVehicle isPedestrian stop : P₁} {inIntersection : P₂}
    (hrule : M ⊨ pedestrianStopRuleSentence isVehicle isPedestrian stop inIntersection)
    {v p : M} (hv : Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) isVehicle ![v])
    (hp : Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) isPedestrian ![p])
    (hinter : Structure.RelMap (L := folLanguage P₁ P₂) (n := 2) inIntersection ![v, p]) :
    Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) stop ![v] :=
  (realize_pedestrianStopRuleSentence isVehicle isPedestrian stop inIntersection).1 hrule v
    ⟨hv, p, hp, hinter⟩
/-- Semantic consequence closure operator $\mathrm{Cn}(\Gamma)$ for `folLanguage P₁ P₂`. -/
def folSemanticClosure (P₁ P₂ : Type u) : ClosureOperator (Set (folLanguage P₁ P₂).Sentence) :=
  ClosureOperator.mk'
    (fun Γ ↦ {φ | ∀ (M : Type u) [(folLanguage P₁ P₂).Structure M], (∀ ψ ∈ Γ, M ⊨ ψ) → M ⊨ φ})
    (fun _ _ hsub _ hφ M _ hM ↦ hφ M (fun ψ hψ ↦ hM ψ (hsub hψ)))
    (fun _ _ hφ _ _ hM ↦ hM _ hφ)
    (fun _ _ hφ M _ hM ↦ hφ M (fun _ hψ ↦ hψ M hM))
/-- Membership in `folSemanticClosure P₁ P₂ Γ` is semantic entailment across `Type u` models. -/
@[simp] theorem mem_folSemanticClosure_iff {P₁ P₂ : Type u}
    {Γ : Set (folLanguage P₁ P₂).Sentence} {φ : (folLanguage P₁ P₂).Sentence} :
    φ ∈ folSemanticClosure P₁ P₂ Γ ↔
      ∀ (M : Type u) [(folLanguage P₁ P₂).Structure M], (∀ ψ ∈ Γ, M ⊨ ψ) → M ⊨ φ :=
  Iff.rfl
/-- If `pedestrianStopRuleSentence` is in `rules`, it belongs to the RSU deductive closure. -/
theorem pedestrianStopRuleSentence_mem_rsuDeductiveClosure {P₁ P₂ : Type u}
    {isVehicle isPedestrian stop : P₁} {inIntersection : P₂}
    {rules eR : Set (folLanguage P₁ P₂).Sentence}
    (hr : pedestrianStopRuleSentence isVehicle isPedestrian stop inIntersection ∈ rules) :
    pedestrianStopRuleSentence isVehicle isPedestrian stop inIntersection ∈
      rsuDeductiveClosure (folSemanticClosure P₁ P₂) rules eR :=
  subset_rsuDeductiveClosure_right (folSemanticClosure P₁ P₂) rules eR hr

/-! ### Section III-A: Predicate Slots and Q-Sentences -/

/-- The two-variable predicate slots $\mathcal{A}(x_1, x_2)$ over `P₁` and `P₂`. -/
inductive PredicateSlot (P₁ P₂ : Type u)
  /-- Monadic predicate $P(x_1)$ applied to the first variable $x_1$. -/
  | monadicFirst (p : P₁)
  /-- Monadic predicate $P(x_2)$ applied to the second variable $x_2$. -/
  | monadicSecond (p : P₁)
  /-- Dyadic predicate $R(x_1, x_2)$ applied in forward order $(x_1, x_2)$. -/
  | dyadicForward (r : P₂)
  /-- Dyadic predicate $R(x_2, x_1)$ applied in reverse order $(x_2, x_1)$. -/
  | dyadicReverse (r : P₂)
  deriving DecidableEq
/-- Canonical equivalence between `PredicateSlot P₁ P₂` and `(P₁ ⊕ P₁) ⊕ (P₂ ⊕ P₂)`. -/
def predicateSlotEquiv (P₁ P₂ : Type u) : PredicateSlot P₁ P₂ ≃ (P₁ ⊕ P₁) ⊕ (P₂ ⊕ P₂) where
  toFun
    | .monadicFirst p => .inl (.inl p)
    | .monadicSecond p => .inl (.inr p)
    | .dyadicForward r => .inr (.inl r)
    | .dyadicReverse r => .inr (.inr r)
  invFun
    | .inl (.inl p) => .monadicFirst p
    | .inl (.inr p) => .monadicSecond p
    | .inr (.inl r) => .dyadicForward r
    | .inr (.inr r) => .dyadicReverse r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (p | p) | (r | r) <;> rfl
/-- Finite-type instance on `PredicateSlot P₁ P₂` induced by `predicateSlotEquiv`. -/
instance instFintypePredicateSlot (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    Fintype (PredicateSlot P₁ P₂) :=
  Fintype.ofEquiv ((P₁ ⊕ P₁) ⊕ (P₂ ⊕ P₂)) (predicateSlotEquiv P₁ P₂).symm
/-- Number of predicate slots $T = 2|\mathcal{P}_1| + 2|\mathcal{P}_2|$. -/
theorem card_predicateSlot (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    Fintype.card (PredicateSlot P₁ P₂) = 2 * Fintype.card P₁ + 2 * Fintype.card P₂ := by
  rw [Fintype.card_congr (predicateSlotEquiv P₁ P₂)]; simp only [Fintype.card_sum, two_mul]
/-- Atomic two-variable FOL formula corresponding to a predicate slot in $\mathcal{A}(x_1, x_2)$. -/
def PredicateSlot.toFormula {P₁ P₂ : Type u} :
    PredicateSlot P₁ P₂ → (folLanguage P₁ P₂).Formula (Fin 2)
  | .monadicFirst p => Relations.formula₁ (L := folLanguage P₁ P₂) p (Term.var (0 : Fin 2))
  | .monadicSecond p => Relations.formula₁ (L := folLanguage P₁ P₂) p (Term.var (1 : Fin 2))
  | .dyadicForward r =>
      Relations.formula₂ (L := folLanguage P₁ P₂) r (Term.var (0 : Fin 2)) (Term.var (1 : Fin 2))
  | .dyadicReverse r =>
      Relations.formula₂ (L := folLanguage P₁ P₂) r (Term.var (1 : Fin 2)) (Term.var (0 : Fin 2))
/-- Realization of a `monadicFirst` slot formula $P(x_1)$ under valuation `v : Fin 2 → M`. -/
@[simp] theorem realize_toFormula_monadicFirst {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (p : P₁) (v : Fin 2 → M) :
    (PredicateSlot.monadicFirst (P₂ := P₂) p).toFormula.Realize v ↔
      Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) p ![v 0] :=
  Formula.realize_rel₁ (L := folLanguage P₁ P₂) (R := p) (t := Term.var 0)
/-- Realization of a `monadicSecond` slot formula $P(x_2)$ under valuation `v : Fin 2 → M`. -/
@[simp] theorem realize_toFormula_monadicSecond {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (p : P₁) (v : Fin 2 → M) :
    (PredicateSlot.monadicSecond (P₂ := P₂) p).toFormula.Realize v ↔
      Structure.RelMap (L := folLanguage P₁ P₂) (n := 1) p ![v 1] :=
  Formula.realize_rel₁ (L := folLanguage P₁ P₂) (R := p) (t := Term.var 1)
/-- Realization of a `dyadicForward` slot formula $R(x_1, x_2)$ under valuation `v : Fin 2 → M`. -/
@[simp] theorem realize_toFormula_dyadicForward {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (r : P₂) (v : Fin 2 → M) :
    (PredicateSlot.dyadicForward (P₁ := P₁) r).toFormula.Realize v ↔
      Structure.RelMap (L := folLanguage P₁ P₂) (n := 2) r ![v 0, v 1] :=
  Formula.realize_rel₂ (L := folLanguage P₁ P₂) (R := r) (t₁ := Term.var 0) (t₂ := Term.var 1)
/-- Realization of a `dyadicReverse` slot formula $R(x_2, x_1)$ under valuation `v : Fin 2 → M`. -/
@[simp] theorem realize_toFormula_dyadicReverse {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (r : P₂) (v : Fin 2 → M) :
    (PredicateSlot.dyadicReverse (P₁ := P₁) r).toFormula.Realize v ↔
      Structure.RelMap (L := folLanguage P₁ P₂) (n := 2) r ![v 1, v 0] :=
  Formula.realize_rel₂ (L := folLanguage P₁ P₂) (R := r) (t₁ := Term.var 1) (t₂ := Term.var 0)
/-- Distinct predicate slots map to distinct two-variable atomic FOL formulas. -/
theorem PredicateSlot.toFormula_injective {P₁ P₂ : Type u} :
    Function.Injective (PredicateSlot.toFormula (P₁ := P₁) (P₂ := P₂)) := by
  intro A₁ A₂ h
  let S : (folLanguage P₁ P₂).Structure (Fin 2) := mkFolStructure
    (fun p x ↦ (x = 0 ∧ A₁ = .monadicFirst p) ∨ (x = 1 ∧ A₁ = .monadicSecond p)) (fun r x y ↦
      (x = 0 ∧ y = 1 ∧ A₁ = .dyadicForward r) ∨ (x = 1 ∧ y = 0 ∧ A₁ = .dyadicReverse r))
  have hiff : ∀ A : PredicateSlot P₁ P₂,
      A.toFormula.Realize (![0, 1] : Fin 2 → Fin 2) ↔ A₁ = A := fun A ↦ by
    cases A <;> simp [S, Fin.ext_iff]
  exact (hiff A₂).1 (h ▸ (hiff A₁).2 rfl)
/-- Binary truth assignment $\boldsymbol{\delta} \in \{0, 1\}^T$ indexing a Q-sentence. -/
abbrev QConfig (P₁ P₂ : Type u) := PredicateSlot P₁ P₂ → Bool
/-- Finite-type instance on `QConfig P₁ P₂`. -/
noncomputable instance instFintypeQConfig (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    Fintype (QConfig P₁ P₂) :=
  let _ := Classical.decEq (PredicateSlot P₁ P₂)
  Pi.instFintype
/-- The number of Q-sentence configurations is $K = |\mathcal{Q}| = 2^T$. -/
theorem card_qConfig (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    Fintype.card (QConfig P₁ P₂) = 2 ^ Fintype.card (PredicateSlot P₁ P₂) := by simp
/-- Explicit cardinality $K = 2^{2|\mathcal{P}_1| + 2|\mathcal{P}_2|}$ of Q-sentences. -/
theorem card_qConfig_explicit (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    Fintype.card (QConfig P₁ P₂) = 2 ^ (2 * Fintype.card P₁ + 2 * Fintype.card P₂) := by
  rw [card_qConfig, card_predicateSlot]
/-- Signed literal $A_t^{\delta_{i, t}}$ associated with predicate slot `A` and truth value `b`. -/
def slotLiteralFormula {P₁ P₂ : Type u} (A : PredicateSlot P₁ P₂) (b : Bool) :
    (folLanguage P₁ P₂).Formula (Fin 2) := if b then A.toFormula else A.toFormula.not
/-- Semantic realization of a signed predicate-slot literal $A^{\delta}$. -/
@[simp] theorem realize_slotLiteralFormula {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (A : PredicateSlot P₁ P₂) (b : Bool) (v : Fin 2 → M) :
    (slotLiteralFormula A b).Realize v ↔ (A.toFormula.Realize v ↔ b = true) := by
  cases b <;> simp [slotLiteralFormula]
/-- Q-sentence formula $Q_{\delta}(x_1, x_2) := \bigwedge_{t=1}^T A_t^{\delta_t}$. -/
noncomputable def qSentenceFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (δ : QConfig P₁ P₂) : (folLanguage P₁ P₂).Formula (Fin 2) :=
  Formula.iInf (fun A : PredicateSlot P₁ P₂ ↦ slotLiteralFormula A (δ A))
/-- Semantic characterization of a Q-sentence formula $Q_{\boldsymbol{\delta}}(v_1, v_2)$. -/
@[simp] theorem realize_qSentenceFormula_iff {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂] {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (δ : QConfig P₁ P₂) (v : Fin 2 → M) :
    (qSentenceFormula δ).Realize v ↔
      ∀ A : PredicateSlot P₁ P₂, (A.toFormula.Realize v ↔ δ A = true) := by simp [qSentenceFormula]
/-- The unique Q-sentence configuration instantiated by an entity pair `v : Fin 2 → M`. -/
noncomputable def instantiatedQConfig {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M) : QConfig P₁ P₂ :=
  fun A ↦ @decide (A.toFormula.Realize v) (Classical.propDecidable _)
/-- Evaluation of `instantiatedQConfig v` on a predicate slot `A`. -/
@[simp] theorem instantiatedQConfig_eq_true_iff {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M) (A : PredicateSlot P₁ P₂) :
    instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v A = true ↔ A.toFormula.Realize v := by
  simp [instantiatedQConfig]
/-- A Q-sentence $Q_{\boldsymbol{\delta}}$ holds at `v` iff `δ = instantiatedQConfig v`. -/
theorem realize_qSentenceFormula_iff_eq_instantiatedQConfig {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M]
    (δ : QConfig P₁ P₂) (v : Fin 2 → M) :
    (qSentenceFormula δ).Realize v ↔ δ = instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v := by
  rw [realize_qSentenceFormula_iff, funext_iff]
  refine forall_congr' (fun A ↦ ?_)
  rw [← instantiatedQConfig_eq_true_iff (P₁ := P₁) (P₂ := P₂) v A, ← Bool.eq_iff_iff, eq_comm]
/-- Any entity pair `v : Fin 2 → M` realizes its own instantiated Q-sentence. -/
theorem realize_qSentenceFormula_instantiatedQConfig {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M) :
    (qSentenceFormula (instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v)).Realize v :=
  (realize_qSentenceFormula_iff_eq_instantiatedQConfig _ _).2 rfl
/-- Canonical two-entity structure on `Fin 2` realizing `δ` on the ordered pair `![0, 1]`. -/
@[instance_reducible]
def canonicalTwoEntityStructure {P₁ P₂ : Type u} (δ : QConfig P₁ P₂) :
    (folLanguage P₁ P₂).Structure (Fin 2) :=
  mkFolStructure
    (fun p x ↦ if x = 0 then δ (.monadicFirst p) = true else δ (.monadicSecond p) = true)
    (fun r x y ↦ if x = 0 ∧ y = 1 then δ (.dyadicForward r) = true
      else if x = 1 ∧ y = 0 then δ (.dyadicReverse r) = true else False)
/-- In `canonicalTwoEntityStructure δ`, the ordered pair `![0, 1]` instantiates `δ` exactly. -/
@[simp] theorem instantiatedQConfig_canonicalTwoEntityStructure {P₁ P₂ : Type u}
    (δ : QConfig P₁ P₂) :
    @instantiatedQConfig P₁ P₂ (Fin 2) (canonicalTwoEntityStructure δ) ![0, 1] = δ := by
  let _ : (folLanguage P₁ P₂).Structure (Fin 2) := canonicalTwoEntityStructure δ
  ext A; rw [Bool.eq_iff_iff, instantiatedQConfig_eq_true_iff]; cases A <;> simp
/-- Every Q-sentence `δ` is satisfiable on `![0, 1]` in `canonicalTwoEntityStructure δ`. -/
theorem realize_qSentenceFormula_canonicalTwoEntityStructure {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] (δ : QConfig P₁ P₂) :
    @Formula.Realize (folLanguage P₁ P₂) (Fin 2) (canonicalTwoEntityStructure δ) (Fin 2)
      (qSentenceFormula δ) ![0, 1] := by
  let _ : (folLanguage P₁ P₂).Structure (Fin 2) := canonicalTwoEntityStructure δ
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig,
    instantiatedQConfig_canonicalTwoEntityStructure]
/-- Predicate-slot count $T = 6$ for 1 monadic (`Unit`) and 2 dyadic (`Bool`) predicates. -/
theorem card_predicateSlot_unit_bool : Fintype.card (PredicateSlot Unit Bool) = 6 := by
  rw [card_predicateSlot]; rfl
/-- Concrete Q-sentence count $K = 2^6 = 64$ for 1 monadic and 2 dyadic predicates. -/
theorem card_qConfig_unit_bool : Fintype.card (QConfig Unit Bool) = 64 := by
  rw [card_qConfig_explicit]; rfl
/-- Concrete Q-sentence configuration for two approaching vehicles with asymmetric `LeftOf`. -/
def exampleVehicleApproachConfig : QConfig Unit Bool
  | .monadicFirst () => true
  | .monadicSecond () => true
  | .dyadicForward false => true
  | .dyadicReverse false => false
  | .dyadicForward true => true
  | .dyadicReverse true => true
/-- Semantic realization of the concrete Q-sentence `exampleVehicleApproachConfig`. -/
theorem realize_exampleVehicleApproachConfig_iff {M : Type w}
    (isVehicle : M → Prop) (leftOf approaching : M → M → Prop) (v : Fin 2 → M) :
    @Formula.Realize (folLanguage Unit Bool) M
      (mkFolStructure (fun _ ↦ isVehicle) (fun b ↦ if b then approaching else leftOf)) (Fin 2)
      (qSentenceFormula exampleVehicleApproachConfig) v ↔
      isVehicle (v 0) ∧ isVehicle (v 1) ∧ leftOf (v 0) (v 1) ∧ ¬leftOf (v 1) (v 0) ∧
        approaching (v 0) (v 1) ∧ approaching (v 1) (v 0) := by
  let _ : (folLanguage Unit Bool).Structure M :=
    mkFolStructure (fun _ : Unit ↦ isVehicle) (fun b : Bool ↦ if b then approaching else leftOf)
  rw [realize_qSentenceFormula_iff]
  refine ⟨fun h ↦ ⟨by simpa [exampleVehicleApproachConfig] using h (.monadicFirst ()),
    by simpa [exampleVehicleApproachConfig] using h (.monadicSecond ()),
    by simpa [exampleVehicleApproachConfig] using h (.dyadicForward false),
    by simpa [exampleVehicleApproachConfig] using h (.dyadicReverse false),
    by simpa [exampleVehicleApproachConfig] using h (.dyadicForward true),
    by simpa [exampleVehicleApproachConfig] using h (.dyadicReverse true)⟩, ?_⟩
  rintro ⟨h1, h2, h3, h4, h5, h6⟩ (⟨⟩ | ⟨⟩ | (_ | _) | (_ | _)) <;>
    simp [exampleVehicleApproachConfig, h1, h2, h3, h4, h5, h6]

/-! ### Q-Sentence Partition and Disjunctive Normal Form -/

/-- Exact Q-sentence partition: every entity pair `v : Fin 2 → M` realizes a unique Q-sentence. -/
theorem existsUnique_realize_qSentenceFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M) :
    ∃! δ : QConfig P₁ P₂, (qSentenceFormula δ).Realize v :=
  ⟨instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v, realize_qSentenceFormula_instantiatedQConfig v,
    fun δ hδ ↦ (realize_qSentenceFormula_iff_eq_instantiatedQConfig δ v).1 hδ⟩
/-- Exhaustiveness of Q-sentences: every pair `v : Fin 2 → M` realizes at least one Q-sentence. -/
theorem exists_realize_qSentenceFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M) :
    ∃ δ : QConfig P₁ P₂, (qSentenceFormula δ).Realize v :=
  ⟨instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v, realize_qSentenceFormula_instantiatedQConfig v⟩
/-- The total disjunction $\bigvee_{i=1}^K Q_i(x_1, x_2)$ over all Q-sentences in $\mathcal{Q}$. -/
noncomputable def qSentenceTotalDisjunction (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    (folLanguage P₁ P₂).Formula (Fin 2) := Formula.iSup (qSentenceFormula (P₁ := P₁) (P₂ := P₂))
/-- Exhaustiveness equivalence $\bigvee_{i=1}^K Q_i(v_1, v_2) \equiv \top$. -/
@[simp] theorem realize_qSentenceTotalDisjunction {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M) :
    (qSentenceTotalDisjunction P₁ P₂).Realize v ↔ True := by
  simp only [qSentenceTotalDisjunction, Formula.realize_iSup, iff_true]
  exact exists_realize_qSentenceFormula v
/-- Mutual exclusivity of distinct Q-sentences for $\delta_1 \neq \delta_2$. -/
theorem not_realize_qSentenceFormula_and_of_ne {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] {δ₁ δ₂ : QConfig P₁ P₂} (hne : δ₁ ≠ δ₂)
    (v : Fin 2 → M) : ¬ ((qSentenceFormula δ₁).Realize v ∧ (qSentenceFormula δ₂).Realize v) := by
  rintro ⟨h₁, h₂⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at h₁ h₂; exact hne (h₁.trans h₂.symm)
/-- Syntactic conjunction form of mutual exclusivity: $Q_i \land Q_j \equiv \bot$ for $i \neq j$. -/
theorem realize_qSentenceFormula_inf_iff_bot_of_ne {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] {δ₁ δ₂ : QConfig P₁ P₂} (hne : δ₁ ≠ δ₂)
    (v : Fin 2 → M) : (qSentenceFormula δ₁ ⊓ qSentenceFormula δ₂).Realize v ↔ False := by
  rw [Formula.realize_inf, iff_false]; exact not_realize_qSentenceFormula_and_of_ne hne v
/-- Semantic entailment $Q_{\boldsymbol{\delta}}(x_1, x_2) \models \varphi(x_1, x_2)$. -/
def qSentenceEntails {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂] (δ : QConfig P₁ P₂)
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : Prop :=
  ∀ (M : Type) [(folLanguage P₁ P₂).Structure M] (v : Fin 2 → M),
    (qSentenceFormula δ).Realize v → φ.Realize v
/-- Observation cube $B(\varphi) = \{\delta \in \mathcal{Q} : Q_\delta \models \varphi\}$. -/
noncomputable def observationCube {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : Finset (QConfig P₁ P₂) :=
  let _ := Classical.decPred (fun δ : QConfig P₁ P₂ ↦ qSentenceEntails δ φ)
  Finset.univ.filter (fun δ ↦ qSentenceEntails δ φ)
/-- Membership in `observationCube φ` is equivalent to `qSentenceEntails δ φ`. -/
@[simp] theorem mem_observationCube {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {φ : (folLanguage P₁ P₂).Formula (Fin 2)} {δ : QConfig P₁ P₂} :
    δ ∈ observationCube φ ↔ qSentenceEntails δ φ := by simp [observationCube]
/-- Disjunctive normal form $\bigvee_{Q_i \models \varphi} Q_i(x_1, x_2)$ over Q-sentences. -/
noncomputable def dnfOverQSentences {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : (folLanguage P₁ P₂).Formula (Fin 2) :=
  Formula.iSup (fun δ : observationCube φ ↦ qSentenceFormula δ.1)
/-- Semantic realization of `dnfOverQSentences φ` via `observationCube φ`. -/
@[simp] theorem realize_dnfOverQSentences_iff {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M]
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) (v : Fin 2 → M) : (dnfOverQSentences φ).Realize v ↔
      instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v ∈ observationCube φ := by
  simp only [dnfOverQSentences, Formula.realize_iSup, Subtype.exists,
    realize_qSentenceFormula_iff_eq_instantiatedQConfig, exists_prop, exists_eq_right]
/-- Formula `φ` is slot-determined if `φ.Realize v` depends only on `instantiatedQConfig v`. -/
def IsSlotDetermined {P₁ P₂ : Type u} (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : Prop :=
  ∀ (M₁ M₂ : Type) [(folLanguage P₁ P₂).Structure M₁] [(folLanguage P₁ P₂).Structure M₂]
    (v₁ : Fin 2 → M₁) (v₂ : Fin 2 → M₂), instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v₁ =
      instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v₂ → (φ.Realize v₁ ↔ φ.Realize v₂)
/-- Inductive syntax of quantifier-free Boolean combinations over $\mathcal{A}(x_1, x_2)$. -/
inductive SlotFormula (P₁ P₂ : Type u)
  /-- Atomic predicate slot $A \in \mathcal{A}(x_1, x_2)$. -/
  | atom (A : PredicateSlot P₁ P₂)
  /-- Falsum $\bot$. -/
  | bot
  /-- Verum $\top$. -/
  | top
  /-- Negation $\neg \psi$. -/
  | not (ψ : SlotFormula P₁ P₂)
  /-- Conjunction $\psi_1 \land \psi_2$. -/
  | and (ψ₁ ψ₂ : SlotFormula P₁ P₂)
  /-- Disjunction $\psi_1 \lor \psi_2$. -/
  | or (ψ₁ ψ₂ : SlotFormula P₁ P₂)
  /-- Implication $\psi_1 \rightarrow \psi_2$. -/
  | imp (ψ₁ ψ₂ : SlotFormula P₁ P₂)
/-- Embeds a `SlotFormula P₁ P₂` into `(folLanguage P₁ P₂).Formula (Fin 2)`. -/
def SlotFormula.toFormula {P₁ P₂ : Type u} : SlotFormula P₁ P₂ → (folLanguage P₁ P₂).Formula (Fin 2)
  | .atom A => A.toFormula
  | .bot => ⊥
  | .top => ⊤
  | .not ψ => ψ.toFormula.not
  | .and ψ₁ ψ₂ => ψ₁.toFormula ⊓ ψ₂.toFormula
  | .or ψ₁ ψ₂ => ψ₁.toFormula ⊔ ψ₂.toFormula
  | .imp ψ₁ ψ₂ => ψ₁.toFormula.imp ψ₂.toFormula
/-- Boolean evaluation of a `SlotFormula P₁ P₂` on a Q-sentence configuration `δ`. -/
def SlotFormula.eval {P₁ P₂ : Type u} (δ : QConfig P₁ P₂) : SlotFormula P₁ P₂ → Bool
  | .atom A => δ A
  | .bot => false
  | .top => true
  | .not ψ => !ψ.eval δ
  | .and ψ₁ ψ₂ => ψ₁.eval δ && ψ₂.eval δ
  | .or ψ₁ ψ₂ => ψ₁.eval δ || ψ₂.eval δ
  | .imp ψ₁ ψ₂ => !ψ₁.eval δ || ψ₂.eval δ
/-- Realization of `ψ.toFormula` coincides with Boolean evaluation on `instantiatedQConfig v`. -/
@[simp] theorem SlotFormula.realize_toFormula {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (ψ : SlotFormula P₁ P₂) (v : Fin 2 → M) :
    ψ.toFormula.Realize v ↔ ψ.eval (instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v) = true := by
  induction ψ with
  | atom A => simp [SlotFormula.toFormula, SlotFormula.eval]
  | bot => simp [SlotFormula.toFormula, SlotFormula.eval]
  | top => simp [SlotFormula.toFormula, SlotFormula.eval]
  | not ψ ih => simp [SlotFormula.toFormula, SlotFormula.eval, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [SlotFormula.toFormula, SlotFormula.eval, ih₁, ih₂]
  | or ψ₁ ψ₂ ih₁ ih₂ => simp [SlotFormula.toFormula, SlotFormula.eval, ih₁, ih₂]
  | imp ψ₁ ψ₂ ih₁ ih₂ => simp [SlotFormula.toFormula, SlotFormula.eval, ih₁, ih₂, imp_iff_not_or]
/-- Every formula constructed from predicate slots $\mathcal{A}(x_1, x_2)$ is slot-determined. -/
theorem isSlotDetermined_slotFormula {P₁ P₂ : Type u} (ψ : SlotFormula P₁ P₂) :
    IsSlotDetermined ψ.toFormula := by
  intro M₁ M₂ _ _ v₁ v₂ h; rw [SlotFormula.realize_toFormula, SlotFormula.realize_toFormula, h]
/-- For slot-determined `φ`, `δ ∈ observationCube φ` iff `φ` holds in the 2-element model. -/
theorem mem_observationCube_iff_realize_canonicalTwoEntityStructure {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {φ : (folLanguage P₁ P₂).Formula (Fin 2)}
    (hφ : IsSlotDetermined φ) (δ : QConfig P₁ P₂) : δ ∈ observationCube φ ↔
      @Formula.Realize (folLanguage P₁ P₂) (Fin 2) (canonicalTwoEntityStructure δ) (Fin 2)
        φ ![0, 1] := by
  rw [mem_observationCube]
  refine ⟨fun h ↦ @h (Fin 2) (canonicalTwoEntityStructure δ) ![0, 1]
    (realize_qSentenceFormula_canonicalTwoEntityStructure δ), fun h M _ v hv ↦ ?_⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at hv
  have heq : @instantiatedQConfig P₁ P₂ (Fin 2) (canonicalTwoEntityStructure δ) ![0, 1] =
      instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v := by
    rw [instantiatedQConfig_canonicalTwoEntityStructure, hv]
  exact (@hφ (Fin 2) M (canonicalTwoEntityStructure δ) _ ![0, 1] v heq).1 h
/-- Disjunctive normal form characterization via `observationCube φ`. -/
theorem realize_iff_instantiatedQConfig_mem_observationCube {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type} [(folLanguage P₁ P₂).Structure M]
    {φ : (folLanguage P₁ P₂).Formula (Fin 2)} (hφ : IsSlotDetermined φ) (v : Fin 2 → M) :
    φ.Realize v ↔ instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v ∈ observationCube φ := by
  rw [mem_observationCube]
  refine ⟨fun hv M' _ v' hv' ↦ ?_, fun h ↦ h M v (realize_qSentenceFormula_instantiatedQConfig v)⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at hv'
  exact (hφ M M' v v' hv').1 hv
/-- Disjunctive normal form theorem: slot-determined `φ` is equivalent to `dnfOverQSentences φ`. -/
theorem realize_iff_realize_dnfOverQSentences {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type} [(folLanguage P₁ P₂).Structure M]
    {φ : (folLanguage P₁ P₂).Formula (Fin 2)} (hφ : IsSlotDetermined φ) (v : Fin 2 → M) :
    φ.Realize v ↔ (dnfOverQSentences φ).Realize v := by
  rw [realize_dnfOverQSentences_iff, realize_iff_instantiatedQConfig_mem_observationCube hφ]
/-- Disjunctive normal form theorem specialized to any syntactic `SlotFormula P₁ P₂`. -/
theorem SlotFormula.realize_iff_realize_dnfOverQSentences {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M]
    (ψ : SlotFormula P₁ P₂) (v : Fin 2 → M) :
    ψ.toFormula.Realize v ↔ (dnfOverQSentences ψ.toFormula).Realize v := by
  rw [realize_dnfOverQSentences_iff, mem_observationCube_iff_realize_canonicalTwoEntityStructure
    (isSlotDetermined_slotFormula ψ)]
  let _ : (folLanguage P₁ P₂).Structure (Fin 2) :=
    canonicalTwoEntityStructure (instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v)
  rw [SlotFormula.realize_toFormula, SlotFormula.realize_toFormula,
    instantiatedQConfig_canonicalTwoEntityStructure]

/-! ### Section III-B: State-Descriptions and Observation Cubes -/

/-- State-description index vector $\boldsymbol{X} = (X_1, \ldots, X_M) \in \mathcal{Q}^M$. -/
abbrev StateDescription (M : ℕ) (P₁ P₂ : Type u) := Fin M → QConfig P₁ P₂
/-- The number of complete state-descriptions over $M$ ordered pairs is $K^M$. -/
theorem card_stateDescription (M : ℕ) (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] :
    Fintype.card (StateDescription M P₁ P₂) = (Fintype.card (QConfig P₁ P₂)) ^ M := by simp
/-- Semantic satisfaction of $\mathrm{SD}_j = \bigwedge_{t=1}^M Q_{X_t}(v_{t, 1}, v_{t, 2})$. -/
def RealizesStateDescription {M : ℕ} {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {Entity : Type w} [(folLanguage P₁ P₂).Structure Entity]
    (pairs : Fin M → Entity × Entity) (X : StateDescription M P₁ P₂) : Prop :=
  ∀ t : Fin M, (qSentenceFormula (X t)).Realize ![(pairs t).1, (pairs t).2]
/-- The unique state-description instantiated by $M$ observed entity pairs in a structure. -/
noncomputable def instantiatedStateDescription {M : ℕ} {P₁ P₂ : Type u}
    {Entity : Type w} [(folLanguage P₁ P₂).Structure Entity]
    (pairs : Fin M → Entity × Entity) : StateDescription M P₁ P₂ :=
  fun t ↦ instantiatedQConfig (P₁ := P₁) (P₂ := P₂) ![(pairs t).1, (pairs t).2]
/-- A state-description `X` is realized by `pairs` iff `X = instantiatedStateDescription pairs`. -/
theorem realizesStateDescription_iff_eq {M : ℕ} {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {Entity : Type w} [(folLanguage P₁ P₂).Structure Entity]
    (pairs : Fin M → Entity × Entity) (X : StateDescription M P₁ P₂) :
    RealizesStateDescription pairs X ↔ X = instantiatedStateDescription pairs := by
  simp only [RealizesStateDescription, realize_qSentenceFormula_iff_eq_instantiatedQConfig,
    funext_iff, instantiatedStateDescription]
/-- Every sequence of $M$ observed entity pairs satisfies a unique state-description. -/
theorem existsUnique_realizesStateDescription {M : ℕ} {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {Entity : Type w} [(folLanguage P₁ P₂).Structure Entity] (pairs : Fin M → Entity × Entity) :
    ∃! X : StateDescription M P₁ P₂, RealizesStateDescription pairs X :=
  ⟨instantiatedStateDescription pairs, (realizesStateDescription_iff_eq _ _).2 rfl,
    fun X hX ↦ (realizesStateDescription_iff_eq pairs X).1 hX⟩
/-- Occurrence count $m_i := \sum_{t=1}^M \mathbf{1}\{X_t = i\}$ of type `i` in `X`. -/
def qSentenceCount {M : ℕ} {α : Type*} [DecidableEq α] (X : Fin M → α) (i : α) : ℕ :=
  (Finset.univ.filter (fun t : Fin M ↦ X t = i)).card
/-- The Q-sentence occurrence counts $m_i$ in any $M$-pair state-description sum to $M$. -/
theorem sum_qSentenceCount {M : ℕ} {α : Type*} [Fintype α] [DecidableEq α] (X : Fin M → α) :
    ∑ i : α, qSentenceCount X i = M := by
  simpa [qSentenceCount] using (Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin M))) (t := (Finset.univ : Finset α))
    (f := X) (fun x _ ↦ Finset.mem_univ (X x))).symm
/-- Partial observation formula $\bigwedge_{A \in Z} A^{\mathrm{pattern}(A)}$ fixing slots `Z`. -/
noncomputable def fixedSlotsFormula {P₁ P₂ : Type u} (Z : Finset (PredicateSlot P₁ P₂))
    (pattern : PredicateSlot P₁ P₂ → Bool) : (folLanguage P₁ P₂).Formula (Fin 2) :=
  Formula.iInf (fun A : Z ↦ slotLiteralFormula A.1 (pattern A.1))
/-- Semantic realization of `fixedSlotsFormula Z pattern` under pair valuation `v`. -/
@[simp] theorem realize_fixedSlotsFormula_iff {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (Z : Finset (PredicateSlot P₁ P₂))
    (pattern : PredicateSlot P₁ P₂ → Bool) (v : Fin 2 → M) :
    (fixedSlotsFormula Z pattern).Realize v ↔
      ∀ A ∈ Z, instantiatedQConfig (P₁ := P₁) (P₂ := P₂) v A = pattern A := by
  simp only [fixedSlotsFormula, Formula.realize_iInf, Subtype.forall, realize_slotLiteralFormula,
    ← instantiatedQConfig_eq_true_iff]
  exact forall_congr' (fun _ ↦ forall_congr' (fun _ ↦ Bool.eq_iff_iff.symm))
/-- Any partial conjunction `fixedSlotsFormula Z pattern` is slot-determined. -/
theorem isSlotDetermined_fixedSlotsFormula {P₁ P₂ : Type u} (Z : Finset (PredicateSlot P₁ P₂))
    (pattern : PredicateSlot P₁ P₂ → Bool) : IsSlotDetermined (fixedSlotsFormula Z pattern) := by
  intro M₁ M₂ _ _ v₁ v₂ h; simp only [realize_fixedSlotsFormula_iff, h]
/-- Configuration `δ` is in `observationCube (fixedSlotsFormula Z pattern)` iff fixed on `Z`. -/
theorem mem_observationCube_fixedSlotsFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (Z : Finset (PredicateSlot P₁ P₂)) (pattern : PredicateSlot P₁ P₂ → Bool) (δ : QConfig P₁ P₂) :
    δ ∈ observationCube (fixedSlotsFormula Z pattern) ↔ ∀ A ∈ Z, δ A = pattern A := by
  rw [mem_observationCube_iff_realize_canonicalTwoEntityStructure
    (isSlotDetermined_fixedSlotsFormula Z pattern)]
  let _ : (folLanguage P₁ P₂).Structure (Fin 2) := canonicalTwoEntityStructure δ
  simp only [realize_fixedSlotsFormula_iff, instantiatedQConfig_canonicalTwoEntityStructure]
/-- Equivalence between configurations fixed on `Z` and functions on `{a : α // a ∉ Z}`. -/
private def fixedSlotsSubEquiv {α : Type*} [DecidableEq α] (Z : Finset α) (pattern : α → Bool) :
    {δ : α → Bool // ∀ a ∈ Z, δ a = pattern a} ≃ ({a : α // a ∉ Z} → Bool) where
  toFun δ a := δ.1 a.1
  invFun f := ⟨fun a ↦ if h : a ∈ Z then pattern a else f ⟨a, h⟩, fun a ha ↦ by simp [ha]⟩
  left_inv δ := by ext a; dsimp; by_cases ha : a ∈ Z <;> simp [ha, δ.2]
  right_inv f := by ext ⟨a, ha⟩; simp [ha]
/-- Partial observation fixing `Z` has observation-cube cardinality $2^{T - |Z|}$. -/
theorem card_observationCube_fixedSlots {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (Z : Finset (PredicateSlot P₁ P₂)) (pattern : PredicateSlot P₁ P₂ → Bool) :
    (observationCube (fixedSlotsFormula Z pattern)).card =
      2 ^ (Fintype.card (PredicateSlot P₁ P₂) - Z.card) := by
  classical
  have hsub : (observationCube (fixedSlotsFormula Z pattern)).card =
      Fintype.card {δ : QConfig P₁ P₂ // ∀ A ∈ Z, δ A = pattern A} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight (fun δ ↦ mem_observationCube_fixedSlotsFormula Z pattern δ))
  rw [hsub, Fintype.card_congr (fixedSlotsSubEquiv Z pattern), Fintype.card_fun, Fintype.card_bool]
  have hcompl : Fintype.card {A : PredicateSlot P₁ P₂ // A ∉ Z} = (Zᶜ : Finset _).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm))
  rw [hcompl, Finset.card_compl]
/-- A single-slot observation fixing one slot $A$ has observation-cube cardinality $2^{T - 1}$. -/
theorem card_observationCube_singleSlot {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (A : PredicateSlot P₁ P₂) (pattern : PredicateSlot P₁ P₂ → Bool) :
    (observationCube (fixedSlotsFormula {A} pattern)).card =
      2 ^ (Fintype.card (PredicateSlot P₁ P₂) - 1) := by
  simpa using card_observationCube_fixedSlots {A} pattern
/-- The observation cube of a single literal $A^b$ has cardinality $2^{T - 1}$. -/
theorem card_observationCube_slotLiteralFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (A : PredicateSlot P₁ P₂) (b : Bool) : (observationCube (slotLiteralFormula A b)).card =
      2 ^ (Fintype.card (PredicateSlot P₁ P₂) - 1) := by
  have heq : observationCube (slotLiteralFormula A b) =
      observationCube (fixedSlotsFormula {A} (fun _ ↦ b)) := by
    ext δ; rw [mem_observationCube_fixedSlotsFormula]; simp only [Finset.mem_singleton, forall_eq]
    have hSlot : IsSlotDetermined (slotLiteralFormula A b) := fun M₁ M₂ _ _ v₁ v₂ h ↦ by
      simp only [realize_slotLiteralFormula, ← instantiatedQConfig_eq_true_iff, h]
    rw [mem_observationCube_iff_realize_canonicalTwoEntityStructure hSlot]
    let _ : (folLanguage P₁ P₂).Structure (Fin 2) := canonicalTwoEntityStructure δ
    simp only [realize_slotLiteralFormula, ← instantiatedQConfig_eq_true_iff,
      instantiatedQConfig_canonicalTwoEntityStructure, ← Bool.eq_iff_iff]
  rw [heq, card_observationCube_singleSlot]
/-- A complete observation fixing all $T$ predicate slots has observation-cube cardinality $1$. -/
theorem card_observationCube_univ {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (pattern : PredicateSlot P₁ P₂ → Bool) :
    (observationCube (fixedSlotsFormula Finset.univ pattern)).card = 1 := by
  rw [card_observationCube_fixedSlots, Finset.card_univ, Nat.sub_self, pow_zero]

/-! ### Section III-C: Generalizations -/

/-- The active Q-sentence support $\mathcal{S}(M) = \{i : M \models \exists (x, y)\,Q_i(x, y)\}$. -/
noncomputable def activeQSupport {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (M : Type w) [(folLanguage P₁ P₂).Structure M] : Finset (QConfig P₁ P₂) :=
  let _ := Classical.decPred (fun δ : QConfig P₁ P₂ ↦
    ∃ x y : M, (qSentenceFormula δ).Realize ![x, y])
  Finset.univ.filter (fun δ ↦ ∃ x y : M, (qSentenceFormula δ).Realize ![x, y])
/-- Membership in `activeQSupport M` characterizes which Q-sentence types occur in `M`. -/
@[simp] theorem mem_activeQSupport {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] {δ : QConfig P₁ P₂} :
    δ ∈ activeQSupport M ↔ ∃ x y : M, (qSentenceFormula δ).Realize ![x, y] := by
  simp only [activeQSupport, Finset.mem_filter, Finset.mem_univ, true_and]
/-- In any nonempty structure `M`, the active Q-sentence support is nonempty. -/
theorem activeQSupport_nonempty {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (M : Type w) [Nonempty M] [(folLanguage P₁ P₂).Structure M] :
    (activeQSupport (P₁ := P₁) (P₂ := P₂) M).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty M›
  exact ⟨instantiatedQConfig (P₁ := P₁) (P₂ := P₂) (![x, x] : Fin 2 → M),
    mem_activeQSupport.2 ⟨x, x, realize_qSentenceFormula_instantiatedQConfig ![x, x]⟩⟩
/-- Semantic satisfaction of Hintikka's constituent generalization $g_j$ with support `S` in `M`. -/
def RealizesConstituentGeneralization {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (M : Type w) [(folLanguage P₁ P₂).Structure M] (S : Finset (QConfig P₁ P₂)) : Prop :=
  (∀ δ ∈ S, ∃ x y : M, (qSentenceFormula δ).Realize ![x, y]) ∧
    (∀ δ ∉ S, ¬ ∃ x y : M, (qSentenceFormula δ).Realize ![x, y])
/-- Structure `M` satisfies constituent generalization `S` if and only if `S = activeQSupport M`. -/
theorem realizesConstituentGeneralization_iff_eq_activeQSupport {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] (M : Type w) [(folLanguage P₁ P₂).Structure M]
    (S : Finset (QConfig P₁ P₂)) :
    RealizesConstituentGeneralization M S ↔ S = activeQSupport M := by
  refine ⟨fun ⟨h1, h2⟩ ↦ Finset.ext (fun δ ↦ ?_), ?_⟩
  · rw [mem_activeQSupport]
    exact ⟨h1 δ, fun h ↦ Classical.byContradiction (fun hn ↦ h2 δ hn h)⟩
  · rintro rfl
    exact ⟨fun _ h ↦ mem_activeQSupport.1 h, fun _ h ↦ by rwa [mem_activeQSupport] at h⟩
/-- Distinct supports $S_1 \neq S_2$ induce mutually exclusive constituent generalizations. -/
theorem not_realizesConstituentGeneralization_and_of_ne {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] (M : Type w) [(folLanguage P₁ P₂).Structure M]
    {S₁ S₂ : Finset (QConfig P₁ P₂)} (hne : S₁ ≠ S₂) :
    ¬ (RealizesConstituentGeneralization M S₁ ∧ RealizesConstituentGeneralization M S₂) := by
  rintro ⟨h₁, h₂⟩
  rw [realizesConstituentGeneralization_iff_eq_activeQSupport] at h₁ h₂
  exact hne (h₁.trans h₂.symm)
/-- Every structure `M` satisfies a unique constituent generalization across all supports `S`. -/
theorem existsUnique_realizesConstituentGeneralization {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] (M : Type w) [(folLanguage P₁ P₂).Structure M] :
    ∃! S : Finset (QConfig P₁ P₂), RealizesConstituentGeneralization M S :=
  ⟨activeQSupport M, (realizesConstituentGeneralization_iff_eq_activeQSupport M _).2 rfl,
    fun S hS ↦ (realizesConstituentGeneralization_iff_eq_activeQSupport M S).1 hS⟩
/-- Universal two-variable generalizations as disjunctions of constituent generalizations. -/
theorem forall_realize_iff_exists_constituentGeneralization {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type} [(folLanguage P₁ P₂).Structure M]
    {φ : (folLanguage P₁ P₂).Formula (Fin 2)} (hφ : IsSlotDetermined φ) :
    (∀ x y : M, φ.Realize ![x, y]) ↔ ∃ S : Finset (QConfig P₁ P₂),
        S ⊆ observationCube φ ∧ RealizesConstituentGeneralization M S := by
  simp only [realizesConstituentGeneralization_iff_eq_activeQSupport, exists_eq_right,
    Finset.subset_iff, mem_activeQSupport, realize_iff_instantiatedQConfig_mem_observationCube hφ]
  refine ⟨fun h δ ⟨x, y, hxy⟩ ↦ ?_, fun h x y ↦
    h ⟨x, y, realize_qSentenceFormula_instantiatedQConfig ![x, y]⟩⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at hxy; exact hxy ▸ h x y
/-- Existential two-variable generalizations as disjunctions of constituent generalizations. -/
theorem exists_realize_iff_exists_constituentGeneralization {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type} [(folLanguage P₁ P₂).Structure M]
    {φ : (folLanguage P₁ P₂).Formula (Fin 2)} (hφ : IsSlotDetermined φ) :
    (∃ x y : M, φ.Realize ![x, y]) ↔ ∃ S : Finset (QConfig P₁ P₂),
        (S ∩ observationCube φ).Nonempty ∧ RealizesConstituentGeneralization M S := by
  simp only [realizesConstituentGeneralization_iff_eq_activeQSupport, exists_eq_right,
    Finset.Nonempty, Finset.mem_inter, mem_activeQSupport,
    realize_iff_instantiatedQConfig_mem_observationCube hφ]
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨instantiatedQConfig (P₁ := P₁) (P₂ := P₂) ![x, y],
    ⟨x, y, realize_qSentenceFormula_instantiatedQConfig ![x, y]⟩, hxy⟩, ?_⟩
  rintro ⟨δ, ⟨x, y, hδ⟩, hφδ⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at hδ; exact ⟨x, y, hδ ▸ hφδ⟩
/-- Universal closure $\forall x, \forall y, \varphi(x, y)$ of a two-variable formula `φ`. -/
noncomputable def forallFormulaSentence {P₁ P₂ : Type u}
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : (folLanguage P₁ P₂).Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin 2 → Empty ⊕ Fin 2) φ).all.all
/-- Semantic realization of `forallFormulaSentence φ` in any structure `M`. -/
@[simp] theorem realize_forallFormulaSentence {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (φ : (folLanguage P₁ P₂).Formula (Fin 2)) :
    M ⊨ forallFormulaSentence φ ↔ ∀ x y : M, φ.Realize ![x, y] := by
  simp only [forallFormulaSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_relabel]
  refine forall_congr' (fun x ↦ forall_congr' (fun y ↦ ?_))
  have hv : Sum.elim (default : Empty → M)
      ((Fin.snoc (Fin.snoc (default : Fin 0 → M) x) y) ∘ Fin.castAdd 0) ∘ Sum.inr = ![x, y] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hxs : (Fin.snoc (Fin.snoc (default : Fin 0 → M) x) y) ∘
      (Fin.natAdd 2 : Fin 0 → Fin 2) = default := Subsingleton.elim _ _
  rw [hv, hxs]
/-- Existential closure $\exists x, \exists y, \varphi(x, y)$ of a two-variable formula `φ`. -/
noncomputable def existsFormulaSentence {P₁ P₂ : Type u}
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : (folLanguage P₁ P₂).Sentence :=
  (BoundedFormula.relabel (Sum.inr : Fin 2 → Empty ⊕ Fin 2) φ).ex.ex
/-- Semantic realization of `existsFormulaSentence φ` in any structure `M`. -/
@[simp] theorem realize_existsFormulaSentence {P₁ P₂ : Type u} {M : Type w}
    [(folLanguage P₁ P₂).Structure M] (φ : (folLanguage P₁ P₂).Formula (Fin 2)) :
    M ⊨ existsFormulaSentence φ ↔ ∃ x y : M, φ.Realize ![x, y] := by
  simp only [existsFormulaSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_ex,
    BoundedFormula.realize_relabel]
  refine exists_congr (fun x ↦ exists_congr (fun y ↦ ?_))
  have hv : Sum.elim (default : Empty → M)
      ((Fin.snoc (Fin.snoc (default : Fin 0 → M) x) y) ∘ Fin.castAdd 0) ∘ Sum.inr = ![x, y] := by
    funext i; match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl
  have hxs : (Fin.snoc (Fin.snoc (default : Fin 0 → M) x) y) ∘
      (Fin.natAdd 2 : Fin 0 → Fin 2) = default := Subsingleton.elim _ _
  rw [hv, hxs]
/-- Existential Q-sentence $\exists x, \exists y, Q_\delta(x, y)$ in `folLanguage P₁ P₂`. -/
noncomputable def qSentenceExistsSentence {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (δ : QConfig P₁ P₂) : (folLanguage P₁ P₂).Sentence :=
  existsFormulaSentence (qSentenceFormula δ)
/-- Semantic realization of `qSentenceExistsSentence δ` in any structure `M`. -/
@[simp] theorem realize_qSentenceExistsSentence {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {M : Type w} [(folLanguage P₁ P₂).Structure M] (δ : QConfig P₁ P₂) :
    M ⊨ qSentenceExistsSentence δ ↔ ∃ x y : M, (qSentenceFormula δ).Realize ![x, y] :=
  realize_existsFormulaSentence (qSentenceFormula δ)
/-- Constituent generalization sentence $g_S$ for Q-sentence support `S`. -/
noncomputable def constituentGeneralizationSentence {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (S : Finset (QConfig P₁ P₂)) : (folLanguage P₁ P₂).Sentence :=
  Formula.iInf (fun δ : {δ : QConfig P₁ P₂ // δ ∈ S} ↦ qSentenceExistsSentence δ.1) ⊓
    Formula.iInf (fun δ : {δ : QConfig P₁ P₂ // δ ∉ S} ↦ (qSentenceExistsSentence δ.1).not)
/-- Semantic realization of `constituentGeneralizationSentence S` in any structure `M`. -/
@[simp] theorem realize_constituentGeneralizationSentence {P₁ P₂ : Type u} [Fintype P₁]
    [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M] (S : Finset (QConfig P₁ P₂)) :
    M ⊨ constituentGeneralizationSentence S ↔ RealizesConstituentGeneralization M S := by
  rw [constituentGeneralizationSentence, Sentence.Realize, Formula.realize_inf,
    Formula.realize_iInf, Formula.realize_iInf]
  simp only [Formula.realize_not, Subtype.forall]
  change (∀ δ ∈ S, M ⊨ qSentenceExistsSentence δ) ∧
      (∀ δ ∉ S, ¬ M ⊨ qSentenceExistsSentence δ) ↔ RealizesConstituentGeneralization M S
  simp only [realize_qSentenceExistsSentence, RealizesConstituentGeneralization]
/-- Universal generalization of a slot formula as a disjunction of constituent sentences. -/
theorem SlotFormula.realize_forallFormulaSentence_iff_iSup_constituent {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M]
    (ψ : SlotFormula P₁ P₂) :
    M ⊨ forallFormulaSentence ψ.toFormula ↔
      M ⊨ Formula.iSup (fun S : {S : Finset (QConfig P₁ P₂) // S ⊆ observationCube ψ.toFormula} ↦
        constituentGeneralizationSentence S.1) := by
  rw [realize_forallFormulaSentence, Sentence.Realize, Formula.realize_iSup]
  simp only [Subtype.exists, exists_prop]
  change (∀ x y : M, ψ.toFormula.Realize ![x, y]) ↔
    ∃ S, S ⊆ observationCube ψ.toFormula ∧ M ⊨ constituentGeneralizationSentence S
  simp only [realize_constituentGeneralizationSentence,
    realizesConstituentGeneralization_iff_eq_activeQSupport, exists_eq_right, Finset.subset_iff,
    mem_activeQSupport, SlotFormula.realize_iff_realize_dnfOverQSentences,
    realize_dnfOverQSentences_iff]
  refine ⟨fun h δ ⟨x, y, hxy⟩ ↦ ?_, fun h x y ↦
    h ⟨x, y, realize_qSentenceFormula_instantiatedQConfig ![x, y]⟩⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at hxy; exact hxy ▸ h x y
/-- Existential generalization of a slot formula as a disjunction of constituent sentences. -/
theorem SlotFormula.realize_existsFormulaSentence_iff_iSup_constituent {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M]
    (ψ : SlotFormula P₁ P₂) :
    M ⊨ existsFormulaSentence ψ.toFormula ↔
      M ⊨ Formula.iSup (fun S : {S : Finset (QConfig P₁ P₂) //
        (S ∩ observationCube ψ.toFormula).Nonempty} ↦ constituentGeneralizationSentence S.1) := by
  rw [realize_existsFormulaSentence, Sentence.Realize, Formula.realize_iSup]
  simp only [Subtype.exists, exists_prop]
  change (∃ x y : M, ψ.toFormula.Realize ![x, y]) ↔
    ∃ S, (S ∩ observationCube ψ.toFormula).Nonempty ∧ M ⊨ constituentGeneralizationSentence S
  simp only [realize_constituentGeneralizationSentence,
    realizesConstituentGeneralization_iff_eq_activeQSupport, exists_eq_right, Finset.Nonempty,
    Finset.mem_inter, mem_activeQSupport, SlotFormula.realize_iff_realize_dnfOverQSentences,
    realize_dnfOverQSentences_iff]
  refine ⟨fun ⟨x, y, hxy⟩ ↦ ⟨instantiatedQConfig (P₁ := P₁) (P₂ := P₂) ![x, y],
    ⟨x, y, realize_qSentenceFormula_instantiatedQConfig ![x, y]⟩, hxy⟩, ?_⟩
  rintro ⟨δ, ⟨x, y, hδ⟩, hψδ⟩
  rw [realize_qSentenceFormula_iff_eq_instantiatedQConfig] at hδ; exact ⟨x, y, hδ ▸ hψδ⟩
/-- Forbidden Q-sentence set $\mathcal{F}_\varphi = B(\varphi)^c$ of incompatible types. -/
noncomputable def forbiddenSet {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : Finset (QConfig P₁ P₂) :=
  (observationCube φ)ᶜ
/-- Membership in `forbiddenSet φ` is failure of Q-sentence entailment. -/
@[simp] theorem mem_forbiddenSet {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {φ : (folLanguage P₁ P₂).Formula (Fin 2)} {δ : QConfig P₁ P₂} :
    δ ∈ forbiddenSet φ ↔ ¬ qSentenceEntails δ φ := by
  simp [forbiddenSet]
/-- Universal generalization holds iff the active support is disjoint from `forbiddenSet`. -/
theorem SlotFormula.realize_forallFormulaSentence_iff_disjoint_forbiddenSet {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {M : Type w} [(folLanguage P₁ P₂).Structure M]
    (ψ : SlotFormula P₁ P₂) :
    M ⊨ forallFormulaSentence ψ.toFormula ↔
      Disjoint (activeQSupport M) (forbiddenSet ψ.toFormula) := by
  rw [SlotFormula.realize_forallFormulaSentence_iff_iSup_constituent, Sentence.Realize,
    Formula.realize_iSup]
  simp only [Subtype.exists, exists_prop]
  change (∃ S, S ⊆ observationCube ψ.toFormula ∧ M ⊨ constituentGeneralizationSentence S) ↔
    Disjoint (activeQSupport M) (forbiddenSet ψ.toFormula)
  simp only [realize_constituentGeneralizationSentence,
    realizesConstituentGeneralization_iff_eq_activeQSupport, exists_eq_right, forbiddenSet,
    Finset.subset_iff, Finset.disjoint_left, Finset.mem_compl, not_not]
/-- Forbidden set of a negated fixed-slots formula equals the fixed-slots observation cube. -/
theorem forbiddenSet_not_fixedSlotsFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (Z : Finset (PredicateSlot P₁ P₂)) (pattern : PredicateSlot P₁ P₂ → Bool) :
    forbiddenSet (fixedSlotsFormula Z pattern).not =
      observationCube (fixedSlotsFormula Z pattern) := by
  have hnot : IsSlotDetermined (fixedSlotsFormula Z pattern).not := by
    intro M₁ M₂ _ _ v₁ v₂ h
    simp only [Formula.realize_not, isSlotDetermined_fixedSlotsFormula Z pattern M₁ M₂ v₁ v₂ h]
  ext δ
  rw [forbiddenSet, Finset.mem_compl,
    mem_observationCube_iff_realize_canonicalTwoEntityStructure hnot,
    mem_observationCube_iff_realize_canonicalTwoEntityStructure
      (isSlotDetermined_fixedSlotsFormula Z pattern)]
  let _ : (folLanguage P₁ P₂).Structure (Fin 2) := canonicalTwoEntityStructure δ
  simp [Formula.realize_not]
/-- Cardinality $f = 2^{T - |\mathcal{Z}|}$ of the forbidden set for fixed predicate slots. -/
theorem card_forbiddenSet_not_fixedSlotsFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (Z : Finset (PredicateSlot P₁ P₂)) (pattern : PredicateSlot P₁ P₂ → Bool) :
    (forbiddenSet (fixedSlotsFormula Z pattern).not).card =
      2 ^ (Fintype.card (PredicateSlot P₁ P₂) - Z.card) := by
  rw [forbiddenSet_not_fixedSlotsFormula, card_observationCube_fixedSlots]

/-! ### Section III-D: Inductive Logical Probabilities and Degree of Confirmation -/

/-- Inductive logical probability $c(B) = \sum_{i \in B} c(Q_i)$ of an observation cube $B$. -/
def cubeLogicalProb {α : Type*} (cQ : α → ℝ) (B : Finset α) : ℝ := ∑ i ∈ B, cQ i
/-- Definitional unfolding of `cubeLogicalProb`. -/
theorem cubeLogicalProb_def {α : Type*} (cQ : α → ℝ) (B : Finset α) :
    cubeLogicalProb cQ B = ∑ i ∈ B, cQ i := rfl
/-- Inductive logical probability $c(\varphi) = \sum_{Q_i \models \varphi} c(Q_i)$ of `φ`. -/
noncomputable def formulaLogicalProb {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (cQ : QConfig P₁ P₂ → ℝ) (φ : (folLanguage P₁ P₂).Formula (Fin 2)) : ℝ :=
  cubeLogicalProb cQ (observationCube φ)
/-- Unfolding `formulaLogicalProb` as a sum over `observationCube φ`. -/
theorem formulaLogicalProb_eq_sum {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (cQ : QConfig P₁ P₂ → ℝ) (φ : (folLanguage P₁ P₂).Formula (Fin 2)) :
    formulaLogicalProb cQ φ = ∑ δ ∈ observationCube φ, cQ δ := rfl
/-- Conditional logical probability ratio $c(\varphi \mid e) := c(\varphi \land e) / c(e)$. -/
noncomputable def condLogicalProb (cφAndE cE : ℝ) : ℝ := cφAndE / cE
/-- Definitional unfolding of `condLogicalProb`. -/
theorem condLogicalProb_def (cφAndE cE : ℝ) :
    condLogicalProb cφAndE cE = cφAndE / cE := rfl
/-- Carnap degree of confirmation $c(\varphi \mid e)$ for observation cubes `Bφ` and `Be`. -/
noncomputable def degreeOfConfirmation {α : Type*} [DecidableEq α] (cQ : α → ℝ)
    (Bφ Be : Finset α) : ℝ := (∑ i ∈ Bφ ∩ Be, cQ i) / (∑ i ∈ Be, cQ i)
/-- Definitional unfolding of `degreeOfConfirmation`. -/
theorem degreeOfConfirmation_def {α : Type*} [DecidableEq α] (cQ : α → ℝ)
    (Bφ Be : Finset α) :
    degreeOfConfirmation cQ Bφ Be = (∑ i ∈ Bφ ∩ Be, cQ i) / (∑ i ∈ Be, cQ i) := rfl
/-- `degreeOfConfirmation` expressed in terms of `condLogicalProb` and `cubeLogicalProb`. -/
theorem degreeOfConfirmation_eq_condLogicalProb {α : Type*} [DecidableEq α] (cQ : α → ℝ)
    (Bφ Be : Finset α) : degreeOfConfirmation cQ Bφ Be =
      condLogicalProb (cubeLogicalProb cQ (Bφ ∩ Be)) (cubeLogicalProb cQ Be) := rfl
/-- Prior confirmation identity $c_0(\varphi) = c(\varphi \mid \top) = c(\varphi)$. -/
theorem degreeOfConfirmation_univ {α : Type*} [Fintype α] [DecidableEq α] (cQ : α → ℝ)
    (hsum : ∑ i : α, cQ i = 1) (Bφ : Finset α) :
    degreeOfConfirmation cQ Bφ Finset.univ = cubeLogicalProb cQ Bφ := by
  simp [degreeOfConfirmation, cubeLogicalProb, hsum]
/-- Self-confirmation identity $c(e \mid e) = 1$ whenever $c(e) \neq 0$. -/
theorem degreeOfConfirmation_self {α : Type*} [DecidableEq α] (cQ : α → ℝ) (Be : Finset α)
    (hBe : cubeLogicalProb cQ Be ≠ 0) : degreeOfConfirmation cQ Be Be = 1 := by
  unfold degreeOfConfirmation cubeLogicalProb at *; rw [Finset.inter_self, div_self hBe]
/-- Nonnegativity of the degree of confirmation $0 \leq c(\varphi \mid e)$. -/
theorem degreeOfConfirmation_nonneg {α : Type*} [DecidableEq α] {cQ : α → ℝ}
    (hc : ∀ i, 0 ≤ cQ i) (Bφ Be : Finset α) : 0 ≤ degreeOfConfirmation cQ Bφ Be :=
  div_nonneg (Finset.sum_nonneg (fun i _ ↦ hc i)) (Finset.sum_nonneg (fun i _ ↦ hc i))
/-- Upper bound $c(\varphi \mid e) \leq 1$ on the degree of confirmation. -/
theorem degreeOfConfirmation_le_one {α : Type*} [DecidableEq α] {cQ : α → ℝ}
    (hc : ∀ i, 0 ≤ cQ i) (Bφ Be : Finset α) : degreeOfConfirmation cQ Bφ Be ≤ 1 := by
  unfold degreeOfConfirmation
  by_cases hBe : ∑ i ∈ Be, cQ i ≤ 0
  · rw [le_antisymm hBe (Finset.sum_nonneg (fun i _ ↦ hc i)), div_zero]; exact zero_le_one
  · rw [div_le_one (not_le.mp hBe)]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun i _ _ ↦ hc i)
/-- The observation cube of tautological formula $\top$ is the entire Q-sentence universe. -/
@[simp] theorem observationCube_top {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂] :
    observationCube (⊤ : (folLanguage P₁ P₂).Formula (Fin 2)) = Finset.univ := by
  ext δ; simp [qSentenceEntails]
/-- The observation cube of a conjunction $\varphi \land \psi$ is the intersection of cubes. -/
@[simp] theorem observationCube_inf {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (φ ψ : (folLanguage P₁ P₂).Formula (Fin 2)) :
    observationCube (φ ⊓ ψ) = observationCube φ ∩ observationCube ψ := by
  ext δ
  simp only [Finset.mem_inter, mem_observationCube, qSentenceEntails, Formula.realize_inf]
  exact ⟨fun h ↦ ⟨fun M _ v hv ↦ (h M v hv).1, fun M _ v hv ↦ (h M v hv).2⟩,
    fun ⟨h1, h2⟩ M _ v hv ↦ ⟨h1 M v hv, h2 M v hv⟩⟩
/-- Formula-level Carnap degree of confirmation $c(\varphi \mid e) := c(\varphi \land e) / c(e)$. -/
noncomputable def formulaDegreeOfConfirmation {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (cQ : QConfig P₁ P₂ → ℝ) (φ e : (folLanguage P₁ P₂).Formula (Fin 2)) : ℝ :=
  formulaLogicalProb cQ (φ ⊓ e) / formulaLogicalProb cQ e
/-- Formula-level degree of confirmation agrees with observation-cube `degreeOfConfirmation`. -/
theorem formulaDegreeOfConfirmation_eq_degreeOfConfirmation {P₁ P₂ : Type u} [Fintype P₁]
    [Fintype P₂] (cQ : QConfig P₁ P₂ → ℝ) (φ e : (folLanguage P₁ P₂).Formula (Fin 2)) :
    formulaDegreeOfConfirmation cQ φ e =
      degreeOfConfirmation cQ (observationCube φ) (observationCube e) := by
  simp [formulaDegreeOfConfirmation, formulaLogicalProb, cubeLogicalProb, degreeOfConfirmation,
    observationCube_inf]
/-- Prior confirmation identity $c_0(\varphi) = c(\varphi \mid \top) = c(\varphi)$ for formulas. -/
theorem formulaDegreeOfConfirmation_top {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (cQ : QConfig P₁ P₂ → ℝ) (hsum : ∑ δ : QConfig P₁ P₂, cQ δ = 1)
    (φ : (folLanguage P₁ P₂).Formula (Fin 2)) :
    formulaDegreeOfConfirmation cQ φ ⊤ = formulaLogicalProb cQ φ := by
  rw [formulaDegreeOfConfirmation_eq_degreeOfConfirmation, observationCube_top,
    degreeOfConfirmation_univ cQ hsum, formulaLogicalProb]

end Papers.arxiv_2608_00878
