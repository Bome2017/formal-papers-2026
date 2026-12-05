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

public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2610_15476.Defs

/-!
# Concrete Game-Frame Examples, Eight-Class Separation, and Three-Agent Counterexample

This module formalizes under standard Lean axioms the concrete game-theoretic examples,
intended-domain separation witnesses, and three-agent counterexample accompanying the two-agent
representation theory of `arXiv:2610.15476`:

1. **Warehouse-gate two-robot scenarios**: two serial, independent, deterministic general
   concurrent game frames (`gateScenario1` and `gateScenario2`) over two robots (`GateAgent`) and
   two gate states (`GateState`) that induce identical alpha powers for every coalition while
   inducing distinct actual powers for `{.a}`, together with non-monotonicity of actual powers.
2. **Inhabitation and pairwise separation of all eight frame classes over two agents**: a canonical
   family `canonicalTwoAgentGCGF` of two-agent general concurrent game frames over `GateAgent` and
   `Fin 4` toggling seriality, independence, and determinism independently, establishing that all
   eight frame classes in `FrameClass` are inhabited and pairwise distinct both as general
   concurrent game `X`-frames (`ActionFrame.IsXFrame`) and as $\mathrm{AC}$-representative actual
   neighborhood `X`-frames (`ActualNeighborhoodFrame.IsACXFrame`).
3. **Three-agent non-sufficiency counterexample**: an explicit actual neighborhood frame
   `threeAgentCounterexampleNF` over `Fin 3` and `Fin 4` satisfying `IsACXFrame .SI` (hence also
   `IsACRepresentative`) that fails to $\mathrm{AC}$-represent any general concurrent game frame.

## Main declarations

* `Papers.arxiv_2610_15476.GateAgent`, `GateState`, `GateAction`, `gateOutcome1`, `gateOutcome2`,
  `gateScenario1`, `gateScenario2`.
* `Papers.arxiv_2610_15476.gateScenario1_isXFrame_SID`, `gateScenario2_isXFrame_SID`,
  `gateScenario1_alphaEff_empty`, `gateScenario1_alphaEff_a`, `gateScenario1_alphaEff_b`,
  `gateScenario1_alphaEff_univ`, `gateScenario1_alphaEff_eq_gateScenario2_alphaEff`,
  `gateScenario1_actualEff_a`, `gateScenario2_actualEff_a`,
  `gateScenario1_actualEff_ne_gateScenario2_actualEff`, `gateScenario2_actualEff_not_mono`.
* `Papers.arxiv_2610_15476.canonicalTwoAgentOutcome`, `canonicalTwoAgentGCGF`,
  `canonicalTwoAgentGCGF_isGCGF`, `canonicalTwoAgentGCGF_isSerial_iff`,
  `canonicalTwoAgentGCGF_isIndependent_iff`, `canonicalTwoAgentGCGF_isDeterministic_iff`,
  `canonicalTwoAgentGCGF_isXFrame`, `exists_twoAgent_gcgf_separating`,
  `canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame`,
  `exists_twoAgent_acnf_separating`.
* `Papers.arxiv_2610_15476.threeAgentCounterexampleNF`,
  `threeAgentCounterexampleNF_isACXFrame_SI`,
  `not_exists_gcgf_isACRepresentedBy_threeAgentCounterexampleNF`,
  `not_isACRepresentedByClass_threeAgent_of_hasD_eq_false`.

## Source correspondence

Formalizes concrete examples and sharpness results from `arXiv:2610.15476`:
* Subsection 2.3, Example 2.2 (`\label{ex:01-same-alpha-powers-different-actual-powers}`, lines
  665–715): `GateAgent`, `GateState`, `GateAction`, `gateScenario1`, `gateScenario2`, alpha-power
  coincidence `gateScenario1_alphaEff_eq_gateScenario2_alphaEff`, actual-power separation
  `gateScenario1_actualEff_ne_gateScenario2_actualEff`, and non-monotonicity
  `gateScenario2_actualEff_not_mono`.
* Section 3 (Definitions 3.1–3.2) and Subsection 4.1 (Definitions 4.1–4.2): two-agent inhabitation
  and pairwise separation of all eight classes in $\mathrm{ES}$ via `canonicalTwoAgentGCGF`,
  `exists_twoAgent_gcgf_separating`, and `exists_twoAgent_acnf_separating`.
* Subsection 4.2 concluding Remark (lines 1828–1844): `threeAgentCounterexampleNF`,
  `threeAgentCounterexampleNF_isACXFrame_SI`,
  `not_exists_gcgf_isACRepresentedBy_threeAgentCounterexampleNF`, and
  `not_isACRepresentedByClass_threeAgent_of_hasD_eq_false`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_15476

universe u v w

/-! ### Warehouse-gate two-robot carriers -/

/-- The two robot agents `a` (higher authority) and `b` (lower authority) controlling the warehouse
gate. -/
inductive GateAgent : Type
  /-- Robot `a`, which holds higher authority over the gate controller. -/
  | a
  /-- Robot `b`, whose command takes effect only under effective delegation from `a`. -/
  | b
  deriving DecidableEq, Repr

/-- Finite enumeration of the two gate-controlling robots. -/
instance instFintypeGateAgent : Fintype GateAgent where
  elems := {.a, .b}
  complete x := by cases x <;> decide

/-- Inhabitation of `GateAgent` by robot `a`. -/
instance instNonemptyGateAgent : Nonempty GateAgent := ⟨.a⟩

/-- Distinctness of the two robot agents `a` and `b`. -/
instance instNontrivialGateAgent : Nontrivial GateAgent := ⟨⟨.a, .b, by decide⟩⟩

/-- `GateAgent` has cardinality `2` as a `Fintype`. -/
@[simp] theorem card_gateAgent : Fintype.card GateAgent = 2 := rfl

/-- `GateAgent` has `Nat.card` equal to `2`. -/
theorem natCard_gateAgent : Nat.card GateAgent = 2 := by
  rw [Nat.card_eq_fintype_card, card_gateAgent]

/-- The two warehouse-gate states: `w1` (gate closed) and `w2` (gate open). -/
inductive GateState : Type
  /-- State `w1`, in which the warehouse gate is closed. -/
  | w1
  /-- State `w2`, in which the warehouse gate is open. -/
  | w2
  deriving DecidableEq, Repr

/-- Finite enumeration of the two warehouse-gate states. -/
instance instFintypeGateState : Fintype GateState where
  elems := {.w1, .w2}
  complete x := by cases x <;> decide

/-- Inhabitation of `GateState` by `w1` (gate closed). -/
instance instNonemptyGateState : Nonempty GateState := ⟨.w1⟩

/-- Distinctness of the closed and open gate states `w1` and `w2`. -/
instance instNontrivialGateState : Nontrivial GateState := ⟨⟨.w1, .w2, by decide⟩⟩

/-- `GateState` has cardinality `2` as a `Fintype`. -/
@[simp] theorem card_gateState : Fintype.card GateState = 2 := rfl

/-- The five individual robot commands in the warehouse-gate scenarios: `openA`, `closeA`, and
`delegateA` for robot `a`, and `openB` and `closeB` for robot `b`. -/
inductive GateAction : Type
  /-- Robot `a`'s command to open the gate. -/
  | openA
  /-- Robot `a`'s command to close the gate. -/
  | closeA
  /-- Robot `a`'s command to delegate the gate decision to robot `b`. -/
  | delegateA
  /-- Robot `b`'s command to open the gate. -/
  | openB
  /-- Robot `b`'s command to close the gate. -/
  | closeB
  deriving DecidableEq, Repr

/-- Finite enumeration of all five gate commands. -/
instance instFintypeGateAction : Fintype GateAction where
  elems := {.openA, .closeA, .delegateA, .openB, .closeB}
  complete x := by cases x <;> decide

/-- Inhabitation of `GateAction` by `openA`. -/
instance instNonemptyGateAction : Nonempty GateAction := ⟨.openA⟩

/-! ### Private structural helpers for `ofGrandOutcome` and two-agent frames -/

private def grandPair {AC : Type w} (x y : AC) : JointAction (Set.univ : Set GateAgent) AC
  | ⟨.a, _⟩ => x
  | ⟨.b, _⟩ => y

@[simp]
private lemma grandPair_a {AC : Type w} (x y : AC) : grandPair x y ⟨.a, trivial⟩ = x := rfl

@[simp]
private lemma grandPair_b {AC : Type w} (x y : AC) : grandPair x y ⟨.b, trivial⟩ = y := rfl

private lemma grandPair_a_mem {AC : Type w} (x y : AC)
    (ha : GateAgent.a ∈ (Set.univ : Set GateAgent)) : grandPair x y ⟨.a, ha⟩ = x := rfl

private lemma grandPair_b_mem {AC : Type w} (x y : AC)
    (hb : GateAgent.b ∈ (Set.univ : Set GateAgent)) : grandPair x y ⟨.b, hb⟩ = y := rfl

private lemma eq_grandPair {AC : Type w} (σ : JointAction (Set.univ : Set GateAgent) AC) :
    σ = grandPair (σ ⟨.a, trivial⟩) (σ ⟨.b, trivial⟩) := by
  ext ⟨i, _⟩; cases i <;> rfl

private lemma gateAgent_coalition_cases (C : Set GateAgent) :
    C = ∅ ∨ C = {.a} ∨ C = {.b} ∨ C = Set.univ := by
  classical
  by_cases ha : GateAgent.a ∈ C <;> by_cases hb : GateAgent.b ∈ C
  · right; right; right; ext x; cases x <;> simp [ha, hb]
  · right; left; ext x; cases x <;> simp [ha, hb]
  · right; right; left; ext x; cases x <;> simp [ha, hb]
  · left; ext x; cases x <;> simp [ha, hb]

private lemma gateAgent_disjoint_nonempty_cases {C D : Set GateAgent}
    (hCD : Disjoint C D) (hC : C ≠ ∅) (hD : D ≠ ∅) :
    (C = {.a} ∧ D = {.b}) ∨ (C = {.b} ∧ D = {.a}) := by
  rcases gateAgent_coalition_cases C with rfl | rfl | rfl | rfl
  · exact False.elim (hC rfl)
  · rcases gateAgent_coalition_cases D with rfl | rfl | rfl | rfl
    · exact False.elim (hD rfl)
    · exact False.elim (Set.disjoint_left.mp hCD rfl rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hCD rfl trivial)
  · rcases gateAgent_coalition_cases D with rfl | rfl | rfl | rfl
    · exact False.elim (hD rfl)
    · exact Or.inr ⟨rfl, rfl⟩
    · exact False.elim (Set.disjoint_left.mp hCD rfl rfl)
    · exact False.elim (Set.disjoint_left.mp hCD rfl trivial)
  · rcases gateAgent_coalition_cases D with rfl | rfl | rfl | rfl
    · exact False.elim (hD rfl)
    · exact False.elim (Set.disjoint_right.mp hCD rfl trivial)
    · exact False.elim (Set.disjoint_right.mp hCD rfl trivial)
    · exact False.elim ((Set.disjoint_left.mp hCD) (Set.mem_univ GateAgent.a) trivial)

private lemma gateState_set_cases (X : Set GateState) :
    X = ∅ ∨ X = {.w1} ∨ X = {.w2} ∨ X = Set.univ := by
  classical
  by_cases h1 : GateState.w1 ∈ X <;> by_cases h2 : GateState.w2 ∈ X
  · right; right; right; ext x; cases x <;> simp [h1, h2]
  · right; left; ext x; cases x <;> simp [h1, h2]
  · right; right; left; ext x; cases x <;> simp [h1, h2]
  · left; ext x; cases x <;> simp [h1, h2]

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl rfl))
  | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr rfl))

private lemma ofGrandOutcome_mem_out_iff {AG : Type u} {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST)
    {C : Set AG} {s t : ST} {σC : JointAction C AC} :
    t ∈ (ActionFrame.ofGrandOutcome outUniv).out C s σC ↔
      ∃ σ : JointAction Set.univ AC,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ t ∈ outUniv s σ := by
  rw [(ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesGCI.mem_out_iff]
  simp only [ActionFrame.ofGrandOutcome_out_univ]

private lemma ofGrandOutcome_mem_av_iff {AG : Type u} {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST)
    {C : Set AG} {s : ST} {σC : JointAction C AC} :
    σC ∈ (ActionFrame.ofGrandOutcome outUniv).av C s ↔
      ∃ σ : JointAction Set.univ AC,
        restrictJointAction (Set.subset_univ C) σ = σC ∧ (outUniv s σ).Nonempty := by
  rw [(ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.mem_av_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ let ⟨σ, hres, htσ⟩ := (ofGrandOutcome_mem_out_iff outUniv).mp ht
      ⟨σ, hres, t, htσ⟩,
    fun ⟨σ, hres, t, htσ⟩ ↦ ⟨t, (ofGrandOutcome_mem_out_iff outUniv).mpr ⟨σ, hres, htσ⟩⟩⟩

private lemma ofGrandOutcome_mem_av_univ_iff {AG : Type u} {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST)
    {s : ST} {σ : JointAction (Set.univ : Set AG) AC} :
    σ ∈ (ActionFrame.ofGrandOutcome outUniv).av Set.univ s ↔ (outUniv s σ).Nonempty := by
  rw [(ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.mem_av_iff,
    ActionFrame.ofGrandOutcome_out_univ]

private lemma ofGrandOutcome_isSerial_iff {AG : Type u} {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST) :
    (ActionFrame.ofGrandOutcome outUniv).IsSerial ↔
      ∀ s : ST, ∃ σ : JointAction Set.univ AC, (outUniv s σ).Nonempty := by
  rw [ActionFrame.isSerial_iff]
  exact ⟨fun h s ↦ let ⟨σ, hσ⟩ := h Set.univ s
      ⟨σ, (ofGrandOutcome_mem_av_univ_iff outUniv).mp hσ⟩,
    fun h C s ↦ let ⟨σ, hσ⟩ := h s
      ⟨restrictJointAction (Set.subset_univ C) σ,
        (ofGrandOutcome_mem_av_iff outUniv).mpr ⟨σ, rfl, hσ⟩⟩⟩

private lemma ofGrandOutcome_isDeterministic_iff {AG : Type u} {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set AG) AC → Set ST) :
    (ActionFrame.ofGrandOutcome outUniv).IsDeterministic ↔
      ∀ (s : ST) (σ : JointAction Set.univ AC),
        (outUniv s σ).Nonempty → ∃ t : ST, outUniv s σ = {t} := by
  rw [ActionFrame.isDeterministic_iff]
  simp only [ofGrandOutcome_mem_av_univ_iff, ActionFrame.ofGrandOutcome_out_univ]

private lemma ofGrandOutcome_gateAgent_isIndependent_iff {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set GateAgent) AC → Set ST) :
    (ActionFrame.ofGrandOutcome outUniv).IsIndependent ↔
      ∀ (s : ST) (x x' y y' : AC),
        (outUniv s (grandPair x y')).Nonempty →
        (outUniv s (grandPair x' y)).Nonempty →
        (outUniv s (grandPair x y)).Nonempty := by
  rw [ActionFrame.isIndependent_iff]
  constructor
  · intro hInd s x x' y y' hxy' hx'y
    let σa : JointAction ({.a} : Set GateAgent) AC := fun _ ↦ x
    let σb : JointAction ({.b} : Set GateAgent) AC := fun _ ↦ y
    have hσa : σa ∈ (ActionFrame.ofGrandOutcome outUniv).av {.a} s :=
      (ofGrandOutcome_mem_av_iff outUniv).mpr ⟨grandPair x y', by ext ⟨i, hi⟩; cases hi; rfl, hxy'⟩
    have hσb : σb ∈ (ActionFrame.ofGrandOutcome outUniv).av {.b} s :=
      (ofGrandOutcome_mem_av_iff outUniv).mpr ⟨grandPair x' y, by ext ⟨i, hi⟩; cases hi; rfl, hx'y⟩
    have hdisj : Disjoint ({.a} : Set GateAgent) {.b} := by simp
    rcases (ofGrandOutcome_mem_av_iff outUniv).mp (hInd s hdisj hσa hσb) with ⟨σ, hres, hne⟩
    have ha : σ ⟨.a, trivial⟩ = x := by
      have h1 := congrFun hres ⟨.a, Set.mem_union_left _ rfl⟩
      rw [restrictJointAction_apply, unionJointAction_apply_left σa σb rfl] at h1
      exact h1
    have hb : σ ⟨.b, trivial⟩ = y := by
      have h2 := congrFun hres ⟨.b, Set.mem_union_right _ rfl⟩
      rw [restrictJointAction_apply, unionJointAction_apply_right hdisj rfl] at h2
      exact h2
    have hσeq : σ = grandPair x y := by rw [eq_grandPair σ, ha, hb]
    rwa [hσeq] at hne
  · intro hRect s C D hCD σC hσC σD hσD
    rcases (ofGrandOutcome_mem_av_iff outUniv).mp hσC with ⟨σ₁, hres₁, hne₁⟩
    rcases (ofGrandOutcome_mem_av_iff outUniv).mp hσD with ⟨σ₂, hres₂, hne₂⟩
    rw [ofGrandOutcome_mem_av_iff]
    by_cases hCempty : C = ∅
    · refine ⟨σ₂, ?_, hne₂⟩
      ext ⟨z, hz⟩
      have hzD : z ∈ D := hz.resolve_left (by simp [hCempty])
      rw [restrictJointAction_apply, unionJointAction_apply_right hCD hzD, ← hres₂,
        restrictJointAction_apply]
    · by_cases hDempty : D = ∅
      · refine ⟨σ₁, ?_, hne₁⟩
        ext ⟨z, hz⟩
        have hzC : z ∈ C := hz.resolve_right (by simp [hDempty])
        rw [restrictJointAction_apply, unionJointAction_apply_left σC σD hzC, ← hres₁,
          restrictJointAction_apply]
      · rw [eq_grandPair σ₁] at hne₁
        rw [eq_grandPair σ₂] at hne₂
        rcases gateAgent_disjoint_nonempty_cases hCD hCempty hDempty with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨grandPair (σ₁ ⟨.a, Set.mem_univ GateAgent.a⟩)
              (σ₂ ⟨.b, Set.mem_univ GateAgent.b⟩), ?_, hRect s _ _ _ _ hne₁ hne₂⟩
          ext ⟨z, hz⟩
          cases z
          · rw [restrictJointAction_apply, grandPair_a_mem,
              unionJointAction_apply_left σC σD (Set.mem_singleton GateAgent.a), ← hres₁,
              restrictJointAction_apply]
          · rw [restrictJointAction_apply, grandPair_b_mem,
              unionJointAction_apply_right hCD (Set.mem_singleton GateAgent.b), ← hres₂,
              restrictJointAction_apply]
        · refine ⟨grandPair (σ₂ ⟨.a, Set.mem_univ GateAgent.a⟩)
              (σ₁ ⟨.b, Set.mem_univ GateAgent.b⟩), ?_, hRect s _ _ _ _ hne₂ hne₁⟩
          ext ⟨z, hz⟩
          cases z
          · rw [restrictJointAction_apply, grandPair_a_mem,
              unionJointAction_apply_right hCD (Set.mem_singleton GateAgent.a), ← hres₂,
              restrictJointAction_apply]
          · rw [restrictJointAction_apply, grandPair_b_mem,
              unionJointAction_apply_left σC σD (Set.mem_singleton GateAgent.b), ← hres₁,
              restrictJointAction_apply]

private lemma ofGrandOutcome_gateAgent_mem_actualEff_empty_iff {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set GateAgent) AC → Set ST) (s : ST) (X : Set ST) :
    X ∈ (ActionFrame.ofGrandOutcome outUniv).actualEff ∅ s ↔
      X.Nonempty ∧ {t : ST | ∃ x y : AC, t ∈ outUniv s (grandPair x y)} = X := by
  rw [ActionFrame.mem_actualEff_iff]
  have hout : ∀ σ₀ : JointAction (∅ : Set GateAgent) AC,
      (ActionFrame.ofGrandOutcome outUniv).out ∅ s σ₀ =
        {t : ST | ∃ x y : AC, t ∈ outUniv s (grandPair x y)} := by
    intro σ₀; ext t; rw [ofGrandOutcome_mem_out_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨σ, _, ht⟩ ↦ ⟨σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩, eq_grandPair σ ▸ ht⟩,
      fun ⟨x, y, ht⟩ ↦ ⟨grandPair x y, Subsingleton.elim _ _, ht⟩⟩
  refine ⟨fun ⟨σ₀, hσ₀, hX⟩ ↦
      ⟨hX ▸ (ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.out_nonempty_of_mem_av hσ₀,
        (hout σ₀).symm.trans hX⟩,
    fun ⟨hne, hX⟩ ↦ ⟨emptyJointAction AC, ?_, (hout _).trans hX⟩⟩
  rw [(ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.mem_av_iff, hout, hX]
  exact hne

private lemma ofGrandOutcome_gateAgent_mem_actualEff_a_iff {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set GateAgent) AC → Set ST) (s : ST) (X : Set ST) :
    X ∈ (ActionFrame.ofGrandOutcome outUniv).actualEff {.a} s ↔
      X.Nonempty ∧ ∃ x : AC, {t : ST | ∃ y : AC, t ∈ outUniv s (grandPair x y)} = X := by
  rw [ActionFrame.mem_actualEff_iff]
  have hout : ∀ σa : JointAction ({.a} : Set GateAgent) AC,
      (ActionFrame.ofGrandOutcome outUniv).out {.a} s σa =
        {t : ST | ∃ y : AC, t ∈ outUniv s (grandPair (σa ⟨.a, rfl⟩) y)} := by
    intro σa; ext t; rw [ofGrandOutcome_mem_out_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨σ, hres, ht⟩ ↦ ?_, fun ⟨y, ht⟩ ↦
      ⟨grandPair (σa ⟨.a, rfl⟩) y, by ext ⟨i, hi⟩; cases hi; rfl, ht⟩⟩
    have ha : σ ⟨.a, trivial⟩ = σa ⟨.a, rfl⟩ := by simpa using congrFun hres ⟨.a, rfl⟩
    rw [eq_grandPair σ, ha] at ht; exact ⟨σ ⟨.b, trivial⟩, ht⟩
  refine ⟨fun ⟨σa, hσa, hX⟩ ↦
      ⟨hX ▸ (ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.out_nonempty_of_mem_av hσa,
        σa ⟨.a, rfl⟩, (hout σa).symm.trans hX⟩,
    fun ⟨hne, x, hX⟩ ↦ ?_⟩
  let σa : JointAction ({.a} : Set GateAgent) AC := fun _ ↦ x
  have hσa_out : (ActionFrame.ofGrandOutcome outUniv).out {.a} s σa = X := (hout σa).trans hX
  refine ⟨σa, ?_, hσa_out⟩
  rw [(ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.mem_av_iff, hσa_out]; exact hne

private lemma ofGrandOutcome_gateAgent_mem_actualEff_b_iff {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set GateAgent) AC → Set ST) (s : ST) (X : Set ST) :
    X ∈ (ActionFrame.ofGrandOutcome outUniv).actualEff {.b} s ↔
      X.Nonempty ∧ ∃ y : AC, {t : ST | ∃ x : AC, t ∈ outUniv s (grandPair x y)} = X := by
  rw [ActionFrame.mem_actualEff_iff]
  have hout : ∀ σb : JointAction ({.b} : Set GateAgent) AC,
      (ActionFrame.ofGrandOutcome outUniv).out {.b} s σb =
        {t : ST | ∃ x : AC, t ∈ outUniv s (grandPair x (σb ⟨.b, rfl⟩))} := by
    intro σb; ext t; rw [ofGrandOutcome_mem_out_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨σ, hres, ht⟩ ↦ ?_, fun ⟨x, ht⟩ ↦
      ⟨grandPair x (σb ⟨.b, rfl⟩), by ext ⟨i, hi⟩; cases hi; rfl, ht⟩⟩
    have hb : σ ⟨.b, trivial⟩ = σb ⟨.b, rfl⟩ := by simpa using congrFun hres ⟨.b, rfl⟩
    rw [eq_grandPair σ, hb] at ht; exact ⟨σ ⟨.a, trivial⟩, ht⟩
  refine ⟨fun ⟨σb, hσb, hX⟩ ↦
      ⟨hX ▸ (ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.out_nonempty_of_mem_av hσb,
        σb ⟨.b, rfl⟩, (hout σb).symm.trans hX⟩,
    fun ⟨hne, y, hX⟩ ↦ ?_⟩
  let σb : JointAction ({.b} : Set GateAgent) AC := fun _ ↦ y
  have hσb_out : (ActionFrame.ofGrandOutcome outUniv).out {.b} s σb = X := (hout σb).trans hX
  refine ⟨σb, ?_, hσb_out⟩
  rw [(ActionFrame.isGCGF_ofGrandOutcome outUniv).satisfiesODA.mem_av_iff, hσb_out]; exact hne

private lemma ofGrandOutcome_gateAgent_mem_actualEff_univ_iff {ST : Type v} {AC : Type w}
    (outUniv : ST → JointAction (Set.univ : Set GateAgent) AC → Set ST) (s : ST) (X : Set ST) :
    X ∈ (ActionFrame.ofGrandOutcome outUniv).actualEff Set.univ s ↔
      X.Nonempty ∧ ∃ x y : AC, outUniv s (grandPair x y) = X := by
  rw [ActionFrame.mem_actualEff_iff]
  simp only [ofGrandOutcome_mem_av_univ_iff, ActionFrame.ofGrandOutcome_out_univ]
  constructor
  · rintro ⟨σ, hne, rfl⟩
    refine ⟨hne, σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩, ?_⟩
    rw [← eq_grandPair σ]
  · rintro ⟨hne, x, y, rfl⟩
    exact ⟨grandPair x y, hne, rfl⟩

private lemma mem_alphaEff_iff_exists_actualEff {AG : Type u} {ST : Type v} {AC : Type w}
    (AF : ActionFrame AG ST AC) (C : Set AG) (s : ST) (X : Set ST) :
    X ∈ AF.alphaEff C s ↔ ∃ Y ∈ AF.actualEff C s, Y ⊆ X := by
  rw [ActionFrame.mem_alphaEff_iff, ActionFrame.isAlphaPower_iff_exists_isActualPower_subset]
  simp only [ActionFrame.mem_actualEff_iff_isActualPower]

/-! ### Scenario definitions and properties for the warehouse-gate robots -/

/-- Grand-coalition outcome function for the first warehouse-gate scenario (effective delegation):
`openA` opens the gate (`{.w2}`), `closeA` closes it (`{.w1}`), and `delegateA` lets `b` decide
(`{.w2}` on `openB`, `{.w1}` on `closeB`), whenever `a` picks an `a`-command and `b` picks a
`b`-command; all other command profiles have empty outcome. -/
def gateOutcome1 (_ : GateState) (σ : JointAction (Set.univ : Set GateAgent) GateAction) :
    Set GateState :=
  match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
  | .openA, .openB | .openA, .closeB => {.w2}
  | .closeA, .openB | .closeA, .closeB => {.w1}
  | .delegateA, .openB => {.w2}
  | .delegateA, .closeB => {.w1}
  | _, _ => ∅

theorem gateOutcome1_def (s : GateState) (σ : JointAction (Set.univ : Set GateAgent) GateAction) :
    gateOutcome1 s σ =
      match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
      | .openA, .openB | .openA, .closeB => {.w2}
      | .closeA, .openB | .closeA, .closeB => {.w1}
      | .delegateA, .openB => {.w2}
      | .delegateA, .closeB => {.w1}
      | _, _ => ∅ := rfl

/-- Grand-coalition outcome function for the second warehouse-gate scenario (ineffective
delegation): `openA` opens the gate (`{.w2}`), while both `closeA` and `delegateA` close the gate
(`{.w1}`) regardless of whether `b` chooses `openB` or `closeB`; all other command profiles have
empty outcome. -/
def gateOutcome2 (_ : GateState) (σ : JointAction (Set.univ : Set GateAgent) GateAction) :
    Set GateState :=
  match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
  | .openA, .openB | .openA, .closeB => {.w2}
  | .closeA, .openB | .closeA, .closeB => {.w1}
  | .delegateA, .openB | .delegateA, .closeB => {.w1}
  | _, _ => ∅

theorem gateOutcome2_def (s : GateState) (σ : JointAction (Set.univ : Set GateAgent) GateAction) :
    gateOutcome2 s σ =
      match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
      | .openA, .openB | .openA, .closeB => {.w2}
      | .closeA, .openB | .closeA, .closeB => {.w1}
      | .delegateA, .openB | .delegateA, .closeB => {.w1}
      | _, _ => ∅ := rfl

/-- The first warehouse-gate scenario (effective delegation), constructed as the canonical general
concurrent game frame of `gateOutcome1`. -/
def gateScenario1 : ActionFrame GateAgent GateState GateAction :=
  ActionFrame.ofGrandOutcome gateOutcome1

theorem gateScenario1_def : gateScenario1 = ActionFrame.ofGrandOutcome gateOutcome1 := rfl

/-- The second warehouse-gate scenario (ineffective delegation), constructed as the canonical
general concurrent game frame of `gateOutcome2`. -/
def gateScenario2 : ActionFrame GateAgent GateState GateAction :=
  ActionFrame.ofGrandOutcome gateOutcome2

theorem gateScenario2_def : gateScenario2 = ActionFrame.ofGrandOutcome gateOutcome2 := rfl

private def gateOutcomeAux (eff : Bool) (_ : GateState)
    (σ : JointAction (Set.univ : Set GateAgent) GateAction) : Set GateState :=
  match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
  | .openA, .openB | .openA, .closeB => {.w2}
  | .closeA, .openB | .closeA, .closeB => {.w1}
  | .delegateA, .openB => if eff then {.w2} else {.w1}
  | .delegateA, .closeB => {.w1}
  | _, _ => ∅

private lemma gateOutcome1_eq_aux : gateOutcome1 = gateOutcomeAux true := by
  ext s σ t; simp only [gateOutcome1, gateOutcomeAux]
  generalize σ ⟨.a, trivial⟩ = x, σ ⟨.b, trivial⟩ = y; cases x <;> cases y <;> rfl

private lemma gateOutcome2_eq_aux : gateOutcome2 = gateOutcomeAux false := by
  ext s σ t; simp only [gateOutcome2, gateOutcomeAux]
  generalize σ ⟨.a, trivial⟩ = x, σ ⟨.b, trivial⟩ = y; cases x <;> cases y <;> rfl

private lemma gateOutcomeAux_nonempty_iff (eff : Bool) (s : GateState) (x y : GateAction) :
    (gateOutcomeAux eff s (grandPair x y)).Nonempty ↔
      (x = .openA ∨ x = .closeA ∨ x = .delegateA) ∧ (y = .openB ∨ y = .closeB) := by
  cases eff <;> cases x <;> cases y <;> simp [gateOutcomeAux]

private lemma gateOutcomeAux_eq_or (eff : Bool) (s : GateState) (x y : GateAction) :
    gateOutcomeAux eff s (grandPair x y) = ∅ ∨
      gateOutcomeAux eff s (grandPair x y) = {.w1} ∨
      gateOutcomeAux eff s (grandPair x y) = {.w2} := by
  cases eff <;> cases x <;> cases y <;> simp [gateOutcomeAux]

private lemma gateOutcomeAux_isXFrame_SID (eff : Bool) :
    (ActionFrame.ofGrandOutcome (gateOutcomeAux eff)).IsXFrame .SID := by
  rw [ActionFrame.isXFrame_SID]
  refine ⟨ActionFrame.isGCGF_ofGrandOutcome _, ?_, ?_, ?_⟩
  · rw [ofGrandOutcome_isSerial_iff]
    exact fun s ↦ ⟨grandPair .openA .openB, .w2, by simp [gateOutcomeAux]⟩
  · rw [ofGrandOutcome_gateAgent_isIndependent_iff]
    intro s x x' y y' hx hy
    rw [gateOutcomeAux_nonempty_iff] at hx hy ⊢
    exact ⟨hx.1, hy.2⟩
  · rw [ofGrandOutcome_isDeterministic_iff]
    intro s σ hne
    rw [eq_grandPair σ] at hne ⊢
    rcases gateOutcomeAux_eq_or eff s (σ ⟨.a, trivial⟩) (σ ⟨.b, trivial⟩) with h0 | h1 | h2
    · rw [h0] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · exact ⟨.w1, h1⟩
    · exact ⟨.w2, h2⟩

/-- The first warehouse-gate scenario is a serial, independent, deterministic general concurrent
game frame (`IsXFrame .SID`). -/
theorem gateScenario1_isXFrame_SID : gateScenario1.IsXFrame .SID := by
  rw [gateScenario1_def, gateOutcome1_eq_aux]; exact gateOutcomeAux_isXFrame_SID true

/-- The second warehouse-gate scenario is a serial, independent, deterministic general concurrent
game frame (`IsXFrame .SID`). -/
theorem gateScenario2_isXFrame_SID : gateScenario2.IsXFrame .SID := by
  rw [gateScenario2_def, gateOutcome2_eq_aux]; exact gateOutcomeAux_isXFrame_SID false

private lemma gateOutcomeAux_actualEff_empty (eff : Bool) (s : GateState) :
    (ActionFrame.ofGrandOutcome (gateOutcomeAux eff)).actualEff ∅ s = {Set.univ} := by
  ext X
  rw [ofGrandOutcome_gateAgent_mem_actualEff_empty_iff]
  have huniv : {t : GateState | ∃ x y, t ∈ gateOutcomeAux eff s (grandPair x y)} = Set.univ := by
    ext t; cases t
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.closeA, .openB, by simp [gateOutcomeAux]⟩⟩
    · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.openA, .openB, by simp [gateOutcomeAux]⟩⟩
  rw [huniv]
  exact ⟨fun ⟨_, hX⟩ ↦ hX.symm, fun hX ↦ ⟨by rw [hX]; exact ⟨.w1, trivial⟩, hX.symm⟩⟩

private lemma gateOutcomeAux_actualEff_b (eff : Bool) (s : GateState) :
    (ActionFrame.ofGrandOutcome (gateOutcomeAux eff)).actualEff {.b} s = {Set.univ} := by
  ext X
  rw [ofGrandOutcome_gateAgent_mem_actualEff_b_iff]
  have hB : ∀ y, y = .openB ∨ y = .closeB →
      {t : GateState | ∃ x, t ∈ gateOutcomeAux eff s (grandPair x y)} = Set.univ := by
    rintro _ (rfl | rfl)
    · ext t; cases t
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.closeA, by simp [gateOutcomeAux]⟩⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.openA, by simp [gateOutcomeAux]⟩⟩
    · ext t; cases t
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.closeA, by simp [gateOutcomeAux]⟩⟩
      · exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨.openA, by simp [gateOutcomeAux]⟩⟩
  have hA : ∀ y, y = .openA ∨ y = .closeA ∨ y = .delegateA →
      {t : GateState | ∃ x, t ∈ gateOutcomeAux eff s (grandPair x y)} = ∅ := by
    rintro _ (rfl | rfl | rfl) <;>
      exact Set.eq_empty_of_forall_notMem fun t ⟨x, hx⟩ ↦ by
        cases eff <;> cases x <;> simp [gateOutcomeAux] at hx
  constructor
  · rintro ⟨hne, y, rfl⟩
    cases y
    · rw [hA .openA (Or.inl rfl)] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · rw [hA .closeA (Or.inr (Or.inl rfl))] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · rw [hA .delegateA (Or.inr (Or.inr rfl))] at hne
      exact False.elim (Set.not_nonempty_empty hne)
    · rw [hB .openB (Or.inl rfl)]; rfl
    · rw [hB .closeB (Or.inr rfl)]; rfl
  · rintro rfl; exact ⟨⟨.w1, trivial⟩, .openB, hB .openB (Or.inl rfl)⟩

private lemma gateOutcomeAux_actualEff_univ (eff : Bool) (s : GateState) :
    (ActionFrame.ofGrandOutcome (gateOutcomeAux eff)).actualEff Set.univ s = {{.w1}, {.w2}} := by
  ext X
  rw [ofGrandOutcome_gateAgent_mem_actualEff_univ_iff]
  constructor
  · rintro ⟨hne, x, y, rfl⟩
    rcases gateOutcomeAux_eq_or eff s x y with h0 | h1 | h2
    · rw [h0] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · rw [h1]; simp
    · rw [h2]; simp
  · rintro (rfl | rfl)
    · exact ⟨⟨.w1, rfl⟩, .closeA, .openB, by simp [gateOutcomeAux]⟩
    · exact ⟨⟨.w2, rfl⟩, .openA, .openB, by simp [gateOutcomeAux]⟩

private lemma mem_gateOutcome1_iff (s : GateState) (x y : GateAction) (t : GateState) :
    t ∈ gateOutcome1 s (grandPair x y) ↔
      (x = .openA ∧ (y = .openB ∨ y = .closeB) ∧ t = .w2) ∨
      (x = .closeA ∧ (y = .openB ∨ y = .closeB) ∧ t = .w1) ∨
      (x = .delegateA ∧ y = .openB ∧ t = .w2) ∨
      (x = .delegateA ∧ y = .closeB ∧ t = .w1) := by
  cases x <;> cases y <;> cases t <;> simp [gateOutcome1]

private lemma mem_gateOutcome2_iff (s : GateState) (x y : GateAction) (t : GateState) :
    t ∈ gateOutcome2 s (grandPair x y) ↔
      (x = .openA ∧ (y = .openB ∨ y = .closeB) ∧ t = .w2) ∨
      (x = .closeA ∧ (y = .openB ∨ y = .closeB) ∧ t = .w1) ∨
      (x = .delegateA ∧ (y = .openB ∨ y = .closeB) ∧ t = .w1) := by
  cases x <;> cases y <;> cases t <;> simp [gateOutcome2]

/-- In the first warehouse-gate scenario, the actual powers of `{.a}` at every state `s` are
`{.w1}` (closing), `{.w2}` (opening), and `Set.univ` (delegating to `b`). -/
theorem gateScenario1_actualEff_a (s : GateState) :
    gateScenario1.actualEff {.a} s = {{.w1}, {.w2}, Set.univ} := by
  ext X
  rw [gateScenario1_def, ofGrandOutcome_gateAgent_mem_actualEff_a_iff]
  have hOpen : {t : GateState | ∃ y, t ∈ gateOutcome1 s (grandPair .openA y)} = {.w2} := by
    ext t; simp [mem_gateOutcome1_iff]
  have hClose : {t : GateState | ∃ y, t ∈ gateOutcome1 s (grandPair .closeA y)} = {.w1} := by
    ext t; simp [mem_gateOutcome1_iff]
  have hDel : {t : GateState | ∃ y, t ∈ gateOutcome1 s (grandPair .delegateA y)} = Set.univ := by
    ext t; cases t <;> simp [mem_gateOutcome1_iff]
  have hOpenB : {t : GateState | ∃ y, t ∈ gateOutcome1 s (grandPair .openB y)} = ∅ := by
    ext t; simp [mem_gateOutcome1_iff]
  have hCloseB : {t : GateState | ∃ y, t ∈ gateOutcome1 s (grandPair .closeB y)} = ∅ := by
    ext t; simp [mem_gateOutcome1_iff]
  constructor
  · rintro ⟨hne, x, rfl⟩
    cases x
    · rw [hOpen]; simp
    · rw [hClose]; simp
    · rw [hDel]; simp
    · rw [hOpenB] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · rw [hCloseB] at hne; exact False.elim (Set.not_nonempty_empty hne)
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨.w1, rfl⟩, .closeA, hClose⟩
    · exact ⟨⟨.w2, rfl⟩, .openA, hOpen⟩
    · exact ⟨⟨.w1, trivial⟩, .delegateA, hDel⟩

/-- In the second warehouse-gate scenario, the actual powers of `{.a}` at every state `s` are only
`{.w1}` and `{.w2}`, because ineffective delegation has the same outcome `{.w1}` as closing. -/
theorem gateScenario2_actualEff_a (s : GateState) :
    gateScenario2.actualEff {.a} s = {{.w1}, {.w2}} := by
  ext X
  rw [gateScenario2_def, ofGrandOutcome_gateAgent_mem_actualEff_a_iff]
  have hOpen : {t : GateState | ∃ y, t ∈ gateOutcome2 s (grandPair .openA y)} = {.w2} := by
    ext t; simp [mem_gateOutcome2_iff]
  have hClose : {t : GateState | ∃ y, t ∈ gateOutcome2 s (grandPair .closeA y)} = {.w1} := by
    ext t; simp [mem_gateOutcome2_iff]
  have hDel : {t : GateState | ∃ y, t ∈ gateOutcome2 s (grandPair .delegateA y)} = {.w1} := by
    ext t; simp [mem_gateOutcome2_iff]
  have hOpenB : {t : GateState | ∃ y, t ∈ gateOutcome2 s (grandPair .openB y)} = ∅ := by
    ext t; simp [mem_gateOutcome2_iff]
  have hCloseB : {t : GateState | ∃ y, t ∈ gateOutcome2 s (grandPair .closeB y)} = ∅ := by
    ext t; simp [mem_gateOutcome2_iff]
  constructor
  · rintro ⟨hne, x, rfl⟩
    cases x
    · rw [hOpen]; simp
    · rw [hClose]; simp
    · rw [hDel]; simp
    · rw [hOpenB] at hne; exact False.elim (Set.not_nonempty_empty hne)
    · rw [hCloseB] at hne; exact False.elim (Set.not_nonempty_empty hne)
  · rintro (rfl | rfl)
    · exact ⟨⟨.w1, rfl⟩, .closeA, hClose⟩
    · exact ⟨⟨.w2, rfl⟩, .openA, hOpen⟩

private lemma upwardClosure_univ_gateState :
    {X : Set GateState | ∃ Y ∈ ({Set.univ} : Set (Set GateState)), Y ⊆ X} = {Set.univ} := by
  ext X
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, Set.univ_subset_iff]

private lemma upwardClosure_singletons_gateState :
    {X : Set GateState | ∃ Y ∈ ({{.w1}, {.w2}} : Set (Set GateState)), Y ⊆ X} =
      {{.w1}, {.w2}, Set.univ} := by
  ext X; rw [Set.mem_ofPred_eq]
  rcases gateState_set_cases X with rfl | rfl | rfl | rfl <;> simp [Set.empty_ne_univ]

private lemma upwardClosure_all_nonempty_gateState :
    {X : Set GateState | ∃ Y ∈ ({{.w1}, {.w2}, Set.univ} : Set (Set GateState)), Y ⊆ X} =
      {{.w1}, {.w2}, Set.univ} := by
  ext X; rw [Set.mem_ofPred_eq]
  rcases gateState_set_cases X with rfl | rfl | rfl | rfl <;> simp [Set.empty_ne_univ]

/-- In `gateScenario1`, the empty coalition has `{Set.univ}` as its alpha-power family at every
state. -/
theorem gateScenario1_alphaEff_empty (s : GateState) :
    gateScenario1.alphaEff ∅ s = {Set.univ} := by
  ext X
  rw [mem_alphaEff_iff_exists_actualEff, gateScenario1_def, gateOutcome1_eq_aux,
    gateOutcomeAux_actualEff_empty]
  exact Set.ext_iff.mp upwardClosure_univ_gateState X

/-- In `gateScenario1`, coalition `{.a}` has `{{.w1}, {.w2}, Set.univ}` as its alpha-power family
at every state. -/
theorem gateScenario1_alphaEff_a (s : GateState) :
    gateScenario1.alphaEff {.a} s = {{.w1}, {.w2}, Set.univ} := by
  ext X
  rw [mem_alphaEff_iff_exists_actualEff, gateScenario1_actualEff_a]
  exact Set.ext_iff.mp upwardClosure_all_nonempty_gateState X

/-- In `gateScenario1`, coalition `{.b}` has `{Set.univ}` as its alpha-power family at every
state. -/
theorem gateScenario1_alphaEff_b (s : GateState) :
    gateScenario1.alphaEff {.b} s = {Set.univ} := by
  ext X
  rw [mem_alphaEff_iff_exists_actualEff, gateScenario1_def, gateOutcome1_eq_aux,
    gateOutcomeAux_actualEff_b]
  exact Set.ext_iff.mp upwardClosure_univ_gateState X

/-- In `gateScenario1`, the grand coalition `Set.univ` has `{{.w1}, {.w2}, Set.univ}` as its
alpha-power family at every state. -/
theorem gateScenario1_alphaEff_univ (s : GateState) :
    gateScenario1.alphaEff Set.univ s = {{.w1}, {.w2}, Set.univ} := by
  ext X
  rw [mem_alphaEff_iff_exists_actualEff, gateScenario1_def, gateOutcome1_eq_aux,
    gateOutcomeAux_actualEff_univ]
  exact Set.ext_iff.mp upwardClosure_singletons_gateState X

/-- Both warehouse-gate scenarios induce the exact same alpha powers for every coalition and every
state. -/
theorem gateScenario1_alphaEff_eq_gateScenario2_alphaEff :
    gateScenario1.alphaEff = gateScenario2.alphaEff := by
  ext C s X
  rcases gateAgent_coalition_cases C with rfl | rfl | rfl | rfl
  · rw [gateScenario1_alphaEff_empty, mem_alphaEff_iff_exists_actualEff, gateScenario2_def,
      gateOutcome2_eq_aux, gateOutcomeAux_actualEff_empty]
    exact (Set.ext_iff.mp upwardClosure_univ_gateState X).symm
  · rw [gateScenario1_alphaEff_a, mem_alphaEff_iff_exists_actualEff, gateScenario2_actualEff_a]
    exact (Set.ext_iff.mp upwardClosure_singletons_gateState X).symm
  · rw [gateScenario1_alphaEff_b, mem_alphaEff_iff_exists_actualEff, gateScenario2_def,
      gateOutcome2_eq_aux, gateOutcomeAux_actualEff_b]
    exact (Set.ext_iff.mp upwardClosure_univ_gateState X).symm
  · rw [gateScenario1_alphaEff_univ, mem_alphaEff_iff_exists_actualEff, gateScenario2_def,
      gateOutcome2_eq_aux, gateOutcomeAux_actualEff_univ]
    exact (Set.ext_iff.mp upwardClosure_singletons_gateState X).symm

/-- Non-monotonicity of actual powers in `gateScenario2`: `{.w1}` is an actual power of `{.a}` at
`s` and `{.w1} ⊆ Set.univ`, yet `Set.univ` is not an actual power of `{.a}` at `s`. -/
theorem gateScenario2_actualEff_not_mono (s : GateState) :
    {.w1} ∈ gateScenario2.actualEff {.a} s ∧
      ({.w1} : Set GateState) ⊆ Set.univ ∧
      Set.univ ∉ gateScenario2.actualEff {.a} s := by
  rw [gateScenario2_actualEff_a]
  refine ⟨by simp, Set.subset_univ _, ?_⟩
  rintro (h1 | h2)
  · have hw2 : GateState.w2 ∈ ({.w1} : Set GateState) := h1 ▸ trivial
    simp at hw2
  · have hw1 : GateState.w1 ∈ ({.w2} : Set GateState) := h2 ▸ trivial
    simp at hw1

/-- Although `gateScenario1` and `gateScenario2` have identical alpha-effectivity functions, their
actual-effectivity functions differ (witnessed by `Set.univ` for coalition `{.a}`). -/
theorem gateScenario1_actualEff_ne_gateScenario2_actualEff :
    gateScenario1.actualEff ≠ gateScenario2.actualEff := by
  intro hEq
  have hmem : (Set.univ : Set GateState) ∈ gateScenario1.actualEff {.a} .w1 := by
    rw [gateScenario1_actualEff_a]; simp
  rw [hEq] at hmem
  exact (gateScenario2_actualEff_not_mono .w1).2.2 hmem

/-! ### Inhabitation and separation of all eight frame classes over two agents -/

private lemma toActualNeighborhoodFrame_isACRepresentative_of_isGCGF
    {AG : Type u} {ST : Type v} {AC : Type w} {AF : ActionFrame AG ST AC} (h : AF.IsGCGF) :
    AF.toActualNeighborhoodFrame.IsACRepresentative := by
  rw [ActualNeighborhoodFrame.isACRepresentative_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ActualNeighborhoodFrame.hasEmptyCoalitionTriviality_iff]
    rintro s ⟨X₀, hX₀⟩
    rw [ActionFrame.toActualNeighborhoodFrame_nbhd] at hX₀ ⊢
    rcases (ActionFrame.mem_actualEff_iff AF ∅ s X₀).mp hX₀ with ⟨σ₀, _, rfl⟩
    refine ⟨AF.out ∅ s σ₀, Set.Subset.antisymm (fun Y hY ↦ ?_) (Set.singleton_subset_iff.mpr hX₀)⟩
    rcases (ActionFrame.mem_actualEff_iff AF ∅ s Y).mp hY with ⟨σ, _, rfl⟩
    rw [Subsingleton.elim σ σ₀]; rfl
  · rw [ActualNeighborhoodFrame.isLive_iff]
    intro s C hEmpty
    rw [ActionFrame.toActualNeighborhoodFrame_nbhd, ActionFrame.mem_actualEff_iff] at hEmpty
    rcases hEmpty with ⟨σ, hσ, hout⟩
    exact Set.not_nonempty_empty (hout ▸ h.satisfiesODA.out_nonempty_of_mem_av hσ)
  · rw [ActualNeighborhoodFrame.hasPowerInclusion_iff]
    intro s C D hCD X hX
    rw [ActionFrame.toActualNeighborhoodFrame_nbhd] at hX ⊢
    rcases (ActionFrame.mem_actualEff_iff AF D s X).mp hX with ⟨σD, hσD, rfl⟩
    exact ⟨AF.out C s (restrictJointAction hCD σD),
      ActionFrame.out_mem_actualEff (h.restrictJointAction_mem_av hCD hσD), h.out_mono hCD rfl⟩
  · rw [ActualNeighborhoodFrame.hasPowerDecomposition_iff]
    intro s C D hCD X hX
    rw [ActionFrame.toActualNeighborhoodFrame_nbhd] at hX ⊢
    rcases (ActionFrame.mem_actualEff_iff AF C s X).mp hX with ⟨σC, _, rfl⟩
    refine ⟨{Y : Set ST | ∃ σD ∈ AF.av D s, restrictJointAction hCD σD = σC ∧ AF.out D s σD = Y},
      fun _ ⟨σD, hσD, _, hY⟩ ↦ hY ▸ ActionFrame.out_mem_actualEff hσD, Set.Subset.antisymm ?_ ?_⟩
    · intro t ht
      rcases h.mem_out_iff_av_univ.mp ht with ⟨σ, hσ, hresC, htσ⟩
      let σD := restrictJointAction (Set.subset_univ D) σ
      exact Set.mem_sUnion.mpr ⟨AF.out D s σD, ⟨σD, h.restrictJointAction_mem_av _ hσ,
        by rw [restrictJointAction_restrictJointAction, hresC], rfl⟩,
        h.out_mono (Set.subset_univ D) rfl htσ⟩
    · exact Set.sUnion_subset fun _ ⟨σD, _, hresD, hY⟩ ↦ hY ▸ h.out_mono hCD hresD

private lemma toActualNeighborhoodFrame_isACSerial_iff {AG : Type u} {ST : Type v} {AC : Type w}
    (AF : ActionFrame AG ST AC) :
    AF.toActualNeighborhoodFrame.IsACSerial ↔ AF.IsSerial := by
  rw [ActualNeighborhoodFrame.isACSerial_iff, ActionFrame.isSerial_iff]
  simp only [ActionFrame.toActualNeighborhoodFrame_nbhd]
  exact ⟨fun h C s ↦ let ⟨_, σ, hσ, _⟩ := h s C; ⟨σ, hσ⟩,
    fun h s C ↦ let ⟨σ, hσ⟩ := h C s; ⟨AF.out C s σ, ActionFrame.out_mem_actualEff hσ⟩⟩

private lemma toActualNeighborhoodFrame_isACDeterministic_iff
    {AG : Type u} {ST : Type v} {AC : Type w} (AF : ActionFrame AG ST AC) :
    AF.toActualNeighborhoodFrame.IsACDeterministic ↔ AF.IsDeterministic := by
  rw [ActualNeighborhoodFrame.isACDeterministic_iff, ActionFrame.isDeterministic_iff]
  simp only [ActionFrame.toActualNeighborhoodFrame_nbhd, ActionFrame.mem_actualEff_iff]
  exact ⟨fun h s σ hσ ↦ h s (AF.out Set.univ s σ) ⟨σ, hσ, rfl⟩,
    fun h s _ ⟨σ, hσ, hX⟩ ↦ hX ▸ h s hσ⟩

private lemma toActualNeighborhoodFrame_isACIndependent_of_isGCGF
    {AG : Type u} {ST : Type v} {AC : Type w} {AF : ActionFrame AG ST AC}
    (hGCGF : AF.IsGCGF) (hInd : AF.IsIndependent) :
    AF.toActualNeighborhoodFrame.IsACIndependent := by
  rw [ActualNeighborhoodFrame.isACIndependent_iff]
  intro s C D hCD X hX Y hY
  rw [ActionFrame.toActualNeighborhoodFrame_nbhd] at hX hY ⊢
  rcases (ActionFrame.mem_actualEff_iff AF C s X).mp hX with ⟨σC, hσC, rfl⟩
  rcases (ActionFrame.mem_actualEff_iff AF D s Y).mp hY with ⟨σD, hσD, rfl⟩
  refine ⟨AF.out (C ∪ D) s (unionJointAction σC σD),
    ActionFrame.out_mem_actualEff (hInd s hCD hσC hσD), Set.subset_inter
      (hGCGF.out_mono Set.subset_union_left (restrictJointAction_unionJointAction_left σC σD))
      (hGCGF.out_mono Set.subset_union_right
        (restrictJointAction_unionJointAction_right hCD σC σD))⟩

/-- Grand-coalition outcome function on two agents (`GateAgent`), four states (`Fin 4`), and
Boolean actions (`Bool`) toggling seriality at state `1`, independence at state `2`, and
determinism at state `3` according to `X : FrameClass`. -/
def canonicalTwoAgentOutcome (X : FrameClass) (s : Fin 4)
    (σ : JointAction (Set.univ : Set GateAgent) Bool) : Set (Fin 4) :=
  match s with
  | ⟨0, _⟩ => {0}
  | ⟨1, _⟩ => if X.hasS then {0} else ∅
  | ⟨2, _⟩ =>
      if X.hasI then {0}
      else match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
        | false, false => {0}
        | true, true => {1}
        | _, _ => ∅
  | ⟨3, _⟩ => if X.hasD then {0} else {0, 3}

theorem canonicalTwoAgentOutcome_def (X : FrameClass) (s : Fin 4)
    (σ : JointAction (Set.univ : Set GateAgent) Bool) :
    canonicalTwoAgentOutcome X s σ =
      match s with
      | ⟨0, _⟩ => {0}
      | ⟨1, _⟩ => if X.hasS then {0} else ∅
      | ⟨2, _⟩ =>
          if X.hasI then {0}
          else match σ ⟨.a, trivial⟩, σ ⟨.b, trivial⟩ with
            | false, false => {0}
            | true, true => {1}
            | _, _ => ∅
      | ⟨3, _⟩ => if X.hasD then {0} else {0, 3} := rfl

/-- Canonical two-agent general concurrent game frame over `GateAgent` and `Fin 4` inhabiting and
characterizing the exact combination of seriality, independence, and determinism encoded by `X`. -/
def canonicalTwoAgentGCGF (X : FrameClass) : ActionFrame GateAgent (Fin 4) Bool :=
  ActionFrame.ofGrandOutcome (canonicalTwoAgentOutcome X)

theorem canonicalTwoAgentGCGF_def (X : FrameClass) :
    canonicalTwoAgentGCGF X = ActionFrame.ofGrandOutcome (canonicalTwoAgentOutcome X) := rfl

/-- Every `canonicalTwoAgentGCGF X` is a general concurrent game frame. -/
theorem canonicalTwoAgentGCGF_isGCGF (X : FrameClass) :
    (canonicalTwoAgentGCGF X).IsGCGF :=
  ActionFrame.isGCGF_ofGrandOutcome (canonicalTwoAgentOutcome X)

/-- `canonicalTwoAgentGCGF X` is serial if and only if `X.hasS = true`. -/
theorem canonicalTwoAgentGCGF_isSerial_iff (X : FrameClass) :
    (canonicalTwoAgentGCGF X).IsSerial ↔ X.hasS = true := by
  rw [canonicalTwoAgentGCGF_def, ofGrandOutcome_isSerial_iff]
  constructor
  · intro h
    rcases h 1 with ⟨σ, hne⟩
    cases hS : X.hasS
    · simp [canonicalTwoAgentOutcome, hS] at hne
    · rfl
  · intro hS s
    rcases fin4_cases s with rfl | rfl | rfl | rfl
    · exact ⟨grandPair false false, 0, by simp [canonicalTwoAgentOutcome]⟩
    · exact ⟨grandPair false false, 0, by simp [canonicalTwoAgentOutcome, hS]⟩
    · cases hI : X.hasI <;> exact ⟨grandPair false false, 0, by simp [canonicalTwoAgentOutcome, hI]⟩
    · cases hD : X.hasD <;> exact ⟨grandPair false false, 0, by simp [canonicalTwoAgentOutcome, hD]⟩

/-- `canonicalTwoAgentGCGF X` satisfies independence of agents if and only if `X.hasI = true`. -/
theorem canonicalTwoAgentGCGF_isIndependent_iff (X : FrameClass) :
    (canonicalTwoAgentGCGF X).IsIndependent ↔ X.hasI = true := by
  rw [canonicalTwoAgentGCGF_def, ofGrandOutcome_gateAgent_isIndependent_iff]
  constructor
  · intro h
    cases hI : X.hasI
    · exfalso
      have hff : (canonicalTwoAgentOutcome X 2 (grandPair false false)).Nonempty :=
        ⟨0, by simp [canonicalTwoAgentOutcome, hI]⟩
      have htt : (canonicalTwoAgentOutcome X 2 (grandPair true true)).Nonempty :=
        ⟨1, by simp [canonicalTwoAgentOutcome, hI]⟩
      have hft := h 2 false true true false hff htt
      simp [canonicalTwoAgentOutcome, hI] at hft
    · rfl
  · intro hI s x _ y y' hxy' _
    rcases fin4_cases s with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [canonicalTwoAgentOutcome]⟩
    · cases hS : X.hasS
      · simp [canonicalTwoAgentOutcome, hS] at hxy'
      · exact ⟨0, by simp [canonicalTwoAgentOutcome, hS]⟩
    · exact ⟨0, by simp [canonicalTwoAgentOutcome, hI]⟩
    · cases hD : X.hasD <;> exact ⟨0, by simp [canonicalTwoAgentOutcome, hD]⟩

/-- `canonicalTwoAgentGCGF X` is deterministic if and only if `X.hasD = true`. -/
theorem canonicalTwoAgentGCGF_isDeterministic_iff (X : FrameClass) :
    (canonicalTwoAgentGCGF X).IsDeterministic ↔ X.hasD = true := by
  rw [canonicalTwoAgentGCGF_def, ofGrandOutcome_isDeterministic_iff]
  constructor
  · intro h
    cases hD : X.hasD
    · exfalso
      have hne : (canonicalTwoAgentOutcome X 3 (grandPair false false)).Nonempty :=
        ⟨0, by simp [canonicalTwoAgentOutcome, hD]⟩
      rcases h 3 (grandPair false false) hne with ⟨t, ht⟩
      simp only [canonicalTwoAgentOutcome, hD, Bool.false_eq_true, ↓reduceIte] at ht
      have h0 : (0 : Fin 4) ∈ ({t} : Set (Fin 4)) := ht ▸ Set.mem_insert 0 {3}
      have h3 : (3 : Fin 4) ∈ ({t} : Set (Fin 4)) := ht ▸ Set.mem_insert_of_mem 0 rfl
      simp only [Set.mem_singleton_iff] at h0 h3
      exact absurd (h0.trans h3.symm) (by decide)
    · rfl
  · intro hD s σ hne
    rcases fin4_cases s with rfl | rfl | rfl | rfl
    · exact ⟨0, by simp [canonicalTwoAgentOutcome]⟩
    · cases hS : X.hasS
      · simp [canonicalTwoAgentOutcome, hS] at hne
      · exact ⟨0, by simp [canonicalTwoAgentOutcome, hS]⟩
    · cases hI : X.hasI
      · rw [eq_grandPair σ] at hne ⊢
        generalize σ ⟨.a, trivial⟩ = x, σ ⟨.b, trivial⟩ = y at hne ⊢
        cases x <;> cases y
        · exact ⟨0, by simp [canonicalTwoAgentOutcome, hI]⟩
        · simp [canonicalTwoAgentOutcome, hI] at hne
        · simp [canonicalTwoAgentOutcome, hI] at hne
        · exact ⟨1, by simp [canonicalTwoAgentOutcome, hI]⟩
      · exact ⟨0, by simp [canonicalTwoAgentOutcome, hI]⟩
    · exact ⟨0, by simp [canonicalTwoAgentOutcome, hD]⟩

private lemma canonicalTwoAgentGCGF_isXFrame_iff (X Y : FrameClass) :
    (canonicalTwoAgentGCGF X).IsXFrame Y ↔
      (Y.hasS = true → X.hasS = true) ∧
      (Y.hasI = true → X.hasI = true) ∧
      (Y.hasD = true → X.hasD = true) := by
  rw [ActionFrame.isXFrame_iff, canonicalTwoAgentGCGF_isSerial_iff,
    canonicalTwoAgentGCGF_isIndependent_iff, canonicalTwoAgentGCGF_isDeterministic_iff]
  exact and_iff_right (canonicalTwoAgentGCGF_isGCGF X)

/-- Every frame class `X : FrameClass` is inhabited on two agents by `canonicalTwoAgentGCGF X`. -/
theorem canonicalTwoAgentGCGF_isXFrame (X : FrameClass) :
    (canonicalTwoAgentGCGF X).IsXFrame X :=
  (canonicalTwoAgentGCGF_isXFrame_iff X X).mpr ⟨id, id, id⟩

private lemma not_bool_imp_symm {X Y : FrameClass} (hXY : X ≠ Y)
    (hYX : (Y.hasS = true → X.hasS = true) ∧
      (Y.hasI = true → X.hasI = true) ∧ (Y.hasD = true → X.hasD = true)) :
    ¬ ((X.hasS = true → Y.hasS = true) ∧
      (X.hasI = true → Y.hasI = true) ∧ (X.hasD = true → Y.hasD = true)) := by
  intro hXY_imp
  apply hXY
  apply FrameClass.equivBoolTriple.injective
  rw [FrameClass.equivBoolTriple_apply, FrameClass.equivBoolTriple_apply,
    Bool.eq_iff_iff.mpr ⟨hXY_imp.1, hYX.1⟩,
    Bool.eq_iff_iff.mpr ⟨hXY_imp.2.1, hYX.2.1⟩,
    Bool.eq_iff_iff.mpr ⟨hXY_imp.2.2, hYX.2.2⟩]

/-- Pairwise distinctness of all eight general concurrent game frame classes over two agents: for
any `X ≠ Y` in `FrameClass`, there is a two-agent general concurrent game frame belonging to
exactly one of `IsXFrame X` and `IsXFrame Y`. -/
theorem exists_twoAgent_gcgf_separating {X Y : FrameClass} (hXY : X ≠ Y) :
    ∃ G : ActionFrame GateAgent (Fin 4) Bool,
      G.IsGCGF ∧ (G.IsXFrame X ↔ ¬ G.IsXFrame Y) := by
  by_cases hYX : (Y.hasS = true → X.hasS = true) ∧
      (Y.hasI = true → X.hasI = true) ∧ (Y.hasD = true → X.hasD = true)
  · refine ⟨canonicalTwoAgentGCGF Y, canonicalTwoAgentGCGF_isGCGF Y, ?_⟩
    simp [canonicalTwoAgentGCGF_isXFrame Y,
      (canonicalTwoAgentGCGF_isXFrame_iff Y X).not.mpr (not_bool_imp_symm hXY hYX)]
  · refine ⟨canonicalTwoAgentGCGF X, canonicalTwoAgentGCGF_isGCGF X, ?_⟩
    simp [canonicalTwoAgentGCGF_isXFrame X, (canonicalTwoAgentGCGF_isXFrame_iff X Y).not.mpr hYX]

/-- The induced actual neighborhood frame of `canonicalTwoAgentGCGF X` is
$\mathrm{AC}$-representative for every `X : FrameClass`. -/
theorem canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACRepresentative (X : FrameClass) :
    (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.IsACRepresentative :=
  toActualNeighborhoodFrame_isACRepresentative_of_isGCGF (canonicalTwoAgentGCGF_isGCGF X)

/-- The induced actual neighborhood frame of `canonicalTwoAgentGCGF X` is $\mathrm{AC}$-serial if
and only if `X.hasS = true`. -/
theorem canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACSerial_iff (X : FrameClass) :
    (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.IsACSerial ↔ X.hasS = true :=
  (toActualNeighborhoodFrame_isACSerial_iff (canonicalTwoAgentGCGF X)).trans
    (canonicalTwoAgentGCGF_isSerial_iff X)

/-- The induced actual neighborhood frame of `canonicalTwoAgentGCGF X` is $\mathrm{AC}$-independent
if and only if `X.hasI = true`. -/
theorem canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACIndependent_iff (X : FrameClass) :
    (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.IsACIndependent ↔ X.hasI = true := by
  constructor
  · intro hACInd
    cases hI : X.hasI
    · exfalso
      have h0a : ({0} : Set (Fin 4)) ∈
          (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.nbhd {.a} 2 := by
        rw [ActionFrame.toActualNeighborhoodFrame_nbhd, canonicalTwoAgentGCGF_def,
          ofGrandOutcome_gateAgent_mem_actualEff_a_iff]
        refine ⟨⟨0, rfl⟩, false, ?_⟩
        ext t; constructor
        · rintro ⟨y, hy⟩; cases y
          · simpa [canonicalTwoAgentOutcome, hI] using hy
          · simp [canonicalTwoAgentOutcome, hI] at hy
        · rintro rfl; exact ⟨false, by simp [canonicalTwoAgentOutcome, hI]⟩
      have h1b : ({1} : Set (Fin 4)) ∈
          (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.nbhd {.b} 2 := by
        rw [ActionFrame.toActualNeighborhoodFrame_nbhd, canonicalTwoAgentGCGF_def,
          ofGrandOutcome_gateAgent_mem_actualEff_b_iff]
        refine ⟨⟨1, rfl⟩, true, ?_⟩
        ext t; constructor
        · rintro ⟨x, hx⟩; cases x
          · simp [canonicalTwoAgentOutcome, hI] at hx
          · simpa [canonicalTwoAgentOutcome, hI] using hx
        · rintro rfl; exact ⟨true, by simp [canonicalTwoAgentOutcome, hI]⟩
      have hdisj : Disjoint ({.a} : Set GateAgent) {.b} := by simp
      rcases (ActualNeighborhoodFrame.isACIndependent_iff _).mp hACInd 2 hdisj
          {0} h0a {1} h1b with ⟨Z, hZ, hZsub⟩
      have hZempty : Z = ∅ := Set.subset_empty_iff.mp fun t ht ↦ by
        rcases hZsub ht with ⟨rfl, h01⟩
        exact absurd h01 (by decide)
      rw [hZempty] at hZ
      exact (canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACRepresentative X).isLive
        2 ({.a} ∪ {.b}) hZ
    · rfl
  · intro hI
    exact toActualNeighborhoodFrame_isACIndependent_of_isGCGF
      (canonicalTwoAgentGCGF_isGCGF X) ((canonicalTwoAgentGCGF_isIndependent_iff X).mpr hI)

/-- The induced actual neighborhood frame of `canonicalTwoAgentGCGF X` is
$\mathrm{AC}$-deterministic if and only if `X.hasD = true`. -/
theorem canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACDeterministic_iff (X : FrameClass) :
    (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.IsACDeterministic ↔ X.hasD = true :=
  (toActualNeighborhoodFrame_isACDeterministic_iff (canonicalTwoAgentGCGF X)).trans
    (canonicalTwoAgentGCGF_isDeterministic_iff X)

private lemma canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame_iff (X Y : FrameClass) :
    (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.IsACXFrame Y ↔
      (Y.hasS = true → X.hasS = true) ∧
      (Y.hasI = true → X.hasI = true) ∧
      (Y.hasD = true → X.hasD = true) := by
  rw [ActualNeighborhoodFrame.isACXFrame_iff,
    canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACSerial_iff,
    canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACIndependent_iff,
    canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACDeterministic_iff]
  exact and_iff_right (canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACRepresentative X)

/-- Every $\mathrm{AC}$-representative `X`-frame class `ActualNeighborhoodFrame.IsACXFrame X` is
inhabited over two agents by `(canonicalTwoAgentGCGF X).toActualNeighborhoodFrame`. -/
theorem canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame (X : FrameClass) :
    (canonicalTwoAgentGCGF X).toActualNeighborhoodFrame.IsACXFrame X :=
  (canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame_iff X X).mpr ⟨id, id, id⟩

/-- Pairwise distinctness of all eight $\mathrm{AC}$-representative actual neighborhood frame
classes over two agents: for any `X ≠ Y` in `FrameClass`, there is a two-agent
$\mathrm{AC}$-representative actual neighborhood frame belonging to exactly one of `IsACXFrame X`
and `IsACXFrame Y`. -/
theorem exists_twoAgent_acnf_separating {X Y : FrameClass} (hXY : X ≠ Y) :
    ∃ NF : ActualNeighborhoodFrame GateAgent (Fin 4),
      NF.IsACRepresentative ∧ (NF.IsACXFrame X ↔ ¬ NF.IsACXFrame Y) := by
  by_cases hYX : (Y.hasS = true → X.hasS = true) ∧
      (Y.hasI = true → X.hasI = true) ∧ (Y.hasD = true → X.hasD = true)
  · refine ⟨(canonicalTwoAgentGCGF Y).toActualNeighborhoodFrame,
      canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACRepresentative Y, ?_⟩
    simp [canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame Y,
      (canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame_iff Y X).not.mpr
        (not_bool_imp_symm hXY hYX)]
  · refine ⟨(canonicalTwoAgentGCGF X).toActualNeighborhoodFrame,
      canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACRepresentative X, ?_⟩
    simp [canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame X,
      (canonicalTwoAgentGCGF_toActualNeighborhoodFrame_isACXFrame_iff X Y).not.mpr hYX]

/-! ### Three-agent non-sufficiency counterexample -/

/-- Three-agent actual neighborhood frame over `Fin 3` and `Fin 4` demonstrating that the two-agent
$\mathrm{AC}$-representation conditions (`IsACRepresentative`, `IsACSerial`, and `IsACIndependent`)
do not suffice once three agents are present because overlapping coalitions `{0, 1}` and `{0, 2}`
impose incompatible witness constraints along `{0}`. -/
noncomputable def threeAgentCounterexampleNF : ActualNeighborhoodFrame (Fin 3) (Fin 4) where
  nbhd C _ := by
    classical
    exact
      if C = {0} then {{0, 1, 2}, {0, 1, 3}}
      else if C = {0, 1} then {{0, 1, 2}, {0}, {1}, {3}}
      else if C = {0, 2} then {{0, 1, 3}, {0}, {1}, {2}}
      else if C = Set.univ then {{0, 1}, {0}, {1}, {2}, {3}}
      else {Set.univ}

theorem threeAgentCounterexampleNF_def (C : Set (Fin 3)) (s : Fin 4)
    [Decidable (C = {0})] [Decidable (C = {0, 1})]
    [Decidable (C = {0, 2})] [Decidable (C = Set.univ)] :
    threeAgentCounterexampleNF.nbhd C s =
      if C = {0} then {{0, 1, 2}, {0, 1, 3}}
      else if C = {0, 1} then {{0, 1, 2}, {0}, {1}, {3}}
      else if C = {0, 2} then {{0, 1, 3}, {0}, {1}, {2}}
      else if C = Set.univ then {{0, 1}, {0}, {1}, {2}, {3}}
      else {Set.univ} := by
  unfold threeAgentCounterexampleNF; dsimp only; split_ifs <;> rfl

private lemma fin3_coalition_cases (C : Set (Fin 3)) :
    (0 : Fin 3) ∉ C ∨ C = {0} ∨ C = {0, 1} ∨ C = {0, 2} ∨ C = Set.univ := by
  classical
  by_cases h0 : (0 : Fin 3) ∈ C
  · right
    by_cases h1 : (1 : Fin 3) ∈ C <;> by_cases h2 : (2 : Fin 3) ∈ C
    · right; right; right; ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0, h1, h2]
    · right; left; ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0, h1, h2]
    · right; right; left; ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0, h1, h2]
    · left; ext x; rcases fin3_cases x with rfl | rfl | rfl <;> simp [h0, h1, h2]
  · exact Or.inl h0

@[simp]
theorem threeAgentCounterexampleNF_nbhd_zero (s : Fin 4) :
    threeAgentCounterexampleNF.nbhd {0} s = {{0, 1, 2}, {0, 1, 3}} := by
  classical rw [threeAgentCounterexampleNF_def]; simp

@[simp]
theorem threeAgentCounterexampleNF_nbhd_zero_one (s : Fin 4) :
    threeAgentCounterexampleNF.nbhd {0, 1} s = {{0, 1, 2}, {0}, {1}, {3}} := by
  classical
  have hne0 : ({0, 1} : Set (Fin 3)) ≠ {0} := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_insert_of_mem 0 rfl
    simp at h1
  rw [threeAgentCounterexampleNF_def]; simp [hne0]

@[simp]
theorem threeAgentCounterexampleNF_nbhd_zero_two (s : Fin 4) :
    threeAgentCounterexampleNF.nbhd {0, 2} s = {{0, 1, 3}, {0}, {1}, {2}} := by
  classical
  have hne0 : ({0, 2} : Set (Fin 3)) ≠ {0} := fun h ↦ by
    have h2 : (2 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ Set.mem_insert_of_mem 0 rfl
    simp at h2
  have hne01 : ({0, 2} : Set (Fin 3)) ≠ {0, 1} := fun h ↦ by
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ Set.mem_insert_of_mem 0 rfl
    simp at h2
  rw [threeAgentCounterexampleNF_def]; simp [hne0, hne01]

@[simp]
theorem threeAgentCounterexampleNF_nbhd_univ (s : Fin 4) :
    threeAgentCounterexampleNF.nbhd Set.univ s = {{0, 1}, {0}, {1}, {2}, {3}} := by
  classical
  have hne0 : (Set.univ : Set (Fin 3)) ≠ {0} := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := h ▸ trivial; simp at h1
  have hne01 : (Set.univ : Set (Fin 3)) ≠ {0, 1} := fun h ↦ by
    have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := h ▸ trivial; simp at h2
  have hne02 : (Set.univ : Set (Fin 3)) ≠ {0, 2} := fun h ↦ by
    have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := h ▸ trivial; simp at h1
  rw [threeAgentCounterexampleNF_def]; simp [hne0, hne01, hne02]

/-- Every coalition omitting agent `0` has `{Set.univ}` as its actual neighborhood in
`threeAgentCounterexampleNF`. -/
theorem threeAgentCounterexampleNF_nbhd_of_zero_notMem {C : Set (Fin 3)} (h0 : (0 : Fin 3) ∉ C)
    (s : Fin 4) : threeAgentCounterexampleNF.nbhd C s = {Set.univ} := by
  classical
  rw [threeAgentCounterexampleNF_def]
  simp [show C ≠ {0} from fun h ↦ h0 (h ▸ rfl),
    show C ≠ {0, 1} from fun h ↦ h0 (h ▸ Set.mem_insert 0 {1}),
    show C ≠ {0, 2} from fun h ↦ h0 (h ▸ Set.mem_insert 0 {2}),
    show C ≠ Set.univ from fun h ↦ h0 (h ▸ trivial)]

private lemma insert_ne_empty_set {α : Type*} (a : α) (s : Set α) : insert a s ≠ ∅ :=
  (Set.insert_nonempty a s).ne_empty

private lemma threeAgentCounterexampleNF_isLive : threeAgentCounterexampleNF.IsLive := by
  rw [ActualNeighborhoodFrame.isLive_iff]
  intro s C hEmpty
  rcases fin3_coalition_cases C with h0 | rfl | rfl | rfl | rfl
  · rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0 s] at hEmpty
    exact Set.empty_ne_univ (Set.mem_singleton_iff.mp hEmpty)
  all_goals simp [@eq_comm _ (∅ : Set (Fin 4)), insert_ne_empty_set] at hEmpty

private lemma pair_01_sub_012 : ({0, 1} : Set (Fin 4)) ⊆ {0, 1, 2} :=
  Set.insert_subset_iff.mpr ⟨by simp, by simp⟩

private lemma pair_01_sub_013 : ({0, 1} : Set (Fin 4)) ⊆ {0, 1, 3} :=
  Set.insert_subset_iff.mpr ⟨by simp, by simp⟩

private lemma threeAgentCounterexampleNF_hasPowerInclusion :
    threeAgentCounterexampleNF.HasPowerInclusion := by
  rw [ActualNeighborhoodFrame.hasPowerInclusion_iff]
  intro s C D hCD X hX
  by_cases hEq : C = D
  · subst hEq; exact ⟨X, hX, Set.Subset.rfl⟩
  · rcases fin3_coalition_cases C with h0C | rfl | rfl | rfl | rfl
    · rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0C s]
      exact ⟨Set.univ, rfl, Set.subset_univ X⟩
    · have h0D : (0 : Fin 3) ∈ D := hCD rfl
      rcases fin3_coalition_cases D with h0notD | rfl | rfl | rfl | rfl
      · exact False.elim (h0notD h0D)
      · exact False.elim (hEq rfl)
      · rw [threeAgentCounterexampleNF_nbhd_zero_one] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact ⟨{0, 1, 2}, by simp, Set.Subset.rfl⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
        · exact ⟨{0, 1, 3}, by simp, by simp⟩
      · rw [threeAgentCounterexampleNF_nbhd_zero_two] at hX
        rcases hX with rfl | rfl | rfl | rfl
        · exact ⟨{0, 1, 3}, by simp, Set.Subset.rfl⟩
        · exact ⟨{0, 1, 3}, by simp, by simp⟩
        · exact ⟨{0, 1, 3}, by simp, by simp⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
      · rw [threeAgentCounterexampleNF_nbhd_univ] at hX
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · exact ⟨{0, 1, 2}, by simp, pair_01_sub_012⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
        · exact ⟨{0, 1, 3}, by simp, by simp⟩
    · have h0D : (0 : Fin 3) ∈ D := hCD (Set.mem_insert 0 {1})
      have h1D : (1 : Fin 3) ∈ D := hCD (Set.mem_insert_of_mem 0 rfl)
      rcases fin3_coalition_cases D with h0notD | rfl | rfl | rfl | rfl
      · exact False.elim (h0notD h0D)
      · simp at h1D
      · exact False.elim (hEq rfl)
      · simp at h1D
      · rw [threeAgentCounterexampleNF_nbhd_univ] at hX
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · exact ⟨{0, 1, 2}, by simp, pair_01_sub_012⟩
        · exact ⟨{0}, by simp, Set.Subset.rfl⟩
        · exact ⟨{1}, by simp, Set.Subset.rfl⟩
        · exact ⟨{0, 1, 2}, by simp, by simp⟩
        · exact ⟨{3}, by simp, Set.Subset.rfl⟩
    · have h0D : (0 : Fin 3) ∈ D := hCD (Set.mem_insert 0 {2})
      have h2D : (2 : Fin 3) ∈ D := hCD (Set.mem_insert_of_mem 0 rfl)
      rcases fin3_coalition_cases D with h0notD | rfl | rfl | rfl | rfl
      · exact False.elim (h0notD h0D)
      · simp at h2D
      · simp at h2D
      · exact False.elim (hEq rfl)
      · rw [threeAgentCounterexampleNF_nbhd_univ] at hX
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · exact ⟨{0, 1, 3}, by simp, pair_01_sub_013⟩
        · exact ⟨{0}, by simp, Set.Subset.rfl⟩
        · exact ⟨{1}, by simp, Set.Subset.rfl⟩
        · exact ⟨{2}, by simp, Set.Subset.rfl⟩
        · exact ⟨{0, 1, 3}, by simp, by simp⟩
    · exact False.elim (hEq (Set.univ_subset_iff.mp hCD).symm)

private lemma threeAgentCounterexampleNF_hasPowerDecomposition :
    threeAgentCounterexampleNF.HasPowerDecomposition := by
  rw [ActualNeighborhoodFrame.hasPowerDecomposition_iff]
  intro s C D hCD X hX
  suffices hcov : ∀ t ∈ X, ∃ Z ∈ threeAgentCounterexampleNF.nbhd D s, t ∈ Z ∧ Z ⊆ X by
    refine ⟨{Z ∈ threeAgentCounterexampleNF.nbhd D s | Z ⊆ X}, fun _ hZ ↦ hZ.1,
      Set.Subset.antisymm (fun t ht ↦ ?_) (Set.sUnion_subset fun _ hZ ↦ hZ.2)⟩
    rcases hcov t ht with ⟨Z, hZD, htZ, hZX⟩
    exact Set.mem_sUnion.mpr ⟨Z, ⟨hZD, hZX⟩, htZ⟩
  intro t ht
  by_cases hEq : C = D
  · subst hEq; exact ⟨X, hX, ht, Set.Subset.rfl⟩
  · rcases fin3_coalition_cases D with h0notD | rfl | rfl | rfl | rfl
    · have h0notC : (0 : Fin 3) ∉ C := fun h0C ↦ h0notD (hCD h0C)
      rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0notC s] at hX
      rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0notD s]
      exact ⟨X, hX, ht, Set.Subset.rfl⟩
    · have h0notC : (0 : Fin 3) ∉ C := fun h0C ↦
        hEq (Set.Subset.antisymm hCD (Set.singleton_subset_iff.mpr h0C))
      rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0notC s] at hX
      rcases Set.mem_singleton_iff.mp hX with rfl
      rcases fin4_cases t with rfl | rfl | rfl | rfl
      · exact ⟨{0, 1, 2}, by simp, by simp, Set.subset_univ _⟩
      · exact ⟨{0, 1, 2}, by simp, by simp, Set.subset_univ _⟩
      · exact ⟨{0, 1, 2}, by simp, by simp, Set.subset_univ _⟩
      · exact ⟨{0, 1, 3}, by simp, by simp, Set.subset_univ _⟩
    · have h2notC : (2 : Fin 3) ∉ C := fun h2C ↦ by
        have h2 : (2 : Fin 3) ∈ ({0, 1} : Set (Fin 3)) := hCD h2C; simp at h2
      rcases fin3_coalition_cases C with h0notC | rfl | rfl | rfl | rfl
      · rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0notC s] at hX
        rcases Set.mem_singleton_iff.mp hX with rfl
        rcases fin4_cases t with rfl | rfl | rfl | rfl
        · exact ⟨{0}, by simp, rfl, Set.subset_univ _⟩
        · exact ⟨{1}, by simp, rfl, Set.subset_univ _⟩
        · exact ⟨{0, 1, 2}, by simp, by simp, Set.subset_univ _⟩
        · exact ⟨{3}, by simp, rfl, Set.subset_univ _⟩
      · rw [threeAgentCounterexampleNF_nbhd_zero] at hX
        rcases hX with rfl | rfl
        · exact ⟨{0, 1, 2}, by simp, ht, Set.Subset.rfl⟩
        · refine ⟨{t}, ?_, rfl, Set.singleton_subset_iff.mpr ht⟩
          rcases ht with rfl | rfl | rfl <;> simp
      · exact False.elim (hEq rfl)
      · exact False.elim (h2notC (Set.mem_insert_of_mem 0 rfl))
      · exact False.elim (h2notC trivial)
    · have h1notC : (1 : Fin 3) ∉ C := fun h1C ↦ by
        have h1 : (1 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) := hCD h1C; simp at h1
      rcases fin3_coalition_cases C with h0notC | rfl | rfl | rfl | rfl
      · rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0notC s] at hX
        rcases Set.mem_singleton_iff.mp hX with rfl
        rcases fin4_cases t with rfl | rfl | rfl | rfl
        · exact ⟨{0}, by simp, rfl, Set.subset_univ _⟩
        · exact ⟨{1}, by simp, rfl, Set.subset_univ _⟩
        · exact ⟨{2}, by simp, rfl, Set.subset_univ _⟩
        · exact ⟨{0, 1, 3}, by simp, by simp, Set.subset_univ _⟩
      · rw [threeAgentCounterexampleNF_nbhd_zero] at hX
        rcases hX with rfl | rfl
        · refine ⟨{t}, ?_, rfl, Set.singleton_subset_iff.mpr ht⟩
          rcases ht with rfl | rfl | rfl <;> simp
        · exact ⟨{0, 1, 3}, by simp, ht, Set.Subset.rfl⟩
      · exact False.elim (h1notC (Set.mem_insert_of_mem 0 rfl))
      · exact False.elim (hEq rfl)
      · exact False.elim (h1notC trivial)
    · refine ⟨{t}, ?_, rfl, Set.singleton_subset_iff.mpr ht⟩
      rcases fin4_cases t with rfl | rfl | rfl | rfl <;> simp

/-- `threeAgentCounterexampleNF` is an $\mathrm{AC}$-representative, $\mathrm{AC}$-serial, and
$\mathrm{AC}$-independent actual neighborhood frame (`IsACXFrame .SI`) over three agents. -/
theorem threeAgentCounterexampleNF_isACXFrame_SI :
    threeAgentCounterexampleNF.IsACXFrame .SI := by
  rw [ActualNeighborhoodFrame.isACXFrame_SI]
  have hRep : threeAgentCounterexampleNF.IsACRepresentative := by
    rw [ActualNeighborhoodFrame.isACRepresentative_iff]
    refine ⟨?_, threeAgentCounterexampleNF_isLive,
      threeAgentCounterexampleNF_hasPowerInclusion,
      threeAgentCounterexampleNF_hasPowerDecomposition⟩
    rw [ActualNeighborhoodFrame.hasEmptyCoalitionTriviality_iff]
    exact fun s _ ↦
      ⟨Set.univ, threeAgentCounterexampleNF_nbhd_of_zero_notMem (Set.notMem_empty 0) s⟩
  refine ⟨hRep, ?_, ?_⟩
  · rw [ActualNeighborhoodFrame.isACSerial_iff]
    intro s C
    rcases fin3_coalition_cases C with h0 | rfl | rfl | rfl | rfl
    · rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0 s]; exact ⟨Set.univ, rfl⟩
    · exact ⟨{0, 1, 2}, by simp⟩
    all_goals exact ⟨{0}, by simp⟩
  · rw [ActualNeighborhoodFrame.isACIndependent_iff]
    intro s C D hCD X hX Y hY
    by_cases h0C : (0 : Fin 3) ∈ C
    · have h0notD : (0 : Fin 3) ∉ D := Set.disjoint_left.mp hCD h0C
      rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0notD s] at hY
      rcases Set.mem_singleton_iff.mp hY with rfl
      obtain ⟨t, ht⟩ := threeAgentCounterexampleNF_isLive.nonempty_of_mem hX
      rcases threeAgentCounterexampleNF_hasPowerDecomposition s Set.subset_union_left X hX with
        ⟨Δ, hΔ, hXΔ⟩
      obtain ⟨Z, hZΔ, _⟩ := Set.mem_sUnion.mp (hXΔ ▸ ht)
      exact ⟨Z, hΔ hZΔ, (Set.subset_sUnion_of_mem hZΔ).trans (hXΔ.symm.le.trans (by simp))⟩
    · rw [threeAgentCounterexampleNF_nbhd_of_zero_notMem h0C s] at hX
      rcases Set.mem_singleton_iff.mp hX with rfl
      obtain ⟨t, ht⟩ := threeAgentCounterexampleNF_isLive.nonempty_of_mem hY
      rcases threeAgentCounterexampleNF_hasPowerDecomposition s Set.subset_union_right Y hY with
        ⟨Δ, hΔ, hYΔ⟩
      obtain ⟨Z, hZΔ, _⟩ := Set.mem_sUnion.mp (hYΔ ▸ ht)
      exact ⟨Z, hΔ hZΔ, (Set.subset_sUnion_of_mem hZΔ).trans (hYΔ.symm.le.trans (by simp))⟩

/-- No general concurrent game frame over three agents (`Fin 3`) and four states (`Fin 4`), for any
action alphabet `AC : Type u`, is $\mathrm{AC}$-represented by `threeAgentCounterexampleNF`. -/
theorem not_exists_gcgf_isACRepresentedBy_threeAgentCounterexampleNF :
    ¬ ∃ (AC : Type u) (G : ActionFrame (Fin 3) (Fin 4) AC),
      G.IsGCGF ∧ G.IsACRepresentedBy threeAgentCounterexampleNF := by
  rintro ⟨AC, G, hGCGF, hRep⟩
  let s : Fin 4 := 0
  have h01_nbhd : ({0, 1} : Set (Fin 4)) ∈ threeAgentCounterexampleNF.nbhd Set.univ s := by simp
  rcases hRep.mem_nbhd_iff.mp h01_nbhd with ⟨σ, hσ, hout_univ⟩
  let σ01 := restrictJointAction (Set.subset_univ ({0, 1} : Set (Fin 3))) σ
  let σ02 := restrictJointAction (Set.subset_univ ({0, 2} : Set (Fin 3))) σ
  let σ0 := restrictJointAction (Set.subset_univ ({0} : Set (Fin 3))) σ
  have hout01_eq : G.out {0, 1} s σ01 = {0, 1, 2} := by
    have hmem : G.out {0, 1} s σ01 ∈ threeAgentCounterexampleNF.nbhd {0, 1} s :=
      hRep.mem_nbhd_iff.mpr ⟨σ01, hGCGF.restrictJointAction_mem_av (Set.subset_univ _) hσ, rfl⟩
    have hsub : ({0, 1} : Set (Fin 4)) ⊆ G.out {0, 1} s σ01 :=
      hout_univ ▸ hGCGF.out_mono (Set.subset_univ _) rfl
    rw [threeAgentCounterexampleNF_nbhd_zero_one] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exact absurd (h ▸ hsub (by simp) : (1 : Fin 4) ∈ ({0} : Set (Fin 4))) (by decide)
    · exact absurd (h ▸ hsub (by simp) : (0 : Fin 4) ∈ ({1} : Set (Fin 4))) (by decide)
    · exact absurd (h ▸ hsub (by simp) : (0 : Fin 4) ∈ ({3} : Set (Fin 4))) (by decide)
  have hout02_eq : G.out {0, 2} s σ02 = {0, 1, 3} := by
    have hmem : G.out {0, 2} s σ02 ∈ threeAgentCounterexampleNF.nbhd {0, 2} s :=
      hRep.mem_nbhd_iff.mpr ⟨σ02, hGCGF.restrictJointAction_mem_av (Set.subset_univ _) hσ, rfl⟩
    have hsub : ({0, 1} : Set (Fin 4)) ⊆ G.out {0, 2} s σ02 :=
      hout_univ ▸ hGCGF.out_mono (Set.subset_univ _) rfl
    rw [threeAgentCounterexampleNF_nbhd_zero_two] at hmem
    rcases hmem with h | h | h | h
    · exact h
    · exact absurd (h ▸ hsub (by simp) : (1 : Fin 4) ∈ ({0} : Set (Fin 4))) (by decide)
    · exact absurd (h ▸ hsub (by simp) : (0 : Fin 4) ∈ ({1} : Set (Fin 4))) (by decide)
    · exact absurd (h ▸ hsub (by simp) : (0 : Fin 4) ∈ ({2} : Set (Fin 4))) (by decide)
  have h0_sub_01 : ({0} : Set (Fin 3)) ⊆ {0, 1} := Set.singleton_subset_iff.mpr (by simp)
  have h0_sub_02 : ({0} : Set (Fin 3)) ⊆ {0, 2} := Set.singleton_subset_iff.mpr (by simp)
  have hsub012 : ({0, 1, 2} : Set (Fin 4)) ⊆ G.out {0} s σ0 :=
    hout01_eq ▸ hGCGF.out_mono h0_sub_01 (restrictJointAction_restrictJointAction _ _ _)
  have hsub013 : ({0, 1, 3} : Set (Fin 4)) ⊆ G.out {0} s σ0 :=
    hout02_eq ▸ hGCGF.out_mono h0_sub_02 (restrictJointAction_restrictJointAction _ _ _)
  have hout0_mem : G.out {0} s σ0 ∈ threeAgentCounterexampleNF.nbhd {0} s :=
    hRep.mem_nbhd_iff.mpr ⟨σ0, hGCGF.restrictJointAction_mem_av (Set.subset_univ _) hσ, rfl⟩
  rw [threeAgentCounterexampleNF_nbhd_zero] at hout0_mem
  rcases hout0_mem with h0 | h0
  · exact absurd (h0 ▸ hsub013 (by simp) : (3 : Fin 4) ∈ ({0, 1, 2} : Set (Fin 4))) (by decide)
  · exact absurd (h0 ▸ hsub012 (by simp) : (2 : Fin 4) ∈ ({0, 1, 3} : Set (Fin 4))) (by decide)

/-- Class-level corollary over three agents (`Fin 3`): for every non-deterministic frame-class label
`X : FrameClass` (`X.hasD = false`, i.e., `.eps`, `.S`, `.I`, `.SI`), the class of three-agent
general concurrent game `X`-frames is not $\mathrm{AC}$-represented by `IsACXFrame X`. -/
theorem not_isACRepresentedByClass_threeAgent_of_hasD_eq_false {X : FrameClass}
    (hD : X.hasD = false) :
    ¬ IsACRepresentedByClass.{0, 0} (AG := Fin 3)
        (fun _ _ _ _ AF ↦ AF.IsXFrame X)
        (fun _ _ NF ↦ NF.IsACXFrame X) := by
  intro hClass
  have hSI := (ActualNeighborhoodFrame.isACXFrame_SI threeAgentCounterexampleNF).mp
    threeAgentCounterexampleNF_isACXFrame_SI
  have hNF : threeAgentCounterexampleNF.IsACXFrame X := by
    rw [ActualNeighborhoodFrame.isACXFrame_iff]
    refine ⟨hSI.1, fun _ ↦ hSI.2.1, fun _ ↦ hSI.2.2, fun h ↦ ?_⟩
    rw [hD] at h
    exact absurd h Bool.false_ne_true
  rcases (isACRepresentedByClass_iff _ _).mp hClass with ⟨_, hEnough⟩
  rcases hEnough (Fin 4) threeAgentCounterexampleNF hNF with ⟨AC, _, G, hGX, hRep⟩
  exact not_exists_gcgf_isACRepresentedBy_threeAgentCounterexampleNF ⟨AC, G, hGX.isGCGF, hRep⟩

end Papers.arxiv_2610_15476
