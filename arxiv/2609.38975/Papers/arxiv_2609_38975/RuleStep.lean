module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borja Sierra Miranda, Yunsong Wang, and
   Lukas Zenger, "Proof Theory for Non-Contingency Logic", arXiv:2609.38975,
   https://arxiv.org/abs/2609.38975. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_38975.SequentCalculus

/-!
# Saturation, Sequent Preservation, and Preserving Rule Steps for $\mathrm{NCL}_{\mathbf{G}}$

Formalization of saturated sequents, initial sequents, sequent preservation, and preserving
rule instances for the labelled sequent calculi $\mathrm{NCL}_{\mathbf{G}}$:
- Control saturation `ControlSaturated`, formula saturation `LeftFormulaSaturated`,
  `RightFormulaSaturated`, `FormulaSaturated`, initial sequents `IsInitial` with provability
  `provable_of_isInitial`, and saturated sequents `IsSaturated`.
- Sequent preservation `Sequent.Preserves` (reflexivity, transitivity, variable monotonicity,
  control-closure monotonicity, preservation of initiality) and preserving rule steps `RuleStep`
  (`gpc`, `impL`, `impR`, `nonContL`, `nonContR`) with `RuleStep.hasRightChild`,
  `RuleStep.leftPremise`, `RuleStep.rightPremise`, `RuleStep.preserves_leftPremise`,
  `RuleStep.preserves_rightPremise`, `RuleStep.IsGpc`, `RuleStep.PrincipalLeft`,
  `RuleStep.PrincipalRight`, and premise-saturation lemmas.

## Main declarations

- `ControlSaturated`, `LeftFormulaSaturated`, `RightFormulaSaturated`, `FormulaSaturated`,
  `IsInitial`, `provable_of_isInitial`, `IsSaturated`
- `Sequent.Preserves`, `RuleStep`, `RuleStep.hasRightChild`, `RuleStep.leftPremise`,
  `RuleStep.rightPremise`, `RuleStep.preserves_leftPremise`, `RuleStep.preserves_rightPremise`,
  `RuleStep.IsGpc`, `RuleStep.PrincipalLeft`, `RuleStep.PrincipalRight`

## Source correspondence

- `Conference_Final_Version.tex` (Section 4, Definitions 12–14): control saturation, formula
  saturation, saturated sequents, and preserving rule instances.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_38975

universe u v

/-! ### Saturation and Initial Sequents -/

section SaturationAndInitial

variable {V : Type v} {K : Type u}

/-- A relational control `σ.control` is $\mathbf{G}$-saturated in `σ` iff
`σ.control = σ.closeControl G`. -/
def ControlSaturated [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K) : Prop :=
  σ.control = σ.closeControl G

/-- Definitional expansion of `ControlSaturated`. -/
lemma controlSaturated_def [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    ControlSaturated G σ = (σ.control = σ.closeControl G) := by rfl

/-- Unfolding characterization of `ControlSaturated`. -/
@[simp, grind =] theorem controlSaturated_iff [DecidableEq V] {G : Finset SetRel.PathWord}
    {σ : Sequent V K} :
    ControlSaturated G σ ↔ σ.control = σ.closeControl G := Iff.rfl

/-- Closing the control of `σ` under `G` yields a $\mathbf{G}$-saturated control. -/
theorem controlSaturated_closeSequent [DecidableEq V] (G : Finset SetRel.PathWord)
    (σ : Sequent V K) :
    ControlSaturated G (σ.closeSequent G) := by
  simp

/-- Left-hand formula saturation of a labelled formula `f` in a sequent `σ`. -/
def LeftFormulaSaturated (σ : Sequent V K) (f : LabelledFormula V K) : Prop :=
  match f.formula with
  | .bot => True
  | .var _ => True
  | .imp φ ψ => ⟨f.label, φ⟩ ∈ σ.succ ∨ ⟨f.label, ψ⟩ ∈ σ.ant
  | .nonCont φ =>
      (∀ a ∈ σ.control, a.lhs = f.label → ⟨a.rhs, φ⟩ ∈ σ.ant) ∨
        (∀ a ∈ σ.control, a.lhs = f.label → ⟨a.rhs, φ⟩ ∈ σ.succ)

/-- Definitional expansion of `LeftFormulaSaturated`. -/
lemma leftFormulaSaturated_def (σ : Sequent V K) (f : LabelledFormula V K) :
    LeftFormulaSaturated σ f =
      match f.formula with
      | .bot => True
      | .var _ => True
      | .imp φ ψ => ⟨f.label, φ⟩ ∈ σ.succ ∨ ⟨f.label, ψ⟩ ∈ σ.ant
      | .nonCont φ =>
          (∀ a ∈ σ.control, a.lhs = f.label → ⟨a.rhs, φ⟩ ∈ σ.ant) ∨
            (∀ a ∈ σ.control, a.lhs = f.label → ⟨a.rhs, φ⟩ ∈ σ.succ) := by rfl

/-- Falsum on the left is automatically formula-saturated. -/
@[simp, grind =] theorem leftFormulaSaturated_bot {σ : Sequent V K} {x : V} :
    LeftFormulaSaturated σ ⟨x, .bot⟩ ↔ True := Iff.rfl

/-- A propositional variable on the left is automatically formula-saturated. -/
@[simp, grind =] theorem leftFormulaSaturated_var {σ : Sequent V K} {x : V} {k : K} :
    LeftFormulaSaturated σ ⟨x, .var k⟩ ↔ True := Iff.rfl

/-- Left-hand saturation characterization for an implication `x : φ → ψ`. -/
@[simp, grind =] theorem leftFormulaSaturated_imp {σ : Sequent V K} {x : V}
    {φ ψ : NclFormula K} :
    LeftFormulaSaturated σ ⟨x, φ.imp ψ⟩ ↔ ⟨x, φ⟩ ∈ σ.succ ∨ ⟨x, ψ⟩ ∈ σ.ant := Iff.rfl

/-- Left-hand saturation characterization for a non-contingency formula `x : K φ`. -/
@[simp, grind =] theorem leftFormulaSaturated_nonCont {σ : Sequent V K} {x : V}
    {φ : NclFormula K} :
    LeftFormulaSaturated σ ⟨x, φ.nonCont⟩ ↔
      (∀ a ∈ σ.control, a.lhs = x → ⟨a.rhs, φ⟩ ∈ σ.ant) ∨
        (∀ a ∈ σ.control, a.lhs = x → ⟨a.rhs, φ⟩ ∈ σ.succ) := Iff.rfl

/-- Left-hand saturation of `x : K φ` expressed via `succFormulae σ.control x φ`. -/
theorem leftFormulaSaturated_nonCont_iff_succFormulae_subset [DecidableEq V] [DecidableEq K]
    {σ : Sequent V K} {x : V} {φ : NclFormula K} :
    LeftFormulaSaturated σ ⟨x, φ.nonCont⟩ ↔
      succFormulae σ.control x φ ⊆ σ.ant ∨ succFormulae σ.control x φ ⊆ σ.succ := by
  rw [leftFormulaSaturated_nonCont]
  simp only [Finset.subset_iff, mem_succFormulae_iff, and_imp]
  constructor
  · rintro (h | h)
    · refine Or.inl fun f ha hf ↦ ?_
      have hmem := h ⟨x, f.label⟩ ha rfl
      have heq : f = ⟨f.label, φ⟩ := by ext <;> simp [hf]
      exact heq ▸ hmem
    · refine Or.inr fun f ha hf ↦ ?_
      have hmem := h ⟨x, f.label⟩ ha rfl
      have heq : f = ⟨f.label, φ⟩ := by ext <;> simp [hf]
      exact heq ▸ hmem
  · rintro (h | h)
    · refine Or.inl fun a ha hal ↦ ?_
      have haeq : a = ⟨x, a.rhs⟩ := by ext <;> simp [hal]
      rw [haeq] at ha
      exact @h ⟨a.rhs, φ⟩ ha rfl
    · refine Or.inr fun a ha hal ↦ ?_
      have haeq : a = ⟨x, a.rhs⟩ := by ext <;> simp [hal]
      rw [haeq] at ha
      exact @h ⟨a.rhs, φ⟩ ha rfl

/-- Right-hand formula saturation of a labelled formula `f` in a sequent `σ`. -/
def RightFormulaSaturated (σ : Sequent V K) (f : LabelledFormula V K) : Prop :=
  match f.formula with
  | .bot => True
  | .var _ => True
  | .imp φ ψ => ⟨f.label, φ⟩ ∈ σ.ant ∧ ⟨f.label, ψ⟩ ∈ σ.succ
  | .nonCont φ =>
      ∃ y z : V, y ≠ z ∧ RelAtom.mk f.label y ∈ σ.control ∧
        RelAtom.mk f.label z ∈ σ.control ∧ ⟨y, φ⟩ ∈ σ.ant ∧ ⟨z, φ⟩ ∈ σ.succ

/-- Definitional expansion of `RightFormulaSaturated`. -/
lemma rightFormulaSaturated_def (σ : Sequent V K) (f : LabelledFormula V K) :
    RightFormulaSaturated σ f =
      match f.formula with
      | .bot => True
      | .var _ => True
      | .imp φ ψ => ⟨f.label, φ⟩ ∈ σ.ant ∧ ⟨f.label, ψ⟩ ∈ σ.succ
      | .nonCont φ =>
          ∃ y z : V, y ≠ z ∧ RelAtom.mk f.label y ∈ σ.control ∧
            RelAtom.mk f.label z ∈ σ.control ∧ ⟨y, φ⟩ ∈ σ.ant ∧ ⟨z, φ⟩ ∈ σ.succ := by rfl

/-- Falsum on the right is automatically formula-saturated. -/
@[simp, grind =] theorem rightFormulaSaturated_bot {σ : Sequent V K} {x : V} :
    RightFormulaSaturated σ ⟨x, .bot⟩ ↔ True := Iff.rfl

/-- A propositional variable on the right is automatically formula-saturated. -/
@[simp, grind =] theorem rightFormulaSaturated_var {σ : Sequent V K} {x : V} {k : K} :
    RightFormulaSaturated σ ⟨x, .var k⟩ ↔ True := Iff.rfl

/-- Right-hand saturation characterization for an implication `x : φ → ψ`. -/
@[simp, grind =] theorem rightFormulaSaturated_imp {σ : Sequent V K} {x : V}
    {φ ψ : NclFormula K} :
    RightFormulaSaturated σ ⟨x, φ.imp ψ⟩ ↔ ⟨x, φ⟩ ∈ σ.ant ∧ ⟨x, ψ⟩ ∈ σ.succ := Iff.rfl

/-- Right-hand saturation characterization for a non-contingency formula `x : K φ`. -/
@[simp, grind =] theorem rightFormulaSaturated_nonCont {σ : Sequent V K} {x : V}
    {φ : NclFormula K} :
    RightFormulaSaturated σ ⟨x, φ.nonCont⟩ ↔
      ∃ y z : V, y ≠ z ∧ RelAtom.mk x y ∈ σ.control ∧
        RelAtom.mk x z ∈ σ.control ∧ ⟨y, φ⟩ ∈ σ.ant ∧ ⟨z, φ⟩ ∈ σ.succ := Iff.rfl

/-- Polarity-indexed formula saturation in `σ` (`isLeft = true` for antecedent, `false` for
succedent). -/
def FormulaSaturated (σ : Sequent V K) (isLeft : Bool) (f : LabelledFormula V K) : Prop :=
  if isLeft then LeftFormulaSaturated σ f else RightFormulaSaturated σ f

/-- Definitional expansion of `FormulaSaturated`. -/
lemma formulaSaturated_def (σ : Sequent V K) (isLeft : Bool) (f : LabelledFormula V K) :
    FormulaSaturated σ isLeft f =
      if isLeft then LeftFormulaSaturated σ f else RightFormulaSaturated σ f := by rfl

/-- Unfolding characterization of `FormulaSaturated`. -/
@[simp, grind =] theorem formulaSaturated_iff {σ : Sequent V K} {isLeft : Bool}
    {f : LabelledFormula V K} :
    FormulaSaturated σ isLeft f ↔
      if isLeft then LeftFormulaSaturated σ f else RightFormulaSaturated σ f := Iff.rfl

/-- Left-polarity specialization of `FormulaSaturated`. -/
theorem formulaSaturated_true {σ : Sequent V K} {f : LabelledFormula V K} :
    FormulaSaturated σ true f ↔ LeftFormulaSaturated σ f := Iff.rfl

/-- Right-polarity specialization of `FormulaSaturated`. -/
theorem formulaSaturated_false {σ : Sequent V K} {f : LabelledFormula V K} :
    FormulaSaturated σ false f ↔ RightFormulaSaturated σ f := Iff.rfl

/-- Initial sequent predicate: either `x : ⊥` appears in `σ.ant`, or some labelled formula `f`
appears in both `σ.ant` and `σ.succ`. -/
def IsInitial (σ : Sequent V K) : Prop :=
  (∃ x : V, ⟨x, .bot⟩ ∈ σ.ant) ∨ (∃ f : LabelledFormula V K, f ∈ σ.ant ∧ f ∈ σ.succ)

/-- Definitional expansion of `IsInitial`. -/
lemma isInitial_def (σ : Sequent V K) :
    IsInitial σ =
      ((∃ x : V, ⟨x, .bot⟩ ∈ σ.ant) ∨
        (∃ f : LabelledFormula V K, f ∈ σ.ant ∧ f ∈ σ.succ)) := by rfl

/-- Unfolding characterization of `IsInitial`. -/
@[simp, grind =] theorem isInitial_iff {σ : Sequent V K} :
    IsInitial σ ↔
      (∃ x : V, ⟨x, .bot⟩ ∈ σ.ant) ∨
        (∃ f : LabelledFormula V K, f ∈ σ.ant ∧ f ∈ σ.succ) := Iff.rfl

/-- Every initial sequent is provable in $\mathrm{NCL}_{\mathbf{G}}$. -/
theorem provable_of_isInitial [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {σ : Sequent V K} (h : IsInitial σ) :
    Provable G σ := by
  rcases σ with ⟨Ω, Γ, Δ⟩
  rcases isInitial_iff.mp h with ⟨x, hx⟩ | ⟨⟨x, φ⟩, hfant, hfsucc⟩
  · have hbot : ProofTree G ⟨Ω, insert ⟨x, .bot⟩ (Γ.erase ⟨x, .bot⟩), Δ⟩ :=
      ProofTree.bot Ω (Γ.erase ⟨x, .bot⟩) Δ x
    rw [Finset.insert_erase hx] at hbot
    exact provable_iff.mpr ⟨hbot⟩
  · have hid : ProofTree G ⟨Ω, insert ⟨x, φ⟩ (Γ.erase ⟨x, φ⟩), insert ⟨x, φ⟩ (Δ.erase ⟨x, φ⟩)⟩ :=
      ProofTree.id Ω (Γ.erase ⟨x, φ⟩) (Δ.erase ⟨x, φ⟩) x φ
    rw [Finset.insert_erase hfant, Finset.insert_erase hfsucc] at hid
    exact provable_iff.mpr ⟨hid⟩

/-- A sequent `σ` is $\mathbf{G}$-saturated iff it is not initial, its control is
$\mathbf{G}$-saturated, every antecedent formula is left-saturated, and every succedent formula is
right-saturated. -/
def IsSaturated [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K) : Prop :=
  ¬ IsInitial σ ∧ ControlSaturated G σ ∧
    (∀ f ∈ σ.ant, LeftFormulaSaturated σ f) ∧
    (∀ f ∈ σ.succ, RightFormulaSaturated σ f)

/-- Definitional expansion of `IsSaturated`. -/
lemma isSaturated_def [DecidableEq V] (G : Finset SetRel.PathWord) (σ : Sequent V K) :
    IsSaturated G σ =
      (¬ IsInitial σ ∧ ControlSaturated G σ ∧
        (∀ f ∈ σ.ant, LeftFormulaSaturated σ f) ∧
        (∀ f ∈ σ.succ, RightFormulaSaturated σ f)) := by rfl

/-- Unfolding characterization of `IsSaturated`. -/
@[simp, grind =] theorem isSaturated_iff [DecidableEq V] {G : Finset SetRel.PathWord}
    {σ : Sequent V K} :
    IsSaturated G σ ↔
      ¬ IsInitial σ ∧ ControlSaturated G σ ∧
        (∀ f ∈ σ.ant, LeftFormulaSaturated σ f) ∧
        (∀ f ∈ σ.succ, RightFormulaSaturated σ f) := Iff.rfl

end SaturationAndInitial

/-! ### Sequent Preservation and Preserving Rule Steps -/

section PreservationAndRuleSteps

variable {V : Type v} {K : Type u}

/-- Componentwise inclusion `σ₁.Preserves σ₂` between sequents:
`σ₁.control ⊆ σ₂.control`, `σ₁.ant ⊆ σ₂.ant`, and `σ₁.succ ⊆ σ₂.succ`. -/
def Sequent.Preserves (σ₁ σ₂ : Sequent V K) : Prop :=
  σ₁.control ⊆ σ₂.control ∧ σ₁.ant ⊆ σ₂.ant ∧ σ₁.succ ⊆ σ₂.succ

/-- Definitional expansion of `Sequent.Preserves`. -/
lemma Sequent.preserves_def (σ₁ σ₂ : Sequent V K) :
    σ₁.Preserves σ₂ =
      (σ₁.control ⊆ σ₂.control ∧ σ₁.ant ⊆ σ₂.ant ∧ σ₁.succ ⊆ σ₂.succ) := by rfl

/-- Unfolding characterization of `Sequent.Preserves`. -/
@[simp, grind =] theorem Sequent.preserves_iff {σ₁ σ₂ : Sequent V K} :
    σ₁.Preserves σ₂ ↔
      σ₁.control ⊆ σ₂.control ∧ σ₁.ant ⊆ σ₂.ant ∧ σ₁.succ ⊆ σ₂.succ := Iff.rfl

/-- Reflexivity of `Sequent.Preserves`. -/
theorem Sequent.Preserves.refl (σ : Sequent V K) : σ.Preserves σ :=
  ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _⟩

/-- Transitivity of `Sequent.Preserves`. -/
theorem Sequent.Preserves.trans {σ₁ σ₂ σ₃ : Sequent V K}
    (h₁ : σ₁.Preserves σ₂) (h₂ : σ₂.Preserves σ₃) :
    σ₁.Preserves σ₃ :=
  ⟨Finset.Subset.trans h₁.1 h₂.1, Finset.Subset.trans h₁.2.1 h₂.2.1,
    Finset.Subset.trans h₁.2.2 h₂.2.2⟩

/-- Preserving sequent inclusion induces inclusion of label variable sets. -/
theorem Sequent.Preserves.vars_subset [DecidableEq V] {σ₁ σ₂ : Sequent V K}
    (h : σ₁.Preserves σ₂) :
    σ₁.vars ⊆ σ₂.vars := by
  intro x hx
  rw [mem_sequent_vars_iff] at hx ⊢
  rcases hx with ⟨a, ha, hax⟩ | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact Or.inl ⟨a, h.1 ha, hax⟩
  · exact Or.inr (Or.inl ⟨f, h.2.1 hf, rfl⟩)
  · exact Or.inr (Or.inr ⟨f, h.2.2 hf, rfl⟩)

private theorem mem_wordRel_map_of_sub {X : Type v} {Y : Type v}
    (R₁ : SetRel X X) (R₂ : SetRel Y Y) (f : X → Y)
    (hR : ∀ u v : X, (u, v) ∈ R₁ → (f u, f v) ∈ R₂)
    (β : SetRel.PathWord) {x y : X} (h : (x, y) ∈ R₁.wordRel β) :
    (f x, f y) ∈ R₂.wordRel β := by
  induction β generalizing x with
  | nil =>
    rw [SetRel.wordRel_nil, SetRel.mem_id] at h ⊢
    exact congrArg f h
  | cons z γ ih =>
    rw [SetRel.wordRel_cons, SetRel.mem_comp] at h
    rw [SetRel.wordRel_cons, SetRel.mem_comp]
    obtain ⟨u, hxu, huy⟩ := h
    refine ⟨f u, ?_, ih huy⟩
    cases z with
    | fwd =>
      rw [SetRel.letterRel_fwd] at hxu ⊢
      exact hR x u hxu
    | bwd =>
      rw [SetRel.letterRel_bwd, SetRel.mem_inv] at hxu ⊢
      exact hR u x hxu

/-- Monotonicity of `Sequent.closeControl` with respect to control and variable inclusion. -/
theorem closeControl_subset_of_control_of_vars [DecidableEq V]
    (G : Finset SetRel.PathWord) {σ₁ σ₂ : Sequent V K}
    (hctrl : σ₁.control ⊆ σ₂.control) (hvars : σ₁.vars ⊆ σ₂.vars) :
    σ₁.closeControl G ⊆ σ₂.closeControl G := by
  intro a ha
  obtain ⟨hx₁, hy₁, hrel⟩ := Sequent.mem_closeControl_iff.mp ha
  obtain ⟨β, hβ, hword⟩ := Sequent.mem_closeRel_iff.mp hrel
  have hx₂ : a.lhs ∈ σ₂.vars := hvars hx₁
  have hy₂ : a.rhs ∈ σ₂.vars := hvars hy₁
  refine Sequent.mem_closeControl_iff.mpr ⟨hx₂, hy₂, Sequent.mem_closeRel_iff.mpr ⟨β, hβ, ?_⟩⟩
  let ι : {z : V // z ∈ σ₁.vars} → {z : V // z ∈ σ₂.vars} := fun z ↦ ⟨z.1, hvars z.2⟩
  have hsub : ∀ u v : {z : V // z ∈ σ₁.vars},
      (u, v) ∈ σ₁.inducedRel → (ι u, ι v) ∈ σ₂.inducedRel := by
    intro u v huv
    rw [Sequent.mem_inducedRel_iff] at huv ⊢
    exact hctrl huv
  exact mem_wordRel_map_of_sub σ₁.inducedRel σ₂.inducedRel ι hsub β hword

/-- Preserving sequent inclusion induces inclusion of $\mathbf{G}$-closed controls. -/
theorem Sequent.Preserves.closeControl_subset [DecidableEq V] (G : Finset SetRel.PathWord)
    {σ₁ σ₂ : Sequent V K} (h : σ₁.Preserves σ₂) :
    σ₁.closeControl G ⊆ σ₂.closeControl G :=
  closeControl_subset_of_control_of_vars G h.1 h.vars_subset

/-- Sequent preservation preserves the initiality property. -/
theorem Sequent.Preserves.isInitial {σ₁ σ₂ : Sequent V K}
    (h : σ₁.Preserves σ₂) (hinit : IsInitial σ₁) :
    IsInitial σ₂ := by
  rcases isInitial_iff.mp hinit with ⟨x, hx⟩ | ⟨f, hfant, hfsucc⟩
  · exact isInitial_iff.mpr (Or.inl ⟨x, h.2.1 hx⟩)
  · exact isInitial_iff.mpr (Or.inr ⟨f, h.2.1 hfant, h.2.2 hfsucc⟩)

/-- Preserving rule instances in $\mathrm{NCL}_{\mathbf{G}}$ with conclusion `τ`, enforcing
non-saturation of the processed control or principal formula occurrence. -/
inductive RuleStep {V : Type v} {K : Type u} [DecidableEq V] [DecidableEq K]
    (G : Finset SetRel.PathWord) (τ : Sequent V K) : Type (max u v)
  /-- Structural GPC saturation step $(\mathsf{r}_{\mathbf{G}})$. -/
  | gpc (hnsat : ¬ ControlSaturated G τ) : RuleStep G τ
  /-- Preserving left implication step $(\to\mathsf{L})$. -/
  | impL {x : V} {φ ψ : NclFormula K} (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant)
      (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩) : RuleStep G τ
  /-- Preserving right implication step $(\to\mathsf{R})$. -/
  | impR {x : V} {φ ψ : NclFormula K} (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ)
      (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩) : RuleStep G τ
  /-- Preserving left non-contingency step $(\K\mathsf{L})$. -/
  | nonContL {x : V} {φ : NclFormula K} (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant)
      (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩) : RuleStep G τ
  /-- Preserving right non-contingency step $(\K\mathsf{R})$ with distinct fresh labels
  `y ≠ z`. -/
  | nonContR {x y z : V} {φ : NclFormula K} (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ)
      (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
      (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) : RuleStep G τ

/-- Whether a rule step is binary (`true` for `impL` and `nonContL`, `false` otherwise). -/
def RuleStep.hasRightChild [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} : RuleStep G τ → Bool
  | .gpc _ => false
  | .impL _ _ => true
  | .impR _ _ => false
  | .nonContL _ _ => true
  | .nonContR _ _ _ _ _ => false

@[simp] theorem RuleStep.hasRightChild_gpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (hnsat : ¬ ControlSaturated G τ) :
    (RuleStep.gpc hnsat : RuleStep G τ).hasRightChild = false := by rfl

@[simp] theorem RuleStep.hasRightChild_impL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impL hmem hnsat : RuleStep G τ).hasRightChild = true := by rfl

@[simp] theorem RuleStep.hasRightChild_impR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impR hmem hnsat : RuleStep G τ).hasRightChild = false := by rfl

@[simp] theorem RuleStep.hasRightChild_nonContL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩) :
    (RuleStep.nonContL hmem hnsat : RuleStep G τ).hasRightChild = true := by rfl

@[simp] theorem RuleStep.hasRightChild_nonContR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x y z : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) :
    (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).hasRightChild = false := by rfl

/-- Left (or sole) preserving premise of a rule step `step : RuleStep G τ`. -/
noncomputable def RuleStep.leftPremise [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} : RuleStep G τ → Sequent V K
  | .gpc _ => τ.closeSequent G
  | .impL (x := x) (φ := φ) _ _ => ⟨τ.control, τ.ant, insert ⟨x, φ⟩ τ.succ⟩
  | .impR (x := x) (φ := φ) (ψ := ψ) _ _ =>
      ⟨τ.control, insert ⟨x, φ⟩ τ.ant, insert ⟨x, ψ⟩ τ.succ⟩
  | .nonContL (x := x) (φ := φ) _ _ =>
      ⟨τ.control, τ.ant ∪ succFormulae τ.control x φ, τ.succ⟩
  | .nonContR (x := x) (y := y) (z := z) (φ := φ) _ _ _ _ _ =>
      ⟨insert ⟨x, y⟩ (insert ⟨x, z⟩ τ.control), insert ⟨y, φ⟩ τ.ant, insert ⟨z, φ⟩ τ.succ⟩

@[simp] theorem RuleStep.leftPremise_gpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (hnsat : ¬ ControlSaturated G τ) :
    (RuleStep.gpc hnsat : RuleStep G τ).leftPremise = τ.closeSequent G := by rfl

@[simp] theorem RuleStep.leftPremise_impL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impL hmem hnsat : RuleStep G τ).leftPremise =
      ⟨τ.control, τ.ant, insert ⟨x, φ⟩ τ.succ⟩ := by rfl

@[simp] theorem RuleStep.leftPremise_impR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impR hmem hnsat : RuleStep G τ).leftPremise =
      ⟨τ.control, insert ⟨x, φ⟩ τ.ant, insert ⟨x, ψ⟩ τ.succ⟩ := by rfl

@[simp] theorem RuleStep.leftPremise_nonContL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩) :
    (RuleStep.nonContL hmem hnsat : RuleStep G τ).leftPremise =
      ⟨τ.control, τ.ant ∪ succFormulae τ.control x φ, τ.succ⟩ := by rfl

@[simp] theorem RuleStep.leftPremise_nonContR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x y z : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) :
    (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).leftPremise =
      ⟨insert ⟨x, y⟩ (insert ⟨x, z⟩ τ.control), insert ⟨y, φ⟩ τ.ant, insert ⟨z, φ⟩ τ.succ⟩ := by
  rfl

/-- Right preserving premise of a rule step `step : RuleStep G τ` (for unary steps, agrees with
`step.leftPremise`). -/
noncomputable def RuleStep.rightPremise [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} : RuleStep G τ → Sequent V K
  | .impL (x := x) (ψ := ψ) _ _ => ⟨τ.control, insert ⟨x, ψ⟩ τ.ant, τ.succ⟩
  | .nonContL (x := x) (φ := φ) _ _ =>
      ⟨τ.control, τ.ant, τ.succ ∪ succFormulae τ.control x φ⟩
  | step => step.leftPremise

@[simp] theorem RuleStep.rightPremise_gpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (hnsat : ¬ ControlSaturated G τ) :
    (RuleStep.gpc hnsat : RuleStep G τ).rightPremise = τ.closeSequent G := by rfl

@[simp] theorem RuleStep.rightPremise_impL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impL hmem hnsat : RuleStep G τ).rightPremise =
      ⟨τ.control, insert ⟨x, ψ⟩ τ.ant, τ.succ⟩ := by rfl

@[simp] theorem RuleStep.rightPremise_impR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impR hmem hnsat : RuleStep G τ).rightPremise =
      ⟨τ.control, insert ⟨x, φ⟩ τ.ant, insert ⟨x, ψ⟩ τ.succ⟩ := by rfl

@[simp] theorem RuleStep.rightPremise_nonContL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩) :
    (RuleStep.nonContL hmem hnsat : RuleStep G τ).rightPremise =
      ⟨τ.control, τ.ant, τ.succ ∪ succFormulae τ.control x φ⟩ := by rfl

@[simp] theorem RuleStep.rightPremise_nonContR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x y z : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) :
    (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).rightPremise =
      ⟨insert ⟨x, y⟩ (insert ⟨x, z⟩ τ.control), insert ⟨y, φ⟩ τ.ant, insert ⟨z, φ⟩ τ.succ⟩ := by
  rfl

/-- Every rule step preserves the conclusion sequent in its left premise. -/
theorem RuleStep.preserves_leftPremise [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (step : RuleStep G τ) :
    τ.Preserves step.leftPremise := by
  cases step with
  | gpc _ =>
    simp only [Sequent.preserves_iff, RuleStep.leftPremise_gpc, Sequent.closeSequent_control,
      Sequent.closeSequent_ant, Sequent.closeSequent_succ]
    exact ⟨τ.control_subset_closeControl G, Finset.Subset.refl _, Finset.Subset.refl _⟩
  | impL _ _ =>
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_insert _ _⟩
  | impR _ _ =>
    exact ⟨Finset.Subset.refl _, Finset.subset_insert _ _, Finset.subset_insert _ _⟩
  | nonContL _ _ =>
    exact ⟨Finset.Subset.refl _, Finset.subset_union_left, Finset.Subset.refl _⟩
  | nonContR _ _ _ _ _ =>
    exact ⟨Finset.Subset.trans (Finset.subset_insert _ _) (Finset.subset_insert _ _),
      Finset.subset_insert _ _, Finset.subset_insert _ _⟩

/-- Every rule step preserves the conclusion sequent in its right premise. -/
theorem RuleStep.preserves_rightPremise [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (step : RuleStep G τ) :
    τ.Preserves step.rightPremise := by
  cases step with
  | impL _ _ =>
    exact ⟨Finset.Subset.refl _, Finset.subset_insert _ _, Finset.Subset.refl _⟩
  | nonContL _ _ =>
    exact ⟨Finset.Subset.refl _, Finset.Subset.refl _, Finset.subset_union_left⟩
  | gpc hnsat => exact (RuleStep.gpc hnsat : RuleStep G τ).preserves_leftPremise
  | impR hmem hnsat => exact (RuleStep.impR hmem hnsat : RuleStep G τ).preserves_leftPremise
  | nonContR hmem hnsat hyz hy hz =>
    exact (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).preserves_leftPremise

/-- Predicate asserting that `step` is an application of the structural GPC saturation rule. -/
def RuleStep.IsGpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} : RuleStep G τ → Prop
  | .gpc _ => True
  | _ => False

@[simp] theorem RuleStep.isGpc_gpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (hnsat : ¬ ControlSaturated G τ) :
    (RuleStep.gpc hnsat : RuleStep G τ).IsGpc ↔ True := Iff.rfl

@[simp] theorem RuleStep.isGpc_impL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impL hmem hnsat : RuleStep G τ).IsGpc ↔ False := Iff.rfl

@[simp] theorem RuleStep.isGpc_impR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩) :
    (RuleStep.impR hmem hnsat : RuleStep G τ).IsGpc ↔ False := Iff.rfl

@[simp] theorem RuleStep.isGpc_nonContL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩) :
    (RuleStep.nonContL hmem hnsat : RuleStep G τ).IsGpc ↔ False := Iff.rfl

@[simp] theorem RuleStep.isGpc_nonContR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x y z : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) :
    (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).IsGpc ↔ False := Iff.rfl

/-- Predicate asserting that `f` is the principal antecedent formula of `step`. -/
def RuleStep.PrincipalLeft [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} :
    RuleStep G τ → LabelledFormula V K → Prop
  | .impL (x := x) (φ := φ) (ψ := ψ) _ _, f => f = ⟨x, φ.imp ψ⟩
  | .nonContL (x := x) (φ := φ) _ _, f => f = ⟨x, φ.nonCont⟩
  | _, _ => False

@[simp] theorem RuleStep.principalLeft_gpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (hnsat : ¬ ControlSaturated G τ)
    (f : LabelledFormula V K) :
    (RuleStep.gpc hnsat : RuleStep G τ).PrincipalLeft f ↔ False := Iff.rfl

@[simp] theorem RuleStep.principalLeft_impL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩)
    (f : LabelledFormula V K) :
    (RuleStep.impL hmem hnsat : RuleStep G τ).PrincipalLeft f ↔ f = ⟨x, φ.imp ψ⟩ := Iff.rfl

@[simp] theorem RuleStep.principalLeft_impR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩)
    (f : LabelledFormula V K) :
    (RuleStep.impR hmem hnsat : RuleStep G τ).PrincipalLeft f ↔ False := Iff.rfl

@[simp] theorem RuleStep.principalLeft_nonContL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (f : LabelledFormula V K) :
    (RuleStep.nonContL hmem hnsat : RuleStep G τ).PrincipalLeft f ↔ f = ⟨x, φ.nonCont⟩ := Iff.rfl

@[simp] theorem RuleStep.principalLeft_nonContR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x y z : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) (f : LabelledFormula V K) :
    (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).PrincipalLeft f ↔ False := Iff.rfl

/-- Predicate asserting that `f` is the principal succedent formula of `step`. -/
def RuleStep.PrincipalRight [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} :
    RuleStep G τ → LabelledFormula V K → Prop
  | .impR (x := x) (φ := φ) (ψ := ψ) _ _, f => f = ⟨x, φ.imp ψ⟩
  | .nonContR (x := x) (φ := φ) _ _ _ _ _, f => f = ⟨x, φ.nonCont⟩
  | _, _ => False

@[simp] theorem RuleStep.principalRight_gpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (hnsat : ¬ ControlSaturated G τ)
    (f : LabelledFormula V K) :
    (RuleStep.gpc hnsat : RuleStep G τ).PrincipalRight f ↔ False := Iff.rfl

@[simp] theorem RuleStep.principalRight_impL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.imp ψ⟩)
    (f : LabelledFormula V K) :
    (RuleStep.impL hmem hnsat : RuleStep G τ).PrincipalRight f ↔ False := Iff.rfl

@[simp] theorem RuleStep.principalRight_impR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ ψ : NclFormula K}
    (hmem : ⟨x, φ.imp ψ⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.imp ψ⟩)
    (f : LabelledFormula V K) :
    (RuleStep.impR hmem hnsat : RuleStep G τ).PrincipalRight f ↔ f = ⟨x, φ.imp ψ⟩ := Iff.rfl

@[simp] theorem RuleStep.principalRight_nonContL [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.ant) (hnsat : ¬ LeftFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (f : LabelledFormula V K) :
    (RuleStep.nonContL hmem hnsat : RuleStep G τ).PrincipalRight f ↔ False := Iff.rfl

@[simp] theorem RuleStep.principalRight_nonContR [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} {x y z : V} {φ : NclFormula K}
    (hmem : ⟨x, φ.nonCont⟩ ∈ τ.succ) (hnsat : ¬ RightFormulaSaturated τ ⟨x, φ.nonCont⟩)
    (hyz : y ≠ z) (hy : y ∉ τ.vars) (hz : z ∉ τ.vars) (f : LabelledFormula V K) :
    (RuleStep.nonContR hmem hnsat hyz hy hz : RuleStep G τ).PrincipalRight f ↔
      f = ⟨x, φ.nonCont⟩ := Iff.rfl

/-- Applying `gpc` produces a $\mathbf{G}$-saturated control in the left premise. -/
theorem RuleStep.controlSaturated_leftPremise_of_isGpc [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (step : RuleStep G τ)
    (hgpc : step.IsGpc) :
    ControlSaturated G step.leftPremise := by
  cases step with
  | gpc _ => exact controlSaturated_closeSequent G τ
  | _ => simp at hgpc

/-- Applying a left rule saturates its principal formula in the left premise. -/
theorem RuleStep.leftFormulaSaturated_leftPremise_of_principalLeft
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {τ : Sequent V K}
    (step : RuleStep G τ) {f : LabelledFormula V K} (hf : step.PrincipalLeft f) :
    LeftFormulaSaturated step.leftPremise f := by
  cases step
  case impL x φ ψ _ _ =>
    obtain rfl : f = ⟨x, φ.imp ψ⟩ := hf
    simp
  case nonContL x φ _ _ =>
    obtain rfl : f = ⟨x, φ.nonCont⟩ := hf
    rw [leftFormulaSaturated_nonCont_iff_succFormulae_subset]
    exact Or.inl Finset.subset_union_right
  all_goals simp at hf

/-- Applying a left rule saturates its principal formula in the right premise. -/
theorem RuleStep.leftFormulaSaturated_rightPremise_of_principalLeft
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {τ : Sequent V K}
    (step : RuleStep G τ) {f : LabelledFormula V K} (hf : step.PrincipalLeft f) :
    LeftFormulaSaturated step.rightPremise f := by
  cases step
  case impL x φ ψ _ _ =>
    obtain rfl : f = ⟨x, φ.imp ψ⟩ := hf
    simp
  case nonContL x φ _ _ =>
    obtain rfl : f = ⟨x, φ.nonCont⟩ := hf
    rw [leftFormulaSaturated_nonCont_iff_succFormulae_subset]
    exact Or.inr Finset.subset_union_right
  all_goals simp at hf

/-- Applying a right rule saturates its principal formula in the left premise. -/
theorem RuleStep.rightFormulaSaturated_leftPremise_of_principalRight
    [DecidableEq V] [DecidableEq K] {G : Finset SetRel.PathWord} {τ : Sequent V K}
    (step : RuleStep G τ) {f : LabelledFormula V K} (hf : step.PrincipalRight f) :
    RightFormulaSaturated step.leftPremise f := by
  cases step
  case impR x φ ψ _ _ =>
    obtain rfl : f = ⟨x, φ.imp ψ⟩ := hf
    simp
  case nonContR x y z φ _ _ hyz _ _ =>
    obtain rfl : f = ⟨x, φ.nonCont⟩ := hf
    refine rightFormulaSaturated_nonCont.mpr ⟨y, z, hyz, ?_, ?_, ?_, ?_⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_self _ _
  all_goals simp at hf

/-- Provability of the conclusion `τ` of a preserving rule step `step : RuleStep G τ` from
provability of its premise(s). -/
theorem RuleStep.provable_of_premises [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (step : RuleStep G τ)
    (hleft : Provable G step.leftPremise)
    (hright : step.hasRightChild = true → Provable G step.rightPremise) :
    Provable G τ := by
  cases step
  case gpc _ =>
    obtain ⟨πL⟩ := provable_iff.mp hleft
    exact provable_iff.mpr ⟨ProofTree.gpcRule τ πL⟩
  case impL x φ ψ hmem _ =>
    obtain ⟨πL⟩ := provable_iff.mp hleft
    obtain ⟨πR⟩ := provable_iff.mp (hright rfl)
    have hTree : ProofTree G ⟨τ.control, insert ⟨x, φ.imp ψ⟩ τ.ant, τ.succ⟩ :=
      ProofTree.impL τ.control τ.ant τ.succ x φ ψ πL πR
    rw [Finset.insert_eq_of_mem hmem] at hTree
    exact provable_iff.mpr ⟨hTree⟩
  case impR x φ ψ hmem _ =>
    obtain ⟨πL⟩ := provable_iff.mp hleft
    have hTree : ProofTree G ⟨τ.control, τ.ant, insert ⟨x, φ.imp ψ⟩ τ.succ⟩ :=
      ProofTree.impR τ.control τ.ant τ.succ x φ ψ πL
    rw [Finset.insert_eq_of_mem hmem] at hTree
    exact provable_iff.mpr ⟨hTree⟩
  case nonContL x φ hmem _ =>
    obtain ⟨πL⟩ := provable_iff.mp hleft
    obtain ⟨πR⟩ := provable_iff.mp (hright rfl)
    dsimp [RuleStep.leftPremise, RuleStep.rightPremise] at πL πR
    have hins : insert ⟨x, φ.nonCont⟩ (τ.ant.erase ⟨x, φ.nonCont⟩) = τ.ant :=
      Finset.insert_erase hmem
    have hunion : insert ⟨x, φ.nonCont⟩ (τ.ant.erase ⟨x, φ.nonCont⟩ ∪ succFormulae τ.control x φ) =
        τ.ant ∪ succFormulae τ.control x φ := by
      rw [← Finset.insert_union, hins]
    rw [← hunion] at πL
    rw [← hins] at πR
    have hTree := ProofTree.nonContL τ.control (τ.ant.erase ⟨x, φ.nonCont⟩) τ.succ x φ πL πR
    rw [hins] at hTree
    exact provable_iff.mpr ⟨hTree⟩
  case nonContR x y z φ hmem _ hyz hy hz =>
    obtain ⟨πL⟩ := provable_iff.mp hleft
    dsimp [RuleStep.leftPremise] at πL
    have hins : insert ⟨x, φ.nonCont⟩ (τ.succ.erase ⟨x, φ.nonCont⟩) = τ.succ :=
      Finset.insert_erase hmem
    have hy' : y ∉ (Sequent.mk τ.control τ.ant
        (insert ⟨x, φ.nonCont⟩ (τ.succ.erase ⟨x, φ.nonCont⟩))).vars := by
      rw [hins]; exact hy
    have hz' : z ∉ (Sequent.mk τ.control τ.ant
        (insert ⟨x, φ.nonCont⟩ (τ.succ.erase ⟨x, φ.nonCont⟩))).vars := by
      rw [hins]; exact hz
    rw [← hins] at πL
    have hTree :=
      ProofTree.nonContR τ.control τ.ant (τ.succ.erase ⟨x, φ.nonCont⟩) x y z φ hyz hy' hz' πL
    rw [hins] at hTree
    exact provable_iff.mpr ⟨hTree⟩

/-- Specialization of `RuleStep.provable_of_premises` for unary rule steps. -/
theorem RuleStep.provable_of_leftPremise [DecidableEq V] [DecidableEq K]
    {G : Finset SetRel.PathWord} {τ : Sequent V K} (step : RuleStep G τ)
    (hrc : step.hasRightChild = false) (hleft : Provable G step.leftPremise) :
    Provable G τ :=
  step.provable_of_premises hleft (fun h ↦ by simp [hrc] at h)

end PreservationAndRuleSteps

end Papers.arxiv_2609_38975
