module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Kubyshkina and Mattia Petrolo,
   "Ignorance with(out) Grasping", arXiv:2603.09569 (arXiv:2603.09569v1,
   Ignorance_without_grasping.tex), https://arxiv.org/abs/2603.09569v1. Original paper copyright
   (c) 2026 Ekaterina Kubyshkina and Mattia Petrolo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.Logic.Modal.Contingency
import Papers.arxiv_2603_09569.PropCalc

/-!
# Standard Kripke Ignorance Logic IW: Syntax, Semantics, Soundness, and Completeness

This module formalizes the standard Kripke logic of *ignorance whether* (`IW`) from Ekaterina
Kubyshkina and Mattia Petrolo, *Ignorance with(out) Grasping* (`arXiv:2603.09569v1`, Section 2),
built directly over `ContingencyFormula` from `PaperLib.Logic.Modal.Contingency` and the
shared classical propositional calculus / Lindenbaum infrastructure in `PropCalc`.

## Main declarations

- `Papers.arxiv_2603_09569.contingencyIsKripkeValid`,
  `Papers.arxiv_2603_09569.contingencyEvalBool`,
  `Papers.arxiv_2603_09569.contingencyIsPropTautology`,
  `Papers.arxiv_2603_09569.contingencyIsPropTautology_validInModel`: standard Kripke validity,
  classical Boolean subformula evaluation, and propositional tautologies for `ContingencyFormula`.
- `Papers.arxiv_2603_09569.IWProves`: Hilbert-style axiomatization `IW` (`CPL`, `MP`, `A1_IW`,
  `A2_IW`, `A3_IW`, `NEC_IW`, `RE_IW`).
- `Papers.arxiv_2603_09569.IWProves.validInModel`,
  `Papers.arxiv_2603_09569.IWProves.isKripkeValid`: soundness of `IW` with respect to every
  Kripke model (across arbitrary world universes) and standard Kripke validity.
- `Papers.arxiv_2603_09569.iwProves_of_isKripkeValid`,
  `Papers.arxiv_2603_09569.iwProves_iff_isKripkeValid`: canonical-model completeness and
  soundness-completeness equivalence for `IW` under standard Lean axioms.

## Source correspondence

- `Ignorance_without_grasping.tex` (Section 2,
  `\label{defSemIwhether}` and `System IW`): `contingencyIsKripkeValid`, `contingencyEvalBool`,
  `contingencyIsPropTautology`, `IWProves`, `IWProves.validInModel`, `IWProves.isKripkeValid`,
  `iwProves_of_isKripkeValid`, `iwProves_iff_isKripkeValid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_09569

section ContingencyExtensions

universe u w
variable {K : Type u}

/-- Standard Kripke validity for `ContingencyFormula K`: $\varphi$ holds in every nonempty Kripke
model $(W, R, v)$ with world carrier in `Type u`. -/
def contingencyIsKripkeValid (φ : ContingencyFormula K) : Prop :=
  ∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v

/-- Definitional expansion of `contingencyIsKripkeValid`. -/
lemma contingencyIsKripkeValid_def (φ : ContingencyFormula K) :
    contingencyIsKripkeValid φ =
      (∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v) := by
  rfl

/-- Characterization of `contingencyIsKripkeValid`. -/
@[simp, grind =] theorem contingencyIsKripkeValid_iff {φ : ContingencyFormula K} :
    contingencyIsKripkeValid φ ↔
      ∀ ⦃W : Type u⦄ [Nonempty W] (R : SetRel W W) (v : K → Set W), φ.ValidInModel R v := by
  rfl

/-- Classical Boolean truth evaluation of a `ContingencyFormula K` relative to `ν` on atomic and
modal subformulas. -/
def contingencyEvalBool (ν : ContingencyFormula K → Bool) : ContingencyFormula K → Bool
  | .var k => ν (.var k)
  | .neg φ => !(contingencyEvalBool ν φ)
  | .and φ ψ => (contingencyEvalBool ν φ) && (contingencyEvalBool ν ψ)
  | .cont φ => ν (.cont φ)

/-- Definitional expansion of `contingencyEvalBool`. -/
lemma contingencyEvalBool_def (ν : ContingencyFormula K → Bool) (φ : ContingencyFormula K) :
    contingencyEvalBool ν φ = match φ with
      | .var k => ν (.var k)
      | .neg ψ => !(contingencyEvalBool ν ψ)
      | .and ψ χ => (contingencyEvalBool ν ψ) && (contingencyEvalBool ν χ)
      | .cont ψ => ν (.cont ψ) := by
  cases φ <;> rfl

/-- Boolean evaluation of an atomic variable `ContingencyFormula.var k`. -/
@[simp, grind =] theorem contingencyEvalBool_var (ν : ContingencyFormula K → Bool) (k : K) :
    contingencyEvalBool ν (.var k) = ν (.var k) := by rfl

/-- Boolean evaluation of negation `φ.neg`. -/
@[simp, grind =] theorem contingencyEvalBool_neg (ν : ContingencyFormula K → Bool)
    (φ : ContingencyFormula K) :
    contingencyEvalBool ν φ.neg = !(contingencyEvalBool ν φ) := by rfl

/-- Boolean evaluation of conjunction `φ.and ψ`. -/
@[simp, grind =] theorem contingencyEvalBool_and (ν : ContingencyFormula K → Bool)
    (φ ψ : ContingencyFormula K) :
    contingencyEvalBool ν (φ.and ψ) = (contingencyEvalBool ν φ && contingencyEvalBool ν ψ) := by
  rfl

/-- Boolean evaluation of derived disjunction `φ.or ψ`. -/
@[simp, grind =] theorem contingencyEvalBool_or (ν : ContingencyFormula K → Bool)
    (φ ψ : ContingencyFormula K) :
    contingencyEvalBool ν (φ.or ψ) = (contingencyEvalBool ν φ || contingencyEvalBool ν ψ) := by
  rw [ContingencyFormula.or_def, contingencyEvalBool_neg, contingencyEvalBool_and,
    contingencyEvalBool_neg, contingencyEvalBool_neg]
  cases contingencyEvalBool ν φ <;> cases contingencyEvalBool ν ψ <;> rfl

/-- Boolean evaluation of derived material implication `φ.imp ψ`. -/
@[simp, grind =] theorem contingencyEvalBool_imp (ν : ContingencyFormula K → Bool)
    (φ ψ : ContingencyFormula K) :
    contingencyEvalBool ν (φ.imp ψ) =
      (!(contingencyEvalBool ν φ) || contingencyEvalBool ν ψ) := by
  rw [ContingencyFormula.imp_def, contingencyEvalBool_neg, contingencyEvalBool_and,
    contingencyEvalBool_neg]
  cases contingencyEvalBool ν φ <;> cases contingencyEvalBool ν ψ <;> rfl

/-- Boolean evaluation of derived material biconditional `φ.iff ψ`. -/
@[simp, grind =] theorem contingencyEvalBool_iff (ν : ContingencyFormula K → Bool)
    (φ ψ : ContingencyFormula K) :
    contingencyEvalBool ν (φ.iff ψ) = (contingencyEvalBool ν φ == contingencyEvalBool ν ψ) := by
  rw [ContingencyFormula.iff_def, contingencyEvalBool_and, contingencyEvalBool_imp,
    contingencyEvalBool_imp]
  cases contingencyEvalBool ν φ <;> cases contingencyEvalBool ν ψ <;> rfl

/-- Boolean evaluation of contingency `φ.cont`. -/
@[simp, grind =] theorem contingencyEvalBool_cont (ν : ContingencyFormula K → Bool)
    (φ : ContingencyFormula K) : contingencyEvalBool ν φ.cont = ν (.cont φ) := by rfl

/-- Boolean evaluation of non-contingency `φ.nonCont`. -/
@[simp, grind =] theorem contingencyEvalBool_nonCont (ν : ContingencyFormula K → Bool)
    (φ : ContingencyFormula K) : contingencyEvalBool ν φ.nonCont = !(ν (.cont φ)) := by
  rw [ContingencyFormula.nonCont_def, contingencyEvalBool_neg, contingencyEvalBool_cont]

/-- Classical propositional tautology predicate over atomic and modal subformulas of
`ContingencyFormula K`. -/
def contingencyIsPropTautology (φ : ContingencyFormula K) : Prop :=
  ∀ ν : ContingencyFormula K → Bool, contingencyEvalBool ν φ = true

/-- Definitional expansion of `contingencyIsPropTautology`. -/
lemma contingencyIsPropTautology_def (φ : ContingencyFormula K) :
    contingencyIsPropTautology φ =
      (∀ ν : ContingencyFormula K → Bool, contingencyEvalBool ν φ = true) := by rfl

/-- Characterization of `contingencyIsPropTautology`. -/
@[simp, grind =] theorem contingencyIsPropTautology_iff {φ : ContingencyFormula K} :
    contingencyIsPropTautology φ ↔
      ∀ ν : ContingencyFormula K → Bool, contingencyEvalBool ν φ = true := by rfl

private theorem contingencyEvalBool_decide_iff_satisfies {W : Type w} (R : SetRel W W)
    (v : K → Set W) (w : W) (φ : ContingencyFormula K) :
    contingencyEvalBool (fun ψ ↦ by classical exact decide (ψ.Satisfies R v w)) φ = true ↔
      φ.Satisfies R v w := by
  classical
  induction φ with
  | var k => simp
  | cont ψ => simp
  | neg ψ ih => simp [Bool.eq_false_iff, ih]
  | and ψ χ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Every classical propositional tautology in `ContingencyFormula K` holds in every Kripke
model. -/
theorem contingencyIsPropTautology_validInModel {W : Type w} (R : SetRel W W) (v : K → Set W)
    {φ : ContingencyFormula K} (h : contingencyIsPropTautology φ) : φ.ValidInModel R v := by
  intro w
  rw [← contingencyEvalBool_decide_iff_satisfies R v w φ]
  exact contingencyIsPropTautology_iff.mp h _

end ContingencyExtensions

section SystemIW

universe u w
variable {K : Type u}

/-- Hilbert-style axiomatization `IW` for ignorance whether over `ContingencyFormula K`. -/
inductive IWProves {K : Type u} : ContingencyFormula K → Prop
  /-- Classical propositional tautologies. -/
  | cpl {φ : ContingencyFormula K} : contingencyIsPropTautology φ → IWProves φ
  /-- Modus ponens. -/
  | mp {φ ψ : ContingencyFormula K} : IWProves (φ.imp ψ) → IWProves φ → IWProves ψ
  /-- Axiom `A1_IW`: $(\neg I^w (\varphi \to \psi) \land \neg I^w (\neg\varphi \to \psi)) \to
  \neg I^w \psi$. -/
  | a1 (φ ψ : ContingencyFormula K) :
      IWProves (((φ.imp ψ).nonCont.and ((φ.neg.imp ψ).nonCont)).imp ψ.nonCont)
  /-- Axiom `A2_IW`: $\neg I^w \varphi \to (\neg I^w (\varphi \to \psi) \lor
  \neg I^w (\neg\varphi \to \chi))$. -/
  | a2 (φ ψ χ : ContingencyFormula K) :
      IWProves (φ.nonCont.imp ((φ.imp ψ).nonCont.or (φ.neg.imp χ).nonCont))
  /-- Axiom `A3_IW`: $\neg I^w \varphi \leftrightarrow \neg I^w \neg\varphi$. -/
  | a3 (φ : ContingencyFormula K) : IWProves (φ.nonCont.iff φ.neg.nonCont)
  /-- Necessitation rule `NEC_IW`: from $\vdash \varphi$ infer $\vdash \neg I^w \varphi$. -/
  | nec {φ : ContingencyFormula K} : IWProves φ → IWProves φ.nonCont
  /-- Replacement of equivalents rule `RE_IW`: from $\vdash \varphi \leftrightarrow \psi$ infer
  $\vdash \neg I^w \varphi \leftrightarrow \neg I^w \psi$. -/
  | re {φ ψ : ContingencyFormula K} :
      IWProves (φ.iff ψ) → IWProves (φ.nonCont.iff ψ.nonCont)

/-- Soundness of system `IW` in every Kripke model $(W, R, v)$ across arbitrary world
universes. -/
theorem IWProves.validInModel {W : Type w} (R : SetRel W W) (v : K → Set W)
    {φ : ContingencyFormula K} (h : IWProves φ) : φ.ValidInModel R v := by
  induction h with
  | cpl ht => exact contingencyIsPropTautology_validInModel R v ht
  | mp _ _ ih₁ ih₂ => exact ih₁.mp ih₂
  | a1 φ ψ =>
    intro w
    simp only [ContingencyFormula.satisfies_imp, ContingencyFormula.satisfies_and,
      ContingencyFormula.satisfies_nonCont_iff_forall_iff, ContingencyFormula.satisfies_neg]
    rintro ⟨h₁, h₂⟩ t₁ t₂ ht₁ ht₂
    have aux : ∀ a b, (w, a) ∈ R → (w, b) ∈ R →
        ψ.Satisfies R v a → ψ.Satisfies R v b := fun a b ha hb hψa ↦ by
      by_contra hψb
      by_cases hφb : φ.Satisfies R v b
      · exact hψb ((h₁ a b ha hb).mp (fun _ ↦ hψa) hφb)
      · exact hψb ((h₂ a b ha hb).mp (fun _ ↦ hψa) hφb)
    exact ⟨aux t₁ t₂ ht₁ ht₂, aux t₂ t₁ ht₂ ht₁⟩
  | a2 φ ψ χ =>
    intro w
    simp only [ContingencyFormula.satisfies_imp, ContingencyFormula.satisfies_or,
      ContingencyFormula.satisfies_nonCont_iff_forall_iff, ContingencyFormula.satisfies_neg]
    intro hφ
    by_cases hex : ∃ t, (w, t) ∈ R ∧ φ.Satisfies R v t
    · obtain ⟨t₀, ht₀, hφ₀⟩ := hex
      exact Or.inr fun t₁ t₂ ht₁ ht₂ ↦ by
        simp [(hφ t₀ t₁ ht₀ ht₁).mp hφ₀, (hφ t₀ t₂ ht₀ ht₂).mp hφ₀]
    · exact Or.inl fun t₁ t₂ ht₁ ht₂ ↦ by
        have h₁ : ¬ φ.Satisfies R v t₁ := fun h' ↦ hex ⟨t₁, ht₁, h'⟩
        have h₂ : ¬ φ.Satisfies R v t₂ := fun h' ↦ hex ⟨t₂, ht₂, h'⟩
        simp [h₁, h₂]
  | a3 φ =>
    intro w
    simp only [ContingencyFormula.satisfies_iff, ContingencyFormula.satisfies_nonCont,
      ContingencyFormula.satisfies_cont, ContingencyFormula.satisfies_neg, not_not]
    rw [and_comm]
  | nec _ ih =>
    intro w
    simp only [ContingencyFormula.satisfies_nonCont, ContingencyFormula.satisfies_cont]
    rintro ⟨_, ⟨u, _, hu⟩⟩
    exact hu (ih u)
  | @re φ ψ _ ih =>
    intro w
    simp only [ContingencyFormula.satisfies_iff]
    rw [ContingencyFormula.satisfies_nonCont_iff_forall_iff,
      ContingencyFormula.satisfies_nonCont_iff_forall_iff]
    have e : ∀ u, φ.Satisfies R v u ↔ ψ.Satisfies R v u :=
      fun u ↦ ContingencyFormula.satisfies_iff.mp (ih u)
    exact ⟨fun h t₁ t₂ ht₁ ht₂ ↦ (e t₁).symm.trans ((h t₁ t₂ ht₁ ht₂).trans (e t₂)),
      fun h t₁ t₂ ht₁ ht₂ ↦ (e t₁).trans ((h t₁ t₂ ht₁ ht₂).trans (e t₂).symm)⟩

/-- Soundness of system `IW` with respect to standard Kripke validity. -/
theorem IWProves.isKripkeValid {φ : ContingencyFormula K} (h : IWProves φ) :
    contingencyIsKripkeValid φ :=
  fun _ _ R v ↦ h.validInModel R v

private def iwOps (K : Type u) : PropOps (ContingencyFormula K) where
  neg := ContingencyFormula.neg
  and := ContingencyFormula.and
  or := ContingencyFormula.or
  imp := ContingencyFormula.imp
  iff := ContingencyFormula.iff
  evalBool := contingencyEvalBool

private lemma iwCalc (K : Type u) : IsClassicalCalc (iwOps K) IWProves :=
  (isClassicalCalc_def (iwOps K) IWProves).mpr
    ⟨ContingencyFormula.or_def, ContingencyFormula.imp_def, ContingencyFormula.iff_def,
      contingencyEvalBool_neg, contingencyEvalBool_and,
      fun ht ↦ IWProves.cpl (contingencyIsPropTautology_iff.mpr ht), IWProves.mp⟩

private lemma iw_re_taut {φ ψ : ContingencyFormula K}
    (ht : ∀ ν : ContingencyFormula K → Bool, contingencyEvalBool ν (φ.iff ψ) = true) :
    IWProves (φ.nonCont.iff ψ.nonCont) :=
  IWProves.re (IWProves.cpl (contingencyIsPropTautology_iff.mpr ht))

private lemma bool_beq_iff (a b : Bool) : (a == b) = true ↔ (a = true ↔ b = true) := by
  cases a <;> cases b <;> simp

private lemma bool_or_not_iff (a b : Bool) :
    (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

private lemma iw_nonCont_and (φ ψ : ContingencyFormula K) :
    IWProves ((φ.nonCont.and ψ.nonCont).imp (φ.and ψ).nonCont) := by
  have hC := iwCalc K
  have hr1 : IWProves ((φ.imp (φ.and ψ)).nonCont.iff (φ.imp ψ).nonCont) :=
    iw_re_taut fun ν ↦ by
      simp; cases contingencyEvalBool ν φ <;> cases contingencyEvalBool ν ψ <;> simp
  have hr2 : IWProves ((φ.neg.imp (φ.and ψ)).nonCont.iff φ.nonCont) :=
    iw_re_taut fun ν ↦ by
      simp; cases contingencyEvalBool ν φ <;> cases contingencyEvalBool ν ψ <;> simp
  have hcase1 : IWProves ((φ.nonCont.and (φ.imp ψ).nonCont).imp (φ.and ψ).nonCont) :=
    hC.proves_of_imp₃ hr1 hr2 (IWProves.a1 φ (φ.and ψ)) fun ν e1 e2 ha ↦ by
      simp only [iwOps, contingencyEvalBool_iff, contingencyEvalBool_imp,
        contingencyEvalBool_and, contingencyEvalBool_nonCont, bool_beq_iff,
        bool_or_not_iff, Bool.and_eq_true, Bool.not_eq_true'] at e1 e2 ha ⊢
      tauto
  have hr3 : IWProves ((ψ.imp (φ.and ψ)).nonCont.iff (φ.neg.imp ψ.neg).nonCont) :=
    iw_re_taut fun ν ↦ by
      simp; cases contingencyEvalBool ν φ <;> cases contingencyEvalBool ν ψ <;> simp
  have hr4 : IWProves ((ψ.neg.imp (φ.and ψ)).nonCont.iff ψ.nonCont) :=
    iw_re_taut fun ν ↦ by simp
  have hcase2 : IWProves ((ψ.nonCont.and (φ.neg.imp ψ.neg).nonCont).imp (φ.and ψ).nonCont) :=
    hC.proves_of_imp₃ hr3 hr4 (IWProves.a1 ψ (φ.and ψ)) fun ν e3 e4 ha ↦ by
      simp only [iwOps, contingencyEvalBool_iff, contingencyEvalBool_imp,
        contingencyEvalBool_and, contingencyEvalBool_nonCont, bool_beq_iff,
        bool_or_not_iff, Bool.and_eq_true, Bool.not_eq_true'] at e3 e4 ha ⊢
      tauto
  exact hC.proves_of_imp₃ (IWProves.a2 φ ψ ψ.neg) hcase1 hcase2 fun ν ha2 hc1 hc2 ↦ by
    simp only [iwOps, contingencyEvalBool_imp, contingencyEvalBool_or,
      contingencyEvalBool_and, contingencyEvalBool_nonCont] at ha2 hc1 hc2 ⊢
    cases hφc : ν φ.cont <;> cases hψc : ν ψ.cont <;> cases h1c : ν (φ.imp ψ).cont <;>
      cases h2c : ν (φ.neg.imp ψ.neg).cont <;> cases h3c : ν (φ.and ψ).cont <;>
      simp_all

private lemma iw_nonCont_conjNonempty {Γ : Set (ContingencyFormula K)}
    (hΓ : IsMaxConsistent (iwOps K) IWProves Γ)
    (x : ContingencyFormula K) (xs : List (ContingencyFormula K))
    (hx : x.nonCont ∈ Γ) (hxs : ∀ y ∈ xs, y.nonCont ∈ Γ) :
    (conjNonempty ContingencyFormula.and x xs).nonCont ∈ Γ := by
  induction xs generalizing x with
  | nil => rw [conjNonempty_nil]; exact hx
  | cons y ys ih =>
    rw [conjNonempty_cons]
    have hrest := ih y (hxs y (by simp)) (fun z hz ↦ hxs z (by simp [hz]))
    exact (iwCalc K).mem_of_imp_mem hΓ
      (iw_nonCont_and x (conjNonempty ContingencyFormula.and y ys))
      (((iwCalc K).mem_and_iff hΓ _ _).mpr ⟨hx, hrest⟩)

private lemma iw_nonCont_imp_conjNonempty {Γ : Set (ContingencyFormula K)}
    (hΓ : IsMaxConsistent (iwOps K) IWProves Γ) (ψ x : ContingencyFormula K)
    (xs : List (ContingencyFormula K))
    (hx : (ψ.imp x).nonCont ∈ Γ) (hxs : ∀ y ∈ xs, (ψ.imp y).nonCont ∈ Γ) :
    (ψ.imp (conjNonempty ContingencyFormula.and x xs)).nonCont ∈ Γ := by
  have hc := iw_nonCont_conjNonempty hΓ (ψ.imp x) (xs.map (ψ.imp ·)) hx fun z hz ↦ by
    rcases List.mem_map.mp hz with ⟨y, hy, rfl⟩; exact hxs y hy
  have hre : IWProves
      ((conjNonempty ContingencyFormula.and (ψ.imp x) (xs.map (ψ.imp ·))).nonCont.iff
        (ψ.imp (conjNonempty ContingencyFormula.and x xs)).nonCont) := by
    refine iw_re_taut fun ν ↦ ?_
    simp only [contingencyEvalBool_iff, contingencyEvalBool_imp, bool_beq_iff, bool_or_not_iff]
    have h1 := (iwCalc K).evalBool_conjNonempty ν (ψ.imp x) (xs.map (ψ.imp ·))
    have h2 := (iwCalc K).evalBool_conjNonempty ν x xs
    simp only [iwOps, contingencyEvalBool_imp, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, bool_or_not_iff] at h1 h2
    rw [h1, h2]
    exact ⟨fun ⟨hx', hxs'⟩ hψ ↦ ⟨hx' hψ, fun y hy ↦ hxs' y hy hψ⟩,
      fun h ↦ ⟨fun hψ ↦ (h hψ).1, fun y hy hψ ↦ (h hψ).2 y hy⟩⟩
  exact ((iwCalc K).mem_iff_iff hΓ _ _).mp ((iwCalc K).mem_of_proves hΓ hre) |>.mp hc

private lemma iw_a3_mem_iff {Γ : Set (ContingencyFormula K)}
    (hΓ : IsMaxConsistent (iwOps K) IWProves Γ) (ψ : ContingencyFormula K) :
    ψ.nonCont ∈ Γ ↔ ψ.neg.nonCont ∈ Γ :=
  ((iwCalc K).mem_iff_iff hΓ _ _).mp ((iwCalc K).mem_of_proves hΓ (IWProves.a3 ψ))

private lemma iw_re_mem_iff {Γ : Set (ContingencyFormula K)}
    (hΓ : IsMaxConsistent (iwOps K) IWProves Γ) {φ ψ : ContingencyFormula K}
    (ht : ∀ ν : ContingencyFormula K → Bool, contingencyEvalBool ν (φ.iff ψ) = true) :
    φ.nonCont ∈ Γ ↔ ψ.nonCont ∈ Γ :=
  ((iwCalc K).mem_iff_iff hΓ _ _).mp ((iwCalc K).mem_of_proves hΓ (iw_re_taut ht))

private lemma iw_consistent_succ {Γ : Set (ContingencyFormula K)}
    (hΓ : IsMaxConsistent (iwOps K) IWProves Γ) {ψ : ContingencyFormula K} (hψ : ψ.cont ∈ Γ) :
    Consistent (iwOps K) IWProves
        (insert ψ {θ | θ.nonCont ∈ Γ ∧ (ψ.imp θ).nonCont ∈ Γ}) ∧
      Consistent (iwOps K) IWProves
        (insert ψ.neg {θ | θ.nonCont ∈ Γ ∧ (ψ.imp θ).nonCont ∈ Γ}) := by
  have hC := iwCalc K
  have hnnc : ψ.nonCont ∉ Γ := fun hmem ↦ ((hC.mem_neg_iff hΓ ψ.cont).mp hmem) hψ
  refine ⟨fun hc ↦ ?_, fun hc ↦ ?_⟩
  · have hc' : ¬ Consistent (iwOps K) IWProves
        (insert ψ {θ | θ.nonCont ∈ Γ ∧ (ψ.imp θ).nonCont ∈ Γ}) := fun hcons ↦ hcons hc
    obtain ⟨l, hl, hp⟩ := hC.not_consistent_insert_iff.mp hc'
    cases l with
    | nil =>
      rw [chainImp_nil] at hp
      exact hnnc ((iw_a3_mem_iff hΓ ψ).mpr (hC.mem_of_proves hΓ (IWProves.nec hp)))
    | cons θ₀ l' =>
      let Φ := conjNonempty ContingencyFormula.and θ₀ l'
      have hnc1 : (Φ.imp ψ.neg).nonCont ∈ Γ :=
        hC.mem_of_proves hΓ (IWProves.nec (hC.proves_conjNonempty_imp hp))
      have hnc2 : (ψ.imp Φ).nonCont ∈ Γ :=
        iw_nonCont_imp_conjNonempty hΓ ψ θ₀ l' (hl θ₀ (by simp)).2
          fun y hy ↦ (hl y (by simp [hy])).2
      have hnc3 : (Φ.neg.imp ψ.neg).nonCont ∈ Γ := (iw_re_mem_iff hΓ fun ν ↦ by
        simp; cases contingencyEvalBool ν Φ <;> cases contingencyEvalBool ν ψ <;> simp).mp hnc2
      exact hnnc ((iw_a3_mem_iff hΓ ψ).mpr (hC.mem_of_imp_mem hΓ (IWProves.a1 Φ ψ.neg)
        ((hC.mem_and_iff hΓ _ _).mpr ⟨hnc1, hnc3⟩)))
  · have hc' : ¬ Consistent (iwOps K) IWProves
        (insert ((iwOps K).neg ψ) {θ | θ.nonCont ∈ Γ ∧ (ψ.imp θ).nonCont ∈ Γ}) :=
      fun hcons ↦ hcons hc
    obtain ⟨l, hl, hp⟩ := hC.not_consistent_insert_iff.mp hc'
    cases l with
    | nil =>
      exact hnnc (hC.mem_of_proves hΓ (IWProves.nec (hC.proves_of_imp₁ hp fun ν h ↦ by
        simp only [chainImp_nil, iwOps, contingencyEvalBool_neg, Bool.not_not] at h ⊢
        exact h)))
    | cons θ₀ l' =>
      let Φ := conjNonempty ContingencyFormula.and θ₀ l'
      have himp : IWProves (Φ.imp ψ) :=
        hC.proves_of_imp₁ (hC.proves_conjNonempty_imp hp) fun ν h ↦ by
          simp only [iwOps, contingencyEvalBool_imp, contingencyEvalBool_neg, Bool.not_not] at h ⊢
          exact h
      have hncΦ : Φ.nonCont ∈ Γ :=
        iw_nonCont_conjNonempty hΓ θ₀ l' (hl θ₀ (by simp)).1 fun y hy ↦ (hl y (by simp [hy])).1
      have hnc_imp1 : (Φ.imp ψ).nonCont ∈ Γ := hC.mem_of_proves hΓ (IWProves.nec himp)
      have hnc_imp2 : (ψ.imp Φ).nonCont ∈ Γ :=
        iw_nonCont_imp_conjNonempty hΓ ψ θ₀ l' (hl θ₀ (by simp)).2
          fun y hy ↦ (hl y (by simp [hy])).2
      rcases (hC.mem_or_iff hΓ _ _).mp (hC.mem_of_imp_mem hΓ (IWProves.a2 Φ ψ.neg ψ) hncΦ) with
        hL | hR
      · have hnc3 : (Φ.neg.imp ψ.neg).nonCont ∈ Γ := (iw_re_mem_iff hΓ fun ν ↦ by
          simp
          cases contingencyEvalBool ν Φ <;> cases contingencyEvalBool ν ψ <;> simp).mp hnc_imp2
        exact hnnc ((iw_a3_mem_iff hΓ ψ).mpr (hC.mem_of_imp_mem hΓ (IWProves.a1 Φ ψ.neg)
          ((hC.mem_and_iff hΓ _ _).mpr ⟨hL, hnc3⟩)))
      · exact hnnc (hC.mem_of_imp_mem hΓ (IWProves.a1 Φ ψ)
          ((hC.mem_and_iff hΓ _ _).mpr ⟨hnc_imp1, hR⟩))

/-- Completeness of system `IW`: every Kripke-valid `ContingencyFormula` is provable in `IW`. -/
theorem iwProves_of_isKripkeValid {φ : ContingencyFormula K} (h : contingencyIsKripkeValid φ) :
    IWProves φ := by
  by_contra hnot
  have hC := iwCalc K
  obtain ⟨Γ₀, hsub₀, hΓ₀⟩ :=
    IsClassicalCalc.lindenbaum (hC.consistent_singleton_neg_of_not_proves hnot)
  let W_c := {Γ : Set (ContingencyFormula K) // IsMaxConsistent (iwOps K) IWProves Γ}
  have hne : Nonempty W_c := ⟨⟨Γ₀, hΓ₀⟩⟩
  let R_c : SetRel W_c W_c :=
    {p | ∃ χ : ContingencyFormula K, χ.cont ∈ p.1.1 ∧
      ∀ θ : ContingencyFormula K, θ.nonCont ∈ p.1.1 → (χ.imp θ).nonCont ∈ p.1.1 → θ ∈ p.2.1}
  let v_c : K → Set W_c := fun k ↦ {Γ | ContingencyFormula.var k ∈ Γ.1}
  have htruth : ∀ (ψ : ContingencyFormula K) (Γ : W_c), ψ.Satisfies R_c v_c Γ ↔ ψ ∈ Γ.1 := by
    intro ψ
    induction ψ with
    | var k => intro Γ; rfl
    | neg ψ ih =>
      intro Γ
      simpa only [ContingencyFormula.satisfies_neg, ih, iwOps] using (hC.mem_neg_iff Γ.2 ψ).symm
    | and ψ χ ih₁ ih₂ =>
      intro Γ
      simpa only [ContingencyFormula.satisfies_and, ih₁, ih₂, iwOps] using
        (hC.mem_and_iff Γ.2 ψ χ).symm
    | cont ψ ih =>
      intro Γ
      simp only [ContingencyFormula.satisfies_cont]
      constructor
      · rintro ⟨⟨Θ₁, ⟨χ₁, _, hS₁⟩, hψ₁⟩, ⟨Θ₂, ⟨χ₂, _, hS₂⟩, hψ₂⟩⟩
        rw [ih] at hψ₁ hψ₂
        by_contra hnout
        have hnc : ψ.nonCont ∈ Γ.1 := by
          rw [ContingencyFormula.nonCont_def]; exact (hC.mem_neg_iff Γ.2 _).mpr hnout
        rcases (hC.mem_or_iff Γ.2 _ _).mp
            (hC.mem_of_imp_mem Γ.2 (IWProves.a2 ψ χ₁.neg χ₂.neg) hnc) with hL | hR
        · have h1 : (χ₁.imp ψ.neg).nonCont ∈ Γ.1 := (iw_re_mem_iff Γ.2 fun ν ↦ by
            simp; cases contingencyEvalBool ν ψ <;> cases contingencyEvalBool ν χ₁ <;> simp).mp hL
          exact ((hC.mem_neg_iff Θ₁.2 ψ).mp
            (hS₁ ψ.neg ((iw_a3_mem_iff Γ.2 ψ).mp hnc) h1)) hψ₁
        · have h1 : (χ₂.imp ψ).nonCont ∈ Γ.1 := (iw_re_mem_iff Γ.2 fun ν ↦ by
            simp; cases contingencyEvalBool ν ψ <;> cases contingencyEvalBool ν χ₂ <;> simp).mp hR
          exact hψ₂ (hS₂ ψ hnc h1)
      · intro hψ
        obtain ⟨hc1, hc2⟩ := iw_consistent_succ Γ.2 hψ
        obtain ⟨Θ₁, hsub₁, hΘ₁⟩ := IsClassicalCalc.lindenbaum hc1
        obtain ⟨Θ₂, hsub₂, hΘ₂⟩ := IsClassicalCalc.lindenbaum hc2
        refine ⟨⟨⟨Θ₁, hΘ₁⟩, ⟨ψ, hψ, fun θ h₁ h₂ ↦ hsub₁ (Set.mem_insert_of_mem _ ⟨h₁, h₂⟩)⟩,
          (ih _).mpr (hsub₁ (Set.mem_insert _ _))⟩,
          ⟨⟨Θ₂, hΘ₂⟩, ⟨ψ, hψ, fun θ h₁ h₂ ↦ hsub₂ (Set.mem_insert_of_mem _ ⟨h₁, h₂⟩)⟩, ?_⟩⟩
        rw [ih]
        exact (hC.mem_neg_iff hΘ₂ ψ).mp (hsub₂ (Set.mem_insert _ _))
  have hvalid := @h W_c hne R_c v_c ⟨Γ₀, hΓ₀⟩
  rw [htruth φ ⟨Γ₀, hΓ₀⟩] at hvalid
  exact ((hC.mem_neg_iff hΓ₀ φ).mp (hsub₀ (Set.mem_singleton _))) hvalid

/-- Soundness and completeness of system `IW`: `IWProves φ ↔ contingencyIsKripkeValid φ`. -/
theorem iwProves_iff_isKripkeValid {φ : ContingencyFormula K} :
    IWProves φ ↔ contingencyIsKripkeValid φ :=
  ⟨IWProves.isKripkeValid, iwProves_of_isKripkeValid⟩

end SystemIW

end Papers.arxiv_2603_09569
