module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Warren Ericson, "Finishing Oltean's
   Completeness Proof in Lean 4 for Hybrid Logic $L(\forall)$", arXiv:2606.19761 (v1),
   https://arxiv.org/abs/2606.19761v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Util

/-!
# Kripke Semantics and Semantic Entailment for Hybrid Logic $L(\forall)$

Defines Kripke models `Model N` with nominal and propositional valuations, state-variable
assignments `I W`, $n$-step relation paths `path`, variable variants `is_variant`, the satisfaction
relation `Sat`, global validity `Valid`, set satisfaction `Sat_Set`, semantic entailment `Entails`,
satisfiability `satisfiable`, variant manipulation lemmas, binder commutativity `bind_comm`, and the
semantic deduction theorem `SemanticDeduction`.

## Main declarations

- `Papers.arxiv_2606_19761.Model`, `I`, `path`, `is_variant`: Kripke structures and assignments.
- `Papers.arxiv_2606_19761.Sat`, `Valid`, `Sat_Set`, `Entails`, `satisfiable`: hybrid
  satisfaction and semantic consequence.
- `Papers.arxiv_2606_19761.is_variant_refl`, `is_variant_symm`, `is_variant_trans`,
  `two_step_variant`, `two_step_variant_rev`, `variant_mirror_property`: assignment variants.
- `Papers.arxiv_2606_19761.bind_comm`, `SatConjunction`, `SetEntailment`, `SemanticDeduction`:
  quantifier symmetry and semantic deduction.

## Source correspondence

- `arxiv_with_code.tex` (§2 Background: semantics of $L(\forall)$).
- `lean-listings/Hybrid-Truth.lean` (lines 1–221; `Model.odd_noms`
  and `sat_odd_noms` live in `OddNoms.lean`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section Definitions

/-- Kripke model for hybrid logic $L(\forall)$ over nominal index set `N`. -/
structure Model (N : Set ℕ) where
  /-- Universe of possible worlds (states). -/
  W : Type
  /-- Binary accessibility relation between worlds. -/
  R : W → W → Prop
  /-- Propositional valuation assigning each symbol a set of worlds. -/
  Vₚ : PROP → Set W
  /-- Nominal valuation assigning each nominal a unique world. -/
  Vₙ : NOM N → W

/-- State-variable assignment mapping each state variable to a single world. -/
def I (W : Type) : Type := SVAR → W

/-- Existence of a directed `n`-step path from `a` to `b` under relation `R`. -/
def path {α : Type} (R : α → α → Prop) (a b : α) : Nat → Prop
  | 0 => a = b
  | m + 1 => ∃ i : α, R i b ∧ path R a i m

/-- Base case of `path` at length `0`. -/
@[simp] theorem path_zero {α : Type} {R : α → α → Prop} {a b : α} :
    path R a b 0 ↔ a = b := Iff.rfl

/-- Step case of `path` at length `m + 1`. -/
@[simp] theorem path_succ {α : Type} {R : α → α → Prop} {a b : α} {m : Nat} :
    path R a b (m + 1) ↔ ∃ i : α, R i b ∧ path R a i m := Iff.rfl

/-- `g₁` and `g₂` agree on all state variables except possibly `x`. -/
def is_variant {W : Type} (g₁ g₂ : I W) (x : SVAR) : Prop :=
  ∀ y : SVAR, x ≠ y → g₁ y = g₂ y

/-- Definitional expansion of `is_variant`. -/
lemma is_variant_def {W : Type} (g₁ g₂ : I W) (x : SVAR) :
    is_variant g₁ g₂ x = ∀ y : SVAR, x ≠ y → g₁ y = g₂ y := rfl

/-- Unfolding lemma for `is_variant`. -/
lemma is_variant_iff {W : Type} {g₁ g₂ : I W} {x : SVAR} :
    is_variant g₁ g₂ x ↔ ∀ y : SVAR, x ≠ y → g₁ y = g₂ y := Iff.rfl

/-- Hybrid satisfaction `(M, s, g) ⊨ φ` in model `M` at world `s` under assignment `g`. -/
def Sat {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W) : Form N → Prop
  | .bttm => False
  | .prop p => s ∈ M.Vₚ p
  | .nom i => s = M.Vₙ i
  | .svar x => s = g x
  | .impl ψ χ => Sat M s g ψ → Sat M s g χ
  | .box ψ => ∀ s' : M.W, M.R s s' → Sat M s' g ψ
  | .bind x ψ => ∀ g' : I M.W, is_variant g' g x → Sat M s g' ψ

@[simp] theorem Sat_bttm {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} :
    Sat M s g ⊥ ↔ False := Iff.rfl

@[simp] theorem Sat_prop {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {p : PROP} :
    Sat M s g (Form.prop p) ↔ s ∈ M.Vₚ p := Iff.rfl

@[simp] theorem Sat_nom {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {i : NOM N} :
    Sat M s g (Form.nom i) ↔ s = M.Vₙ i := Iff.rfl

@[simp] theorem Sat_svar {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {x : SVAR} :
    Sat M s g (Form.svar x) ↔ s = g x := Iff.rfl

@[simp] theorem Sat_impl {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {ψ χ : Form N} :
    Sat M s g (ψ ⟶ χ) ↔ (Sat M s g ψ → Sat M s g χ) := Iff.rfl

@[simp] theorem Sat_box {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {ψ : Form N} :
    Sat M s g (□ ψ) ↔ ∀ s' : M.W, M.R s s' → Sat M s' g ψ := Iff.rfl

@[simp] theorem Sat_bind {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {x : SVAR}
    {ψ : Form N} :
    Sat M s g (all x, ψ) ↔ ∀ g' : I M.W, is_variant g' g x → Sat M s g' ψ := Iff.rfl

/-- Scoped notation `(M, s, g) ⊨ φ` for satisfaction. -/
scoped notation "(" M "," s "," g ")" "⊨" φ => Sat M s g φ
/-- Scoped notation `(M, s, g) ⊭ φ` for refutation. -/
scoped notation "(" M "," s "," g ")" "⊭" φ => ¬ Sat M s g φ

/-- Satisfaction clause for negation. -/
theorem neg_sat {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ : Form N} :
    ((M, s, g) ⊨ ∼φ) ↔ ((M, s, g) ⊭ φ) := by
  rw [Form.neg_def, Sat_impl, Sat_bttm]

/-- Satisfaction clause for conjunction. -/
theorem and_sat {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ ψ : Form N} :
    ((M, s, g) ⊨ φ ⋀ ψ) ↔ (((M, s, g) ⊨ φ) ∧ (M, s, g) ⊨ ψ) := by
  rw [Form.conj_def, neg_sat, Sat_impl, neg_sat]
  tauto

/-- Satisfaction clause for disjunction. -/
theorem or_sat {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ ψ : Form N} :
    ((M, s, g) ⊨ φ ⋁ ψ) ↔ (((M, s, g) ⊨ φ) ∨ (M, s, g) ⊨ ψ) := by
  rw [Form.disj_def, Sat_impl, neg_sat]
  tauto

/-- Satisfaction clause for possibility `◇ φ`. -/
theorem pos_sat {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ : Form N} :
    ((M, s, g) ⊨ ◇ φ) ↔ (∃ s' : M.W, M.R s s' ∧ (M, s', g) ⊨ φ) := by
  rw [Form.diamond_def, neg_sat, Sat_box]
  simp only [neg_sat, not_forall, not_not, exists_prop]

/-- Satisfaction clause for existential binder `ex x, φ`. -/
theorem ex_sat {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {x : SVAR} {φ : Form N} :
    ((M, s, g) ⊨ ex x, φ) ↔ (∃ g' : I M.W, is_variant g' g x ∧ ((M, s, g') ⊨ φ)) := by
  rw [Form.bind_dual_def, neg_sat, Sat_bind]
  simp only [neg_sat, not_forall, not_not, exists_prop]

/-- Satisfaction clause for biconditional `φ ⟷ ψ`. -/
theorem iff_sat {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ ψ : Form N} :
    ((M, s, g) ⊨ (φ ⟷ ψ)) ↔ (((M, s, g) ⊨ φ) ↔ (M, s, g) ⊨ ψ) := by
  rw [Form.iff_def, and_sat, Sat_impl, Sat_impl]
  tauto

/-- Global validity of a formula across all models, worlds, and assignments. -/
def Valid {N : Set ℕ} (φ : Form N) : Prop :=
  ∀ (M : Model N) (s : M.W) (g : I M.W), (M, s, g) ⊨ φ

/-- Definitional expansion of `Valid`. -/
lemma valid_def {N : Set ℕ} (φ : Form N) :
    Valid φ = ∀ (M : Model N) (s : M.W) (g : I M.W), (M, s, g) ⊨ φ := rfl

/-- Unfolding lemma for `Valid`. -/
lemma valid_iff {N : Set ℕ} {φ : Form N} :
    Valid φ ↔ ∀ (M : Model N) (s : M.W) (g : I M.W), (M, s, g) ⊨ φ := Iff.rfl

/-- Scoped prefix notation `⊨ φ` for validity. -/
scoped prefix:1000 "⊨" => Valid
/-- Scoped prefix notation `⊭ φ` for non-validity. -/
scoped prefix:1000 "⊭" => ¬ Valid

/-- Pointwise satisfaction of every formula in a set `Γ`. -/
def Sat_Set {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W) (Γ : Set (Form N)) : Prop :=
  ∀ φ : Form N, φ ∈ Γ → (M, s, g) ⊨ φ

/-- Definitional expansion of `Sat_Set`. -/
lemma sat_set_def {N : Set ℕ} (M : Model N) (s : M.W) (g : I M.W) (Γ : Set (Form N)) :
    Sat_Set M s g Γ = ∀ φ : Form N, φ ∈ Γ → (M, s, g) ⊨ φ := rfl

/-- Unfolding lemma for `Sat_Set`. -/
lemma sat_set_iff {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {Γ : Set (Form N)} :
    Sat_Set M s g Γ ↔ ∀ φ : Form N, φ ∈ Γ → (M, s, g) ⊨ φ := Iff.rfl

/-- Scoped notation `(M, s, g) ⊨ Γ` for set satisfaction. -/
scoped notation "(" M "," s "," g ")" "⊨" Γ => Sat_Set M s g Γ
/-- Scoped notation `(M, s, g) ⊭ Γ` for set refutation. -/
scoped notation "(" M "," s "," g ")" "⊭" Γ => ¬ Sat_Set M s g Γ

/-- Local semantic entailment `Γ ⊨ φ`: every pointed model satisfying `Γ` satisfies `φ`. -/
def Entails {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) : Prop :=
  ∀ (M : Model N) (s : M.W) (g : I M.W), Sat_Set M s g Γ → (M, s, g) ⊨ φ

/-- Definitional expansion of `Entails`. -/
lemma entails_def {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) :
    Entails Γ φ = ∀ (M : Model N) (s : M.W) (g : I M.W), Sat_Set M s g Γ → (M, s, g) ⊨ φ := rfl

/-- Unfolding lemma for `Entails`. -/
lemma entails_iff {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} :
    Entails Γ φ ↔ ∀ (M : Model N) (s : M.W) (g : I M.W), Sat_Set M s g Γ → (M, s, g) ⊨ φ :=
  Iff.rfl

/-- Scoped infix notation `Γ ⊨ φ` for semantic entailment. -/
scoped infix:1000 " ⊨ " => Entails
/-- Scoped notation `Γ ⊭ φ` for non-entailment. -/
scoped notation Γ " ⊭ " φ => ¬ (Entails Γ φ)

/-- A set of formulas `Γ` is satisfiable iff it holds at some pointed model `(M, s, g)`. -/
def satisfiable {N : Set ℕ} (Γ : Set (Form N)) : Prop :=
  ∃ (M : Model N) (s : M.W) (g : I M.W), Sat_Set M s g Γ

/-- Definitional expansion of `satisfiable`. -/
lemma satisfiable_def {N : Set ℕ} (Γ : Set (Form N)) :
    satisfiable Γ = ∃ (M : Model N) (s : M.W) (g : I M.W), Sat_Set M s g Γ := rfl

/-- Unfolding lemma for `satisfiable`. -/
lemma satisfiable_iff {N : Set ℕ} {Γ : Set (Form N)} :
    satisfiable Γ ↔ ∃ (M : Model N) (s : M.W) (g : I M.W), Sat_Set M s g Γ := Iff.rfl

end Definitions

section Theorems

section Variants

/-- Every assignment is an `x`-variant of itself. -/
@[simp]
theorem is_variant_refl {W : Type} {g : I W} (x : SVAR) : is_variant g g x := by
  intro _ _
  rfl

/-- `is_variant` is symmetric. -/
theorem is_variant_symm {W : Type} {g₁ g₂ : I W} {x : SVAR} :
    is_variant g₁ g₂ x ↔ is_variant g₂ g₁ x := by
  simp only [is_variant_iff]
  constructor
  · intro h y hy
    exact (h y hy).symm
  · intro h y hy
    exact (h y hy).symm

/-- `is_variant` is transitive for the same variable `x`. -/
theorem is_variant_trans {W : Type} {g₁ g₂ g₃ : I W} {x : SVAR} :
    is_variant g₁ g₂ x → is_variant g₂ g₃ x → is_variant g₁ g₃ x := by
  rw [is_variant_iff, is_variant_iff, is_variant_iff]
  intro a b y hxy
  exact (a y hxy).trans (b y hxy)

/-- Chaining an `x`-variant and a `y`-variant fixes all variables distinct from `x` and `y`. -/
theorem two_step_variant {W : Type} {g₁ g₂ g₃ : I W} {x y : SVAR}
    (g₁₂x : is_variant g₁ g₂ x) (g₂₃y : is_variant g₂ g₃ y) :
    ∀ v : SVAR, (v ≠ x ∧ v ≠ y) → g₁ v = g₃ v := by
  intro v ⟨hvx, hvy⟩
  exact (g₁₂x v hvx.symm).trans (g₂₃y v hvy.symm)

/-- Converse of `two_step_variant`: agreeing away from `{x, y}` yields an intermediate variant. -/
theorem two_step_variant_rev {W : Type} (g₁ g₃ : I W) {x y : SVAR}
    (two_step : ∀ v : SVAR, (v ≠ x ∧ v ≠ y) → g₁ v = g₃ v) :
    ∃ g₂ : I W, is_variant g₁ g₂ x ∧ is_variant g₂ g₃ y := by
  classical
  let g₂ : I W := fun v : SVAR ↦ if v = x then g₃ v else if v = y then g₁ v else g₃ v
  refine ⟨g₂, ?_, ?_⟩
  · rw [is_variant_iff]
    intro v hvx
    have hvx' : v ≠ x := hvx.symm
    change g₁ v = (if v = x then g₃ v else if v = y then g₁ v else g₃ v)
    split_ifs with h1 h2
    · exact absurd h1 hvx'
    · rfl
    · exact two_step v ⟨hvx', h2⟩
  · rw [is_variant_iff]
    intro v hvy
    have hvy' : v ≠ y := hvy.symm
    change (if v = x then g₃ v else if v = y then g₁ v else g₃ v) = g₃ v
    by_cases hvx : v = x
    · simp only [hvx, ite_true]
    · simp only [hvx, hvy', ite_false]

/-- Commuting two successive assignment updates (`x`-variant then `y`-variant). -/
theorem variant_mirror_property {W : Type} (g₁ g₂ g₃ : I W) {x y : SVAR}
    (g₁₂x : is_variant g₁ g₂ x) (g₂₃y : is_variant g₂ g₃ y) :
    ∃ g₂_mirror : I W, is_variant g₁ g₂_mirror y ∧ is_variant g₂_mirror g₃ x := by
  have two_step := two_step_variant g₁₂x g₂₃y
  have two_step' : ∀ v : SVAR, (v ≠ y ∧ v ≠ x) → g₁ v = g₃ v :=
    fun v ⟨hvy, hvx⟩ ↦ two_step v ⟨hvx, hvy⟩
  exact two_step_variant_rev g₁ g₃ two_step'

end Variants

section Satisfaction

/-- Universal state-variable binders commute semantically. -/
theorem bind_comm {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ : Form N} {x y : SVAR} :
    ((M, s, g) ⊨ all x, (all y, φ)) ↔ ((M, s, g) ⊨ (all y, (all x, φ))) := by
  constructor
  · intro h1 hvar var_h_g i var_i_h
    have two_step : ∀ v : SVAR, v ≠ x ∧ v ≠ y → g v = i v :=
      fun a b ↦ ((two_step_variant var_i_h var_h_g) a b).symm
    obtain ⟨mid_g, mid_g_var_g, mid_g_var_i⟩ := two_step_variant_rev g i two_step
    exact h1 mid_g (is_variant_symm.mp mid_g_var_g) i (is_variant_symm.mp mid_g_var_i)
  · intro h2 hvar var_h_g i var_i_h
    have two_step : ∀ v : SVAR, v ≠ y ∧ v ≠ x → g v = i v :=
      fun a b ↦ ((two_step_variant var_i_h var_h_g) a b).symm
    obtain ⟨mid_g, mid_g_var_g, mid_g_var_i⟩ := two_step_variant_rev g i two_step
    exact h2 mid_g (is_variant_symm.mp mid_g_var_g) i (is_variant_symm.mp mid_g_var_i)

/-- Any set entails the finite conjunction of any list of its elements. -/
theorem SatConjunction {N : Set ℕ} (Γ : Set (Form N)) (L : List Γ) :
    Γ ⊨ conjunction Γ L := by
  intro M s g M_sat_Γ
  induction L with
  | nil =>
      rw [conjunction_nil, Sat_impl, Sat_bttm]
      intro h
      exact h
  | cons h t ih =>
      rw [conjunction_cons, and_sat]
      exact ⟨M_sat_Γ h h.prop, ih⟩

/-- Finite valid implication from a conjunction yields semantic entailment. -/
theorem SetEntailment {N : Set ℕ} (Γ : Set (Form N)) {ψ : Form N} :
    (∃ L, Valid (conjunction Γ L ⟶ ψ)) → Γ ⊨ ψ := by
  intro ⟨L, hw⟩ M s g M_sat_Γ
  have l1 := hw M s g
  have l2 := SatConjunction Γ L M s g M_sat_Γ
  rw [Sat_impl] at l1
  exact l1 l2

end Satisfaction

/-- Satisfaction over `Γ ∪ {φ}` splits into satisfaction over `Γ` and `{φ}`. -/
theorem D_help {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {Γ : Set (Form N)}
    {φ : Form N} :
    ((M, s, g) ⊨ Γ ∪ {φ}) ↔ (((M, s, g) ⊨ Γ) ∧ (M, s, g) ⊨ {φ}) := by
  constructor
  · intro h
    rw [sat_set_iff] at h
    refine ⟨?_, ?_⟩
    · intro χ mem
      exact h χ (Or.inl mem)
    · intro χ mem
      simp only [Set.mem_singleton_iff] at mem
      subst mem
      exact h χ (Or.inr rfl)
  · intro ⟨hl, hr⟩ χ mem
    rcases mem with hΓ | hφ
    · exact hl χ hΓ
    · exact hr χ hφ

/-- Semantic deduction theorem: `Γ ⊨ (φ ⟶ ψ) ↔ (Γ ∪ {φ}) ⊨ ψ`. -/
theorem SemanticDeduction {N : Set ℕ} {Γ : Set (Form N)} {φ ψ : Form N} :
    (Γ ⊨ (φ ⟶ ψ)) ↔ ((Γ ∪ {φ}) ⊨ ψ) := by
  constructor
  · intro h M s g sat_set
    obtain ⟨sat_l, sat_r⟩ := D_help.mp sat_set
    have hsatφ : (M, s, g) ⊨ φ := sat_r φ (Set.mem_singleton φ)
    exact (h M s g sat_l) hsatφ
  · intro h M s g sat_set sat_φ
    have sat_sing : (M, s, g) ⊨ {φ} := by
      intro χ hχ
      rw [Set.mem_singleton_iff] at hχ
      subst hχ
      exact sat_φ
    exact h M s g (D_help.mpr ⟨sat_set, sat_sing⟩)

end Theorems

end Papers.arxiv_2606_19761
