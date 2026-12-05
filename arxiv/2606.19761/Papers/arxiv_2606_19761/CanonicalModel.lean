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

public import Papers.arxiv_2606_19761.Util
public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Tautology
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.Truth
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.ProofRules

/-!
# Canonical, Witnessed, and Standard Completed Models for Hybrid Logic $L(\forall)$

Constructs the general Kripke model `GeneralModel`, the canonical model `Canonical` over
`TotalSet` maximal consistent sets, relation-restricted submodels `Set.GeneratedSubmodel`,
the witnessed submodel `WitnessedModel`, the dummy-padded completed model `CompletedModel`, and
the standard Kripke model `StandardCompletedModel` together with `StandardCompletedI`, state
embedding `coe`, and the truth-lemma target predicate `statement`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_19761.restrict_by`, `path_conj`, `path_restr`, `path_restr'`: restricted
  accessibility relations and path preservation.
- `Papers.arxiv_2606_19761.GeneralModel`, `GeneralI`, `Canonical`, `CanonicalI`: general models
  where nominals denote sets of worlds, and the canonical MCS model.
- `Papers.arxiv_2606_19761.R_nec`, `R_pos`, `R_iter_nec`, `R_iter_pos`, `restrict_R_iter_nec`,
  `restrict_R_iter_pos`: modal accessibility and iterated-modality path lemmas.
- `Papers.arxiv_2606_19761.Set.GeneratedSubmodel`, `Set.GeneratedSubI`,
  `submodel_canonical_path`, `path_root`: generated submodels from a root set `Θ`.
- `Papers.arxiv_2606_19761.WitnessedModel`, `WitnessedI`, `CompletedModel`, `CompletedI`:
  witnessed submodel and dummy-padded completion.
- `Papers.arxiv_2606_19761.subsingleton_valuation`, `subsingleton_i`,
  `wit_subsingleton_valuation`, `wit_subsingleton_i`, `completed_singleton_valuation`,
  `completed_singleton_i`: uniqueness of nominal and state-variable denotations.
- `Papers.arxiv_2606_19761.Set.MCS_in`, `mcs_in_prop`, `mcs_in_wit`, `needs_dummy`,
  `Set.is_dummy`, `choose_subtype`, `choose_subtype'`: reachable MCSs and dummy-state criteria.
- `Papers.arxiv_2606_19761.StandardCompletedModel`, `StandardCompletedI`, `sat_dual_all_ex`,
  `sat_dual_nec_pos`, `coe`, `statement`: standard completed model and truth-lemma predicate.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step F; §3–§4 Completeness via
  witnessed MCSs and structural freshness; §6 `CompletedModel`).
- `lean-listings/Hybrid-CompletedModel.lean`: lines 1–445.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section RestrictedPaths

/-- Restrict a binary relation `R` on formula sets to pairs satisfying `restriction`. -/
def restrict_by {N : Set ℕ} (restriction : Set (Form N) → Prop)
    (R : Set (Form N) → Set (Form N) → Prop) (Γ Δ : Set (Form N)) : Prop :=
  restriction Γ ∧ restriction Δ ∧ R Γ Δ

/-- Definitional expansion of `restrict_by`. -/
lemma restrict_by_def {N : Set ℕ} (restriction : Set (Form N) → Prop)
    (R : Set (Form N) → Set (Form N) → Prop) (Γ Δ : Set (Form N)) :
    restrict_by restriction R Γ Δ = (restriction Γ ∧ restriction Δ ∧ R Γ Δ) := rfl

/-- Characterization of `restrict_by`. -/
lemma restrict_by_iff {N : Set ℕ} (restriction : Set (Form N) → Prop)
    (R : Set (Form N) → Set (Form N) → Prop) (Γ Δ : Set (Form N)) :
    restrict_by restriction R Γ Δ ↔ restriction Γ ∧ restriction Δ ∧ R Γ Δ := Iff.rfl

/-- Any path along the product relation `fun x y ↦ R x ∧ R y` propagates `R` to its endpoint. -/
theorem path_conj {α : Type} {R : α → Prop} {a b : α} {n : ℕ} :
    path (fun x y ↦ R x ∧ R y) a b n → (R a → R b) := by
  cases n with
  | zero => rw [path_zero]; intro h ha; subst h; exact ha
  | succ n => rw [path_succ]; intro ⟨_, h, _⟩ _; exact h.2

/-- A path in a restricted relation projects to a path in the underlying relation `R₂`. -/
theorem path_restr {N : Set ℕ} {R₁ : Set (Form N) → Prop}
    {R₂ : Set (Form N) → Set (Form N) → Prop} {Γ Δ : Set (Form N)} {n : ℕ} :
    path (restrict_by R₁ R₂) Γ Δ n → path R₂ Γ Δ n := by
  induction n generalizing Δ with
  | zero => rw [path_zero, path_zero]; exact id
  | succ n ih =>
      rw [path_succ, path_succ]
      intro ⟨Θ, h1, h2⟩
      rw [restrict_by_iff] at h1
      exact ⟨Θ, h1.2.2, ih h2⟩

/-- A path in a relation restricted by `R₁` preserves `R₁` from origin to destination. -/
theorem path_restr' {N : Set ℕ} {R₁ : Set (Form N) → Prop}
    {R₂ : Set (Form N) → Set (Form N) → Prop} {Γ Δ : Set (Form N)} {n : ℕ} :
    path (restrict_by R₁ R₂) Γ Δ n → (R₁ Γ → R₁ Δ) := by
  cases n with
  | zero => rw [path_zero]; intro h hΓ; subst h; exact hΓ
  | succ n => rw [path_succ]; intro ⟨_, h, _⟩ _; rw [restrict_by_iff] at h; exact h.2.1

end RestrictedPaths

section CanonicalModel

/-- General Kripke model over nominal index set `N` where nominals denote sets of worlds. -/
structure GeneralModel (N : Set ℕ) where
  /-- Universe of possible worlds (states). -/
  W : Type
  /-- Binary accessibility relation between worlds. -/
  R : W → W → Prop
  /-- Propositional valuation assigning each symbol a set of worlds. -/
  Vₚ : PROP → Set W
  /-- Nominal valuation assigning each nominal a set of worlds. -/
  Vₙ : NOM N → Set W

/-- General state-variable assignment mapping each state variable to a set of worlds. -/
def GeneralI (W : Type) : Type := SVAR → Set W

/-- Canonical general model over `TotalSet` whose worlds are maximal consistent sets. -/
@[reducible]
def Canonical : GeneralModel TotalSet where
  W := Set (Form TotalSet)
  R := restrict_by MCS (fun Γ Δ ↦ ∀ {φ : Form TotalSet}, □ φ ∈ Γ → φ ∈ Δ)
  Vₚ := fun p ↦ {Γ | MCS Γ ∧ ↑p ∈ Γ}
  Vₙ := fun i ↦ {Γ | MCS Γ ∧ ↑i ∈ Γ}

/-- World universe of `Canonical`. -/
@[simp] theorem Canonical_W : Canonical.W = Set (Form TotalSet) := rfl
/-- Accessibility relation of `Canonical`. -/
@[simp] theorem Canonical_R (Γ Δ : Set (Form TotalSet)) :
    Canonical.R Γ Δ =
      restrict_by MCS (fun Γ Δ ↦ ∀ {φ : Form TotalSet}, □ φ ∈ Γ → φ ∈ Δ) Γ Δ := rfl
/-- Propositional valuation of `Canonical`. -/
@[simp] theorem Canonical_Vp (p : PROP) : Canonical.Vₚ p = {Γ | MCS Γ ∧ ↑p ∈ Γ} := rfl
/-- Nominal valuation of `Canonical`. -/
@[simp] theorem Canonical_Vn (i : NOM TotalSet) : Canonical.Vₙ i = {Γ | MCS Γ ∧ ↑i ∈ Γ} := rfl

/-- Canonical general assignment mapping each state variable `x` to the MCSs containing `x`. -/
def CanonicalI : GeneralI (Set (Form TotalSet)) := fun x ↦ {Γ | MCS Γ ∧ ↑x ∈ Γ}

/-- Definitional expansion of `CanonicalI`. -/
lemma CanonicalI_def : CanonicalI = fun (x : SVAR) ↦ {Γ | MCS Γ ∧ ↑x ∈ Γ} := rfl
/-- Value of `CanonicalI` at state variable `x`. -/
@[simp] theorem CanonicalI_apply (x : SVAR) : CanonicalI x = {Γ | MCS Γ ∧ ↑x ∈ Γ} := rfl

/-- Scoped membership instance for formulas in `Canonical.W`. -/
scoped instance instMembershipFormCanonicalW : Membership (Form TotalSet) Canonical.W := ⟨Set.Mem⟩

/-- Necessity elimination along a canonical accessibility edge. -/
theorem R_nec {φ : Form TotalSet} {Γ Δ : Set (Form TotalSet)} :
    □ φ ∈ Γ → Canonical.R Γ Δ → φ ∈ Δ := by
  intro h1 h2; rw [Canonical_R, restrict_by_iff] at h2; exact h2.2.2 h1

/-- Dual characterization of `Canonical.R` via possibility `◇`. -/
theorem R_pos {Γ Δ : Set (Form TotalSet)} :
    Canonical.R Γ Δ ↔ (MCS Γ ∧ MCS Δ ∧ ∀ {φ : Form TotalSet}, φ ∈ Δ → ◇ φ ∈ Γ) := by
  classical
  rw [Canonical_R, restrict_by_iff]
  constructor
  · intro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro φ φ_mem
    by_contra habs
    have hnc := (MCS_iff.mp h1).2 habs
    rw [consistent_iff] at hnc
    obtain ⟨hbot, _⟩ := not_forall.mp hnc
    have hbot' := Proof.Deduction.mpr hbot
    rw [← Form.neg_def, Form.diamond_def] at hbot'
    have hneg : ∼φ ∈ Δ :=
      h3 (Proof.MCS_pf h1 (Proof.Γ_mp (Proof.Γ_theorem (Proof.tautology dne) Γ) hbot'))
    exact (consistent_iff.mp (MCS_iff.mp h2).1)
      (Proof.Γ_mp (Proof.Γ_premise hneg) (Proof.Γ_premise φ_mem))
  · intro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    intro φ φ_mem
    by_contra habs
    have hnc := (MCS_iff.mp h2).2 habs
    rw [consistent_iff] at hnc
    obtain ⟨hbot, _⟩ := not_forall.mp hnc
    have hbot' := Proof.Deduction.mpr hbot
    rw [← Form.neg_def] at hbot'
    have hdia : ◇ ∼φ ∈ Γ := h3 (Proof.MCS_pf h2 hbot')
    have hdn : Γ⊢(□ (∼∼φ)) := Proof.Γ_mp
      (Proof.Γ_theorem (Proof.mp (Proof.tautology iff_elim_l) Proof.dn_nec) Γ)
      (Proof.Γ_premise φ_mem)
    rw [Form.diamond_def, Form.neg_def] at hdia
    exact (consistent_iff.mp (MCS_iff.mp h1).1) (Proof.Γ_mp (Proof.Γ_premise hdia) hdn)

/-- Iterated necessity elimination along an `n`-step canonical path. -/
theorem R_iter_nec {φ : Form TotalSet} {Γ Δ : Set (Form TotalSet)} (n : ℕ) :
    iterate_nec n φ ∈ Γ → path Canonical.R Γ Δ n → φ ∈ Δ := by
  intro h1 h2
  induction n generalizing φ Δ with
  | zero => rw [iterate_nec_zero] at h1; rw [path_zero] at h2; rw [← h2]; exact h1
  | succ n ih =>
      rw [iter_nec_succ] at h1; rw [path_succ] at h2
      obtain ⟨Κ, hk1, hk2⟩ := h2; exact R_nec (ih h1 hk2) hk1

/-- Iterated possibility introduction along an `n`-step canonical path. -/
theorem R_iter_pos {Γ Δ : Set (Form TotalSet)} (n : ℕ) :
    path Canonical.R Γ Δ n → ∀ {φ : Form TotalSet}, φ ∈ Δ → iterate_pos n φ ∈ Γ := by
  intro h1 φ h2
  induction n generalizing φ Δ with
  | zero => rw [path_zero] at h1; rw [iterate_pos_zero, h1]; exact h2
  | succ n ih =>
      rw [path_succ] at h1; rw [iter_pos_succ]
      obtain ⟨Κ, hk1, hk2⟩ := h1; rw [R_pos] at hk1; exact ih hk2 (hk1.2.2 h2)

/-- Iterated necessity elimination along a restricted canonical path. -/
theorem restrict_R_iter_nec {R : Set (Form TotalSet) → Prop} {φ : Form TotalSet}
    {Γ Δ : Set (Form TotalSet)} {n : ℕ} :
    iterate_nec n φ ∈ Γ → path (restrict_by R Canonical.R) Γ Δ n → φ ∈ Δ :=
  fun h1 h2 ↦ R_iter_nec n h1 (path_restr h2)

/-- Iterated possibility introduction along a restricted canonical path. -/
theorem restrict_R_iter_pos {R : Set (Form TotalSet) → Prop} {Γ Δ : Set (Form TotalSet)}
    {n : ℕ} :
    path (restrict_by R Canonical.R) Γ Δ n →
      ∀ {φ : Form TotalSet}, φ ∈ Δ → iterate_pos n φ ∈ Γ :=
  fun h1 _ h2 ↦ R_iter_pos n (path_restr h1) h2

end CanonicalModel

section GeneratedAndCompletedModels

/-- Generated submodel of `Canonical` rooted at `Θ` along states satisfying `restriction`. -/
@[reducible]
def Set.GeneratedSubmodel (Θ : Set (Form TotalSet))
    (restriction : Set (Form TotalSet) → Prop) : GeneralModel TotalSet where
  W := Set (Form TotalSet)
  R := fun Γ Δ ↦
    (∃ n, path (restrict_by restriction Canonical.R) Θ Γ n) ∧
    (∃ m, path (restrict_by restriction Canonical.R) Θ Δ m) ∧ Canonical.R Γ Δ
  Vₚ := fun p ↦ {Γ | (∃ n, path (restrict_by restriction Canonical.R) Θ Γ n) ∧ Γ ∈ Canonical.Vₚ p}
  Vₙ := fun i ↦ {Γ | (∃ n, path (restrict_by restriction Canonical.R) Θ Γ n) ∧ Γ ∈ Canonical.Vₙ i}

/-- World universe of `Set.GeneratedSubmodel Θ r`. -/
@[simp] theorem Set.GeneratedSubmodel_W (Θ : Set (Form TotalSet))
    (r : Set (Form TotalSet) → Prop) : (Set.GeneratedSubmodel Θ r).W = Set (Form TotalSet) := rfl
/-- Accessibility relation of `Set.GeneratedSubmodel Θ r`. -/
@[simp] theorem Set.GeneratedSubmodel_R (Θ : Set (Form TotalSet))
    (r : Set (Form TotalSet) → Prop) (Γ Δ : Set (Form TotalSet)) :
    (Set.GeneratedSubmodel Θ r).R Γ Δ =
      ((∃ n, path (restrict_by r Canonical.R) Θ Γ n) ∧
       (∃ m, path (restrict_by r Canonical.R) Θ Δ m) ∧ Canonical.R Γ Δ) := rfl
/-- Propositional valuation of `Set.GeneratedSubmodel Θ r`. -/
@[simp] theorem Set.GeneratedSubmodel_Vp (Θ : Set (Form TotalSet))
    (r : Set (Form TotalSet) → Prop) (p : PROP) :
    (Set.GeneratedSubmodel Θ r).Vₚ p =
      {Γ | (∃ n, path (restrict_by r Canonical.R) Θ Γ n) ∧ Γ ∈ Canonical.Vₚ p} := rfl
/-- Nominal valuation of `Set.GeneratedSubmodel Θ r`. -/
@[simp] theorem Set.GeneratedSubmodel_Vn (Θ : Set (Form TotalSet))
    (r : Set (Form TotalSet) → Prop) (i : NOM TotalSet) :
    (Set.GeneratedSubmodel Θ r).Vₙ i =
      {Γ | (∃ n, path (restrict_by r Canonical.R) Θ Γ n) ∧ Γ ∈ Canonical.Vₙ i} := rfl

/-- Generated general assignment rooted at `Θ` along states satisfying `restriction`. -/
def Set.GeneratedSubI (Θ : Set (Form TotalSet))
    (restriction : Set (Form TotalSet) → Prop) : GeneralI (Set (Form TotalSet)) :=
  fun x ↦ {Γ | (∃ n, path (restrict_by restriction Canonical.R) Θ Γ n) ∧ Γ ∈ CanonicalI x}

/-- Definitional expansion of `Set.GeneratedSubI`. -/
lemma Set.GeneratedSubI_def (Θ : Set (Form TotalSet))
    (restriction : Set (Form TotalSet) → Prop) :
    Set.GeneratedSubI Θ restriction =
      fun x ↦
        {Γ | (∃ n, path (restrict_by restriction Canonical.R) Θ Γ n) ∧ Γ ∈ CanonicalI x} := rfl
/-- Value of `Set.GeneratedSubI Θ r` at state variable `x`. -/
@[simp] theorem Set.GeneratedSubI_apply (Θ : Set (Form TotalSet))
    (r : Set (Form TotalSet) → Prop) (x : SVAR) :
    Set.GeneratedSubI Θ r x =
      {Γ | (∃ n, path (restrict_by r Canonical.R) Θ Γ n) ∧ Γ ∈ CanonicalI x} := rfl

/-- Any path in `Set.GeneratedSubmodel Θ r` projects to a path in `restrict_by r Canonical.R`
whenever the root satisfies `r Θ`. -/
theorem submodel_canonical_path (Θ : Set (Form TotalSet)) (r : Set (Form TotalSet) → Prop)
    (rt : r Θ) {Γ Δ : Set (Form TotalSet)} {n : ℕ} :
    path (Set.GeneratedSubmodel Θ r).R Γ Δ n → path (restrict_by r Canonical.R) Γ Δ n := by
  intro h
  induction n generalizing Γ Δ with
  | zero => rw [path_zero] at h ⊢; exact h
  | succ n ih =>
      rw [path_succ] at h ⊢
      obtain ⟨Η, h1, h2⟩ := h
      rw [Set.GeneratedSubmodel_R] at h1
      obtain ⟨⟨_, l1⟩, ⟨_, l2⟩, l3⟩ := h1
      refine ⟨Η, ?_, ih h2⟩
      rw [restrict_by_iff]
      exact ⟨path_restr' l1 rt, path_restr' l2 rt, l3⟩

/-- Every restricted canonical path starting from the root `Θ` lifts to a path in
`Set.GeneratedSubmodel Θ r`. -/
theorem path_root (Θ : Set (Form TotalSet)) (r : Set (Form TotalSet) → Prop)
    {Γ : Set (Form TotalSet)} {n : ℕ} :
    path (restrict_by r Canonical.R) Θ Γ n → path (Set.GeneratedSubmodel Θ r).R Θ Γ n := by
  induction n generalizing Γ with
  | zero => rw [path_zero, path_zero]; exact id
  | succ n ih =>
      rw [path_succ, path_succ]
      intro ⟨Δ, h1, h2⟩
      refine ⟨Δ, ?_, ih h2⟩
      rw [Set.GeneratedSubmodel_R]
      refine ⟨⟨n, h2⟩, ⟨n + 1, ?_⟩, ?_⟩
      · rw [path_succ]; exact ⟨Δ, h1, h2⟩
      · rw [restrict_by_iff] at h1; exact h1.2.2

/-- Witnessed generated submodel of `Canonical` rooted at a witnessed MCS `Θ`. -/
@[reducible]
def WitnessedModel {Θ : Set (Form TotalSet)} (_ : MCS Θ) (_ : witnessed Θ) :
    GeneralModel TotalSet :=
  Set.GeneratedSubmodel Θ witnessed

/-- Definitional expansion of `WitnessedModel`. -/
lemma WitnessedModel_def {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    WitnessedModel mcs wit = Set.GeneratedSubmodel Θ witnessed := rfl
/-- World universe of `WitnessedModel mcs wit`. -/
@[simp] theorem WitnessedModel_W {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    (WitnessedModel mcs wit).W = Set (Form TotalSet) := rfl
/-- Accessibility relation of `WitnessedModel mcs wit`. -/
@[simp] theorem WitnessedModel_R {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    (WitnessedModel mcs wit).R = (Set.GeneratedSubmodel Θ witnessed).R := rfl
/-- Propositional valuation of `WitnessedModel mcs wit`. -/
@[simp] theorem WitnessedModel_Vp {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (p : PROP) :
    (WitnessedModel mcs wit).Vₚ p = (Set.GeneratedSubmodel Θ witnessed).Vₚ p := rfl
/-- Nominal valuation of `WitnessedModel mcs wit`. -/
@[simp] theorem WitnessedModel_Vn {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (i : NOM TotalSet) :
    (WitnessedModel mcs wit).Vₙ i = (Set.GeneratedSubmodel Θ witnessed).Vₙ i := rfl

/-- Witnessed generated state-variable assignment rooted at `Θ`. -/
def WitnessedI {Θ : Set (Form TotalSet)} (_ : MCS Θ) (_ : witnessed Θ) :
    GeneralI (Set (Form TotalSet)) :=
  Set.GeneratedSubI Θ witnessed

/-- Definitional expansion of `WitnessedI`. -/
lemma WitnessedI_def {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    WitnessedI mcs wit = Set.GeneratedSubI Θ witnessed := rfl
/-- Value of `WitnessedI mcs wit` at state variable `x`. -/
@[simp] theorem WitnessedI_apply {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (x : SVAR) : WitnessedI mcs wit x = Set.GeneratedSubI Θ witnessed x := rfl

/-- Dummy-padded completion of `WitnessedModel`: any nominal with an empty valuation is mapped to
the singleton `{ {Form.bttm} }` with a dummy edge `{Form.bttm} → Θ`. -/
@[reducible]
noncomputable def CompletedModel {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    GeneralModel TotalSet where
  W := Set (Form TotalSet)
  R := fun Γ Δ ↦ (WitnessedModel mcs wit).R Γ Δ ∨ (Γ = {Form.bttm} ∧ Δ = Θ)
  Vₚ := fun p ↦ (WitnessedModel mcs wit).Vₚ p
  Vₙ := fun i ↦ by
    classical
    exact if (WitnessedModel mcs wit).Vₙ i ≠ ∅
          then (WitnessedModel mcs wit).Vₙ i
          else {{Form.bttm}}

/-- Definitional expansion of `CompletedModel`. -/
lemma CompletedModel_def {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    CompletedModel mcs wit =
      { W := Set (Form TotalSet)
        R := fun Γ Δ ↦ (WitnessedModel mcs wit).R Γ Δ ∨ (Γ = {Form.bttm} ∧ Δ = Θ)
        Vₚ := fun p ↦ (WitnessedModel mcs wit).Vₚ p
        Vₙ := fun i ↦
          @ite _ ((WitnessedModel mcs wit).Vₙ i ≠ ∅)
            (@instDecidableNot _ (Classical.propDecidable _))
            ((WitnessedModel mcs wit).Vₙ i) {{Form.bttm}} } := rfl
/-- World universe of `CompletedModel mcs wit`. -/
@[simp] theorem CompletedModel_W {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    (CompletedModel mcs wit).W = Set (Form TotalSet) := rfl
/-- Accessibility relation of `CompletedModel mcs wit`. -/
@[simp] theorem CompletedModel_R {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (Γ Δ : Set (Form TotalSet)) :
    (CompletedModel mcs wit).R Γ Δ =
      ((WitnessedModel mcs wit).R Γ Δ ∨ (Γ = {Form.bttm} ∧ Δ = Θ)) := rfl
/-- Propositional valuation of `CompletedModel mcs wit`. -/
@[simp] theorem CompletedModel_Vp {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (p : PROP) : (CompletedModel mcs wit).Vₚ p = (WitnessedModel mcs wit).Vₚ p := rfl
/-- Nominal valuation of `CompletedModel mcs wit`. -/
@[simp] theorem CompletedModel_Vn {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (i : NOM TotalSet) :
    (CompletedModel mcs wit).Vₙ i =
      @ite _ ((WitnessedModel mcs wit).Vₙ i ≠ ∅)
        (@instDecidableNot _ (Classical.propDecidable _))
        ((WitnessedModel mcs wit).Vₙ i) {{Form.bttm}} := rfl

/-- Branch reduction of `(CompletedModel mcs wit).Vₙ i` in the nonempty case. -/
lemma CompletedModel_Vn_of_ne_empty {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    {i : NOM TotalSet} (h : (WitnessedModel mcs wit).Vₙ i ≠ ∅) :
    (CompletedModel mcs wit).Vₙ i = (WitnessedModel mcs wit).Vₙ i := by
  rw [CompletedModel_Vn]; split_ifs; rfl

/-- Branch reduction of `(CompletedModel mcs wit).Vₙ i` in the empty case. -/
lemma CompletedModel_Vn_of_eq_empty {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    {i : NOM TotalSet} (h : (WitnessedModel mcs wit).Vₙ i = ∅) :
    (CompletedModel mcs wit).Vₙ i = {{Form.bttm}} := by
  rw [CompletedModel_Vn]
  split_ifs with hne
  · exact absurd h hne
  · rfl

/-- Dummy-padded completion of `WitnessedI`: any state variable with an empty denotation is
mapped to the singleton `{ {Form.bttm} }`. -/
noncomputable def CompletedI {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    GeneralI (Set (Form TotalSet)) := fun x ↦ by
  classical
  exact if WitnessedI mcs wit x ≠ ∅ then WitnessedI mcs wit x else {{Form.bttm}}

/-- Definitional expansion of `CompletedI`. -/
lemma CompletedI_def {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    CompletedI mcs wit =
      fun x ↦
        @ite _ (WitnessedI mcs wit x ≠ ∅)
          (@instDecidableNot _ (Classical.propDecidable _))
          (WitnessedI mcs wit x) {{Form.bttm}} := rfl
/-- Value of `CompletedI mcs wit` at state variable `x`. -/
@[simp] theorem CompletedI_apply {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (x : SVAR) :
    CompletedI mcs wit x =
      @ite _ (WitnessedI mcs wit x ≠ ∅)
        (@instDecidableNot _ (Classical.propDecidable _))
        (WitnessedI mcs wit x) {{Form.bttm}} := rfl

/-- Branch reduction of `CompletedI mcs wit x` when `WitnessedI mcs wit x ≠ ∅`. -/
lemma CompletedI_apply_of_ne_empty {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    {x : SVAR} (h : WitnessedI mcs wit x ≠ ∅) :
    CompletedI mcs wit x = WitnessedI mcs wit x := by
  rw [CompletedI_apply]; split_ifs; rfl

/-- Branch reduction of `CompletedI mcs wit x` when `WitnessedI mcs wit x = ∅`. -/
lemma CompletedI_apply_of_eq_empty {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    {x : SVAR} (h : WitnessedI mcs wit x = ∅) :
    CompletedI mcs wit x = {{Form.bttm}} := by
  rw [CompletedI_apply]
  split_ifs with hne
  · exact absurd h hne
  · rfl

end GeneratedAndCompletedModels

section SubsingletonValuations

/-- Every nominal denotes at most one reachable world in a generated submodel rooted at an MCS. -/
lemma subsingleton_valuation {Θ : Set (Form TotalSet)} {R : Set (Form TotalSet) → Prop}
    (i : NOM TotalSet) (Θ_MCS : MCS Θ) :
    ((Set.GeneratedSubmodel Θ R).Vₙ i).Subsingleton := by
  classical
  intro Γ hΓ Δ hΔ
  rw [Set.GeneratedSubmodel_Vn, Set.mem_ofPred_eq, Canonical_Vn, Set.mem_ofPred_eq] at hΓ hΔ
  obtain ⟨⟨n, h1⟩, Γ_MCS, Γ_i⟩ := hΓ
  obtain ⟨⟨m, h2⟩, Δ_MCS, Δ_i⟩ := hΔ
  by_contra hne
  rw [Set.ext_iff, not_forall] at hne
  obtain ⟨φ, hφ⟩ := hne
  rw [iff_iff_implies_and_implies, not_and_or, not_imp, not_imp] at hφ
  rcases hφ with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · apply h4
    have hpos := restrict_R_iter_pos h1 ((Proof.MCS_conj Γ_MCS i φ).mp ⟨Γ_i, h3⟩)
    have hthm := Proof.MCS_mp Θ_MCS (Proof.MCS_thm Θ_MCS (Proof.ax_nom_instance i n m)) hpos
    exact Proof.MCS_mp Δ_MCS (restrict_R_iter_nec hthm h2) Δ_i
  · apply h4
    have hpos := restrict_R_iter_pos h2 ((Proof.MCS_conj Δ_MCS i φ).mp ⟨Δ_i, h3⟩)
    have hthm := Proof.MCS_mp Θ_MCS (Proof.MCS_thm Θ_MCS (Proof.ax_nom_instance i m n)) hpos
    exact Proof.MCS_mp Γ_MCS (restrict_R_iter_nec hthm h1) Γ_i

/-- Every state variable denotes at most one reachable world in a generated submodel rooted at an
MCS. -/
lemma subsingleton_i {Θ : Set (Form TotalSet)} {R : Set (Form TotalSet) → Prop}
    (x : SVAR) (Θ_MCS : MCS Θ) : (Set.GeneratedSubI Θ R x).Subsingleton := by
  classical
  intro Γ hΓ Δ hΔ
  rw [Set.GeneratedSubI_apply, Set.mem_ofPred_eq, CanonicalI_apply, Set.mem_ofPred_eq] at hΓ hΔ
  obtain ⟨⟨n, h1⟩, Γ_MCS, Γ_x⟩ := hΓ
  obtain ⟨⟨m, h2⟩, Δ_MCS, Δ_x⟩ := hΔ
  by_contra hne
  rw [Set.ext_iff, not_forall] at hne
  obtain ⟨φ, hφ⟩ := hne
  rw [iff_iff_implies_and_implies, not_and_or, not_imp, not_imp] at hφ
  rcases hφ with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · apply h4
    have hpos := restrict_R_iter_pos h1 ((Proof.MCS_conj Γ_MCS x φ).mp ⟨Γ_x, h3⟩)
    have hthm := Proof.MCS_mp Θ_MCS (Proof.MCS_thm Θ_MCS (Proof.ax_nom_instance' x n m)) hpos
    exact Proof.MCS_mp Δ_MCS (restrict_R_iter_nec hthm h2) Δ_x
  · apply h4
    have hpos := restrict_R_iter_pos h2 ((Proof.MCS_conj Δ_MCS x φ).mp ⟨Δ_x, h3⟩)
    have hthm := Proof.MCS_mp Θ_MCS (Proof.MCS_thm Θ_MCS (Proof.ax_nom_instance' x m n)) hpos
    exact Proof.MCS_mp Γ_MCS (restrict_R_iter_nec hthm h1) Γ_x

/-- Nominal valuations are subsingletons in `WitnessedModel mcs wit`. -/
lemma wit_subsingleton_valuation {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (i : NOM TotalSet) : ((WitnessedModel mcs wit).Vₙ i).Subsingleton := by
  rw [WitnessedModel_Vn]; exact subsingleton_valuation i mcs

/-- State-variable assignments are subsingletons in `WitnessedI mcs wit`. -/
lemma wit_subsingleton_i {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (x : SVAR) : (WitnessedI mcs wit x).Subsingleton := by
  rw [WitnessedI_apply]; exact subsingleton_i x mcs

/-- Every nominal denotes a unique singleton world set in `CompletedModel mcs wit`. -/
lemma completed_singleton_valuation {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (i : NOM TotalSet) : ∃ Γ : Set (Form TotalSet), (CompletedModel mcs wit).Vₙ i = {Γ} := by
  rw [CompletedModel_Vn]
  split_ifs with h
  · obtain ⟨Γ, hΓ⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact ⟨Γ, (Set.subsingleton_iff_singleton hΓ).mp (wit_subsingleton_valuation mcs wit i)⟩
  · exact ⟨{Form.bttm}, rfl⟩

/-- Every state variable denotes a unique singleton world set in `CompletedI mcs wit`. -/
lemma completed_singleton_i {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (x : SVAR) : ∃ Γ : Set (Form TotalSet), CompletedI mcs wit x = {Γ} := by
  rw [CompletedI_apply]
  split_ifs with h
  · obtain ⟨Γ, hΓ⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact ⟨Γ, (Set.subsingleton_iff_singleton hΓ).mp (wit_subsingleton_i mcs wit x)⟩
  · exact ⟨{Form.bttm}, rfl⟩

end SubsingletonValuations

section StandardCompletedModel

/-- Reachability of a world `Γ` from `Θ` along the witnessed generated submodel relation. -/
def Set.MCS_in (Γ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) : Prop :=
  ∃ n, path (WitnessedModel mcs wit).R Θ Γ n

/-- Definitional expansion of `Set.MCS_in`. -/
lemma Set.MCS_in_def (Γ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    Set.MCS_in Γ mcs wit = ∃ n, path (WitnessedModel mcs wit).R Θ Γ n := rfl
/-- Characterization of `Set.MCS_in`. -/
theorem Set.MCS_in_iff (Γ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    Set.MCS_in Γ mcs wit ↔ ∃ n, path (WitnessedModel mcs wit).R Θ Γ n := Iff.rfl

/-- Every `MCS_in` world is itself a witnessed maximal consistent set. -/
theorem mcs_in_prop {Γ Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    Set.MCS_in Γ mcs wit → (MCS Γ ∧ witnessed Γ) := by
  intro h
  rw [Set.MCS_in_iff] at h
  obtain ⟨n, h⟩ := h
  cases n with
  | zero => rw [path_zero] at h; subst h; exact ⟨mcs, wit⟩
  | succ n =>
      rw [path_succ] at h
      obtain ⟨Δ, h1, _⟩ := h
      rw [WitnessedModel_R, Set.GeneratedSubmodel_R] at h1
      obtain ⟨_, ⟨m, h4⟩, h5⟩ := h1
      rw [Canonical_R, restrict_by_iff] at h5
      exact ⟨h5.2.1, path_restr' h4 wit⟩

/-- Every `MCS_in` world is reachable from `Θ` along `restrict_by witnessed Canonical.R`. -/
theorem mcs_in_wit {Γ Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    Set.MCS_in Γ mcs wit → (∃ n, path (restrict_by witnessed Canonical.R) Θ Γ n) := by
  intro h
  rw [Set.MCS_in_iff] at h
  obtain ⟨n, h⟩ := h
  refine ⟨n, ?_⟩
  cases n with
  | zero => rw [path_zero] at h ⊢; exact h
  | succ n =>
      rw [path_succ] at h ⊢
      obtain ⟨Δ, h1, h2⟩ := h
      rw [WitnessedModel_R] at h1 h2
      refine ⟨Δ, ?_, submodel_canonical_path Θ witnessed wit h2⟩
      rw [Set.GeneratedSubmodel_R] at h1
      obtain ⟨⟨_, l⟩, ⟨_, r1⟩, r2⟩ := h1
      rw [restrict_by_iff]
      exact ⟨path_restr' l wit, path_restr' r1 wit, r2⟩

/-- Predicate indicating whether the dummy state `{Form.bttm}` is required by some nominal or
state variable in the completed model. -/
def needs_dummy {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) : Prop :=
  (∃ i, (CompletedModel mcs wit).Vₙ i = {{Form.bttm}}) ∨
  (∃ x, CompletedI mcs wit x = {{Form.bttm}})

/-- Definitional expansion of `needs_dummy`. -/
lemma needs_dummy_def {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    needs_dummy mcs wit =
      ((∃ i, (CompletedModel mcs wit).Vₙ i = {{Form.bttm}}) ∨
       (∃ x, CompletedI mcs wit x = {{Form.bttm}})) := rfl
/-- Characterization of `needs_dummy`. -/
theorem needs_dummy_iff {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    needs_dummy mcs wit ↔
      (∃ i, (CompletedModel mcs wit).Vₙ i = {{Form.bttm}}) ∨
      (∃ x, CompletedI mcs wit x = {{Form.bttm}}) := Iff.rfl

/-- Predicate identifying the glued dummy world `{Form.bttm}` when `needs_dummy` holds. -/
def Set.is_dummy (Γ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) : Prop :=
  needs_dummy mcs wit ∧ Γ = {Form.bttm}

/-- Definitional expansion of `Set.is_dummy`. -/
lemma Set.is_dummy_def (Γ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    Set.is_dummy Γ mcs wit = (needs_dummy mcs wit ∧ Γ = {Form.bttm}) := rfl
/-- Characterization of `Set.is_dummy`. -/
theorem Set.is_dummy_iff (Γ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    Set.is_dummy Γ mcs wit ↔ needs_dummy mcs wit ∧ Γ = {Form.bttm} := Iff.rfl

/-- The chosen representative of `(CompletedModel mcs wit).Vₙ i` is either an `MCS_in` world or
the dummy state. -/
theorem choose_subtype {Θ : Set (Form TotalSet)} {i : NOM TotalSet} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    Set.MCS_in (completed_singleton_valuation mcs wit i).choose mcs wit ∨
      Set.is_dummy (completed_singleton_valuation mcs wit i).choose mcs wit := by
  apply choice_intro (fun Γ ↦ Set.MCS_in Γ mcs wit ∨ Set.is_dummy Γ mcs wit)
  intro Γ h
  rw [CompletedModel_Vn, WitnessedModel_Vn, Set.GeneratedSubmodel_Vn] at h
  split_ifs at h with hc
  · have hmem : Γ ∈ {Γ | (∃ n, path (restrict_by witnessed Canonical.R) Θ Γ n) ∧
        Γ ∈ Canonical.Vₙ i} := by rw [h]; exact Set.mem_singleton Γ
    obtain ⟨n, pth⟩ := hmem.1
    refine Or.inl ?_
    rw [Set.MCS_in_iff, WitnessedModel_R]
    exact ⟨n, path_root Θ witnessed pth⟩
  · refine Or.inr ⟨Or.inl ⟨i, ?_⟩, (Set.singleton_eq_singleton_iff.mp h).symm⟩
    exact CompletedModel_Vn_of_eq_empty mcs wit (Classical.not_not.mp hc)

/-- The chosen representative of `CompletedI mcs wit i` is either an `MCS_in` world or the dummy
state. -/
theorem choose_subtype' {Θ : Set (Form TotalSet)} {i : SVAR} (mcs : MCS Θ) (wit : witnessed Θ) :
    Set.MCS_in (completed_singleton_i mcs wit i).choose mcs wit ∨
      Set.is_dummy (completed_singleton_i mcs wit i).choose mcs wit := by
  apply choice_intro (fun Γ ↦ Set.MCS_in Γ mcs wit ∨ Set.is_dummy Γ mcs wit)
  intro Γ h
  rw [CompletedI_apply, WitnessedI_apply, Set.GeneratedSubI_apply] at h
  split_ifs at h with hc
  · have hmem : Γ ∈ {Γ | (∃ n, path (restrict_by witnessed Canonical.R) Θ Γ n) ∧
        Γ ∈ CanonicalI i} := by rw [h]; exact Set.mem_singleton Γ
    obtain ⟨n, pth⟩ := hmem.1
    refine Or.inl ?_
    rw [Set.MCS_in_iff, WitnessedModel_R]
    exact ⟨n, path_root Θ witnessed pth⟩
  · refine Or.inr ⟨Or.inr ⟨i, ?_⟩, (Set.singleton_eq_singleton_iff.mp h).symm⟩
    exact CompletedI_apply_of_eq_empty mcs wit (Classical.not_not.mp hc)

/-- Standard Kripke model obtained from `CompletedModel` by restricting states to `MCS_in` worlds
plus the dummy state when needed. -/
@[reducible]
noncomputable def StandardCompletedModel {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) : Model TotalSet where
  W := {Γ : Set (Form TotalSet) // Set.MCS_in Γ mcs wit ∨ Set.is_dummy Γ mcs wit}
  R := fun Γ Δ ↦ (CompletedModel mcs wit).R Γ.1 Δ.1
  Vₚ := fun p ↦ {Γ | Γ.1 ∈ (CompletedModel mcs wit).Vₚ p}
  Vₙ := fun i ↦ ⟨(completed_singleton_valuation mcs wit i).choose, choose_subtype mcs wit⟩

/-- World universe of `StandardCompletedModel mcs wit`. -/
@[simp] theorem StandardCompletedModel_W {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    (StandardCompletedModel mcs wit).W =
      {Γ : Set (Form TotalSet) // Set.MCS_in Γ mcs wit ∨ Set.is_dummy Γ mcs wit} := rfl
/-- Accessibility relation of `StandardCompletedModel mcs wit`. -/
@[simp] theorem StandardCompletedModel_R {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) (Γ Δ : (StandardCompletedModel mcs wit).W) :
    (StandardCompletedModel mcs wit).R Γ Δ = (CompletedModel mcs wit).R Γ.1 Δ.1 := rfl
/-- Propositional valuation of `StandardCompletedModel mcs wit`. -/
@[simp] theorem StandardCompletedModel_Vp {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) (p : PROP) :
    (StandardCompletedModel mcs wit).Vₚ p =
      {Γ : (StandardCompletedModel mcs wit).W | Γ.1 ∈ (CompletedModel mcs wit).Vₚ p} := rfl
/-- Nominal valuation of `StandardCompletedModel mcs wit`. -/
@[simp] theorem StandardCompletedModel_Vn {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) (i : NOM TotalSet) :
    (StandardCompletedModel mcs wit).Vₙ i =
      ⟨(completed_singleton_valuation mcs wit i).choose, choose_subtype mcs wit⟩ := rfl

/-- Standard state-variable assignment paired with `StandardCompletedModel mcs wit`. -/
noncomputable def StandardCompletedI {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) : I (StandardCompletedModel mcs wit).W :=
  fun x ↦ ⟨(completed_singleton_i mcs wit x).choose, choose_subtype' mcs wit⟩

/-- Definitional expansion of `StandardCompletedI`. -/
lemma StandardCompletedI_def {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ) :
    StandardCompletedI mcs wit =
      fun x ↦ ⟨(completed_singleton_i mcs wit x).choose, choose_subtype' mcs wit⟩ := rfl
/-- Value of `StandardCompletedI mcs wit` at state variable `x`. -/
@[simp] theorem StandardCompletedI_apply {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) (x : SVAR) :
    StandardCompletedI mcs wit x =
      ⟨(completed_singleton_i mcs wit x).choose, choose_subtype' mcs wit⟩ := rfl

/-- Semantic duality between universal and existential state-variable binders. -/
theorem sat_dual_all_ex {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {x : SVAR}
    {φ : Form N} :
    ((M, s, g) ⊨ (all x, φ)) ↔ (M, s, g) ⊨ ∼(ex x, ∼φ) := by
  rw [Form.bind_dual_def, neg_sat, neg_sat, Classical.not_not, Sat_bind, Sat_bind]
  constructor
  · intro h g' var; rw [neg_sat, neg_sat, Classical.not_not]; exact h g' var
  · intro h g' var; have := h g' var; rw [neg_sat, neg_sat, Classical.not_not] at this; exact this

/-- Semantic duality between necessity `□` and possibility `◇`. -/
theorem sat_dual_nec_pos {N : Set ℕ} {M : Model N} {s : M.W} {g : I M.W} {φ : Form N} :
    ((M, s, g) ⊨ (□ φ)) ↔ (M, s, g) ⊨ ∼(◇ ∼φ) := by
  rw [Form.diamond_def, neg_sat, neg_sat, Classical.not_not, Sat_box, Sat_box]
  constructor
  · intro h s' r; rw [neg_sat, neg_sat, Classical.not_not]; exact h s' r
  · intro h s' r; have := h s' r; rw [neg_sat, neg_sat, Classical.not_not] at this; exact this

/-- Embed a reachable `MCS_in` world `Δ` into the state space of `StandardCompletedModel`. -/
def coe (Δ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ) (wit : witnessed Θ)
    (h : Set.MCS_in Δ mcs wit) : (StandardCompletedModel mcs wit).W :=
  ⟨Δ, Or.inl h⟩

/-- Definitional expansion of `coe`. -/
lemma coe_def (Δ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) (h : Set.MCS_in Δ mcs wit) : coe Δ mcs wit h = ⟨Δ, Or.inl h⟩ := rfl
/-- Underlying formula set of `coe Δ mcs wit h`. -/
@[simp] theorem coe_val (Δ : Set (Form TotalSet)) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) (h : Set.MCS_in Δ mcs wit) : (coe Δ mcs wit h).1 = Δ := rfl

/-- Truth-lemma predicate for `φ`: membership in any `MCS_in` state coincides with satisfaction in
`StandardCompletedModel`. -/
def statement (φ : Form TotalSet) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) : Prop :=
  ∀ {Δ : Set (Form TotalSet)}, (h : Set.MCS_in Δ mcs wit) →
    (φ ∈ Δ ↔ (StandardCompletedModel mcs wit, coe Δ mcs wit h, StandardCompletedI mcs wit) ⊨ φ)

/-- Definitional expansion of `statement`. -/
lemma statement_def (φ : Form TotalSet) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    statement φ mcs wit =
      (∀ {Δ : Set (Form TotalSet)}, (h : Set.MCS_in Δ mcs wit) →
        (φ ∈ Δ ↔
          (StandardCompletedModel mcs wit, coe Δ mcs wit h, StandardCompletedI mcs wit) ⊨ φ)) :=
  rfl

/-- Characterization of `statement`. -/
theorem statement_iff (φ : Form TotalSet) {Θ : Set (Form TotalSet)} (mcs : MCS Θ)
    (wit : witnessed Θ) :
    statement φ mcs wit ↔
      ∀ {Δ : Set (Form TotalSet)}, (h : Set.MCS_in Δ mcs wit) →
        (φ ∈ Δ ↔
          (StandardCompletedModel mcs wit, coe Δ mcs wit h, StandardCompletedI mcs wit) ⊨ φ) :=
  Iff.rfl

end StandardCompletedModel

end Papers.arxiv_2606_19761
