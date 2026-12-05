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
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.Truth
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.OddNoms
public import Papers.arxiv_2606_19761.Soundness
public import Papers.arxiv_2606_19761.Lindenbaum
public import Papers.arxiv_2606_19761.LanguageExtension
public import Papers.arxiv_2606_19761.Conservativity
public import Papers.arxiv_2606_19761.CanonicalModel
public import Papers.arxiv_2606_19761.TruthLemma

/-!
# Model Existence and Strong Completeness Theorem for Hybrid Logic $L(\forall)$

Assembles the semantic/syntactic bridge lemmas (`satisfiable_iff_nocontradiction`,
`unsatisfiable_iff_contradiction`, `notsatnot`, `notprove_consistentnot`), the equivalence
between completeness and model existence (`ModelExistence`), upward consistency under language
expansion (`consistent_total` via backward syntactic conservativity), the model-existence theorem
(`cons_sat`) routing through `ExtendedLindenbaumLemma`, `TruthLemma`, `sat_odd_noms'`, and
`sat_total`, and the main strong completeness theorem `Completeness` for every nonempty nominal
index set `N : Set ℕ`, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), together with multi-world intended-domain non-vacuity checks.

## Main declarations

- `Papers.arxiv_2606_19761.satisfiable_iff_nocontradiction`,
  `unsatisfiable_iff_contradiction`, `notsatnot`, `notprove_consistentnot`: semantic and
  syntactic contradiction bridges.
- `Papers.arxiv_2606_19761.completeness_statement`, `cons_sat_statement`, `ModelExistence`:
  equivalence between completeness and satisfiability of every consistent set.
- `Papers.arxiv_2606_19761.consistent_total`, `cons_sat`: model existence via odd-nominal
  witnessed Lindenbaum extension and completed-model pullback.
- `Papers.arxiv_2606_19761.Completeness`: strong completeness `(Γ ⊨ φ) → (Γ ⊢ φ)` for
  nonempty nominal index sets `N`.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Step I; §4 Structural freshness;
  §6 The Lean 4 development; §9 Results).
- `lean-listings/Hybrid-Completeness.lean`: complete module
  translation.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

section Lemmas

/-- A formula set `Γ` is satisfiable if and only if it does not semantically entail `⊥`. -/
theorem satisfiable_iff_nocontradiction {N : Set ℕ} (Γ : Set (Form N)) :
    satisfiable Γ ↔ Γ ⊭ ⊥ := by
  rw [satisfiable_iff, entails_iff]
  constructor
  · rintro ⟨M, s, g, h⟩ hent
    have hbot := hent M s g h
    rw [Sat_bttm] at hbot
    exact hbot
  · intro hnot
    classical
    by_contra hno
    apply hnot
    intro M s g hsat
    exact False.elim (hno ⟨M, s, g, hsat⟩)

/-- A formula set `Γ` is unsatisfiable if and only if it semantically entails `⊥`. -/
theorem unsatisfiable_iff_contradiction {N : Set ℕ} (Γ : Set (Form N)) :
    ¬satisfiable Γ ↔ Γ ⊨ ⊥ := by
  have h := not_congr (satisfiable_iff_nocontradiction Γ)
  rwa [Classical.not_not] at h

/-- Semantic entailment `Γ ⊨ φ` holds if and only if `Γ ∪ {∼φ}` is unsatisfiable. -/
theorem notsatnot {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} :
    (Γ ⊨ φ) ↔ ¬satisfiable (Γ ∪ {∼φ}) := by
  rw [unsatisfiable_iff_contradiction, ← SemanticDeduction, entails_iff, entails_iff]
  constructor
  · intro h M s g hΓ
    rw [← Form.neg_def, neg_sat, neg_sat, Classical.not_not]
    exact h M s g hΓ
  · intro h M s g hΓ
    have h' := h M s g hΓ
    rw [← Form.neg_def, neg_sat, neg_sat, Classical.not_not] at h'
    exact h'

/-- If `φ` is not syntactically derivable from `Γ`, then `Γ ∪ {∼φ}` is consistent. -/
theorem notprove_consistentnot {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N} :
    (Γ ⊬ φ) → consistent (Γ ∪ {∼φ}) := by
  intro h
  rw [consistent_iff]
  intro habs
  exact h (Proof.dn_equiv_premise.mp (Proof.Deduction.mpr habs))

end Lemmas

section ModelExistenceEquivalence

/-- Statement of strong completeness over nominal index set `N`. -/
def completeness_statement (N : Set ℕ) : Prop :=
  ∀ (Γ : Set (Form N)) (φ : Form N), Γ ⊨ φ → (∃ _ : Γ ⊢ φ, True)

/-- Definitional expansion of `completeness_statement`. -/
lemma completeness_statement_def (N : Set ℕ) :
    completeness_statement N =
      ∀ (Γ : Set (Form N)) (φ : Form N), Γ ⊨ φ → (∃ _ : Γ ⊢ φ, True) := rfl

/-- Characterization of `completeness_statement`. -/
theorem completeness_statement_iff (N : Set ℕ) :
    completeness_statement N ↔
      ∀ (Γ : Set (Form N)) (φ : Form N), Γ ⊨ φ → (∃ _ : Γ ⊢ φ, True) := Iff.rfl

/-- Statement of model existence over nominal index set `N`: every consistent formula set is
satisfiable. -/
def cons_sat_statement (N : Set ℕ) : Prop :=
  ∀ (Γ : Set (Form N)), consistent Γ → satisfiable Γ

/-- Definitional expansion of `cons_sat_statement`. -/
lemma cons_sat_statement_def (N : Set ℕ) :
    cons_sat_statement N = ∀ (Γ : Set (Form N)), consistent Γ → satisfiable Γ := rfl

/-- Characterization of `cons_sat_statement`. -/
theorem cons_sat_statement_iff (N : Set ℕ) :
    cons_sat_statement N ↔ ∀ (Γ : Set (Form N)), consistent Γ → satisfiable Γ := Iff.rfl

/-- Equivalence between strong completeness and model existence over `Form N`. -/
theorem ModelExistence {N : Set ℕ} : completeness_statement N ↔ cons_sat_statement N := by
  rw [completeness_statement_iff, cons_sat_statement_iff]
  constructor
  · intro h Γ hcons
    classical
    by_contra hnot_sat
    rw [unsatisfiable_iff_contradiction] at hnot_sat
    obtain ⟨hpf, _⟩ := h Γ ⊥ hnot_sat
    exact consistent_iff.mp hcons hpf
  · intro h Γ φ hent
    classical
    by_contra hnot
    have hnotpf : Γ ⊬ φ := fun pf ↦ hnot ⟨pf, trivial⟩
    have hcons : consistent (Γ ∪ {∼φ}) := notprove_consistentnot hnotpf
    have hsat : satisfiable (Γ ∪ {∼φ}) := h (Γ ∪ {∼φ}) hcons
    exact (notsatnot.mp hent) hsat

end ModelExistenceEquivalence

section ConsSatAndCompleteness

/-- Lift syntactic consistency from base language `Form N` to the totalized image `Set.total Γ`
when `N` is nonempty, via backward syntactic conservativity. -/
lemma consistent_total {N : Set ℕ} (Γ : Set (Form N)) (hN : N.Nonempty) (h : consistent Γ) :
    consistent (Set.total Γ) := by
  rw [consistent_iff] at h ⊢
  intro hcon
  exact h (syntactic_conservativity hN (φ := (⊥ : Form N)) hcon)

/-- Model existence theorem: every consistent set of formulas over a nonempty nominal vocabulary
`N` is satisfiable in a Kripke model. -/
theorem cons_sat {N : Set ℕ} (Γ : Set (Form N)) (hN : N.Nonempty) (h : consistent Γ) :
    satisfiable Γ := by
  have hcons' := consistent_total Γ hN h
  obtain ⟨Θ, hsub, hmcs, hwit⟩ := ExtendedLindenbaumLemma (Set.total Γ) hcons'
  let M := StandardCompletedModel hmcs hwit
  let g := StandardCompletedI hmcs hwit
  have hΘ_in : Set.MCS_in Θ hmcs hwit := by
    rw [Set.MCS_in_iff]
    exact ⟨0, by rw [path_zero]⟩
  let s : M.W := coe Θ hmcs hwit hΘ_in
  refine ⟨Model.ofTotal M.odd_noms_inv, s, g, ?_⟩
  rw [sat_set_iff]
  intro φ hφ
  have hmem' : φ.total.odd_noms ∈ Set.odd_noms (Set.total Γ) :=
    mem_set_odd_noms_iff.mpr ⟨φ.total, mem_set_total_iff.mpr ⟨φ, hφ, rfl⟩, rfl⟩
  have hmem : φ.total.odd_noms ∈ Θ := hsub hmem'
  have hsat_odd : (M, s, g) ⊨ φ.total.odd_noms :=
    ((statement_iff _ _ _).mp (TruthLemma φ.total.odd_noms hmcs hwit) hΘ_in).mp hmem
  have hsat_total : (M.odd_noms_inv, s, g) ⊨ φ.total :=
    (sat_odd_noms' (M := M) (s := s) (g := g) (φ := φ.total)).mp hsat_odd
  exact (sat_total M.odd_noms_inv s g φ).mp hsat_total

/-- Strong completeness theorem for hybrid logic $L(\forall)$: for every nonempty nominal
index set `N`, if `Γ ⊨ φ` then `Γ ⊢ φ`. -/
noncomputable def Completeness {N : Set ℕ} (hN : N.Nonempty) :
    ∀ (Γ : Set (Form N)) (φ : Form N), Γ ⊨ φ → Γ ⊢ φ := by
  intro Γ φ hent
  have hcons_sat : cons_sat_statement N :=
    (cons_sat_statement_iff N).mpr (fun Δ hcons ↦ cons_sat Δ hN hcons)
  have hex : ∃ _ : Γ ⊢ φ, True :=
    ((completeness_statement_iff N).mp (ModelExistence.mpr hcons_sat)) Γ φ hent
  exact Exists.choose hex

end ConsSatAndCompleteness

section NonVacuity

private def twoNomSet : Set ℕ := {0, 1}

private lemma twoNomSet_nonempty : twoNomSet.Nonempty := ⟨0, Or.inl rfl⟩

private def nomZero : NOM twoNomSet := ⟨0, Or.inl rfl⟩

private def propZero : PROP := ⟨0⟩

private def svarZero : SVAR := ⟨0⟩

private def sampleSet : Set (Form twoNomSet) :=
  {Form.nom nomZero, ◇ (Form.prop propZero ⋀ ∼Form.nom nomZero),
    ex svarZero, ◇ (Form.svar svarZero)}

private theorem sampleSet_satisfiable : satisfiable sampleSet := by
  let M : Model twoNomSet :=
    ⟨Bool, fun u v ↦ u ≠ v, fun _ ↦ {true},
      fun i ↦ if (i.letter : ℕ) = 0 then false else true⟩
  let g₀ : I M.W := fun _ ↦ (false : Bool)
  refine ⟨M, (false : Bool), g₀, ?_⟩
  rw [sat_set_iff]
  intro φ hφ
  simp only [sampleSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hφ
  rcases hφ with rfl | rfl | rfl
  · rw [Sat_nom]
    rfl
  · rw [pos_sat]
    refine ⟨(true : Bool), by decide, ?_⟩
    rw [and_sat, Sat_prop, neg_sat, Sat_nom]
    exact ⟨rfl, by decide⟩
  · rw [ex_sat]
    let g' : I M.W := fun y ↦ if y = svarZero then (true : Bool) else (false : Bool)
    refine ⟨g', ?_, ?_⟩
    · rw [is_variant_iff]
      intro y hy
      simp [g', g₀, hy.symm]
    · rw [pos_sat]
      refine ⟨(true : Bool), by decide, ?_⟩
      rw [Sat_svar]
      simp [g']

private theorem sampleSet_consistent : consistent sampleSet := by
  rw [consistent_iff]
  intro hbot
  obtain ⟨M, s, g, hsat⟩ := sampleSet_satisfiable
  have hbot_sat := Soundness hbot M s g hsat
  rw [Sat_bttm] at hbot_sat
  exact hbot_sat

private noncomputable def sampleSet_completeness_witness :
    sampleSet ⊢ (◇ (Form.prop propZero)) := by
  apply Completeness twoNomSet_nonempty
  rw [entails_iff]
  intro M s g hsat
  rw [sat_set_iff] at hsat
  have hmem := hsat (◇ (Form.prop propZero ⋀ ∼Form.nom nomZero))
    (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [pos_sat] at hmem ⊢
  obtain ⟨s', hR, hconj⟩ := hmem
  rw [and_sat] at hconj
  exact ⟨s', hR, hconj.1⟩

end NonVacuity

end Papers.arxiv_2606_19761
