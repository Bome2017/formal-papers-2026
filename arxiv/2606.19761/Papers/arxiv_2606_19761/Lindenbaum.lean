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

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.Group.Even
public import Papers.arxiv_2606_19761.Form
public import Papers.arxiv_2606_19761.Proof
public import Papers.arxiv_2606_19761.VarSubstitutions
public import Papers.arxiv_2606_19761.ListUtils
public import Papers.arxiv_2606_19761.FormCountable
public import Papers.arxiv_2606_19761.NomSubstitutions
public import Papers.arxiv_2606_19761.ProofDeduction
public import Papers.arxiv_2606_19761.OddNoms
public import Papers.arxiv_2606_19761.NominalProofRules

/-!
# Regular, Witnessed, and Extended Lindenbaum Lemmas for Hybrid Logic $L(\forall)$

Constructs the step-by-step Lindenbaum extension `lindenbaum_next`, the indexed chain
`lindenbaum_family` (written `Γ (i, e)`), and its union `LindenbaumMCS`. Proves consistency,
maximality, and monotonicity of the chain, establishing `RegularLindenbaumLemma` for arbitrary
nominal index sets `N : Set ℕ` under standard Lean axioms. Under the structural-freshness
hypothesis `enough_noms`, establishes witnessing (`LindenbaumWitnessed`,
`WitnessedLindenbaumLemma`) and verifies `enough_noms (Set.odd_noms Γ)` by a finite-stage
even-nominal domination argument (`fresh_even_dominating`, `enough_noms_odd_step`), yielding
`ExtendedLindenbaumLemma` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_19761.lindenbaum_next`, `lindenbaum_family`, `LindenbaumMCS`:
  stepwise Henkin/Lindenbaum extension, indexed stage family `Γ (i, e)`, and limit set.
- `Papers.arxiv_2606_19761.consistent_lindenbaum_next`, `maximal_lindenbaum_next`,
  `consistent_family`, `maximal_family`, `increasing_family`, `Γ_in_family`: stagewise
  consistency, maximality, and inclusion invariants.
- `Papers.arxiv_2606_19761.at_finite_step`, `list_at_finite_step`, `LindenbaumConsistent`,
  `LindenbaumMaximal`, `RegularLindenbaumLemma`: compactness-based consistency and maximality of
  `LindenbaumMCS`.
- `Papers.arxiv_2606_19761.enough_noms`, `witness_in_next`, `witness_at_step`,
  `LindenbaumWitnessed`, `WitnessedLindenbaumLemma`: witnessing under `enough_noms`.
- `Papers.arxiv_2606_19761.zero_nocc_odd`, `even_nocc_odd`, `enough_noms_odd_base`,
  `lindenbaum_next_subset`, `family_subset`, `fresh_even_dominating`, `enough_noms_odd_step`,
  `enough_noms_odd`, `ExtendedLindenbaumLemma`: structural freshness via even nominals over
  `Set.odd_noms Γ`.

## Source correspondence

- `arxiv_with_code.tex` (§1.6 Steps C, E, and G; §3 Completeness
  via witnessed maximal consistent sets; §4 Structural freshness; §6 The Lean 4 development,
  `Lindenbaum`; §9 Results; Appendix A `Hybrid/Lindenbaum.lean`).
- `lean-listings/Hybrid-Lindenbaum.lean`: complete module
  translation (lines 1–552).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_19761

universe u

section LindenbaumConstruction

/-- One Lindenbaum extension step: adjoins `φ` (and a fresh nominal witness `ψ[c.choose // x]`
when `φ` is `ex x, ψ` and a fresh nominal exists) provided `Γ ∪ {φ}` is consistent; otherwise
returns `Γ` unchanged. -/
noncomputable def lindenbaum_next {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) : Set (Form N) := by
  classical
  exact if consistent (Γ ∪ {φ}) then
    match φ with
    | ex x, ψ =>
        if c : ∃ i : NOM N, all_nocc i (Γ ∪ {φ}) then
          Γ ∪ {φ} ∪ {ψ[c.choose // x]}
        else
          Γ ∪ {φ}
    | _ => Γ ∪ {φ}
  else
    Γ

/-- Definitional expansion of `lindenbaum_next`. -/
lemma lindenbaum_next_def {N : Set ℕ} (Γ : Set (Form N)) (φ : Form N) :
    lindenbaum_next Γ φ =
      @ite _ (consistent (Γ ∪ {φ})) (Classical.propDecidable _)
        (match φ with
        | ex x, ψ =>
            @dite _ (∃ i : NOM N, all_nocc i (Γ ∪ {φ})) (Classical.propDecidable _)
              (fun c ↦ Γ ∪ {φ} ∪ {ψ[c.choose // x]})
              (fun _ ↦ Γ ∪ {φ})
        | _ => Γ ∪ {φ})
        Γ := by
  classical
  rfl

/-- Specialization of `lindenbaum_next` to an existential formula `ex x, ψ`. -/
lemma lindenbaum_next_ex {N : Set ℕ} (Γ : Set (Form N)) (x : SVAR) (ψ : Form N) :
    lindenbaum_next Γ (ex x, ψ) =
      @ite _ (consistent (Γ ∪ {ex x, ψ})) (Classical.propDecidable _)
        (@dite _ (∃ i : NOM N, all_nocc i (Γ ∪ {ex x, ψ})) (Classical.propDecidable _)
          (fun c ↦ Γ ∪ {ex x, ψ} ∪ {ψ[c.choose // x]})
          (fun _ ↦ Γ ∪ {ex x, ψ}))
        Γ := by
  classical
  rfl

/-- When `Γ ∪ {φ}` is inconsistent, `lindenbaum_next Γ φ` equals `Γ`. -/
lemma lindenbaum_next_of_not_consistent {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N}
    (h : ¬consistent (Γ ∪ {φ})) : lindenbaum_next Γ φ = Γ := by
  rw [lindenbaum_next_def]
  split_ifs
  rfl

/-- When `Γ ∪ {ex x, ψ}` is consistent and admits a fresh nominal, `lindenbaum_next` adjoins both
`ex x, ψ` and the chosen witness `ψ[hfresh.choose // x]`. -/
lemma lindenbaum_next_ex_of_fresh {N : Set ℕ} {Γ : Set (Form N)} {x : SVAR} {ψ : Form N}
    (hc : consistent (Γ ∪ {ex x, ψ}))
    (hfresh : ∃ i : NOM N, all_nocc i (Γ ∪ {ex x, ψ})) :
    lindenbaum_next Γ (ex x, ψ) = Γ ∪ {ex x, ψ} ∪ {ψ[hfresh.choose // x]} := by
  rw [lindenbaum_next_ex]
  split_ifs
  rfl

/-- When `Γ ∪ {ex x, ψ}` is consistent with no fresh nominal, `lindenbaum_next` adjoins
`ex x, ψ` alone. -/
lemma lindenbaum_next_ex_of_not_fresh {N : Set ℕ} {Γ : Set (Form N)} {x : SVAR} {ψ : Form N}
    (hc : consistent (Γ ∪ {ex x, ψ}))
    (hfresh : ¬∃ i : NOM N, all_nocc i (Γ ∪ {ex x, ψ})) :
    lindenbaum_next Γ (ex x, ψ) = Γ ∪ {ex x, ψ} := by
  rw [lindenbaum_next_ex]
  split_ifs
  rfl

/-- If `Γ ∪ {φ}` is consistent, then `φ ∈ lindenbaum_next Γ φ`. -/
lemma mem_lindenbaum_next_self {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N}
    (hc : consistent (Γ ∪ {φ})) : φ ∈ lindenbaum_next Γ φ := by
  rw [lindenbaum_next_def]
  split_ifs
  · split
    · exact Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_singleton _))
    · exact Set.mem_union_right _ (Set.mem_singleton _)
  · split <;> exact Set.mem_union_right _ (Set.mem_singleton _)

/-- Every formula in `prev` remains in `lindenbaum_next prev φ`. -/
lemma prev_subset_lindenbaum_next {N : Set ℕ} {prev : Set (Form N)} {φ : Form N} :
    prev ⊆ lindenbaum_next prev φ := by
  intro a ha
  rw [lindenbaum_next_def]
  split_ifs
  · split
    · exact Set.mem_union_left _ (Set.mem_union_left _ ha)
    · exact Set.mem_union_left _ ha
  · split <;> exact Set.mem_union_left _ ha
  · exact ha

/-- Indexed Lindenbaum chain starting from `Γ` along formula enumeration `enum : ℕ → Form N`. -/
noncomputable def lindenbaum_family {N : Set ℕ} (enum : Nat → Form N) (Γ : Set (Form N)) :
    Nat → Set (Form N)
  | .zero => lindenbaum_next Γ (enum 0)
  | .succ n =>
      let prev_set := lindenbaum_family enum Γ n
      lindenbaum_next prev_set (enum (n + 1))

/-- Base stage equation for `lindenbaum_family`. -/
@[simp] theorem lindenbaum_family_zero {N : Set ℕ} (enum : Nat → Form N) (Γ : Set (Form N)) :
    lindenbaum_family enum Γ 0 = lindenbaum_next Γ (enum 0) := rfl

/-- Step stage equation for `lindenbaum_family`. -/
@[simp] theorem lindenbaum_family_succ {N : Set ℕ} (enum : Nat → Form N) (Γ : Set (Form N))
    (n : Nat) :
    lindenbaum_family enum Γ (n + 1) =
      lindenbaum_next (lindenbaum_family enum Γ n) (enum (n + 1)) := rfl

/-- Scoped notation `Γ (i, e)` for stage `i` of `lindenbaum_family e Γ`. -/
scoped notation Γ "(" i "," e ")" => lindenbaum_family e Γ i

/-- Limit union of the Lindenbaum chain `{φ | ∃ i : ℕ, φ ∈ Γ (i, enum)}`. -/
noncomputable def LindenbaumMCS {N : Set ℕ} (enum : Nat → Form N) (Γ : Set (Form N))
    (_ : consistent Γ) : Set (Form N) :=
  {φ | ∃ i : Nat, φ ∈ Γ (i, enum)}

/-- Definitional expansion of `LindenbaumMCS`. -/
lemma LindenbaumMCS_def {N : Set ℕ} (enum : Nat → Form N) (Γ : Set (Form N))
    (hc : consistent Γ) :
    LindenbaumMCS enum Γ hc = {φ | ∃ i : Nat, φ ∈ Γ (i, enum)} := rfl

/-- Membership characterization for `LindenbaumMCS`. -/
lemma mem_LindenbaumMCS_iff {N : Set ℕ} {enum : Nat → Form N} {Γ : Set (Form N)}
    {hc : consistent Γ} {φ : Form N} :
    φ ∈ LindenbaumMCS enum Γ hc ↔ ∃ i : Nat, φ ∈ Γ (i, enum) := Iff.rfl

end LindenbaumConstruction

section RegularLindenbaum

/-- Every stage `Γ (n, enum)` is contained in `LindenbaumMCS enum Γ c`. -/
lemma all_sets_in_family {N : Set ℕ} {enum : ℕ → Form N} {Γ : Set (Form N)}
    {c : consistent Γ} : ∀ n, Γ (n, enum) ⊆ LindenbaumMCS enum Γ c := by
  intro i φ h
  exact ⟨i, h⟩

/-- Contrapositive of `all_sets_in_family`: any formula absent from `LindenbaumMCS` is absent from
every finite stage `Γ (n, enum)`. -/
lemma all_sets_in_family_tollens {N : Set ℕ} {enum : ℕ → Form N} {Γ : Set (Form N)}
    {c : consistent Γ} {φ : Form N} :
    φ ∉ LindenbaumMCS enum Γ c → ∀ n, φ ∉ Γ (n, enum) :=
  fun h n hn ↦ h (all_sets_in_family n hn)

/-- If `Γ` is consistent, then `lindenbaum_next Γ φ` remains consistent for every formula `φ`. -/
lemma consistent_lindenbaum_next {N : Set ℕ} (Γ : Set (Form N)) (hc : consistent Γ)
    (φ : Form N) : consistent (lindenbaum_next Γ φ) := by
  rw [lindenbaum_next_def]
  split_ifs with h hnom
  · split
    · next x ψ =>
        let i := hnom.choose
        have i_sat : all_nocc i (Γ ∪ {ex x, ψ}) := hnom.choose_spec
        change consistent (Γ ∪ {ex x, ψ} ∪ {ψ[i // x]})
        rw [consistent_iff]
        intro hyp
        have hded := Proof.Deduction.mpr hyp
        rw [syntacticConsequence_def] at hded
        obtain ⟨L, habs⟩ := hded
        let χ := conjunction (Γ ∪ {ex x, ψ}) L
        let y := (χ ⟶ ψ).new_var
        have y_ge : y ≥ (χ ⟶ ψ).new_var := svar_ge_letter.mpr (Nat.le_refl _)
        have hy_sub : y ≥ (χ ⟶ ψ[i // x] ⟶ ⊥).new_var := ge_new_var_subst_helpr y_ge
        have habs₁ := Proof.generalize_constants i hy_sub habs
        rw [nom_subst_svar_impl, nom_subst_svar_impl, nom_subst_svar_bttm] at habs₁
        have nocc0 : occurs y χ = false := ge_new_var_is_new (new_var_geq1 y_ge).1
        have nocc1 : nom_occurs i χ = false := all_noc_conj i_sat L
        have nocc2 : nom_occurs i (ex x, ψ) = false := by
          rw [all_nocc_iff] at i_sat
          exact i_sat (ex x, ψ) (Set.mem_union_right _ (Set.mem_singleton _))
        rw [Form.bind_dual_def, Form.neg_def, Form.neg_def] at nocc2
        simp only [nom_occurs_impl, nom_occurs_bind, nom_occurs_bttm, Bool.or_false] at nocc2
        rw [nom_subst_nocc nocc1, subst_collect_all_nocc nocc2] at habs₁
        have hq1 := Proof.ax_q1 χ (ψ[y // x] ⟶ ⊥) (notoccurs_notfree nocc0)
        have habs₂ := Proof.mp hq1 habs₁
        have habs₃ : (Γ ∪ {ex x, ψ}) ⊢ (all y, ∼(ψ[y // x])) := by
          rw [syntacticConsequence_def, Form.neg_def]
          exact ⟨L, habs₂⟩
        have hren : ⊢((all y, ∼(ψ[y // x])) ⟶ (all x, ∼ψ)) := by
          have hneg : (∼ψ)[y // x] = ∼(ψ[y // x]) := by
            rw [Form.neg_def, Form.neg_def, subst_svar_impl, subst_svar_bttm]
          rw [← hneg]
          apply Proof.iff_mpr
          apply Proof.rename_bound
          · apply ge_new_var_is_new
            rw [new_var_neg]
            exact (new_var_geq1 y_ge).2
          · rw [subst_neg]
            exact new_var_subst'' (new_var_geq1 y_ge).2
        have hctx := Proof.Γ_theorem hren (Γ ∪ {ex x, ψ})
        have habs₄ := Proof.Γ_mp hctx habs₃
        have hex : (Γ ∪ {ex x, ψ}) ⊢ (ex x, ψ) :=
          Proof.Γ_premise (Set.mem_union_right _ (Set.mem_singleton _))
        have hbot : (Γ ∪ {ex x, ψ}) ⊢ ⊥ := by
          rw [Form.bind_dual_def, Form.neg_def, Form.neg_def] at hex
          rw [Form.neg_def] at habs₄
          exact Proof.Γ_mp hex habs₄
        change consistent (Γ ∪ {ex x, ψ}) at h
        exact h hbot
    · exact h
  · split <;> exact h
  · exact hc

/-- If `lindenbaum_next Γ φ ∪ {φ}` is consistent, then `φ ∈ lindenbaum_next Γ φ`. -/
lemma maximal_lindenbaum_next {N : Set ℕ} {Γ : Set (Form N)} {φ : Form N}
    (hc : consistent (lindenbaum_next Γ φ ∪ {φ})) : φ ∈ lindenbaum_next Γ φ := by
  classical
  by_cases h : consistent (Γ ∪ {φ})
  · exact mem_lindenbaum_next_self h
  · rw [lindenbaum_next_of_not_consistent h] at hc
    exact absurd hc h

/-- If `Γ` is consistent, then every finite stage `Γ (n, e)` is consistent. -/
lemma consistent_family {N : Set ℕ} {Γ : Set (Form N)} (e : ℕ → Form N) (c : consistent Γ) :
    ∀ n, consistent (Γ (n, e)) := by
  intro n
  induction n with
  | zero =>
      rw [lindenbaum_family_zero]
      exact consistent_lindenbaum_next Γ c (e 0)
  | succ n ih =>
      rw [lindenbaum_family_succ]
      exact consistent_lindenbaum_next (Γ (n, e)) ih (e (n + 1))

/-- If `φ` is absent from its enumeration stage `Γ (f φ, e)`, then adjoining `φ` to `Γ (f φ, e)`
is inconsistent. -/
lemma maximal_family {N : Set ℕ} {Γ : Set (Form N)} {f : Form N → ℕ} (f_inj : f.Injective)
    {e : ℕ → Form N} (e_inv : e = f.invFun) :
    ∀ {φ : Form N}, φ ∉ Γ (f φ, e) → ¬consistent (Γ (f φ, e) ∪ {φ}) := by
  intro φ hnot hc
  apply hnot
  have by_inv : e (f φ) = φ := by
    rw [e_inv]
    exact f.leftInverse_invFun f_inj φ
  cases heq : f φ with
  | zero =>
      rw [heq] at hc by_inv
      rw [lindenbaum_family_zero, by_inv] at hc ⊢
      exact maximal_lindenbaum_next hc
  | succ n =>
      rw [heq] at hc by_inv
      rw [lindenbaum_family_succ, by_inv] at hc ⊢
      exact maximal_lindenbaum_next hc

/-- The Lindenbaum chain is monotone: `i ≤ j` implies `Γ (i, e) ⊆ Γ (j, e)`. -/
lemma increasing_family {N : Set ℕ} {Γ : Set (Form N)} {e : ℕ → Form N} {i j : ℕ} :
    i ≤ j → Γ (i, e) ⊆ Γ (j, e) := by
  intro h
  induction h with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
      rw [lindenbaum_family_succ]
      exact Set.Subset.trans ih prev_subset_lindenbaum_next

/-- The initial set `Γ` is contained in every stage `Γ (i, e)`. -/
lemma Γ_in_family {N : Set ℕ} {Γ : Set (Form N)} {e : ℕ → Form N} {i : ℕ} :
    Γ ⊆ Γ (i, e) := by
  induction i with
  | zero =>
      rw [lindenbaum_family_zero]
      exact prev_subset_lindenbaum_next
  | succ n ih =>
      exact Set.Subset.trans ih (increasing_family (Nat.le_succ n))

/-- Extending `A ⊆ B` by an element `x ∈ B` preserves inclusion into `B`. -/
lemma incl_insert {α : Type u} {A B : Set α} {x : α} (h1 : A ⊆ B) (h2 : x ∈ B) :
    A ∪ {x} ⊆ B :=
  Set.union_subset h1 (Set.singleton_subset_iff.mpr h2)

/-- Any formula in `LindenbaumMCS e Γ c` already appears at its own index stage `Γ (f φ, e)`. -/
lemma at_finite_step {N : Set ℕ} {Γ : Set (Form N)} (c : consistent Γ) (f : Form N → ℕ)
    (f_inj : f.Injective) (e : ℕ → Form N) (e_inv : e = f.invFun) {φ : Form N} :
    φ ∈ LindenbaumMCS e Γ c → φ ∈ Γ (f φ, e) := by
  classical
  intro hmem
  by_contra hnot
  rw [mem_LindenbaumMCS_iff] at hmem
  obtain ⟨n, hn⟩ := hmem
  by_cases hord : n ≤ f φ
  · exact hnot (increasing_family hord hn)
  · have hle : f φ ≤ n := Nat.le_of_lt (Nat.lt_of_not_ge hord)
    have hincl : Γ (f φ, e) ∪ {φ} ⊆ Γ (n, e) := incl_insert (increasing_family hle) hn
    have hnc : ¬consistent (Γ (f φ, e) ∪ {φ}) := maximal_family f_inj e_inv hnot
    rw [consistent_iff] at hnc
    obtain ⟨phi_inconsistent, _⟩ := not_forall.mp hnc
    exact consistent_family e c n (Proof.increasing_consequence phi_inconsistent hincl)

/-- Every finite list of formulas from `LindenbaumMCS e Γ c` lies inside a single finite stage
`Γ (List.max_form L f, e)`. -/
lemma list_at_finite_step {N : Set ℕ} {Γ : Set (Form N)} {c : consistent Γ} (f : Form N → ℕ)
    (f_inj : f.Injective) (e : ℕ → Form N) (e_inv : e = f.invFun)
    (L : List (LindenbaumMCS e Γ c)) :
    {↑φ | φ ∈ L} ⊆ Γ (List.max_form L f, e) := by
  intro φ_val hmem
  rcases hmem with ⟨φ, φ_property, rfl⟩
  have φ_in_own_set := at_finite_step c f f_inj e e_inv φ.2
  have hle := List.max_is_max L f φ φ_property
  exact increasing_family hle φ_in_own_set

/-- `LindenbaumMCS e Γ c` is consistent whenever `Γ` is consistent. -/
lemma LindenbaumConsistent {N : Set ℕ} {Γ : Set (Form N)} (c : consistent Γ)
    {f : Form N → ℕ} (f_inj : f.Injective) {e : ℕ → Form N} (e_inv : e = f.invFun) :
    consistent (LindenbaumMCS e Γ c) := by
  rw [consistent_iff]
  intro habs
  rw [syntacticConsequence_def] at habs
  obtain ⟨L, L_incons⟩ := habs
  obtain ⟨L', conj_L'⟩ := conj_incl_linden L (list_at_finite_step f f_inj e e_inv L)
  rw [conj_L'] at L_incons
  have hcon : Γ (List.max_form L f, e) ⊢ ⊥ := by
    rw [syntacticConsequence_def]
    exact ⟨L', L_incons⟩
  exact consistent_family e c (List.max_form L f) hcon

/-- `LindenbaumMCS e Γ c` is maximal: adjoining any formula outside it yields an inconsistent
set. -/
lemma LindenbaumMaximal {N : Set ℕ} {Γ : Set (Form N)} (c : consistent Γ)
    {f : Form N → ℕ} (f_inj : f.Injective) {e : ℕ → Form N} (e_inv : e = f.invFun) :
    ∀ φ, φ ∉ LindenbaumMCS e Γ c → ¬consistent (LindenbaumMCS e Γ c ∪ {φ}) := by
  intro φ not_mem habs
  have hnot := all_sets_in_family_tollens not_mem (f φ)
  have hnc := maximal_family f_inj e_inv hnot
  rw [consistent_iff] at hnc
  obtain ⟨pf_bot, _⟩ := not_forall.mp hnc
  rw [consistent_iff] at habs
  exact habs
    (Proof.Deduction.mp
      (Proof.increasing_consequence (Proof.Deduction.mpr pf_bot) (all_sets_in_family (f φ))))

/-- Regular Lindenbaum lemma: every consistent formula set `Γ` extends to a maximal consistent set
`Γ'` over the same nominal signature `N`. -/
theorem RegularLindenbaumLemma {N : Set ℕ} :
    ∀ Γ : Set (Form N), consistent Γ → ∃ Γ' : Set (Form N), Γ ⊆ Γ' ∧ MCS Γ' := by
  intro Γ cons
  obtain ⟨f, f_inj⟩ := exists_injective_nat (Form N)
  let enum := f.invFun
  have enum_inv : enum = f.invFun := rfl
  refine ⟨LindenbaumMCS enum Γ cons, ?_, ?_⟩
  · intro φ φ_in_Γ
    exact all_sets_in_family 0 (Γ_in_family φ_in_Γ)
  · rw [MCS_iff]
    exact ⟨LindenbaumConsistent cons f_inj enum_inv,
      fun {φ} ↦ LindenbaumMaximal cons f_inj enum_inv φ⟩

end RegularLindenbaum

section WitnessedLindenbaum

/-- Structural freshness condition for witnessed Lindenbaum extensions: `Γ` has a fresh nominal,
and every finite stage `Γ (n, e)` along every enumeration `e` retains a fresh nominal. -/
def enough_noms {N : Set ℕ} (Γ : Set (Form N)) : Prop :=
  (∃ i, all_nocc i Γ) ∧ ∀ (e : ℕ → Form N) (n : ℕ), ∃ i, all_nocc i (Γ (n, e))

/-- Definitional expansion of `enough_noms`. -/
lemma enough_noms_def {N : Set ℕ} (Γ : Set (Form N)) :
    enough_noms Γ =
      ((∃ i, all_nocc i Γ) ∧ ∀ (e : ℕ → Form N) (n : ℕ), ∃ i, all_nocc i (Γ (n, e))) := rfl

/-- Unfolding equivalence for `enough_noms`. -/
lemma enough_noms_iff {N : Set ℕ} {Γ : Set (Form N)} :
    enough_noms Γ ↔
      ((∃ i, all_nocc i Γ) ∧ ∀ (e : ℕ → Form N) (n : ℕ), ∃ i, all_nocc i (Γ (n, e))) := Iff.rfl

/-- Witness extraction at a single Lindenbaum step: if `ex x, ψ` survives `lindenbaum_next` from
a consistent set `prev` and a fresh nominal exists for `prev ∪ {ex x, ψ}`, then a nominal witness
`ψ[i // x]` belongs to `lindenbaum_next prev (ex x, ψ)`. -/
lemma witness_in_next {N : Set ℕ} {prev : Set (Form N)} {x : SVAR} {ψ : Form N}
    (hcons : consistent prev)
    (hmem : (ex x, ψ) ∈ lindenbaum_next prev (ex x, ψ))
    (hfresh : ∃ i : NOM N, all_nocc i (prev ∪ {ex x, ψ})) :
    ∃ i : NOM N, ψ[i // x] ∈ lindenbaum_next prev (ex x, ψ) := by
  classical
  by_cases hc : consistent (prev ∪ {ex x, ψ})
  · rw [lindenbaum_next_ex_of_fresh hc hfresh]
    exact ⟨hfresh.choose, Set.mem_union_right _ (Set.mem_singleton _)⟩
  · rw [lindenbaum_next_of_not_consistent hc] at hmem
    exfalso
    apply hc
    rw [Set.union_singleton, Set.insert_eq_self.mpr hmem]
    exact hcons

/-- Witness extraction at a concrete stage `S = lindenbaum_next prev (ex x, ψ)` given freshness
for `S` and survival of `ex x, ψ`. -/
lemma witness_at_step {N : Set ℕ} {S prev : Set (Form N)} {x : SVAR} {ψ : Form N}
    (hprev_cons : consistent prev)
    (S_eq : S = lindenbaum_next prev (ex x, ψ))
    (φ_at : (ex x, ψ) ∈ S)
    (hfresh : ∃ j : NOM N, all_nocc j S) :
    ∃ i : NOM N, ψ[i // x] ∈ S := by
  subst S_eq
  have hf : ∃ j : NOM N, all_nocc j (prev ∪ {ex x, ψ}) := by
    obtain ⟨j, hj⟩ := hfresh
    rw [all_nocc_iff] at hj
    refine ⟨j, ?_⟩
    rw [all_nocc_iff]
    intro χ hχ
    rw [Set.mem_union] at hχ
    rcases hχ with hp | he
    · exact hj χ (prev_subset_lindenbaum_next hp)
    · rw [Set.mem_singleton_iff] at he
      rw [he]
      exact hj _ φ_at
  exact witness_in_next hprev_cons φ_at hf

/-- Under `enough_noms Γ`, `LindenbaumMCS e Γ c` is witnessed. -/
lemma LindenbaumWitnessed {N : Set ℕ} {Γ : Set (Form N)} (c : consistent Γ)
    {f : Form N → ℕ} (f_inj : f.Injective) {e : ℕ → Form N} (e_inv : e = f.invFun)
    (h : enough_noms Γ) : witnessed (LindenbaumMCS e Γ c) := by
  rw [witnessed_def]
  intro φ φ_mem
  split
  · next x ψ =>
      have eqform : ((all x, ψ ⟶ ⊥) ⟶ ⊥) = ex x, ψ := by
        rw [Form.bind_dual_def, Form.neg_def, Form.neg_def]
      have φ_at := at_finite_step c f f_inj e e_inv φ_mem
      rw [eqform] at φ_at
      have en : e (f (ex x, ψ)) = ex x, ψ := by
        rw [e_inv]
        exact f.leftInverse_invFun f_inj _
      have hfresh := (enough_noms_iff.mp h).2 e (f (ex x, ψ))
      have main : ∃ i : NOM N, ψ[i // x] ∈ Γ (f (ex x, ψ), e) := by
        cases hcase : f (ex x, ψ) with
        | zero =>
            rw [hcase] at φ_at hfresh en
            rw [lindenbaum_family_zero] at φ_at hfresh ⊢
            refine witness_at_step c ?_ φ_at hfresh
            rw [en]
        | succ m =>
            rw [hcase] at φ_at hfresh en
            rw [lindenbaum_family_succ] at φ_at hfresh ⊢
            refine witness_at_step (consistent_family e c m) ?_ φ_at hfresh
            rw [en]
      obtain ⟨i, hi⟩ := main
      exact ⟨i, all_sets_in_family _ hi⟩
  · exact φ_mem

end WitnessedLindenbaum

section StructuralFreshnessOdd

/-- The even nominal `0` never occurs in the odd-nominal image `φ.odd_noms`. -/
theorem zero_nocc_odd : ∀ φ : Form TotalSet, nom_occurs 0 φ.odd_noms = false := by
  intro φ
  induction φ with
  | bttm => rw [odd_bttm, nom_occurs_bttm]
  | prop _ =>
      simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_prop,
        _root_.List.map_nil, Form.bulk_subst_nil_left, nom_occurs_prop]
  | svar _ =>
      simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_svar,
        _root_.List.map_nil, Form.bulk_subst_nil_left, nom_occurs_svar]
  | nom i =>
      rw [odd_nom]
      have hne : (0 : NOM TotalSet) ≠ 2 * i + 1 := by
        intro h
        rw [NOM_eq, Subtype.ext_iff] at h
        change (0 : ℕ) = (i.letter : ℕ) * 2 + 1 at h
        omega
      simp only [nom_occurs_nom, beq_eq_false_iff_ne, ne_eq]
      exact hne
  | impl _ _ iha ihb => rw [odd_impl, nom_occurs_impl, iha, ihb, Bool.or_self]
  | box _ ih => rw [odd_box, nom_occurs_box, ih]
  | bind _ _ ih => rw [odd_bind, nom_occurs_bind, ih]

/-- Every even nominal `j` is fresh for every odd-nominal image `φ.odd_noms`. -/
theorem even_nocc_odd {j : NOM TotalSet} (heven : Even (j.letter : ℕ)) :
    ∀ φ : Form TotalSet, nom_occurs j φ.odd_noms = false := by
  intro φ
  induction φ with
  | bttm => rw [odd_bttm, nom_occurs_bttm]
  | prop _ =>
      simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_prop,
        _root_.List.map_nil, Form.bulk_subst_nil_left, nom_occurs_prop]
  | svar _ =>
      simp only [Form.odd_noms_def, Form.odd_list_noms_def, Form.list_noms_svar,
        _root_.List.map_nil, Form.bulk_subst_nil_left, nom_occurs_svar]
  | nom i =>
      rw [odd_nom]
      have hne : j ≠ 2 * i + 1 := by
        intro h
        rw [NOM_eq, Subtype.ext_iff] at h
        change (j.letter : ℕ) = (i.letter : ℕ) * 2 + 1 at h
        obtain ⟨t, ht⟩ := heven
        omega
      simp only [nom_occurs_nom, beq_eq_false_iff_ne, ne_eq]
      exact hne
  | impl _ _ iha ihb => rw [odd_impl, nom_occurs_impl, iha, ihb, Bool.or_self]
  | box _ ih => rw [odd_box, nom_occurs_box, ih]
  | bind _ _ ih => rw [odd_bind, nom_occurs_bind, ih]

/-- Base freshness for `Set.odd_noms Γ`: the even nominal `0` is fresh for the entire image. -/
theorem enough_noms_odd_base (Γ : Set (Form TotalSet)) :
    ∃ i : NOM TotalSet, all_nocc i (Set.odd_noms Γ) := by
  refine ⟨0, ?_⟩
  rw [all_nocc_iff]
  intro φ hφ
  rw [mem_set_odd_noms_iff] at hφ
  rcases hφ with ⟨ψ, _, rfl⟩
  exact zero_nocc_odd ψ

/-- Each `lindenbaum_next` step enlarges `prev` by at most a finite set of formulas. -/
lemma lindenbaum_next_subset {N : Set ℕ} (prev : Set (Form N)) (φ : Form N) :
    ∃ A : Finset (Form N), lindenbaum_next prev φ ⊆ prev ∪ ↑A := by
  rw [lindenbaum_next_def]
  split_ifs with _ c
  · split
    · next x ψ =>
        refine ⟨{ex x, ψ, ψ[c.choose // x]}, ?_⟩
        intro a ha
        simp only [Set.union_singleton, Set.mem_insert_iff, Set.mem_union,
          Finset.coe_insert, Finset.coe_singleton, Set.mem_singleton_iff] at ha ⊢
        tauto
    · refine ⟨{φ}, ?_⟩
      intro a ha
      simp only [Set.union_singleton, Set.mem_insert_iff,
        Finset.coe_singleton] at ha ⊢
      tauto
  · split
    · next x ψ =>
        refine ⟨{ex x, ψ}, ?_⟩
        intro a ha
        simp only [Set.union_singleton, Set.mem_insert_iff,
          Finset.coe_singleton] at ha ⊢
        tauto
    · refine ⟨{φ}, ?_⟩
      intro a ha
      simp only [Set.union_singleton, Set.mem_insert_iff,
        Finset.coe_singleton] at ha ⊢
      tauto
  · exact ⟨∅, fun a ha ↦ Or.inl ha⟩

/-- Every finite stage `Γ (n, e)` is contained in `Γ` together with a finite set of formulas. -/
lemma family_subset {N : Set ℕ} {Γ : Set (Form N)} (e : ℕ → Form N) :
    ∀ n, ∃ A : Finset (Form N), Γ (n, e) ⊆ Γ ∪ ↑A := by
  intro n
  induction n with
  | zero =>
      rw [lindenbaum_family_zero]
      exact lindenbaum_next_subset Γ (e 0)
  | succ m ih =>
      obtain ⟨A, hA⟩ := ih
      obtain ⟨A', hA'⟩ := lindenbaum_next_subset (Γ (m, e)) (e (m + 1))
      refine ⟨A ∪ A', ?_⟩
      rw [lindenbaum_family_succ]
      calc lindenbaum_next (Γ (m, e)) (e (m + 1))
        _ ⊆ Γ (m, e) ∪ ↑A' := hA'
        _ ⊆ (Γ ∪ ↑A) ∪ ↑A' := Set.union_subset_union hA Set.Subset.rfl
        _ = Γ ∪ (↑A ∪ ↑A') := by rw [Set.union_assoc]
        _ = Γ ∪ ↑(A ∪ A') := by rw [Finset.coe_union]

/-- For any finite set `A` of `TotalSet` formulas, there is an even nominal not occurring in any
formula of `A`. -/
lemma fresh_even_dominating (A : Finset (Form TotalSet)) :
    ∃ j : NOM TotalSet, Even (j.letter : ℕ) ∧ (∀ φ ∈ A, nom_occurs j φ = false) := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ φ ∈ A, (φ.new_nom.letter : ℕ) ≤ M :=
    ⟨A.sup (fun φ ↦ (φ.new_nom.letter : ℕ)),
      fun φ hφ ↦ Finset.le_sup (f := fun φ ↦ (φ.new_nom.letter : ℕ)) hφ⟩
  let j : NOM TotalSet := ⟨2 * M + 2, trivial⟩
  refine ⟨j, ⟨M + 1, ?_⟩, fun φ hφ ↦ ?_⟩
  · change 2 * M + 2 = (M + 1) + (M + 1)
    omega
  · apply ge_new_nom_is_new
    rw [nom_ge_letter]
    have hle := hM φ hφ
    change (φ.new_nom.letter : ℕ) ≤ 2 * M + 2
    omega

/-- Inductive freshness for `Set.odd_noms Γ`: every finite Lindenbaum stage preserves an unused
even nominal. -/
theorem enough_noms_odd_step (Γ : Set (Form TotalSet)) :
    ∀ (e : ℕ → Form TotalSet) (n : ℕ),
      ∃ i : NOM TotalSet, all_nocc i ((Set.odd_noms Γ) (n, e)) := by
  intro e n
  obtain ⟨A, hA⟩ := family_subset (Γ := Set.odd_noms Γ) e n
  obtain ⟨j, hjeven, hjA⟩ := fresh_even_dominating A
  refine ⟨j, ?_⟩
  rw [all_nocc_iff]
  intro φ hφ
  rcases hA hφ with hbase | hAmem
  · rw [mem_set_odd_noms_iff] at hbase
    obtain ⟨ψ, _, rfl⟩ := hbase
    exact even_nocc_odd hjeven ψ
  · exact hjA φ hAmem

/-- The odd-nominal image `Set.odd_noms Γ` satisfies `enough_noms`. -/
theorem enough_noms_odd (Γ : Set (Form TotalSet)) : enough_noms (Set.odd_noms Γ) :=
  enough_noms_iff.mpr ⟨enough_noms_odd_base Γ, enough_noms_odd_step Γ⟩

/-- Extended Lindenbaum lemma: every consistent set `Γ` of `TotalSet` formulas has its odd-nominal
image `Set.odd_noms Γ` extended to a witnessed maximal consistent set `Γ'`. -/
theorem ExtendedLindenbaumLemma :
    ∀ Γ : Set (Form TotalSet), consistent Γ →
      ∃ Γ' : Set (Form TotalSet), Set.odd_noms Γ ⊆ Γ' ∧ MCS Γ' ∧ witnessed Γ' := by
  intro Γ cons
  have cons' : consistent (Set.odd_noms Γ) := (Proof.odd_noms_set_cons Γ).mp cons
  obtain ⟨f, f_inj⟩ := exists_injective_nat (Form TotalSet)
  let enum := f.invFun
  have enum_inv : enum = f.invFun := rfl
  refine ⟨LindenbaumMCS enum (Set.odd_noms Γ) cons', ?_, ?_, ?_⟩
  · intro φ hφ
    exact all_sets_in_family 0 (Γ_in_family hφ)
  · rw [MCS_iff]
    exact ⟨LindenbaumConsistent cons' f_inj enum_inv,
      fun {φ} ↦ LindenbaumMaximal cons' f_inj enum_inv φ⟩
  · exact LindenbaumWitnessed cons' f_inj enum_inv (enough_noms_odd Γ)

/-- Witnessed Lindenbaum lemma on any consistent `TotalSet` formula set already satisfying
`enough_noms`. -/
theorem WitnessedLindenbaumLemma :
    ∀ Γ : Set (Form TotalSet), consistent Γ → enough_noms Γ →
      ∃ Γ' : Set (Form TotalSet), Γ ⊆ Γ' ∧ MCS Γ' ∧ witnessed Γ' := by
  intro Γ cons hnom
  obtain ⟨f, f_inj⟩ := exists_injective_nat (Form TotalSet)
  let enum := f.invFun
  have enum_inv : enum = f.invFun := rfl
  refine ⟨LindenbaumMCS enum Γ cons, ?_, ?_, ?_⟩
  · intro φ hφ
    exact all_sets_in_family 0 (Γ_in_family hφ)
  · rw [MCS_iff]
    exact ⟨LindenbaumConsistent cons f_inj enum_inv,
      fun {φ} ↦ LindenbaumMaximal cons f_inj enum_inv φ⟩
  · exact LindenbaumWitnessed cons f_inj enum_inv hnom

end StructuralFreshnessOdd

end Papers.arxiv_2606_19761
