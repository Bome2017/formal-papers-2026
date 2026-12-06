module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Baris Basaran, "A Calculus of
   Apartness over Separoids: Effective Convex Representation, Stratified Conservativity, and the
   Complexity of Entailment", arXiv:2606.12676, https://arxiv.org/abs/2606.12676. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12676.Defs
public import Papers.arxiv_2606_12676.Separation
public import Papers.arxiv_2606_12676.Separoids
public import Papers.arxiv_2606_12676.Representation

/-!
# The Subsumption Calculus `SC_0`, the Boolean Calculus `AC_E`, and Stratified Conservativity

This module formalizes Section 5 (Definition 5.1, Theorem 5.2, Corollary 5.3, Remark 5.4,
Definition 5.5, Theorem 5.6, Proposition 5.8, Remark 5.9) and Section 7 (Definition 7.1,
Proposition 7.2, Theorem 7.3, Corollary 7.4) of Alpay and Basaran (`arXiv:2606.12676`):

## Main definitions

* `SC0Deriv`, `SC0`, `SC0Deriv.IsNormalForm`, `SC0Deriv.height` (Definition 5.1, `def:sc0`).
* `ACProvable` (Definition 5.5, `def:ac`): standard complete classical propositional Hilbert
  calculus over `Formula E` extended by `(T)`, `(S)`, `(W)`.
* `Grade`, `SetTerm`, `AtomScheme`, `FormulaScheme`, `SideCond`, `RuleScheme`, `Presentation`,
  `Presentation.IsStratified`, `acPresentation` (Definition 7.1, `def:discipline`).

## Main results

* `subsumption_tfae` and `sc0_normal_form` (Theorem 5.2, `thm:subsumption`).
* `sc0_cut_admissible` (Corollary 5.3, `cor:cut`) and `sc0_interpolation_support` (Remark 5.4).
* `ac_sound_complete` and decidability instances (Theorem 5.6, `thm:completeness`).
* `syntactic_shadow` (Proposition 5.8, `prop:shadow`) and `satisfiable_map_iff` / `valid_map_iff`
  (Remark 5.9, `rem:alphabet`).
* `acPresentation_isStratified` (Proposition 7.2, `prop:disciplineholds`), `conservativity`
  (Theorem 7.3, `thm:conservativity`), and `no_boolean_forcing` (Corollary 7.4, `cor:noforcing`).
-/

public section

namespace Papers.arxiv_2606_12676

/-! ### Definition 5.1 & Theorem 5.2: The subsumption calculus `SC_0` -/

/-- Derivations in the four-rule subsumption calculus `SC_0` (Definition 5.1, `def:sc0`). -/
inductive SC0Deriv {E : Type*} (Γ : Set (DisjointPair E)) : DisjointPair E → Type _ where
  /-- Premise rule `(id)`. -/
  | id {p : DisjointPair E} (h : p ∈ Γ) : SC0Deriv Γ p
  /-- Vacuous separation rule `(triv)`. -/
  | triv {p : DisjointPair E} (h : p.IsVacuous) : SC0Deriv Γ p
  /-- Symmetry rule `(sym)`. -/
  | sym {p : DisjointPair E} (d : SC0Deriv Γ p) : SC0Deriv Γ p.swap
  /-- Geometric weakening / subsumption rule `(sub)`. -/
  | sub {p q : DisjointPair E} (d : SC0Deriv Γ q) (h : p.dominates q) : SC0Deriv Γ p

/-- Derivability `Γ ⊢_0 ⟨A ‡ B⟩` in the subsumption calculus `SC_0` (Definition 5.1). -/
def SC0 {E : Type*} (Γ : Set (DisjointPair E)) (p : DisjointPair E) : Prop :=
  Nonempty (SC0Deriv Γ p)

namespace SC0Deriv

variable {E : Type*} {Γ : Set (DisjointPair E)}

/-- Height (number of rule applications) of an `SC_0` derivation. -/
def height : ∀ {p : DisjointPair E}, SC0Deriv Γ p → ℕ
  | _, id _ => 1
  | _, triv _ => 1
  | _, sym d => d.height + 1
  | _, sub d _ => d.height + 1

/-- Leaf derivations consist of a single `(id)` or `(triv)` rule. -/
def IsLeaf : ∀ {p : DisjointPair E}, SC0Deriv Γ p → Prop
  | _, id _ => True
  | _, triv _ => True
  | _, sym _ => False
  | _, sub _ _ => False

/-- Pre-subsumption normal form: a leaf followed by at most one `(sym)`. -/
def IsPreSub : ∀ {p : DisjointPair E}, SC0Deriv Γ p → Prop
  | _, id _ => True
  | _, triv _ => True
  | _, sym d => d.IsLeaf
  | _, sub _ _ => False

/-- Normal form of Theorem 5.2: one `(id)` or `(triv)`, followed by at most one `(sym)`, followed
by at most one `(sub)`. -/
def IsNormalForm : ∀ {p : DisjointPair E}, SC0Deriv Γ p → Prop
  | _, id _ => True
  | _, triv _ => True
  | _, sym d => d.IsLeaf
  | _, sub d _ => d.IsPreSub

theorem height_le_three_of_isNormalForm {p : DisjointPair E} {d : SC0Deriv Γ p}
    (hd : d.IsNormalForm) : d.height ≤ 3 := by
  cases d with
  | id _ => simp [height]
  | triv _ => simp [height]
  | sym d' =>
    cases d' with
    | id _ => simp [height]
    | triv _ => simp [height]
    | sym _ => exact hd.elim
    | sub _ _ => exact hd.elim
  | sub d' _ =>
    cases d' with
    | id _ => simp [height]
    | triv _ => simp [height]
    | sym d'' =>
      cases d'' with
      | id _ => simp [height]
      | triv _ => simp [height]
      | sym _ => exact hd.elim
      | sub _ _ => exact hd.elim
    | sub _ _ => exact hd.elim

end SC0Deriv

/-- Soundness of `SC_0` with respect to apartness separoids (`(i) ⇒ (ii)` of Theorem 5.2). -/
theorem sc0_sound {E : Type*} {Γ : Set (DisjointPair E)} {p : DisjointPair E} (h : SC0 Γ p) :
    EntailsSep (Formula.atom '' Γ) (Formula.atom p) := by
  rcases h with ⟨d⟩
  rw [entailsSep_iff]
  intro S hΓ
  rw [ApartnessSeparoid.models_iff]
  induction d with
  | id hmem => exact (ApartnessSeparoid.models_iff S _).mp (hΓ _ ⟨_, hmem, rfl⟩)
  | triv hvac => exact S.apart_of_isVacuous hvac
  | sym _ ih => exact S.symm _ ih
  | sub _ hdom ih => exact S.subsumption ih hdom

/-- Criterion `(iv)` implies normal-form derivability in `SC_0` (`(iv) ⇒ (i)` + normal form of
Theorem 5.2). -/
theorem sc0_normal_form_of_criterion {E : Type*} {Γ : Set (DisjointPair E)} {p : DisjointPair E}
    (h : p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap) :
    ∃ d : SC0Deriv Γ p, d.IsNormalForm ∧ d.height ≤ 3 := by
  rcases h with hvac | ⟨q, hq, hdom | hdom⟩
  · exact ⟨SC0Deriv.triv hvac, trivial, by simp [SC0Deriv.height]⟩
  · exact ⟨SC0Deriv.sub (SC0Deriv.id hq) hdom, trivial, by simp [SC0Deriv.height]⟩
  · exact ⟨SC0Deriv.sub (SC0Deriv.sym (SC0Deriv.id hq)) hdom, trivial, by simp [SC0Deriv.height]⟩

/-- Semantic characterization of `SC_0` over arbitrary alphabets (`(i) ↔ (ii) ↔ (iv)`). -/
theorem sc0_iff_subsumption {E : Type*} (Γ : Set (DisjointPair E)) (p : DisjointPair E) :
    (SC0 Γ p ↔ EntailsSep (Formula.atom '' Γ) (Formula.atom p)) ∧
    (EntailsSep (Formula.atom '' Γ) (Formula.atom p) ↔
      p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap) := by
  have h12 : SC0 Γ p → EntailsSep (Formula.atom '' Γ) (Formula.atom p) := sc0_sound
  have h24 : EntailsSep (Formula.atom '' Γ) (Formula.atom p) →
      p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap := by
    intro hent
    have hmod := entailsSep_iff.mp hent (closureSeparoid Γ) fun γ hγ ↦ by
      rcases hγ with ⟨q, hq, rfl⟩
      rw [ApartnessSeparoid.models_iff]
      exact (mem_closureSeparoid_iff Γ q).mpr
        (Or.inr ⟨q, hq, Or.inl (DisjointPair.dominates_refl q)⟩)
    rw [ApartnessSeparoid.models_iff, Formula.eval_atom, mem_closureSeparoid_iff] at hmod
    exact hmod
  have h41 : (p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap) → SC0 Γ p := fun h ↦ by
    obtain ⟨d, _, _⟩ := sc0_normal_form_of_criterion h
    exact ⟨d⟩
  exact ⟨⟨h12, fun h ↦ h41 (h24 h)⟩, ⟨h24, fun h ↦ h12 (h41 h)⟩⟩

/-- **Theorem 5.2 (Normal form, `thm:subsumption`)**: every derivable positive sequent has a
normal-form derivation of height at most `3` (one `(id)` or `(triv)`, at most one `(sym)`, and
at most one `(sub)`). -/
theorem sc0_normal_form {E : Type*} {Γ : Set (DisjointPair E)} {p : DisjointPair E}
    (h : SC0 Γ p) :
    ∃ d : SC0Deriv Γ p, d.IsNormalForm ∧ d.height ≤ 3 :=
  sc0_normal_form_of_criterion ((sc0_iff_subsumption Γ p).2.mp ((sc0_iff_subsumption Γ p).1.mp h))

/-- **Theorem 5.2 (Subsumption form of positive entailment, `thm:subsumption`)**: four-way
equivalence of `SC_0` derivability, separoid entailment, geometric entailment, and the vacuity-or-
domination criterion. -/
theorem subsumption_tfae {E : Type*} [Finite E] [Nonempty E]
    (Γ : Set (DisjointPair E)) (p : DisjointPair E) :
    (SC0 Γ p ↔ EntailsSep (Formula.atom '' Γ) (Formula.atom p)) ∧
    (EntailsSep (Formula.atom '' Γ) (Formula.atom p) ↔
      EntailsGeo (Formula.atom '' Γ) (Formula.atom p)) ∧
    (EntailsGeo (Formula.atom '' Γ) (Formula.atom p) ↔
      p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap) := by
  have hbase := sc0_iff_subsumption Γ p
  have hgeo := (entailsGeo_iff_entailsSep (Formula.atom '' Γ) (Formula.atom p)).symm
  exact ⟨hbase.1, hgeo, hgeo.symm.trans hbase.2⟩

/-- **Corollary 5.3 (Cut admissibility, `cor:cut`)**: if `Γ ⊢_0 δ` and `Γ ∪ {δ} ⊢_0 φ`, then
`Γ ⊢_0 φ`. -/
theorem sc0_cut_admissible {E : Type*} {Γ : Set (DisjointPair E)} {δ p : DisjointPair E}
    (h₁ : SC0 Γ δ) (h₂ : SC0 (insert δ Γ) p) : SC0 Γ p := by
  have hcrit : ∀ {Δ} {r : DisjointPair E}, SC0 Δ r ↔
      r.IsVacuous ∨ ∃ q ∈ Δ, r.dominates q ∨ r.dominates q.swap := fun {Δ r} ↦
    (sc0_iff_subsumption Δ r).1.trans (sc0_iff_subsumption Δ r).2
  rw [hcrit] at h₁ h₂ ⊢
  rcases h₂ with hvac | ⟨q, hq, hdom⟩
  · exact Or.inl hvac
  · rcases Set.mem_insert_iff.mp hq with rfl | hqΓ
    · rcases h₁ with hδvac | ⟨r, hr, hrdom⟩
      · rcases hdom with hdom | hdom
        · exact Or.inl (DisjointPair.isVacuous_of_dominates hδvac hdom)
        · exact Or.inl (DisjointPair.isVacuous_of_dominates
            (DisjointPair.isVacuous_swap.mpr hδvac) hdom)
      · refine Or.inr ⟨r, hr, ?_⟩
        rcases hdom with hdom | hdom <;> rcases hrdom with hrdom | hrdom
        · exact Or.inl (DisjointPair.dominates_trans hdom hrdom)
        · exact Or.inr (DisjointPair.dominates_trans hdom hrdom)
        · exact Or.inr (DisjointPair.dominates_trans hdom
            (DisjointPair.dominates_swap_iff.mpr hrdom))
        · have h1 : q.swap.dominates r := by
            simpa [DisjointPair.swap_swap] using DisjointPair.dominates_swap_iff.mpr hrdom
          exact Or.inl (DisjointPair.dominates_trans hdom h1)
    · exact Or.inr ⟨q, hqΓ, hdom⟩

/-- **Remark 5.4 (Interpolation trivializes, `rem:interpolation`)**: if `⟨A ‡ B⟩ ⊢_0 ⟨A' ‡ B'⟩`
and `⟨A' ‡ B'⟩` is bilateral, then `supp(A', B') ⊆ supp(A, B)`. -/
theorem sc0_interpolation_support {E : Type*} [DecidableEq E] {p q : DisjointPair E}
    (h : SC0 {p} q) (hbi : q.IsBilateral) : q.support ⊆ p.support := by
  have hcrit := ((sc0_iff_subsumption {p} q).1.trans (sc0_iff_subsumption {p} q).2).mp h
  have hnotvac : ¬ q.IsVacuous := DisjointPair.isBilateral_iff_not_isVacuous.mp hbi
  rcases hcrit with hvac | ⟨r, hr, hdom⟩
  · exact absurd hvac hnotvac
  · rw [Set.mem_singleton_iff] at hr
    subst hr
    intro x hx
    rw [DisjointPair.mem_support_iff] at hx ⊢
    rcases hdom with hdom | hdom
    · rcases hx with hL | hR
      · exact Or.inl (DisjointPair.dominates_left hdom hL)
      · exact Or.inr (DisjointPair.dominates_right hdom hR)
    · rcases hx with hL | hR
      · exact Or.inr (DisjointPair.dominates_left hdom hL)
      · exact Or.inl (DisjointPair.dominates_right hdom hR)

/-! ### Definition 5.5 & Theorem 5.6: The Boolean calculus `AC_E` -/

/-- Derivability `Γ ⊢ φ` in the Boolean calculus `AC_E` (Definition 5.5, `def:ac`): a standard
complete Hilbert system for classical propositional logic over `Formula E`, extended by the three
apartness axiom schemes `(T)`, `(S)`, `(W)`. -/
inductive ACProvable {E : Type*} (Γ : Set (Formula E)) : Formula E → Prop where
  /-- Assumption from `Γ`. -/
  | hyp {φ : Formula E} (h : φ ∈ Γ) : ACProvable Γ φ
  /-- Modus ponens. -/
  | mp {φ ψ : Formula E} (h₁ : ACProvable Γ (φ.imp ψ)) (h₂ : ACProvable Γ φ) : ACProvable Γ ψ
  /-- Propositional axiom K: `φ → (ψ → φ)`. -/
  | ax_k (φ ψ : Formula E) : ACProvable Γ (φ.imp (ψ.imp φ))
  /-- Propositional axiom S: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | ax_s (φ ψ χ : Formula E) : ACProvable Γ ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  /-- Contraposition axiom: `(¬ψ → ¬φ) → (φ → ψ)`. -/
  | ax_contra (φ ψ : Formula E) : ACProvable Γ ((ψ.neg.imp φ.neg).imp (φ.imp ψ))
  /-- Conjunction introduction: `φ → (ψ → (φ ∧ ψ))`. -/
  | ax_and_intro (φ ψ : Formula E) : ACProvable Γ (φ.imp (ψ.imp (φ.and ψ)))
  /-- Conjunction left elimination: `(φ ∧ ψ) → φ`. -/
  | ax_and_left (φ ψ : Formula E) : ACProvable Γ ((φ.and ψ).imp φ)
  /-- Conjunction right elimination: `(φ ∧ ψ) → ψ`. -/
  | ax_and_right (φ ψ : Formula E) : ACProvable Γ ((φ.and ψ).imp ψ)
  /-- Disjunction left introduction: `φ → (φ ∨ ψ)`. -/
  | ax_or_left (φ ψ : Formula E) : ACProvable Γ (φ.imp (φ.or ψ))
  /-- Disjunction right introduction: `ψ → (φ ∨ ψ)`. -/
  | ax_or_right (φ ψ : Formula E) : ACProvable Γ (ψ.imp (φ.or ψ))
  /-- Disjunction elimination: `(φ → χ) → ((ψ → χ) → ((φ ∨ ψ) → χ))`. -/
  | ax_or_elim (φ ψ χ : Formula E) :
      ACProvable Γ ((φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)))
  /-- Apartness scheme `(T)`: `⟨A ‡ B⟩` for vacuous `(A, B)`. -/
  | ax_T {p : DisjointPair E} (h : p.IsVacuous) : ACProvable Γ (Formula.atom p)
  /-- Apartness scheme `(S)`: `⟨A ‡ B⟩ → ⟨B ‡ A⟩`. -/
  | ax_S (p : DisjointPair E) : ACProvable Γ ((Formula.atom p).imp (Formula.atom p.swap))
  /-- Apartness scheme `(W)`: `⟨A ‡ B⟩ → ⟨A' ‡ B'⟩` for `(A', B') ⊑ (A, B)`. -/
  | ax_W {p q : DisjointPair E} (h : q.dominates p) :
      ACProvable Γ ((Formula.atom p).imp (Formula.atom q))

section ACPropositional

variable {E : Type*}

private lemma ac_mono {Γ Δ : Set (Formula E)} (hsub : Γ ⊆ Δ) {φ : Formula E}
    (h : ACProvable Γ φ) : ACProvable Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | ax_k φ ψ => exact .ax_k φ ψ
  | ax_s φ ψ χ => exact .ax_s φ ψ χ
  | ax_contra φ ψ => exact .ax_contra φ ψ
  | ax_and_intro φ ψ => exact .ax_and_intro φ ψ
  | ax_and_left φ ψ => exact .ax_and_left φ ψ
  | ax_and_right φ ψ => exact .ax_and_right φ ψ
  | ax_or_left φ ψ => exact .ax_or_left φ ψ
  | ax_or_right φ ψ => exact .ax_or_right φ ψ
  | ax_or_elim φ ψ χ => exact .ax_or_elim φ ψ χ
  | ax_T h => exact .ax_T h
  | ax_S p => exact .ax_S p
  | ax_W h => exact .ax_W h

private lemma ac_id (Γ : Set (Formula E)) (φ : Formula E) : ACProvable Γ (φ.imp φ) :=
  .mp (.mp (.ax_s φ (φ.imp φ) φ) (.ax_k φ (φ.imp φ))) (.ax_k φ φ)

private lemma ac_deduction {Γ : Set (Formula E)} {φ ψ : Formula E}
    (h : ACProvable (insert φ Γ) ψ) : ACProvable Γ (φ.imp ψ) := by
  induction h with
  | hyp hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact ac_id Γ _
    · exact .mp (.ax_k _ φ) (.hyp hΓ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.ax_s φ _ _) ih₁) ih₂
  | ax_k a b => exact .mp (.ax_k _ φ) (.ax_k a b)
  | ax_s a b c => exact .mp (.ax_k _ φ) (.ax_s a b c)
  | ax_contra a b => exact .mp (.ax_k _ φ) (.ax_contra a b)
  | ax_and_intro a b => exact .mp (.ax_k _ φ) (.ax_and_intro a b)
  | ax_and_left a b => exact .mp (.ax_k _ φ) (.ax_and_left a b)
  | ax_and_right a b => exact .mp (.ax_k _ φ) (.ax_and_right a b)
  | ax_or_left a b => exact .mp (.ax_k _ φ) (.ax_or_left a b)
  | ax_or_right a b => exact .mp (.ax_k _ φ) (.ax_or_right a b)
  | ax_or_elim a b c => exact .mp (.ax_k _ φ) (.ax_or_elim a b c)
  | ax_T h => exact .mp (.ax_k _ φ) (.ax_T h)
  | ax_S p => exact .mp (.ax_k _ φ) (.ax_S p)
  | ax_W h => exact .mp (.ax_k _ φ) (.ax_W h)

private lemma ac_ex_falso_rule {Γ : Set (Formula E)} {φ ψ : Formula E}
    (h1 : ACProvable Γ φ) (h2 : ACProvable Γ φ.neg) : ACProvable Γ ψ := by
  have h3 : ACProvable Γ (ψ.neg.imp φ.neg) := .mp (.ax_k φ.neg ψ.neg) h2
  exact .mp (.mp (.ax_contra φ ψ) h3) h1

private lemma ac_not_not_elim (Γ : Set (Formula E)) (φ : Formula E) :
    ACProvable Γ (φ.neg.neg.imp φ) := by
  apply ac_deduction
  have h1 : ACProvable (insert φ.neg.neg Γ) (φ.neg.imp φ.neg.neg.neg) := by
    apply ac_deduction
    exact ac_ex_falso_rule (.hyp (Set.mem_insert _ _))
      (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact .mp (.mp (.ax_contra φ.neg.neg φ) h1) (.hyp (Set.mem_insert _ _))

private lemma ac_not_not_intro (Γ : Set (Formula E)) (φ : Formula E) :
    ACProvable Γ (φ.imp φ.neg.neg) := by
  apply ac_deduction
  have h1 : ACProvable (insert φ Γ) (φ.neg.neg.neg.imp φ.neg) := by
    apply ac_deduction
    exact .mp (ac_not_not_elim _ φ.neg) (.hyp (Set.mem_insert _ _))
  exact .mp (.mp (.ax_contra φ φ.neg.neg) h1) (.hyp (Set.mem_insert _ _))

private lemma ac_by_contra {Γ : Set (Formula E)} {φ : Formula E}
    (h : ACProvable (insert φ.neg Γ) φ) : ACProvable Γ φ := by
  have h1 : ACProvable (insert φ.neg Γ) (φ.neg.imp φ.neg) := ac_id _ _
  have h2 : ACProvable Γ (φ.neg.imp φ) := ac_deduction h
  have h3 : ACProvable (insert φ.neg Γ) φ.neg.neg := by
    exact .mp (ac_not_not_intro _ φ) h
  have h4 : ACProvable Γ (φ.neg.imp φ.neg.neg) := ac_deduction h3
  have h5 : ACProvable Γ ((φ.neg.imp φ.neg.neg).imp (φ.neg.neg.imp φ)) := by
    apply ac_deduction
    exact ac_not_not_elim _ φ
  have h6 : ACProvable (insert φ.neg Γ) (φ.neg.imp φ.neg.neg) := ac_mono (Set.subset_insert _ _) h4
  have h7 : ACProvable Γ (φ.neg.imp (φ.imp φ).neg) := by
    apply ac_deduction
    exact ac_ex_falso_rule h (.hyp (Set.mem_insert _ _))
  exact .mp (.mp (.ax_contra (φ.imp φ) φ) h7) (ac_id Γ φ)

private lemma ac_cases {Γ : Set (Formula E)} {φ ψ : Formula E}
    (hpos : ACProvable (insert φ Γ) ψ) (hneg : ACProvable (insert φ.neg Γ) ψ) :
    ACProvable Γ ψ := by
  apply ac_by_contra
  have h1 : ACProvable (insert ψ.neg Γ) (φ.imp ψ) :=
    ac_mono (Set.subset_insert _ _) (ac_deduction hpos)
  have h2 : ACProvable (insert ψ.neg Γ) (φ.neg.imp ψ) :=
    ac_mono (Set.subset_insert _ _) (ac_deduction hneg)
  have h3 : ACProvable (insert ψ.neg Γ) φ.neg := by
    apply ac_by_contra
    have hφ : ACProvable (insert φ.neg.neg (insert ψ.neg Γ)) φ :=
      .mp (ac_not_not_elim _ φ) (.hyp (Set.mem_insert _ _))
    have hψ : ACProvable (insert φ.neg.neg (insert ψ.neg Γ)) ψ :=
      .mp (ac_mono (Set.subset_insert _ _) h1) hφ
    exact ac_ex_falso_rule hψ (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  exact .mp h2 h3

/-- Literal context determined by a Boolean valuation `v` on a finite set `L` of atoms. -/
private def litSet (v : DisjointPair E → Bool) (L : Finset (DisjointPair E)) : Set (Formula E) :=
  {ψ | ∃ p ∈ L, ψ = if v p then Formula.atom p else Formula.neg (Formula.atom p)}

/-- Kalmár evaluation lemma: under the full literal context of a valuation `v`, every formula is
provably true or provably negated according to `φ.evalBool v`. -/
private lemma ac_eval_full [Fintype E] [DecidableEq E] (v : DisjointPair E → Bool)
    (φ : Formula E) :
    (φ.evalBool v = true → ACProvable (litSet v Finset.univ) φ) ∧
    (φ.evalBool v = false → ACProvable (litSet v Finset.univ) φ.neg) := by
  induction φ with
  | atom p =>
    constructor
    · intro h
      refine .hyp ⟨p, Finset.mem_univ p, ?_⟩
      rw [Formula.evalBool_atom] at h
      simp [h]
    · intro h
      refine .hyp ⟨p, Finset.mem_univ p, ?_⟩
      rw [Formula.evalBool_atom] at h
      simp [h]
  | neg φ ih =>
    constructor
    · intro h
      have hf : φ.evalBool v = false := by
        cases hφ : φ.evalBool v <;> simp [Formula.evalBool_neg, hφ] at h ⊢
      exact ih.2 hf
    · intro h
      have ht : φ.evalBool v = true := by
        cases hφ : φ.evalBool v <;> simp [Formula.evalBool_neg, hφ] at h ⊢
      exact .mp (ac_not_not_intro _ φ) (ih.1 ht)
  | and φ ψ ih₁ ih₂ =>
    constructor
    · intro h
      simp only [Formula.evalBool_and, Bool.and_eq_true] at h
      exact .mp (.mp (.ax_and_intro φ ψ) (ih₁.1 h.1)) (ih₂.1 h.2)
    · intro h
      simp only [Formula.evalBool_and, Bool.and_eq_false_iff] at h
      apply ac_by_contra
      have hand : ACProvable (insert (φ.and ψ).neg.neg (litSet v Finset.univ)) (φ.and ψ) :=
        .mp (ac_not_not_elim _ (φ.and ψ)) (.hyp (Set.mem_insert _ _))
      rcases h with h1 | h2
      · exact ac_ex_falso_rule (.mp (.ax_and_left φ ψ) hand)
          (ac_mono (Set.subset_insert _ _) (ih₁.2 h1))
      · exact ac_ex_falso_rule (.mp (.ax_and_right φ ψ) hand)
          (ac_mono (Set.subset_insert _ _) (ih₂.2 h2))
  | or φ ψ ih₁ ih₂ =>
    constructor
    · intro h
      simp only [Formula.evalBool_or, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact .mp (.ax_or_left φ ψ) (ih₁.1 h1)
      · exact .mp (.ax_or_right φ ψ) (ih₂.1 h2)
    · intro h
      simp only [Formula.evalBool_or, Bool.or_eq_false_iff] at h
      apply ac_by_contra
      have hor : ACProvable (insert (φ.or ψ).neg.neg (litSet v Finset.univ)) (φ.or ψ) :=
        .mp (ac_not_not_elim _ (φ.or ψ)) (.hyp (Set.mem_insert _ _))
      have hL : ACProvable (insert (φ.or ψ).neg.neg (litSet v Finset.univ))
          (φ.imp (φ.or ψ).neg) := by
        apply ac_deduction
        exact ac_ex_falso_rule (.hyp (Set.mem_insert _ _))
          (ac_mono (Set.subset_insert _ _) (ac_mono (Set.subset_insert _ _) (ih₁.2 h.1)))
      have hR : ACProvable (insert (φ.or ψ).neg.neg (litSet v Finset.univ))
          (ψ.imp (φ.or ψ).neg) := by
        apply ac_deduction
        exact ac_ex_falso_rule (.hyp (Set.mem_insert _ _))
          (ac_mono (Set.subset_insert _ _) (ac_mono (Set.subset_insert _ _) (ih₂.2 h.2)))
      exact .mp (.mp (.mp (.ax_or_elim φ ψ (φ.or ψ).neg) hL) hR) hor
  | imp φ ψ ih₁ ih₂ =>
    constructor
    · intro h
      cases hφ : φ.evalBool v
      · apply ac_deduction
        exact ac_ex_falso_rule (.hyp (Set.mem_insert _ _))
          (ac_mono (Set.subset_insert _ _) (ih₁.2 hφ))
      · have hψ : ψ.evalBool v = true := by
          cases hψ' : ψ.evalBool v <;> simp [Formula.evalBool_imp, hφ, hψ'] at h ⊢
        exact .mp (.ax_k ψ φ) (ih₂.1 hψ)
    · intro h
      have hφ : φ.evalBool v = true := by
        cases hφ' : φ.evalBool v <;> simp [Formula.evalBool_imp, hφ'] at h ⊢
      have hψ : ψ.evalBool v = false := by
        cases hψ' : ψ.evalBool v <;> simp [Formula.evalBool_imp, hφ, hψ'] at h ⊢
      apply ac_by_contra
      have himp : ACProvable (insert (φ.imp ψ).neg.neg (litSet v Finset.univ)) (φ.imp ψ) :=
        .mp (ac_not_not_elim _ (φ.imp ψ)) (.hyp (Set.mem_insert _ _))
      exact ac_ex_falso_rule
        (.mp himp (ac_mono (Set.subset_insert _ _) (ih₁.1 hφ)))
        (ac_mono (Set.subset_insert _ _) (ih₂.2 hψ))

/-- Eliminate a finite set of atom case-splits from `ACProvable`. -/
private lemma ac_elim_litSet (Γ : Set (Formula E)) (φ : Formula E)
    (L : Finset (DisjointPair E))
    (h : ∀ v : DisjointPair E → Bool, ACProvable (Γ ∪ litSet v L) φ) :
    ACProvable Γ φ := by
  classical
  induction L using Finset.induction_on generalizing Γ with
  | empty =>
    have h0 := h (fun _ ↦ false)
    have hemp : litSet (fun _ : DisjointPair E ↦ false) (∅ : Finset (DisjointPair E)) = ∅ := by
      ext ψ; simp [litSet]
    rw [hemp, Set.union_empty] at h0
    exact h0
  | @insert a s ha ih =>
    apply ac_cases (φ := Formula.atom a)
    · refine ih (insert (Formula.atom a) Γ) fun v ↦ ?_
      let v' : DisjointPair E → Bool := fun p ↦ if p = a then true else v p
      refine ac_mono ?_ (h v')
      intro ψ hψ
      rcases hψ with hΓ | ⟨p, hp, rfl⟩
      · exact Or.inl (Set.mem_insert_of_mem _ hΓ)
      · rcases Finset.mem_insert.mp hp with rfl | hps
        · left; simp [v']
        · have hne : p ≠ a := fun heq ↦ ha (heq ▸ hps)
          right
          exact ⟨p, hps, by simp [v', hne]⟩
    · refine ih (insert (Formula.neg (Formula.atom a)) Γ) fun v ↦ ?_
      let v' : DisjointPair E → Bool := fun p ↦ if p = a then false else v p
      refine ac_mono ?_ (h v')
      intro ψ hψ
      rcases hψ with hΓ | ⟨p, hp, rfl⟩
      · exact Or.inl (Set.mem_insert_of_mem _ hΓ)
      · rcases Finset.mem_insert.mp hp with rfl | hps
        · left; simp [v']
        · have hne : p ≠ a := fun heq ↦ ha (heq ▸ hps)
          right
          exact ⟨p, hps, by simp [v', hne]⟩

end ACPropositional

/-- Soundness of `AC_E` over apartness separoids (arbitrary alphabet `E`). -/
theorem ac_sound {E : Type*} {Γ : Set (Formula E)} {φ : Formula E} (h : ACProvable Γ φ) :
    EntailsSep Γ φ := by
  rw [entailsSep_iff]
  intro S hΓ
  rw [ApartnessSeparoid.models_iff]
  induction h with
  | hyp hmem => exact (ApartnessSeparoid.models_iff S _).mp (hΓ _ hmem)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂
  | ax_k _ _ => exact fun h _ ↦ h
  | ax_s _ _ _ => exact fun h₁ h₂ h₃ ↦ h₁ h₃ (h₂ h₃)
  | ax_contra _ _ =>
    intro h hp
    by_contra hq
    exact h hq hp
  | ax_and_intro _ _ => exact fun h₁ h₂ ↦ ⟨h₁, h₂⟩
  | ax_and_left _ _ => exact And.left
  | ax_and_right _ _ => exact And.right
  | ax_or_left _ _ => exact Or.inl
  | ax_or_right _ _ => exact Or.inr
  | ax_or_elim _ _ _ => exact fun h₁ h₂ h₃ ↦ h₃.elim h₁ h₂
  | ax_T hvac => exact S.apart_of_isVacuous hvac
  | ax_S p => exact S.symm p
  | ax_W hdom => exact fun h ↦ S.subsumption h hdom

/-- Completeness of `AC_E` over apartness separoids (finite alphabet `E`). -/
theorem ac_complete {E : Type*} [Finite E] {Γ : Set (Formula E)} {φ : Formula E}
    (h : EntailsSep Γ φ) : ACProvable Γ φ := by
  have := Fintype.ofFinite E
  classical
  refine ac_elim_litSet Γ φ Finset.univ fun v ↦ ?_
  by_cases hT : ∀ p : DisjointPair E, p.IsVacuous → v p = true
  · by_cases hS : ∀ p : DisjointPair E, v p = true → v p.swap = true
    · by_cases hW : ∀ p q : DisjointPair E, q.dominates p → v p = true → v q = true
      · let Sv : ApartnessSeparoid E :=
          { apartSet := {p | v p = true}
            symm := fun p hp ↦ hS p hp
            subsumption := fun {q p} hp hqp ↦ hW p q hqp hp
            vacuous_left := fun B ↦ hT _ (DisjointPair.isVacuous_iff.mpr (Or.inl rfl)) }
        by_cases hΓ : ∀ γ ∈ Γ, γ.evalBool v = true
        · have hSvΓ : ∀ γ ∈ Γ, Sv.Models γ := fun γ hγ ↦ by
            rw [ApartnessSeparoid.models_iff]
            exact (Formula.evalBool_eq_true_iff v γ).mp (hΓ γ hγ)
          have hSvφ : Sv.Models φ := entailsSep_iff.mp h Sv hSvΓ
          have hφtrue : φ.evalBool v = true :=
            (Formula.evalBool_eq_true_iff v φ).mpr ((ApartnessSeparoid.models_iff Sv φ).mp hSvφ)
          exact ac_mono Set.subset_union_right ((ac_eval_full v φ).1 hφtrue)
        · push Not at hΓ
          obtain ⟨γ, hγΓ, hγne⟩ := hΓ
          have hγfalse : γ.evalBool v = false := Bool.eq_false_iff.mpr hγne
          exact ac_ex_falso_rule (.hyp (Or.inl hγΓ))
            (ac_mono Set.subset_union_right ((ac_eval_full v γ).2 hγfalse))
      · push Not at hW
        obtain ⟨p, q, hqp, hp, hqne⟩ := hW
        have hqfalse : v q = false := Bool.eq_false_iff.mpr hqne
        have hp_pr : ACProvable (Γ ∪ litSet v Finset.univ) (Formula.atom p) :=
          .hyp (Or.inr ⟨p, Finset.mem_univ p, by simp [hp]⟩)
        have hq_neg : ACProvable (Γ ∪ litSet v Finset.univ) (Formula.neg (Formula.atom q)) :=
          .hyp (Or.inr ⟨q, Finset.mem_univ q, by simp [hqfalse]⟩)
        exact ac_ex_falso_rule (.mp (.ax_W hqp) hp_pr) hq_neg
    · push Not at hS
      obtain ⟨p, hp, hsne⟩ := hS
      have hsfalse : v p.swap = false := Bool.eq_false_iff.mpr hsne
      have hp_pr : ACProvable (Γ ∪ litSet v Finset.univ) (Formula.atom p) :=
        .hyp (Or.inr ⟨p, Finset.mem_univ p, by simp [hp]⟩)
      have hs_neg : ACProvable (Γ ∪ litSet v Finset.univ) (Formula.neg (Formula.atom p.swap)) :=
        .hyp (Or.inr ⟨p.swap, Finset.mem_univ p.swap, by simp [hsfalse]⟩)
      exact ac_ex_falso_rule (.mp (.ax_S p) hp_pr) hs_neg
  · push Not at hT
    obtain ⟨p, hvac, hpne⟩ := hT
    have hpfalse : v p = false := Bool.eq_false_iff.mpr hpne
    have hp_neg : ACProvable (Γ ∪ litSet v Finset.univ) (Formula.neg (Formula.atom p)) :=
      .hyp (Or.inr ⟨p, Finset.mem_univ p, by simp [hpfalse]⟩)
    exact ac_ex_falso_rule (.ax_T hvac) hp_neg

/-- **Theorem 5.6 (Soundness and completeness, `thm:completeness`)**: for every finite nonempty
alphabet `E`, `Γ ⊢ φ ↔ Γ ⊨_sep φ ↔ Γ ⊨_geo φ`. -/
theorem ac_sound_complete {E : Type*} [Finite E] [Nonempty E]
    (Γ : Set (Formula E)) (φ : Formula E) :
    (ACProvable Γ φ ↔ EntailsSep Γ φ) ∧ (EntailsSep Γ φ ↔ EntailsGeo Γ φ) :=
  ⟨⟨ac_sound, ac_complete⟩, (entailsGeo_iff_entailsSep Γ φ).symm⟩

/-- Check whether a Boolean valuation `v : 𝒟(E) → Bool` satisfies `(A1)–(A3)`. -/
def isApartnessValuation {E : Type*} (v : DisjointPair E → Bool) : Prop :=
  (∀ p : DisjointPair E, p.IsVacuous → v p = true) ∧
  (∀ p : DisjointPair E, v p = true → v p.swap = true) ∧
  (∀ p q : DisjointPair E, q.dominates p → v p = true → v q = true)

instance {E : Type*} [Fintype E] [DecidableEq E] :
    DecidablePred (isApartnessValuation (E := E)) := fun v ↦
  inferInstanceAs (Decidable ((∀ p : DisjointPair E, p.IsVacuous → v p = true) ∧
    (∀ p : DisjointPair E, v p = true → v p.swap = true) ∧
    (∀ p q : DisjointPair E, q.dominates p → v p = true → v q = true)))

/-- **Theorem 5.6 (Decidability, `thm:completeness`)**: semantic consequence over a finite premise
set `Γ : Finset (Formula E)` is equivalent to a finite decidable check over `𝒟(E) → Bool`. -/
theorem entailsSep_finset_iff_decidable {E : Type*}
    (Γ : Finset (Formula E)) (φ : Formula E) :
    EntailsSep (Γ : Set (Formula E)) φ ↔
      ∀ v : DisjointPair E → Bool, isApartnessValuation v →
        (∀ γ ∈ Γ, γ.evalBool v = true) → φ.evalBool v = true := by
  constructor
  · intro h v hv hΓ
    let Sv : ApartnessSeparoid E :=
      { apartSet := {p | v p = true}
        symm := fun p hp ↦ hv.2.1 p hp
        subsumption := fun {q p} hp hqp ↦ hv.2.2 p q hqp hp
        vacuous_left := fun B ↦ hv.1 _ (DisjointPair.isVacuous_iff.mpr (Or.inl rfl)) }
    have hSvΓ : ∀ γ ∈ (Γ : Set (Formula E)), Sv.Models γ := fun γ hγ ↦ by
      rw [ApartnessSeparoid.models_iff]
      exact (Formula.evalBool_eq_true_iff v γ).mp (hΓ γ hγ)
    exact (Formula.evalBool_eq_true_iff v φ).mpr
      ((ApartnessSeparoid.models_iff Sv φ).mp (entailsSep_iff.mp h Sv hSvΓ))
  · intro h
    rw [entailsSep_iff]
    intro S hΓ
    classical
    let v : DisjointPair E → Bool := fun p ↦ decide (S.apart p)
    have hv : isApartnessValuation v := by
      refine ⟨fun p hvac ↦ by simp [v, S.apart_of_isVacuous hvac],
        fun p hp ↦ by
          simp only [v, decide_eq_true_eq] at hp ⊢
          exact S.symm p hp,
        fun p q hqp hp ↦ by
          simp only [v, decide_eq_true_eq] at hp ⊢
          exact S.subsumption hp hqp⟩
    have hv_eq : ∀ ψ : Formula E, ψ.evalBool v = true ↔ S.Models ψ := fun ψ ↦ by
      rw [Formula.evalBool_eq_true_iff, ApartnessSeparoid.models_iff]
      have hveq : (fun p ↦ v p = true) = S.apart := by
        funext p; simp [v]
      rw [hveq]
    exact (hv_eq φ).mp (h v hv fun γ hγ ↦ (hv_eq γ).mpr (hΓ γ hγ))

/-- Computable decidability of `EntailsSep` for finite premise sets (Theorem 5.6). -/
instance decidableEntailsSepFinset {E : Type*} [Fintype E] [DecidableEq E]
    (Γ : Finset (Formula E)) (φ : Formula E) :
    Decidable (EntailsSep (Γ : Set (Formula E)) φ) :=
  decidable_of_iff _ (entailsSep_finset_iff_decidable Γ φ).symm

/-- Computable decidability of `ACProvable` for finite premise sets (Theorem 5.6). -/
instance decidableACProvableFinset {E : Type*} [Fintype E] [DecidableEq E]
    (Γ : Finset (Formula E)) (φ : Formula E) :
    Decidable (ACProvable (Γ : Set (Formula E)) φ) :=
  decidable_of_iff _ ⟨ac_complete, ac_sound⟩

/-- Computable decidability of `EntailsGeo` for finite premise sets (Theorem 5.6). -/
instance decidableEntailsGeoFinset {E : Type*} [Fintype E] [DecidableEq E] [Nonempty E]
    (Γ : Finset (Formula E)) (φ : Formula E) :
    Decidable (EntailsGeo (Γ : Set (Formula E)) φ) :=
  decidable_of_iff _ (entailsGeo_iff_entailsSep (Γ : Set (Formula E)) φ).symm

/-! ### Proposition 5.8 & Remark 5.9 -/

/-- **Proposition 5.8 (The calculus as a syntactic shadow, `prop:shadow`)**: for every positive data
set `Γ ⊆ 𝒟(E)`, the atomic `AC_E`-consequences of `Γ` coincide with the atoms satisfied by the
minimal separoid `Σ_Γ = closureSeparoid Γ`, i.e., with `cl(Γ)`. -/
theorem syntactic_shadow {E : Type*} [Finite E] (Γ : Set (DisjointPair E)) :
    {p : DisjointPair E | ACProvable (Formula.atom '' Γ) (Formula.atom p)} =
      {p : DisjointPair E | (closureSeparoid Γ).Models (Formula.atom p)} ∧
    {p : DisjointPair E | (closureSeparoid Γ).Models (Formula.atom p)} =
      {p : DisjointPair E | (closureSeparoid Γ).apart p} := by
  constructor
  · ext p
    simp only [Set.mem_ofPred_eq, ApartnessSeparoid.models_iff, Formula.eval_atom,
      mem_closureSeparoid_iff]
    exact ⟨fun h ↦ (sc0_iff_subsumption Γ p).2.mp (ac_sound h),
      fun h ↦ ac_complete ((sc0_iff_subsumption Γ p).2.mpr h)⟩
  · ext p
    simp only [Set.mem_ofPred_eq, ApartnessSeparoid.models_iff, Formula.eval_atom]

/-- **Remark 5.9 (Robustness under alphabet extension, `rem:alphabet`)**: satisfiability of a
formula is invariant under injective alphabet extension `f : E ↪ E'`. -/
theorem satisfiable_map_iff {E E' : Type*} (f : E ↪ E') (φ : Formula E) :
    (∃ S' : ApartnessSeparoid E', S'.Models (φ.map f)) ↔
      (∃ S : ApartnessSeparoid E, S.Models φ) := by
  constructor
  · rintro ⟨S', hS'⟩
    let S : ApartnessSeparoid E :=
      { apartSet := {p | S'.apart (p.map f)}
        symm := fun p hp ↦ by
          change S'.apart (p.swap.map f)
          rw [← DisjointPair.map_swap]
          exact S'.symm _ hp
        subsumption := fun {p q} hq hpq ↦ S'.subsumption hq (DisjointPair.dominates_mk
          (by rw [DisjointPair.map_left, DisjointPair.map_left]
              exact Finset.map_subset_map.mpr (DisjointPair.dominates_left hpq))
          (by rw [DisjointPair.map_right, DisjointPair.map_right]
              exact Finset.map_subset_map.mpr (DisjointPair.dominates_right hpq)))
        vacuous_left := fun B ↦ S'.apart_of_isVacuous
          (DisjointPair.isVacuous_iff.mpr (Or.inl (by simp))) }
    refine ⟨S, ?_⟩
    rw [ApartnessSeparoid.models_iff]
    rw [ApartnessSeparoid.models_iff, Formula.eval_map] at hS'
    exact hS'
  · rintro ⟨S, hS⟩
    let S' : ApartnessSeparoid E' :=
      closureSeparoid ((fun p : DisjointPair E ↦ p.map f) '' {p | S.apart p})
    have hrest : ∀ p : DisjointPair E, S'.apart (p.map f) ↔ S.apart p := by
      intro p
      simp only [S', mem_closureSeparoid_iff]
      constructor
      · rintro (hvac | ⟨q', ⟨q, hq, rfl⟩, hdom | hdom⟩)
        · apply S.apart_of_isVacuous
          rw [DisjointPair.isVacuous_iff] at hvac ⊢
          rcases hvac with hL | hR
          · rw [DisjointPair.map_left] at hL; exact Or.inl (Finset.map_eq_empty.mp hL)
          · rw [DisjointPair.map_right] at hR; exact Or.inr (Finset.map_eq_empty.mp hR)
        · exact S.subsumption hq (DisjointPair.dominates_mk
            (Finset.map_subset_map.mp (by
              simpa only [DisjointPair.map_left] using DisjointPair.dominates_left hdom))
            (Finset.map_subset_map.mp (by
              simpa only [DisjointPair.map_right] using DisjointPair.dominates_right hdom)))
        · dsimp only at hdom
          rw [DisjointPair.map_swap] at hdom
          exact S.subsumption (S.symm q hq) (DisjointPair.dominates_mk
            (Finset.map_subset_map.mp (by
              simpa only [DisjointPair.map_left] using DisjointPair.dominates_left hdom))
            (Finset.map_subset_map.mp (by
              simpa only [DisjointPair.map_right] using DisjointPair.dominates_right hdom)))
      · intro hp
        exact Or.inr ⟨p.map f, ⟨p, hp, rfl⟩, Or.inl (DisjointPair.dominates_refl _)⟩
    refine ⟨S', ?_⟩
    rw [ApartnessSeparoid.models_iff, Formula.eval_map]
    rw [ApartnessSeparoid.models_iff] at hS
    have heq : (fun p ↦ S'.apart (p.map f)) = S.apart := funext fun p ↦ propext (hrest p)
    rw [heq]
    exact hS

/-- **Remark 5.9 (Validity invariance, `rem:alphabet`)**: validity of a formula is invariant under
injective alphabet extension `f : E ↪ E'`. -/
theorem valid_map_iff {E E' : Type*} (f : E ↪ E') (φ : Formula E) :
    (∀ S' : ApartnessSeparoid E', S'.Models (φ.map f)) ↔
      (∀ S : ApartnessSeparoid E, S.Models φ) := by
  have h := satisfiable_map_iff f φ.neg
  have hmap_neg : ∀ S' : ApartnessSeparoid E',
      S'.Models (φ.neg.map f) ↔ ¬ S'.Models (φ.map f) := fun S' ↦ by
    rw [ApartnessSeparoid.models_iff, ApartnessSeparoid.models_iff, Formula.eval_map,
      Formula.eval_map, Formula.eval_neg]
  constructor
  · intro hval S
    by_contra hnot
    have hneg : S.Models φ.neg := (ApartnessSeparoid.models_iff S φ.neg).mpr
      (fun h1 ↦ hnot ((ApartnessSeparoid.models_iff S φ).mpr h1))
    obtain ⟨S', hS'⟩ := h.mpr ⟨S, hneg⟩
    exact ((hmap_neg S').mp hS') (hval S')
  · intro hval S'
    by_contra hnot
    obtain ⟨S, hS⟩ := h.mp ⟨S', (hmap_neg S').mpr hnot⟩
    have hSneg : ¬ S.Models φ := by
      rw [ApartnessSeparoid.models_iff] at hS ⊢
      exact hS
    exact hSneg (hval S)

/-! ### Section 7: Stratification and conservativity -/

/-- The three syntactic grades of Section 7: grade `0` (sites and their sets), grade `1` (atoms),
and grade `2` (compound formulas). -/
inductive Grade : Type where
  /-- Grade `0`: sites and sets of sites. -/
  | siteSet
  /-- Grade `1`: apartness atoms. -/
  | atom
  /-- Grade `2`: compound propositional formulas. -/
  | compound
  deriving DecidableEq

/-- Numeric value (`0`, `1`, or `2`) of a grade. -/
def Grade.toNat : Grade → ℕ
  | .siteSet => 0
  | .atom => 1
  | .compound => 2

/-- Closed objects of a given grade over alphabet `E`. -/
abbrev ClosedObj (E : Type*) : Grade → Type _
  | .siteSet => Finset E
  | .atom => DisjointPair E
  | .compound => Formula E

/-- Grade-`0` set term: either a typed metavariable or a displayed closed finite set of sites. -/
inductive SetTerm (E : Type*) where
  | metaVar (id : ℕ)
  | closed (A : Finset E)

/-- Grade-`1` atom scheme: either a schematic pair of set terms or a displayed closed atom. -/
inductive AtomScheme (E : Type*) where
  | metaPair (A B : SetTerm E)
  | closed (p : DisjointPair E)

/-- Schematic formula over `𝓛_E` with grade-typed metavariables and optional closed constants. -/
inductive FormulaScheme (E : Type*) where
  | atom (a : AtomScheme E)
  | metaVar (id : ℕ)
  | closed (φ : Formula E)
  | neg (φ : FormulaScheme E)
  | and (φ ψ : FormulaScheme E)
  | or (φ ψ : FormulaScheme E)
  | imp (φ ψ : FormulaScheme E)

/-- Grade of a closed formula in `𝓛_E`: `1` for atoms, `2` for compound formulas. -/
def Formula.grade {E : Type*} : Formula E → Grade
  | .atom _ => .atom
  | _ => .compound

/-- Set of grades `concl(S)` of formulas derivable by instantiating a formula scheme: `{1}` for
atom schemes, `{1, 2}` for formula metavariables ranging over all of `𝓛_E`, `{φ.grade}` for
closed formulas, and `{2}` for compound connective schemes. -/
def FormulaScheme.grades {E : Type*} : FormulaScheme E → Set Grade
  | .atom _ => {.atom}
  | .metaVar _ => {.atom, .compound}
  | .closed φ => {φ.grade}
  | .neg _ => {.compound}
  | .and _ _ => {.compound}
  | .or _ _ => {.compound}
  | .imp _ _ => {.compound}

/-- Side conditions permitted in a schematic calculus presentation, recording which grade of
objects they constrain. -/
inductive SideCond (E : Type*) where
  /-- Grade-`0` side condition `A = ∅ ∨ B = ∅`. -/
  | vacuous (A B : SetTerm E)
  /-- Grade-`0` side condition `A' ⊆ A ∧ B' ⊆ B`. -/
  | dominates (A' B' A B : SetTerm E)
  /-- Grade-`0` disjointness side condition `Disjoint A B`. -/
  | disjoint (A B : SetTerm E)
  /-- Grade-`1` side condition constraining an atom. -/
  | atomCond (a : AtomScheme E) (P : DisjointPair E → Prop)
  /-- Grade-`2` side condition constraining a formula. -/
  | formulaCond (φ : FormulaScheme E) (P : Formula E → Prop)

/-- Set of grades constrained by a side condition. -/
def SideCond.constrainedGrades {E : Type*} : SideCond E → Set Grade
  | .vacuous _ _ => {.siteSet}
  | .dominates _ _ _ _ => {.siteSet}
  | .disjoint _ _ => {.siteSet}
  | .atomCond _ _ => {.atom}
  | .formulaCond _ _ => {.compound}

/-- Closed objects of grade `g` displayed inside a `SetTerm`. -/
def SetTerm.exh {E : Type*} : (g : Grade) → SetTerm E → Set (ClosedObj E g)
  | .siteSet, .closed A => {A}
  | _, _ => ∅

/-- Closed objects of grade `g` displayed inside an `AtomScheme`. -/
def AtomScheme.exh {E : Type*} : (g : Grade) → AtomScheme E → Set (ClosedObj E g)
  | .atom, .closed p => {p}
  | g, .metaPair A B => A.exh g ∪ B.exh g
  | _, .closed _ => ∅

/-- Closed objects of grade `g` displayed inside a closed formula `φ : Formula E`. -/
def Formula.exh {E : Type*} : (g : Grade) → Formula E → Set (ClosedObj E g)
  | .atom, .atom p => {p}
  | _, .atom _ => ∅
  | .compound, .neg φ => {Formula.neg φ} ∪ φ.exh .compound
  | g, .neg φ => φ.exh g
  | .compound, .and φ ψ => {Formula.and φ ψ} ∪ φ.exh .compound ∪ ψ.exh .compound
  | g, .and φ ψ => φ.exh g ∪ ψ.exh g
  | .compound, .or φ ψ => {Formula.or φ ψ} ∪ φ.exh .compound ∪ ψ.exh .compound
  | g, .or φ ψ => φ.exh g ∪ ψ.exh g
  | .compound, .imp φ ψ => {Formula.imp φ ψ} ∪ φ.exh .compound ∪ ψ.exh .compound
  | g, .imp φ ψ => φ.exh g ∪ ψ.exh g

/-- Closed objects of grade `g` displayed inside a `FormulaScheme`. -/
def FormulaScheme.exh {E : Type*} : (g : Grade) → FormulaScheme E → Set (ClosedObj E g)
  | g, .atom a => a.exh g
  | _, .metaVar _ => ∅
  | g, .closed φ => φ.exh g
  | g, .neg φ => φ.exh g
  | g, .and φ ψ => φ.exh g ∪ ψ.exh g
  | g, .or φ ψ => φ.exh g ∪ ψ.exh g
  | g, .imp φ ψ => φ.exh g ∪ ψ.exh g

/-- Closed objects of grade `g` displayed inside a `SideCond`. -/
def SideCond.exh {E : Type*} : (g : Grade) → SideCond E → Set (ClosedObj E g)
  | g, .vacuous A B => A.exh g ∪ B.exh g
  | g, .dominates A' B' A B => A'.exh g ∪ B'.exh g ∪ A.exh g ∪ B.exh g
  | g, .disjoint A B => A.exh g ∪ B.exh g
  | g, .atomCond a _ => a.exh g
  | g, .formulaCond φ _ => φ.exh g

/-- A schematic axiom or inference rule in a calculus presentation (Definition 7.1). -/
structure RuleScheme (E : Type*) where
  /-- Schematic name for documentation. -/
  name : String
  /-- Schematic premises (empty for axiom schemes). -/
  premises : List (FormulaScheme E)
  /-- Schematic conclusion. -/
  concl : FormulaScheme E
  /-- Side conditions guarding rule instantiation. -/
  sideConds : List (SideCond E)

/-- Grades `concl(S)` of formulas derived by a rule scheme `S` (Definition 7.1). -/
def RuleScheme.conclGrades {E : Type*} (S : RuleScheme E) : Set Grade :=
  S.concl.grades

/-- Closed objects `exh_g(S)` of grade `g` occurring as displayed constants in `S`
(Definition 7.1). -/
def RuleScheme.exh {E : Type*} (g : Grade) (S : RuleScheme E) : Set (ClosedObj E g) :=
  (⋃ p ∈ S.premises, p.exh g) ∪ S.concl.exh g ∪ (⋃ sc ∈ S.sideConds, sc.exh g)

/-- **Definition 7.1 (Stratified rule scheme, `def:discipline`)**:
`(D1)` metavariables are grade-typed (enforced structurally by the typed AST);
`(D2)` every side condition constrains only grades strictly below every grade in `concl(S)`;
`(D3)` for every `g ∈ concl(S)`, `exh_g(S) = ∅`. -/
def RuleScheme.IsStratified {E : Type*} (S : RuleScheme E) : Prop :=
  (∀ sc ∈ S.sideConds, ∀ g₁ ∈ sc.constrainedGrades, ∀ g₂ ∈ S.conclGrades,
    g₁.toNat < g₂.toNat) ∧
  (∀ g ∈ S.conclGrades, S.exh g = ∅)

/-- A calculus presentation is a list of schematic rules. -/
abbrev Presentation (E : Type*) := List (RuleScheme E)

/-- **Definition 7.1 (Stratified presentation, `def:discipline`)**: every rule scheme in the
presentation satisfies `(D1)`–`(D3)`. -/
def Presentation.IsStratified {E : Type*} (P : Presentation E) : Prop :=
  ∀ S ∈ P, S.IsStratified

/-- The explicit schematic presentation of `AC_E` (Definition 5.5) together with the positive
sequent rules of `SC_0` (Definition 5.1). -/
def acPresentation (E : Type*) : Presentation E :=
  let v0 := SetTerm.metaVar (E := E) 0
  let v1 := SetTerm.metaVar (E := E) 1
  let v2 := SetTerm.metaVar (E := E) 2
  let v3 := SetTerm.metaVar (E := E) 3
  let aAB := FormulaScheme.atom (.metaPair v0 v1)
  let aBA := FormulaScheme.atom (.metaPair v1 v0)
  let aA'B' := FormulaScheme.atom (.metaPair v2 v3)
  let φ := FormulaScheme.metaVar (E := E) 0
  let ψ := FormulaScheme.metaVar (E := E) 1
  let χ := FormulaScheme.metaVar (E := E) 2
  [ -- Positive sequent rules of SC_0 (Definition 5.1)
    { name := "id", premises := [aAB], concl := aAB, sideConds := [.disjoint v0 v1] },
    { name := "triv", premises := [], concl := aAB,
      sideConds := [.disjoint v0 v1, .vacuous v0 v1] },
    { name := "sym", premises := [aAB], concl := aBA, sideConds := [.disjoint v0 v1] },
    { name := "sub", premises := [aAB], concl := aA'B',
      sideConds := [.disjoint v0 v1, .disjoint v2 v3, .dominates v2 v3 v0 v1] },
    -- Apartness axiom schemes of AC_E (Definition 5.5)
    { name := "T", premises := [], concl := aAB,
      sideConds := [.disjoint v0 v1, .vacuous v0 v1] },
    { name := "S", premises := [], concl := aAB.imp aBA, sideConds := [.disjoint v0 v1] },
    { name := "W", premises := [], concl := aAB.imp aA'B',
      sideConds := [.disjoint v0 v1, .disjoint v2 v3, .dominates v2 v3 v0 v1] },
    -- Classical propositional Hilbert system (Definition 5.5)
    { name := "MP", premises := [φ.imp ψ, φ], concl := ψ, sideConds := [] },
    { name := "K", premises := [], concl := φ.imp (ψ.imp φ), sideConds := [] },
    { name := "S_prop", premises := [],
      concl := (φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)), sideConds := [] },
    { name := "Contra", premises := [],
      concl := (ψ.neg.imp φ.neg).imp (φ.imp ψ), sideConds := [] },
    { name := "AndI", premises := [], concl := φ.imp (ψ.imp (φ.and ψ)), sideConds := [] },
    { name := "AndEL", premises := [], concl := (φ.and ψ).imp φ, sideConds := [] },
    { name := "AndER", premises := [], concl := (φ.and ψ).imp ψ, sideConds := [] },
    { name := "OrIL", premises := [], concl := φ.imp (φ.or ψ), sideConds := [] },
    { name := "OrIR", premises := [], concl := ψ.imp (φ.or ψ), sideConds := [] },
    { name := "OrE", premises := [],
      concl := (φ.imp χ).imp ((ψ.imp χ).imp ((φ.or ψ).imp χ)), sideConds := [] } ]

/-- For rules with an unrestricted formula-metavariable conclusion such as `MP`, `concl(MP)` is
`{1, 2}` (both atoms and compound formulas). -/
theorem mp_conclGrades (E : Type*) :
    ({ name := "MP",
       premises := [(FormulaScheme.metaVar 0).imp (.metaVar 1), .metaVar 0],
       concl := FormulaScheme.metaVar 1, sideConds := [] } : RuleScheme E).conclGrades =
      {.atom, .compound} := by
  simp [RuleScheme.conclGrades, FormulaScheme.grades]

/-- **Proposition 7.2 (`prop:disciplineholds`)**: the presentation of `AC_E` in Definition 5.5,
together with the positive sequent rules of Definition 5.1, is stratified. -/
theorem acPresentation_isStratified (E : Type*) : (acPresentation E).IsStratified := by
  intro S hS
  simp only [acPresentation, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
    refine ⟨?_, ?_⟩ <;>
    simp [RuleScheme.conclGrades, RuleScheme.exh, FormulaScheme.grades,
      SideCond.constrainedGrades, FormulaScheme.exh, AtomScheme.exh,
      SetTerm.exh, SideCond.exh, Grade.toNat]

/-- Non-triviality witness for Definition 7.1: a rule displaying a closed atom constant in its
conclusion violates `(D3)` and is not stratified. -/
theorem closedAtomRule_not_isStratified {E : Type*} (p : DisjointPair E) :
    ¬ (RuleScheme.mk "closedAtom" [] (FormulaScheme.atom (.closed p)) []).IsStratified := by
  rintro ⟨_, hD3⟩
  have h := hD3 Grade.atom (Set.mem_singleton Grade.atom)
  have hmem : p ∈
      (RuleScheme.mk "closedAtom" [] (FormulaScheme.atom (.closed p)) []).exh Grade.atom := by
    simp [RuleScheme.exh, FormulaScheme.exh, AtomScheme.exh]
  rw [h] at hmem
  exact hmem

/-- Non-triviality witness for `(D2)`: a rule whose side condition constrains the same grade as its
conclusion violates `(D2)` and is not stratified. -/
theorem sameGradeSideCond_not_isStratified {E : Type*} (P : DisjointPair E → Prop) :
    ¬ (RuleScheme.mk "unstratifiedSideCond" []
        (FormulaScheme.atom (.metaPair (.metaVar 0) (.metaVar 1)))
        [SideCond.atomCond (.metaPair (.metaVar 0) (.metaVar 1)) P]).IsStratified := by
  rintro ⟨hD2, _⟩
  have hlt := hD2 _ (List.mem_singleton_self _) Grade.atom (Set.mem_singleton Grade.atom)
    Grade.atom (Set.mem_singleton Grade.atom)
  simp [Grade.toNat] at hlt

/-- Non-triviality witness for `(D2)` on formula-metavariable conclusions: because `concl(S)`
includes grade `1` (atoms) when the conclusion is a formula metavariable, a grade-`1` side
condition violates `(D2)`. -/
theorem metaVarConcl_atomSideCond_not_isStratified {E : Type*} (P : DisjointPair E → Prop) :
    ¬ (RuleScheme.mk "unstratifiedMP" [] (FormulaScheme.metaVar 0)
        [SideCond.atomCond (.metaPair (.metaVar 0) (.metaVar 1)) P]).IsStratified := by
  rintro ⟨hD2, _⟩
  have hlt := hD2 _ (List.mem_singleton_self _) Grade.atom (Set.mem_singleton Grade.atom)
    Grade.atom (by simp [RuleScheme.conclGrades, FormulaScheme.grades])
  simp [Grade.toNat] at hlt

/-- **Theorem 7.3 (Conservativity: the Boolean stratum is inert, `thm:conservativity`)**:
for every `Γ ∪ {φ} ⊆ Atoms_E`, `Γ ⊢ φ ↔ Γ ⊢_0 φ`. -/
theorem conservativity {E : Type*} (Γ : Set (DisjointPair E)) (p : DisjointPair E) :
    ACProvable (Formula.atom '' Γ) (Formula.atom p) ↔ SC0 Γ p := by
  constructor
  · intro h
    exact (sc0_iff_subsumption Γ p).1.mpr (ac_sound h)
  · rintro ⟨d⟩
    induction d with
    | id hmem => exact .hyp ⟨_, hmem, rfl⟩
    | triv hvac => exact .ax_T hvac
    | sym _ ih => exact .mp (.ax_S _) ih
    | sub _ hdom ih => exact .mp (.ax_W hdom) ih

/-- **Corollary 7.4 (`cor:noforcing`)**: no apartness assertion is derivable from positive data by
any amount of classical Boolean reasoning unless it is vacuous or a subsumption instance of a
single datum; in particular, `Σ_Γ` satisfies exactly the atomic `AC_E`-consequences of `Γ`. -/
theorem no_boolean_forcing {E : Type*} [Finite E] (Γ : Set (DisjointPair E)) (p : DisjointPair E) :
    (ACProvable (Formula.atom '' Γ) (Formula.atom p) ↔
      p.IsVacuous ∨ ∃ q ∈ Γ, p.dominates q ∨ p.dominates q.swap) ∧
    (ACProvable (Formula.atom '' Γ) (Formula.atom p) ↔
      (closureSeparoid Γ).Models (Formula.atom p)) := by
  have hcons := conservativity Γ p
  have hsub := (sc0_iff_subsumption Γ p).1.trans (sc0_iff_subsumption Γ p).2
  have hshad := (syntactic_shadow Γ).1
  refine ⟨hcons.trans hsub, ?_⟩
  have := Set.ext_iff.mp hshad p
  simpa only [Set.mem_ofPred_eq] using this

attribute [nolint defsWithUnderscore]
  AtomScheme.exh
  ClosedObj
  Formula.exh
  Formula.grade
  FormulaScheme.exh
  FormulaScheme.grades
  Grade.toNat
  Presentation
  Presentation.IsStratified
  RuleScheme.IsStratified
  RuleScheme.concl
  RuleScheme.conclGrades
  RuleScheme.exh
  RuleScheme.name
  RuleScheme.premises
  RuleScheme.sideConds
  SC0
  SC0Deriv.IsLeaf
  SC0Deriv.IsNormalForm
  SC0Deriv.IsPreSub
  SC0Deriv.height
  SetTerm.exh
  SideCond.constrainedGrades
  SideCond.exh
  acPresentation
  decidableACProvableFinset
  decidableEntailsGeoFinset
  decidableEntailsSepFinset
  instDecidableEqGrade
  instDecidablePredForallDisjointPairBoolIsApartnessValuationOfFintypeOfDecidableEq
  isApartnessValuation

end Papers.arxiv_2606_12676
