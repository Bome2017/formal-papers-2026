module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Dilho Alves, João Carlos Alves
   Barata, "The Contextual Modal Logic of a Wigner's Friend Generalization", arXiv:2603.29028
   (v1), https://arxiv.org/abs/2603.29028v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.NeighborhoodModal.Semantics

/-!
# Multi-Agent Epistemic Kripke Semantics, Introspection, and Trust Axioms

This module formalizes Section III ("Formal Deductions", `ArticleQuantumContextualLogic.tex`,
lines 156–240) and the epistemic univaluation condition **(S)** (Section IV, lines 256–260, Eq. 7)
of Felipe Dilho Alves and João Carlos Alves Barata, *The Contextual Modal Logic of a Wigner's
Friend Generalization* (`arXiv:2603.29028v1`), on top of the canonical multimodal Kripke carriers
`MultiModal.Formula`, `MultiModal.KripkeFrame`, `MultiModal.Formula.KripkeSatisfies`,
`MultiModal.Formula.KripkeValidInModel`, and `MultiModal.Formula.KripkeValidOnFrame` from
`PaperLib.Logic.NeighborhoodModal.Semantics`:

- **Modal duality (Section III, line 160)**: $\Box_i q \leftrightarrow \neg \Diamond_i (\neg q)$
  and $\Diamond_i q \leftrightarrow \neg \Box_i (\neg q)$ (`knows_iff_neg_dia_neg`,
  `dia_iff_neg_knows_neg`).
- **Definition III.1 (Kripke structure, lines 166–180)**: `EpistemicKripkeModel Agent Atom` over a
  nonempty state space $\Sigma$, $\{0, 1\}$-valued atomic interpretation
  $\pi : \Sigma \times \Phi \to \mathrm{Bool}$, and accessibility relations
  $\mathbf{R}_i : \mathrm{SetRel}\,\Sigma\,\Sigma$, with satisfaction $s \Vdash \phi$
  (`EpistemicKripkeModel.Forces`) matching `MultiModal.Formula.KripkeSatisfies` and recursive
  clauses (i) atomic propositions, (ii) Boolean connectives, and (iii) epistemic modality
  $\mathscr{K}_i \phi = \Box_i \phi$.
- **Definition III.2 (Distribution axiom, lines 186–192, Eq. 1)**:
  $s \Vdash (\mathscr{K}_i \phi) \wedge (\mathscr{K}_i [\phi \Rightarrow \psi]) \iff
  s \Vdash \mathscr{K}_i [\phi \wedge (\phi \Rightarrow \psi)] \implies s \Vdash \mathscr{K}_i \psi$
  (`forces_knows_and_knows_imp_iff`, `forces_knows_of_knows_and_imp`, `distribution_axiom`),
  together with epistemic hypothetical syllogism (`forces_knows_imp_trans`).
- **Definition III.3 (Knowledge generalization axiom, lines 196–202, Eq. 2)**:
  $(\Vdash \phi) \implies (\Vdash \mathscr{K}_i \phi)$ (`knowledge_generalization_axiom`).
- **Definition III.4 (Positive introspection axiom, lines 204–214, Eqs. 3–4)**:
  `SatisfiesPositiveIntrospection`, equivalence with the contrapositive form
  $s \Vdash \neg \mathscr{K}_i \mathscr{K}_i \phi \implies s \Vdash \neg \mathscr{K}_i \phi$
  (`satisfiesPositiveIntrospection_iff_contrapositive`), and Kripke frame correspondence with
  transitivity of $\mathbf{R}_i$ (`framePositiveIntrospection_iff_transitive`).
- **Definition III.5 (Negative introspection axiom, lines 216–226, Eqs. 5–6)**:
  `SatisfiesNegativeIntrospection`, equivalence with the contrapositive form
  $s \Vdash \neg \mathscr{K}_i \neg \mathscr{K}_i \phi \implies s \Vdash \mathscr{K}_i \phi$
  (`satisfiesNegativeIntrospection_iff_contrapositive`), and Kripke frame correspondence with
  Euclideanity of $\mathbf{R}_i$ (`frameNegativeIntrospection_iff_euclidean`).
- **Knowledge axiom vs. Trust axiom (Section III, lines 228–240)**:
  veridical knowledge axiom `SatisfiesKnowledgeAxiom` and its consequences (impossibility of
  knowing the negation of a tautology, recovery of knowledge from introspective knowledge, and
  unconditional inter-agent transfer $s \Vdash \mathscr{K}_i \mathscr{K}_j \phi \implies
  s \Vdash \mathscr{K}_i \phi$), the filtered trust relation $i \trusts j$ (`Trusts`), and exact
  Kripke frame correspondence `frameTrusts_iff_rel_subset_comp`
  ($\mathbf{R}_i \subseteq \mathbf{R}_i \circ \mathbf{R}_j$).
- **Condition (S) (Epistemic univaluation, Section IV, lines 256–260, Eq. 7)**:
  `SatisfiesUnivaluation`, derivation of a global contradiction
  $(s \Vdash \mathscr{K}_A \phi) \wedge \neg (s \Vdash \mathscr{K}_A \phi)$ from a local
  contradiction $s \Vdash \mathscr{K}_A (\phi \wedge \neg \phi)$, and exact Kripke frame
  correspondence with seriality of $\mathbf{R}_A$ (`frameUnivaluation_iff_serial`).
-/

public section

namespace Papers.arxiv_2603_29028

open MultiModal

universe u v w

/-! ### Epistemic Modality Notation and Modal Duality (Section III, lines 160–164) -/

/-- Epistemic necessity operator $\mathscr{K}_i \phi$ ("it is epistemically necessary that $\phi$"
or "agent $i$ knows $\phi$", Section III, line 162), realized on the canonical multimodal formula
carrier `MultiModal.Formula Agent Atom` as `Formula.box i φ`. -/
abbrev knows {Agent : Type u} {Atom : Type v} (i : Agent)
    (φ : Formula Agent Atom) : Formula Agent Atom :=
  Formula.box i φ

/-- Modal duality $\mathscr{K}_i q \leftrightarrow \neg \Diamond_i (\neg q)$ ($\Box q =
\neg \lozenge (\neg q)$, Section III, line 160) in Kripke semantics. -/
theorem knows_iff_neg_dia_neg {Agent : Type u} {Atom : Type v} {W : Type w}
    (R : Agent → SetRel W W) (V : Atom → Set W) (s : W) (i : Agent) (q : Formula Agent Atom) :
    (knows i q).KripkeSatisfies R V s ↔
      ((Formula.dia i q.neg).neg).KripkeSatisfies R V s := by
  simp [knows]

/-- Modal duality $\Diamond_i q \leftrightarrow \neg \mathscr{K}_i (\neg q)$ ($\lozenge q =
\neg \Box (\neg q)$, Section III, line 160) in Kripke semantics. -/
theorem dia_iff_neg_knows_neg {Agent : Type u} {Atom : Type v} {W : Type w}
    (R : Agent → SetRel W W) (V : Atom → Set W) (s : W) (i : Agent) (q : Formula Agent Atom) :
    (Formula.dia i q).KripkeSatisfies R V s ↔
      ((knows i q.neg).neg).KripkeSatisfies R V s := by
  simp [knows, Formula.dia_def]

/-! ### Definition III.1: Multi-Agent Epistemic Kripke Structure (lines 166–180) -/

/-- **Definition III.1 (Kripke structure)** (`ArticleQuantumContextualLogic.tex`, lines 166–180):
A Kripke structure $M = (\Sigma, \pi, (\mathbf{R}_i)_{i \in \mathrm{Agent}})$ for agents indexed by
`Agent` over a set of atomic propositions `Atom` ($\Phi$), consisting of a nonempty set of states
`State` ($\Sigma$), a $\{0, 1\}$-valued atomic truth interpretation
$\pi : \Sigma \times \Phi \to \mathrm{Bool}$, and a binary accessibility relation
$\mathbf{R}_i \subseteq \Sigma \times \Sigma$ for each agent $i$. -/
structure EpistemicKripkeModel (Agent : Type u) (Atom : Type v) : Type (max u v (w + 1)) where
  /-- Nonempty set of states $\Sigma$. -/
  State : Type w
  /-- Witness that the state space $\Sigma$ is nonempty. -/
  [nonempty : Nonempty State]
  /-- Binary interpretation $\pi : \Sigma \times \Phi \to \{0, 1\}$ assigning a truth value to each
  atomic proposition $p \in \Phi$ in state $s \in \Sigma$. -/
  interp : State → Atom → Bool
  /-- Binary accessibility relation $\mathbf{R}_i$ on $\Sigma$ according to agent $i$. -/
  rel : Agent → SetRel State State

attribute [local instance] EpistemicKripkeModel.nonempty

namespace EpistemicKripkeModel

variable {Agent : Type u} {Atom : Type v}

/-- Underlying bundled `MultiModal.KripkeFrame` of an `EpistemicKripkeModel`. -/
def toKripkeFrame (M : EpistemicKripkeModel.{u, v, w} Agent Atom) :
    KripkeFrame.{u, w} Agent where
  World := M.State
  nonempty := M.nonempty
  rel := M.rel

/-- Canonical set-valued atomic valuation $V_\pi(p) = \{s \in \Sigma \mid \pi(s, p) = 1\}$
associated with the $\{0, 1\}$-valued interpretation $\pi$. -/
@[expose]
def valuation (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (p : Atom) : Set M.State :=
  {s : M.State | M.interp s p = true}

@[simp]
theorem mem_valuation_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (p : Atom) : s ∈ M.valuation p ↔ M.interp s p = true := Iff.rfl

/-- Evaluation relation $s \Vdash \phi$ (`Definition III.1`, lines 169–179), defined via the
canonical Kripke satisfaction predicate `MultiModal.Formula.KripkeSatisfies M.rel M.valuation s φ`.
-/
@[expose]
def Forces (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ : Formula Agent Atom) : Prop :=
  φ.KripkeSatisfies M.rel M.valuation s

theorem forces_iff_kripkeSatisfies (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ : Formula Agent Atom) :
    M.Forces s φ ↔ φ.KripkeSatisfies M.rel M.valuation s := Iff.rfl

/-- **Definition III.1(i) (Atomic propositions, line 173)**:
for an atomic proposition $p \in \Phi$, $s \Vdash p \iff \pi(s, p) = 1$. -/
@[simp]
theorem forces_var (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State) (p : Atom) :
    M.Forces s (.var p) ↔ M.interp s p = true := Iff.rfl

/-- Falsum $\bot$ is never satisfied. -/
@[simp]
theorem forces_bot (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State) :
    M.Forces s .bot ↔ False := Iff.rfl

/-- Verum $\top$ is always satisfied. -/
@[simp]
theorem forces_top (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State) :
    M.Forces s .top ↔ True := by
  simp [Forces]

/-- **Definition III.1(ii) (Boolean negation, line 175)**:
$s \Vdash \neg \phi \iff s \not\Vdash \phi$. -/
@[simp]
theorem forces_neg (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ : Formula Agent Atom) :
    M.Forces s φ.neg ↔ ¬ M.Forces s φ := Iff.rfl

/-- **Definition III.1(ii) (Boolean conjunction, line 176)**:
$s \Vdash \phi_1 \wedge \phi_2 \iff (s \Vdash \phi_1) \wedge (s \Vdash \phi_2)$. -/
@[simp]
theorem forces_and (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ₁ φ₂ : Formula Agent Atom) :
    M.Forces s (φ₁.and φ₂) ↔ M.Forces s φ₁ ∧ M.Forces s φ₂ := Iff.rfl

/-- Derived Boolean disjunction: $s \Vdash \phi_1 \vee \phi_2 \iff (s \Vdash \phi_1) \vee
(s \Vdash \phi_2)$. -/
@[simp]
theorem forces_or (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ₁ φ₂ : Formula Agent Atom) :
    M.Forces s (φ₁.or φ₂) ↔ M.Forces s φ₁ ∨ M.Forces s φ₂ := by
  simp [Forces]

/-- Derived material implication: $s \Vdash (\phi \Rightarrow \psi) \iff (s \Vdash \phi \to
s \Vdash \psi)$. -/
@[simp]
theorem forces_imp (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ ψ : Formula Agent Atom) :
    M.Forces s (φ.imp ψ) ↔ (M.Forces s φ → M.Forces s ψ) := by
  simp [Forces]

/-- Derived material biconditional: $s \Vdash (\phi \Leftrightarrow \psi) \iff
(s \Vdash \phi \leftrightarrow s \Vdash \psi)$. -/
@[simp]
theorem forces_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (φ ψ : Formula Agent Atom) :
    M.Forces s (φ.iff ψ) ↔ (M.Forces s φ ↔ M.Forces s ψ) := by
  simp [Forces]

/-- **Definition III.1(iii) (Epistemic modality, line 178)**:
$s \Vdash \mathscr{K}_i \phi \iff \forall t \in \Sigma, (s, t) \in \mathbf{R}_i \Rightarrow
t \Vdash \phi$. -/
@[simp]
theorem forces_knows (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State) (i : Agent)
    (φ : Formula Agent Atom) :
    M.Forces s (knows i φ) ↔ ∀ t : M.State, (s, t) ∈ M.rel i → M.Forces t φ := Iff.rfl

theorem forces_box (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State) (i : Agent)
    (φ : Formula Agent Atom) :
    M.Forces s (.box i φ) ↔ ∀ t : M.State, (s, t) ∈ M.rel i → M.Forces t φ := Iff.rfl

/-- Empty-state global validity notation $\Vdash \phi$ (Section III, line 201), meaning that $\phi$
is true in all states $s \in \Sigma$ (`MultiModal.Formula.KripkeValidInModel`). -/
@[expose]
def Valid (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (φ : Formula Agent Atom) : Prop :=
  φ.KripkeValidInModel M.rel M.valuation

@[simp]
theorem valid_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (φ : Formula Agent Atom) :
    M.Valid φ ↔ ∀ s : M.State, M.Forces s φ := Iff.rfl

/-! ### Definition III.2: Distribution Axiom (lines 186–192, Eq. 1) -/

/-- First equivalence of **Definition III.2 (Distribution axiom, Eq. 1, line 189)**:
$s \Vdash (\mathscr{K}_i \phi) \wedge (\mathscr{K}_i [\phi \Rightarrow \psi]) \iff
s \Vdash \mathscr{K}_i [\phi \wedge (\phi \Rightarrow \psi)]$, and more generally
$\mathscr{K}_i$ distributes over conjunction. -/
theorem forces_knows_and_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (i : Agent) (φ ψ : Formula Agent Atom) :
    M.Forces s ((knows i φ).and (knows i ψ)) ↔ M.Forces s (knows i (φ.and ψ)) := by
  simp only [forces_and, forces_knows]
  exact ⟨fun ⟨h₁, h₂⟩ t hst ↦ ⟨h₁ t hst, h₂ t hst⟩,
    fun h ↦ ⟨fun t hst ↦ (h t hst).1, fun t hst ↦ (h t hst).2⟩⟩

/-- Exact equivalence in Eq. (1) of **Definition III.2** (`\label{distr}`, line 189):
$s \Vdash (\mathscr{K}_i \phi) \wedge (\mathscr{K}_i [\phi \Rightarrow \psi]) \iff
s \Vdash \mathscr{K}_i [\phi \wedge (\phi \Rightarrow \psi)]$. -/
theorem forces_knows_and_knows_imp_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    (s : M.State) (i : Agent) (φ ψ : Formula Agent Atom) :
    M.Forces s ((knows i φ).and (knows i (φ.imp ψ))) ↔
      M.Forces s (knows i (φ.and (φ.imp ψ))) :=
  M.forces_knows_and_iff s i φ (φ.imp ψ)

/-- Second implication in Eq. (1) of **Definition III.2** (`\label{distr}`, line 189):
$s \Vdash \mathscr{K}_i [\phi \wedge (\phi \Rightarrow \psi)] \implies
s \Vdash \mathscr{K}_i \psi$. -/
theorem forces_knows_of_knows_and_imp (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    (s : M.State) (i : Agent) (φ ψ : Formula Agent Atom)
    (h : M.Forces s (knows i (φ.and (φ.imp ψ)))) :
    M.Forces s (knows i ψ) := by
  rw [forces_knows] at h ⊢
  intro t hst
  have ht := h t hst
  rw [forces_and, forces_imp] at ht
  exact ht.2 ht.1

/-- **Definition III.2 (Distribution axiom, lines 186–192, Eq. 1)**:
if agent $i$ knows $\phi$ and knows $\phi \Rightarrow \psi$, then agent $i$ knows $\psi$:
$s \Vdash (\mathscr{K}_i \phi) \wedge (\mathscr{K}_i [\phi \Rightarrow \psi]) \implies
s \Vdash \mathscr{K}_i \psi$. -/
theorem distribution_axiom (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (i : Agent) (φ ψ : Formula Agent Atom)
    (h : M.Forces s ((knows i φ).and (knows i (φ.imp ψ)))) :
    M.Forces s (knows i ψ) :=
  M.forces_knows_of_knows_and_imp s i φ ψ ((M.forces_knows_and_knows_imp_iff s i φ ψ).mp h)

/-- Epistemic monotonicity: if $\phi \Rightarrow \psi$ holds at every $\mathbf{R}_i$-accessible
state from $s$, then $s \Vdash \mathscr{K}_i \phi \implies s \Vdash \mathscr{K}_i \psi$. -/
theorem forces_knows_mono (M : EpistemicKripkeModel.{u, v, w} Agent Atom) {s : M.State}
    {i : Agent} {φ ψ : Formula Agent Atom}
    (himp : ∀ t : M.State, (s, t) ∈ M.rel i → M.Forces t φ → M.Forces t ψ)
    (hφ : M.Forces s (knows i φ)) : M.Forces s (knows i ψ) :=
  fun t hst ↦ himp t hst (hφ t hst)

/-- Epistemic hypothetical syllogism under $\mathscr{K}_i$ (used in Section IV, lines 348–351 and
356–359): $s \Vdash \mathscr{K}_i [(\phi \Rightarrow \chi) \wedge (\chi \Rightarrow \psi)] \implies
s \Vdash \mathscr{K}_i (\phi \Rightarrow \psi)$. -/
theorem forces_knows_imp_trans (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (s : M.State)
    (i : Agent) (φ χ ψ : Formula Agent Atom)
    (h : M.Forces s (knows i ((φ.imp χ).and (χ.imp ψ)))) :
    M.Forces s (knows i (φ.imp ψ)) := by
  rw [forces_knows] at h ⊢
  intro t hst
  have ht := h t hst
  rw [forces_and, forces_imp, forces_imp] at ht
  rw [forces_imp]
  exact fun hφ ↦ ht.2 (ht.1 hφ)

/-! ### Definition III.3: Knowledge Generalization Axiom (lines 196–202, Eq. 2) -/

/-- **Definition III.3 (Knowledge generalization axiom, lines 196–202, Eq. 2)**:
$(\Vdash \phi) \implies (\Vdash \mathscr{K}_i \phi)$ for every agent $i$. -/
theorem knowledge_generalization_axiom (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    {φ : Formula Agent Atom} (hφ : M.Valid φ) (i : Agent) :
    M.Valid (knows i φ) :=
  fun _ t _ ↦ hφ t

/-! ### Definition III.4: Positive Introspection Axiom (lines 204–214, Eqs. 3–4) -/

/-- **Definition III.4 (Positive introspection axiom, lines 204–208, Eq. 3)**:
agent $i$ satisfies positive introspection in $M$ if for all $s \in \Sigma$ and $\phi \in \Phi$,
$s \Vdash \mathscr{K}_i \phi \implies s \Vdash \mathscr{K}_i \mathscr{K}_i \phi$. -/
@[expose]
def SatisfiesPositiveIntrospection (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    (i : Agent) : Prop :=
  ∀ (s : M.State) (φ : Formula Agent Atom),
    M.Forces s (knows i φ) → M.Forces s (knows i (knows i φ))

@[simp]
theorem satisfiesPositiveIntrospection_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    (i : Agent) :
    M.SatisfiesPositiveIntrospection i ↔
      ∀ (s : M.State) (φ : Formula Agent Atom),
        M.Forces s (knows i φ) → M.Forces s (knows i (knows i φ)) := Iff.rfl

/-- Contrapositive form of **Definition III.4 (Eq. 4, lines 210–213)**:
$s \Vdash \neg \mathscr{K}_i \mathscr{K}_i \phi \implies s \Vdash \neg \mathscr{K}_i \phi$ is
logically equivalent to Eq. (3) ($s \Vdash \mathscr{K}_i \phi \implies
s \Vdash \mathscr{K}_i \mathscr{K}_i \phi$). -/
theorem satisfiesPositiveIntrospection_iff_contrapositive
    (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (i : Agent) :
    M.SatisfiesPositiveIntrospection i ↔
      ∀ (s : M.State) (φ : Formula Agent Atom),
        M.Forces s (knows i (knows i φ)).neg → M.Forces s (knows i φ).neg := by
  simp only [SatisfiesPositiveIntrospection, forces_neg]
  exact ⟨fun h s φ hn hφ ↦ hn (h s φ hφ),
    fun h s φ hφ ↦ Classical.byContradiction fun hn ↦ h s φ hn hφ⟩

/-- Every model whose accessibility relation $\mathbf{R}_i$ is transitive
($\mathbf{R}_i \circ \mathbf{R}_i \subseteq \mathbf{R}_i$) satisfies the positive introspection
axiom (Definition III.4). -/
theorem satisfiesPositiveIntrospection_of_transitive
    (M : EpistemicKripkeModel.{u, v, w} Agent Atom) {i : Agent}
    (hR : (M.rel i).comp (M.rel i) ⊆ M.rel i) :
    M.SatisfiesPositiveIntrospection i :=
  fun _ _ hφ t hst u htu ↦ hφ u (hR ⟨t, hst, htu⟩)

/-! ### Definition III.5: Negative Introspection Axiom (lines 216–226, Eqs. 5–6) -/

/-- **Definition III.5 (Negative introspection axiom, lines 216–220, Eq. 5)**:
agent $i$ satisfies negative introspection in $M$ if for all $s \in \Sigma$ and $\phi \in \Phi$,
$s \Vdash \neg \mathscr{K}_i \phi \implies s \Vdash \mathscr{K}_i \neg \mathscr{K}_i \phi$. -/
@[expose]
def SatisfiesNegativeIntrospection (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    (i : Agent) : Prop :=
  ∀ (s : M.State) (φ : Formula Agent Atom),
    M.Forces s (knows i φ).neg → M.Forces s (knows i (knows i φ).neg)

@[simp]
theorem satisfiesNegativeIntrospection_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    (i : Agent) :
    M.SatisfiesNegativeIntrospection i ↔
      ∀ (s : M.State) (φ : Formula Agent Atom),
        M.Forces s (knows i φ).neg → M.Forces s (knows i (knows i φ).neg) := Iff.rfl

/-- Contrapositive form of **Definition III.5 (Eq. 6, lines 222–225)**:
$s \Vdash \neg \mathscr{K}_i \neg \mathscr{K}_i \phi \implies s \Vdash \mathscr{K}_i \phi$ is
logically equivalent to Eq. (5) ($s \Vdash \neg \mathscr{K}_i \phi \implies
s \Vdash \mathscr{K}_i \neg \mathscr{K}_i \phi$). -/
theorem satisfiesNegativeIntrospection_iff_contrapositive
    (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (i : Agent) :
    M.SatisfiesNegativeIntrospection i ↔
      ∀ (s : M.State) (φ : Formula Agent Atom),
        M.Forces s (knows i (knows i φ).neg).neg → M.Forces s (knows i φ) := by
  refine ⟨fun h s φ hn ↦ ?_, fun h s φ hnot ↦ ?_⟩
  · rw [forces_neg] at hn
    exact Classical.byContradiction fun hφ ↦ hn (h s φ hφ)
  · exact Classical.byContradiction fun hn ↦ hnot (h s φ hn)

/-- Every model whose accessibility relation $\mathbf{R}_i$ is Euclidean
($\forall s t u, (s, t) \in \mathbf{R}_i \to (s, u) \in \mathbf{R}_i \to (t, u) \in \mathbf{R}_i$)
satisfies the negative introspection axiom (Definition III.5). -/
theorem satisfiesNegativeIntrospection_of_euclidean
    (M : EpistemicKripkeModel.{u, v, w} Agent Atom) {i : Agent}
    (hR : ∀ s t u : M.State, (s, t) ∈ M.rel i → (s, u) ∈ M.rel i → (t, u) ∈ M.rel i) :
    M.SatisfiesNegativeIntrospection i := by
  intro s φ hnot t hst hkt
  apply hnot
  intro u hsu
  exact hkt u (hR s t u hst hsu)

/-! ### Classical Knowledge Axiom vs. Trust Axiom (Section III, lines 228–240) -/

/-- The classical fifth epistemic axiom (veridicality / knowledge axiom, Section III, line 228):
$s \Vdash \mathscr{K}_i \phi \implies s \Vdash \phi$ for all $s \in \Sigma$ and $\phi \in \Phi$. -/
@[expose]
def SatisfiesKnowledgeAxiom (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (i : Agent) : Prop :=
  ∀ (s : M.State) (φ : Formula Agent Atom), M.Forces s (knows i φ) → M.Forces s φ

@[simp]
theorem satisfiesKnowledgeAxiom_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (i : Agent) :
    M.SatisfiesKnowledgeAxiom i ↔
      ∀ (s : M.State) (φ : Formula Agent Atom), M.Forces s (knows i φ) → M.Forces s φ := Iff.rfl

/-- Reflexivity of $\mathbf{R}_i$ implies the classical knowledge axiom. -/
theorem satisfiesKnowledgeAxiom_of_refl (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    {i : Agent} (hR : ∀ s : M.State, (s, s) ∈ M.rel i) :
    M.SatisfiesKnowledgeAxiom i :=
  fun s _ hφ ↦ hφ s (hR s)

/-- Under the classical knowledge axiom (Section III, line 230), if a proposition $\phi$ is valid
independently of state ($\Vdash \phi$), no agent $i$ can know its negation $\neg \phi$ at any state
$s \in \Sigma$. -/
theorem not_forces_knows_neg_of_valid (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    {i : Agent} (hK : M.SatisfiesKnowledgeAxiom i) {φ : Formula Agent Atom} (hφ : M.Valid φ)
    (s : M.State) : ¬ M.Forces s (knows i φ.neg) :=
  fun h ↦ hK s φ.neg h (hφ s)

/-- Under the classical knowledge axiom (Section III, line 230), introspective knowledge
$s \Vdash \mathscr{K}_i \mathscr{K}_i \phi$ recovers $s \Vdash \mathscr{K}_i \phi$. -/
theorem forces_knows_of_knows_knows_of_knowledgeAxiom
    (M : EpistemicKripkeModel.{u, v, w} Agent Atom) {i : Agent}
    (hK : M.SatisfiesKnowledgeAxiom i) {s : M.State} {φ : Formula Agent Atom}
    (h : M.Forces s (knows i (knows i φ))) : M.Forces s (knows i φ) :=
  hK s (knows i φ) h

/-- Under the classical knowledge axiom for agent $j$ (Section III, line 230), any agent $i$ who
knows that agent $j$ knows $\phi$ automatically knows $\phi$:
$s \Vdash \mathscr{K}_i \mathscr{K}_j \phi \implies s \Vdash \mathscr{K}_i \phi$. -/
theorem forces_knows_of_knows_other_of_knowledgeAxiom
    (M : EpistemicKripkeModel.{u, v, w} Agent Atom) {i j : Agent}
    (hKj : M.SatisfiesKnowledgeAxiom j) {s : M.State} {φ : Formula Agent Atom}
    (h : M.Forces s (knows i (knows j φ))) : M.Forces s (knows i φ) :=
  fun t hst ↦ hKj t φ (h t hst)

/-- **Trust / Amenable Information Axiom** ($i \trusts j$, Section III, lines 236–238):
agent $i$ trusts agent $j$ in Kripke structure $M$ if for all states $s \in \Sigma$ and all
formulas $\phi$, $s \Vdash \mathscr{K}_i \mathscr{K}_j \phi \implies s \Vdash \mathscr{K}_i \phi$.
-/
@[expose]
def Trusts (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (i j : Agent) : Prop :=
  ∀ (s : M.State) (φ : Formula Agent Atom),
    M.Forces s (knows i (knows j φ)) → M.Forces s (knows i φ)

@[simp]
theorem trusts_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (i j : Agent) :
    M.Trusts i j ↔
      ∀ (s : M.State) (φ : Formula Agent Atom),
        M.Forces s (knows i (knows j φ)) → M.Forces s (knows i φ) := Iff.rfl

/-- Applying the trust relation $i \trusts j$ inside a nested outer modality $\mathscr{K}_k$:
if $i \trusts j$, then $s \Vdash \mathscr{K}_k \mathscr{K}_i \mathscr{K}_j \phi \implies
s \Vdash \mathscr{K}_k \mathscr{K}_i \phi$. -/
theorem Trusts.forces_knows_comp (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    {i j : Agent} (hij : M.Trusts i j) (k : Agent) {s : M.State} {φ : Formula Agent Atom}
    (h : M.Forces s (knows k (knows i (knows j φ)))) :
    M.Forces s (knows k (knows i φ)) :=
  fun t hst ↦ hij t φ (h t hst)

/-- Applying the trust relation $i \trusts j$ inside two outer modalities $\mathscr{K}_l
\mathscr{K}_k$ (as used in Section IV, lines 344–347):
if $i \trusts j$, then
$s \Vdash \mathscr{K}_l \mathscr{K}_k \mathscr{K}_i \mathscr{K}_j \phi \implies
s \Vdash \mathscr{K}_l \mathscr{K}_k \mathscr{K}_i \phi$. -/
theorem Trusts.forces_knows_comp₂ (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    {i j : Agent} (hij : M.Trusts i j) (l k : Agent) {s : M.State} {φ : Formula Agent Atom}
    (h : M.Forces s (knows l (knows k (knows i (knows j φ))))) :
    M.Forces s (knows l (knows k (knows i φ))) :=
  fun t hst u htu ↦ hij u φ (h t hst u htu)

/-- If $\mathbf{R}_i \subseteq \mathbf{R}_i \circ \mathbf{R}_j$, then $i \trusts j$ holds in $M$. -/
theorem trusts_of_rel_subset_comp (M : EpistemicKripkeModel.{u, v, w} Agent Atom) {i j : Agent}
    (hR : M.rel i ⊆ (M.rel i).comp (M.rel j)) : M.Trusts i j := by
  intro s φ h u hsu
  obtain ⟨t, hst, htu⟩ := hR hsu
  exact h t hst u htu

/-! ### Condition (S): Epistemic Univaluation of Measurement Results (lines 256–260, Eq. 7) -/

/-- **Condition (S) (Univaluation of measurement results)** (`ArticleQuantumContextualLogic.tex`,
Section IV, lines 256–260, Eq. 7): agent $A$ satisfies epistemic univaluation in $M$ if local
knowledge of a contradictory outcome pair $\mathscr{K}_A [\phi \wedge \neg \phi]$ entails the
global contradiction $(\mathscr{K}_A \phi) \wedge (\neg \mathscr{K}_A \phi)$ at state $s$. -/
@[expose]
def SatisfiesUnivaluation (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (A : Agent) : Prop :=
  ∀ (s : M.State) (φ : Formula Agent Atom),
    M.Forces s (knows A (φ.and φ.neg)) →
      M.Forces s (knows A φ) ∧ ¬ M.Forces s (knows A φ)

@[simp]
theorem satisfiesUnivaluation_iff (M : EpistemicKripkeModel.{u, v, w} Agent Atom) (A : Agent) :
    M.SatisfiesUnivaluation A ↔
      ∀ (s : M.State) (φ : Formula Agent Atom),
        M.Forces s (knows A (φ.and φ.neg)) →
          M.Forces s (knows A φ) ∧ ¬ M.Forces s (knows A φ) := Iff.rfl

/-- If $M$ satisfies condition **(S)** for agent $A$, then no state $s \in \Sigma$ can satisfy
$s \Vdash \mathscr{K}_A (\phi \wedge \neg \phi)$ (nor $s \Vdash \mathscr{K}_A (\neg \phi \wedge
\phi)$). -/
theorem SatisfiesUnivaluation.not_forces_knows_and_neg
    {M : EpistemicKripkeModel.{u, v, w} Agent Atom} {A : Agent}
    (hS : M.SatisfiesUnivaluation A) (s : M.State) (φ : Formula Agent Atom)
    (h : M.Forces s (knows A (φ.and φ.neg))) : False := by
  have hc := hS s φ h
  exact hc.2 hc.1

/-- Symmetric form of **Condition (S)** matching Eq. (32)–(33) (lines 396–401) where the local
contradiction is written $\mathscr{K}_A [(\neg \phi) \wedge \phi]$ (with $\phi$ representing
$P_\chi L_2 = 0$ and $\neg \phi$ representing $P_\chi L_2 \neq 0$). -/
theorem SatisfiesUnivaluation.global_contradiction_of_neg_and
    {M : EpistemicKripkeModel.{u, v, w} Agent Atom} {A : Agent}
    (hS : M.SatisfiesUnivaluation A) (s : M.State) (φ : Formula Agent Atom)
    (h : M.Forces s (knows A (φ.neg.and φ))) :
    M.Forces s (knows A φ) ∧ ¬ M.Forces s (knows A φ) := by
  refine hS s φ fun t hst ↦ ?_
  have ht := h t hst
  exact ⟨ht.2, ht.1⟩

/-- Every model whose accessibility relation $\mathbf{R}_A$ is serial
($\forall s \in \Sigma, \exists t \in \Sigma, (s, t) \in \mathbf{R}_A$) satisfies condition **(S)**.
-/
theorem satisfiesUnivaluation_of_serial (M : EpistemicKripkeModel.{u, v, w} Agent Atom)
    {A : Agent} (hser : ∀ s : M.State, ∃ t : M.State, (s, t) ∈ M.rel A) :
    M.SatisfiesUnivaluation A := by
  intro s φ h
  obtain ⟨t, hst⟩ := hser s
  have ht := h t hst
  exact False.elim (ht.2 ht.1)

end EpistemicKripkeModel

/-! ### Exact Kripke Frame Correspondences for Introspection, Trust, and Univaluation -/

section FrameCorrespondence

variable {Agent : Type u} {Atom : Type v} {W : Type w}

/-- Frame-level positive introspection (Definition III.4) holds on `R : Agent → SetRel W W` iff
$\mathbf{R}_i$ is transitive ($\mathbf{R}_i \circ \mathbf{R}_i \subseteq \mathbf{R}_i$). -/
theorem framePositiveIntrospection_iff_transitive {R : Agent → SetRel W W} {i : Agent}
    (p : Atom) :
    ((knows i (.var p)).imp (knows i (knows i (.var p)))).KripkeValidOnFrame R ↔
      (R i).comp (R i) ⊆ R i :=
  Formula.kripkeValidOnFrame_axiomFour_iff p

/-- Frame-level negative introspection (Definition III.5) holds on `R : Agent → SetRel W W` iff
$\mathbf{R}_i$ is Euclidean ($\forall s t u, (s, t) \in \mathbf{R}_i \to (s, u) \in \mathbf{R}_i \to
(t, u) \in \mathbf{R}_i$). -/
theorem frameNegativeIntrospection_iff_euclidean {R : Agent → SetRel W W} {i : Agent}
    (p : Atom) :
    (((knows i (.var p)).neg).imp (knows i (knows i (.var p)).neg)).KripkeValidOnFrame R ↔
      ∀ s t u : W, (s, t) ∈ R i → (s, u) ∈ R i → (t, u) ∈ R i := by
  refine ⟨fun h s t u hst hsu ↦ ?_, fun h V s ↦ ?_⟩
  · let V : Atom → Set W := fun _ ↦ {z : W | (t, z) ∈ R i}
    have hs := h V s
    simp only [knows, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_box, Formula.kripkeSatisfies_var] at hs
    by_contra hnot
    have h1 : ¬ ∀ z : W, (s, z) ∈ R i → z ∈ V p := fun hall ↦ hnot (hall u hsu)
    exact hs h1 t hst fun z htz ↦ htz
  · simp only [knows, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_neg,
      Formula.kripkeSatisfies_box]
    intro hnot t hst hkt
    exact hnot fun u hsu ↦ hkt u (h s t u hst hsu)

/-- Frame-level trust $i \trusts j$ ($\mathscr{K}_i \mathscr{K}_j p \Rightarrow \mathscr{K}_i p$,
Section III, lines 236–238) holds on `R : Agent → SetRel W W` iff
$\mathbf{R}_i \subseteq \mathbf{R}_i \circ \mathbf{R}_j$. -/
theorem frameTrusts_iff_rel_subset_comp {R : Agent → SetRel W W} {i j : Agent} (p : Atom) :
    ((knows i (knows j (.var p))).imp (knows i (.var p))).KripkeValidOnFrame R ↔
      R i ⊆ (R i).comp (R j) := by
  refine ⟨fun h ⟨s, u⟩ hsu ↦ ?_, fun h V s ↦ ?_⟩
  · let V : Atom → Set W := fun _ ↦ {z : W | (s, z) ∈ (R i).comp (R j)}
    have hs := h V s
    simp only [knows, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_box,
      Formula.kripkeSatisfies_var] at hs
    exact hs (fun t hst z htz ↦ ⟨t, hst, htz⟩) u hsu
  · simp only [knows, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_box]
    intro hkk u hsu
    obtain ⟨t, hst, htu⟩ := h hsu
    exact hkk t hst u htu

/-- Frame-level epistemic univaluation **Condition (S)** (Section IV, lines 256–260) holds on
`R : Agent → SetRel W W` iff $\mathbf{R}_A$ is serial
($\forall s \in W, \exists t \in W, (s, t) \in \mathbf{R}_A$). -/
theorem frameUnivaluation_iff_serial {R : Agent → SetRel W W} {A : Agent} (p : Atom) :
    ((knows A ((Formula.var p).and (Formula.var p).neg)).imp
      ((knows A (.var p)).and (knows A (.var p)).neg)).KripkeValidOnFrame R ↔
      ∀ s : W, ∃ t : W, (s, t) ∈ R A := by
  refine ⟨fun h s ↦ ?_, fun h V s ↦ ?_⟩
  · by_contra hno
    have hs := h (fun _ ↦ ∅) s
    simp only [knows, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_box] at hs
    have hvac : ∀ t : W, (s, t) ∈ R A →
        (Formula.var p : Formula Agent Atom).KripkeSatisfies R (fun _ ↦ ∅) t ∧
          ¬ (Formula.var p : Formula Agent Atom).KripkeSatisfies R (fun _ ↦ ∅) t :=
      fun t hst ↦ False.elim (hno ⟨t, hst⟩)
    have hc := hs hvac
    exact hc.2 hc.1
  · simp only [knows, Formula.kripkeSatisfies_imp, Formula.kripkeSatisfies_and,
      Formula.kripkeSatisfies_neg, Formula.kripkeSatisfies_box]
    intro hbot
    obtain ⟨t, hst⟩ := h s
    have ht := hbot t hst
    exact False.elim (ht.2 ht.1)

end FrameCorrespondence

end Papers.arxiv_2603_29028
