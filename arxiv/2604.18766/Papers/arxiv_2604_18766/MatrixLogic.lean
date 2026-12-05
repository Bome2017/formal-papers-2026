module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcelo E. Coniglio, Rafael Ongaratto, "A
   taxonomy for controlling (in)consistency", arXiv:2604.18766,
   https://arxiv.org/abs/2604.18766. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Substructures
public import Papers.arxiv_2604_18766.Syntax

/-!
# General Matrix Logics, Submatrix Inclusion, Maximality, and Recovery

This module formalizes the general universal-algebraic matrix-logic results used in Coniglio and
Ongaratto (`arXiv:2604.18766`), built directly on Mathlib's `FirstOrder.Language`,
`FirstOrder.Language.Term`, and `FirstOrder.Language.Substructure`. It also provides the exact
equivalence between `Formula Atom` and terms in `lfiLang : FirstOrder.Language`.

## Main definitions

* `MatrixLogic`, `MatrixLogic.submatrix`, `MatrixEntails`: deterministic logical matrices over an
  arbitrary algebraic signature `L : FirstOrder.Language`.
* `IsSublogic`, `IsProperSublogic`, `substInstances`, `schemaExtension`, `IsMaximalWrt`:
  sublogic inclusion and maximality of one logic with respect to another
  (Definition 2.1 of Coniglio et al. 2019).
* `termVars`, `termVarsOf`: propositional variables occurring in a term or set of terms.
* `lfiLang`, `Formula.toTerm`, `LFIAlgebra`, `LFIAlgebra.eval`: bridge between `Formula Atom`
  and `lfiLang.Term Atom`.

## Main results

* `submatrix_isSublogic` (Lemma `\label{IncMat}`): a submatrix with $D_2 = D_1 \cap A_2$ induces
  a superlogic of the ambient matrix logic.
* `submatrix_isMaximalWrt` (generalizing Lemma `\label{maximalitylemma}` / Theorem 2.4 of
  Coniglio et al. 2019): sufficient condition for a matrix logic to be maximal with respect to a
  submatrix logic.
* `submatrix_recovery` (Theorem `\label{geralzao}`): general semantical recovery theorem via a
  single-variable recovery formula $\circ'(p)$.
-/

public section

namespace Papers.arxiv_2604_18766

open FirstOrder FirstOrder.Language

universe u v w

/-! ### General Logical Matrices over an Arbitrary Algebraic Signature -/

section GeneralMatrix

variable {L : FirstOrder.Language.{u, v}}

/-- A deterministic logical matrix $\langle \mathbf{A}, D \rangle$ over an algebraic signature
`L : FirstOrder.Language`, consisting of an `L`-structure on `A` together with a set of
designated truth values `designated : Set A`. -/
structure MatrixLogic (L : FirstOrder.Language.{u, v}) (A : Type w) [L.Structure A] where
  /-- Set of designated truth values $D \subseteq A$. -/
  designated : Set A

/-- The submatrix $\langle \mathbf{A}_2, D_1 \cap A_2 \rangle$ induced by an `L`-substructure
`S : L.Substructure A`. -/
@[expose]
def MatrixLogic.submatrix {A : Type w} [L.Structure A] (M : MatrixLogic L A)
    (S : L.Substructure A) : MatrixLogic L S where
  designated := ((↑) : S → A) ⁻¹' M.designated

/-- Semantic consequence $\Gamma \vDash_M \psi$ of a logical matrix $M = \langle \mathbf{A}, D
\rangle$ over signature `L`. -/
@[expose]
def MatrixEntails {A : Type w} [L.Structure A] {Atom : Type*} (M : MatrixLogic L A)
    (Γ : Set (L.Term Atom)) (ψ : L.Term Atom) : Prop :=
  ∀ v : Atom → A, (∀ γ ∈ Γ, γ.realize v ∈ M.designated) → ψ.realize v ∈ M.designated

/-- Logic `L₁` is a sublogic of `L₂` if every entailment of `L₁` holds in `L₂`. -/
@[expose]
def IsSublogic {Form : Type*} (L₁ L₂ : Set Form → Form → Prop) : Prop :=
  ∀ Γ ψ, L₁ Γ ψ → L₂ Γ ψ

/-- Logic `L₁` is a proper sublogic of `L₂` if `L₁` is a sublogic of `L₂` and `L₁ ≠ L₂`. -/
@[expose]
def IsProperSublogic {Form : Type*} (L₁ L₂ : Set Form → Form → Prop) : Prop :=
  IsSublogic L₁ L₂ ∧ L₁ ≠ L₂

/-- The set of all substitution instances $\sigma(\alpha)$ of a term $\alpha$ in signature `L`. -/
@[expose]
def termSubstInstances {Atom : Type*} (α : L.Term Atom) : Set (L.Term Atom) :=
  {φ | ∃ σ : Atom → L.Term Atom, φ = α.subst σ}

/-- The schema extension $L_1^+$ obtained by adding all substitution instances of $\alpha$ as
theorem schemas to $L_1$. -/
@[expose]
def termSchemaExtension {Atom : Type*} (L₁ : Set (L.Term Atom) → L.Term Atom → Prop)
    (α : L.Term Atom) : Set (L.Term Atom) → L.Term Atom → Prop :=
  fun Γ β => L₁ (Γ ∪ termSubstInstances α) β

/-- Definition 2.1 (Coniglio et al. 2019): a logic $L_1$ is maximal with respect to $L_2$ if
$L_1$ is a proper sublogic of $L_2$ and adding any $\alpha$ valid in $L_2$ but not in $L_1$ as a
theorem schema yields $L_2$. -/
@[expose]
def IsMaximalWrt {Atom : Type*} (L₁ L₂ : Set (L.Term Atom) → L.Term Atom → Prop) : Prop :=
  IsProperSublogic L₁ L₂ ∧
    ∀ α : L.Term Atom, L₂ ∅ α → ¬ L₁ ∅ α → termSchemaExtension L₁ α = L₂

/-- Helper: realizing a term in a substructure commutes with coercion to the ambient algebra. -/
theorem substructure_coe_realize {A : Type w} [L.Structure A] (S : L.Substructure A)
    {Atom : Type*} (v : Atom → S) (t : L.Term Atom) :
    ((Term.realize (M := S) v t) : A) = Term.realize (fun a => (v a : A)) t := by
  induction t with
  | var p => rfl
  | func f ts ih =>
    simp only [Term.realize_func]
    change Structure.funMap f (fun i => ((Term.realize (M := S) v (ts i)) : A)) =
      Structure.funMap f (fun i => Term.realize (fun a => (v a : A)) (ts i))
    congr 1
    funext i
    exact ih i

/-- Lemma `\label{IncMat}` (Coniglio et al. 2019, Lemma 2.3): if $\mathbf{A}_2$ is a subalgebra
of $\mathbf{A}_1$ and $D_2 = D_1 \cap A_2$, then the matrix logic $L_1 = \langle \mathbf{A}_1,
D_1 \rangle$ is a sublogic of $L_2 = \langle \mathbf{A}_2, D_2 \rangle$. -/
theorem submatrix_isSublogic {A : Type w} [L.Structure A] (M : MatrixLogic L A)
    (S : L.Substructure A) {Atom : Type*} :
    IsSublogic (MatrixEntails (Atom := Atom) M) (MatrixEntails (Atom := Atom) (M.submatrix S)) := by
  intro Γ ψ h1 v hv
  have h1' : ψ.realize (fun a => (v a : A)) ∈ M.designated := by
    apply h1 (fun a => (v a : A))
    intro γ hγ
    rw [← substructure_coe_realize S v γ]
    exact hv γ hγ
  change ((Term.realize (M := S) v ψ) : A) ∈ M.designated
  rw [substructure_coe_realize S v ψ]
  exact h1'

/-- Lemma `\label{maximalitylemma}` (Theorem 2.4 of Coniglio et al. 2019, generalized without
unused finiteness or Boolean-subalgebra hypotheses): if $L_1 = \langle \mathbf{A}_1, D_1 \rangle$
and $L_2 = \langle \mathbf{A}_2, D_2 \rangle$ are distinct matrix logics with $\mathbf{A}_2$ a
subalgebra of $\mathbf{A}_1$, $D_2 = D_1 \cap A_2$, constant single-variable formulas $\top(p),
\bot(p)$ realizing $o, z$, and single-variable formulas sending every $a \in A_1 \setminus A_2$
to every $b \in A_1 \setminus \{z, o, a\}$, then $L_1$ is maximal with respect to $L_2$. -/
theorem submatrix_isMaximalWrt {A : Type w} [L.Structure A] (M : MatrixLogic L A)
    (S : L.Substructure A) {Atom : Type*}
    (hne : MatrixEntails (Atom := Atom) M ≠ MatrixEntails (Atom := Atom) (M.submatrix S))
    (z o : A) (topF botF : L.Term Unit)
    (htop : ∀ v : Unit → A, topF.realize v = o)
    (hbot : ∀ v : Unit → A, botF.realize v = z)
    (hgen : ∀ a : A, a ∉ S → ∀ b : A, b ≠ z → b ≠ o → b ≠ a →
      ∃ f : L.Term Unit, ∀ v : Unit → A, v () = a → f.realize v = b) :
    IsMaximalWrt (MatrixEntails (Atom := Atom) M)
      (MatrixEntails (Atom := Atom) (M.submatrix S)) := by
  classical
  refine ⟨⟨submatrix_isSublogic M S, hne⟩, ?_⟩
  intro α h2 h1
  funext Γ β
  apply propext
  constructor
  · intro hExt v hv
    let v₁ : Atom → A := fun p => (v p : A)
    have hv₁Γ : ∀ γ ∈ Γ, γ.realize v₁ ∈ M.designated := by
      intro γ hγ
      rw [← substructure_coe_realize S v γ]
      exact hv γ hγ
    have hv₁Sub : ∀ φ ∈ termSubstInstances α, φ.realize v₁ ∈ M.designated := by
      rintro φ ⟨σ, rfl⟩
      rw [Term.realize_subst]
      let v₂ : Atom → S := fun p =>
        ⟨(σ p).realize v₁, Term.realize_mem (σ p) v₁ (fun q => (v q).2)⟩
      have hα₂ : Term.realize (M := S) v₂ α ∈ (M.submatrix S).designated :=
        h2 v₂ (fun _ hm => hm.elim)
      change ((Term.realize (M := S) v₂ α) : A) ∈ M.designated at hα₂
      rw [substructure_coe_realize S v₂ α] at hα₂
      exact hα₂
    have hβ₁ : β.realize v₁ ∈ M.designated := by
      apply hExt v₁
      intro γ hγ
      rcases hγ with hγΓ | hγS
      · exact hv₁Γ γ hγΓ
      · exact hv₁Sub γ hγS
    change ((Term.realize (M := S) v β) : A) ∈ M.designated
    rw [substructure_coe_realize S v β]
    exact hβ₁
  · intro hS v hv
    have hvΓ : ∀ γ ∈ Γ, γ.realize v ∈ M.designated := fun γ hγ => hv γ (Or.inl hγ)
    have hvSub : ∀ φ ∈ termSubstInstances α, φ.realize v ∈ M.designated :=
      fun φ hφ => hv φ (Or.inr hφ)
    have hmemS : ∀ q : Atom, v q ∈ S := by
      intro q
      by_contra hq
      have hex : ∃ w : Atom → A, α.realize w ∉ M.designated := by
        by_contra hall
        push Not at hall
        exact h1 (fun w _ => hall w)
      rcases hex with ⟨w, hw⟩
      let σ : Atom → L.Term Atom := fun r =>
        if ho : w r = o then topF.subst (fun _ => .var q)
        else if hz : w r = z then botF.subst (fun _ => .var q)
        else if hvq : w r = v q then .var q
        else (Classical.choose (hgen (v q) hq (w r) hz ho hvq)).subst (fun _ => .var q)
      have hσ : ∀ r : Atom, (σ r).realize v = w r := by
        intro r
        dsimp only [σ]
        split_ifs with ho hz hvq
        · rw [Term.realize_subst, htop, ho]
        · rw [Term.realize_subst, hbot, hz]
        · rw [Term.realize_var, hvq]
        · rw [Term.realize_subst]
          exact Classical.choose_spec (hgen (v q) hq (w r) hz ho hvq) _ rfl
      have hsub : (α.subst σ).realize v = α.realize w := by
        rw [Term.realize_subst]
        congr 1
        funext r
        exact hσ r
      have hmemD : (α.subst σ).realize v ∈ M.designated := hvSub (α.subst σ) ⟨σ, rfl⟩
      rw [hsub] at hmemD
      exact hw hmemD
    let v₂ : Atom → S := fun q => ⟨v q, hmemS q⟩
    have hv₂Γ : ∀ γ ∈ Γ, Term.realize (M := S) v₂ γ ∈ (M.submatrix S).designated := by
      intro γ hγ
      change ((Term.realize (M := S) v₂ γ) : A) ∈ M.designated
      rw [substructure_coe_realize S v₂ γ]
      exact hvΓ γ hγ
    have hβ₂ : Term.realize (M := S) v₂ β ∈ (M.submatrix S).designated := hS v₂ hv₂Γ
    change ((Term.realize (M := S) v₂ β) : A) ∈ M.designated at hβ₂
    rw [substructure_coe_realize S v₂ β] at hβ₂
    exact hβ₂

/-- Set of variables occurring in a first-order term `t : L.Term Atom`. -/
@[expose]
def termVars {Atom : Type*} : L.Term Atom → Set Atom
  | .var p => {p}
  | .func _ ts => ⋃ i, termVars (ts i)

/-- Set of variables occurring in a set of terms `Γ : Set (L.Term Atom)`. -/
@[expose]
def termVarsOf {Atom : Type*} (Γ : Set (L.Term Atom)) : Set Atom :=
  ⋃ t ∈ Γ, termVars t

/-- Membership characterization for `termVarsOf`. -/
theorem mem_termVarsOf_iff {Atom : Type*} {Γ : Set (L.Term Atom)} {p : Atom} :
    p ∈ termVarsOf Γ ↔ ∃ t ∈ Γ, p ∈ termVars t := by
  simp [termVarsOf]

/-- Realization of a term depends only on the values assigned to its occurring variables. -/
theorem term_realize_eq_of_eq_on_vars {A : Type w} [L.Structure A] {Atom : Type*}
    {v₁ v₂ : Atom → A} (t : L.Term Atom) (heq : ∀ p ∈ termVars t, v₁ p = v₂ p) :
    t.realize v₁ = t.realize v₂ := by
  induction t with
  | var p => exact heq p rfl
  | func f ts ih =>
    simp only [Term.realize_func]
    congr 1
    funext i
    exact ih i (fun p hp => heq p (Set.mem_iUnion.mpr ⟨i, hp⟩))

/-- A term with no variables realizes inside every substructure `S`. -/
theorem term_realize_mem_of_vars_empty {A : Type w} [L.Structure A] (S : L.Substructure A)
    {Atom : Type*} (v : Atom → A) (t : L.Term Atom) (hempty : termVars t = ∅) :
    t.realize v ∈ S := by
  induction t with
  | var p =>
    exfalso
    have hp : p ∈ (∅ : Set Atom) := hempty ▸ (Set.mem_singleton p)
    exact hp
  | func f ts ih =>
    rw [Term.realize_func]
    apply S.fun_mem f
    intro i
    apply ih i
    ext p
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hp
    have hmem : p ∈ termVars (.func f ts) := Set.mem_iUnion.mpr ⟨i, hp⟩
    rw [hempty] at hmem
    exact hmem

/-- Theorem `\label{geralzao}`: general semantical recovery theorem for matrix logics.
Let $L_1 = \langle \mathbf{A}_1, D_1 \rangle$ and $L_2 = \langle \mathbf{A}_2, D_2 \rangle$
satisfy the hypotheses of Lemma `\label{IncMat}` ($\mathbf{A}_2$ a subalgebra of $\mathbf{A}_1$,
$D_2 = D_1 \cap A_2$), and let $\circ'(p)$ be a single-variable formula such that for every
valuation $\vartheta$ over $L_1$, $\vartheta(\circ'\beta) \in D_1 \iff \vartheta(\beta) \in A_2$.
Then $\circ'(\mathrm{Var}(\Gamma \cup \{\alpha\})), \Gamma \vDash_{L_1} \alpha \iff
\Gamma \vDash_{L_2} \alpha$. -/
theorem submatrix_recovery {A : Type w} [L.Structure A] (M : MatrixLogic L A)
    (S : L.Substructure A) (circ' : L.Term Unit)
    (hcirc : ∀ v : Unit → A, circ'.realize v ∈ M.designated ↔ v () ∈ S)
    {Atom : Type*} (Γ : Set (L.Term Atom)) (α : L.Term Atom) :
    MatrixEntails M
      (((fun p => circ'.subst (fun _ => .var p)) '' termVarsOf (Γ ∪ {α})) ∪ Γ) α ↔
    MatrixEntails (M.submatrix S) Γ α := by
  classical
  constructor
  · intro h1 v hv
    let v₁ : Atom → A := fun p => (v p : A)
    have hα₁ : α.realize v₁ ∈ M.designated := by
      apply h1 v₁
      intro φ hφ
      rcases hφ with ⟨p, _, rfl⟩ | hΓ
      · rw [Term.realize_subst, hcirc]
        exact (v p).2
      · rw [← substructure_coe_realize S v φ]
        exact hv φ hΓ
    change ((Term.realize (M := S) v α) : A) ∈ M.designated
    rw [substructure_coe_realize S v α]
    exact hα₁
  · intro h2 v hv
    have hvVars : ∀ p ∈ termVarsOf (Γ ∪ {α}), v p ∈ S := by
      intro p hp
      have hD : (circ'.subst (fun _ => .var p)).realize v ∈ M.designated :=
        hv _ (Or.inl ⟨p, hp, rfl⟩)
      rw [Term.realize_subst, hcirc] at hD
      exact hD
    have hSne : (S : Set A).Nonempty := by
      by_cases hne : (termVarsOf (Γ ∪ {α})).Nonempty
      · rcases hne with ⟨p, hp⟩
        exact ⟨v p, hvVars p hp⟩
      · have hαempty : termVars α = ∅ := by
          ext p
          simp only [Set.mem_empty_iff_false, iff_false]
          intro hp
          exact hne ⟨p, Set.mem_iUnion₂.mpr ⟨α, Or.inr rfl, hp⟩⟩
        exact ⟨α.realize v, term_realize_mem_of_vars_empty S v α hαempty⟩
    rcases hSne with ⟨a₀, ha₀⟩
    let v₂ : Atom → S := fun p =>
      if h : v p ∈ S then ⟨v p, h⟩ else ⟨a₀, ha₀⟩
    have hv₂_eq : ∀ p ∈ termVarsOf (Γ ∪ {α}), (v₂ p : A) = v p := by
      intro p hp
      have hpS : v p ∈ S := hvVars p hp
      simp [v₂, hpS]
    have hv₂Γ : ∀ γ ∈ Γ, Term.realize (M := S) v₂ γ ∈ (M.submatrix S).designated := by
      intro γ hγ
      change ((Term.realize (M := S) v₂ γ) : A) ∈ M.designated
      rw [substructure_coe_realize S v₂ γ]
      have heq : γ.realize (fun p => (v₂ p : A)) = γ.realize v :=
        term_realize_eq_of_eq_on_vars γ (fun p hp =>
          hv₂_eq p (Set.mem_iUnion₂.mpr ⟨γ, Or.inl hγ, hp⟩))
      rw [heq]
      exact hv γ (Or.inr hγ)
    have hα₂ : Term.realize (M := S) v₂ α ∈ (M.submatrix S).designated := h2 v₂ hv₂Γ
    change ((Term.realize (M := S) v₂ α) : A) ∈ M.designated at hα₂
    rw [substructure_coe_realize S v₂ α] at hα₂
    have heqα : α.realize (fun p => (v₂ p : A)) = α.realize v :=
      term_realize_eq_of_eq_on_vars α (fun p hp =>
        hv₂_eq p (Set.mem_iUnion₂.mpr ⟨α, Or.inr rfl, hp⟩))
    rw [heqα] at hα₂
    exact hα₂

end GeneralMatrix

/-! ### Bridge Between `Formula Atom` and `lfiLang : FirstOrder.Language` -/

section LFIBridge

/-- Unary function symbols of the LFI signature $\Sigma = \{\neg, \circ, \land, \lor, \to\}$. -/
inductive LFIUnary : Type
  /-- Negation $\neg$. -/
  | neg
  /-- Consistency $\circ$. -/
  | circ
  deriving DecidableEq

/-- Binary function symbols of the LFI signature $\Sigma = \{\neg, \circ, \land, \lor, \to\}$. -/
inductive LFIBinary : Type
  /-- Conjunction $\land$. -/
  | and
  /-- Disjunction $\lor$. -/
  | or
  /-- Implication $\to$. -/
  | imp
  deriving DecidableEq

/-- The LFI propositional signature $\Sigma = \{\neg, \circ, \land, \lor, \to\}$ as a
`FirstOrder.Language`. -/
@[expose]
def lfiLang : FirstOrder.Language.{0, 0} where
  Functions
    | 1 => LFIUnary
    | 2 => LFIBinary
    | _ => PEmpty
  Relations _ := PEmpty

/-- A deterministic algebra over the LFI signature $\Sigma$. -/
structure LFIAlgebra (A : Type u) where
  /-- Negation operation. -/
  negOp : A → A
  /-- Consistency operation. -/
  circOp : A → A
  /-- Conjunction operation. -/
  andOp : A → A → A
  /-- Disjunction operation. -/
  orOp : A → A → A
  /-- Implication operation. -/
  impOp : A → A → A

/-- Homomorphic evaluation of a formula in an `LFIAlgebra`. -/
@[expose]
def LFIAlgebra.eval {A : Type u} {Atom : Type v} (alg : LFIAlgebra A)
    (v : Atom → A) : Formula Atom → A
  | .atom p => v p
  | .neg α => alg.negOp (alg.eval v α)
  | .circ α => alg.circOp (alg.eval v α)
  | .and α β => alg.andOp (alg.eval v α) (alg.eval v β)
  | .or α β => alg.orOp (alg.eval v α) (alg.eval v β)
  | .imp α β => alg.impOp (alg.eval v α) (alg.eval v β)

@[simp]
theorem LFIAlgebra.eval_atom {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (v : Atom → A)
    (p : Atom) : alg.eval v (.atom p) = v p := rfl

@[simp]
theorem LFIAlgebra.eval_neg {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (v : Atom → A)
    (α : Formula Atom) : alg.eval v (.neg α) = alg.negOp (alg.eval v α) := rfl

@[simp]
theorem LFIAlgebra.eval_circ {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (v : Atom → A)
    (α : Formula Atom) : alg.eval v (.circ α) = alg.circOp (alg.eval v α) := rfl

@[simp]
theorem LFIAlgebra.eval_and {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (v : Atom → A)
    (α β : Formula Atom) : alg.eval v (.and α β) = alg.andOp (alg.eval v α) (alg.eval v β) := rfl

@[simp]
theorem LFIAlgebra.eval_or {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (v : Atom → A)
    (α β : Formula Atom) : alg.eval v (.or α β) = alg.orOp (alg.eval v α) (alg.eval v β) := rfl

@[simp]
theorem LFIAlgebra.eval_imp {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (v : Atom → A)
    (α β : Formula Atom) : alg.eval v (.imp α β) = alg.impOp (alg.eval v α) (alg.eval v β) := rfl

/-- Every `LFIAlgebra` defines a `FirstOrder.Language.Structure` for `lfiLang`. -/
@[implicit_reducible, expose]
def LFIAlgebra.toStructure {A : Type u} (alg : LFIAlgebra A) : lfiLang.Structure A where
  funMap {n} f xs :=
    match n, f with
    | 1, .neg => alg.negOp (xs 0)
    | 1, .circ => alg.circOp (xs 0)
    | 2, .and => alg.andOp (xs 0) (xs 1)
    | 2, .or => alg.orOp (xs 0) (xs 1)
    | 2, .imp => alg.impOp (xs 0) (xs 1)
    | 0, f => f.elim
    | _ + 3, f => f.elim
  RelMap {_} r _ := r.elim

/-- Translation of `Formula Atom` into `lfiLang.Term Atom`. -/
@[expose]
def Formula.toTerm {Atom : Type u} : Formula Atom → lfiLang.Term Atom
  | .atom p => .var p
  | .neg α => .func (l := 1) LFIUnary.neg ![α.toTerm]
  | .circ α => .func (l := 1) LFIUnary.circ ![α.toTerm]
  | .and α β => .func (l := 2) LFIBinary.and ![α.toTerm, β.toTerm]
  | .or α β => .func (l := 2) LFIBinary.or ![α.toTerm, β.toTerm]
  | .imp α β => .func (l := 2) LFIBinary.imp ![α.toTerm, β.toTerm]

/-- Inverse translation from `lfiLang.Term Atom` to `Formula Atom`. -/
@[expose]
def Formula.ofTerm {Atom : Type u} : lfiLang.Term Atom → Formula Atom
  | .var p => .atom p
  | .func (l := 1) LFIUnary.neg ts => .neg (Formula.ofTerm (ts 0))
  | .func (l := 1) LFIUnary.circ ts => .circ (Formula.ofTerm (ts 0))
  | .func (l := 2) LFIBinary.and ts => .and (Formula.ofTerm (ts 0)) (Formula.ofTerm (ts 1))
  | .func (l := 2) LFIBinary.or ts => .or (Formula.ofTerm (ts 0)) (Formula.ofTerm (ts 1))
  | .func (l := 2) LFIBinary.imp ts => .imp (Formula.ofTerm (ts 0)) (Formula.ofTerm (ts 1))
  | .func (l := 0) f _ => f.elim
  | .func (l := _ + 3) f _ => f.elim

/-- Equivalence `Formula Atom ≃ lfiLang.Term Atom`. -/
@[expose]
def Formula.equivTerm (Atom : Type u) : Formula Atom ≃ lfiLang.Term Atom where
  toFun := Formula.toTerm
  invFun := Formula.ofTerm
  left_inv α := by
    induction α with
    | atom _ => rfl
    | neg _ ih => simp [Formula.toTerm, Formula.ofTerm, ih]
    | circ _ ih => simp [Formula.toTerm, Formula.ofTerm, ih]
    | and _ _ ih₁ ih₂ => simp [Formula.toTerm, Formula.ofTerm, ih₁, ih₂]
    | or _ _ ih₁ ih₂ => simp [Formula.toTerm, Formula.ofTerm, ih₁, ih₂]
    | imp _ _ ih₁ ih₂ => simp [Formula.toTerm, Formula.ofTerm, ih₁, ih₂]
  right_inv t := by
    induction t with
    | var _ => rfl
    | @func l f ts ih =>
      match l, f with
      | 0, f => exact f.elim
      | 1, .neg =>
        simp only [Formula.ofTerm, Formula.toTerm]
        congr 1
        funext i
        match i with
        | 0 => exact ih 0
      | 1, .circ =>
        simp only [Formula.ofTerm, Formula.toTerm]
        congr 1
        funext i
        match i with
        | 0 => exact ih 0
      | 2, .and =>
        simp only [Formula.ofTerm, Formula.toTerm]
        congr 1
        funext i
        match i with
        | 0 => exact ih 0
        | 1 => exact ih 1
      | 2, .or =>
        simp only [Formula.ofTerm, Formula.toTerm]
        congr 1
        funext i
        match i with
        | 0 => exact ih 0
        | 1 => exact ih 1
      | 2, .imp =>
        simp only [Formula.ofTerm, Formula.toTerm]
        congr 1
        funext i
        match i with
        | 0 => exact ih 0
        | 1 => exact ih 1
      | _ + 3, f => exact f.elim

/-- Formula evaluation in an `LFIAlgebra` agrees with `FirstOrder.Language.Term.realize` under
`LFIAlgebra.toStructure`. -/
theorem LFIAlgebra.eval_eq_realize {A : Type u} {Atom : Type v} (alg : LFIAlgebra A)
    (v : Atom → A) (α : Formula Atom) :
    alg.eval v α = @Term.realize lfiLang A alg.toStructure Atom v α.toTerm := by
  let _ : lfiLang.Structure A := alg.toStructure
  induction α with
  | atom p => rfl
  | neg α ih =>
    simp only [LFIAlgebra.eval, Formula.toTerm, Term.realize, ih]
    rfl
  | circ α ih =>
    simp only [LFIAlgebra.eval, Formula.toTerm, Term.realize, ih]
    rfl
  | and α β ih₁ ih₂ =>
    simp only [LFIAlgebra.eval, Formula.toTerm, Term.realize, ih₁, ih₂]
    rfl
  | or α β ih₁ ih₂ =>
    simp only [LFIAlgebra.eval, Formula.toTerm, Term.realize, ih₁, ih₂]
    rfl
  | imp α β ih₁ ih₂ =>
    simp only [LFIAlgebra.eval, Formula.toTerm, Term.realize, ih₁, ih₂]
    rfl

/-- `Formula.toTerm` commutes with substitution. -/
theorem Formula.toTerm_subst {Atom : Type u} {Atom' : Type v}
    (σ : Atom → Formula Atom') (α : Formula Atom) :
    (α.subst σ).toTerm = α.toTerm.subst (fun p => (σ p).toTerm) := by
  induction α with
  | atom p => rfl
  | neg α ih =>
    simp only [Formula.subst_neg, Formula.toTerm, Term.subst]
    congr 1
    funext i
    match i with
    | 0 => exact ih
  | circ α ih =>
    simp only [Formula.subst_circ, Formula.toTerm, Term.subst]
    congr 1
    funext i
    match i with
    | 0 => exact ih
  | and α β ih₁ ih₂ =>
    simp only [Formula.subst_and, Formula.toTerm, Term.subst]
    congr 1
    funext i
    match i with
    | 0 => exact ih₁
    | 1 => exact ih₂
  | or α β ih₁ ih₂ =>
    simp only [Formula.subst_or, Formula.toTerm, Term.subst]
    congr 1
    funext i
    match i with
    | 0 => exact ih₁
    | 1 => exact ih₂
  | imp α β ih₁ ih₂ =>
    simp only [Formula.subst_imp, Formula.toTerm, Term.subst]
    congr 1
    funext i
    match i with
    | 0 => exact ih₁
    | 1 => exact ih₂

/-- `Formula.toTerm` preserves the set of occurring variables. -/
theorem Formula.termVars_toTerm {Atom : Type u} (α : Formula Atom) :
    termVars α.toTerm = α.vars := by
  induction α with
  | atom p => rfl
  | neg α ih =>
    ext p
    simp only [Formula.toTerm, termVars, Set.mem_iUnion, Formula.vars_neg, ← ih]
    exact ⟨fun ⟨i, hi⟩ => match i with | 0 => hi, fun h => ⟨0, h⟩⟩
  | circ α ih =>
    ext p
    simp only [Formula.toTerm, termVars, Set.mem_iUnion, Formula.vars_circ, ← ih]
    exact ⟨fun ⟨i, hi⟩ => match i with | 0 => hi, fun h => ⟨0, h⟩⟩
  | and α β ih₁ ih₂ =>
    ext p
    simp only [Formula.toTerm, termVars, Set.mem_iUnion, Formula.vars_and, Set.mem_union,
      ← ih₁, ← ih₂]
    constructor
    · rintro ⟨i, hi⟩
      match i with
      | 0 => exact Or.inl hi
      | 1 => exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  | or α β ih₁ ih₂ =>
    ext p
    simp only [Formula.toTerm, termVars, Set.mem_iUnion, Formula.vars_or, Set.mem_union,
      ← ih₁, ← ih₂]
    constructor
    · rintro ⟨i, hi⟩
      match i with
      | 0 => exact Or.inl hi
      | 1 => exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  | imp α β ih₁ ih₂ =>
    ext p
    simp only [Formula.toTerm, termVars, Set.mem_iUnion, Formula.vars_imp, Set.mem_union,
      ← ih₁, ← ih₂]
    constructor
    · rintro ⟨i, hi⟩
      match i with
      | 0 => exact Or.inl hi
      | 1 => exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩

/-- Formula-level substitution instances $\mathrm{Subst}(\alpha)$ over `Formula Atom`. -/
@[expose]
def formulaSubstInstances {Atom : Type u} (α : Formula Atom) : Set (Formula Atom) :=
  {φ | ∃ σ : Atom → Formula Atom, φ = α.subst σ}

/-- Formula-level schema extension $L_1^+$ obtained by adding $\alpha$ as a theorem schema. -/
@[expose]
def formulaSchemaExtension {Atom : Type u} (L₁ : Set (Formula Atom) → Formula Atom → Prop)
    (α : Formula Atom) : Set (Formula Atom) → Formula Atom → Prop :=
  fun Γ β => L₁ (Γ ∪ formulaSubstInstances α) β

/-- Formula-level maximality of logic $L_1$ with respect to $L_2$
(Definition 2.1 of Coniglio et al. 2019). -/
@[expose]
def IsFormulaMaximalWrt {Atom : Type u} (L₁ L₂ : Set (Formula Atom) → Formula Atom → Prop) : Prop :=
  IsProperSublogic L₁ L₂ ∧
    ∀ α : Formula Atom, L₂ ∅ α → ¬ L₁ ∅ α → formulaSchemaExtension L₁ α = L₂

/-- Deterministic matrix consequence over `Formula Atom` for an `LFIAlgebra` and designated set
`D`. -/
@[expose]
def LFIAlgebra.entails {A : Type u} {Atom : Type v} (alg : LFIAlgebra A) (D : Set A)
    (Γ : Set (Formula Atom)) (α : Formula Atom) : Prop :=
  ∀ v : Atom → A, (∀ γ ∈ Γ, alg.eval v γ ∈ D) → alg.eval v α ∈ D

/-- `LFIAlgebra.entails` coincides with `MatrixEntails` via `Formula.toTerm`. -/
theorem LFIAlgebra.entails_iff_matrixEntails {A : Type u} {Atom : Type v} (alg : LFIAlgebra A)
    (D : Set A) (Γ : Set (Formula Atom)) (α : Formula Atom) :
    alg.entails D Γ α ↔
      @MatrixEntails lfiLang A alg.toStructure Atom (@MatrixLogic.mk lfiLang A alg.toStructure D)
        (Formula.toTerm '' Γ) α.toTerm := by
  let _ : lfiLang.Structure A := alg.toStructure
  constructor
  · intro h v hv
    rw [← alg.eval_eq_realize v α]
    apply h v
    intro γ hγ
    rw [alg.eval_eq_realize v γ]
    exact hv _ ⟨γ, hγ, rfl⟩
  · intro h v hv
    rw [alg.eval_eq_realize v α]
    apply h v
    rintro _ ⟨γ, hγ, rfl⟩
    rw [← alg.eval_eq_realize v γ]
    exact hv γ hγ

end LFIBridge

end Papers.arxiv_2604_18766
