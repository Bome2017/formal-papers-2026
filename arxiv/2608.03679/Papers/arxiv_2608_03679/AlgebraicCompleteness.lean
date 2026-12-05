module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.Algebras

/-!
# Gentzen Calculus and Completeness for $\mathbf{S4}$ De Morgan Algebras (`arXiv:2608.03679v1`)

This module formalizes the syntax, algebraic semantics, Gentzen sequent calculus
$\mathrm{G}_{\mathrm{S4\text{-}FDE}}$, and Lindenbaum–Tarski algebraic completeness theorem from
Joseph McDonald and Filip Jankovec, *The pairwise Stone space of an S4 De Morgan algebra*
(`arXiv:2608.03679v1`), strictly inside `namespace Papers.«arxiv-2608.03679»`:

- Modal Belnap–Dunn formula syntax `S4Form` over an arbitrary variable type `Var` (with zero
  `DecidableEq` hypotheses via classical finite-set context insertion `ctxInsert`).
- Algebraic evaluations `S4Form.eval` and formula homomorphisms `IsS4Evaluation`, sequent validity
  `ValidInAlgebra`, class validity `ValidInClass`, and validity `ValidInAllS4` across all
  $\mathbf{S4}$ De Morgan algebras, together with homomorphism/isomorphism invariance.
- The Gentzen sequent calculus `GSDeriv` combining all rules of bounded First-Degree Entailment
  $\mathrm{G}_{\mathrm{FDE}}$ with the five modal $\Diamond$-rules of
  $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$, plus structural admissibility helpers.
- Universe-polymorphic soundness `gsDeriv_sound`, the Lindenbaum–Tarski quotient algebra
  `LindenbaumAlgebra Var` equipped with its canonical `S4DeMorganAlgebra` instance, and the
  soundness and completeness equivalence `gsDeriv_iff_validInAllS4`.

## Main declarations

- `Papers.«arxiv-2608.03679».S4Form`, `ctxInsert`, `S4Form.eval`, `IsS4Evaluation`: modal formula
  syntax, classical context insertion, and algebraic evaluations.
- `Papers.«arxiv-2608.03679».ValidInAlgebra`, `ValidInClass`, `ValidInAllS4`: algebraic validity
  of finite-premise sequents in a single algebra, a class of algebras, and all $\mathbf{S4}$
  De Morgan algebras.
- `Papers.«arxiv-2608.03679».GSDeriv`: Gentzen sequent calculus
  $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$.
- `Papers.«arxiv-2608.03679».lindenbaumSetoid`, `LindenbaumAlgebra`: Lindenbaum–Tarski setoid and
  quotient $\mathbf{S4}$ De Morgan algebra.
- `Papers.«arxiv-2608.03679».gsDeriv_sound`, `gsDeriv_iff_validInAllS4`,
  `gsDeriv_iff_validInAllS4_nat`: algebraic soundness and completeness of
  $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$.

## Source correspondence

Formalizes Section 5.2, Definition 5.4, Table 1 (`\label{f:GB}`), Table 2 (`\label{t:GS4-FDE}`),
and Theorem 5.5 (`\label{algebraic completeness}`) of `main.tex`
(`arXiv:2608.03679v1`).
-/

public section

universe u v w

namespace Papers.arxiv_2608_03679

open InvolutionLattice

/-! ### Modal Belnap–Dunn formula syntax and classical context insertion -/

/-- Formula syntax of bounded modal First-Degree Entailment ($\mathrm{S4\text{-}FDE}$) over a
type `Var` of propositional variables, with constants $\bot, \top$, binary connectives
$\wedge, \vee$, De Morgan negation $\neg$, and possibility modality $\Diamond$. -/
inductive S4Form (Var : Type*) : Type _
  | var : Var → S4Form Var
  | bot : S4Form Var
  | top : S4Form Var
  | conj : S4Form Var → S4Form Var → S4Form Var
  | disj : S4Form Var → S4Form Var → S4Form Var
  | neg : S4Form Var → S4Form Var
  | diamond : S4Form Var → S4Form Var

namespace S4Form

/-- Formulas over any variable type are inhabited by `.bot`. -/
instance instInhabited {Var : Type*} : Inhabited (S4Form Var) := ⟨.bot⟩

end S4Form

/-- Classical finite-set insertion of a formula `φ` into a finite context `Γ`, avoiding any
`[DecidableEq Var]` typeclass requirement on sequent signatures. -/
noncomputable def ctxInsert {Var : Type*} (φ : S4Form Var)
    (Γ : Finset (S4Form Var)) : Finset (S4Form Var) := by
  classical exact insert φ Γ

/-- Membership in `ctxInsert φ Γ` holds iff the formula equals `φ` or belongs to `Γ`. -/
@[simp, grind =]
theorem mem_ctxInsert {Var : Type*} {χ φ : S4Form Var} {Γ : Finset (S4Form Var)} :
    χ ∈ ctxInsert φ Γ ↔ χ = φ ∨ χ ∈ Γ := by
  unfold ctxInsert
  classical exact Finset.mem_insert

private theorem ctxInsert_eq_insert {Var : Type*} [DecidableEq (S4Form Var)]
    (φ : S4Form Var) (Γ : Finset (S4Form Var)) :
    ctxInsert φ Γ = insert φ Γ := by
  ext χ
  rw [mem_ctxInsert, Finset.mem_insert]

/-- The inserted formula `φ` belongs to `ctxInsert φ Γ`. -/
theorem mem_ctxInsert_self {Var : Type*} (φ : S4Form Var) (Γ : Finset (S4Form Var)) :
    φ ∈ ctxInsert φ Γ :=
  mem_ctxInsert.mpr (Or.inl rfl)

/-- Every context `Γ` is a subset of `ctxInsert φ Γ`. -/
theorem subset_ctxInsert {Var : Type*} (φ : S4Form Var) (Γ : Finset (S4Form Var)) :
    Γ ⊆ ctxInsert φ Γ :=
  fun _ h ↦ mem_ctxInsert.mpr (Or.inr h)

/-- Subset characterization for `ctxInsert φ Γ`. -/
@[simp]
theorem ctxInsert_subset_iff {Var : Type*} {φ : S4Form Var} {Γ Δ : Finset (S4Form Var)} :
    ctxInsert φ Γ ⊆ Δ ↔ φ ∈ Δ ∧ Γ ⊆ Δ := by
  classical
  rw [ctxInsert_eq_insert, Finset.insert_subset_iff]

/-- Inserting a formula already in `Γ` leaves `Γ` unchanged. -/
theorem ctxInsert_eq_of_mem {Var : Type*} {φ : S4Form Var} {Γ : Finset (S4Form Var)}
    (h : φ ∈ Γ) : ctxInsert φ Γ = Γ := by
  classical
  rw [ctxInsert_eq_insert, Finset.insert_eq_of_mem h]

/-- Finite infimum over `ctxInsert φ Γ` splits off `f φ` via binary meet. -/
@[simp, grind =]
theorem inf_ctxInsert {Var A : Type*} [SemilatticeInf A] [OrderTop A]
    (φ : S4Form Var) (Γ : Finset (S4Form Var)) (f : S4Form Var → A) :
    (ctxInsert φ Γ).inf f = f φ ⊓ Γ.inf f := by
  classical
  rw [ctxInsert_eq_insert, Finset.inf_insert]

/-- Inserting `φ` into the empty context produces the singleton context `{φ}`. -/
@[simp, grind =]
theorem ctxInsert_empty {Var : Type*} (φ : S4Form Var) :
    ctxInsert φ (∅ : Finset (S4Form Var)) = {φ} := by
  ext χ
  simp

/-- Idempotence of context insertion: inserting `φ` twice equals inserting `φ` once. -/
@[simp, grind =]
theorem ctxInsert_idem {Var : Type*} (φ : S4Form Var) (Γ : Finset (S4Form Var)) :
    ctxInsert φ (ctxInsert φ Γ) = ctxInsert φ Γ := by
  ext χ
  simp

/-- Commutativity of context insertion:
`ctxInsert φ (ctxInsert ψ Γ) = ctxInsert ψ (ctxInsert φ Γ)`. -/
theorem ctxInsert_comm {Var : Type*} (φ ψ : S4Form Var) (Γ : Finset (S4Form Var)) :
    ctxInsert φ (ctxInsert ψ Γ) = ctxInsert ψ (ctxInsert φ Γ) := by
  ext χ
  simp [or_left_comm]

/-! ### Algebraic evaluation and sequent validity -/

namespace S4Form

/-- Recursive algebraic evaluation of modal formulas in a modal De Morgan algebra `A` induced by a
variable assignment `v : Var → A`. -/
@[expose] def eval {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A) : S4Form Var → A
  | .var x => v x
  | .bot => ⊥
  | .top => ⊤
  | .conj φ ψ => eval v φ ⊓ eval v ψ
  | .disj φ ψ => eval v φ ⊔ eval v ψ
  | .neg φ => InvolutionLattice.inv (eval v φ)
  | .diamond φ => ModalDeMorganAlgebra.nabla (eval v φ)

/-- Evaluation of a propositional variable `.var x`. -/
@[simp, grind =]
theorem eval_var {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A) (x : Var) :
    eval v (.var x) = v x := rfl

/-- Evaluation of `.bot` is `⊥`. -/
@[simp, grind =]
theorem eval_bot {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A) :
    eval v (.bot : S4Form Var) = ⊥ := rfl

/-- Evaluation of `.top` is `⊤`. -/
@[simp, grind =]
theorem eval_top {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A) :
    eval v (.top : S4Form Var) = ⊤ := rfl

/-- Evaluation of `.conj φ ψ` is `eval v φ ⊓ eval v ψ`. -/
@[simp, grind =]
theorem eval_conj {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A)
    (φ ψ : S4Form Var) : eval v (.conj φ ψ) = eval v φ ⊓ eval v ψ := rfl

/-- Evaluation of `.disj φ ψ` is `eval v φ ⊔ eval v ψ`. -/
@[simp, grind =]
theorem eval_disj {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A)
    (φ ψ : S4Form Var) : eval v (.disj φ ψ) = eval v φ ⊔ eval v ψ := rfl

/-- Evaluation of `.neg φ` is `InvolutionLattice.inv (eval v φ)`. -/
@[simp, grind =]
theorem eval_neg {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A)
    (φ : S4Form Var) : eval v (.neg φ) = InvolutionLattice.inv (eval v φ) := rfl

/-- Evaluation of `.diamond φ` is `ModalDeMorganAlgebra.nabla (eval v φ)`. -/
@[simp, grind =]
theorem eval_diamond {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A)
    (φ : S4Form Var) : eval v (.diamond φ) = ModalDeMorganAlgebra.nabla (eval v φ) := rfl

end S4Form

/-- Predicate asserting that a map `e : S4Form Var → A` into a modal De Morgan algebra `A` is an
algebraic evaluation (formula homomorphism), commuting with all six connectives $\bot, \top,
\wedge, \vee, \neg, \Diamond$. -/
structure IsS4Evaluation {Var A : Type*} [ModalDeMorganAlgebra A]
    (e : S4Form Var → A) : Prop where
  /-- Preservation of bottom: $e(\bot) = \bot$. -/
  map_bot : e .bot = ⊥
  /-- Preservation of top: $e(\top) = \top$. -/
  map_top : e .top = ⊤
  /-- Preservation of conjunction: $e(\varphi \wedge \psi) = e(\varphi) \sqcap e(\psi)$. -/
  map_conj : ∀ φ ψ, e (.conj φ ψ) = e φ ⊓ e ψ
  /-- Preservation of disjunction: $e(\varphi \vee \psi) = e(\varphi) \sqcup e(\psi)$. -/
  map_disj : ∀ φ ψ, e (.disj φ ψ) = e φ ⊔ e ψ
  /-- Preservation of De Morgan negation: $e(\neg \varphi) = -e(\varphi)$. -/
  map_neg : ∀ φ, e (.neg φ) = InvolutionLattice.inv (e φ)
  /-- Preservation of possibility: $e(\Diamond \varphi) = \nabla e(\varphi)$. -/
  map_diamond : ∀ φ, e (.diamond φ) = ModalDeMorganAlgebra.nabla (e φ)

/-- Componentwise characterization of `IsS4Evaluation`. -/
theorem isS4Evaluation_iff {Var A : Type*} [ModalDeMorganAlgebra A] (e : S4Form Var → A) :
    IsS4Evaluation e ↔
      e .bot = ⊥ ∧ e .top = ⊤ ∧
      (∀ φ ψ, e (.conj φ ψ) = e φ ⊓ e ψ) ∧
      (∀ φ ψ, e (.disj φ ψ) = e φ ⊔ e ψ) ∧
      (∀ φ, e (.neg φ) = InvolutionLattice.inv (e φ)) ∧
      (∀ φ, e (.diamond φ) = ModalDeMorganAlgebra.nabla (e φ)) :=
  ⟨fun h ↦ ⟨h.map_bot, h.map_top, h.map_conj, h.map_disj, h.map_neg, h.map_diamond⟩,
    fun ⟨hb, ht, hc, hd, hn, hm⟩ ↦ ⟨hb, ht, hc, hd, hn, hm⟩⟩

/-- Every assignment-induced map `S4Form.eval v` is an `IsS4Evaluation`. -/
theorem S4Form.isS4Evaluation_eval {Var A : Type*} [ModalDeMorganAlgebra A] (v : Var → A) :
    IsS4Evaluation (S4Form.eval v) where
  map_bot := rfl
  map_top := rfl
  map_conj _ _ := rfl
  map_disj _ _ := rfl
  map_neg _ := rfl
  map_diamond _ := rfl

/-- Every formula homomorphism `e` satisfying `IsS4Evaluation e` agrees with `S4Form.eval` on its
restriction to variables. -/
theorem IsS4Evaluation.eq_eval {Var A : Type*} [ModalDeMorganAlgebra A] {e : S4Form Var → A}
    (he : IsS4Evaluation e) : e = S4Form.eval (fun x ↦ e (.var x)) := by
  ext φ
  induction φ with
  | var _ => rfl
  | bot => exact he.map_bot
  | top => exact he.map_top
  | conj _ _ ih₁ ih₂ => rw [he.map_conj, S4Form.eval_conj, ih₁, ih₂]
  | disj _ _ ih₁ ih₂ => rw [he.map_disj, S4Form.eval_disj, ih₁, ih₂]
  | neg _ ih => rw [he.map_neg, S4Form.eval_neg, ih]
  | diamond _ ih => rw [he.map_diamond, S4Form.eval_diamond, ih]

/-- A map `e : S4Form Var → A` is an algebraic evaluation (`IsS4Evaluation e`) if and only if it
is of the form `S4Form.eval v` for some variable assignment `v : Var → A`. -/
theorem isS4Evaluation_iff_exists_eval {Var A : Type*} [ModalDeMorganAlgebra A]
    {e : S4Form Var → A} :
    IsS4Evaluation e ↔ ∃ v : Var → A, e = S4Form.eval v :=
  ⟨fun he ↦ ⟨fun x ↦ e (.var x), he.eq_eval⟩, by
    rintro ⟨v, rfl⟩
    exact S4Form.isS4Evaluation_eval v⟩

/-- A finite-premise sequent $\Gamma \vdash \psi$ is valid in a modal De Morgan algebra `A`
($\Gamma \vDash_A \psi$) if for every variable valuation `v : Var → A`, the finite meet
$\bigwedge_{\varphi \in \Gamma} \widehat{v}(\varphi)$ is below $\widehat{v}(\psi)$ (with
$\bigwedge \emptyset = \top$). -/
@[expose] def ValidInAlgebra (A : Type*) [ModalDeMorganAlgebra A] {Var : Type*}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) : Prop :=
  ∀ v : Var → A, Γ.inf (S4Form.eval v) ≤ S4Form.eval v ψ

/-- Definitional unfolding of `ValidInAlgebra`. -/
theorem validInAlgebra_def (A : Type*) [ModalDeMorganAlgebra A] {Var : Type*}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAlgebra A Γ ψ ↔ ∀ v : Var → A, Γ.inf (S4Form.eval v) ≤ S4Form.eval v ψ :=
  Iff.rfl

/-- Empty-antecedent validity in `A` means every valuation sends `ψ` above `⊤` (hence to `⊤`,
confirming the empty-meet convention $\bigwedge \emptyset = \top^A$). -/
@[simp, grind =]
theorem validInAlgebra_empty (A : Type*) [ModalDeMorganAlgebra A] {Var : Type*}
    (ψ : S4Form Var) :
    ValidInAlgebra A (∅ : Finset (S4Form Var)) ψ ↔ ∀ v : Var → A, S4Form.eval v ψ = ⊤ := by
  simp [ValidInAlgebra]

/-- Singleton-antecedent validity in `A` reduces to `S4Form.eval v φ ≤ S4Form.eval v ψ` for all
valuations `v`. -/
@[simp, grind =]
theorem validInAlgebra_singleton (A : Type*) [ModalDeMorganAlgebra A] {Var : Type*}
    (φ ψ : S4Form Var) :
    ValidInAlgebra A {φ} ψ ↔ ∀ v : Var → A, S4Form.eval v φ ≤ S4Form.eval v ψ := by
  simp [ValidInAlgebra]

/-- Equivalence between `ValidInAlgebra` quantified over variable assignments `v : Var → A` and
quantification over all formula homomorphisms `e : S4Form Var → A` satisfying
`IsS4Evaluation e`. -/
theorem validInAlgebra_iff_forall_evaluation (A : Type*) [ModalDeMorganAlgebra A] {Var : Type*}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAlgebra A Γ ψ ↔
      ∀ e : S4Form Var → A, IsS4Evaluation e → Γ.inf e ≤ e ψ := by
  constructor
  · intro h e he
    rw [he.eq_eval]
    exact h (fun x ↦ e (.var x))
  · intro h v
    exact h (S4Form.eval v) (S4Form.isS4Evaluation_eval v)

/-- Every `S4DeMorganHomClass` morphism commutes with `S4Form.eval`. -/
theorem S4DeMorganHomClass.map_eval {F A B Var : Type*} [S4DeMorganAlgebra A]
    [S4DeMorganAlgebra B] [FunLike F A B] [S4DeMorganHomClass F A B]
    (f : F) (v : Var → A) (φ : S4Form Var) :
    f (S4Form.eval v φ) = S4Form.eval (f ∘ v) φ := by
  induction φ with
  | var _ => rfl
  | bot => exact map_bot f
  | top => exact map_top f
  | conj _ _ ih₁ ih₂ => rw [S4Form.eval_conj, map_inf, ih₁, ih₂, S4Form.eval_conj]
  | disj _ _ ih₁ ih₂ => rw [S4Form.eval_disj, map_sup, ih₁, ih₂, S4Form.eval_disj]
  | neg _ ih => rw [S4Form.eval_neg, DeMorganHomClass.map_inv, ih, S4Form.eval_neg]
  | diamond _ ih =>
    rw [S4Form.eval_diamond, S4DeMorganHomClass.map_nabla, ih, S4Form.eval_diamond]

/-- Every `S4DeMorganHomClass` morphism commutes with finite-context meets of `S4Form.eval`. -/
theorem S4DeMorganHomClass.map_finset_inf_eval {F A B Var : Type*} [S4DeMorganAlgebra A]
    [S4DeMorganAlgebra B] [FunLike F A B] [S4DeMorganHomClass F A B]
    (f : F) (v : Var → A) (Γ : Finset (S4Form Var)) :
    f (Γ.inf (S4Form.eval v)) = Γ.inf (S4Form.eval (f ∘ v)) :=
  Finset.cons_induction_on Γ (by simp) fun φ Δ _ ih ↦ by
    rw [Finset.inf_cons, Finset.inf_cons, map_inf, S4DeMorganHomClass.map_eval, ih]

/-- Isomorphic $\mathbf{S4}$ De Morgan algebras (even across distinct universes) validate the
exact same sequents. -/
theorem S4DeMorganEquiv.validInAlgebra_iff {A : Type v} {B : Type w}
    [S4DeMorganAlgebra A] [S4DeMorganAlgebra B] (e : S4DeMorganEquiv A B)
    {Var : Type u} (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAlgebra A Γ ψ ↔ ValidInAlgebra B Γ ψ := by
  constructor
  · intro hA w
    have h := (map_le_map_iff e).mpr (hA (e.symm ∘ w))
    rw [S4DeMorganHomClass.map_finset_inf_eval, S4DeMorganHomClass.map_eval] at h
    have hcomp : (e : A → B) ∘ (e.symm ∘ w) = w := by
      ext x
      exact e.apply_symm_apply (w x)
    rwa [hcomp] at h
  · intro hB v
    have h := (map_le_map_iff e.symm).mpr (hB (e ∘ v))
    rw [S4DeMorganHomClass.map_finset_inf_eval, S4DeMorganHomClass.map_eval] at h
    have hcomp : (e.symm : B → A) ∘ (e ∘ v) = v := by
      ext x
      exact e.symm_apply_apply (v x)
    rwa [hcomp] at h

/-- Sequent validity across a class `K` of $\mathbf{S4}$ De Morgan algebras
($\Gamma \vDash_K \psi$). -/
@[expose] def ValidInClass {Var : Type u}
    (K : ∀ (A : Type v) [S4DeMorganAlgebra A], Prop)
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) : Prop :=
  ∀ (A : Type v) [inst : S4DeMorganAlgebra A], @K A inst → ValidInAlgebra A Γ ψ

/-- Definitional unfolding of `ValidInClass`. -/
theorem validInClass_def {Var : Type u}
    (K : ∀ (A : Type v) [S4DeMorganAlgebra A], Prop)
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInClass K Γ ψ ↔
      ∀ (A : Type v) [inst : S4DeMorganAlgebra A], @K A inst → ValidInAlgebra A Γ ψ :=
  Iff.rfl

/-- Sequent validity across the class of all $\mathbf{S4}$ De Morgan algebras in `Type u`. -/
@[expose] def ValidInAllS4 {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) : Prop :=
  ∀ (A : Type u) [S4DeMorganAlgebra A], ValidInAlgebra A Γ ψ

/-- Definitional unfolding of `ValidInAllS4`. -/
theorem validInAllS4_def {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAllS4 Γ ψ ↔ ∀ (A : Type u) [S4DeMorganAlgebra A], ValidInAlgebra A Γ ψ :=
  Iff.rfl

/-- `ValidInAllS4` coincides with `ValidInClass` for the universal class predicate `True`. -/
theorem validInAllS4_iff_validInClass_true {Var : Type u}
    (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    ValidInAllS4 Γ ψ ↔ ValidInClass (fun (A : Type u) [S4DeMorganAlgebra A] ↦ True) Γ ψ :=
  ⟨fun h A _ _ ↦ h A, fun h A _ ↦ h A trivial⟩

/-! ### Gentzen sequent calculus $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$ -/

/-- Gentzen sequent calculus $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$ for $\mathbf{S4}$ De Morgan
algebras, comprising the bounded Belnap–Dunn rules of $\mathrm{G}_{\mathrm{FDE}}$ together with
the five modal $\Diamond$-rules. -/
inductive GSDeriv {Var : Type*} : Finset (S4Form Var) → S4Form Var → Prop
  | id (Γ : Finset (S4Form Var)) (φ : S4Form Var) :
      GSDeriv (ctxInsert φ Γ) φ
  | weakening {Γ : Finset (S4Form Var)} {φ : S4Form Var} (ψ : S4Form Var) :
      GSDeriv Γ φ → GSDeriv (ctxInsert ψ Γ) φ
  | conjLeft {Γ : Finset (S4Form Var)} {φ ψ ξ : S4Form Var} :
      GSDeriv (ctxInsert ψ (ctxInsert φ Γ)) ξ → GSDeriv (ctxInsert (.conj φ ψ) Γ) ξ
  | conjRight {Γ : Finset (S4Form Var)} {φ ψ : S4Form Var} :
      GSDeriv Γ φ → GSDeriv Γ ψ → GSDeriv Γ (.conj φ ψ)
  | disjLeft {Γ : Finset (S4Form Var)} {φ ψ ξ : S4Form Var} :
      GSDeriv (ctxInsert φ Γ) ξ → GSDeriv (ctxInsert ψ Γ) ξ → GSDeriv (ctxInsert (.disj φ ψ) Γ) ξ
  | disjRightLeft {Γ : Finset (S4Form Var)} {φ : S4Form Var} (ψ : S4Form Var) :
      GSDeriv Γ φ → GSDeriv Γ (.disj φ ψ)
  | disjRightRight {Γ : Finset (S4Form Var)} {ψ : S4Form Var} (φ : S4Form Var) :
      GSDeriv Γ ψ → GSDeriv Γ (.disj φ ψ)
  | negRule {φ ψ : S4Form Var} :
      GSDeriv {φ} ψ → GSDeriv {(.neg ψ)} (.neg φ)
  | cut {Γ : Finset (S4Form Var)} {φ ψ : S4Form Var} :
      GSDeriv Γ φ → GSDeriv (ctxInsert φ Γ) ψ → GSDeriv Γ ψ
  | doubleNegLeft {Γ : Finset (S4Form Var)} {φ ψ : S4Form Var} :
      GSDeriv (ctxInsert φ Γ) ψ → GSDeriv (ctxInsert (.neg (.neg φ)) Γ) ψ
  | doubleNegRight {Γ : Finset (S4Form Var)} {φ : S4Form Var} :
      GSDeriv Γ φ → GSDeriv Γ (.neg (.neg φ))
  | botLeft (Γ : Finset (S4Form Var)) (φ : S4Form Var) :
      GSDeriv (ctxInsert .bot Γ) φ
  | topRight (Γ : Finset (S4Form Var)) :
      GSDeriv Γ .top
  | diamondBot (Γ : Finset (S4Form Var)) (φ : S4Form Var) :
      GSDeriv (ctxInsert (.diamond .bot) Γ) φ
  | diamondMono {φ ψ : S4Form Var} :
      GSDeriv {φ} ψ → GSDeriv {(.diamond φ)} (.diamond ψ)
  | diamondT {Γ : Finset (S4Form Var)} {φ : S4Form Var} :
      GSDeriv Γ φ → GSDeriv Γ (.diamond φ)
  | diamond4 {Γ : Finset (S4Form Var)} {φ ψ : S4Form Var} :
      GSDeriv (ctxInsert (.diamond φ) Γ) ψ → GSDeriv (ctxInsert (.diamond (.diamond φ)) Γ) ψ
  | diamondDisj {Γ : Finset (S4Form Var)} {φ ψ ξ : S4Form Var} :
      GSDeriv (ctxInsert (.disj (.diamond φ) (.diamond ψ)) Γ) ξ →
      GSDeriv (ctxInsert (.diamond (.disj φ ψ)) Γ) ξ

/-! ### Algebraic soundness and structural admissibility -/

/-- Universe-polymorphic algebraic soundness of $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$: every
derivable sequent `GSDeriv Γ ψ` is valid in every $\mathbf{S4}$ De Morgan algebra `A`. -/
theorem gsDeriv_sound {Var : Type u} {A : Type v} [S4DeMorganAlgebra A]
    {Γ : Finset (S4Form Var)} {ψ : S4Form Var} (h : GSDeriv Γ ψ) :
    ValidInAlgebra A Γ ψ := by
  induction h with
  | id Γ φ =>
    intro v
    rw [inf_ctxInsert]
    exact inf_le_left
  | weakening ψ _ ih =>
    intro v
    rw [inf_ctxInsert]
    exact inf_le_right.trans (ih v)
  | conjLeft _ ih =>
    intro v
    have hv := ih v
    rw [inf_ctxInsert, inf_ctxInsert] at hv
    rw [inf_ctxInsert, S4Form.eval_conj, inf_comm (S4Form.eval v _) (S4Form.eval v _), inf_assoc]
    exact hv
  | conjRight _ _ ih₁ ih₂ =>
    intro v
    exact le_inf (ih₁ v) (ih₂ v)
  | disjLeft _ _ ih₁ ih₂ =>
    intro v
    have h₁ := ih₁ v
    have h₂ := ih₂ v
    rw [inf_ctxInsert] at h₁ h₂
    rw [inf_ctxInsert, S4Form.eval_disj, inf_sup_right]
    exact sup_le h₁ h₂
  | disjRightLeft _ _ ih =>
    intro v
    exact (ih v).trans le_sup_left
  | disjRightRight _ _ ih =>
    intro v
    exact (ih v).trans le_sup_right
  | negRule _ ih =>
    intro v
    have hv := ih v
    simp only [Finset.inf_singleton] at hv ⊢
    exact InvolutionLattice.inv_antitone hv
  | cut _ _ ih₁ ih₂ =>
    intro v
    have h₂ := ih₂ v
    rw [inf_ctxInsert] at h₂
    exact (le_inf (ih₁ v) le_rfl).trans h₂
  | doubleNegLeft _ ih =>
    intro v
    have hv := ih v
    rw [inf_ctxInsert] at hv ⊢
    simpa [InvolutionLattice.inv_inv] using hv
  | doubleNegRight _ ih =>
    intro v
    simpa [InvolutionLattice.inv_inv] using ih v
  | botLeft _ _ =>
    intro v
    simp
  | topRight _ =>
    intro v
    exact le_top
  | diamondBot _ _ =>
    intro v
    simp
  | diamondMono _ ih =>
    intro v
    have hv := ih v
    simp only [Finset.inf_singleton] at hv ⊢
    exact ModalDeMorganAlgebra.nabla_mono hv
  | diamondT _ ih =>
    intro v
    exact (ih v).trans (S4DeMorganAlgebra.le_nabla _)
  | diamond4 _ ih =>
    intro v
    have hv := ih v
    rw [inf_ctxInsert] at hv ⊢
    simpa [S4DeMorganAlgebra.nabla_nabla] using hv
  | diamondDisj _ ih =>
    intro v
    have hv := ih v
    rw [inf_ctxInsert] at hv ⊢
    simpa [ModalDeMorganAlgebra.nabla_sup] using hv

/-- Non-triviality of `GSDeriv`: the empty context does not derive `.bot`. -/
theorem not_gsDeriv_empty_bot {Var : Type u} :
    ¬ GSDeriv (∅ : Finset (S4Form Var)) .bot := by
  intro h
  let _ : S4DeMorganAlgebra DeMorganDiamond :=
    DeMorganAlgebra.toTrivialS4DeMorganAlgebra DeMorganDiamond
  have hval := gsDeriv_sound (A := DeMorganDiamond) h (fun _ ↦ ⊥)
  simp at hval

/-- Excluded middle `x ∨ ¬x` is not derivable in $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$, witnessed
by the four-element De Morgan diamond `DeMorganDiamond`. -/
theorem not_gsDeriv_excluded_middle {Var : Type u} (x : Var) :
    ¬ GSDeriv (∅ : Finset (S4Form Var)) (.disj (.var x) (.neg (.var x))) := by
  intro h
  let _ : S4DeMorganAlgebra DeMorganDiamond :=
    DeMorganAlgebra.toTrivialS4DeMorganAlgebra DeMorganDiamond
  have hval := gsDeriv_sound (A := DeMorganDiamond) h (fun _ ↦ DM4.left)
  simp only [Finset.inf_empty, S4Form.eval_disj, S4Form.eval_var, S4Form.eval_neg, DM4.inv_left,
    sup_idem, top_le_iff] at hval
  exact absurd hval (by decide)

namespace GSDeriv

/-- Reflexivity of singleton derivability: `GSDeriv {φ} φ`. -/
protected theorem refl {Var : Type*} (φ : S4Form Var) : GSDeriv {φ} φ :=
  ctxInsert_empty φ ▸ GSDeriv.id ∅ φ

/-- Membership axiom: if `φ ∈ Γ`, then `GSDeriv Γ φ`. -/
theorem of_mem {Var : Type*} {Γ : Finset (S4Form Var)} {φ : S4Form Var} (h : φ ∈ Γ) :
    GSDeriv Γ φ :=
  ctxInsert_eq_of_mem h ▸ GSDeriv.id Γ φ

/-- Admissible weakening along finite-set inclusion `Γ ⊆ Δ`. -/
theorem mono_subset {Var : Type*} {Γ Δ : Finset (S4Form Var)} (hsub : Γ ⊆ Δ)
    {ψ : S4Form Var} (h : GSDeriv Γ ψ) : GSDeriv Δ ψ := by
  classical
  have hunion : ∀ S : Finset (S4Form Var), GSDeriv (Γ ∪ S) ψ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using h
    | insert a S _ ih =>
      rw [Finset.union_insert, ← ctxInsert_eq_insert]
      exact GSDeriv.weakening a ih
  rw [← Finset.union_sdiff_of_subset hsub]
  exact hunion (Δ \ Γ)

/-- Transitivity of singleton derivability via `cut`. -/
protected theorem trans {Var : Type*} {φ ψ χ : S4Form Var}
    (h₁ : GSDeriv {φ} ψ) (h₂ : GSDeriv {ψ} χ) : GSDeriv {φ} χ :=
  GSDeriv.cut h₁ (GSDeriv.mono_subset (by simp) h₂)

/-- Monotonicity of disjunction under singleton derivability in `GSDeriv`. -/
theorem disj_mono {Var : Type*} {φ₁ φ₂ ψ₁ ψ₂ : S4Form Var}
    (hφ : GSDeriv {φ₁} φ₂) (hψ : GSDeriv {ψ₁} ψ₂) :
    GSDeriv {.disj φ₁ ψ₁} (.disj φ₂ ψ₂) := by
  rw [← ctxInsert_empty (.disj φ₁ ψ₁)]
  apply GSDeriv.disjLeft
  · rw [ctxInsert_empty]
    exact GSDeriv.disjRightLeft ψ₂ hφ
  · rw [ctxInsert_empty]
    exact GSDeriv.disjRightRight φ₂ hψ

/-- Monotonicity of conjunction under singleton derivability in `GSDeriv`. -/
theorem conj_mono {Var : Type*} {φ₁ φ₂ ψ₁ ψ₂ : S4Form Var}
    (hφ : GSDeriv {φ₁} φ₂) (hψ : GSDeriv {ψ₁} ψ₂) :
    GSDeriv {.conj φ₁ ψ₁} (.conj φ₂ ψ₂) := by
  rw [← ctxInsert_empty (.conj φ₁ ψ₁)]
  apply GSDeriv.conjLeft
  exact GSDeriv.conjRight (GSDeriv.mono_subset (by simp) hφ) (GSDeriv.mono_subset (by simp) hψ)

end GSDeriv

/-! ### Lindenbaum–Tarski algebra and algebraic completeness -/

/-- Lindenbaum–Tarski inter-derivability setoid on `S4Form Var`, identifying formulas `φ` and `ψ`
when both `GSDeriv {φ} ψ` and `GSDeriv {ψ} φ` hold. -/
instance lindenbaumSetoid (Var : Type u) : Setoid (S4Form Var) where
  r φ ψ := GSDeriv {φ} ψ ∧ GSDeriv {ψ} φ
  iseqv :=
    { refl := fun φ ↦ ⟨GSDeriv.refl φ, GSDeriv.refl φ⟩
      symm := fun h ↦ ⟨h.2, h.1⟩
      trans := fun h₁ h₂ ↦ ⟨GSDeriv.trans h₁.1 h₂.1, GSDeriv.trans h₂.2 h₁.2⟩ }

/-- Unfolding of the equivalence relation of `lindenbaumSetoid`. -/
@[simp, grind =]
theorem lindenbaumSetoid_rel_iff {Var : Type u} (φ ψ : S4Form Var) :
    (lindenbaumSetoid Var).r φ ψ ↔ GSDeriv {φ} ψ ∧ GSDeriv {ψ} φ :=
  Iff.rfl

/-- Lindenbaum–Tarski quotient algebra of formulas modulo mutual singleton derivability in
$\mathrm{G}_{\mathrm{S4\text{-}FDE}}$. -/
abbrev LindenbaumAlgebra (Var : Type u) : Type u :=
  Quotient (lindenbaumSetoid Var)

namespace LindenbaumAlgebra

/-- Quotient class projection `S4Form Var → LindenbaumAlgebra Var`. -/
@[expose] def mk {Var : Type u} (φ : S4Form Var) : LindenbaumAlgebra Var :=
  Quotient.mk (lindenbaumSetoid Var) φ

/-- Equality of equivalence classes in `LindenbaumAlgebra Var` is mutual singleton
derivability. -/
theorem mk_eq_mk_iff {Var : Type u} {φ ψ : S4Form Var} :
    mk φ = mk ψ ↔ GSDeriv {φ} ψ ∧ GSDeriv {ψ} φ :=
  Quotient.eq

private theorem le_sup_inf_deriv {Var : Type u} (φ ψ χ : S4Form Var) :
    GSDeriv {.conj (.disj φ ψ) (.disj φ χ)} (.disj φ (.conj ψ χ)) := by
  rw [← ctxInsert_empty (.conj (.disj φ ψ) (.disj φ χ))]
  apply GSDeriv.conjLeft
  apply GSDeriv.disjLeft
  · exact GSDeriv.disjRightLeft (.conj ψ χ) (GSDeriv.of_mem (mem_ctxInsert_self φ _))
  · rw [ctxInsert_comm]
    apply GSDeriv.disjLeft
    · exact GSDeriv.disjRightLeft (.conj ψ χ) (GSDeriv.of_mem (mem_ctxInsert_self φ _))
    · apply GSDeriv.disjRightRight φ
      exact GSDeriv.conjRight
        (GSDeriv.of_mem (mem_ctxInsert_self ψ _))
        (GSDeriv.of_mem (by simp))

/-- Canonical $\mathbf{S4}$ De Morgan algebra structure on the Lindenbaum–Tarski quotient
`LindenbaumAlgebra Var`. -/
instance instS4DeMorganAlgebra (Var : Type u) : S4DeMorganAlgebra (LindenbaumAlgebra Var) where
  sup := Quotient.map₂ S4Form.disj fun _ _ hφ _ _ hψ ↦
    ⟨GSDeriv.disj_mono hφ.1 hψ.1, GSDeriv.disj_mono hφ.2 hψ.2⟩
  inf := Quotient.map₂ S4Form.conj fun _ _ hφ _ _ hψ ↦
    ⟨GSDeriv.conj_mono hφ.1 hψ.1, GSDeriv.conj_mono hφ.2 hψ.2⟩
  le := Quotient.lift₂ (fun φ ψ ↦ GSDeriv {φ} ψ) fun _ _ _ _ hφ hψ ↦
    propext ⟨fun h ↦ GSDeriv.trans hφ.2 (GSDeriv.trans h hψ.1),
      fun h ↦ GSDeriv.trans hφ.1 (GSDeriv.trans h hψ.2)⟩
  le_refl a := by
    induction a using Quotient.ind
    exact GSDeriv.refl _
  le_trans a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact fun h₁ h₂ ↦ GSDeriv.trans h₁ h₂
  le_antisymm a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact fun h₁ h₂ ↦ Quotient.sound (s := lindenbaumSetoid Var) ⟨h₁, h₂⟩
  le_sup_left a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact GSDeriv.disjRightLeft _ (GSDeriv.refl _)
  le_sup_right a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact GSDeriv.disjRightRight _ (GSDeriv.refl _)
  sup_le a b c := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    induction c using Quotient.ind with | _ _ =>
    intro h₁ h₂
    change GSDeriv {.disj φ ψ} _
    rw [← ctxInsert_empty (.disj φ ψ)]
    exact GSDeriv.disjLeft (ctxInsert_empty φ ▸ h₁) (ctxInsert_empty ψ ▸ h₂)
  inf_le_left a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    change GSDeriv {.conj φ ψ} φ
    rw [← ctxInsert_empty (.conj φ ψ)]
    exact GSDeriv.conjLeft (GSDeriv.of_mem (by simp))
  inf_le_right a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    change GSDeriv {.conj φ ψ} ψ
    rw [← ctxInsert_empty (.conj φ ψ)]
    exact GSDeriv.conjLeft (GSDeriv.of_mem (mem_ctxInsert_self ψ _))
  le_inf a b c := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    induction c using Quotient.ind
    exact fun h₁ h₂ ↦ GSDeriv.conjRight h₁ h₂
  le_sup_inf a b c := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    induction c using Quotient.ind with | _ χ =>
    exact le_sup_inf_deriv φ ψ χ
  top := mk .top
  bot := mk .bot
  le_top a := by
    induction a using Quotient.ind with | _ φ =>
    exact GSDeriv.topRight {φ}
  bot_le a := by
    induction a using Quotient.ind with | _ φ =>
    change GSDeriv {.bot} φ
    exact ctxInsert_empty .bot ▸ GSDeriv.botLeft ∅ φ
  inv := Quotient.map S4Form.neg fun _ _ h ↦
    ⟨GSDeriv.negRule h.2, GSDeriv.negRule h.1⟩
  inv_antitone a b := by
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact fun h ↦ GSDeriv.negRule h
  inv_inv a := by
    induction a using Quotient.ind with | _ φ =>
    exact Quotient.sound (s := lindenbaumSetoid Var)
      ⟨ctxInsert_empty (.neg (.neg φ)) ▸ GSDeriv.doubleNegLeft (GSDeriv.id ∅ φ),
        GSDeriv.doubleNegRight (GSDeriv.refl φ)⟩
  nabla := Quotient.map S4Form.diamond fun _ _ h ↦
    ⟨GSDeriv.diamondMono h.1, GSDeriv.diamondMono h.2⟩
  nabla_sup a b := by
    induction a using Quotient.ind with | _ φ =>
    induction b using Quotient.ind with | _ ψ =>
    refine Quotient.sound (s := lindenbaumSetoid Var) ⟨?_, ?_⟩
    · exact ctxInsert_empty (.diamond (.disj φ ψ)) ▸
        GSDeriv.diamondDisj (GSDeriv.id ∅ (.disj (.diamond φ) (.diamond ψ)))
    · rw [← ctxInsert_empty (.disj (.diamond φ) (.diamond ψ))]
      exact GSDeriv.disjLeft
        (ctxInsert_empty (.diamond φ) ▸
          GSDeriv.diamondMono (GSDeriv.disjRightLeft ψ (GSDeriv.refl φ)))
        (ctxInsert_empty (.diamond ψ) ▸
          GSDeriv.diamondMono (GSDeriv.disjRightRight φ (GSDeriv.refl ψ)))
  nabla_bot := Quotient.sound (s := lindenbaumSetoid Var)
    ⟨ctxInsert_empty (.diamond .bot) ▸ GSDeriv.diamondBot ∅ .bot,
      ctxInsert_empty .bot ▸ GSDeriv.botLeft ∅ (.diamond .bot)⟩
  le_nabla a := by
    induction a using Quotient.ind with | _ φ =>
    exact GSDeriv.diamondT (GSDeriv.refl φ)
  nabla_nabla a := by
    induction a using Quotient.ind with | _ φ =>
    exact Quotient.sound (s := lindenbaumSetoid Var)
      ⟨ctxInsert_empty (.diamond (.diamond φ)) ▸ GSDeriv.diamond4 (GSDeriv.id ∅ (.diamond φ)),
        GSDeriv.diamondT (GSDeriv.refl (.diamond φ))⟩

/-- In `LindenbaumAlgebra Var`, the class of `.bot` is `⊥`. -/
@[simp, grind =]
theorem mk_bot {Var : Type u} : mk (.bot : S4Form Var) = ⊥ := rfl

/-- In `LindenbaumAlgebra Var`, the class of `.top` is `⊤`. -/
@[simp, grind =]
theorem mk_top {Var : Type u} : mk (.top : S4Form Var) = ⊤ := rfl

/-- In `LindenbaumAlgebra Var`, the class of `.conj φ ψ` is `mk φ ⊓ mk ψ`. -/
@[simp, grind =]
theorem mk_conj {Var : Type u} (φ ψ : S4Form Var) :
    mk (.conj φ ψ) = mk φ ⊓ mk ψ := rfl

/-- In `LindenbaumAlgebra Var`, the class of `.disj φ ψ` is `mk φ ⊔ mk ψ`. -/
@[simp, grind =]
theorem mk_disj {Var : Type u} (φ ψ : S4Form Var) :
    mk (.disj φ ψ) = mk φ ⊔ mk ψ := rfl

/-- In `LindenbaumAlgebra Var`, the class of `.neg φ` is `InvolutionLattice.inv (mk φ)`. -/
@[simp, grind =]
theorem mk_neg {Var : Type u} (φ : S4Form Var) :
    mk (.neg φ) = InvolutionLattice.inv (mk φ) := rfl

/-- In `LindenbaumAlgebra Var`, the class of `.diamond φ` is
`ModalDeMorganAlgebra.nabla (mk φ)`. -/
@[simp, grind =]
theorem mk_diamond {Var : Type u} (φ : S4Form Var) :
    mk (.diamond φ) = ModalDeMorganAlgebra.nabla (mk φ) := rfl

/-- Ordering on `LindenbaumAlgebra Var` coincides with singleton derivability `GSDeriv {φ} ψ`. -/
@[simp, grind =]
theorem mk_le_mk_iff {Var : Type u} (φ ψ : S4Form Var) :
    mk φ ≤ mk ψ ↔ GSDeriv {φ} ψ :=
  Iff.rfl

/-- Ordering on `Quotient` classes in `LindenbaumAlgebra Var` coincides with singleton
derivability. -/
theorem quot_le_quot_iff {Var : Type u} (φ ψ : S4Form Var) :
    (⟦φ⟧ : LindenbaumAlgebra Var) ≤ ⟦ψ⟧ ↔ GSDeriv {φ} ψ :=
  Iff.rfl

/-- Evaluating any formula `φ` under the canonical variable assignment `x ↦ mk (.var x)` in
`LindenbaumAlgebra Var` yields its own equivalence class `mk φ`. -/
@[simp, grind =]
theorem eval_mk_var {Var : Type u} (φ : S4Form Var) :
    S4Form.eval (fun x ↦ mk (.var x)) φ = mk φ := by
  induction φ <;> simp [*]

/-- Finite-context conjunction bridge: every finite context `Γ` admits a formula `γ` whose class
in `LindenbaumAlgebra Var` equals `Γ.inf Quotient.mk''`, is derivable from `Γ`, and reduces
singleton derivations `GSDeriv {γ} ψ` to `GSDeriv Γ ψ`. -/
theorem exists_conj_finset {Var : Type u} (Γ : Finset (S4Form Var)) :
    ∃ γ : S4Form Var,
      (⟦γ⟧ : LindenbaumAlgebra Var) =
        Γ.inf (Quotient.mk'' : S4Form Var → LindenbaumAlgebra Var) ∧
      GSDeriv Γ γ ∧
      ∀ {ψ : S4Form Var}, GSDeriv {γ} ψ → GSDeriv Γ ψ := by
  classical
  have hmain :
      ∃ γ : S4Form Var,
        (⟦γ⟧ : LindenbaumAlgebra Var) =
          Γ.inf (Quotient.mk'' : S4Form Var → LindenbaumAlgebra Var) ∧ GSDeriv Γ γ := by
    induction Γ using Finset.induction_on with
    | empty =>
      refine ⟨.top, ?_, GSDeriv.topRight ∅⟩
      exact Finset.inf_empty.symm
    | insert φ Δ _ ih =>
      rcases ih with ⟨δ, hδ_inf, hδ_deriv⟩
      refine ⟨.conj φ δ, ?_, ?_⟩
      · rw [Finset.inf_insert, ← hδ_inf]
        rfl
      · rw [← ctxInsert_eq_insert]
        exact GSDeriv.conjRight (GSDeriv.id Δ φ) (GSDeriv.weakening φ hδ_deriv)
  rcases hmain with ⟨γ, hγ_inf, hγ_deriv⟩
  refine ⟨γ, hγ_inf, hγ_deriv, fun {ψ} hγψ ↦ ?_⟩
  exact GSDeriv.cut hγ_deriv (GSDeriv.mono_subset (by simp) hγψ)

end LindenbaumAlgebra

/-- Algebraic soundness and completeness of $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$: a
finite-premise sequent `Γ ⊢ ψ` is derivable in `GSDeriv` if and only if it is valid in every
$\mathbf{S4}$ De Morgan algebra. -/
theorem gsDeriv_iff_validInAllS4 {Var : Type u} (Γ : Finset (S4Form Var)) (ψ : S4Form Var) :
    GSDeriv Γ ψ ↔ ValidInAllS4 Γ ψ := by
  constructor
  · intro h A _
    exact gsDeriv_sound h
  · intro hvalid
    rcases LindenbaumAlgebra.exists_conj_finset Γ with ⟨γ, hγ_inf, _, hγ_imp⟩
    have hval := hvalid (LindenbaumAlgebra Var) (fun x ↦ LindenbaumAlgebra.mk (.var x))
    have heval : S4Form.eval (fun x ↦ LindenbaumAlgebra.mk (.var x)) =
        (Quotient.mk'' : S4Form Var → LindenbaumAlgebra Var) := by
      ext φ
      exact LindenbaumAlgebra.eval_mk_var φ
    rw [heval, ← hγ_inf] at hval
    exact hγ_imp (LindenbaumAlgebra.mk_le_mk_iff γ ψ |>.mp hval)

/-- Algebraic soundness and completeness of $\mathrm{G}_{\mathrm{S4\text{-}FDE}}$ over a countable
set of propositional variables `ℕ`. -/
theorem gsDeriv_iff_validInAllS4_nat (Γ : Finset (S4Form ℕ)) (ψ : S4Form ℕ) :
    GSDeriv Γ ψ ↔ ValidInAllS4 Γ ψ :=
  gsDeriv_iff_validInAllS4 Γ ψ

end Papers.arxiv_2608_03679
