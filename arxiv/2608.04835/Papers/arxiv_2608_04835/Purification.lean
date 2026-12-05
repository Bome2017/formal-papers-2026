module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Dančo, Karel Chvalovský, Mikoláš
   Janota, "Revisiting Incremental Linearization for Nonlinear Integer Arithmetic",
   arXiv:2608.04835, https://arxiv.org/abs/2608.04835. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04835.Syntax

/-!
# Normalization and Purification for QF_NIA

This module formalizes the normalization and purification transformations of Section 3 of Dančo,
Chvalovský, and Janota,
*Revisiting Incremental Linearization for Nonlinear Integer Arithmetic* (`arXiv:2608.04835`).

## Main definitions

* `purifyTerm`, `purifyAtom`, `purifyFormula`, `niaLiftTerm`: general bottom-up purification of
  arbitrary QF_NIA terms and formulas into QF_LIA with shared pure constants for equal nonlinear
  subterms.
* `normalizeMonomialDefs`, `normalizeMonomialExt`: rewriting an arbitrary monomial
  `x₁^{k₁} ⋯ xₙ^{kₙ}` into chained two-factor defining equalities `dᵢ ≈ xᵢ^{kᵢ} · dᵢ₋₁`.
* `PureKey`, `ExtVar`, `niaLift`, `origPart`, `niaEval`, `Formula.NIAValid`, `Formula.Purifies`,
  `Formula.AllPuresWellFormed`, `PureKey.DivisorNonzeroAt`: normalized pure constants
  (`x^k`, `x^k y^l`, `x div y`, `x mod y`) and their canonical NIA lifting.

## Main results

* `purifyTerm_isLinear`, `purifyFormula_isLinear`, `purifyFormula_eval`,
  `purifyFormula_unsat_sound`: general purification yields a QF_LIA formula preserving NIA
  semantics and unsatisfiability.
* `normalizeMonomial_equisatisfiable`: monomial normalization preserves exact integer values
  via defining extensions.
* `Formula.purifies_expandPure`, `Formula.unsat_of_purified_unsat`: soundness of normalized
  purification and unsat transfer from `φHat ∧ ⋀ ax` back to `φ`.
-/

public section

namespace Papers.arxiv_2608_04835

section GeneralPurification

variable {V : Type*}

/-- Purify an arbitrary QF_NIA term by replacing every maximal nonlinear subterm `t` with a
fresh pure variable `.inr t` while preserving equal subterm sharing
(Section 3, lines 234–242 of `main.tex`). -/
def purifyTerm : Term V → Term (V ⊕ Term V)
  | .const c => .const c
  | .var x => .var (.inl x)
  | .neg t => .neg (purifyTerm t)
  | .add t₁ t₂ => .add (purifyTerm t₁) (purifyTerm t₂)
  | .sub t₁ t₂ => .sub (purifyTerm t₁) (purifyTerm t₂)
  | .mul (.const c) t₂ => .mul (.const c) (purifyTerm t₂)
  | .mul t₁ (.const c) => .mul (purifyTerm t₁) (.const c)
  | .mul t₁ t₂ => .var (.inr (.mul t₁ t₂))
  | .ediv t₁ (.const c) =>
      if c ≠ 0 then .ediv (purifyTerm t₁) (.const c) else .var (.inr (.ediv t₁ (.const c)))
  | .ediv t₁ t₂ => .var (.inr (.ediv t₁ t₂))
  | .emod t₁ (.const c) =>
      if c ≠ 0 then .emod (purifyTerm t₁) (.const c) else .var (.inr (.emod t₁ (.const c)))
  | .emod t₁ t₂ => .var (.inr (.emod t₁ t₂))
  | .abs t => .abs (purifyTerm t)

/-- Purify an atomic QF_NIA formula. -/
def purifyAtom (a : Atom V) : Atom (V ⊕ Term V) :=
  ⟨a.op, purifyTerm a.lhs, purifyTerm a.rhs⟩

/-- Purify an arbitrary QF_NIA formula into QF_LIA. -/
def purifyFormula : Formula V → Formula (V ⊕ Term V)
  | .top => .top
  | .bot => .bot
  | .atom a => .atom (purifyAtom a)
  | .not φ => .not (purifyFormula φ)
  | .and φ ψ => .and (purifyFormula φ) (purifyFormula ψ)
  | .or φ ψ => .or (purifyFormula φ) (purifyFormula ψ)
  | .imp φ ψ => .imp (purifyFormula φ) (purifyFormula ψ)
  | .iff φ ψ => .iff (purifyFormula φ) (purifyFormula ψ)

/-- Canonical NIA lifting of an assignment `μ : V → ℤ` to `V ⊕ Term V`. -/
def niaLiftTerm (μ : V → ℤ) : V ⊕ Term V → ℤ
  | .inl x => μ x
  | .inr t => t.eval μ

/-- Every purified term belongs syntactically to QF_LIA. -/
theorem purifyTerm_isLinear (t : Term V) : (purifyTerm t).IsLinear := by
  induction t with
  | const c => exact Term.isLinear_const c
  | var x => exact Term.isLinear_var (Sum.inl x)
  | neg t ih => exact ih.neg
  | add t₁ t₂ ih₁ ih₂ => exact ih₁.add ih₂
  | sub t₁ t₂ ih₁ ih₂ => exact ih₁.sub ih₂
  | mul t₁ t₂ ih₁ ih₂ =>
      cases t₁ with
      | const c => exact ih₂.mul_const_left c
      | _ =>
          cases t₂ with
          | const c => exact ih₁.mul_const_right c
          | _ => exact Term.isLinear_var _
  | ediv t₁ t₂ ih₁ _ =>
      cases t₂ with
      | const c =>
          change (if c ≠ 0 then Term.ediv (purifyTerm t₁) (.const c)
            else Term.var (.inr (.ediv t₁ (.const c)))).IsLinear
          split_ifs with hc
          · exact ih₁.ediv_const hc
          · exact Term.isLinear_var _
      | _ => exact Term.isLinear_var _
  | emod t₁ t₂ ih₁ _ =>
      cases t₂ with
      | const c =>
          change (if c ≠ 0 then Term.emod (purifyTerm t₁) (.const c)
            else Term.var (.inr (.emod t₁ (.const c)))).IsLinear
          split_ifs with hc
          · exact ih₁.emod_const hc
          · exact Term.isLinear_var _
      | _ => exact Term.isLinear_var _
  | abs t ih => exact ih.abs

/-- Every purified formula belongs syntactically to QF_LIA. -/
theorem purifyFormula_isLinear (φ : Formula V) : (purifyFormula φ).IsLinear := by
  induction φ with
  | top => exact Formula.isLinear_top
  | bot => exact Formula.isLinear_bot
  | atom a =>
      exact Formula.isLinear_rel a.op
        (purifyTerm_isLinear a.lhs) (purifyTerm_isLinear a.rhs)
  | not φ ih => exact ih.not
  | and φ ψ ih₁ ih₂ => exact ih₁.and ih₂
  | or φ ψ ih₁ ih₂ => exact ih₁.or ih₂
  | imp φ ψ ih₁ ih₂ => exact ih₁.imp ih₂
  | iff φ ψ ih₁ ih₂ => exact ih₁.iff ih₂

/-- Evaluating a purified term under `niaLiftTerm μ` recovers the original NIA value. -/
theorem purifyTerm_eval (μ : V → ℤ) (t : Term V) :
    (purifyTerm t).eval (niaLiftTerm μ) = t.eval μ := by
  induction t with
  | const c => simp [purifyTerm]
  | var x => simp [purifyTerm, niaLiftTerm]
  | neg t ih => simp [purifyTerm, ih]
  | add t₁ t₂ ih₁ ih₂ => simp [purifyTerm, ih₁, ih₂]
  | sub t₁ t₂ ih₁ ih₂ => simp [purifyTerm, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ =>
      cases t₁ with
      | const c =>
          change (Term.mul (.const c) (purifyTerm t₂)).eval (niaLiftTerm μ) =
            (Term.mul (.const c) t₂).eval μ
          rw [Term.eval_mul, Term.eval_mul, Term.eval_const, Term.eval_const, ih₂]
      | _ =>
          cases t₂ with
          | const c =>
              change (Term.mul (purifyTerm _) (.const c)).eval (niaLiftTerm μ) =
                (Term.mul _ (.const c)).eval μ
              rw [Term.eval_mul, Term.eval_mul, Term.eval_const, Term.eval_const, ih₁]
          | _ => simp [purifyTerm, niaLiftTerm]
  | ediv t₁ t₂ ih₁ _ =>
      cases t₂ with
      | const c =>
          change (if c ≠ 0 then Term.ediv (purifyTerm t₁) (.const c)
            else Term.var (.inr (.ediv t₁ (.const c)))).eval (niaLiftTerm μ) =
            (Term.ediv t₁ (.const c)).eval μ
          split_ifs with hc
          · simp only [Term.eval_ediv, Term.eval_const, ih₁]
          · simp [niaLiftTerm]
      | _ => simp [purifyTerm, niaLiftTerm]
  | emod t₁ t₂ ih₁ _ =>
      cases t₂ with
      | const c =>
          change (if c ≠ 0 then Term.emod (purifyTerm t₁) (.const c)
            else Term.var (.inr (.emod t₁ (.const c)))).eval (niaLiftTerm μ) =
            (Term.emod t₁ (.const c)).eval μ
          split_ifs with hc
          · simp only [Term.eval_emod, Term.eval_const, ih₁]
          · simp [niaLiftTerm]
      | _ => simp [purifyTerm, niaLiftTerm]
  | abs t ih => simp [purifyTerm, ih]

/-- Evaluating a purified formula under `niaLiftTerm μ` agrees with the original formula. -/
theorem purifyFormula_eval (μ : V → ℤ) (φ : Formula V) :
    (purifyFormula φ).eval (niaLiftTerm μ) ↔ φ.eval μ := by
  induction φ with
  | top => simp [purifyFormula]
  | bot => simp [purifyFormula]
  | atom a =>
      simp only [purifyFormula, purifyAtom, Formula.eval_atom, Atom.eval_iff_rel,
        purifyTerm_eval]
  | not φ ih =>
      simp only [purifyFormula, Formula.eval_not, ih]
  | and φ ψ ih₁ ih₂ =>
      simp only [purifyFormula, Formula.eval_and, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ =>
      simp only [purifyFormula, Formula.eval_or, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
      simp only [purifyFormula, Formula.eval_imp, ih₁, ih₂]
  | iff φ ψ ih₁ ih₂ =>
      simp only [purifyFormula, Formula.eval_iff, ih₁, ih₂]

/-- Unsatisfiability soundness of general purification with any set of NIA-valid axioms. -/
theorem purifyFormula_unsat_sound {φ : Formula V} {ax : List (Formula (V ⊕ Term V))}
    (hax : ∀ ψ ∈ ax, ∀ μ : V → ℤ, ψ.eval (niaLiftTerm μ))
    (hunsat : ¬ (Formula.and (purifyFormula φ) (Formula.conj ax)).Satisfiable) :
    ¬ φ.Satisfiable := by
  intro hsat
  obtain ⟨μ, hμ⟩ := (Formula.satisfiable_iff φ).1 hsat
  refine hunsat ((Formula.satisfiable_iff _).2 ⟨niaLiftTerm μ, ?_⟩)
  rw [Formula.eval_and, Formula.eval_conj_iff]
  exact ⟨(purifyFormula_eval μ φ).2 hμ, fun ψ hψ ↦ hax ψ hψ μ⟩

end GeneralPurification

section MonomialNormalization

variable {V : Type*}

/-- Chained defining equalities normalizing a monomial `x₁^{k₁} ⋯ xₙ^{kₙ}` into binary
products of powers using fresh variables `Sum.inr i` (Section 3, lines 227–233 of `main.tex`). -/
def normalizeMonomialDefs : List (V × ℕ) → List (Formula (V ⊕ ℕ))
  | [] => []
  | (x, k) :: [] =>
      [Formula.eq (.var (.inr 0)) ((Term.var (.inl x)).pow k)]
  | (x, k) :: fs =>
      let idx := fs.length
      Formula.eq (.var (.inr idx))
        (.mul ((Term.var (.inl x)).pow k) (.var (.inr (idx - 1)))) ::
        normalizeMonomialDefs fs

/-- Canonical integer value assigned to each fresh defining variable `dᵢ` in monomial
normalization. -/
def normalizeMonomialExt (μ : V → ℤ) : List (V × ℕ) → ℕ → ℤ
  | [], _ => 1
  | (x, k) :: [], 0 => μ x ^ k
  | (_, _) :: [], _ + 1 => 1
  | (x, k) :: fs, j =>
      if j = fs.length then μ x ^ k * (⟨fs⟩ : Monomial V).eval μ
      else normalizeMonomialExt μ fs j

private lemma normalizeMonomialDefs_agree {μ : V → ℤ} {fs : List (V × ℕ)} {f : ℕ → ℤ}
    (hf : ∀ i < fs.length, f i = normalizeMonomialExt μ fs i) :
    ∀ ψ ∈ normalizeMonomialDefs fs, ψ.eval (Sum.elim μ f) := by
  induction fs with
  | nil =>
      intro ψ hψ
      cases hψ
  | cons p fs ih =>
      rcases p with ⟨x, k⟩
      cases fs with
      | nil =>
          intro ψ hψ
          simp only [normalizeMonomialDefs, List.mem_singleton] at hψ
          subst hψ
          simp only [Formula.eval_eq, Term.eval_var, Term.eval_pow, Sum.elim_inr, Sum.elim_inl]
          have h0 := hf 0 (by simp)
          simpa [normalizeMonomialExt] using h0
      | cons q qs =>
          intro ψ hψ
          simp only [normalizeMonomialDefs, List.mem_cons] at hψ
          rcases hψ with rfl | htail
          · simp only [Formula.eval_eq, Term.eval_var, Term.eval_mul, Term.eval_pow,
              Sum.elim_inr, Sum.elim_inl]
            have htop := hf (q :: qs).length (by simp)
            have hprev := hf ((q :: qs).length - 1) (by simp; omega)
            simp only [normalizeMonomialExt, ↓reduceIte] at htop
            have hne : (q :: qs).length - 1 ≠ (q :: qs).length := by simp
            simp only [normalizeMonomialExt, hne, ↓reduceIte] at hprev
            have hq : normalizeMonomialExt μ (q :: qs) ((q :: qs).length - 1) =
                (⟨q :: qs⟩ : Monomial V).eval μ := by
              cases qs with
              | nil => simp [normalizeMonomialExt]
              | cons r rs => simp [normalizeMonomialExt]
            rw [htop, hprev, hq]
          · refine ih (fun i hi ↦ ?_) ψ htail
            have hlt : i < ((x, k) :: q :: qs).length := Nat.lt_succ_of_lt hi
            have hne : i ≠ qs.length + 1 := by
              simp only [List.length_cons] at hi
              omega
            have hfi := hf i hlt
            simp only [normalizeMonomialExt, List.length_cons, hne, ↓reduceIte] at hfi
            exact hfi

/-- Equisatisfiability of monomial normalization (Section 3, lines 227–233):
every nonempty monomial `m = x₁^{k₁} ⋯ xₙ^{kₙ}` admits a defining extension on
fresh variables `d₀, …, dₙ₋₁` satisfying `normalizeMonomialDefs m.factors` such that the top
variable `dₙ₋₁` equals `m.eval μ`. -/
theorem normalizeMonomial_equisatisfiable (μ : V → ℤ) (m : Monomial V) (hm : m.factors ≠ []) :
    ∃ g : ℕ → ℤ,
      (∀ ψ ∈ normalizeMonomialDefs m.factors, ψ.eval (Sum.elim μ g)) ∧
      g (m.factors.length - 1) = m.eval μ := by
  refine ⟨normalizeMonomialExt μ m.factors,
    normalizeMonomialDefs_agree (fun _ _ ↦ rfl), ?_⟩
  rcases m with ⟨fs⟩
  cases fs with
  | nil => exact absurd rfl hm
  | cons p fs =>
      rcases p with ⟨x, k⟩
      cases fs with
      | nil => simp [normalizeMonomialExt]
      | cons q qs => simp [normalizeMonomialExt]

end MonomialNormalization

section PureKeys

variable {V : Type*}

/-- Syntactic key identifying a normalized nonlinear pure constant `\llbracket t \rrbracket`
(Section 3, lines 234–239 and Section 4 of `main.tex`). -/
inductive PureKey (V : Type*) where
  /-- Single-variable power `x ^ k`. -/
  | pow (x : V) (k : ℕ)
  /-- Mixed product `x ^ k * y ^ l`. -/
  | mulPow (x y : V) (k l : ℕ)
  /-- Integer division `x div y`. -/
  | ediv (x y : V)
  /-- Integer modulo `x mod y`. -/
  | emod (x y : V)
  deriving DecidableEq

/-- Extended variable type combining original integer variables `V` and pure constants
`PureKey V`. -/
abbrev ExtVar (V : Type*) := V ⊕ PureKey V

/-- Original variable as a term over `ExtVar V`. -/
def origVar (x : V) : Term (ExtVar V) :=
  .var (.inl x)

/-- Pure constant as a term over `ExtVar V`. -/
def pureVar (p : PureKey V) : Term (ExtVar V) :=
  .var (.inr p)

/-- Well-formedness of a normalized nonlinear pure key: powers satisfy `k ≥ 2` and mixed
products satisfy `k ≥ 1 ∧ l ≥ 1`. -/
def PureKey.WellFormed : PureKey V → Prop
  | .pow _ k => 2 ≤ k
  | .mulPow _ _ k l => 1 ≤ k ∧ 1 ≤ l
  | .ediv _ _ => True
  | .emod _ _ => True

/-- Standard NIA evaluation of a pure key under an assignment `μ : V → ℤ`. -/
def PureKey.eval (μ : V → ℤ) : PureKey V → ℤ
  | .pow x k => μ x ^ k
  | .mulPow x y k l => μ x ^ k * μ y ^ l
  | .ediv x y => μ x / μ y
  | .emod x y => μ x % μ y

/-- Syntactic QF_NIA term denoted by a pure key. -/
def PureKey.toTerm : PureKey V → Term V
  | .pow x k => (Term.var x).pow k
  | .mulPow x y k l => .mul ((Term.var x).pow k) ((Term.var y).pow l)
  | .ediv x y => .ediv (.var x) (.var y)
  | .emod x y => .emod (.var x) (.var y)

@[simp]
theorem PureKey.eval_pow (μ : V → ℤ) (x : V) (k : ℕ) :
    (PureKey.pow x k).eval μ = μ x ^ k := by rfl

@[simp]
theorem PureKey.eval_mulPow (μ : V → ℤ) (x y : V) (k l : ℕ) :
    (PureKey.mulPow x y k l).eval μ = μ x ^ k * μ y ^ l := by rfl

@[simp]
theorem PureKey.eval_ediv (μ : V → ℤ) (x y : V) :
    (PureKey.ediv x y).eval μ = μ x / μ y := by rfl

@[simp]
theorem PureKey.eval_emod (μ : V → ℤ) (x y : V) :
    (PureKey.emod x y).eval μ = μ x % μ y := by rfl

@[simp]
theorem PureKey.wellFormed_pow (x : V) (k : ℕ) :
    (PureKey.pow x k).WellFormed ↔ 2 ≤ k := by rfl

theorem PureKey.wellFormed_mulPow_iff (x y : V) (k l : ℕ) :
    (PureKey.mulPow x y k l).WellFormed ↔ 1 ≤ k ∧ 1 ≤ l := by rfl

@[simp]
theorem PureKey.wellFormed_ediv (x y : V) : (PureKey.ediv x y).WellFormed := by trivial

@[simp]
theorem PureKey.wellFormed_emod (x y : V) : (PureKey.emod x y).WellFormed := by trivial

/-- Agreement between `PureKey.eval` and `Term.eval` of `PureKey.toTerm`. -/
theorem PureKey.eval_toTerm (μ : V → ℤ) (p : PureKey V) :
    p.toTerm.eval μ = p.eval μ := by
  cases p <;> simp [PureKey.toTerm]

/-- Canonical NIA lifting of `μ : V → ℤ` to `ExtVar V`. -/
def niaLift (μ : V → ℤ) : ExtVar V → ℤ
  | .inl x => μ x
  | .inr p => p.eval μ

/-- Projection of an extended assignment `μ : ExtVar V → ℤ` to original variables. -/
def origPart (μ : ExtVar V → ℤ) : V → ℤ :=
  fun x ↦ μ (.inl x)

/-- Replace every pure constant's value in `μ` by its true NIA semantics on `origPart μ`. -/
def niaEval (μ : ExtVar V → ℤ) : ExtVar V → ℤ :=
  niaLift (origPart μ)

@[simp]
theorem niaLift_inl (μ : V → ℤ) (x : V) : niaLift μ (.inl x) = μ x := by rfl

@[simp]
theorem niaLift_inr (μ : V → ℤ) (p : PureKey V) : niaLift μ (.inr p) = p.eval μ := by rfl

@[simp]
theorem origPart_apply (μ : ExtVar V → ℤ) (x : V) : origPart μ x = μ (.inl x) := by rfl

@[simp]
theorem niaEval_inl (μ : ExtVar V → ℤ) (x : V) : niaEval μ (.inl x) = μ (.inl x) := by rfl

@[simp]
theorem niaEval_inr (μ : ExtVar V → ℤ) (p : PureKey V) :
    niaEval μ (.inr p) = p.eval (origPart μ) := by rfl

/-- Characterization of `niaEval` in terms of `niaLift` and `origPart`. -/
theorem niaEval_eq_niaLift_origPart (μ : ExtVar V → ℤ) :
    niaEval μ = niaLift (origPart μ) := by rfl

@[simp]
theorem origVar_eval (μ : ExtVar V → ℤ) (x : V) : (origVar x).eval μ = μ (.inl x) := by
  simp [origVar]

@[simp]
theorem pureVar_eval (μ : ExtVar V → ℤ) (p : PureKey V) : (pureVar p).eval μ = μ (.inr p) := by
  simp [pureVar]

@[simp]
theorem origVar_isLinear (x : V) : (origVar x).IsLinear := by
  simp [origVar]

@[simp]
theorem pureVar_isLinear (p : PureKey V) : (pureVar p).IsLinear := by
  simp [pureVar]

@[simp]
theorem origVar_vars [DecidableEq V] (x : V) : (origVar x).vars = {Sum.inl x} := by
  simp [origVar]

@[simp]
theorem pureVar_vars [DecidableEq V] (p : PureKey V) : (pureVar p).vars = {Sum.inr p} := by
  simp [pureVar]

/-- Expand pure constants back into their defining QF_NIA terms. -/
def Term.expandPure (t : Term (ExtVar V)) : Term V :=
  t.subst (Sum.elim Term.var PureKey.toTerm)

/-- Expand pure constants in a formula back into their defining QF_NIA terms. -/
def Formula.expandPure (φ : Formula (ExtVar V)) : Formula V :=
  φ.subst (Sum.elim Term.var PureKey.toTerm)

/-- Expanding pure constants preserves semantics under `niaLift`. -/
theorem Term.eval_expandPure (μ : V → ℤ) (t : Term (ExtVar V)) :
    t.expandPure.eval μ = t.eval (niaLift μ) := by
  rw [Term.expandPure, Term.eval_subst]
  congr 1
  funext v
  cases v with
  | inl x => simp [niaLift]
  | inr p => exact PureKey.eval_toTerm μ p

/-- Expanding pure constants in a formula preserves semantics under `niaLift`. -/
theorem Formula.eval_expandPure (μ : V → ℤ) (φ : Formula (ExtVar V)) :
    φ.expandPure.eval μ ↔ φ.eval (niaLift μ) := by
  rw [Formula.expandPure, Formula.eval_subst]
  have hfun : (fun v ↦ (Sum.elim Term.var PureKey.toTerm v).eval μ) = niaLift μ := by
    funext v
    cases v with
    | inl x => simp [niaLift]
    | inr p => exact PureKey.eval_toTerm μ p
  rw [hfun]

/-- A formula over `ExtVar V` is NIA-valid if it holds under `niaLift μ` for every `μ : V → ℤ`. -/
def Formula.NIAValid (ψ : Formula (ExtVar V)) : Prop :=
  ∀ μ : V → ℤ, ψ.eval (niaLift μ)

/-- Characterization of NIA validity. -/
theorem Formula.niaValid_iff (ψ : Formula (ExtVar V)) :
    ψ.NIAValid ↔ ∀ μ : V → ℤ, ψ.eval (niaLift μ) := by rfl

/-- A QF_LIA formula `φHat` purifies a QF_NIA formula `φ` if `φHat` is syntactically linear
and agrees with `φ` under `niaLift μ` for all assignments `μ : V → ℤ`. -/
def Formula.Purifies (φHat : Formula (ExtVar V)) (φ : Formula V) : Prop :=
  φHat.IsLinear ∧ ∀ μ : V → ℤ, φHat.eval (niaLift μ) ↔ φ.eval μ

/-- Characterization of purification. -/
theorem Formula.purifies_iff (φHat : Formula (ExtVar V)) (φ : Formula V) :
    φHat.Purifies φ ↔ φHat.IsLinear ∧ ∀ μ : V → ℤ, φHat.eval (niaLift μ) ↔ φ.eval μ := by rfl

/-- Every linear formula `φHat` over `ExtVar V` purifies its expansion `φHat.expandPure`. -/
theorem Formula.purifies_expandPure {φHat : Formula (ExtVar V)} (hlin : φHat.IsLinear) :
    φHat.Purifies φHat.expandPure :=
  ⟨hlin, fun μ ↦ (Formula.eval_expandPure μ φHat).symm⟩

/-- If `φHat` purifies `φ`, all axioms `ax` are NIA-valid, and `φHat ∧ ⋀ ax` is unsatisfiable,
then `φ` is NIA-unsatisfiable (Section 3, line 248 of `main.tex`). -/
theorem Formula.unsat_of_purified_unsat {φHat : Formula (ExtVar V)} {φ : Formula V}
    {ax : List (Formula (ExtVar V))}
    (hpur : φHat.Purifies φ) (hax : ∀ ψ ∈ ax, ψ.NIAValid)
    (hunsat : ¬ (Formula.and φHat (Formula.conj ax)).Satisfiable) :
    ¬ φ.Satisfiable := by
  intro hsat
  obtain ⟨μ, hμ⟩ := (Formula.satisfiable_iff φ).1 hsat
  refine hunsat ((Formula.satisfiable_iff _).2 ⟨niaLift μ, ?_⟩)
  rw [Formula.eval_and, Formula.eval_conj_iff]
  exact ⟨(hpur.2 μ).2 hμ, fun ψ hψ ↦ hax ψ hψ μ⟩

/-- Check whether every pure variable occurring in a formula is well-formed. -/
def Formula.AllPuresWellFormed [DecidableEq V] (φ : Formula (ExtVar V)) : Prop :=
  ∀ p : PureKey V, Sum.inr p ∈ φ.vars → p.WellFormed

/-- Characterization of `Formula.AllPuresWellFormed`. -/
theorem Formula.allPuresWellFormed_iff [DecidableEq V] (φ : Formula (ExtVar V)) :
    φ.AllPuresWellFormed ↔ ∀ p : PureKey V, Sum.inr p ∈ φ.vars → p.WellFormed := by rfl

/-- Nonzero-divisor guard for an extended model `μ` on a pure key `p`. -/
def PureKey.DivisorNonzeroAt (μ : ExtVar V → ℤ) : PureKey V → Prop
  | .ediv _ y => μ (.inl y) ≠ 0
  | .emod _ y => μ (.inl y) ≠ 0
  | _ => True

@[simp]
theorem PureKey.divisorNonzeroAt_pow (μ : ExtVar V → ℤ) (x : V) (k : ℕ) :
    (PureKey.pow x k).DivisorNonzeroAt μ := by trivial

@[simp]
theorem PureKey.divisorNonzeroAt_mulPow (μ : ExtVar V → ℤ) (x y : V) (k l : ℕ) :
    (PureKey.mulPow x y k l).DivisorNonzeroAt μ := by trivial

@[simp]
theorem PureKey.divisorNonzeroAt_ediv (μ : ExtVar V → ℤ) (x y : V) :
    (PureKey.ediv x y).DivisorNonzeroAt μ ↔ μ (.inl y) ≠ 0 := by rfl

@[simp]
theorem PureKey.divisorNonzeroAt_emod (μ : ExtVar V → ℤ) (x y : V) :
    (PureKey.emod x y).DivisorNonzeroAt μ ↔ μ (.inl y) ≠ 0 := by rfl

end PureKeys

end Papers.arxiv_2608_04835

end
