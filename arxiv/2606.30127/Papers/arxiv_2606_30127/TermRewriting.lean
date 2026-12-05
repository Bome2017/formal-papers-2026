module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carsten Fuhs, "Beyond Absolute Positiveness
   for Universally Quantified Non-Linear Polynomial Constraints", arXiv:2606.30127,
   https://arxiv.org/abs/2606.30127. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Relation.Termination
public import Mathlib.ModelTheory.Syntax
public import Papers.arxiv_2606_30127.AbsolutePositiveness

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Term Rewrite Systems, Reduction Orders, and Polynomial Interpretations

This module formalizes term rewrite systems over first-order signatures (`FirstOrder.Language`
and `FirstOrder.Language.Term` from `Mathlib.ModelTheory.Syntax`), reduction orders and
termination (`Relation.Terminating` from `Cslib.Foundations.Relation.Termination`), and
weakly/strictly monotonic polynomial interpretations over `ℕ` as used in Sections 1–3 of
Carsten Fuhs, "Beyond Absolute Positiveness for Universally Quantified Non-Linear Polynomial
Constraints" (`arXiv:2606.30127`, `main.tex` lines 121–150, 175–216, and 289–363).

## Main definitions

* `RewriteRule`, `TRS`, `Rewrites`: term rewrite rules, term rewrite systems, and the one-step
  rewrite relation closed under substitutions and contexts.
* `IsReductionOrder`: well-founded transitive relation on terms closed under substitutions and
  contexts (`main.tex` lines 176–180).
* `PolyInterpretation`: polynomial interpretation assigning a non-negative integer multivariate
  polynomial to every function symbol, with `IsWeaklyMonotonic`, `IsStrictlyMonotonic`,
  homomorphic term interpretation `evalTerm` (`[t]_A`), and induced relations `gt` (`≻_A`) and
  `ge` (`≽_A`).

## Main results

* `IsReductionOrder.terminating_rewrites`: orienting all rules of a TRS with a reduction order
  proves termination (`Relation.Terminating (Rewrites R)`).
* `PolyInterpretation.isReductionOrder_gt`: every strictly monotonic polynomial interpretation
  induces a reduction order (`main.tex` lines 175–180).
* `PolyInterpretation.terminating_of_absPosFromStrict`: combining strictly monotonic polynomial
  interpretations with the threshold-`μ` case-split absolute positiveness criterion proves
  termination of a TRS.
* `unaryQuadratic_wellDefined_and_strictMono`: Section 3 Step 2 monotonicity criterion for
  unary quadratic interpretations (`main.tex` lines 304–313).
-/

public section

namespace Papers.arxiv_2606_30127

open FirstOrder MvPolynomial

/-! ### Term rewrite systems and reduction orders -/

/-- A term rewrite rule `lhs → rhs` over a first-order signature `L` and variable type `V`. -/
@[ext]
structure RewriteRule (L : FirstOrder.Language) (V : Type*) where
  /-- Left-hand side of the rewrite rule. -/
  lhs : L.Term V
  /-- Right-hand side of the rewrite rule. -/
  rhs : L.Term V

/-- A term rewrite system (TRS) is a set of rewrite rules. -/
abbrev TRS (L : FirstOrder.Language) (V : Type*) := Set (RewriteRule L V)

/-- One-step rewrite relation `→_R` induced by a TRS `R`, closed under substitutions and
contexts. -/
inductive Rewrites {L : FirstOrder.Language} {V : Type*} (R : TRS L V) :
    L.Term V → L.Term V → Prop
  | /-- Root rewrite step: apply a rule under a substitution `σ`. -/
    rule {r : RewriteRule L V} (hr : r ∈ R) (σ : V → L.Term V) :
      Rewrites R (r.lhs.subst σ) (r.rhs.subst σ)
  | /-- Contextual rewrite step: rewrite a single direct subterm of a function application. -/
    cong {n : ℕ} (f : L.Functions n) (ts ts' : Fin n → L.Term V) (i : Fin n)
      (hstep : Rewrites R (ts i) (ts' i)) (heq : ∀ j, j ≠ i → ts j = ts' j) :
      Rewrites R (.func f ts) (.func f ts')

/-- A reduction order `≻` on `L.Term V` (`main.tex`, lines 176–180): a well-founded strict
order (terminating, transitive) closed under substitutions and contexts. -/
structure IsReductionOrder (L : FirstOrder.Language) (V : Type*)
    (gt : L.Term V → L.Term V → Prop) : Prop where
  /-- Well-foundedness of the descending order (no infinite `t₀ ≻ t₁ ≻ ⋯` chains). -/
  terminating : Relation.Terminating gt
  /-- Transitivity of `≻`. -/
  trans : ∀ {s t u}, gt s t → gt t u → gt s u
  /-- Closure under substitutions. -/
  subst_closed : ∀ {s t} (σ : V → L.Term V), gt s t → gt (s.subst σ) (t.subst σ)
  /-- Closure under contexts (one-step congruence). -/
  context_closed : ∀ {n : ℕ} (f : L.Functions n) (ts ts' : Fin n → L.Term V) (i : Fin n),
    gt (ts i) (ts' i) → (∀ j, j ≠ i → ts j = ts' j) → gt (.func f ts) (.func f ts')

/-- Every reduction order is irreflexive. -/
theorem IsReductionOrder.irrefl {L : FirstOrder.Language} {V : Type*}
    {gt : L.Term V → L.Term V → Prop} (hord : IsReductionOrder L V gt) (t : L.Term V) :
    ¬ gt t t :=
  hord.terminating.irrefl.irrefl t

/-- If a reduction order orients every rule of a TRS `R`, then `Rewrites R` is contained in it. -/
theorem IsReductionOrder.rewrites_le {L : FirstOrder.Language} {V : Type*}
    {gt : L.Term V → L.Term V → Prop} (hord : IsReductionOrder L V gt) {R : TRS L V}
    (horient : ∀ r ∈ R, gt r.lhs r.rhs) :
    Rewrites R ≤ gt := by
  intro s t hst
  induction hst with
  | rule hr σ =>
    exact hord.subst_closed σ (horient _ hr)
  | cong f ts ts' i _ heq ih =>
    exact hord.context_closed f ts ts' i ih heq

/-- Standard termination theorem via reduction orders (`main.tex`, lines 175–180):
if a reduction order orients every rule of `R`, then `Rewrites R` is terminating. -/
theorem IsReductionOrder.terminating_rewrites {L : FirstOrder.Language} {V : Type*}
    {gt : L.Term V → L.Term V → Prop} (hord : IsReductionOrder L V gt) {R : TRS L V}
    (horient : ∀ r ∈ R, gt r.lhs r.rhs) :
    Relation.Terminating (Rewrites R) :=
  hord.terminating.of_le (hord.rewrites_le horient)

/-! ### Polynomial interpretations over `ℕ` -/

/-- A polynomial interpretation `𝒜` of a signature `L` into polynomial functions over `ℕ`
(`main.tex`, lines 126–128, 187–205, 301–313, 420–422): each `k`-ary function symbol `f` is
mapped to an integer multivariate polynomial `f_𝒜 ∈ ℤ[x₁, …, xₖ]` that is non-negative on `ℕᵏ`. -/
structure PolyInterpretation (L : FirstOrder.Language) where
  /-- Polynomial assigned to each `k`-ary function symbol. -/
  interp : ∀ {k : ℕ}, L.Functions k → MvPolynomial (Fin k) ℤ
  /-- Well-definedness on `ℕ`: every symbol interpretation takes non-negative values on `ℕᵏ`. -/
  nonneg : ∀ {k : ℕ} (f : L.Functions k), IsNonnegOnNat (interp f)

namespace PolyInterpretation

/-- Weak monotonicity of a polynomial interpretation in every argument over `ℕ`. -/
def IsWeaklyMonotonic {L : FirstOrder.Language} (A : PolyInterpretation L) : Prop :=
  ∀ {k : ℕ} (f : L.Functions k) (i : Fin k) (x y : Fin k → ℕ),
    y i ≤ x i → (∀ j, j ≠ i → x j = y j) →
      evalNat (A.interp f) y ≤ evalNat (A.interp f) x

/-- Strict monotonicity of a polynomial interpretation in every argument over `ℕ`
(`main.tex`, lines 176, 187, 308–313). -/
def IsStrictlyMonotonic {L : FirstOrder.Language} (A : PolyInterpretation L) : Prop :=
  ∀ {k : ℕ} (f : L.Functions k) (i : Fin k) (x y : Fin k → ℕ),
    y i < x i → (∀ j, j ≠ i → x j = y j) →
      evalNat (A.interp f) y < evalNat (A.interp f) x

/-- Semantic characterization of `IsStrictlyMonotonic`. -/
theorem isStrictlyMonotonic_iff {L : FirstOrder.Language} (A : PolyInterpretation L) :
    A.IsStrictlyMonotonic ↔
      ∀ {k : ℕ} (f : L.Functions k) (i : Fin k) (x y : Fin k → ℕ),
        y i < x i → (∀ j, j ≠ i → x j = y j) →
          evalNat (A.interp f) y < evalNat (A.interp f) x := by
  rfl

/-- Apply strict monotonicity to a specific symbol and coordinate. -/
theorem IsStrictlyMonotonic.apply {L : FirstOrder.Language} {A : PolyInterpretation L}
    (hA : A.IsStrictlyMonotonic) {k : ℕ} (f : L.Functions k) (i : Fin k) (x y : Fin k → ℕ)
    (hyx : y i < x i) (heq : ∀ j, j ≠ i → x j = y j) :
    evalNat (A.interp f) y < evalNat (A.interp f) x :=
  hA f i x y hyx heq

/-- Every strictly monotonic polynomial interpretation is weakly monotonic. -/
theorem IsStrictlyMonotonic.toWeaklyMonotonic {L : FirstOrder.Language}
    {A : PolyInterpretation L} (hA : A.IsStrictlyMonotonic) : A.IsWeaklyMonotonic := by
  intro k f i x y hle heq
  rcases eq_or_lt_of_le hle with hxy | hlt
  · have hfun : x = y := by
      funext j
      by_cases hji : j = i
      · subst hji
        exact hxy.symm
      · exact heq j hji
    rw [hfun]
  · exact le_of_lt (hA f i x y hlt heq)

/-- Homomorphic extension `[t]_𝒜` of a polynomial interpretation `𝒜` from function symbols to
terms (`main.tex`, lines 196–205): `[x]_𝒜 = x` and
`[f(t₁, …, tₖ)]_𝒜 = f_𝒜([t₁]_𝒜, …, [tₖ]_𝒜)`. -/
noncomputable def evalTerm {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) : L.Term V → MvPolynomial V ℤ
  | .var v => X v
  | .func f ts => MvPolynomial.aeval (fun i ↦ A.evalTerm (ts i)) (A.interp f)

@[simp]
theorem evalTerm_var {L : FirstOrder.Language} {V : Type*} (A : PolyInterpretation L) (v : V) :
    A.evalTerm (.var v) = X v := by
  rfl

@[simp]
theorem evalTerm_func {L : FirstOrder.Language} {V : Type*} (A : PolyInterpretation L)
    {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term V) :
    A.evalTerm (.func f ts) = MvPolynomial.aeval (fun i ↦ A.evalTerm (ts i)) (A.interp f) := by
  rfl

/-- Every term interpreted under `A` evaluates to a non-negative integer at every natural-number
assignment. -/
theorem evalTerm_nonneg {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (t : L.Term V) : IsNonnegOnNat (A.evalTerm t) := by
  induction t with
  | var v =>
    rw [isNonnegOnNat_iff]
    intro α
    simp
  | func f ts ih =>
    rw [isNonnegOnNat_iff]
    intro α
    let y : Fin _ → ℕ := fun i ↦ (evalNat (A.evalTerm (ts i)) α).toNat
    have hy : ∀ i, (y i : ℤ) = evalNat (A.evalTerm (ts i)) α := by
      intro i
      exact Int.toNat_of_nonneg ((ih i).nonneg α)
    rw [evalTerm_func, evalNat_aeval_of_eq (A.interp f) _ α y hy]
    exact (A.nonneg f).nonneg y

/-- Evaluating `[f(t₁, …, tₖ)]_𝒜` at `α` agrees with evaluating `f_𝒜` at the natural-number
values of `[t_i]_𝒜(α)`. -/
theorem evalNat_evalTerm_func {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) {k : ℕ} (f : L.Functions k) (ts : Fin k → L.Term V)
    (α : V → ℕ) :
    evalNat (A.evalTerm (.func f ts)) α =
      evalNat (A.interp f) (fun i ↦ (evalNat (A.evalTerm (ts i)) α).toNat) := by
  rw [evalTerm_func]
  exact evalNat_aeval_of_eq (A.interp f) _ α _ fun i ↦
    Int.toNat_of_nonneg ((A.evalTerm_nonneg (ts i)).nonneg α)

/-- Polynomial-level substitution lemma: `[t σ]_𝒜 = aeval (fun v ↦ [σ v]_𝒜) [t]_𝒜`. -/
theorem evalTerm_subst {L : FirstOrder.Language} {V W : Type*}
    (A : PolyInterpretation L) (t : L.Term V) (σ : V → L.Term W) :
    A.evalTerm (t.subst σ) = MvPolynomial.aeval (fun v ↦ A.evalTerm (σ v)) (A.evalTerm t) := by
  induction t with
  | var v =>
    simp
  | func f ts ih =>
    simp only [FirstOrder.Language.Term.subst, evalTerm_func]
    have hcomp :
        (MvPolynomial.aeval (R := ℤ) fun i ↦ A.evalTerm ((ts i).subst σ)).toRingHom =
        (MvPolynomial.aeval (R := ℤ) fun v ↦ A.evalTerm (σ v)).toRingHom.comp
          (MvPolynomial.aeval (R := ℤ) fun i ↦ A.evalTerm (ts i)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        simp [ih i]
    exact DFunLike.congr_fun hcomp (A.interp f)

/-- Value-level substitution lemma for `evalTerm`. -/
theorem evalNat_evalTerm_subst {L : FirstOrder.Language} {V W : Type*}
    (A : PolyInterpretation L) (t : L.Term V) (σ : V → L.Term W) (α : W → ℕ) :
    evalNat (A.evalTerm (t.subst σ)) α =
      evalNat (A.evalTerm t) (fun v ↦ (evalNat (A.evalTerm (σ v)) α).toNat) := by
  rw [A.evalTerm_subst t σ]
  exact evalNat_aeval_of_eq (A.evalTerm t) _ α _ fun v ↦
    Int.toNat_of_nonneg ((A.evalTerm_nonneg (σ v)).nonneg α)

/-- Strict term order `s ≻_𝒜 t` induced by a polynomial interpretation `𝒜`
(`main.tex`, lines 134–139, 213–216). -/
def gt {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (s t : L.Term V) : Prop :=
  IsPosOnNat (A.evalTerm s - A.evalTerm t)

/-- Semantic characterization of `A.gt s t` as `IsPosOnNat (A.evalTerm s - A.evalTerm t)`. -/
theorem gt_iff_isPosOnNat {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (s t : L.Term V) :
    A.gt s t ↔ IsPosOnNat (A.evalTerm s - A.evalTerm t) := by
  rfl

/-- Weak term order `s ≽_𝒜 t` induced by a polynomial interpretation `𝒜`
(`main.tex`, lines 134–139, 315–318). -/
def ge {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (s t : L.Term V) : Prop :=
  IsNonnegOnNat (A.evalTerm s - A.evalTerm t)

/-- Characterization of `A.gt s t` via pointwise inequality on `ℕ`. -/
theorem gt_iff {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (s t : L.Term V) :
    A.gt s t ↔ ∀ α : V → ℕ, evalNat (A.evalTerm t) α < evalNat (A.evalTerm s) α := by
  rw [gt, isPosOnNat_iff]
  constructor <;> intro h α
  · have hα := h α
    rw [evalNat_sub] at hα
    linarith
  · rw [evalNat_sub]
    linarith [h α]

/-- Characterization of `A.ge s t` via pointwise inequality on `ℕ`. -/
theorem ge_iff {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (s t : L.Term V) :
    A.ge s t ↔ ∀ α : V → ℕ, evalNat (A.evalTerm t) α ≤ evalNat (A.evalTerm s) α := by
  rw [ge, isNonnegOnNat_iff]
  constructor <;> intro h α
  · have hα := h α
    rw [evalNat_sub] at hα
    linarith
  · rw [evalNat_sub]
    linarith [h α]

/-- Equivalence `[s]_𝒜 > [t]_𝒜 ↔ [s]_𝒜 ≥ [t]_𝒜 + 1` over `ℕ`
(`main.tex`, Section 3 Step 3, lines 317–318). -/
theorem gt_iff_ge_add_one {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (s t : L.Term V) :
    A.gt s t ↔ IsNonnegOnNat (A.evalTerm s - (A.evalTerm t + 1)) := by
  rw [gt, isPosOnNat_iff_sub_one_nonneg]
  have heq : A.evalTerm s - A.evalTerm t - 1 = A.evalTerm s - (A.evalTerm t + 1) := by ring
  rw [heq]

/-- Weak order `A.ge` is closed under substitutions. -/
theorem ge_subst_closed {L : FirstOrder.Language} {V W : Type*}
    (A : PolyInterpretation L) {s t : L.Term V} (σ : V → L.Term W) (h : A.ge s t) :
    A.ge (s.subst σ) (t.subst σ) := by
  rw [ge_iff] at h ⊢
  intro α
  rw [A.evalNat_evalTerm_subst s σ α, A.evalNat_evalTerm_subst t σ α]
  exact h _

/-- Weak order `A.ge` is closed under contexts when `A` is weakly monotonic. -/
theorem ge_context_closed {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (hA : A.IsWeaklyMonotonic)
    {n : ℕ} (f : L.Functions n) (ts ts' : Fin n → L.Term V) (i : Fin n)
    (hstep : A.ge (ts i) (ts' i)) (heq : ∀ j, j ≠ i → ts j = ts' j) :
    A.ge (.func f ts) (.func f ts') := by
  rw [ge_iff] at hstep ⊢
  intro α
  rw [A.evalNat_evalTerm_func f ts α, A.evalNat_evalTerm_func f ts' α]
  refine hA f i _ _ ?_ ?_
  · have hle := hstep α
    have hnn := (A.evalTerm_nonneg (ts' i)).nonneg α
    omega
  · intro j hj
    rw [heq j hj]

/-- Every strictly monotonic polynomial interpretation `A` over `ℕ` induces a reduction order
`A.gt` on `L.Term V` (`main.tex`, lines 175–180). -/
theorem isReductionOrder_gt {L : FirstOrder.Language} (A : PolyInterpretation L)
    (hA : A.IsStrictlyMonotonic) (V : Type*) : IsReductionOrder L V A.gt where
  terminating := by
    let meas : L.Term V → ℕ := fun t ↦ (evalNat (A.evalTerm t) (fun _ ↦ 0)).toNat
    have hlt : ∀ a b : L.Term V, A.gt b a → meas a < meas b := by
      intro a b hba
      have hval := (A.gt_iff b a).mp hba (fun _ ↦ 0)
      have hnna := (A.evalTerm_nonneg a).nonneg (fun _ ↦ 0)
      have hnnb := (A.evalTerm_nonneg b).nonneg (fun _ ↦ 0)
      dsimp only [meas]
      omega
    exact Subrelation.wf (r := InvImage (· < ·) meas) (fun h ↦ hlt _ _ h)
      (InvImage.wf meas wellFounded_lt)
  trans := by
    intro s t u hst htu
    rw [gt_iff] at hst htu ⊢
    intro α
    exact lt_trans (htu α) (hst α)
  subst_closed := by
    intro s t σ hst
    rw [gt_iff] at hst ⊢
    intro α
    rw [A.evalNat_evalTerm_subst s σ α, A.evalNat_evalTerm_subst t σ α]
    exact hst _
  context_closed := by
    intro n f ts ts' i hstep heq
    rw [gt_iff] at hstep ⊢
    intro α
    rw [A.evalNat_evalTerm_func f ts α, A.evalNat_evalTerm_func f ts' α]
    refine hA f i _ _ ?_ ?_
    · have hlt := hstep α
      have hnn := (A.evalTerm_nonneg (ts' i)).nonneg α
      omega
    · intro j hj
      rw [heq j hj]

/-- If a strictly monotonic polynomial interpretation orients every rule of `R`, then `R` is
terminating. -/
theorem terminating_of_gt {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (hA : A.IsStrictlyMonotonic) {R : TRS L V}
    (horient : ∀ r ∈ R, A.gt r.lhs r.rhs) :
    Relation.Terminating (Rewrites R) :=
  (A.isReductionOrder_gt hA V).terminating_rewrites horient

/-- Termination criterion combining a strictly monotonic polynomial interpretation with the
threshold-`μ` case-split absolute positiveness criterion (`main.tex`, Sections 2–3). -/
theorem terminating_of_absPosFromStrict {L : FirstOrder.Language} {V : Type*}
    (A : PolyInterpretation L) (hA : A.IsStrictlyMonotonic) {R : TRS L V}
    (hcrit : ∀ r ∈ R, ∃ μ : ℕ, IsAbsPosFromStrict μ (A.evalTerm r.lhs - A.evalTerm r.rhs)) :
    Relation.Terminating (Rewrites R) := by
  refine A.terminating_of_gt hA fun r hr ↦ ?_
  obtain ⟨μ, hμ⟩ := hcrit r hr
  exact hμ.isPosOnNat

end PolyInterpretation

/-! ### Section 3 Step 2 monotonicity condition for unary quadratics -/

/-- A unary quadratic integer polynomial `a₀ + a₁ x + a₂ x²` (`main.tex`, Section 3 Step 1–2,
lines 304–313). -/
noncomputable def unaryQuadratic (a₀ a₁ a₂ : ℤ) : MvPolynomial (Fin 1) ℤ :=
  C a₀ + C a₁ * X 0 + C a₂ * X 0 ^ 2

@[simp]
theorem evalNat_unaryQuadratic (a₀ a₁ a₂ : ℤ) (x : Fin 1 → ℕ) :
    evalNat (unaryQuadratic a₀ a₁ a₂) x = a₀ + a₁ * (x 0 : ℤ) + a₂ * (x 0 : ℤ) ^ 2 := by
  simp [unaryQuadratic]

/-- Section 3 Step 2 (`main.tex`, lines 304–313): for a unary quadratic polynomial
`p(x) = a₀ + a₁ x + a₂ x²`, the parameter constraints `a₀, a₁, a₂ ≥ 0` guarantee
well-definedness on `ℕ`, and additionally `a₁ + a₂ ≥ 1` guarantees strict monotonicity on `ℕ`. -/
theorem unaryQuadratic_wellDefined_and_strictMono (a₀ a₁ a₂ : ℤ)
    (ha0 : 0 ≤ a₀) (ha1 : 0 ≤ a₁) (ha2 : 0 ≤ a₂) (hmono : 1 ≤ a₁ + a₂) :
    IsNonnegOnNat (unaryQuadratic a₀ a₁ a₂) ∧
      ∀ x y : ℕ, y < x →
        evalNat (unaryQuadratic a₀ a₁ a₂) ![y] < evalNat (unaryQuadratic a₀ a₁ a₂) ![x] := by
  refine ⟨?_, ?_⟩
  · apply IsAbsPosWeak.isNonnegOnNat
    rw [unaryQuadratic]
    exact ((isAbsPosWeak_C ha0).add ((isAbsPosWeak_C ha1).mul (isAbsPosWeak_X 0))).add
      ((isAbsPosWeak_C ha2).mul ((isAbsPosWeak_X 0).pow 2))
  · intro x y hyx
    simp only [evalNat_unaryQuadratic, Matrix.cons_val_zero]
    have hxy_pos : (1 : ℤ) ≤ (x : ℤ) - (y : ℤ) := by omega
    have hxy_sum : (1 : ℤ) ≤ (x : ℤ) + (y : ℤ) := by omega
    have hdiff :
        (a₀ + a₁ * (x : ℤ) + a₂ * (x : ℤ) ^ 2) - (a₀ + a₁ * (y : ℤ) + a₂ * (y : ℤ) ^ 2) =
          ((x : ℤ) - (y : ℤ)) * (a₁ + a₂ * ((x : ℤ) + (y : ℤ))) := by
      ring
    have hfac : (1 : ℤ) ≤ a₁ + a₂ * ((x : ℤ) + (y : ℤ)) := by
      have hmul : a₂ ≤ a₂ * ((x : ℤ) + (y : ℤ)) := by nlinarith
      linarith
    have hprod : (1 : ℤ) ≤ ((x : ℤ) - (y : ℤ)) * (a₁ + a₂ * ((x : ℤ) + (y : ℤ))) := by
      nlinarith
    linarith

end Papers.arxiv_2606_30127
