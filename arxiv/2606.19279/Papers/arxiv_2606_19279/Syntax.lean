module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19279.Monads

/-!
# Categorical, Logical, Domain, and Grammatical Layers of NeSyCat Torch

This module formalizes Section 3.1 (`\label{sec:layer-categorical-logical}`, lines 177–244) and
the grammatical layer of Section 3.2 (`\label{sec:layer-grammatical}`, lines 246–281 and
317–320) of Daniel Romero Schellhorn, Till Mossakowski, and Björn Gehrke, *NeSyCat Torch: A
Differentiable Tensor Implementation of Categorical Semantics for Neurosymbolic Learning*
(`arXiv:2606.19279v1`).

## Main declarations

- **Logical layer**: `liftUnaryConn`, `liftBinaryConn`, `liftNaryConn`, `liftBinaryConn_comm`,
  `liftAnd_comm`, `liftOr_comm`, `forallListQuant`, `existsListQuant`, `forallListQuant_perm`,
  `existsListQuant_perm`, `forallFinsetQuant`, `existsFinsetQuant`, `forallFinsetQuant_tens_true`,
  `forallFinsetQuant_dist_true`, `existsFinsetQuant_tens_false`, `existsFinsetQuant_dist_true`.
- **Domain layer (Definitions 2–3)**: `SymbolKind`, `TarskiType`, `ExprType`, `BoolConn`,
  `DomainSignature`, `HList`, `bindHList`, `DomainInterpretation`, `interpTarskiType`,
  `interpExprType`, `Valuation`.
- **Grammar**: `Var`, `Term`, `TarskiTermList`,
  `MonadicTermList`, `MonadicBindList`, `TarskiFormula`, `MonadicFormula`,
  `MonadicTermList.toBindList`, `TarskiTermList.prefixVars`, `Term.doSingle`, `Term.doTwo`,
  `Term.doUnaryConn`, `Term.doBinaryConn`, `Term.ullerCompute`, `Term.ullerComputeNesy`,
  `Term.liftFunTarski`, `Term.liftFunKleisli`, `Term.liftRelTarski`, `Term.liftRelKleisli`.

## Source correspondence

- `nesy2026-paper.tex`: Section 3.1 (lines 177–244,
  Definitions 2–3) and Section 3.2 (lines 246–281 and 317–320).

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open CategoryTheory

namespace Papers.arxiv_2606_19279

universe v

/-! ### 1. Logical Layer: Truth Values $\Omega = \mathbb{B}$, Connectives, and Quantifiers -/

section LogicalLayer

/-- Lift a unary Boolean connective $\mathrm{op} : \mathbb{B} \to \mathbb{B}$ to
$\mathcal{M}\,\Omega$ via bind and return (Section 3.1 (ii), lines 192–194). -/
def liftUnaryConn {M : Type → Type v} [Monad M] (op : Bool → Bool) (m : M Bool) : M Bool :=
  m >>= fun b ↦ pure (op b)
lemma liftUnaryConn_def {M : Type → Type v} [Monad M] :
    (liftUnaryConn (M := M)) = fun op m ↦ (m >>= fun b ↦ pure (op b)) := (rfl)
@[simp, grind =] lemma liftUnaryConn_apply {M : Type → Type v} [Monad M] (op : Bool → Bool)
    (m : M Bool) : liftUnaryConn op m = (m >>= fun b ↦ pure (op b)) := (rfl)

/-- Lift a binary Boolean connective $\mathrm{op} : \mathbb{B} \to \mathbb{B} \to \mathbb{B}$
to $\mathcal{M}\,\mathbb{B}$ via bind and return (Section 3.1 (ii), lines 192–194). -/
def liftBinaryConn {M : Type → Type v} [Monad M] (op : Bool → Bool → Bool)
    (m₁ m₂ : M Bool) : M Bool :=
  m₁ >>= fun b₁ ↦ m₂ >>= fun b₂ ↦ pure (op b₁ b₂)
lemma liftBinaryConn_def {M : Type → Type v} [Monad M] :
    (liftBinaryConn (M := M)) = fun op m₁ m₂ ↦
      (m₁ >>= fun b₁ ↦ m₂ >>= fun b₂ ↦ pure (op b₁ b₂)) := (rfl)
@[simp, grind =] lemma liftBinaryConn_apply {M : Type → Type v} [Monad M]
    (op : Bool → Bool → Bool) (m₁ m₂ : M Bool) :
    liftBinaryConn op m₁ m₂ = (m₁ >>= fun b₁ ↦ m₂ >>= fun b₂ ↦ pure (op b₁ b₂)) := (rfl)

/-- Lift a $k$-ary Boolean connective $\mathrm{op} : \mathbb{B}^k \to \mathbb{B}$ to
$(\mathcal{M}\,\mathbb{B})^k$ by recursion on $k$ (Section 3.1 (ii), lines 190–194). -/
def liftNaryConn {M : Type → Type v} [Monad M] :
    {k : ℕ} → ((Fin k → Bool) → Bool) → (Fin k → M Bool) → M Bool
  | 0, op, _ => pure (op Fin.elim0)
  | _ + 1, op, ms =>
      ms 0 >>= fun b ↦ liftNaryConn (fun bs ↦ op (Fin.cons b bs)) (fun i ↦ ms i.succ)

lemma liftNaryConn_succ {M : Type → Type v} [Monad M] {k : ℕ}
    (op : (Fin (k + 1) → Bool) → Bool) (ms : Fin (k + 1) → M Bool) :
    liftNaryConn op ms =
      (ms 0 >>= fun b ↦ liftNaryConn (fun bs ↦ op (Fin.cons b bs)) (fun i ↦ ms i.succ)) :=
  (rfl)
@[simp, grind =] lemma liftNaryConn_zero {M : Type → Type v} [Monad M]
    (op : (Fin 0 → Bool) → Bool) (ms : Fin 0 → M Bool) :
    liftNaryConn op ms = pure (op Fin.elim0) := (rfl)
@[simp, grind =] lemma liftNaryConn_one {M : Type → Type v} [Monad M]
    (op : (Fin 1 → Bool) → Bool) (ms : Fin 1 → M Bool) :
    liftNaryConn op ms = liftUnaryConn (fun b ↦ op (fun _ ↦ b)) (ms 0) := by
  change (ms 0 >>= fun b ↦ pure (op (Fin.cons b Fin.elim0))) =
    (ms 0 >>= fun b ↦ pure (op (fun _ ↦ b)))
  congr 1; funext b; congr 2; funext i; fin_cases i; rfl
@[simp, grind =] lemma liftNaryConn_two {M : Type → Type v} [Monad M]
    (op : (Fin 2 → Bool) → Bool) (ms : Fin 2 → M Bool) :
    liftNaryConn op ms = liftBinaryConn (fun b₁ b₂ ↦ op ![b₁, b₂]) (ms 0) (ms 1) := by
  change (ms 0 >>= fun b₁ ↦ ms 1 >>= fun b₂ ↦
      pure (op (Fin.cons b₁ (Fin.cons b₂ Fin.elim0)))) =
    (ms 0 >>= fun b₁ ↦ ms 1 >>= fun b₂ ↦ pure (op ![b₁, b₂]))
  congr 1

/-- In any commutative monad $\mathcal{M}$, every commutative Boolean connective remains
commutative under its monadic reading (Section 3.2, lines 317–320). -/
theorem liftBinaryConn_comm {M : Type → Type v} [Monad M] [CommMonad M]
    (op : Bool → Bool → Bool) (hop : ∀ a b, op a b = op b a) (m₁ m₂ : M Bool) :
    liftBinaryConn op m₁ m₂ = liftBinaryConn op m₂ m₁ := by
  rw [liftBinaryConn_apply, liftBinaryConn_apply, CommMonad.bind_comm]
  congr 1; funext b₂; congr 1; funext b₁; rw [hop b₁ b₂]

/-- Monadic conjunction $\wedge$ is commutative on any commutative monad
(Section 3.2, lines 317–320). -/
theorem liftAnd_comm {M : Type → Type v} [Monad M] [CommMonad M] (m₁ m₂ : M Bool) :
    liftBinaryConn Bool.and m₁ m₂ = liftBinaryConn Bool.and m₂ m₁ :=
  liftBinaryConn_comm Bool.and Bool.and_comm m₁ m₂

/-- Monadic disjunction $\vee$ is commutative on any commutative monad
(Section 3.2, lines 317–320). -/
theorem liftOr_comm {M : Type → Type v} [Monad M] [CommMonad M] (m₁ m₂ : M Bool) :
    liftBinaryConn Bool.or m₁ m₂ = liftBinaryConn Bool.or m₂ m₁ :=
  liftBinaryConn_comm Bool.or Bool.or_comm m₁ m₂

/-- Finite-domain universal quantifier aggregation $\mathcal{I}(\forall)_D : (D \to
\mathcal{M}\,\mathbb{B}) \to \mathcal{M}\,\mathbb{B}$ over a list of domain elements
(Section 3.1 (ii), lines 196–201). -/
def forallListQuant {M : Type → Type v} [Monad M] {D : Type*} :
    List D → (D → M Bool) → M Bool
  | [], _ => pure true
  | d :: ds, body => body d >>= fun b ↦ forallListQuant ds body >>= fun bs ↦ pure (b && bs)

/-- Finite-domain existential quantifier aggregation $\mathcal{I}(\exists)_D : (D \to
\mathcal{M}\,\mathbb{B}) \to \mathcal{M}\,\mathbb{B}$ over a list of domain elements
(Section 3.1 (ii), lines 196–201). -/
def existsListQuant {M : Type → Type v} [Monad M] {D : Type*} :
    List D → (D → M Bool) → M Bool
  | [], _ => pure false
  | d :: ds, body => body d >>= fun b ↦ existsListQuant ds body >>= fun bs ↦ pure (b || bs)

@[simp, grind =] lemma forallListQuant_nil {M : Type → Type v} [Monad M] {D : Type*}
    (body : D → M Bool) : forallListQuant ([] : List D) body = pure true := (rfl)
@[simp, grind =] lemma forallListQuant_cons {M : Type → Type v} [Monad M] {D : Type*}
    (d : D) (ds : List D) (body : D → M Bool) :
    forallListQuant (d :: ds) body =
      (body d >>= fun b ↦ forallListQuant ds body >>= fun bs ↦ pure (b && bs)) := (rfl)
@[simp, grind =] lemma existsListQuant_nil {M : Type → Type v} [Monad M] {D : Type*}
    (body : D → M Bool) : existsListQuant ([] : List D) body = pure false := (rfl)
@[simp, grind =] lemma existsListQuant_cons {M : Type → Type v} [Monad M] {D : Type*}
    (d : D) (ds : List D) (body : D → M Bool) :
    existsListQuant (d :: ds) body =
      (body d >>= fun b ↦ existsListQuant ds body >>= fun bs ↦ pure (b || bs)) := (rfl)

/-- In any commutative monad $\mathcal{M}$, `forallListQuant` is invariant under list
permutations (Section 3.1 (ii), lines 196–201 and Section 3.2, lines 317–320). -/
theorem forallListQuant_perm {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    (body : D → M Bool) {xs₁ xs₂ : List D} (h : xs₁.Perm xs₂) :
    forallListQuant xs₁ body = forallListQuant xs₂ body := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
      simp only [forallListQuant_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      rw [CommMonad.bind_comm (body y) (body x)]
      congr 1; funext b₂; congr 1; funext b₁; congr 1; funext bs; rw [Bool.and_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- In any commutative monad $\mathcal{M}$, `existsListQuant` is invariant under list
permutations (Section 3.1 (ii), lines 196–201 and Section 3.2, lines 317–320). -/
theorem existsListQuant_perm {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    (body : D → M Bool) {xs₁ xs₂ : List D} (h : xs₁.Perm xs₂) :
    existsListQuant xs₁ body = existsListQuant xs₂ body := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l =>
      simp only [existsListQuant_cons, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      rw [CommMonad.bind_comm (body y) (body x)]
      congr 1; funext b₂; congr 1; funext b₁; congr 1; funext bs; rw [Bool.or_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical order-independent universal quantifier $\mathcal{I}(\forall)_s$ on `s : Finset D`
in a commutative monad `M`, quotient-lifted via `forallListQuant_perm`
(Section 3.1 (ii), lines 196–201). -/
def forallFinsetQuant {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    (s : Finset D) (body : D → M Bool) : M Bool :=
  Quotient.liftOn s.1 (fun l ↦ forallListQuant l body) (fun _ _ h ↦ forallListQuant_perm body h)
lemma forallFinsetQuant_def {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    (s : Finset D) (body : D → M Bool) :
    forallFinsetQuant s body = Quotient.liftOn s.1 (fun l ↦ forallListQuant l body)
      (fun _ _ h ↦ forallListQuant_perm body h) := (rfl)

/-- Canonical order-independent existential quantifier $\mathcal{I}(\exists)_s$ on `s : Finset D`
in a commutative monad `M`, quotient-lifted via `existsListQuant_perm`
(Section 3.1 (ii), lines 196–201). -/
def existsFinsetQuant {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    (s : Finset D) (body : D → M Bool) : M Bool :=
  Quotient.liftOn s.1 (fun l ↦ existsListQuant l body) (fun _ _ h ↦ existsListQuant_perm body h)
lemma existsFinsetQuant_def {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    (s : Finset D) (body : D → M Bool) :
    existsFinsetQuant s body = Quotient.liftOn s.1 (fun l ↦ existsListQuant l body)
      (fun _ _ h ↦ existsListQuant_perm body h) := (rfl)

@[simp, grind =] lemma forallFinsetQuant_empty {M : Type → Type v} [Monad M] [CommMonad M]
    {D : Type*} (body : D → M Bool) :
    forallFinsetQuant (M := M) (∅ : Finset D) body = pure true := (rfl)
@[simp, grind =] lemma existsFinsetQuant_empty {M : Type → Type v} [Monad M] [CommMonad M]
    {D : Type*} (body : D → M Bool) :
    existsFinsetQuant (M := M) (∅ : Finset D) body = pure false := (rfl)

@[simp] lemma forallFinsetQuant_insert {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    [DecidableEq D] {d : D} {s : Finset D} (hd : d ∉ s) (body : D → M Bool) :
    forallFinsetQuant (insert d s) body =
      (body d >>= fun b ↦ forallFinsetQuant s body >>= fun bs ↦ pure (b && bs)) := by
  rw [forallFinsetQuant_def, Finset.insert_val_of_notMem hd]
  rcases s with ⟨m, _⟩; induction m using Quotient.inductionOn with | _ l => rfl

@[simp] lemma existsFinsetQuant_insert {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    [DecidableEq D] {d : D} {s : Finset D} (hd : d ∉ s) (body : D → M Bool) :
    existsFinsetQuant (insert d s) body =
      (body d >>= fun b ↦ existsFinsetQuant s body >>= fun bs ↦ pure (b || bs)) := by
  rw [existsFinsetQuant_def, Finset.insert_val_of_notMem hd]
  rcases s with ⟨m, _⟩; induction m using Quotient.inductionOn with | _ l => rfl

@[simp] lemma forallFinsetQuant_singleton {M : Type → Type v} [Monad M] [CommMonad M]
    {D : Type*} (d : D) (body : D → M Bool) :
    forallFinsetQuant ({d} : Finset D) body = body d := by
  rw [forallFinsetQuant_def, Finset.singleton_val]
  change forallListQuant [d] body = body d; simp [bind_pure]

@[simp] lemma existsFinsetQuant_singleton {M : Type → Type v} [Monad M] [CommMonad M]
    {D : Type*} (d : D) (body : D → M Bool) :
    existsFinsetQuant ({d} : Finset D) body = body d := by
  rw [existsFinsetQuant_def, Finset.singleton_val]
  change existsListQuant [d] body = body d; simp [bind_pure]

/-- Universal quantifier over `Finset.univ` on a `Fintype D` equals `forallListQuant` on any
duplicate-free list covering `D`. -/
lemma forallFinsetQuant_univ {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    [Fintype D] (l : List D) (hl : l.Nodup) (hmem : ∀ d : D, d ∈ l) (body : D → M Bool) :
    forallFinsetQuant (Finset.univ : Finset D) body = forallListQuant l body := by
  classical
  have huniv : l.toFinset = (Finset.univ : Finset D) := by ext d; simp [hmem d]
  have hval : (Finset.univ : Finset D).val = (l : Multiset D) := by
    rw [← huniv]; simp [List.dedup_eq_self.mpr hl]
  rw [forallFinsetQuant_def, hval]; rfl

/-- Existential quantifier over `Finset.univ` on a `Fintype D` equals `existsListQuant` on any
duplicate-free list covering `D`. -/
lemma existsFinsetQuant_univ {M : Type → Type v} [Monad M] [CommMonad M] {D : Type*}
    [Fintype D] (l : List D) (hl : l.Nodup) (hmem : ∀ d : D, d ∈ l) (body : D → M Bool) :
    existsFinsetQuant (Finset.univ : Finset D) body = existsListQuant l body := by
  classical
  have huniv : l.toFinset = (Finset.univ : Finset D) := by ext d; simp [hmem d]
  have hval : (Finset.univ : Finset D).val = (l : Multiset D) := by
    rw [← huniv]; simp [List.dedup_eq_self.mpr hl]
  rw [existsFinsetQuant_def, hval]; rfl

private lemma tens_bind_bool_and_true (a b : Tens Bool) :
    (a >>= fun x ↦ b >>= fun y ↦ pure (x && y)) true = a true * b true := by
  simp_rw [Tens.bind_def, Tens.bind_apply_fintype]; simp [Tens.pure_def, Tens.pure_apply]

private lemma tens_bind_bool_or_false (a b : Tens Bool) :
    (a >>= fun x ↦ b >>= fun y ↦ pure (x || y)) false = a false * b false := by
  simp_rw [Tens.bind_def, Tens.bind_apply_fintype]; simp [Tens.pure_def, Tens.pure_apply]

private lemma dist_bind_bool_and_true (a b : Dist Bool) :
    (a >>= fun x ↦ b >>= fun y ↦ pure (x && y)) true = a true * b true := by
  simp_rw [Dist.bind_def, Dist.bind_apply_fintype]
  simp [Dist.pure_def, Dist.pure_apply, mul_comm]

private lemma dist_bind_bool_or_false (a b : Dist Bool) :
    (a >>= fun x ↦ b >>= fun y ↦ pure (x || y)) false = a false * b false := by
  simp_rw [Dist.bind_def, Dist.bind_apply_fintype]
  simp [Dist.pure_def, Dist.pure_apply, mul_comm]

/-- Closed product formula for `forallFinsetQuant` in `Tens`:
$\mathcal{I}(\forall)_s(w)(\mathbf{True}) = \prod_{d \in s} w(d)(\mathbf{True})$. -/
theorem forallFinsetQuant_tens_true {D : Type*} (s : Finset D) (w : D → Tens Bool) :
    forallFinsetQuant s w true = ∏ d ∈ s, w d true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tens.pure_def, Tens.pure_apply]
  | @insert d s hd ih =>
      rw [forallFinsetQuant_insert hd, tens_bind_bool_and_true, ih, Finset.prod_insert hd]

/-- Closed product formula for `forallFinsetQuant` in `Dist`:
$\mathcal{I}(\forall)_s(\rho)(\mathbf{True}) = \prod_{d \in s} \rho(d)(\mathbf{True})$. -/
theorem forallFinsetQuant_dist_true {D : Type*} (s : Finset D) (ρ : D → Dist Bool) :
    forallFinsetQuant s ρ true = ∏ d ∈ s, ρ d true := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Dist.pure_def, Dist.pure_apply]
  | @insert d s hd ih =>
      rw [forallFinsetQuant_insert hd, dist_bind_bool_and_true, ih, Finset.prod_insert hd]

/-- Closed product formula for `existsFinsetQuant` in `Tens`:
$\mathcal{I}(\exists)_s(w)(\mathbf{False}) = \prod_{d \in s} w(d)(\mathbf{False})$. -/
theorem existsFinsetQuant_tens_false {D : Type*} (s : Finset D) (w : D → Tens Bool) :
    existsFinsetQuant s w false = ∏ d ∈ s, w d false := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Tens.pure_def, Tens.pure_apply]
  | @insert d s hd ih =>
      rw [existsFinsetQuant_insert hd, tens_bind_bool_or_false, ih, Finset.prod_insert hd]

/-- Closed product formula for `existsFinsetQuant` in `Dist`:
$\mathcal{I}(\exists)_s(\rho)(\mathbf{True}) =
1 - \prod_{d \in s} (1 - \rho(d)(\mathbf{True}))$. -/
theorem existsFinsetQuant_dist_true {D : Type*} (s : Finset D) (ρ : D → Dist Bool) :
    existsFinsetQuant s ρ true = 1 - ∏ d ∈ s, (1 - ρ d true) := by
  classical
  have hfalse : ∀ t : Finset D, existsFinsetQuant t ρ false = ∏ d ∈ t, ρ d false := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [Dist.pure_def, Dist.pure_apply]
    | @insert d t hd ih =>
        rw [existsFinsetQuant_insert hd, dist_bind_bool_or_false, ih, Finset.prod_insert hd]
  have hprod : (∏ d ∈ s, ρ d false) = ∏ d ∈ s, (1 - ρ d true) :=
    Finset.prod_congr rfl (fun d _ ↦ Dist.apply_false_eq_one_sub_true (ρ d))
  linarith [hfalse s, hprod, (existsFinsetQuant s ρ).apply_false_eq_one_sub_true]

end LogicalLayer

/-! ### 2. Domain Signatures $\Sigma$ and Domain Interpretations $\mathcal{I}$
(Definitions 2–3) -/

section DomainLayer

/-- The three kinds of function and relation symbols in $\Sigma$: `tarski`, `kleisli`, and `nesy`
(Section 3.1, Definition 2, lines 203–219). -/
inductive SymbolKind : Type where
  | tarski : SymbolKind | kleisli : SymbolKind | nesy : SymbolKind
  deriving DecidableEq, Repr

/-- Tarskian ($\bigcirc$-free) types over `Dom`: domain sort $S \in \mathrm{Dom}$ or truth $\tau$
(Section 3.1, Definition 2 and Section 3.2, line 250). -/
inductive TarskiType (Dom : Type) : Type where
  | dom (s : Dom) : TarskiType Dom | truv : TarskiType Dom
  deriving DecidableEq, Repr

/-- Expression result types over `Dom`: Tarskian ($S, \tau$) or monadic
($\bigcirc S, \bigcirc\tau$) (Section 3.2, lines 250–265). -/
inductive ExprType (Dom : Type) : Type where
  | tarski (t : TarskiType Dom) : ExprType Dom | monadic (t : TarskiType Dom) : ExprType Dom
  deriving DecidableEq, Repr

/-- Standard Boolean connectives $\mathrm{Conn} = \{\neg, \wedge, \vee, \rightarrow,
\leftrightarrow\}$ serving as the default connective alphabet
(Section 3.1 (ii), lines 188–190). -/
inductive BoolConn : Type where
  | neg : BoolConn | and : BoolConn | or : BoolConn | imp : BoolConn | iff : BoolConn
  deriving DecidableEq, Repr

namespace BoolConn

/-- Arity $\mathrm{ari}(*) \in \mathbb{N}$ of a standard Boolean connective
(Section 3.1 (ii), line 190). -/
abbrev ari : BoolConn → ℕ
  | .neg => 1 | .and => 2 | .or => 2 | .imp => 2 | .iff => 2

/-- Standard Boolean interpretation $\mathcal{I}(*) : \mathbb{B}^{\mathrm{ari}(*)} \to \mathbb{B}$
(Section 3.1 (ii), lines 188–190). -/
def eval : (c : BoolConn) → (Fin c.ari → Bool) → Bool
  | .neg, bs => !(bs 0) | .and, bs => bs 0 && bs 1 | .or, bs => bs 0 || bs 1
  | .imp, bs => !(bs 0) || bs 1 | .iff, bs => bs 0 == bs 1

@[simp, grind =] lemma eval_neg (bs : Fin 1 → Bool) : eval .neg bs = !(bs 0) := (rfl)
@[simp, grind =] lemma eval_and (bs : Fin 2 → Bool) : eval .and bs = (bs 0 && bs 1) := (rfl)
@[simp, grind =] lemma eval_or (bs : Fin 2 → Bool) : eval .or bs = (bs 0 || bs 1) := (rfl)
@[simp, grind =] lemma eval_imp (bs : Fin 2 → Bool) : eval .imp bs = (!(bs 0) || bs 1) := (rfl)
@[simp, grind =] lemma eval_iff (bs : Fin 2 → Bool) : eval .iff bs = (bs 0 == bs 1) := (rfl)

end BoolConn

/-- A domain signature $\Sigma$ (Section 3.1, Definition 2, lines 203–222), disallowing arguments
of type $\tau$ or $\bigcirc\tau$. -/
structure DomainSignature where
  /-- Domain sort symbols $\mathrm{Dom}$. -/
  Dom : Type
  /-- Connective symbols $\mathrm{Conn}$ (defaults to `BoolConn`). -/
  Conn : Type := BoolConn
  /-- Arity $\mathrm{ari}(*)$ of each connective symbol (defaults to `BoolConn.ari`). -/
  connAri : Conn → ℕ := by exact BoolConn.ari
  /-- Quantifier symbols $\mathrm{Quan}$. -/
  Quan : Type := PEmpty
  /-- Tarski function symbols $f : S_1,\dots,S_n \to T$. -/
  FunTarski : List Dom → Dom → Type
  /-- Kleisli function symbols $f : S_1,\dots,S_n \to \bigcirc T$. -/
  FunKleisli : List Dom → Dom → Type
  /-- Nesy function symbols $f : \bigcirc S_1,\dots,\bigcirc S_n \to \bigcirc T$. -/
  FunNesy : List Dom → Dom → Type
  /-- Tarski relation symbols $R : S_1,\dots,S_n \to \tau$. -/
  RelTarski : List Dom → Type
  /-- Kleisli relation symbols $R : S_1,\dots,S_n \to \bigcirc\tau$. -/
  RelKleisli : List Dom → Type
  /-- Nesy relation symbols $R : \bigcirc S_1,\dots,\bigcirc S_n \to \bigcirc\tau$. -/
  RelNesy : List Dom → Type

namespace DomainSignature

variable (sig : DomainSignature)

/-- Partitioned union $\mathrm{Fun} = \mathrm{Fun}^{\mathrm{Tarski}} \sqcup
\mathrm{Fun}^{\mathrm{Kleisli}} \sqcup \mathrm{Fun}^{\mathrm{Nesy}}$ (Definition 2, line 207). -/
abbrev Fun (args : List sig.Dom) (out : sig.Dom) : Type :=
  sig.FunTarski args out ⊕ sig.FunKleisli args out ⊕ sig.FunNesy args out

/-- Partitioned union $\mathrm{Rel} = \mathrm{Rel}^{\mathrm{Tarski}} \sqcup
\mathrm{Rel}^{\mathrm{Kleisli}} \sqcup \mathrm{Rel}^{\mathrm{Nesy}}$ (Definition 2, line 207). -/
abbrev Rel (args : List sig.Dom) : Type :=
  sig.RelTarski args ⊕ sig.RelKleisli args ⊕ sig.RelNesy args

/-- The `SymbolKind` of a function symbol in $\mathrm{Fun}$. -/
def funKind {args : List sig.Dom} {out : sig.Dom} : sig.Fun args out → SymbolKind
  | .inl _ => .tarski | .inr (.inl _) => .kleisli | .inr (.inr _) => .nesy
@[simp, grind =] lemma funKind_tarski {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunTarski args out) : sig.funKind (.inl f) = .tarski := (rfl)
@[simp, grind =] lemma funKind_kleisli {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunKleisli args out) : sig.funKind (.inr (.inl f)) = .kleisli := (rfl)
@[simp, grind =] lemma funKind_nesy {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunNesy args out) : sig.funKind (.inr (.inr f)) = .nesy := (rfl)

/-- The `SymbolKind` of a relation symbol in $\mathrm{Rel}$. -/
def relKind {args : List sig.Dom} : sig.Rel args → SymbolKind
  | .inl _ => .tarski | .inr (.inl _) => .kleisli | .inr (.inr _) => .nesy
@[simp, grind =] lemma relKind_tarski {args : List sig.Dom} (R : sig.RelTarski args) :
    sig.relKind (.inl R) = .tarski := (rfl)
@[simp, grind =] lemma relKind_kleisli {args : List sig.Dom} (R : sig.RelKleisli args) :
    sig.relKind (.inr (.inl R)) = .kleisli := (rfl)
@[simp, grind =] lemma relKind_nesy {args : List sig.Dom} (R : sig.RelNesy args) :
    sig.relKind (.inr (.inr R)) = .nesy := (rfl)

end DomainSignature

/-- Heterogeneous tuple $\mathcal{I}(S_1) \times \cdots \times \mathcal{I}(S_n)$ indexed by a list
of sorts (Definition 3, line 242), supporting `F : α → Type v`. -/
inductive HList {α : Type} (F : α → Type v) : List α → Type v where
  | nil : HList F []
  | cons {s : α} {ss : List α} (head : F s) (tail : HList F ss) : HList F (s :: ss)

namespace HList

universe v₁ v₂
variable {α : Type} {F : α → Type v₁} {G : α → Type v₂}

/-- Pointwise map across a heterogeneous tuple. -/
def map (f : ∀ s, F s → G s) : {ss : List α} → HList F ss → HList G ss
  | [], .nil => .nil
  | s :: _, .cons x xs => .cons (f s x) (xs.map f)
@[simp, grind =] lemma map_nil (f : ∀ s, F s → G s) :
    (HList.nil : HList F []).map f = .nil := (rfl)
@[simp, grind =] lemma map_cons (f : ∀ s, F s → G s) {s : α} {ss : List α}
    (x : F s) (xs : HList F ss) : (HList.cons x xs).map f = .cons (f s x) (xs.map f) := (rfl)

/-- Concatenate two heterogeneous tuples. -/
def append : {ss₁ ss₂ : List α} → HList F ss₁ → HList F ss₂ → HList F (ss₁ ++ ss₂)
  | [], _, .nil, ys => ys
  | _ :: _, _, .cons x xs, ys => .cons x (xs.append ys)
@[simp, grind =] lemma nil_append {ss : List α} (ys : HList F ss) :
    (HList.nil : HList F []).append ys = ys := (rfl)
@[simp, grind =] lemma cons_append {s : α} {ss₁ ss₂ : List α} (x : F s)
    (xs : HList F ss₁) (ys : HList F ss₂) :
    (HList.cons x xs).append ys = .cons x (xs.append ys) := (rfl)

@[simp] lemma map_append (f : ∀ s, F s → G s) :
    {ss₁ ss₂ : List α} → (xs : HList F ss₁) → (ys : HList F ss₂) →
      (xs.append ys).map f = (xs.map f).append (ys.map f)
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons _ xs, ys => by simp [map_append f xs ys]

/-- Reindex a heterogeneous tuple along `g : α → β` into `ss.map g`. -/
def comp {β : Type} (g : α → β) (H : β → Type v₁) :
    {ss : List α} → HList (fun a ↦ H (g a)) ss → HList H (ss.map g)
  | [], .nil => .nil
  | _ :: _, .cons x xs => .cons x (comp g H xs)
@[simp, grind =] lemma comp_nil {β : Type} (g : α → β) (H : β → Type v₁) :
    comp g H (.nil : HList (fun a ↦ H (g a)) []) = .nil := (rfl)
@[simp, grind =] lemma comp_cons {β : Type} (g : α → β) (H : β → Type v₁) {a : α}
    {ss : List α} (x : H (g a)) (xs : HList (fun a ↦ H (g a)) ss) :
    comp g H (.cons x xs) = .cons x (comp g H xs) := (rfl)

/-- Inverse reindexing from `HList H (ss.map g)` back to `HList (fun a ↦ H (g a)) ss`. -/
def uncomp {β : Type} (g : α → β) (H : β → Type v₁) :
    (ss : List α) → HList H (ss.map g) → HList (fun a ↦ H (g a)) ss
  | [], .nil => .nil
  | _ :: ss, .cons x xs => .cons x (uncomp g H ss xs)
@[simp, grind =] lemma uncomp_nil {β : Type} (g : α → β) (H : β → Type v₁) :
    uncomp g H [] .nil = .nil := (rfl)
@[simp, grind =] lemma uncomp_cons {β : Type} (g : α → β) (H : β → Type v₁) (a : α)
    (ss : List α) (x : H (g a)) (xs : HList H (ss.map g)) :
    uncomp g H (a :: ss) (.cons x xs) = .cons x (uncomp g H ss xs) := (rfl)
@[simp] lemma uncomp_comp {β : Type} (g : α → β) (H : β → Type v₁) :
    {ss : List α} → (xs : HList (fun a ↦ H (g a)) ss) → uncomp g H ss (comp g H xs) = xs
  | [], .nil => rfl
  | _ :: _, .cons _ xs => by simp [uncomp_comp g H xs]
@[simp] lemma comp_uncomp {β : Type} (g : α → β) (H : β → Type v₁) :
    (ss : List α) → (xs : HList H (ss.map g)) → comp g H (uncomp g H ss xs) = xs
  | [], .nil => rfl
  | _ :: ss, .cons _ xs => by simp [comp_uncomp g H ss xs]

end HList

/-- Sequential monadic binding $\mathbf{do}\{a_1 \leftarrow m_1; \dots; a_n \leftarrow m_n;
k(a_1,\dots,a_n)\}$ across a heterogeneous tuple of monadic computations
(Section 3.2, Definition 4 `\label{def:Semantics}`, lines 304–307). -/
def bindHList {α : Type} {F : α → Type} {M : Type → Type v} [Monad M] {R : Type} :
    {ss : List α} → HList (fun s ↦ M (F s)) ss → (HList F ss → M R) → M R
  | [], .nil, k => k .nil
  | _ :: _, .cons m ms, k => m >>= fun a ↦ bindHList ms (fun as ↦ k (.cons a as))

@[simp, grind =] lemma bindHList_nil {α : Type} {F : α → Type} {M : Type → Type v} [Monad M]
    {R : Type} (k : HList F [] → M R) :
    bindHList (M := M) (.nil : HList (fun s ↦ M (F s)) []) k = k .nil := (rfl)
@[simp, grind =] lemma bindHList_cons {α : Type} {F : α → Type} {M : Type → Type v} [Monad M]
    {R : Type} {s : α} {ss : List α} (m : M (F s)) (ms : HList (fun s ↦ M (F s)) ss)
    (k : HList F (s :: ss) → M R) :
    bindHList (.cons m ms) k = (m >>= fun a ↦ bindHList ms (fun as ↦ k (.cons a as))) := (rfl)
@[simp] lemma bindHList_comp {α β : Type} {g : α → β} {H : β → Type} {M : Type → Type v}
    [Monad M] {R : Type} :
    {ss : List α} → (ms : HList (fun a ↦ M (H (g a))) ss) →
      (k : HList H (ss.map g) → M R) →
      bindHList (HList.comp g (fun b ↦ M (H b)) ms) k =
        bindHList ms (fun as ↦ k (HList.comp g H as))
  | [], .nil, _ => rfl
  | _ :: _, .cons m ms, k => by
      simp only [HList.comp_cons, bindHList_cons]
      congr 1; funext a; exact bindHList_comp ms (fun as ↦ k (.cons a as))

/-- A domain interpretation $\mathcal{I}$ of a domain signature $\Sigma$ over a monad
$\mathcal{M} := \mathcal{I}(\bigcirc) : \mathrm{Type} \to \mathrm{Type}\,v$
(Section 3.1, Definition 3, lines 224–244). -/
structure DomainInterpretation (sig : DomainSignature) (M : Type → Type v) where
  /-- Carrier type $\mathcal{I}(S)$ for each domain sort $S \in \Sigma.\mathrm{Dom}$. -/
  dom : sig.Dom → Type
  /-- Truth-table interpretation $\mathcal{I}(*) : \mathbb{B}^{\mathrm{ari}(*)} \to \mathbb{B}$
  (defaults to `BoolConn.eval` when `sig.Conn = BoolConn`). -/
  conn : (c : sig.Conn) → (Fin (sig.connAri c) → Bool) → Bool := by exact BoolConn.eval
  /-- Interpretation of Tarski function symbols $f : S_1,\dots,S_n \to T$. -/
  funTarski {args : List sig.Dom} {out : sig.Dom} :
    sig.FunTarski args out → HList dom args → dom out
  /-- Interpretation of Kleisli function symbols $f : S_1,\dots,S_n \to \bigcirc T$. -/
  funKleisli {args : List sig.Dom} {out : sig.Dom} :
    sig.FunKleisli args out → HList dom args → M (dom out)
  /-- Interpretation of Nesy function symbols $f : \bigcirc S_1,\dots,\bigcirc S_n \to
  \bigcirc T$. -/
  funNesy {args : List sig.Dom} {out : sig.Dom} :
    sig.FunNesy args out → HList (fun s ↦ M (dom s)) args → M (dom out)
  /-- Interpretation of Tarski relation symbols $R : S_1,\dots,S_n \to \tau$. -/
  relTarski {args : List sig.Dom} : sig.RelTarski args → HList dom args → Bool
  /-- Interpretation of Kleisli relation symbols $R : S_1,\dots,S_n \to \bigcirc\tau$. -/
  relKleisli {args : List sig.Dom} : sig.RelKleisli args → HList dom args → M Bool
  /-- Interpretation of Nesy relation symbols $R : \bigcirc S_1,\dots,\bigcirc S_n \to
  \bigcirc\tau$. -/
  relNesy {args : List sig.Dom} :
    sig.RelNesy args → HList (fun s ↦ M (dom s)) args → M Bool
  /-- Interpretation $\mathcal{I}(Q)_{\mathcal{I}(S)} : (\mathcal{I}(S) \to \mathcal{M}\,\Omega)
  \to \mathcal{M}\,\Omega$ of quantifier symbols. -/
  quan : sig.Quan → (S : sig.Dom) → (dom S → M Bool) → M Bool

namespace DomainInterpretation

variable {sig : DomainSignature} {M : Type → Type v} (I : DomainInterpretation sig M)

/-- Carrier type $\mathcal{I}(T)$ of a Tarskian type $T$: $\mathcal{I}(S)$ or $\mathbb{B}$. -/
abbrev interpTarskiType : TarskiType sig.Dom → Type
  | .dom S => I.dom S
  | .truv => Bool
lemma interpTarskiType_dom (S : sig.Dom) : I.interpTarskiType (.dom S) = I.dom S := (rfl)
lemma interpTarskiType_truv : I.interpTarskiType .truv = Bool := (rfl)

/-- Carrier type $\mathcal{I}(\mathrm{ty}) : \mathrm{Type}\,v$ of an expression result type. -/
abbrev interpExprType : ExprType sig.Dom → Type v
  | .tarski T => ULift.{v} (I.interpTarskiType T)
  | .monadic T => M (I.interpTarskiType T)
lemma interpExprType_tarski (T : TarskiType sig.Dom) :
    I.interpExprType (.tarski T) = ULift.{v} (I.interpTarskiType T) := (rfl)
lemma interpExprType_monadic (T : TarskiType sig.Dom) :
    I.interpExprType (.monadic T) = M (I.interpTarskiType T) := (rfl)

/-- Valuation space $\mathcal{I}(\Gamma)$ for a typed context $\Gamma$
(Section 3.2, lines 270–272). -/
abbrev Valuation (Γ : List (TarskiType sig.Dom)) : Type := HList I.interpTarskiType Γ

end DomainInterpretation

end DomainLayer

/-! ### 3. Well-Typed Grammar and Monadic Lifting (Section 3.2, lines 249–280) -/

section GrammarLayer

/-- A typed variable $x : T$ in a context $\Gamma = [T_1, \dots, T_k]$ (Section 3.1, Definition 2
and Section 3.2, lines 270–272). -/
inductive Var {α : Type} : List α → α → Type where
  | here {T : α} {Γ : List α} : Var (T :: Γ) T
  | there {T T' : α} {Γ : List α} (v : Var Γ T) : Var (T' :: Γ) T
  deriving DecidableEq, Repr

namespace Var

variable {α : Type}

/-- Look up $\nu(x) \in F\,T$ in a valuation $\nu \in \mathrm{HList}\,F\,\Gamma$
(Section 3.2, Definition 4, line 293). -/
def lookup {F : α → Type v} : {Γ : List α} → {T : α} → Var Γ T → HList F Γ → F T
  | _ :: _, _, .here, .cons a _ => a
  | _ :: _, _, .there v, .cons _ ν => v.lookup ν
@[simp, grind =] lemma lookup_here {F : α → Type v} {T : α} {Γ : List α} (a : F T)
    (ν : HList F Γ) : (Var.here : Var (T :: Γ) T).lookup (.cons a ν) = a := (rfl)
@[simp, grind =] lemma lookup_there {F : α → Type v} {T T' : α} {Γ : List α} (v : Var Γ T)
    (a : F T') (ν : HList F Γ) :
    (Var.there v : Var (T' :: Γ) T).lookup (.cons a ν) = v.lookup ν := (rfl)

/-- Embed a variable from context `Γ` into `Γ ++ Δ`. -/
def extendRight (Δ : List α) : {Γ : List α} → {T : α} → Var Γ T → Var (Γ ++ Δ) T
  | _ :: _, _, .here => .here
  | _ :: _, _, .there v => .there (extendRight Δ v)
@[simp, grind =] lemma extendRight_here (Δ : List α) {T : α} {Γ : List α} :
    extendRight Δ (.here : Var (T :: Γ) T) = .here := (rfl)
@[simp, grind =] lemma extendRight_there (Δ : List α) {T T' : α} {Γ : List α}
    (v : Var Γ T) : extendRight Δ (.there v : Var (T' :: Γ) T) = .there (extendRight Δ v) :=
  (rfl)
@[simp, grind =] lemma lookup_extendRight {F : α → Type v} {Γ Δ : List α} :
    {T : α} → (v : Var Γ T) → (xs : HList F Γ) → (ys : HList F Δ) →
      (v.extendRight Δ).lookup (xs.append ys) = v.lookup xs
  | _, .here, .cons _ _, _ => by simp [extendRight_here]
  | _, .there v, .cons _ xs, ys => by simp [extendRight_there, lookup_extendRight v xs ys]

end Var

mutual

/-- Well-typed terms and formulas $t$ of the NeSyCat Torch grammar
(Section 3.2 `\label{sec:layer-grammatical}`, lines 249–268) over $\Sigma$, indexed by context
$\Gamma : \mathrm{List}\,(\mathrm{TarskiType}\,\Sigma.\mathrm{Dom})$ and output type
$\mathrm{ty} \in \mathrm{ExprType}\,\Sigma.\mathrm{Dom}$. -/
inductive Term (sig : DomainSignature) :
    List (TarskiType sig.Dom) → ExprType sig.Dom → Type where
  | var {Γ : List (TarskiType sig.Dom)} {T : TarskiType sig.Dom} (x : Var Γ T) :
      Term sig Γ (.tarski T)
  | appFunTarski {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom} {out : sig.Dom}
      (f : sig.FunTarski args out) (ts : TarskiTermList sig Γ args) :
      Term sig Γ (.tarski (.dom out))
  | appFunKleisli {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom} {out : sig.Dom}
      (f : sig.FunKleisli args out) (ts : TarskiTermList sig Γ args) :
      Term sig Γ (.monadic (.dom out))
  | appFunNesy {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom} {out : sig.Dom}
      (f : sig.FunNesy args out) (ts : MonadicTermList sig Γ args) :
      Term sig Γ (.monadic (.dom out))
  | appRelTarski {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom}
      (R : sig.RelTarski args) (ts : TarskiTermList sig Γ args) : Term sig Γ (.tarski .truv)
  | appRelKleisli {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom}
      (R : sig.RelKleisli args) (ts : TarskiTermList sig Γ args) : Term sig Γ (.monadic .truv)
  | appRelNesy {Γ : List (TarskiType sig.Dom)} {args : List sig.Dom}
      (R : sig.RelNesy args) (ts : MonadicTermList sig Γ args) : Term sig Γ (.monadic .truv)
  | appConn {Γ : List (TarskiType sig.Dom)} (c : sig.Conn)
      (ts : Fin (sig.connAri c) → Term sig Γ (.tarski .truv)) : Term sig Γ (.tarski .truv)
  | ret {Γ : List (TarskiType sig.Dom)} {T : TarskiType sig.Dom}
      (t : Term sig Γ (.tarski T)) : Term sig Γ (.monadic T)
  | doBlock {Γ : List (TarskiType sig.Dom)} {binds : List (TarskiType sig.Dom)}
      {U : TarskiType sig.Dom} (ts : MonadicBindList sig Γ binds)
      (body : Term sig (binds ++ Γ) (.monadic U)) : Term sig Γ (.monadic U)
  | quant {Γ : List (TarskiType sig.Dom)} (Q : sig.Quan) (S : sig.Dom)
      (body : Term sig (.dom S :: Γ) (.monadic .truv)) : Term sig Γ (.monadic .truv)

/-- Typed list of Tarskian domain argument terms $(t_1 : S_1, \dots, t_n : S_n)$. -/
inductive TarskiTermList (sig : DomainSignature) :
    List (TarskiType sig.Dom) → List sig.Dom → Type where
  | nil {Γ : List (TarskiType sig.Dom)} : TarskiTermList sig Γ []
  | cons {Γ : List (TarskiType sig.Dom)} {S : sig.Dom} {SS : List sig.Dom}
      (head : Term sig Γ (.tarski (.dom S))) (tail : TarskiTermList sig Γ SS) :
      TarskiTermList sig Γ (S :: SS)

/-- Typed list of monadic domain argument terms
$(t_1 : \bigcirc S_1, \dots, t_n : \bigcirc S_n)$. -/
inductive MonadicTermList (sig : DomainSignature) :
    List (TarskiType sig.Dom) → List sig.Dom → Type where
  | nil {Γ : List (TarskiType sig.Dom)} : MonadicTermList sig Γ []
  | cons {Γ : List (TarskiType sig.Dom)} {S : sig.Dom} {SS : List sig.Dom}
      (head : Term sig Γ (.monadic (.dom S))) (tail : MonadicTermList sig Γ SS) :
      MonadicTermList sig Γ (S :: SS)

/-- Typed list of monadic binding terms $(t_1 : \bigcirc T_1, \dots, t_n : \bigcirc T_n)$
allowing each $T_i$ to be a domain sort $S_i$ or truth $\tau$. -/
inductive MonadicBindList (sig : DomainSignature) :
    List (TarskiType sig.Dom) → List (TarskiType sig.Dom) → Type where
  | nil {Γ : List (TarskiType sig.Dom)} : MonadicBindList sig Γ []
  | cons {Γ : List (TarskiType sig.Dom)} {T : TarskiType sig.Dom}
      {TT : List (TarskiType sig.Dom)} (head : Term sig Γ (.monadic T))
      (tail : MonadicBindList sig Γ TT) : MonadicBindList sig Γ (T :: TT)

end

/-- A Tarskian ($\bigcirc$-free) formula $\phi$ has output type $\tau$ (Section 3.2, line 263). -/
abbrev TarskiFormula (sig : DomainSignature) (Γ : List (TarskiType sig.Dom)) : Type :=
  Term sig Γ (.tarski .truv)

/-- A monadic formula $\phi$ has output type $\bigcirc\tau$ (Section 3.2, lines 250 and 258). -/
abbrev MonadicFormula (sig : DomainSignature) (Γ : List (TarskiType sig.Dom)) : Type :=
  Term sig Γ (.monadic .truv)

namespace MonadicTermList

variable {sig : DomainSignature} {Γ : List (TarskiType sig.Dom)}

/-- Embed monadic domain terms into a `MonadicBindList` over `args.map TarskiType.dom`
(Section 3.2, lines 274–278). -/
def toBindList : {args : List sig.Dom} →
    MonadicTermList sig Γ args → MonadicBindList sig Γ (args.map TarskiType.dom)
  | [], .nil => .nil
  | _ :: _, .cons t ts => .cons t ts.toBindList
@[simp, grind =] lemma toBindList_nil :
    (MonadicTermList.nil : MonadicTermList sig Γ []).toBindList = .nil := (rfl)
@[simp, grind =] lemma toBindList_cons {S : sig.Dom} {SS : List sig.Dom}
    (t : Term sig Γ (.monadic (.dom S))) (ts : MonadicTermList sig Γ SS) :
    (MonadicTermList.cons t ts).toBindList = .cons t ts.toBindList := (rfl)

end MonadicTermList

namespace TarskiTermList

/-- Construct a `TarskiTermList` in context `Δ` from a variable injection out of
`args.map TarskiType.dom`. -/
def ofVars {sig : DomainSignature} (Δ : List (TarskiType sig.Dom)) :
    (args : List sig.Dom) →
      (∀ {S : sig.Dom}, Var (args.map TarskiType.dom) (.dom S) → Var Δ (.dom S)) →
      TarskiTermList sig Δ args
  | [], _ => .nil
  | _ :: ss, ι => .cons (.var (ι .here)) (ofVars Δ ss (fun v ↦ ι (.there v)))
@[simp, grind =] lemma ofVars_nil {sig : DomainSignature} (Δ : List (TarskiType sig.Dom))
    (ι : ∀ {S : sig.Dom}, Var (([] : List sig.Dom).map TarskiType.dom) (.dom S) →
      Var Δ (.dom S)) : ofVars Δ [] ι = .nil := (rfl)
@[simp, grind =] lemma ofVars_cons {sig : DomainSignature} (Δ : List (TarskiType sig.Dom))
    (S : sig.Dom) (ss : List sig.Dom)
    (ι : ∀ {S' : sig.Dom}, Var ((S :: ss).map TarskiType.dom) (.dom S') → Var Δ (.dom S')) :
    ofVars Δ (S :: ss) ι = .cons (.var (ι .here)) (ofVars Δ ss (fun v ↦ ι (.there v))) := (rfl)

/-- Prefix variables $(x_1 : S_1, \dots, x_n : S_n)$ in `args.map TarskiType.dom ++ Γ`
(Section 3.2, lines 274–278). -/
def prefixVars {sig : DomainSignature} (args : List sig.Dom)
    (Γ : List (TarskiType sig.Dom)) : TarskiTermList sig (args.map TarskiType.dom ++ Γ) args :=
  ofVars (args.map TarskiType.dom ++ Γ) args (fun v ↦ v.extendRight Γ)
lemma prefixVars_def {sig : DomainSignature} (args : List sig.Dom)
    (Γ : List (TarskiType sig.Dom)) :
    prefixVars args Γ =
      ofVars (args.map TarskiType.dom ++ Γ) args (fun v ↦ v.extendRight Γ) := (rfl)

end TarskiTermList

namespace Term

variable {sig : DomainSignature} {Γ : List (TarskiType sig.Dom)}

/-- A 0-ary Tarski constant $c : T$ as a term in context $\Gamma$
(Section 3.2, lines 255, 298). -/
def constFunTarski {out : sig.Dom} (c : sig.FunTarski [] out) :
    Term sig Γ (.tarski (.dom out)) := .appFunTarski c .nil
lemma constFunTarski_def {out : sig.Dom} (c : sig.FunTarski [] out) :
    (constFunTarski c : Term sig Γ (.tarski (.dom out))) = .appFunTarski c .nil := (rfl)

/-- A 0-ary Kleisli constant $c : \bigcirc T$ as a term in context $\Gamma$. -/
def constFunKleisli {out : sig.Dom} (c : sig.FunKleisli [] out) :
    Term sig Γ (.monadic (.dom out)) := .appFunKleisli c .nil
lemma constFunKleisli_def {out : sig.Dom} (c : sig.FunKleisli [] out) :
    (constFunKleisli c : Term sig Γ (.monadic (.dom out))) = .appFunKleisli c .nil := (rfl)

/-- Single-binding $\mathbf{do}\{x \leftarrow t_1; t\}$ for any Tarskian type $T$
(Section 3.2, lines 256 and 268). -/
def doSingle {T U : TarskiType sig.Dom} (t₁ : Term sig Γ (.monadic T))
    (body : Term sig (T :: Γ) (.monadic U)) : Term sig Γ (.monadic U) :=
  .doBlock (.cons t₁ .nil) body
lemma doSingle_def {T U : TarskiType sig.Dom} (t₁ : Term sig Γ (.monadic T))
    (body : Term sig (T :: Γ) (.monadic U)) :
    doSingle t₁ body = .doBlock (.cons t₁ .nil) body := (rfl)

/-- Two-binding $\mathbf{do}\{x_1 \leftarrow t_1; x_2 \leftarrow t_2; t\}$ for any $T_1, T_2$
(Section 3.2, lines 256 and 265). -/
def doTwo {T₁ T₂ U : TarskiType sig.Dom} (t₁ : Term sig Γ (.monadic T₁))
    (t₂ : Term sig Γ (.monadic T₂)) (body : Term sig (T₁ :: T₂ :: Γ) (.monadic U)) :
    Term sig Γ (.monadic U) :=
  .doBlock (.cons t₁ (.cons t₂ .nil)) body
lemma doTwo_def {T₁ T₂ U : TarskiType sig.Dom} (t₁ : Term sig Γ (.monadic T₁))
    (t₂ : Term sig Γ (.monadic T₂)) (body : Term sig (T₁ :: T₂ :: Γ) (.monadic U)) :
    doTwo t₁ t₂ body = .doBlock (.cons t₁ (.cons t₂ .nil)) body := (rfl)

/-- Lift a unary connective $c \in \Sigma.\mathrm{Conn}$ ($\mathrm{ari}(c) = 1$) to a monadic
formula via $\mathbf{do}\{b \leftarrow t; \mathbf{return}\ c(b)\}$
(Section 3.1 (ii), lines 192–194 and Section 3.2, line 265). -/
def doUnaryConn (c : sig.Conn) (t : Term sig Γ (.monadic .truv))
    (hc : sig.connAri c = 1 := by rfl) : Term sig Γ (.monadic .truv) :=
  doSingle t (.ret (.appConn c (fun i ↦ ![.var .here] (i.cast hc))))
lemma doUnaryConn_def (c : sig.Conn) (t : Term sig Γ (.monadic .truv))
    (hc : sig.connAri c = 1) :
    doUnaryConn c t hc = doSingle t (.ret (.appConn c (fun i ↦ ![.var .here] (i.cast hc)))) :=
  (rfl)

/-- Lift a binary connective $c \in \Sigma.\mathrm{Conn}$ ($\mathrm{ari}(c) = 2$) to monadic
formulas via $\mathbf{do}\{b_1 \leftarrow t_1; b_2 \leftarrow t_2; \mathbf{return}\ c(b_1, b_2)\}$
(Section 3.1 (ii), lines 192–194 and Section 3.2, line 265). -/
def doBinaryConn (c : sig.Conn) (t₁ t₂ : Term sig Γ (.monadic .truv))
    (hc : sig.connAri c = 2 := by rfl) : Term sig Γ (.monadic .truv) :=
  doTwo t₁ t₂ (.ret (.appConn c (fun i ↦ ![.var .here, .var (.there .here)] (i.cast hc))))
lemma doBinaryConn_def (c : sig.Conn) (t₁ t₂ : Term sig Γ (.monadic .truv))
    (hc : sig.connAri c = 2) :
    doBinaryConn c t₁ t₂ hc = doTwo t₁ t₂
      (.ret (.appConn c (fun i ↦ ![.var .here, .var (.there .here)] (i.cast hc)))) := (rfl)

/-- The ULLER / NeSyCat computation formula $[x := m(T_1,\dots,T_n)]F$ for a Kleisli model $m$
(Section 3.2, line 268). -/
def ullerCompute {args : List sig.Dom} {S : sig.Dom}
    (m : sig.FunKleisli args S) (ts : TarskiTermList sig Γ args)
    (F : Term sig (.dom S :: Γ) (.monadic .truv)) : Term sig Γ (.monadic .truv) :=
  doSingle (.appFunKleisli m ts) F
lemma ullerCompute_def {args : List sig.Dom} {S : sig.Dom}
    (m : sig.FunKleisli args S) (ts : TarskiTermList sig Γ args)
    (F : Term sig (.dom S :: Γ) (.monadic .truv)) :
    ullerCompute m ts F = doSingle (.appFunKleisli m ts) F := (rfl)

/-- The ULLER / NeSyCat computation formula $[x := m(T_1,\dots,T_n)]F$ for a Nesy model $m$
on monadic arguments $T_1,\dots,T_n$ (Section 3.2, line 268). -/
def ullerComputeNesy {args : List sig.Dom} {S : sig.Dom}
    (m : sig.FunNesy args S) (ts : MonadicTermList sig Γ args)
    (F : Term sig (.dom S :: Γ) (.monadic .truv)) : Term sig Γ (.monadic .truv) :=
  doSingle (.appFunNesy m ts) F
lemma ullerComputeNesy_def {args : List sig.Dom} {S : sig.Dom}
    (m : sig.FunNesy args S) (ts : MonadicTermList sig Γ args)
    (F : Term sig (.dom S :: Γ) (.monadic .truv)) :
    ullerComputeNesy m ts F = doSingle (.appFunNesy m ts) F := (rfl)

/-- Lift a Tarski function symbol $f : S_1,\dots,S_n \to T$ to monadic arguments
$t_i : \bigcirc S_i$ via $\mathbf{do}$-binding and $\mathbf{return}$
(Section 3.2, lines 274–277). -/
def liftFunTarski {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunTarski args out) (ts : MonadicTermList sig Γ args) :
    Term sig Γ (.monadic (.dom out)) :=
  .doBlock ts.toBindList (.ret (.appFunTarski f (TarskiTermList.prefixVars args Γ)))
lemma liftFunTarski_def {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunTarski args out) (ts : MonadicTermList sig Γ args) :
    liftFunTarski f ts =
      .doBlock ts.toBindList (.ret (.appFunTarski f (TarskiTermList.prefixVars args Γ))) := (rfl)

/-- Lift a Kleisli function symbol $f : S_1,\dots,S_n \to \bigcirc T$ to monadic arguments
$t_i : \bigcirc S_i$ via $\mathbf{do}$-binding without $\mathbf{return}$
(Section 3.2, lines 274–278). -/
def liftFunKleisli {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunKleisli args out) (ts : MonadicTermList sig Γ args) :
    Term sig Γ (.monadic (.dom out)) :=
  .doBlock ts.toBindList (.appFunKleisli f (TarskiTermList.prefixVars args Γ))
lemma liftFunKleisli_def {args : List sig.Dom} {out : sig.Dom}
    (f : sig.FunKleisli args out) (ts : MonadicTermList sig Γ args) :
    liftFunKleisli f ts =
      .doBlock ts.toBindList (.appFunKleisli f (TarskiTermList.prefixVars args Γ)) := (rfl)

/-- Lift a Tarski relation symbol $R : S_1,\dots,S_n \to \tau$ to monadic arguments
$t_i : \bigcirc S_i$ via $\mathbf{do}$-binding and $\mathbf{return}$
(Section 3.2, lines 274–277). -/
def liftRelTarski {args : List sig.Dom} (R : sig.RelTarski args)
    (ts : MonadicTermList sig Γ args) : Term sig Γ (.monadic .truv) :=
  .doBlock ts.toBindList (.ret (.appRelTarski R (TarskiTermList.prefixVars args Γ)))
lemma liftRelTarski_def {args : List sig.Dom} (R : sig.RelTarski args)
    (ts : MonadicTermList sig Γ args) :
    liftRelTarski R ts =
      .doBlock ts.toBindList (.ret (.appRelTarski R (TarskiTermList.prefixVars args Γ))) := (rfl)

/-- Lift a Kleisli relation symbol $R : S_1,\dots,S_n \to \bigcirc\tau$ to monadic arguments
$t_i : \bigcirc S_i$ via $\mathbf{do}$-binding without $\mathbf{return}$
(Section 3.2, lines 274–278). -/
def liftRelKleisli {args : List sig.Dom} (R : sig.RelKleisli args)
    (ts : MonadicTermList sig Γ args) : Term sig Γ (.monadic .truv) :=
  .doBlock ts.toBindList (.appRelKleisli R (TarskiTermList.prefixVars args Γ))
lemma liftRelKleisli_def {args : List sig.Dom} (R : sig.RelKleisli args)
    (ts : MonadicTermList sig Γ args) :
    liftRelKleisli R ts =
      .doBlock ts.toBindList (.appRelKleisli R (TarskiTermList.prefixVars args Γ)) := (rfl)

end Term

end GrammarLayer

end Papers.arxiv_2606_19279
