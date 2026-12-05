module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Huvar, Martin Jonáš, Samuel Pastva,
   "SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology",
   arXiv:2604.07496, https://arxiv.org/abs/2604.07496. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Complexity
public import Mathlib.Order.Lattice
public import Papers.arxiv_2604_07496.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Basic
import Mathlib.Tactic.FinCases

/-!
# Reformulation and Eager Quantifier Instantiation (`arXiv:2604.07496`, Section 5.2)

This module formalizes Section 5.2 of Ondřej Huvar, Martin Jonáš, and Samuel Pastva,
*"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems Biology"*
(`arXiv:2604.07496`), including:

- Equation (1) (`eq:reformulation`): the joint monotonicity formula `ψ(f, t̄, s̄)`.
- Theorem 1 (`thm:reformulation`): equivalence between coordinatewise monotonicity `A ⊨ M` and the
  aggregated universally quantified condition `∀ x̄, ȳ. ψ(f, x̄, ȳ)` (under disjointness
  `M.IsDisjoint`, together with a counterexample showing failure when `f_m ∩ f_a ≠ ∅` and a
  total-order repair without disjointness).
- Finite-domain monotone extension into any lattice (and in particular any linear order), yielding
  the explicit global monotonization `A^↑` from Section 5.2.
- Theorem 2 (`thm:eager`, citing Sofronie-Stokkermans 2007/2014): equisatisfiability of
  `(T, M)`-satisfiability of a quantifier-free formula `φ` with `T`-satisfiability of
  `φ^inst_M`, proved unconditionally under standard Lean axioms, together with the quadratic
  lemma-count bound `O(|φ|²)`, the lattice generalization (Footnote 1), and a counterexample
  showing failure without disjointness `f_m ∩ f_a = ∅`.

## Main definitions

- `ArgLe`: the induced coordinatewise preorder `x̄ ≼_s ȳ` on `Fin n → A`.
- `jointMonoBoundedFormula` / `jointMonoFormula`: the formula `ψ(f, t̄, s̄)` of Equation (1).
- `aggregatedMonoSentence`: the aggregated quantified axiom `∀ x̄, ȳ. ψ(f, x̄, ȳ)`.
- `termSubterms` / `formulaSubterms` / `formulaSize`: subterm sets `terms(φ)` and syntactic size.
- `monotoneExtend`: finite-domain monotone extension into a lattice.
- `monoLemmaPairs` / `lemmaOfPair` / `eagerInstFormula`: the finite set of monotonicity lemmas
  and the eagerly instantiated formula `φ^inst_M`.
- `monotonizeStructure`: explicit global monotonization `A^↑` of a model of `φ^inst_M`.

## Main results

- `reformulation_theorem`: Theorem 1 (`thm:reformulation`) for preordered structures and disjoint
  monotonicity specifications.
- `card_monoLemmaPairs_le_subterms_sq` / `card_monoLemmaPairs_le_size_sq`: quadratic upper bound
  on the number of monotonicity lemmas.
- `eager_equisatisfiable`: Theorem 2 (`thm:eager`) for totally ordered theories.
- `eager_equisatisfiable_of_finite_support`: Theorem 2 using only single-symbol uninterpretedness
  when `M.support` is finite.
- `eager_equisatisfiable_lattice`: Footnote 1 generalization to arbitrary lattices.
- `reformulation_fails_without_disjoint` / `eager_fails_without_disjoint`: counterexamples on `ℤ`
  showing why disjointness `f_m ∩ f_a = ∅` is required for Equation (1), Theorem 1, and Theorem 2.
-/

public section

namespace Papers.arxiv_2604_07496

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Induced Coordinatewise Preorder and Semantic Reformulation -/

/-- The coordinatewise ordering relation `x̄ ≼_s ȳ` induced by an argument monotonicity
specification `s = (f_m, f_a)`: `x_i ≤ y_i` for `i ∈ f_m`, `y_i ≤ x_i` for `i ∈ f_a`, and
`x_i = y_i` for unrestricted indices `i ∉ f_m ∪ f_a`. -/
def ArgLe {A : Type*} [LE A] {n : ℕ} (s : ArgMonoSpec n) (x y : Fin n → A) : Prop :=
  (∀ i ∈ s.mono, x i ≤ y i) ∧
  (∀ i ∈ s.anti, y i ≤ x i) ∧
  (∀ i : Fin n, i ∉ s.mono → i ∉ s.anti → x i = y i)

theorem argLe_iff {A : Type*} [LE A] {n : ℕ} {s : ArgMonoSpec n} {x y : Fin n → A} :
    ArgLe s x y ↔
      (∀ i ∈ s.mono, x i ≤ y i) ∧
      (∀ i ∈ s.anti, y i ≤ x i) ∧
      (∀ i : Fin n, i ∉ s.mono → i ∉ s.anti → x i = y i) :=
  Iff.rfl

theorem argLe_refl {A : Type*} [Preorder A] {n : ℕ} (s : ArgMonoSpec n) (x : Fin n → A) :
    ArgLe s x x :=
  ⟨fun i _ ↦ le_refl (x i), fun i _ ↦ le_refl (x i), fun _ _ _ ↦ rfl⟩

theorem argLe_trans {A : Type*} [Preorder A] {n : ℕ} {s : ArgMonoSpec n}
    {x y z : Fin n → A} (hxy : ArgLe s x y) (hyz : ArgLe s y z) : ArgLe s x z :=
  ⟨fun i hi ↦ le_trans (hxy.1 i hi) (hyz.1 i hi),
   fun i hi ↦ le_trans (hyz.2.1 i hi) (hxy.2.1 i hi),
   fun i hm ha ↦ (hxy.2.2 i hm ha).trans (hyz.2.2 i hm ha)⟩

/-- The preorder on `Fin n → A` induced by `ArgLe s` (kept as an explicit `def`, not a global
instance, to avoid conflicting with the pointwise product order on `Fin n → A`). -/
@[instance_reducible]
def argPreorder {A : Type*} [Preorder A] {n : ℕ} (s : ArgMonoSpec n) : Preorder (Fin n → A) where
  le := ArgLe s
  lt x y := ArgLe s x y ∧ ¬ ArgLe s y x
  le_refl := argLe_refl s
  le_trans _ _ _ := argLe_trans
  lt_iff_le_not_ge _ _ := Iff.rfl

private def stepVec {A : Type*} {n : ℕ} (x y : Fin n → A) (k : ℕ) : Fin n → A :=
  fun j ↦ if (j : ℕ) < k then y j else x j

private theorem stepVec_zero {A : Type*} {n : ℕ} (x y : Fin n → A) :
    stepVec x y 0 = x := by
  funext j
  simp [stepVec]

private theorem stepVec_self {A : Type*} {n : ℕ} (x y : Fin n → A) :
    stepVec x y n = y := by
  funext j
  simp [stepVec, j.isLt]

private theorem stepVec_succ {A : Type*} {n : ℕ} (x y : Fin n → A) {k : ℕ} (hk : k < n) :
    stepVec x y (k + 1) = Function.update (stepVec x y k) ⟨k, hk⟩ (y ⟨k, hk⟩) := by
  funext j
  by_cases hj : j = ⟨k, hk⟩
  · subst hj
    simp [stepVec, Function.update_self]
  · have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
    have hlt : ((j : ℕ) < k + 1) ↔ ((j : ℕ) < k) := by
      constructor
      · intro h
        exact lt_of_le_of_ne (Nat.lt_succ_iff.mp h) hne
      · intro h
        exact Nat.lt_succ_of_lt h
    simp [stepVec, Function.update_of_ne hj, hlt]

/-- Forward direction of the semantic reformulation (valid for any preorder, even without
disjointness): coordinatewise monotonicity implies joint monotonicity with respect to `ArgLe`. -/
theorem apply_le_of_argLe {A : Type*} [Preorder A] {n : ℕ} {s : ArgMonoSpec n}
    {f : (Fin n → A) → A} (hf : SatisfiesArgSpec s f) {x y : Fin n → A}
    (hxy : ArgLe s x y) : f x ≤ f y := by
  rw [satisfiesArgSpec_iff] at hf
  have hStep : ∀ k ≤ n, f x ≤ f (stepVec x y k) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [stepVec_zero]
    | succ k ih =>
      intro hk
      have hkn : k < n := Nat.lt_of_succ_le hk
      have hPrev : f x ≤ f (stepVec x y k) := ih (Nat.le_of_lt hkn)
      let i : Fin n := ⟨k, hkn⟩
      have hAt : stepVec x y k i = x i := by simp [stepVec, i]
      rw [stepVec_succ x y hkn]
      refine le_trans hPrev ?_
      by_cases hm : i ∈ s.mono
      · have hle : stepVec x y k i ≤ y i := by rw [hAt]; exact hxy.1 i hm
        exact (monotoneInArg_iff.mp (hf.1 i hm)) (stepVec x y k) (y i) hle
      · by_cases ha : i ∈ s.anti
        · have hle : y i ≤ stepVec x y k i := by rw [hAt]; exact hxy.2.1 i ha
          exact (antitoneInArg_iff_le_update_of_le.mp (hf.2 i ha)) (stepVec x y k) (y i) hle
        · have heq : y i = stepVec x y k i := by rw [hAt]; exact (hxy.2.2 i hm ha).symm
          rw [heq, Function.update_eq_self]
  simpa [stepVec_self] using hStep n (le_refl n)

/-- Semantic core of Theorem 1 (`thm:reformulation`): for a disjoint specification `s` on a
preorder `A`, `f` satisfies `s` coordinatewise iff `f` is monotone with respect to `ArgLe s`. -/
theorem satisfiesArgSpec_iff_forall_argLe {A : Type*} [Preorder A] {n : ℕ} {s : ArgMonoSpec n}
    (hDisj : s.IsDisjoint) {f : (Fin n → A) → A} :
    SatisfiesArgSpec s f ↔ ∀ x y : Fin n → A, ArgLe s x y → f x ≤ f y := by
  rw [ArgMonoSpec.isDisjoint_iff] at hDisj
  constructor
  · intro hf x y hxy
    exact apply_le_of_argLe hf hxy
  · intro h
    rw [satisfiesArgSpec_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [monotoneInArg_iff]
      intro a b hab
      refine h a (Function.update a i b) ⟨?_, ?_, ?_⟩
      · intro j _
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using hab
        · simp [Function.update_of_ne hji]
      · intro j hj
        have hji : j ≠ i := fun heq ↦ (Finset.disjoint_left.mp hDisj hi) (heq ▸ hj)
        simp [Function.update_of_ne hji]
      · intro j hjm _
        have hji : j ≠ i := fun heq ↦ hjm (heq ▸ hi)
        simp [Function.update_of_ne hji]
    · rw [antitoneInArg_iff]
      intro a b hab
      refine h (Function.update a i b) a ⟨?_, ?_, ?_⟩
      · intro j hj
        have hji : j ≠ i := fun heq ↦ (Finset.disjoint_right.mp hDisj hi) (heq ▸ hj)
        simp [Function.update_of_ne hji]
      · intro j _
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using hab
        · simp [Function.update_of_ne hji]
      · intro j _ hja
        have hji : j ≠ i := fun heq ↦ hja (heq ▸ hi)
        simp [Function.update_of_ne hji]

/-! ### Syntactic Joint Monotonicity Formula `ψ(f, t̄, s̄)` and Theorem 1 (`thm:reformulation`) -/

/-- The joint monotonicity bounded formula `ψ(f, t̄, s̄)` from Equation (1) (`eq:reformulation`,
Section 5.2):
`(⋀_{i ∈ f_m} t_i ≤ s_i ∧ ⋀_{i ∈ f_a} s_i ≤ t_i ∧ ⋀_{i ∉ f_m ∪ f_a} t_i = s_i) → f(t̄) ≤ f(s̄)`. -/
noncomputable def jointMonoBoundedFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} {n m : ℕ} (f : L.Functions n)
    (ts ss : Fin n → L.Term (α ⊕ Fin m)) : L.BoundedFormula α m :=
  let unrest : Finset (Fin n) :=
    Finset.univ.filter (fun i ↦ i ∉ (M.spec f).mono ∧ i ∉ (M.spec f).anti)
  let prem : L.BoundedFormula α m :=
    BoundedFormula.iInf (fun i : (M.spec f).mono ↦ Term.le (ts i.1) (ss i.1)) ⊓
    BoundedFormula.iInf (fun i : (M.spec f).anti ↦ Term.le (ss i.1) (ts i.1)) ⊓
    BoundedFormula.iInf (fun i : unrest ↦ Term.bdEqual (ts i.1) (ss i.1))
  prem.imp (Term.le (Term.func f ts) (Term.func f ss))

/-- The quantifier-free monotonicity lemma `ψ(f, t̄, s̄)` as a formula over free variables `α`
(Equation (1), `eq:reformulation`, and Theorem 2, `thm:eager`). -/
noncomputable def jointMonoFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} {n : ℕ} (f : L.Functions n)
    (ts ss : Fin n → L.Term α) : L.Formula α :=
  jointMonoBoundedFormula M f (fun i ↦ (ts i).relabel Sum.inl) (fun i ↦ (ss i).relabel Sum.inl)

private theorem isQF_foldr_inf {L : Language.{u, v}} {α : Type w'} {m : ℕ}
    (l : List (L.BoundedFormula α m)) (hl : ∀ φ ∈ l, φ.IsQF) :
    (l.foldr (· ⊓ ·) ⊤).IsQF := by
  induction l with
  | nil => exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | cons φ l ih =>
    have hφ : φ.IsQF := hl φ List.mem_cons_self
    have hl' : (l.foldr (· ⊓ ·) ⊤).IsQF := ih (fun ψ hψ ↦ hl ψ (List.mem_cons_of_mem φ hψ))
    exact BoundedFormula.IsQF.inf hφ hl'

private theorem isQF_bounded_iInf {L : Language.{u, v}} {α β : Type*} [Finite β] {m : ℕ}
    (g : β → L.BoundedFormula α m) (hg : ∀ b, (g b).IsQF) :
    (BoundedFormula.iInf g).IsQF := by
  refine isQF_foldr_inf _ ?_
  intro φ hφ
  rw [List.mem_map] at hφ
  rcases hφ with ⟨b, _, rfl⟩
  exact hg b

/-- Every joint monotonicity formula `ψ(f, t̄, s̄)` is quantifier-free. -/
theorem isQF_jointMonoBoundedFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} {n m : ℕ} (f : L.Functions n)
    (ts ss : Fin n → L.Term (α ⊕ Fin m)) :
    (jointMonoBoundedFormula M f ts ss).IsQF := by
  refine BoundedFormula.IsQF.imp ?_ (Relations.isQF leSymb _)
  refine BoundedFormula.IsQF.inf (BoundedFormula.IsQF.inf ?_ ?_) ?_
  · exact isQF_bounded_iInf _ (fun _ ↦ Relations.isQF leSymb _)
  · exact isQF_bounded_iInf _ (fun _ ↦ Relations.isQF leSymb _)
  · exact isQF_bounded_iInf _
      (fun _ ↦ BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))

/-- Every instantiated monotonicity lemma `ψ(f, t̄, s̄) : L.Formula α` is quantifier-free. -/
theorem isQF_jointMonoFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} {n : ℕ} (f : L.Functions n)
    (ts ss : Fin n → L.Term α) :
    (jointMonoFormula M f ts ss).IsQF :=
  isQF_jointMonoBoundedFormula M f _ _

private theorem realize_bounded_iInf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {α β : Type*} [Finite β] {m : ℕ} (g : β → L.BoundedFormula α m)
    (v : α → A) (xs : Fin m → A) :
    (BoundedFormula.iInf g).Realize v xs ↔ ∀ b : β, (g b).Realize v xs := by
  simp only [BoundedFormula.iInf, BoundedFormula.realize_foldr_inf, List.mem_map,
    Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]

/-- Realization of `jointMonoBoundedFormula M f ts ss` in any `L`-structure `S`. -/
theorem realize_jointMonoBoundedFormula_iff {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {A : Type w} (S : L.Structure A) {α : Type w'} {n m : ℕ}
    (f : L.Functions n) (ts ss : Fin n → L.Term (α ⊕ Fin m))
    (v : α → A) (xs : Fin m → A) :
    @BoundedFormula.Realize L A S α m (jointMonoBoundedFormula M f ts ss) v xs ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      ArgLe (M.spec f)
        (fun i ↦ @Term.realize L A S _ (Sum.elim v xs) (ts i))
        (fun i ↦ @Term.realize L A S _ (Sum.elim v xs) (ss i)) →
        @Structure.funMap L A S n f (fun i ↦ @Term.realize L A S _ (Sum.elim v xs) (ts i)) ≤
        @Structure.funMap L A S n f (fun i ↦ @Term.realize L A S _ (Sum.elim v xs) (ss i)) := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  simp only [jointMonoBoundedFormula, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_bounded_iInf, Term.realize_le, Term.realize_func, BoundedFormula.realize_bdEqual,
    Subtype.forall, Finset.mem_filter, Finset.mem_univ, true_and, ArgLe, and_assoc, and_imp]

/-- Realization of `jointMonoFormula M f ts ss` in any `L`-structure `S`. -/
theorem realize_jointMonoFormula_iff {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {A : Type w} (S : L.Structure A) {α : Type w'} {n : ℕ}
    (f : L.Functions n) (ts ss : Fin n → L.Term α) (v : α → A) :
    @Formula.Realize L A S α (jointMonoFormula M f ts ss) v ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      ArgLe (M.spec f)
        (fun i ↦ @Term.realize L A S _ v (ts i))
        (fun i ↦ @Term.realize L A S _ v (ss i)) →
        @Structure.funMap L A S n f (fun i ↦ @Term.realize L A S _ v (ts i)) ≤
        @Structure.funMap L A S n f (fun i ↦ @Term.realize L A S _ v (ss i)) := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  change @BoundedFormula.Realize L A S α 0 (jointMonoBoundedFormula M f _ _) v default ↔ _
  rw [realize_jointMonoBoundedFormula_iff]
  simp only [Term.realize_relabel, Sum.elim_comp_inl]

/-- The aggregated universally quantified monotonicity sentence
`∀ x̄, ȳ. ψ(f, x̄, ȳ)` from Theorem 1 (`thm:reformulation`) and Section 6.1
(`quantified-aggregated`). -/
noncomputable def aggregatedMonoSentence {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {n : ℕ} (f : L.Functions n) : L.Sentence :=
  let xs : Fin n → L.Term (Empty ⊕ Fin (n + n)) :=
    fun i ↦ Term.var (Sum.inr (Fin.castAdd n i))
  let ys : Fin n → L.Term (Empty ⊕ Fin (n + n)) :=
    fun i ↦ Term.var (Sum.inr (Fin.natAdd n i))
  (jointMonoBoundedFormula M f xs ys).alls

/-- Realization of `aggregatedMonoSentence M f` in any `L`-structure `S`. -/
theorem realize_aggregatedMonoSentence_iff {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {A : Type w} (S : L.Structure A) {n : ℕ} (f : L.Functions n) :
    @Sentence.Realize L A S (aggregatedMonoSentence M f) ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      ∀ x y : Fin n → A, ArgLe (M.spec f) x y →
        @Structure.funMap L A S n f x ≤ @Structure.funMap L A S n f y := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  simp only [aggregatedMonoSentence, Sentence.Realize, BoundedFormula.realize_alls,
    realize_jointMonoBoundedFormula_iff, Term.realize_var, Sum.elim_inr]
  constructor
  · intro h x y hxy
    have hApp := h (Fin.append x y)
    have hLeft : (fun i : Fin n ↦ Fin.append x y (Fin.castAdd n i)) = x := by
      funext i; exact Fin.append_left x y i
    have hRight : (fun i : Fin n ↦ Fin.append x y (Fin.natAdd n i)) = y := by
      funext i; exact Fin.append_right x y i
    rw [hLeft, hRight] at hApp
    exact hApp hxy
  · intro h zs hzs
    exact h (fun i ↦ zs (Fin.castAdd n i)) (fun i ↦ zs (Fin.natAdd n i)) hzs

/-- **Theorem 1 (`thm:reformulation`, `arXiv:2604.07496`, Section 5.2)**:
For any `L`-structure `(A, S)` whose order relation `≤^A` is a preorder (in particular, any
structure in a totally ordered theory `T`) and any disjoint monotonicity specification `M`,
`A ⊨ M` holds if and only if every function symbol `f` satisfies `∀ x̄, ȳ. ψ(f, x̄, ȳ)`. -/
theorem reformulation_theorem {L : Language.{u, v}} [L.IsOrdered]
    {A : Type w} (S : L.Structure A) [hPre : @Theory.Model L A S L.preorderTheory]
    {M : MonoSpec L} (hDisj : M.IsDisjoint) :
    SatisfiesMonoSpec M S ↔
      ∀ {n : ℕ} (f : L.Functions n), @Sentence.Realize L A S (aggregatedMonoSentence M f) := by
  let _ : L.Structure A := S
  let _ : Preorder A := L.preorderOfModels A
  rw [MonoSpec.isDisjoint_iff] at hDisj
  rw [satisfiesMonoSpec_iff]
  dsimp only
  constructor
  · intro hM n f
    rw [realize_aggregatedMonoSentence_iff]
    dsimp only
    exact (satisfiesArgSpec_iff_forall_argLe (hDisj f)).mp (hM f)
  · intro hAgg n f
    have hF := (realize_aggregatedMonoSentence_iff M S f).mp (hAgg f)
    dsimp only at hF
    exact (satisfiesArgSpec_iff_forall_argLe (hDisj f)).mpr hF

/-- Corollary of Theorem 1 specialized directly to models `(A, S) ∈ T` of a totally ordered
theory `T` (matching the standing assumption of Section 3). -/
theorem reformulation_theorem_of_mem_theory {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {A : Type w} [Nonempty A] {S : L.Structure A} (hAS : T.mem A S)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) :
    SatisfiesMonoSpec M S ↔
      ∀ {n : ℕ} (f : L.Functions n), @Sentence.Realize L A S (aggregatedMonoSentence M f) := by
  let _ : L.Structure A := S
  have : A ⊨ L.linearOrderTheory := (isTotallyOrderedTheory_iff.mp hOrd) A S hAS
  exact reformulation_theorem S hDisj

/-- On a total order, removing overlapping indices `f_m ∩ f_a` from the ordered premise in `ψ`
(leaving indices in `f_m ∩ f_a` unconstrained in the premise, reflecting constancy in those
arguments) yields an exact reformulation even without disjointness. -/
def ArgMonoSpec.cleanOverlap {n : ℕ} (s : ArgMonoSpec n) : ArgMonoSpec n where
  mono := s.mono \ s.anti
  anti := s.anti \ s.mono

/-- Generalized total-order reformulation without disjointness: on any linear order, a function
satisfies `(f_m, f_a)` (even if `f_m ∩ f_a ≠ ∅`) iff `x_i ≤ y_i` on `f_m \ f_a`, `y_i ≤ x_i` on
`f_a \ f_m`, and `x_i = y_i` outside `f_m ∪ f_a` implies `f(x̄) ≤ f(ȳ)`. -/
theorem satisfiesArgSpec_iff_total_nonDisjoint {A : Type*} [LinearOrder A] {n : ℕ}
    {s : ArgMonoSpec n} {f : (Fin n → A) → A} :
    SatisfiesArgSpec s f ↔
      ∀ x y : Fin n → A,
        (∀ i ∈ s.mono \ s.anti, x i ≤ y i) →
        (∀ i ∈ s.anti \ s.mono, y i ≤ x i) →
        (∀ i : Fin n, i ∉ s.mono → i ∉ s.anti → x i = y i) →
        f x ≤ f y := by
  constructor
  · intro hf x y hm ha hu
    rw [satisfiesArgSpec_iff] at hf
    have hStep : ∀ k ≤ n, f x ≤ f (stepVec x y k) := by
      intro k
      induction k with
      | zero => intro _; rw [stepVec_zero]
      | succ k ih =>
        intro hk
        have hkn : k < n := Nat.lt_of_succ_le hk
        have hPrev := ih (Nat.le_of_lt hkn)
        let i : Fin n := ⟨k, hkn⟩
        have hAt : stepVec x y k i = x i := by simp [stepVec, i]
        rw [stepVec_succ x y hkn]
        refine le_trans hPrev ?_
        by_cases him : i ∈ s.mono
        · by_cases hia : i ∈ s.anti
          · rcases le_total (x i) (y i) with hle | hge
            · exact (monotoneInArg_iff.mp (hf.1 i him)) _ _ (by rw [hAt]; exact hle)
            · exact (antitoneInArg_iff_le_update_of_le.mp (hf.2 i hia)) _ _
                (by rw [hAt]; exact hge)
          · have hle : x i ≤ y i := hm i (Finset.mem_sdiff.mpr ⟨him, hia⟩)
            exact (monotoneInArg_iff.mp (hf.1 i him)) _ _ (by rw [hAt]; exact hle)
        · by_cases hia : i ∈ s.anti
          · have hle : y i ≤ x i := ha i (Finset.mem_sdiff.mpr ⟨hia, him⟩)
            exact (antitoneInArg_iff_le_update_of_le.mp (hf.2 i hia)) _ _
              (by rw [hAt]; exact hle)
          · have heq : y i = stepVec x y k i := by rw [hAt]; exact (hu i him hia).symm
            rw [heq, Function.update_eq_self]
    simpa [stepVec_self] using hStep n (le_refl n)
  · intro h
    rw [satisfiesArgSpec_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [monotoneInArg_iff]
      intro a b hab
      refine h a (Function.update a i b) ?_ ?_ ?_
      · intro j _
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using hab
        · simp [Function.update_of_ne hji]
      · intro j hj
        have hji : j ≠ i := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
        simp [Function.update_of_ne hji]
      · intro j hjm _
        have hji : j ≠ i := fun heq ↦ hjm (heq ▸ hi)
        simp [Function.update_of_ne hji]
    · rw [antitoneInArg_iff]
      intro a b hab
      refine h (Function.update a i b) a ?_ ?_ ?_
      · intro j hj
        have hji : j ≠ i := fun heq ↦ (Finset.mem_sdiff.mp hj).2 (heq ▸ hi)
        simp [Function.update_of_ne hji]
      · intro j _
        by_cases hji : j = i
        · subst hji; simpa [Function.update_self] using hab
        · simp [Function.update_of_ne hji]
      · intro j _ hja
        have hji : j ≠ i := fun heq ↦ hja (heq ▸ hi)
        simp [Function.update_of_ne hji]

/-! ### Subterms `terms(φ)` and Syntactic Size -/

/-- The finite set of all subterms of a term `t`. -/
noncomputable def termSubterms {L : Language.{u, v}} {α : Type w'} :
    L.Term α → Finset (L.Term α)
  | Term.var a => {Term.var a}
  | Term.func f ts => by
    classical
    exact insert (Term.func f ts) (Finset.univ.biUnion fun i ↦ termSubterms (ts i))

/-- Syntactic AST size of a term `t`. -/
def termSize {L : Language.{u, v}} {α : Type w'} : L.Term α → ℕ
  | Term.var _ => 1
  | Term.func _ ts => 1 + ∑ i, termSize (ts i)

theorem self_mem_termSubterms {L : Language.{u, v}} {α : Type w'} (t : L.Term α) :
    t ∈ termSubterms t := by
  classical
  cases t with
  | var a => simp [termSubterms]
  | func f ts => simp [termSubterms]

theorem arg_mem_termSubterms {L : Language.{u, v}} {α : Type w'} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) (i : Fin n) :
    ts i ∈ termSubterms (Term.func f ts) := by
  classical
  simp only [termSubterms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact Or.inr ⟨i, self_mem_termSubterms (ts i)⟩

theorem termSubterms_subset_of_mem {L : Language.{u, v}} {α : Type w'}
    {t u : L.Term α} (hu : u ∈ termSubterms t) : termSubterms u ⊆ termSubterms t := by
  classical
  induction t with
  | var a =>
    simp only [termSubterms, Finset.mem_singleton] at hu
    subst hu
    exact Finset.Subset.rfl
  | func f ts ih =>
    simp only [termSubterms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
      true_and] at hu
    rcases hu with rfl | ⟨i, hi⟩
    · exact Finset.Subset.rfl
    · refine Finset.Subset.trans (ih i hi) ?_
      intro w hw
      simp only [termSubterms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact Or.inr ⟨i, hw⟩

theorem card_termSubterms_le_termSize {L : Language.{u, v}} {α : Type w'} (t : L.Term α) :
    (termSubterms t).card ≤ termSize t := by
  classical
  induction t with
  | var a => simp [termSubterms, termSize]
  | func f ts ih =>
    simp only [termSubterms, termSize]
    calc
      (insert (Term.func f ts) (Finset.univ.biUnion fun i ↦ termSubterms (ts i))).card
          ≤ (Finset.univ.biUnion fun i ↦ termSubterms (ts i)).card + 1 :=
            Finset.card_insert_le _ _
      _ ≤ (∑ i, (termSubterms (ts i)).card) + 1 := by
            gcongr
            exact Finset.card_biUnion_le
      _ ≤ (∑ i, termSize (ts i)) + 1 := by
            gcongr with i _
            exact ih i
      _ = 1 + ∑ i, termSize (ts i) := Nat.add_comm _ _

theorem mem_termSubterms_var_iff {L : Language.{u, v}} {α : Type w'}
    (a : α) (u : L.Term α) : u ∈ termSubterms (Term.var a : L.Term α) ↔ u = Term.var a := by
  simp [termSubterms]

theorem mem_termSubterms_func_iff {L : Language.{u, v}} {α : Type w'} {n : ℕ}
    (f : L.Functions n) (ts : Fin n → L.Term α) (u : L.Term α) :
    u ∈ termSubterms (Term.func f ts) ↔ u = Term.func f ts ∨ ∃ i, u ∈ termSubterms (ts i) := by
  classical
  simp [termSubterms]

/-- Removes the vacuous `Fin 0` bound-variable component from a term in `L.Term (α ⊕ Fin 0)`. -/
def unliftZeroTerm {L : Language.{u, v}} {α : Type w'} (t : L.Term (α ⊕ Fin 0)) : L.Term α :=
  t.relabel (Sum.elim id Fin.elim0)

@[simp]
theorem unliftZeroTerm_relabel_inl {L : Language.{u, v}} {α : Type w'} (t : L.Term α) :
    unliftZeroTerm (t.relabel (Sum.inl : α → α ⊕ Fin 0)) = t := by
  simp [unliftZeroTerm, Term.relabel_relabel]

private theorem realize_unliftZeroTerm {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {α : Type w'} (t : L.Term (α ⊕ Fin 0)) (v : α → A) (xs : Fin 0 → A) :
    (unliftZeroTerm t).realize v = t.realize (Sum.elim v xs) := by
  simp only [unliftZeroTerm, Term.realize_relabel]
  congr 1
  funext x
  rcases x with a | i
  · rfl
  · exact Fin.elim0 i

/-- The finite set `terms(φ)` of all subterms occurring in a quantifier-free formula
`φ : L.Formula α` (Section 2, `sec:preliminaries`). -/
noncomputable def formulaSubterms {L : Language.{u, v}} {α : Type w'} :
    L.Formula α → Finset (L.Term α)
  | BoundedFormula.falsum => ∅
  | BoundedFormula.equal t₁ t₂ => by
    classical
    exact termSubterms (unliftZeroTerm t₁) ∪ termSubterms (unliftZeroTerm t₂)
  | BoundedFormula.rel _ ts => by
    classical
    exact Finset.univ.biUnion fun i ↦ termSubterms (unliftZeroTerm (ts i))
  | BoundedFormula.imp φ₁ φ₂ => by
    classical
    exact formulaSubterms φ₁ ∪ formulaSubterms φ₂
  | BoundedFormula.all _ => ∅

/-- Syntactic AST size `|φ|` of a quantifier-free formula `φ : L.Formula α`. -/
def formulaSize {L : Language.{u, v}} {α : Type w'} : L.Formula α → ℕ
  | BoundedFormula.falsum => 1
  | BoundedFormula.equal t₁ t₂ => 1 + termSize (unliftZeroTerm t₁) + termSize (unliftZeroTerm t₂)
  | BoundedFormula.rel _ ts => 1 + ∑ i, termSize (unliftZeroTerm (ts i))
  | BoundedFormula.imp φ₁ φ₂ => 1 + formulaSize φ₁ + formulaSize φ₂
  | BoundedFormula.all _ => 1

theorem mem_formulaSubterms_equal_iff {L : Language.{u, v}} {α : Type w'}
    (t₁ t₂ : L.Term α) (u : L.Term α) :
    u ∈ formulaSubterms (Term.equal t₁ t₂) ↔ u ∈ termSubterms t₁ ∨ u ∈ termSubterms t₂ := by
  classical
  simp [Term.equal, Term.bdEqual, formulaSubterms]

theorem mem_formulaSubterms_imp_iff {L : Language.{u, v}} {α : Type w'}
    (φ₁ φ₂ : L.Formula α) (u : L.Term α) :
    u ∈ formulaSubterms (φ₁.imp φ₂) ↔ u ∈ formulaSubterms φ₁ ∨ u ∈ formulaSubterms φ₂ := by
  classical
  simp [formulaSubterms]

theorem mem_formulaSubterms_not_iff {L : Language.{u, v}} {α : Type w'}
    (φ : L.Formula α) (u : L.Term α) :
    u ∈ formulaSubterms φ.not ↔ u ∈ formulaSubterms φ := by
  classical
  change u ∈ formulaSubterms (φ.imp BoundedFormula.falsum) ↔ _
  simp [formulaSubterms]

theorem mem_formulaSubterms_inf_iff {L : Language.{u, v}} {α : Type w'}
    (φ₁ φ₂ : L.Formula α) (u : L.Term α) :
    u ∈ formulaSubterms (φ₁ ⊓ φ₂) ↔ u ∈ formulaSubterms φ₁ ∨ u ∈ formulaSubterms φ₂ := by
  classical
  change u ∈ formulaSubterms ((φ₁.imp φ₂.not).not) ↔ _
  rw [mem_formulaSubterms_not_iff, mem_formulaSubterms_imp_iff, mem_formulaSubterms_not_iff]

theorem mem_formulaSubterms_rel₂_iff {L : Language.{u, v}} {α : Type w'}
    (R : L.Relations 2) (t₁ t₂ : L.Term (α ⊕ Fin 0)) (u : L.Term α) :
    u ∈ formulaSubterms (R.boundedFormula₂ t₁ t₂) ↔
      u ∈ termSubterms (unliftZeroTerm t₁) ∨ u ∈ termSubterms (unliftZeroTerm t₂) := by
  classical
  simp [Relations.boundedFormula₂, Relations.boundedFormula, formulaSubterms, Fin.exists_fin_two]

theorem mem_formulaSubterms_lt_iff {L : Language.{u, v}} [L.IsOrdered] {α : Type w'}
    (t₁ t₂ : L.Term α) (u : L.Term α) :
    u ∈ formulaSubterms (Term.lt (t₁.relabel Sum.inl) (t₂.relabel Sum.inl)) ↔
      u ∈ termSubterms t₁ ∨ u ∈ termSubterms t₂ := by
  rw [Term.lt, mem_formulaSubterms_inf_iff, mem_formulaSubterms_not_iff,
      Term.le, Term.le, mem_formulaSubterms_rel₂_iff, mem_formulaSubterms_rel₂_iff,
      unliftZeroTerm_relabel_inl, unliftZeroTerm_relabel_inl]
  tauto

theorem formulaSubterms_closed {L : Language.{u, v}} {α : Type w'}
    {φ : L.Formula α} {t u : L.Term α}
    (ht : t ∈ formulaSubterms φ) (hu : u ∈ termSubterms t) : u ∈ formulaSubterms φ := by
  classical
  cases φ with
  | falsum => simp [formulaSubterms] at ht
  | equal t₁ t₂ =>
    simp only [formulaSubterms, Finset.mem_union] at ht ⊢
    rcases ht with h1 | h2
    · exact Or.inl (termSubterms_subset_of_mem h1 hu)
    · exact Or.inr (termSubterms_subset_of_mem h2 hu)
  | rel R ts =>
    simp only [formulaSubterms, Finset.mem_biUnion, Finset.mem_univ, true_and] at ht ⊢
    rcases ht with ⟨i, hi⟩
    exact ⟨i, termSubterms_subset_of_mem hi hu⟩
  | imp φ₁ φ₂ =>
    simp only [formulaSubterms, Finset.mem_union] at ht ⊢
    rcases ht with h1 | h2
    · exact Or.inl (formulaSubterms_closed h1 hu)
    · exact Or.inr (formulaSubterms_closed h2 hu)
  | all _ => simp [formulaSubterms] at ht

theorem card_formulaSubterms_le_formulaSize {L : Language.{u, v}} {α : Type w'}
    (φ : L.Formula α) : (formulaSubterms φ).card ≤ formulaSize φ := by
  classical
  cases φ with
  | falsum => simp [formulaSubterms, formulaSize]
  | equal t₁ t₂ =>
    simp only [formulaSubterms, formulaSize]
    calc
      (termSubterms (unliftZeroTerm t₁) ∪ termSubterms (unliftZeroTerm t₂)).card
          ≤ (termSubterms (unliftZeroTerm t₁)).card + (termSubterms (unliftZeroTerm t₂)).card :=
            Finset.card_union_le _ _
      _ ≤ termSize (unliftZeroTerm t₁) + termSize (unliftZeroTerm t₂) :=
            Nat.add_le_add (card_termSubterms_le_termSize _) (card_termSubterms_le_termSize _)
      _ ≤ 1 + termSize (unliftZeroTerm t₁) + termSize (unliftZeroTerm t₂) := by
            omega
  | rel R ts =>
    simp only [formulaSubterms, formulaSize]
    calc
      (Finset.univ.biUnion fun i ↦ termSubterms (unliftZeroTerm (ts i))).card
          ≤ ∑ i, (termSubterms (unliftZeroTerm (ts i))).card := Finset.card_biUnion_le
      _ ≤ ∑ i, termSize (unliftZeroTerm (ts i)) := by
            gcongr with i _
            exact card_termSubterms_le_termSize _
      _ ≤ 1 + ∑ i, termSize (unliftZeroTerm (ts i)) := Nat.le_add_left _ _
  | imp φ₁ φ₂ =>
    simp only [formulaSubterms, formulaSize]
    have ih1 := card_formulaSubterms_le_formulaSize φ₁
    have ih2 := card_formulaSubterms_le_formulaSize φ₂
    calc
      (formulaSubterms φ₁ ∪ formulaSubterms φ₂).card
          ≤ (formulaSubterms φ₁).card + (formulaSubterms φ₂).card := Finset.card_union_le _ _
      _ ≤ formulaSize φ₁ + formulaSize φ₂ := Nat.add_le_add ih1 ih2
      _ ≤ 1 + formulaSize φ₁ + formulaSize φ₂ := by omega
  | all _ => simp [formulaSubterms, formulaSize]

/-- A quantifier-free formula `φ` has the same truth value in two structures `S, S'` on `A` that
agree on all relations and evaluate every subterm in `terms(φ)` to the same element. -/
theorem realize_congr_of_subterms {L : Language.{u, v}} {A : Type w} (S S' : L.Structure A)
    {α : Type w'} {φ : L.Formula α} (hQF : φ.IsQF) (v : α → A)
    (hRel : ∀ {n : ℕ} (R : L.Relations n) (xs : Fin n → A),
      @Structure.RelMap L A S n R xs ↔ @Structure.RelMap L A S' n R xs)
    (hTerm : ∀ t ∈ formulaSubterms φ,
      @Term.realize L A S α v t = @Term.realize L A S' α v t) :
    @Formula.Realize L A S α φ v ↔ @Formula.Realize L A S' α φ v := by
  classical
  cases hQF with
  | falsum => exact Iff.rfl
  | of_isAtomic hAt =>
    cases hAt with
    | equal t₁ t₂ =>
      change @Term.realize L A S _ (Sum.elim v default) t₁ =
          @Term.realize L A S _ (Sum.elim v default) t₂ ↔
        @Term.realize L A S' _ (Sum.elim v default) t₁ =
          @Term.realize L A S' _ (Sum.elim v default) t₂
      rw [← @realize_unliftZeroTerm L A S α t₁ v default,
          ← @realize_unliftZeroTerm L A S α t₂ v default,
          ← @realize_unliftZeroTerm L A S' α t₁ v default,
          ← @realize_unliftZeroTerm L A S' α t₂ v default]
      have h1 : unliftZeroTerm t₁ ∈ formulaSubterms (BoundedFormula.equal t₁ t₂) := by
        simp [formulaSubterms, self_mem_termSubterms]
      have h2 : unliftZeroTerm t₂ ∈ formulaSubterms (BoundedFormula.equal t₁ t₂) := by
        simp [formulaSubterms, self_mem_termSubterms]
      rw [hTerm _ h1, hTerm _ h2]
    | rel R ts =>
      change @Structure.RelMap L A S _ R
          (fun i ↦ @Term.realize L A S _ (Sum.elim v default) (ts i)) ↔
        @Structure.RelMap L A S' _ R
          (fun i ↦ @Term.realize L A S' _ (Sum.elim v default) (ts i))
      have hArgs : (fun i ↦ @Term.realize L A S _ (Sum.elim v default) (ts i)) =
          (fun i ↦ @Term.realize L A S' _ (Sum.elim v default) (ts i)) := by
        funext i
        rw [← @realize_unliftZeroTerm L A S α (ts i) v default,
            ← @realize_unliftZeroTerm L A S' α (ts i) v default]
        refine hTerm _ ?_
        simp only [Relations.boundedFormula, formulaSubterms, Finset.mem_biUnion,
          Finset.mem_univ, true_and]
        exact ⟨i, self_mem_termSubterms _⟩
      rw [hArgs]
      exact hRel R _
  | imp h₁ h₂ =>
    have ih1 := realize_congr_of_subterms S S' h₁ v hRel
      (fun t ht ↦ hTerm t (by simp only [formulaSubterms, Finset.mem_union]; exact Or.inl ht))
    have ih2 := realize_congr_of_subterms S S' h₂ v hRel
      (fun t ht ↦ hTerm t (by simp only [formulaSubterms, Finset.mem_union]; exact Or.inr ht))
    exact imp_congr ih1 ih2

/-! ### Finite-Domain Monotone Extension into Any Lattice -/

/-- Extends a function `h : P → A` from a finite subset `D ⊆ P` to a globally monotone function
`P → A` into any nonempty lattice `A`, via
`ĥ(x) = ⋁ { h(a) | a ∈ D, a ≤ x }` if nonempty and `⋀ { h(a) | a ∈ D }` otherwise
(matching the `A^↑` construction of Section 5.2 and Sofronie-Stokkermans 2007). -/
noncomputable def monotoneExtend {P : Type*} [Preorder P] {A : Type*} [Lattice A] [Nonempty A]
    (D : Finset P) (h : P → A) (x : P) : A := by
  classical
  exact if hD : D.Nonempty then
    if hL : (D.filter (fun a ↦ a ≤ x)).Nonempty then
      (D.filter (fun a ↦ a ≤ x)).sup' hL h
    else
      D.inf' hD h
  else
    Classical.arbitrary A

/-- `monotoneExtend D h` is always globally monotone on `P` (regardless of whether `h` is monotone
on `D`). -/
theorem monotone_monotoneExtend {P : Type*} [Preorder P] {A : Type*} [Lattice A] [Nonempty A]
    (D : Finset P) (h : P → A) : Monotone (monotoneExtend D h) := by
  classical
  intro x y hxy
  unfold monotoneExtend
  by_cases hD : D.Nonempty
  · simp only [hD, ↓reduceDIte]
    by_cases hLx : (D.filter (fun a ↦ a ≤ x)).Nonempty
    · have hLy : (D.filter (fun a ↦ a ≤ y)).Nonempty := by
        rcases hLx with ⟨a, ha⟩
        rcases Finset.mem_filter.mp ha with ⟨haD, hax⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨haD, le_trans hax hxy⟩⟩
      simp only [hLx, hLy, ↓reduceDIte]
      refine Finset.sup'_le hLx _ fun a ha ↦ ?_
      rcases Finset.mem_filter.mp ha with ⟨haD, hax⟩
      have haY : a ∈ D.filter (fun b ↦ b ≤ y) := Finset.mem_filter.mpr ⟨haD, le_trans hax hxy⟩
      exact Finset.le_sup' h haY
    · simp only [hLx, ↓reduceDIte]
      by_cases hLy : (D.filter (fun a ↦ a ≤ y)).Nonempty
      · simp only [hLy, ↓reduceDIte]
        rcases hLy with ⟨b, hb⟩
        exact le_trans (Finset.inf'_le h (Finset.mem_filter.mp hb).1) (Finset.le_sup' h hb)
      · simp only [hLy, ↓reduceDIte]
        exact le_refl _
  · simp only [hD, ↓reduceDIte]
    exact le_refl _

/-- If `h` is monotone on `D`, then `monotoneExtend D h` agrees with `h` on every point `d ∈ D`. -/
theorem monotoneExtend_eq_of_mem {P : Type*} [Preorder P] {A : Type*} [Lattice A] [Nonempty A]
    {D : Finset P} {h : P → A}
    (hMono : ∀ a ∈ D, ∀ b ∈ D, a ≤ b → h a ≤ h b) {d : P} (hd : d ∈ D) :
    monotoneExtend D h d = h d := by
  classical
  have hD : D.Nonempty := ⟨d, hd⟩
  have hdL : d ∈ D.filter (fun a ↦ a ≤ d) := Finset.mem_filter.mpr ⟨hd, le_refl d⟩
  have hL : (D.filter (fun a ↦ a ≤ d)).Nonempty := ⟨d, hdL⟩
  unfold monotoneExtend
  simp only [hD, hL, ↓reduceDIte]
  refine le_antisymm ?_ (Finset.le_sup' h hdL)
  refine Finset.sup'_le hL _ fun a ha ↦ ?_
  rcases Finset.mem_filter.mp ha with ⟨haD, had⟩
  exact hMono a haD d hd had

/-! ### Eager Quantifier Instantiation `φ^inst_M` and Theorem 2 (`thm:eager`) -/

/-- The finite set of all ordered pairs `(f(t̄), f(s̄))` of applications of the same constrained
function symbol `f` occurring in `terms(φ)` (Theorem 2, `thm:eager`). -/
noncomputable def monoLemmaPairs {L : Language.{u, v}} (M : MonoSpec L) {α : Type w'}
    (φ : L.Formula α) : Finset (L.Term α × L.Term α) := by
  classical
  exact ((formulaSubterms φ) ×ˢ (formulaSubterms φ)).filter fun p ↦
    ∃ (n : ℕ) (f : L.Functions n) (ts ss : Fin n → L.Term α),
      (M.spec f).IsConstrained ∧ p.1 = Term.func f ts ∧ p.2 = Term.func f ss

/-- The monotonicity lemma `ψ(f, t̄, s̄)` associated to a pair `(f(t̄), f(s̄))` of terms (defaulting
to `⊤` on non-matching pairs). -/
noncomputable def lemmaOfPair {L : Language.{u, v}} [L.IsOrdered] (M : MonoSpec L) {α : Type w'}
    (p : L.Term α × L.Term α) : L.Formula α := by
  classical
  exact match p.1, p.2 with
  | Term.func (l := n₁) f₁ ts₁, Term.func (l := n₂) f₂ ts₂ =>
    if h : n₁ = n₂ then
      let f₂' : L.Functions n₁ := h ▸ f₂
      if f₁ = f₂' then
        jointMonoFormula M f₁ ts₁ (fun i ↦ ts₂ (Fin.cast h i))
      else ⊤
    else ⊤
  | _, _ => ⊤

theorem lemmaOfPair_func_self {L : Language.{u, v}} [L.IsOrdered] (M : MonoSpec L)
    {α : Type w'} {n : ℕ} (f : L.Functions n) (ts ss : Fin n → L.Term α) :
    lemmaOfPair M (Term.func f ts, Term.func f ss) = jointMonoFormula M f ts ss := by
  classical
  unfold lemmaOfPair
  simp

theorem isQF_lemmaOfPair {L : Language.{u, v}} [L.IsOrdered] (M : MonoSpec L) {α : Type w'}
    (p : L.Term α × L.Term α) : (lemmaOfPair M p).IsQF := by
  classical
  rcases p with ⟨t₁, t₂⟩
  cases t₁ with
  | var _ =>
    unfold lemmaOfPair
    exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
  | func f₁ ts₁ =>
    cases t₂ with
    | var _ =>
      unfold lemmaOfPair
      exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
    | func f₂ ts₂ =>
      unfold lemmaOfPair
      dsimp only
      split_ifs
      · exact isQF_jointMonoFormula M _ _ _
      · exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum
      · exact BoundedFormula.IsQF.falsum.imp BoundedFormula.IsQF.falsum

/-- Exact quadratic upper bound on the number of monotonicity lemmas in terms of `|terms(φ)|`
(Section 5.2 and Section 5.3). -/
theorem card_monoLemmaPairs_le_subterms_sq {L : Language.{u, v}} (M : MonoSpec L) {α : Type w'}
    (φ : L.Formula α) : (monoLemmaPairs M φ).card ≤ (formulaSubterms φ).card ^ 2 := by
  classical
  calc
    (monoLemmaPairs M φ).card ≤ ((formulaSubterms φ) ×ˢ (formulaSubterms φ)).card :=
      Finset.card_filter_le _ _
    _ = (formulaSubterms φ).card * (formulaSubterms φ).card := Finset.card_product _ _
    _ = (formulaSubterms φ).card ^ 2 := (sq _).symm

/-- Exact quadratic upper bound `|monoLemmaPairs M φ| ≤ |φ|²` in terms of the formula size `|φ|`
(Section 5.2 and Section 5.3). -/
theorem card_monoLemmaPairs_le_size_sq {L : Language.{u, v}} (M : MonoSpec L) {α : Type w'}
    (φ : L.Formula α) : (monoLemmaPairs M φ).card ≤ (formulaSize φ) ^ 2 := by
  calc
    (monoLemmaPairs M φ).card ≤ (formulaSubterms φ).card ^ 2 :=
      card_monoLemmaPairs_le_subterms_sq M φ
    _ ≤ (formulaSize φ) ^ 2 :=
      Nat.pow_le_pow_left (card_formulaSubterms_le_formulaSize φ) 2

/-- The eagerly instantiated quantifier-free formula
`φ^inst_M ≡ φ ∧ ⋀_{f, f(t̄), f(s̄) ∈ terms(φ)} ψ(f, t̄, s̄)` from Theorem 2 (`thm:eager`). -/
noncomputable def eagerInstFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α) : L.Formula α :=
  φ ⊓ Formula.iInf (fun p : monoLemmaPairs M φ ↦ lemmaOfPair M p.1)

/-- If `φ` is quantifier-free, then `φ^inst_M` is quantifier-free. -/
theorem isQF_eagerInstFormula {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {α : Type w'} {φ : L.Formula α} (hQF : φ.IsQF) :
    (eagerInstFormula M φ).IsQF :=
  BoundedFormula.IsQF.inf hQF (isQF_bounded_iInf _ (fun p ↦ isQF_lemmaOfPair M p.1))

/-- Characterization of realization of `eagerInstFormula M φ` directly over `monoLemmaPairs M φ`. -/
theorem realize_eagerInstFormula_iff_pairs {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {A : Type w} (S : L.Structure A) {α : Type w'}
    (φ : L.Formula α) (v : α → A) :
    @Formula.Realize L A S α (eagerInstFormula M φ) v ↔
      @Formula.Realize L A S α φ v ∧
      ∀ p ∈ monoLemmaPairs M φ, @Formula.Realize L A S α (lemmaOfPair M p) v := by
  let _ : L.Structure A := S
  have hiInf : ∀ (g : monoLemmaPairs M φ → L.Formula α),
      (Formula.iInf g).Realize v ↔ ∀ p : monoLemmaPairs M φ, (g p).Realize v := by
    intro g
    simp only [Formula.iInf, BoundedFormula.iInf, Formula.Realize,
      BoundedFormula.realize_foldr_inf, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff]
  rw [eagerInstFormula, Formula.realize_inf, hiInf]
  simp only [Subtype.forall]

/-- Characterization of realization of `eagerInstFormula M φ`. -/
theorem realize_eagerInstFormula_iff {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {A : Type w} (S : L.Structure A) {α : Type w'}
    (φ : L.Formula α) (v : α → A) :
    @Formula.Realize L A S α (eagerInstFormula M φ) v ↔
      @Formula.Realize L A S α φ v ∧
      ∀ {n : ℕ} (f : L.Functions n) (ts ss : Fin n → L.Term α),
        (M.spec f).IsConstrained →
        Term.func f ts ∈ formulaSubterms φ →
        Term.func f ss ∈ formulaSubterms φ →
        @Formula.Realize L A S α (jointMonoFormula M f ts ss) v := by
  classical
  let _ : L.Structure A := S
  have hiInf : ∀ (g : monoLemmaPairs M φ → L.Formula α),
      (Formula.iInf g).Realize v ↔ ∀ p : monoLemmaPairs M φ, (g p).Realize v := by
    intro g
    simp only [Formula.iInf, BoundedFormula.iInf, Formula.Realize,
      BoundedFormula.realize_foldr_inf, List.mem_map, Finset.mem_toList, Finset.mem_univ,
      true_and, forall_exists_index, forall_apply_eq_imp_iff]
  rw [eagerInstFormula, Formula.realize_inf, hiInf]
  simp only [Subtype.forall, monoLemmaPairs, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨hφ, hLem⟩
    refine ⟨hφ, fun f ts ss hC hts hss ↦ ?_⟩
    have hPair := hLem (Term.func f ts, Term.func f ss) ⟨⟨hts, hss⟩, _, f, ts, ss, hC, rfl, rfl⟩
    simpa [lemmaOfPair_func_self] using hPair
  · rintro ⟨hφ, hLem⟩
    refine ⟨hφ, ?_⟩
    rintro ⟨t₁, t₂⟩ ⟨⟨ht₁, ht₂⟩, n, f, ts, ss, hC, rfl, rfl⟩
    rw [lemmaOfPair_func_self]
    exact hLem f ts ss hC ht₁ ht₂

/-! ### Explicit Global Monotonization `A^↑` and Proof of Theorem 2 (`thm:eager`) -/

/-- The finite set of evaluated argument tuples `⟦t̄⟧_{A, v}` for all occurrences
`f(t̄) ∈ terms(φ)`. -/
private noncomputable def argDomain {L : Language.{u, v}} {A : Type w} (S : L.Structure A)
    {α : Type w'} (φ : L.Formula α) (v : α → A) {n : ℕ} (f : L.Functions n) :
    Finset (Fin n → A) := by
  classical
  exact ((formulaSubterms φ).filter fun t ↦
      ∃ ts : Fin n → L.Term α, t = Term.func f ts).image fun t ↦
    match t with
    | Term.func (l := m) _ ts =>
      if h : m = n then fun i ↦ @Term.realize L A S α v (ts (Fin.cast h.symm i))
      else fun _ ↦ @Term.realize L A S α v t
    | Term.var _ => fun _ ↦ @Term.realize L A S α v t

private theorem mem_argDomain_iff {L : Language.{u, v}} {A : Type w} (S : L.Structure A)
    {α : Type w'} (φ : L.Formula α) (v : α → A) {n : ℕ} (f : L.Functions n) (a : Fin n → A) :
    a ∈ argDomain S φ v f ↔
      ∃ ts : Fin n → L.Term α,
        Term.func f ts ∈ formulaSubterms φ ∧
        a = fun i ↦ @Term.realize L A S α v (ts i) := by
  classical
  simp only [argDomain, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨t, ⟨ht, ts, rfl⟩, rfl⟩
    refine ⟨ts, ht, ?_⟩
    simp
  · rintro ⟨ts, hts, rfl⟩
    refine ⟨Term.func f ts, ⟨hts, ts, rfl⟩, ?_⟩
    simp

/-- Explicit global monotonization `A^↑` of a lattice-ordered `L`-structure `(A, S)` relative to
`(M, φ, v)` (Section 5.2, lines 720–724 and 755–770): every constrained function symbol `f` is
reinterpreted via `monotoneExtend` over its finite domain of occurrences in `terms(φ)`, while
unconstrained function symbols and all relations remain untouched. -/
@[instance_reducible]
noncomputable def monotonizeStructure {L : Language.{u, v}}
    {A : Type w} [Lattice A] [Nonempty A] (S : L.Structure A)
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α) (v : α → A) : L.Structure A where
  funMap {n} f := by
    classical
    exact if (M.spec f).IsConstrained then
      @monotoneExtend (Fin n → A) (argPreorder (M.spec f)) A _ _
        (argDomain S φ v f) (@Structure.funMap L A S n f)
    else
      @Structure.funMap L A S n f
  RelMap {n} R xs := @Structure.RelMap L A S n R xs

private theorem monotonizeStructure_funMap_pos {L : Language.{u, v}}
    {A : Type w} [Lattice A] [Nonempty A] (S : L.Structure A)
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α) (v : α → A)
    {n : ℕ} (f : L.Functions n) (hC : (M.spec f).IsConstrained) (xs : Fin n → A) :
    @Structure.funMap L A (monotonizeStructure S M φ v) n f xs =
      @monotoneExtend (Fin n → A) (argPreorder (M.spec f)) A _ _
        (argDomain S φ v f) (@Structure.funMap L A S n f) xs := by
  classical
  change (if (M.spec f).IsConstrained then
      @monotoneExtend (Fin n → A) (argPreorder (M.spec f)) A _ _
        (argDomain S φ v f) (@Structure.funMap L A S n f)
    else @Structure.funMap L A S n f) xs = _
  simp only [hC, ↓reduceIte]

private theorem monotonizeStructure_funMap_neg {L : Language.{u, v}}
    {A : Type w} [Lattice A] [Nonempty A] (S : L.Structure A)
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α) (v : α → A)
    {n : ℕ} (f : L.Functions n) (hC : ¬ (M.spec f).IsConstrained) (xs : Fin n → A) :
    @Structure.funMap L A (monotonizeStructure S M φ v) n f xs =
      @Structure.funMap L A S n f xs := by
  classical
  change (if (M.spec f).IsConstrained then
      @monotoneExtend (Fin n → A) (argPreorder (M.spec f)) A _ _
        (argDomain S φ v f) (@Structure.funMap L A S n f)
    else @Structure.funMap L A S n f) xs = _
  simp only [hC, ↓reduceIte]

/-- `monotonizeStructure` agrees with `S` on all relations and on all function symbols outside
`M.support`. -/
theorem agreeOutside_monotonizeStructure {L : Language.{u, v}}
    {A : Type w} [Lattice A] [Nonempty A] (S : L.Structure A)
    (M : MonoSpec L) {α : Type w'} (φ : L.Formula α) (v : α → A) :
    AgreeOutside M.support S (monotonizeStructure S M φ v) := by
  rw [agreeOutside_iff]
  refine ⟨fun _ _ ↦ Iff.rfl, fun {n} f hf xs ↦ ?_⟩
  have hNotC : ¬ (M.spec f).IsConstrained := fun hC ↦ hf (MonoSpec.mem_support_iff.mpr hC)
  exact (monotonizeStructure_funMap_neg S M φ v f hNotC xs).symm

/-- For a disjoint specification `M`, `monotonizeStructure` always satisfies `M`. -/
theorem satisfiesMonoSpec_monotonizeStructure {L : Language.{u, v}} [L.IsOrdered]
    {A : Type w} [Lattice A] [Nonempty A] (S : L.Structure A)
    [hOrd : @Language.OrderedStructure L A _ _ S]
    {M : MonoSpec L} (hDisj : M.IsDisjoint) {α : Type w'} (φ : L.Formula α) (v : α → A) :
    SatisfiesMonoSpec M (monotonizeStructure S M φ v) := by
  rw [MonoSpec.isDisjoint_iff] at hDisj
  let _ : L.Structure A := monotonizeStructure S M φ v
  have hOrd' : @Language.OrderedStructure L A _ _ (monotonizeStructure S M φ v) :=
    ⟨fun x ↦ @Language.relMap_leSymb L A _ _ S hOrd x⟩
  rw [@satisfiesMonoSpec_iff_of_orderedStructure L _ M A _ (monotonizeStructure S M φ v) hOrd']
  intro n f
  by_cases hC : (M.spec f).IsConstrained
  · rw [satisfiesArgSpec_iff_forall_argLe (hDisj f)]
    intro x y hxy
    rw [monotonizeStructure_funMap_pos S M φ v f hC x,
        monotonizeStructure_funMap_pos S M φ v f hC y]
    exact @monotone_monotoneExtend (Fin n → A) (argPreorder (M.spec f)) A _ _
      (argDomain S φ v f) (@Structure.funMap L A S n f) x y hxy
  · rw [ArgMonoSpec.eq_empty_of_not_isConstrained hC]
    exact satisfiesArgSpec_empty _

/-- If `(S, v)` satisfies `φ^inst_M`, then every subterm `t ∈ terms(φ)` evaluates to the exact
same element in `monotonizeStructure S M φ v` as in `S`. -/
theorem realize_term_monotonizeStructure {L : Language.{u, v}} [L.IsOrdered]
    {A : Type w} [Lattice A] [Nonempty A] (S : L.Structure A)
    [hOrd : @Language.OrderedStructure L A _ _ S]
    {M : MonoSpec L} {α : Type w'} {φ : L.Formula α} {v : α → A}
    (hInst : @Formula.Realize L A S α (eagerInstFormula M φ) v)
    {t : L.Term α} (ht : t ∈ formulaSubterms φ) :
    @Term.realize L A (monotonizeStructure S M φ v) α v t = @Term.realize L A S α v t := by
  obtain ⟨_, hLem⟩ := (realize_eagerInstFormula_iff M S φ v).mp hInst
  have hle : ∀ a b : A, (@Language.leOfStructure L A _ S).le a b ↔ a ≤ b :=
    fun a b ↦ @Language.relMap_leSymb L A _ _ S hOrd ![a, b]
  induction t with
  | var a => rfl
  | func f ts ih =>
    have hArgs : (fun i ↦ @Term.realize L A (monotonizeStructure S M φ v) α v (ts i)) =
        (fun i ↦ @Term.realize L A S α v (ts i)) := by
      funext i
      exact ih i (formulaSubterms_closed ht (arg_mem_termSubterms f ts i))
    simp only [Term.realize_func, hArgs]
    by_cases hC : (M.spec f).IsConstrained
    · rw [monotonizeStructure_funMap_pos S M φ v f hC]
      refine @monotoneExtend_eq_of_mem (Fin _ → A) (argPreorder (M.spec f)) A _ _
        (argDomain S φ v f) (@Structure.funMap L A S _ f) ?_ _ ?_
      · intro a ha b hb hab
        rcases (mem_argDomain_iff S φ v f a).mp ha with ⟨ts₁, hts₁, rfl⟩
        rcases (mem_argDomain_iff S φ v f b).mp hb with ⟨ts₂, hts₂, rfl⟩
        have hReal := (realize_jointMonoFormula_iff M S f ts₁ ts₂ v).mp
          (hLem f ts₁ ts₂ hC hts₁ hts₂)
        dsimp only at hReal
        have habS : @ArgLe A (@Language.leOfStructure L A _ S) _ (M.spec f)
            (fun i ↦ @Term.realize L A S α v (ts₁ i))
            (fun i ↦ @Term.realize L A S α v (ts₂ i)) :=
          ⟨fun i hi ↦ (hle _ _).mpr (hab.1 i hi),
           fun i hi ↦ (hle _ _).mpr (hab.2.1 i hi),
           hab.2.2⟩
        exact (hle _ _).mp (hReal habS)
      · exact (mem_argDomain_iff S φ v f _).mpr ⟨ts, ht, rfl⟩
    · exact monotonizeStructure_funMap_neg S M φ v f hC _

/-- **Lattice Generalization of Theorem 2 (`arXiv:2604.07496`, Footnote 1 & Theorem 2)**:
If every model `(A, S) ∈ T` carries a lattice order matching `≤^A`, `M` is disjoint with
`M.support` jointly uninterpreted in `T`, and `φ` is quantifier-free, then `φ` is
`(T, M)`-satisfiable iff `φ^inst_M` is `T`-satisfiable. -/
theorem eager_equisatisfiable_lattice {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L}
    (hLat : ∀ (A : Type w) [Nonempty A] (S : L.Structure A), T.mem A S →
      ∃ (inst : Lattice A), @Language.OrderedStructure L A _ inst.toLE S)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hUnint : IsJointlyUninterpreted T M.support)
    {α : Type w'} {φ : L.Formula α} (hQF : φ.IsQF) :
    IsTMSatisfiable T M φ ↔ IsTSatisfiable T (eagerInstFormula M φ) := by
  rw [isTMSatisfiable_iff, isTSatisfiable_iff]
  constructor
  · rintro ⟨A, hne, S, v, hT, hM, hφ⟩
    rcases hLat A S hT with ⟨instLat, hOrd⟩
    refine ⟨A, hne, S, v, hT, (realize_eagerInstFormula_iff M S φ v).mpr ⟨hφ, ?_⟩⟩
    intro n f ts ss _ _ _
    rw [realize_jointMonoFormula_iff]
    dsimp only
    have hle : ∀ a b : A, (@Language.leOfStructure L A _ S).le a b ↔ a ≤ b :=
      fun a b ↦ @Language.relMap_leSymb L A _ _ S hOrd ![a, b]
    intro hArg
    have hMF : SatisfiesArgSpec (M.spec f) (@Structure.funMap L A S n f) :=
      (@satisfiesMonoSpec_iff_of_orderedStructure L _ M A _ S hOrd).mp hM f
    have hArg' : ArgLe (M.spec f)
        (fun i ↦ @Term.realize L A S α v (ts i))
        (fun i ↦ @Term.realize L A S α v (ss i)) :=
      ⟨fun i hi ↦ (hle _ _).mp (hArg.1 i hi),
       fun i hi ↦ (hle _ _).mp (hArg.2.1 i hi),
       hArg.2.2⟩
    exact (hle _ _).mpr (apply_le_of_argLe hMF hArg')
  · rintro ⟨A, hne, S, v, hT, hInst⟩
    rcases hLat A S hT with ⟨instLat, hOrd⟩
    let S' : L.Structure A := monotonizeStructure S M φ v
    have hT' : T.mem A S' :=
      ((isJointlyUninterpreted_iff.mp hUnint) A S S'
        (agreeOutside_monotonizeStructure S M φ v)).mp hT
    have hM' : SatisfiesMonoSpec M S' :=
      satisfiesMonoSpec_monotonizeStructure S hDisj φ v
    have hφ : @Formula.Realize L A S α φ v :=
      ((realize_eagerInstFormula_iff M S φ v).mp hInst).1
    have hφ' : @Formula.Realize L A S' α φ v :=
      (realize_congr_of_subterms S S' hQF v (fun _ _ ↦ Iff.rfl)
        (fun t ht ↦ (realize_term_monotonizeStructure S hInst ht).symm)).mp hφ
    exact ⟨A, hne, S', v, hT', hM', hφ'⟩

/-- **Theorem 2 (`thm:eager`, `arXiv:2604.07496`, Section 5.2; citing Sofronie-Stokkermans 2007,
2014)**: For any totally ordered theory `T`, disjoint monotonicity specification `M` whose
constrained symbols are jointly uninterpreted in `T`, and quantifier-free formula `φ`, `φ` is
`(T, M)`-satisfiable if and only if `φ^inst_M` is `T`-satisfiable. -/
theorem eager_equisatisfiable {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hUnint : IsJointlyUninterpreted T M.support)
    {α : Type w'} {φ : L.Formula α} (hQF : φ.IsQF) :
    IsTMSatisfiable T M φ ↔ IsTSatisfiable T (eagerInstFormula M φ) := by
  refine eager_equisatisfiable_lattice ?_ hDisj hUnint hQF
  intro A _ S hAS
  classical
  let _ : L.Structure A := S
  have : A ⊨ L.linearOrderTheory := (isTotallyOrderedTheory_iff.mp hOrd) A S hAS
  let instLin : LinearOrder A := L.linearOrderOfModels A
  refine ⟨instLin.toLattice, ⟨fun x ↦ ?_⟩⟩
  change Structure.RelMap (leSymb : L.Relations 2) x ↔
    Structure.RelMap (leSymb : L.Relations 2) ![x 0, x 1]
  have hx : ![x 0, x 1] = x := by
    funext i
    fin_cases i <;> rfl
  rw [hx]

/-- Corollary of Theorem 2 using only single-symbol uninterpretedness when `M.support` is finite. -/
theorem eager_equisatisfiable_of_finite_support {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} (hOrd : IsTotallyOrderedTheory T)
    {M : MonoSpec L} (hDisj : M.IsDisjoint) (hFin : M.support.Finite)
    (hUnint : ∀ p ∈ M.support, IsUninterpreted T p.2)
    {α : Type w'} {φ : L.Formula α} (hQF : φ.IsQF) :
    IsTMSatisfiable T M φ ↔ IsTSatisfiable T (eagerInstFormula M φ) :=
  eager_equisatisfiable hOrd hDisj (isJointlyUninterpreted_of_finite hFin hUnint) hQF

/-! ### Necessity of Disjointness (`Disjoint f_m f_a`): Counterexamples -/

/-- Minimal ordered language with constants `0`, `1` and one unary uninterpreted function `f`,
used to demonstrate that `Disjoint f_m f_a` is necessary for Equation (1), Theorem 1, and
Theorem 2 (`arXiv:2604.07496`, Section 3 & Section 5.2). -/
inductive OverlapFunc : ℕ → Type
  | zero : OverlapFunc 0
  | one : OverlapFunc 0
  | f : OverlapFunc 1

/-- Ordered language with `≤`, constants `0, 1`, and unary function `f`. -/
abbrev overlapLang : Language.{0, 0} := ⟨OverlapFunc, Language.order.Relations⟩

instance : overlapLang.IsOrdered where
  leSymb := orderRel.le

/-- Standard `ℤ`-structure on `overlapLang` interpreting `0`, `1`, `≤` as usual and `f` as a given
function `g : ℤ → ℤ`. -/
@[instance_reducible]
def overlapIntStructure (g : ℤ → ℤ) : overlapLang.Structure ℤ where
  funMap {n} fn xs :=
    match n, fn with
    | 0, OverlapFunc.zero => 0
    | 0, OverlapFunc.one => 1
    | 1, OverlapFunc.f => g (xs 0)
  RelMap {n} R xs :=
    match n, R with
    | 2, orderRel.le => xs 0 ≤ xs 1

/-- Semantic theory of `ℤ` with standard `0`, `1`, `≤` and arbitrary unary `f`. -/
def overlapIntTheory : SemTheory.{0, 0, 0} overlapLang where
  mem A _ S := ∃ (e : A ≃ ℤ),
    (∀ x : Fin 2 → A, @Structure.RelMap overlapLang A S 2 orderRel.le x ↔ e (x 0) ≤ e (x 1)) ∧
    (@Structure.funMap overlapLang A S 0 OverlapFunc.zero Fin.elim0 = e.symm 0) ∧
    (@Structure.funMap overlapLang A S 0 OverlapFunc.one Fin.elim0 = e.symm 1)
  nonempty := ⟨ℤ, ⟨0⟩, overlapIntStructure id, Equiv.refl ℤ, fun _ ↦ Iff.rfl, rfl, rfl⟩

/-- The overlapping (non-disjoint) monotonicity specification `M(f) = ({0}, {0})` allowed by the
literal wording of Definition 1 (`main.tex:437–438`). -/
def overlapSpec : MonoSpec overlapLang where
  spec {n} fn :=
    match n, fn with
    | 0, OverlapFunc.zero => ArgMonoSpec.empty 0
    | 0, OverlapFunc.one => ArgMonoSpec.empty 0
    | 1, OverlapFunc.f => ⟨{0}, {0}⟩

private theorem mem_overlapIntTheory_iff {A : Type} [Nonempty A] {S : overlapLang.Structure A} :
    overlapIntTheory.mem A S ↔ ∃ (e : A ≃ ℤ),
      (∀ x : Fin 2 → A, @Structure.RelMap overlapLang A S 2 orderRel.le x ↔ e (x 0) ≤ e (x 1)) ∧
      (@Structure.funMap overlapLang A S 0 OverlapFunc.zero Fin.elim0 = e.symm 0) ∧
      (@Structure.funMap overlapLang A S 0 OverlapFunc.one Fin.elim0 = e.symm 1) :=
  Iff.rfl

private theorem overlapSpec_zero_not_mem_support :
    (⟨0, OverlapFunc.zero⟩ : Σ n, overlapLang.Functions n) ∉ overlapSpec.support := by
  rw [MonoSpec.mem_support_iff]
  change ¬ (ArgMonoSpec.empty 0).IsConstrained
  exact ArgMonoSpec.not_isConstrained_empty 0

private theorem overlapSpec_one_not_mem_support :
    (⟨0, OverlapFunc.one⟩ : Σ n, overlapLang.Functions n) ∉ overlapSpec.support := by
  rw [MonoSpec.mem_support_iff]
  change ¬ (ArgMonoSpec.empty 0).IsConstrained
  exact ArgMonoSpec.not_isConstrained_empty 0

/-- `overlapIntTheory` satisfies all standing assumptions of Section 3 (totally ordered, with `f`
uninterpreted). -/
theorem overlapIntTheory_standing_hyps :
    IsTotallyOrderedTheory overlapIntTheory ∧
    IsJointlyUninterpreted overlapIntTheory overlapSpec.support := by
  rw [isTotallyOrderedTheory_iff, isJointlyUninterpreted_iff]
  constructor
  · intro A _ S hAS
    rcases mem_overlapIntTheory_iff.mp hAS with ⟨e, hRel, _, _⟩
    let _ : overlapLang.Structure A := S
    let _ : LinearOrder A := LinearOrder.lift' e e.injective
    have : overlapLang.OrderedStructure A := ⟨fun x ↦ hRel x⟩
    exact Language.model_linearOrder
  · intro A _ S S' hAg
    rw [agreeOutside_iff] at hAg
    rw [mem_overlapIntTheory_iff, mem_overlapIntTheory_iff]
    constructor <;> rintro ⟨e, hRel, h0, h1⟩
    · refine ⟨e, fun x ↦ (hAg.1 orderRel.le x).symm.trans (hRel x), ?_, ?_⟩
      · rw [← hAg.2 OverlapFunc.zero overlapSpec_zero_not_mem_support]; exact h0
      · rw [← hAg.2 OverlapFunc.one overlapSpec_one_not_mem_support]; exact h1
    · refine ⟨e, fun x ↦ (hAg.1 orderRel.le x).trans (hRel x), ?_, ?_⟩
      · rw [hAg.2 OverlapFunc.zero overlapSpec_zero_not_mem_support]; exact h0
      · rw [hAg.2 OverlapFunc.one overlapSpec_one_not_mem_support]; exact h1

/-- **Counterexample to literal Theorem 1 (`thm:reformulation`) without `Disjoint f_m f_a`**:
On `(ℤ, ≤)` with `f(x) = x` and `M(f) = ({0}, {0})`, every function symbol satisfies
`∀ x̄, ȳ. ψ(f, x̄, ȳ)`, yet `A ⊭ M` because `f(x) = x` is not anti-monotone. -/
theorem reformulation_fails_without_disjoint :
    overlapIntTheory.mem ℤ (overlapIntStructure id) ∧
    (∀ {n : ℕ} (fn : overlapLang.Functions n),
      @Sentence.Realize overlapLang ℤ (overlapIntStructure id)
        (aggregatedMonoSentence overlapSpec fn)) ∧
    ¬ SatisfiesMonoSpec overlapSpec (overlapIntStructure id) := by
  let _ : overlapLang.Structure ℤ := overlapIntStructure id
  have hOrdZ : @Language.OrderedStructure overlapLang ℤ _ _ (overlapIntStructure id) :=
    ⟨fun _ ↦ Iff.rfl⟩
  refine ⟨mem_overlapIntTheory_iff.mpr ⟨Equiv.refl ℤ, fun _ ↦ Iff.rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro n fn
    rw [realize_aggregatedMonoSentence_iff]
    dsimp only
    cases fn with
    | zero => intro _ _ _; exact le_refl (0 : ℤ)
    | one => intro _ _ _; exact le_refl (1 : ℤ)
    | f =>
      intro x y hxy
      exact hxy.1 0 (by simp [overlapSpec])
  · intro hM
    rw [@satisfiesMonoSpec_iff_of_orderedStructure overlapLang _ overlapSpec ℤ _
      (overlapIntStructure id) hOrdZ] at hM
    have hAnti := (satisfiesArgSpec_iff.mp (hM OverlapFunc.f)).2 0 (by simp [overlapSpec])
    have h01 := (antitoneInArg_iff.mp hAnti) (fun _ ↦ (0 : ℤ)) 1 (by omega)
    change id (Function.update (fun _ : Fin 1 ↦ (0 : ℤ)) 0 1 0) ≤ id (0 : ℤ) at h01
    simp [Function.update_self] at h01

/-- **Counterexample to literal Theorem 2 (`thm:eager`) without `Disjoint f_m f_a`**:
For `φ ≡ (f(0) = 0) ∧ (f(1) = 1)` and `M(f) = ({0}, {0})` over `overlapIntTheory` (domain `ℤ`),
`φ^inst_M` is `T`-satisfiable (by `f(x) = x`), yet `φ` is NOT `(T, M)`-satisfiable. -/
theorem eager_fails_without_disjoint :
    let t0 : overlapLang.Term Empty := Term.func OverlapFunc.zero Fin.elim0
    let t1 : overlapLang.Term Empty := Term.func OverlapFunc.one Fin.elim0
    let φ : overlapLang.Sentence :=
      Term.equal (Term.func OverlapFunc.f ![t0]) t0 ⊓
      Term.equal (Term.func OverlapFunc.f ![t1]) t1
    φ.IsQF ∧
    IsTSatisfiable overlapIntTheory (eagerInstFormula overlapSpec φ) ∧
    ¬ IsTMSatisfiable overlapIntTheory overlapSpec φ := by
  intro t0 t1 φ
  have hQF : φ.IsQF := BoundedFormula.IsQF.inf
    (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
    (BoundedFormula.IsAtomic.isQF (BoundedFormula.IsAtomic.equal _ _))
  refine ⟨hQF, ?_, ?_⟩
  · rw [isTSatisfiable_iff]
    refine ⟨ℤ, ⟨0⟩, overlapIntStructure id, Empty.elim,
      mem_overlapIntTheory_iff.mpr ⟨Equiv.refl ℤ, fun _ ↦ Iff.rfl, rfl, rfl⟩, ?_⟩
    rw [realize_eagerInstFormula_iff]
    refine ⟨?_, ?_⟩
    · simp only [φ, t0, t1, Formula.realize_inf, Formula.realize_equal]
      exact ⟨rfl, rfl⟩
    · intro n fn ts ss _ _ _
      rw [realize_jointMonoFormula_iff]
      dsimp only
      cases fn with
      | zero => intro _; exact le_refl (0 : ℤ)
      | one => intro _; exact le_refl (1 : ℤ)
      | f =>
        intro hArg
        exact hArg.1 0 (by simp [overlapSpec])
  · rw [isTMSatisfiable_iff]
    rintro ⟨A, hne, S, v, hAS, hM, hφ⟩
    rcases mem_overlapIntTheory_iff.mp hAS with ⟨e, hRel, h0, h1⟩
    let _ : overlapLang.Structure A := S
    let _ : LE A := overlapLang.leOfStructure A
    rw [satisfiesMonoSpec_iff] at hM
    dsimp only at hM
    have hFSpec := satisfiesArgSpec_iff.mp (hM OverlapFunc.f)
    have hAnti := antitoneInArg_iff.mp (hFSpec.2 0 (by simp [overlapSpec]))
    have hφ' : @Structure.funMap overlapLang A S 1 OverlapFunc.f ![e.symm 0] = e.symm 0 ∧
        @Structure.funMap overlapLang A S 1 OverlapFunc.f ![e.symm 1] = e.symm 1 := by
      simp only [φ, t0, t1, Formula.realize_inf, Formula.realize_equal] at hφ
      have hSub0 : (fun i : Fin 0 ↦ @Term.realize overlapLang A S Empty v (Fin.elim0 i)) =
          Fin.elim0 := Subsingleton.elim _ _
      have ht0 : @Term.realize overlapLang A S Empty v (Term.func OverlapFunc.zero Fin.elim0) =
          e.symm 0 := by
        simp only [Term.realize_func, hSub0]
        exact h0
      have ht1 : @Term.realize overlapLang A S Empty v (Term.func OverlapFunc.one Fin.elim0) =
          e.symm 1 := by
        simp only [Term.realize_func, hSub0]
        exact h1
      have hArg0 : (fun i : Fin 1 ↦
          @Term.realize overlapLang A S Empty v
            (![Term.func OverlapFunc.zero Fin.elim0] i)) = ![e.symm 0] := by
        funext i; fin_cases i
        exact ht0
      have hArg1 : (fun i : Fin 1 ↦
          @Term.realize overlapLang A S Empty v
            (![Term.func OverlapFunc.one Fin.elim0] i)) = ![e.symm 1] := by
        funext i; fin_cases i
        exact ht1
      rcases hφ with ⟨hL, hR⟩
      simp only [Term.realize_func] at hL hR
      rw [hArg0, hSub0, h0] at hL
      rw [hArg1, hSub0, h1] at hR
      exact ⟨hL, hR⟩
    have h01 : (e.symm 0 : A) ≤ e.symm 1 := by
      change @Structure.RelMap overlapLang A S 2 orderRel.le ![e.symm 0, e.symm 1]
      rw [hRel]
      simp
    have hLe : @Structure.funMap overlapLang A S 1 OverlapFunc.f ![e.symm 1] ≤
        @Structure.funMap overlapLang A S 1 OverlapFunc.f ![e.symm 0] := by
      have hUpd : Function.update (![e.symm 0] : Fin 1 → A) 0 (e.symm 1) = ![e.symm 1] := by
        funext i; fin_cases i; simp
      simpa [hUpd] using hAnti ![e.symm 0] (e.symm 1) h01
    rw [hφ'.1, hφ'.2] at hLe
    have h10 := (hRel ![e.symm 1, e.symm 0]).mp hLe
    simp at h10

end Papers.arxiv_2604_07496

end
