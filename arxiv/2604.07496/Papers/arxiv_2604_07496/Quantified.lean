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

public import Papers.arxiv_2604_07496.Defs

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Basic

/-!
# Quantified Monotonicity Encoding (`arXiv:2604.07496`, Section 5.1)

This module formalizes the direct quantified encoding `φ^quant_M = φ ∧ ψ` of monotonicity
constraints from Section 5.1 (`sec:quantified-encoding`) of Ondřej Huvar, Martin Jonáš, and
Samuel Pastva, *"SMT with Uninterpreted Functions and Monotonicity Constraints in Systems
Biology"* (`arXiv:2604.07496`).

## Main definitions

- `argMonoSentence` / `argAntiSentence`: the universally quantified formulas
  `∀ x̄ ∀ y, x_i ≤ y → f(x̄) ≤ f(x̄[i ← y])` and `∀ x̄ ∀ y, x_i ≤ y → f(x̄) ≥ f(x̄[i ← y])`.
- `monoAxiomsTheory`: the first-order theory consisting of all monotonicity and anti-monotonicity
  sentences specified by `M` (works for arbitrary signatures, including infinite ones).
- `quantifiedMonoSentence` / `quantifiedEncoding`: the single finite conjunction formula
  `φ^quant_M = φ ∧ ψ` over a finite set `F` of function symbols covering `M.support`.
- `piecewiseArgSentence`: the piecewise definition `ψ^f_i` over `i ∈ f_m ∪ f_a` (Section 5.1).

## Main results

- `realize_monoAxiomsTheory_iff`: a structure models `monoAxiomsTheory M` iff it satisfies `M`
  (with no order axioms required, confirming Footnote 1 for arbitrary partial orders).
- `realize_quantifiedEncoding_iff`: models of `φ^quant_M` are precisely models of `φ` satisfying
  `M`.
- `isTSatisfiable_quantifiedEncoding_iff`: `φ` is `(T, M)`-satisfiable iff `φ^quant_M` is
  `T`-satisfiable.
-/

public section

namespace Papers.arxiv_2604_07496

open FirstOrder FirstOrder.Language

universe u v w w'

/-! ### Per-Argument Quantified Sentences (Section 5.1) -/

/-- Universally quantified monotonicity sentence
`∀ x̄ ∀ y, x_i ≤ y → f(x̄) ≤ f(x̄[i ← y])` for argument `i` of function symbol `f`
(Section 5.1, `sec:quantified-encoding`). -/
def argMonoSentence {L : Language.{u, v}} [L.IsOrdered] {n : ℕ}
    (f : L.Functions n) (i : Fin n) : L.Sentence :=
  let x : Fin n → L.Term (Empty ⊕ Fin (n + 1)) := fun j ↦ Term.var (Sum.inr j.castSucc)
  let y : L.Term (Empty ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  let xUpd : Fin n → L.Term (Empty ⊕ Fin (n + 1)) := Function.update x i y
  ((Term.le (x i) y).imp (Term.le (Term.func f x) (Term.func f xUpd))).alls

/-- Universally quantified anti-monotonicity sentence
`∀ x̄ ∀ y, x_i ≤ y → f(x̄[i ← y]) ≤ f(x̄)` for argument `i` of function symbol `f`
(Section 5.1, `sec:quantified-encoding`). -/
def argAntiSentence {L : Language.{u, v}} [L.IsOrdered] {n : ℕ}
    (f : L.Functions n) (i : Fin n) : L.Sentence :=
  let x : Fin n → L.Term (Empty ⊕ Fin (n + 1)) := fun j ↦ Term.var (Sum.inr j.castSucc)
  let y : L.Term (Empty ⊕ Fin (n + 1)) := Term.var (Sum.inr (Fin.last n))
  let xUpd : Fin n → L.Term (Empty ⊕ Fin (n + 1)) := Function.update x i y
  ((Term.le (x i) y).imp (Term.le (Term.func f xUpd) (Term.func f x))).alls

private theorem realize_update_var_eq {L : Language.{u, v}} {A : Type w} [L.Structure A] {n : ℕ}
    (i : Fin n) (xs : Fin (n + 1) → A) :
    (fun j : Fin n ↦
      (Function.update
        (fun k : Fin n ↦ (Term.var (Sum.inr k.castSucc) : L.Term (Empty ⊕ Fin (n + 1))))
        i (Term.var (Sum.inr (Fin.last n))) j).realize (Sum.elim Empty.elim xs)) =
      Function.update (Fin.init xs) i (xs (Fin.last n)) := by
  funext j
  by_cases hji : j = i
  · subst hji
    simp [Function.update_self]
  · simp [Function.update_of_ne hji, Fin.init]

/-- `argMonoSentence f i` holds in a structure `S` iff `f^S` is monotone in argument `i`
with respect to `≤^S`. -/
theorem realize_argMonoSentence_iff {L : Language.{u, v}} [L.IsOrdered] {A : Type w}
    (S : L.Structure A) {n : ℕ} (f : L.Functions n) (i : Fin n) :
    @Sentence.Realize L A S (argMonoSentence f i) ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      MonotoneInArg (@Structure.funMap L A S n f) i := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  rw [monotoneInArg_iff]
  simp only [argMonoSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, Term.realize_le, Term.realize_var, Term.realize_func,
    Sum.elim_inr]
  constructor
  · intro h a b hab
    have hSnoc := h (Fin.snoc a b)
    have hUpd : (fun j : Fin n ↦
        (Function.update
          (fun k : Fin n ↦ (Term.var (Sum.inr k.castSucc) : L.Term (Empty ⊕ Fin (n + 1))))
          i (Term.var (Sum.inr (Fin.last n))) j).realize
          (Sum.elim (default : Empty → A) (Fin.snoc a b))) = Function.update a i b := by
      have hSub : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
      rw [hSub, realize_update_var_eq, Fin.init_snoc, Fin.snoc_last]
    have hBase : (fun j : Fin n ↦ (Fin.snoc a b : Fin (n + 1) → A) j.castSucc) = a := by
      funext j; simp [Fin.snoc_castSucc]
    rw [Fin.snoc_castSucc, Fin.snoc_last, hBase, hUpd] at hSnoc
    exact hSnoc hab
  · intro h xs hab
    have hSub : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
    rw [hSub, realize_update_var_eq]
    exact h (Fin.init xs) (xs (Fin.last n)) hab

/-- `argAntiSentence f i` holds in a structure `S` iff `f^S` is anti-monotone in argument `i`
with respect to `≤^S`. -/
theorem realize_argAntiSentence_iff {L : Language.{u, v}} [L.IsOrdered] {A : Type w}
    (S : L.Structure A) {n : ℕ} (f : L.Functions n) (i : Fin n) :
    @Sentence.Realize L A S (argAntiSentence f i) ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      AntitoneInArg (@Structure.funMap L A S n f) i := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  rw [antitoneInArg_iff]
  simp only [argAntiSentence, Sentence.Realize, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, Term.realize_le, Term.realize_var, Term.realize_func,
    Sum.elim_inr]
  constructor
  · intro h a b hab
    have hSnoc := h (Fin.snoc a b)
    have hUpd : (fun j : Fin n ↦
        (Function.update
          (fun k : Fin n ↦ (Term.var (Sum.inr k.castSucc) : L.Term (Empty ⊕ Fin (n + 1))))
          i (Term.var (Sum.inr (Fin.last n))) j).realize
          (Sum.elim (default : Empty → A) (Fin.snoc a b))) = Function.update a i b := by
      have hSub : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
      rw [hSub, realize_update_var_eq, Fin.init_snoc, Fin.snoc_last]
    have hBase : (fun j : Fin n ↦ (Fin.snoc a b : Fin (n + 1) → A) j.castSucc) = a := by
      funext j; simp [Fin.snoc_castSucc]
    rw [Fin.snoc_castSucc, Fin.snoc_last, hBase, hUpd] at hSnoc
    exact hSnoc hab
  · intro h xs hab
    have hSub : (default : Empty → A) = Empty.elim := Subsingleton.elim _ _
    rw [hSub, realize_update_var_eq]
    exact h (Fin.init xs) (xs (Fin.last n)) hab

/-! ### Theory-Level and Finite-Formula Quantified Encodings (Section 5.1) -/

/-- The first-order theory consisting of all monotonicity and anti-monotonicity sentences for `M`
(valid over arbitrary signatures, without requiring `M.support` to be finite). -/
def monoAxiomsTheory {L : Language.{u, v}} [L.IsOrdered] (M : MonoSpec L) : L.Theory :=
  { φ | ∃ (n : ℕ) (f : L.Functions n),
      (∃ i ∈ (M.spec f).mono, φ = argMonoSentence f i) ∨
      (∃ i ∈ (M.spec f).anti, φ = argAntiSentence f i) }

/-- A structure models `monoAxiomsTheory M` if and only if it satisfies `M`
(requiring no ordering axioms on `≤^A`, confirming Footnote 1 of `arXiv:2604.07496`). -/
theorem realize_monoAxiomsTheory_iff {L : Language.{u, v}} [L.IsOrdered] {M : MonoSpec L}
    {A : Type w} (S : L.Structure A) :
    @Theory.Model L A S (monoAxiomsTheory M) ↔ SatisfiesMonoSpec M S := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  rw [Theory.model_iff, satisfiesMonoSpec_iff]
  dsimp only
  constructor
  · intro h n f
    rw [satisfiesArgSpec_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · exact (realize_argMonoSentence_iff S f i).mp (h _ ⟨n, f, Or.inl ⟨i, hi, rfl⟩⟩)
    · exact (realize_argAntiSentence_iff S f i).mp (h _ ⟨n, f, Or.inr ⟨i, hi, rfl⟩⟩)
  · rintro h φ ⟨n, f, ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩⟩
    · exact (realize_argMonoSentence_iff S f i).mpr ((satisfiesArgSpec_iff.mp (h f)).1 i hi)
    · exact (realize_argAntiSentence_iff S f i).mpr ((satisfiesArgSpec_iff.mp (h f)).2 i hi)

/-- Conjunction of all monotonicity and anti-monotonicity sentences for a single function symbol
`f` under specification `M`. -/
noncomputable def monoAxiomsForFunc {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {n : ℕ} (f : L.Functions n) : L.Sentence :=
  Formula.iInf (fun i : (M.spec f).mono ↦ argMonoSentence f i.1) ⊓
  Formula.iInf (fun i : (M.spec f).anti ↦ argAntiSentence f i.1)

/-- Piecewise formula `ψ^f_i` from Section 5.1 (`sec:quantified-encoding`): monotonicity axiom if
`i ∈ f_m`, else anti-monotonicity axiom. -/
def piecewiseArgSentence {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {n : ℕ} (f : L.Functions n) (i : Fin n) : L.Sentence :=
  if i ∈ (M.spec f).mono then argMonoSentence f i else argAntiSentence f i

/-- Conjunction `⋀_{i ∈ f_m ∪ f_a} ψ^f_i` matching the exact piecewise definition in Section 5.1. -/
noncomputable def piecewiseAxiomsForFunc {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) {n : ℕ} (f : L.Functions n) : L.Sentence :=
  Formula.iInf (fun i : ((M.spec f).mono ∪ (M.spec f).anti : Finset (Fin n)) ↦
    piecewiseArgSentence M f i.1)

private theorem realize_formula_iInf {L : Language.{u, v}} {A : Type w} [L.Structure A]
    {α β : Type*} [Finite β] (g : β → L.Formula α) (v : α → A) :
    (Formula.iInf g).Realize v ↔ ∀ b : β, (g b).Realize v := by
  simp only [Formula.iInf, BoundedFormula.iInf, Formula.Realize, BoundedFormula.realize_foldr_inf,
    List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]

/-- `monoAxiomsForFunc M f` holds in `S` iff `f^S` satisfies `M.spec f`. -/
theorem realize_monoAxiomsForFunc_iff {L : Language.{u, v}} [L.IsOrdered] {M : MonoSpec L}
    {A : Type w} (S : L.Structure A) {n : ℕ} (f : L.Functions n) :
    @Sentence.Realize L A S (monoAxiomsForFunc M f) ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      SatisfiesArgSpec (M.spec f) (@Structure.funMap L A S n f) := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  rw [satisfiesArgSpec_iff]
  simp only [monoAxiomsForFunc, Sentence.Realize, Formula.realize_inf, realize_formula_iInf,
    Subtype.forall]
  constructor
  · rintro ⟨hm, ha⟩
    exact ⟨fun i hi ↦ (realize_argMonoSentence_iff S f i).mp (hm i hi),
           fun i hi ↦ (realize_argAntiSentence_iff S f i).mp (ha i hi)⟩
  · rintro ⟨hm, ha⟩
    exact ⟨fun i hi ↦ (realize_argMonoSentence_iff S f i).mpr (hm i hi),
           fun i hi ↦ (realize_argAntiSentence_iff S f i).mpr (ha i hi)⟩

/-- For disjoint specifications `(M.spec f).IsDisjoint`, the piecewise conjunction
`⋀_{i ∈ f_m ∪ f_a} ψ^f_i` from Section 5.1 is semantically equivalent to `SatisfiesArgSpec`. -/
theorem realize_piecewiseAxiomsForFunc_iff {L : Language.{u, v}} [L.IsOrdered] {M : MonoSpec L}
    {A : Type w} (S : L.Structure A) {n : ℕ} (f : L.Functions n) (hDisj : (M.spec f).IsDisjoint) :
    @Sentence.Realize L A S (piecewiseAxiomsForFunc M f) ↔
      let _ : LE A := @Language.leOfStructure L A _ S
      SatisfiesArgSpec (M.spec f) (@Structure.funMap L A S n f) := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  rw [ArgMonoSpec.isDisjoint_iff] at hDisj
  rw [satisfiesArgSpec_iff]
  simp only [piecewiseAxiomsForFunc, Sentence.Realize, realize_formula_iInf, Subtype.forall,
    Finset.mem_union, piecewiseArgSentence]
  constructor
  · intro h
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have h1 := h i (Or.inl hi)
      simp only [hi, ↓reduceIte] at h1
      exact (realize_argMonoSentence_iff S f i).mp h1
    · have hNotMono : i ∉ (M.spec f).mono := Finset.disjoint_right.mp hDisj hi
      have h1 := h i (Or.inr hi)
      simp only [hNotMono, ↓reduceIte] at h1
      exact (realize_argAntiSentence_iff S f i).mp h1
  · rintro ⟨hm, ha⟩ i (hi | hi)
    · simp only [hi, ↓reduceIte]
      exact (realize_argMonoSentence_iff S f i).mpr (hm i hi)
    · have hNotMono : i ∉ (M.spec f).mono := Finset.disjoint_right.mp hDisj hi
      simp only [hNotMono, ↓reduceIte]
      exact (realize_argAntiSentence_iff S f i).mpr (ha i hi)

/-- The finite quantified monotonicity sentence `ψ = ⋀_{f ∈ F} ⋀_i ψ^f_i` over a finite set `F` of
function symbols (Section 5.1, `sec:quantified-encoding`). -/
noncomputable def quantifiedMonoSentence {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) (F : Finset (Σ n, L.Functions n)) : L.Sentence :=
  Formula.iInf (fun p : F ↦ monoAxiomsForFunc M p.1.2)

/-- The quantified encoding `φ^quant_M = φ ∧ ψ` from Section 5.1 (`sec:quantified-encoding`). -/
noncomputable def quantifiedEncoding {L : Language.{u, v}} [L.IsOrdered]
    (M : MonoSpec L) (F : Finset (Σ n, L.Functions n)) {α : Type w'}
    (φ : L.Formula α) : L.Formula α :=
  φ ⊓ Formula.relabel Empty.elim (quantifiedMonoSentence M F)

/-- Model equivalence for the quantified encoding (Section 5.1): whenever `F` covers `M.support`,
a structure and assignment satisfy `φ^quant_M` iff they satisfy both `φ` and `M`. -/
theorem realize_quantifiedEncoding_iff {L : Language.{u, v}} [L.IsOrdered]
    {M : MonoSpec L} {F : Finset (Σ n, L.Functions n)} (hCov : M.support ⊆ (F : Set _))
    {A : Type w} (S : L.Structure A) {α : Type w'} (φ : L.Formula α) (v : α → A) :
    @Formula.Realize L A S α (quantifiedEncoding M F φ) v ↔
      @Formula.Realize L A S α φ v ∧ SatisfiesMonoSpec M S := by
  let _ : L.Structure A := S
  let _ : LE A := L.leOfStructure A
  rw [satisfiesMonoSpec_iff]
  simp only [quantifiedEncoding, Formula.realize_inf, Formula.realize_relabel,
    quantifiedMonoSentence, realize_formula_iInf, Subtype.forall]
  have hSub : v ∘ Empty.elim = (default : Empty → A) := Subsingleton.elim _ _
  simp only [hSub]
  constructor
  · rintro ⟨hφ, hM⟩
    refine ⟨hφ, fun {n} f ↦ ?_⟩
    by_cases hC : (M.spec f).IsConstrained
    · have hMem : (⟨n, f⟩ : Σ k, L.Functions k) ∈ F := hCov (MonoSpec.mem_support_iff.mpr hC)
      exact (realize_monoAxiomsForFunc_iff S f).mp (hM ⟨n, f⟩ hMem)
    · rw [ArgMonoSpec.eq_empty_of_not_isConstrained hC]
      exact satisfiesArgSpec_empty _
  · rintro ⟨hφ, hM⟩
    refine ⟨hφ, fun p _ ↦ ?_⟩
    exact (realize_monoAxiomsForFunc_iff S p.2).mpr (hM p.2)

/-- Equisatisfiability of the quantified encoding (Section 5.1, `sec:quantified-encoding`):
`φ` is `(T, M)`-satisfiable if and only if `φ^quant_M` is `T`-satisfiable. -/
theorem isTSatisfiable_quantifiedEncoding_iff {L : Language.{u, v}} [L.IsOrdered]
    {T : SemTheory.{u, v, w} L} {M : MonoSpec L} {F : Finset (Σ n, L.Functions n)}
    (hCov : M.support ⊆ (F : Set _)) {α : Type w'} (φ : L.Formula α) :
    IsTMSatisfiable T M φ ↔ IsTSatisfiable T (quantifiedEncoding M F φ) := by
  rw [isTMSatisfiable_iff, isTSatisfiable_iff]
  constructor
  · rintro ⟨A, hne, S, v, hT, hM, hφ⟩
    exact ⟨A, hne, S, v, hT, (realize_quantifiedEncoding_iff hCov S φ v).mpr ⟨hφ, hM⟩⟩
  · rintro ⟨A, hne, S, v, hT, hq⟩
    rcases (realize_quantifiedEncoding_iff hCov S φ v).mp hq with ⟨hφ, hM⟩
    exact ⟨A, hne, S, v, hT, hM, hφ⟩

end Papers.arxiv_2604_07496

end
