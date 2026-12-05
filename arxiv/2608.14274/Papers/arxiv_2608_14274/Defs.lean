module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikoláš Janota, Joao Marques-Silva,
   "Solving QBF by Clause Selection", arXiv:2608.14274, https://arxiv.org/abs/2608.14274.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.ClauseSet.Satisfiable
public import CslibFrontier.Logics.Propositional.QBF
public import Mathlib.Data.Finset.Card

/-!
# Preliminaries for QBF Solving by Clause Selection (`arXiv:2608.14274`)

This module formalizes the propositional and prenex quantified Boolean formula (PQCNF)
preliminaries of Section 2 (`sec:preliminaries`, `main.tex:166-225`) of Mikoláš Janota and
Joao Marques-Silva, *"Solving QBF by Clause Selection"* (`arXiv:2608.14274`).

All propositional formulas and QBF semantics are built directly on the upstream `CslibFrontier`
carriers `Cslib.Logic.PL.Literal`, `Cslib.Logic.PL.ClauseSet`, and `Cslib.Logic.PL.QBF`.

## Main definitions

* `Quantifier`, `Block`, `PQCNF`: prenex closed QBF with a `ClauseSet` matrix and
  quantifier blocks $Q_1 X_1 \dots Q_n X_n.\, \phi$.
* `PQCNF.toQBF`, `PQCNF.IsTrue`: translation into `Cslib.Logic.PL.QBF` and truth semantics.
* `PQCNF.Closed`, `PQCNF.DisjointBlocks`, `PQCNF.EndsWithExists`, `PQCNF.NoTautology`,
  `PQCNF.WellFormed`: structural well-formedness predicates.
* `PQCNF.varLevel`, `PQCNF.litLevel`: quantification level $\mathrm{lv}(x)$ and $\mathrm{lv}(l)$.
* `ClauseSet.restrictOn`, `ClauseSet.Entails`: restriction $\phi|_\tau$ and entailment
  $\phi \models \psi$.
* `PQCNF.dropTautologies`, `PQCNF.removeTrailingUniv`: removal of tautological clauses and
  trailing universal quantifier blocks (`main.tex:220-224`).
* `SatOracle`, `AssumpSatOracle`: plain and assumption-based SAT solver specifications with
  final conflict clauses (`main.tex:216-218`, `main.tex:564-574`), together with unconditional
  and computable finite witnesses.

## Main results

* `PQCNF.eval_toQBF_eq_true_iff`: recursive characterization of `PQCNF.toQBF` evaluation.
* `PQCNF.closed_toQBF`: closed PQCNFs map to closed `Cslib.Logic.PL.QBF` formulas.
* `PQCNF.isTrue_dropTautologies_iff`: removing tautological clauses preserves QBF truth.
* `PQCNF.isTrue_removeTrailingUniv_iff`: removing a trailing universal block preserves QBF
  truth (`main.tex:220-224`), plus the concrete example from `main.tex:222-224`.
-/

public section

namespace Papers.arxiv_2608_14274

open Cslib.Logic.PL

/-- Quantifier polarity in a prenex prefix ($\exists$ or $\forall$). -/
inductive Quantifier : Type
  | exists_
  | forall_
  deriving DecidableEq, Repr

/-- A single quantifier block $Q_i X_i$ in a prenex prefix. -/
@[ext]
structure Block (V : Type*) where
  /-- The quantifier ($\exists$ or $\forall$) of the block. -/
  quantifier : Quantifier
  /-- The finite set of variables bound by the block. -/
  vars : Finset V

/-- A prenex QBF with CNF matrix (`ClauseSet V`): $Q_1 X_1 \dots Q_n X_n.\, \phi$. -/
@[ext]
structure PQCNF (V : Type*) where
  /-- The list of quantifier blocks from outermost (`0`) to innermost (`n - 1`). -/
  prefixBlocks : List (Block V)
  /-- The propositional matrix in CNF represented as a finite set of clauses. -/
  matrix : ClauseSet V

section ClauseSetOps

variable {V : Type*} [DecidableEq V]

/-- The finite set of variables occurring in a clause set `φ`. -/
def clauseSetVars (φ : ClauseSet V) : Finset V :=
  φ.biUnion fun C => C.image Prod.fst

/-- Membership characterization for `clauseSetVars`. -/
theorem mem_clauseSetVars {φ : ClauseSet V} {v : V} :
    v ∈ clauseSetVars φ ↔ ∃ C ∈ φ, ∃ b : Bool, (v, b) ∈ C := by
  simp only [clauseSetVars, Finset.mem_biUnion, Finset.mem_image, Prod.exists]
  constructor
  · rintro ⟨C, hC, u, b, hmem, rfl⟩
    exact ⟨C, hC, b, hmem⟩
  · rintro ⟨C, hC, b, hmem⟩
    exact ⟨C, hC, v, b, hmem, rfl⟩

/-- Satisfaction of a clause set depends only on the values of its occurring variables. -/
theorem sat_congr {φ : ClauseSet V} {σ τ : V → Bool}
    (h : ∀ v ∈ clauseSetVars φ, σ v = τ v) :
    φ.Sat σ ↔ φ.Sat τ := by
  constructor
  · intro hsat C hC
    obtain ⟨⟨v, b⟩, hl, hσ⟩ := hsat C hC
    refine ⟨(v, b), hl, ?_⟩
    rw [← h v (mem_clauseSetVars.mpr ⟨C, hC, b, hl⟩)]
    exact hσ
  · intro hsat C hC
    obtain ⟨⟨v, b⟩, hl, hτ⟩ := hsat C hC
    refine ⟨(v, b), hl, ?_⟩
    rw [h v (mem_clauseSetVars.mpr ⟨C, hC, b, hl⟩)]
    exact hτ

/-- Semantic entailment $\psi \models C$ between a clause set and a single clause. -/
def EntailsClause (ψ : ClauseSet V) (C : Finset (Literal V)) : Prop :=
  ∀ σ : V → Bool, ψ.Sat σ → ∃ l ∈ C, σ l.1 = l.2

omit [DecidableEq V] in
/-- Characterization of `EntailsClause`. -/
theorem entailsClause_iff (ψ : ClauseSet V) (C : Finset (Literal V)) :
    EntailsClause ψ C ↔ ∀ σ : V → Bool, ψ.Sat σ → ∃ l ∈ C, σ l.1 = l.2 := by rfl

/-- Semantic entailment $\phi \models \psi$ between clause sets (`main.tex:180-181`). -/
def Entails (φ ψ : ClauseSet V) : Prop :=
  ∀ σ : V → Bool, φ.Sat σ → ψ.Sat σ

/-- Restricting a clause set `φ` by a partial assignment `τ` on variable set `X`
(`main.tex:171-175`): drop clauses satisfied by `τ` on `X`, and remove literals over `X`
from the remaining clauses. -/
def restrictOn (X : Finset V) (τ : V → Bool) (φ : ClauseSet V) : ClauseSet V :=
  (φ.filter fun C => ¬ ∃ l ∈ C, l.1 ∈ X ∧ τ l.1 = l.2).image
    fun C => C.filter fun l => l.1 ∉ X

/-- Agreement of an assignment `σ` with `τ` on `X` makes `restrictOn X τ φ` equivalent to `φ`. -/
theorem sat_restrictOn_iff (X : Finset V) (τ σ : V → Bool) (φ : ClauseSet V) :
    (restrictOn X τ φ).Sat σ ↔ φ.Sat (fun v => if v ∈ X then τ v else σ v) := by
  unfold restrictOn
  rw [ClauseSet.sat_image_iff]
  simp only [Finset.mem_filter, ClauseSet.Sat]
  constructor
  · intro h C hC
    by_cases hsatX : ∃ l ∈ C, l.1 ∈ X ∧ τ l.1 = l.2
    · obtain ⟨l, hl, hlX, hτ⟩ := hsatX
      exact ⟨l, hl, by simp [hlX, hτ]⟩
    · obtain ⟨l, ⟨hlC, hlnotX⟩, hσ⟩ := h C ⟨hC, hsatX⟩
      exact ⟨l, hlC, by simp [hlnotX, hσ]⟩
  · intro h C ⟨hC, hnotX⟩
    obtain ⟨l, hlC, hlval⟩ := h C hC
    by_cases hlX : l.1 ∈ X
    · simp only [hlX, ↓reduceIte] at hlval
      exact absurd ⟨l, hlC, hlX, hlval⟩ hnotX
    · simp only [hlX, ↓reduceIte] at hlval
      exact ⟨l, ⟨hlC, hlX⟩, hlval⟩

/-- `restrictOn X τ φ` is satisfiable iff `φ` has a model agreeing with `τ` on `X`. -/
theorem satisfiable_restrictOn_iff (X : Finset V) (τ : V → Bool) (φ : ClauseSet V) :
    (restrictOn X τ φ).Satisfiable ↔
      ∃ σ : V → Bool, (∀ v ∈ X, σ v = τ v) ∧ φ.Sat σ := by
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨fun v => if v ∈ X then τ v else σ v, fun v hv => by simp [hv], ?_⟩
    exact (sat_restrictOn_iff X τ σ φ).mp hσ
  · rintro ⟨σ, hagree, hsat⟩
    refine ⟨σ, (sat_restrictOn_iff X τ σ φ).mpr ?_⟩
    have heq : (fun v => if v ∈ X then τ v else σ v) = σ := by
      funext v
      split_ifs with hv
      · exact (hagree v hv).symm
      · rfl
    rwa [heq]

/-- A clause is non-tautological if it does not contain complementary literals. -/
def ClauseNonTaut (C : Finset (Literal V)) : Prop :=
  ∀ l ∈ C, (l.1, !l.2) ∉ C

omit [DecidableEq V] in
/-- Characterization of `ClauseNonTaut`. -/
theorem clauseNonTaut_iff (C : Finset (Literal V)) :
    ClauseNonTaut C ↔ ∀ l ∈ C, (l.1, !l.2) ∉ C := by rfl

instance (C : Finset (Literal V)) : Decidable (ClauseNonTaut C) :=
  inferInstanceAs (Decidable (∀ l ∈ C, (l.1, !l.2) ∉ C))

/-- A clause set is non-tautological if none of its clauses contain complementary literals. -/
def NoTautology (φ : ClauseSet V) : Prop :=
  ∀ C ∈ φ, ClauseNonTaut C

omit [DecidableEq V] in
/-- Characterization of `NoTautology`. -/
theorem noTautology_iff (φ : ClauseSet V) :
    NoTautology φ ↔ ∀ C ∈ φ, ClauseNonTaut C := by rfl

instance (φ : ClauseSet V) : Decidable (NoTautology φ) :=
  inferInstanceAs (Decidable (∀ C ∈ φ, ClauseNonTaut C))

omit [DecidableEq V] in
/-- Every tautological clause is satisfied by every assignment. -/
theorem sat_of_not_clauseNonTaut {C : Finset (Literal V)} (h : ¬ ClauseNonTaut C)
    (σ : V → Bool) : ∃ l ∈ C, σ l.1 = l.2 := by
  classical
  simp only [ClauseNonTaut, not_forall, Classical.not_not] at h
  obtain ⟨l, hl, hneg⟩ := h
  cases hval : σ l.1 == l.2
  · refine ⟨(l.1, !l.2), hneg, ?_⟩
    cases hσ : σ l.1 <;> cases hl2 : l.2 <;> simp_all
  · exact ⟨l, hl, beq_iff_eq.mp hval⟩

/-- Dropping tautological clauses from a clause set preserves satisfaction identically. -/
theorem sat_filter_clauseNonTaut_iff (φ : ClauseSet V) (σ : V → Bool) :
    ClauseSet.Sat (φ.filter ClauseNonTaut) σ ↔ φ.Sat σ := by
  constructor
  · intro h C hC
    by_cases hnt : ClauseNonTaut C
    · exact h C (Finset.mem_filter.mpr ⟨hC, hnt⟩)
    · exact sat_of_not_clauseNonTaut hnt σ
  · intro h C hC
    exact h C (Finset.mem_filter.mp hC).1

end ClauseSetOps

namespace PQCNF

variable {V : Type*} [DecidableEq V]

/-- Apply a list of quantifier blocks to a `Cslib.Logic.PL.QBF` matrix. -/
noncomputable def prefixQBF : List (Block V) → QBF V → QBF V
  | [], ψ => ψ
  | ⟨.exists_, X⟩ :: bs, ψ => QBF.exs X.toList (prefixQBF bs ψ)
  | ⟨.forall_, X⟩ :: bs, ψ => QBF.alls X.toList (prefixQBF bs ψ)

/-- Translate a `PQCNF` directly into the upstream `Cslib.Logic.PL.QBF` syntax. -/
noncomputable def toQBF (F : PQCNF V) : QBF V :=
  prefixQBF F.prefixBlocks (QBF.ofCNF F.matrix.toCNF)

/-- Evaluate a list of quantifier blocks over a Boolean matrix predicate. -/
def evalBlocks : List (Block V) → (V → Bool) → ClauseSet V → Prop
  | [], σ, φ => φ.Sat σ
  | ⟨.exists_, X⟩ :: bs, σ, φ =>
      ∃ τ : V → Bool, (∀ x ∉ X, τ x = σ x) ∧ evalBlocks bs τ φ
  | ⟨.forall_, X⟩ :: bs, σ, φ =>
      ∀ τ : V → Bool, (∀ x ∉ X, τ x = σ x) → evalBlocks bs τ φ

omit [DecidableEq V] in
/-- Base evaluation of `evalBlocks` on an empty prefix. -/
theorem evalBlocks_nil (σ : V → Bool) (φ : ClauseSet V) :
    evalBlocks [] σ φ ↔ φ.Sat σ := by rfl

omit [DecidableEq V] in
/-- Existential block unfolding for `evalBlocks`. -/
theorem evalBlocks_cons_exists (X : Finset V) (bs : List (Block V)) (σ : V → Bool)
    (φ : ClauseSet V) :
    evalBlocks (⟨.exists_, X⟩ :: bs) σ φ ↔
      ∃ τ : V → Bool, (∀ x ∉ X, τ x = σ x) ∧ evalBlocks bs τ φ := by rfl

omit [DecidableEq V] in
/-- Universal block unfolding for `evalBlocks`. -/
theorem evalBlocks_cons_forall (X : Finset V) (bs : List (Block V)) (σ : V → Bool)
    (φ : ClauseSet V) :
    evalBlocks (⟨.forall_, X⟩ :: bs) σ φ ↔
      ∀ τ : V → Bool, (∀ x ∉ X, τ x = σ x) → evalBlocks bs τ φ := by rfl

/-- `evalBlocks` agrees with evaluating `prefixQBF` on `QBF.ofCNF φ.toCNF`. -/
theorem eval_prefixQBF_eq_true_iff (bs : List (Block V)) (φ : ClauseSet V) (σ : V → Bool) :
    (prefixQBF bs (QBF.ofCNF φ.toCNF)).eval σ = true ↔ evalBlocks bs σ φ := by
  induction bs generalizing σ with
  | nil =>
    simp only [prefixQBF, evalBlocks, QBF.eval_ofCNF, ClauseSet.eval_toCNF_eq_true_iff]
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ =>
      simp only [prefixQBF, evalBlocks, QBF.eval_exs_eq_true_iff, Finset.mem_toList]
      exact exists_congr fun τ => and_congr_right fun _ => ih τ
    | forall_ =>
      simp only [prefixQBF, evalBlocks, QBF.eval_alls_eq_true_iff, Finset.mem_toList]
      exact forall_congr' fun τ => imp_congr_right fun _ => ih τ

/-- Exact bridge between `PQCNF.toQBF` evaluation and `evalBlocks`. -/
theorem eval_toQBF_eq_true_iff (F : PQCNF V) (σ : V → Bool) :
    F.toQBF.eval σ = true ↔ evalBlocks F.prefixBlocks σ F.matrix :=
  eval_prefixQBF_eq_true_iff F.prefixBlocks F.matrix σ

/-- Truth of a closed `PQCNF` formula (evaluating `F.toQBF` at the default assignment). -/
def IsTrue (F : PQCNF V) : Prop :=
  F.toQBF.eval (fun _ => false) = true

/-- Characterization of `PQCNF.IsTrue` directly via `evalBlocks`. -/
theorem isTrue_iff_evalBlocks (F : PQCNF V) :
    F.IsTrue ↔ evalBlocks F.prefixBlocks (fun _ => false) F.matrix :=
  eval_toQBF_eq_true_iff F (fun _ => false)

/-- Free variables of `prefixQBF bs ψ` are the free variables of `ψ` minus all prefix variables. -/
theorem freeVars_prefixQBF (bs : List (Block V)) (ψ : QBF V) :
    (prefixQBF bs ψ).freeVars =
      ψ.freeVars \ bs.foldr (fun b acc => b.vars ∪ acc) ∅ := by
  induction bs with
  | nil => simp [prefixQBF]
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q <;>
      simp only [prefixQBF, QBF.freeVars_exs, QBF.freeVars_alls, ih, List.foldr_cons] <;>
      ext v <;> simp only [Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList,
        Finset.mem_union] <;> tauto

/-- Variables bound by the prefix of `F`. -/
def prefixVars (F : PQCNF V) : Finset V :=
  F.prefixBlocks.foldr (fun b acc => b.vars ∪ acc) ∅

/-- Membership in `prefixVars`. -/
theorem mem_prefixVars {F : PQCNF V} {v : V} :
    v ∈ F.prefixVars ↔ ∃ b ∈ F.prefixBlocks, v ∈ b.vars := by
  unfold prefixVars
  induction F.prefixBlocks with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- A `PQCNF` is closed if every variable occurring in its matrix is bound in the prefix. -/
def Closed (F : PQCNF V) : Prop :=
  clauseSetVars F.matrix ⊆ F.prefixVars

/-- Characterization of `PQCNF.Closed`. -/
theorem closed_iff (F : PQCNF V) : F.Closed ↔ clauseSetVars F.matrix ⊆ F.prefixVars := by rfl

/-- The free variables of `QBF.ofCNF φ.toCNF` are exactly `clauseSetVars φ`. -/
theorem freeVars_ofCNF_toCNF (φ : ClauseSet V) :
    (QBF.ofCNF φ.toCNF).freeVars = clauseSetVars φ := by
  ext v
  rw [QBF.mem_freeVars_ofCNF, CNF.mem_vars, mem_clauseSetVars]
  simp only [ClauseSet.toCNF, List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨c, ⟨C, hC, rfl⟩, b, hmem⟩
    exact ⟨C, hC, b, Finset.mem_toList.mp hmem⟩
  · rintro ⟨C, hC, b, hmem⟩
    exact ⟨C.toList, ⟨C, hC, rfl⟩, b, Finset.mem_toList.mpr hmem⟩

/-- A closed `PQCNF` translates to a closed `Cslib.Logic.PL.QBF`. -/
theorem closed_toQBF {F : PQCNF V} (h : F.Closed) : F.toQBF.Closed := by
  rw [QBF.Closed, toQBF, freeVars_prefixQBF, freeVars_ofCNF_toCNF]
  exact Finset.sdiff_eq_empty_iff_subset.mpr h

/-- For a closed `PQCNF`, `F.toQBF.eval σ` is independent of `σ`. -/
theorem eval_toQBF_eq_isTrue {F : PQCNF V} (h : F.Closed) (σ : V → Bool) :
    F.toQBF.eval σ = true ↔ F.IsTrue := by
  rw [IsTrue, QBF.eval_eq_of_closed (closed_toQBF h) σ (fun _ => false)]

/-- Blocks in `F` are pairwise disjoint. -/
def DisjointBlocks (F : PQCNF V) : Prop :=
  ∀ i j : Fin F.prefixBlocks.length, i ≠ j →
    Disjoint (F.prefixBlocks[i].vars) (F.prefixBlocks[j].vars)

omit [DecidableEq V] in
/-- Characterization of `PQCNF.DisjointBlocks`. -/
theorem disjointBlocks_iff (F : PQCNF V) :
    F.DisjointBlocks ↔
      ∀ i j : Fin F.prefixBlocks.length, i ≠ j →
        Disjoint (F.prefixBlocks[i].vars) (F.prefixBlocks[j].vars) := by rfl

/-- The innermost block of `F` is existential ($Q_n = \exists$, `main.tex:379`). -/
def EndsWithExists (F : PQCNF V) : Prop :=
  ∃ h : F.prefixBlocks ≠ [], (F.prefixBlocks.getLast h).quantifier = .exists_

omit [DecidableEq V] in
/-- Characterization of `PQCNF.EndsWithExists`. -/
theorem endsWithExists_iff (F : PQCNF V) :
    F.EndsWithExists ↔
      ∃ h : F.prefixBlocks ≠ [], (F.prefixBlocks.getLast h).quantifier = .exists_ := by rfl

/-- Standing structural well-formedness for Qesto (`main.tex:201-214`, `main.tex:378-381`):
closed, pairwise-disjoint blocks, and ending with an existential block. -/
structure WellFormed (F : PQCNF V) : Prop where
  /-- Every matrix variable is bound in the prefix. -/
  closed : F.Closed
  /-- Quantifier blocks are pairwise disjoint. -/
  disjointBlocks : F.DisjointBlocks
  /-- The innermost quantifier block is existential. -/
  endsWithExists : F.EndsWithExists

/-- The variables at quantification level `k`. -/
def blockVars (F : PQCNF V) (k : Fin F.prefixBlocks.length) : Finset V :=
  F.prefixBlocks[k].vars

omit [DecidableEq V] in
/-- Projection equation for `PQCNF.blockVars`. -/
theorem blockVars_eq (F : PQCNF V) (k : Fin F.prefixBlocks.length) :
    F.blockVars k = F.prefixBlocks[k].vars := by rfl

/-- The quantifier at quantification level `k`. -/
def blockQuant (F : PQCNF V) (k : Fin F.prefixBlocks.length) : Quantifier :=
  F.prefixBlocks[k].quantifier

omit [DecidableEq V] in
/-- Projection equation for `PQCNF.blockQuant`. -/
theorem blockQuant_eq (F : PQCNF V) (k : Fin F.prefixBlocks.length) :
    F.blockQuant k = F.prefixBlocks[k].quantifier := by rfl

/-- Quantification level $\mathrm{lv}(v)$ of a variable `v` (`main.tex:209-210`), returning
`some k` for the first block `k` containing `v` and `none` if unbound. -/
def varLevel (F : PQCNF V) (v : V) : Option (Fin F.prefixBlocks.length) :=
  (List.finRange F.prefixBlocks.length).find? fun k => v ∈ F.blockVars k

/-- Quantification level $\mathrm{lv}(l) = \mathrm{lv}(\mathrm{var}(l))$ of a literal. -/
def litLevel (F : PQCNF V) (l : Literal V) : Option (Fin F.prefixBlocks.length) :=
  F.varLevel l.1

/-- For disjoint blocks, `varLevel F v = some k` iff `v ∈ F.blockVars k`. -/
theorem varLevel_eq_some_iff {F : PQCNF V} (hdisj : F.DisjointBlocks) {v : V}
    {k : Fin F.prefixBlocks.length} :
    F.varLevel v = some k ↔ v ∈ F.blockVars k := by
  unfold varLevel
  constructor
  · intro h
    have hdec := List.find?_some h
    exact of_decide_eq_true hdec
  · intro hv
    have hmem : ∃ j ∈ List.finRange F.prefixBlocks.length,
        decide (v ∈ F.blockVars j) = true :=
      ⟨k, List.mem_finRange k, decide_eq_true hv⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hmem)
    have hdec := List.find?_some hj
    have hvj : v ∈ F.blockVars j := of_decide_eq_true hdec
    have hjk : j = k := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj j k hne) hvj hv
    simpa [hjk] using hj

/-- Every variable occurring in a closed, disjoint-block PQCNF has a unique level. -/
theorem exists_varLevel_of_mem_matrix {F : PQCNF V} (hclosed : F.Closed)
    (hdisj : F.DisjointBlocks) {C : Finset (Literal V)} (hC : C ∈ F.matrix)
    {l : Literal V} (hl : l ∈ C) :
    ∃ k : Fin F.prefixBlocks.length, F.litLevel l = some k ∧ l.1 ∈ F.blockVars k := by
  have hv : l.1 ∈ F.prefixVars := hclosed (mem_clauseSetVars.mpr ⟨C, hC, l.2, hl⟩)
  obtain ⟨b, hb, hlb⟩ := mem_prefixVars.mp hv
  obtain ⟨i, hi, hbi⟩ := List.mem_iff_getElem.mp hb
  let k : Fin F.prefixBlocks.length := ⟨i, hi⟩
  have hvk : l.1 ∈ F.blockVars k := by
    change l.1 ∈ F.prefixBlocks[i].vars
    rw [hbi]
    exact hlb
  exact ⟨k, (varLevel_eq_some_iff hdisj).mpr hvk, hvk⟩

/-- Removing tautological clauses from a `PQCNF`. -/
def dropTautologies (F : PQCNF V) : PQCNF V :=
  ⟨F.prefixBlocks, F.matrix.filter ClauseNonTaut⟩

private theorem evalBlocks_dropTautologies_iff (bs : List (Block V)) (φ : ClauseSet V)
    (σ : V → Bool) :
    evalBlocks bs σ (φ.filter ClauseNonTaut) ↔ evalBlocks bs σ φ := by
  induction bs generalizing σ with
  | nil => exact sat_filter_clauseNonTaut_iff φ σ
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ => exact exists_congr fun τ => and_congr_right fun _ => ih τ
    | forall_ => exact forall_congr' fun τ => imp_congr_right fun _ => ih τ

/-- Removing tautological clauses from the matrix preserves QBF truth. -/
theorem isTrue_dropTautologies_iff (F : PQCNF V) :
    F.dropTautologies.IsTrue ↔ F.IsTrue := by
  simp only [IsTrue, dropTautologies, eval_toQBF_eq_true_iff]
  exact evalBlocks_dropTautologies_iff F.prefixBlocks F.matrix (fun _ => false)

/-- Removing a trailing universal block `∀ U` by dropping clauses tautological on `U` and
deleting all `U`-literals from the remaining clauses (`main.tex:220-224`). -/
def removeTrailingUnivMatrix (U : Finset V) (φ : ClauseSet V) : ClauseSet V :=
  (φ.filter fun C => ∀ l ∈ C, l.1 ∈ U → (l.1, !l.2) ∉ C).image
    fun C => C.filter fun l => l.1 ∉ U

private theorem forall_sat_iff_removeTrailingUniv (U : Finset V) (φ : ClauseSet V)
    (σ : V → Bool) :
    (∀ τ : V → Bool, (∀ x ∉ U, τ x = σ x) → φ.Sat τ) ↔
      (removeTrailingUnivMatrix U φ).Sat σ := by
  unfold removeTrailingUnivMatrix
  rw [ClauseSet.sat_image_iff]
  simp only [Finset.mem_filter, ClauseSet.Sat]
  constructor
  · intro hall C ⟨hC, hntU⟩
    let τ : V → Bool := fun v =>
      if v ∈ U then
        if (v, true) ∈ C then false else true
      else σ v
    have hagree : ∀ x ∉ U, τ x = σ x := fun x hx => by simp [τ, hx]
    obtain ⟨l, hlC, hlval⟩ := hall τ hagree C hC
    have hlnotU : l.1 ∉ U := by
      intro hlU
      simp only [τ, hlU, ↓reduceIte] at hlval
      rcases l with ⟨v, b⟩
      cases b with
      | true =>
        simp only [hlC, ↓reduceIte] at hlval
        exact Bool.false_ne_true hlval
      | false =>
        by_cases hpos : (v, true) ∈ C
        · exact hntU (v, false) hlC hlU hpos
        · simp only [hpos, ↓reduceIte] at hlval
          exact Bool.noConfusion hlval
    exact ⟨l, ⟨hlC, hlnotU⟩, by simpa [τ, hlnotU] using hlval⟩
  · intro hsat τ hagree C hC
    by_cases hntU : ∀ l ∈ C, l.1 ∈ U → (l.1, !l.2) ∉ C
    · obtain ⟨l, ⟨hlC, hlnotU⟩, hlσ⟩ := hsat C ⟨hC, hntU⟩
      exact ⟨l, hlC, by rw [hagree l.1 hlnotU]; exact hlσ⟩
    · simp only [not_forall, Classical.not_not] at hntU
      obtain ⟨l, hlC, _, hneg⟩ := hntU
      by_cases hv : τ l.1 = l.2
      · exact ⟨l, hlC, hv⟩
      · refine ⟨(l.1, !l.2), hneg, ?_⟩
        cases hτ : τ l.1 <;> cases hl2 : l.2 <;> simp_all

private theorem evalBlocks_append_forall_iff (bs : List (Block V)) (U : Finset V)
    (φ : ClauseSet V) (σ : V → Bool) :
    evalBlocks (bs ++ [⟨.forall_, U⟩]) σ φ ↔
      evalBlocks bs σ (removeTrailingUnivMatrix U φ) := by
  induction bs generalizing σ with
  | nil =>
    simp only [List.nil_append, evalBlocks]
    exact forall_sat_iff_removeTrailingUniv U φ σ
  | cons b bs ih =>
    rcases b with ⟨q, X⟩
    cases q with
    | exists_ => exact exists_congr fun τ => and_congr_right fun _ => ih τ
    | forall_ => exact forall_congr' fun τ => imp_congr_right fun _ => ih τ

/-- Trailing universal block elimination (`main.tex:220-224`): removing a trailing universal
block `∀ U` by universal reduction preserves exact QBF truth. -/
theorem isTrue_append_forall_iff (bs : List (Block V)) (U : Finset V) (φ : ClauseSet V) :
    (⟨bs ++ [⟨.forall_, U⟩], φ⟩ : PQCNF V).IsTrue ↔
      (⟨bs, removeTrailingUnivMatrix U φ⟩ : PQCNF V).IsTrue := by
  simp only [IsTrue, eval_toQBF_eq_true_iff]
  exact evalBlocks_append_forall_iff bs U φ (fun _ => false)

/-- For non-tautological clause sets, `removeTrailingUnivMatrix U φ` simply strips all
literals with variables in `U` from every clause (`main.tex:220-224`). -/
theorem removeTrailingUnivMatrix_of_noTautology {U : Finset V} {φ : ClauseSet V}
    (hnt : NoTautology φ) :
    removeTrailingUnivMatrix U φ = φ.image (fun C => C.filter fun l => l.1 ∉ U) := by
  unfold removeTrailingUnivMatrix
  congr 1
  exact Finset.filter_true_of_mem fun C hC l hl _ => hnt C hC l hl

/-- Concrete example from `main.tex:222-224`:
$\exists e_1 e_2 \forall u.\, (e_1 \lor u) \land (\neg e_2 \lor \neg u)$ is equivalent to
$\exists e_1 e_2.\, e_1 \land \neg e_2$ (and both are true). -/
theorem trailingUniv_example_equiv :
    let φ : ClauseSet (Fin 3) := { {(0, true), (2, true)}, {(1, false), (2, false)} }
    let ψ : ClauseSet (Fin 3) := { {(0, true)}, {(1, false)} }
    (⟨[⟨.exists_, {0, 1}⟩, ⟨.forall_, {2}⟩], φ⟩ : PQCNF (Fin 3)).IsTrue ↔
      (⟨[⟨.exists_, {0, 1}⟩], ψ⟩ : PQCNF (Fin 3)).IsTrue := by
  intro φ ψ
  have heq : removeTrailingUnivMatrix ({2} : Finset (Fin 3)) φ = ψ := by
    decide
  rw [← heq]
  exact isTrue_append_forall_iff [⟨.exists_, {0, 1}⟩] {2} φ

end PQCNF

section SatOracles

/-- Sound and complete SAT solver oracle $\mathsf{SAT}(\psi)$ (`main.tex:216-218`): returns
`some τ` when `ψ` is satisfiable with model `τ`, and `none` ($\bot$) when `ψ` is
unsatisfiable. -/
structure SatOracle (W : Type*) where
  /-- Invoke the SAT solver on a clause set. -/
  solve : ClauseSet W → Option (W → Bool)
  /-- Any returned assignment satisfies the input clause set. -/
  sound_some : ∀ {ψ τ}, solve ψ = some τ → ψ.Sat τ
  /-- Returning `none` certifies unsatisfiability. -/
  sound_none : ∀ {ψ}, solve ψ = none → ¬ ψ.Satisfiable

/-- Unconditional classical inhabitation of `SatOracle W` for every variable type `W`. -/
noncomputable def classicalSatOracle (W : Type*) : SatOracle W where
  solve ψ := by
    classical
    exact if h : ψ.Satisfiable then some h.choose else none
  sound_some {ψ τ} h := by
    classical
    split_ifs at h with hsat
    · cases h
      exact hsat.choose_spec
  sound_none {ψ} h := by
    classical
    split_ifs at h with hsat
    · exact hsat

/-- Outcome of an assumption-based SAT solver call (`main.tex:482`, `main.tex:564-574`). -/
inductive SatAssumpResult (W : Type*)
  /-- Satisfiable under the assumptions, with a full satisfying assignment `model`. -/
  | sat (model : W → Bool)
  /-- Unsatisfiable under the assumptions, with a final conflict clause `conflict`. -/
  | unsat (conflict : Finset (Literal W))

/-- Sound and complete assumption-based SAT solver with final conflict clause extraction
(`main.tex:564-574`): given formula $\psi$ and assumption literals $\alpha$, returns either a
model of $\psi \land \alpha$ or a conflict clause $c$ with $\neg c \subseteq \alpha$ and
$\psi \models c$. -/
structure AssumpSatOracle (W : Type*) where
  /-- Solve `ψ` under assumption literals `α`. -/
  solve : ClauseSet W → Finset (Literal W) → SatAssumpResult W
  /-- A `sat` outcome satisfies both `ψ` and every assumption literal in `α`. -/
  sound_sat : ∀ {ψ α τ}, solve ψ α = .sat τ →
    ψ.Sat τ ∧ ∀ l ∈ α, τ l.1 = l.2
  /-- The negation of every literal in the final conflict clause belongs to `α`. -/
  conflict_neg_subset : ∀ {ψ α c}, solve ψ α = .unsat c →
    ∀ l ∈ c, (l.1, !l.2) ∈ α
  /-- The final conflict clause is semantically entailed by `ψ` ($\psi \models c$). -/
  conflict_entailed : ∀ {ψ α c}, solve ψ α = .unsat c →
    EntailsClause ψ c

/-- If an `AssumpSatOracle` returns `unsat c`, then `ψ` and `α` have no joint model. -/
theorem AssumpSatOracle.unsat_of_solve_eq_unsat {W : Type*} (oracle : AssumpSatOracle W)
    {ψ : ClauseSet W} {α c : Finset (Literal W)} (h : oracle.solve ψ α = .unsat c) :
    ¬ ∃ τ : W → Bool, ψ.Sat τ ∧ ∀ l ∈ α, τ l.1 = l.2 := by
  rintro ⟨τ, hψ, hα⟩
  obtain ⟨l, hl, hτl⟩ := oracle.conflict_entailed h τ hψ
  have hneg := hα (l.1, !l.2) (oracle.conflict_neg_subset h l hl)
  simp only at hneg
  rw [hτl] at hneg
  cases l.2 <;> simp at hneg

/-- Unconditional classical inhabitation of `AssumpSatOracle W` for every variable type `W`
(using the negation of all assumption literals as a valid final conflict clause). -/
noncomputable def classicalAssumpSatOracle (W : Type*) [DecidableEq W] : AssumpSatOracle W where
  solve ψ α := by
    classical
    exact if h : ∃ τ : W → Bool, ψ.Sat τ ∧ ∀ l ∈ α, τ l.1 = l.2 then
      .sat h.choose
    else
      .unsat (α.image fun l => (l.1, !l.2))
  sound_sat {ψ α τ} h := by
    classical
    split_ifs at h with hsat
    · cases h
      exact hsat.choose_spec
  conflict_neg_subset {ψ α c} h l hl := by
    classical
    split_ifs at h with hsat
    · cases h
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hl
      simpa using hm
  conflict_entailed {ψ α c} h τ hψ := by
    classical
    split_ifs at h with hsat
    · cases h
      by_contra hnot
      push Not at hnot
      refine hsat ⟨τ, hψ, fun m hm => ?_⟩
      have hne := hnot (m.1, !m.2) (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
      cases hτm : τ m.1 <;> cases hm2 : m.2 <;> simp_all

end SatOracles

end Papers.arxiv_2608_14274

end
