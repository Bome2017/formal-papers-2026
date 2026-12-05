module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magnus Boman, "A Catalogue of Properties of
   Binary Relations: Entailments, Incompatibilities, and Independence Results", arXiv:2609.13317
   (v1), https://arxiv.org/abs/2609.13317. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2609_13317.Incompatibilities
public import Papers.arxiv_2609_13317.Semantics
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

/-!
# Pairwise Independence, Compound Non-Entailments, and Infinite-Domain Necessity

This module formalizes Section 7 and Remark 6.9 of
`arXiv:2609.13317v1`:
- **Concrete countermodel relations**: finite relations on `Bool` and `Fin 3` (`boolOneEdge`,
  `boolTwoCycle`, `boolSingleLoop`, `boolDenseNonTrans`, `boolLinearOrder`, `fin3Cycle`,
  `fin3EuclNonTrans`, `fin3Star`) and the infinite componentwise strict order `ratProdStrictOrder`
  on $\mathbb{Q} \times \mathbb{Q}$.
- **Pairwise independence results**: all eight pairwise independence
  theorems ($\mathbf{P1} \parallel \mathbf{P12}$, $\mathbf{P3} \parallel \mathbf{P7}$,
  $\mathbf{P6} \parallel \mathbf{P7}$, $\mathbf{P7} \parallel \mathbf{P9}$,
  $\mathbf{P7} \parallel \mathbf{P10}$, $\mathbf{P7} \parallel \mathbf{P13}$,
  $\mathbf{P9} \parallel \mathbf{P12}$, and $\mathbf{P14} \parallel \mathbf{P15}$).
- **Compound non-entailments**: all six compound non-entailments,
  including the necessarily infinite countermodel $(\mathbb{Q} \times \mathbb{Q}, < \times <)$
  witnessing $\mathbf{P2} + \mathbf{P7} + \mathbf{P10} \not\models \mathbf{P9}$.
- **Finite-domain necessity remarks** (Remark 6.9 and Remark 7.4): $(\mathbb{Q}, <)$ simultaneously
  refutes all three finite-only strict-order degeneracies of Proposition 6.8 on infinite domains,
  and no finite relation on a non-empty domain can witness
  $\mathbf{P2} + \mathbf{P7} + \mathbf{P10} \not\models \mathbf{P9}$.

## Main declarations

- Witness relations: `boolOneEdge`, `boolTwoCycle`, `boolSingleLoop`, `boolDenseNonTrans`,
  `boolLinearOrder`, `fin3Cycle`, `fin3EuclNonTrans`, `fin3Star`, `ratProdStrictOrder`.
- `RelProperty.independent_p1_p12`, `RelProperty.independent_p3_p7`,
  `RelProperty.independent_p6_p7`, `RelProperty.independent_p7_p9`,
  `RelProperty.independent_p7_p10`, `RelProperty.independent_p7_p13`,
  `RelProperty.independent_p9_p12`, `RelProperty.independent_p14_p15`.
- `RelProperty.not_entails_p3_p13_p7`, `RelProperty.not_entails_p7_p14_p13`,
  `RelProperty.not_entails_p7_p15_p13`, `RelProperty.not_entails_p4_p15_p13`,
  `RelProperty.not_entails_p1_p7_p15_p13`, `RelProperty.not_entails_p2_p7_p10_p9`.
- `exists_infinite_counterexample_finite_strict`,
  `isNegTrans_of_isIrrefl_of_isTrans_of_isDense_of_finite`,
  `RelProperty.not_exists_finite_countermodel_p2_p7_p10_p9`.

## Source correspondence

- `binary_relations_catalogue_Final.tex`
  (, , ,
  Remark 6.9, Remark 7.4):
  `boolOneEdge`, `boolTwoCycle`, `boolSingleLoop`, `boolDenseNonTrans`, `boolLinearOrder`,
  `fin3Cycle`, `fin3EuclNonTrans`, `fin3Star`, `ratProdStrictOrder`,
  `isIrrefl_ratProdStrictOrder`, `isTrans_ratProdStrictOrder`, `isDense_ratProdStrictOrder`,
  `not_isNegTrans_ratProdStrictOrder`, `RelProperty.independent_p1_p12`,
  `RelProperty.independent_p3_p7`, `RelProperty.independent_p6_p7`,
  `RelProperty.independent_p7_p9`, `RelProperty.independent_p7_p10`,
  `RelProperty.independent_p7_p13`, `RelProperty.independent_p9_p12`,
  `RelProperty.independent_p14_p15`, `RelProperty.not_entails_p3_p13_p7`,
  `RelProperty.not_entails_p7_p14_p13`, `RelProperty.not_entails_p7_p15_p13`,
  `RelProperty.not_entails_p4_p15_p13`, `RelProperty.not_entails_p1_p7_p15_p13`,
  `RelProperty.not_entails_p2_p7_p10_p9`, `exists_infinite_counterexample_finite_strict`,
  `isNegTrans_of_isIrrefl_of_isTrans_of_isDense_of_finite`,
  `RelProperty.not_exists_finite_countermodel_p2_p7_p10_p9`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_13317

open SetRel

universe u

section Countermodels

/-- The one-edge relation $\{(a, b)\} = \{(\mathtt{false}, \mathtt{true})\}$ on `Bool`. -/
def boolOneEdge : SetRel Bool Bool := {(false, true)}

/-- Definitional expansion of `boolOneEdge`. -/
lemma boolOneEdge_def : boolOneEdge = {(false, true)} := rfl

/-- Membership in `boolOneEdge`. -/
@[simp, grind =]
theorem mem_boolOneEdge_iff {x y : Bool} :
    (x, y) ∈ boolOneEdge ↔ x = false ∧ y = true := by
  simp [boolOneEdge_def]

private instance instDecidableMemBoolOneEdge (p : Bool × Bool) : Decidable (p ∈ boolOneEdge) :=
  decidable_of_iff (p.1 = false ∧ p.2 = true) mem_boolOneEdge_iff.symm

/-- The two-cycle relation $\{(a, b), (b, a)\}$ on `Bool`. -/
def boolTwoCycle : SetRel Bool Bool := {(false, true), (true, false)}

/-- Definitional expansion of `boolTwoCycle`. -/
lemma boolTwoCycle_def : boolTwoCycle = {(false, true), (true, false)} := rfl

/-- Membership in `boolTwoCycle`. -/
@[simp, grind =]
theorem mem_boolTwoCycle_iff {x y : Bool} :
    (x, y) ∈ boolTwoCycle ↔ (x = false ∧ y = true) ∨ (x = true ∧ y = false) := by
  simp [boolTwoCycle_def]

private instance instDecidableMemBoolTwoCycle (p : Bool × Bool) : Decidable (p ∈ boolTwoCycle) :=
  decidable_of_iff ((p.1 = false ∧ p.2 = true) ∨ (p.1 = true ∧ p.2 = false))
    mem_boolTwoCycle_iff.symm

/-- The single-loop relation $\{(a, a)\} = \{(\mathtt{false}, \mathtt{false})\}$ on `Bool`. -/
def boolSingleLoop : SetRel Bool Bool := {(false, false)}

/-- Definitional expansion of `boolSingleLoop`. -/
lemma boolSingleLoop_def : boolSingleLoop = {(false, false)} := rfl

/-- Membership in `boolSingleLoop`. -/
@[simp, grind =]
theorem mem_boolSingleLoop_iff {x y : Bool} :
    (x, y) ∈ boolSingleLoop ↔ x = false ∧ y = false := by
  simp [boolSingleLoop_def]

private instance instDecidableMemBoolSingleLoop (p : Bool × Bool) :
    Decidable (p ∈ boolSingleLoop) :=
  decidable_of_iff (p.1 = false ∧ p.2 = false) mem_boolSingleLoop_iff.symm

/-- The three-edge dense non-transitive relation
$\{(\mathtt{false}, \mathtt{false}), (\mathtt{false}, \mathtt{true}),
(\mathtt{true}, \mathtt{false})\}$ on `Bool`. -/
def boolDenseNonTrans : SetRel Bool Bool := {(false, false), (false, true), (true, false)}

/-- Definitional expansion of `boolDenseNonTrans`. -/
lemma boolDenseNonTrans_def :
    boolDenseNonTrans = {(false, false), (false, true), (true, false)} := rfl

/-- Membership in `boolDenseNonTrans`. -/
@[simp, grind =]
theorem mem_boolDenseNonTrans_iff {x y : Bool} :
    (x, y) ∈ boolDenseNonTrans ↔
      (x = false ∧ y = false) ∨ (x = false ∧ y = true) ∨ (x = true ∧ y = false) := by
  simp [boolDenseNonTrans_def]

private instance instDecidableMemBoolDenseNonTrans (p : Bool × Bool) :
    Decidable (p ∈ boolDenseNonTrans) :=
  decidable_of_iff
    ((p.1 = false ∧ p.2 = false) ∨ (p.1 = false ∧ p.2 = true) ∨ (p.1 = true ∧ p.2 = false))
    mem_boolDenseNonTrans_iff.symm

/-- The three-edge reflexive linear order relation
$\{(\mathtt{false}, \mathtt{false}), (\mathtt{false}, \mathtt{true}),
(\mathtt{true}, \mathtt{true})\}$ on `Bool`. -/
def boolLinearOrder : SetRel Bool Bool := {(false, false), (false, true), (true, true)}

/-- Definitional expansion of `boolLinearOrder`. -/
lemma boolLinearOrder_def :
    boolLinearOrder = {(false, false), (false, true), (true, true)} := rfl

/-- Membership in `boolLinearOrder`. -/
@[simp, grind =]
theorem mem_boolLinearOrder_iff {x y : Bool} :
    (x, y) ∈ boolLinearOrder ↔
      (x = false ∧ y = false) ∨ (x = false ∧ y = true) ∨ (x = true ∧ y = true) := by
  simp [boolLinearOrder_def]

private instance instDecidableMemBoolLinearOrder (p : Bool × Bool) :
    Decidable (p ∈ boolLinearOrder) :=
  decidable_of_iff
    ((p.1 = false ∧ p.2 = false) ∨ (p.1 = false ∧ p.2 = true) ∨ (p.1 = true ∧ p.2 = true))
    mem_boolLinearOrder_iff.symm

/-- The directed three-cycle $\{(0, 1), (1, 2), (2, 0)\}$ on `Fin 3`. -/
def fin3Cycle : SetRel (Fin 3) (Fin 3) := {(0, 1), (1, 2), (2, 0)}

/-- Definitional expansion of `fin3Cycle`. -/
lemma fin3Cycle_def : fin3Cycle = {(0, 1), (1, 2), (2, 0)} := rfl

/-- Membership in `fin3Cycle`. -/
@[simp, grind =]
theorem mem_fin3Cycle_iff {x y : Fin 3} :
    (x, y) ∈ fin3Cycle ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) := by
  simp [fin3Cycle_def]

private instance instDecidableMemFin3Cycle (p : Fin 3 × Fin 3) : Decidable (p ∈ fin3Cycle) :=
  decidable_of_iff ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 0))
    mem_fin3Cycle_iff.symm

/-- The five-edge serial Euclidean non-transitive relation
$\{(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)\}$ on `Fin 3`. -/
def fin3EuclNonTrans : SetRel (Fin 3) (Fin 3) := {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)}

/-- Definitional expansion of `fin3EuclNonTrans`. -/
lemma fin3EuclNonTrans_def :
    fin3EuclNonTrans = {(0, 0), (0, 1), (1, 0), (1, 1), (2, 0)} := rfl

/-- Membership in `fin3EuclNonTrans`. -/
@[simp, grind =]
theorem mem_fin3EuclNonTrans_iff {x y : Fin 3} :
    (x, y) ∈ fin3EuclNonTrans ↔
      (x = 0 ∧ y = 0) ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨
        (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0) := by
  simp [fin3EuclNonTrans_def]

private instance instDecidableMemFin3EuclNonTrans (p : Fin 3 × Fin 3) :
    Decidable (p ∈ fin3EuclNonTrans) :=
  decidable_of_iff
    ((p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0) ∨
      (p.1 = 1 ∧ p.2 = 1) ∨ (p.1 = 2 ∧ p.2 = 0))
    mem_fin3EuclNonTrans_iff.symm

/-- The four-edge symmetric star relation $\{(0, 1), (0, 2), (1, 0), (2, 0)\}$ on `Fin 3`. -/
def fin3Star : SetRel (Fin 3) (Fin 3) := {(0, 1), (0, 2), (1, 0), (2, 0)}

/-- Definitional expansion of `fin3Star`. -/
lemma fin3Star_def : fin3Star = {(0, 1), (0, 2), (1, 0), (2, 0)} := rfl

/-- Membership in `fin3Star`. -/
@[simp, grind =]
theorem mem_fin3Star_iff {x y : Fin 3} :
    (x, y) ∈ fin3Star ↔
      (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0) := by
  simp [fin3Star_def]

private instance instDecidableMemFin3Star (p : Fin 3 × Fin 3) : Decidable (p ∈ fin3Star) :=
  decidable_of_iff
    ((p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 0 ∧ p.2 = 2) ∨ (p.1 = 1 ∧ p.2 = 0) ∨ (p.1 = 2 ∧ p.2 = 0))
    mem_fin3Star_iff.symm

/-- The componentwise strict order on $\mathbb{Q} \times \mathbb{Q}$:
$(a, b)\,R\,(c, d) \iff a < c \land b < d$. -/
def ratProdStrictOrder : SetRel (ℚ × ℚ) (ℚ × ℚ) :=
  {(p, q) | p.1 < q.1 ∧ p.2 < q.2}

/-- Definitional expansion of `ratProdStrictOrder`. -/
lemma ratProdStrictOrder_def :
    ratProdStrictOrder = {(p, q) : (ℚ × ℚ) × (ℚ × ℚ) | p.1 < q.1 ∧ p.2 < q.2} := rfl

/-- Membership in `ratProdStrictOrder` is componentwise strict inequality. -/
@[simp, grind =]
theorem mem_ratProdStrictOrder_iff {p q : ℚ × ℚ} :
    (p, q) ∈ ratProdStrictOrder ↔ p.1 < q.1 ∧ p.2 < q.2 := Iff.rfl

/-- The componentwise strict order on $\mathbb{Q} \times \mathbb{Q}$ is irreflexive
($\mathbf{P2}$). -/
theorem isIrrefl_ratProdStrictOrder : ratProdStrictOrder.IsIrrefl :=
  ⟨fun p hp ↦ lt_irrefl p.1 hp.1⟩

/-- The componentwise strict order on $\mathbb{Q} \times \mathbb{Q}$ is transitive
($\mathbf{P7}$). -/
theorem isTrans_ratProdStrictOrder : ratProdStrictOrder.IsTrans :=
  ⟨fun _ _ _ hpq hqr ↦ ⟨lt_trans hpq.1 hqr.1, lt_trans hpq.2 hqr.2⟩⟩

/-- The componentwise strict order on $\mathbb{Q} \times \mathbb{Q}$ is dense ($\mathbf{P10}$),
interpolated by coordinatewise midpoints. -/
theorem isDense_ratProdStrictOrder : IsDense ratProdStrictOrder := by
  intro p q ⟨h1, h2⟩
  refine ⟨((p.1 + q.1) / 2, (p.2 + q.2) / 2), ⟨left_lt_add_div_two.mpr h1,
    left_lt_add_div_two.mpr h2⟩, ⟨add_div_two_lt_right.mpr h1, add_div_two_lt_right.mpr h2⟩⟩

/-- The componentwise strict order on $\mathbb{Q} \times \mathbb{Q}$ is not negatively transitive
($\neg \mathbf{P9}$), witnessed by $x = (0, 0)$, $y = (2, 0)$, and $z = (1, 1)$. -/
theorem not_isNegTrans_ratProdStrictOrder : ¬ IsNegTrans ratProdStrictOrder := by
  rw [isNegTrans_iff]
  intro h
  have hxy : ((0, 0), (2, 0)) ∉ ratProdStrictOrder := by simp
  have hyz : ((2, 0), (1, 1)) ∉ ratProdStrictOrder := by simp
  have hxz : ((0, 0), (1, 1)) ∈ ratProdStrictOrder := by simp
  exact h hxy hyz hxz

end Countermodels

namespace RelProperty

/-! ### Propositions 7.2 and 7.3: Selected independence and compound non-entailment results -/

/-- **Proposition 7.2(i)**: reflexivity ($\mathbf{P1}$) and
connexity ($\mathbf{P12}$) are pairwise independent ($\mathbf{P1} \parallel \mathbf{P12}$). -/
theorem independent_p1_p12 : Independent.{u} .p1 .p12 := by
  refine ⟨not_entails_of_countermodel (SetRel.id : SetRel Bool Bool) ?_ ?_,
    not_entails_of_countermodel boolOneEdge ?_ ?_⟩
  · simp [satisfiesTheory_iff, isRefl_iff]
  · simp only [holds_p12, isConnex_iff, SetRel.mem_id]
    decide
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p12, isConnex_iff]
    decide
  · simp only [holds_p1, isRefl_iff]
    decide

/-- **Proposition 7.2(ii)**: seriality ($\mathbf{P3}$) and
transitivity ($\mathbf{P7}$) are pairwise independent ($\mathbf{P3} \parallel \mathbf{P7}$). -/
theorem independent_p3_p7 : Independent.{u} .p3 .p7 := by
  refine ⟨not_entails_of_countermodel boolTwoCycle ?_ ?_,
    not_entails_of_countermodel boolSingleLoop ?_ ?_⟩
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p3, isSerial_iff]
    decide
  · simp only [holds_p7, isTrans_iff]
    decide
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p7, isTrans_iff]
    decide
  · simp only [holds_p3, isSerial_iff]
    decide

/-- **Proposition 7.2(iii)**: asymmetry ($\mathbf{P6}$) and
transitivity ($\mathbf{P7}$) are pairwise independent ($\mathbf{P6} \parallel \mathbf{P7}$). -/
theorem independent_p6_p7 : Independent.{u} .p6 .p7 := by
  refine ⟨not_entails_of_countermodel fin3Cycle ?_ ?_,
    not_entails_of_countermodel (SetRel.id : SetRel Bool Bool) ?_ ?_⟩
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p6, isAsymm_iff]
    decide
  · simp only [holds_p7, isTrans_iff]
    decide
  · simp [satisfiesTheory_iff, isTrans_iff]
  · simp only [holds_p6, isAsymm_iff, SetRel.mem_id]
    decide

/-- **Proposition 7.2(iv)**: transitivity ($\mathbf{P7}$) and
negative transitivity ($\mathbf{P9}$) are pairwise independent
($\mathbf{P7} \parallel \mathbf{P9}$). -/
theorem independent_p7_p9 : Independent.{u} .p7 .p9 := by
  refine ⟨not_entails_of_countermodel boolSingleLoop ?_ ?_,
    not_entails_of_countermodel boolTwoCycle ?_ ?_⟩
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p7, isTrans_iff]
    decide
  · simp only [holds_p9, isNegTrans_iff]
    decide
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p9, isNegTrans_iff]
    decide
  · simp only [holds_p7, isTrans_iff]
    decide

/-- **Proposition 7.2(v)**: transitivity ($\mathbf{P7}$) and
density ($\mathbf{P10}$) are pairwise independent ($\mathbf{P7} \parallel \mathbf{P10}$). -/
theorem independent_p7_p10 : Independent.{u} .p7 .p10 := by
  refine ⟨not_entails_of_countermodel boolOneEdge ?_ ?_,
    not_entails_of_countermodel boolDenseNonTrans ?_ ?_⟩
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p7, isTrans_iff]
    decide
  · simp only [holds_p10, isDense_iff]
    decide
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p10, isDense_iff]
    decide
  · simp only [holds_p7, isTrans_iff]
    decide

/-- **Proposition 7.2(vi)**: transitivity ($\mathbf{P7}$) and
Euclideanness ($\mathbf{P13}$) are pairwise independent
($\mathbf{P7} \parallel \mathbf{P13}$). -/
theorem independent_p7_p13 : Independent.{u} .p7 .p13 := by
  refine ⟨not_entails_of_countermodel boolOneEdge ?_ ?_,
    not_entails_of_countermodel fin3EuclNonTrans ?_ ?_⟩
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p7, isTrans_iff]
    decide
  · simp only [holds_p13, isEuclidean_iff]
    decide
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p13, isEuclidean_iff]
    decide
  · simp only [holds_p7, isTrans_iff]
    decide

/-- **Proposition 7.2(vii)**: negative transitivity ($\mathbf{P9}$)
and connexity ($\mathbf{P12}$) are pairwise independent
($\mathbf{P9} \parallel \mathbf{P12}$). -/
theorem independent_p9_p12 : Independent.{u} .p9 .p12 := by
  refine ⟨not_entails_of_countermodel (∅ : SetRel Bool Bool) ?_ ?_,
    not_entails_of_countermodel fin3Cycle ?_ ?_⟩
  · simp [satisfiesTheory_iff]
  · simp
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p12, isConnex_iff]
    decide
  · simp only [holds_p9, isNegTrans_iff]
    decide

/-- **Proposition 7.2(viii)**: convergence ($\mathbf{P14}$) and
weak connexity ($\mathbf{P15}$) are pairwise independent
($\mathbf{P14} \parallel \mathbf{P15}$). -/
theorem independent_p14_p15 : Independent.{u} .p14 .p15 := by
  refine ⟨not_entails_of_countermodel fin3Star ?_ ?_,
    not_entails_of_countermodel boolOneEdge ?_ ?_⟩
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p14, isConvergent_iff]
    decide
  · simp only [holds_p15, isWeaklyConnex_iff]
    decide
  · simp only [satisfiesTheory_iff, Set.mem_singleton_iff, forall_eq, holds_p15,
      isWeaklyConnex_iff]
    decide
  · simp only [holds_p14, isConvergent_iff]
    decide

/-- **Proposition 7.3(i)**: seriality and Euclideanness do not
entail transitivity ($\mathbf{P3} + \mathbf{P13} \not\models \mathbf{P7}$). -/
theorem not_entails_p3_p13_p7 : ¬ Entails.{u} {.p3, .p13} .p7 := by
  refine not_entails_of_countermodel fin3EuclNonTrans ?_ ?_
  · simp only [satisfiesTheory_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, holds_p3, isSerial_iff, holds_p13, isEuclidean_iff]
    decide
  · simp only [holds_p7, isTrans_iff]
    decide

/-- **Proposition 7.3(ii)**: transitivity and convergence do not
entail Euclideanness ($\mathbf{P7} + \mathbf{P14} \not\models \mathbf{P13}$). -/
theorem not_entails_p7_p14_p13 : ¬ Entails.{u} {.p7, .p14} .p13 := by
  refine not_entails_of_countermodel boolLinearOrder ?_ ?_
  · simp only [satisfiesTheory_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, holds_p7, isTrans_iff, holds_p14, isConvergent_iff]
    decide
  · simp only [holds_p13, isEuclidean_iff]
    decide

/-- **Proposition 7.3(iii)**: transitivity and weak connexity do
not entail Euclideanness ($\mathbf{P7} + \mathbf{P15} \not\models \mathbf{P13}$). -/
theorem not_entails_p7_p15_p13 : ¬ Entails.{u} {.p7, .p15} .p13 := by
  refine not_entails_of_countermodel boolOneEdge ?_ ?_
  · simp only [satisfiesTheory_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, holds_p7, isTrans_iff, holds_p15, isWeaklyConnex_iff]
    decide
  · simp only [holds_p13, isEuclidean_iff]
    decide

/-- **Proposition 7.3(iv)**: symmetry and weak connexity do not
entail Euclideanness ($\mathbf{P4} + \mathbf{P15} \not\models \mathbf{P13}$). -/
theorem not_entails_p4_p15_p13 : ¬ Entails.{u} {.p4, .p15} .p13 := by
  refine not_entails_of_countermodel boolTwoCycle ?_ ?_
  · simp only [satisfiesTheory_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, holds_p4, isSymm_iff, holds_p15, isWeaklyConnex_iff]
    decide
  · simp only [holds_p13, isEuclidean_iff]
    decide

/-- **Proposition 7.3(v)**: reflexivity, transitivity, and weak
connexity do not entail Euclideanness
($\mathbf{P1} + \mathbf{P7} + \mathbf{P15} \not\models \mathbf{P13}$). -/
theorem not_entails_p1_p7_p15_p13 : ¬ Entails.{u} {.p1, .p7, .p15} .p13 := by
  refine not_entails_of_countermodel boolLinearOrder ?_ ?_
  · simp only [satisfiesTheory_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, holds_p1, isRefl_iff, holds_p7, isTrans_iff, holds_p15,
      isWeaklyConnex_iff]
    decide
  · simp only [holds_p13, isEuclidean_iff]
    decide

/-- **Proposition 7.3(vi)**: irreflexivity, transitivity, and
density do not entail negative transitivity
($\mathbf{P2} + \mathbf{P7} + \mathbf{P10} \not\models \mathbf{P9}$), witnessed by the infinite
componentwise strict order `ratProdStrictOrder` on $\mathbb{Q} \times \mathbb{Q}$. -/
theorem not_entails_p2_p7_p10_p9 : ¬ Entails.{u} {.p2, .p7, .p10} .p9 := by
  refine not_entails_of_countermodel ratProdStrictOrder ?_ ?_
  · simp only [satisfiesTheory_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      forall_eq_or_imp, forall_eq, holds_p2, holds_p7, holds_p10]
    exact ⟨isIrrefl_ratProdStrictOrder, isTrans_ratProdStrictOrder, isDense_ratProdStrictOrder⟩
  · simp only [holds_p9]
    exact not_isNegTrans_ratProdStrictOrder

end RelProperty

/-! ### Remarks 6.9 and 7.4: Infinite-domain necessity -/

/-- **Remark 6.9**: $(\mathbb{Q}, <)$ (lifted to any universe `Type u`) is a non-empty binary
relation on an infinite non-empty domain that is simultaneously irreflexive ($\mathbf{P2}$),
serial ($\mathbf{P3}$), transitive ($\mathbf{P7}$), dense ($\mathbf{P10}$), and convergent
($\mathbf{P14}$), showing that all three parts of Proposition 6.8 fail without finiteness. -/
theorem exists_infinite_counterexample_finite_strict :
    ∃ (D : Type u) (_ : Nonempty D) (R : SetRel D D),
      R.Nonempty ∧ R.IsIrrefl ∧ R.IsSerial ∧ R.IsTrans ∧ IsDense R ∧ IsConvergent R := by
  refine ⟨ULift.{u} ℚ, ⟨ULift.up 0⟩, {p : ULift.{u} ℚ × ULift.{u} ℚ | p.1.down < p.2.down},
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨(ULift.up 0, ULift.up 1), show (0 : ℚ) < 1 from zero_lt_one⟩
  · exact ⟨fun x hx ↦ lt_irrefl x.down hx⟩
  · exact fun x ↦ ⟨ULift.up (x.down + 1), show x.down < x.down + 1 from lt_add_one x.down⟩
  · exact ⟨fun x _ z hxy hyz ↦ show x.down < z.down from lt_trans hxy hyz⟩
  · intro x y hxy
    exact ⟨ULift.up ((x.down + y.down) / 2),
      show x.down < (x.down + y.down) / 2 from left_lt_add_div_two.mpr hxy,
      show (x.down + y.down) / 2 < y.down from add_div_two_lt_right.mpr hxy⟩
  · intro _ y z _ _
    exact ⟨ULift.up (max y.down z.down + 1),
      show y.down < max y.down z.down + 1 from lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),
      show z.down < max y.down z.down + 1 from lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩

/-- **Remark 7.4** (finite-domain entailment): on any finite domain $D$, every irreflexive,
transitive, dense relation is empty (`isIrrefl_and_isTrans_and_isDense_iff_eq_empty_of_finite`)
and therefore vacuously negatively transitive
($\mathbf{P2} + \mathbf{P7} + \mathbf{P10} \models_{\mathrm{fin}} \mathbf{P9}$). -/
theorem isNegTrans_of_isIrrefl_of_isTrans_of_isDense_of_finite {D : Type u} [Finite D]
    {R : SetRel D D} (h2 : R.IsIrrefl) (h7 : R.IsTrans) (h10 : IsDense R) :
    IsNegTrans R := by
  have hR : R = ∅ :=
    isIrrefl_and_isTrans_and_isDense_iff_eq_empty_of_finite.mp ⟨h2, h7, h10⟩
  simp [hR]

/-- **Remark 7.4** (necessity of an infinite countermodel): no relation on a finite non-empty
domain can witness $\mathbf{P2} + \mathbf{P7} + \mathbf{P10} \not\models \mathbf{P9}$. -/
theorem RelProperty.not_exists_finite_countermodel_p2_p7_p10_p9 :
    ¬ ∃ (D : Type u) (_ : Finite D) (_ : Nonempty D) (R : SetRel D D),
      SatisfiesTheory R {.p2, .p7, .p10} ∧ ¬ RelProperty.p9.Holds R := by
  rintro ⟨D, _, _, R, hsat, hnot9⟩
  have h2 : R.IsIrrefl := hsat .p2 (by simp)
  have h7 : R.IsTrans := hsat .p7 (by simp)
  have h10 : IsDense R := hsat .p10 (by simp)
  exact hnot9 (isNegTrans_of_isIrrefl_of_isTrans_of_isDense_of_finite h2 h7 h10)

end Papers.arxiv_2609_13317

