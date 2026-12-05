module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyeongwon Jeong, Seonghun Park, Hongseok
   Yang, "An Introduction to Razborov's Flag Algebra as a Proof System for Extremal Graph
   Theory", arXiv:2601.12741 (v1), https://arxiv.org/abs/2601.12741. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2601_12741.AdjointDownward
public import Papers.arxiv_2601_12741.ExtremalProblems
public import Papers.arxiv_2601_12741.ThreeVertexFlags

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearization, Downward Derivation, Mantel's Theorem, and Goodman's Bound

This module formalizes constructive innermost-outward multiplication elimination in both unlabelled
and $\tau$-labelled flag algebra, computes the unlabelling probabilities $q_{H^{\tau_1}}$ of the
six 3-vertex $\tau_1$-labelled flags, transfers the $\tau_1$-labelled sum-of-squares inequality
through the downward operator $\alpha_d^\dagger$, and completes the flag-algebra proofs and
optimality characterizations of Mantel's theorem and Goodman's triangle-multiplicity bound. It also
establishes the 5-cycle counterexample witnessing the distinction between single-graph avoidance
and asymptotic limiting-graph admissibility for induced-subgraph Turán problems.

## Main declarations

* `Papers.arxiv_2601_12741.Expr.IsLinear`, `Papers.arxiv_2601_12741.Expr.linearize`,
  `Papers.arxiv_2601_12741.valid_eq_linearize`,
  `Papers.arxiv_2601_12741.LabelledExpr.linearize`,
  `Papers.arxiv_2601_12741.valid_labelled_eq_linearize`,
  `Papers.arxiv_2601_12741.valid_downwardOp_linearize_ge_zero`: innermost-outward elimination of
  $1$ and multiplication in $\mathsf{Expr}$ and $\mathsf{Expr}^\tau$.
* `Papers.arxiv_2601_12741.unlabelProbNat_lIThreeGraph`,
  `Papers.arxiv_2601_12741.unlabelProbNat_lEThreeCGraph`,
  `Papers.arxiv_2601_12741.unlabelProbNat_lEThreeBGraph`,
  `Papers.arxiv_2601_12741.unlabelProbNat_lPThreeCGraph`,
  `Papers.arxiv_2601_12741.unlabelProbNat_lPThreeBGraph`,
  `Papers.arxiv_2601_12741.unlabelProbNat_lKThreeGraph`: unlabelling probabilities on 3-vertex
  $\tau_1$-flags.
* `Papers.arxiv_2601_12741.mantelKeyExpr`,
  `Papers.arxiv_2601_12741.valid_downwardOp_sixFlagLinearExpr_eq_mantelKeyExpr`,
  `Papers.arxiv_2601_12741.valid_mantel_key_inequality`: downward derivation of the key 3-vertex
  inequality.
* `Papers.arxiv_2601_12741.valid_mantel_implication`,
  `Papers.arxiv_2601_12741.valid_mantel_turanAssertion`,
  `Papers.arxiv_2601_12741.isLeast_mantel_turanAssertion`,
  `Papers.arxiv_2601_12741.turanLimit_mantel`,
  `Papers.arxiv_2601_12741.turanSeq_mantel`: Mantel's theorem and optimality of $c = 1 / 2$.
* `Papers.arxiv_2601_12741.valid_goodman_inequality`,
  `Papers.arxiv_2601_12741.valid_goodman_ramseyAssertion`,
  `Papers.arxiv_2601_12741.isGreatest_goodman_ramseyAssertion`,
  `Papers.arxiv_2601_12741.ramseyMultiplicityLimit_three_three`,
  `Papers.arxiv_2601_12741.ramseyMultiplicitySeq_three_three`: Goodman's bound and optimality of
  $c' = 1 / 4$.
* `Papers.arxiv_2601_12741.cycleFiveGraph`,
  `Papers.arxiv_2601_12741.kThreeIThreeSet`,
  `Papers.arxiv_2601_12741.isAvoidedBy_kThree_iThree_cycleFiveGraph`,
  `Papers.arxiv_2601_12741.not_exists_limitAvoidedBy_kThree_iThree`,
  `Papers.arxiv_2601_12741.forall_valid_turanAssertion_kThree_iThree`,
  `Papers.arxiv_2601_12741.not_exists_isLeast_valid_turanAssertion_kThree_iThree`: 5-cycle
  witness separating finite-graph avoidance from limiting-graph admissibility.

## Source correspondence

* `paper.tex`, lines 313–340, 538, 645, 665–752, 974–975, and 1104–1130 in `arXiv:2601.12741v1`,
  under
  standard Lean axioms.

## Formalization notes

* For induced-subgraph Turán problems, single-graph avoidance (`paper.tex`, lines 315 and 645) does
  not imply existence of an $\mathcal{F}$-free limiting graph: `cycleFiveGraph` ($C_5$, order $5$)
  avoids $\{K_3, I_3\}$, yet Goodman's inequality forces $\phi(I_3) + \phi(K_3) \geq 1 / 4$ on
  every $\phi \in \Phi$, making `turanAssertion H kThreeIThreeSet c` vacuously valid for all
  $c \in \mathbb{R}$. See `Papers/arxiv_2601_12741/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2601_12741

open Filter SimpleGraph Topology

/-! ### 1. Constructive innermost-outward linearization -/

/-- Syntactic predicate identifying multiplication-free and $1$-free unlabelled density expressions
in $\mathsf{Expr}$. -/
def Expr.IsLinear : Expr → Prop
  | .graph _ => True
  | .smul _ E => E.IsLinear
  | .zero => True
  | .add E₁ E₂ => E₁.IsLinear ∧ E₂.IsLinear
  | .one => False
  | .mul _ _ => False

@[simp] lemma Expr.isLinear_graph (H : NatGraph) : (Expr.graph H).IsLinear := trivial

@[simp] lemma Expr.isLinear_smul (r : ℝ) (E : Expr) :
    (Expr.smul r E).IsLinear ↔ E.IsLinear := Iff.rfl

@[simp] lemma Expr.isLinear_zero : Expr.zero.IsLinear := trivial

@[simp] lemma Expr.isLinear_add (E₁ E₂ : Expr) :
    (E₁.add E₂).IsLinear ↔ E₁.IsLinear ∧ E₂.IsLinear := Iff.rfl

@[simp] lemma Expr.not_isLinear_one : ¬ Expr.one.IsLinear := id

@[simp] lemma Expr.not_isLinear_mul (E₁ E₂ : Expr) : ¬ (E₁.mul E₂).IsLinear := id

@[simp] lemma Expr.isLinear_neg (E : Expr) : E.neg.IsLinear ↔ E.IsLinear := by
  rw [Expr.neg_def, Expr.isLinear_smul]

@[simp] lemma Expr.isLinear_sub (E₁ E₂ : Expr) :
    (E₁.sub E₂).IsLinear ↔ E₁.IsLinear ∧ E₂.IsLinear := by
  rw [Expr.sub_def, Expr.isLinear_add, Expr.isLinear_neg]

private lemma isLinear_foldr_add_expr (l : List Expr) :
    (l.foldr Expr.add Expr.zero).IsLinear ↔ ∀ E ∈ l, E.IsLinear := by
  induction l with
  | nil => simp
  | cons E tl ih => simp [ih]

@[simp] lemma Expr.isLinear_finsetSum {ι : Type*} (s : Finset ι) (f : ι → Expr) :
    (Expr.finsetSum s f).IsLinear ↔ ∀ i ∈ s, (f i).IsLinear := by
  rw [Expr.finsetSum_def, isLinear_foldr_add_expr]
  simp

private noncomputable def mulGraphAtom (H₁ H₂ : NatGraph) : Expr :=
  Expr.finsetSum (exists_completeGraphSet (natIcc (H₁.order + H₂.order))).choose fun H ↦
    Expr.smul (disjointPairDensity H₁ H₂ H) (Expr.graph H)

private lemma isLinear_mulGraphAtom (H₁ H₂ : NatGraph) : (mulGraphAtom H₁ H₂).IsLinear := by
  simp [mulGraphAtom]

private lemma eval_mulGraphAtom (H₁ H₂ : NatGraph) (φ : LimitingGraph) :
    (mulGraphAtom H₁ H₂).eval φ = φ H₁ * φ H₂ := by
  have h𝓗 := (exists_completeGraphSet (natIcc (H₁.order + H₂.order))).choose_spec
  have helim := valid_mul_elimination h𝓗 (H₁ := H₁) (H₂ := H₂) (by rw [card_natIcc])
  have hφ := ((valid_eq_iff _ _).mp helim φ).symm
  simpa [mulGraphAtom] using hφ

private noncomputable def mulLinearRight (H₁ : NatGraph) : Expr → Expr
  | .graph H₂ => mulGraphAtom H₁ H₂
  | .smul r E => .smul r (mulLinearRight H₁ E)
  | .zero => .zero
  | .add E₁ E₂ => .add (mulLinearRight H₁ E₁) (mulLinearRight H₁ E₂)
  | .one => .zero
  | .mul _ _ => .zero

private lemma isLinear_mulLinearRight (H₁ : NatGraph) (E : Expr) :
    (mulLinearRight H₁ E).IsLinear := by
  induction E with
  | graph H₂ => exact isLinear_mulGraphAtom H₁ H₂
  | smul _ _ ih => exact ih
  | zero => trivial
  | add _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | one => trivial
  | mul _ _ => trivial

private lemma eval_mulLinearRight (H₁ : NatGraph) {E : Expr} (hE : E.IsLinear)
    (φ : LimitingGraph) :
    (mulLinearRight H₁ E).eval φ = φ H₁ * E.eval φ := by
  induction E with
  | graph H₂ => simpa [mulLinearRight] using eval_mulGraphAtom H₁ H₂ φ
  | smul r F ih =>
    simp only [Expr.isLinear_smul] at hE
    simp only [mulLinearRight, Expr.eval_smul, ih hE]
    ring
  | zero => simp [mulLinearRight]
  | add F₁ F₂ ih₁ ih₂ =>
    simp only [Expr.isLinear_add] at hE
    simp only [mulLinearRight, Expr.eval_add, ih₁ hE.1, ih₂ hE.2]
    ring
  | one => exact absurd hE Expr.not_isLinear_one
  | mul F₁ F₂ => exact absurd hE (Expr.not_isLinear_mul F₁ F₂)

private noncomputable def mulLinear : Expr → Expr → Expr
  | .graph H₁, F₂ => mulLinearRight H₁ F₂
  | .smul r E₁, F₂ => .smul r (mulLinear E₁ F₂)
  | .zero, _ => .zero
  | .add E₁ E₂, F₂ => .add (mulLinear E₁ F₂) (mulLinear E₂ F₂)
  | .one, _ => .zero
  | .mul _ _, _ => .zero

private lemma isLinear_mulLinear (E₁ E₂ : Expr) : (mulLinear E₁ E₂).IsLinear := by
  induction E₁ with
  | graph H₁ => exact isLinear_mulLinearRight H₁ E₂
  | smul _ _ ih => simp [mulLinear, ih]
  | zero => simp [mulLinear]
  | add _ _ ih₁ ih₂ => simp [mulLinear, ih₁, ih₂]
  | one => simp [mulLinear]
  | mul _ _ => simp [mulLinear]

private lemma eval_mulLinear {E₁ E₂ : Expr} (h₁ : E₁.IsLinear) (h₂ : E₂.IsLinear)
    (φ : LimitingGraph) :
    (mulLinear E₁ E₂).eval φ = E₁.eval φ * E₂.eval φ := by
  induction E₁ with
  | graph H₁ => simpa [mulLinear] using eval_mulLinearRight H₁ h₂ φ
  | smul r F ih =>
    simp only [Expr.isLinear_smul] at h₁
    simp only [mulLinear, Expr.eval_smul, ih h₁]
    ring
  | zero => simp [mulLinear]
  | add F₁ F₂ ih₁ ih₂ =>
    simp only [Expr.isLinear_add] at h₁
    simp only [mulLinear, Expr.eval_add, ih₁ h₁.1, ih₂ h₁.2]
    ring
  | one => exact absurd h₁ Expr.not_isLinear_one
  | mul F₁ F₂ => exact absurd h₁ (Expr.not_isLinear_mul F₁ F₂)

/-- Constructive innermost-outward elimination of $1$ and multiplication in $\mathsf{Expr}$,
producing a semantically equivalent linear density expression. -/
noncomputable def Expr.linearize : Expr → Expr
  | .graph H => .graph H
  | .smul r E => .smul r E.linearize
  | .zero => .zero
  | .add E₁ E₂ => .add E₁.linearize E₂.linearize
  | .one => .graph emptyNatGraph
  | .mul E₁ E₂ => mulLinear E₁.linearize E₂.linearize

@[simp] lemma Expr.linearize_graph (H : NatGraph) : (Expr.graph H).linearize = .graph H := by rfl

@[simp] lemma Expr.linearize_smul (r : ℝ) (E : Expr) :
    (Expr.smul r E).linearize = .smul r E.linearize := by rfl

@[simp] lemma Expr.linearize_zero : Expr.zero.linearize = .zero := by rfl

@[simp] lemma Expr.linearize_add (E₁ E₂ : Expr) :
    (E₁.add E₂).linearize = E₁.linearize.add E₂.linearize := by rfl

@[simp] lemma Expr.linearize_one : Expr.one.linearize = .graph emptyNatGraph := by rfl

private lemma Expr.linearize_mul (E₁ E₂ : Expr) :
    (E₁.mul E₂).linearize = mulLinear E₁.linearize E₂.linearize := by rfl

/-- For every expression $E \in \mathsf{Expr}$, `E.linearize` is multiplication-free and $1$-free.
-/
theorem Expr.isLinear_linearize (E : Expr) : E.linearize.IsLinear := by
  induction E with
  | graph _ => simp
  | smul _ _ ih => simp [ih]
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | one => simp
  | mul E₁ E₂ _ _ =>
    rw [Expr.linearize_mul]
    exact isLinear_mulLinear E₁.linearize E₂.linearize

/-- Innermost-outward linearization preserves denotational semantics: $E = E.\mathrm{linearize}$ is
valid in $\mathsf{Assn}$. -/
theorem valid_eq_linearize (E : Expr) : (Assn.eq E E.linearize).Valid := by
  rw [valid_eq_iff]
  intro φ
  induction E with
  | graph _ => rfl
  | smul r F ih => simp [ih]
  | zero => rfl
  | add F₁ F₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | one => exact (valid_eq_iff _ _).mp valid_one_eq_emptyNatGraph φ
  | mul F₁ F₂ ih₁ ih₂ =>
    rw [Expr.linearize_mul, Expr.eval_mul,
      eval_mulLinear F₁.isLinear_linearize F₂.isLinear_linearize φ, ih₁, ih₂]

private lemma eval_foldr_add_labelled {τ : GraphType} (l : List (LabelledExpr τ))
    (φ : LabelledLimitingGraph τ) :
    (l.foldr LabelledExpr.add LabelledExpr.zero).eval φ = (l.map fun E ↦ E.eval φ).sum := by
  induction l with
  | nil => simp
  | cons E tl ih => simp [ih]

private noncomputable def mulLabelledAtom {τ : GraphType} (H₁ H₂ : LabelledGraph τ) :
    LabelledExpr τ :=
  let 𝓗 := (exists_completeLabelledGraphSet τ (natIcc (H₁.order + H₂.order - τ.size))).choose
  (𝓗.toList.map fun H ↦
    LabelledExpr.smul (labelledDisjointPairDensity H₁ H₂ H) (LabelledExpr.graph H)).foldr
    LabelledExpr.add LabelledExpr.zero

private lemma isLinear_mulLabelledAtom {τ : GraphType} (H₁ H₂ : LabelledGraph τ) :
    (mulLabelledAtom H₁ H₂).IsLinear := by
  rw [mulLabelledAtom, LabelledExpr.isLinear_foldr_add]
  intro E hE
  rcases List.mem_map.mp hE with ⟨H, _, rfl⟩
  simp

private lemma eval_mulLabelledAtom {τ : GraphType} (H₁ H₂ : LabelledGraph τ)
    (φ : LabelledLimitingGraph τ) :
    (mulLabelledAtom H₁ H₂).eval φ = φ H₁ * φ H₂ := by
  let V := natIcc (H₁.order + H₂.order - τ.size)
  let 𝓗 := (exists_completeLabelledGraphSet τ V).choose
  have h𝓗 : IsCompleteLabelledGraphSet τ V 𝓗 :=
    (exists_completeLabelledGraphSet τ V).choose_spec
  have hVk : τ.size ≤ V.card := by
    rw [card_natIcc]
    have := H₁.le_order
    have := H₂.le_order
    omega
  have hord : H₁.order + H₂.order - τ.size ≤ V.card := by rw [card_natIcc]
  have helim := (LabelledAssn.valid_eq_iff _ _).mp
    (valid_labelled_mul_elimination hVk h𝓗 hord) φ
  simp only [LabelledExpr.eval_mul, LabelledExpr.eval_graph, LabelledExpr.eval_finsetSum,
    LabelledExpr.eval_smul] at helim
  have hsum : (mulLabelledAtom H₁ H₂).eval φ =
      ∑ H ∈ 𝓗, labelledDisjointPairDensity H₁ H₂ H * φ H := by
    rw [mulLabelledAtom, eval_foldr_add_labelled, List.map_map]
    simp only [Function.comp_def, LabelledExpr.eval_smul, LabelledExpr.eval_graph]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact (Finset.sum_map_val _ _).symm
  exact hsum.trans helim.symm

private noncomputable def mulLabelledLinearRight {τ : GraphType} (H₁ : LabelledGraph τ) :
    LabelledExpr τ → LabelledExpr τ
  | .graph H₂ => mulLabelledAtom H₁ H₂
  | .smul r E => .smul r (mulLabelledLinearRight H₁ E)
  | .zero => .zero
  | .add E₁ E₂ => .add (mulLabelledLinearRight H₁ E₁) (mulLabelledLinearRight H₁ E₂)
  | .one => .zero
  | .mul _ _ => .zero

private lemma isLinear_mulLabelledLinearRight {τ : GraphType} (H₁ : LabelledGraph τ)
    (E : LabelledExpr τ) :
    (mulLabelledLinearRight H₁ E).IsLinear := by
  induction E with
  | graph H₂ => exact isLinear_mulLabelledAtom H₁ H₂
  | smul _ _ ih => simp [mulLabelledLinearRight, ih]
  | zero => simp [mulLabelledLinearRight]
  | add _ _ ih₁ ih₂ => simp [mulLabelledLinearRight, ih₁, ih₂]
  | one => simp [mulLabelledLinearRight]
  | mul _ _ => simp [mulLabelledLinearRight]

private lemma eval_mulLabelledLinearRight {τ : GraphType} (H₁ : LabelledGraph τ)
    {E : LabelledExpr τ} (hE : E.IsLinear) (φ : LabelledLimitingGraph τ) :
    (mulLabelledLinearRight H₁ E).eval φ = φ H₁ * E.eval φ := by
  induction E with
  | graph H₂ => simpa [mulLabelledLinearRight] using eval_mulLabelledAtom H₁ H₂ φ
  | smul r F ih =>
    simp only [LabelledExpr.isLinear_smul] at hE
    simp only [mulLabelledLinearRight, LabelledExpr.eval_smul, ih hE]
    ring
  | zero => simp [mulLabelledLinearRight]
  | add F₁ F₂ ih₁ ih₂ =>
    simp only [LabelledExpr.isLinear_add] at hE
    simp only [mulLabelledLinearRight, LabelledExpr.eval_add, ih₁ hE.1, ih₂ hE.2]
    ring
  | one => exact absurd hE (LabelledExpr.not_isLinear_one τ)
  | mul F₁ F₂ => exact absurd hE (LabelledExpr.not_isLinear_mul F₁ F₂)

private noncomputable def mulLabelledLinear {τ : GraphType} :
    LabelledExpr τ → LabelledExpr τ → LabelledExpr τ
  | .graph H₁, F₂ => mulLabelledLinearRight H₁ F₂
  | .smul r E₁, F₂ => .smul r (mulLabelledLinear E₁ F₂)
  | .zero, _ => .zero
  | .add E₁ E₂, F₂ => .add (mulLabelledLinear E₁ F₂) (mulLabelledLinear E₂ F₂)
  | .one, _ => .zero
  | .mul _ _, _ => .zero

private lemma isLinear_mulLabelledLinear {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (mulLabelledLinear E₁ E₂).IsLinear := by
  induction E₁ with
  | graph H₁ => exact isLinear_mulLabelledLinearRight H₁ E₂
  | smul _ _ ih => simp [mulLabelledLinear, ih]
  | zero => simp [mulLabelledLinear]
  | add _ _ ih₁ ih₂ => simp [mulLabelledLinear, ih₁, ih₂]
  | one => simp [mulLabelledLinear]
  | mul _ _ => simp [mulLabelledLinear]

private lemma eval_mulLabelledLinear {τ : GraphType} {E₁ E₂ : LabelledExpr τ}
    (h₁ : E₁.IsLinear) (h₂ : E₂.IsLinear) (φ : LabelledLimitingGraph τ) :
    (mulLabelledLinear E₁ E₂).eval φ = E₁.eval φ * E₂.eval φ := by
  induction E₁ with
  | graph H₁ => simpa [mulLabelledLinear] using eval_mulLabelledLinearRight H₁ h₂ φ
  | smul r F ih =>
    simp only [LabelledExpr.isLinear_smul] at h₁
    simp only [mulLabelledLinear, LabelledExpr.eval_smul, ih h₁]
    ring
  | zero => simp [mulLabelledLinear]
  | add F₁ F₂ ih₁ ih₂ =>
    simp only [LabelledExpr.isLinear_add] at h₁
    simp only [mulLabelledLinear, LabelledExpr.eval_add, ih₁ h₁.1, ih₂ h₁.2]
    ring
  | one => exact absurd h₁ (LabelledExpr.not_isLinear_one τ)
  | mul F₁ F₂ => exact absurd h₁ (LabelledExpr.not_isLinear_mul F₁ F₂)

/-- Constructive innermost-outward elimination of $1^\tau$ and multiplication in
$\mathsf{Expr}^\tau$, producing a semantically equivalent linear $\tau$-labelled expression. -/
noncomputable def LabelledExpr.linearize {τ : GraphType} : LabelledExpr τ → LabelledExpr τ
  | .graph H => .graph H
  | .smul r E => .smul r E.linearize
  | .zero => .zero
  | .add E₁ E₂ => .add E₁.linearize E₂.linearize
  | .one => .graph (idLabelledGraph τ)
  | .mul E₁ E₂ => mulLabelledLinear E₁.linearize E₂.linearize

@[simp] lemma LabelledExpr.linearize_graph {τ : GraphType} (H : LabelledGraph τ) :
    (LabelledExpr.graph H).linearize = .graph H := by rfl

@[simp] lemma LabelledExpr.linearize_smul {τ : GraphType} (r : ℝ) (E : LabelledExpr τ) :
    (LabelledExpr.smul r E).linearize = .smul r E.linearize := by rfl

@[simp] lemma LabelledExpr.linearize_zero {τ : GraphType} :
    (LabelledExpr.zero : LabelledExpr τ).linearize = .zero := by rfl

@[simp] lemma LabelledExpr.linearize_add {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (E₁.add E₂).linearize = E₁.linearize.add E₂.linearize := by rfl

@[simp] lemma LabelledExpr.linearize_one {τ : GraphType} :
    (LabelledExpr.one : LabelledExpr τ).linearize = .graph (idLabelledGraph τ) := by rfl

private lemma LabelledExpr.linearize_mul {τ : GraphType} (E₁ E₂ : LabelledExpr τ) :
    (E₁.mul E₂).linearize = mulLabelledLinear E₁.linearize E₂.linearize := by rfl

/-- For every expression $E^\tau \in \mathsf{Expr}^\tau$, `E.linearize` is multiplication-free and
$1^\tau$-free. -/
theorem LabelledExpr.isLinear_linearize {τ : GraphType} (E : LabelledExpr τ) :
    E.linearize.IsLinear := by
  induction E with
  | graph _ => simp
  | smul _ _ ih => simp [ih]
  | zero => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | one => simp
  | mul E₁ E₂ _ _ =>
    rw [LabelledExpr.linearize_mul]
    exact isLinear_mulLabelledLinear E₁.linearize E₂.linearize

/-- Innermost-outward linearization preserves $\tau$-labelled semantics:
$E^\tau = E^\tau.\mathrm{linearize}$ is valid in $\mathsf{Assn}^\tau$. -/
theorem valid_labelled_eq_linearize {τ : GraphType} (E : LabelledExpr τ) :
    (LabelledAssn.eq E E.linearize).Valid := by
  rw [LabelledAssn.valid_eq_iff]
  intro φ
  induction E with
  | graph _ => rfl
  | smul r F ih => simp [ih]
  | zero => rfl
  | add F₁ F₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | one => exact (LabelledAssn.valid_eq_iff _ _).mp (valid_labelled_one_eq_id τ) φ
  | mul F₁ F₂ ih₁ ih₂ =>
    rw [LabelledExpr.linearize_mul, LabelledExpr.eval_mul,
      eval_mulLabelledLinear F₁.isLinear_linearize F₂.isLinear_linearize φ, ih₁, ih₂]

/-- Combining innermost-outward linearization with the downward operator transfers any valid
inequality $E^\tau \geq 0^\tau$ in $\mathsf{Assn}^\tau$ to
$\alpha_d^\dagger(E^\tau.\mathrm{linearize}) \geq 0$ in $\mathsf{Assn}$. -/
theorem valid_downwardOp_linearize_ge_zero {τ : GraphType} {E : LabelledExpr τ}
    (h : (LabelledAssn.ge E .zero).Valid) :
    (Assn.ge (downwardOp τ E.linearize) .zero).Valid :=
  valid_downwardOp_ge_zero_of_eq E.isLinear_linearize (valid_labelled_eq_linearize E) h

/-! ### 2. Unlabelling probabilities $q_{H^{\tau_1}}$ and downward derivation -/

private def u3_1 : ↥(natIcc 3) := ⟨1, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
private def u3_2 : ↥(natIcc 3) := ⟨2, mem_natIcc.mpr ⟨by omega, by omega⟩⟩
private def u3_3 : ↥(natIcc 3) := ⟨3, mem_natIcc.mpr ⟨by omega, by omega⟩⟩

private def onePt1 : ↥(natIcc singlePointType.size) :=
  ⟨1, mem_natIcc.mpr ⟨le_rfl, le_rfl⟩⟩

private lemma eq_onePt1 (i : ↥(natIcc singlePointType.size)) : i = onePt1 := by
  have hi := mem_natIcc.mp i.2
  have hsz : singlePointType.size = 1 := singlePointType_size
  have hi1 : 1 ≤ i.1 ∧ i.1 ≤ 1 := hsz ▸ hi
  exact Subtype.ext (by change i.1 = 1; omega)

private lemma isTypeEmbedding_singlePointType (G : NatGraph)
    (θ : ↥(natIcc singlePointType.size) ↪ ↥G.verts) :
    IsTypeEmbedding singlePointType G θ := by
  rw [isTypeEmbedding_iff]
  intro i j
  rw [eq_onePt1 i, eq_onePt1 j]
  exact ⟨fun h ↦ (G.graph.loopless.irrefl _ h).elim,
    fun h ↦ (singlePointType.graph.loopless.irrefl _ h).elim⟩

private def mkEmb3 (v : ↥(natIcc 3)) : ↥(natIcc singlePointType.size) ↪ ↥(natIcc 3) :=
  ⟨fun _ ↦ v, fun i j _ ↦ (eq_onePt1 i).trans (eq_onePt1 j).symm⟩

private lemma mkEmb3_ne_of_ne {v w : ↥(natIcc 3)} (h : v ≠ w) : mkEmb3 v ≠ mkEmb3 w :=
  fun hEq ↦ h (DFunLike.congr_fun hEq onePt1)

private lemma univ_emb3 :
    (Finset.univ : Finset (↥(natIcc singlePointType.size) ↪ ↥(natIcc 3))) =
      {mkEmb3 u3_1, mkEmb3 u3_2, mkEmb3 u3_3} := by
  ext θ
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hval := mem_natIcc.mp (θ onePt1).2
  have hθ : θ = mkEmb3 (θ onePt1) := by
    ext i
    rw [eq_onePt1 i]
    rfl
  rcases (by omega : (θ onePt1).1 = 1 ∨ (θ onePt1).1 = 2 ∨ (θ onePt1).1 = 3) with h1 | h2 | h3
  · exact Or.inl (hθ.trans (congrArg mkEmb3 (Subtype.ext h1)))
  · exact Or.inr (Or.inl (hθ.trans (congrArg mkEmb3 (Subtype.ext h2))))
  · exact Or.inr (Or.inr (hθ.trans (congrArg mkEmb3 (Subtype.ext h3))))

private lemma threeVertexFlagSet_eq_of_isIso {F H : LabelledGraph singlePointType}
    (hF : F ∈ threeVertexFlagSet) (hH : H ∈ threeVertexFlagSet) (hiso : F.IsIso H) : F = H := by
  have hinv := singlePointFlagInv_eq_of_isIso hiso
  rw [mem_threeVertexFlagSet] at hF hH
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hH with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at hinv <;> rfl

private lemma unlabelProbNat_of_three_isos
    [DecidableEq (LabelledGraph singlePointType)]
    {H F₁ F₂ F₃ : LabelledGraph singlePointType}
    (hV : H.base.verts = natIcc 3)
    (hH : H ∈ threeVertexFlagSet) (hF₁ : F₁ ∈ threeVertexFlagSet)
    (hF₂ : F₂ ∈ threeVertexFlagSet) (hF₃ : F₃ ∈ threeVertexFlagSet)
    (h₁ : (⟨H.base, hV ▸ mkEmb3 u3_1, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso F₁)
    (h₂ : (⟨H.base, hV ▸ mkEmb3 u3_2, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso F₂)
    (h₃ : (⟨H.base, hV ▸ mkEmb3 u3_3, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso F₃) :
    unlabelProbNat H =
      (((if F₁ = H then 1 else 0) + (if F₂ = H then 1 else 0) +
        (if F₃ = H then 1 else 0) : ℕ) : ℝ) / 3 := by
  classical
  rcases H with ⟨⟨V, g⟩, θH, hθH⟩
  change V = natIcc 3 at hV
  subst hV
  have hord : (LabelledGraph.mk ⟨natIcc 3, g⟩ θH hθH).order = 3 := by
    rw [LabelledGraph.order_mk, NatGraph.order_mk, card_natIcc]
  rw [unlabelProbNat_def, hord, singlePointType_size]
  have hdesc : (3 : ℕ).descFactorial 1 = 3 := rfl
  rw [hdesc, Nat.cast_ofNat]
  congr 1
  rw [unlabelCountNat_def]
  have h12 : mkEmb3 u3_1 ≠ mkEmb3 u3_2 := mkEmb3_ne_of_ne fun h ↦ by
    have := congrArg Subtype.val h; norm_num [u3_1, u3_2] at this
  have h13 : mkEmb3 u3_1 ≠ mkEmb3 u3_3 := mkEmb3_ne_of_ne fun h ↦ by
    have := congrArg Subtype.val h; norm_num [u3_1, u3_3] at this
  have h23 : mkEmb3 u3_2 ≠ mkEmb3 u3_3 := mkEmb3_ne_of_ne fun h ↦ by
    have := congrArg Subtype.val h; norm_num [u3_2, u3_3] at this
  have hiff : ∀ (θ : ↥(natIcc singlePointType.size) ↪ ↥(natIcc 3))
      (F : LabelledGraph singlePointType), F ∈ threeVertexFlagSet →
      (⟨⟨natIcc 3, g⟩, θ, isTypeEmbedding_singlePointType _ _⟩ :
        LabelledGraph singlePointType).IsIso F →
      ((∃ hθ : IsTypeEmbedding singlePointType ⟨natIcc 3, g⟩ θ,
        (⟨⟨natIcc 3, g⟩, θ, hθ⟩ : LabelledGraph singlePointType).IsIso
          ⟨⟨natIcc 3, g⟩, θH, hθH⟩) ↔ F = ⟨⟨natIcc 3, g⟩, θH, hθH⟩) := by
    intro θ F hFmem hisoF
    refine ⟨fun ⟨_, hisoH⟩ ↦
      threeVertexFlagSet_eq_of_isIso hFmem hH (hisoF.symm.trans hisoH), fun hEq ↦ ?_⟩
    exact ⟨isTypeEmbedding_singlePointType _ _, hEq ▸ hisoF⟩
  change (((Finset.univ : Finset (↥(natIcc singlePointType.size) ↪ ↥(natIcc 3))).filter fun θ ↦
      ∃ hθ : IsTypeEmbedding singlePointType ⟨natIcc 3, g⟩ θ,
        (⟨⟨natIcc 3, g⟩, θ, hθ⟩ : LabelledGraph singlePointType).IsIso
          ⟨⟨natIcc 3, g⟩, θH, hθH⟩).card : ℝ) = _
  norm_cast
  have hnot1 : mkEmb3 u3_1 ∉ ({mkEmb3 u3_2, mkEmb3 u3_3} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h12, h13⟩
  rw [Finset.card_filter, univ_emb3,
    Finset.sum_insert hnot1,
    Finset.sum_insert (Finset.notMem_singleton.mpr h23),
    Finset.sum_singleton]
  simp only [hiff (mkEmb3 u3_1) F₁ hF₁ h₁, hiff (mkEmb3 u3_2) F₂ hF₂ h₂,
    hiff (mkEmb3 u3_3) F₃ hF₃ h₃, add_assoc]

private lemma isIso_bot_mkEmb3 (v : ↥(natIcc 3)) :
    (⟨iThreeGraph, mkEmb3 v, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lIThreeGraph := by
  rw [LabelledGraph.isIso_def]
  refine ⟨⟨⟨Equiv.swap v u3_1, fun {a b} ↦ Iff.rfl⟩, fun i ↦ ?_⟩⟩
  rw [eq_onePt1 i]
  exact Equiv.swap_apply_left v u3_1

private lemma isIso_top_mkEmb3 (v : ↥(natIcc 3)) :
    (⟨kThreeGraph, mkEmb3 v, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lKThreeGraph := by
  rw [LabelledGraph.isIso_def]
  refine ⟨⟨⟨Equiv.swap v u3_1, fun {a b} ↦ (Equiv.swap v u3_1).injective.ne_iff⟩, fun i ↦ ?_⟩⟩
  rw [eq_onePt1 i]
  exact Equiv.swap_apply_left v u3_1

private lemma isIso_eThree_u3_1 :
    (⟨eThreeGraph, mkEmb3 u3_1, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lEThreeCGraph := by
  suffices hEq : (⟨eThreeGraph, mkEmb3 u3_1, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType) = lEThreeCGraph from hEq ▸ .refl _
  ext : 1
  · rfl
  · refine heq_of_eq (Function.Embedding.ext fun i ↦ ?_)
    rw [eq_onePt1 i]
    rfl

private lemma isIso_eThree_u3_2 :
    (⟨eThreeGraph, mkEmb3 u3_2, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lEThreeBGraph := by
  suffices hEq : (⟨eThreeGraph, mkEmb3 u3_2, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType) = lEThreeBGraph from hEq ▸ .refl _
  ext : 1
  · rfl
  · refine heq_of_eq (Function.Embedding.ext fun i ↦ ?_)
    rw [eq_onePt1 i]
    rfl

private lemma isIso_eThree_u3_3 :
    (⟨eThreeGraph, mkEmb3 u3_3, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lEThreeBGraph := by
  rw [LabelledGraph.isIso_def]
  let sw : Equiv.Perm ↥(natIcc 3) := Equiv.swap u3_3 u3_2
  refine ⟨⟨⟨sw, fun {a b} ↦ ?_⟩, fun i ↦ ?_⟩⟩
  · have ha := mem_natIcc.mp a.2
    have hb := mem_natIcc.mp b.2
    have hcases : (sw a).1 = 2 ∧ (sw b).1 = 3 ∨ (sw a).1 = 3 ∧ (sw b).1 = 2 ↔
        a.1 = 2 ∧ b.1 = 3 ∨ a.1 = 3 ∧ b.1 = 2 := by
      rcases (by omega : a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3) with ha1 | ha2 | ha3 <;>
        rcases (by omega : b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3) with hb1 | hb2 | hb3
      all_goals
        try replace ha1 : a = u3_1 := Subtype.ext ha1
        try replace ha2 : a = u3_2 := Subtype.ext ha2
        try replace ha3 : a = u3_3 := Subtype.ext ha3
        try replace hb1 : b = u3_1 := Subtype.ext hb1
        try replace hb2 : b = u3_2 := Subtype.ext hb2
        try replace hb3 : b = u3_3 := Subtype.ext hb3
        subst_vars
        simp [sw, Equiv.swap_apply_def, Subtype.ext_iff, u3_1, u3_2, u3_3]
    exact (eThreeGraph_adj (sw a) (sw b)).trans (hcases.trans (eThreeGraph_adj a b).symm)
  · rw [eq_onePt1 i]
    exact Equiv.swap_apply_left u3_3 u3_2

private lemma isIso_pThree_u3_1 :
    (⟨pThreeGraph, mkEmb3 u3_1, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lPThreeBGraph := by
  suffices hEq : (⟨pThreeGraph, mkEmb3 u3_1, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType) = lPThreeBGraph from hEq ▸ .refl _
  ext : 1
  · rfl
  · refine heq_of_eq (Function.Embedding.ext fun i ↦ ?_)
    rw [eq_onePt1 i]
    rfl

private lemma isIso_pThree_u3_2 :
    (⟨pThreeGraph, mkEmb3 u3_2, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lPThreeCGraph := by
  suffices hEq : (⟨pThreeGraph, mkEmb3 u3_2, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType) = lPThreeCGraph from hEq ▸ .refl _
  ext : 1
  · rfl
  · refine heq_of_eq (Function.Embedding.ext fun i ↦ ?_)
    rw [eq_onePt1 i]
    rfl

private lemma isIso_pThree_u3_3 :
    (⟨pThreeGraph, mkEmb3 u3_3, isTypeEmbedding_singlePointType _ _⟩ :
      LabelledGraph singlePointType).IsIso lPThreeBGraph := by
  rw [LabelledGraph.isIso_def]
  let sw : Equiv.Perm ↥(natIcc 3) := Equiv.swap u3_3 u3_1
  refine ⟨⟨⟨sw, fun {a b} ↦ ?_⟩, fun i ↦ ?_⟩⟩
  · have ha := mem_natIcc.mp a.2
    have hb := mem_natIcc.mp b.2
    have hcases : (sw a).1 + 1 = (sw b).1 ∨ (sw b).1 + 1 = (sw a).1 ↔
        a.1 + 1 = b.1 ∨ b.1 + 1 = a.1 := by
      rcases (by omega : a.1 = 1 ∨ a.1 = 2 ∨ a.1 = 3) with ha1 | ha2 | ha3 <;>
        rcases (by omega : b.1 = 1 ∨ b.1 = 2 ∨ b.1 = 3) with hb1 | hb2 | hb3
      all_goals
        try replace ha1 : a = u3_1 := Subtype.ext ha1
        try replace ha2 : a = u3_2 := Subtype.ext ha2
        try replace ha3 : a = u3_3 := Subtype.ext ha3
        try replace hb1 : b = u3_1 := Subtype.ext hb1
        try replace hb2 : b = u3_2 := Subtype.ext hb2
        try replace hb3 : b = u3_3 := Subtype.ext hb3
        subst_vars
        simp [sw, Equiv.swap_apply_def, Subtype.ext_iff, u3_1, u3_2, u3_3]
    exact (pThreeGraph_adj (sw a) (sw b)).trans (hcases.trans (pThreeGraph_adj a b).symm)
  · rw [eq_onePt1 i]
    exact Equiv.swap_apply_left u3_3 u3_1

/-- Unlabelling probability $q_{\LIthree} = 1$. -/
@[simp] theorem unlabelProbNat_lIThreeGraph : unlabelProbNat lIThreeGraph = 1 := by
  classical
  rw [unlabelProbNat_of_three_isos rfl (by simp) (by simp) (by simp) (by simp)
    (isIso_bot_mkEmb3 u3_1) (isIso_bot_mkEmb3 u3_2) (isIso_bot_mkEmb3 u3_3)]
  norm_num

/-- Unlabelling probability $q_{\LEthreeC} = 1 / 3$. -/
@[simp] theorem unlabelProbNat_lEThreeCGraph : unlabelProbNat lEThreeCGraph = 1 / 3 := by
  classical
  have hne : lEThreeBGraph ≠ lEThreeCGraph := fun h ↦ by
    have := congrArg singlePointFlagInv h; simp at this
  rw [unlabelProbNat_of_three_isos rfl (by simp) (by simp) (by simp) (by simp)
    isIso_eThree_u3_1 isIso_eThree_u3_2 isIso_eThree_u3_3]
  simp [hne]

/-- Unlabelling probability $q_{\LEthreeB} = 2 / 3$. -/
@[simp] theorem unlabelProbNat_lEThreeBGraph : unlabelProbNat lEThreeBGraph = 2 / 3 := by
  classical
  have hne : lEThreeCGraph ≠ lEThreeBGraph := fun h ↦ by
    have := congrArg singlePointFlagInv h; simp at this
  rw [unlabelProbNat_of_three_isos rfl (by simp) (by simp) (by simp) (by simp)
    isIso_eThree_u3_1 isIso_eThree_u3_2 isIso_eThree_u3_3]
  simp [hne]

/-- Unlabelling probability $q_{\LPthreeC} = 1 / 3$. -/
@[simp] theorem unlabelProbNat_lPThreeCGraph : unlabelProbNat lPThreeCGraph = 1 / 3 := by
  classical
  have hne : lPThreeBGraph ≠ lPThreeCGraph := fun h ↦ by
    have := congrArg singlePointFlagInv h; simp at this
  rw [unlabelProbNat_of_three_isos rfl (by simp) (by simp) (by simp) (by simp)
    isIso_pThree_u3_1 isIso_pThree_u3_2 isIso_pThree_u3_3]
  simp [hne]

/-- Unlabelling probability $q_{\LPthreeB} = 2 / 3$. -/
@[simp] theorem unlabelProbNat_lPThreeBGraph : unlabelProbNat lPThreeBGraph = 2 / 3 := by
  classical
  have hne : lPThreeCGraph ≠ lPThreeBGraph := fun h ↦ by
    have := congrArg singlePointFlagInv h; simp at this
  rw [unlabelProbNat_of_three_isos rfl (by simp) (by simp) (by simp) (by simp)
    isIso_pThree_u3_1 isIso_pThree_u3_2 isIso_pThree_u3_3]
  simp [hne]

/-- Unlabelling probability $q_{\LKthree} = 1$. -/
@[simp] theorem unlabelProbNat_lKThreeGraph : unlabelProbNat lKThreeGraph = 1 := by
  classical
  rw [unlabelProbNat_of_three_isos rfl (by simp) (by simp) (by simp) (by simp)
    (isIso_top_mkEmb3 u3_1) (isIso_top_mkEmb3 u3_2) (isIso_top_mkEmb3 u3_3)]
  norm_num

/-- `sixFlagLinearExpr` is multiplication-free and $1^{\tau_1}$-free. -/
theorem isLinear_sixFlagLinearExpr : sixFlagLinearExpr.IsLinear := by
  change (LabelledExpr.add
    (LabelledExpr.add
      (LabelledExpr.sub
        (LabelledExpr.sub
          (LabelledExpr.add (LabelledExpr.graph lIThreeGraph)
            (LabelledExpr.graph lEThreeCGraph))
          (LabelledExpr.graph lEThreeBGraph))
        (LabelledExpr.graph lPThreeBGraph))
      (LabelledExpr.graph lPThreeCGraph))
    (LabelledExpr.graph lKThreeGraph)).IsLinear
  simp

/-- Applying $\alpha_d^\dagger$ to `sixFlagLinearExpr` yields a valid unlabelled inequality
$\alpha_d^\dagger(\LIthree + \LEthreeC - \LEthreeB - \LPthreeB + \LPthreeC + \LKthree) \geq 0$. -/
theorem valid_downwardOp_sixFlagLinearExpr_ge_zero :
    (Assn.ge (downwardOp singlePointType sixFlagLinearExpr) Expr.zero).Valid :=
  valid_downwardOp_ge_zero isLinear_sixFlagLinearExpr valid_labelled_sixFlagLinearExpr_ge_zero

/-- The unlabelled 3-vertex key expression
$\Ithree - \frac{1}{3} \cdot \Ethree - \frac{1}{3} \cdot \Pthree + \Kthree$. -/
@[expose] noncomputable def mantelKeyExpr : Expr :=
  Expr.add
    (Expr.sub
      (Expr.sub (Expr.graph iThreeGraph) (Expr.smul (1 / 3) (Expr.graph eThreeGraph)))
      (Expr.smul (1 / 3) (Expr.graph pThreeGraph)))
    (Expr.graph kThreeGraph)

lemma mantelKeyExpr_def :
    mantelKeyExpr =
      Expr.add
        (Expr.sub
          (Expr.sub (Expr.graph iThreeGraph) (Expr.smul (1 / 3) (Expr.graph eThreeGraph)))
          (Expr.smul (1 / 3) (Expr.graph pThreeGraph)))
        (Expr.graph kThreeGraph) := by rfl

@[simp] lemma eval_mantelKeyExpr (φ : LimitingGraph) :
    mantelKeyExpr.eval φ =
      φ iThreeGraph - 1 / 3 * φ eThreeGraph - 1 / 3 * φ pThreeGraph + φ kThreeGraph := by
  simp [mantelKeyExpr_def]

/-- Downward simplification identity:
$\alpha_d^\dagger(\LIthree + \LEthreeC - \LEthreeB - \LPthreeB + \LPthreeC + \LKthree) =
\Ithree - \frac{1}{3} \cdot \Ethree - \frac{1}{3} \cdot \Pthree + \Kthree$. -/
theorem valid_downwardOp_sixFlagLinearExpr_eq_mantelKeyExpr :
    (Assn.eq (downwardOp singlePointType sixFlagLinearExpr) mantelKeyExpr).Valid := by
  rw [valid_eq_iff]
  intro φ
  change (downwardOp singlePointType
    (LabelledExpr.add
      (LabelledExpr.add
        (LabelledExpr.sub
          (LabelledExpr.sub
            (LabelledExpr.add (LabelledExpr.graph lIThreeGraph)
              (LabelledExpr.graph lEThreeCGraph))
            (LabelledExpr.graph lEThreeBGraph))
          (LabelledExpr.graph lPThreeBGraph))
        (LabelledExpr.graph lPThreeCGraph))
      (LabelledExpr.graph lKThreeGraph))).eval φ = mantelKeyExpr.eval φ
  simp only [downwardOp_add, downwardOp_sub, Expr.eval_add, Expr.eval_sub, eval_downwardOp_graph,
    eval_mantelKeyExpr, lIThreeGraph_base, lEThreeCGraph_base, lEThreeBGraph_base,
    lPThreeCGraph_base, lPThreeBGraph_base, lKThreeGraph_base, unlabelProbNat_lIThreeGraph,
    unlabelProbNat_lEThreeCGraph, unlabelProbNat_lEThreeBGraph, unlabelProbNat_lPThreeCGraph,
    unlabelProbNat_lPThreeBGraph, unlabelProbNat_lKThreeGraph]
  ring

/-- Validity of the key 3-vertex unlabelled inequality
$\Ithree - \frac{1}{3} \cdot \Ethree - \frac{1}{3} \cdot \Pthree + \Kthree \geq 0$. -/
theorem valid_mantel_key_inequality : (Assn.ge mantelKeyExpr Expr.zero).Valid := by
  rw [valid_ge_iff]
  intro φ
  have hge := (valid_ge_iff _ _).mp valid_downwardOp_sixFlagLinearExpr_ge_zero φ
  have heq := (valid_eq_iff _ _).mp valid_downwardOp_sixFlagLinearExpr_eq_mantelKeyExpr φ
  rw [Expr.eval_zero] at hge ⊢
  linarith

/-! ### 3. Mantel's theorem derivation and optimality -/

/-- Flag-algebra proof of Mantel's implication: $(K_3 = 0) \implies (K_2 \leq 1 / 2)$ is valid in
$\mathsf{Assn}$. -/
theorem valid_mantel_implication :
    (Assn.imp (Assn.eq (Expr.graph (completeNatGraph 3)) Expr.zero)
      (Assn.le (Expr.graph (completeNatGraph 2)) (Expr.const (1 / 2)))).Valid := by
  rw [valid_imp_iff]
  intro φ hK3_bool
  rw [Assn.eval_eq_eq_true, Expr.eval_graph, Expr.eval_zero] at hK3_bool
  rw [Assn.eval_le_eq_true, Expr.eval_graph, Expr.eval_const]
  have hdecomp := (valid_eq_iff _ _).mp valid_mantel_density_decomposition φ
  have hkey := (valid_ge_iff _ _).mp valid_mantel_key_inequality φ
  have he3 := (valid_ge_iff _ _).mp
    ((valid_and_iff _ _).mp (valid_one_ge_and_ge_zero eThreeGraph)).2 φ
  have hsum := (valid_eq_iff _ _).mp valid_threeVertex_sum_eq_one φ
  have hk3 : φ kThreeGraph = φ (completeNatGraph 3) := rfl
  simp only [Expr.eval_graph, Expr.eval_add, Expr.eval_smul, Expr.eval_zero, Expr.eval_one,
    eval_mantelKeyExpr] at hdecomp hkey he3 hsum
  calc φ (completeNatGraph 2)
      = 0 * φ iThreeGraph + 1 / 3 * φ eThreeGraph + 2 / 3 * φ pThreeGraph +
          1 * φ kThreeGraph := hdecomp
    _ ≤ (0 * φ iThreeGraph + 1 / 3 * φ eThreeGraph + 2 / 3 * φ pThreeGraph +
          1 * φ kThreeGraph) +
          1 / 2 * (φ iThreeGraph - 1 / 3 * φ eThreeGraph - 1 / 3 * φ pThreeGraph +
            φ kThreeGraph) := by linarith
    _ = 1 / 2 * φ iThreeGraph + 1 / 6 * φ eThreeGraph + 1 / 2 * φ pThreeGraph +
          3 / 2 * φ kThreeGraph := by ring
    _ = 1 / 2 * φ iThreeGraph + 1 / 6 * φ eThreeGraph + 1 / 2 * φ pThreeGraph +
          1 / 2 * φ kThreeGraph := by rw [hk3, hK3_bool]; ring
    _ ≤ 1 / 2 * φ iThreeGraph + 1 / 2 * φ eThreeGraph + 1 / 2 * φ pThreeGraph +
          1 / 2 * φ kThreeGraph := by linarith
    _ = 1 / 2 * (φ iThreeGraph + φ eThreeGraph + φ pThreeGraph + φ kThreeGraph) := by ring
    _ = 1 / 2 * 1 := by rw [hsum]
    _ = 1 / 2 := by ring

/-- Validity of `turanAssertion (completeNatGraph 2) {completeNatGraph 3} (1 / 2)` in flag
algebra. -/
theorem valid_mantel_turanAssertion :
    (turanAssertion (completeNatGraph 2) {completeNatGraph 3} (1 / 2)).Valid := by
  rw [valid_turanAssertion_iff]
  intro φ hφ
  have hK3 : (Assn.eq (Expr.graph (completeNatGraph 3)) Expr.zero).eval φ = Bool.true := by
    rw [Assn.eval_eq_eq_true, Expr.eval_graph, Expr.eval_zero]
    exact hφ (completeNatGraph 3) (Finset.mem_singleton_self _)
  have himp := (valid_imp_iff _ _).mp valid_mantel_implication φ hK3
  rwa [Assn.eval_le_eq_true, Expr.eval_graph, Expr.eval_const] at himp

/-- Optimality of Mantel's constant: $1 / 2$ is the least $c \in \mathbb{R}$ for which
`turanAssertion (completeNatGraph 2) {completeNatGraph 3} c` is valid. -/
theorem isLeast_mantel_turanAssertion :
    IsLeast { c : ℝ | (turanAssertion (completeNatGraph 2) {completeNatGraph 3} c).Valid }
      (1 / 2) := by
  refine ⟨valid_mantel_turanAssertion, fun c hc ↦ ?_⟩
  have hbip := (valid_turanAssertion_iff _ _ c).mp hc bipartiteLimitingGraph fun F hF ↦ by
    rw [Finset.mem_singleton.mp hF, bipartiteLimitingGraph_complete_three]
  rwa [bipartiteLimitingGraph_complete_two] at hbip

/-- Limiting-graph Mantel theorem: $T(K_2, \{K_3\}) = 1 / 2$. -/
theorem turanLimit_mantel : turanLimit (completeNatGraph 2) {completeNatGraph 3} = 1 / 2 := by
  apply le_antisymm
  · refine turanLimit_le_of_forall (completeNatGraph 2)
      exists_limitAvoidedBy_singleton_complete_three fun φ hφ ↦ ?_
    exact (valid_turanAssertion_iff _ _ _).mp valid_mantel_turanAssertion φ
      ((isLimitAvoidedBy_iff _ _).mp hφ)
  · have hbip : IsLimitAvoidedBy {completeNatGraph 3} bipartiteLimitingGraph :=
      (isLimitAvoidedBy_iff _ _).mpr fun F hF ↦ by
        rw [Finset.mem_singleton.mp hF, bipartiteLimitingGraph_complete_three]
    have hle := le_turanLimit_of_avoided (completeNatGraph 2) hbip
    rwa [bipartiteLimitingGraph_complete_two] at hle

/-- Finite-graph asymptotic Mantel theorem: the $\limsup$ Turán density of $K_2$ in triangle-free
graphs equals $1 / 2$. -/
theorem turanSeq_mantel : turanSeq (completeNatGraph 2) {completeNatGraph 3} = 1 / 2 := by
  apply le_antisymm
  · calc turanSeq (completeNatGraph 2) {completeNatGraph 3}
        ≤ turanLimit (completeNatGraph 2) {completeNatGraph 3} :=
          turanSeq_le_turanLimit _ _
            (Filter.Eventually.of_forall eventually_exists_avoidedBy_singleton_complete_three)
      _ = 1 / 2 := turanLimit_mantel
  · rw [turanSeq_def]
    let u : ℕ → ℝ := fun n ↦ sSup (turanOrderSet (completeNatGraph 2) {completeNatGraph 3} n)
    have hbdd_u : Filter.IsBoundedUnder (· ≤ ·) atTop u := by
      refine Filter.isBoundedUnder_of_eventually_le (a := (1 : ℝ))
        (Filter.Eventually.of_forall fun n ↦ ?_)
      rcases (turanOrderSet (completeNatGraph 2) {completeNatGraph 3} n).eq_empty_or_nonempty
        with hemp | hne
      · dsimp [u]; rw [hemp, Real.sSup_empty]; norm_num
      · refine csSup_le hne fun x hx ↦ ?_
        rcases mem_turanOrderSet.mp hx with ⟨G, _, _, rfl⟩
        exact inducedDensity_le_one (completeNatGraph 2) G
    have hfreq : ∃ᶠ n in atTop, (1 / 2 : ℝ) ≤ u n := by
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * (N + 1), by omega, ?_⟩
      have hav : IsAvoidedBy {completeNatGraph 3} (bipartiteParityGraph N) :=
        (isAvoidedBy_iff _ _).mpr fun F hF ↦ by
          rw [Finset.mem_singleton.mp hF]
          exact inducedDensity_complete_three_bipartiteParityGraph N
      have hmem : inducedDensity (completeNatGraph 2) (bipartiteParityGraph N) ∈
          turanOrderSet (completeNatGraph 2) {completeNatGraph 3} (2 * (N + 1)) :=
        mem_turanOrderSet.mpr ⟨bipartiteParityGraph N, bipartiteParityGraph_order N, hav, rfl⟩
      have hbdd_ord :
          BddAbove (turanOrderSet (completeNatGraph 2) {completeNatGraph 3} (2 * (N + 1))) := by
        refine ⟨1, fun x hx ↦ ?_⟩
        rcases mem_turanOrderSet.mp hx with ⟨G, _, _, rfl⟩
        exact inducedDensity_le_one _ G
      have hge_half : (1 / 2 : ℝ) ≤
          inducedDensity (completeNatGraph 2) (bipartiteParityGraph N) := by
        rw [inducedDensity_complete_two_bipartiteParityGraph N]
        have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
        rw [div_le_div_iff₀ (by norm_num) hpos]
        linarith
      exact hge_half.trans (le_csSup hbdd_ord hmem)
    exact Filter.le_limsup_of_frequently_le hfreq hbdd_u

/-! ### 4. Goodman's bound derivation and optimality -/

/-- Flag-algebra proof of Goodman's inequality: $I_3 + K_3 \geq 1 / 4$ is valid in $\mathsf{Assn}$.
-/
theorem valid_goodman_inequality :
    (Assn.ge (Expr.add (Expr.graph (edgelessNatGraph 3)) (Expr.graph (completeNatGraph 3)))
      (Expr.const (1 / 4))).Valid := by
  rw [valid_ge_iff]
  intro φ
  simp only [Expr.eval_const, Expr.eval_add, Expr.eval_graph]
  have hkey := (valid_ge_iff _ _).mp valid_mantel_key_inequality φ
  have hsum := (valid_eq_iff _ _).mp valid_threeVertex_sum_eq_one φ
  have hi3 : φ (edgelessNatGraph 3) = φ iThreeGraph := rfl
  have hk3 : φ (completeNatGraph 3) = φ kThreeGraph := rfl
  simp only [Expr.eval_zero, Expr.eval_add, Expr.eval_graph, Expr.eval_one,
    eval_mantelKeyExpr] at hkey hsum
  calc (1 / 4 : ℝ)
      = 1 / 4 * 1 := by ring
    _ = 1 / 4 * (φ iThreeGraph + φ eThreeGraph + φ pThreeGraph + φ kThreeGraph) := by rw [← hsum]
    _ = 1 / 4 * φ iThreeGraph + 1 / 4 * φ eThreeGraph + 1 / 4 * φ pThreeGraph +
          1 / 4 * φ kThreeGraph := by ring
    _ = (1 * φ iThreeGraph + 0 * φ eThreeGraph + 0 * φ pThreeGraph + 1 * φ kThreeGraph) -
          3 / 4 * (φ iThreeGraph - 1 / 3 * φ eThreeGraph - 1 / 3 * φ pThreeGraph +
            φ kThreeGraph) := by ring
    _ ≤ 1 * φ iThreeGraph + 0 * φ eThreeGraph + 0 * φ pThreeGraph + 1 * φ kThreeGraph := by
          linarith
    _ = φ (edgelessNatGraph 3) + φ (completeNatGraph 3) := by rw [hi3, hk3]; ring

/-- Validity of `ramseyAssertion 3 3 (1 / 4)` in flag algebra. -/
theorem valid_goodman_ramseyAssertion : (ramseyAssertion 3 3 (1 / 4)).Valid := by
  rw [valid_ramseyAssertion_iff]
  intro φ
  have h := (valid_ge_iff _ _).mp valid_goodman_inequality φ
  simp only [Expr.eval_add, Expr.eval_graph, Expr.eval_const] at h
  linarith

/-- Optimality of Goodman's constant: $1 / 4$ is the greatest $c' \in \mathbb{R}$ for which
`ramseyAssertion 3 3 c'` is valid. -/
theorem isGreatest_goodman_ramseyAssertion :
    IsGreatest { c' : ℝ | (ramseyAssertion 3 3 c').Valid } (1 / 4) := by
  refine ⟨valid_goodman_ramseyAssertion, fun c' hc' ↦ ?_⟩
  have hbip := (valid_ramseyAssertion_iff 3 3 c').mp hc' bipartiteLimitingGraph
  rw [bipartiteLimitingGraph_complete_three, bipartiteLimitingGraph_edgeless_three] at hbip
  linarith

/-- Limiting-graph Goodman theorem: $M(3, 3) = 1 / 4$. -/
theorem ramseyMultiplicityLimit_three_three : ramseyMultiplicityLimit 3 3 = 1 / 4 := by
  apply le_antisymm
  · have hle := ramseyMultiplicityLimit_le 3 3 bipartiteLimitingGraph
    rw [bipartiteLimitingGraph_complete_three, bipartiteLimitingGraph_edgeless_three] at hle
    linarith
  · exact le_ramseyMultiplicityLimit_of_forall
      ((valid_ramseyAssertion_iff 3 3 (1 / 4)).mp valid_goodman_ramseyAssertion)

/-- Finite-graph asymptotic Goodman theorem: the $\liminf$ Ramsey multiplicity $M(3, 3)$ equals
$1 / 4$. -/
theorem ramseyMultiplicitySeq_three_three : ramseyMultiplicitySeq 3 3 = 1 / 4 := by
  rw [ramseyMultiplicitySeq_eq_ramseyMultiplicityLimit, ramseyMultiplicityLimit_three_three]

/-! ### 5. Counterexample separating single-graph and asymptotic admissibility -/

/-- The 5-cycle $C_5$ on $[5]$, with edges $\{1, 2\}, \{2, 3\}, \{3, 4\}, \{4, 5\}, \{1, 5\}$. -/
@[expose] def cycleFiveGraph : NatGraph where
  verts := natIcc 5
  graph := SimpleGraph.fromRel fun x y : ↥(natIcc 5) ↦
    x.1 + 1 = y.1 ∨ (x.1 = 1 ∧ y.1 = 5)

lemma cycleFiveGraph_def :
    cycleFiveGraph =
      ⟨natIcc 5, SimpleGraph.fromRel fun x y : ↥(natIcc 5) ↦
        x.1 + 1 = y.1 ∨ (x.1 = 1 ∧ y.1 = 5)⟩ := by rfl

@[simp] lemma cycleFiveGraph_verts : cycleFiveGraph.verts = natIcc 5 := rfl

/-- `cycleFiveGraph` has order $5$. -/
@[simp] theorem cycleFiveGraph_order : cycleFiveGraph.order = 5 := by
  simp [NatGraph.order_def]

private def c5FinAdj (i j : Fin 5) : Bool :=
  (i.1 + 1 == j.1) || (j.1 + 1 == i.1) || (i.1 == 0 && j.1 == 4) || (i.1 == 4 && j.1 == 0)

private def c5FinGraph : SimpleGraph (Fin 5) :=
  SimpleGraph.fromRel fun i j : Fin 5 ↦ c5FinAdj i j = true

private lemma c5FinGraph_adj (i j : Fin 5) :
    c5FinGraph.Adj i j ↔ c5FinAdj i j = true := by
  rw [c5FinGraph, SimpleGraph.fromRel_adj]
  fin_cases i <;> fin_cases j <;> decide

private def cycleFiveGraphIso : c5FinGraph ≃g cycleFiveGraph.graph where
  toEquiv := finEquivNatIcc 5
  map_rel_iff' {i j} := by
    change (SimpleGraph.fromRel fun x y : ↥(natIcc 5) ↦
      x.1 + 1 = y.1 ∨ (x.1 = 1 ∧ y.1 = 5)).Adj
      (finEquivNatIcc 5 i) (finEquivNatIcc 5 j) ↔ c5FinGraph.Adj i j
    rw [SimpleGraph.fromRel_adj, c5FinGraph_adj]
    fin_cases i <;> fin_cases j <;> decide

private lemma no_k3_in_c5 :
    ∀ x y z : Fin 5,
      ¬ (c5FinAdj x y = true ∧ c5FinAdj x z = true ∧ c5FinAdj y z = true) := by
  decide

private lemma no_i3_in_c5 :
    ∀ x y z : Fin 5,
      ¬ (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        c5FinAdj x y = false ∧ c5FinAdj x z = false ∧ c5FinAdj y z = false) := by
  decide

private lemma inducedDensity_kThree_cycleFiveGraph :
    inducedDensity kThreeGraph cycleFiveGraph = 0 := by
  classical
  have eH : kThreeGraph.graph ≃g (⊤ : SimpleGraph (Fin 3)) :=
    ⟨(finEquivNatIcc 3).symm, fun {_ _} ↦ (finEquivNatIcc 3).symm.injective.ne_iff⟩
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH cycleFiveGraphIso.symm,
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  suffices h0 :
      (((Finset.univ : Finset (Fin 5)).powersetCard 3).filter fun S : Finset (Fin 5) ↦
        Nonempty ((⊤ : SimpleGraph (Fin 3)) ≃g c5FinGraph.induce (S : Set (Fin 5)))).card = 0 by
    rw [h0]; simp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S - ⟨e⟩
  have h01 := (c5FinGraph_adj _ _).mp (e.map_rel_iff.mpr (by decide : (0 : Fin 3) ≠ 1))
  have h02 := (c5FinGraph_adj _ _).mp (e.map_rel_iff.mpr (by decide : (0 : Fin 3) ≠ 2))
  have h12 := (c5FinGraph_adj _ _).mp (e.map_rel_iff.mpr (by decide : (1 : Fin 3) ≠ 2))
  exact no_k3_in_c5 (e 0).1 (e 1).1 (e 2).1 ⟨h01, h02, h12⟩

private lemma inducedDensity_iThree_cycleFiveGraph :
    inducedDensity iThreeGraph cycleFiveGraph = 0 := by
  classical
  have eH : iThreeGraph.graph ≃g (⊥ : SimpleGraph (Fin 3)) :=
    ⟨(finEquivNatIcc 3).symm, fun {_ _} ↦ Iff.rfl⟩
  rw [inducedDensity_def, SimpleGraph.inducedSubgraphDensity_congr eH cycleFiveGraphIso.symm,
    SimpleGraph.inducedSubgraphDensity_def, SimpleGraph.inducedSubgraphCount_def, Fintype.card_fin]
  suffices h0 :
      (((Finset.univ : Finset (Fin 5)).powersetCard 3).filter fun S : Finset (Fin 5) ↦
        Nonempty ((⊥ : SimpleGraph (Fin 3)) ≃g c5FinGraph.induce (S : Set (Fin 5)))).card = 0 by
    rw [h0]; simp
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro S - ⟨e⟩
  have hne01 : (e 0).1 ≠ (e 1).1 :=
    Subtype.val_injective.ne (e.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have hne02 : (e 0).1 ≠ (e 2).1 :=
    Subtype.val_injective.ne (e.injective.ne (by decide : (0 : Fin 3) ≠ 2))
  have hne12 : (e 1).1 ≠ (e 2).1 :=
    Subtype.val_injective.ne (e.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  have hn01 : c5FinAdj (e 0).1 (e 1).1 = false := Bool.eq_false_iff.mpr fun h ↦
    e.symm.map_rel_iff.mpr ((c5FinGraph_adj (e 0).1 (e 1).1).mpr h)
  have hn02 : c5FinAdj (e 0).1 (e 2).1 = false := Bool.eq_false_iff.mpr fun h ↦
    e.symm.map_rel_iff.mpr ((c5FinGraph_adj (e 0).1 (e 2).1).mpr h)
  have hn12 : c5FinAdj (e 1).1 (e 2).1 = false := Bool.eq_false_iff.mpr fun h ↦
    e.symm.map_rel_iff.mpr ((c5FinGraph_adj (e 1).1 (e 2).1).mpr h)
  exact no_i3_in_c5 (e 0).1 (e 1).1 (e 2).1 ⟨hne01, hne02, hne12, hn01, hn02, hn12⟩

/-- The finite forbidden family $\{K_3, I_3\}$ used to separate single-graph avoidance from
limiting-graph admissibility. -/
noncomputable def kThreeIThreeSet : Finset NatGraph := by
  classical exact {kThreeGraph, iThreeGraph}

@[simp] lemma mem_kThreeIThreeSet {H : NatGraph} :
    H ∈ kThreeIThreeSet ↔ H = kThreeGraph ∨ H = iThreeGraph := by
  classical simp [kThreeIThreeSet]

/-- The 5-cycle $C_5$ avoids both $K_3$ and $I_3$: $p(K_3, C_5) = p(I_3, C_5) = 0$. -/
theorem isAvoidedBy_kThree_iThree_cycleFiveGraph :
    IsAvoidedBy kThreeIThreeSet cycleFiveGraph := by
  rw [isAvoidedBy_iff]
  intro F hF
  rcases mem_kThreeIThreeSet.mp hF with rfl | rfl
  · exact inducedDensity_kThree_cycleFiveGraph
  · exact inducedDensity_iThree_cycleFiveGraph

/-- Existence of a finite graph of order strictly exceeding $\max_{F \in \{K_3, I_3\}} v(F) = 3$
that avoids every graph in $\{K_3, I_3\}$. -/
theorem exists_avoidedBy_kThree_iThree_gt_order :
    ∃ G : NatGraph,
      (∀ F ∈ kThreeIThreeSet, F.order < G.order) ∧
        IsAvoidedBy kThreeIThreeSet G := by
  refine ⟨cycleFiveGraph, fun F hF ↦ ?_, isAvoidedBy_kThree_iThree_cycleFiveGraph⟩
  rcases mem_kThreeIThreeSet.mp hF with rfl | rfl
  · simp
  · simp

/-- No limiting graph $\phi \in \Phi$ avoids $\{K_3, I_3\}$. -/
theorem not_exists_limitAvoidedBy_kThree_iThree :
    ¬ ∃ φ : LimitingGraph, IsLimitAvoidedBy kThreeIThreeSet φ := by
  rintro ⟨φ, hφ⟩
  rw [isLimitAvoidedBy_iff] at hφ
  have hk3 : φ (completeNatGraph 3) = 0 :=
    hφ kThreeGraph (mem_kThreeIThreeSet.mpr (Or.inl rfl))
  have hi3 : φ (edgelessNatGraph 3) = 0 :=
    hφ iThreeGraph (mem_kThreeIThreeSet.mpr (Or.inr rfl))
  have hgood := (valid_ge_iff _ _).mp valid_goodman_inequality φ
  simp only [Expr.eval_const, Expr.eval_add, Expr.eval_graph, hi3, hk3] at hgood
  linarith

/-- Because no limiting graph avoids $\{K_3, I_3\}$, `turanAssertion H kThreeIThreeSet c`
is vacuously valid for every pattern graph $H$ and every $c \in \mathbb{R}$. -/
theorem forall_valid_turanAssertion_kThree_iThree (H : NatGraph) (c : ℝ) :
    (turanAssertion H kThreeIThreeSet c).Valid := by
  rw [valid_turanAssertion_iff]
  intro φ hφ
  exact False.elim
    (not_exists_limitAvoidedBy_kThree_iThree ⟨φ, (isLimitAvoidedBy_iff _ _).mpr hφ⟩)

/-- For $\mathcal{F} = \{K_3, I_3\}$, there is no least real constant $c_0$ making
`turanAssertion H kThreeIThreeSet c` valid, even though $C_5$ avoids $\mathcal{F}$ with
$v(C_5) = 5 > 3$. -/
theorem not_exists_isLeast_valid_turanAssertion_kThree_iThree (H : NatGraph) :
    ¬ ∃ c₀ : ℝ,
      IsLeast { c : ℝ | (turanAssertion H kThreeIThreeSet c).Valid } c₀ := by
  rintro ⟨c₀, -, hleast⟩
  have h := hleast (forall_valid_turanAssertion_kThree_iThree H (c₀ - 1))
  linarith

end Papers.arxiv_2601_12741
