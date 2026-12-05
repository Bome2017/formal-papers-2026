module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kuznetsov, "Probabilistic
   Disjunctive Normal Forms in Temporal Logic and Automata Theory", arXiv:2603.11083 (v1),
   https://arxiv.org/abs/2603.11083v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Probabilistic Disjunctive Normal Forms: Core Algebraic and Weight Structures

Formalizes the foundational algebraic, metric, and weight-mapping definitions for probabilistic
disjunctive normal forms (PDNFs) of $m$ variables and $n$ elementary conjunctions, together with
the asymptotic accumulation laws for repeated observational evidence.

## Main declarations

- `Papers.arxiv_2603_11083.Literal`: the three literal realizations $\overline{x}_j$,
  $\varepsilon$, and $x_j$ (indexed by $-1, 0, 1$), with equivalence to `Fin 3`.
- `Papers.arxiv_2603_11083.ParametricWeightFamily` and
  `Papers.arxiv_2603_11083.WeightFamily`: families $\mathbf{F} = (F_{-1}, F_0, F_1)$ of
  variable realization probability mappings on $\mathbb{R}$.
- `Papers.arxiv_2603_11083.ProbElemConj`: probabilistic elementary conjunctions
  $x_1^{\xi_1} \wedge \dots \wedge x_m^{\xi_m}$ represented as vectors in $\mathbb{R}^m$ equipped
  with the $\ell^1$ normed vector space structure.
- `Papers.arxiv_2603_11083.PDNF`: probabilistic disjunctive normal forms
  $\bigvee_{i=1}^n X_i$ represented by weight matrices $\Xi \in \mathbb{R}^{n \times m}$ equipped
  with componentwise addition, scalar multiplication, and the $\ell^1$ norm.
- `Papers.arxiv_2603_11083.tendsto_probs_atTop_of_cumulative` and
  `Papers.arxiv_2603_11083.tendsto_probs_atBot_of_cumulative`: convergence of realization
  probabilities toward deterministic outcomes under cumulative evidence summation.

## Source correspondence

In `author220226.tex` (`arXiv:2603.11083v1`):
- Section 2, Definition 1 (`\label{def:def01}`, `\label{eqPF1}`–`\label{eqPF3}`):
  `Literal`, `ParametricWeightFamily`, `WeightFamily`, `ProbElemConj`.
- Section 2, Definitions 2–4:
  `PDNF`, `PDNF.instAddCommGroup`, `PDNF.instModule`, `PDNF.instNormedAddCommGroup`,
  `PDNF.instNormedSpace`.
- Appendix A:
  `cumulativePDNF`, `tendsto_cumulativeWeight_atTop`, `tendsto_probs_atTop_of_cumulative`,
  `tendsto_cumulativeWeight_atBot`, `tendsto_probs_atBot_of_cumulative`.

## Formalization Notes

- Definition 1 requires $F_1^j(0) = F_{-1}^j(0) = 0$, whereas the exponential
  softmax family in Theorem 1 satisfies $F_\ell^j(0) = 1/3$ and the
  shifted sensor response in Appendix F (`\label{eq:FFun01}`–`\label{eq:FFun03}`) is centered at
  thresholds $\theta_x, \theta_0$ rather than $0$. Both `ParametricWeightFamily` (general simplex
  family) and `WeightFamily` (with zero-centering and finite discontinuity locus) are provided.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace Papers.arxiv_2603_11083

/-! ### 1. Ternary Literal Realizations -/

/-- The three possible realizations of a weighted variable $x_j^{\xi_j}$ in a conjunction:
negated (`neg`, corresponding to $\overline{x}_j$ and index $-1$), absent (`absent`,
corresponding to $\varepsilon$ and index $0$), or positive (`pos`, corresponding to $x_j$ and
index $+1$). -/
inductive Literal : Type
  | neg : Literal
  | absent : Literal
  | pos : Literal
  deriving DecidableEq, Repr

namespace Literal

instance instInhabited : Inhabited Literal := ⟨.absent⟩

/-- Integer index $\ell \in \{-1, 0, 1\}$ associated with a literal realization. -/
def toInt : Literal → ℤ
  | neg => -1
  | absent => 0
  | pos => 1

/-- Definitional unfolding of `Literal.toInt`. -/
lemma toInt_def (ℓ : Literal) :
    ℓ.toInt = match ℓ with | neg => -1 | absent => 0 | pos => 1 := rfl

@[simp] lemma toInt_neg : neg.toInt = -1 := rfl
@[simp] lemma toInt_absent : absent.toInt = 0 := rfl
@[simp] lemma toInt_pos : pos.toInt = 1 := rfl

/-- Logical negation on literal realizations, swapping `pos` and `neg` and fixing `absent`. -/
def negate : Literal → Literal
  | neg => pos
  | absent => absent
  | pos => neg

@[simp] lemma negate_neg : neg.negate = pos := rfl
@[simp] lemma negate_absent : absent.negate = absent := rfl
@[simp] lemma negate_pos : pos.negate = neg := rfl
@[simp] lemma negate_negate (ℓ : Literal) : ℓ.negate.negate = ℓ := by cases ℓ <;> rfl

/-- Explicit equivalence between `Literal` and `Fin 3`. -/
def equivFin3 : Literal ≃ Fin 3 where
  toFun
    | neg => 0
    | absent => 1
    | pos => 2
  invFun
    | ⟨0, _⟩ => neg
    | ⟨1, _⟩ => absent
    | ⟨2, _⟩ => pos
  left_inv ℓ := by cases ℓ <;> rfl
  right_inv i := by fin_cases i <;> rfl

instance instFintype : Fintype Literal := Fintype.ofEquiv (Fin 3) equivFin3.symm

instance instNonempty : Nonempty Literal := ⟨.absent⟩

/-- There are exactly three literal realizations. -/
@[simp] theorem card_literal : Fintype.card Literal = 3 := by
  rw [Fintype.card_congr equivFin3, Fintype.card_fin]

/-- Expanding a sum over `Literal` into its three components `neg`, `absent`, `pos`. -/
theorem sum_literal {M : Type*} [AddCommMonoid M] (f : Literal → M) :
    ∑ ℓ : Literal, f ℓ = f .neg + f .absent + f .pos := by
  rw [← equivFin3.symm.sum_comp, Fin.sum_univ_three]
  simp [equivFin3, add_assoc]

/-- Expanding a product over `Literal` into its three components `neg`, `absent`, `pos`. -/
theorem prod_literal {M : Type*} [CommMonoid M] (f : Literal → M) :
    ∏ ℓ : Literal, f ℓ = f .neg * f .absent * f .pos := by
  rw [← equivFin3.symm.prod_comp, Fin.prod_univ_three]
  simp [equivFin3, mul_assoc]

end Literal

/-! ### 2. Weight Families -/

/-- A general parametric probability weight family $\mathbf{F} = (F_{-1}, F_0, F_1)$ for $m$
variables, assigning to each variable $j \in \{1, \dots, m\}$ and real weight $\xi \in \mathbb{R}$
a probability distribution over `Literal`. -/
@[ext]
structure ParametricWeightFamily (m : ℕ) where
  /-- Component probability $F_\ell^j(\xi)$ for literal $\ell$, variable $j$, and weight $\xi$. -/
  prob : Literal → Fin m → ℝ → ℝ
  /-- Nonnegativity of realization probabilities. -/
  nonneg : ∀ ℓ j ξ, 0 ≤ prob ℓ j ξ
  /-- Normalization $F_{-1}^j(\xi) + F_0^j(\xi) + F_1^j(\xi) = 1$. -/
  sum_eq_one : ∀ j ξ, prob .neg j ξ + prob .absent j ξ + prob .pos j ξ = 1

namespace ParametricWeightFamily

variable {m : ℕ} (F : ParametricWeightFamily m)

/-- Sum of probabilities over all three literals equals `1`. -/
@[simp] theorem sum_fintype_eq_one (j : Fin m) (ξ : ℝ) :
    ∑ ℓ : Literal, F.prob ℓ j ξ = 1 := by
  rw [Literal.sum_literal, F.sum_eq_one]

/-- Every realization probability is bounded above by `1`. -/
theorem prob_le_one (ℓ : Literal) (j : Fin m) (ξ : ℝ) : F.prob ℓ j ξ ≤ 1 := by
  have h0 := F.nonneg .neg j ξ
  have h1 := F.nonneg .absent j ξ
  have h2 := F.nonneg .pos j ξ
  have hs := F.sum_eq_one j ξ
  cases ℓ <;> linarith

end ParametricWeightFamily

/-- A normalized, monotone PDNF weight mapping $\mathbf{F} : \mathbb{R} \to ([0,1]^m)^3$
satisfying all conditions of Definition 1: $F_1^j$ is monotone increasing, $F_{-1}^j$ is
monotone decreasing, $F_1^j(0) = F_{-1}^j(0) = 0$, $F_{-1}^j + F_0^j + F_1^j = 1$, and each
component $F_\ell^j$ has at most finitely many discontinuities. -/
@[ext]
structure WeightFamily (m : ℕ) extends ParametricWeightFamily m where
  /-- Component-wise monotonicity of $F_1^j$. -/
  monotone_pos : ∀ j, Monotone (prob .pos j)
  /-- Component-wise antitonicity of $F_{-1}^j$. -/
  antitone_neg : ∀ j, Antitone (prob .neg j)
  /-- Zero-weight boundary condition $F_1^j(0) = 0$. -/
  zero_pos : ∀ j, prob .pos j 0 = 0
  /-- Zero-weight boundary condition $F_{-1}^j(0) = 0$. -/
  zero_neg : ∀ j, prob .neg j 0 = 0
  /-- Each component function $F_\ell^j$ is continuous except at finitely many points. -/
  finite_discontinuities : ∀ ℓ j, {ξ : ℝ | ¬ ContinuousAt (prob ℓ j) ξ}.Finite

namespace WeightFamily

variable {m : ℕ} (F : WeightFamily m)

/-- At weight $\xi = 0$, the variable is absent with probability `1`: $F_0^j(0) = 1$. -/
@[simp] theorem zero_absent (j : Fin m) : F.prob .absent j 0 = 1 := by
  have hs := F.sum_eq_one j 0
  rw [F.zero_neg j, F.zero_pos j] at hs
  linarith

/-- For nonpositive weights $\xi \le 0$, the positive literal has probability `0`. -/
theorem prob_pos_eq_zero_of_nonpos (j : Fin m) {ξ : ℝ} (hξ : ξ ≤ 0) :
    F.prob .pos j ξ = 0 :=
  le_antisymm ((F.monotone_pos j hξ).trans_eq (F.zero_pos j)) (F.nonneg .pos j ξ)

/-- For nonnegative weights $\xi \ge 0$, the negative literal has probability `0`. -/
theorem prob_neg_eq_zero_of_nonneg (j : Fin m) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    F.prob .neg j ξ = 0 :=
  le_antisymm ((F.antitone_neg j hξ).trans_eq (F.zero_neg j)) (F.nonneg .neg j ξ)

end WeightFamily

/-! ### 3. Probabilistic Elementary Conjunctions -/

/-- A probabilistic elementary conjunction $X = x_1^{\xi_1} \wedge \dots \wedge x_m^{\xi_m}$ of
$m$ variables, represented by its real weight vector $\xi = (\xi_1, \dots, \xi_m) \in \mathbb{R}^m$.
-/
@[ext]
structure ProbElemConj (m : ℕ) where
  /-- Real weight $\xi_j$ assigned to the $j$-th variable. -/
  weights : Fin m → ℝ

namespace ProbElemConj

variable {m : ℕ}

instance instZero : Zero (ProbElemConj m) := ⟨⟨0⟩⟩
instance instAdd : Add (ProbElemConj m) := ⟨fun X Y ↦ ⟨X.weights + Y.weights⟩⟩
instance instNeg : Neg (ProbElemConj m) := ⟨fun X ↦ ⟨-X.weights⟩⟩
instance instSub : Sub (ProbElemConj m) := ⟨fun X Y ↦ ⟨X.weights - Y.weights⟩⟩
instance instSMulReal : SMul ℝ (ProbElemConj m) := ⟨fun α X ↦ ⟨α • X.weights⟩⟩
instance instInhabited : Inhabited (ProbElemConj m) := ⟨0⟩

@[simp] theorem zero_weights (j : Fin m) : (0 : ProbElemConj m).weights j = 0 := rfl
@[simp] theorem add_weights (X Y : ProbElemConj m) (j : Fin m) :
    (X + Y).weights j = X.weights j + Y.weights j := rfl
@[simp] theorem neg_weights (X : ProbElemConj m) (j : Fin m) :
    (-X).weights j = -X.weights j := rfl
@[simp] theorem sub_weights (X Y : ProbElemConj m) (j : Fin m) :
    (X - Y).weights j = X.weights j - Y.weights j := rfl
@[simp] theorem smul_weights (α : ℝ) (X : ProbElemConj m) (j : Fin m) :
    (α • X).weights j = α * X.weights j := rfl

instance instAddCommGroup : AddCommGroup (ProbElemConj m) where
  add_assoc _ _ _ := by ext j; exact add_assoc _ _ _
  zero_add _ := by ext j; exact zero_add _
  add_zero _ := by ext j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext j; exact neg_add_cancel _
  add_comm _ _ := by ext j; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext j; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (ProbElemConj m) where
  one_smul _ := by ext j; exact one_mul _
  mul_smul _ _ _ := by ext j; exact mul_assoc _ _ _
  smul_zero _ := by ext j; exact mul_zero _
  smul_add _ _ _ := by ext j; exact mul_add _ _ _
  add_smul _ _ _ := by ext j; exact add_mul _ _ _
  zero_smul _ := by ext j; exact zero_mul _

/-- The $\ell^1$ norm $\|X\|_1 = \sum_{j=1}^m |\xi_j|$ on probabilistic elementary conjunctions. -/
noncomputable instance instNorm : Norm (ProbElemConj m) :=
  ⟨fun X ↦ ∑ j : Fin m, |X.weights j|⟩

/-- Definitional unfolding of the $\ell^1$ norm on `ProbElemConj m`. -/
theorem norm_def (X : ProbElemConj m) : ‖X‖ = ∑ j : Fin m, |X.weights j| := rfl

theorem norm_zero_eq : ‖(0 : ProbElemConj m)‖ = 0 := by
  simp [norm_def]

theorem norm_nonneg' (X : ProbElemConj m) : 0 ≤ ‖X‖ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem norm_smul_eq (α : ℝ) (X : ProbElemConj m) : ‖α • X‖ = |α| * ‖X‖ := by
  simp only [norm_def, smul_weights, abs_mul, ← Finset.mul_sum]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ProbElemConj m) where
  dist X Y := ‖X - Y‖
  dist_self X := by simp [norm_def]
  dist_comm X Y := by
    simp only [norm_def, sub_weights]
    exact Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  dist_triangle X Y Z := by
    simp only [norm_def, sub_weights, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ abs_sub_le _ _ _
  edist_dist X Y :=
    (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg' (X - Y))).symm
  dist_eq X Y := by
    simp only [norm_def, sub_weights, add_weights, neg_weights]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← abs_neg (X.weights j - Y.weights j)]; congr 1; ring
  eq_of_dist_eq_zero {X Y} h := by
    rw [norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h
    ext j
    exact sub_eq_zero.mp (abs_eq_zero.mp (h j (Finset.mem_univ j)))

noncomputable instance instNormedSpace : NormedSpace ℝ (ProbElemConj m) where
  norm_smul_le α X := by
    rw [norm_smul_eq, Real.norm_eq_abs]

end ProbElemConj

/-! ### 4. Probabilistic Disjunctive Normal Forms -/

/-- A probabilistic disjunctive normal form (PDNF) $Z = X_1 \vee \dots \vee X_n$ of $m$ variables
and $n$ elementary conjunctions, represented by its weight matrix $\Xi = (\xi_{ij}) \in
\mathbb{R}^{n \times m}$. -/
@[ext]
structure PDNF (m n : ℕ) where
  /-- Matrix of weights $\xi_{ij}$ for conjunction $i \in \{1, \dots, n\}$ and variable
  $j \in \{1, \dots, m\}$. -/
  weights : Fin n → Fin m → ℝ

namespace PDNF

variable {m n : ℕ}

/-- The $i$-th probabilistic elementary conjunction $X_i$ of a PDNF $Z$. -/
def conjunction (Z : PDNF m n) (i : Fin n) : ProbElemConj m :=
  ⟨Z.weights i⟩

/-- Construct a PDNF from an $n$-tuple of probabilistic elementary conjunctions. -/
def ofConjunctions (c : Fin n → ProbElemConj m) : PDNF m n :=
  ⟨fun i j ↦ (c i).weights j⟩

@[simp] theorem conjunction_weights (Z : PDNF m n) (i : Fin n) (j : Fin m) :
    (Z.conjunction i).weights j = Z.weights i j := rfl

@[simp] theorem ofConjunctions_weights (c : Fin n → ProbElemConj m) (i : Fin n) (j : Fin m) :
    (ofConjunctions c).weights i j = (c i).weights j := rfl

@[simp] theorem conjunction_ofConjunctions (c : Fin n → ProbElemConj m) (i : Fin n) :
    (ofConjunctions c).conjunction i = c i := rfl

@[simp] theorem ofConjunctions_conjunction (Z : PDNF m n) :
    ofConjunctions Z.conjunction = Z := rfl

instance instZero : Zero (PDNF m n) := ⟨⟨0⟩⟩
instance instAdd : Add (PDNF m n) := ⟨fun Z₁ Z₂ ↦ ⟨Z₁.weights + Z₂.weights⟩⟩
instance instNeg : Neg (PDNF m n) := ⟨fun Z ↦ ⟨-Z.weights⟩⟩
instance instSub : Sub (PDNF m n) := ⟨fun Z₁ Z₂ ↦ ⟨Z₁.weights - Z₂.weights⟩⟩
instance instSMulReal : SMul ℝ (PDNF m n) := ⟨fun α Z ↦ ⟨α • Z.weights⟩⟩
instance instInhabited : Inhabited (PDNF m n) := ⟨0⟩

@[simp] theorem zero_weights (i : Fin n) (j : Fin m) : (0 : PDNF m n).weights i j = 0 := rfl
@[simp] theorem add_weights (Z₁ Z₂ : PDNF m n) (i : Fin n) (j : Fin m) :
    (Z₁ + Z₂).weights i j = Z₁.weights i j + Z₂.weights i j := rfl
@[simp] theorem neg_weights (Z : PDNF m n) (i : Fin n) (j : Fin m) :
    (-Z).weights i j = -Z.weights i j := rfl
@[simp] theorem sub_weights (Z₁ Z₂ : PDNF m n) (i : Fin n) (j : Fin m) :
    (Z₁ - Z₂).weights i j = Z₁.weights i j - Z₂.weights i j := rfl
@[simp] theorem smul_weights (α : ℝ) (Z : PDNF m n) (i : Fin n) (j : Fin m) :
    (α • Z).weights i j = α * Z.weights i j := rfl

@[simp] theorem conjunction_add (Z₁ Z₂ : PDNF m n) (i : Fin n) :
    (Z₁ + Z₂).conjunction i = Z₁.conjunction i + Z₂.conjunction i := rfl

@[simp] theorem conjunction_smul (α : ℝ) (Z : PDNF m n) (i : Fin n) :
    (α • Z).conjunction i = α • Z.conjunction i := rfl

instance instAddCommGroup : AddCommGroup (PDNF m n) where
  add_assoc _ _ _ := by ext i j; exact add_assoc _ _ _
  zero_add _ := by ext i j; exact zero_add _
  add_zero _ := by ext i j; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext i j; exact neg_add_cancel _
  add_comm _ _ := by ext i j; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext i j; exact sub_eq_add_neg _ _

instance instModule : Module ℝ (PDNF m n) where
  one_smul _ := by ext i j; exact one_mul _
  mul_smul _ _ _ := by ext i j; exact mul_assoc _ _ _
  smul_zero _ := by ext i j; exact mul_zero _
  smul_add _ _ _ := by ext i j; exact mul_add _ _ _
  add_smul _ _ _ := by ext i j; exact add_mul _ _ _
  zero_smul _ := by ext i j; exact zero_mul _

/-- The $\ell^1$ norm $\|Z\|_1 = \sum_{i=1}^n \|X_i\|_1 = \sum_{i=1}^n \sum_{j=1}^m |\xi_{ij}|$
on PDNFs. -/
noncomputable instance instNorm : Norm (PDNF m n) :=
  ⟨fun Z ↦ ∑ i : Fin n, ∑ j : Fin m, |Z.weights i j|⟩

/-- Definitional unfolding of the $\ell^1$ norm on `PDNF m n`. -/
theorem norm_def (Z : PDNF m n) : ‖Z‖ = ∑ i : Fin n, ∑ j : Fin m, |Z.weights i j| := rfl

/-- The PDNF norm equals the sum of the $\ell^1$ norms of its constituent conjunctions. -/
theorem norm_eq_sum_conjunctions (Z : PDNF m n) : ‖Z‖ = ∑ i : Fin n, ‖Z.conjunction i‖ := rfl

theorem norm_zero_eq : ‖(0 : PDNF m n)‖ = 0 := by
  simp [norm_def]

theorem norm_nonneg' (Z : PDNF m n) : 0 ≤ ‖Z‖ :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem norm_smul_eq (α : ℝ) (Z : PDNF m n) : ‖α • Z‖ = |α| * ‖Z‖ := by
  simp only [norm_def, smul_weights, abs_mul, ← Finset.mul_sum]

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (PDNF m n) where
  dist Z₁ Z₂ := ‖Z₁ - Z₂‖
  dist_self Z := by simp [norm_def]
  dist_comm Z₁ Z₂ := by
    simp only [norm_def, sub_weights]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_sub_comm _ _
  dist_triangle Z₁ Z₂ Z₃ := by
    simp only [norm_def, sub_weights, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_sub_le _ _ _
  edist_dist Z₁ Z₂ :=
    (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg' (Z₁ - Z₂))).symm
  dist_eq Z₁ Z₂ := by
    simp only [norm_def, sub_weights, add_weights, neg_weights]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← abs_neg (Z₁.weights i j - Z₂.weights i j)]; congr 1; ring
  eq_of_dist_eq_zero {Z₁ Z₂} h := by
    rw [norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _] at h
    ext i j
    have hi := h i (Finset.mem_univ i)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hi
    exact sub_eq_zero.mp (abs_eq_zero.mp (hi j (Finset.mem_univ j)))

noncomputable instance instNormedSpace : NormedSpace ℝ (PDNF m n) where
  norm_smul_le α Z := by
    rw [norm_smul_eq, Real.norm_eq_abs]

end PDNF

/-! ### 5. Cumulative Evidence Summation and Deterministic Limits -/

section CumulativeEvidence

variable {m n : ℕ}

/-- Cumulative PDNF $Z^{(N)} = \sum_{k=0}^{N-1} Z_k$ formed from $N$ sequential PDNFs. -/
def cumulativePDNF (Z : ℕ → PDNF m n) (N : ℕ) : PDNF m n :=
  ∑ k ∈ Finset.range N, Z k

/-- Definitional unfolding of `cumulativePDNF`. -/
lemma cumulativePDNF_def (Z : ℕ → PDNF m n) (N : ℕ) :
    cumulativePDNF Z N = ∑ k ∈ Finset.range N, Z k := rfl

/-- Coordinate weight of `cumulativePDNF Z N` at position `(i, j)`. -/
@[simp] theorem cumulativePDNF_weights (Z : ℕ → PDNF m n) (N : ℕ) (i : Fin n) (j : Fin m) :
    (cumulativePDNF Z N).weights i j = ∑ k ∈ Finset.range N, (Z k).weights i j := by
  rw [cumulativePDNF_def]
  induction N with
  | zero => simp
  | succ N ih => simp [Finset.sum_range_succ, ih]

/-- If a sequence of nonnegative weights has infinitely many terms bounded below by $c > 0$,
then their partial sums diverge to $+\infty$. -/
theorem tendsto_cumulativeWeight_atTop {Z : ℕ → PDNF m n} {i : Fin n} {j : Fin m} {c : ℝ}
    (hc : 0 < c) (hnonneg : ∀ k, 0 ≤ (Z k).weights i j)
    (hinf : {k : ℕ | c ≤ (Z k).weights i j}.Infinite) :
    Tendsto (fun N ↦ (cumulativePDNF Z N).weights i j) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  obtain ⟨K, hK⟩ := exists_nat_gt (B / c)
  have hKc : B ≤ (K : ℝ) * c := by
    have := (div_lt_iff₀ hc).mp hK
    linarith
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq K
  rw [eventually_atTop]
  by_cases hK0 : K = 0
  · refine ⟨0, fun N _ ↦ ?_⟩
    have hB0 : B ≤ 0 := by rw [hK0, Nat.cast_zero, zero_mul] at hKc; exact hKc
    have hsum_nn : 0 ≤ (cumulativePDNF Z N).weights i j := by
      rw [cumulativePDNF_weights]
      exact Finset.sum_nonneg fun k _ ↦ hnonneg k
    linarith
  · have hSne : S.Nonempty := Finset.card_pos.mp (hScard ▸ Nat.pos_of_ne_zero hK0)
    refine ⟨S.sup' hSne id + 1, fun N hN ↦ ?_⟩
    have hsub_range : S ⊆ Finset.range N := by
      intro k hk
      rw [Finset.mem_range]
      have hk_le : k ≤ S.sup' hSne id := Finset.le_sup' id hk
      omega
    calc B ≤ (K : ℝ) * c := hKc
      _ = ∑ _ ∈ S, c := by simp [hScard]
      _ ≤ ∑ k ∈ S, (Z k).weights i j :=
          Finset.sum_le_sum fun k hk ↦ hSsub hk
      _ ≤ ∑ k ∈ Finset.range N, (Z k).weights i j :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun k _ _ ↦ hnonneg k
      _ = (cumulativePDNF Z N).weights i j :=
          (cumulativePDNF_weights Z N i j).symm

/-- If a sequence of nonpositive weights has infinitely many terms bounded above by $-c < 0$,
then their partial sums diverge to $-\infty$. -/
theorem tendsto_cumulativeWeight_atBot {Z : ℕ → PDNF m n} {i : Fin n} {j : Fin m} {c : ℝ}
    (hc : 0 < c) (hnonpos : ∀ k, (Z k).weights i j ≤ 0)
    (hinf : {k : ℕ | (Z k).weights i j ≤ -c}.Infinite) :
    Tendsto (fun N ↦ (cumulativePDNF Z N).weights i j) atTop atBot := by
  let Z' : ℕ → PDNF m n := fun k ↦ -Z k
  have h1 : Tendsto (fun N ↦ (cumulativePDNF Z' N).weights i j) atTop atTop := by
    refine tendsto_cumulativeWeight_atTop hc (fun k ↦ ?_) ?_
    · simp only [Z', PDNF.neg_weights, Left.nonneg_neg_iff]
      exact hnonpos k
    · convert hinf using 1
      ext k
      simp only [Z', Set.mem_ofPred_eq, PDNF.neg_weights]
      constructor <;> intro h <;> linarith
  have h2 := tendsto_neg_atTop_atBot.comp h1
  convert h2 using 1
  ext N
  simp [Z', cumulativePDNF_weights, Finset.sum_neg_distrib]

/-- Under repeated nonnegative evidence with infinitely many increments at least $c > 0$, if
$F_1^j(\xi) \to 1$ as $\xi \to +\infty$, then the realization probabilities converge to the
deterministic positive literal: $F_1^j(\xi_{ij}^{(N)}) \to 1$ and
$F_0^j(\xi_{ij}^{(N)}), F_{-1}^j(\xi_{ij}^{(N)}) \to 0$. -/
theorem tendsto_probs_atTop_of_cumulative (F : ParametricWeightFamily m)
    {Z : ℕ → PDNF m n} {i : Fin n} {j : Fin m} {c : ℝ}
    (hc : 0 < c) (hnonneg : ∀ k, 0 ≤ (Z k).weights i j)
    (hinf : {k : ℕ | c ≤ (Z k).weights i j}.Infinite)
    (hlim : Tendsto (F.prob .pos j) atTop (nhds 1)) :
    Tendsto (fun N ↦ F.prob .pos j ((cumulativePDNF Z N).weights i j)) atTop (nhds 1) ∧
    Tendsto (fun N ↦ F.prob .absent j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) ∧
    Tendsto (fun N ↦ F.prob .neg j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) := by
  have hw := tendsto_cumulativeWeight_atTop hc hnonneg hinf
  have hpos : Tendsto (fun N ↦ F.prob .pos j ((cumulativePDNF Z N).weights i j)) atTop (nhds 1) :=
    hlim.comp hw
  have hsum_zero : Tendsto (fun N ↦ F.prob .neg j ((cumulativePDNF Z N).weights i j) +
      F.prob .absent j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) := by
    have heq : (fun N ↦ F.prob .neg j ((cumulativePDNF Z N).weights i j) +
        F.prob .absent j ((cumulativePDNF Z N).weights i j)) =
        fun N ↦ 1 - F.prob .pos j ((cumulativePDNF Z N).weights i j) := by
      ext N
      linarith [F.sum_eq_one j ((cumulativePDNF Z N).weights i j)]
    rw [heq]
    have hsub : Tendsto (fun N ↦ (1 : ℝ) - F.prob .pos j ((cumulativePDNF Z N).weights i j))
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hpos
    simpa only [sub_self] using hsub
  have hneg : Tendsto (fun N ↦ F.prob .neg j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
      (fun N ↦ F.nonneg .neg j _)
      (fun N ↦ le_add_of_nonneg_right (F.nonneg .absent j _))
  have habs :
      Tendsto (fun N ↦ F.prob .absent j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
      (fun N ↦ F.nonneg .absent j _)
      (fun N ↦ le_add_of_nonneg_left (F.nonneg .neg j _))
  exact ⟨hpos, habs, hneg⟩

/-- Under repeated nonpositive evidence with infinitely many increments at most $-c < 0$, if
$F_{-1}^j(\xi) \to 1$ as $\xi \to -\infty$, then the realization probabilities converge to the
deterministic negated literal: $F_{-1}^j(\xi_{ij}^{(N)}) \to 1$ and
$F_0^j(\xi_{ij}^{(N)}), F_1^j(\xi_{ij}^{(N)}) \to 0$. -/
theorem tendsto_probs_atBot_of_cumulative (F : ParametricWeightFamily m)
    {Z : ℕ → PDNF m n} {i : Fin n} {j : Fin m} {c : ℝ}
    (hc : 0 < c) (hnonpos : ∀ k, (Z k).weights i j ≤ 0)
    (hinf : {k : ℕ | (Z k).weights i j ≤ -c}.Infinite)
    (hlim : Tendsto (F.prob .neg j) atBot (nhds 1)) :
    Tendsto (fun N ↦ F.prob .neg j ((cumulativePDNF Z N).weights i j)) atTop (nhds 1) ∧
    Tendsto (fun N ↦ F.prob .absent j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) ∧
    Tendsto (fun N ↦ F.prob .pos j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) := by
  have hw := tendsto_cumulativeWeight_atBot hc hnonpos hinf
  have hneg : Tendsto (fun N ↦ F.prob .neg j ((cumulativePDNF Z N).weights i j)) atTop (nhds 1) :=
    hlim.comp hw
  have hsum_zero : Tendsto (fun N ↦ F.prob .absent j ((cumulativePDNF Z N).weights i j) +
      F.prob .pos j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) := by
    have heq : (fun N ↦ F.prob .absent j ((cumulativePDNF Z N).weights i j) +
        F.prob .pos j ((cumulativePDNF Z N).weights i j)) =
        fun N ↦ 1 - F.prob .neg j ((cumulativePDNF Z N).weights i j) := by
      ext N
      linarith [F.sum_eq_one j ((cumulativePDNF Z N).weights i j)]
    rw [heq]
    have hsub : Tendsto (fun N ↦ (1 : ℝ) - F.prob .neg j ((cumulativePDNF Z N).weights i j))
        atTop (nhds (1 - 1)) := tendsto_const_nhds.sub hneg
    simpa only [sub_self] using hsub
  have habs :
      Tendsto (fun N ↦ F.prob .absent j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
      (fun N ↦ F.nonneg .absent j _)
      (fun N ↦ le_add_of_nonneg_right (F.nonneg .pos j _))
  have hpos : Tendsto (fun N ↦ F.prob .pos j ((cumulativePDNF Z N).weights i j)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
      (fun N ↦ F.nonneg .pos j _)
      (fun N ↦ le_add_of_nonneg_left (F.nonneg .absent j _))
  exact ⟨hneg, habs, hpos⟩

end CumulativeEvidence

end Papers.arxiv_2603_11083
