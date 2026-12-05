module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. G. Patel, "A Class of algebras admitting
   infinitely many norm topologies", arXiv:2602.16404, https://arxiv.org/abs/2602.16404v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Papers.arxiv_2602_16404.ContinuousOperatorAlgebras

import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Product Extensions and Vanishing-Derivative Polynomial Algebras

This module formalizes Examples 3.3 and 3.4 from Section 3 of J. G. Patel, *A Class of algebras
admitting infinitely many norm topologies* (`arXiv:2602.16404v1`), under standard Lean axioms:

* The product extension `ZeroRightExt A` with multiplication $(a, \alpha)(b, \beta) = (ab, 0)$:
  a counterexample showing `ZeroRightExt HilbertOp` admits only a single equivalence class of
  algebra norms (`subsingleton_algebraNormClass_zeroRightExt_hilbertOp`), together with positive
  theorems for `ZeroRightExt A` when `A` has infinitely many norms and for the dual left-zero
  product `ZeroLeftExt E`.
* The vanishing-derivative polynomial subalgebra `vanishingDerivSubalgebra F n` of
  $\mathbb{F}[x]$ (for `[Field F] [CharZero F]`), identifying it with $x^n \mathbb{F}[x]$,
  computing $\mathcal{A}^2 = x^n \mathcal{A} = x^{2n} \mathbb{F}[x]$, and constructing an explicit
  basis for $\mathcal{A} / \mathcal{A}^2$ of dimension $n$.

## Main declarations

* `Papers.arxiv_2602_16404.ZeroRightExt` and `Papers.arxiv_2602_16404.ZeroLeftExt`:
  one-sided zero-multiplication extensions $\mathcal{A} \times \mathbb{C}$, counterexample
  `not_infinite_algebraNormClass_zeroRightExt_hilbertOp`, and positive results
  `infinite_algebraNormClass_zeroRightExt_of_infinite` and `infinite_algebraNormClass_zeroLeftExt`.
* `Papers.arxiv_2602_16404.vanishingDerivSubalgebra`,
  `Papers.arxiv_2602_16404.vanishingDerivQuotientBasis`, and
  `Papers.arxiv_2602_16404.finrank_quotient_squareSubmodule_vanishingDerivSubalgebra`:
  vanishing-derivative polynomial subalgebra, identification with $x^n \mathbb{F}[x]$, and exact
  codimension $n$ of $\mathcal{A}^2$ in $\mathcal{A}$.

## Source correspondence

* Section 3, Example 3.3 (repaired theorem and counterexample on $\mathcal{A} \times \mathbb{C}$):
  `ZeroRightExt`, `subsingleton_algebraNormClass_zeroRightExt_hilbertOp`,
  `not_infinite_algebraNormClass_zeroRightExt_hilbertOp`,
  `infinite_algebraNormClass_zeroRightExt_of_infinite`,
  `ZeroLeftExt`, `infinite_algebraNormClass_zeroLeftExt`.
* Section 3, Example 3.4 (polynomials with vanishing derivatives at $0$):
  `vanishingDerivSubalgebra`, `mem_vanishingDerivSubalgebra_iff_dvd`,
  `mem_squareSubmodule_vanishingDerivSubalgebra_iff`, `vanishingDerivQuotientBasis`,
  `finrank_quotient_squareSubmodule_vanishingDerivSubalgebra`.

## Formalization Notes

* In Section 3, Example 3.3, the claim that $\mathcal{A} \times \mathbb{C}$ with multiplication
  $(a, \alpha)(b, \beta) = (ab, 0)$ admits infinitely many algebra norms for every algebra
  $\mathcal{A}$ fails for $\mathcal{A} = \mathcal{B}(\ell^2(\mathbb{N}, \mathbb{C}))$
  (`subsingleton_algebraNormClass_zeroRightExt_hilbertOp`), whereas the statement holds when
  $\mathcal{A}$ itself admits infinitely many algebra-norm classes
  (`infinite_algebraNormClass_zeroRightExt_of_infinite`) or for the reversed product
  $(x, \alpha)(y, \beta) = (0, \alpha\beta)$ (`infinite_algebraNormClass_zeroLeftExt`).
* See `README.md#formalization-notes`.
-/

public section

open Filter Function Set
open scoped Topology NNReal ENNReal

namespace Papers.arxiv_2602_16404

/-! ### Example 3.3: Product extensions $\mathcal{A} \times \mathbb{C}$ -/

section ProductExtensions

/-- The product algebra $\mathcal{A} \times \mathbb{C}$ with coordinatewise linear operations and
multiplication $(a, \alpha)(b, \beta) = (ab, 0)$. -/
@[ext]
structure ZeroRightExt (A : Type*) where
  /-- First coordinate in `A`. -/
  fst : A
  /-- Second coordinate in `ℂ`. -/
  snd : ℂ

namespace ZeroRightExt

section Algebraic

variable {A : Type*}

/-- Auxiliary `AddCommGroup` structure on `ZeroRightExt A` (defined as a non-instance `abbrev` so
`instNonUnitalRing` provides the unique instance path). -/
abbrev addCommGroupAux [AddCommGroup A] : AddCommGroup (ZeroRightExt A) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := by
    exact ZeroRightExt.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := by exact ZeroRightExt.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := by exact ZeroRightExt.ext (add_zero x.fst) (add_zero x.snd)
  nsmul_zero x := by exact ZeroRightExt.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := by exact ZeroRightExt.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  neg_add_cancel x := by exact ZeroRightExt.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  zsmul_zero' x := by exact ZeroRightExt.ext (zero_smul ℤ x.fst) (zero_smul ℤ x.snd)
  zsmul_succ' n x := by
    exact ZeroRightExt.ext
      (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := by
    exact ZeroRightExt.ext
      (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  sub_eq_add_neg x y := by
    exact ZeroRightExt.ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  add_comm x y := by exact ZeroRightExt.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

instance (priority := 90) instNonUnitalRing [NonUnitalRing A] :
    NonUnitalRing (ZeroRightExt A) where
  __ := addCommGroupAux
  mul x y := ⟨x.fst * y.fst, 0⟩
  left_distrib x y z := by
    exact ZeroRightExt.ext (mul_add x.fst y.fst z.fst) (add_zero (0 : ℂ)).symm
  right_distrib x y z := by
    exact ZeroRightExt.ext (add_mul x.fst y.fst z.fst) (add_zero (0 : ℂ)).symm
  zero_mul x := by exact ZeroRightExt.ext (zero_mul x.fst) rfl
  mul_zero x := by exact ZeroRightExt.ext (mul_zero x.fst) rfl
  mul_assoc x y z := by exact ZeroRightExt.ext (mul_assoc x.fst y.fst z.fst) rfl

instance instModule [NonUnitalRing A] [Module ℂ A] : Module ℂ (ZeroRightExt A) where
  smul c x := ⟨c • x.fst, c • x.snd⟩
  one_smul x := by exact ZeroRightExt.ext (one_smul ℂ x.fst) (one_smul ℂ x.snd)
  mul_smul c d x := by exact ZeroRightExt.ext (mul_smul c d x.fst) (mul_smul c d x.snd)
  smul_zero c := by
    refine ZeroRightExt.ext ?_ ?_
    · exact smul_zero (A := A) c
    · exact smul_zero (A := ℂ) c
  smul_add c x y := by
    exact ZeroRightExt.ext (smul_add c x.fst y.fst) (smul_add c x.snd y.snd)
  add_smul c d x := by
    exact ZeroRightExt.ext (add_smul c d x.fst) (add_smul c d x.snd)
  zero_smul x := by
    refine ZeroRightExt.ext ?_ ?_
    · change (0 : ℂ) • x.fst = 0
      exact zero_smul ℂ x.fst
    · change (0 : ℂ) • x.snd = 0
      exact zero_smul ℂ x.snd

@[simp, grind =] theorem fst_zero [NonUnitalRing A] : (0 : ZeroRightExt A).fst = 0 := rfl
@[simp, grind =] theorem snd_zero [NonUnitalRing A] : (0 : ZeroRightExt A).snd = 0 := rfl
@[simp, grind =] theorem fst_add [NonUnitalRing A] (x y : ZeroRightExt A) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add [NonUnitalRing A] (x y : ZeroRightExt A) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg [NonUnitalRing A] (x : ZeroRightExt A) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg [NonUnitalRing A] (x : ZeroRightExt A) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub [NonUnitalRing A] (x y : ZeroRightExt A) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub [NonUnitalRing A] (x y : ZeroRightExt A) :
    (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_smul [NonUnitalRing A] [Module ℂ A] (c : ℂ) (x : ZeroRightExt A) :
    (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem snd_smul [NonUnitalRing A] [Module ℂ A] (c : ℂ) (x : ZeroRightExt A) :
    (c • x).snd = c • x.snd := rfl
@[simp, grind =] theorem fst_mul [NonUnitalRing A] (x y : ZeroRightExt A) :
    (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem snd_mul [NonUnitalRing A] (x y : ZeroRightExt A) :
    (x * y).snd = 0 := rfl

instance instIsScalarTower [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] :
    IsScalarTower ℂ (ZeroRightExt A) (ZeroRightExt A) where
  smul_assoc c x y := by
    apply ZeroRightExt.ext
    · exact smul_mul_assoc c x.fst y.fst
    · change 0 = c • (0 : ℂ)
      rw [smul_zero]

instance instSMulCommClass [NonUnitalRing A] [Module ℂ A] [SMulCommClass ℂ A A] :
    SMulCommClass ℂ (ZeroRightExt A) (ZeroRightExt A) where
  smul_comm c x y := by
    apply ZeroRightExt.ext
    · exact mul_smul_comm c x.fst y.fst |>.symm
    · change c • (0 : ℂ) = 0
      rw [smul_zero]

end Algebraic

section Normed

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A]

/-- Auxiliary `NormedAddCommGroup` structure on `ZeroRightExt A` via `‖(a, α)‖ = ‖a‖ + ‖α‖` (used
as a non-instance `abbrev` so `instNonUnitalNormedRing` provides the unique instance path). -/
noncomputable abbrev normedAddCommGroupAux : NormedAddCommGroup (ZeroRightExt A) :=
  let _ : AddCommGroup (ZeroRightExt A) := addCommGroupAux
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := ‖x.fst‖ + ‖x.snd‖
      map_zero' := by simp
      add_le' x y := by
        calc
          ‖x.fst + y.fst‖ + ‖x.snd + y.snd‖
              ≤ (‖x.fst‖ + ‖y.fst‖) + (‖x.snd‖ + ‖y.snd‖) :=
                add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ = (‖x.fst‖ + ‖x.snd‖) + (‖y.fst‖ + ‖y.snd‖) := by ring
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := by
        have h1 : ‖x.fst‖ ≤ 0 := (le_add_of_nonneg_right (norm_nonneg x.snd)).trans_eq hx
        have h2 : ‖x.snd‖ ≤ 0 := (le_add_of_nonneg_left (norm_nonneg x.fst)).trans_eq hx
        exact ZeroRightExt.ext (norm_le_zero_iff.mp h1) (norm_le_zero_iff.mp h2) }

noncomputable instance (priority := 200) instNonUnitalNormedRing :
    NonUnitalNormedRing (ZeroRightExt A) where
  __ := normedAddCommGroupAux
  mul x y := ⟨x.fst * y.fst, 0⟩
  left_distrib x y z := by
    exact ZeroRightExt.ext (mul_add x.fst y.fst z.fst) (add_zero (0 : ℂ)).symm
  right_distrib x y z := by
    exact ZeroRightExt.ext (add_mul x.fst y.fst z.fst) (add_zero (0 : ℂ)).symm
  zero_mul x := by exact ZeroRightExt.ext (zero_mul x.fst) rfl
  mul_zero x := by exact ZeroRightExt.ext (mul_zero x.fst) rfl
  mul_assoc x y z := by exact ZeroRightExt.ext (mul_assoc x.fst y.fst z.fst) rfl
  norm_mul_le x y := by
    change ‖x.fst * y.fst‖ + ‖(0 : ℂ)‖ ≤ (‖x.fst‖ + ‖x.snd‖) * (‖y.fst‖ + ‖y.snd‖)
    rw [norm_zero, add_zero]
    exact (norm_mul_le x.fst y.fst).trans
      (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))

omit [NormedSpace ℂ A] in
@[simp, grind =]
theorem norm_def (x : ZeroRightExt A) : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ := rfl

noncomputable instance instNormedSpace : NormedSpace ℂ (ZeroRightExt A) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, fst_smul, snd_smul, norm_smul, norm_smul, mul_add]

instance instCompleteSpace [CompleteSpace A] : CompleteSpace (ZeroRightExt A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hcauchy_fst : CauchySeq fun n ↦ (u n).fst := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm, norm_def] at hmn
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans_lt hmn
  have hcauchy_snd : CauchySeq fun n ↦ (u n).snd := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    rcases hu ε hε with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hmn := hN m hm n hn
    rw [dist_eq_norm, norm_def] at hmn
    rw [dist_eq_norm]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans_lt hmn
  rcases cauchySeq_tendsto_of_complete hcauchy_fst with ⟨a, ha⟩
  rcases cauchySeq_tendsto_of_complete hcauchy_snd with ⟨α, hα⟩
  refine ⟨⟨a, α⟩, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ha' := tendsto_iff_norm_sub_tendsto_zero.mp ha
  have hα' := tendsto_iff_norm_sub_tendsto_zero.mp hα
  simpa only [norm_def, fst_sub, snd_sub, add_zero] using ha'.add hα'

end Normed

end ZeroRightExt

private def restrictToHilbertOp (q : NonUnitalAlgebraNorm ℂ (ZeroRightExt HilbertOp)) :
    NonUnitalAlgebraNorm ℂ HilbertOp where
  toFun a := q ⟨a, 0⟩
  map_zero' := by
    rw [show (⟨0, 0⟩ : ZeroRightExt HilbertOp) = 0 by
        apply ZeroRightExt.ext <;> rfl,
      q.map_zero]
  add_le' a b := by
    rw [show (⟨a + b, 0⟩ : ZeroRightExt HilbertOp) = ⟨a, 0⟩ + ⟨b, 0⟩ by
      apply ZeroRightExt.ext
      · rw [ZeroRightExt.fst_add]
      · rw [ZeroRightExt.snd_add, add_zero]]
    exact q.map_add_le_add ⟨a, 0⟩ ⟨b, 0⟩
  neg' a := by
    rw [show (⟨-a, 0⟩ : ZeroRightExt HilbertOp) = -⟨a, 0⟩ by
      apply ZeroRightExt.ext
      · rw [ZeroRightExt.fst_neg]
      · rw [ZeroRightExt.snd_neg, neg_zero]]
    exact q.map_neg_eq_map ⟨a, 0⟩
  mul_le' a b := q.map_mul_le_mul ⟨a, 0⟩ ⟨b, 0⟩
  eq_zero_of_map_eq_zero' _ ha :=
    congrArg ZeroRightExt.fst (q.eq_zero_of_map_eq_zero ha)
  smul' c a := by
    rw [show (⟨c • a, 0⟩ : ZeroRightExt HilbertOp) = c • ⟨a, 0⟩ by
      apply ZeroRightExt.ext
      · rw [ZeroRightExt.fst_smul]
      · rw [ZeroRightExt.snd_smul, smul_zero]]
    exact q.map_smul_eq_mul c ⟨a, 0⟩

private theorem sameTopology_ofNormedSpace_zeroRightExt_hilbertOp
    (q : NonUnitalAlgebraNorm ℂ (ZeroRightExt HilbertOp)) :
    q.SameTopology (NonUnitalAlgebraNorm.ofNormedSpace ℂ (ZeroRightExt HilbertOp)) := by
  have hsame : (restrictToHilbertOp q).SameTopology
      (NonUnitalAlgebraNorm.ofNormedSpace ℂ HilbertOp) :=
    sameTopology_ofNormedSpace_hilbertOp (restrictToHilbertOp q)
  rcases (NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame) with ⟨h₁₂, h₂₁⟩
  rcases (NonUnitalAlgebraNorm.dominates_def _ _).mp h₁₂ with ⟨C₂, hC₂, hle₂⟩
  rcases (NonUnitalAlgebraNorm.dominates_def _ _).mp h₂₁ with ⟨C₁, hC₁, hle₁⟩
  have hq_le : ∀ a : HilbertOp, q ⟨a, 0⟩ ≤ C₂ * ‖a‖ := fun a ↦ by
    have h := hle₂ a
    rw [NonUnitalAlgebraNorm.ofNormedSpace_apply] at h
    exact h
  have hnorm_le : ∀ a : HilbertOp, ‖a‖ ≤ C₁ * q ⟨a, 0⟩ := fun a ↦ by
    have h := hle₁ a
    rw [NonUnitalAlgebraNorm.ofNormedSpace_apply] at h
    exact h
  have hdom_q : q.Dominates (NonUnitalAlgebraNorm.ofNormedSpace ℂ (ZeroRightExt HilbertOp)) := by
    let M : ℝ := max C₂ (q ⟨0, 1⟩ + 1)
    have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right C₂ _)
    rw [NonUnitalAlgebraNorm.dominates_def]
    refine ⟨M, hM_pos, fun x ↦ ?_⟩
    have hx_split : x = ⟨x.fst, 0⟩ + x.snd • ⟨(0 : HilbertOp), (1 : ℂ)⟩ := by
      apply ZeroRightExt.ext
      · rw [ZeroRightExt.fst_add, ZeroRightExt.fst_smul, smul_zero, add_zero]
      · rw [ZeroRightExt.snd_add, ZeroRightExt.snd_smul, smul_eq_mul, mul_one, zero_add]
    rw [NonUnitalAlgebraNorm.ofNormedSpace_apply, ZeroRightExt.norm_def]
    calc
      q x = q (⟨x.fst, 0⟩ + x.snd • ⟨(0 : HilbertOp), (1 : ℂ)⟩) := by rw [← hx_split]
      _ ≤ q ⟨x.fst, 0⟩ + q (x.snd • ⟨(0 : HilbertOp), (1 : ℂ)⟩) := q.map_add_le_add _ _
      _ = q ⟨x.fst, 0⟩ + ‖x.snd‖ * q ⟨(0 : HilbertOp), (1 : ℂ)⟩ := by
        rw [q.map_smul_eq_mul]
      _ ≤ C₂ * ‖x.fst‖ + ‖x.snd‖ * q ⟨(0 : HilbertOp), (1 : ℂ)⟩ :=
        add_le_add (hq_le x.fst) le_rfl
      _ ≤ M * ‖x.fst‖ + M * ‖x.snd‖ := by
        refine add_le_add
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)) ?_
        rw [mul_comm ‖x.snd‖]
        exact mul_le_mul_of_nonneg_right
          (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)) (norm_nonneg _)
      _ = M * (‖x.fst‖ + ‖x.snd‖) := by ring
  have hdom_norm : (NonUnitalAlgebraNorm.ofNormedSpace ℂ (ZeroRightExt HilbertOp)).Dominates q := by
    by_contra hnot
    have hseq : ∀ k : ℕ, ∃ x : ZeroRightExt HilbertOp,
        ‖x‖ = 1 ∧ ((k : ℝ) + 1) * q x < 1 := by
      intro k
      have hbad : ∃ y : ZeroRightExt HilbertOp, ((k : ℝ) + 1) * q y < ‖y‖ := by
        by_contra hok
        push Not at hok
        apply hnot
        rw [NonUnitalAlgebraNorm.dominates_def]
        exact ⟨(k : ℝ) + 1, by positivity, fun y ↦ by
          simpa [NonUnitalAlgebraNorm.ofNormedSpace_apply] using hok y⟩
      rcases hbad with ⟨y, hy⟩
      have hy_ne : y ≠ 0 := by
        intro h0
        rw [h0, norm_zero, q.map_zero, mul_zero] at hy
        exact lt_irrefl 0 hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      let x : ZeroRightExt HilbertOp := ((‖y‖⁻¹ : ℝ) : ℂ) • y
      have hx_norm : ‖x‖ = 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le),
          inv_mul_cancel₀ hy_pos.ne']
      have hx_q : ((k : ℝ) + 1) * q x < 1 := by
        rw [q.map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)]
        calc
          ((k : ℝ) + 1) * (‖y‖⁻¹ * q y) = ‖y‖⁻¹ * (((k : ℝ) + 1) * q y) := by ring
          _ < ‖y‖⁻¹ * ‖y‖ := mul_lt_mul_of_pos_left hy (inv_pos.mpr hy_pos)
          _ = 1 := inv_mul_cancel₀ hy_pos.ne'
      exact ⟨x, hx_norm, hx_q⟩
    choose x hx_norm hx_q using hseq
    have hq_tendsto : Tendsto (fun k : ℕ ↦ q (x k)) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ q.apply_nonneg (x k)) (fun k ↦ ?_)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
      have hlt : q (x k) < 1 / ((k : ℝ) + 1) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1), mul_comm]
        exact hx_q k
      exact hlt.le
    have hbdd_snd : ∀ k : ℕ, (x k).snd ∈ Metric.closedBall (0 : ℂ) 1 := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsum : ‖(x k).fst‖ + ‖(x k).snd‖ = 1 := by
        simpa [ZeroRightExt.norm_def] using hx_norm k
      linarith [norm_nonneg (x k).fst]
    rcases tendsto_subseq_of_bounded Metric.isBounded_closedBall hbdd_snd with
      ⟨α, _, φ, hφ_mono, hφ_lim⟩
    have hq_sub : Tendsto (fun k : ℕ ↦ q (x (φ k))) atTop (𝓝 0) :=
      hq_tendsto.comp hφ_mono.tendsto_atTop
    by_cases hα0 : α = 0
    · subst hα0
      have hfst_lim : Tendsto (fun k : ℕ ↦ q ⟨(x (φ k)).fst, 0⟩) atTop (𝓝 0) := by
        have htri : ∀ k : ℕ, q ⟨(x (φ k)).fst, 0⟩ ≤
            q (x (φ k)) + ‖(x (φ k)).snd‖ * q ⟨0, 1⟩ := by
          intro k
          have hsplit : (⟨(x (φ k)).fst, 0⟩ : ZeroRightExt HilbertOp) =
              x (φ k) - (x (φ k)).snd • ⟨(0 : HilbertOp), (1 : ℂ)⟩ := by
            apply ZeroRightExt.ext
            · rw [ZeroRightExt.fst_sub, ZeroRightExt.fst_smul, smul_zero, sub_zero]
            · rw [ZeroRightExt.snd_sub, ZeroRightExt.snd_smul, smul_eq_mul, mul_one, sub_self]
          rw [hsplit]
          calc
            q (x (φ k) - (x (φ k)).snd • ⟨(0 : HilbertOp), (1 : ℂ)⟩)
                ≤ q (x (φ k)) + q ((x (φ k)).snd • ⟨(0 : HilbertOp), (1 : ℂ)⟩) :=
                  q.map_sub_le_add _ _
            _ = q (x (φ k)) + ‖(x (φ k)).snd‖ * q ⟨(0 : HilbertOp), (1 : ℂ)⟩ := by
              rw [q.map_smul_eq_mul]
        have hrhs : Tendsto (fun k : ℕ ↦ q (x (φ k)) + ‖(x (φ k)).snd‖ * q ⟨0, 1⟩)
            atTop (𝓝 0) := by
          have hnorm_lim : Tendsto (fun k : ℕ ↦ ‖(x (φ k)).snd‖) atTop (𝓝 0) := by
            simpa only [Function.comp_apply, norm_zero] using hφ_lim.norm
          simpa using hq_sub.add (hnorm_lim.mul_const (q ⟨(0 : HilbertOp), (1 : ℂ)⟩))
        exact squeeze_zero (fun k ↦ q.apply_nonneg _) htri hrhs
      have hnorm_fst_lim : Tendsto (fun k : ℕ ↦ ‖(x (φ k)).fst‖) atTop (𝓝 0) := by
        have hrhs : Tendsto (fun k : ℕ ↦ C₁ * q ⟨(x (φ k)).fst, 0⟩) atTop (𝓝 0) := by
          simpa using hfst_lim.const_mul C₁
        exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hnorm_le (x (φ k)).fst) hrhs
      have hnorm_sum_lim :
          Tendsto (fun k : ℕ ↦ ‖(x (φ k)).fst‖ + ‖(x (φ k)).snd‖) atTop (𝓝 0) := by
        have hnorm_snd_lim : Tendsto (fun k : ℕ ↦ ‖(x (φ k)).snd‖) atTop (𝓝 0) := by
          simpa only [Function.comp_apply, norm_zero] using hφ_lim.norm
        simpa using hnorm_fst_lim.add hnorm_snd_lim
      have hconst1 : Tendsto (fun k : ℕ ↦ ‖(x (φ k)).fst‖ + ‖(x (φ k)).snd‖) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr fun k ↦ ?_
        simpa [ZeroRightExt.norm_def] using (hx_norm (φ k)).symm
      exact zero_ne_one (tendsto_nhds_unique hnorm_sum_lim hconst1)
    · have hev_ne : ∀ᶠ k in atTop, (x (φ k)).snd ≠ 0 :=
        hφ_lim.eventually_ne hα0
      let b : ℕ → HilbertOp := fun k ↦ (-(x (φ k)).snd)⁻¹ • (x (φ k)).fst
      have hqb_lim : Tendsto (fun k : ℕ ↦ q ⟨b k, -1⟩) atTop (𝓝 0) := by
        have hev_eq : (fun k : ℕ ↦ q ⟨b k, -1⟩) =ᶠ[atTop]
            fun k : ℕ ↦ ‖(-(x (φ k)).snd)⁻¹‖ * q (x (φ k)) := by
          refine hev_ne.mono fun k hk ↦ ?_
          have hsmul : (⟨b k, -1⟩ : ZeroRightExt HilbertOp) =
              (-(x (φ k)).snd)⁻¹ • x (φ k) := by
            apply ZeroRightExt.ext
            · rw [ZeroRightExt.fst_smul]
            · rw [ZeroRightExt.snd_smul, smul_eq_mul, inv_neg, neg_mul,
                inv_mul_cancel₀ hk]
          change q ⟨b k, -1⟩ = ‖(-(x (φ k)).snd)⁻¹‖ * q (x (φ k))
          rw [hsmul, q.map_smul_eq_mul]
        have hlim_inv : Tendsto (fun k : ℕ ↦ ‖(-(x (φ k)).snd)⁻¹‖) atTop (𝓝 ‖(-α)⁻¹‖) := by
          exact (((hφ_lim.neg).inv₀ (neg_ne_zero.mpr hα0)).norm)
        have hprod : Tendsto (fun k : ℕ ↦ ‖(-(x (φ k)).snd)⁻¹‖ * q (x (φ k))) atTop (𝓝 0) := by
          simpa using hlim_inv.mul hq_sub
        exact hprod.congr' hev_eq.symm
      have hcauchy_b : CauchySeq b := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hball := Metric.tendsto_nhds.mp hqb_lim (ε / (2 * C₁)) (by positivity)
        rw [eventually_atTop] at hball
        rcases hball with ⟨N, hN⟩
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hm' : q ⟨b m, -1⟩ < ε / (2 * C₁) := by
          simpa [Real.dist_0_eq_abs, abs_of_nonneg (q.apply_nonneg _)] using hN m hm
        have hn' : q ⟨b n, -1⟩ < ε / (2 * C₁) := by
          simpa [Real.dist_0_eq_abs, abs_of_nonneg (q.apply_nonneg _)] using hN n hn
        have hdiff_eq : (⟨b m - b n, 0⟩ : ZeroRightExt HilbertOp) =
            ⟨b m, -1⟩ - ⟨b n, -1⟩ := by
          ext <;> simp
        have hq_diff : q ⟨b m - b n, 0⟩ ≤ q ⟨b m, -1⟩ + q ⟨b n, -1⟩ := by
          rw [hdiff_eq]
          exact q.map_sub_le_add _ _
        calc
          dist (b m) (b n) = ‖b m - b n‖ := dist_eq_norm _ _
          _ ≤ C₁ * q ⟨b m - b n, 0⟩ := hnorm_le _
          _ ≤ C₁ * (q ⟨b m, -1⟩ + q ⟨b n, -1⟩) := mul_le_mul_of_nonneg_left hq_diff hC₁.le
          _ < C₁ * (ε / (2 * C₁) + ε / (2 * C₁)) := by
            gcongr
          _ = ε := by
            field_simp [hC₁.ne']
            ring
      rcases cauchySeq_tendsto_of_complete hcauchy_b with ⟨b₀, hb₀⟩
      have hb₀_lim : Tendsto (fun k : ℕ ↦ q ⟨b k - b₀, 0⟩) atTop (𝓝 0) := by
        have hnorm_lim : Tendsto (fun k : ℕ ↦ C₂ * ‖b k - b₀‖) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hb₀).const_mul C₂
        exact squeeze_zero (fun k ↦ q.apply_nonneg _) (fun k ↦ hq_le (b k - b₀)) hnorm_lim
      have hq_lim0 : Tendsto (fun _ : ℕ ↦ q ⟨b₀, -1⟩) atTop (𝓝 0) := by
        have hle : ∀ k : ℕ, q ⟨b₀, -1⟩ ≤ q ⟨b k, -1⟩ + q ⟨b k - b₀, 0⟩ := by
          intro k
          have heq : (⟨b₀, -1⟩ : ZeroRightExt HilbertOp) =
              ⟨b k, -1⟩ - ⟨b k - b₀, 0⟩ := by
            ext <;> simp
          rw [heq]
          exact q.map_sub_le_add _ _
        have hsum_lim : Tendsto (fun k : ℕ ↦ q ⟨b k, -1⟩ + q ⟨b k - b₀, 0⟩) atTop (𝓝 0) := by
          simpa using hqb_lim.add hb₀_lim
        exact squeeze_zero (fun _ ↦ q.apply_nonneg _) hle hsum_lim
      have hq_eq0 : q ⟨b₀, -1⟩ = 0 := tendsto_nhds_unique tendsto_const_nhds hq_lim0
      have hpair_eq0 : (⟨b₀, -1⟩ : ZeroRightExt HilbertOp) = 0 :=
        q.eq_zero_of_map_eq_zero hq_eq0
      have h1 : (-1 : ℂ) = 0 := congrArg ZeroRightExt.snd hpair_eq0
      exact absurd h1 (by norm_num)
  exact NonUnitalAlgebraNorm.sameTopology_iff_dominates.mpr ⟨hdom_q, hdom_norm⟩

/-- `ZeroRightExt HilbertOp` admits only a single topological equivalence class of algebra norms. -/
theorem subsingleton_algebraNormClass_zeroRightExt_hilbertOp :
    Subsingleton (AlgebraNormClass ℂ (ZeroRightExt HilbertOp)) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  rcases NonUnitalAlgebraNorm.exists_rep_toClass c₁ with ⟨q₁, rfl⟩
  rcases NonUnitalAlgebraNorm.exists_rep_toClass c₂ with ⟨q₂, rfl⟩
  rw [NonUnitalAlgebraNorm.toClass_eq_iff]
  exact (sameTopology_ofNormedSpace_zeroRightExt_hilbertOp q₁).trans
    (sameTopology_ofNormedSpace_zeroRightExt_hilbertOp q₂).symm

/-- Counterexample showing `ZeroRightExt A` need not admit infinitely many algebra norm
topologies when `A` itself has a unique algebra norm topology (here `A = HilbertOp`). -/
theorem not_infinite_algebraNormClass_zeroRightExt_hilbertOp :
    ¬ Infinite (AlgebraNormClass ℂ (ZeroRightExt HilbertOp)) := by
  have _ : Subsingleton (AlgebraNormClass ℂ (ZeroRightExt HilbertOp)) :=
    subsingleton_algebraNormClass_zeroRightExt_hilbertOp
  exact not_infinite_iff_finite.mpr inferInstance

/-- Positive repaired theorem for `ZeroRightExt`: if `A` admits infinitely many algebra norm
equivalence classes, then `ZeroRightExt A` also admits infinitely many algebra norm equivalence
classes. -/
theorem infinite_algebraNormClass_zeroRightExt_of_infinite {A : Type*}
    [NonUnitalRing A] [Module ℂ A] (_ : Infinite (AlgebraNormClass ℂ A)) :
    Infinite (AlgebraNormClass ℂ (ZeroRightExt A)) := by
  let extendNorm : NonUnitalAlgebraNorm ℂ A → NonUnitalAlgebraNorm ℂ (ZeroRightExt A) :=
    fun p ↦
      { toFun x := p x.fst + ‖x.snd‖
        map_zero' := by simp
        add_le' x y := by
          calc
            p (x.fst + y.fst) + ‖x.snd + y.snd‖
                ≤ (p x.fst + p y.fst) + (‖x.snd‖ + ‖y.snd‖) :=
                  add_le_add (p.map_add_le_add _ _) (norm_add_le _ _)
            _ = (p x.fst + ‖x.snd‖) + (p y.fst + ‖y.snd‖) := by ring
        neg' x := by simp [p.map_neg_eq_map]
        mul_le' x y := by
          change p (x.fst * y.fst) + ‖(0 : ℂ)‖ ≤ (p x.fst + ‖x.snd‖) * (p y.fst + ‖y.snd‖)
          rw [norm_zero, add_zero]
          exact (p.map_mul_le_mul x.fst y.fst).trans
            (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _))
              (le_add_of_nonneg_right (norm_nonneg _)) (p.apply_nonneg _)
              (add_nonneg (p.apply_nonneg _) (norm_nonneg _)))
        eq_zero_of_map_eq_zero' x hx := by
          have h1 : p x.fst ≤ 0 := (le_add_of_nonneg_right (norm_nonneg x.snd)).trans_eq hx
          have h2 : ‖x.snd‖ ≤ 0 := (le_add_of_nonneg_left (p.apply_nonneg x.fst)).trans_eq hx
          exact ZeroRightExt.ext
            (p.eq_zero_of_map_eq_zero (le_antisymm h1 (p.apply_nonneg _)))
            (norm_le_zero_iff.mp h2)
        smul' c (x : ZeroRightExt A) := by
          rw [ZeroRightExt.fst_smul, ZeroRightExt.snd_smul, p.map_smul_eq_mul, norm_smul, mul_add] }
  let mapCls : AlgebraNormClass ℂ A → AlgebraNormClass ℂ (ZeroRightExt A) :=
    NonUnitalAlgebraNorm.mapClass (B := ZeroRightExt A) extendNorm fun p₁ p₂ hsame ↦ by
      rcases NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hsame with ⟨h₁₂, h₂₁⟩
      rcases (NonUnitalAlgebraNorm.dominates_def p₁ p₂).mp h₁₂ with ⟨C₁, hC₁, h₁⟩
      rcases (NonUnitalAlgebraNorm.dominates_def p₂ p₁).mp h₂₁ with ⟨C₂, hC₂, h₂⟩
      rw [NonUnitalAlgebraNorm.sameTopology_iff_dominates,
        NonUnitalAlgebraNorm.dominates_def, NonUnitalAlgebraNorm.dominates_def]
      refine ⟨⟨max C₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
          fun (x : ZeroRightExt A) ↦ ?_⟩,
        ⟨max C₂ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
          fun (x : ZeroRightExt A) ↦ ?_⟩⟩
      · calc
          extendNorm p₁ x = p₁ x.fst + ‖x.snd‖ := rfl
          _ ≤ C₁ * p₂ x.fst + ‖x.snd‖ := add_le_add (h₁ x.fst) le_rfl
          _ ≤ max C₁ 1 * p₂ x.fst + max C₁ 1 * ‖x.snd‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (p₂.apply_nonneg _))
              (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
          _ = max C₁ 1 * extendNorm p₂ x := by
            change max C₁ 1 * p₂ x.fst + max C₁ 1 * ‖x.snd‖ = max C₁ 1 * (p₂ x.fst + ‖x.snd‖)
            ring
      · calc
          extendNorm p₂ x = p₂ x.fst + ‖x.snd‖ := rfl
          _ ≤ C₂ * p₁ x.fst + ‖x.snd‖ := add_le_add (h₂ x.fst) le_rfl
          _ ≤ max C₂ 1 * p₁ x.fst + max C₂ 1 * ‖x.snd‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (p₁.apply_nonneg _))
              (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
          _ = max C₂ 1 * extendNorm p₁ x := by
            change max C₂ 1 * p₁ x.fst + max C₂ 1 * ‖x.snd‖ = max C₂ 1 * (p₁ x.fst + ‖x.snd‖)
            ring
  refine Infinite.of_injective mapCls fun c₁ c₂ hc ↦ ?_
  rcases NonUnitalAlgebraNorm.exists_rep_toClass c₁ with ⟨p₁, rfl⟩
  rcases NonUnitalAlgebraNorm.exists_rep_toClass c₂ with ⟨p₂, rfl⟩
  simp only [mapCls, NonUnitalAlgebraNorm.mapClass_toClass,
    NonUnitalAlgebraNorm.toClass_eq_iff] at hc
  rcases NonUnitalAlgebraNorm.sameTopology_iff_dominates.mp hc with ⟨h₁₂, h₂₁⟩
  rcases (NonUnitalAlgebraNorm.dominates_def _ _).mp h₁₂ with ⟨C₁, hC₁, h₁⟩
  rcases (NonUnitalAlgebraNorm.dominates_def _ _).mp h₂₁ with ⟨C₂, hC₂, h₂⟩
  rw [NonUnitalAlgebraNorm.toClass_eq_iff, NonUnitalAlgebraNorm.sameTopology_iff_dominates,
    NonUnitalAlgebraNorm.dominates_def, NonUnitalAlgebraNorm.dominates_def]
  refine ⟨⟨C₁, hC₁, fun a ↦ ?_⟩, ⟨C₂, hC₂, fun a ↦ ?_⟩⟩
  · have ha := h₁ ⟨a, 0⟩
    change p₁ a + ‖(0 : ℂ)‖ ≤ C₁ * (p₂ a + ‖(0 : ℂ)‖) at ha
    simpa using ha
  · have ha := h₂ ⟨a, 0⟩
    change p₂ a + ‖(0 : ℂ)‖ ≤ C₂ * (p₁ a + ‖(0 : ℂ)‖) at ha
    simpa using ha

/-- The dual product algebra `E × ℂ` with coordinatewise linear operations and multiplication
`(x, α)(y, β) = (0, α * β)` (putting the zero multiplication on the first factor). -/
@[ext]
structure ZeroLeftExt (E : Type*) where
  /-- First coordinate in `E`. -/
  fst : E
  /-- Second coordinate in `ℂ`. -/
  snd : ℂ

namespace ZeroLeftExt

section Algebraic

variable {E : Type*}

/-- Auxiliary `AddCommGroup` structure on `ZeroLeftExt E` (defined as a non-instance `abbrev` so
`instNonUnitalCommRing` provides the unique instance path). -/
abbrev addCommGroupAux [AddCommGroup E] : AddCommGroup (ZeroLeftExt E) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  add_assoc x y z := by
    exact ZeroLeftExt.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := by exact ZeroLeftExt.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := by exact ZeroLeftExt.ext (add_zero x.fst) (add_zero x.snd)
  nsmul_zero x := by exact ZeroLeftExt.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := by exact ZeroLeftExt.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  neg_add_cancel x := by exact ZeroLeftExt.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  zsmul_zero' x := by exact ZeroLeftExt.ext (zero_smul ℤ x.fst) (zero_smul ℤ x.snd)
  zsmul_succ' n x := by
    exact ZeroLeftExt.ext
      (SubNegMonoid.zsmul_succ' n x.fst) (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := by
    exact ZeroLeftExt.ext
      (SubNegMonoid.zsmul_neg' n x.fst) (SubNegMonoid.zsmul_neg' n x.snd)
  sub_eq_add_neg x y := by
    exact ZeroLeftExt.ext (sub_eq_add_neg x.fst y.fst) (sub_eq_add_neg x.snd y.snd)
  add_comm x y := by exact ZeroLeftExt.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

instance (priority := 90) instNonUnitalCommRing [AddCommGroup E] :
    NonUnitalCommRing (ZeroLeftExt E) where
  __ := addCommGroupAux
  mul x y := ⟨0, x.snd * y.snd⟩
  left_distrib x y z := by
    exact ZeroLeftExt.ext (add_zero (0 : E)).symm (mul_add x.snd y.snd z.snd)
  right_distrib x y z := by
    exact ZeroLeftExt.ext (add_zero (0 : E)).symm (add_mul x.snd y.snd z.snd)
  zero_mul x := by exact ZeroLeftExt.ext rfl (zero_mul x.snd)
  mul_zero x := by exact ZeroLeftExt.ext rfl (mul_zero x.snd)
  mul_assoc x y z := by exact ZeroLeftExt.ext rfl (mul_assoc x.snd y.snd z.snd)
  mul_comm x y := by exact ZeroLeftExt.ext rfl (mul_comm x.snd y.snd)

instance instModule [AddCommGroup E] [Module ℂ E] : Module ℂ (ZeroLeftExt E) where
  smul c x := ⟨c • x.fst, c • x.snd⟩
  one_smul x := by exact ZeroLeftExt.ext (one_smul ℂ x.fst) (one_smul ℂ x.snd)
  mul_smul c d x := by exact ZeroLeftExt.ext (mul_smul c d x.fst) (mul_smul c d x.snd)
  smul_zero c := by
    refine ZeroLeftExt.ext ?_ ?_
    · exact smul_zero (A := E) c
    · exact smul_zero (A := ℂ) c
  smul_add c x y := by
    exact ZeroLeftExt.ext (smul_add c x.fst y.fst) (smul_add c x.snd y.snd)
  add_smul c d x := by
    exact ZeroLeftExt.ext (add_smul c d x.fst) (add_smul c d x.snd)
  zero_smul x := by
    refine ZeroLeftExt.ext ?_ ?_
    · change (0 : ℂ) • x.fst = 0
      exact zero_smul ℂ x.fst
    · change (0 : ℂ) • x.snd = 0
      exact zero_smul ℂ x.snd

@[simp, grind =] theorem fst_zero [AddCommGroup E] : (0 : ZeroLeftExt E).fst = 0 := rfl
@[simp, grind =] theorem snd_zero [AddCommGroup E] : (0 : ZeroLeftExt E).snd = 0 := rfl
@[simp, grind =] theorem fst_add [AddCommGroup E] (x y : ZeroLeftExt E) :
    (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add [AddCommGroup E] (x y : ZeroLeftExt E) :
    (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg [AddCommGroup E] (x : ZeroLeftExt E) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg [AddCommGroup E] (x : ZeroLeftExt E) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub [AddCommGroup E] (x y : ZeroLeftExt E) :
    (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub [AddCommGroup E] (x y : ZeroLeftExt E) :
    (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem fst_smul [AddCommGroup E] [Module ℂ E] (c : ℂ) (x : ZeroLeftExt E) :
    (c • x).fst = c • x.fst := rfl
@[simp, grind =] theorem snd_smul [AddCommGroup E] [Module ℂ E] (c : ℂ) (x : ZeroLeftExt E) :
    (c • x).snd = c • x.snd := rfl
@[simp, grind =] theorem fst_mul [AddCommGroup E] (x y : ZeroLeftExt E) :
    (x * y).fst = 0 := rfl
@[simp, grind =] theorem snd_mul [AddCommGroup E] (x y : ZeroLeftExt E) :
    (x * y).snd = x.snd * y.snd := rfl

instance instIsScalarTower [AddCommGroup E] [Module ℂ E] :
    IsScalarTower ℂ (ZeroLeftExt E) (ZeroLeftExt E) where
  smul_assoc c x y := by
    apply ZeroLeftExt.ext
    · change 0 = c • (0 : E)
      rw [smul_zero]
    · exact smul_mul_assoc c x.snd y.snd

instance instSMulCommClass [AddCommGroup E] [Module ℂ E] :
    SMulCommClass ℂ (ZeroLeftExt E) (ZeroLeftExt E) where
  smul_comm c x y := by
    apply ZeroLeftExt.ext
    · change c • (0 : E) = 0
      rw [smul_zero]
    · exact mul_smul_comm c x.snd y.snd |>.symm

end Algebraic

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Auxiliary `NormedAddCommGroup` structure on `ZeroLeftExt E` via `‖(x, α)‖ = ‖x‖ + ‖α‖` (used
as a non-instance `abbrev` so `instNonUnitalNormedCommRing` provides the unique instance path). -/
noncomputable abbrev normedAddCommGroupAux : NormedAddCommGroup (ZeroLeftExt E) :=
  let _ : AddCommGroup (ZeroLeftExt E) := addCommGroupAux
  AddGroupNorm.toNormedAddCommGroup
    { toFun x := ‖x.fst‖ + ‖x.snd‖
      map_zero' := by simp
      add_le' x y := by
        calc
          ‖x.fst + y.fst‖ + ‖x.snd + y.snd‖
              ≤ (‖x.fst‖ + ‖y.fst‖) + (‖x.snd‖ + ‖y.snd‖) :=
                add_le_add (norm_add_le _ _) (norm_add_le _ _)
          _ = (‖x.fst‖ + ‖x.snd‖) + (‖y.fst‖ + ‖y.snd‖) := by ring
      neg' x := by simp
      eq_zero_of_map_eq_zero' x hx := by
        have h1 : ‖x.fst‖ ≤ 0 := (le_add_of_nonneg_right (norm_nonneg x.snd)).trans_eq hx
        have h2 : ‖x.snd‖ ≤ 0 := (le_add_of_nonneg_left (norm_nonneg x.fst)).trans_eq hx
        exact ZeroLeftExt.ext (norm_le_zero_iff.mp h1) (norm_le_zero_iff.mp h2) }

noncomputable instance (priority := 200) instNonUnitalNormedCommRing :
    NonUnitalNormedCommRing (ZeroLeftExt E) where
  __ := normedAddCommGroupAux
  mul x y := ⟨0, x.snd * y.snd⟩
  left_distrib x y z := by
    exact ZeroLeftExt.ext (add_zero (0 : E)).symm (mul_add x.snd y.snd z.snd)
  right_distrib x y z := by
    exact ZeroLeftExt.ext (add_zero (0 : E)).symm (add_mul x.snd y.snd z.snd)
  zero_mul x := by exact ZeroLeftExt.ext rfl (zero_mul x.snd)
  mul_zero x := by exact ZeroLeftExt.ext rfl (mul_zero x.snd)
  mul_assoc x y z := by exact ZeroLeftExt.ext rfl (mul_assoc x.snd y.snd z.snd)
  mul_comm x y := by exact ZeroLeftExt.ext rfl (mul_comm x.snd y.snd)
  norm_mul_le x y := by
    change ‖(0 : E)‖ + ‖x.snd * y.snd‖ ≤ (‖x.fst‖ + ‖x.snd‖) * (‖y.fst‖ + ‖y.snd‖)
    rw [norm_zero, zero_add, norm_mul]
    exact mul_le_mul (le_add_of_nonneg_left (norm_nonneg _))
      (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))

omit [NormedSpace ℂ E] in
@[simp, grind =]
theorem norm_def (x : ZeroLeftExt E) : ‖x‖ = ‖x.fst‖ + ‖x.snd‖ := rfl

noncomputable instance instNormedSpace : NormedSpace ℂ (ZeroLeftExt E) where
  norm_smul_le c x := by
    rw [norm_def, norm_def, fst_smul, snd_smul, norm_smul, norm_smul, mul_add]

end Normed

end ZeroLeftExt

/-- In `ZeroLeftExt E`, if `E` is infinite-dimensional over `ℂ`, then the square submodule
$\mathcal{A}^2$ has infinite codimension. -/
theorem not_module_finite_quotient_squareSubmodule_zeroLeftExt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hinf : ¬ FiniteDimensional ℂ E) :
    ¬ Module.Finite ℂ (ZeroLeftExt E ⧸ squareSubmodule ℂ (ZeroLeftExt E)) := by
  intro _
  let S := squareSubmodule ℂ (ZeroLeftExt E)
  let fstMap : ZeroLeftExt E →ₗ[ℂ] E :=
    { toFun x := x.fst
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hker : S ≤ LinearMap.ker fstMap := by
    rw [squareSubmodule_le_ker_iff]
    intro _ _
    rfl
  let lift : (ZeroLeftExt E ⧸ S) →ₗ[ℂ] E := S.liftQ fstMap hker
  have hsurj : Surjective lift := fun u ↦ ⟨S.mkQ ⟨u, 0⟩, rfl⟩
  exact hinf (Module.Finite.of_surjective lift hsurj)

/-- For any infinite-dimensional normed space `E`, the dual extension `ZeroLeftExt E` admits
infinitely many topological equivalence classes of algebra norms. -/
theorem infinite_algebraNormClass_zeroLeftExt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (hinf : ¬ FiniteDimensional ℂ E) :
    Infinite (AlgebraNormClass ℂ (ZeroLeftExt E)) :=
  infinite_algebraNormClass_of_infinite_codim
    (not_module_finite_quotient_squareSubmodule_zeroLeftExt hinf)

end ProductExtensions

/-! ### Example 3.4: Vanishing-derivative polynomial subalgebra -/

section VanishingDerivPolynomial

private theorem iterate_derivative_add {R : Type*} [Semiring R] (k : ℕ) (p q : Polynomial R) :
    (Polynomial.derivative)^[k] (p + q) =
      (Polynomial.derivative)^[k] p + (Polynomial.derivative)^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, Polynomial.derivative_add, ih]

/-- The non-unital subalgebra of `Polynomial F` consisting of polynomials whose first `n`
formal derivatives vanish at `0`. Over a field of characteristic zero, this coincides with
`X ^ n * F[X]`. -/
def vanishingDerivSubalgebra (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    NonUnitalSubalgebra F (Polynomial F) where
  carrier := {p : Polynomial F | ∀ i < n, ((Polynomial.derivative)^[i] p).eval 0 = 0}
  add_mem' {p q} hp hq i hi := by
    change ((Polynomial.derivative)^[i] (p + q)).eval 0 = 0
    rw [iterate_derivative_add, Polynomial.eval_add, hp i hi, hq i hi, add_zero]
  zero_mem' i _ := by
    change ((Polynomial.derivative)^[i] 0).eval 0 = 0
    rw [Polynomial.iterate_derivative_zero, Polynomial.eval_zero]
  mul_mem' {p q} hp hq i hi := by
    have hcoeff : ∀ r : Polynomial F,
        (∀ j < n, ((Polynomial.derivative)^[j] r).eval 0 = 0) →
        ∀ j < n, r.coeff j = 0 := by
      intro r hr j hj
      have hj0 := hr j hj
      rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
        nsmul_eq_mul] at hj0
      have hfac : (Nat.descFactorial j j : F) ≠ 0 := by
        rw [Nat.descFactorial_self]
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      exact (mul_eq_zero.mp hj0).resolve_left hfac
    have hpdvd : Polynomial.X ^ n ∣ p := Polynomial.X_pow_dvd_iff.mpr (hcoeff p hp)
    have hpq_dvd : Polynomial.X ^ n ∣ p * q := dvd_mul_of_dvd_left hpdvd q
    have hpq_coeff := Polynomial.X_pow_dvd_iff.mp hpq_dvd i hi
    change ((Polynomial.derivative)^[i] (p * q)).eval 0 = 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      nsmul_eq_mul, hpq_coeff, mul_zero]
  smul_mem' c {p} hp i hi := by
    change ((Polynomial.derivative)^[i] (c • p)).eval 0 = 0
    rw [Polynomial.iterate_derivative_smul, Polynomial.eval_smul, hp i hi, smul_zero]

@[simp, grind =]
theorem mem_vanishingDerivSubalgebra_iff {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {p : Polynomial F} :
    p ∈ vanishingDerivSubalgebra F n ↔
      ∀ i < n, ((Polynomial.derivative)^[i] p).eval 0 = 0 :=
  Iff.rfl

/-- Over a field of characteristic zero, a polynomial lies in `vanishingDerivSubalgebra F n` if
and only if it is divisible by `X ^ n`. -/
theorem mem_vanishingDerivSubalgebra_iff_dvd {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {p : Polynomial F} :
    p ∈ vanishingDerivSubalgebra F n ↔ Polynomial.X ^ n ∣ p := by
  rw [mem_vanishingDerivSubalgebra_iff, Polynomial.X_pow_dvd_iff]
  constructor
  · intro hp i hi
    have hi0 := hp i hi
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      nsmul_eq_mul] at hi0
    have hfac : (Nat.descFactorial i i : F) ≠ 0 := by
      rw [Nat.descFactorial_self]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    exact (mul_eq_zero.mp hi0).resolve_left hfac
  · intro hp i hi
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add,
      nsmul_eq_mul, hp i hi, mul_zero]

/-- A polynomial belongs to `vanishingDerivSubalgebra F n` if and only if it has the form
`X ^ n * q` for some `q : Polynomial F`. -/
theorem mem_vanishingDerivSubalgebra_iff_exists {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {p : Polynomial F} :
    p ∈ vanishingDerivSubalgebra F n ↔ ∃ q : Polynomial F, p = Polynomial.X ^ n * q := by
  rw [mem_vanishingDerivSubalgebra_iff_dvd]
  rfl

/-- For `n ≥ 1`, the unit polynomial `1` does not belong to `vanishingDerivSubalgebra F n`. -/
theorem one_notMem_vanishingDerivSubalgebra {F : Type*} [Field F] [CharZero F]
    {n : ℕ} (hn : 1 ≤ n) :
    (1 : Polynomial F) ∉ vanishingDerivSubalgebra F n := by
  rw [mem_vanishingDerivSubalgebra_iff]
  intro h
  have h0 := h 0 hn
  simp at h0

private theorem coe_finset_sum_vanishingDeriv {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → vanishingDerivSubalgebra F n) :
    ((∑ i ∈ s, f i : vanishingDerivSubalgebra F n) : Polynomial F) =
      ∑ i ∈ s, (f i : Polynomial F) :=
  map_sum (vanishingDerivSubalgebra F n).subtype f s

private theorem coe_sub_vanishingDeriv {F : Type*} [Field F] [CharZero F] {n : ℕ}
    (p q : vanishingDerivSubalgebra F n) :
    ((p - q : vanishingDerivSubalgebra F n) : Polynomial F) =
      (p : Polynomial F) - (q : Polynomial F) :=
  rfl

/-- For every `n : ℕ`, `vanishingDerivSubalgebra F n` is infinite-dimensional over `F`. -/
theorem not_finiteDimensional_vanishingDerivSubalgebra (F : Type*) [Field F] [CharZero F]
    (n : ℕ) : ¬ FiniteDimensional F (vanishingDerivSubalgebra F n) := by
  intro _
  let N : ℕ := Module.finrank F (vanishingDerivSubalgebra F n) + 1
  let v : Fin N → vanishingDerivSubalgebra F n := fun i ↦
    ⟨Polynomial.X ^ (n + i.1), by
      rw [mem_vanishingDerivSubalgebra_iff_dvd, pow_add]
      exact dvd_mul_right _ _⟩
  let incl : (Fin N → F) →ₗ[F] vanishingDerivSubalgebra F n :=
    { toFun w := ∑ i : Fin N, w i • v i
      map_add' w₁ w₂ := by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' c w := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
  have hinj : Injective incl := by
    intro w₁ w₂ hw
    funext i
    have hcoeff : ((incl w₁ : vanishingDerivSubalgebra F n) : Polynomial F).coeff (n + i.1) =
        ((incl w₂ : vanishingDerivSubalgebra F n) : Polynomial F).coeff (n + i.1) :=
      congrArg (fun p : vanishingDerivSubalgebra F n ↦ (p : Polynomial F).coeff (n + i.1)) hw
    have hsum_coeff : ∀ w : Fin N → F,
        ((incl w : vanishingDerivSubalgebra F n) : Polynomial F).coeff (n + i.1) = w i := by
      intro w
      dsimp [incl]
      rw [coe_finset_sum_vanishingDeriv, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · simp [v]
      · intro j _ hji
        have hne : n + j.1 ≠ n + i.1 := by
          intro heq
          exact hji (Fin.ext (add_left_cancel heq))
        have hcoeff0 : (v j : Polynomial F).coeff (n + i.1) = 0 := by
          change (Polynomial.X ^ (n + j.1) : Polynomial F).coeff (n + i.1) = 0
          rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm]
        simp [hcoeff0]
      · intro hi_mem
        exact (hi_mem (Finset.mem_univ i)).elim
    rw [hsum_coeff w₁, hsum_coeff w₂] at hcoeff
    exact hcoeff
  have hle : Module.finrank F (Fin N → F) ≤ Module.finrank F (vanishingDerivSubalgebra F n) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_fin_fun] at hle
  omega

private theorem mem_squareSubmodule_vanishingDerivSubalgebra_iff_dvd_two_mul
    {F : Type*} [Field F] [CharZero F] {n : ℕ} {p : vanishingDerivSubalgebra F n} :
    p ∈ squareSubmodule F (vanishingDerivSubalgebra F n) ↔
      Polynomial.X ^ (2 * n) ∣ (p : Polynomial F) := by
  constructor
  · intro hp
    rw [squareSubmodule_def] at hp
    induction hp using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, b, rfl⟩
      rcases mem_vanishingDerivSubalgebra_iff_dvd.mp a.2 with ⟨qa, ha⟩
      rcases mem_vanishingDerivSubalgebra_iff_dvd.mp b.2 with ⟨qb, hb⟩
      refine ⟨qa * qb, ?_⟩
      change (a : Polynomial F) * (b : Polynomial F) = Polynomial.X ^ (2 * n) * (qa * qb)
      rw [ha, hb, two_mul, pow_add]
      ring
    | zero => exact dvd_zero _
    | add _ _ _ _ hx hy => exact dvd_add hx hy
    | smul c _ _ hx =>
      rw [SetLike.val_smul, Polynomial.smul_eq_C_mul]
      exact dvd_mul_of_dvd_right hx _
  · rintro ⟨q, hq⟩
    have hcoeff_split : p = ∑ i ∈ (q.support),
        ⟨Polynomial.X ^ (2 * n) * (Polynomial.C (q.coeff i) * Polynomial.X ^ i), by
          rw [mem_vanishingDerivSubalgebra_iff_dvd, two_mul, pow_add, mul_assoc]
          exact dvd_mul_right _ _⟩ := by
      apply Subtype.ext
      rw [coe_finset_sum_vanishingDeriv]
      change (p : Polynomial F) = ∑ i ∈ q.support,
        Polynomial.X ^ (2 * n) * (Polynomial.C (q.coeff i) * Polynomial.X ^ i)
      rw [← Finset.mul_sum, ← Polynomial.as_sum_support_C_mul_X_pow q, ← hq]
    rw [hcoeff_split]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    let a : vanishingDerivSubalgebra F n := ⟨Polynomial.X ^ n, by
      rw [mem_vanishingDerivSubalgebra_iff_dvd]⟩
    let b : vanishingDerivSubalgebra F n :=
      ⟨Polynomial.X ^ n * (Polynomial.C (q.coeff i) * Polynomial.X ^ i), by
        rw [mem_vanishingDerivSubalgebra_iff_dvd]
        exact dvd_mul_right _ _⟩
    have hab : a * b =
        ⟨Polynomial.X ^ (2 * n) * (Polynomial.C (q.coeff i) * Polynomial.X ^ i), by
          rw [mem_vanishingDerivSubalgebra_iff_dvd, two_mul, pow_add, mul_assoc]
          exact dvd_mul_right _ _⟩ := by
      apply Subtype.ext
      change (a : Polynomial F) * (b : Polynomial F) = _
      dsimp [a, b]
      rw [two_mul, pow_add, mul_assoc]
    rw [← hab]
    exact mul_mem_squareSubmodule a b

/-- Exact identification $\mathcal{A}^2 = x^n \mathcal{A}$ for `vanishingDerivSubalgebra F n`. -/
theorem mem_squareSubmodule_vanishingDerivSubalgebra_iff {F : Type*} [Field F] [CharZero F]
    {n : ℕ} {p : vanishingDerivSubalgebra F n} :
    p ∈ squareSubmodule F (vanishingDerivSubalgebra F n) ↔
      ∃ q ∈ vanishingDerivSubalgebra F n, (p : Polynomial F) = Polynomial.X ^ n * q := by
  rw [mem_squareSubmodule_vanishingDerivSubalgebra_iff_dvd_two_mul]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨Polynomial.X ^ n * r, ?_, ?_⟩
    · rw [mem_vanishingDerivSubalgebra_iff_dvd]
      exact dvd_mul_right _ _
    · rw [hr, two_mul, pow_add, mul_assoc]
  · rintro ⟨q, hq, hp⟩
    rcases mem_vanishingDerivSubalgebra_iff_dvd.mp hq with ⟨r, rfl⟩
    refine ⟨r, ?_⟩
    rw [hp, two_mul, pow_add, mul_assoc]

private noncomputable def vanishingDerivBasisVec (F : Type*) [Field F] [CharZero F]
    (n : ℕ) (i : Fin n) :
    vanishingDerivSubalgebra F n :=
  ⟨Polynomial.X ^ (n + i.1), by
    rw [mem_vanishingDerivSubalgebra_iff_dvd, pow_add]
    exact dvd_mul_right _ _⟩

private noncomputable def vanishingDerivCoord (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    (vanishingDerivSubalgebra F n ⧸ squareSubmodule F (vanishingDerivSubalgebra F n)) →ₗ[F]
      (Fin n → F) :=
  (squareSubmodule F (vanishingDerivSubalgebra F n)).liftQ
    { toFun p i := (p : Polynomial F).coeff (n + i.1)
      map_add' p q := by
        ext i
        simp
      map_smul' c p := by
        ext i
        simp }
    (by
      intro p hp
      rw [LinearMap.mem_ker]
      ext i
      have hdvd := mem_squareSubmodule_vanishingDerivSubalgebra_iff_dvd_two_mul.mp hp
      have hi : n + i.1 < 2 * n := by omega
      exact Polynomial.X_pow_dvd_iff.mp hdvd (n + i.1) hi)

private theorem vanishingDerivCoord_mkQ (F : Type*) [Field F] [CharZero F] (n : ℕ)
    (p : vanishingDerivSubalgebra F n) (i : Fin n) :
    vanishingDerivCoord F n ((squareSubmodule F (vanishingDerivSubalgebra F n)).mkQ p) i =
      (p : Polynomial F).coeff (n + i.1) :=
  rfl

private theorem linearIndependent_vanishingDerivQuotient (F : Type*) [Field F] [CharZero F]
    (n : ℕ) :
    LinearIndependent F fun i : Fin n ↦
      (squareSubmodule F (vanishingDerivSubalgebra F n)).mkQ
        (vanishingDerivBasisVec F n i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcoord := congrArg (fun q ↦ vanishingDerivCoord F n q i) hc
  rw [map_zero, Pi.zero_apply, map_sum] at hcoord
  change (∑ j : Fin n,
      (vanishingDerivCoord F n
        (c j • (squareSubmodule F (vanishingDerivSubalgebra F n)).mkQ
          (vanishingDerivBasisVec F n j)))) i = 0 at hcoord
  simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    vanishingDerivCoord_mkQ] at hcoord
  have hsum : ∑ j : Fin n,
      c j * (vanishingDerivBasisVec F n j : Polynomial F).coeff (n + i.1) = c i := by
    rw [Finset.sum_eq_single i]
    · simp [vanishingDerivBasisVec]
    · intro j _ hji
      have hne : n + j.1 ≠ n + i.1 := by
        intro heq
        exact hji (Fin.ext (add_left_cancel heq))
      have hcoeff0 : (vanishingDerivBasisVec F n j : Polynomial F).coeff (n + i.1) = 0 := by
        change (Polynomial.X ^ (n + j.1) : Polynomial F).coeff (n + i.1) = 0
        rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm]
      rw [hcoeff0, mul_zero]
    · intro hi_mem
      exact (hi_mem (Finset.mem_univ i)).elim
  rw [← hcoord]
  exact hsum.symm

private theorem span_vanishingDerivQuotient_eq_top (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    ⊤ ≤ Submodule.span F (Set.range fun i : Fin n ↦
      (squareSubmodule F (vanishingDerivSubalgebra F n)).mkQ
        (vanishingDerivBasisVec F n i)) := by
  intro q _
  rcases Submodule.mkQ_surjective _ q with ⟨p, rfl⟩
  let S := squareSubmodule F (vanishingDerivSubalgebra F n)
  let r : vanishingDerivSubalgebra F n :=
    ∑ i : Fin n, (p : Polynomial F).coeff (n + i.1) • vanishingDerivBasisVec F n i
  have hdiff : p - r ∈ S := by
    rw [mem_squareSubmodule_vanishingDerivSubalgebra_iff_dvd_two_mul, Polynomial.X_pow_dvd_iff]
    intro d hd
    rw [coe_sub_vanishingDeriv, Polynomial.coeff_sub]
    by_cases hdn : d < n
    · have hp_zero : (p : Polynomial F).coeff d = 0 :=
        Polynomial.X_pow_dvd_iff.mp (mem_vanishingDerivSubalgebra_iff_dvd.mp p.2) d hdn
      have hr_zero : (r : Polynomial F).coeff d = 0 := by
        dsimp [r]
        rw [coe_finset_sum_vanishingDeriv, Polynomial.finsetSum_coeff]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : n + j.1 ≠ d := by omega
        have hcoeff0 : (vanishingDerivBasisVec F n j : Polynomial F).coeff d = 0 := by
          change (Polynomial.X ^ (n + j.1) : Polynomial F).coeff d = 0
          rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm]
        simp [hcoeff0]
      rw [hp_zero, hr_zero, sub_zero]
    · have hnd : n ≤ d := Nat.le_of_not_lt hdn
      have hd_lt : d - n < n := by omega
      let i₀ : Fin n := ⟨d - n, hd_lt⟩
      have hr_eq : (r : Polynomial F).coeff d = (p : Polynomial F).coeff d := by
        dsimp [r]
        rw [coe_finset_sum_vanishingDeriv, Polynomial.finsetSum_coeff, Finset.sum_eq_single i₀]
        · have hi₀_eq : n + i₀.1 = d := by
            dsimp [i₀]
            omega
          simp [vanishingDerivBasisVec, hi₀_eq]
        · intro j _ hji
          have hne : n + j.1 ≠ d := by
            intro heq
            apply hji
            exact Fin.ext (by dsimp [i₀]; omega)
          have hcoeff0 : (vanishingDerivBasisVec F n j : Polynomial F).coeff d = 0 := by
            change (Polynomial.X ^ (n + j.1) : Polynomial F).coeff d = 0
            rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm]
          simp [hcoeff0]
        · intro hi_mem
          exact (hi_mem (Finset.mem_univ i₀)).elim
      rw [hr_eq, sub_self]
  have hmk : S.mkQ p = S.mkQ r := by
    rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hdiff
  change S.mkQ p ∈ Submodule.span F (Set.range fun i : Fin n ↦
    S.mkQ (vanishingDerivBasisVec F n i))
  rw [hmk]
  change S.mkQ (∑ i : Fin n, (p : Polynomial F).coeff (n + i.1) •
    vanishingDerivBasisVec F n i) ∈ Submodule.span F (Set.range fun i : Fin n ↦
      S.mkQ (vanishingDerivBasisVec F n i))
  rw [map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

/-- Explicit $F$-vector space basis of $\mathcal{A} / \mathcal{A}^2$ indexed by `Fin n`,
corresponding to the cosets of $x^n, x^{n+1}, \dots, x^{2n-1}$. -/
noncomputable def vanishingDerivQuotientBasis (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    Module.Basis (Fin n) F
      (vanishingDerivSubalgebra F n ⧸ squareSubmodule F (vanishingDerivSubalgebra F n)) :=
  Module.Basis.mk
    (linearIndependent_vanishingDerivQuotient F n)
    (span_vanishingDerivQuotient_eq_top F n)

/-- The square submodule $\mathcal{A}^2$ of `vanishingDerivSubalgebra F n` has exact codimension
`n` in `vanishingDerivSubalgebra F n`. -/
theorem finrank_quotient_squareSubmodule_vanishingDerivSubalgebra
    (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    Module.finrank F
      (vanishingDerivSubalgebra F n ⧸ squareSubmodule F (vanishingDerivSubalgebra F n)) = n := by
  rw [Module.finrank_eq_card_basis (vanishingDerivQuotientBasis F n), Fintype.card_fin]

end VanishingDerivPolynomial

end Papers.arxiv_2602_16404
