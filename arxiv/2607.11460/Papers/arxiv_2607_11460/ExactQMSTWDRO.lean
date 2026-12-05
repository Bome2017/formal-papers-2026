module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hubert Villuendas, Mathieu Besançon, Jérôme
   Malick, "First-Order Methods for Wasserstein Distributionally Robust Constrained
   Optimization", arXiv:2607.11460 (v2), https://arxiv.org/abs/2607.11460. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_11460.Defs

import Mathlib.MeasureTheory.Measure.Real

/-!
# Exact Unconstrained QMSTP WDRO Reformulation

Formalization of the exact unconstrained quadratic minimum spanning tree WDRO reformulation
(Appendix B) from Villuendas, Besançon, and Malick (`arXiv:2607.11460v2`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2607_11460.outerMatrix`, `Papers.arxiv_2607_11460.frobSq`,
  `Papers.arxiv_2607_11460.qmstObj`: outer-product matrix, squared Frobenius norm, and
  quadratic spanning-tree objective `⟪x, ζ.toEuclideanLin x⟫`.
* `Papers.arxiv_2607_11460.qmst_inner_pointwise_le`,
  `Papers.arxiv_2607_11460.qmst_inner_attained`,
  `Papers.arxiv_2607_11460.qmst_inner_iSup_eq`,
  `Papers.arxiv_2607_11460.qmst_exact_wdro_le`,
  `Papers.arxiv_2607_11460.qmst_exact_wdro_eq`,
  `Papers.arxiv_2607_11460.qmst_exact_wdro_attained`,
  `Papers.arxiv_2607_11460.qmst_primal_le_dual`,
  `Papers.arxiv_2607_11460.qmst_primal_wdro_le`,
  `Papers.arxiv_2607_11460.qmst_primal_iSup_wdro_le`,
  `Papers.arxiv_2607_11460.qmst_min_primal_wdro_le`: exact inner supremum, dual minimization,
  and primal-to-dual weak duality for unconstrained QMSTP WDRO.

## Source correspondence

* `wdro.tex:1206-1275` (`app: exact vs smoothed wdro`, equations/derivation at
  `wdro.tex:1212-1270`): `qmst_inner_pointwise_le`, `qmst_inner_attained`, `qmst_inner_iSup_eq`,
  `qmst_exact_wdro_le`, `qmst_exact_wdro_eq`, `qmst_exact_wdro_attained`, `qmst_primal_le_dual`,
  `qmst_primal_wdro_le`, `qmst_primal_iSup_wdro_le`, `qmst_min_primal_wdro_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2607_11460

/-! ### 1. Outer product, Frobenius norm, and quadratic spanning-tree objective -/

section ExactQMSTWDRO

/-- Outer-product matrix `(x yᵀ)_{ij} = x_i y_j` on `Fin m`. -/
def outerMatrix {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ x i * y j

/-- Definitional unfolding of `outerMatrix`. -/
theorem outerMatrix_def {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) :
    outerMatrix x y = Matrix.of fun i j ↦ x i * y j := by
  rfl

/-- Entrywise evaluation of `outerMatrix`. -/
@[simp]
theorem outerMatrix_apply {m : ℕ} (x y : EuclideanSpace ℝ (Fin m)) (i j : Fin m) :
    outerMatrix x y i j = x i * y j := by
  rfl

/-- Squared Frobenius norm `∑ i j, (A i j)^2` of a real matrix. -/
def frobSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2

/-- Definitional unfolding of `frobSq`. -/
theorem frobSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq A = ∑ i : Fin m, ∑ j : Fin n, (A i j) ^ 2 := by
  rfl

/-- Nonnegativity of `frobSq`. -/
theorem frobSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ frobSq A := by
  rw [frobSq_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp]
theorem frobSq_zero {m n : ℕ} : frobSq (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [frobSq_def]

theorem frobSq_self_sub {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobSq (A - A) = 0 := by
  rw [sub_self, frobSq_zero]

/-- Symmetry under negation for `frobSq`. -/
theorem frobSq_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : frobSq (-A) = frobSq A := by
  simp [frobSq_def]

/-- Symmetry of the squared Frobenius distance `frobSq (A - B)`. -/
theorem frobSq_sub_comm {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (A - B) = frobSq (B - A) := by
  rw [← neg_sub B A, frobSq_neg]

/-- Squared Frobenius norm of `r • A` scales by `r ^ 2`. -/
theorem frobSq_smul {m n : ℕ} (r : ℝ) (A : Matrix (Fin m) (Fin n) ℝ) :
    frobSq (r • A) = r ^ 2 * frobSq A := by
  simp only [frobSq_def, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private lemma norm_sq_eq_sum_sq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    ‖x‖ ^ 2 = ∑ i : Fin m, (x i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, sq]

private lemma measurable_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) :=
  @Measurable.comp (Matrix (Fin m) (Fin n) ℝ) (Fin n → ℝ) ℝ _ _ _ _ _
    (measurable_pi_apply j) (measurable_pi_apply i)

/-- The squared Frobenius norm of `outerMatrix x x` equals `‖x‖ ^ 4`. -/
theorem frobSq_outerMatrix {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    frobSq (outerMatrix x x) = ‖x‖ ^ 4 := by
  rw [frobSq_def]
  have hsum : (∑ i : Fin m, ∑ j : Fin m, (outerMatrix x x i j) ^ 2) =
      (∑ i : Fin m, (x i) ^ 2) * (∑ j : Fin m, (x j) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerMatrix_apply, mul_pow]
  have h4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
  rw [hsum, ← sq, h4, norm_sq_eq_sum_sq]

/-- Measurability of `frobSq` on real matrices. -/
theorem measurable_frobSq {m n : ℕ} :
    Measurable (frobSq : Matrix (Fin m) (Fin n) ℝ → ℝ) := by
  rw [show (frobSq : Matrix (Fin m) (Fin n) ℝ → ℝ) = fun A ↦ ∑ i, ∑ j, (A i j) ^ 2 from
    funext fun A ↦ frobSq_def A]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_matrix_entry i j).pow_const 2

/-- Measurability of the squared Frobenius distance `(ξ, ζ) ↦ frobSq (ξ - ζ)`. -/
theorem measurable_frobSq_sub {m n : ℕ} :
    Measurable (fun p : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin m) (Fin n) ℝ ↦
      frobSq (p.1 - p.2)) := by
  simp_rw [frobSq_def, Matrix.sub_apply]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (((measurable_matrix_entry i j).comp measurable_fst).sub
    ((measurable_matrix_entry i j).comp measurable_snd)).pow_const 2

/-- Quadratic minimum spanning tree objective `⟪x, ζ.toEuclideanLin x⟫`. -/
def qmstObj {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (ζ : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  ⟪x, Matrix.toEuclideanLin ζ x⟫

/-- Definitional unfolding of `qmstObj`. -/
theorem qmstObj_def {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (ζ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x ζ = ⟪x, Matrix.toEuclideanLin ζ x⟫ := by
  rfl

/-- Explicit coordinate expansion `∑ i j, x_i ζ_{ij} x_j` of `qmstObj`. -/
theorem qmstObj_eq_sum {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (ζ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x ζ = ∑ i : Fin m, ∑ j : Fin m, x i * ζ i j * x j := by
  rw [qmstObj_def, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Additivity of `qmstObj` in the cost matrix. -/
theorem qmstObj_add {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (ζ₁ ζ₂ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x (ζ₁ + ζ₂) = qmstObj x ζ₁ + qmstObj x ζ₂ := by
  simp only [qmstObj_def, map_add, LinearMap.add_apply, inner_add_right]

/-- Linearity under negation in the cost matrix for `qmstObj`. -/
theorem qmstObj_neg {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (ζ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x (-ζ) = -qmstObj x ζ := by
  simp only [qmstObj_def, map_neg, LinearMap.neg_apply, inner_neg_right]

/-- Linearity under subtraction in the cost matrix for `qmstObj`. -/
theorem qmstObj_sub {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (ζ₁ ζ₂ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x (ζ₁ - ζ₂) = qmstObj x ζ₁ - qmstObj x ζ₂ := by
  simp only [qmstObj_def, map_sub, LinearMap.sub_apply, inner_sub_right]

/-- Scalar homogeneity of `qmstObj` in the cost matrix. -/
theorem qmstObj_smul {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (r : ℝ)
    (ζ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x (r • ζ) = r * qmstObj x ζ := by
  simp only [qmstObj_def, map_smul, LinearMap.smul_apply, real_inner_smul_right]

/-- Evaluation of `qmstObj` at the identity matrix equals `‖x‖ ^ 2`. -/
theorem qmstObj_one {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    qmstObj x (1 : Matrix (Fin m) (Fin m) ℝ) = ‖x‖ ^ 2 := by
  rw [qmstObj_eq_sum, norm_sq_eq_sum_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq Finset.univ i]
  simp only [Finset.mem_univ, ↓reduceIte, sq]

/-- Evaluation of `qmstObj` at `outerMatrix x x` equals `‖x‖ ^ 4`. -/
theorem qmstObj_outerMatrix {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    qmstObj x (outerMatrix x x) = ‖x‖ ^ 4 := by
  rw [qmstObj_eq_sum]
  have hsum : (∑ i : Fin m, ∑ j : Fin m, x i * outerMatrix x x i j * x j) =
      (∑ i : Fin m, (x i) ^ 2) * (∑ j : Fin m, (x j) ^ 2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [outerMatrix_apply]
    ring
  have h4 : ‖x‖ ^ 4 = (‖x‖ ^ 2) ^ 2 := by ring
  rw [hsum, ← sq, h4, norm_sq_eq_sum_sq]

@[simp]
theorem qmstObj_zero_left {m : ℕ} (ζ : Matrix (Fin m) (Fin m) ℝ) : qmstObj 0 ζ = 0 := by
  simp [qmstObj_def]

/-- Measurability of `ζ ↦ qmstObj x ζ`. -/
theorem measurable_qmstObj {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Measurable (qmstObj x) := by
  rw [show qmstObj x = fun ζ ↦ ∑ i, ∑ j, x i * ζ i j * x j from
    funext fun ζ ↦ qmstObj_eq_sum x ζ]
  refine Finset.measurable_sum Finset.univ fun i _ ↦
    Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (measurable_const.mul (measurable_matrix_entry i j)).mul measurable_const

/-- Exact complete-the-square identity for the inner QMSTP WDRO maximization problem. -/
theorem qmst_inner_identity {m : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) (ξHat ζ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x ζ - lam * frobSq (ξHat - ζ) =
      qmstObj x ξHat + ‖x‖ ^ 4 / (4 * lam) -
        lam * frobSq (ζ - (ξHat + (1 / (2 * lam)) • outerMatrix x x)) := by
  have hdiff : qmstObj x ζ - qmstObj x ξHat =
      ∑ i : Fin m, ∑ j : Fin m, (x i * x j) * (ζ i j - ξHat i j) := by
    rw [← qmstObj_sub, qmstObj_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply]
    ring
  have hnorm : ‖x‖ ^ 4 = ∑ i : Fin m, ∑ j : Fin m, (x i * x j) ^ 2 := by
    rw [← frobSq_outerMatrix x, frobSq_def]
    simp [outerMatrix_apply]
  have hlhs : qmstObj x ζ - lam * frobSq (ξHat - ζ) - qmstObj x ξHat =
      ∑ i : Fin m, ∑ j : Fin m,
        ((x i * x j) * (ζ i j - ξHat i j) - lam * (ζ i j - ξHat i j) ^ 2) := by
    rw [sub_right_comm, hdiff, frobSq_sub_comm, frobSq_def, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.sub_apply]
  have hrhs : ‖x‖ ^ 4 / (4 * lam) -
      lam * frobSq (ζ - (ξHat + (1 / (2 * lam)) • outerMatrix x x)) =
      ∑ i : Fin m, ∑ j : Fin m,
        ((x i * x j) ^ 2 / (4 * lam) -
          lam * (ζ i j - ξHat i j - (x i * x j) / (2 * lam)) ^ 2) := by
    rw [hnorm, Finset.sum_div, frobSq_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      outerMatrix_apply, one_div]
    ring_nf
  have heq : qmstObj x ζ - lam * frobSq (ξHat - ζ) - qmstObj x ξHat =
      ‖x‖ ^ 4 / (4 * lam) -
        lam * frobSq (ζ - (ξHat + (1 / (2 * lam)) • outerMatrix x x)) := by
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
    ring
  linarith

/-- Pointwise quadratic upper bound for the inner QMSTP WDRO objective when `lam > 0`. -/
theorem qmst_inner_pointwise_le {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin m)) (ξHat ζ : Matrix (Fin m) (Fin m) ℝ) :
    qmstObj x ζ - lam * frobSq (ξHat - ζ) ≤ qmstObj x ξHat + ‖x‖ ^ 4 / (4 * lam) := by
  rw [qmst_inner_identity hlam.ne' x ξHat ζ]
  have hsq : 0 ≤ lam * frobSq (ζ - (ξHat + (1 / (2 * lam)) • outerMatrix x x)) :=
    mul_nonneg hlam.le (frobSq_nonneg _)
  linarith

/-- Exact attainment of the inner QMSTP WDRO upper bound at
`ξHat + (1 / (2 * lam)) • outerMatrix x x`. -/
theorem qmst_inner_attained {m : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (x : EuclideanSpace ℝ (Fin m)) (ξHat : Matrix (Fin m) (Fin m) ℝ) :
    let ζStar := ξHat + (1 / (2 * lam)) • outerMatrix x x
    qmstObj x ζStar - lam * frobSq (ξHat - ζStar) = qmstObj x ξHat + ‖x‖ ^ 4 / (4 * lam) := by
  intro ζStar
  rw [qmst_inner_identity hlam x ξHat ζStar, frobSq_self_sub, mul_zero, sub_zero]

/-- The inner QMSTP WDRO objective is bounded above over `ζ : Matrix (Fin m) (Fin m) ℝ`. -/
theorem qmst_inner_bddAbove {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin m)) (ξHat : Matrix (Fin m) (Fin m) ℝ) :
    BddAbove (Set.range fun ζ : Matrix (Fin m) (Fin m) ℝ ↦
      qmstObj x ζ - lam * frobSq (ξHat - ζ)) :=
  ⟨qmstObj x ξHat + ‖x‖ ^ 4 / (4 * lam), by
    rintro _ ⟨ζ, rfl⟩
    exact qmst_inner_pointwise_le hlam x ξHat ζ⟩

/-- Closed-form evaluation of the inner supremum in unconstrained QMSTP WDRO. -/
theorem qmst_inner_iSup_eq {m : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin m)) (ξHat : Matrix (Fin m) (Fin m) ℝ) :
    (⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam * frobSq (ξHat - ζ)) =
      qmstObj x ξHat + ‖x‖ ^ 4 / (4 * lam) := by
  refine le_antisymm ?_ ?_
  · exact ciSup_le fun ζ ↦ qmst_inner_pointwise_le hlam x ξHat ζ
  · have hle := le_ciSup (qmst_inner_bddAbove hlam x ξHat)
      (ξHat + (1 / (2 * lam)) • outerMatrix x x)
    rwa [qmst_inner_attained hlam.ne' x ξHat] at hle

/-- The scalar dual objective `(λ : ℝ) ↦ λ * ϱ + ‖x‖ ^ 4 / (4 * λ)` is bounded below by
`Real.sqrt ϱ * ‖x‖ ^ 2` for `λ > 0` and `ϱ ≥ 0`. -/
private theorem sqrt_mul_norm_sq_le_dual_scalar {ϱ lam : ℝ} (hϱ : 0 ≤ ϱ) (hlam : 0 < lam)
    {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    Real.sqrt ϱ * ‖x‖ ^ 2 ≤ lam * ϱ + ‖x‖ ^ 4 / (4 * lam) := by
  have hsq : 0 ≤ (2 * lam * Real.sqrt ϱ - ‖x‖ ^ 2) ^ 2 := sq_nonneg _
  have hmul : 0 ≤ 4 * lam * (lam * ϱ + ‖x‖ ^ 4 / (4 * lam) - Real.sqrt ϱ * ‖x‖ ^ 2) := by
    have hcalc : 4 * lam * (lam * ϱ + ‖x‖ ^ 4 / (4 * lam) - Real.sqrt ϱ * ‖x‖ ^ 2) =
        (2 * lam * Real.sqrt ϱ - ‖x‖ ^ 2) ^ 2 := by
      have hsr : Real.sqrt ϱ ^ 2 = ϱ := Real.sq_sqrt hϱ
      have h4 : (‖x‖ ^ 2) ^ 2 = ‖x‖ ^ 4 := by ring
      field_simp
      nlinarith [hsr, h4]
    linarith
  have hpos : 0 < 4 * lam := by positivity
  nlinarith

private lemma qmst_dual_sum_eval {m N : ℕ} (hN : 0 < N) {lam : ℝ} (hlam : 0 < lam)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (N : ℝ)⁻¹ * ∑ k : Fin N,
        (⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam * frobSq (ξHat k - ζ)) =
      (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k) + ‖x‖ ^ 4 / (4 * lam) := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp_rw [qmst_inner_iSup_eq hlam, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, mul_add]
  congr 1
  field_simp

private lemma qmst_shifted_empirical_eval {m N : ℕ} (hN : 0 < N) (ϱ : ℝ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) =
      (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k) + Real.sqrt ϱ * ‖x‖ ^ 2 := by
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hterm : ∀ k : Fin N,
      qmstObj x (ξHat k + Real.sqrt ϱ • 1) = qmstObj x (ξHat k) + Real.sqrt ϱ * ‖x‖ ^ 2 := by
    intro k
    rw [qmstObj_add, qmstObj_smul, qmstObj_one]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_add]
  congr 1
  field_simp

/-- Lower boundedness of the exact QMSTP WDRO dual objective over `lam > 0`. -/
theorem qmst_exact_dual_bddBelow {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    BddBelow (Set.range fun lam : {lam : ℝ // 0 < lam} ↦
      lam.1 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam.1 * frobSq (ξHat k - ζ)) := by
  refine ⟨(N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k + Real.sqrt ϱ • 1), ?_⟩
  rintro _ ⟨⟨lam, hlam⟩, rfl⟩
  dsimp only
  rw [qmst_dual_sum_eval hN hlam, qmst_shifted_empirical_eval hN]
  linarith [sqrt_mul_norm_sq_le_dual_scalar hϱ hlam x]

/-- Exact dual minimization upper bound for unconstrained QMSTP WDRO. -/
theorem qmst_exact_wdro_le {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (⨅ lam : {lam : ℝ // 0 < lam}, (lam.1 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
      ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam.1 * frobSq (ξHat k - ζ))) ≤
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        qmstObj x (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hbdd := qmst_exact_dual_bddBelow hN hϱ.le ξHat x
  rw [qmst_shifted_empirical_eval hN]
  by_cases hx : x = 0
  · subst hx
    simp only [qmstObj_zero_left, Finset.sum_const_zero, mul_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlam : 0 < ε / ϱ := div_pos hε hϱ
    have hci := ciInf_le hbdd ⟨ε / ϱ, hlam⟩
    have hval : (ε / ϱ) * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, 0 - (ε / ϱ) * frobSq (ξHat k - ζ) = ε := by
      have hds := qmst_dual_sum_eval hN hlam ξHat 0
      simp only [qmstObj_zero_left, Finset.sum_const_zero, mul_zero, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero] at hds
      rw [hds, add_zero]
      field_simp
    have hci' : (⨅ lam : {lam : ℝ // 0 < lam}, (lam.1 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, 0 - lam.1 * frobSq (ξHat k - ζ))) ≤
        (ε / ϱ) * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
          ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, 0 - (ε / ϱ) * frobSq (ξHat k - ζ) := by
      simpa using hci
    linarith [hci', hval]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hsqrt : 0 < Real.sqrt ϱ := Real.sqrt_pos.mpr hϱ
    let lamStar : ℝ := ‖x‖ ^ 2 / (2 * Real.sqrt ϱ)
    have hlam : 0 < lamStar := by positivity
    have hci := ciInf_le hbdd ⟨lamStar, hlam⟩
    have hsr : Real.sqrt ϱ ^ 2 = ϱ := Real.sq_sqrt hϱ.le
    have hopt : lamStar * ϱ + ‖x‖ ^ 4 / (4 * lamStar) = Real.sqrt ϱ * ‖x‖ ^ 2 := by
      dsimp [lamStar]
      field_simp
      nlinarith [hsr]
    rw [qmst_dual_sum_eval hN hlam] at hci
    linarith [hci, hopt]

/-- Exact equality for the unconstrained QMSTP WDRO dual minimization over `lam > 0`. -/
theorem qmst_exact_wdro_eq {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    (⨅ lam : {lam : ℝ // 0 < lam}, (lam.1 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
      ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam.1 * frobSq (ξHat k - ζ))) =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        qmstObj x (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  refine le_antisymm (qmst_exact_wdro_le hN hϱ ξHat x) ?_
  refine le_ciInf fun ⟨lam, hlam⟩ ↦ ?_
  rw [qmst_dual_sum_eval hN hlam, qmst_shifted_empirical_eval hN]
  linarith [sqrt_mul_norm_sq_le_dual_scalar hϱ.le hlam x]

/-- When `x ≠ 0`, the explicit multiplier `‖x‖ ^ 2 / (2 * Real.sqrt ϱ)` attains the exact QMSTP
WDRO dual minimum. -/
theorem qmst_exact_wdro_attained {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) {x : EuclideanSpace ℝ (Fin m)} (hx : x ≠ 0) :
    let lamStar := ‖x‖ ^ 2 / (2 * Real.sqrt ϱ)
    0 < lamStar ∧ lamStar * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
      (⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lamStar * frobSq (ξHat k - ζ)) =
      (N : ℝ)⁻¹ * ∑ k : Fin N,
        qmstObj x (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  intro lamStar
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsqrt : 0 < Real.sqrt ϱ := Real.sqrt_pos.mpr hϱ
  have hlam : 0 < lamStar := by positivity
  refine ⟨hlam, ?_⟩
  rw [qmst_dual_sum_eval hN hlam, qmst_shifted_empirical_eval hN]
  have hsr : Real.sqrt ϱ ^ 2 = ϱ := Real.sq_sqrt hϱ.le
  have hopt : lamStar * ϱ + ‖x‖ ^ 4 / (4 * lamStar) = Real.sqrt ϱ * ‖x‖ ^ 2 := by
    dsimp [lamStar]
    field_simp
    nlinarith [hsr]
  linarith [hopt]

private lemma integral_empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ} (hN : 0 < N)
    (ξHat : Fin N → α) {g : α → ℝ} (hg : StronglyMeasurable g) :
    Integrable g (empiricalMeasure ξHat) ∧
      ∫ ξ, g ξ ∂empiricalMeasure ξHat = (N : ℝ)⁻¹ * ∑ k : Fin N, g (ξHat k) := by
  have hdirac : ∀ k : Fin N, Integrable g (Measure.dirac (ξHat k)) := fun k ↦ by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_dirac' _ hg.eNorm]
    exact eNorm_lt_top
  have hsum : Integrable g (∑ k : Fin N, Measure.dirac (ξHat k)) :=
    integrable_finsetSum_measure.mpr fun k _ ↦ hdirac k
  have hN_ne : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hint : Integrable g (empiricalMeasure ξHat) := by
    rw [empiricalMeasure_def]
    exact hsum.smul_measure (ENNReal.inv_ne_top.mpr hN_ne)
  refine ⟨hint, ?_⟩
  rw [empiricalMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun k _ ↦ hdirac k)]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ integral_dirac' g (ξHat k) hg

private lemma abs_qmstObj_sub_le {m : ℕ} (x : EuclideanSpace ℝ (Fin m))
    (ξ ζ : Matrix (Fin m) (Fin m) ℝ) :
    |qmstObj x ζ - qmstObj x ξ| ≤ ‖x‖ ^ 4 / 4 + frobSq (ξ - ζ) := by
  have hup := qmst_inner_pointwise_le (lam := 1) zero_lt_one x ξ ζ
  have hdn := qmst_inner_pointwise_le (lam := 1) zero_lt_one x (-ξ) (-ζ)
  rw [qmstObj_neg, qmstObj_neg, neg_sub_neg, frobSq_sub_comm, one_mul, mul_one] at hdn
  rw [one_mul, mul_one] at hup
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Primal-to-dual weak duality for unconstrained QMSTP WDRO: any probability distribution `Q` in
the Wasserstein ball of radius `ϱ` around `empiricalMeasure ξHat` makes `qmstObj x` integrable and
satisfies the dual upper bound for every `lam > 0`. -/
theorem qmst_primal_le_dual {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 ≤ ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (Q : Measure (Matrix (Fin m) (Fin m) ℝ)) [IsProbabilityMeasure Q]
    (hW : wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ)) (empiricalMeasure ξHat) Q ≤
      ENNReal.ofReal ϱ)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (qmstObj x) Q ∧
      ∫ ζ, qmstObj x ζ ∂Q ≤ lam * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam * frobSq (ξHat k - ζ) := by
  have h_emp := integral_empiricalMeasure hN ξHat (measurable_qmstObj x).stronglyMeasurable
  have h_lt_eps : ∀ ε > 0, Integrable (qmstObj x) Q ∧
      ∫ ζ, qmstObj x ζ ∂Q ≤ lam * (ϱ + ε) + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam * frobSq (ξHat k - ζ) := by
    intro ε hε
    have hlt : wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ)) (empiricalMeasure ξHat) Q <
        ENNReal.ofReal (ϱ + ε) := by
      refine lt_of_le_of_lt hW ?_
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    rw [wdroTransportDist_def, TauCeti.transportCost_lt_iff] at hlt
    obtain ⟨plan, hplan, hplan_cost⟩ := hlt
    have hplan_prob : IsProbabilityMeasure plan := hplan.isProbabilityMeasure_of_right
    have hc_fin : ∫⁻ p, ENNReal.ofReal (frobSq (p.1 - p.2)) ∂plan < ⊤ :=
      lt_trans hplan_cost ENNReal.ofReal_lt_top
    have hc_int : Integrable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
        frobSq (p.1 - p.2)) plan := by
      refine ⟨measurable_frobSq_sub.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have h_enorm : (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
          ‖frobSq (p.1 - p.2)‖ₑ) = fun p ↦ ENNReal.ofReal (frobSq (p.1 - p.2)) := by
        ext p
        exact Real.eNorm_of_nonneg (frobSq_nonneg _)
      rwa [h_enorm]
    have hc_le : ∫ p, frobSq (p.1 - p.2) ∂plan ≤ ϱ + ε := by
      have h_int_eq : ∫ p, frobSq (p.1 - p.2) ∂plan =
          (∫⁻ p, ENNReal.ofReal (frobSq (p.1 - p.2)) ∂plan).toReal :=
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun p ↦ frobSq_nonneg (p.1 - p.2))
          measurable_frobSq_sub.aestronglyMeasurable
      have h_cost_le : ∫⁻ p, ENNReal.ofReal (frobSq (p.1 - p.2)) ∂plan ≤
          ENNReal.ofReal (ϱ + ε) := hplan_cost.le
      have h_le_ofReal : (∫⁻ p, ENNReal.ofReal (frobSq (p.1 - p.2)) ∂plan).toReal ≤
          (ENNReal.ofReal (ϱ + ε)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h_cost_le
      rw [ENNReal.toReal_ofReal (by linarith)] at h_le_ofReal
      rw [h_int_eq]
      exact h_le_ofReal
    have hf1_int : Integrable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
        qmstObj x p.1) plan :=
      hplan.integrable_comp_fst h_emp.1
    have hf2_int : Integrable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
        qmstObj x p.2) plan := by
      have hdom : Integrable (fun p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
          |qmstObj x p.1| + ‖x‖ ^ 4 / 4 + frobSq (p.1 - p.2)) plan :=
        (hf1_int.abs.add (integrable_const _)).add hc_int
      refine hdom.mono' ((measurable_qmstObj x).comp measurable_snd).aestronglyMeasurable ?_
      refine ae_of_all _ fun p ↦ ?_
      simp only [Real.norm_eq_abs]
      have h1 := abs_qmstObj_sub_le x p.1 p.2
      have htri : |qmstObj x p.2| ≤ |qmstObj x p.2 - qmstObj x p.1| + |qmstObj x p.1| := by
        have := abs_add_le (qmstObj x p.2 - qmstObj x p.1) (qmstObj x p.1)
        simpa [sub_add_cancel] using this
      linarith
    have hQ_int : Integrable (qmstObj x) Q := by
      have h_aesm : AEStronglyMeasurable (qmstObj x) Q :=
        (measurable_qmstObj x).aestronglyMeasurable
      have h_eq : plan.map Prod.snd = Q := hplan.snd_eq
      rw [← h_eq] at h_aesm ⊢
      exact (integrable_map_measure h_aesm measurable_snd.aemeasurable).mpr hf2_int
    refine ⟨hQ_int, ?_⟩
    have hpt : ∀ p : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ,
        qmstObj x p.2 ≤
          qmstObj x p.1 + ‖x‖ ^ 4 / (4 * lam) + lam * frobSq (p.1 - p.2) := by
      intro p
      linarith [qmst_inner_pointwise_le hlam x p.1 p.2]
    have h_int_mono : ∫ p, qmstObj x p.2 ∂plan ≤
        ∫ p, (qmstObj x p.1 + ‖x‖ ^ 4 / (4 * lam) + lam * frobSq (p.1 - p.2)) ∂plan :=
      integral_mono hf2_int ((hf1_int.add (integrable_const _)).add (hc_int.const_mul lam)) hpt
    have h_split :
        ∫ p, (qmstObj x p.1 + ‖x‖ ^ 4 / (4 * lam) + lam * frobSq (p.1 - p.2)) ∂plan =
        ∫ p, qmstObj x p.1 ∂plan + ‖x‖ ^ 4 / (4 * lam) +
          lam * ∫ p, frobSq (p.1 - p.2) ∂plan := by
      calc ∫ p, (qmstObj x p.1 + ‖x‖ ^ 4 / (4 * lam) + lam * frobSq (p.1 - p.2)) ∂plan
          = ∫ p, (qmstObj x p.1 + ‖x‖ ^ 4 / (4 * lam)) ∂plan +
              ∫ p, lam * frobSq (p.1 - p.2) ∂plan :=
            integral_add (hf1_int.add (integrable_const _)) (hc_int.const_mul lam)
        _ = (∫ p, qmstObj x p.1 ∂plan + ∫ _p : Matrix (Fin m) (Fin m) ℝ ×
              Matrix (Fin m) (Fin m) ℝ, ‖x‖ ^ 4 / (4 * lam) ∂plan) +
              lam * ∫ p, frobSq (p.1 - p.2) ∂plan := by
            rw [integral_add hf1_int (integrable_const _), integral_const_mul]
        _ = ∫ p, qmstObj x p.1 ∂plan + ‖x‖ ^ 4 / (4 * lam) +
              lam * ∫ p, frobSq (p.1 - p.2) ∂plan := by
            rw [integral_const, probReal_univ, one_smul]
    have h_fst : ∫ p, qmstObj x p.1 ∂plan = (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k) := by
      rw [hplan.integral_comp_fst (measurable_qmstObj x).aestronglyMeasurable, h_emp.2]
    have h_snd : ∫ p, qmstObj x p.2 ∂plan = ∫ ζ, qmstObj x ζ ∂Q :=
      hplan.integral_comp_snd (measurable_qmstObj x).aestronglyMeasurable
    have h_dual_rhs : (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k) + ‖x‖ ^ 4 / (4 * lam) =
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam * frobSq (ξHat k - ζ) :=
      (qmst_dual_sum_eval hN hlam ξHat x).symm
    calc ∫ ζ, qmstObj x ζ ∂Q
        = ∫ p, qmstObj x p.2 ∂plan := h_snd.symm
      _ ≤ ∫ p, qmstObj x p.1 ∂plan + ‖x‖ ^ 4 / (4 * lam) +
            lam * ∫ p, frobSq (p.1 - p.2) ∂plan := by
          linarith [h_int_mono, h_split]
      _ ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k) + ‖x‖ ^ 4 / (4 * lam) +
            lam * (ϱ + ε) := by
          rw [h_fst]
          have hmul : lam * ∫ p, frobSq (p.1 - p.2) ∂plan ≤ lam * (ϱ + ε) :=
            mul_le_mul_of_nonneg_left hc_le hlam.le
          linarith
      _ = lam * (ϱ + ε) + (N : ℝ)⁻¹ * ∑ k : Fin N,
            ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam * frobSq (ξHat k - ζ) := by
          rw [← h_dual_rhs]
          ring
  refine ⟨(h_lt_eps 1 zero_lt_one).1, ?_⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hstep := (h_lt_eps (δ / lam) (div_pos hδ hlam)).2
  have hmul : lam * (ϱ + δ / lam) = lam * ϱ + δ := by
    field_simp
  linarith [hstep, hmul]

/-- Primal unconstrained QMSTP WDRO upper bound: for every probability distribution `Q` in the
Wasserstein ball of radius `ϱ > 0`, the expected quadratic cost is at most the shifted empirical
average `N⁻¹ ∑ k, qmstObj x (ξHat k + √ϱ • I)`. -/
theorem qmst_primal_wdro_le {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m))
    (Q : Measure (Matrix (Fin m) (Fin m) ℝ)) [IsProbabilityMeasure Q]
    (hW : wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ)) (empiricalMeasure ξHat) Q ≤
      ENNReal.ofReal ϱ) :
    ∫ ζ, qmstObj x ζ ∂Q ≤ (N : ℝ)⁻¹ * ∑ k : Fin N,
      qmstObj x (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  have hle : ∀ lam : {lam : ℝ // 0 < lam}, ∫ ζ, qmstObj x ζ ∂Q ≤
      lam.1 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam.1 * frobSq (ξHat k - ζ) :=
    fun lam ↦ (qmst_primal_le_dual hN hϱ.le ξHat x Q hW lam.2).2
  have hci : ∫ ζ, qmstObj x ζ ∂Q ≤ ⨅ lam : {lam : ℝ // 0 < lam},
      (lam.1 * ϱ + (N : ℝ)⁻¹ * ∑ k : Fin N,
        ⨆ ζ : Matrix (Fin m) (Fin m) ℝ, qmstObj x ζ - lam.1 * frobSq (ξHat k - ζ)) :=
    le_ciInf hle
  exact hci.trans (qmst_exact_wdro_le hN hϱ ξHat x)

/-- Nonemptiness, boundedness above, and upper bound for the worst-case QMSTP expectation over the
Wasserstein ball of radius `ϱ > 0`. -/
theorem qmst_primal_iSup_wdro_le {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 < ϱ)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) (x : EuclideanSpace ℝ (Fin m)) :
    let ball := {Q : ProbabilityMeasure (Matrix (Fin m) (Fin m) ℝ) //
      wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ)) (empiricalMeasure ξHat) (Q : Measure _) ≤
        ENNReal.ofReal ϱ}
    Nonempty ball ∧
      BddAbove (Set.range fun Q : ball ↦ ∫ ζ, qmstObj x ζ ∂(Q.1 : Measure _)) ∧
      (⨆ Q : ball, ∫ ζ, qmstObj x ζ ∂(Q.1 : Measure _)) ≤
        (N : ℝ)⁻¹ * ∑ k : Fin N,
          qmstObj x (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  intro ball
  have hmem : wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ))
      (empiricalMeasure ξHat) (empiricalMeasure ξHat) ≤ ENNReal.ofReal ϱ := by
    rw [wdroTransportDist_def]
    refine (TauCeti.transportCost_le_lintegral
      (Measure.isCoupling_diagonalCoupling (empiricalMeasure ξHat)) _).trans ?_
    have hmp := Measure.measurePreserving_diagonal (empiricalMeasure ξHat)
    have hmeas : Measurable (fun z : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
        ENNReal.ofReal (frobSq (z.1 - z.2))) :=
      measurable_frobSq_sub.ennreal_ofReal
    rw [← hmp.lintegral_comp hmeas]
    simp
  have hne : Nonempty ball :=
    ⟨⟨⟨empiricalMeasure ξHat, isProbabilityMeasure_empiricalMeasure hN ξHat⟩, hmem⟩⟩
  have hbdd : BddAbove (Set.range fun Q : ball ↦ ∫ ζ, qmstObj x ζ ∂(Q.1 : Measure _)) := by
    refine ⟨(N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k + Real.sqrt ϱ • 1), ?_⟩
    rintro _ ⟨Q, rfl⟩
    exact qmst_primal_wdro_le hN hϱ ξHat x (Q.1 : Measure _) Q.2
  refine ⟨hne, hbdd, ?_⟩
  exact ciSup_le fun Q ↦ qmst_primal_wdro_le hN hϱ ξHat x (Q.1 : Measure _) Q.2

/-- Weak duality over any nonempty bounded decision set `X`: the worst-case QMSTP WDRO infimum
over `x ∈ X` is at most the empirical infimum with shifted cost matrices `ξHat k + √ϱ • I`. -/
theorem qmst_min_primal_wdro_le {m N : ℕ} (hN : 0 < N) {ϱ : ℝ} (hϱ : 0 < ϱ)
    {X : Set (EuclideanSpace ℝ (Fin m))} (hX_ne : X.Nonempty) (hX_bdd : Bornology.IsBounded X)
    (ξHat : Fin N → Matrix (Fin m) (Fin m) ℝ) :
    let ball := {Q : ProbabilityMeasure (Matrix (Fin m) (Fin m) ℝ) //
      wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ)) (empiricalMeasure ξHat) (Q : Measure _) ≤
        ENNReal.ofReal ϱ}
    (⨅ x : X, ⨆ Q : ball, ∫ ζ, qmstObj x.1 ζ ∂(Q.1 : Measure _)) ≤
      ⨅ x : X, (N : ℝ)⁻¹ * ∑ k : Fin N,
        qmstObj x.1 (ξHat k + Real.sqrt ϱ • (1 : Matrix (Fin m) (Fin m) ℝ)) := by
  intro ball
  have : Nonempty X := hX_ne.coe_sort
  obtain ⟨R, hR⟩ := hX_bdd.exists_norm_le
  have hmem : wdroTransportDist (fun ξ ζ ↦ frobSq (ξ - ζ))
      (empiricalMeasure ξHat) (empiricalMeasure ξHat) ≤ ENNReal.ofReal ϱ := by
    rw [wdroTransportDist_def]
    refine (TauCeti.transportCost_le_lintegral
      (Measure.isCoupling_diagonalCoupling (empiricalMeasure ξHat)) _).trans ?_
    have hmp := Measure.measurePreserving_diagonal (empiricalMeasure ξHat)
    have hmeas : Measurable (fun z : Matrix (Fin m) (Fin m) ℝ × Matrix (Fin m) (Fin m) ℝ ↦
        ENNReal.ofReal (frobSq (z.1 - z.2))) :=
      measurable_frobSq_sub.ennreal_ofReal
    rw [← hmp.lintegral_comp hmeas]
    simp
  let Q₀ : ball := ⟨⟨empiricalMeasure ξHat, isProbabilityMeasure_empiricalMeasure hN ξHat⟩, hmem⟩
  let M_norm : ℝ := ∑ k : Fin N, ∑ i : Fin m, ∑ j : Fin m, |ξHat k i j|
  have hqmst_lb : ∀ x ∈ X, -((N : ℝ)⁻¹ * (R ^ 2 * M_norm)) ≤
      (N : ℝ)⁻¹ * ∑ k : Fin N, qmstObj x (ξHat k) := by
    intro x hx
    have hnx : ‖x‖ ≤ R := hR x hx
    have hterm : ∀ k : Fin N,
        -(R ^ 2 * ∑ i : Fin m, ∑ j : Fin m, |ξHat k i j|) ≤ qmstObj x (ξHat k) := by
      intro k
      rw [qmstObj_eq_sum]
      have hsum_abs : |∑ i : Fin m, ∑ j : Fin m, x i * ξHat k i j * x j| ≤
          R ^ 2 * ∑ i : Fin m, ∑ j : Fin m, |ξHat k i j| := by
        calc |∑ i : Fin m, ∑ j : Fin m, x i * ξHat k i j * x j|
            ≤ ∑ i : Fin m, ∑ j : Fin m, |x i * ξHat k i j * x j| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : Fin m, ∑ j : Fin m, R ^ 2 * |ξHat k i j| := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hxi : |x i| ≤ R := (PiLp.norm_apply_le x i).trans hnx
              have hxj : |x j| ≤ R := (PiLp.norm_apply_le x j).trans hnx
              have hR0 : 0 ≤ R := (norm_nonneg x).trans hnx
              rw [abs_mul, abs_mul]
              have hxx : |x i| * |ξHat k i j| * |x j| = (|x i| * |x j|) * |ξHat k i j| := by
                ring
              rw [hxx]
              exact mul_le_mul_of_nonneg_right
                (by nlinarith [abs_nonneg (x i), abs_nonneg (x j)]) (abs_nonneg _)
          _ = R ^ 2 * ∑ i : Fin m, ∑ j : Fin m, |ξHat k i j| := by
              simp_rw [← Finset.mul_sum]
      linarith [(abs_le.mp hsum_abs).1]
    have hsum : -(R ^ 2 * M_norm) ≤ ∑ k : Fin N, qmstObj x (ξHat k) := by
      calc -(R ^ 2 * M_norm)
          = ∑ k : Fin N, -(R ^ 2 * ∑ i : Fin m, ∑ j : Fin m, |ξHat k i j|) := by
            simp [M_norm, Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ k : Fin N, qmstObj x (ξHat k) := Finset.sum_le_sum fun k _ ↦ hterm k
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
    linarith
  have hbdd_lhs : BddBelow (Set.range fun x : X ↦
      ⨆ Q : ball, ∫ ζ, qmstObj x.1 ζ ∂(Q.1 : Measure _)) := by
    refine ⟨-((N : ℝ)⁻¹ * (R ^ 2 * M_norm)), ?_⟩
    rintro _ ⟨x, rfl⟩
    have hpt := qmst_primal_iSup_wdro_le hN hϱ ξHat x.1
    have hle := le_ciSup hpt.2.1 Q₀
    have h_emp := (integral_empiricalMeasure hN ξHat
      (measurable_qmstObj x.1).stronglyMeasurable).2
    have hle' : ∫ ζ, qmstObj x.1 ζ ∂empiricalMeasure ξHat ≤
        ⨆ Q : ball, ∫ ζ, qmstObj x.1 ζ ∂(Q.1 : Measure _) := hle
    rw [h_emp] at hle'
    exact (hqmst_lb x.1 x.2).trans hle'
  exact ciInf_mono hbdd_lhs fun x ↦ (qmst_primal_iSup_wdro_le hN hϱ ξHat x.1).2.2

end ExactQMSTWDRO

end Papers.arxiv_2607_11460

end
