module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kulpe, Giulio Malavolta, Simon
   Schmidt, Michael Walter, "The Grothendieck Game and Self-Testing Continuous Groups",
   arXiv:2610.06755 (v1), https://arxiv.org/abs/2610.06755. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_06755.Preliminaries
public import Papers.arxiv_2610_06755.MajoranaTsirelson
public import Papers.arxiv_2610_06755.PolarRigidity

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Tsirelson Bound, Vector Rigidity, and Projection-Strategy Optimality

This module formalizes Sections 4.1 and 4.3 (including Remark 4.9) of *The Grothendieck Game and
Self-Testing Continuous Groups* (`arXiv:2610.06755v1`) under standard Lean axioms:

1. **Tsirelson Bound** (Section 4.1, , `main.tex` L235–276):
   `grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div`,
   `integral_norm_sq_toEuclideanLin_sigmaMeasure`, `integral_norm_toEuclideanLin_le`,
   `hsNorm_momentMatrix_le`, `momentMatrix_toEuclideanLin`, `momentMatrix_coe_sphere`,
   `idVectorStrategy`, `vectorBias_idVectorStrategy`, `vectorBias_le_one_div_mul_zConst`,
   `grothendieckGame_optVectorBias`, `grothendieckGame_optQuantumBias`.
2. **Exact Optimal Vector Strategy Characterization** (`main.tex` L409–420):
   `optimal_vectorStrategy_iff`: $\beta(G_n, (a, b)) = \frac{1}{n z_n}$ iff there exists a common
   matrix isometry $V \in \mathbb{R}^{N \times n}$ with $a(x) = V x$ and $b(y) = V y$ a.e.
3. **Robust Vector Rigidity** (Section 4.3, , `main.tex` L477–520):
   `vector_rigidity`: every $\varepsilon$-optimal vector strategy of dimension $N \ge n$ is within
   $(20\sqrt{5}\,n + 2)\varepsilon$ in squared $L^2(\sigma_n)$ error of a common isometry $V$.
4. **Optimality of Linear-$n$ Dependence** (Remark 4.9, `main.tex` L523–562):
   `projCoordVec`, `projVec`, `projMatrix`, `embedProjVec`, `projVectorStrategyReduced`,
   `projVectorStrategy`, `integral_norm_projVec`,
   `integral_projCoord_mul_coord`, `integral_projReduced_mul_coord`,
   `momentMatrix_projVectorStrategy_a`,
   `momentMatrix_projVectorStrategy_b`, `vectorBias_projVectorStrategy`,
   `vectorBias_projVectorStrategyReduced`,
   `isEpsOptimalVector_projVectorStrategy`, `isEpsOptimalVector_projVectorStrategyReduced`,
   `vector_rigidity_error_projStrategy_eq`, `vector_rigidity_error_projStrategy_one`,
   `vector_rigidity_lower_bound_projStrategy`, `vector_rigidity_linear_n_optimal`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter Matrix
open scoped Topology ENNReal RealInnerProductSpace Pointwise

namespace Papers.arxiv_2610_06755

attribute [local instance] ClassicalStrategy.isProb
/-! ### 1. Hilbert–Schmidt Algebra, Integrability, and Isometry Helpers -/

private lemma hsInner_comm {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsInner A B = hsInner B A := by
  rw [hsInner_eq_sum, hsInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma hsInner_self {n N : ℕ} (A : Matrix (Fin N) (Fin n) ℝ) :
    hsInner A A = hsNormSq A := rfl

private lemma hsInner_add_left {n N : ℕ} (A B C : Matrix (Fin N) (Fin n) ℝ) :
    hsInner (A + B) C = hsInner A C + hsInner B C := by
  simp only [hsInner_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

private lemma hsInner_smul_left {n N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsInner (c • A) B = c * hsInner A B := by
  simp only [hsInner_eq_sum, Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma hsInner_smul_right {n N : ℕ} (c : ℝ) (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsInner A (c • B) = c * hsInner A B := by rw [hsInner_comm, hsInner_smul_left, hsInner_comm]

private lemma hsNormSq_smul {n N : ℕ} (c : ℝ) (A : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq (c • A) = c ^ 2 * hsNormSq A := by
  rw [← hsInner_self, hsInner_smul_left, hsInner_smul_right, hsInner_self]; ring

private lemma hsNormSq_add {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq (A + B) = hsNormSq A + 2 * hsInner A B + hsNormSq B := by
  simp only [hsNormSq_eq_sum, hsInner_eq_sum, Matrix.add_apply, Finset.mul_sum]
  simp_rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hsNormSq_sub {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq (A - B) = hsNormSq A - 2 * hsInner A B + hsNormSq B := by
  simp only [hsNormSq_eq_sum, hsInner_eq_sum, Matrix.sub_apply, Finset.mul_sum]
  simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma hsNormSq_eq_zero_iff {n N : ℕ} {M : Matrix (Fin N) (Fin n) ℝ} :
    hsNormSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    rw [hsNormSq_eq_sum] at h
    have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp h
    ext i j
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j))
  · rintro rfl; simp [hsNormSq_eq_sum]

private lemma hsInner_le_hsNorm_mul_hsNorm {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsInner A B ≤ hsNorm A * hsNorm B := by
  have hsq : hsInner A B ^ 2 ≤ hsNormSq A * hsNormSq B := by
    by_cases hB : hsNormSq B = 0
    · obtain rfl : B = 0 := hsNormSq_eq_zero_iff.mp hB
      simp [hsInner_eq_sum, hsNormSq_eq_sum]
    · have hBpos : 0 < hsNormSq B := lt_of_le_of_ne (hsNormSq_nonneg B) (Ne.symm hB)
      have h0 := hsNormSq_nonneg (A - (hsInner A B / hsNormSq B) • B)
      rw [hsNormSq_sub, hsInner_smul_right, hsNormSq_smul] at h0
      have hcalc : hsNormSq A - 2 * (hsInner A B / hsNormSq B * hsInner A B) +
          (hsInner A B / hsNormSq B) ^ 2 * hsNormSq B =
          (hsNormSq A * hsNormSq B - hsInner A B ^ 2) / hsNormSq B := by field_simp; ring
      rw [hcalc] at h0
      have hnum : 0 ≤ hsNormSq A * hsNormSq B - hsInner A B ^ 2 :=
        ((div_nonneg_iff.mp h0).resolve_right (fun h ↦ by linarith)).1
      linarith
  have hprod : (hsNorm A * hsNorm B) ^ 2 = hsNormSq A * hsNormSq B := by
    rw [mul_pow, hsNorm_sq, hsNorm_sq]
  rw [← hprod] at hsq
  nlinarith [mul_nonneg (hsNorm_nonneg A) (hsNorm_nonneg B)]

private lemma hsNormSq_avg_eq {n N : ℕ} (A B : Matrix (Fin N) (Fin n) ℝ) :
    hsNormSq ((1 / 2 : ℝ) • (A + B)) = hsInner A B + (1 / 4 : ℝ) * hsNormSq (A - B) := by
  rw [hsNormSq_smul, hsNormSq_add, hsNormSq_sub]; ring

private lemma hsNormSq_of_isMatrixIsometry {n N : ℕ} {V : Matrix (Fin N) (Fin n) ℝ}
    (hV : IsMatrixIsometry V) : hsNormSq V = (n : ℝ) := by
  rw [hsNormSq_def, isMatrixIsometry_iff.mp hV, Matrix.trace_one, Fintype.card_fin]

private lemma norm_toEuclideanLin_of_isMatrixIsometry {n N : ℕ} {V : Matrix (Fin N) (Fin n) ℝ}
    (hV : IsMatrixIsometry V) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin V x‖ = ‖x‖ := by
  have hsq : ‖Matrix.toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Matrix.toLpLin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial, WithLp.ofLp_toLp, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, isMatrixIsometry_iff.mp hV,
      Matrix.one_mulVec]
  nlinarith [norm_nonneg (Matrix.toEuclideanLin V x), norm_nonneg x]

private lemma abs_coord_le_one_of_norm_le_one {k : ℕ} {w : EuclideanSpace ℝ (Fin k)}
    (hw : ‖w‖ ≤ 1) (i : Fin k) : |w i| ≤ 1 :=
  (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le w i : |w i| ≤ ‖w‖).trans hw

private lemma integrable_coord_mul_sphere {n N : ℕ}
    {v : Sphere n → EuclideanSpace ℝ (Fin N)}
    (hv_meas : Measurable v) (hv_le : ∀ x, ‖v x‖ ≤ 1) (i : Fin N) (j : Fin n) :
    Integrable (fun x : Sphere n ↦ v x i * (x : EuclideanSpace ℝ (Fin n)) j)
      (sigmaMeasure n) := by
  refine Integrable.of_bound
    ((((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).measurable.comp hv_meas).mul
      ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).measurable.comp
        measurable_subtype_coe)).aestronglyMeasurable)
    1 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul (abs_coord_le_one_of_norm_le_one (hv_le x) i)
    (abs_coord_le_one_of_norm_le_one (norm_coe_sphere x).le j) (abs_nonneg _) zero_le_one

private lemma integrable_inner_toEuclideanLin {n N : ℕ}
    {v : Sphere n → EuclideanSpace ℝ (Fin N)}
    (hv_meas : Measurable v) (hv_le : ∀ x, ‖v x‖ ≤ 1) (A : Matrix (Fin N) (Fin n) ℝ) :
    Integrable
      (fun x : Sphere n ↦ ⟪v x, Matrix.toEuclideanLin A (x : EuclideanSpace ℝ (Fin n))⟫)
      (sigmaMeasure n) := by
  have heq : (fun x : Sphere n ↦ ⟪v x, Matrix.toEuclideanLin A (x : EuclideanSpace ℝ (Fin n))⟫) =
      fun x : Sphere n ↦ ∑ i : Fin N, ∑ j : Fin n,
        (v x i * (x : EuclideanSpace ℝ (Fin n)) j) * A i j := by
    ext x
    simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct, Matrix.mulVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
    (integrable_coord_mul_sphere hv_meas hv_le i j).mul_const (A i j)

private lemma integrable_norm_sub_toEuclideanLin_sq {n N : ℕ}
    {u : Sphere n → Sphere N} (hu : Measurable u)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : IsMatrixIsometry V) :
    Integrable (fun x : Sphere n ↦
      ‖(u x : EuclideanSpace ℝ (Fin N)) -
        Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      (sigmaMeasure n) := by
  refine Integrable.of_bound
    (((continuous_norm.measurable.comp
      ((measurable_subtype_coe.comp hu).sub
        ((Matrix.toEuclideanLin V).continuous_of_finiteDimensional.measurable.comp
          measurable_subtype_coe))).pow_const 2).aestronglyMeasurable)
    4 (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have htri : ‖(u x : EuclideanSpace ℝ (Fin N)) -
      Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by
      rw [norm_coe_sphere (u x), norm_toEuclideanLin_of_isMatrixIsometry hV,
        norm_coe_sphere]; norm_num)
  nlinarith [norm_nonneg ((u x : EuclideanSpace ℝ (Fin N)) -
    Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n)))]

/-- The standard coordinate inclusion matrix $V \in \mathbb{R}^{N \times n}$ with entries
$V_{ij} = \delta_{i, j}$. -/
def stdIsometryMatrix {n N : ℕ} : Matrix (Fin N) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val then 1 else 0

/-- Entrywise evaluation of `stdIsometryMatrix`. -/
@[simp, grind =]
lemma stdIsometryMatrix_apply {n N : ℕ} (i : Fin N) (j : Fin n) :
    (stdIsometryMatrix : Matrix (Fin N) (Fin n) ℝ) i j = if i.val = j.val then 1 else 0 := rfl

/-- `stdIsometryMatrix` is a matrix isometry ($V^{\mathsf{T}} V = I_n$) whenever $n \le N$. -/
theorem isMatrixIsometry_stdIsometryMatrix {n N : ℕ} (hN : n ≤ N) :
    IsMatrixIsometry (stdIsometryMatrix : Matrix (Fin N) (Fin n) ℝ) := by
  rw [isMatrixIsometry_iff]
  ext j k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, stdIsometryMatrix_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (⟨j.val, by omega⟩ : Fin N)]
  · simp [Fin.ext_iff]
  · intro i _ hi
    have hne : i.val ≠ j.val := fun h ↦ hi (Fin.ext h)
    simp [hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Integrating the squared distance $\|u(x) - V x\|_2^2$ for a measurable unit-sphere map $u$
and an isometry $V$ equals $2 - 2\langle T_u, V \rangle_{\mathrm{HS}}$. -/
theorem integral_norm_sub_toEuclideanLin_sq {n N : ℕ} (hn : 1 ≤ n)
    {u : Sphere n → Sphere N} (hu_meas : Measurable u)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : IsMatrixIsometry V) :
    (∫ x : Sphere n,
        ‖(u x : EuclideanSpace ℝ (Fin N)) -
          Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) =
      2 - 2 * hsInner (momentMatrix fun x : Sphere n ↦ (u x : EuclideanSpace ℝ (Fin N))) V := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  have hv_meas : Measurable (fun x : Sphere n ↦ (u x : EuclideanSpace ℝ (Fin N))) :=
    measurable_subtype_coe.comp hu_meas
  have hv_le : ∀ x : Sphere n, ‖(u x : EuclideanSpace ℝ (Fin N))‖ ≤ 1 := fun x ↦
    (norm_coe_sphere (u x)).le
  have hexpand : ∀ x : Sphere n,
      ‖(u x : EuclideanSpace ℝ (Fin N)) -
          Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        2 - 2 * ⟪(u x : EuclideanSpace ℝ (Fin N)),
          Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))⟫ := fun x ↦ by
    rw [norm_sub_sq_real, norm_coe_sphere, norm_toEuclideanLin_of_isMatrixIsometry hV,
      norm_coe_sphere]; ring
  simp_rw [hexpand]
  rw [integral_sub (integrable_const 2)
      ((integrable_inner_toEuclideanLin hv_meas hv_le V).const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    hsInner_momentMatrix_eq_integral hv_meas hv_le V]

private lemma ae_eq_toEuclideanLin_of_hsInner_eq_one {n N : ℕ} (hn : 1 ≤ n)
    {u : Sphere n → Sphere N} (hu_meas : Measurable u)
    {V : Matrix (Fin N) (Fin n) ℝ} (hV : IsMatrixIsometry V)
    (hinner : hsInner (momentMatrix fun x : Sphere n ↦ (u x : EuclideanSpace ℝ (Fin N))) V = 1) :
    ∀ᵐ x ∂sigmaMeasure n,
      (u x : EuclideanSpace ℝ (Fin N)) =
        Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n)) := by
  have hzero : (∫ x : Sphere n,
      ‖(u x : EuclideanSpace ℝ (Fin N)) -
        Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) = 0 := by
    rw [integral_norm_sub_toEuclideanLin_sq hn hu_meas hV, hinner]; ring
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_norm_sub_toEuclideanLin_sq hu_meas hV)).mp hzero
  filter_upwards [hae0] with x hx
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx))

/-! ### 2. Section 4.1: Tsirelson Bound for the Grothendieck Game -/

/-- Bilinear Hilbert–Schmidt bias formula for vector strategies in the Grothendieck game $G_n$:
$\beta(G_n, (a, b)) = \frac{1}{z_n}\langle T_a, T_b \rangle_{\mathrm{HS}}$. -/
theorem grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div (n : ℕ) (hn : 1 ≤ n) {N : ℕ}
    (S : VectorStrategy (Sphere n) (Sphere n) N) :
    (grothendieckGame n hn).vectorBias S =
      hsInner (momentMatrix fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N)))
        (momentMatrix fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))) / zConst n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  rw [grothendieckGame_vectorBias_eq]
  have hexpand : ∀ p : Sphere n × Sphere n,
      (⟪(p.1 : EuclideanSpace ℝ (Fin n)), (p.2 : EuclideanSpace ℝ (Fin n))⟫ / zConst n) *
          ⟪(S.a p.1 : EuclideanSpace ℝ (Fin N)), (S.b p.2 : EuclideanSpace ℝ (Fin N))⟫ =
        (∑ i : Fin N, ∑ j : Fin n,
          ((S.a p.1 : EuclideanSpace ℝ (Fin N)) i * (p.1 : EuclideanSpace ℝ (Fin n)) j) *
            ((S.b p.2 : EuclideanSpace ℝ (Fin N)) i * (p.2 : EuclideanSpace ℝ (Fin n)) j)) /
          zConst n := fun p ↦ by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    rw [div_mul_eq_mul_div]; congr 1
    rw [Finset.sum_mul]
    calc ∑ j : Fin n, ((p.2 : EuclideanSpace ℝ (Fin n)) j * (p.1 : EuclideanSpace ℝ (Fin n)) j) *
            ∑ i : Fin N,
              (S.b p.2 : EuclideanSpace ℝ (Fin N)) i * (S.a p.1 : EuclideanSpace ℝ (Fin N)) i
        = ∑ j : Fin n, ∑ i : Fin N,
            ((S.a p.1 : EuclideanSpace ℝ (Fin N)) i * (p.1 : EuclideanSpace ℝ (Fin n)) j) *
              ((S.b p.2 : EuclideanSpace ℝ (Fin N)) i * (p.2 : EuclideanSpace ℝ (Fin n)) j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := Finset.sum_comm
  simp_rw [hexpand]
  rw [integral_div]; congr 1
  have hint : ∀ (i : Fin N) (j : Fin n),
      Integrable (fun p : Sphere n × Sphere n ↦
        ((S.a p.1 : EuclideanSpace ℝ (Fin N)) i * (p.1 : EuclideanSpace ℝ (Fin n)) j) *
          ((S.b p.2 : EuclideanSpace ℝ (Fin N)) i * (p.2 : EuclideanSpace ℝ (Fin n)) j))
        ((sigmaMeasure n).prod (sigmaMeasure n)) := fun i j ↦
    (integrable_coord_mul_sphere (measurable_subtype_coe.comp S.measurable_a)
        (fun x ↦ (norm_coe_sphere (S.a x)).le) i j).mul_prod
      (integrable_coord_mul_sphere (measurable_subtype_coe.comp S.measurable_b)
        (fun y ↦ (norm_coe_sphere (S.b y)).le) i j)
  rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j, hsInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_prod_mul (f := fun x : Sphere n ↦
        (S.a x : EuclideanSpace ℝ (Fin N)) i * (x : EuclideanSpace ℝ (Fin n)) j)
      (g := fun y : Sphere n ↦
        (S.b y : EuclideanSpace ℝ (Fin N)) i * (y : EuclideanSpace ℝ (Fin n)) j),
    momentMatrix_apply, momentMatrix_apply]

/-- Second moment of $\|C x\|_2^2$ on the unit sphere $S^{n-1}$:
$\mathbb{E}_{x \sim \sigma_n}[\|C x\|_2^2] = \|C\|_{\mathrm{HS}}^2 / n$. -/
theorem integral_norm_sq_toEuclideanLin_sigmaMeasure (n N : ℕ)
    (C : Matrix (Fin N) (Fin n) ℝ) :
    (∫ x : Sphere n,
        ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) =
      hsNormSq C / (n : ℝ) := by
  let r : Fin N → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (fun j ↦ C i j)
  have hnorm_sq : ∀ x : Sphere n,
      ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
        ∑ i : Fin N, ⟪r i, (x : EuclideanSpace ℝ (Fin n))⟫ *
          ⟪r i, (x : EuclideanSpace ℝ (Fin n))⟫ := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : (Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))) i =
        ⟪r i, (x : EuclideanSpace ℝ (Fin n))⟫ := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, r, WithLp.ofLp_toLp]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [Real.norm_eq_abs, sq_abs, hcoord, sq]
  simp_rw [hnorm_sq]
  rw [integral_finsetSum _ fun i _ ↦ integrable_continuous_sphere (by fun_prop)]
  have hterm : ∀ i : Fin N,
      (∫ x : Sphere n,
          ⟪r i, (x : EuclideanSpace ℝ (Fin n))⟫ *
            ⟪r i, (x : EuclideanSpace ℝ (Fin n))⟫ ∂sigmaMeasure n) =
        (∑ j : Fin n, C i j ^ 2) / (n : ℝ) := fun i ↦ by
    rw [TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      finrank_euclideanSpace_fin, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [RCLike.inner_apply, conj_trivial, r, sq]
  simp_rw [hterm, ← Finset.sum_div, hsNormSq_eq_sum]

/-- Cauchy–Schwarz / Jensen upper bound on the expected Euclidean norm of $C x$:
$\mathbb{E}_{x \sim \sigma_n}[\|C x\|_2] \le \|C\|_{\mathrm{HS}} / \sqrt{n}$. -/
theorem integral_norm_toEuclideanLin_le {n N : ℕ} (hn : 1 ≤ n)
    (C : Matrix (Fin N) (Fin n) ℝ) :
    (∫ x : Sphere n,
        ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ∂sigmaMeasure n) ≤
      hsNorm C / Real.sqrt n := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  let μ : ℝ :=
    ∫ x : Sphere n, ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ∂sigmaMeasure n
  have hint1 : Integrable
      (fun x : Sphere n ↦ ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖)
      (sigmaMeasure n) := integrable_continuous_sphere (by fun_prop)
  have hint2 : Integrable
      (fun x : Sphere n ↦ ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ^ 2)
      (sigmaMeasure n) := integrable_continuous_sphere (by fun_prop)
  have hsub : Integrable (fun x : Sphere n ↦
      ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
        (2 * μ) * ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖) (sigmaMeasure n) :=
    hint2.sub (hint1.const_mul (2 * μ))
  have hvar : 0 ≤ ∫ x : Sphere n,
      (‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ - μ) ^ 2 ∂sigmaMeasure n :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (∫ x : Sphere n,
      (‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ - μ) ^ 2 ∂sigmaMeasure n) =
      (∫ x : Sphere n,
        ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) -
      μ ^ 2 := by
    have hpt : (fun x : Sphere n ↦
        (‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ - μ) ^ 2) =
        fun x : Sphere n ↦ (‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 -
          (2 * μ) * ‖Matrix.toEuclideanLin C (x : EuclideanSpace ℝ (Fin n))‖) + μ ^ 2 := by
      ext x; ring
    rw [hpt, integral_add hsub (integrable_const (μ ^ 2)),
      integral_sub hint2 (hint1.const_mul (2 * μ)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change _ - (2 * μ) * μ + μ ^ 2 = _; ring
  rw [hexp, integral_norm_sq_toEuclideanLin_sigmaMeasure] at hvar
  have hsq_le : μ ^ 2 ≤ (hsNorm C / Real.sqrt n) ^ 2 := by
    rw [div_pow, hsNorm_sq, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
  have hμ_nonneg : 0 ≤ μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hrhs_nonneg : 0 ≤ hsNorm C / Real.sqrt n :=
    div_nonneg (hsNorm_nonneg C) (Real.sqrt_nonneg _)
  nlinarith

/-- Hilbert–Schmidt norm bound for spherical moment matrices: for $n \ge 1$ and any measurable
map $v : S^{n-1} \to \mathbb{R}^N$ with $\|v(x)\|_2 \le 1$, $\|T_v\|_{\mathrm{HS}} \le 1/\sqrt{n}$.
-/
theorem hsNorm_momentMatrix_le {n N : ℕ} (hn : 1 ≤ n)
    {v : Sphere n → EuclideanSpace ℝ (Fin N)}
    (hv_meas : Measurable v) (hv_le : ∀ x, ‖v x‖ ≤ 1) :
    hsNorm (momentMatrix v) ≤ 1 / Real.sqrt n := by
  by_cases h0 : hsNorm (momentMatrix v) = 0
  · rw [h0]; positivity
  · have hpos : 0 < hsNorm (momentMatrix v) := lt_of_le_of_ne (hsNorm_nonneg _) (Ne.symm h0)
    let S := normedMomentMatrix v
    have hT_eq : hsNorm (momentMatrix v) = hsInner (momentMatrix v) S := by
      rw [show S = (hsNorm (momentMatrix v))⁻¹ • momentMatrix v from normedMomentMatrix_def v,
        hsInner_smul_right, hsInner_self, ← hsNorm_sq]
      field_simp [hpos.ne']
    calc hsNorm (momentMatrix v)
        = hsInner (momentMatrix v) S := hT_eq
      _ = ∫ x : Sphere n, ⟪v x, Matrix.toEuclideanLin S (x : EuclideanSpace ℝ (Fin n))⟫
            ∂sigmaMeasure n := hsInner_momentMatrix_eq_integral hv_meas hv_le S
      _ ≤ ∫ x : Sphere n, ‖Matrix.toEuclideanLin S (x : EuclideanSpace ℝ (Fin n))‖
            ∂sigmaMeasure n :=
          integral_mono_ae (integrable_inner_toEuclideanLin hv_meas hv_le S)
            (integrable_continuous_sphere (by fun_prop))
            (ae_of_all _ fun x ↦
              (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hv_le x)))
      _ ≤ hsNorm S / Real.sqrt n := integral_norm_toEuclideanLin_le hn S
      _ = 1 / Real.sqrt n := by rw [hsNorm_normedMomentMatrix hpos]

/-- The moment matrix of a linear map $x \mapsto M x$ on the unit sphere $S^{n-1}$ equals
$\frac{1}{n} M$. -/
theorem momentMatrix_toEuclideanLin {n N : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    momentMatrix (fun x : Sphere n ↦ Matrix.toEuclideanLin M (x : EuclideanSpace ℝ (Fin n))) =
      (1 / (n : ℝ)) • M := by
  ext i j
  rw [momentMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have hfun : (fun x : Sphere n ↦
      Matrix.toEuclideanLin M (x : EuclideanSpace ℝ (Fin n)) i *
        (x : EuclideanSpace ℝ (Fin n)) j) =
      fun x : Sphere n ↦ ⟪WithLp.toLp 2 (fun k ↦ M i k), (x : EuclideanSpace ℝ (Fin n))⟫ *
        ⟪EuclideanSpace.single j (1 : ℝ), (x : EuclideanSpace ℝ (Fin n))⟫ := by
    ext x
    congr 1
    · simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    · simp [EuclideanSpace.inner_single_left]
  rw [hfun, TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
    finrank_euclideanSpace_fin, EuclideanSpace.inner_single_right]
  simp [mul_comm, div_eq_mul_inv]

/-- The moment matrix of the identity embedding $x \mapsto x$ on $S^{n-1}$ equals
$\frac{1}{n} I_n$. -/
theorem momentMatrix_coe_sphere (n : ℕ) :
    momentMatrix (fun x : Sphere n ↦ (x : EuclideanSpace ℝ (Fin n))) =
      (1 / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hfun : (fun x : Sphere n ↦ (x : EuclideanSpace ℝ (Fin n))) =
      fun x : Sphere n ↦ Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)
        (x : EuclideanSpace ℝ (Fin n)) := by ext x i; simp
  rw [hfun, momentMatrix_toEuclideanLin]

/-- The identity vector strategy $a(x) = x$, $b(y) = y$ on $S^{n-1}$ for $G_n$. -/
def idVectorStrategy (n : ℕ) : VectorStrategy (Sphere n) (Sphere n) n where
  a := id
  b := id
  measurable_a := measurable_id
  measurable_b := measurable_id

/-- Evaluating Alice's response in `idVectorStrategy n` returns `x`. -/
@[simp, grind =]
lemma idVectorStrategy_a (n : ℕ) (x : Sphere n) : (idVectorStrategy n).a x = x := rfl

/-- Evaluating Bob's response in `idVectorStrategy n` returns `y`. -/
@[simp, grind =]
lemma idVectorStrategy_b (n : ℕ) (y : Sphere n) : (idVectorStrategy n).b y = y := rfl

/-- The identity vector strategy achieves bias $1 / (n z_n)$ in the Grothendieck game $G_n$. -/
theorem vectorBias_idVectorStrategy {n : ℕ} (hn : 1 ≤ n) :
    (grothendieckGame n hn).vectorBias (idVectorStrategy n) = 1 / ((n : ℝ) * zConst n) := by
  rw [grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div]
  change hsInner (momentMatrix fun x : Sphere n ↦ (x : EuclideanSpace ℝ (Fin n)))
      (momentMatrix fun y : Sphere n ↦ (y : EuclideanSpace ℝ (Fin n))) / zConst n = _
  rw [momentMatrix_coe_sphere, hsInner_smul_left, hsInner_smul_right, hsInner_self,
    hsNormSq_def, Matrix.transpose_one, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_ne : zConst n ≠ 0 := (zConst_pos hn).ne'
  field_simp

/-- Every vector strategy for the Grothendieck game $G_n$ has bias at most $1 / (n z_n)$. -/
theorem vectorBias_le_one_div_mul_zConst {n N : ℕ} (hn : 1 ≤ n)
    (S : VectorStrategy (Sphere n) (Sphere n) N) :
    (grothendieckGame n hn).vectorBias S ≤ 1 / ((n : ℝ) * zConst n) := by
  rw [grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div]
  have ha_le : hsNorm (momentMatrix fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N))) ≤
      1 / Real.sqrt n :=
    hsNorm_momentMatrix_le hn (measurable_subtype_coe.comp S.measurable_a)
      fun x ↦ (norm_coe_sphere (S.a x)).le
  have hb_le : hsNorm (momentMatrix fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))) ≤
      1 / Real.sqrt n :=
    hsNorm_momentMatrix_le hn (measurable_subtype_coe.comp S.measurable_b)
      fun y ↦ (norm_coe_sphere (S.b y)).le
  have hinner_le :
      hsInner (momentMatrix fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N)))
        (momentMatrix fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))) ≤ 1 / (n : ℝ) := by
    calc hsInner (momentMatrix fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N)))
            (momentMatrix fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N)))
        ≤ hsNorm (momentMatrix fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N))) *
            hsNorm (momentMatrix fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))) :=
          hsInner_le_hsNorm_mul_hsNorm _ _
      _ ≤ (1 / Real.sqrt n) * (1 / Real.sqrt n) :=
          mul_le_mul ha_le hb_le (hsNorm_nonneg _) (by positivity)
      _ = 1 / (n : ℝ) := by rw [← sq, div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc hsInner (momentMatrix fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N)))
          (momentMatrix fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))) / zConst n
      ≤ (1 / (n : ℝ)) / zConst n := div_le_div_of_nonneg_right hinner_le (zConst_pos hn).le
    _ = 1 / ((n : ℝ) * zConst n) := by rw [div_div]

/-- **Tsirelson Bound for the Grothendieck Game**: for every $n \ge 1$,
the optimal vector bias of $G_n$ equals $\beta_{\mathrm{vec}}(G_n) = \frac{1}{n z_n}$. -/
theorem grothendieckGame_optVectorBias {n : ℕ} (hn : 1 ≤ n) :
    (grothendieckGame n hn).optVectorBias = 1 / ((n : ℝ) * zConst n) := by
  apply le_antisymm
  · rw [XORGame.optVectorBias_def]
    refine csSup_le ⟨(grothendieckGame n hn).vectorBias (idVectorStrategy n),
      n, hn, idVectorStrategy n, rfl⟩ ?_
    rintro _ ⟨N, _, S, rfl⟩; exact vectorBias_le_one_div_mul_zConst hn S
  · rw [← vectorBias_idVectorStrategy hn]
    exact (grothendieckGame n hn).vectorBias_le_optVectorBias hn (idVectorStrategy n)

/-- **Quantum Tsirelson Bound for the Grothendieck Game**: for every $n \ge 1$, the optimal
quantum bias of $G_n$ equals $\beta_{\mathrm{q}}(G_n) = \frac{1}{n z_n}$. -/
theorem grothendieckGame_optQuantumBias {n : ℕ} (hn : 1 ≤ n) :
    (grothendieckGame n hn).optQuantumBias = 1 / ((n : ℝ) * zConst n) := by
  rw [XORGame.optQuantumBias_eq_optVectorBias, grothendieckGame_optVectorBias hn]

/-! ### 3. Exact Characterization of Optimal Vector Strategies -/

/-- Exact characterization of optimal vector strategies for $G_n$: a vector strategy
$S = (a, b)$ achieves the optimal bias $\frac{1}{n z_n}$ if and only if there exists a common
matrix isometry $V \in \mathbb{R}^{N \times n}$ ($V^{\mathsf{T}} V = I_n$) such that
$a(x) = V x$ and $b(y) = V y$ almost everywhere with respect to $\sigma_n$. -/
theorem optimal_vectorStrategy_iff {n N : ℕ} (hn : 1 ≤ n)
    (S : VectorStrategy (Sphere n) (Sphere n) N) :
    (grothendieckGame n hn).vectorBias S = 1 / ((n : ℝ) * zConst n) ↔
      ∃ V : Matrix (Fin N) (Fin n) ℝ, IsMatrixIsometry V ∧
        (∀ᵐ x ∂sigmaMeasure n,
          (S.a x : EuclideanSpace ℝ (Fin N)) =
            Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))) ∧
        (∀ᵐ y ∂sigmaMeasure n,
          (S.b y : EuclideanSpace ℝ (Fin N)) =
            Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hz_pos : 0 < zConst n := zConst_pos hn
  let va : Sphere n → EuclideanSpace ℝ (Fin N) := fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N))
  let vb : Sphere n → EuclideanSpace ℝ (Fin N) := fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))
  let Ta := momentMatrix va
  let Tb := momentMatrix vb
  constructor
  · intro hopt
    rw [grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div] at hopt
    have hinner_eq : hsInner Ta Tb = 1 / (n : ℝ) :=
      (div_left_inj₀ hz_pos.ne').mp (by rw [div_div]; exact hopt)
    have ha_meas : Measurable va := measurable_subtype_coe.comp S.measurable_a
    have hb_meas : Measurable vb := measurable_subtype_coe.comp S.measurable_b
    have ha_le : ∀ x, ‖va x‖ ≤ 1 := fun x ↦ (norm_coe_sphere (S.a x)).le
    have hb_le : ∀ y, ‖vb y‖ ≤ 1 := fun y ↦ (norm_coe_sphere (S.b y)).le
    have hTa_le : hsNorm Ta ≤ 1 / Real.sqrt n := hsNorm_momentMatrix_le hn ha_meas ha_le
    have hTb_le : hsNorm Tb ≤ 1 / Real.sqrt n := hsNorm_momentMatrix_le hn hb_meas hb_le
    have hcs : hsInner Ta Tb ≤ hsNorm Ta * hsNorm Tb := hsInner_le_hsNorm_mul_hsNorm Ta Tb
    have hprod_eq : (1 / Real.sqrt n) * (1 / Real.sqrt n) = 1 / (n : ℝ) := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt hn_pos.le]
    have hTa_eq : hsNorm Ta = 1 / Real.sqrt n := by
      by_contra hne
      have hstrict : hsNorm Ta * hsNorm Tb < (1 / Real.sqrt n) * (1 / Real.sqrt n) :=
        (mul_le_mul_of_nonneg_left hTb_le (hsNorm_nonneg Ta)).trans_lt
          (mul_lt_mul_of_pos_right (lt_of_le_of_ne hTa_le hne) (by positivity))
      linarith
    have hTb_eq : hsNorm Tb = 1 / Real.sqrt n := by
      by_contra hne
      have hstrict : hsNorm Ta * hsNorm Tb < (1 / Real.sqrt n) * (1 / Real.sqrt n) := by
        rw [hTa_eq]; exact mul_lt_mul_of_pos_left (lt_of_le_of_ne hTb_le hne) (by positivity)
      linarith
    have hTa_eq_Tb : Ta = Tb := by
      have hsub0 : hsNormSq (Ta - Tb) = 0 := by
        rw [hsNormSq_sub, ← hsNorm_sq, ← hsNorm_sq, hTa_eq, hTb_eq, hinner_eq,
          div_pow, one_pow, Real.sq_sqrt hn_pos.le]; ring
      exact sub_eq_zero.mp (hsNormSq_eq_zero_iff.mp hsub0)
    have hTa_pos : 0 < hsNorm Ta := by rw [hTa_eq]; positivity
    let Sa := normedMomentMatrix va
    have hTa_inner : hsNorm Ta = hsInner Ta Sa := by
      rw [show Sa = (hsNorm Ta)⁻¹ • Ta from normedMomentMatrix_def va,
        hsInner_smul_right, hsInner_self, ← hsNorm_sq]
      field_simp [hTa_pos.ne']
    have hp_mem : sqSingularValues Sa ∈ simplex n :=
      sqSingularValues_mem_simplex (hsNorm_normedMomentMatrix hTa_pos)
    have hTa_le_obj : hsNorm Ta ≤ sphereSqrtObj n (sqSingularValues Sa) := by
      rw [hTa_inner, hsInner_momentMatrix_eq_integral ha_meas ha_le Sa,
        ← integral_norm_toEuclideanLin_eq_sphereSqrtObj Sa]
      exact integral_mono_ae (integrable_inner_toEuclideanLin ha_meas ha_le Sa)
        (integrable_continuous_sphere (by fun_prop))
        (ae_of_all _ fun x ↦
          (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (ha_le x)))
    have hobj_le : sphereSqrtObj n (sqSingularValues Sa) ≤ 1 / Real.sqrt n := by
      have hF := sphereSqrtObj_le_sub_norm_sq hn hp_mem
      have hnonneg : 0 ≤ (((n : ℝ) + 4) ^ ((3 : ℝ) / 2) /
          (4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) * ((n : ℝ) + 2))) *
          ‖sqSingularValues Sa - simplexCenter n‖ ^ 2 := by positivity
      linarith
    have hp_eq : sqSingularValues Sa = simplexCenter n :=
      (sphereSqrtObj_eq_one_div_sqrt_iff hn hp_mem).mp
        (le_antisymm hobj_le (by rwa [hTa_eq] at hTa_le_obj))
    have hSaTSa : Saᵀ * Sa = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      let hH := Matrix.isHermitian_conjTranspose_mul_self Sa
      let U := hH.eigenvectorUnitary
      have hspec := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial (U : Matrix (Fin n) (Fin n) ℝ)] at hspec
      have heig : hH.eigenvalues = fun _ : Fin n ↦ (n : ℝ)⁻¹ := by
        ext i
        simpa [sqSingularValues_apply, simplexCenter_apply] using
          congrArg (fun p : EuclideanSpace ℝ (Fin n) ↦ p i) hp_eq
      have hdiag : Matrix.diagonal hH.eigenvalues =
          (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        rw [heig]; ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
      have hUUT : (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
        exact Unitary.coe_mul_star_self U
      calc Saᵀ * Sa
          = Saᴴ * Sa := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = (U : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal hH.eigenvalues *
              (U : Matrix (Fin n) (Fin n) ℝ)ᵀ := by simpa [hH, U] using hspec
        _ = (n : ℝ)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
            rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUT]
    let V : Matrix (Fin N) (Fin n) ℝ := Real.sqrt n • Sa
    have hV_iso : IsMatrixIsometry V := by
      rw [isMatrixIsometry_iff]
      simp only [V, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hSaTSa]
      rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le, mul_inv_cancel₀ hn_pos.ne', one_smul]
    have hTaV : hsInner Ta V = 1 := by
      simp only [V, hsInner_smul_right, ← hTa_inner, hTa_eq]; field_simp [hsqrt_pos.ne']
    have hTbV : hsInner Tb V = 1 := by rwa [← hTa_eq_Tb]
    exact ⟨V, hV_iso,
      ae_eq_toEuclideanLin_of_hsInner_eq_one hn S.measurable_a hV_iso hTaV,
      ae_eq_toEuclideanLin_of_hsInner_eq_one hn S.measurable_b hV_iso hTbV⟩
  · rintro ⟨V, hV_iso, ha_ae, hb_ae⟩
    rw [grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div]
    have hTa : momentMatrix va = (1 / (n : ℝ)) • V := by
      rw [← momentMatrix_toEuclideanLin V]; ext i j
      rw [momentMatrix_apply, momentMatrix_apply]
      exact integral_congr_ae (by filter_upwards [ha_ae] with x hx; dsimp only [va]; rw [hx])
    have hTb : momentMatrix vb = (1 / (n : ℝ)) • V := by
      rw [← momentMatrix_toEuclideanLin V]; ext i j
      rw [momentMatrix_apply, momentMatrix_apply]
      exact integral_congr_ae (by filter_upwards [hb_ae] with y hy; dsimp only [vb]; rw [hy])
    change hsInner (momentMatrix va) (momentMatrix vb) / zConst n = 1 / ((n : ℝ) * zConst n)
    rw [hTa, hTb, hsInner_smul_left, hsInner_smul_right, hsInner_self,
      hsNormSq_of_isMatrixIsometry hV_iso]
    field_simp [hn_pos.ne', hz_pos.ne']

/-! ### 4. Section 4.3: Robust Vector Rigidity -/

/-- **Robust Vector Rigidity**: for $1 \le n \le N$, $\varepsilon \ge 0$,
and any $\varepsilon$-optimal vector strategy $S = (a, b)$ of dimension $N$ for the Grothendieck
game $G_n$, there exists a common matrix isometry $V \in \mathbb{R}^{N \times n}$
($V^{\mathsf{T}} V = I_n$) such that
$\mathbb{E}_{x \sim \sigma_n}[\|a(x) - V x\|_2^2] +
\mathbb{E}_{y \sim \sigma_n}[\|b(y) - V y\|_2^2] \le (20\sqrt{5}\,n + 2)\varepsilon$. -/
theorem vector_rigidity {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) {ε : ℝ} (hε : 0 ≤ ε)
    (S : VectorStrategy (Sphere n) (Sphere n) N)
    (hopt : (grothendieckGame n hn).IsEpsOptimalVector ε S) :
    ∃ V : Matrix (Fin N) (Fin n) ℝ, IsMatrixIsometry V ∧
      (∫ x : Sphere n,
        ‖(S.a x : EuclideanSpace ℝ (Fin N)) -
          Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
      (∫ y : Sphere n,
        ‖(S.b y : EuclideanSpace ℝ (Fin N)) -
          Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) ≤
      (20 * Real.sqrt 5 * (n : ℝ) + 2) * ε := by
  have : IsProbabilityMeasure (sigmaMeasure n) := isProbabilityMeasure_sigmaMeasure hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  by_cases hε1 : 1 ≤ ε
  · refine ⟨stdIsometryMatrix, isMatrixIsometry_stdIsometryMatrix hN, ?_⟩
    have hV := isMatrixIsometry_stdIsometryMatrix hN
    have hbound : ∀ (u : Sphere n → Sphere N), Measurable u →
        (∫ x : Sphere n,
          ‖(u x : EuclideanSpace ℝ (Fin N)) -
            Matrix.toEuclideanLin (stdIsometryMatrix : Matrix (Fin N) (Fin n) ℝ)
              (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) ≤ 4 := fun u hu ↦ by
      calc _ ≤ ∫ _ : Sphere n, (4 : ℝ) ∂sigmaMeasure n := by
            refine integral_mono (integrable_norm_sub_toEuclideanLin_sq hu hV)
              (integrable_const 4) fun x ↦ ?_
            have htri : ‖(u x : EuclideanSpace ℝ (Fin N)) -
                Matrix.toEuclideanLin (stdIsometryMatrix : Matrix (Fin N) (Fin n) ℝ)
                  (x : EuclideanSpace ℝ (Fin n))‖ ≤ 2 :=
              (norm_sub_le _ _).trans (by
                rw [norm_coe_sphere (u x), norm_toEuclideanLin_of_isMatrixIsometry hV,
                  norm_coe_sphere]; norm_num)
            nlinarith [norm_nonneg ((u x : EuclideanSpace ℝ (Fin N)) -
              Matrix.toEuclideanLin (stdIsometryMatrix : Matrix (Fin N) (Fin n) ℝ)
                (x : EuclideanSpace ℝ (Fin n)))]
        _ = 4 := by simp
    have hsqrt5 : (2 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    have h8 : (8 : ℝ) ≤ (20 * Real.sqrt 5 * (n : ℝ) + 2) * ε := by
      have hc : (8 : ℝ) ≤ 20 * Real.sqrt 5 * (n : ℝ) + 2 := by nlinarith
      nlinarith
    linarith [hbound S.a S.measurable_a, hbound S.b S.measurable_b]
  · have hε_lt : ε < 1 := lt_of_not_ge hε1
    let va : Sphere n → EuclideanSpace ℝ (Fin N) := fun x ↦ (S.a x : EuclideanSpace ℝ (Fin N))
    let vb : Sphere n → EuclideanSpace ℝ (Fin N) := fun y ↦ (S.b y : EuclideanSpace ℝ (Fin N))
    let v : Sphere n → EuclideanSpace ℝ (Fin N) := fun x ↦ (1 / 2 : ℝ) • (va x + vb x)
    have hva_meas : Measurable va := measurable_subtype_coe.comp S.measurable_a
    have hvb_meas : Measurable vb := measurable_subtype_coe.comp S.measurable_b
    have hv_meas : Measurable v := Measurable.const_smul (hva_meas.add hvb_meas) (1 / 2 : ℝ)
    have hv_le : ∀ x : Sphere n, ‖v x‖ ≤ 1 := fun x ↦ by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have htri : ‖va x + vb x‖ ≤ 2 :=
        (norm_add_le _ _).trans (by rw [norm_coe_sphere (S.a x), norm_coe_sphere (S.b x)]; norm_num)
      linarith
    let Ta := momentMatrix va
    let Tb := momentMatrix vb
    let Tv := momentMatrix v
    have hTv_eq : Tv = (1 / 2 : ℝ) • (Ta + Tb) := by
      ext i j
      simp only [Tv, Ta, Tb, momentMatrix_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
        v, PiLp.smul_apply, PiLp.add_apply]
      have hpt : (fun x : Sphere n ↦
          1 / 2 * (va x i + vb x i) * (x : EuclideanSpace ℝ (Fin n)) j) =
          fun x : Sphere n ↦ (1 / 2 : ℝ) * (va x i * (x : EuclideanSpace ℝ (Fin n)) j +
            vb x i * (x : EuclideanSpace ℝ (Fin n)) j) := by ext x; ring
      rw [hpt, integral_const_mul,
        integral_add
          (integrable_coord_mul_sphere hva_meas (fun x ↦ (norm_coe_sphere (S.a x)).le) i j)
          (integrable_coord_mul_sphere hvb_meas (fun y ↦ (norm_coe_sphere (S.b y)).le) i j)]
    have hinner_ge : (1 - ε) * (1 / (n : ℝ)) ≤ hsInner Ta Tb := by
      rw [XORGame.isEpsOptimalVector_iff, grothendieckGame_optVectorBias hn,
        grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div] at hopt
      have hz_pos : 0 < zConst n := zConst_pos hn
      have hmul := mul_le_mul_of_nonneg_right hopt hz_pos.le
      have hlhs : (1 - ε) * (1 / ((n : ℝ) * zConst n)) * zConst n = (1 - ε) * (1 / (n : ℝ)) := by
        field_simp [hn_pos.ne', hz_pos.ne']
      have hrhs : hsInner Ta Tb / zConst n * zConst n = hsInner Ta Tb :=
        div_mul_cancel₀ _ hz_pos.ne'
      change (1 - ε) * (1 / ((n : ℝ) * zConst n)) * zConst n ≤ hsInner Ta Tb / zConst n * zConst n
        at hmul
      rwa [hlhs, hrhs] at hmul
    have hTv_sq_ge : (1 - ε) * (1 / (n : ℝ)) ≤ hsNormSq Tv := by
      rw [hTv_eq, hsNormSq_avg_eq]
      have : 0 ≤ (1 / 4 : ℝ) * hsNormSq (Ta - Tb) := mul_nonneg (by norm_num) (hsNormSq_nonneg _)
      linarith
    have hTv_pos : 0 < hsNorm Tv := by
      rw [hsNorm_def]
      exact Real.sqrt_pos.mpr
        (lt_of_lt_of_le (mul_pos (sub_pos.mpr hε_lt) (one_div_pos.mpr hn_pos)) hTv_sq_ge)
    obtain ⟨V, hV_iso, _, hpolar⟩ :=
      exists_isometry_normedMomentMatrix_sub_le hn hN hv_meas hv_le hTv_pos
    refine ⟨V, hV_iso, ?_⟩
    let Sv := normedMomentMatrix v
    let Kn : ℝ :=
      4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) /
        ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)
    have hKn_le : Kn ≤ 20 * Real.sqrt 5 * (n : ℝ) := polarIsometryConst_le n
    have hKn_ge_two : (2 : ℝ) ≤ Kn := by
      have hrpow_le : ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) ≤ (5 * (n : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      rw [Real.mul_rpow (by norm_num) hn_pos.le] at hrpow_le
      rw [show Kn = 4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) /
        ((n : ℝ) + 4) ^ ((3 : ℝ) / 2) from rfl, le_div_iff₀ (by positivity)]
      calc 2 * ((n : ℝ) + 4) ^ ((3 : ℝ) / 2)
          ≤ (4 * ((n : ℝ) + 2)) * ((5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
            mul_le_mul (by linarith) hrpow_le (by positivity) (by positivity)
        _ = 4 * (5 : ℝ) ^ ((3 : ℝ) / 2) * (n : ℝ) ^ ((3 : ℝ) / 2) * ((n : ℝ) + 2) := by ring
    let t : ℝ := Real.sqrt n * hsNorm Tv
    have ht_nonneg : 0 ≤ t := mul_nonneg (Real.sqrt_nonneg _) (hsNorm_nonneg _)
    have ht_le_one : t ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hsNorm_momentMatrix_le hn hv_meas hv_le) hsqrt_pos.le).trans_eq
        (mul_one_div_cancel hsqrt_pos.ne')
    have h1_sub_tsq : 1 - t ^ 2 ≤ ε := by
      have ht_sq : t ^ 2 = (n : ℝ) * hsNormSq Tv := by
        dsimp only [t]; rw [mul_pow, Real.sq_sqrt hn_pos.le, hsNorm_sq]
      rw [ht_sq]
      have hmul := mul_le_mul_of_nonneg_left hTv_sq_ge hn_pos.le
      have hcancel : (n : ℝ) * ((1 - ε) * (1 / (n : ℝ))) = 1 - ε := by field_simp [hn_pos.ne']
      linarith
    have hSvV : hsNormSq (Sv - (1 / Real.sqrt n) • V) =
        2 - (2 / Real.sqrt n) * hsInner Sv V := by
      rw [hsNormSq_sub, ← hsNorm_sq, hsNorm_normedMomentMatrix hTv_pos, one_pow,
        hsInner_smul_right, hsNormSq_smul, hsNormSq_of_isMatrixIsometry hV_iso, div_pow, one_pow,
        Real.sq_sqrt hn_pos.le]
      field_simp [hn_pos.ne', hsqrt_pos.ne']; ring
    have hsum_err :
        (∫ x : Sphere n,
          ‖va x - Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
        (∫ y : Sphere n,
          ‖vb y - Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) =
        4 * (1 - t) + 2 * t * hsNormSq (Sv - (1 / Real.sqrt n) • V) := by
      rw [integral_norm_sub_toEuclideanLin_sq hn S.measurable_a hV_iso,
        integral_norm_sub_toEuclideanLin_sq hn S.measurable_b hV_iso, hSvV]
      have hTv_inner : hsInner Ta V + hsInner Tb V = 2 * hsNorm Tv * hsInner Sv V := by
        rw [← hsInner_add_left]
        have h1 : (2 : ℝ) • Tv = Ta + Tb := by rw [hTv_eq, smul_smul]; norm_num
        have h2 : Tv = hsNorm Tv • Sv := by
          rw [show Sv = (hsNorm Tv)⁻¹ • Tv from normedMomentMatrix_def v, smul_smul,
            mul_inv_cancel₀ hTv_pos.ne', one_smul]
        have hsum_eq : Ta + Tb = (2 * hsNorm Tv) • Sv := by
          calc Ta + Tb = (2 : ℝ) • Tv := h1.symm
            _ = (2 : ℝ) • (hsNorm Tv • Sv) := congrArg ((2 : ℝ) • ·) h2
            _ = (2 * hsNorm Tv) • Sv := by rw [smul_smul]
        rw [hsum_eq, hsInner_smul_left]
      change (2 - 2 * hsInner Ta V) + (2 - 2 * hsInner Tb V) = _
      have hcomb : (2 - 2 * hsInner Ta V) + (2 - 2 * hsInner Tb V) =
          4 - 2 * (hsInner Ta V + hsInner Tb V) := by ring
      rw [hcomb, hTv_inner]; dsimp only [t]; field_simp [hsqrt_pos.ne']; ring
    have hstep1 : 4 * (1 - t) + 2 * t * hsNormSq (Sv - (1 / Real.sqrt n) • V) ≤
        4 * (1 - t) + 2 * Kn * t * (1 - t) := by
      have hmul := mul_le_mul_of_nonneg_left hpolar (by positivity : 0 ≤ 2 * t); linarith
    have hstep2 : 4 * (1 - t) + 2 * Kn * t * (1 - t) ≤ (Kn + 2) * (1 - t ^ 2) := by
      have hrew : 4 * (1 - t) + 2 * Kn * t * (1 - t) =
          4 * (1 - t ^ 2) + (2 * Kn - 4) * (t * (1 - t)) := by ring
      have hquad : t * (1 - t) ≤ (1 - t ^ 2) / 2 := by nlinarith
      rw [hrew]
      have hmul := mul_le_mul_of_nonneg_left hquad (by linarith : 0 ≤ 2 * Kn - 4); linarith
    have hstep3 : (Kn + 2) * (1 - t ^ 2) ≤ (20 * Real.sqrt 5 * (n : ℝ) + 2) * ε :=
      (mul_le_mul_of_nonneg_left h1_sub_tsq (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hε)
    change (∫ x : Sphere n,
        ‖va x - Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
      (∫ y : Sphere n,
        ‖vb y - Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) ≤ _
    rw [hsum_err]
    exact hstep1.trans (hstep2.trans hstep3)

/-! ### 5. Remark 4.9: Projection Strategy and Optimality of Linear-$n$ Dependence -/

/-- Projection of $x \in \mathbb{R}^n$ onto its first $n - 2$ coordinates in $\mathbb{R}^{n-2}$. -/
def projCoordVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n - 2)) :=
  WithLp.toLp 2 fun i : Fin (n - 2) ↦ x ⟨i.val, by omega⟩

/-- Coordinate evaluation of `projCoordVec`. -/
@[simp, grind =]
lemma projCoordVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n - 2)) :
    projCoordVec x i = x ⟨i.val, by omega⟩ := rfl

/-- Orthogonal projection $Q x \in \mathbb{R}^n$ onto the first $n - 2$ coordinates. -/
def projVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if i.val < n - 2 then x i else 0

/-- Coordinate evaluation of `projVec`. -/
@[simp, grind =]
lemma projVec_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    projVec x i = if i.val < n - 2 then x i else 0 := rfl

/-- The diagonal orthogonal projection matrix $Q \in \mathbb{R}^{n \times n}$ onto the first
$n - 2$ coordinates. -/
def projMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i : Fin n ↦ if i.val < n - 2 then (1 : ℝ) else 0

/-- Definitional expansion of `projMatrix`. -/
lemma projMatrix_def (n : ℕ) :
    projMatrix n = Matrix.diagonal fun i : Fin n ↦ if i.val < n - 2 then (1 : ℝ) else 0 := rfl

/-- Entrywise evaluation of `projMatrix`. -/
@[simp, grind =]
lemma projMatrix_apply (n : ℕ) (i j : Fin n) :
    projMatrix n i j = if i = j then (if i.val < n - 2 then (1 : ℝ) else 0) else 0 := by
  simp [projMatrix_def, Matrix.diagonal_apply]

/-- Zero-padding embedding $\mathbb{R}^{n-2} \hookrightarrow \mathbb{R}^n$ into the first $n - 2$
coordinates. -/
def embedProjVec {n : ℕ} (v : EuclideanSpace ℝ (Fin (n - 2))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ if h : i.val < n - 2 then v ⟨i.val, h⟩ else 0

/-- Coordinate evaluation of `embedProjVec`. -/
@[simp, grind =]
lemma embedProjVec_apply {n : ℕ} (v : EuclideanSpace ℝ (Fin (n - 2))) (i : Fin n) :
    embedProjVec v i = if h : i.val < n - 2 then v ⟨i.val, h⟩ else 0 := rfl

/-- `embedProjVec` preserves the real inner product. -/
lemma inner_embedProjVec {n : ℕ} (u v : EuclideanSpace ℝ (Fin (n - 2))) :
    ⟪embedProjVec u, embedProjVec v⟫ = ⟪u, v⟫ := by
  simp only [PiLp.inner_apply, embedProjVec_apply, RCLike.inner_apply, conj_trivial]
  let emb : Fin (n - 2) ↪ Fin n := Fin.castLEEmb (by omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.isLt]
  · intro i _ hi
    have hnot : ¬ i.val < n - 2 := fun hlt ↦
      hi (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hnot]

/-- `embedProjVec` preserves the Euclidean norm. -/
lemma norm_embedProjVec {n : ℕ} (u : EuclideanSpace ℝ (Fin (n - 2))) :
    ‖embedProjVec u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_embedProjVec, ← norm_eq_sqrt_real_inner]

private lemma embedProjVec_projCoordVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    embedProjVec (projCoordVec x) = projVec x := by
  ext i; by_cases hi : i.val < n - 2 <;> simp [hi]

/-- The norms of `projCoordVec x` and `projVec x` coincide. -/
lemma norm_projCoordVec_eq_norm_projVec {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖projCoordVec x‖ = ‖projVec x‖ := by
  rw [← embedProjVec_projCoordVec x, norm_embedProjVec]

/-- The squared norm of `projVec x` equals the sum of squared first $n - 2$ coordinates. -/
lemma norm_projVec_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖projVec x‖ ^ 2 = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2), x i ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    by_cases hi : i.val < n - 2 <;> simp [hi, Real.norm_eq_abs]

/-- `projCoordVec` is Borel measurable. -/
lemma measurable_projCoordVec {n : ℕ} : Measurable (projCoordVec (n := n)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (n - 2) ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) ⟨i.val, by omega⟩).measurable)

/-- `embedProjVec` is Borel measurable. -/
lemma measurable_embedProjVec {n : ℕ} : Measurable (embedProjVec (n := n)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  by_cases hi : i.val < n - 2
  · simp only [hi, ↓reduceDIte]
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n - 2) ↦ ℝ) ⟨i.val, hi⟩).measurable
  · simp only [hi, ↓reduceDIte]; exact measurable_const

/-- The normalized projection vector strategy viewed as taking values in
$S^{n-3} \subset \mathbb{R}^{n-2}$ ($n \ge 3$): $a(x) = b(x) = Q x / \|Q x\|_2$ when $Q x \ne 0$,
and $a(x) = b(x) = e_0$ when $Q x = 0$. -/
def projVectorStrategyReduced (n : ℕ) (hn : 3 ≤ n) :
    VectorStrategy (Sphere n) (Sphere n) (n - 2) :=
  let f : Sphere n → Sphere (n - 2) := fun x ↦
    if h : projCoordVec (x : EuclideanSpace ℝ (Fin n)) = 0 then
      ⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩
    else
      ⟨‖projCoordVec (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
          projCoordVec (x : EuclideanSpace ℝ (Fin n)), by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
  have hf : Measurable f := by
    have hcomp : Measurable (fun x : Sphere n ↦ projCoordVec (x : EuclideanSpace ℝ (Fin n))) :=
      measurable_projCoordVec.comp measurable_subtype_coe
    have hset : MeasurableSet
        {x : Sphere n | projCoordVec (x : EuclideanSpace ℝ (Fin n)) = 0} :=
      measurableSet_eq_fun hcomp measurable_const
    have hval : Measurable (fun x : Sphere n ↦ (f x : EuclideanSpace ℝ (Fin (n - 2)))) := by
      have hfun : (fun x : Sphere n ↦ (f x : EuclideanSpace ℝ (Fin (n - 2)))) =
          fun x : Sphere n ↦ if projCoordVec (x : EuclideanSpace ℝ (Fin n)) = 0 then
            EuclideanSpace.single ⟨0, by omega⟩ 1
          else
            ‖projCoordVec (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
              projCoordVec (x : EuclideanSpace ℝ (Fin n)) := by
        ext x i; dsimp only [f]; split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hset measurable_const
        ((continuous_norm.measurable.comp hcomp).inv.smul hcomp)
    exact hval.subtype_mk
  { a := f, b := f, measurable_a := hf, measurable_b := hf }

/-- The normalized projection vector strategy embedded in $S^{n-1} \subset \mathbb{R}^n$
($n \ge 3$), with $a(x) = b(x) = Q x / \|Q x\|_2$ when $Q x \ne 0$ and $e_0$ when $Q x = 0$. -/
def projVectorStrategy (n : ℕ) (hn : 3 ≤ n) : VectorStrategy (Sphere n) (Sphere n) n where
  a x := ⟨embedProjVec ((projVectorStrategyReduced n hn).a x : EuclideanSpace ℝ (Fin (n - 2))), by
    rw [mem_sphere_zero_iff_norm, norm_embedProjVec, norm_coe_sphere]⟩
  b y := ⟨embedProjVec ((projVectorStrategyReduced n hn).b y : EuclideanSpace ℝ (Fin (n - 2))), by
    rw [mem_sphere_zero_iff_norm, norm_embedProjVec, norm_coe_sphere]⟩
  measurable_a :=
    (measurable_embedProjVec.comp
      (measurable_subtype_coe.comp (projVectorStrategyReduced n hn).measurable_a)).subtype_mk
  measurable_b :=
    (measurable_embedProjVec.comp
      (measurable_subtype_coe.comp (projVectorStrategyReduced n hn).measurable_b)).subtype_mk

/-- Alice and Bob use identical response maps in `projVectorStrategyReduced`. -/
lemma projVectorStrategyReduced_b_eq_a (n : ℕ) (hn : 3 ≤ n) (x : Sphere n) :
    (projVectorStrategyReduced n hn).b x = (projVectorStrategyReduced n hn).a x := rfl

/-- Alice and Bob use identical response maps in `projVectorStrategy`. -/
lemma projVectorStrategy_b_eq_a (n : ℕ) (hn : 3 ≤ n) (x : Sphere n) :
    (projVectorStrategy n hn).b x = (projVectorStrategy n hn).a x := rfl

/-- Coordinate relationship between `projVectorStrategy` and `projVectorStrategyReduced`. -/
lemma projVectorStrategy_a_apply {n : ℕ} (hn : 3 ≤ n) (x : Sphere n) (j : Fin n) :
    ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) j =
      if hj : j.val < n - 2 then
        ((projVectorStrategyReduced n hn).a x : EuclideanSpace ℝ (Fin (n - 2))) ⟨j.val, hj⟩
      else 0 := rfl

/-- Whenever $Q x \ne 0$, the response of `projVectorStrategy n hn` equals $Q x / \|Q x\|_2$. -/
lemma projVectorStrategy_a_of_ne_zero {n : ℕ} (hn : 3 ≤ n) {x : Sphere n}
    (hx : projVec (x : EuclideanSpace ℝ (Fin n)) ≠ 0) :
    ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) =
      ‖projVec (x : EuclideanSpace ℝ (Fin n))‖⁻¹ • projVec (x : EuclideanSpace ℝ (Fin n)) := by
  have hc : projCoordVec (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := fun h0 ↦
    hx (by rw [← embedProjVec_projCoordVec, h0]; ext i; simp)
  ext j
  rw [projVectorStrategy_a_apply]
  have hred : ((projVectorStrategyReduced n hn).a x : EuclideanSpace ℝ (Fin (n - 2))) =
      ‖projCoordVec (x : EuclideanSpace ℝ (Fin n))‖⁻¹ •
        projCoordVec (x : EuclideanSpace ℝ (Fin n)) := by
    simp [projVectorStrategyReduced, hc]
  rw [hred]
  by_cases hj : j.val < n - 2 <;> simp [hj, norm_projCoordVec_eq_norm_projVec]

/-- Correlations of `projVectorStrategy` and `projVectorStrategyReduced` coincide pointwise. -/
lemma projVectorStrategy_corr_eq_reduced {n : ℕ} (hn : 3 ≤ n) (x y : Sphere n) :
    (projVectorStrategy n hn).corr x y = (projVectorStrategyReduced n hn).corr x y := by
  rw [VectorStrategy.corr_apply, VectorStrategy.corr_apply]
  exact inner_embedProjVec _ _

private lemma card_filter_lt_sub_two {n : ℕ} (hn : 3 ≤ n) :
    (Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2)).card = n - 2 := by
  let emb : Fin (n - 2) ↪ Fin n := Fin.castLEEmb (by omega)
  have heq : Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2) = Finset.univ.map emb := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma map_norm_projVec_sq_sigmaMeasure {n : ℕ} (hn : 3 ≤ n) :
    (sigmaMeasure n).map (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
      ProbabilityTheory.betaMeasure (((n : ℝ) - 2) / 2) 1 := by
  let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2)
  have hs_ne : s.Nonempty := ⟨⟨0, by omega⟩, by simp [s]; omega⟩
  have hsc_ne : sᶜ.Nonempty := ⟨⟨n - 1, by omega⟩, by simp [s]; omega⟩
  have hs_card : s.card = n - 2 := card_filter_lt_sub_two hn
  have hsc_card : sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, hs_card]; omega
  have hfun : (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
      fun x : Sphere n ↦ ∑ i ∈ s, (x : EuclideanSpace ℝ (Fin n)) i ^ 2 :=
    funext fun x ↦ norm_projVec_sq (x : EuclideanSpace ℝ (Fin n))
  rw [hfun]
  change (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
      (fun u ↦ ∑ i ∈ s, (u.val i) ^ 2) = _
  rw [TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hs_card, hsc_card,
    Nat.cast_sub (by omega : 2 ≤ n)]
  norm_num

/-- Almost every point $x \sim \sigma_n$ ($n \ge 3$) has nonvanishing projection $Q x \ne 0$. -/
lemma ae_projVec_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    ∀ᵐ (x : Sphere n) ∂sigmaMeasure n, projVec (x : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
  have hf_meas : Measurable (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2) := by
    have hfun : (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2) =
        fun x : Sphere n ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2),
          (x : EuclideanSpace ℝ (Fin n)) i ^ 2 :=
      funext fun x ↦ norm_projVec_sq (x : EuclideanSpace ℝ (Fin n))
    rw [hfun]; fun_prop
  have hae : ∀ᵐ t ∂((sigmaMeasure n).map
      (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2)),
      t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [map_norm_projVec_sq_sigmaMeasure hn]
    exact TauCeti.Probability.ae_mem_Ioo_betaMeasure _ _
  have hae' : ∀ᵐ (x : Sphere n) ∂sigmaMeasure n,
      ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (ae_map_iff hf_meas.aemeasurable measurableSet_Ioo).mp hae
  filter_upwards [hae'] with x hx h0
  rw [h0, norm_zero, zero_pow two_ne_zero] at hx
  exact lt_irrefl 0 hx.1

/-- Expected Euclidean norm of the orthogonal projection onto the first $n - 2$ coordinates
($n \ge 3$): $\mathbb{E}_{x \sim \sigma_n}[\|Q x\|_2] = \frac{n - 2}{n - 1}$. -/
theorem integral_norm_projVec {n : ℕ} (hn : 3 ≤ n) :
    (∫ x : Sphere n, ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ∂sigmaMeasure n) =
      ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
  let f : Sphere n → ℝ := fun x ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2
  let g : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) * (1 - t) ^ (0 : ℝ)
  have hf_meas : Measurable f := by
    have hfun : f = fun x : Sphere n ↦
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2),
          (x : EuclideanSpace ℝ (Fin n)) i ^ 2 :=
      funext fun x ↦ norm_projVec_sq (x : EuclideanSpace ℝ (Fin n))
    rw [hfun]; fun_prop
  have hg_meas : Measurable g := by fun_prop
  have hrew : ∀ x : Sphere n, ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ = g (f x) := fun x ↦ by
    dsimp only [f, g]
    rw [Real.rpow_zero, mul_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hrew]
  rw [← integral_map hf_meas.aemeasurable hg_meas.aestronglyMeasurable,
    map_norm_projVec_sq_sigmaMeasure hn]
  have hn_gt2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
  have hα : (0 : ℝ) < ((n : ℝ) - 2) / 2 := by linarith
  rw [TauCeti.Probability.integral_rpow_mul_one_sub_rpow_betaMeasure hα zero_lt_one
    (by linarith) (by linarith)]
  have hbeta_one : ∀ {a : ℝ}, 0 < a → ProbabilityTheory.beta a 1 = 1 / a := fun {a} ha ↦ by
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one ha.ne']
    have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
    field_simp
  rw [add_zero, hbeta_one (by linarith), hbeta_one hα]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by linarith
  field_simp; ring

private def coordReflectEquiv {n : ℕ} (k : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = k then -v i else v i
    invFun := fun v ↦ WithLp.toLp 2 fun i ↦ if i = k then -v i else v i
    map_add' := fun u v ↦ by
      ext i
      by_cases hi : i = k
      · simp only [hi, ↓reduceIte, PiLp.add_apply]; ring
      · simp [hi]
    map_smul' := fun c v ↦ by ext i; by_cases hi : i = k <;> simp [hi]
    left_inv := fun v ↦ by ext i; by_cases hi : i = k <;> simp [hi]
    right_inv := fun v ↦ by ext i; by_cases hi : i = k <;> simp [hi]
    norm_map' := fun v ↦ by
      change ‖(WithLp.toLp 2 fun i ↦ if i = k then -v i else v i :
        EuclideanSpace ℝ (Fin n))‖ = ‖v‖
      have hsq : ‖(WithLp.toLp 2 fun i ↦ if i = k then -v i else v i :
          EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i = k <;> simp [hi]
      nlinarith [norm_nonneg (WithLp.toLp 2 fun i ↦ if i = k then -v i else v i :
        EuclideanSpace ℝ (Fin n)), norm_nonneg v] }

/-- Correlation moments of the projection strategy: for $n \ge 3$ and $j, k \in \mathrm{Fin}\,n$,
$\mathbb{E}_{x \sim \sigma_n}[a(x)_j x_k] = \frac{1}{n - 1}$ if $j < n - 2$ and $j = k$, and $0$
otherwise. -/
theorem integral_projCoord_mul_coord {n : ℕ} (hn : 3 ≤ n) (j k : Fin n) :
    (∫ x : Sphere n,
        ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) j *
          (x : EuclideanSpace ℝ (Fin n)) k ∂sigmaMeasure n) =
      if j.val < n - 2 ∧ j = k then 1 / ((n : ℝ) - 1) else 0 := by
  by_cases hj : j.val < n - 2
  · let g : Fin n → Fin n → Sphere n → ℝ := fun p q x ↦
      ((x : EuclideanSpace ℝ (Fin n)) p * (x : EuclideanSpace ℝ (Fin n)) q) /
        ‖projVec (x : EuclideanSpace ℝ (Fin n))‖
    have hg_meas : ∀ p q : Fin n, Measurable (g p q) := fun p q ↦ by
      have hnorm : Measurable (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖) := by
        have hfun : (fun x : Sphere n ↦ ‖projVec (x : EuclideanSpace ℝ (Fin n))‖) =
            fun x : Sphere n ↦ Real.sqrt
              (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2),
                (x : EuclideanSpace ℝ (Fin n)) i ^ 2) := by
          ext x; rw [← norm_projVec_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [hfun]; fun_prop
      exact (((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) p).measurable.comp
          measurable_subtype_coe).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) q).measurable.comp
          measurable_subtype_coe)).div hnorm
    have hae_eq : (∫ x : Sphere n,
        ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) j *
          (x : EuclideanSpace ℝ (Fin n)) k ∂sigmaMeasure n) =
        ∫ x : Sphere n, g j k x ∂sigmaMeasure n := by
      refine integral_congr_ae ?_
      filter_upwards [ae_projVec_ne_zero hn] with x hx
      rw [projVectorStrategy_a_of_ne_zero hn hx]
      simp only [PiLp.smul_apply, projVec_apply, hj, ↓reduceIte, smul_eq_mul, g]; ring
    rw [hae_eq]
    by_cases hjk : j = k
    · subst hjk
      simp only [hj, and_self, ↓reduceIte]
      let s : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < n - 2)
      have hdiag_eq : ∀ i : Fin n, i.val < n - 2 →
          (∫ x : Sphere n, g i i x ∂sigmaMeasure n) =
            ∫ x : Sphere n, g j j x ∂sigmaMeasure n := fun i hi ↦ by
        let π : Equiv.Perm (Fin n) := Equiv.swap i j
        let P : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
          LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π
        let Ps : Sphere n → Sphere n := Subtype.map P (fun x hx ↦ by simpa using hx)
        have hPs_meas : Measurable Ps := P.continuous.measurable.subtype_map _
        have hmem : ∀ a : Fin n, a.val < n - 2 → (π a).val < n - 2 := fun a ha ↦ by
          by_cases hai : a = i
          · subst hai; simpa [π] using hj
          · by_cases haj : a = j
            · subst haj; simpa [π] using hi
            · simpa [π, Equiv.swap_apply_of_ne_of_ne hai haj] using ha
        have hnorm_P : ∀ x : Sphere n,
            ‖projVec (Ps x : EuclideanSpace ℝ (Fin n))‖ =
              ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ := fun x ↦ by
          have hsq : ‖projVec (Ps x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
              ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            rw [norm_projVec_sq, norm_projVec_sq]
            refine Finset.sum_bij (fun a _ ↦ π a)
              (fun a ha ↦ Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hmem a (Finset.mem_filter.mp ha).2⟩)
              (fun _ _ _ _ h ↦ π.injective h)
              (fun b hb ↦ ⟨π b, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hmem b (Finset.mem_filter.mp hb).2⟩, by simp [π]⟩)
              (fun a _ ↦ by simp [Ps, P, LinearIsometryEquiv.piLpCongrLeft_apply, π])
          nlinarith [norm_nonneg (projVec (Ps x : EuclideanSpace ℝ (Fin n))),
            norm_nonneg (projVec (x : EuclideanSpace ℝ (Fin n)))]
        conv_lhs => rw [show sigmaMeasure n = (sigmaMeasure n).map Ps from
          P.map_uniformSphereMeasure.symm]
        rw [integral_map hPs_meas.aemeasurable (hg_meas i i).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [g]
        rw [hnorm_P x]
        have hcoord : (Ps x : EuclideanSpace ℝ (Fin n)) i = (x : EuclideanSpace ℝ (Fin n)) j := by
          simp [Ps, P, LinearIsometryEquiv.piLpCongrLeft_apply, π]
        rw [hcoord]
      have hint_g : ∀ i ∈ s, Integrable (g i i) (sigmaMeasure n) := fun i hi ↦ by
        refine Integrable.of_bound (hg_meas i i).aestronglyMeasurable 1 (ae_of_all _ fun x ↦ ?_)
        dsimp only [g]
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (norm_nonneg _), ← sq,
          abs_of_nonneg (sq_nonneg _)]
        by_cases h0 : ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ = 0
        · rw [h0, div_zero]; exact zero_le_one
        · have hpos : 0 < ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ :=
            lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
          have hxi : (x : EuclideanSpace ℝ (Fin n)) i ^ 2 ≤
              ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
            rw [norm_projVec_sq]
            exact Finset.single_le_sum (f := fun a : Fin n ↦ (x : EuclideanSpace ℝ (Fin n)) a ^ 2)
              (fun _ _ ↦ sq_nonneg _) hi
          have hnorm_le : ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 := by
            have hsq : ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ 1 := by
              rw [norm_projVec_sq]
              calc ∑ a ∈ s, (x : EuclideanSpace ℝ (Fin n)) a ^ 2
                  ≤ ∑ a : Fin n, (x : EuclideanSpace ℝ (Fin n)) a ^ 2 :=
                    Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
                _ = ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
                    rw [EuclideanSpace.norm_sq_eq]
                    exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.norm_eq_abs]
                _ = 1 := by rw [norm_coe_sphere, one_pow]
            nlinarith [norm_nonneg (projVec (x : EuclideanSpace ℝ (Fin n)))]
          rw [div_le_iff₀ hpos, one_mul]; nlinarith
      have hsum_int : (∑ i ∈ s, ∫ x : Sphere n, g i i x ∂sigmaMeasure n) =
          ((n : ℝ) - 2) / ((n : ℝ) - 1) := by
        rw [← integral_finsetSum s hint_g, ← integral_norm_projVec hn]
        refine integral_congr_ae ?_
        filter_upwards [ae_projVec_ne_zero hn] with x hx
        have hpos : ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ≠ 0 := norm_ne_zero_iff.mpr hx
        simp only [g, ← Finset.sum_div, ← sq]
        rw [← norm_projVec_sq (x : EuclideanSpace ℝ (Fin n))]
        field_simp [hpos]
      have hsum_const : (∑ i ∈ s, ∫ x : Sphere n, g i i x ∂sigmaMeasure n) =
          ((n : ℝ) - 2) * (∫ x : Sphere n, g j j x ∂sigmaMeasure n) := by
        calc ∑ i ∈ s, ∫ x : Sphere n, g i i x ∂sigmaMeasure n
            = ∑ _ ∈ s, ∫ x : Sphere n, g j j x ∂sigmaMeasure n :=
              Finset.sum_congr rfl fun i hi ↦ hdiag_eq i (Finset.mem_filter.mp hi).2
          _ = ((n : ℝ) - 2) * (∫ x : Sphere n, g j j x ∂sigmaMeasure n) := by
              rw [Finset.sum_const, nsmul_eq_mul, card_filter_lt_sub_two hn,
                Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
      have hn2 : (n : ℝ) - 2 ≠ 0 := by
        have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
        linarith
      exact mul_left_cancel₀ hn2 (by rw [hsum_const.symm.trans hsum_int]; ring)
    · simp only [hjk, and_false, ↓reduceIte]
      let R := coordReflectEquiv k
      let Rs : Sphere n → Sphere n := Subtype.map R (fun x hx ↦ by simpa using hx)
      have hRs_meas : Measurable Rs := R.continuous.measurable.subtype_map _
      have hnorm_R : ∀ x : Sphere n,
          ‖projVec (Rs x : EuclideanSpace ℝ (Fin n))‖ =
            ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ := fun x ↦ by
        have hsq : ‖projVec (Rs x : EuclideanSpace ℝ (Fin n))‖ ^ 2 =
            ‖projVec (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
          rw [norm_projVec_sq, norm_projVec_sq]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          change (if i = k then -(x : EuclideanSpace ℝ (Fin n)) i
            else (x : EuclideanSpace ℝ (Fin n)) i) ^ 2 = _
          by_cases hik : i = k <;> simp [hik]
        nlinarith [norm_nonneg (projVec (Rs x : EuclideanSpace ℝ (Fin n))),
          norm_nonneg (projVec (x : EuclideanSpace ℝ (Fin n)))]
      have hneg : (∫ x : Sphere n, g j k x ∂sigmaMeasure n) =
          -(∫ x : Sphere n, g j k x ∂sigmaMeasure n) := by
        calc (∫ x : Sphere n, g j k x ∂sigmaMeasure n)
            = ∫ x : Sphere n, g j k x ∂((sigmaMeasure n).map Rs) := by
              rw [R.map_uniformSphereMeasure]
          _ = ∫ x : Sphere n, g j k (Rs x) ∂sigmaMeasure n :=
              integral_map hRs_meas.aemeasurable (hg_meas j k).aestronglyMeasurable
          _ = ∫ x : Sphere n, -(g j k x) ∂sigmaMeasure n := by
              refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
              dsimp only [g]; rw [hnorm_R x]
              have hRj : (Rs x : EuclideanSpace ℝ (Fin n)) j = (x : EuclideanSpace ℝ (Fin n)) j :=
                by change (if j = k then _ else _) = _; simp [hjk]
              have hRk : (Rs x : EuclideanSpace ℝ (Fin n)) k = -(x : EuclideanSpace ℝ (Fin n)) k :=
                by change (if k = k then _ else _) = _; simp
              rw [hRj, hRk]; ring
          _ = -(∫ x : Sphere n, g j k x ∂sigmaMeasure n) := integral_neg _
      linarith
  · simp only [hj, false_and, ↓reduceIte]
    have hzero : ∀ x : Sphere n,
        ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) j *
          (x : EuclideanSpace ℝ (Fin n)) k = 0 := fun x ↦ by
      simp [projVectorStrategy_a_apply, hj]
    simp_rw [hzero, integral_zero]

/-- Reduced $(n - 2)$-coordinate correlation moments of `projVectorStrategyReduced`: for $n \ge 3$,
$j \in \mathrm{Fin}(n - 2)$, and $k \in \mathrm{Fin}\,n$,
$\mathbb{E}_{x \sim \sigma_n}[a(x)_j x_k] = \frac{\delta_{j, k}}{n - 1}$. -/
theorem integral_projReduced_mul_coord {n : ℕ} (hn : 3 ≤ n)
    (j : Fin (n - 2)) (k : Fin n) :
    (∫ x : Sphere n,
        ((projVectorStrategyReduced n hn).a x : EuclideanSpace ℝ (Fin (n - 2))) j *
          (x : EuclideanSpace ℝ (Fin n)) k ∂sigmaMeasure n) =
      if j.val = k.val then 1 / ((n : ℝ) - 1) else 0 := by
  let j' : Fin n := ⟨j.val, by omega⟩
  have hj' : j'.val < n - 2 := j.isLt
  have hfun : (fun x : Sphere n ↦
      ((projVectorStrategyReduced n hn).a x : EuclideanSpace ℝ (Fin (n - 2))) j *
        (x : EuclideanSpace ℝ (Fin n)) k) =
      fun x : Sphere n ↦ ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) j' *
        (x : EuclideanSpace ℝ (Fin n)) k := by
    ext x; simp [projVectorStrategy_a_apply, hj', j']
  rw [hfun, integral_projCoord_mul_coord hn j' k]
  simp [j', hj', Fin.ext_iff]

/-- The spherical moment matrix of Alice's response map in `projVectorStrategy n hn` equals
$Q / (n - 1)$. -/
theorem momentMatrix_projVectorStrategy_a {n : ℕ} (hn : 3 ≤ n) :
    momentMatrix (fun x : Sphere n ↦
        ((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n))) =
      (1 / ((n : ℝ) - 1)) • projMatrix n := by
  ext j k
  rw [momentMatrix_apply, integral_projCoord_mul_coord hn j k, Matrix.smul_apply, smul_eq_mul,
    projMatrix_apply]
  by_cases hj : j.val < n - 2 <;> by_cases hjk : j = k <;> simp [hj, hjk]

/-- The spherical moment matrix of Bob's response map in `projVectorStrategy n hn` equals
$Q / (n - 1)$. -/
theorem momentMatrix_projVectorStrategy_b {n : ℕ} (hn : 3 ≤ n) :
    momentMatrix (fun y : Sphere n ↦
        ((projVectorStrategy n hn).b y : EuclideanSpace ℝ (Fin n))) =
      (1 / ((n : ℝ) - 1)) • projMatrix n := by
  simp only [projVectorStrategy_b_eq_a]; exact momentMatrix_projVectorStrategy_a hn

/-- Exact bias of the projection strategy: for $n \ge 3$,
$\beta(G_n, (a, b)) = \frac{1}{n z_n}\bigl(1 - \frac{1}{(n - 1)^2}\bigr)$. -/
theorem vectorBias_projVectorStrategy {n : ℕ} (hn : 3 ≤ n) :
    (grothendieckGame n (by omega)).vectorBias (projVectorStrategy n hn) =
      (1 / ((n : ℝ) * zConst n)) * (1 - 1 / ((n : ℝ) - 1) ^ 2) := by
  rw [grothendieckGame_vectorBias_eq_hsInner_momentMatrix_div, momentMatrix_projVectorStrategy_a,
    momentMatrix_projVectorStrategy_b, hsInner_smul_left, hsInner_smul_right, hsInner_self]
  have hQ_sq : hsNormSq (projMatrix n) = (n : ℝ) - 2 := by
    rw [hsNormSq_eq_sum]
    have hrow : ∀ i : Fin n, ∑ j : Fin n, projMatrix n i j ^ 2 =
        if i.val < n - 2 then (1 : ℝ) else 0 := fun i ↦ by
      rw [Finset.sum_eq_single i]
      · simp only [projMatrix_apply, ↓reduceIte]; by_cases hi : i.val < n - 2 <;> simp [hi]
      · intro j _ hji; simp [projMatrix_apply, Ne.symm hji]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hrow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_lt_sub_two hn, Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  rw [hQ_sq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hz : zConst n ≠ 0 := (zConst_pos (by omega : 1 ≤ n)).ne'
  field_simp [hn_pos.ne', hn1, hz]; ring

/-- Exact bias of the reduced $(n - 2)$-dimensional projection strategy. -/
theorem vectorBias_projVectorStrategyReduced {n : ℕ} (hn : 3 ≤ n) :
    (grothendieckGame n (by omega)).vectorBias (projVectorStrategyReduced n hn) =
      (1 / ((n : ℝ) * zConst n)) * (1 - 1 / ((n : ℝ) - 1) ^ 2) := by
  have heq : (grothendieckGame n (by omega)).vectorBias (projVectorStrategyReduced n hn) =
      (grothendieckGame n (by omega)).vectorBias (projVectorStrategy n hn) := by
    simp only [XORGame.vectorBias_def, projVectorStrategy_corr_eq_reduced hn]
  rw [heq, vectorBias_projVectorStrategy hn]

/-- The projection strategy `projVectorStrategy n hn` is $(n - 1)^{-2}$-optimal for $G_n$. -/
theorem isEpsOptimalVector_projVectorStrategy {n : ℕ} (hn : 3 ≤ n) :
    (grothendieckGame n (by omega)).IsEpsOptimalVector
      (1 / ((n : ℝ) - 1) ^ 2) (projVectorStrategy n hn) := by
  rw [XORGame.isEpsOptimalVector_iff, grothendieckGame_optVectorBias,
    vectorBias_projVectorStrategy hn]
  exact le_of_eq (mul_comm _ _)

/-- The reduced projection strategy `projVectorStrategyReduced n hn` is $(n - 1)^{-2}$-optimal
for $G_n$. -/
theorem isEpsOptimalVector_projVectorStrategyReduced {n : ℕ} (hn : 3 ≤ n) :
    (grothendieckGame n (by omega)).IsEpsOptimalVector
      (1 / ((n : ℝ) - 1) ^ 2) (projVectorStrategyReduced n hn) := by
  rw [XORGame.isEpsOptimalVector_iff, grothendieckGame_optVectorBias,
    vectorBias_projVectorStrategyReduced hn]
  exact le_of_eq (mul_comm _ _)

/-- Exact sum of squared errors of `projVectorStrategy n hn` against any orthogonal matrix
$V \in \mathbb{R}^{n \times n}$ ($V^{\mathsf{T}} V = I_n$). -/
theorem vector_rigidity_error_projStrategy_eq {n : ℕ} (hn : 3 ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsMatrixIsometry V) :
    (∫ x : Sphere n,
      ‖((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) -
        Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
    (∫ y : Sphere n,
      ‖((projVectorStrategy n hn).b y : EuclideanSpace ℝ (Fin n)) -
        Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) =
    4 - (4 / ((n : ℝ) - 1)) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 2), V j j := by
  rw [integral_norm_sub_toEuclideanLin_sq (by omega) (projVectorStrategy n hn).measurable_a hV,
    integral_norm_sub_toEuclideanLin_sq (by omega) (projVectorStrategy n hn).measurable_b hV,
    momentMatrix_projVectorStrategy_a hn, momentMatrix_projVectorStrategy_b hn, hsInner_smul_left]
  have hQV : hsInner (projMatrix n) V =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 2), V j j := by
    rw [hsInner_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single j]
    · simp only [projMatrix_apply, ↓reduceIte]; by_cases hj : j.val < n - 2 <;> simp [hj]
    · intro k _ hkj; simp [projMatrix_apply, Ne.symm hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hQV]; ring

/-- At $V = I_n$, the squared error of `projVectorStrategy n hn` equals $4 / (n - 1)$. -/
theorem vector_rigidity_error_projStrategy_one {n : ℕ} (hn : 3 ≤ n) :
    (∫ x : Sphere n,
      ‖((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) -
        Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)
          (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
    (∫ y : Sphere n,
      ‖((projVectorStrategy n hn).b y : EuclideanSpace ℝ (Fin n)) -
        Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ)
          (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) =
    4 / ((n : ℝ) - 1) := by
  have h1 : IsMatrixIsometry (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [isMatrixIsometry_iff, Matrix.transpose_one, Matrix.mul_one]
  rw [vector_rigidity_error_projStrategy_eq hn h1]
  have hsum : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 2),
      (1 : Matrix (Fin n) (Fin n) ℝ) j j) = (n : ℝ) - 2 := by
    simp only [Matrix.one_apply_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
      card_filter_lt_sub_two hn, Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  rw [hsum]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  field_simp [hn1]; ring

/-- For every $n \ge 3$ and every matrix isometry $V \in \mathbb{R}^{n \times n}$, the sum of
squared errors of `projVectorStrategy n hn` against $V$ is at least $4 / (n - 1)$. -/
theorem vector_rigidity_lower_bound_projStrategy {n : ℕ} (hn : 3 ≤ n)
    {V : Matrix (Fin n) (Fin n) ℝ} (hV : IsMatrixIsometry V) :
    4 / ((n : ℝ) - 1) ≤
      (∫ x : Sphere n,
        ‖((projVectorStrategy n hn).a x : EuclideanSpace ℝ (Fin n)) -
          Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
      (∫ y : Sphere n,
        ‖((projVectorStrategy n hn).b y : EuclideanSpace ℝ (Fin n)) -
          Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) := by
  rw [vector_rigidity_error_projStrategy_eq hn hV]
  have hdiag_le : ∀ j : Fin n, V j j ≤ 1 := fun j ↦ by
    have hentry := congr_fun (congr_fun (isMatrixIsometry_iff.mp hV) j) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hentry
    have hsq : V j j ^ 2 ≤ 1 := by
      calc V j j ^ 2 = V j j * V j j := sq _
        _ ≤ ∑ i : Fin n, V i j * V i j :=
            Finset.single_le_sum (f := fun i : Fin n ↦ V i j * V i j)
              (fun i _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
        _ = 1 := hentry
    nlinarith
  have hsum_le : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 2), V j j) ≤
      (n : ℝ) - 2 := by
    calc _ ≤ ∑ _ ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < n - 2), (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ hdiag_le j
      _ = (n : ℝ) - 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_lt_sub_two hn,
            Nat.cast_sub (by omega : 2 ≤ n)]; norm_num
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 4 / ((n : ℝ) - 1))
  have heq : 4 - (4 / ((n : ℝ) - 1)) * ((n : ℝ) - 2) = 4 / ((n : ℝ) - 1) := by
    field_simp [hn1_pos.ne']; ring
  linarith

/-- **Optimality of Linear-$n$ Dependence in Robust Vector Rigidity**: any uniform vector-rigidity
upper bound of the form $f(n)\varepsilon$ holding over all $\varepsilon$-optimal vector strategies
for $G_n$ satisfies $4(n - 1) \le f(n)$ for all $n \ge 3$ (so $f(n) = \Omega(n)$). -/
theorem vector_rigidity_linear_n_optimal {f : ℕ → ℝ}
    (hf : ∀ (n N : ℕ) (hn : 1 ≤ n) (_ : n ≤ N) {ε : ℝ} (_ : 0 ≤ ε)
      (S : VectorStrategy (Sphere n) (Sphere n) N),
      (grothendieckGame n hn).IsEpsOptimalVector ε S →
      ∃ V : Matrix (Fin N) (Fin n) ℝ, IsMatrixIsometry V ∧
        (∫ x : Sphere n,
          ‖(S.a x : EuclideanSpace ℝ (Fin N)) -
            Matrix.toEuclideanLin V (x : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) +
        (∫ y : Sphere n,
          ‖(S.b y : EuclideanSpace ℝ (Fin N)) -
            Matrix.toEuclideanLin V (y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ∂sigmaMeasure n) ≤
        f n * ε)
    {n : ℕ} (hn : 3 ≤ n) :
    4 * ((n : ℝ) - 1) ≤ f n := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  obtain ⟨V, hV, hupper⟩ := hf n n (by omega) le_rfl (ε := 1 / ((n : ℝ) - 1) ^ 2)
    (by positivity) (projVectorStrategy n hn) (isEpsOptimalVector_projVectorStrategy hn)
  have hle : 4 / ((n : ℝ) - 1) ≤ f n * (1 / ((n : ℝ) - 1) ^ 2) :=
    (vector_rigidity_lower_bound_projStrategy hn hV).trans hupper
  have hmul := mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ ((n : ℝ) - 1) ^ 2)
  have hlhs : 4 / ((n : ℝ) - 1) * ((n : ℝ) - 1) ^ 2 = 4 * ((n : ℝ) - 1) := by
    field_simp [hn1_pos.ne']
  have hrhs : f n * (1 / ((n : ℝ) - 1) ^ 2) * ((n : ℝ) - 1) ^ 2 = f n := by
    field_simp [hn1_pos.ne']
  linarith

end Papers.arxiv_2610_06755
