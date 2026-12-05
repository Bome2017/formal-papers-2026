module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdellah Chkifa, Matthieu Dolbeault, David
   Krieg, Mario Ullrich, "Constructive discretization and approximation in reproducing kernel
   Hilbert spaces", arXiv:2602.18719, https://arxiv.org/abs/2602.18719. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.Complex.Order

/-!
# Matrix Preliminaries for Finite-Dimensional Spectral Sparsification

This module develops the finite-dimensional complex matrix algebra, Gram matrix constructions,
spectral extremal eigenvalue bounds, and Sherman–Morrison rank-one inverse update identities
underlying finite-dimensional spectral sparsification, proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2602.18719».outerMatrix`: rank-one outer-product matrix $u u^*$ with Hermitian,
  positive-semidefinite, quadratic-form, conjugation, and cyclic trace identities.
- `Papers.«arxiv-2602.18719».gramMatrix`, `Papers.«arxiv-2602.18719».discreteGramMatrix`:
  $L_2(\mu)$ Gram matrices $\int_D a(x) a(x)^* \, d\mu(x)$ and weighted empirical Gram matrices
  $\sum_{i=1}^n w_i \, a(x_i) a(x_i)^*$, with Hermitian, positive-semidefinite, positive-definite,
  orthonormal, conjugation, quadratic-form, and trace-integral identities.
- `Papers.«arxiv-2602.18719».minEigenvalue`, `Papers.«arxiv-2602.18719».maxEigenvalue`: extremal
  eigenvalues $\lambda_{\min}(A)$ and $\lambda_{\max}(A)$ of Hermitian matrices, Loewner and
  Rayleigh characterizations, inverse-trace lower bound $A \succcurlyeq \mathrm{Tr}(A^{-1})^{-1} I$,
  Hermitian trace Cauchy–Schwarz, positive-definite matrix square-root conjugation, and the matrix
  Sherman–Morrison formula.

## Source correspondence

- Section 1 (`CDKU.tex`, lines 95–172): `gramMatrix`, `discreteGramMatrix`, `minEigenvalue`,
  `maxEigenvalue`.
- Section 4.1 (`CDKU.tex`, lines 777–784): `sq_abs_trace_mul_le`.
- Section 4.2 (`CDKU.tex`, lines 791–828, 880–913, 933–1000): `exists_posDef_sq_eq`,
  `minEigenvalue_conj_posDef_sq_ge`, `posSemidef_sub_inv_trace_inv`,
  `integral_re_dotProduct_mulVec_eq_trace`, `matrix_sherman_morrison`.

-/

public section

namespace Papers.arxiv_2602_18719

open Finset Function Matrix MeasureTheory InnerProductSpace
open scoped BigOperators ComplexConjugate ComplexOrder Matrix MatrixOrder

section OuterMatrix

/-- The rank-one outer-product matrix $u u^* \in \mathbb{C}^{\iota \times \iota}$. -/
def outerMatrix {ι : Type*} (u : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j k ↦ u j * star (u k)

theorem outerMatrix_def {ι : Type*} (u : ι → ℂ) :
    outerMatrix u = Matrix.of fun j k ↦ u j * star (u k) := by rfl

@[simp, grind =]
theorem outerMatrix_apply {ι : Type*} (u : ι → ℂ) (j k : ι) :
    outerMatrix u j k = u j * star (u k) := by rfl

theorem outerMatrix_eq_vecMulVec {ι : Type*} (u : ι → ℂ) :
    outerMatrix u = Matrix.vecMulVec u (star u) := by ext j k; simp [outerMatrix, vecMulVec_apply]

theorem isHermitian_outerMatrix {ι : Type*} (u : ι → ℂ) : (outerMatrix u).IsHermitian := by
  ext j k; simp [mul_comm]

theorem posSemidef_outerMatrix {ι : Type*} [Finite ι] (u : ι → ℂ) :
    (outerMatrix u).PosSemidef := by
  rw [outerMatrix_eq_vecMulVec]; exact Matrix.posSemidef_vecMulVec_self_star u

theorem outerMatrix_mulVec {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    outerMatrix u *ᵥ v = (star u ⬝ᵥ v) • u := by
  ext j; simp only [mulVec, dotProduct, outerMatrix_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem re_trace_outerMatrix {ι : Type*} [Fintype ι] (u : ι → ℂ) :
    (outerMatrix u).trace.re = ∑ k : ι, ‖u k‖ ^ 2 := by
  have ht : (outerMatrix u).trace = ∑ k : ι, ((‖u k‖ ^ 2 : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [ht]; norm_cast

theorem trace_mul_outerMatrix {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (u : ι → ℂ) :
    (M * outerMatrix u).trace = star u ⬝ᵥ (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [outerMatrix_apply]; ring

theorem trace_outerMatrix_mul {ι : Type*} [Fintype ι] (u : ι → ℂ) (M : Matrix ι ι ℂ) :
    (outerMatrix u * M).trace = star u ⬝ᵥ (M *ᵥ u) := by
  rw [Matrix.trace_mul_comm, trace_mul_outerMatrix]

theorem re_dotProduct_outerMatrix_mulVec {ι : Type*} [Fintype ι] (u v : ι → ℂ) :
    (star v ⬝ᵥ (outerMatrix u *ᵥ v)).re = ‖star v ⬝ᵥ u‖ ^ 2 := by
  have hd : star v ⬝ᵥ (outerMatrix u *ᵥ v) = (star v ⬝ᵥ u) * star (star v ⬝ᵥ u) := by
    rw [outerMatrix_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
    congr 1; simp [dotProduct, star_sum, mul_comm]
  rw [hd, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem mul_outerMatrix_conjTranspose {ι κ : Type*} [Fintype ι] (S : Matrix κ ι ℂ) (u : ι → ℂ) :
    S * outerMatrix u * Sᴴ = outerMatrix (S *ᵥ u) := by
  ext j k
  rw [outerMatrix_apply, mulVec, dotProduct, mulVec, dotProduct, Matrix.mul_apply]
  calc ∑ l : ι, (S * outerMatrix u) j l * Sᴴ l k
      = ∑ l : ι, (∑ i : ι, S j i * (u i * star (u l))) * star (S k l) :=
          Finset.sum_congr rfl fun l _ ↦ by
            rw [Matrix.mul_apply, conjTranspose_apply]; simp [outerMatrix_apply]
    _ = ∑ i : ι, S j i * u i * star (∑ l : ι, S k l * u l) := by
          simp_rw [Finset.sum_mul, star_sum, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
            rw [star_mul']; ring
    _ = (∑ i : ι, S j i * u i) * star (∑ i : ι, S k i * u i) := by rw [Finset.sum_mul]

theorem mul_outerMatrix_self_of_isHermitian {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℂ} (hS : S.IsHermitian) (u : ι → ℂ) :
    S * outerMatrix u * S = outerMatrix (S *ᵥ u) := by
  nth_rw 2 [← hS.eq]; exact mul_outerMatrix_conjTranspose S u

end OuterMatrix

section GramAndDiscreteGramMatrix

/-- The $L_2(\mu)$ Gram matrix $\int_D a(x) a(x)^* \, d\mu(x)$ in `Matrix ι ι ℂ`. -/
noncomputable def gramMatrix {D ι : Type*} [MeasurableSpace D] (μ : Measure D)
    (a : ι → D → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun j k ↦ ∫ x, a j x * star (a k x) ∂μ

theorem gramMatrix_def {D ι : Type*} [MeasurableSpace D] (μ : Measure D) (a : ι → D → ℂ) :
    gramMatrix μ a = Matrix.of fun j k ↦ ∫ x, a j x * star (a k x) ∂μ := by rfl

@[simp, grind =]
theorem gramMatrix_apply {D ι : Type*} [MeasurableSpace D] (μ : Measure D) (a : ι → D → ℂ)
    (j k : ι) : gramMatrix μ a j k = ∫ x, a j x * star (a k x) ∂μ := by rfl

private lemma integrable_mul_star_of_memLp {D : Type*} [MeasurableSpace D] {μ : Measure D}
    {f g : D → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ f x * star (g x)) μ := by
  refine (L2.integrable_inner (𝕜 := ℂ) (hg.toLp g) (hf.toLp f)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, RCLike.inner_apply, RCLike.star_def]

theorem isHermitian_gramMatrix {D ι : Type*} [MeasurableSpace D] (μ : Measure D)
    (a : ι → D → ℂ) : (gramMatrix μ a).IsHermitian := by
  ext j k; simp only [conjTranspose_apply, gramMatrix_apply, RCLike.star_def, ← integral_conj]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])

theorem re_dotProduct_gramMatrix_mulVec {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ) (v : ι → ℂ) :
    (star v ⬝ᵥ (gramMatrix μ a *ᵥ v)).re = ∫ x, ‖∑ k : ι, star (v k) * a k x‖ ^ 2 ∂μ := by
  have hint (j k : ι) : Integrable (fun x ↦ star (v j) * (a j x * star (a k x)) * v k) μ :=
    ((integrable_mul_star_of_memLp (ha j) (ha k)).const_mul (star (v j))).mul_const (v k)
  have hd : star v ⬝ᵥ (gramMatrix μ a *ᵥ v) =
      ∫ x, ((‖∑ k : ι, star (v k) * a k x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    calc star v ⬝ᵥ (gramMatrix μ a *ᵥ v)
        = ∑ j : ι, ∑ k : ι, ∫ x, star (v j) * (a j x * star (a k x)) * v k ∂μ := by
            simp only [dotProduct, mulVec, gramMatrix_apply, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [← mul_assoc, ← integral_const_mul, ← integral_mul_const]
      _ = ∫ x, ∑ j : ι, ∑ k : ι, star (v j) * (a j x * star (a k x)) * v k ∂μ := by
            simp_rw [← integral_finsetSum Finset.univ fun k _ ↦ hint _ k]
            rw [← integral_finsetSum Finset.univ fun j _ ↦
              integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
      _ = ∫ x, ((‖∑ k : ι, star (v k) * a k x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
            refine integral_congr_ae (.of_forall fun _ ↦ ?_); dsimp only
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← RCLike.star_def, star_sum]
            simp only [Finset.sum_mul, Finset.mul_sum, star_mul', star_star]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have heq : (∫ x, ((‖∑ k : ι, star (v k) * a k x‖ ^ 2 : ℝ) : ℂ) ∂μ) =
      ((∫ x, ‖∑ k : ι, star (v k) * a k x‖ ^ 2 ∂μ : ℝ) : ℂ) := integral_ofReal
  rw [hd, heq, Complex.ofReal_re]

theorem posSemidef_gramMatrix {D ι : Type*} [MeasurableSpace D] [Finite ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ) :
    (gramMatrix μ a).PosSemidef := by
  have := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_gramMatrix μ a, fun v ↦ RCLike.nonneg_iff.mpr
    ⟨?_, (isHermitian_gramMatrix μ a).im_star_dotProduct_mulVec_self v⟩⟩
  change 0 ≤ (star v ⬝ᵥ (gramMatrix μ a *ᵥ v)).re
  rw [re_dotProduct_gramMatrix_mulVec ha v]; exact integral_nonneg fun _ ↦ sq_nonneg _

theorem posDef_gramMatrix_iff {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ) :
    (gramMatrix μ a).PosDef ↔
      ∀ c : ι → ℂ, c ≠ 0 → 0 < ∫ x, ‖∑ k : ι, c k * a k x‖ ^ 2 ∂μ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ c hc ↦ ?_, fun h ↦ ⟨isHermitian_gramMatrix μ a, fun v hv ↦ ?_⟩⟩
  · have hp : 0 < (star (star c) ⬝ᵥ (gramMatrix μ a *ᵥ star c)).re :=
      RCLike.pos_iff.mp (hpos (star_ne_zero.mpr hc)) |>.1
    rw [re_dotProduct_gramMatrix_mulVec ha (star c)] at hp
    simpa only [Pi.star_apply, star_star] using hp
  · refine RCLike.pos_iff.mpr ⟨?_, (isHermitian_gramMatrix μ a).im_star_dotProduct_mulVec_self v⟩
    change 0 < (star v ⬝ᵥ (gramMatrix μ a *ᵥ v)).re
    rw [re_dotProduct_gramMatrix_mulVec ha v]; exact h (star v) (star_ne_zero.mpr hv)

theorem gramMatrix_eq_one_of_orthonormal {D ι : Type*} [MeasurableSpace D] [DecidableEq ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ)
    (horth : Orthonormal ℂ (fun k ↦ (ha k).toLp (a k))) : gramMatrix μ a = 1 := by
  ext j k
  have hjk : gramMatrix μ a j k = ⟪(ha k).toLp (a k), (ha j).toLp (a j)⟫_ℂ := by
    rw [gramMatrix_apply, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(ha j).coeFn_toLp, (ha k).coeFn_toLp] with x hxj hxk
    rw [hxj, hxk, RCLike.inner_apply, RCLike.star_def]
  rw [hjk, orthonormal_iff_ite.mp horth k j, Matrix.one_apply]
  by_cases h : j = k <;> simp [h, eq_comm]

theorem mul_gramMatrix_conjTranspose {D ι κ : Type*} [MeasurableSpace D] [Fintype ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ) (S : Matrix κ ι ℂ) :
    S * gramMatrix μ a * Sᴴ = gramMatrix μ (fun r x ↦ (S *ᵥ fun k ↦ a k x) r) := by
  ext r s
  have hint (k l : ι) : Integrable (fun x ↦ S r l * (a l x * star (a k x)) * star (S s k)) μ :=
    ((integrable_mul_star_of_memLp (ha l) (ha k)).const_mul (S r l)).mul_const (star (S s k))
  calc (S * gramMatrix μ a * Sᴴ) r s
      = ∑ k : ι, ∑ l : ι, ∫ x, S r l * (a l x * star (a k x)) * star (S s k) ∂μ := by
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [gramMatrix_apply, ← integral_const_mul, ← integral_mul_const]
    _ = ∫ x, ∑ k : ι, ∑ l : ι, S r l * (a l x * star (a k x)) * star (S s k) ∂μ := by
          simp_rw [← integral_finsetSum Finset.univ fun l _ ↦ hint _ l]
          rw [← integral_finsetSum Finset.univ fun k _ ↦
            integrable_finsetSum Finset.univ fun l _ ↦ hint k l]
    _ = gramMatrix μ (fun r x ↦ (S *ᵥ fun k ↦ a k x) r) r s := by
          rw [gramMatrix_apply]; refine integral_congr_ae (.of_forall fun _ ↦ ?_)
          simp only [mulVec, dotProduct, star_sum, star_mul']
          rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem integrable_re_dotProduct_mulVec {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ) (M : Matrix ι ι ℂ) :
    Integrable (fun x ↦ (star (fun k ↦ a k x) ⬝ᵥ (M *ᵥ fun k ↦ a k x)).re) μ := by
  refine Complex.reCLM.integrable_comp ?_
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
    ((integrable_mul_star_of_memLp (ha k) (ha j)).const_mul (M j k)).congr
      (.of_forall fun _ ↦ by dsimp only; ring)

theorem integral_re_dotProduct_mulVec_eq_trace {D ι : Type*} [MeasurableSpace D] [Fintype ι]
    {μ : Measure D} {a : ι → D → ℂ} (ha : ∀ k, MemLp (a k) 2 μ) (M : Matrix ι ι ℂ) :
    (∫ x, (star (fun k ↦ a k x) ⬝ᵥ (M *ᵥ fun k ↦ a k x)).re ∂μ) =
      (gramMatrix μ a * M).trace.re := by
  have hint (j k : ι) : Integrable (fun x ↦ star (a j x) * (M j k * a k x)) μ :=
    ((integrable_mul_star_of_memLp (ha k) (ha j)).const_mul (M j k)).congr
      (.of_forall fun _ ↦ by dsimp only; ring)
  have hint_c : Integrable (fun x ↦ star (fun k ↦ a k x) ⬝ᵥ (M *ᵥ fun k ↦ a k x)) μ := by
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint j k
  change (∫ x, Complex.reCLM (star (fun k ↦ a k x) ⬝ᵥ (M *ᵥ fun k ↦ a k x)) ∂μ) =
    Complex.reCLM (gramMatrix μ a * M).trace
  rw [Complex.reCLM.integral_comp_comm hint_c]; congr 1
  calc (∫ x, star (fun k ↦ a k x) ⬝ᵥ (M *ᵥ fun k ↦ a k x) ∂μ)
      = ∑ j : ι, ∑ k : ι, ∫ x, star (a j x) * (M j k * a k x) ∂μ := by
          simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
          rw [integral_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
          exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum Finset.univ fun k _ ↦ hint j k
    _ = (M * gramMatrix μ a).trace := by
          simp only [Matrix.trace, Matrix.diag_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [gramMatrix_apply, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    _ = (gramMatrix μ a * M).trace := Matrix.trace_mul_comm M _

/-- Weighted empirical Gram matrix
$\sum_{i=1}^n w_i \, a(x_i) a(x_i)^* \in \mathbb{C}^{\iota \times \iota}$. -/
def discreteGramMatrix {D ι : Type*} {n : ℕ} (a : ι → D → ℂ) (x : Fin n → D) (w : Fin n → ℝ) :
    Matrix ι ι ℂ :=
  ∑ i : Fin n, (w i : ℂ) • outerMatrix (fun k ↦ a k (x i))

theorem discreteGramMatrix_def {D ι : Type*} {n : ℕ} (a : ι → D → ℂ) (x : Fin n → D)
    (w : Fin n → ℝ) :
    discreteGramMatrix a x w = ∑ i : Fin n, (w i : ℂ) • outerMatrix (fun k ↦ a k (x i)) := by rfl

@[simp, grind =]
theorem discreteGramMatrix_apply {D ι : Type*} {n : ℕ} (a : ι → D → ℂ) (x : Fin n → D)
    (w : Fin n → ℝ) (j k : ι) :
    discreteGramMatrix a x w j k = ∑ i : Fin n, (w i : ℂ) * (a j (x i) * star (a k (x i))) := by
  simp [discreteGramMatrix, Matrix.sum_apply]

theorem isHermitian_discreteGramMatrix {D ι : Type*} {n : ℕ} (a : ι → D → ℂ) (x : Fin n → D)
    (w : Fin n → ℝ) : (discreteGramMatrix a x w).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun _ _ ↦
    IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (isHermitian_outerMatrix _)

theorem posSemidef_discreteGramMatrix {D ι : Type*} [Finite ι] {n : ℕ} (a : ι → D → ℂ)
    (x : Fin n → D) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (discreteGramMatrix a x w).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ fun i _ ↦
    (posSemidef_outerMatrix _).smul (RCLike.ofReal_nonneg.mpr (hw i))

theorem re_dotProduct_discreteGramMatrix_mulVec {D ι : Type*} [Fintype ι] {n : ℕ}
    (a : ι → D → ℂ) (x : Fin n → D) (w : Fin n → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (discreteGramMatrix a x w *ᵥ v)).re =
      ∑ i : Fin n, w i * ‖∑ k : ι, star (v k) * a k (x i)‖ ^ 2 := by
  rw [discreteGramMatrix, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, re_dotProduct_outerMatrix_mulVec]; rfl

theorem mul_discreteGramMatrix_conjTranspose {D ι κ : Type*} [Fintype ι] {n : ℕ}
    (S : Matrix κ ι ℂ) (a : ι → D → ℂ) (x : Fin n → D) (w : Fin n → ℝ) :
    S * discreteGramMatrix a x w * Sᴴ =
      discreteGramMatrix (fun r y ↦ (S *ᵥ fun k ↦ a k y) r) x w := by
  rw [discreteGramMatrix, discreteGramMatrix, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Matrix.mul_smul, Matrix.smul_mul, mul_outerMatrix_conjTranspose]

end GramAndDiscreteGramMatrix

section MatrixEigenvaluesAndShermanMorrison

/-- Smallest eigenvalue $\lambda_{\min}(A)$ of a Hermitian matrix $A$. -/
noncomputable def minEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) : ℝ :=
  have := Classical.decEq ι; have := Classical.propDecidable
  if hA : A.IsHermitian then Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues else 0

/-- Largest eigenvalue $\lambda_{\max}(A)$ of a Hermitian matrix $A$. -/
noncomputable def maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) : ℝ :=
  have := Classical.decEq ι; have := Classical.propDecidable
  if hA : A.IsHermitian then Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues else 0

theorem minEigenvalue_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) :
    minEigenvalue A =
      let _ := Classical.decEq ι; let _ := Classical.propDecidable
      if hA : A.IsHermitian then Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues else 0 := by
  rfl

theorem maxEigenvalue_def {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) :
    maxEigenvalue A =
      let _ := Classical.decEq ι; let _ := Classical.propDecidable
      if hA : A.IsHermitian then Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues else 0 := by
  rfl

theorem minEigenvalue_of_isHermitian {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    minEigenvalue A = Finset.univ.inf' Finset.univ_nonempty hA.eigenvalues := by
  unfold minEigenvalue; rw [dite_eq_left hA]; congr!

theorem maxEigenvalue_of_isHermitian {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    maxEigenvalue A = Finset.univ.sup' Finset.univ_nonempty hA.eigenvalues := by
  unfold maxEigenvalue; rw [dite_eq_left hA]; congr!

theorem exists_eigenvalues_eq_minEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ∃ i : ι, hA.eigenvalues i = minEigenvalue A := by
  rw [minEigenvalue_of_isHermitian hA]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi.symm⟩

theorem exists_eigenvalues_eq_maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : ∃ i : ι, hA.eigenvalues i = maxEigenvalue A := by
  rw [maxEigenvalue_of_isHermitian hA]
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.eigenvalues
  exact ⟨i, hi.symm⟩

theorem minEigenvalue_mem_spectrum_real {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : minEigenvalue A ∈ spectrum ℝ A := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_minEigenvalue hA
  exact hi ▸ hA.eigenvalues_mem_spectrum_real i

theorem maxEigenvalue_mem_spectrum_real {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : maxEigenvalue A ∈ spectrum ℝ A := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_maxEigenvalue hA
  exact hi ▸ hA.eigenvalues_mem_spectrum_real i

theorem minEigenvalue_le_maxEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] (A : Matrix ι ι ℂ) :
    minEigenvalue A ≤ maxEigenvalue A := by
  classical
  by_cases hA : A.IsHermitian
  · let i₀ : ι := Classical.arbitrary ι
    rw [minEigenvalue_of_isHermitian hA, maxEigenvalue_of_isHermitian hA]
    exact (Finset.inf'_le _ (Finset.mem_univ i₀)).trans (Finset.le_sup' _ (Finset.mem_univ i₀))
  · simp [minEigenvalue, maxEigenvalue, hA]

private lemma isHermitian_real_smul_one {ι : Type*} [DecidableEq ι] (c : ℝ) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
  ext j k; by_cases h : j = k <;> simp [h, eq_comm]

private lemma re_star_dotProduct_self {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (star v ⬝ᵥ v).re = ∑ k : ι, ‖v k‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem posSemidef_sub_smul_one_iff_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    (A - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef ↔
      ∀ v : ι → ℂ, c * ∑ k : ι, ‖v k‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  have hH : (A - (c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := hA.sub (isHermitian_real_smul_one c)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hquad (v : ι → ℂ) : (star v ⬝ᵥ ((A - (c : ℂ) • (1 : Matrix ι ι ℂ)) *ᵥ v)).re =
      (star v ⬝ᵥ (A *ᵥ v)).re - c * ∑ k : ι, ‖v k‖ ^ 2 := by
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      re_star_dotProduct_self]
  refine ⟨fun ⟨_, hp⟩ v ↦ ?_, fun h ↦ ⟨hH, fun v ↦ ?_⟩⟩
  · have hnn : 0 ≤ (star v ⬝ᵥ ((A - (c : ℂ) • 1) *ᵥ v)).re := RCLike.nonneg_iff.mp (hp v) |>.1
    linarith [hquad v]
  · refine RCLike.nonneg_iff.mpr ⟨?_, hH.im_star_dotProduct_mulVec_self v⟩
    change 0 ≤ (star v ⬝ᵥ ((A - (c : ℂ) • 1) *ᵥ v)).re; linarith [hquad v, h v]

theorem posSemidef_smul_one_sub_iff_rayleigh {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    ((c : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef ↔
      ∀ v : ι → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re ≤ c * ∑ k : ι, ‖v k‖ ^ 2 := by
  have hsub : (c : ℂ) • (1 : Matrix ι ι ℂ) - A = -A - ((-c : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    ext j k; simp [sub_eq_add_neg, add_comm]
  rw [hsub, posSemidef_sub_smul_one_iff_rayleigh hA.neg (-c)]
  refine forall_congr' fun v ↦ ?_
  rw [neg_mulVec, dotProduct_neg, Complex.neg_re]; constructor <;> intro _ <;> linarith

private lemma sum_norm_sq_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    ∑ k : ι, ‖(hA.eigenvectorBasis i : ι → ℂ) k‖ ^ 2 = 1 := by
  have hsq : ‖hA.eigenvectorBasis i‖ ^ 2 = 1 := by rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow]
  rwa [EuclideanSpace.norm_sq_eq] at hsq

private lemma re_dotProduct_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re =
      ∑ i : ι, hA.eigenvalues i * ‖⟪hA.eigenvectorBasis i, WithLp.toLp 2 v⟫_ℂ‖ ^ 2 := by
  let b := hA.eigenvectorBasis; let w : EuclideanSpace ℂ ι := WithLp.toLp 2 v
  have hv_exp : v = ∑ i : ι, ⟪b i, w⟫_ℂ • (b i).ofLp := by
    ext k; simpa [w] using congrArg (fun u : EuclideanSpace ℂ ι ↦ u.ofLp k) (b.sum_repr' w).symm
  have hAv : A *ᵥ v = ∑ j : ι, (⟪b j, w⟫_ℂ * (hA.eigenvalues j : ℂ)) • (b j).ofLp := by
    rw [hv_exp, mulVec_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_smul, hA.mulVec_eigenvectorBasis j, RCLike.real_smul_eq_coe_smul (K := ℂ),
      smul_smul]; rfl
  have hinner_b (i j : ι) : star (b i).ofLp ⬝ᵥ (b j).ofLp = if i = j then 1 else 0 := by
    have ho := orthonormal_iff_ite.mp b.orthonormal i j
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at ho
  have hdot : star v ⬝ᵥ (A *ᵥ v) =
      ∑ i : ι, (hA.eigenvalues i : ℂ) * ((‖⟪b i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hAv]; conv_lhs => rw [hv_exp]
    simp only [star_sum, star_smul, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hinner_b]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
    simp only [↓reduceIte, mul_one, RCLike.star_def]
    calc ⟪b i, w⟫_ℂ * (hA.eigenvalues i : ℂ) * conj ⟪b i, w⟫_ℂ
        = (hA.eigenvalues i : ℂ) * (⟪b i, w⟫_ℂ * conj ⟪b i, w⟫_ℂ) := by ring
      _ = (hA.eigenvalues i : ℂ) * ((‖⟪b i, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hdot, Complex.re_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by norm_cast

theorem le_minEigenvalue_iff {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    c ≤ minEigenvalue A ↔ (A - (c : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef := by
  rw [minEigenvalue_of_isHermitian hA, Finset.le_inf'_iff, posSemidef_sub_smul_one_iff_rayleigh hA]
  refine ⟨fun h v ↦ ?_, fun h i _ ↦ ?_⟩
  · have hw : ∑ i : ι, ‖⟪hA.eigenvectorBasis i, WithLp.toLp 2 v⟫_ℂ‖ ^ 2 = ∑ k : ι, ‖v k‖ ^ 2 := by
      have hp := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 v)
      rwa [EuclideanSpace.norm_sq_eq] at hp
    rw [re_dotProduct_eq_sum_eigenvalues hA v, ← hw, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  · have hv := h (hA.eigenvectorBasis i)
    rw [sum_norm_sq_eigenvectorBasis hA i, mul_one] at hv
    exact hv.trans_eq (hA.eigenvalues_eq i).symm

theorem le_minEigenvalue_iff_rayleigh {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    c ≤ minEigenvalue A ↔ ∀ v : ι → ℂ, c * ∑ k : ι, ‖v k‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re := by
  classical exact (le_minEigenvalue_iff hA c).trans (posSemidef_sub_smul_one_iff_rayleigh hA c)

theorem minEigenvalue_mul_sum_norm_sq_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    minEigenvalue A * ∑ k : ι, ‖v k‖ ^ 2 ≤ (star v ⬝ᵥ (A *ᵥ v)).re :=
  (le_minEigenvalue_iff_rayleigh hA (minEigenvalue A)).mp le_rfl v

theorem maxEigenvalue_le_iff {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    maxEigenvalue A ≤ c ↔ ((c : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef := by
  rw [maxEigenvalue_of_isHermitian hA, Finset.sup'_le_iff, posSemidef_smul_one_sub_iff_rayleigh hA]
  refine ⟨fun h v ↦ ?_, fun h i _ ↦ ?_⟩
  · have hw : ∑ i : ι, ‖⟪hA.eigenvectorBasis i, WithLp.toLp 2 v⟫_ℂ‖ ^ 2 = ∑ k : ι, ‖v k‖ ^ 2 := by
      have hp := hA.eigenvectorBasis.sum_sq_norm_inner_right (WithLp.toLp 2 v)
      rwa [EuclideanSpace.norm_sq_eq] at hp
    rw [re_dotProduct_eq_sum_eigenvalues hA v, ← hw, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  · have hv := h (hA.eigenvectorBasis i)
    rw [sum_norm_sq_eigenvectorBasis hA i, mul_one] at hv
    exact (hA.eigenvalues_eq i).trans_le hv

theorem maxEigenvalue_le_iff_rayleigh {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (c : ℝ) :
    maxEigenvalue A ≤ c ↔ ∀ v : ι → ℂ, (star v ⬝ᵥ (A *ᵥ v)).re ≤ c * ∑ k : ι, ‖v k‖ ^ 2 := by
  classical exact (maxEigenvalue_le_iff hA c).trans (posSemidef_smul_one_sub_iff_rayleigh hA c)

theorem re_dotProduct_le_maxEigenvalue_mul_sum_norm_sq {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (v : ι → ℂ) :
    (star v ⬝ᵥ (A *ᵥ v)).re ≤ maxEigenvalue A * ∑ k : ι, ‖v k‖ ^ 2 :=
  (maxEigenvalue_le_iff_rayleigh hA (maxEigenvalue A)).mp le_rfl v

theorem minEigenvalue_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : 0 ≤ minEigenvalue A := by
  classical
  rw [minEigenvalue_of_isHermitian hA.isHermitian, Finset.le_inf'_iff]
  exact fun i _ ↦ hA.eigenvalues_nonneg i

theorem posDef_iff_minEigenvalue_pos {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : A.PosDef ↔ 0 < minEigenvalue A := by
  classical
  rw [hA.posDef_iff_eigenvalues_pos, minEigenvalue_of_isHermitian hA, Finset.lt_inf'_iff]; simp

theorem minEigenvalue_pos_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : 0 < minEigenvalue A :=
  (posDef_iff_minEigenvalue_pos hA.isHermitian).mp hA

theorem maxEigenvalue_le_re_trace_of_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : maxEigenvalue A ≤ A.trace.re := by
  classical
  have htr : A.trace.re = ∑ i : ι, hA.isHermitian.eigenvalues i := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues]; norm_cast
  rw [maxEigenvalue_of_isHermitian hA.isHermitian, htr, Finset.sup'_le_iff]
  exact fun _ hi ↦ Finset.single_le_sum (fun j _ ↦ hA.eigenvalues_nonneg j) hi

theorem re_trace_inv_pos_of_posDef {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : A⁻¹.PosDef ∧ 0 < A⁻¹.trace.re :=
  ⟨hA.inv, RCLike.pos_iff.mp hA.inv.trace_pos |>.1⟩

theorem inv_re_trace_inv_le_minEigenvalue {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) : (A⁻¹.trace.re)⁻¹ ≤ minEigenvalue A := by
  obtain ⟨i, hi⟩ := exists_eigenvalues_eq_minEigenvalue hA.isHermitian
  have hmin_pos : 0 < minEigenvalue A := minEigenvalue_pos_of_posDef hA
  have htr_pos : 0 < A⁻¹.trace.re := (re_trace_inv_pos_of_posDef hA).2
  let u : ι → ℂ := hA.isHermitian.eigenvectorBasis i
  have hu_norm : ∑ k : ι, ‖u k‖ ^ 2 = 1 := sum_norm_sq_eigenvectorBasis hA.isHermitian i
  have hAu : A *ᵥ u = (minEigenvalue A : ℂ) • u := hi ▸ hA.isHermitian.mulVec_eigenvectorBasis i
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAinv_u : A⁻¹ *ᵥ u = (((minEigenvalue A)⁻¹ : ℝ) : ℂ) • u := by
    calc A⁻¹ *ᵥ u
        = A⁻¹ *ᵥ ((((minEigenvalue A)⁻¹ : ℝ) : ℂ) • ((minEigenvalue A : ℂ) • u)) := by
            rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hmin_pos.ne',
              Complex.ofReal_one, one_smul]
      _ = (((minEigenvalue A)⁻¹ : ℝ) : ℂ) • (A⁻¹ *ᵥ (A *ᵥ u)) := by rw [← hAu, mulVec_smul]
      _ = (((minEigenvalue A)⁻¹ : ℝ) : ℂ) • u := by
            rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, one_mulVec]
  have hray := re_dotProduct_le_maxEigenvalue_mul_sum_norm_sq hA.inv.isHermitian u
  have hquad : (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re = (minEigenvalue A)⁻¹ := by
    rw [hAinv_u, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, re_star_dotProduct_self, hu_norm, mul_one]
  rw [hquad, hu_norm, mul_one] at hray
  exact (inv_le_comm₀ htr_pos hmin_pos).mpr
    (hray.trans (maxEigenvalue_le_re_trace_of_posSemidef hA.inv.posSemidef))

theorem posSemidef_sub_inv_trace_inv {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (A - (((A⁻¹.trace.re)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)).PosSemidef :=
  (le_minEigenvalue_iff hA.isHermitian _).mp (inv_re_trace_inv_le_minEigenvalue hA)

theorem sq_abs_trace_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |(A * B).trace.re| ^ 2 ≤ (A ^ 2).trace.re * (B ^ 2).trace.re := by
  let uA : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p ↦ A p.1 p.2)
  let uB : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 (fun p ↦ B p.1 p.2)
  have hAB : ⟪uA, uB⟫_ℂ = (A * B).trace := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Pi.star_apply, uA, uB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hA.apply j i, mul_comm]
  have hnorm (X : Matrix ι ι ℂ) (hX : X.IsHermitian) :
      ‖WithLp.toLp 2 (fun p : ι × ι ↦ X p.1 p.2)‖ ^ 2 = (X ^ 2).trace.re := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, sq, Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only
    rw [← hX.apply j i, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  have hcs : |(A * B).trace.re| ≤ ‖uA‖ * ‖uB‖ :=
    hAB ▸ (Complex.abs_re_le_norm ⟪uA, uB⟫_ℂ).trans (norm_inner_le_norm uA uB)
  calc |(A * B).trace.re| ^ 2
      ≤ (‖uA‖ * ‖uB‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = (A ^ 2).trace.re * (B ^ 2).trace.re := by rw [mul_pow, hnorm A hA, hnorm B hB]

/-- Matrix Sherman–Morrison formula for rank-one updates of positive-definite matrices. -/
theorem matrix_sherman_morrison {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) (u : ι → ℂ) {w : ℝ}
    (hw : 0 < 1 + w * (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re) :
    (A + (w : ℂ) • outerMatrix u).PosDef ∧
      (A + (w : ℂ) • outerMatrix u)⁻¹ =
        A⁻¹ - ((w / (1 + w * (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re) : ℝ) : ℂ) •
          outerMatrix (A⁻¹ *ᵥ u) := by
  set α : ℝ := (star u ⬝ᵥ (A⁻¹ *ᵥ u)).re; set γ : ℝ := 1 + w * α
  have hAinv : A⁻¹.PosDef := hA.inv
  have hdetA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  have hAAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdetA
  have hα_c : star u ⬝ᵥ (A⁻¹ *ᵥ u) = (α : ℂ) :=
    Complex.ext rfl (hAinv.isHermitian.im_star_dotProduct_mulVec_self u)
  set M : Matrix ι ι ℂ := A⁻¹ - ((w / γ : ℝ) : ℂ) • outerMatrix (A⁻¹ *ᵥ u)
  have hmid : outerMatrix u * A⁻¹ * outerMatrix u = (α : ℂ) • outerMatrix u := by
    ext j k
    have hmul : (outerMatrix u * A⁻¹ * outerMatrix u) j k =
        ∑ l : ι, ∑ r : ι, u j * star (u r) * A⁻¹ r l * (u l * star (u k)) := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [outerMatrix_apply, outerMatrix_apply]
    rw [hmul, Matrix.smul_apply, outerMatrix_apply, smul_eq_mul, ← hα_c]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hout_eq : outerMatrix (A⁻¹ *ᵥ u) = A⁻¹ * outerMatrix u * A⁻¹ :=
    (mul_outerMatrix_self_of_isHermitian hAinv.isHermitian u).symm
  have hmul_right : (A + (w : ℂ) • outerMatrix u) * M = 1 := by
    have hscalar : (w : ℂ) - ((w / γ : ℝ) : ℂ) - ((w : ℂ) * ((w / γ : ℝ) : ℂ)) * (α : ℂ) = 0 := by
      have hγ0 : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
      have hγ_def : (γ : ℂ) = 1 + (w : ℂ) * (α : ℂ) := by push_cast [γ]; rfl
      push_cast; field_simp [hγ0]; rw [hγ_def]; ring
    have h1 : A * (A⁻¹ * outerMatrix u * A⁻¹) = outerMatrix u * A⁻¹ := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hAAinv, Matrix.one_mul]
    have h2 : outerMatrix u * (A⁻¹ * outerMatrix u * A⁻¹) = (α : ℂ) • (outerMatrix u * A⁻¹) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hmid, Matrix.smul_mul]
    dsimp only [M]
    rw [hout_eq, Matrix.mul_sub, Matrix.add_mul, Matrix.add_mul, hAAinv, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, h1, h2, smul_smul]
    ext j k; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((outerMatrix u * A⁻¹) j k) * hscalar
  have hdet_add : IsUnit (A + (w : ℂ) • outerMatrix u).det := by
    have hd : ((A + (w : ℂ) • outerMatrix u) * M).det = 1 := by rw [hmul_right, Matrix.det_one]
    rw [Matrix.det_mul] at hd
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ one_ne_zero (by rw [← hd, h0, zero_mul])
  have hinv_eq : (A + (w : ℂ) • outerMatrix u)⁻¹ = M := Matrix.inv_eq_right_inv hmul_right
  refine ⟨?_, hinv_eq⟩
  rcases le_or_gt 0 w with hw0 | hw_neg
  · exact hA.add_posSemidef ((posSemidef_outerMatrix u).smul (RCLike.ofReal_nonneg.mpr hw0))
  · have hM_pos : M.PosDef := by
      have hM_herm : M.IsHermitian :=
        hAinv.isHermitian.sub
          (IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (isHermitian_outerMatrix _))
      refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun x hx ↦
        RCLike.pos_iff.mpr ⟨?_, hM_herm.im_star_dotProduct_mulVec_self x⟩
      change 0 < (star x ⬝ᵥ (M *ᵥ x)).re
      have hquadM : (star x ⬝ᵥ (M *ᵥ x)).re =
          (star x ⬝ᵥ (A⁻¹ *ᵥ x)).re - (w / γ) * ‖star x ⬝ᵥ (A⁻¹ *ᵥ u)‖ ^ 2 := by
        dsimp only [M]
        rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
          sub_zero, re_dotProduct_outerMatrix_mulVec]
      have hx_pos : 0 < (star x ⬝ᵥ (A⁻¹ *ᵥ x)).re := hAinv.re_dotProduct_pos hx
      have hterm : (w / γ) * ‖star x ⬝ᵥ (A⁻¹ *ᵥ u)‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_neg_of_neg_of_pos hw_neg hw).le (sq_nonneg _)
      linarith
    have hM_inv : M⁻¹ = A + (w : ℂ) • outerMatrix u := by
      rw [← hinv_eq]; exact Matrix.nonsing_inv_nonsing_inv _ hdet_add
    exact hM_inv ▸ hM_pos.inv

theorem exists_posDef_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Matrix ι ι ℂ} (hI : I.PosDef) :
    ∃ S : Matrix ι ι ℂ, S.PosDef ∧ S * S = I ∧ S⁻¹ * I * S⁻¹ = 1 := by
  let S : Matrix ι ι ℂ := CFC.sqrt I
  have hS_sq : S * S = I := CFC.sqrt_mul_sqrt_self I hI.posSemidef.nonneg
  have hS_psd : S.PosSemidef := (CFC.sqrt_nonneg I).posSemidef
  have hdetI : I.det ≠ 0 := (hI.posSemidef.posDef_iff_det_ne_zero).mp hI
  have hdetS : S.det ≠ 0 := fun h0 ↦ hdetI (by rw [← hS_sq, Matrix.det_mul, h0, zero_mul])
  have hdetS_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hdetS
  refine ⟨S, (hS_psd.posDef_iff_det_ne_zero).mpr hdetS, hS_sq, ?_⟩
  calc S⁻¹ * I * S⁻¹ = (S⁻¹ * S) * (S * S⁻¹) := by rw [← hS_sq]; noncomm_ring
    _ = 1 := by rw [Matrix.nonsing_inv_mul _ hdetS_unit, Matrix.mul_nonsing_inv _ hdetS_unit,
                  mul_one]

theorem minEigenvalue_conj_posDef_sq_ge {ι : Type*} [Fintype ι] [Nonempty ι]
    {I S G : Matrix ι ι ℂ} (hI : I.PosDef) (hS : S.PosDef) (hSS : S * S = I)
    (hG : G.PosSemidef) :
    minEigenvalue G * minEigenvalue I ≤ minEigenvalue (S * G * S) := by
  have hSG_herm : (S * G * S).IsHermitian := by
    nth_rw 2 [← hS.isHermitian.eq]; exact (hG.mul_mul_conjTranspose_same S).isHermitian
  rw [le_minEigenvalue_iff_rayleigh hSG_herm]; intro v
  have hquad_SGS : star v ⬝ᵥ ((S * G * S) *ᵥ v) = star (S *ᵥ v) ⬝ᵥ (G *ᵥ (S *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, star_mulVec,
      hS.isHermitian.eq]
  have hSv_norm : ∑ k : ι, ‖(S *ᵥ v) k‖ ^ 2 = (star v ⬝ᵥ (I *ᵥ v)).re := by
    rw [← re_star_dotProduct_self (S *ᵥ v), star_mulVec, dotProduct_mulVec, vecMul_vecMul,
      hS.isHermitian.eq, ← dotProduct_mulVec, hSS]
  calc (minEigenvalue G * minEigenvalue I) * ∑ k : ι, ‖v k‖ ^ 2
      = minEigenvalue G * (minEigenvalue I * ∑ k : ι, ‖v k‖ ^ 2) := by ring
    _ ≤ minEigenvalue G * (star v ⬝ᵥ (I *ᵥ v)).re :=
          mul_le_mul_of_nonneg_left (minEigenvalue_mul_sum_norm_sq_le hI.isHermitian v)
            (minEigenvalue_nonneg_of_posSemidef hG)
    _ = minEigenvalue G * ∑ k : ι, ‖(S *ᵥ v) k‖ ^ 2 := by rw [hSv_norm]
    _ ≤ (star (S *ᵥ v) ⬝ᵥ (G *ᵥ (S *ᵥ v))).re :=
          minEigenvalue_mul_sum_norm_sq_le hG.isHermitian (S *ᵥ v)
    _ = (star v ⬝ᵥ ((S * G * S) *ᵥ v)).re := by rw [hquad_SGS]

end MatrixEigenvaluesAndShermanMorrison

end Papers.arxiv_2602_18719
