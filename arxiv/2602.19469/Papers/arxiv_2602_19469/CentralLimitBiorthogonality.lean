module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Griffiths, Shuhei Mano, "A Class of
   Gaussian Fields on $\mathbb{Z}_q^d$", arXiv:2602.19469, https://arxiv.org/abs/2602.19469.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_19469.CentralLimitTransforms
public import Papers.arxiv_2602_19469.LimitPolynomials
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Moments.ComplexMGF
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Complex Gaussian Transforms and Limit Polynomial Biorthogonality

Formalizes the complex-argument Gaussian transforms (`GaussianCircle21SPARevision.tex:1486-1502`,
complex-argument remark at line 1529), biorthogonality of limit Krawtchouk–Hermite polynomials
(Lemma 14, lines 1425–1447), and Fourier transforms
(`Corollary \ref{transformcalc}`, lines 1462–1530) of Subsection 4.4 of Robert Griffiths and
Shuhei Mano, *A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard
Lean axioms.

## Main declarations

- `complexMGF_gaussianReal_std`, `integrable_rexp_linear_multivariateGaussian`,
  `integrable_cexp_linear_multivariateGaussian`, `integral_cexp_linear_multivariateGaussian`,
  `integral_cexp_I_linear_multivariateGaussian`: complex Gaussian MGF (Subsection 4.4, lines
  1486–1502 and 1529).
- `mvHermiteLimitGenFunConj`, `hasSum_mvHermiteLimitGenFunConj`,
  `integral_mvHermiteLimitGenFun_mul`, `integral_mvHermiteLimit_mul_star`:
  biorthogonality (Lemma 14, lines 1425–1447).
- `integral_cexp_I_mul_mvHermiteLimit`, `integral_cexp_neg_I_mul_star_mvHermiteLimit`:
  Fourier transforms of limit Krawtchouk–Hermite polynomials (`Corollary \ref{transformcalc}`,
  lines 1462–1530, and Subsection 4.5, lines 1668–1680).

## Source correspondence

- `GaussianCircle21SPARevision.tex` Subsection 4.4 lines 1425–1530 (Lemma 14 /
  `\label{logcalc:05a}`, `Corollary \ref{transformcalc}`, and the complex-argument remark at
  line 1529; v1 labels `Remark CC` and `logcalc:13a` are absent in v2), plus lines 1668–1680.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators Matrix MatrixOrder NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### 3. Complex-Argument Gaussian Integrals (Subsection 4.4, lines 1486–1502, 1529) -/

/-- **Complex-argument Gaussian integral (1D, `GaussianCircle21SPARevision.tex:1486-1502, 1529`)**:
complex-argument expectation $\mathbb{E}[e^{i(ia + b)X}] = e^{-(ia + b)^2 / 2}$ for
$X \sim \mathcal{N}(0, 1)$. -/
theorem complexMGF_gaussianReal_std {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
    (a b : ℝ) :
    ∫ ω, Complex.exp (Complex.I * (Complex.I * (a : ℂ) + (b : ℂ)) * (X ω : ℂ)) ∂P =
      Complex.exp (-((Complex.I * (a : ℂ) + (b : ℂ)) ^ 2) / 2) := by
  have h := ProbabilityTheory.complexMGF_gaussianReal hX
    (Complex.I * (Complex.I * (a : ℂ) + (b : ℂ)))
  rw [ProbabilityTheory.complexMGF] at h; rw [h]; congr 1
  simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one, one_mul, zero_add]
  rw [mul_pow, Complex.I_sq, neg_one_mul]

private lemma sum_mul_toEuclideanCLM_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (c : ι → ℂ) (y : ι → ℝ) :
    ∑ k : ι, c k * ((Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)) k : ℂ) =
      ∑ j : ι, (∑ k : ι, c k * (A k j : ℂ)) * (y j : ℂ) := by
  have hA (k : ι) : (Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)) k =
      ∑ j : ι, A k j * y j := by rw [Matrix.toEuclideanCLM_apply_apply]
  simp_rw [hA, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Integrability of real linear exponentials $x \mapsto \exp(\sum_k r_k x_k)$ under
`multivariateGaussian 0 S`. -/
theorem integrable_rexp_linear_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (r : ι → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (∑ k : ι, r k * x k))
      (ProbabilityTheory.multivariateGaussian 0 S) := by
  let A : Matrix ι ι ℝ := CFC.sqrt S
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    ← ProbabilityTheory.map_pi_eq_stdGaussian,
    integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable,
    integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).aemeasurable]
  let u : ι → ℝ := fun j ↦ ∑ k : ι, r k * A k j
  have hprod : (fun y : ι → ℝ ↦
      Real.exp (∑ k : ι, r k * (Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)) k)) =
      fun y : ι → ℝ ↦ ∏ j : ι, Real.exp (u j * y j) := by
    ext y; simp_rw [← Real.exp_sum]
    refine congrArg Real.exp (Complex.ofReal_injective ?_)
    simpa [u] using sum_mul_toEuclideanCLM_eq A (fun k ↦ (r k : ℂ)) y
  change Integrable (fun y : ι → ℝ ↦
    Real.exp (∑ k : ι, r k * (Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)) k)) _
  rw [hprod]
  exact Integrable.fintype_prod fun j ↦ ProbabilityTheory.integrable_exp_mul_gaussianReal (u j)

/-- Integrability of complex linear exponentials $x \mapsto \exp(\sum_k c_k x_k)$ under
`multivariateGaussian 0 S`. -/
theorem integrable_cexp_linear_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (c : ι → ℂ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Complex.exp (∑ k : ι, c k * (x k : ℂ)))
      (ProbabilityTheory.multivariateGaussian 0 S) := by
  rw [← integrable_norm_iff (Continuous.aestronglyMeasurable (by fun_prop))]
  have hnorm : (fun x : EuclideanSpace ℝ ι ↦ ‖Complex.exp (∑ k : ι, c k * (x k : ℂ))‖) =
      fun x : EuclideanSpace ℝ ι ↦ Real.exp (∑ k : ι, (c k).re * x k) := by
    ext x; rw [Complex.norm_exp, Complex.re_sum]
    exact congrArg Real.exp (Finset.sum_congr rfl fun k _ ↦ by simp [Complex.mul_re])
  rw [hnorm]; exact integrable_rexp_linear_multivariateGaussian S (fun k ↦ (c k).re)

/-- **Complex-argument Gaussian integral (multivariate,
`GaussianCircle21SPARevision.tex:1486-1502, 1529`)**: complex-argument Laplace transform of
`multivariateGaussian 0 S` for $S \succeq 0$ and arbitrary $c : \iota \to \mathbb{C}$. -/
theorem integral_cexp_linear_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (c : ι → ℂ) :
    ∫ x : EuclideanSpace ℝ ι, Complex.exp (∑ k : ι, c k * (x k : ℂ))
        ∂(ProbabilityTheory.multivariateGaussian 0 S) =
      Complex.exp ((1 / 2 : ℂ) * ∑ k : ι, ∑ k' : ι, c k * c k' * (S k k' : ℂ)) := by
  let A : Matrix ι ι ℝ := CFC.sqrt S
  rw [TauCeti.Probability.multivariateGaussian_zero_eq_map_stdGaussian_sqrt S,
    ← ProbabilityTheory.map_pi_eq_stdGaussian,
    integral_map (Matrix.toEuclideanCLM (𝕜 := ℝ) A).continuous.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
  let u : ι → ℂ := fun j ↦ ∑ k : ι, c k * (A k j : ℂ)
  have hprod : (fun y : ι → ℝ ↦ Complex.exp (∑ k : ι,
      c k * ((Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)) k : ℂ))) =
      fun y : ι → ℝ ↦ ∏ j : ι, Complex.exp (u j * (y j : ℂ)) := by
    ext y; simp_rw [← Complex.exp_sum]
    exact congrArg Complex.exp (sum_mul_toEuclideanCLM_eq A c y)
  change ∫ y : ι → ℝ, Complex.exp (∑ k : ι,
      c k * ((Matrix.toEuclideanCLM (𝕜 := ℝ) A (WithLp.toLp 2 y)) k : ℂ))
      ∂(Measure.pi fun _ : ι ↦ ProbabilityTheory.gaussianReal 0 1) = _
  rw [hprod, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (j : ι) (y : ℝ) ↦ Complex.exp (u j * (y : ℂ)))]
  have h1d (j : ι) :
      (∫ y : ℝ, Complex.exp (u j * (y : ℂ)) ∂ProbabilityTheory.gaussianReal 0 1) =
        Complex.exp (u j ^ 2 / 2) := by
    simpa [ProbabilityTheory.complexMGF] using
      ProbabilityTheory.complexMGF_id_gaussianReal (μ := 0) (v := 1) (u j)
  simp_rw [h1d, ← Complex.exp_sum]; congr 1
  have hS_entry (k k' : ι) : (S k k' : ℂ) = ∑ j : ι, (A k j : ℂ) * (A k' j : ℂ) := by
    have h := congrArg (Complex.ofReal : ℝ → ℂ)
      (congrFun (congrFun hS.sqrt_mul_transpose_sqrt k) k')
    simpa [A, Matrix.mul_apply, Matrix.transpose_apply] using h.symm
  calc ∑ j : ι, u j ^ 2 / 2
      = (1 / 2 : ℂ) * ∑ j : ι, ∑ k : ι, ∑ k' : ι,
          c k * c k' * ((A k j : ℂ) * (A k' j : ℂ)) := by
        rw [← Finset.sum_div, div_eq_inv_mul, one_div]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [u, sq, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ by ring
    _ = (1 / 2 : ℂ) * ∑ k : ι, ∑ k' : ι, c k * c k' * (S k k' : ℂ) := by
        congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k' _ ↦ by rw [hS_entry k k', Finset.mul_sum]

/-- **Complex-argument Gaussian integral ($i(a + ib)$ form,
`GaussianCircle21SPARevision.tex:1486-1502, 1529`)**:
$\mathbb{E}[e^{i \sum_k (a_k + i b_k) X_k}] =
\exp(-\frac{1}{2} \sum_{k,k'} (a_k + i b_k)(a_{k'} + i b_{k'}) S_{kk'})$. -/
theorem integral_cexp_I_linear_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (a b : ι → ℝ) :
    ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * ∑ k : ι, ((a k : ℂ) + Complex.I * (b k : ℂ)) * (x k : ℂ))
        ∂(ProbabilityTheory.multivariateGaussian 0 S) =
      Complex.exp (-(1 / 2 : ℂ) * ∑ k : ι, ∑ k' : ι,
        ((a k : ℂ) + Complex.I * (b k : ℂ)) *
          ((a k' : ℂ) + Complex.I * (b k' : ℂ)) * (S k k' : ℂ)) := by
  let c : ι → ℂ := fun k ↦ Complex.I * ((a k : ℂ) + Complex.I * (b k : ℂ))
  rw [show (fun x : EuclideanSpace ℝ ι ↦
      Complex.exp (Complex.I * ∑ k : ι, ((a k : ℂ) + Complex.I * (b k : ℂ)) * (x k : ℂ))) =
      fun x ↦ Complex.exp (∑ k : ι, c k * (x k : ℂ)) by
        ext x; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [c, mul_assoc],
    integral_cexp_linear_multivariateGaussian hS c]
  congr 1
  simp_rw [show ∀ k k' : ι, c k * c k' * (S k k' : ℂ) =
      -(((a k : ℂ) + Complex.I * (b k : ℂ)) *
        ((a k' : ℂ) + Complex.I * (b k' : ℂ)) * (S k k' : ℂ)) from fun k k' ↦ by
    calc (Complex.I * ((a k : ℂ) + Complex.I * (b k : ℂ))) *
          (Complex.I * ((a k' : ℂ) + Complex.I * (b k' : ℂ))) * (S k k' : ℂ)
        = (Complex.I * Complex.I) * (((a k : ℂ) + Complex.I * (b k : ℂ)) *
            ((a k' : ℂ) + Complex.I * (b k' : ℂ)) * (S k k' : ℂ)) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul],
    Finset.sum_neg_distrib]; ring

/-! ### 4. Power-Series Uniqueness, Biorthogonality (Lemma 14), and `transformcalc` -/

private lemma coeff_eq_of_tsum_pow_eq (A B : ℕ → ℂ)
    (hA : Summable fun j ↦ ‖A j‖) (hB : Summable fun j ↦ ‖B j‖)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑' j : ℕ, A j * (t : ℂ) ^ j = ∑' j : ℕ, B j * (t : ℂ) ^ j) : A = B := by
  have hterm (C : ℕ → ℂ) (hC : Summable fun j ↦ ‖C j‖) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
      Summable fun j : ℕ ↦ C j * (t : ℂ) ^ j :=
    Summable.of_norm_bounded hC fun j ↦ by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)
  have htail (m : ℕ) (C : ℕ → ℂ) (hC : Summable fun j ↦ ‖C j‖) {t : ℝ}
      (ht0 : 0 < t) (ht1 : t ≤ 1) :
      (∑' j : ℕ, C j * (t : ℂ) ^ j = (∑ j ∈ Finset.range m, C j * (t : ℂ) ^ j) +
        (t : ℂ) ^ m * (C m + ∑' r : ℕ, C (r + (m + 1)) * (t : ℂ) ^ (r + 1))) ∧
        ‖∑' r : ℕ, C (r + (m + 1)) * (t : ℂ) ^ (r + 1)‖ ≤ t * ∑' r : ℕ, ‖C (r + (m + 1))‖ := by
    have hC' := (summable_nat_add_iff (m + 1)).mpr hC
    have hs : Summable fun r : ℕ ↦ C (r + (m + 1)) * (t : ℂ) ^ (r + 1) :=
      ((hterm (fun r ↦ C (r + (m + 1))) hC' ht0 ht1).mul_right (t : ℂ)).congr fun r ↦ by
        rw [pow_succ, mul_assoc]
    refine ⟨?_, (norm_tsum_le_tsum_norm hs.norm).trans ((Summable.tsum_le_tsum (fun r ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le, pow_succ]
        calc ‖C (r + (m + 1))‖ * (t ^ r * t)
            = t * (‖C (r + (m + 1))‖ * t ^ r) := by ring
          _ ≤ t * ‖C (r + (m + 1))‖ := mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ht0.le)
      hs.norm (hC'.mul_left t)).trans_eq (hC'.hasSum.mul_left t).tsum_eq)⟩
    rw [← (hterm C hC ht0 ht1).sum_add_tsum_nat_add (m + 1), Finset.sum_range_succ, add_assoc]
    congr 1; rw [mul_add, mul_comm ((t : ℂ) ^ m) (C m), ← hs.tsum_mul_left]
    exact congrArg _ (tsum_congr fun r ↦ by simp only [← add_assoc, pow_add]; ring)
  refine funext fun m ↦ Nat.strong_induction_on m fun m ih ↦ ?_
  let M : ℝ := (∑' r : ℕ, ‖B (r + (m + 1))‖) + ∑' r : ℕ, ‖A (r + (m + 1))‖
  have hM : 0 ≤ M :=
    add_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)
  have hdiff_le (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1) : ‖A m - B m‖ ≤ t * M := by
    have heq := h t ht0 ht1
    rw [(htail m A hA ht0 ht1).1, (htail m B hB ht0 ht1).1,
      Finset.sum_congr rfl fun j hj ↦ by rw [ih j (Finset.mem_range.mp hj)]] at heq
    have hcancel := mul_left_cancel₀ (pow_ne_zero m (Complex.ofReal_ne_zero.mpr ht0.ne'))
      (add_left_cancel heq)
    rw [show A m - B m = (∑' r : ℕ, B (r + (m + 1)) * (t : ℂ) ^ (r + 1)) -
        ∑' r : ℕ, A (r + (m + 1)) * (t : ℂ) ^ (r + 1) by linear_combination hcancel]
    exact (norm_sub_le _ _).trans ((add_le_add (htail m B hB ht0 ht1).2
      (htail m A hA ht0 ht1).2).trans_eq (by ring))
  by_contra hne
  have hpos : 0 < ‖A m - B m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let t : ℝ := min 1 (‖A m - B m‖ / (2 * (M + 1)))
  have hle := hdiff_le t (lt_min zero_lt_one (by positivity)) (min_le_left _ _)
  have htM : t * M ≤ ‖A m - B m‖ / 2 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM).trans
    ((mul_le_mul_of_nonneg_left (by linarith : M ≤ M + 1) (by positivity)).trans_eq (by
      have hM1 : M + 1 ≠ 0 := by linarith
      field_simp [hM1]))
  linarith

private lemma coeff_eq_of_fin_hasSum_eq :
    ∀ {n : ℕ} (A B : (Fin n → ℕ) → ℂ),
      (Summable fun l ↦ ‖A l‖) → (Summable fun l ↦ ‖B l‖) →
      (∀ w : Fin n → ℝ, (∀ i, 0 < w i ∧ w i ≤ 1) →
        ∑' l : Fin n → ℕ, A l * ∏ i : Fin n, (w i : ℂ) ^ (l i) =
          ∑' l : Fin n → ℕ, B l * ∏ i : Fin n, (w i : ℂ) ^ (l i)) →
      A = B
  | 0, A, B, _, _, h => by
      have h0 := h Fin.elim0 fun i ↦ Fin.elim0 i
      simp only [Fin.prod_univ_zero, mul_one, tsum_fintype, Finset.univ_unique,
        Finset.sum_singleton] at h0
      exact funext fun l ↦ by rw [Subsingleton.elim l Fin.elim0]; exact h0
  | n + 1, A, B, hA, hB, h => by
      let e : ℕ × (Fin n → ℕ) ≃ (Fin (n + 1) → ℕ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun a ↦ (a 0, fun i ↦ a i.succ)
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl) }
      have hAe := (e.summable_iff).mpr hA; have hBe := (e.summable_iff).mpr hB
      have htail (wTail : Fin n → ℝ) (hwTail : ∀ i, 0 < wTail i ∧ wTail i ≤ 1) (k : ℕ) :
          ∑' l' : Fin n → ℕ, A (Fin.cons k l') * ∏ i : Fin n, (wTail i : ℂ) ^ (l' i) =
            ∑' l' : Fin n → ℕ, B (Fin.cons k l') * ∏ i : Fin n, (wTail i : ℂ) ^ (l' i) := by
        have hw0 : ∀ i, 0 ≤ wTail i ∧ wTail i ≤ 1 := fun i ↦ ⟨(hwTail i).1.le, (hwTail i).2⟩
        have htail_sum (C : (Fin (n + 1) → ℕ) → ℂ) (hCe : Summable fun p ↦ ‖C (e p)‖) (k : ℕ) :
            Summable fun l' : Fin n → ℕ ↦
              C (Fin.cons k l') * ∏ i : Fin n, (wTail i : ℂ) ^ (l' i) :=
          Summable.of_norm_bounded (hCe.prod_factor k) fun l' ↦ by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (prod_ofReal_pow_norm_le_one hw0 l')
        have hnorm_sum (C : (Fin (n + 1) → ℕ) → ℂ) (hCe : Summable fun p ↦ ‖C (e p)‖) :
            Summable fun k : ℕ ↦
              ‖∑' l' : Fin n → ℕ, C (Fin.cons k l') * ∏ i : Fin n, (wTail i : ℂ) ^ (l' i)‖ :=
          Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦
            (norm_tsum_le_tsum_norm (htail_sum C hCe k).norm).trans (Summable.tsum_le_tsum
              (fun l' ↦ by
                rw [norm_mul]
                exact mul_le_of_le_one_right (norm_nonneg _) (prod_ofReal_pow_norm_le_one hw0 l'))
              (htail_sum C hCe k).norm (hCe.prod_factor k))) hCe.prod
        refine congrFun (coeff_eq_of_tsum_pow_eq _ _ (hnorm_sum A hAe) (hnorm_sum B hBe)
          fun t ht0 ht1 ↦ ?_) k
        let w : Fin (n + 1) → ℝ := Fin.cons (α := fun _ ↦ ℝ) t wTail
        have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := Fin.cases ⟨ht0, ht1⟩ hwTail
        have hsplit_e (C : (Fin (n + 1) → ℕ) → ℂ) (hCe : Summable fun p ↦ ‖C (e p)‖) :
            ∑' k : ℕ, (∑' l' : Fin n → ℕ,
                C (Fin.cons k l') * ∏ i : Fin n, (wTail i : ℂ) ^ (l' i)) * (t : ℂ) ^ k =
              ∑' l : Fin (n + 1) → ℕ, C l * ∏ i : Fin (n + 1), (w i : ℂ) ^ (l i) := by
          have hCC : Summable fun p : ℕ × (Fin n → ℕ) ↦
              C (e p) * ∏ i : Fin (n + 1), (w i : ℂ) ^ (e p i) :=
            Summable.of_norm_bounded hCe fun p ↦ by
              rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _)
                (prod_ofReal_pow_norm_le_one (fun i ↦ ⟨(hw i).1.le, (hw i).2⟩) (e p))
          rw [← e.tsum_eq, hCC.tsum_prod' hCC.prod_factor]; refine tsum_congr fun k ↦ ?_
          rw [← (htail_sum C hCe k).tsum_mul_right]
          exact tsum_congr fun l' ↦ by
            have he_apply : e (k, l') = Fin.cons k l' := rfl
            have hprod_succ : (∏ i : Fin (n + 1), (w i : ℂ) ^ (Fin.cons k l' i)) =
                (t : ℂ) ^ k * ∏ x : Fin n, (wTail x : ℂ) ^ (l' x) := by
              rw [Fin.prod_univ_succ]
              simp only [w, Fin.cons_zero, Fin.cons_succ]
            rw [he_apply, hprod_succ]; ring
        rw [hsplit_e A hAe, hsplit_e B hBe]; exact h w hw
      have hk_eq (k : ℕ) := coeff_eq_of_fin_hasSum_eq (fun l' ↦ A (Fin.cons k l'))
        (fun l' ↦ B (Fin.cons k l')) (hAe.prod_factor k) (hBe.prod_factor k)
        (fun wTail hwTail ↦ htail wTail hwTail k)
      exact funext fun l ↦ by
        rw [← e.apply_symm_apply l]; exact congrFun (hk_eq (e.symm l).1) (e.symm l).2

private lemma coeff_eq_of_hasSum_eq {ι : Type*} [Fintype ι] (A B : (ι → ℕ) → ℂ)
    (hA : Summable fun l ↦ ‖A l‖) (hB : Summable fun l ↦ ‖B l‖)
    (h : ∀ w : ι → ℝ, (∀ i, 0 < w i ∧ w i ≤ 1) →
      ∑' l : ι → ℕ, A l * ∏ i : ι, (w i : ℂ) ^ (l i) =
        ∑' l : ι → ℕ, B l * ∏ i : ι, (w i : ℂ) ^ (l i)) : A = B := by
  let eqv := Fintype.equivFin ι
  let piEqv : (Fin (Fintype.card ι) → ℕ) ≃ (ι → ℕ) := Equiv.piCongrLeft' (fun _ ↦ ℕ) eqv.symm
  have hfin := coeff_eq_of_fin_hasSum_eq (fun l ↦ A (piEqv l)) (fun l ↦ B (piEqv l))
    ((piEqv.summable_iff).mpr hA) ((piEqv.summable_iff).mpr hB) fun w hw ↦ by
      let w' : ι → ℝ := fun i ↦ w (eqv i)
      have hprod_eq (l : Fin (Fintype.card ι) → ℕ) :
          (∏ i : Fin (Fintype.card ι), (w i : ℂ) ^ (l i)) =
            ∏ j : ι, (w' j : ℂ) ^ (piEqv l j) := by
        rw [← eqv.symm.prod_comp (fun j ↦ (w' j : ℂ) ^ (piEqv l j))]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [w', piEqv, Equiv.piCongrLeft'_apply]
      simp_rw [hprod_eq]
      rw [piEqv.tsum_eq (fun l ↦ A l * ∏ j, (w' j : ℂ) ^ (l j)),
        piEqv.tsum_eq (fun l ↦ B l * ∏ j, (w' j : ℂ) ^ (l j))]
      exact h w' (fun i ↦ hw (eqv i))
  exact funext fun l ↦ by simpa [piEqv.apply_symm_apply] using congrFun hfin (piEqv.symm l)

/-- Conjugate limit generating function $G(\mathfrak{m}, v, (\overline{\theta}_j); \infty)$
(`GaussianCircle21SPARevision.tex:1441-1447`). -/
noncomputable def mvHermiteLimitGenFunConj (q : ℕ) [NeZero q]
    (m : ZMod q → ℝ) (v : {k : ZMod q // k ≠ 0} → ℂ) : ℂ :=
  Complex.exp (-(1 / (2 * (q : ℂ))) *
      ∑ j : ZMod q, (∑ k : {k : ZMod q // k ≠ 0}, v k * rootOfUnityPow q (-(k.1 * j))) ^ 2 +
    ∑ j : ZMod q, (m j : ℂ) *
      ∑ k : {k : ZMod q // k ≠ 0}, v k * rootOfUnityPow q (-(k.1 * j)))

theorem mvHermiteLimitGenFunConj_def (q : ℕ) [NeZero q]
    (m : ZMod q → ℝ) (v : {k : ZMod q // k ≠ 0} → ℂ) :
    mvHermiteLimitGenFunConj q m v =
      Complex.exp (-(1 / (2 * (q : ℂ))) *
          ∑ j : ZMod q, (∑ k : {k : ZMod q // k ≠ 0}, v k * rootOfUnityPow q (-(k.1 * j))) ^ 2 +
        ∑ j : ZMod q, (m j : ℂ) *
          ∑ k : {k : ZMod q // k ≠ 0}, v k * rootOfUnityPow q (-(k.1 * j))) := (rfl)

lemma mvHermiteLimitGenFunConj_ofReal (q : ℕ) [NeZero q]
    (m : ZMod q → ℝ) (v : {k : ZMod q // k ≠ 0} → ℝ) :
    mvHermiteLimitGenFunConj q m (fun k ↦ (v k : ℂ)) =
      star (mvHermiteLimitGenFun q m (fun k ↦ (v k : ℂ))) := by
  rw [mvHermiteLimitGenFunConj_def, mvHermiteLimitGenFun_def]
  change _ = starRingEnd ℂ _; rw [← Complex.exp_conj]; congr 1
  simp only [map_add, map_mul, map_div₀, map_neg, map_one, map_ofNat, map_natCast, map_sum,
    map_pow, Complex.conj_ofReal]
  congr 1
  · exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ congrArg (· ^ 2)
      (Finset.sum_congr rfl fun k _ ↦ by rw [rootOfUnityPow_neg]; rfl))
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg _
      (Finset.sum_congr rfl fun k _ ↦ by rw [rootOfUnityPow_neg]; rfl)

theorem hasSum_mvHermiteLimitGenFunConj (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (v : {k : ZMod q // k ≠ 0} → ℝ) :
    HasSum (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
        star (mvHermiteLimit q l m) * ∏ k : {k : ZMod q // k ≠ 0}, (v k : ℂ) ^ (l k))
      (mvHermiteLimitGenFunConj q m (fun k ↦ (v k : ℂ))) := by
  rw [mvHermiteLimitGenFunConj_ofReal]
  refine ((hasSum_mvHermiteLimitGenFun q m (fun k ↦ (v k : ℂ))).map
    (starRingEnd ℂ) continuous_star).congr_fun fun l ↦ ?_
  change _ = starRingEnd ℂ _
  simp only [map_mul, map_prod, map_pow, Complex.conj_ofReal]; rfl

private lemma sum_mul_multinomialLimitCov (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ a : ZMod q, ∑ b : ZMod q, f a * f b * (multinomialLimitCov q a b : ℂ) =
      (1 / (q : ℂ)) * ∑ j : ZMod q, f j ^ 2 - (1 / (q : ℂ) ^ 2) * (∑ j : ZMod q, f j) ^ 2 := by
  simp only [multinomialLimitCov_apply, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_zero, Complex.ofReal_natCast, Complex.ofReal_sub,
    apply_ite Complex.ofReal]
  have hrow (a : ZMod q) : ∑ b : ZMod q, f a * f b *
      (1 / (q : ℂ) * ((if a = b then (1 : ℂ) else 0) - 1 / (q : ℂ))) =
      (1 / (q : ℂ)) * f a ^ 2 - (1 / (q : ℂ) ^ 2) * (f a * ∑ b : ZMod q, f b) := by
    simp_rw [show ∀ b,
        f a * f b * (1 / (q : ℂ) * ((if a = b then (1 : ℂ) else 0) - 1 / (q : ℂ))) =
        (if a = b then (1 / (q : ℂ)) * (f a * f b) else 0) - (1 / (q : ℂ) ^ 2) * (f a * f b)
      from fun b ↦ by split_ifs <;> ring, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sq]
  simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]

theorem integral_mvHermiteLimitGenFun_mul (q : ℕ) [NeZero q]
    (w v : {k : ZMod q // k ≠ 0} → ℂ) :
    ∫ x : EuclideanSpace ℝ (ZMod q),
        mvHermiteLimitGenFun q x w * mvHermiteLimitGenFunConj q x v
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      Complex.exp (∑ k : {k : ZMod q // k ≠ 0}, w k * v k) := by
  let L : ZMod q → ℂ := fun j ↦ ∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j)
  let L' : ZMod q → ℂ := fun j ↦
    ∑ k : {k : ZMod q // k ≠ 0}, v k * rootOfUnityPow q (-(k.1 * j))
  have hL_sum : ∑ j : ZMod q, L j = 0 := by
    simpa [L] using sum_zmod_linear_eq_zero w 1 (Or.inl rfl)
  have hL'_sum : ∑ j : ZMod q, L' j = 0 := by
    simpa [L', neg_mul] using sum_zmod_linear_eq_zero v (-1) (Or.inr rfl)
  have hcross : ∑ j : ZMod q, L j * L' j = (q : ℂ) * ∑ k : {k : ZMod q // k ≠ 0}, w k * v k := by
    have h1 (j : ZMod q) : L j * L' j = ∑ k, ∑ k',
        (w k * v k') * rootOfUnityPow q ((k.1 - k'.1) * j) := by
      dsimp only [L, L']; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [show (k.1 - k'.1) * j = k.1 * j + -(k'.1 * j) by ring, rootOfUnityPow_add]; ring
    simp_rw [h1]; rw [Finset.sum_comm]
    have h2 (k : {k : ZMod q // k ≠ 0}) : (∑ j : ZMod q, ∑ k' : {k : ZMod q // k ≠ 0},
        (w k * v k') * rootOfUnityPow q ((k.1 - k'.1) * j)) = (q : ℂ) * (w k * v k) := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, sum_rootOfUnityPow_mul_eq_ite]
      rw [Finset.sum_eq_single k (fun k' _ hne ↦ by
        simp [ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext (sub_eq_zero.mp h).symm) hne])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp only [sub_self, ↓reduceIte]; ring
    simp_rw [h2, Finset.mul_sum]
  have hfun : (fun x : EuclideanSpace ℝ (ZMod q) ↦
      mvHermiteLimitGenFun q x w * mvHermiteLimitGenFunConj q x v) =
      fun x : EuclideanSpace ℝ (ZMod q) ↦
        Complex.exp (-(1 / (2 * (q : ℂ))) * (∑ j : ZMod q, L j ^ 2 + ∑ j : ZMod q, L' j ^ 2)) *
          Complex.exp (∑ j : ZMod q, (L j + L' j) * (x j : ℂ)) := by
    ext x; rw [mvHermiteLimitGenFun_def, mvHermiteLimitGenFunConj_def, ← Complex.exp_add,
      ← Complex.exp_add]; congr 1
    change -(1 / (2 * (q : ℂ))) * ∑ j : ZMod q, L j ^ 2 + ∑ j : ZMod q, (x j : ℂ) * L j +
        (-(1 / (2 * (q : ℂ))) * ∑ j : ZMod q, L' j ^ 2 + ∑ j : ZMod q, (x j : ℂ) * L' j) = _
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun j _ ↦ mul_comm (x j : ℂ) (L j)),
      Finset.sum_congr rfl (fun j _ ↦ mul_comm (x j : ℂ) (L' j))]; ring
  rw [hfun, integral_const_mul,
    integral_cexp_linear_multivariateGaussian (posSemidef_multinomialLimitCov q)
      (fun j ↦ L j + L' j), ← Complex.exp_add]; congr 1
  rw [sum_mul_multinomialLimitCov q (fun j ↦ L j + L' j), Finset.sum_add_distrib, hL_sum, hL'_sum,
    add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hsq : ∑ j : ZMod q, (L j + L' j) ^ 2 =
      ∑ j : ZMod q, L j ^ 2 + 2 * ∑ j : ZMod q, L j * L' j + ∑ j : ZMod q, L' j ^ 2 := by
    simp_rw [add_sq, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsq, hcross]; field_simp [hq0]; ring

lemma continuous_mvHermiteLimit (q : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    Continuous (fun x : EuclideanSpace ℝ (ZMod q) ↦ mvHermiteLimit q l x) := by
  simp_rw [mvHermiteLimit_def, hermiteChebyshev_def]; fun_prop

private lemma mvHermiteLimit_norm_le_tsum_dual (q : ℕ) [NeZero q] (m : ZMod q → ℝ)
    (hm_summ : Summable fun p ↦ ‖hermiteDualTerm q m (fun _ ↦ 1) p‖)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ‖mvHermiteLimit q l m‖ ≤ ∑' a : ZMod q → ℕ, ‖hermiteDualTerm q m (fun _ ↦ 1) (a, l)‖ := by
  have hts := (hasSum_hermiteDualTerm_l q m (fun _ ↦ 1) l).tsum_eq
  simp only [one_pow, Finset.prod_const_one, mul_one] at hts
  rw [← hts]
  exact norm_tsum_le_tsum_norm (hm_summ.prod_symm.prod_factor l)

private lemma sum_norm_mvHermiteLimit_le_prod_real (q : ℕ) [NeZero q] (m : ZMod q → ℝ) :
    Summable (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦ ‖mvHermiteLimit q l m‖) ∧
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l m‖ ≤
        ∏ j : ZMod q, Real.exp (|m j| * (q : ℝ) + (q : ℝ) ^ 2 / (2 * (q : ℝ))) := by
  have hF₀ := summable_hermiteDualTerm q m (fun _ ↦ 1) zero_le_one
    fun _ ↦ by simp only [one_pow, Finset.prod_const_one, norm_one, le_refl]
  have hQ_le (l : {k : ZMod q // k ≠ 0} → ℕ) :
      ‖mvHermiteLimit q l m‖ ≤ ∑' a : ZMod q → ℕ, ‖hermiteDualTerm q m (fun _ ↦ 1) (a, l)‖ :=
    mvHermiteLimit_norm_le_tsum_dual q m hF₀.1 l
  have hsumm_l : Summable fun l : {k : ZMod q // k ≠ 0} → ℕ ↦ ‖mvHermiteLimit q l m‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hQ_le hF₀.1.prod_symm.prod
  refine ⟨hsumm_l, ?_⟩
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hhb := hasSum_hermite_prod_bound q m hq0
  have h1 : ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l m‖ ≤
      ∑' a, ∑' l, ‖hermiteDualTerm q m (fun _ ↦ 1) (a, l)‖ :=
    (hsumm_l.tsum_le_tsum hQ_le hF₀.1.prod_symm.prod).trans_eq
      (Summable.tsum_comm (f := fun a l ↦ ‖hermiteDualTerm q m (fun _ ↦ 1) (a, l)‖) hF₀.1)
  have h2 : ∑' a, ∑' l, ‖hermiteDualTerm q m (fun _ ↦ 1) (a, l)‖ ≤
      ∏ j : ZMod q, ∑' n : ℕ, |hermiteChebyshev q n (m j)| * (q : ℝ) ^ n / (n.factorial : ℝ) :=
    (Summable.tsum_le_tsum (fun a ↦ by simpa only [mul_one] using hF₀.2 a)
      hF₀.1.prod hhb.summable).trans_eq hhb.tsum_eq
  have h3 : (∏ j : ZMod q, ∑' n : ℕ, |hermiteChebyshev q n (m j)| * (q : ℝ) ^ n /
        (n.factorial : ℝ)) ≤
      ∏ j : ZMod q, Real.exp (|m j| * (q : ℝ) + (q : ℝ) ^ 2 / (2 * (q : ℝ))) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity)
      fun j _ ↦ (summable_norm_hermiteChebyshev (q := q) (m j) hq0).2
  exact h1.trans (h2.trans h3)

private lemma sum_norm_mvHermiteLimit_le_prod (q : ℕ) [NeZero q]
    (x : EuclideanSpace ℝ (ZMod q)) :
    Summable (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦ ‖mvHermiteLimit q l x‖) ∧
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖ ≤
        ∏ j : ZMod q, Real.exp (|x j| * (q : ℝ) + (q : ℝ) ^ 2 / (2 * (q : ℝ))) :=
  sum_norm_mvHermiteLimit_le_prod_real q x

private lemma sum_norm_mvHermiteLimit_le (q : ℕ) [NeZero q]
    (x : EuclideanSpace ℝ (ZMod q)) :
    Summable (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦ ‖mvHermiteLimit q l x‖) ∧
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖ ≤
        Real.exp ((q : ℝ) ^ 2 / 2) * ∑ ε : ZMod q → Bool,
          Real.exp (∑ j : ZMod q, (if ε j then (q : ℝ) else -(q : ℝ)) * x j) := by
  have hprod := sum_norm_mvHermiteLimit_le_prod q x
  refine ⟨hprod.1, ?_⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  calc ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖
      ≤ ∏ j : ZMod q, Real.exp (|x j| * (q : ℝ) + (q : ℝ) ^ 2 / (2 * (q : ℝ))) := hprod.2
    _ ≤ ∏ j : ZMod q, Real.exp ((q : ℝ) / 2) *
          ∑ b : Bool, Real.exp ((if b then (q : ℝ) else -(q : ℝ)) * x j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun j _ ↦ by
          have habs : Real.exp (|x j| * (q : ℝ)) ≤
              Real.exp ((q : ℝ) * x j) + Real.exp (-(q : ℝ) * x j) := by
            rcases abs_cases (x j) with ⟨h, _⟩ | ⟨h, _⟩
            · rw [h, mul_comm]; exact le_add_of_nonneg_right (Real.exp_pos _).le
            · rw [h, show -x j * (q : ℝ) = -(q : ℝ) * x j by ring]
              exact le_add_of_nonneg_left (Real.exp_pos _).le
          have hexp_eq : Real.exp (|x j| * (q : ℝ) + (q : ℝ) ^ 2 / (2 * (q : ℝ))) =
              Real.exp ((q : ℝ) / 2) * Real.exp (|x j| * (q : ℝ)) := by
            rw [← Real.exp_add]; congr 1; field_simp [hq_ne]; ring
          rw [hexp_eq, Fintype.sum_bool]; gcongr; simpa [add_comm] using habs
    _ = Real.exp ((q : ℝ) ^ 2 / 2) *
          ∑ ε : ZMod q → Bool,
            Real.exp (∑ j : ZMod q, (if ε j then (q : ℝ) else -(q : ℝ)) * x j) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card,
          ← Real.exp_nsmul, nsmul_eq_mul, Fintype.prod_sum,
          show (q : ℝ) * ((q : ℝ) / 2) = (q : ℝ) ^ 2 / 2 by ring]
        simp_rw [← Real.exp_sum]

lemma integrable_sum_norm_mvHermiteLimit_sq (q : ℕ) [NeZero q] :
    Integrable (fun x : EuclideanSpace ℝ (ZMod q) ↦ ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
        ‖mvHermiteLimit q l x‖)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) ∧
    Integrable (fun x : EuclideanSpace ℝ (ZMod q) ↦
        (∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖) ^ 2)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
  let P := ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)
  have hmeas_sum : Measurable (fun x : EuclideanSpace ℝ (ZMod q) ↦
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖) :=
    measurable_of_tendsto_metrizable' (atTop : Filter (Finset ({k : ZMod q // k ≠ 0} → ℕ)))
      (fun s ↦ Finset.measurable_sum s fun l _ ↦ (continuous_mvHermiteLimit q l).norm.measurable)
      (tendsto_pi_nhds.mpr fun x ↦ (sum_norm_mvHermiteLimit_le q x).1.hasSum)
  let B : EuclideanSpace ℝ (ZMod q) → ℝ := fun x ↦
    Real.exp ((q : ℝ) ^ 2 / 2) * ∑ ε : ZMod q → Bool,
      Real.exp (∑ j : ZMod q, (if ε j then (q : ℝ) else -(q : ℝ)) * x j)
  have hB_int : Integrable B P :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun _ _ ↦
      integrable_rexp_linear_multivariateGaussian (multinomialLimitCov q) _).const_mul _
  have hB2_int : Integrable (fun x ↦ B x * B x) P := by
    have heq : (fun x : EuclideanSpace ℝ (ZMod q) ↦ B x * B x) =
        fun x ↦ Real.exp ((q : ℝ) ^ 2) * ∑ ε : ZMod q → Bool, ∑ ε' : ZMod q → Bool,
          Real.exp (∑ j : ZMod q, ((if ε j then (q : ℝ) else -(q : ℝ)) +
            (if ε' j then (q : ℝ) else -(q : ℝ))) * x j) := by
      ext x; dsimp only [B]
      rw [mul_mul_mul_comm, ← Real.exp_add, show (q : ℝ) ^ 2 / 2 + (q : ℝ) ^ 2 / 2 = (q : ℝ) ^ 2
        by ring, Finset.sum_mul]
      refine congrArg _ (Finset.sum_congr rfl fun ε _ ↦ ?_); rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun ε' _ ↦ by
        rw [← Real.exp_add, ← Finset.sum_add_distrib]
        exact congrArg Real.exp (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [heq]
    exact (MeasureTheory.integrable_finsetSum Finset.univ fun _ _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun _ _ ↦
        integrable_rexp_linear_multivariateGaussian (multinomialLimitCov q) _).const_mul _
  refine ⟨hB_int.mono' hmeas_sum.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_),
    hB2_int.mono' (hmeas_sum.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
  · rw [Real.norm_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
    exact (sum_norm_mvHermiteLimit_le q x).2
  · rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_self_le_mul_self (tsum_nonneg fun _ ↦ norm_nonneg _)
      (sum_norm_mvHermiteLimit_le q x).2

private lemma hasSum_cexp (z : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n / (n.factorial : ℂ)) (Complex.exp z) := by
  rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp z

private lemma summable_norm_cexp (z : ℂ) :
    Summable fun n : ℕ ↦ ‖z ^ n / (n.factorial : ℂ)‖ :=
  (Real.summable_pow_div_factorial ‖z‖).congr fun n ↦ by
    rw [norm_div, norm_pow, Complex.norm_natCast]

private lemma norm_mvHermiteLimitGenFun_le (q : ℕ) [NeZero q]
    (x : EuclideanSpace ℝ (ZMod q)) (w : {k : ZMod q // k ≠ 0} → ℝ)
    (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1) :
    ‖mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))‖ ≤
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖ := by
  have h1n : Summable fun l ↦ ‖mvHermiteLimit q l x * ∏ k, (w k : ℂ) ^ (l k)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (prod_ofReal_pow_norm_le_one hw l))
      (sum_norm_mvHermiteLimit_le q x).1
  rw [← (hasSum_mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))).tsum_eq]
  exact (norm_tsum_le_tsum_norm h1n).trans (Summable.tsum_le_tsum (fun l ↦ by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (prod_ofReal_pow_norm_le_one hw l))
    h1n (sum_norm_mvHermiteLimit_le q x).1)

private lemma hasSum_integral_mul_mvHermiteLimit {q : ℕ} [NeZero q]
    (f : EuclideanSpace ℝ (ZMod q) → ℂ)
    (hf_meas : AEStronglyMeasurable f
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)))
    (hf_bd : Integrable (fun x : EuclideanSpace ℝ (ZMod q) ↦
      ‖f x‖ * ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)))
    (w : {k : ZMod q // k ≠ 0} → ℝ) (hw : ∀ k, 0 ≤ w k ∧ w k ≤ 1) :
    Summable (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
        ‖∫ x : EuclideanSpace ℝ (ZMod q), f x * mvHermiteLimit q l x
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))‖) ∧
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
        (∫ x : EuclideanSpace ℝ (ZMod q), f x * mvHermiteLimit q l x
            ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) *
          (∏ k : {k : ZMod q // k ≠ 0}, (w k : ℂ) ^ (l k)) =
        ∫ x : EuclideanSpace ℝ (ZMod q),
          f x * mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
  let P := ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)
  let bound : ({k : ZMod q // k ≠ 0} → ℕ) → EuclideanSpace ℝ (ZMod q) → ℝ :=
    fun l x ↦ ‖f x‖ * ‖mvHermiteLimit q l x‖
  have hbd_int : Integrable (fun x ↦ ∑' l, bound l x) P := by
    simpa only [bound, tsum_mul_left] using hf_bd
  have hbd_summ := (hasSum_integral_of_dominated_convergence (F := bound) bound
    (fun l ↦ hf_meas.norm.mul (continuous_mvHermiteLimit q l).norm.aestronglyMeasurable)
    (fun l ↦ ae_of_all _ fun x ↦ (Real.norm_of_nonneg (by positivity)).le)
    (ae_of_all _ fun x ↦ (sum_norm_mvHermiteLimit_le q x).1.mul_left _)
    hbd_int (ae_of_all _ fun x ↦ ((sum_norm_mvHermiteLimit_le q x).1.mul_left _).hasSum)).summable
  have hA_summ : Summable fun l ↦ ‖∫ x, f x * mvHermiteLimit q l x ∂P‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x ↦
        norm_mul _ _))) hbd_summ
  let F : ({k : ZMod q // k ≠ 0} → ℕ) → EuclideanSpace ℝ (ZMod q) → ℂ :=
    fun l x ↦ f x * mvHermiteLimit q l x * ∏ k, (w k : ℂ) ^ (l k)
  have hLHS := hasSum_integral_of_dominated_convergence (F := F) bound
    (fun l ↦ (hf_meas.mul (continuous_mvHermiteLimit q l).aestronglyMeasurable).mul_const _)
    (fun l ↦ ae_of_all _ fun x ↦ by
      dsimp only [F, bound]; rw [norm_mul, norm_mul]
      exact mul_le_of_le_one_right (by positivity) (prod_ofReal_pow_norm_le_one hw l))
    (ae_of_all _ fun x ↦ (sum_norm_mvHermiteLimit_le q x).1.mul_left _) hbd_int
    (ae_of_all _ fun x ↦ ((hasSum_mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))).mul_left
      (f x)).congr_fun fun l ↦ by dsimp only [F]; ring)
  exact ⟨hA_summ, by simpa only [F, integral_mul_const] using hLHS.tsum_eq⟩

private lemma integrable_sum_norm_mul_mvHermiteLimit (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (ZMod q) ↦
        (∑' l₁ : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l₁ x‖) *
          ‖mvHermiteLimit q l x‖)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
  refine (integrable_sum_norm_mvHermiteLimit_sq q).2.mono'
    ((integrable_sum_norm_mvHermiteLimit_sq q).1.aestronglyMeasurable.mul
      (continuous_mvHermiteLimit q l).norm.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  have hnn : 0 ≤ ∑' l₁ : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l₁ x‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg hnn (norm_nonneg _)), sq]
  exact mul_le_mul_of_nonneg_left
    ((sum_norm_mvHermiteLimit_le q x).1.le_tsum l fun _ _ ↦ norm_nonneg _) hnn

private lemma integral_mvHermiteLimitGenFun_mul_star_eq (q : ℕ) [NeZero q]
    (w : {k : ZMod q // k ≠ 0} → ℝ) (hw : ∀ k, 0 < w k ∧ w k ≤ 1)
    (l' : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ x : EuclideanSpace ℝ (ZMod q),
        mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ)) * star (mvHermiteLimit q l' x)
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      (∏ k : {k : ZMod q // k ≠ 0}, ((l' k).factorial : ℂ))⁻¹ *
        ∏ k : {k : ZMod q // k ≠ 0}, (w k : ℂ) ^ (l' k) := by
  let G : EuclideanSpace ℝ (ZMod q) → ℂ := fun x ↦ mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))
  have hG_cont : Continuous G := by simp only [G, mvHermiteLimitGenFun_def]; fun_prop
  have hG_bd : Integrable (fun x ↦ ‖star (G x)‖ *
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
    have hmeas : AEStronglyMeasurable (fun x ↦ ‖star (G x)‖ *
        ∑' l : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l x‖)
        (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) :=
      hG_cont.star.norm.aestronglyMeasurable.mul
        (integrable_sum_norm_mvHermiteLimit_sq q).1.aestronglyMeasurable
    refine (integrable_sum_norm_mvHermiteLimit_sq q).2.mono' hmeas (ae_of_all _ fun x ↦ ?_)
    have hle := norm_mvHermiteLimitGenFun_le q x w fun k ↦ ⟨(hw k).1.le, (hw k).2⟩
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (tsum_nonneg fun _ ↦ norm_nonneg _)),
      norm_star, sq]
    exact mul_le_mul_of_nonneg_right hle (tsum_nonneg fun _ ↦ norm_nonneg _)
  let A : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l ↦
    ∫ x, G x * star (mvHermiteLimit q l x)
      ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
  let B : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l ↦
    (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))⁻¹ *
      ∏ k : {k : ZMod q // k ≠ 0}, (w k : ℂ) ^ (l k)
  have hA_conj (l : {k : ZMod q // k ≠ 0} → ℕ) :
      star (∫ x, star (G x) * mvHermiteLimit q l x
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) = A l := by
    change starRingEnd ℂ _ = _
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [A]
    rw [← Complex.star_def, star_mul, star_star, mul_comm]
  have hA_summ : Summable fun l ↦ ‖A l‖ :=
    (hasSum_integral_mul_mvHermiteLimit (fun x ↦ star (G x))
      hG_cont.star.aestronglyMeasurable hG_bd (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).1.congr
      fun l ↦ by rw [← hA_conj l, norm_star]
  have hB_summ : Summable fun l ↦ ‖B l‖ :=
    (hasSum_pi_prod_of_hasSum (fun k n ↦ (w k : ℂ) ^ n / (n.factorial : ℂ))
      (fun k ↦ Complex.exp (w k : ℂ)) (fun k ↦ hasSum_cexp _)
      (fun k ↦ summable_norm_cexp _)).2.congr fun l ↦ by
        simp only [B, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_comm]
  refine congrFun (coeff_eq_of_hasSum_eq A B hA_summ hB_summ fun v hv ↦ ?_) l'
  have hmain := (hasSum_integral_mul_mvHermiteLimit (fun x ↦ star (G x))
    hG_cont.star.aestronglyMeasurable hG_bd v fun k ↦ ⟨(hv k).1.le, (hv k).2⟩).2
  have hconj := congrArg (starRingEnd ℂ) hmain
  rw [Complex.conj_tsum] at hconj
  have hLHS_eq : ∑' l, A l * ∏ k, (v k : ℂ) ^ (l k) =
      Complex.exp (∑ k : {k : ZMod q // k ≠ 0}, (w k : ℂ) * (v k : ℂ)) := by
    have hterm_c : (fun l ↦ A l * ∏ k, (v k : ℂ) ^ (l k)) = fun l ↦
        starRingEnd ℂ ((∫ x, star (G x) * mvHermiteLimit q l x
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) *
            ∏ k, (v k : ℂ) ^ (l k)) :=
      funext fun l ↦ by
        simp only [map_mul, map_prod, map_pow, Complex.conj_ofReal]; rw [← hA_conj l]; rfl
    have hRHS_c : starRingEnd ℂ (∫ x, star (G x) * mvHermiteLimitGenFun q x (fun k ↦ (v k : ℂ))
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) =
        ∫ x, G x * mvHermiteLimitGenFunConj q x (fun k ↦ (v k : ℂ))
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
      rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [map_mul, ← Complex.star_def, star_star, mvHermiteLimitGenFunConj_ofReal]
    rw [hterm_c, hconj, hRHS_c]
    exact integral_mvHermiteLimitGenFun_mul q (fun k ↦ (w k : ℂ)) (fun k ↦ (v k : ℂ))
  have hRHS := (hasSum_pi_prod_of_hasSum
    (fun k n ↦ ((w k : ℂ) * (v k : ℂ)) ^ n / (n.factorial : ℂ))
    (fun k ↦ Complex.exp ((w k : ℂ) * (v k : ℂ)))
    (fun k ↦ hasSum_cexp _) (fun k ↦ summable_norm_cexp _)).1
  rw [hLHS_eq, Complex.exp_sum, ← hRHS.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  simp only [B, div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]; ring

/-- **Biorthogonality (Lemma 14,
`GaussianCircle21SPARevision.tex:1436-1440`)**:
$\mathbb{E}[Q_l(\mathfrak{M}, (\theta_j); \infty)
\overline{Q_{l'}(\mathfrak{M}, (\theta_j); \infty)}] = \delta_{l, l'} / \prod_k l_k!$. -/
theorem integral_mvHermiteLimit_mul_star (q : ℕ) [NeZero q]
    (l l' : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ x : EuclideanSpace ℝ (ZMod q), mvHermiteLimit q l x * star (mvHermiteLimit q l' x)
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      if l = l' then (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))⁻¹ else 0 := by
  let A : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l₁ ↦
    ∫ x : EuclideanSpace ℝ (ZMod q), mvHermiteLimit q l₁ x * star (mvHermiteLimit q l' x)
      ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
  let B : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l₁ ↦
    if l₁ = l' then (∏ k : {k : ZMod q // k ≠ 0}, ((l₁ k).factorial : ℂ))⁻¹ else 0
  have hbd : Integrable (fun x : EuclideanSpace ℝ (ZMod q) ↦
      ‖star (mvHermiteLimit q l' x)‖ * ∑' l₁, ‖mvHermiteLimit q l₁ x‖)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
    simpa only [norm_star, mul_comm] using integrable_sum_norm_mul_mvHermiteLimit q l'
  have hstar_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (ZMod q) ↦ star (mvHermiteLimit q l' x))
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) :=
    (continuous_mvHermiteLimit q l').star.aestronglyMeasurable
  have hA_summ : Summable fun l₁ ↦ ‖A l₁‖ :=
    (hasSum_integral_mul_mvHermiteLimit (fun x ↦ star (mvHermiteLimit q l' x)) hstar_m hbd
      (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).1.congr fun l₁ ↦ by
        simp only [A, mul_comm (star (mvHermiteLimit q l' _))]
  have hB_summ : Summable fun l₁ ↦ ‖B l₁‖ :=
    summable_of_ne_finset_zero (s := {l'}) fun l₁ hl₁ ↦ by
      simp [B, show l₁ ≠ l' from by simpa using hl₁]
  refine congrFun (coeff_eq_of_hasSum_eq A B hA_summ hB_summ fun w hw ↦ ?_) l
  have hmain := (hasSum_integral_mul_mvHermiteLimit (fun x ↦ star (mvHermiteLimit q l' x))
    hstar_m hbd w fun k ↦ ⟨(hw k).1.le, (hw k).2⟩).2
  simp_rw [mul_comm (star (mvHermiteLimit q l' _))] at hmain
  rw [hmain, integral_mvHermiteLimitGenFun_mul_star_eq q w hw l',
    tsum_eq_single l' (fun l₁ hl₁ ↦ by simp [B, hl₁])]
  simp [B]

private lemma norm_cexp_I_sum_ofReal {q : ℕ} [NeZero q] (ω : ZMod q → ℝ)
    (x : EuclideanSpace ℝ (ZMod q)) :
    ‖Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ))‖ = 1 := by
  rw [show (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) =
      ((∑ j : ZMod q, ω j * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma charFun_multinomialLimitCov_eq {q : ℕ} [NeZero q] (ω : ZMod q → ℝ) :
    charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
        (WithLp.toLp 2 ω) =
      Complex.exp (-(1 / (2 * (q : ℂ))) * ∑ j : ZMod q, (ω j : ℂ) ^ 2 +
        (1 / (2 * (q : ℂ) ^ 2)) * (∑ j : ZMod q, (ω j : ℂ)) ^ 2) := by
  have hcf : charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
        (WithLp.toLp 2 ω) = ∫ x : EuclideanSpace ℝ (ZMod q),
      Complex.exp (∑ j : ZMod q, (Complex.I * (ω j : ℂ)) * (x j : ℂ))
      ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
    rw [charFun_apply]; refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg Complex.exp ?_)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcf, integral_cexp_linear_multivariateGaussian (posSemidef_multinomialLimitCov q),
    sum_mul_multinomialLimitCov]
  have hsq (j : ZMod q) : (Complex.I * (ω j : ℂ)) ^ 2 = -(ω j : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  have hsum_sq : (∑ j : ZMod q, Complex.I * (ω j : ℂ)) ^ 2 = -(∑ j : ZMod q, (ω j : ℂ)) ^ 2 := by
    rw [← Finset.mul_sum, mul_pow, Complex.I_sq, neg_one_mul]
  simp_rw [hsq, Finset.sum_neg_distrib, hsum_sq]; congr 1; ring

private lemma integral_cexp_I_mul_mvHermiteLimit_bd {q : ℕ} [NeZero q] (ω : ZMod q → ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (ZMod q) ↦
        ‖Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ))‖ *
          ∑' l' : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l' x‖)
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
  simpa only [norm_cexp_I_sum_ofReal, one_mul] using (integrable_sum_norm_mvHermiteLimit_sq q).1

private lemma integral_cexp_I_mul_mvHermiteLimit_eval (q : ℕ) [NeZero q] (ω : ZMod q → ℝ)
    (w : {k : ZMod q // k ≠ 0} → ℝ) (hw : ∀ k, 0 < w k ∧ w k ≤ 1) :
    ∑' l' : {k : ZMod q // k ≠ 0} → ℕ,
      (∫ x : EuclideanSpace ℝ (ZMod q),
          Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
            mvHermiteLimit q l' x
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) *
        ∏ k : {k : ZMod q // k ≠ 0}, (w k : ℂ) ^ (l' k) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
          (WithLp.toLp 2 ω) *
        ∏ k : {k : ZMod q // k ≠ 0},
          Complex.exp (((Complex.I / (q : ℂ)) *
            ∑ a : ZMod q, (ω a : ℂ) * rootOfUnityPow q (k.1 * a)) * (w k : ℂ)) := by
  let L : ZMod q → ℂ := fun j ↦
    ∑ k : {k : ZMod q // k ≠ 0}, (w k : ℂ) * rootOfUnityPow q (k.1 * j)
  have hL_sum : ∑ j : ZMod q, L j = 0 := by
    simpa [L] using sum_zmod_linear_eq_zero (fun k ↦ (w k : ℂ)) 1 (Or.inl rfl)
  have hint_gen : ∫ x : EuclideanSpace ℝ (ZMod q),
      Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
        mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))
      ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
          (WithLp.toLp 2 ω) *
        Complex.exp ((Complex.I / (q : ℂ)) * ∑ j : ZMod q, (ω j : ℂ) * L j) := by
    have hfun : (fun x : EuclideanSpace ℝ (ZMod q) ↦
        Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
          mvHermiteLimitGenFun q x (fun k ↦ (w k : ℂ))) =
        fun x ↦ Complex.exp (-(1 / (2 * (q : ℂ))) * ∑ j : ZMod q, L j ^ 2) *
          Complex.exp (∑ j : ZMod q, (Complex.I * (ω j : ℂ) + L j) * (x j : ℂ)) := by
      ext x; rw [mvHermiteLimitGenFun_def, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      change Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ) +
          (-(1 / (2 * (q : ℂ))) * ∑ j : ZMod q, L j ^ 2 + ∑ j : ZMod q, (x j : ℂ) * L j) = _
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun j _ ↦ mul_comm ((x j : ℂ)) (L j))]; ring
    rw [hfun, integral_const_mul,
      integral_cexp_linear_multivariateGaussian (posSemidef_multinomialLimitCov q)
        (fun j ↦ Complex.I * (ω j : ℂ) + L j), ← Complex.exp_add,
      charFun_multinomialLimitCov_eq, ← Complex.exp_add]
    congr 1; rw [sum_mul_multinomialLimitCov q (fun j ↦ Complex.I * (ω j : ℂ) + L j)]
    have hsum_I : ∑ b : ZMod q, (Complex.I * (ω b : ℂ) + L b) =
        Complex.I * ∑ b : ZMod q, (ω b : ℂ) := by
      rw [Finset.sum_add_distrib, hL_sum, add_zero, ← Finset.mul_sum]
    have hI1 (j : ZMod q) : (Complex.I * (ω j : ℂ) + L j) ^ 2 =
        -(ω j : ℂ) ^ 2 + 2 * Complex.I * (ω j : ℂ) * L j + L j ^ 2 := by
      calc _ = (Complex.I * Complex.I) * (ω j : ℂ) ^ 2 + 2 * Complex.I * (ω j : ℂ) * L j +
            L j ^ 2 := by ring
        _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
    have hI2 : (Complex.I * ∑ j : ZMod q, (ω j : ℂ)) ^ 2 = -(∑ j : ZMod q, (ω j : ℂ)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, neg_one_mul]
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    rw [hsum_I, hI2]; simp_rw [hI1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hmul2 : ∑ j : ZMod q, 2 * Complex.I * (ω j : ℂ) * L j =
        2 * Complex.I * ∑ j : ZMod q, (ω j : ℂ) * L j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul2]; field_simp [hq0]; ring
  have hcexp_m : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (ZMod q) ↦
      Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)))
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) :=
    (Continuous.comp Complex.continuous_exp (by fun_prop)).aestronglyMeasurable
  rw [(hasSum_integral_mul_mvHermiteLimit _ hcexp_m (integral_cexp_I_mul_mvHermiteLimit_bd ω) w
    fun k ↦ ⟨(hw k).1.le, (hw k).2⟩).2, hint_gen, ← Complex.exp_sum]
  refine congrArg (_ * Complex.exp ·) ?_
  dsimp only [L]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- **Corollary `transformcalc` (`GaussianCircle21SPARevision.tex:1462-1530`)**:
Fourier transform of $Q_l(\mathfrak{M}, (\theta_k); \infty)$ under the multinomial CLT law. -/
theorem integral_cexp_I_mul_mvHermiteLimit (q : ℕ) [NeZero q] (ω : ZMod q → ℝ)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ x : EuclideanSpace ℝ (ZMod q),
        Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
          mvHermiteLimit q l x
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
          (WithLp.toLp 2 ω) *
        ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ a : ZMod q, (ω a : ℂ) * rootOfUnityPow q (k.1 * a)) ^ (l k) /
            ((l k).factorial : ℂ)) := by
  let Φ : ℂ := charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
    (WithLp.toLp 2 ω)
  let A : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l' ↦
    ∫ x, Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
      mvHermiteLimit q l' x ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
  let B : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l' ↦
    Φ * ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l' k)) *
      ∏ k : {k : ZMod q // k ≠ 0},
        ((∑ a : ZMod q, (ω a : ℂ) * rootOfUnityPow q (k.1 * a)) ^ (l' k) /
          ((l' k).factorial : ℂ))
  have hcexp_m : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (ZMod q) ↦
      Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)))
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) :=
    (Continuous.comp Complex.continuous_exp (by fun_prop)).aestronglyMeasurable
  have hA_summ : Summable fun l' ↦ ‖A l'‖ :=
    (hasSum_integral_mul_mvHermiteLimit _ hcexp_m (integral_cexp_I_mul_mvHermiteLimit_bd ω)
      (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).1
  let c₀ : {k : ZMod q // k ≠ 0} → ℂ := fun k ↦
    (Complex.I / (q : ℂ)) * ∑ a : ZMod q, (ω a : ℂ) * rootOfUnityPow q (k.1 * a)
  have hB_summ : Summable fun l' ↦ ‖B l'‖ :=
    ((hasSum_pi_prod_of_hasSum (fun k n ↦ c₀ k ^ n / (n.factorial : ℂ))
      (fun k ↦ Complex.exp (c₀ k)) (fun k ↦ hasSum_cexp _)
      (fun k ↦ summable_norm_cexp _)).2.mul_left ‖Φ‖).congr fun l' ↦ by
        rw [show B l' = Φ * ∏ k, c₀ k ^ (l' k) / ((l' k).factorial : ℂ) by
          simp only [B, c₀, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib,
            Finset.prod_pow_eq_pow_sum]; ring, norm_mul]
  refine congrFun (coeff_eq_of_hasSum_eq A B hA_summ hB_summ fun w hw ↦ ?_) l
  rw [integral_cexp_I_mul_mvHermiteLimit_eval q ω w hw]
  have hp := (hasSum_pi_prod_of_hasSum (fun k n ↦ (c₀ k * (w k : ℂ)) ^ n / (n.factorial : ℂ))
    (fun k ↦ Complex.exp (c₀ k * (w k : ℂ)))
    (fun k ↦ hasSum_cexp _) (fun k ↦ summable_norm_cexp _)).1.mul_left Φ
  exact (hp.congr_fun fun l' ↦ by
    simp only [B, c₀, div_eq_mul_inv, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum]; ring).tsum_eq.symm

/-- Conjugate Fourier transform companion to `integral_cexp_I_mul_mvHermiteLimit`
(`GaussianCircle21SPARevision.tex:1668-1680`). -/
theorem integral_cexp_neg_I_mul_star_mvHermiteLimit (q : ℕ) [NeZero q] (ω : ZMod q → ℝ)
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ x : EuclideanSpace ℝ (ZMod q),
        Complex.exp (-Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
          star (mvHermiteLimit q l x)
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
          (WithLp.toLp 2 (-ω)) *
        ((-Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ a : ZMod q, (ω a : ℂ) * rootOfUnityPow q (-(k.1 * a))) ^ (l k) /
            ((l k).factorial : ℂ)) := by
  have hconj := congrArg (starRingEnd ℂ) (integral_cexp_I_mul_mvHermiteLimit q ω l)
  rw [← integral_conj] at hconj
  have hLHS : (fun x : EuclideanSpace ℝ (ZMod q) ↦
      starRingEnd ℂ (Complex.exp (Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
        mvHermiteLimit q l x)) =
      fun x : EuclideanSpace ℝ (ZMod q) ↦
        Complex.exp (-Complex.I * ∑ j : ZMod q, (ω j : ℂ) * (x j : ℂ)) *
          star (mvHermiteLimit q l x) := by
    ext x; rw [map_mul, ← Complex.exp_conj]
    exact congrArg (· * star (mvHermiteLimit q l x)) (congrArg Complex.exp (by
      simp only [map_mul, Complex.conj_I, map_sum, Complex.conj_ofReal]))
  have hchar : starRingEnd ℂ (charFun
      (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) (WithLp.toLp 2 ω)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
        (WithLp.toLp 2 (-ω)) := by
    rw [charFun_apply, charFun_apply, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only
    rw [← Complex.exp_conj]; refine congrArg Complex.exp ?_
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Pi.neg_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, map_mul, Complex.conj_I,
      map_sum, Complex.conj_ofReal, mul_neg]
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hLHS] at hconj
  simp only [map_mul, map_div₀, map_pow, map_natCast, Complex.conj_I, map_prod, map_sum,
    Complex.conj_ofReal] at hconj
  rw [hconj, hchar]
  congr 2; ext k; congr 2
  refine Finset.sum_congr rfl fun a _ ↦ congrArg _ ?_
  change star (rootOfUnityPow q (k.1 * a)) = rootOfUnityPow q (-(k.1 * a))
  rw [rootOfUnityPow_neg]

end

end Papers.arxiv_2602_19469
