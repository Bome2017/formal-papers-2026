module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prabir Burman, Xiucai Ding, Robert H.
   Shumway, "Phase transitions and approximations of mean squared error for state-space models
   with fractional differencing", arXiv:2609.06727, https://arxiv.org/abs/2609.06727. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_06727.Operators
public import Papers.arxiv_2609_06727.ToeplitzApprox

import PaperLib.Analysis.DiscreteFractional.CesaroKernel
import PaperLib.Analysis.Prestarlike.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fractional Difference Algebra, Toeplitz Symbol `s`, and Radial Parseval Bound

This module develops the semigroup, exchange-conjugation, positive-definiteness, and inverse
identities for the fractional difference matrix `Smat n d`, identifies the Toeplitz matrix
`Matrix.realToeplitzSymbol n symbolS` with the Dirichlet Poisson tridiagonal matrix
`poissonTridiag n`, and proves the radial Parseval Loewner comparison
`(Smat n γ)ᵀ * Smat n γ ≤ Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ)` and
`Smat n γ * (Smat n γ)ᵀ ≤ Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ)` for all `γ ≥ 0`,
verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_06727.Smat_zero`, `Smat_mul`, `Smat_pow_nat`, `exchangeMatrix_conj_Smat`:
  identity, semigroup, integer-power, and exchange-transpose laws for `Smat`.
- `Papers.arxiv_2609_06727.posDef_Smat_transpose_mul_self`, `posDef_Smat_mul_transpose`,
  `inv_Smat_mul_transpose`: positive definiteness and exact inverse of `Smat` Gram matrices.
- `Papers.arxiv_2609_06727.realToeplitzSymbol_symbolS`: identification
  `Matrix.realToeplitzSymbol n symbolS = poissonTridiag n`.
- `Papers.arxiv_2609_06727.Smat_transpose_mul_self_le_realToeplitzSymbol` and
  `Papers.arxiv_2609_06727.Smat_mul_transpose_le_realToeplitzSymbol`: Loewner dominance by
  `Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ)` for `γ ≥ 0` via the radial binomial power
  series and Parseval's inequality.

## Source correspondence

Corresponds to `manu.tex` (`arXiv:2609.06727v1`), Appendix B.1:
- Toeplitz and binomial series representation of `S` (`manu.tex` L1783--1803).
- Loewner comparison `Sᵀ S ≤ T_n(s^γ)` and `S Sᵀ ≤ T_n(s^γ)` supporting Lemma B.4
  (`\label{thm_aux_trace_approx}`, `manu.tex` L1978--2040).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_06727

open Complex Finset MeasureTheory Matrix
open scoped Real MatrixOrder

/-! ### 1. Algebraic, Positive-Definite, and Inverse Properties of `Smat` -/

/-- At differencing order `0`, `Smat n 0` is the `n × n` identity matrix. -/
theorem Smat_zero (n : ℕ) : Smat n 0 = 1 := by
  rw [Smat_def, neg_zero, fracMatrix_zero]

/-- Semigroup multiplication law `Smat n a * Smat n b = Smat n (a + b)`. -/
theorem Smat_mul (n : ℕ) (a b : ℝ) : Smat n a * Smat n b = Smat n (a + b) := by
  rw [Smat_def, Smat_def, Smat_def, fracMatrix_mul, neg_add]

/-- Natural power law `Smat n 1 ^ m = Smat n m`. -/
theorem Smat_pow_nat (n m : ℕ) : Smat n 1 ^ m = Smat n (m : ℝ) := by
  induction m with
  | zero => simp [Smat_zero]
  | succ k ih => rw [pow_succ, ih, Smat_mul]; push_cast; rfl

/-- Conjugation by the exchange matrix transposes `Smat n d`. -/
theorem exchangeMatrix_conj_Smat (n : ℕ) (d : ℝ) :
    Matrix.exchangeMatrix n ℝ * Smat n d * Matrix.exchangeMatrix n ℝ = (Smat n d)ᵀ := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_exchangeMatrix, Matrix.exchangeMatrix_mul]
  simp only [Matrix.submatrix_apply, id_eq]
  rw [Matrix.transpose_apply, Smat_apply, Smat_apply]
  have hle : Fin.rev j ≤ Fin.rev i ↔ i ≤ j := by
    simp only [Fin.le_def, Fin.val_rev]; have := i.isLt; have := j.isLt; omega
  have hsub : (Fin.rev i).1 - (Fin.rev j).1 = j.1 - i.1 := by
    simp only [Fin.val_rev]; have := i.isLt; have := j.isLt; omega
  by_cases h : i ≤ j
  · rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hle.mpr h)).elim,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, hsub]
  · rw [ite_eq_right_iff.mpr fun hc ↦ (h (hle.mp hc)).elim,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

private lemma Smat_mulVec_injective (n : ℕ) (d : ℝ) :
    Function.Injective (Smat n d).mulVec := fun x y h ↦ by
  have := congrArg (fracMatrix n d).mulVec h
  simpa [Matrix.mulVec_mulVec, fracMatrix_mul_Smat] using this

private lemma Smat_transpose_mulVec_injective (n : ℕ) (d : ℝ) :
    Function.Injective (Smat n d)ᵀ.mulVec := fun x y h ↦ by
  have hmul : (fracMatrix n d)ᵀ * (Smat n d)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Smat_mul_fracMatrix, Matrix.transpose_one]
  have := congrArg (fracMatrix n d)ᵀ.mulVec h
  simpa [Matrix.mulVec_mulVec, hmul] using this

/-- Positive definiteness of `(Smat n d)ᵀ * Smat n d` for every order `d : ℝ`. -/
theorem posDef_Smat_transpose_mul_self (n : ℕ) (d : ℝ) :
    ((Smat n d)ᵀ * Smat n d).PosDef := by
  have h : ((Smat n d)ᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * Smat n d).PosDef :=
    Matrix.PosDef.one.conjTranspose_mul_mul_same (Smat_mulVec_injective n d)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Positive definiteness of `Smat n d * (Smat n d)ᵀ` for every order `d : ℝ`. -/
theorem posDef_Smat_mul_transpose (n : ℕ) (d : ℝ) :
    (Smat n d * (Smat n d)ᵀ).PosDef := by
  have h : (((Smat n d)ᵀ)ᴴ * (1 : Matrix (Fin n) (Fin n) ℝ) * (Smat n d)ᵀ).PosDef :=
    Matrix.PosDef.one.conjTranspose_mul_mul_same (Smat_transpose_mulVec_injective n d)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- Exact inverse formula `(Smat n d * (Smat n d)ᵀ)⁻¹ = (fracMatrix n d)ᵀ * fracMatrix n d`. -/
theorem inv_Smat_mul_transpose (n : ℕ) (d : ℝ) :
    (Smat n d * (Smat n d)ᵀ)⁻¹ = (fracMatrix n d)ᵀ * fracMatrix n d := by
  refine Matrix.inv_eq_right_inv ?_
  calc (Smat n d * (Smat n d)ᵀ) * ((fracMatrix n d)ᵀ * fracMatrix n d)
      = Smat n d * ((Smat n d)ᵀ * (fracMatrix n d)ᵀ) * fracMatrix n d := by
        simp [Matrix.mul_assoc]
    _ = Smat n d * (fracMatrix n d * Smat n d)ᵀ * fracMatrix n d := by
        rw [← Matrix.transpose_mul]
    _ = 1 := by rw [fracMatrix_mul_Smat, Matrix.transpose_one, Matrix.mul_one,
        Smat_mul_fracMatrix]

/-! ### 2. Toeplitz Symbol `s(u)` Identification -/

/-- The Toeplitz matrix generated by `symbolS u = 2 (1 - cos u)` equals the Dirichlet
Poisson tridiagonal matrix `poissonTridiag n`. -/
theorem realToeplitzSymbol_symbolS (n : ℕ) :
    Matrix.realToeplitzSymbol n symbolS = poissonTridiag n := by
  have hs : symbolS = fun θ : ℝ ↦ 4 * Real.sin (θ / 2) ^ 2 := by
    ext θ
    rw [symbolS_def]
    have h := Real.sin_sq_eq_half_sub (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    linarith
  rw [hs]
  ext i j
  rw [Matrix.realToeplitzSymbol_four_mul_sin_sq_half, poissonTridiag_apply]
  simp only [Fin.ext_iff]

private lemma norm_exp_I_nat_mul (k : ℕ) (u : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (u : ℂ))‖ = 1 := by
  have harg : Complex.I * (k : ℂ) * (u : ℂ) = (((k : ℝ) * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_I_nat_mul (k : ℕ) (u : ℝ) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))‖ = 1 := by
  have harg : -Complex.I * (k : ℂ) * (u : ℂ) = (((-(k : ℝ)) * u : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

private lemma conj_real_mul_exp_neg_I_nat (c : ℝ) (k : ℕ) (u : ℝ) :
    starRingEnd ℂ ((c : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ))) =
      (c : ℂ) * Complex.exp (Complex.I * (k : ℂ) * (u : ℂ)) := by
  rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1; simp [mul_assoc]

private lemma continuous_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) (f : ι → ℝ → E) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun u : ℝ ↦ ∑ i ∈ s, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_sum_aux {ι E α : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {f : ι → α → E} {g : ι → E} {l : Filter α} (s : Finset ι)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ s, f i u) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    simp_rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (s : Finset ι) (f : ι → ℝ → E) {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ u in a..b, (∑ i ∈ s, f i u) = ∑ i ∈ s, ∫ u in a..b, f i u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s' hx ih =>
    have hsum_int : IntervalIntegrable (fun u ↦ ∑ i ∈ s', f i u) volume a b :=
      intervalIntegrable_finset_sum_aux s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hx]
    rw [intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s')) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def trigPolyNeg {n : ℕ} (v : Fin n → ℝ) (u : ℝ) : ℂ :=
  Matrix.trigPoly (fun j ↦ (v j : ℂ)) (-u)

private lemma trigPolyNeg_eq_sum {n : ℕ} (v : Fin n → ℝ) (u : ℝ) :
    trigPolyNeg v u = ∑ j : Fin n, (v j : ℂ) * Complex.exp (-Complex.I * (j.1 : ℂ) * (u : ℂ)) := by
  simp only [trigPolyNeg, Matrix.trigPoly_apply, Complex.ofReal_neg, mul_neg]
  exact Finset.sum_congr rfl fun j _ ↦ by ring_nf

private lemma continuous_trigPolyNeg {n : ℕ} (v : Fin n → ℝ) : Continuous (trigPolyNeg v) :=
  (Matrix.continuous_trigPoly _).comp continuous_neg

private lemma norm_trigPolyNeg_le {n : ℕ} (v : Fin n → ℝ) (u : ℝ) :
    ‖trigPolyNeg v u‖ ≤ ∑ j : Fin n, |v j| := by
  rw [trigPolyNeg_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_nat_mul, mul_one]

private lemma norm_sq_trigPolyNeg_eq {n : ℕ} (v : Fin n → ℝ) (u : ℝ) :
    ‖trigPolyNeg v u‖ ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, v i * v j * Real.cos ((((i : ℤ) - j : ℤ) : ℝ) * u) := by
  rw [trigPolyNeg, Matrix.norm_trigPoly_ofReal_neg, Matrix.norm_sq_trigPoly_ofReal]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by push_cast; rfl

/-! ### 3. Radial Parseval Inequality and Fractional-Difference Loewner Comparison -/

private lemma norm_sq_one_sub_radial_exp_cpow (γ r u : ℝ) :
    ‖((1 : ℂ) - (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ (γ : ℂ)‖ ^ 2 =
      (1 - 2 * r * Real.cos u + r ^ 2) ^ γ := by
  have hsq : ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))‖ ^ 2 =
      1 - 2 * r * Real.cos u + r ^ 2 := by
    have harg : -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
      Complex.sub_im, Complex.one_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq u]
  rw [Complex.norm_cpow_real]
  have hnn : 0 ≤ ‖(1 : ℂ) - (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))‖ := norm_nonneg _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn, mul_comm γ ((2 : ℕ) : ℝ), Real.rpow_mul hnn,
    Real.rpow_natCast, hsq]

private lemma hasSum_fracKernel_radial (γ r u : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ ↦ ((fracKernel (-γ) k * r ^ k : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)))
      (((1 : ℂ) - (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ (γ : ℂ)) := by
  set z : ℂ := (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    have harg : -Complex.I * (u : ℂ) = ((-u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [show ‖z‖ = ‖(r : ℂ)‖ * ‖Complex.exp (-Complex.I * (u : ℂ))‖ from norm_mul _ _,
      harg, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, mul_one]
    exact hr1
  have hsum := Complex.hasSum_one_sub_cpow_neg (-γ) hz_ball
  rw [Complex.ofReal_neg, neg_neg] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [fracKernel_eq_cesaroKernel, DiscreteFractional.cesaroKernel_eq_ascPochhammer]
  have hzpow : z ^ k = ((r ^ k : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) := by
    dsimp [z]; rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]; congr 2; ring
  rw [hzpow]; push_cast; ring

private lemma summable_norm_fracKernel_radial (γ r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun k : ℕ ↦ |fracKernel (-γ) k| * r ^ k := by
  have hr_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have hdom_r : Summable fun k : ℕ ↦ DiscreteFractional.cesaroKernel (|γ| + 1) k * r ^ k := by
    have hre :=
      (Complex.reCLM.hasSum (Complex.hasSum_one_sub_cpow_neg (|γ| + 1) hr_ball)).summable
    refine hre.congr fun k ↦ ?_
    rw [DiscreteFractional.cesaroKernel_eq_ascPochhammer, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
    exact Complex.ofReal_re _
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hr0 k))
    (fun k ↦ ?_) hdom_r
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0 k)
  have hfac : |(Nat.factorial k : ℝ)| = (Nat.factorial k : ℝ) :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [fracKernel_eq_cesaroKernel, DiscreteFractional.cesaroKernel_eq_prod_range,
    DiscreteFractional.cesaroKernel_eq_prod_range, abs_div, hfac]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ ?_
  have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  calc |-γ + (m : ℝ)| ≤ |-γ| + |(m : ℝ)| := abs_add_le _ _
    _ = |γ| + (m : ℝ) := by rw [abs_neg, hm_abs]
    _ ≤ |γ| + 1 + (m : ℝ) := by linarith

private lemma radial_parseval_Smat_le {n : ℕ} {γ r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (x : Fin n → ℝ) :
    (∑ t : Fin n, (∑ j : Fin n,
        (if j ≤ t then fracKernel (-γ) (t.1 - j.1) else 0) * r ^ t.1 * x j) ^ 2) ≤
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (1 - 2 * r * Real.cos u + r ^ 2) ^ γ *
          ‖trigPolyNeg (fun j ↦ x j * r ^ j.1) u‖ ^ 2 := by
  let a : ℕ → ℝ := fun k ↦ fracKernel (-γ) k * r ^ k
  let b : Fin n → ℝ := fun t ↦ ∑ j : Fin n,
    (if j ≤ t then fracKernel (-γ) (t.1 - j.1) else 0) * r ^ t.1 * x j
  have ha_sum : Summable fun k : ℕ ↦ |a k| := by
    simpa [a, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)] using
      summable_norm_fracKernel_radial γ r hr0 hr1
  let P : ℝ → ℂ := trigPolyNeg fun j ↦ x j * r ^ j.1
  let Q : ℝ → ℂ := trigPolyNeg b
  let Φ : ℝ → ℂ := fun u ↦
    ((1 : ℂ) - (r : ℂ) * Complex.exp (-Complex.I * (u : ℂ))) ^ (γ : ℂ)
  have hP_cont : Continuous P := continuous_trigPolyNeg _
  have hQ_cont : Continuous Q := continuous_trigPolyNeg _
  have hΦ_eq : ∀ u : ℝ, Φ u =
      ∑' k : ℕ, ((a k : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) :=
    fun u ↦ (hasSum_fracKernel_radial γ r u hr0 hr1).tsum_eq.symm
  have hΦ_cont : Continuous Φ := by
    have hts : Continuous fun u : ℝ ↦
        ∑' k : ℕ, ((a k : ℝ) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) := by
      refine continuous_tsum (fun k ↦ continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))) ha_sum fun k u ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_neg_I_nat_mul, mul_one]
    exact hts.congr fun u ↦ (hΦ_eq u).symm
  let MP : ℝ := ∑ j : Fin n, |x j * r ^ j.1|
  have hMP0 : 0 ≤ MP := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hMP : ∀ u : ℝ, ‖P u‖ ≤ MP := fun u ↦ norm_trigPolyNeg_le _ u
  have hcoeff : ∀ t : Fin n,
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) * (Φ u * P u)).re = b t := fun t ↦ by
    have hre : ∀ u : ℝ,
        (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) * (Φ u * P u)).re =
          ∑' k : ℕ, ((((a k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re := fun u ↦ by
      have hinner : Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) * (Φ u * P u) =
          ∑' k : ℕ, ((a k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u) := by
        rw [hΦ_eq u, ← tsum_mul_right, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
      rw [hinner]
      have hsumm : Summable fun k : ℕ ↦ ((a k : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u) := by
        refine Summable.of_norm_bounded (ha_sum.mul_right MP) fun k ↦ ?_
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          norm_exp_I_nat_mul t.1, norm_exp_neg_I_nat_mul, mul_one, one_mul]
        exact mul_le_mul_of_nonneg_left (hMP u) (abs_nonneg _)
      exact (Complex.reCLM.hasSum hsumm.hasSum).tsum_eq.symm
    simp_rw [hre]
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hswap : ∫ u in Set.Ioc (-Real.pi) Real.pi,
        (∑' k : ℕ, ((((a k : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
            Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re) =
        ∑' k : ℕ, ∫ u in Set.Ioc (-Real.pi) Real.pi,
          ((((a k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re := by
      symm
      have hcont_term : ∀ k : ℕ, Continuous fun u : ℝ ↦
          ((((a k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re := fun k ↦
        Complex.continuous_re.comp (continuous_const.mul
          (((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            (Complex.continuous_exp.comp
              (continuous_const.mul Complex.continuous_ofReal))).mul hP_cont))
      refine MeasureTheory.integral_tsum_of_summable_integral_norm
        (fun k ↦ (hcont_term k).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ?_
      refine Summable.of_nonneg_of_le
        (fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ((ha_sum.mul_right MP).mul_left (2 * Real.pi))
      calc ∫ u in Set.Ioc (-Real.pi) Real.pi,
            ‖((((a k : ℝ) : ℂ) *
              (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
                Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re‖
          ≤ ∫ _u in Set.Ioc (-Real.pi) Real.pi, |a k| * MP := by
            refine MeasureTheory.setIntegral_mono_on
              ((hcont_term k).norm.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
              (MeasureTheory.integrableOn_const (by simp)) measurableSet_Ioc fun u _ ↦ ?_
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              norm_exp_I_nat_mul t.1, norm_exp_neg_I_nat_mul, mul_one, one_mul]
            exact mul_le_mul_of_nonneg_left (hMP u) (abs_nonneg _)
        _ = 2 * Real.pi * (|a k| * MP) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul,
              Real.volume_real_Ioc_of_le (by linarith [Real.pi_pos])]; ring
    rw [hswap, ← tsum_mul_left]
    have hterm_k : ∀ k : ℕ,
        (1 / (2 * Real.pi)) * ∫ u in Set.Ioc (-Real.pi) Real.pi,
          ((((a k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re =
          ∑ j : Fin n, if k + j.1 = t.1 then a k * (x j * r ^ j.1) else 0 := fun k ↦ by
      rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
      have hexpand : ∀ u : ℝ,
          ((((a k : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) * P u))).re =
          ∑ j : Fin n, a k * (x j * r ^ j.1) *
            Real.cos ((((t.1 : ℤ) - (k : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * u) := fun u ↦ by
        dsimp [P]; rw [trigPolyNeg_eq_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmul_exp :
            ((a k : ℝ) : ℂ) * (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
              (((x j * r ^ j.1 : ℝ) : ℂ) *
                Complex.exp (-Complex.I * (j.1 : ℂ) * (u : ℂ)))) =
            ((a k * (x j * r ^ j.1) : ℝ) : ℂ) *
              Complex.exp (((((t.1 : ℤ) - (k : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * u : ℝ) *
                Complex.I) := by
          have hexp : Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
              Complex.exp (-Complex.I * (j.1 : ℂ) * (u : ℂ)) =
              Complex.exp (((((t.1 : ℤ) - (k : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * u : ℝ) *
                Complex.I) := by
            rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
          calc ((a k : ℝ) : ℂ) * (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
                  Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
                  (((x j * r ^ j.1 : ℝ) : ℂ) *
                    Complex.exp (-Complex.I * (j.1 : ℂ) * (u : ℂ))))
              = ((a k * (x j * r ^ j.1) : ℝ) : ℂ) *
                  (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) *
                    Complex.exp (-Complex.I * (k : ℂ) * (u : ℂ)) *
                    Complex.exp (-Complex.I * (j.1 : ℂ) * (u : ℂ))) := by push_cast; ring
            _ = _ := by rw [hexp]
        rw [hmul_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.exp_ofReal_mul_I_re]; ring
      simp_rw [hexpand]
      rw [intervalIntegral_finset_sum_aux Finset.univ
        (fun j u ↦ a k * (x j * r ^ j.1) *
          Real.cos ((((t.1 : ℤ) - (k : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * u))
        (fun j _ ↦ (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
      have hiff : ((t.1 : ℤ) - (k : ℤ) - (j.1 : ℤ) = 0) ↔ k + j.1 = t.1 := by omega
      have hpi : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by
        have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
        field_simp
      by_cases hkj : k + j.1 = t.1
      · rw [ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hkj)).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hkj).elim]
        calc 1 / (2 * Real.pi) * (a k * (x j * r ^ j.1) * (2 * Real.pi))
            = (1 / (2 * Real.pi) * (2 * Real.pi)) * (a k * (x j * r ^ j.1)) := by ring
          _ = a k * (x j * r ^ j.1) := by rw [hpi, one_mul]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hkj (hiff.mp h)).elim,
          ite_eq_right_iff.mpr fun h ↦ (hkj h).elim]; ring
    simp_rw [hterm_k]
    rw [tsum_eq_sum (s := Finset.range (t.1 + 1))]
    · rw [Finset.sum_comm]; dsimp [b]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjt : j ≤ t
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hjt).elim]
        have hmem : t.1 - j.1 ∈ Finset.range (t.1 + 1) := by
          simp only [Finset.mem_range]; rw [Fin.le_def] at hjt; omega
        have heq_ite : ∀ k ∈ Finset.range (t.1 + 1),
            (if k + j.1 = t.1 then a k * (x j * r ^ j.1) else 0) =
              if k = t.1 - j.1 then a (t.1 - j.1) * (x j * r ^ j.1) else 0 := fun k _ ↦ by
          have hiff : (k + j.1 = t.1) ↔ (k = t.1 - j.1) := by
            rw [Fin.le_def] at hjt; omega
          by_cases hk : k = t.1 - j.1
          · subst hk; simp [hiff]
          · simp [hk, mt hiff.mp hk]
        rw [Finset.sum_congr rfl heq_ite, Finset.sum_ite_eq',
          ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
        dsimp [a]
        have hrpow : r ^ (t.1 - j.1) * r ^ j.1 = r ^ t.1 := by
          rw [← pow_add, Nat.sub_add_cancel hjt]
        linear_combination fracKernel (-γ) (t.1 - j.1) * x j * hrpow
      · rw [ite_eq_right_iff.mpr fun h ↦ (hjt h).elim, zero_mul, zero_mul]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : k + j.1 ≠ t.1 := by rw [Fin.le_def] at hjt; omega
        simp [hne]
    · intro k hk
      simp only [Finset.mem_range, not_lt] at hk
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : k + j.1 ≠ t.1 := by omega
      simp [hne]
  have hnorm_Q : (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ‖Q u‖ ^ 2 =
      ∑ t : Fin n, b t ^ 2 := by
    simp_rw [Q, norm_sq_trigPolyNeg_eq]
    rw [intervalIntegral_finset_sum_aux Finset.univ
      (fun t u ↦ ∑ s : Fin n, b t * b s * Real.cos ((((t : ℤ) - s : ℤ) : ℝ) * u))
      (fun t _ ↦ (continuous_finset_sum_aux Finset.univ
        (fun s u ↦ b t * b s * Real.cos ((((t : ℤ) - s : ℤ) : ℝ) * u))
        fun s _ ↦ continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [intervalIntegral_finset_sum_aux Finset.univ
      (fun s u ↦ b t * b s * Real.cos ((((t : ℤ) - s : ℤ) : ℝ) * u))
      (fun s _ ↦ (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).intervalIntegrable _ _), Finset.mul_sum]
    have hpi : (1 / (2 * Real.pi)) * (2 * Real.pi) = 1 := by
      have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      field_simp
    have hterm : ∀ s : Fin n,
        (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          b t * b s * Real.cos ((((t : ℤ) - s : ℤ) : ℝ) * u) =
          if s = t then b t ^ 2 else 0 := fun s ↦ by
      rw [intervalIntegral.integral_const_mul, integral_cos_int_mul]
      by_cases hst : s = t
      · subst hst; simp only [sub_self, ite_true]
        calc 1 / (2 * Real.pi) * (b s * b s * (2 * Real.pi))
            = (1 / (2 * Real.pi) * (2 * Real.pi)) * b s ^ 2 := by ring
          _ = b s ^ 2 := by rw [hpi, one_mul]
      · have hne : ((t.1 : ℤ) - (s.1 : ℤ) : ℤ) ≠ 0 := fun h ↦ hst (Fin.ext (by omega))
        simp [hst, hne]
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hcross : (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
      (starRingEnd ℂ (Q u) * (Φ u * P u)).re = ∑ t : Fin n, b t ^ 2 := by
    have hre : ∀ u : ℝ, (starRingEnd ℂ (Q u) * (Φ u * P u)).re =
        ∑ t : Fin n, b t * (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) * (Φ u * P u)).re :=
      fun u ↦ by
        dsimp [Q]; rw [trigPolyNeg_eq_sum, map_sum, Finset.sum_mul, Complex.re_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [conj_real_mul_exp_neg_I_nat, mul_assoc, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im]
        ring
    simp_rw [hre]
    rw [intervalIntegral_finset_sum_aux Finset.univ
      (fun t u ↦ b t * (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) * (Φ u * P u)).re)
      (fun t _ ↦ (continuous_const.mul (Complex.continuous_re.comp
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
          (hΦ_cont.mul hP_cont)))).intervalIntegrable _ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [intervalIntegral.integral_const_mul,
      show 1 / (2 * Real.pi) * (b t * ∫ x in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (t.1 : ℂ) * (x : ℂ)) * (Φ x * P x)).re) =
        b t * ((1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (t.1 : ℂ) * (u : ℂ)) * (Φ u * P u)).re) by ring,
      hcoeff t, sq]
  have hnonneg : 0 ≤ (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ‖Φ u * P u - Q u‖ ^ 2 :=
    mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun _ _ ↦ sq_nonneg _)
  have hexp_diff : ∀ u : ℝ, ‖Φ u * P u - Q u‖ ^ 2 =
      ‖Φ u * P u‖ ^ 2 - 2 * (starRingEnd ℂ (Q u) * (Φ u * P u)).re + ‖Q u‖ ^ 2 := fun u ↦ by
    have hnsq : ∀ z : ℂ, (Complex.normSq z : ℝ) = (z * starRingEnd ℂ z).re := fun z ↦ by
      rw [Complex.mul_conj, Complex.ofReal_re]
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, hnsq, hnsq, hnsq, map_sub]
    have hmul : (Φ u * P u - Q u) * (starRingEnd ℂ (Φ u * P u) - starRingEnd ℂ (Q u)) =
        (Φ u * P u) * starRingEnd ℂ (Φ u * P u) -
          (Q u * starRingEnd ℂ (Φ u * P u) + starRingEnd ℂ (Q u) * (Φ u * P u)) +
          Q u * starRingEnd ℂ (Q u) := by ring
    rw [hmul, Complex.add_re, Complex.sub_re, Complex.add_re]
    have hsym : (Q u * starRingEnd ℂ (Φ u * P u)).re =
        (starRingEnd ℂ (Q u) * (Φ u * P u)).re := by
      rw [Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith
  have hint1 : IntervalIntegrable (fun u ↦ ‖Φ u * P u‖ ^ 2) volume (-Real.pi) Real.pi :=
    (((hΦ_cont.mul hP_cont).norm).pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun u ↦ 2 * (starRingEnd ℂ (Q u) * (Φ u * P u)).re)
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((Complex.continuous_conj.comp hQ_cont).mul (hΦ_cont.mul hP_cont)))).intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun u ↦ ‖Q u‖ ^ 2) volume (-Real.pi) Real.pi :=
    ((hQ_cont.norm).pow 2).intervalIntegrable _ _
  simp_rw [hexp_diff] at hnonneg
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hnonneg
  have hΦP_norm : ∀ u : ℝ, ‖Φ u * P u‖ ^ 2 = (1 - 2 * r * Real.cos u + r ^ 2) ^ γ * ‖P u‖ ^ 2 :=
    fun u ↦ by rw [norm_mul, mul_pow, norm_sq_one_sub_radial_exp_cpow]
  simp_rw [hΦP_norm] at hnonneg
  have h1 := hnonneg
  have h2 : (1 / (2 * Real.pi)) *
      ((∫ u in (-Real.pi)..Real.pi, (1 - 2 * r * Real.cos u + r ^ 2) ^ γ * ‖P u‖ ^ 2) -
        2 * (∫ u in (-Real.pi)..Real.pi, (starRingEnd ℂ (Q u) * (Φ u * P u)).re) +
        (∫ u in (-Real.pi)..Real.pi, ‖Q u‖ ^ 2)) =
      (1 / (2 * Real.pi)) *
        (∫ u in (-Real.pi)..Real.pi, (1 - 2 * r * Real.cos u + r ^ 2) ^ γ * ‖P u‖ ^ 2) -
      2 * ((1 / (2 * Real.pi)) *
        ∫ u in (-Real.pi)..Real.pi, (starRingEnd ℂ (Q u) * (Φ u * P u)).re) +
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, ‖Q u‖ ^ 2 := by ring
  rw [h2, hcross, hnorm_Q] at h1
  linarith

/-- For every `γ ≥ 0`,
`(Smat n γ)ᵀ * Smat n γ ≤ Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ)`
in the Loewner order. -/
theorem Smat_transpose_mul_self_le_realToeplitzSymbol (n : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    (Smat n γ)ᵀ * Smat n γ ≤ Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ) := by
  have hsym_T : (Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ)).IsHermitian :=
    Matrix.isHermitian_realToeplitzSymbol n _
  have hsym_S : ((Smat n γ)ᵀ * Smat n γ).IsHermitian :=
    (posDef_Smat_transpose_mul_self n γ).isHermitian
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsym_T.sub hsym_S, fun x ↦ ?_⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  have hcont_s : Continuous fun u : ℝ ↦ symbolS u ^ γ := by
    have hs_cont : Continuous symbolS := by
      rw [show symbolS = fun u ↦ 2 * (1 - Real.cos u) from funext symbolS_def]
      exact continuous_const.mul (continuous_const.sub Real.continuous_cos)
    exact hs_cont.rpow_const fun _ ↦ Or.inr hγ0
  simp only [star_trivial]
  rw [Matrix.dotProduct_mulVec_realToeplitzSymbol n (hcont_s.intervalIntegrable _ _) x]
  have hneg_eq : (2 * Real.pi)⁻¹ * ∫ u in -Real.pi..Real.pi,
      symbolS u ^ γ * ‖Matrix.trigPoly (fun j ↦ (x j : ℂ)) u‖ ^ 2 =
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        symbolS u ^ γ * ‖trigPolyNeg x u‖ ^ 2 := by
    rw [one_div]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [trigPolyNeg, Matrix.norm_trigPoly_ofReal_neg]
  rw [hneg_eq]
  have hlhs_eq : dotProduct x (((Smat n γ)ᵀ * Smat n γ) *ᵥ x) =
      ∑ t : Fin n, (∑ j : Fin n,
        (if j ≤ t then fracKernel (-γ) (t.1 - j.1) else 0) * x j) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [dotProduct, Matrix.mulVec, Smat_apply, sq]
  rw [hlhs_eq]
  let rSeq : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hr_ge : ∀ k : ℕ, 0 ≤ rSeq k := fun k ↦ by
    dsimp [rSeq]
    have : (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hr_lt : ∀ k : ℕ, rSeq k < 1 := fun k ↦ by
    dsimp [rSeq]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  have hr_tendsto : Filter.Tendsto rSeq Filter.atTop (nhds (1 : ℝ)) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [rSeq] using tendsto_const_nhds.sub hinv
  have hlhs_tendsto : Filter.Tendsto (fun k : ℕ ↦
      ∑ t : Fin n, (∑ j : Fin n,
        (if j ≤ t then fracKernel (-γ) (t.1 - j.1) else 0) * rSeq k ^ t.1 * x j) ^ 2)
      Filter.atTop (nhds (∑ t : Fin n, (∑ j : Fin n,
        (if j ≤ t then fracKernel (-γ) (t.1 - j.1) else 0) * x j) ^ 2)) := by
    refine tendsto_finset_sum_aux Finset.univ fun t _ ↦ Filter.Tendsto.pow
      (tendsto_finset_sum_aux Finset.univ fun j _ ↦ ?_) 2
    by_cases hjt : j ≤ t
    · simp only [hjt, ite_true]
      have hpow : Filter.Tendsto (fun k ↦ rSeq k ^ t.1) Filter.atTop (nhds (1 : ℝ)) := by
        simpa using hr_tendsto.pow t.1
      simpa using (tendsto_const_nhds.mul hpow).mul tendsto_const_nhds
    · simp [hjt]
  let F : ℕ → ℝ → ℝ := fun k u ↦
    (1 - 2 * rSeq k * Real.cos u + rSeq k ^ 2) ^ γ *
      ‖trigPolyNeg (fun j ↦ x j * rSeq k ^ j.1) u‖ ^ 2
  let fLim : ℝ → ℝ := fun u ↦ symbolS u ^ γ * ‖trigPolyNeg x u‖ ^ 2
  have hF_bound : ∀ k : ℕ, ∀ u : ℝ, ‖F k u‖ ≤ 4 ^ γ * (∑ j : Fin n, |x j|) ^ 2 := fun k u ↦ by
    rw [Real.norm_eq_abs]
    dsimp [F]
    have hbase0 : 0 ≤ 1 - 2 * rSeq k * Real.cos u + rSeq k ^ 2 := by
      have hcos := Real.cos_le_one u
      have hrk0 := hr_ge k
      nlinarith [sq_nonneg (1 - rSeq k)]
    have hbase4 : 1 - 2 * rSeq k * Real.cos u + rSeq k ^ 2 ≤ 4 := by
      have hcos := Real.neg_one_le_cos u
      have hrk0 := hr_ge k
      have hrk1 := (hr_lt k).le
      nlinarith
    have hnormP : ‖trigPolyNeg (fun j ↦ x j * rSeq k ^ j.1) u‖ ≤ ∑ j : Fin n, |x j| := by
      refine (norm_trigPolyNeg_le _ u).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hr_ge k) _)]
      exact (mul_le_mul_of_nonneg_left (pow_le_one₀ (hr_ge k) (hr_lt k).le)
        (abs_nonneg _)).trans_eq (mul_one _)
    have hFnn : 0 ≤ (1 - 2 * rSeq k * Real.cos u + rSeq k ^ 2) ^ γ *
        ‖trigPolyNeg (fun j ↦ x j * rSeq k ^ j.1) u‖ ^ 2 :=
      mul_nonneg (Real.rpow_nonneg hbase0 γ) (sq_nonneg _)
    rw [abs_of_nonneg hFnn]
    exact mul_le_mul (Real.rpow_le_rpow hbase0 hbase4 hγ0)
      (pow_le_pow_left₀ (norm_nonneg _) hnormP 2) (sq_nonneg _) (Real.rpow_nonneg (by norm_num) γ)
  have hF_cont : ∀ k : ℕ, Continuous (F k) := fun k ↦
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add
      continuous_const).rpow_const (fun _ ↦ Or.inr hγ0) |>.mul
      ((continuous_trigPolyNeg _).norm.pow 2)
  have hF_tendsto_pt : ∀ u : ℝ, Filter.Tendsto (fun k ↦ F k u) Filter.atTop (nhds (fLim u)) :=
    fun u ↦ by
      dsimp [F, fLim]
      simp_rw [trigPolyNeg_eq_sum]
      refine Filter.Tendsto.mul ?_ ((Filter.Tendsto.norm ?_).pow 2)
      · have hbase : Filter.Tendsto (fun k ↦ 1 - 2 * rSeq k * Real.cos u + rSeq k ^ 2)
            Filter.atTop (nhds (symbolS u)) := by
          rw [symbolS_def]
          have h1 : Filter.Tendsto (fun k ↦ 1 - 2 * rSeq k * Real.cos u + rSeq k ^ 2)
              Filter.atTop (nhds (1 - 2 * 1 * Real.cos u + 1 ^ 2)) :=
            (tendsto_const_nhds.sub
              ((tendsto_const_nhds.mul hr_tendsto).mul tendsto_const_nhds)).add
              (hr_tendsto.pow 2)
          have hlim : (1 : ℝ) - 2 * 1 * Real.cos u + 1 ^ 2 = 2 * (1 - Real.cos u) := by ring
          rw [hlim] at h1
          exact h1
        exact hbase.rpow_const (Or.inr hγ0)
      · refine tendsto_finset_sum_aux Finset.univ fun j _ ↦ ?_
        have hr_real : Filter.Tendsto (fun k : ℕ ↦ x j * rSeq k ^ j.1)
            Filter.atTop (nhds (x j)) := by
          simpa using (tendsto_const_nhds (x := x j)).mul (hr_tendsto.pow j.1)
        have hmul : Filter.Tendsto (fun k : ℕ ↦ ((x j * rSeq k ^ j.1 : ℝ) : ℂ))
            Filter.atTop (nhds (x j : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hr_real
        exact hmul.mul tendsto_const_nhds
  have hrhs_tendsto : Filter.Tendsto (fun k ↦
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, F k u)
      Filter.atTop (nhds ((1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, fLim u)) := by
    refine tendsto_const_nhds.mul ?_
    have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
    simp_rw [intervalIntegral.integral_of_le hpi_le]
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 4 ^ γ * (∑ j : Fin n, |x j|) ^ 2)
      (Filter.Eventually.of_forall fun k ↦ (hF_cont k).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun u ↦ hF_bound k u)
      (MeasureTheory.integrableOn_const (by simp))
      (Filter.Eventually.of_forall fun u ↦ hF_tendsto_pt u)
  exact le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto
    (Filter.Eventually.of_forall fun k ↦ radial_parseval_Smat_le (hr_ge k) (hr_lt k) x)

/-- For every `γ ≥ 0`,
`Smat n γ * (Smat n γ)ᵀ ≤ Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ)`
in the Loewner order. -/
theorem Smat_mul_transpose_le_realToeplitzSymbol (n : ℕ) {γ : ℝ} (hγ0 : 0 ≤ γ) :
    Smat n γ * (Smat n γ)ᵀ ≤ Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ) := by
  have h1 := Smat_transpose_mul_self_le_realToeplitzSymbol n hγ0
  have hconj_T : Matrix.exchangeMatrix n ℝ *
        Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ) * Matrix.exchangeMatrix n ℝ =
      Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ) := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.mul_exchangeMatrix, Matrix.exchangeMatrix_mul]
    simp only [Matrix.submatrix_apply, id_eq, Matrix.realToeplitzSymbol_apply]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hidx : ((Fin.rev i : Fin n) : ℝ) - ((Fin.rev j : Fin n) : ℝ) =
        -(((i : ℝ) - (j : ℝ))) := by
      simp only [Fin.val_rev]
      rw [Nat.cast_sub (by have := i.isLt; omega), Nat.cast_sub (by have := j.isLt; omega)]
      push_cast; ring
    rw [hidx, neg_mul, Real.cos_neg]
  have hconj_S : Matrix.exchangeMatrix n ℝ * ((Smat n γ)ᵀ * Smat n γ) *
        Matrix.exchangeMatrix n ℝ =
      Smat n γ * (Smat n γ)ᵀ := by
    have hT : Matrix.exchangeMatrix n ℝ * (Smat n γ)ᵀ * Matrix.exchangeMatrix n ℝ = Smat n γ := by
      rw [← exchangeMatrix_conj_Smat]
      calc Matrix.exchangeMatrix n ℝ *
              (Matrix.exchangeMatrix n ℝ * Smat n γ * Matrix.exchangeMatrix n ℝ) *
              Matrix.exchangeMatrix n ℝ
          = (Matrix.exchangeMatrix n ℝ * Matrix.exchangeMatrix n ℝ) * Smat n γ *
              (Matrix.exchangeMatrix n ℝ * Matrix.exchangeMatrix n ℝ) := by
            simp only [Matrix.mul_assoc]
        _ = Smat n γ := by
            rw [Matrix.exchangeMatrix_mul_exchangeMatrix, Matrix.one_mul, Matrix.mul_one]
    calc Matrix.exchangeMatrix n ℝ * ((Smat n γ)ᵀ * Smat n γ) * Matrix.exchangeMatrix n ℝ
        = (Matrix.exchangeMatrix n ℝ * (Smat n γ)ᵀ * Matrix.exchangeMatrix n ℝ) *
            (Matrix.exchangeMatrix n ℝ * Smat n γ * Matrix.exchangeMatrix n ℝ) := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (Matrix.exchangeMatrix n ℝ) (Matrix.exchangeMatrix n ℝ),
            Matrix.exchangeMatrix_mul_exchangeMatrix, Matrix.one_mul]
      _ = Smat n γ * (Smat n γ)ᵀ := by rw [hT, exchangeMatrix_conj_Smat]
  rw [Matrix.le_iff] at h1 ⊢
  have h2 : ((Matrix.exchangeMatrix n ℝ)ᴴ *
      (Matrix.realToeplitzSymbol n (fun u ↦ symbolS u ^ γ) - (Smat n γ)ᵀ * Smat n γ) *
      Matrix.exchangeMatrix n ℝ).PosSemidef := h1.conjTranspose_mul_mul_same _
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.exchangeMatrix_transpose,
    Matrix.mul_sub, Matrix.sub_mul, hconj_T, hconj_S] using h2

end Papers.arxiv_2609_06727

end

end
