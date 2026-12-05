module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neophytos Charalambides, Mert Pilanci,
   Alfred O. Hero, "Approximate Matrix Multiplication through Joint Leverage Score Sampling",
   arXiv:2610.29466 (v1), https://arxiv.org/abs/2610.29466. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2610_29466.RowNormSampling

import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace

/-!
# Rademacher Matrix Moment Bounds and Symmetrization for `CR-MM`

This module establishes, under standard Lean axioms, the noncommutative Rademacher
trace-exponential moment-generating function bound, even spectral-norm moment inequality, Gram
square-root operator-norm comparison, and Rademacher symmetrization inequality used to prove the
`CR-MM` Gram spectral-norm concentration theorem in Section 2.1 of
Charalambides, Pilanci, and Hero (`arXiv:2610.29466v1`).

## Main declarations

- `Papers.arxiv_2610_29466.factorial_two_mul_le`,
  `Papers.arxiv_2610_29466.pow_two_mul_div_factorial_le_cosh_sub_one`: scalar factorial and
  hyperbolic-cosine series bounds for even moments.
- `Papers.arxiv_2610_29466.rademacher_integral_exp_le_exp_half_sq`,
  `Papers.arxiv_2610_29466.boolUnifPMF`,
  `Papers.arxiv_2610_29466.rademacher_mgf_bound`,
  `Papers.arxiv_2610_29466.rademacher_even_moment_bound`: Loewner sub-Gaussian matrix exponential
  bound, uniform Boolean Rademacher PMF, trace-exponential MGF bound, and `2k`-th spectral-norm
  moment bound for symmetric Rademacher matrix series.
- `Papers.arxiv_2610_29466.opNorm_mul_diagonal_mul_transpose_le`: operator-norm domination
  `‖B * diagonal d * Bᵀ‖ ≤ ‖H * diagonal d * H‖` for `H = √(Bᵀ * B)`.
- `Papers.arxiv_2610_29466.probMeasure_cr_integral_eq_sum`,
  `Papers.arxiv_2610_29466.sum_prod_cr_weights`,
  `Papers.arxiv_2610_29466.rademacher_symmetrization_pow_le`: finite product-PMF expectation
  expansion and `2k`-th moment Rademacher symmetrization for `CR-MM` on `Aᵀ * A`.

## Source correspondence

- `latex_version.tex`, Section 2.1, supporting Rademacher matrix
  moment machinery for Theorem `\label{sp_bd_thm}` (lines 354–372).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_29466

open Finset Matrix MeasureTheory NormedSpace ProbabilityTheory Set
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder

/-- Upper bound `(2k)! ≤ ((2k + 1) / 2)^(2k)` obtained by pairing symmetric factors in `(2k)!`. -/
theorem factorial_two_mul_le (k : ℕ) :
    ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤ (((2 * k + 1 : ℕ) : ℝ) / 2) ^ (2 * k) := by
  set n : ℕ := 2 * k
  have h1 : (Nat.factorial n : ℝ) = ∏ j ∈ Finset.range n, ((j : ℝ) + 1) := by
    rw [← Finset.prod_range_add_one_eq_factorial]
    push_cast; rfl
  have h2n : n.factorial = ∏ j ∈ Finset.range n, (n - j) := by
    rw [← Finset.prod_range_add_one_eq_factorial, ← Finset.prod_range_reflect]
    exact Finset.prod_congr rfl fun j hj ↦ by have := Finset.mem_range.mp hj; omega
  have h2 : (Nat.factorial n : ℝ) = ∏ j ∈ Finset.range n, ((n : ℝ) - j) := by
    have hc := congrArg (Nat.cast (R := ℝ)) h2n
    push_cast at hc
    rw [hc]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_sub (Finset.mem_range.mp hj).le]
  have hsq : ((Nat.factorial n : ℝ)) ^ 2 ≤ ((((n + 1 : ℕ) : ℝ) / 2) ^ n) ^ 2 := by
    rw [sq]
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    rw [← Finset.prod_mul_distrib]
    have hprod : ∏ j ∈ Finset.range n, ((j : ℝ) + 1) * ((n : ℝ) - j) ≤
        ∏ _j ∈ Finset.range n, (((n + 1 : ℕ) : ℝ) / 2) ^ 2 := by
      refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) (fun j _ ↦ ?_)
      · have : (j : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hj).le
        exact mul_nonneg (by positivity) (sub_nonneg.mpr this)
      · push_cast; nlinarith [sq_nonneg ((j : ℝ) + 1 - ((n : ℝ) + 1) / 2)]
    exact hprod.trans_eq
      (by rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm 2 n, pow_mul])
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp hsq

/-- For `k ≥ 1`, the `2k`-th Taylor term `x^(2k) / (2k)!` is bounded by `cosh x - 1`. -/
theorem pow_two_mul_div_factorial_le_cosh_sub_one (x : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    x ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤ Real.cosh x - 1 := by
  have hk0 : (0 : ℕ) ≠ k := by omega
  have hsub := x.hasSum_cosh.summable.sum_le_tsum ({0, k} : Finset ℕ) (fun n _ ↦ by
    have : 0 ≤ x ^ (2 * n) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
    positivity)
  rw [← Real.cosh_eq_tsum, Finset.sum_pair hk0] at hsub
  simp only [mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hsub
  linarith

private lemma cfc_real_exp_eq_exp_local {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) : cfc Real.exp A = exp A := by
  let _ : NormedAlgebra ℝ (Matrix (Fin d) (Fin d) ℝ) := Matrix.l2OpNormedAlgebraReal
  exact CFC.real_exp_eq_normedSpace_exp hA.isSelfAdjoint

/-- Matrix hyperbolic-cosine sub-Gaussian Loewner inequality
`(1 / 2) • (exp (θ • M) + exp ((-θ) • M)) ≤ exp ((θ^2 / 2) • M^2)` for symmetric `M`. -/
theorem rademacher_integral_exp_le_exp_half_sq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (hM : M.IsSymm) (θ : ℝ) :
    (1 / 2 : ℝ) • (exp (θ • M) + exp ((-θ) • M)) ≤ exp ((θ ^ 2 / 2) • M ^ 2) := by
  have hMH : M.IsHermitian := isHermitian_iff_isSymm.mpr hM
  have hfin := M.finite_real_spectrum
  have hsm (c : ℝ) : (c • M).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, hMH.eq]
  have hsqM : ((θ ^ 2 / 2) • M ^ 2).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_pow, hMH.eq]
  have hL (c : ℝ) : exp (c • M) = cfc (fun x : ℝ ↦ Real.exp (c * x)) M := by
    rw [← cfc_real_exp_eq_exp_local (hsm c),
      ← cfc_comp_smul c Real.exp M Real.continuous_exp.continuousOn hMH.isSelfAdjoint]
    exact cfc_congr fun _ _ ↦ rfl
  have hR : exp ((θ ^ 2 / 2) • M ^ 2) = cfc (fun x : ℝ ↦ Real.exp ((θ ^ 2 / 2) * x ^ 2)) M := by
    rw [← cfc_real_exp_eq_exp_local hsqM,
      show (θ ^ 2 / 2) • M ^ 2 = cfc (fun x : ℝ ↦ (θ ^ 2 / 2) * x ^ 2) M by
        rw [cfc_const_mul _ _ M (hfin.continuousOn _), cfc_pow_id M 2 hMH.isSelfAdjoint],
      ← cfc_comp' (f := fun x : ℝ ↦ (θ ^ 2 / 2) * x ^ 2) (g := Real.exp) M
        (by fun_prop) (by fun_prop) hMH.isSelfAdjoint]
  rw [hL θ, hL (-θ), hR, ← cfc_add M _ _ (hfin.continuousOn _) (hfin.continuousOn _),
    ← cfc_const_mul (1 / 2 : ℝ) _ M (hfin.continuousOn _)]
  refine cfc_mono (fun x _ ↦ ?_) (hfin.continuousOn _) (hfin.continuousOn _)
  rw [show (1 / 2 : ℝ) * (Real.exp (θ * x) + Real.exp ((-θ) * x)) = Real.cosh (θ * x) by
    rw [Real.cosh_eq, neg_mul]; ring]
  exact (Real.cosh_le_exp_half_sq (θ * x)).trans_eq (by ring_nf)

/-- Uniform probability mass function on `Bool`, assigning mass `1 / 2` to each Rademacher sign. -/
def boolUnifPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
    rw [Fintype.sum_bool, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)])

/-- Definitional expansion of `boolUnifPMF`. -/
theorem boolUnifPMF_def :
    boolUnifPMF =
      PMF.ofFintype (fun _ : Bool ↦ (2 : ℝ≥0∞)⁻¹) (by
        rw [Fintype.sum_bool, ← two_mul,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]) := by rfl

/-- Evaluation of `boolUnifPMF` at any Boolean value `b`. -/
@[simp, grind =]
theorem boolUnifPMF_apply (b : Bool) : boolUnifPMF b = (2 : ℝ≥0∞)⁻¹ := by
  simp [boolUnifPMF]

/-- Trace-exponential moment-generating function bound for a Rademacher sum of symmetric matrices
`∑ t, sgn (σ t) • M t` with Loewner variance proxy `∑ t, (M t)^2 ≤ V`. -/
theorem rademacher_mgf_bound {r : ℕ} (M : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (hMs : ∀ t : Fin r, (M t).IsSymm) {V : Matrix (Fin r) (Fin r) ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ t : Fin r, (M t) ^ 2 ≤ V) (θ : ℝ) :
    let ν : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ boolUnifPMF.toMeasure
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    ∫ σ, (exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace ∂ν ≤
      (r : ℝ) * Real.exp ((θ ^ 2 / 2) * ‖V‖) := by
  intro ν sgn
  let Z : Fin r → (Fin r → Bool) → Matrix (Fin r) (Fin r) ℝ :=
    fun t σ ↦ (θ * sgn (σ t)) • M t
  have hZ_ind : iIndepFun Z ν :=
    (iIndepFun_pi (X := fun _ : Fin r ↦ (id : Bool → Bool)) (fun _ ↦ aemeasurable_id)).comp
      (fun t b ↦ (θ * sgn b) • M t) (fun _ ↦ measurable_of_finite _)
  have hZ_meas (t : Fin r) : AEMeasurable (Z t) ν := (measurable_of_finite (Z t)).aemeasurable
  have hZ_symm (t : Fin r) (_ : t ∈ (Finset.univ : Finset (Fin r))) :
      ∀ᵐ σ ∂ν, (Z t σ).IsSymm :=
    Filter.Eventually.of_forall fun σ ↦ (hMs t).smul (θ * sgn (σ t))
  let b : ℝ := ∑ t : Fin r, |θ| * ‖M t‖
  have hZ_bdd (t : Fin r) (_ : t ∈ (Finset.univ : Finset (Fin r))) :
      ∀ᵐ σ ∂ν, ‖Z t σ‖ ≤ b :=
    Filter.Eventually.of_forall fun σ ↦ by
      have hsgn : |sgn (σ t)| = 1 := by cases σ t <;> simp [sgn]
      rw [show ‖Z t σ‖ = |θ| * ‖M t‖ by simp [Z, norm_smul, hsgn]]
      exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (abs_nonneg θ) (norm_nonneg (M j)))
        (Finset.mem_univ t)
  have hmaster := integral_trace_exp_add_sum_le hZ_ind hZ_meas hZ_symm hZ_bdd isSymm_zero
  simp only [zero_add] at hmaster
  have hterm (t : Fin r) : cfc Real.log (∫ σ, exp (Z t σ) ∂ν) ≤ (θ ^ 2 / 2) • (M t) ^ 2 := by
    have hmp := measurePreserving_eval (fun _ : Fin r ↦ boolUnifPMF.toMeasure) t
    have hint_eq : ∫ σ, exp (Z t σ) ∂ν = (1 / 2 : ℝ) • (exp (θ • M t) + exp ((-θ) • M t)) := by
      rw [show ∫ σ, exp (Z t σ) ∂ν =
          ∫ b, exp ((θ * sgn b) • M t) ∂boolUnifPMF.toMeasure by
        rw [← hmp.map_eq]
        exact (integral_map (μ := ν) (measurable_pi_apply t).aemeasurable
          (measurable_of_finite
            (fun b : Bool ↦ exp ((θ * sgn b) • M t))).aestronglyMeasurable).symm,
        PMF.integral_eq_sum, Fintype.sum_bool]
      simp only [sgn, ↓reduceIte, mul_one, Bool.false_eq_true, mul_neg, boolUnifPMF_apply,
        ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div, ← smul_add]
    have hpd : (∫ σ, exp (Z t σ) ∂ν).PosDef :=
      posDef_integral_exp_real (hZ_meas t) (hZ_symm t (Finset.mem_univ t))
        (hZ_bdd t (Finset.mem_univ t))
    have hsq_symm : ((θ ^ 2 / 2) • (M t) ^ 2).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, star_trivial, conjTranspose_pow,
        (isHermitian_iff_isSymm.mpr (hMs t)).eq]
    rw [hint_eq] at hpd ⊢
    exact (cfc_log_le_cfc_log_of_le hpd (rademacher_integral_exp_le_exp_half_sq (M t)
      (hMs t) θ)).trans_eq hsq_symm.cfc_log_exp
  have hsum_le : ∑ t : Fin r, cfc Real.log (∫ σ, exp (Z t σ) ∂ν) ≤ (θ ^ 2 / 2) • V := by
    refine ((Finset.sum_le_sum fun t _ ↦ hterm t).trans_eq smul_sum.symm).trans ?_
    rw [Matrix.le_iff, ← smul_sub]
    exact (Matrix.le_iff.mp hV_le).smul (div_nonneg (sq_nonneg θ) (by norm_num))
  have hsum_s : (∑ t : Fin r, cfc Real.log (∫ σ, exp (Z t σ) ∂ν)).IsSymm := by
    change (∑ t : Fin r, cfc Real.log (∫ σ, exp (Z t σ) ∂ν))ᵀ = _
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun t _ ↦
      (isHermitian_iff_isSymm.mp (isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate _ _))).eq
  have hint_sub : ∫ σ, (exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace ∂ν =
      (∫ σ, (exp (∑ t : Fin r, Z t σ)).trace ∂ν) - (1 : Matrix (Fin r) (Fin r) ℝ).trace := by
    have hfn : (fun σ ↦ (exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace) =
        fun σ ↦ (exp (∑ t : Fin r, Z t σ)).trace - (1 : Matrix (Fin r) (Fin r) ℝ).trace := by
      ext σ; rw [smul_sum]; simp [Z, smul_smul, trace_sub]
    rw [hfn, integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul]
  have hexp_nn : 0 ≤ Real.exp ((θ ^ 2 / 2) * ‖V‖) - 1 := by
    have h0 : 0 ≤ (θ ^ 2 / 2) * ‖V‖ := mul_nonneg (div_nonneg (sq_nonneg θ) (by norm_num))
      (norm_nonneg V)
    linarith [Real.one_le_exp h0]
  have hid_le : V.intrinsicDim * (Real.exp ((θ ^ 2 / 2) * ‖V‖) - 1) ≤
      (r : ℝ) * Real.exp ((θ ^ 2 / 2) * ‖V‖) :=
    (mul_le_mul_of_nonneg_right (by simpa only [Fintype.card_fin] using hV.intrinsicDim_le_card)
      hexp_nn).trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r))
  calc
    ∫ σ, (exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace ∂ν
        = (∫ σ, (exp (∑ t : Fin r, Z t σ)).trace ∂ν) - (1 : Matrix (Fin r) (Fin r) ℝ).trace :=
          hint_sub
    _ ≤ (exp (∑ t : Fin r, cfc Real.log (∫ σ, exp (Z t σ) ∂ν))).trace -
          (1 : Matrix (Fin r) (Fin r) ℝ).trace := sub_le_sub_right hmaster _
    _ ≤ (exp ((θ ^ 2 / 2) • V)).trace - (1 : Matrix (Fin r) (Fin r) ℝ).trace :=
          sub_le_sub_right (trace_exp_le_of_le_real hsum_s hsum_le) _
    _ = (exp ((θ ^ 2 / 2) • V) - 1).trace := (trace_sub _ _).symm
    _ ≤ V.intrinsicDim * (Real.exp ((θ ^ 2 / 2) * ‖V‖) - 1) :=
          hV.trace_exp_smul_sub_one_le (θ ^ 2 / 2)
    _ ≤ (r : ℝ) * Real.exp ((θ ^ 2 / 2) * ‖V‖) := hid_le

/-- Even spectral-norm moment bound `E[‖∑ t, sgn (σ t) • M t‖^(2k)] ≤ (2k)! * r * e^k *
(‖V‖ / (2k))^k` for symmetric Rademacher matrix series with `∑ t, (M t)^2 ≤ V`. -/
theorem rademacher_even_moment_bound {r : ℕ} (M : Fin r → Matrix (Fin r) (Fin r) ℝ)
    (hMs : ∀ t : Fin r, (M t).IsSymm) {V : Matrix (Fin r) (Fin r) ℝ} (hV : V.PosSemidef)
    (hV_le : ∑ t : Fin r, (M t) ^ 2 ≤ V) {k : ℕ} (hk : 1 ≤ k) :
    let ν : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ boolUnifPMF.toMeasure
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    ∫ σ, ‖∑ t : Fin r, sgn (σ t) • M t‖ ^ (2 * k) ∂ν ≤
      ((Nat.factorial (2 * k) : ℕ) : ℝ) * (r : ℝ) * Real.exp (k : ℝ) *
        ((‖V‖ / (2 * (k : ℝ))) ^ k) := by
  intro ν sgn
  by_cases hV0 : ‖V‖ = 0
  · have hVzero : V = 0 := norm_eq_zero.mp hV0
    have hM0 (t : Fin r) : M t = 0 := by
      have h1 : (M t) ^ 2 ≤ ∑ j : Fin r, (M j) ^ 2 := by
        rw [Matrix.le_iff]
        have hsub : (∑ j : Fin r, (M j) ^ 2) - (M t) ^ 2 =
            ∑ j ∈ Finset.univ.erase t, (M j) ^ 2 := by
          rw [← Finset.add_sum_erase Finset.univ (fun j : Fin r ↦ (M j) ^ 2) (Finset.mem_univ t)]
          abel
        rw [hsub]
        refine posSemidef_sum (Finset.univ.erase t) fun j _ ↦ ?_
        have hj_eq : M j ^ 2 = (M j)ᴴ * M j := by
          rw [sq, conjTranspose_eq_transpose_of_trivial, (hMs j).eq]
        rw [hj_eq]
        exact posSemidef_conjTranspose_mul_self (M j)
      have hsq_nn : 0 ≤ (M t) ^ 2 := by
        rw [Matrix.le_iff, sub_zero,
          show M t ^ 2 = (M t)ᴴ * M t by
            rw [sq, conjTranspose_eq_transpose_of_trivial, (hMs t).eq]]
        exact posSemidef_conjTranspose_mul_self (M t)
      have hsq0 : (M t) ^ 2 = 0 := le_antisymm (h1.trans (hVzero ▸ hV_le)) hsq_nn
      have hnorm_sq : ‖M t‖ ^ 2 = 0 := by
        rw [sq, ← l2_opNorm_conjTranspose_mul_self (M t), conjTranspose_eq_transpose_of_trivial,
          (hMs t).eq, ← sq, hsq0, norm_zero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    have hsum0 : (fun σ : Fin r → Bool ↦ ‖∑ t : Fin r, sgn (σ t) • M t‖ ^ (2 * k)) =
        fun _ ↦ 0 := by ext σ; simp [hM0, zero_pow (by omega : 2 * k ≠ 0)]
    rw [hsum0, integral_zero, hV0, zero_div, zero_pow (by omega : k ≠ 0), mul_zero]
  · have hV_pos : 0 < ‖V‖ := lt_of_le_of_ne (norm_nonneg V) (Ne.symm hV0)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    let θ : ℝ := Real.sqrt (2 * (k : ℝ) / ‖V‖)
    have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
    have hθ_sq : θ ^ 2 / 2 * ‖V‖ = (k : ℝ) := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hV_pos.ne']
    have hsym_pt (S : Matrix (Fin r) (Fin r) ℝ) (hS : S.IsSymm) :
        (θ * ‖S‖) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
          ((exp (θ • S) - 1).trace + (exp ((-θ) • S) - 1).trace) / 2 := by
      by_cases hr0 : r = 0
      · subst hr0; simp [Subsingleton.elim S 0, zero_pow (by omega : 2 * k ≠ 0)]
      · have _ : Nonempty (Fin r) := ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
        have hSH := isHermitian_iff_isSymm.mpr hS
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
          (fun i : Fin r ↦ |hSH.eigenvalues i|)
        have hnorm_i0 : ‖S‖ = |hSH.eigenvalues i₀| := by
          rw [hSH.l2_opNorm_eq_norm_eigenvalues]
          refine le_antisymm ?_
            (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm hSH.eigenvalues i₀)
          rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]
          intro i
          rw [Real.norm_eq_abs, ← hi₀]
          exact Finset.le_sup' (fun j : Fin r ↦ |hSH.eigenvalues j|) (Finset.mem_univ i)
        have hcosh_i0 :
            (θ * ‖S‖) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
              Real.cosh (θ * hSH.eigenvalues i₀) - 1 := by
          nth_rw 1 [hnorm_i0, ← abs_of_nonneg hθ_pos.le, ← abs_mul θ (hSH.eigenvalues i₀),
            ← Real.cosh_abs]
          exact pow_two_mul_div_factorial_le_cosh_sub_one (|θ * hSH.eigenvalues i₀|) hk
        have hsum_cosh :
            Real.cosh (θ * hSH.eigenvalues i₀) - 1 ≤
              ∑ i : Fin r, (Real.cosh (θ * hSH.eigenvalues i) - 1) :=
          Finset.single_le_sum (f := fun i : Fin r ↦ Real.cosh (θ * hSH.eigenvalues i) - 1)
            (fun i _ ↦ by
              have h1c : (1 : ℝ) ≤ Real.cosh (θ * hSH.eigenvalues i) := by
                rw [Real.cosh_eq, Real.exp_neg]
                have := Real.exp_pos (θ * hSH.eigenvalues i)
                nlinarith [sq_nonneg (Real.exp (θ * hSH.eigenvalues i) - 1),
                  mul_inv_cancel₀ this.ne']
              linarith) (Finset.mem_univ i₀)
        have htr_eq :
            ((exp (θ • S) - 1).trace + (exp ((-θ) • S) - 1).trace) / 2 =
              ∑ i : Fin r, (Real.cosh (θ * hSH.eigenvalues i) - 1) := by
          have htr (c : ℝ) : (exp (c • S) - 1).trace =
              ∑ i : Fin r, (Real.exp (c * hSH.eigenvalues i) - 1) := by
            rw [trace_sub, ← cfc_real_exp_eq_exp_local (by rw [IsHermitian, conjTranspose_smul,
              star_trivial, hSH.eq]), ← cfc_comp_smul c Real.exp S
              Real.continuous_exp.continuousOn hSH.isSelfAdjoint, hSH.trace_cfc, trace_one]
            simp [Finset.sum_sub_distrib, Finset.card_univ]
          rw [htr θ, htr (-θ), ← Finset.sum_add_distrib, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.cosh_eq, neg_mul]; ring
        exact hcosh_i0.trans (hsum_cosh.trans_eq htr_eq.symm)
    have hpt (σ : Fin r → Bool) :
        (θ * ‖∑ t : Fin r, sgn (σ t) • M t‖) ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ) ≤
          ((exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace +
            (exp ((-θ) • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace) / 2 := by
      refine hsym_pt _ ?_
      change (∑ t : Fin r, sgn (σ t) • M t)ᵀ = ∑ t : Fin r, sgn (σ t) • M t
      rw [transpose_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [transpose_smul, (hMs t).eq]
    have hint_pt := integral_mono (Integrable.of_finite (μ := ν))
      (Integrable.of_finite (μ := ν)) hpt
    have hpos_mgf := rademacher_mgf_bound M hMs hV hV_le θ
    have hneg_mgf := rademacher_mgf_bound M hMs hV hV_le (-θ)
    rw [hθ_sq] at hpos_mgf
    rw [show (-θ) ^ 2 / 2 * ‖V‖ = (k : ℝ) by rw [neg_sq]; exact hθ_sq] at hneg_mgf
    have hrhs_int :
        ∫ σ, ((exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace +
            (exp ((-θ) • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace) / 2 ∂ν ≤
          (r : ℝ) * Real.exp (k : ℝ) := by
      have hfn :
          (fun σ : Fin r → Bool ↦
            ((exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace +
              (exp ((-θ) • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace) / 2) =
          fun σ ↦ (1 / 2 : ℝ) *
            ((exp (θ • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace +
              (exp ((-θ) • ∑ t : Fin r, sgn (σ t) • M t) - 1).trace) := by
        ext σ; ring
      rw [hfn, integral_const_mul,
        integral_add (Integrable.of_finite (μ := ν)) (Integrable.of_finite (μ := ν))]
      linarith
    have hlhs_int :
        ∫ σ, (θ * ‖∑ t : Fin r, sgn (σ t) • M t‖) ^ (2 * k) /
            ((Nat.factorial (2 * k) : ℕ) : ℝ) ∂ν =
          (θ ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) *
            ∫ σ, ‖∑ t : Fin r, sgn (σ t) • M t‖ ^ (2 * k) ∂ν := by
      have hfn :
          (fun σ : Fin r → Bool ↦ (θ * ‖∑ t : Fin r, sgn (σ t) • M t‖) ^ (2 * k) /
            ((Nat.factorial (2 * k) : ℕ) : ℝ)) =
          fun σ ↦ (θ ^ (2 * k) / ((Nat.factorial (2 * k) : ℕ) : ℝ)) *
            ‖∑ t : Fin r, sgn (σ t) • M t‖ ^ (2 * k) := by
        ext σ; rw [mul_pow]; ring
      rw [hfn, integral_const_mul]
    have hcombined := hlhs_int.symm.trans_le (hint_pt.trans hrhs_int)
    have hfac_pos : (0 : ℝ) < ((Nat.factorial (2 * k) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hθ_pow_eq : (θ ^ (2 * k))⁻¹ = (‖V‖ / (2 * (k : ℝ))) ^ k := by
      rw [pow_mul, show θ ^ 2 = 2 * (k : ℝ) / ‖V‖ from Real.sq_sqrt (by positivity),
        ← inv_pow, inv_div]
    have hmul := mul_le_mul_of_nonneg_left hcombined
      (inv_nonneg.mpr (div_pos (pow_pos hθ_pos (2 * k)) hfac_pos).le)
    rw [← mul_assoc, inv_mul_cancel₀ (div_pos (pow_pos hθ_pos (2 * k)) hfac_pos).ne', one_mul,
      inv_div, div_eq_mul_inv, hθ_pow_eq] at hmul
    refine hmul.trans_eq ?_
    rw [mul_assoc, mul_comm ((‖V‖ / (2 * (k : ℝ))) ^ k), ← mul_assoc, ← mul_assoc]

/-- Polar-factor operator-norm comparison: for `H = √(Bᵀ * B)`, every diagonal matrix `diagonal d`
satisfies `‖B * diagonal d * Bᵀ‖ ≤ ‖H * diagonal d * H‖`. -/
theorem opNorm_mul_diagonal_mul_transpose_le {L r : ℕ} (B : Matrix (Fin L) (Fin r) ℝ)
    (d : Fin r → ℝ) :
    let H : Matrix (Fin r) (Fin r) ℝ := CFC.sqrt (Bᵀ * B)
    ‖B * diagonal d * Bᵀ‖ ≤ ‖H * diagonal d * H‖ := by
  intro H
  let G : Matrix (Fin r) (Fin r) ℝ := Bᵀ * B
  have hG_psd : G.PosSemidef := by
    simpa [G, conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self B
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg G)
  have hH_symm : H.IsSymm := isHermitian_iff_isSymm.mp hH_psd.isHermitian
  have hH_sq : H * H = G := CFC.sqrt_mul_sqrt_self G hG_psd.nonneg
  have hnorm_eq (x : EuclideanSpace ℝ (Fin r)) :
      ‖H.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
    have hH2 := H.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) x
    have hB2 := B.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin L) (Fin L) ℝ) x
    rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, hH_symm.eq, hH_sq] at hH2
    rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial] at hB2
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id, id_eq] at hH2 hB2
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hH2.trans hB2.symm)
  let U : Matrix (Fin L) (Fin r) ℝ := B * H.pinv
  have hUH : U * H = B := by
    have hker : B * ((1 : Matrix (Fin r) (Fin r) ℝ) - H.pinv * H) = 0 := by
      ext i j
      let ej : EuclideanSpace ℝ (Fin r) := EuclideanSpace.single j 1
      let v : EuclideanSpace ℝ (Fin r) :=
        ((1 : Matrix (Fin r) (Fin r) ℝ) - H.pinv * H).toEuclideanLin ej
      have hHv : H.toEuclideanLin v = 0 := by
        apply WithLp.ofLp_injective 2
        change H *ᵥ (((1 : Matrix (Fin r) (Fin r) ℝ) - H.pinv * H) *ᵥ ej.ofLp) = 0
        rw [mulVec_mulVec, mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, mul_pinv_mul_self,
          sub_self, zero_mulVec]
      have hBv : B.toEuclideanLin v = 0 := by rw [← norm_eq_zero, ← hnorm_eq v, hHv, norm_zero]
      have hij : (B * ((1 : Matrix (Fin r) (Fin r) ℝ) - H.pinv * H)) i j =
          (B.toEuclideanLin v).ofLp i := by
        simp only [v, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, ej,
          EuclideanSpace.single, PiLp.ofLp_single]
        rw [Matrix.mulVec_mulVec, mulVec_single_one]
        rfl
      rw [hij, hBv]
      rfl
    have hsub_eq : B - U * H = B * ((1 : Matrix (Fin r) (Fin r) ℝ) - H.pinv * H) := by
      rw [Matrix.mul_sub, Matrix.mul_one,
        show U * H = B * (H.pinv * H) by simp [U, Matrix.mul_assoc]]
    exact (sub_eq_zero.mp (hsub_eq.trans hker)).symm
  have hU_norm : ‖U‖ ≤ 1 := by
    rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    have hUz_eq : ‖((toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) U) z‖ =
        ‖U.toEuclideanLin z‖ := rfl
    have hUz : ‖U.toEuclideanLin z‖ = ‖(H * H.pinv).toEuclideanLin z‖ := by
      have h1 : U.toEuclideanLin z = B.toEuclideanLin (H.pinv.toEuclideanLin z) := by
        apply WithLp.ofLp_injective 2; simp [U, mulVec_mulVec]
      have h2 : (H * H.pinv).toEuclideanLin z = H.toEuclideanLin (H.pinv.toEuclideanLin z) := by
        apply WithLp.ofLp_injective 2; simp [mulVec_mulVec]
      rw [h1, h2, hnorm_eq]
    rw [hUz_eq, hUz]
    let P : Matrix (Fin r) (Fin r) ℝ := H * H.pinv
    have hPs : P.IsSymm := isHermitian_iff_isSymm.mp (isHermitian_mul_pinv H)
    have hPid : P * P = P := by rw [← Matrix.mul_assoc, mul_pinv_mul_self]
    have hP2 := P.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin r) (Fin r) ℝ) z
    rw [Matrix.mul_one, conjTranspose_eq_transpose_of_trivial, hPs.eq, hPid] at hP2
    simp only [toEuclideanLin, toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_real_eq_id, id_eq] at hP2
    have hQ : (1 - P).PosSemidef := by
      rw [show (1 : Matrix (Fin r) (Fin r) ℝ) - P = ((1 - P)ᴴ * (1 - P)) by
        rw [conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial, hPs.eq,
          sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hPid,
          sub_self, sub_zero]]
      exact posSemidef_conjTranspose_mul_self _
    have hQz := hQ.re_dotProduct_nonneg z.ofLp
    have hzz : star z.ofLp ⬝ᵥ z.ofLp = ‖z‖ ^ 2 := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℝ) z
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this; simpa using this
    have hzPz : star z.ofLp ⬝ᵥ P *ᵥ z.ofLp = ‖P.toEuclideanLin z‖ ^ 2 := by
      rw [hP2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    simp only [sub_mulVec, one_mulVec, dotProduct_sub, map_sub, RCLike.re_to_real, hzz, hzPz]
      at hQz
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)
  have hUT_norm : ‖Uᵀ‖ ≤ 1 := by
    rwa [← conjTranspose_eq_transpose_of_trivial, l2_opNorm_conjTranspose]
  have hfac : B * diagonal d * Bᵀ = U * (H * diagonal d * H) * Uᵀ := by
    calc B * diagonal d * Bᵀ = (U * H) * diagonal d * (U * H)ᵀ := by rw [hUH]
      _ = U * (H * diagonal d * H) * Uᵀ := by
            rw [transpose_mul, hH_symm.eq]; simp [Matrix.mul_assoc]
  rw [hfac]
  calc ‖U * (H * diagonal d * H) * Uᵀ‖
      ≤ (‖U‖ * ‖H * diagonal d * H‖) * ‖Uᵀ‖ :=
          (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _)
            (norm_nonneg _))
    _ ≤ (1 * ‖H * diagonal d * H‖) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hU_norm (norm_nonneg _)) hUT_norm
            (norm_nonneg _) (by positivity)
    _ = ‖H * diagonal d * H‖ := by ring

/-- Expectation of `f : (Fin r → Fin N) → ℝ` under the i.i.d. product measure of `q : PMF (Fin N)`
expressed as a finite product-weighted sum. -/
theorem probMeasure_cr_integral_eq_sum {N r : ℕ} (q : PMF (Fin N))
    (f : (Fin r → Fin N) → ℝ) :
    ∫ ω, f ω ∂(Measure.pi fun _ : Fin r ↦ q.toMeasure) =
      ∑ ω : Fin r → Fin N, (∏ t : Fin r, (q (ω t)).toReal) * f ω := by
  classical
  let μ : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ q.toMeasure
  have hsum1 : ∑ ω : Fin r → Fin N, ∏ t : Fin r, q (ω t) = 1 := by
    rw [← Fintype.prod_sum fun (_ : Fin r) (i : Fin N) ↦ q i]
    have hq1 : ∑ i : Fin N, q i = 1 := by simpa using q.tsum_coe
    simp [hq1]
  have hpi : μ =
      (PMF.ofFintype (fun ω : Fin r → Fin N ↦ ∏ t : Fin r, q (ω t)) hsum1).toMeasure := by
    ext s _
    have hmeas : ∀ ω : Fin r → Fin N, μ {ω} = ∏ t : Fin r, q (ω t) := fun ω ↦ by
      rw [show μ = Measure.pi fun _ : Fin r ↦ q.toMeasure from rfl, Measure.pi_singleton]
      exact Finset.prod_congr rfl fun t _ ↦
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)
    have hsum_s : μ s = ∑ ω ∈ Finset.univ.filter (· ∈ s), μ {ω} := by
      rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
        (fun _ _ ↦ measurableSet_singleton _)]
      congr 1; ext ω; simp
    have hs_coe : s = ↑(Finset.univ.filter (· ∈ s)) := by ext ω; simp
    rw [hsum_s]
    conv_rhs => rw [hs_coe, PMF.toMeasure_apply_finset]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [PMF.ofFintype_apply, hmeas]
  change ∫ ω, f ω ∂μ = _
  rw [hpi, PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by
    simp only [PMF.ofFintype_apply, smul_eq_mul, ENNReal.toReal_prod]

/-- The real product weights `∏ t, (q (ω t)).toReal` over `ω : Fin r → Fin N` sum to `1`. -/
theorem sum_prod_cr_weights {N r : ℕ} (q : PMF (Fin N)) :
    ∑ ω : Fin r → Fin N, ∏ t : Fin r, (q (ω t)).toReal = 1 := by
  have h1 : ∑ i : Fin N, (q i).toReal = 1 := by
    have htsum : ∑ i : Fin N, q i = 1 := by simpa using q.tsum_coe
    rw [← ENNReal.toReal_sum (fun i _ ↦ q.apply_ne_top i), htsum, ENNReal.toReal_one]
  rw [← Fintype.prod_sum fun (_ : Fin r) (i : Fin N) ↦ (q i).toReal]
  simp [h1]

/-- Rademacher symmetrization inequality for the `2k`-th spectral-norm error moment of `CR-MM`
approximating `Aᵀ * A`. -/
theorem rademacher_symmetrization_pow_le {N L r : ℕ} (hr : 0 < r)
    (A : Matrix (Fin N) (Fin L) ℝ) {p : PMF (Fin N)}
    (hp : ∀ i : Fin N, A i ≠ 0 → 0 < (p i).toReal) (k : ℕ) :
    let μ : Measure (Fin r → Fin N) := Measure.pi fun _ : Fin r ↦ p.toMeasure
    let ν : Measure (Fin r → Bool) := Measure.pi fun _ : Fin r ↦ boolUnifPMF.toMeasure
    let sgn : Bool → ℝ := fun b ↦ if b then 1 else -1
    let X : Fin N → Matrix (Fin L) (Fin L) ℝ := fun i ↦
      (((p i).toReal)⁻¹ : ℝ) • Matrix.vecMulVec (A i) (A i)
    ∫ ω, ‖Aᵀ * A - crEstimator A A (fun i ↦ (p i).toReal) ω‖ ^ (2 * k) ∂μ ≤
      (2 : ℝ) ^ (2 * k) *
        ∫ ω, (∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)‖ ^ (2 * k) ∂ν) ∂μ := by
  classical
  intro μ ν sgn X
  by_cases hk0 : k = 0
  · subst hk0; simp [integral_const, probReal_univ]
  · let q : ℕ := 2 * k
    let p_real : Fin N → ℝ := fun i ↦ (p i).toReal
    have hp_nn : ∀ i, 0 ≤ p_real i := fun _ ↦ ENNReal.toReal_nonneg
    let Y : (Fin r → Fin N) → Matrix (Fin L) (Fin L) ℝ := fun ω ↦ crEstimator A A p_real ω
    have hY_eq (ω : Fin r → Fin N) : Y ω = (r : ℝ)⁻¹ • ∑ t : Fin r, X (ω t) := by
      rw [show Y ω = crEstimator A A p_real ω from rfl, crEstimator_eq_sum A A hp_nn ω,
        Finset.smul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by simp [X, p_real, smul_smul, mul_comm]
    have hY_mean : ∫ ω, Y ω ∂μ = Aᵀ * A :=
      crEstimator_integral_eq_of_pos hr A A (fun i hAi _ ↦ hp i hAi)
    let w : (Fin r → Fin N) → ℝ := fun ω ↦ ∏ t : Fin r, p_real (ω t)
    have hw_nn : ∀ ω ∈ (Finset.univ : Finset (Fin r → Fin N)), 0 ≤ w ω :=
      fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hp_nn _
    have hw_sum : ∑ ω : Fin r → Fin N, w ω = 1 := sum_prod_cr_weights p
    have hjensen (ω : Fin r → Fin N) : ‖Aᵀ * A - Y ω‖ ^ q ≤ ∫ ω', ‖Y ω' - Y ω‖ ^ q ∂μ := by
      have hdiff_int : Aᵀ * A - Y ω = ∫ ω', (Y ω' - Y ω) ∂μ := by
        rw [integral_sub (μ := μ) Integrable.of_finite (integrable_const _), hY_mean,
          integral_const (μ := μ), probReal_univ (μ := μ), one_smul]
      have hpow_le : ‖Aᵀ * A - Y ω‖ ^ q ≤ (∫ ω', ‖Y ω' - Y ω‖ ∂μ) ^ q :=
        pow_le_pow_left₀ (norm_nonneg _) (hdiff_int ▸ norm_integral_le_integral_norm _) q
      refine hpow_le.trans ?_
      rw [show μ = Measure.pi fun _ : Fin r ↦ p.toMeasure from rfl,
        probMeasure_cr_integral_eq_sum p (fun ω' ↦ ‖Y ω' - Y ω‖),
        probMeasure_cr_integral_eq_sum p (fun ω' ↦ ‖Y ω' - Y ω‖ ^ q)]
      exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ w (fun ω' ↦ ‖Y ω' - Y ω‖) hw_nn
        hw_sum (fun _ _ ↦ norm_nonneg _) q
    have houter := integral_mono (Integrable.of_finite (μ := μ))
      (Integrable.of_finite (μ := μ)) hjensen
    let swap_sig (σ : Fin r → Bool) :
        ((Fin r → Fin N) × (Fin r → Fin N)) ≃ ((Fin r → Fin N) × (Fin r → Fin N)) :=
      { toFun := fun pair ↦
          (fun t ↦ if σ t then pair.1 t else pair.2 t,
            fun t ↦ if σ t then pair.2 t else pair.1 t)
        invFun := fun pair ↦
          (fun t ↦ if σ t then pair.1 t else pair.2 t,
            fun t ↦ if σ t then pair.2 t else pair.1 t)
        left_inv := fun ⟨ω, ω'⟩ ↦ by ext t <;> by_cases h : σ t <;> simp [h]
        right_inv := fun ⟨ω, ω'⟩ ↦ by ext t <;> by_cases h : σ t <;> simp [h] }
    have hfix_sig (σ : Fin r → Bool) :
        (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q) =
          ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
            ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q := by
      have hpair1 :
          (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q) =
            ∑ pair : (Fin r → Fin N) × (Fin r → Fin N), (w pair.1 * w pair.2) *
              ‖(r : ℝ)⁻¹ • ∑ t : Fin r, (X (pair.2 t) - X (pair.1 t))‖ ^ q := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω' _ ↦ ?_
        rw [show Y ω' - Y ω = (r : ℝ)⁻¹ • ∑ t : Fin r, (X (ω' t) - X (ω t)) by
          rw [hY_eq ω', hY_eq ω, ← smul_sub, Finset.sum_sub_distrib]]; ring
      have hpair2 :
          (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
              ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q) =
            ∑ pair : (Fin r → Fin N) × (Fin r → Fin N), (w pair.1 * w pair.2) *
              ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (pair.2 t) - X (pair.1 t))‖ ^ q := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun ω' _ ↦ by ring
      rw [hpair1, hpair2]
      refine Fintype.sum_equiv (swap_sig σ) _ _ fun ⟨ω, ω'⟩ ↦ ?_
      dsimp only
      have hsw : w (swap_sig σ (ω, ω')).1 * w (swap_sig σ (ω, ω')).2 = w ω * w ω' := by
        simp only [w, swap_sig, Equiv.coe_fn_mk, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ by by_cases h : σ t <;> simp [h, mul_comm]
      have hst :
          (∑ t : Fin r, sgn (σ t) •
            (X ((swap_sig σ (ω, ω')).2 t) - X ((swap_sig σ (ω, ω')).1 t))) =
            ∑ t : Fin r, (X (ω' t) - X (ω t)) :=
        Finset.sum_congr rfl fun t _ ↦ by
          by_cases h : σ t <;> simp [swap_sig, h, sgn]
      rw [hsw, hst]
    have hν_sum (f : (Fin r → Bool) → ℝ) :
        ∫ σ, f σ ∂ν = ((2 : ℝ) ^ r)⁻¹ * ∑ σ : Fin r → Bool, f σ := by
      let unifBoolVec : PMF (Fin r → Bool) :=
        PMF.ofFintype (fun _ : Fin r → Bool ↦ ((2 : ℝ≥0∞) ^ r)⁻¹) (by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
          exact ENNReal.mul_inv_cancel (pow_ne_zero r (by norm_num : (2 : ℝ≥0∞) ≠ 0))
            (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)))
      have hpi : ν = unifBoolVec.toMeasure := by
        ext s _
        have hmeas : ∀ σ : Fin r → Bool, ν {σ} = ((2 : ℝ≥0∞) ^ r)⁻¹ := fun σ ↦ by
          rw [show ν = Measure.pi fun _ : Fin r ↦ boolUnifPMF.toMeasure from rfl,
            Measure.pi_singleton]
          simp [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), boolUnifPMF_apply,
            ENNReal.inv_pow]
        have hsum_s : ν s = ∑ σ ∈ Finset.univ.filter (· ∈ s), ν {σ} := by
          rw [← measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
            (fun _ _ ↦ measurableSet_singleton _)]
          congr 1; ext σ; simp
        have hs_coe : s = ↑(Finset.univ.filter (· ∈ s)) := by ext σ; simp
        rw [hsum_s]
        conv_rhs => rw [hs_coe, PMF.toMeasure_apply_finset]
        exact Finset.sum_congr rfl fun σ _ ↦ by rw [hmeas, PMF.ofFintype_apply]
      rw [hpi, PMF.integral_eq_sum]
      simp only [unifBoolVec, PMF.ofFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_ofNat, smul_eq_mul, ← Finset.mul_sum]
    have havg_sig :
        (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q) =
          ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
            ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ∂ν := by
      have hconst_avg :
          (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q) =
            ((2 : ℝ) ^ r)⁻¹ * ∑ _σ : Fin r → Bool,
              (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
          inv_mul_cancel₀ (by positivity), one_mul]
      rw [hconst_avg]
      conv_lhs => arg 2; arg 2; ext σ; rw [hfix_sig σ]
      have hswap :
          (∑ σ : Fin r → Bool, ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
            ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q) =
            ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
              ∑ σ : Fin r → Bool,
                ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ω' _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ω' _ ↦ ?_
      rw [mul_left_comm, hν_sum]
    have hsplit_int (ω ω' : Fin r → Fin N) :
        ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ∂ν ≤
          (2 : ℝ) ^ (q - 1) *
            ((∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω' t)‖ ^ q ∂ν) +
              (∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)‖ ^ q ∂ν)) := by
      have hpt (σ : Fin r → Bool) :
          ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ≤
            (2 : ℝ) ^ (q - 1) *
              (‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω' t)‖ ^ q +
                ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)‖ ^ q) := by
        set a := ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω' t)‖
        set b := ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)‖
        have htri : ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ≤ a + b := by
          rw [show (r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t)) =
            ((r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω' t)) -
              ((r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)) by
            simp [smul_sub, Finset.sum_sub_distrib]]
          exact norm_sub_le _ _
        have hconv := Real.pow_arith_mean_le_arith_mean_pow ({0, 1} : Finset (Fin 2))
          (fun _ ↦ (1 / 2 : ℝ)) (fun i ↦ if i = 0 then 2 * a else 2 * b)
          (fun _ _ ↦ by norm_num) (by simp)
          (fun i _ ↦ by split_ifs <;> positivity) q
        simp only [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), ↓reduceIte,
          (by decide : (1 : Fin 2) ≠ 0)] at hconv
        have h2 : (1 / 2 : ℝ) * (2 : ℝ) ^ q = (2 : ℝ) ^ (q - 1) := by
          obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
          rw [hq']; simp [pow_succ']
        calc
          ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ≤ (a + b) ^ q :=
            pow_le_pow_left₀ (norm_nonneg _) htri q
          _ = ((1 / 2 : ℝ) * (2 * a) + (1 / 2 : ℝ) * (2 * b)) ^ q := by congr 1; ring
          _ ≤ (1 / 2 : ℝ) * (2 * a) ^ q + (1 / 2 : ℝ) * (2 * b) ^ q := hconv
          _ = (2 : ℝ) ^ (q - 1) * (a ^ q + b ^ q) := by rw [mul_pow, mul_pow, ← h2]; ring
      have hi := integral_mono (Integrable.of_finite (μ := ν))
        (Integrable.of_finite (μ := ν)) hpt
      rwa [integral_const_mul, integral_add (Integrable.of_finite (μ := ν))
        (Integrable.of_finite (μ := ν))] at hi
    let g : (Fin r → Fin N) → ℝ :=
      fun ω ↦ ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)‖ ^ q ∂ν
    have hfinal_sum :
        ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
            ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ∂ν ≤
          (2 : ℝ) ^ q * ∑ ω : Fin r → Fin N, w ω * g ω := by
      have hle1 :
          ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
              ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ∂ν ≤
            ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
              ((2 : ℝ) ^ (q - 1) * (g ω' + g ω)) :=
        Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun ω' _ ↦
            mul_le_mul_of_nonneg_left (hsplit_int ω ω') (hw_nn ω' (Finset.mem_univ _)))
          (hw_nn ω (Finset.mem_univ _))
      refine hle1.trans_eq ?_
      have hexpand :
          (∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
              ((2 : ℝ) ^ (q - 1) * (g ω' + g ω))) =
            (2 : ℝ) ^ (q - 1) *
              ((∑ ω : Fin r → Fin N, w ω) * (∑ ω' : Fin r → Fin N, w ω' * g ω') +
                (∑ ω : Fin r → Fin N, w ω * g ω) * (∑ ω' : Fin r → Fin N, w ω')) := by
        have hinner (ω : Fin r → Fin N) :
            w ω * (∑ ω' : Fin r → Fin N, w ω' * ((2 : ℝ) ^ (q - 1) * (g ω' + g ω))) =
              (2 : ℝ) ^ (q - 1) *
                (w ω * (∑ ω' : Fin r → Fin N, w ω' * g ω') +
                  (w ω * g ω) * (∑ ω' : Fin r → Fin N, w ω')) := by
          have hpt (ω' : Fin r → Fin N) :
              w ω' * ((2 : ℝ) ^ (q - 1) * (g ω' + g ω)) =
                (2 : ℝ) ^ (q - 1) * (w ω' * g ω') + (2 : ℝ) ^ (q - 1) * g ω * w ω' := by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
        simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hexpand, hw_sum, one_mul, mul_one, ← two_mul, ← mul_assoc,
        show (2 : ℝ) ^ (q - 1) * 2 = (2 : ℝ) ^ q by
          obtain ⟨q', hq'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
          rw [hq', Nat.succ_sub_one, pow_succ]]
    have houter_sum :
        ∫ ω, (∫ ω', ‖Y ω' - Y ω‖ ^ q ∂μ) ∂μ =
          ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q := by
      rw [probMeasure_cr_integral_eq_sum p]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [probMeasure_cr_integral_eq_sum p]
    calc
      ∫ ω, ‖Aᵀ * A - crEstimator A A (fun i ↦ (p i).toReal) ω‖ ^ (2 * k) ∂μ
          ≤ ∫ ω, (∫ ω', ‖Y ω' - Y ω‖ ^ q ∂μ) ∂μ := houter
      _ = ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' * ‖Y ω' - Y ω‖ ^ q := houter_sum
      _ = ∑ ω : Fin r → Fin N, w ω * ∑ ω' : Fin r → Fin N, w ω' *
            ∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • (X (ω' t) - X (ω t))‖ ^ q ∂ν := havg_sig
      _ ≤ (2 : ℝ) ^ q * ∑ ω : Fin r → Fin N, w ω * g ω := hfinal_sum
      _ = (2 : ℝ) ^ (2 * k) *
            ∫ ω, (∫ σ, ‖(r : ℝ)⁻¹ • ∑ t : Fin r, sgn (σ t) • X (ω t)‖ ^ (2 * k) ∂ν) ∂μ := by
            rw [probMeasure_cr_integral_eq_sum p]

end Papers.arxiv_2610_29466

end
