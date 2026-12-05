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
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2602_19469.CountSpaceWalk
public import Papers.arxiv_2602_19469.MultivariateKrawtchouk
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import TauCeti.Probability.Moments.Covariance
public import TauCeti.RingTheory.Polynomial.Hermite.Real
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Transforms
import TauCeti.RingTheory.Polynomial.Hermite.Derivative
import TauCeti.RingTheory.Polynomial.Hermite.GeneratingFunction

/-!
# Limit Polynomials, Multinomial CLT, and Gaussian Transforms

Formalizes Subsection 4.4 (`\label{Mcov:00}` / v1 `\label{cov:256}`, explicit $Q_l$ formula / v1
`\label{logcalc:05b}`,
`Corollary \ref{transformcalc}`) together with the multinomial local central limit theorem of
Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.

## Source correspondence

- `GaussianCircle21SPARevision.tex` §4.4 lines 1403–1545 (explicit $Q_l$ formula / v1
  `\label{logcalc:05b}` at lines 1448–1454; `Greenlimit` at lines 1532–1543, proof at lines
  1545–1554).

## Formalization notes

- Lines 1547 and 1533 (`Greenlimit`) write
  $d^{-(q-1)/2}\binom{d}{m} q^{-d} \to \varphi(\mathfrak{m}_+; q)$ (and $d^{-(q-1)}$ in
  `Greenlimit`); the normalized local limit scaling is $d^{+(q-1)/2}$.
- Line 1452 (lines 1448–1454; v1 `\label{logcalc:05b}`) writes $l[0]! \cdots l[q-1]!$ where
  $l^+ = (0, l_1, \dots, l_{q-1})$ has $l[0]! = 0! = 1$.
-/

namespace Papers.arxiv_2602_19469

open scoped Asymptotics BigOperators Matrix NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter

public section

/-! ### 1. Multinomial Covariance, Weak Convergence, Density, and Local CLT -/

private lemma card_zmod_ne_zero (q : ℕ) [NeZero q] :
    Fintype.card {k : ZMod q // k ≠ 0} = q - 1 := by
  have h := sum_zmod_ne_zero (fun _ : ZMod q ↦ (1 : ℕ))
  simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at h
  have hcard : Fintype.card {k : ZMod q // k ≠ 0} = ∑ _k : {k : ZMod q // k ≠ 0}, 1 := by simp
  omega

private lemma uniformStdSimplexZMod_weights_real {q : ℕ} [NeZero q] (j : ZMod q) :
    ((uniformStdSimplexZMod q).weights j : ℝ) = (q : ℝ)⁻¹ := by
  let s : ZMod q → ℕ := Pi.single j 1
  have hs_sum : ∑ i : ZMod q, s i = 1 := by simp [s]
  have h := uniformMultinomialProb_eq_multinomialMeasure_real (q := q) (d := 1) (m := s) hs_sum
  have hfac : ∏ i : ZMod q, (s i).factorial = 1 :=
    Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = j <;> simp [s, hi]
  have hmult : Nat.multinomial Finset.univ s = 1 := by
    have hs := Nat.multinomial_spec Finset.univ s
    rwa [hs_sum, Nat.factorial_one, hfac, one_mul] at hs
  have hprod_w : ∏ i : ZMod q, ((uniformStdSimplexZMod q).weights i : ℝ) ^ s i =
      ((uniformStdSimplexZMod q).weights j : ℝ) := by
    rw [Finset.prod_eq_single j (fun i _ hi ↦ by simp [s, hi])
      (fun hnot ↦ absurd (Finset.mem_univ j) hnot)]
    simp [s]
  have hprod_fac : (∏ i : ZMod q, (Nat.factorial (s i) : ℝ)) = 1 := by exact_mod_cast hfac
  rw [TauCeti.Probability.multinomialMeasure_real_singleton,
    ite_eq_left_iff.mpr (by simp [hs_sum]), uniformMultinomialProb_def] at h
  rw [show (Nat.multinomial Finset.univ s : ℝ) = 1 from by exact_mod_cast hmult, hprod_fac,
    hprod_w, Nat.factorial_one, Nat.cast_one, div_one, one_mul, pow_one, one_div] at h
  exact h.symm

/-- The singular covariance matrix $V_{ab} = \frac{1}{q}(\delta_{ab} - \frac{1}{q})$ on
$\mathbb{Z}_q$ arising in the multinomial central limit theorem (`\label{Mcov:00}`,
`GaussianCircle21SPARevision.tex:1407-1410`). -/
noncomputable def multinomialLimitCov (q : ℕ) : Matrix (ZMod q) (ZMod q) ℝ :=
  Matrix.of fun a b ↦ (1 / (q : ℝ)) * ((if a = b then 1 else 0) - 1 / (q : ℝ))

theorem multinomialLimitCov_def (q : ℕ) :
    multinomialLimitCov q =
      Matrix.of fun a b ↦ (1 / (q : ℝ)) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) := (rfl)

@[simp]
lemma multinomialLimitCov_apply (q : ℕ) (a b : ZMod q) :
    multinomialLimitCov q a b = (1 / (q : ℝ)) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) := (rfl)

/-- The nonsingular submatrix of `multinomialLimitCov q` indexed by nonzero elements
$\{k \in \mathbb{Z}_q \mid k \neq 0\}$ (`GaussianCircle21SPARevision.tex:1411-1412`). -/
noncomputable def multinomialPlusCov (q : ℕ) :
    Matrix {k : ZMod q // k ≠ 0} {k : ZMod q // k ≠ 0} ℝ :=
  Matrix.of fun a b ↦ (1 / (q : ℝ)) * ((if a = b then 1 else 0) - 1 / (q : ℝ))

theorem multinomialPlusCov_def (q : ℕ) :
    multinomialPlusCov q =
      Matrix.of fun a b ↦ (1 / (q : ℝ)) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) := (rfl)

@[simp]
lemma multinomialPlusCov_apply (q : ℕ) (a b : {k : ZMod q // k ≠ 0}) :
    multinomialPlusCov q a b = (1 / (q : ℝ)) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) := (rfl)

lemma multinomialPlusCov_eq_submatrix (q : ℕ) :
    multinomialPlusCov q = (multinomialLimitCov q).submatrix Subtype.val Subtype.val := by
  ext a b; simp [Subtype.val_inj]

theorem posSemidef_multinomialLimitCov (q : ℕ) [NeZero q] :
    (multinomialLimitCov q).PosSemidef := by
  let μ := TauCeti.Probability.multinomialMeasure 1 (uniformStdSimplexZMod q)
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure 1 (uniformStdSimplexZMod q)
  have hcov : TauCeti.covMatrix (μ.map TauCeti.Probability.multinomialToEuclidean) =
      multinomialLimitCov q := by
    rw [TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure]
    ext a b
    simp only [Nat.cast_one, one_smul, Matrix.sub_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, uniformStdSimplexZMod_weights_real, multinomialLimitCov_apply]
    split_ifs <;> ring
  have : IsProbabilityMeasure (μ.map TauCeti.Probability.multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff
      TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable).mpr hμ
  rw [← hcov]
  exact TauCeti.posSemidef_covMatrix _
    (TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure 1 _)

theorem posSemidef_multinomialPlusCov (q : ℕ) [NeZero q] :
    (multinomialPlusCov q).PosSemidef := by
  rw [multinomialPlusCov_eq_submatrix]
  exact (posSemidef_multinomialLimitCov q).submatrix Subtype.val

private noncomputable def multinomialPlusCovInv (q : ℕ) :
    Matrix {k : ZMod q // k ≠ 0} {k : ZMod q // k ≠ 0} ℝ :=
  Matrix.of fun a b ↦ (q : ℝ) * ((if a = b then 1 else 0) + 1)

private lemma multinomialPlusCov_mul_inv (q : ℕ) [NeZero q] :
    multinomialPlusCov q * multinomialPlusCovInv q = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hq1 : 1 ≤ q := Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hcard : (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) = (q : ℝ) - 1 := by
    rw [card_zmod_ne_zero, Nat.cast_sub hq1, Nat.cast_one]
  ext a c
  simp only [Matrix.mul_apply, multinomialPlusCov_apply, multinomialPlusCovInv, Matrix.of_apply,
    Matrix.one_apply]
  have hterm : ∀ b : {k : ZMod q // k ≠ 0},
      (1 / (q : ℝ) * ((if a = b then 1 else 0) - 1 / (q : ℝ))) *
        ((q : ℝ) * ((if b = c then 1 else 0) + 1)) =
      (if a = b then if b = c then (1 : ℝ) else 0 else 0) +
        (if a = b then (1 : ℝ) else 0) - (if b = c then (q : ℝ)⁻¹ else 0) - (q : ℝ)⁻¹ :=
    fun b ↦ by split_ifs <;> field_simp [hq0] <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  field_simp [hq0]; ring

theorem multinomialPlusCov_inv (q : ℕ) [NeZero q] :
    (multinomialPlusCov q)⁻¹ =
      Matrix.of fun a b ↦ (q : ℝ) * ((if a = b then 1 else 0) + 1) :=
  Matrix.inv_eq_right_inv (multinomialPlusCov_mul_inv q)

@[simp]
lemma multinomialPlusCov_inv_apply (q : ℕ) [NeZero q] (a b : {k : ZMod q // k ≠ 0}) :
    (multinomialPlusCov q)⁻¹ a b = (q : ℝ) * ((if a = b then 1 else 0) + 1) := by
  rw [multinomialPlusCov_inv]; rfl

theorem det_multinomialPlusCov (q : ℕ) [NeZero q] :
    (multinomialPlusCov q).det = ((q : ℝ) ^ q)⁻¹ := by
  have hq1 : 1 ≤ q := Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  have hmul : (multinomialPlusCov q).det * (multinomialPlusCovInv q).det = 1 := by
    rw [← Matrix.det_mul, multinomialPlusCov_mul_inv, Matrix.det_one]
  have hinv_eq : multinomialPlusCovInv q =
      (q : ℝ) • ((1 : Matrix {k : ZMod q // k ≠ 0} {k : ZMod q // k ≠ 0} ℝ) +
        Matrix.vecMulVec (fun _ ↦ 1) (fun _ ↦ 1)) := by
    ext a b
    by_cases hab : a = b
    · simp [multinomialPlusCovInv, hab, Matrix.vecMulVec_apply]
    · simp [multinomialPlusCovInv, hab, Matrix.vecMulVec_apply]
  have hdet1 : ((1 : Matrix {k : ZMod q // k ≠ 0} {k : ZMod q // k ≠ 0} ℝ) +
      Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) (fun _ ↦ 1)).det = (q : ℝ) := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp [dotProduct, Nat.cast_sub hq1]
  rw [hinv_eq, Matrix.det_smul, hdet1, card_zmod_ne_zero, ← pow_succ,
    Nat.sub_add_cancel hq1] at hmul
  exact eq_inv_of_mul_eq_one_left hmul

theorem posDef_multinomialPlusCov (q : ℕ) [NeZero q] :
    (multinomialPlusCov q).PosDef := by
  have hdet : (multinomialPlusCov q).det ≠ 0 := by
    rw [det_multinomialPlusCov]
    exact inv_ne_zero (pow_ne_zero q (Nat.cast_ne_zero.mpr (NeZero.ne q)))
  exact (posSemidef_multinomialPlusCov q).posDef_iff_det_ne_zero.mpr hdet

/-- Centered and $\sqrt{d}$-scaled multinomial count map
$\mathfrak{M}^{(d)}_j = (M^{(d)}_j - d/q)/\sqrt{d}$ into `EuclideanSpace ℝ (ZMod q)`. -/
noncomputable def scaleCenterMultinomial (q d : ℕ) (m : ZMod q → ℕ) :
    EuclideanSpace ℝ (ZMod q) :=
  WithLp.toLp 2 fun j ↦ ((m j : ℝ) - (d : ℝ) / q) / Real.sqrt d

theorem scaleCenterMultinomial_def (q d : ℕ) (m : ZMod q → ℕ) :
    scaleCenterMultinomial q d m =
      WithLp.toLp 2 fun j ↦ ((m j : ℝ) - (d : ℝ) / q) / Real.sqrt d := (rfl)

@[simp]
lemma scaleCenterMultinomial_apply (q d : ℕ) (m : ZMod q → ℕ) (j : ZMod q) :
    scaleCenterMultinomial q d m j = ((m j : ℝ) - (d : ℝ) / q) / Real.sqrt d := (rfl)

lemma measurable_scaleCenterMultinomial (q d : ℕ) :
    Measurable (scaleCenterMultinomial q d) :=
  (WithLp.measurable_toLp 2 (ZMod q → ℝ)).comp <| Measurable.of_eval fun j ↦
    ((measurable_from_nat.comp (measurable_pi_apply j)).sub_const _).div_const _

lemma isProbabilityMeasure_map_scaleCenterMultinomial (q d : ℕ) [NeZero q] :
    IsProbabilityMeasure
      ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
        (scaleCenterMultinomial q d)) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_scaleCenterMultinomial q d).aemeasurable).mpr
    (TauCeti.Probability.isProbabilityMeasure_multinomialMeasure d (uniformStdSimplexZMod q))

private lemma scaleCenterMultinomial_map_eq (q d : ℕ) [NeZero q] :
    let μ₀ : EuclideanSpace ℝ (ZMod q) :=
      (EuclideanSpace.equiv (ZMod q) ℝ).symm
        fun i ↦ (d : ℝ) * ((uniformStdSimplexZMod q).weights i : ℝ)
    (TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
        (scaleCenterMultinomial q d) =
      ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
        TauCeti.Probability.multinomialToEuclidean).map
          (fun z : EuclideanSpace ℝ (ZMod q) ↦ (Real.sqrt d)⁻¹ • (z - μ₀)) := by
  intro μ₀
  have hcomp : scaleCenterMultinomial q d =
      (fun z : EuclideanSpace ℝ (ZMod q) ↦ (Real.sqrt d)⁻¹ • (z - μ₀)) ∘
        TauCeti.Probability.multinomialToEuclidean := by
    have hμ₀ : ∀ j : ZMod q, μ₀ j = (d : ℝ) * ((uniformStdSimplexZMod q).weights j : ℝ) := by
      intro j
      change (EuclideanSpace.equiv (ZMod q) ℝ μ₀) j = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    ext m j
    simp only [Function.comp_apply, scaleCenterMultinomial_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, TauCeti.Probability.multinomialToEuclidean_apply, hμ₀ j,
      uniformStdSimplexZMod_weights_real, div_eq_inv_mul]
    ring
  rw [hcomp, Measure.map_map (by fun_prop) TauCeti.Probability.measurable_multinomialToEuclidean]

theorem integral_id_map_scaleCenterMultinomial (q d : ℕ) [NeZero q] :
    ∫ x, x ∂((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
      (scaleCenterMultinomial q d)) = 0 := by
  let μ := TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure d (uniformStdSimplexZMod q)
  let μ₀ : EuclideanSpace ℝ (ZMod q) :=
    (EuclideanSpace.equiv (ZMod q) ℝ).symm
      fun i ↦ (d : ℝ) * ((uniformStdSimplexZMod q).weights i : ℝ)
  have hmem := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure
    d (uniformStdSimplexZMod q)
  have hint : Integrable (fun z : EuclideanSpace ℝ (ZMod q) ↦ z)
      (μ.map TauCeti.Probability.multinomialToEuclidean) := hmem.integrable one_le_two
  have : IsProbabilityMeasure (μ.map TauCeti.Probability.multinomialToEuclidean) :=
    (Measure.isProbabilityMeasure_map_iff
      TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable).mpr hμ
  rw [scaleCenterMultinomial_map_eq, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [integral_smul]
  rw [integral_sub hint (integrable_const μ₀), integral_const, probReal_univ, one_smul]
  change (Real.sqrt d)⁻¹ •
    ((∫ z, z ∂μ.map TauCeti.Probability.multinomialToEuclidean) - μ₀) = 0
  rw [TauCeti.Probability.integral_id_map_multinomialToEuclidean_multinomialMeasure]
  simp [μ₀]

theorem covMatrix_map_scaleCenterMultinomial (q : ℕ) [NeZero q] {d : ℕ} (hd : 1 ≤ d) :
    TauCeti.covMatrix
      ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
        (scaleCenterMultinomial q d)) = multinomialLimitCov q := by
  let μ := TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)
  let μE := μ.map TauCeti.Probability.multinomialToEuclidean
  have hμ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure d (uniformStdSimplexZMod q)
  have : IsProbabilityMeasure μE :=
    (Measure.isProbabilityMeasure_map_iff
      TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable).mpr hμ
  let μ₀ : EuclideanSpace ℝ (ZMod q) :=
    (EuclideanSpace.equiv (ZMod q) ℝ).symm
      fun i ↦ (d : ℝ) * ((uniformStdSimplexZMod q).weights i : ℝ)
  let T : EuclideanSpace ℝ (ZMod q) → EuclideanSpace ℝ (ZMod q) :=
    fun z ↦ (Real.sqrt d)⁻¹ • (z - μ₀)
  have hmem := TauCeti.Probability.memLp_id_map_multinomialToEuclidean_multinomialMeasure
    d (uniformStdSimplexZMod q)
  have hint_coord : ∀ c : ZMod q, Integrable (fun z : EuclideanSpace ℝ (ZMod q) ↦ z c) μE := by
    intro c
    dsimp only [μE]
    exact (EuclideanSpace.proj (𝕜 := ℝ) c).integrable_comp (hmem.integrable one_le_two)
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext a b
  rw [scaleCenterMultinomial_map_eq, TauCeti.covMatrix_apply]
  change cov[fun z : EuclideanSpace ℝ (ZMod q) ↦ z a, fun z ↦ z b; μE.map T] = _
  rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
  have hfa : ((fun z : EuclideanSpace ℝ (ZMod q) ↦ z a) ∘ T) =
      fun z ↦ (Real.sqrt d)⁻¹ * z a - (Real.sqrt d)⁻¹ * μ₀ a := by ext z; simp [T]; ring
  have hfb : ((fun z : EuclideanSpace ℝ (ZMod q) ↦ z b) ∘ T) =
      fun z ↦ (Real.sqrt d)⁻¹ * z b - (Real.sqrt d)⁻¹ * μ₀ b := by ext z; simp [T]; ring
  rw [hfa, hfb, covariance_sub_const_left, covariance_sub_const_right,
    covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply μE a b,
    TauCeti.Probability.covMatrix_map_multinomialToEuclidean_multinomialMeasure]
  · simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
      uniformStdSimplexZMod_weights_real, smul_eq_mul, multinomialLimitCov_apply]
    have hsq : (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = (d : ℝ)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg d)]
    rw [← mul_assoc, hsq, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    split_ifs <;> ring
  · exact (hint_coord b).const_mul _
  · exact (hint_coord a).const_mul _

theorem tendsto_charFun_map_scaleCenterMultinomial (q : ℕ) [NeZero q]
    (t : EuclideanSpace ℝ (ZMod q)) :
    Tendsto (fun d : ℕ ↦
      charFun ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
        (scaleCenterMultinomial q d)) t)
      atTop (𝓝 (charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) t)) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let tbar : ℝ := (q : ℝ)⁻¹ * ∑ j : ZMod q, t j
  let u : ZMod q → ℝ := fun j ↦ t j - tbar
  have hu_sum : ∑ j : ZMod q, u j = 0 := by
    simp only [u, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, tbar]
    field_simp [hq0]; ring
  have hquad : (q : ℝ)⁻¹ * ∑ j : ZMod q, u j ^ 2 = t ⬝ᵥ (multinomialLimitCov q) *ᵥ t := by
    have hcov_sum : t ⬝ᵥ (multinomialLimitCov q) *ᵥ t =
        (q : ℝ)⁻¹ * ∑ i : ZMod q, t i ^ 2 - (q : ℝ)⁻¹ ^ 2 * (∑ i : ZMod q, t i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, multinomialLimitCov_apply, one_div]
      have hrow : ∀ i : ZMod q, t i * ∑ j : ZMod q, (q : ℝ)⁻¹ *
          ((if i = j then (1 : ℝ) else 0) - (q : ℝ)⁻¹) * t j =
          (q : ℝ)⁻¹ * t i ^ 2 - (q : ℝ)⁻¹ ^ 2 * (t i * ∑ j : ZMod q, t j) := fun i ↦ by
        rw [Finset.mul_sum]
        simp_rw [show ∀ j : ZMod q, t i * ((q : ℝ)⁻¹ * ((if i = j then (1 : ℝ) else 0) -
            (q : ℝ)⁻¹) * t j) = (if i = j then (q : ℝ)⁻¹ * (t i * t j) else 0) -
            (q : ℝ)⁻¹ ^ 2 * (t i * t j) by intro j; split_ifs <;> ring,
          Finset.sum_sub_distrib, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
          ← Finset.mul_sum, sq]
      simp_rw [hrow, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    rw [hcov_sum]
    simp only [u, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, ZMod.card, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, tbar]
    field_simp [hq0]; ring
  let g : ℕ → ℂ := fun d ↦
    ((q : ℂ)⁻¹ * ∑ j : ZMod q, Complex.exp (Complex.I * ((u j : ℂ) / Real.sqrt d))) - 1
  have hg_lim : Tendsto (fun d : ℕ ↦ (d : ℂ) * g d) atTop
      (𝓝 (-((t ⬝ᵥ (multinomialLimitCov q) *ᵥ t : ℝ) : ℂ) / 2)) := by
    have hterm : ∀ j : ZMod q, Tendsto (fun d : ℕ ↦
        (d : ℂ) * (Complex.exp (Complex.I * ((u j : ℂ) / Real.sqrt d)) - 1 -
          Complex.I * ((u j : ℂ) / Real.sqrt d))) atTop (𝓝 (-(u j : ℂ) ^ 2 / 2)) := by
      intro j
      let z : ℕ → ℂ := fun d ↦ Complex.I * ((u j : ℂ) / Real.sqrt d)
      have hz_norm : ∀ d : ℕ, ‖z d‖ = |u j| / Real.sqrt d := fun d ↦ by
        simp [z, abs_of_nonneg (Real.sqrt_nonneg d)]
      have h0 : Tendsto (fun d : ℕ ↦ ‖z d‖) atTop (𝓝 0) := by
        simp_rw [hz_norm]
        simpa using tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have hrem : Tendsto (fun d : ℕ ↦
          (d : ℂ) * (Complex.exp (z d) - (1 + z d + (z d) ^ 2 / 2))) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hbound_ev : ∀ᶠ d : ℕ in atTop,
            ‖(d : ℂ) * (Complex.exp (z d) - (1 + z d + (z d) ^ 2 / 2))‖ ≤
              |u j| ^ 3 / (3 * Real.sqrt d) := by
          filter_upwards [h0.eventually_lt tendsto_const_nhds (by norm_num : (0 : ℝ) < 2),
            eventually_ge_atTop 1] with d hzd hd1
          have htri := Complex.exp_bound' (x := z d) (n := 3) (by linarith)
          rw [show ∑ m ∈ Finset.range 3, z d ^ m / (m.factorial : ℂ) = 1 + z d + z d ^ 2 / 2
            by simp [Finset.sum_range_succ, Nat.factorial]] at htri
          rw [norm_mul, Complex.norm_natCast]
          calc (d : ℝ) * ‖Complex.exp (z d) - (1 + z d + z d ^ 2 / 2)‖
              ≤ (d : ℝ) * (‖z d‖ ^ 3 / ((3 : ℕ).factorial : ℝ) * 2) :=
                mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg d)
            _ = |u j| ^ 3 / (3 * Real.sqrt d) := by
                have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
                rw [hz_norm, div_pow, show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring,
                  Real.sq_sqrt (Nat.cast_nonneg d)]
                norm_num [Nat.factorial]; field_simp [hsqrt_pos.ne']; ring
        exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound_ev (by
          simpa using tendsto_const_nhds.div_atTop
            ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
              (by positivity : (0 : ℝ) < 3)))
      have hcomb := hrem.add_const (-(u j : ℂ) ^ 2 / 2)
      rw [zero_add] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsqrt : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
        exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg d)
      have hsq : (d : ℂ) * ((z d) ^ 2 / 2) = -(u j : ℂ) ^ 2 / 2 := by
        simp only [z, mul_pow, Complex.I_sq, div_pow, hsqrt]; field_simp [hd0]
      rw [← hsq]; dsimp only [z]; ring
    have hsum_lim := (tendsto_const_nhds (x := (q : ℂ)⁻¹)).mul
      (tendsto_finsetSum (Finset.univ : Finset (ZMod q)) fun j _ ↦ hterm j)
    have hlim_eq : (q : ℂ)⁻¹ * ∑ j : ZMod q, (-(u j : ℂ) ^ 2 / 2) =
        -((t ⬝ᵥ (multinomialLimitCov q) *ᵥ t : ℝ) : ℂ) / 2 := by
      have hquadC := congrArg (Complex.ofReal : ℝ → ℂ) hquad
      push_cast at hquadC; rw [← hquadC]
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]; ring
    rw [hlim_eq] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d _
    have hu_zero : ∑ j : ZMod q, Complex.I * ((u j : ℂ) / Real.sqrt d) = 0 := by
      have hC : ∑ j : ZMod q, (u j : ℂ) = 0 := by exact_mod_cast hu_sum
      simp_rw [show ∀ j : ZMod q, Complex.I * ((u j : ℂ) / Real.sqrt d) =
          (Complex.I / Real.sqrt d) * (u j : ℂ) from fun _ ↦ by ring,
        ← Finset.mul_sum, hC, mul_zero]
    have hcardC : (Fintype.card (ZMod q) : ℂ) = q := by simp [ZMod.card]
    have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    dsimp only [g]; rw [← Finset.mul_sum]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hcardC, mul_one, hu_zero, sub_zero]
    field_simp [hqC]
  have hpow_lim := Complex.tendsto_one_add_pow_exp_of_tendsto hg_lim
  rw [ProbabilityTheory.charFun_multivariateGaussian (posSemidef_multinomialLimitCov q)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  rw [← neg_div]
  refine hpow_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let c : ℝ := (Real.sqrt d)⁻¹ * ((d : ℝ) / q) * ∑ j : ZMod q, t j
  have hchar : charFun ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
      (scaleCenterMultinomial q d)) t =
      Complex.exp (-((c : ℂ) * Complex.I)) *
        charFun ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
          TauCeti.Probability.multinomialToEuclidean) ((Real.sqrt d)⁻¹ • t) := by
    rw [charFun_apply, charFun_apply,
      integral_map (measurable_scaleCenterMultinomial q d).aemeasurable (by fun_prop),
      integral_map TauCeti.Probability.measurable_multinomialToEuclidean.aemeasurable
        (by fun_prop)]
    have hinner : ∀ m : ZMod q → ℕ, inner ℝ (scaleCenterMultinomial q d m) t =
        inner ℝ (TauCeti.Probability.multinomialToEuclidean m) ((Real.sqrt d)⁻¹ • t) - c := by
      intro m
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, scaleCenterMultinomial_apply,
        TauCeti.Probability.multinomialToEuclidean_apply, PiLp.smul_apply, smul_eq_mul, c,
        div_eq_inv_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun j _ ↦ by ring) (by ring)
    simp_rw [hinner, Complex.ofReal_sub, sub_mul, Complex.exp_sub, div_eq_mul_inv,
      ← Complex.exp_neg, mul_comm _ (Complex.exp (-((c : ℂ) * Complex.I))),
      MeasureTheory.integral_const_mul]
  rw [hchar, TauCeti.Probability.charFun_map_multinomialToEuclidean_multinomialMeasure]
  have hc_eq : -((c : ℂ) * Complex.I) =
      (d : ℂ) * (-(Complex.I * ((tbar : ℂ) / Real.sqrt d))) := by
    simp only [c, tbar]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hsqrt_pos.ne',
      (Nat.cast_ne_zero.mpr (NeZero.ne q) : (q : ℂ) ≠ 0)]
  rw [hc_eq, Complex.exp_nat_mul, ← mul_pow,
    show (1 : ℂ) + g d = (q : ℂ)⁻¹ * ∑ j : ZMod q,
      Complex.exp (Complex.I * ((u j : ℂ) / Real.sqrt d)) by simp only [g]; ring,
    Finset.mul_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [uniformStdSimplexZMod_weights_real]; push_cast
  simp only [u, Complex.ofReal_sub, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2; ring

theorem tendsto_map_scaleCenterMultinomial (q : ℕ) [NeZero q] :
    Tendsto (fun d : ℕ ↦
      @Measure.toProbabilityMeasure (EuclideanSpace ℝ (ZMod q)) _
        ((TauCeti.Probability.multinomialMeasure d (uniformStdSimplexZMod q)).map
          (scaleCenterMultinomial q d))
        (isProbabilityMeasure_map_scaleCenterMultinomial q d))
      atTop
      (𝓝 (Measure.toProbabilityMeasure
        (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)))) :=
  MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_charFun
    (tendsto_charFun_map_scaleCenterMultinomial q)

/-- The limiting multivariate Gaussian density $\varphi(\mathfrak{m}_+; q)$ on the nonsingular
coordinates $\{k \in \mathbb{Z}_q \mid k \neq 0\}$ (`GaussianCircle21SPARevision.tex:1413-1417`). -/
noncomputable def limitDensity (q : ℕ) [NeZero q]
    (mPlus : {k : ZMod q // k ≠ 0} → ℝ) : ℝ :=
  ((q : ℝ) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ (((q : ℝ) - 1) / 2)) *
    Real.exp (-(q : ℝ) / 2 * ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
      ((if a = b then 1 else 0) + 1) * mPlus a * mPlus b)

theorem limitDensity_def (q : ℕ) [NeZero q] (mPlus : {k : ZMod q // k ≠ 0} → ℝ) :
    limitDensity q mPlus =
      ((q : ℝ) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ (((q : ℝ) - 1) / 2)) *
        Real.exp (-(q : ℝ) / 2 * ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
          ((if a = b then 1 else 0) + 1) * mPlus a * mPlus b) := (rfl)

lemma limitDensity_pos (q : ℕ) [NeZero q] (mPlus : {k : ZMod q // k ≠ 0} → ℝ) :
    0 < limitDensity q mPlus := by
  rw [limitDensity_def]
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  positivity

theorem limitDensity_eq_multivariateGaussianPDFReal (q : ℕ) [NeZero q]
    (mPlus : {k : ZMod q // k ≠ 0} → ℝ) :
    limitDensity q mPlus =
      TauCeti.Probability.multivariateGaussianPDFReal 0 (multinomialPlusCov q)
        (WithLp.toLp 2 mPlus) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq1 : 1 ≤ q := Nat.one_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [limitDensity_def, TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero]
  have hcard : (Fintype.card {k : ZMod q // k ≠ 0} : ℝ) = (q : ℝ) - 1 := by
    rw [card_zmod_ne_zero, Nat.cast_sub hq1, Nat.cast_one]
  have h2pi : (2 * Real.pi) ^ (-(Fintype.card {k : ZMod q // k ≠ 0} : ℝ) / 2) =
      ((2 * Real.pi) ^ (((q : ℝ) - 1) / 2))⁻¹ := by
    rw [hcard, neg_div, Real.rpow_neg (by positivity)]
  have hdet : (multinomialPlusCov q).det ^ (-(1 : ℝ) / 2) = (q : ℝ) ^ ((q : ℝ) / 2) := by
    rw [det_multinomialPlusCov, ← Real.rpow_natCast (q : ℝ) q,
      ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le]
    congr 1; ring
  have hquad : -inner ℝ (WithLp.toLp 2 mPlus)
      ((multinomialPlusCov q)⁻¹.toEuclideanLin (WithLp.toLp 2 mPlus)) / 2 =
      -(q : ℝ) / 2 * ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
        ((if a = b then 1 else 0) + 1) * mPlus a * mPlus b := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, multinomialPlusCov_inv_apply, Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change -((q : ℝ) * ((if a = b then 1 else 0) + 1) * mPlus b * mPlus a) / 2 = _
    ring
  rw [h2pi, hdet, hquad]; ring

private lemma limitDensity_eq_sum_zmod {q : ℕ} [NeZero q] {m : ZMod q → ℝ}
    (hm : ∑ j : ZMod q, m j = 0) :
    limitDensity q (fun k ↦ m k.1) =
      ((q : ℝ) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ (((q : ℝ) - 1) / 2)) *
        Real.exp (-(q : ℝ) / 2 * ∑ j : ZMod q, m j ^ 2) := by
  rw [limitDensity_def]; congr 2
  have hm0 : m 0 = -∑ k : {k : ZMod q // k ≠ 0}, m k.1 := by
    have h := sum_zmod_ne_zero m; rw [hm] at h; linarith
  rw [sum_zmod_ne_zero (fun j ↦ m j ^ 2), hm0, neg_sq]
  simp_rw [show ∀ a b : {k : ZMod q // k ≠ 0},
      ((if a = b then (1 : ℝ) else 0) + 1) * m a.1 * m b.1 =
      (if a = b then m a.1 * m b.1 else 0) + m a.1 * m b.1 by intro a b; split_ifs <;> ring,
    Finset.sum_add_distrib, Finset.sum_ite_eq,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h),
    ← Finset.mul_sum, ← Finset.sum_mul, sq]
  ring

/-- **Multinomial local central limit theorem** (`\label{Greenlimit}`,
`GaussianCircle21SPARevision.tex:1532-1543`, line 1547 repaired with exponent $+(q-1)/2$):
for `[NeZero q]` and count vectors $m^{(d)}$ with $\sum_j m^{(d)}_j = d$ and
$(m^{(d)}_j - d/q)/\sqrt{d} \to m_j$, $d^{(q-1)/2} \mathfrak{p}(m^{(d)}; d) \to
\varphi(\mathfrak{m}_+; q)$. -/
theorem tendsto_uniformMultinomialProb_localCLT {q : ℕ} [NeZero q]
    (mSeq : ℕ → ZMod q → ℕ) (m : ZMod q → ℝ)
    (hmSeq : ∀ d, ∑ j : ZMod q, mSeq d j = d)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j))) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (((q : ℝ) - 1) / 2) * uniformMultinomialProb q d (mSeq d))
      atTop (𝓝 (limitDensity q fun k ↦ m k.1)) := by
  have hqpos : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hq0 : (q : ℝ) ≠ 0 := hqpos.ne'
  let x : ℕ → ZMod q → ℝ := fun d j ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d
  have hx_sum : ∀ d : ℕ, 1 ≤ d → ∑ j : ZMod q, x d j = 0 := fun d _ ↦ by
    simp only [x, ← Finset.sum_div, Finset.sum_sub_distrib, ← Nat.cast_sum, hmSeq d,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    push_cast; field_simp [hq0]; ring
  have hm_sum : ∑ j : ZMod q, m j = 0 := by
    have h1 := tendsto_finsetSum (Finset.univ : Finset (ZMod q)) fun j _ ↦ hmLim j
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop 1] with d hd; exact (hx_sum d hd).symm))
  rw [limitDensity_eq_sum_zmod hm_sum]
  have hratio : ∀ j : ZMod q, Tendsto (fun d : ℕ ↦ (mSeq d j : ℝ) / d) atTop (𝓝 (1 / (q : ℝ))) := by
    intro j
    have h := ((hmLim j).mul (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).const_add (1 / (q : ℝ))
    rw [mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsq : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (Nat.cast_nonneg d)
    simp only [div_eq_mul_inv]
    dsimp only [Function.comp_apply]
    rw [mul_assoc, ← mul_inv, hsq]; field_simp [hd0]; ring
  have hmSeq_top : ∀ j : ZMod q, Tendsto (fun d : ℕ ↦ mSeq d j) atTop atTop := by
    intro j
    have hmul := Filter.Tendsto.pos_mul_atTop (by positivity : (0 : ℝ) < 1 / q) (hratio j)
      tendsto_natCast_atTop_atTop
    exact tendsto_natCast_atTop_iff.mp (hmul.congr' (by
      filter_upwards [eventually_ge_atTop 1] with d hd
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))))
  have hfac_d : (fun d : ℕ ↦ (d.factorial : ℝ)) ~[atTop]
      fun d : ℕ ↦ Real.sqrt (2 * d * Real.pi) * (d / Real.exp 1) ^ d :=
    Stirling.factorial_isEquivalent_stirling
  have hprod_m : (fun d : ℕ ↦ ∏ j : ZMod q, ((mSeq d j).factorial : ℝ)) ~[atTop]
      fun d : ℕ ↦ ∏ j : ZMod q, Real.sqrt (2 * (mSeq d j : ℝ) * Real.pi) *
        ((mSeq d j : ℝ) / Real.exp 1) ^ (mSeq d j) := by
    induction (Finset.univ : Finset (ZMod q)) using Finset.induction_on with
    | empty => simp [Asymptotics.IsEquivalent.refl]
    | @insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (Stirling.factorial_isEquivalent_stirling.comp_tendsto (hmSeq_top a)).mul ih
  let pre : ℕ → ℝ := fun d ↦
    (d : ℝ) ^ (((q : ℝ) - 1) / 2) * Real.sqrt (2 * d * Real.pi) /
      ∏ j : ZMod q, Real.sqrt (2 * (mSeq d j : ℝ) * Real.pi)
  let expF : ℕ → ℝ := fun d ↦
    ((d / Real.exp 1) ^ d) /
      ((q : ℝ) ^ d * ∏ j : ZMod q, ((mSeq d j : ℝ) / Real.exp 1) ^ (mSeq d j))
  have hpre_lim : Tendsto pre atTop
      (𝓝 ((q : ℝ) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ (((q : ℝ) - 1) / 2))) := by
    have hprod_lim : Tendsto (fun d : ℕ ↦ ∏ j : ZMod q, Real.sqrt ((mSeq d j : ℝ) / d))
        atTop (𝓝 ((q : ℝ) ^ (-(q : ℝ) / 2))) := by
      have h1 := tendsto_finsetProd (Finset.univ : Finset (ZMod q)) fun j _ ↦ (hratio j).sqrt
      simp only [Finset.prod_const, Finset.card_univ, ZMod.card] at h1
      have hpow : (Real.sqrt (1 / (q : ℝ))) ^ q = (q : ℝ) ^ (-(q : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div,
          Real.inv_rpow hqpos.le, ← Real.rpow_neg hqpos.le]; congr 1; ring
      rwa [hpow] at h1
    have hfin : Tendsto (fun d : ℕ ↦ ((2 * Real.pi) ^ (-(((q : ℝ) - 1) / 2))) *
          (∏ j : ZMod q, Real.sqrt ((mSeq d j : ℝ) / d))⁻¹)
        atTop (𝓝 ((q : ℝ) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ (((q : ℝ) - 1) / 2))) := by
      have h3 := (hprod_lim.inv₀ ((Real.rpow_ne_zero hqpos.le (by simp [hq0])).mpr hq0)).const_mul
        ((2 * Real.pi) ^ (-(((q : ℝ) - 1) / 2)))
      rwa [show (2 * Real.pi) ^ (-(((q : ℝ) - 1) / 2)) * ((q : ℝ) ^ (-(q : ℝ) / 2))⁻¹ =
          (q : ℝ) ^ ((q : ℝ) / 2) / (2 * Real.pi) ^ (((q : ℝ) - 1) / 2) by
        rw [Real.rpow_neg (by positivity), ← Real.rpow_neg hqpos.le, neg_div, neg_neg,
          inv_mul_eq_div]] at h3
    refine hfin.congr' ?_
    have hm_pos : ∀ᶠ d : ℕ in atTop, ∀ j : ZMod q, 1 ≤ mSeq d j :=
      eventually_all.mpr fun j ↦ (hmSeq_top j).eventually_ge_atTop 1
    filter_upwards [hm_pos, eventually_ge_atTop 1] with d _ hd1
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hprod_sqrt : ∏ j : ZMod q, Real.sqrt (2 * (mSeq d j : ℝ) * Real.pi) =
        (2 * Real.pi) ^ ((q : ℝ) / 2) * (d : ℝ) ^ ((q : ℝ) / 2) *
          ∏ j : ZMod q, Real.sqrt ((mSeq d j : ℝ) / d) := by
      have hterm : ∀ j : ZMod q, Real.sqrt (2 * (mSeq d j : ℝ) * Real.pi) =
          (Real.sqrt (2 * Real.pi) * Real.sqrt d) * Real.sqrt ((mSeq d j : ℝ) / d) := fun j ↦ by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hdpos.ne']
      have hp1 : Real.sqrt (2 * Real.pi) ^ q = (2 * Real.pi) ^ ((q : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
      have hp2 : Real.sqrt d ^ q = (d : ℝ) ^ ((q : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdpos.le]; congr 1; ring
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ZMod.card, mul_pow,
        hp1, hp2]
    have hnum_sqrt : Real.sqrt (2 * (d : ℝ) * Real.pi) =
        (2 * Real.pi) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (2 : ℝ) * d * Real.pi = (2 * Real.pi) * d by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    dsimp only [pre]; rw [hprod_sqrt, hnum_sqrt]
    have hd_pow : (d : ℝ) ^ (((q : ℝ) - 1) / 2) * (d : ℝ) ^ (1 / 2 : ℝ) =
        (d : ℝ) ^ ((q : ℝ) / 2) := by rw [← Real.rpow_add hdpos]; congr 1; ring
    have hpi_pow : (2 * Real.pi) ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ ((q : ℝ) / 2) =
        (2 * Real.pi) ^ (-(((q : ℝ) - 1) / 2)) := by
      rw [← Real.rpow_sub (by positivity)]; congr 1; ring
    have hd_ne : (d : ℝ) ^ ((q : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdpos _).ne'
    calc (2 * Real.pi) ^ (-(((q : ℝ) - 1) / 2)) *
          (∏ j : ZMod q, Real.sqrt ((mSeq d j : ℝ) / d))⁻¹
        = ((2 * Real.pi) ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ ((q : ℝ) / 2)) *
            (((d : ℝ) ^ (((q : ℝ) - 1) / 2) * (d : ℝ) ^ (1 / 2 : ℝ)) /
              (d : ℝ) ^ ((q : ℝ) / 2)) *
            (∏ j : ZMod q, Real.sqrt ((mSeq d j : ℝ) / d))⁻¹ := by
          rw [← hpi_pow, hd_pow, div_self hd_ne, mul_one]
      _ = _ := by ring
  have hexpF_lim : Tendsto expF atTop (𝓝 (Real.exp (-(q : ℝ) / 2 * ∑ j : ZMod q, m j ^ 2))) := by
    have hlog_sum : Tendsto (fun d : ℕ ↦
        ∑ j : ZMod q, (mSeq d j : ℝ) * Real.log (q * (mSeq d j : ℝ) / d))
        atTop (𝓝 ((q : ℝ) / 2 * ∑ j : ZMod q, m j ^ 2)) := by
      have hterm : ∀ j : ZMod q, Tendsto (fun d : ℕ ↦
          (mSeq d j : ℝ) * Real.log (q * (mSeq d j : ℝ) / d) - Real.sqrt d * x d j)
          atTop (𝓝 ((q : ℝ) / 2 * m j ^ 2)) := by
        intro j
        let y : ℕ → ℝ := fun d ↦ q * x d j / Real.sqrt d
        have hy0 : Tendsto y atTop (𝓝 0) := by
          simpa [y] using ((hmLim j).const_mul (q : ℝ)).div_atTop
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        have hrem_log : Tendsto (fun d : ℕ ↦
            (mSeq d j : ℝ) * (Real.log (1 + y d) - (y d - y d ^ 2 / 2))) atTop (𝓝 0) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          have hle_ev : ∀ᶠ d : ℕ in atTop,
              ‖(mSeq d j : ℝ) * (Real.log (1 + y d) - (y d - y d ^ 2 / 2))‖ ≤
                2 * (mSeq d j : ℝ) / d * q ^ 3 * |x d j| ^ 3 / Real.sqrt d := by
            filter_upwards [hy0.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)),
              eventually_ge_atTop 1] with d hyd hd1
            rw [dist_zero_right, Real.norm_eq_abs] at hyd
            have hbound := Real.abs_log_sub_add_sum_range_le (x := -y d)
              (by rw [abs_neg]; linarith) 2
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              Nat.cast_zero, pow_one, Nat.cast_one, sub_neg_eq_add, abs_neg] at hbound
            have hdiv : |y d| ^ (2 + 1) / (1 - |y d|) ≤ 2 * |y d| ^ 3 := by
              rw [div_le_iff₀ (by linarith), show (2 + 1 : ℕ) = 3 by rfl]
              calc |y d| ^ 3 = |y d| ^ 3 * 1 := (mul_one _).symm
                _ ≤ |y d| ^ 3 * (2 * (1 - |y d|)) :=
                    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
                _ = 2 * |y d| ^ 3 * (1 - |y d|) := by ring
            rw [show |-y d / 1 + (-y d) ^ (1 + 1) / (1 + 1) + Real.log (1 + y d)| =
              |Real.log (1 + y d) - (y d - y d ^ 2 / 2)| by congr 1; ring] at hbound
            have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
            have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            calc (mSeq d j : ℝ) * |Real.log (1 + y d) - (y d - y d ^ 2 / 2)|
                ≤ (mSeq d j : ℝ) * (2 * |y d| ^ 3) :=
                  mul_le_mul_of_nonneg_left (hbound.trans hdiv) (Nat.cast_nonneg _)
              _ = 2 * (mSeq d j : ℝ) / d * q ^ 3 * |x d j| ^ 3 / Real.sqrt d := by
                  simp only [y, abs_div, abs_mul, abs_of_pos hqpos, abs_of_pos hsqrt_pos, div_pow,
                    mul_pow, show Real.sqrt d ^ 3 = Real.sqrt d ^ 2 * Real.sqrt d by ring,
                    Real.sq_sqrt hdpos.le]; field_simp [hdpos.ne', hsqrt_pos.ne']
          have hbound_lim : Tendsto (fun d : ℕ ↦
              2 * (mSeq d j : ℝ) / d * q ^ 3 * |x d j| ^ 3 / Real.sqrt d) atTop (𝓝 0) := by
            have hnum := (((hratio j).const_mul 2).mul_const ((q : ℝ) ^ 3)).mul
              ((hmLim j).abs.pow 3)
            exact (hnum.div_atTop
              (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr
              (fun d ↦ by dsimp; ring)
          exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle_ev hbound_lim
        have hpoly_lim : Tendsto (fun d : ℕ ↦
            (mSeq d j : ℝ) * (y d - y d ^ 2 / 2) - Real.sqrt d * x d j)
            atTop (𝓝 ((q : ℝ) / 2 * m j ^ 2)) := by
          have h1 := ((hmLim j).pow 2).const_mul ((q : ℝ) / 2)
          have h2 : Tendsto (fun d : ℕ ↦ (q : ℝ) ^ 2 / (2 * Real.sqrt d) * x d j ^ 3)
              atTop (𝓝 0) := by
            have hc := tendsto_const_nhds (x := (q : ℝ) ^ 2).div_atTop
              ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop two_pos)
            simpa using hc.mul ((hmLim j).pow 3)
          refine (by simpa using h1.sub h2 : Tendsto (fun d : ℕ ↦
            (q : ℝ) / 2 * x d j ^ 2 - (q : ℝ) ^ 2 / (2 * Real.sqrt d) * x d j ^ 3)
            atTop (𝓝 ((q : ℝ) / 2 * m j ^ 2))).congr' ?_
          filter_upwards [eventually_ge_atTop 1] with d hd1
          have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hsqrt0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
          have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
          have hsq3 : Real.sqrt d ^ 3 = d * Real.sqrt d := by rw [pow_succ, hsq]
          rw [show (mSeq d j : ℝ) = (d : ℝ) / q + Real.sqrt d * x d j by
            simp only [x]; field_simp [hsqrt0]; ring]
          dsimp only [y]; field_simp [hq0, hsqrt0, hd0]; ring_nf; simp only [hsq, hsq3]; ring
        have hcomb := hrem_log.add hpoly_lim
        rw [zero_add] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with d hd1
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hsqrt0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
        rw [show 1 + y d = q * (mSeq d j : ℝ) / d by
          simp only [y, x]; field_simp [hq0, hsqrt0, hd0]
          rw [Real.sq_sqrt (Nat.cast_nonneg d)]; ring]
        ring
      have htot := tendsto_finsetSum (Finset.univ : Finset (ZMod q)) fun j _ ↦ hterm j
      rw [← Finset.mul_sum] at htot
      refine htot.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with d hd1
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hx_sum d hd1, mul_zero, sub_zero]
    have hexp_cont := (Real.continuous_exp.tendsto _).comp hlog_sum.neg
    rw [show -((q : ℝ) / 2 * ∑ j : ZMod q, m j ^ 2) = -(q : ℝ) / 2 * ∑ j : ZMod q, m j ^ 2
      by ring] at hexp_cont
    refine hexp_cont.congr' ?_
    have hm_pos : ∀ᶠ d : ℕ in atTop, ∀ j : ZMod q, 1 ≤ mSeq d j :=
      eventually_all.mpr fun j ↦ (hmSeq_top j).eventually_ge_atTop 1
    filter_upwards [hm_pos, eventually_ge_atTop 1] with d hmd _
    have hprod_eq : expF d = ∏ j : ZMod q, ((d : ℝ) / (q * (mSeq d j : ℝ))) ^ (mSeq d j) := by
      dsimp only [expF]
      rw [show (d / Real.exp 1) ^ d = ∏ j : ZMod q, (d / Real.exp 1 : ℝ) ^ (mSeq d j) by
          rw [Finset.prod_pow_eq_pow_sum, hmSeq d],
        show (q : ℝ) ^ d = ∏ j : ZMod q, (q : ℝ) ^ (mSeq d j) by
          rw [Finset.prod_pow_eq_pow_sum, hmSeq d],
        ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_pow, ← div_pow]; congr 1; field_simp [Real.exp_ne_zero 1]
    dsimp only [Function.comp_apply]
    rw [hprod_eq, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hm_posj : (0 : ℝ) < mSeq d j := Nat.cast_pos.mpr (hmd j)
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
    congr 1
    rw [show (d : ℝ) / (q * mSeq d j) = (q * (mSeq d j : ℝ) / d)⁻¹ by rw [inv_div], Real.log_inv]
    ring
  have hequiv : (fun d : ℕ ↦ (d : ℝ) ^ (((q : ℝ) - 1) / 2) * uniformMultinomialProb q d (mSeq d))
      ~[atTop] fun d : ℕ ↦ pre d * expF d := by
    have hnum := (Asymptotics.IsEquivalent.refl (u := fun d : ℕ ↦
      (d : ℝ) ^ (((q : ℝ) - 1) / 2))).mul hfac_d
    have hden := (Asymptotics.IsEquivalent.refl (u := fun d : ℕ ↦ (q : ℝ) ^ d)).mul hprod_m
    refine ((hnum.div hden).congr_right (Eventually.of_forall fun d ↦ by
      dsimp only [pre, expF, Pi.div_apply, Pi.mul_apply]
      rw [Finset.prod_mul_distrib]; ring)).congr_left ?_
    filter_upwards [eventually_ge_atTop 1] with d _
    rw [uniformMultinomialProb_def]
    have hspec := Nat.multinomial_spec (s := Finset.univ) (f := mSeq d)
    rw [hmSeq d, mul_comm] at hspec
    have hspecR : (Nat.multinomial Finset.univ (mSeq d) : ℝ) *
        ∏ j : ZMod q, ((mSeq d j).factorial : ℝ) = (d.factorial : ℝ) := by exact_mod_cast hspec
    have hprod_ne : (∏ j : ZMod q, ((mSeq d j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [← hspecR]; field_simp [hprod_ne, hq0]
  exact (hequiv.symm.tendsto_nhds (hpre_lim.mul hexpF_lim)).congr (fun _ ↦ rfl)

theorem tendsto_neg_pow_uniformMultinomialProb_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (mSeq : ℕ → ZMod q → ℕ) (m : ZMod q → ℝ)
    (hmSeq : ∀ d, ∑ j : ZMod q, mSeq d j = d)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j))) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-((q : ℝ) - 1) / 2) * uniformMultinomialProb q d (mSeq d))
      atTop (𝓝 0) := by
  have hclt := tendsto_uniformMultinomialProb_localCLT mSeq m hmSeq hmLim
  have hpow : Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (-(q - 1 : ℝ))) atTop (𝓝 0) := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have hmul := hpow.mul hclt
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  rw [← mul_assoc, ← Real.rpow_add hdpos]
  congr 2; ring

/-- Rewriting the multivariate Krawtchouk generating function $G(m; w, q, d)$ in terms of the
nonzero-index counts $m_+$ (`\label{genfn:11}`, `GaussianCircle21SPARevision.tex:1418-1422`). -/
theorem krawtchoukGenFun_split_zero {q d : ℕ} [NeZero q] {m : ZMod q → ℕ}
    (hm : ∑ j : ZMod q, m j = d) :
    krawtchoukGenFun q m =
      (1 + ∑ k : {k : ZMod q // k ≠ 0}, MvPolynomial.X k) ^
          (d - ∑ j : {k : ZMod q // k ≠ 0}, m j.1) *
        ∏ j : {k : ZMod q // k ≠ 0},
          (1 + ∑ k : {k : ZMod q // k ≠ 0},
            MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j.1))) ^ (m j.1) := by
  rw [krawtchoukGenFun_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod q))]
  have hm0 : m 0 = d - ∑ j : {k : ZMod q // k ≠ 0}, m j.1 := by
    have h := sum_zmod_ne_zero m; rw [hm] at h; omega
  have hzero_fac : (1 + ∑ k : {k : ZMod q // k ≠ 0},
      MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * (0 : ZMod q)))) ^ m 0 =
      (1 + ∑ k : {k : ZMod q // k ≠ 0}, MvPolynomial.X k) ^
        (d - ∑ j : {k : ZMod q // k ≠ 0}, m j.1) := by
    rw [hm0]; congr 2; exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hzero_fac]
  congr 1
  refine Finset.prod_bij
    (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-! ### 2. Hermite–Chebyshev Polynomials (`HCgen:00`) -/

private lemma rpow_neg_div_two_eq_inv_sqrt_pow {q : ℕ} [NeZero q] (k : ℕ) :
    (q : ℝ) ^ (-(k : ℝ) / 2) = (Real.sqrt q)⁻¹ ^ k := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hq.le, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  congr 1; ring

/-- The Hermite–Chebyshev polynomial $H_k(x; q) = q^{-k/2} \mathrm{He}_k(\sqrt{q}\, x)$,
orthogonal with respect to $N(0, 1/q)$ (`GaussianCircle21SPARevision.tex:1455-1459`). -/
noncomputable def hermiteChebyshev (q k : ℕ) (x : ℝ) : ℝ :=
  (q : ℝ) ^ (-(k : ℝ) / 2) * Polynomial.eval (Real.sqrt q * x) (TauCeti.hermiteℝ k)

theorem hermiteChebyshev_def (q k : ℕ) (x : ℝ) :
    hermiteChebyshev q k x =
      (q : ℝ) ^ (-(k : ℝ) / 2) * Polynomial.eval (Real.sqrt q * x) (TauCeti.hermiteℝ k) := (rfl)

private lemma aeval_ofReal_hermite (r : ℝ) (k : ℕ) :
    Polynomial.aeval (r : ℂ) (Polynomial.hermite k) =
      ((Polynomial.aeval r (Polynomial.hermite k) : ℝ) : ℂ) := by
  simp only [Polynomial.aeval_def]
  symm
  calc ((Polynomial.eval₂ (algebraMap ℤ ℝ) r (Polynomial.hermite k) : ℝ) : ℂ)
      = Complex.ofRealHom (Polynomial.eval₂ (algebraMap ℤ ℝ) r (Polynomial.hermite k)) := rfl
    _ = Polynomial.eval₂ (Complex.ofRealHom.comp (algebraMap ℤ ℝ)) (r : ℂ)
          (Polynomial.hermite k) := Polynomial.hom_eval₂ _ _ _ _

/-- Complex generating function for the Hermite–Chebyshev polynomials. -/
theorem hasSum_hermiteChebyshev_complex (q : ℕ) [NeZero q] (x : ℝ) (z : ℂ) :
    HasSum (fun k : ℕ ↦ (hermiteChebyshev q k x : ℂ) * z ^ k / (k.factorial : ℂ))
      (Complex.exp (-z ^ 2 / (2 * (q : ℂ)) + (x : ℂ) * z)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsqrt_ne : (Real.sqrt q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  have hsq : (Real.sqrt q : ℂ) ^ 2 = (q : ℂ) := by exact_mod_cast Real.sq_sqrt hq.le
  have hgen := Polynomial.hasSum_hermite_generating_function
    ((Real.sqrt q * x : ℝ) : ℂ) (z / (Real.sqrt q : ℂ))
  have hexp : ((Real.sqrt q * x : ℝ) : ℂ) * (z / (Real.sqrt q : ℂ)) -
      (z / (Real.sqrt q : ℂ)) ^ 2 / 2 = -z ^ 2 / (2 * (q : ℂ)) + (x : ℂ) * z := by
    push_cast; rw [div_pow, hsq]; field_simp [hsqrt_ne]; ring
  rw [hexp] at hgen
  refine hgen.congr_fun fun k ↦ ?_
  rw [hermiteChebyshev_def, rpow_neg_div_two_eq_inv_sqrt_pow, TauCeti.eval_hermiteℝ]
  push_cast
  rw [← Complex.ofReal_mul, ← aeval_ofReal_hermite, div_pow, inv_pow]
  ring

/-- Real generating function for the Hermite–Chebyshev polynomials. -/
theorem hasSum_hermiteChebyshev (q : ℕ) [NeZero q] (x z : ℝ) :
    HasSum (fun k : ℕ ↦ hermiteChebyshev q k x * z ^ k / (k.factorial : ℝ))
      (Real.exp (-z ^ 2 / (2 * (q : ℝ)) + x * z)) := by
  have h := Complex.hasSum_re (hasSum_hermiteChebyshev_complex q x (z : ℂ))
  have hre : (Complex.exp (-(z : ℂ) ^ 2 / (2 * (q : ℂ)) + (x : ℂ) * (z : ℂ))).re =
      Real.exp (-z ^ 2 / (2 * (q : ℝ)) + x * z) := by
    rw [show (-(z : ℂ) ^ 2 / (2 * (q : ℂ)) + (x : ℂ) * (z : ℂ)) =
        ((-z ^ 2 / (2 * (q : ℝ)) + x * z : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hre] at h
  refine h.congr_fun fun k ↦ ?_
  rw [show ((hermiteChebyshev q k x : ℂ) * (z : ℂ) ^ k / (k.factorial : ℂ)) =
      ((hermiteChebyshev q k x * z ^ k / (k.factorial : ℝ) : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re]

/-- Orthogonality of Hermite–Chebyshev polynomials $H_k(x; q)$ under $N(0, 1/q)$
(`GaussianCircle21SPARevision.tex:1455`). -/
theorem integral_hermiteChebyshev_mul_gaussianReal (q m n : ℕ) [NeZero q] :
    ∫ x : ℝ, hermiteChebyshev q m x * hermiteChebyshev q n x
        ∂ProbabilityTheory.gaussianReal 0 ⟨(q : ℝ)⁻¹, by positivity⟩ =
      if m = n then (n.factorial : ℝ) / (q : ℝ) ^ n else 0 := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have hmap : Measure.map (fun x : ℝ ↦ (Real.sqrt q)⁻¹ * x) (ProbabilityTheory.gaussianReal 0 1) =
      ProbabilityTheory.gaussianReal 0 ⟨(q : ℝ)⁻¹, by positivity⟩ := by
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 2; rw [inv_pow, Real.sq_sqrt hq.le]
  have hcont : Continuous fun x : ℝ ↦ hermiteChebyshev q m x * hermiteChebyshev q n x := by
    simp only [hermiteChebyshev_def]
    exact (continuous_const.mul ((TauCeti.hermiteℝ m).continuous.comp
      (continuous_const.mul continuous_id))).mul
      (continuous_const.mul ((TauCeti.hermiteℝ n).continuous.comp
        (continuous_const.mul continuous_id)))
  rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  have hfun : (fun x : ℝ ↦
      hermiteChebyshev q m ((Real.sqrt q)⁻¹ * x) * hermiteChebyshev q n ((Real.sqrt q)⁻¹ * x)) =
      fun x : ℝ ↦ ((q : ℝ) ^ (-(m : ℝ) / 2) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        (Polynomial.aeval x (Polynomial.hermite m) *
          Polynomial.aeval x (Polynomial.hermite n)) := by
    ext x
    simp only [hermiteChebyshev_def, TauCeti.eval_hermiteℝ]
    rw [show Real.sqrt q * ((Real.sqrt q)⁻¹ * x) = x by field_simp [hsqrt_ne]]
    ring
  rw [hfun, integral_const_mul, TauCeti.integral_hermite_mul_hermite_gaussianReal]
  split_ifs with hmn
  · subst hmn
    rw [← Real.rpow_add hq, show -(m : ℝ) / 2 + -(m : ℝ) / 2 = -(m : ℝ) by ring,
      Real.rpow_neg hq.le, Real.rpow_natCast, inv_mul_eq_div]
  · simp

/-! ### 3. Limit Krawtchouk–Hermite Polynomials, Generating Function, and Scaling Limit -/

/-- The limiting multivariate Krawtchouk–Hermite polynomial $Q_l(\mathfrak{m}, (\theta_j); \infty)$
(`GaussianCircle21SPARevision.tex:1448-1454`, v1 `\label{logcalc:05b}`). -/
noncomputable def mvHermiteLimit (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℝ) : ℂ :=
  ∑ a ∈ Finset.piAntidiag Finset.univ (∑ k, l k),
    (∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ)) *
      (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))⁻¹ *
      mvKrawtchouk q (restrictNonzero a) (extendZero (∑ k, l k) l)

theorem mvHermiteLimit_def (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℝ) :
    mvHermiteLimit q l m =
      ∑ a ∈ Finset.piAntidiag Finset.univ (∑ k, l k),
        (∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ)) *
          (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))⁻¹ *
          mvKrawtchouk q (restrictNonzero a) (extendZero (∑ k, l k) l) := (rfl)

/-- Dual representation of `mvHermiteLimit` obtained via `mvKrawtchouk_duality` at $d = |l|$
(`GaussianCircle21SPARevision.tex:1441-1454`). -/
theorem mvHermiteLimit_eq_dual (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℝ) :
    mvHermiteLimit q l m =
      ∑ a ∈ Finset.piAntidiag Finset.univ (∑ k, l k),
        (∏ j : ZMod q, (hermiteChebyshev q (a j) (m j) : ℂ) / ((a j).factorial : ℂ)) *
          mvKrawtchouk q l a := by
  rw [mvHermiteLimit_def]
  refine Finset.sum_congr rfl fun a ha_mem ↦ ?_
  have ha : ∑ j : ZMod q, a j = ∑ k : {k : ZMod q // k ≠ 0}, l k :=
    (mem_piAntidiag_univ_iff a _).mp ha_mem
  have hdual := mvKrawtchouk_duality (q := q) (d := ∑ k, l k) ha le_rfl
  have hsub_a : ∑ k, l k - ∑ k : {k : ZMod q // k ≠ 0}, restrictNonzero a k = a 0 := by
    have hs := sum_zmod_ne_zero a
    simp only [restrictNonzero_apply] at *; omega
  have hfac_a : ((a 0).factorial : ℂ) *
      ∏ k : {k : ZMod q // k ≠ 0}, ((a k.1).factorial : ℂ) =
      ∏ j : ZMod q, ((a j).factorial : ℂ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod q))]
    congr 1
    exact (Finset.prod_bij
      (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)).symm
  rw [mvKrawtchoukScale_def, mvKrawtchoukScale_def] at hdual
  push_cast at hdual
  rw [inv_inv, inv_inv, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul,
    hsub_a, show (∏ k : {k : ZMod q // k ≠ 0}, ((restrictNonzero a k).factorial : ℂ)) =
      ∏ k : {k : ZMod q // k ≠ 0}, ((a k.1).factorial : ℂ) from
      Finset.prod_congr rfl fun k _ ↦ by simp [restrictNonzero_apply], hfac_a] at hdual
  have hd_ne : ((∑ k : {k : ZMod q // k ≠ 0}, l k).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcore : (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))⁻¹ *
        mvKrawtchouk q (restrictNonzero a) (extendZero (∑ k, l k) l) =
      (∏ j : ZMod q, ((a j).factorial : ℂ))⁻¹ * mvKrawtchouk q l a := by
    apply mul_left_cancel₀ hd_ne
    calc ((∑ k, l k).factorial : ℂ) * _ = (((∑ k, l k).factorial : ℂ) /
            ∏ k, ((l k).factorial : ℂ)) * _ := by ring
      _ = (((∑ k, l k).factorial : ℂ) / ∏ j : ZMod q, ((a j).factorial : ℂ)) *
            mvKrawtchouk q l a := hdual.symm
      _ = _ := by ring
  rw [mul_assoc, hcore, Finset.prod_div_distrib]; ring

/-- Limit generating function $G(\mathfrak{m}, w, (\theta_j); \infty)$
(`GaussianCircle21SPARevision.tex:1441-1447`). -/
noncomputable def mvHermiteLimitGenFun (q : ℕ) [NeZero q]
    (m : ZMod q → ℝ) (w : {k : ZMod q // k ≠ 0} → ℂ) : ℂ :=
  Complex.exp (-(1 / (2 * (q : ℂ))) *
      ∑ j : ZMod q, (∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j)) ^ 2 +
    ∑ j : ZMod q, (m j : ℂ) *
      ∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j))

theorem mvHermiteLimitGenFun_def (q : ℕ) [NeZero q]
    (m : ZMod q → ℝ) (w : {k : ZMod q // k ≠ 0} → ℂ) :
    mvHermiteLimitGenFun q m w =
      Complex.exp (-(1 / (2 * (q : ℂ))) *
          ∑ j : ZMod q, (∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j)) ^ 2 +
        ∑ j : ZMod q, (m j : ℂ) *
          ∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j)) := (rfl)

private noncomputable def absHermite : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | n + 2 => Polynomial.X * absHermite (n + 1) + Polynomial.C ((n + 1 : ℕ) : ℝ) * absHermite n

private lemma abs_aeval_hermite_le (n : ℕ) (x : ℝ) :
    |Polynomial.aeval x (Polynomial.hermite n)| ≤ Polynomial.eval |x| (absHermite n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [absHermite]
  | one => simp [absHermite]
  | more n ih0 ih1 =>
    rw [Polynomial.hermite_add_two, map_sub, map_mul, map_nsmul, Polynomial.aeval_X,
      nsmul_eq_mul]
    simp only [absHermite, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    calc |x * Polynomial.aeval x (Polynomial.hermite (n + 1)) -
          ((n + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite n)|
        ≤ |x * Polynomial.aeval x (Polynomial.hermite (n + 1))| +
            |((n + 1 : ℕ) : ℝ) * Polynomial.aeval x (Polynomial.hermite n)| := abs_sub _ _
      _ = |x| * |Polynomial.aeval x (Polynomial.hermite (n + 1))| +
            ((n + 1 : ℕ) : ℝ) * |Polynomial.aeval x (Polynomial.hermite n)| := by
          rw [abs_mul, abs_mul, Nat.abs_cast]
      _ ≤ |x| * (absHermite (n + 1)).eval |x| + ((n + 1 : ℕ) : ℝ) * (absHermite n).eval |x| := by
          gcongr

private lemma eval_absHermite_eq (n : ℕ) (r : ℝ) :
    ((Polynomial.eval r (absHermite n) : ℝ) : ℂ) =
      (-Complex.I) ^ n * Polynomial.aeval (Complex.I * r) (Polynomial.hermite n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [absHermite]
  | one => simp [absHermite]; ring_nf; simp [Complex.I_sq]
  | more n ih0 ih1 =>
    rw [Polynomial.hermite_add_two, map_sub, map_mul, map_nsmul, Polynomial.aeval_X, nsmul_eq_mul]
    simp only [absHermite, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
    push_cast
    rw [ih0, ih1]
    have hI2 : (-Complex.I) ^ 2 = -1 := by ring_nf; simp [Complex.I_sq]
    have hI1 : (-Complex.I) * Complex.I = 1 := by ring_nf; simp [Complex.I_sq]
    calc (r : ℂ) * ((-Complex.I) ^ (n + 1) * Polynomial.aeval (Complex.I * r)
            (Polynomial.hermite (n + 1))) +
          ((n : ℂ) + 1) * ((-Complex.I) ^ n * Polynomial.aeval (Complex.I * r)
            (Polynomial.hermite n))
        = (-Complex.I) ^ n * ((-Complex.I) * Complex.I) * (-Complex.I) * (r : ℂ) *
            Polynomial.aeval (Complex.I * r) (Polynomial.hermite (n + 1)) -
          ((n : ℂ) + 1) * ((-Complex.I) ^ n * (-Complex.I) ^ 2) *
            Polynomial.aeval (Complex.I * r) (Polynomial.hermite n) := by
          rw [hI1, hI2]; ring
      _ = (-Complex.I) ^ (n + 2) * (Complex.I * (r : ℂ) *
            Polynomial.aeval (Complex.I * r) (Polynomial.hermite (n + 1)) -
            ((n : ℂ) + 1) * Polynomial.aeval (Complex.I * r) (Polynomial.hermite n)) := by
          ring

private lemma hasSum_absHermite (r u : ℝ) :
    HasSum (fun n : ℕ ↦ (absHermite n).eval r * u ^ n / (n.factorial : ℝ))
      (Real.exp (r * u + u ^ 2 / 2)) := by
  have hgen := Polynomial.hasSum_hermite_generating_function (-Complex.I * r) (Complex.I * u)
  have hexp : (-Complex.I * (r : ℂ)) * (Complex.I * (u : ℂ)) - (Complex.I * (u : ℂ)) ^ 2 / 2 =
      ((r * u + u ^ 2 / 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]; ring
  rw [hexp, ← Complex.ofReal_exp] at hgen
  have hre := Complex.hasSum_re hgen
  simp only [Complex.ofReal_re] at hre
  refine hre.congr_fun fun n ↦ ?_
  have hterm : Polynomial.aeval (-Complex.I * (r : ℂ)) (Polynomial.hermite n) *
      (Complex.I * (u : ℂ)) ^ n / (n.factorial : ℂ) =
      (((absHermite n).eval r * u ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
    rw [show (-Complex.I * (r : ℂ)) = -(Complex.I * (r : ℂ)) by ring,
      Polynomial.hermite_aeval_neg]
    push_cast
    rw [eval_absHermite_eq,
      show ((-1 : ℂ) ^ n * Polynomial.aeval (Complex.I * r) (Polynomial.hermite n)) *
        (Complex.I * u) ^ n =
        ((-Complex.I) ^ n * Polynomial.aeval (Complex.I * r) (Polynomial.hermite n)) *
          (u : ℂ) ^ n by rw [mul_pow]; ring]
  rw [hterm, Complex.ofReal_re]

lemma summable_norm_hermiteChebyshev {q : ℕ} [NeZero q] (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun n : ℕ ↦ |hermiteChebyshev q n x| * u ^ n / (n.factorial : ℝ)) ∧
      ∑' n : ℕ, |hermiteChebyshev q n x| * u ^ n / (n.factorial : ℝ) ≤
        Real.exp (|x| * u + u ^ 2 / (2 * q)) := by
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsum := hasSum_absHermite (Real.sqrt q * |x|) (u / Real.sqrt q)
  have hle : ∀ n : ℕ, |hermiteChebyshev q n x| * u ^ n / (n.factorial : ℝ) ≤
      (absHermite n).eval (Real.sqrt q * |x|) * (u / Real.sqrt q) ^ n / (n.factorial : ℝ) := by
    intro n
    rw [hermiteChebyshev_def, rpow_neg_div_two_eq_inv_sqrt_pow, TauCeti.eval_hermiteℝ, abs_mul,
      abs_pow, abs_inv, abs_of_pos hsqrt_pos]
    have hmul : (Real.sqrt q)⁻¹ ^ n * |Polynomial.aeval (Real.sqrt q * x) (Polynomial.hermite n)| *
        u ^ n / (n.factorial : ℝ) =
        |Polynomial.aeval (Real.sqrt q * x) (Polynomial.hermite n)| *
          (u / Real.sqrt q) ^ n / (n.factorial : ℝ) := by rw [div_pow, inv_pow]; ring
    rw [hmul]
    have h1 := abs_aeval_hermite_le n (Real.sqrt q * x)
    rw [abs_mul, abs_of_pos hsqrt_pos] at h1
    gcongr
  have hsumm : Summable (fun n : ℕ ↦ |hermiteChebyshev q n x| * u ^ n / (n.factorial : ℝ)) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle hsum.summable
  refine ⟨hsumm, ?_⟩
  have htsum := hsumm.tsum_le_tsum hle hsum.summable
  rw [hsum.tsum_eq] at htsum
  have hexp : Real.sqrt q * |x| * (u / Real.sqrt q) + (u / Real.sqrt q) ^ 2 / 2 =
      |x| * u + u ^ 2 / (2 * q) := by
    rw [div_pow, Real.sq_sqrt hq.le]; field_simp [hsqrt_pos.ne']
  rwa [hexp] at htsum

private lemma polynomial_coeff_mul_of_natDegree_le {R : Type*} [Semiring R]
    {p q : Polynomial R} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).coeff (m + n) = p.coeff m * q.coeff n := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (m, n)]
  · rintro ⟨i, j⟩ hij hne
    rcases lt_or_gt_of_ne (fun him : i = m ↦ hne (Prod.ext him (by
      rw [Finset.mem_antidiagonal] at hij; omega))) with hlt | hgt
    · have hj : n < j := by rw [Finset.mem_antidiagonal] at hij; omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt hj), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt), zero_mul]
  · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : m + n = m + n)) hnot

private lemma polynomial_natDegree_one_add_C_mul_X_pow {R : Type*} [CommRing R] (r : R) (n : ℕ) :
    ((1 + Polynomial.C r * Polynomial.X) ^ n).natDegree ≤ n ∧
      ((1 + Polynomial.C r * Polynomial.X) ^ n).coeff n = r ^ n := by
  have h1 : (1 + Polynomial.C r * Polynomial.X).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_mul_le).trans (by simp [Polynomial.natDegree_X_le])
  have hc1 : (1 + Polynomial.C r * Polynomial.X).coeff 1 = r := by
    simp [Polynomial.coeff_one]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add ih.1 h1), ?_⟩
    rw [polynomial_coeff_mul_of_natDegree_le ih.1 h1, ih.2, hc1, pow_succ]

private lemma polynomial_coeff_prod_of_natDegree_le {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → Polynomial R) (d : ι → ℕ)
    (hd : ∀ i ∈ s, (f i).natDegree ≤ d i) :
    (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, f i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (f i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ihs := ih fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have hda := hd a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨(Polynomial.natDegree_mul_le).trans (Nat.add_le_add hda ihs.1), ?_⟩
    rw [polynomial_coeff_mul_of_natDegree_le hda ihs.1, ihs.2, Finset.prod_insert ha]

lemma prod_linear_eq_sum_mvKrawtchouk {q : ℕ} [NeZero q]
    (a : ZMod q → ℕ) (w : {k : ZMod q // k ≠ 0} → ℂ) :
    (∏ j : ZMod q, (∑ k : {k : ZMod q // k ≠ 0}, w k * rootOfUnityPow q (k.1 * j)) ^ (a j)) =
      ∑ l ∈ Finset.piAntidiag Finset.univ (∑ j : ZMod q, a j),
        mvKrawtchouk q l a * ∏ k : {k : ZMod q // k ≠ 0}, w k ^ (l k) := by
  classical
  let σ := {k : ZMod q // k ≠ 0}
  let L : ZMod q → ℂ := fun j ↦ ∑ k : σ, w k * rootOfUnityPow q (k.1 * j)
  let d : ℕ := ∑ j : ZMod q, a j
  let ψ : MvPolynomial σ ℂ →ₐ[ℂ] Polynomial ℂ :=
    MvPolynomial.aeval (fun k : σ ↦ Polynomial.C (w k) * Polynomial.X)
  have hψ_mon : ∀ (s : σ →₀ ℕ) (c : ℂ),
      ψ (MvPolynomial.monomial s c) =
        Polynomial.C (c * ∏ k : σ, w k ^ (s k)) * Polynomial.X ^ (∑ k : σ, s k) := by
    intro s c
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Polynomial.algebraMap_eq]
    have hs : Finsupp.prod s (fun n e ↦ (MvPolynomial.X n : MvPolynomial σ ℂ) ^ e) =
        ∏ k : σ, (MvPolynomial.X k : MvPolynomial σ ℂ) ^ (s k) :=
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
    rw [hs, map_prod]
    simp_rw [map_pow, ψ, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib, ← map_pow,
      ← map_prod, Finset.prod_pow_eq_pow_sum, ← mul_assoc, ← map_mul]
  have hψ_kraw : (ψ (krawtchoukGenFun q a)).coeff d = ∏ j : ZMod q, L j ^ (a j) := by
    rw [krawtchoukGenFun_def, map_prod]
    have hfac : (∏ j : ZMod q,
        ψ ((1 + ∑ k : σ, MvPolynomial.X k * MvPolynomial.C (rootOfUnityPow q (k.1 * j))) ^
          (a j))) = ∏ j : ZMod q, (1 + Polynomial.C (L j) * Polynomial.X) ^ (a j) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [map_pow, map_add, map_one, map_sum]
      congr 2; rw [show Polynomial.C (L j) = ∑ k : σ, Polynomial.C (w k *
          rootOfUnityPow q (k.1 * j)) by simp [L, map_sum], Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [ψ, Polynomial.algebraMap_eq]; ring
    rw [hfac]
    have hprod := polynomial_coeff_prod_of_natDegree_le Finset.univ
      (fun j : ZMod q ↦ (1 + Polynomial.C (L j) * Polynomial.X) ^ (a j)) a
      fun j _ ↦ (polynomial_natDegree_one_add_C_mul_X_pow (L j) (a j)).1
    rw [show d = ∑ j : ZMod q, a j from rfl, hprod.2]
    exact Finset.prod_congr rfl fun j _ ↦ (polynomial_natDegree_one_add_C_mul_X_pow (L j) (a j)).2
  rw [← hψ_kraw]
  set p := krawtchoukGenFun q a
  conv_lhs =>
    rw [p.as_sum, map_sum ψ, ← Polynomial.lcoeff_apply (R := ℂ) d, map_sum (Polynomial.lcoeff ℂ d)]
  have hterm : ∀ s ∈ p.support,
      Polynomial.lcoeff ℂ d (ψ (MvPolynomial.monomial s (p.coeff s))) =
        if d = ∑ k : σ, s k then p.coeff s * ∏ k : σ, w k ^ (s k) else 0 := by
    intro s _
    rw [hψ_mon, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hds : d = ∑ k : σ, s k <;> simp [hds]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hsub : (p.support.filter fun s ↦ d = ∑ k : σ, s k) ⊆
      (Finset.piAntidiag Finset.univ d).image Finsupp.equivFunOnFinite.symm := by
    intro s hs
    have hs' := Finset.mem_filter.mp hs
    exact Finset.mem_image.mpr ⟨⇑s, (mem_piAntidiag_univ_iff (⇑s) d).mpr hs'.2.symm,
      Finsupp.equivFunOnFinite.symm_apply_apply s⟩
  have hzero : ∀ s ∈ (Finset.piAntidiag Finset.univ d).image Finsupp.equivFunOnFinite.symm,
      s ∉ p.support.filter (fun s ↦ d = ∑ k : σ, s k) →
      p.coeff s * ∏ k : σ, w k ^ (s k) = 0 := by
    intro s hs hnot
    rcases Finset.mem_image.mp hs with ⟨l, hl, rfl⟩
    have hl' : d = ∑ k : σ, (Finsupp.equivFunOnFinite.symm l : σ → ℕ) k :=
      ((mem_piAntidiag_univ_iff l d).mp hl).symm
    have hns : Finsupp.equivFunOnFinite.symm l ∉ p.support :=
      fun hmem ↦ hnot (Finset.mem_filter.mpr ⟨hmem, hl'⟩)
    simp [MvPolynomial.notMem_support_iff.mp hns]
  rw [Finset.sum_subset hsub hzero, Finset.sum_image
    (fun x _ y _ h ↦ Finsupp.equivFunOnFinite.symm.injective h)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [p, mvKrawtchouk_def]; rfl

end

end Papers.arxiv_2602_19469
