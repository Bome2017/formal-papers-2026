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

public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2602_19469.CentralLimitBiorthogonality
public import Papers.arxiv_2602_19469.CentralLimitField
public import Papers.arxiv_2602_19469.CentralLimitTransforms
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.LimitPolynomials
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Fourier Transform of the Central Limit Gaussian Field

Formalizes the characteristic function of the nonsingular multinomial limit density, the
$L^2(P)$ Fourier-transformed limit Gaussian field
(`Proposition \ref{gftransform:00}`), modewise and double Fourier transform identities,
and the point-process covariance formula from Subsection 4.5
(`GaussianCircle21SPARevision.tex`, lines 1611–1690) of
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ProbabilityTheory ENNReal ComplexConjugate Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Convexity

public section

attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-! ### 4. Fourier Transform of the Limit Field (`gftransform:00`, `complexcov:000`, `mgf:256`) -/

/-- **Equation `mgf:256` (`GaussianCircle21SPARevision.tex:1646-1651`)**: characteristic function of
the nonsingular multinomial CLT density $\varphi(\mathfrak{m}_+; q)$. -/
theorem charFun_multinomialPlus_eq {q : ℕ} [NeZero q]
    (ω : {k : ZMod q // k ≠ 0} → ℝ) :
    ∫ mPlus : EuclideanSpace ℝ {k : ZMod q // k ≠ 0},
        Complex.exp (Complex.I * ∑ a : {k : ZMod q // k ≠ 0}, (ω a : ℂ) * (mPlus a : ℂ)) *
          (limitDensity q mPlus : ℂ) =
      Complex.exp (-(1 / (2 * (q : ℂ))) *
        ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
          ((if a = b then (1 : ℂ) else 0) - 1 / (q : ℂ)) * (ω a : ℂ) * (ω b : ℂ)) := by
  have hrew : (fun mPlus : EuclideanSpace ℝ {k : ZMod q // k ≠ 0} ↦
        Complex.exp (Complex.I * ∑ a, (ω a : ℂ) * (mPlus a : ℂ)) *
          (limitDensity q mPlus : ℂ)) =
      fun mPlus ↦ TauCeti.Probability.multivariateGaussianPDFReal 0 (multinomialPlusCov q) mPlus •
        Complex.exp (Complex.I * ((⟪WithLp.toLp 2 ω, mPlus⟫_ℝ : ℝ) : ℂ)) := by
    ext mPlus
    rw [limitDensity_eq_multivariateGaussianPDFReal q mPlus, Complex.real_smul, mul_comm]
    congr 2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hrew, ← TauCeti.Probability.integral_withDensity_ofReal
      (TauCeti.Probability.measurable_multivariateGaussianPDFReal 0
        (multinomialPlusCov q)).aemeasurable
      (Filter.Eventually.of_forall fun x ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 (multinomialPlusCov q) x)]
  have hdens_eq : (volume : Measure (EuclideanSpace ℝ {k : ZMod q // k ≠ 0})).withDensity
      (fun x ↦ ENNReal.ofReal
        (TauCeti.Probability.multivariateGaussianPDFReal 0 (multinomialPlusCov q) x)) =
      ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity (posDef_multinomialPlusCov q) 0,
      TauCeti.Probability.multivariateGaussianPDF_def]
  rw [hdens_eq]
  have hcf : (∫ mPlus : EuclideanSpace ℝ {k : ZMod q // k ≠ 0},
        Complex.exp (Complex.I * ((⟪WithLp.toLp 2 ω, mPlus⟫_ℝ : ℝ) : ℂ))
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
        (WithLp.toLp 2 ω) := by
    rw [charFun_apply]
    refine integral_congr_ae (Filter.Eventually.of_forall fun mPlus ↦ ?_)
    dsimp only; rw [real_inner_comm (WithLp.toLp 2 ω) mPlus, mul_comm Complex.I]
  rw [hcf, ProbabilityTheory.charFun_multivariateGaussian (posSemidef_multinomialPlusCov q)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1; simp only [dotProduct, Matrix.mulVec, multinomialPlusCov_apply]
  have hR : -(∑ a, ω a * ∑ b, 1 / (q : ℝ) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) * ω b) / 2 =
      -(1 / (2 * (q : ℝ))) *
        ∑ a, ∑ b, ((if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) * ω a * ω b := by
    calc -(∑ a, ω a * ∑ b, 1 / (q : ℝ) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) * ω b) / 2
        = ∑ a, -(ω a * ∑ b, 1 / (q : ℝ) * ((if a = b then 1 else 0) - 1 / (q : ℝ)) * ω b) / 2 := by
            rw [← Finset.sum_neg_distrib, Finset.sum_div]
      _ = ∑ a, -(1 / (2 * (q : ℝ))) *
            ∑ b, ((if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) * ω a * ω b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
            refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
      _ = _ := by rw [← Finset.mul_sum]
  have hite (a b : {k : ZMod q // k ≠ 0}) :
      ((if a = b then (1 : ℝ) else 0 : ℝ) : ℂ) = if a = b then 1 else 0 := by
    split_ifs <;> simp
  have hC : -(↑(∑ x, ω x * ∑ x_1, (1 / (q : ℝ)) *
        ((if x = x_1 then (1 : ℝ) else 0) - 1 / (q : ℝ)) * ω x_1) / (2 : ℂ)) =
      (((-(∑ a, ω a * ∑ b, 1 / (q : ℝ) * ((if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) * ω b) /
        2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat, neg_div]
  rw [hC, hR]
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, Complex.ofReal_sum, Complex.ofReal_sub, hite]

private lemma half_nb_weight_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (t : ℕ) :
    0 ≤ TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t := by
  rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by norm_num)]
  have hmc : 0 ≤ (Ring.multichoose (1 / 2 : ℝ) t : ℝ) := by
    have hpoch : ∀ n : ℕ, 0 ≤ (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := fun n ↦ by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_natCast]
        exact mul_nonneg ih (by positivity)
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) t
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
    have hpos : (0 : ℝ) < t.factorial := Nat.cast_pos.mpr (Nat.factorial_pos t)
    nlinarith [hpoch t]
  exact mul_nonneg (mul_nonneg hmc (Real.rpow_nonneg (sub_pos.mpr hα1).le _))
    (pow_nonneg (by linarith) t)

private lemma norm_inv_sqrt_resolvent_le_one (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ‖(1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ))‖ ≤
      1 := by
  rw [← tsum_negativeBinomialWeight_deFinettiKappa q μ (by norm_num : (0 : ℝ) < 1 / 2) hα0 hα1 l]
  have hC1 := tsum_negativeBinomialWeight_mul_pow (by norm_num : (0 : ℝ) < 1 / 2) hα0 hα1
    (by simp : ‖(1 : ℂ)‖ ≤ 1)
  have hα_lt : ‖(α : ℂ)‖ < 1 := by simp [Complex.norm_real, Real.norm_of_nonneg hα0, hα1]
  have hs_base := (TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one
    (r := ((1 / 2 : ℝ) : ℂ)) hα_lt).summable.mul_left ((Real.rpow (1 - α) (1 / 2) : ℝ) : ℂ)
  have hs : Summable fun t : ℕ ↦
      ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) :=
    hs_base.congr fun k ↦ by
      have hhalf : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
      have hmc : ((Ring.multichoose (1 / 2 : ℝ) k : ℝ) : ℂ) = Ring.multichoose (1 / 2 : ℂ) k := by
        simpa only [RingHom.coe_coe, Complex.ofRealHom_eq_coe, hhalf] using
          Ring.map_multichoose Complex.ofRealHom (1 / 2 : ℝ) k
      rw [TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by norm_num), sub_sub_cancel,
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, hmc, hhalf]
      ring
  have hsum_one : ∑' t : ℕ,
      TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t = 1 := by
    have hre := congrArg Complex.re hC1
    simp only [one_pow, mul_one, sub_self, mul_zero, add_zero, Complex.one_cpow,
      Complex.one_re] at hre
    have hmap := Complex.reCLM.map_tsum hs
    simp only [Complex.reCLM_apply, Complex.ofReal_re] at hmap
    exact hmap.symm.trans hre
  have hprob : Summable fun t : ℕ ↦
      TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t :=
    (Complex.reCLM.summable hs).congr fun _ ↦ by rw [Complex.reCLM_apply, Complex.ofReal_re]
  have hterm_le (t : ℕ) :
      ‖((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
        (deFinettiKappa q μ l) ^ t‖ ≤
        TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t := by
    have hw_nn := half_nb_weight_nonneg hα0 hα1 t
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hw_nn, norm_pow]
    exact mul_le_of_le_one_right hw_nn
      (pow_le_one₀ (norm_nonneg _) (norm_deFinettiKappa_le_one q μ l))
  have hbd : Summable fun t : ℕ ↦
      ‖((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
        (deFinettiKappa q μ l) ^ t‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hprob
  calc ‖∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
        (deFinettiKappa q μ l) ^ t‖
      ≤ ∑' t : ℕ, ‖((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
          (deFinettiKappa q μ l) ^ t‖ := norm_tsum_le_tsum_norm hbd
    _ ≤ ∑' t : ℕ, TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t :=
        Summable.tsum_le_tsum hterm_le hbd hprob
    _ = 1 := hsum_one

/-- Fourier-transformed limit Gaussian field $\widehat{g}_\omega((\theta_j))$ in $L^2(P)$,
constructed unconditionally for all $\alpha \in [0, 1)$, all probability measures $\mu$ on
`StdSimplex ℝ (ZMod q)`, and all $\omega \in \mathbb{R}^{q-1}$ (`Proposition \ref{gftransform:00}`,
`GaussianCircle21SPARevision.tex:1612-1628`). -/
noncomputable def transformedLimitFieldLp (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    (ω : {k : ZMod q // k ≠ 0} → ℝ) : Lp ℂ 2 P :=
  charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) •
    ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
      ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
        ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
            (Real.sqrt ((l k).factorial : ℝ) : ℂ))) •
        (hg_mem l).toLp (fun ω' ↦ (g l ω' : ℂ))

theorem transformedLimitFieldLp_def (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P) :
    transformedLimitFieldLp q α μ g hg_mem = fun ω ↦
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) •
        ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
          ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
            ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
            ∏ k : {k : ZMod q // k ≠ 0},
              ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
                (Real.sqrt ((l k).factorial : ℝ) : ℂ))) •
            (hg_mem l).toLp (fun ω' ↦ (g l ω' : ℂ)) := (rfl)

@[simp]
theorem transformedLimitFieldLp_apply (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    (ω : {k : ZMod q // k ≠ 0} → ℝ) :
    transformedLimitFieldLp q α μ g hg_mem ω =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) •
        ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
          ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
            ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
            ∏ k : {k : ZMod q // k ≠ 0},
              ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
                (Real.sqrt ((l k).factorial : ℝ) : ℂ))) •
            (hg_mem l).toLp (fun ω' ↦ (g l ω' : ℂ)) := (rfl)

/-- Unconditional $L^2(P)$ `HasSum` expansion for `transformedLimitFieldLp`. -/
theorem hasSum_transformedLimitFieldLp (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (ω : {k : ZMod q // k ≠ 0} → ℝ) :
    HasSum (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
        (charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
            (WithLp.toLp 2 ω) *
          ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
            ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
            ∏ k : {k : ZMod q // k ≠ 0},
              ((∑ j : {k : ZMod q // k ≠ 0},
                (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
                (Real.sqrt ((l k).factorial : ℝ) : ℂ)))) •
          (hg_mem l).toLp (fun ω' ↦ (g l ω' : ℂ)))
      (transformedLimitFieldLp q α μ g hg_mem ω) := by
  let Φ : ℂ := charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
    (WithLp.toLp 2 ω)
  let c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l ↦
    (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
      ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
      ∏ k : {k : ZMod q // k ≠ 0},
        ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
          (Real.sqrt ((l k).factorial : ℝ) : ℂ))
  let s : {k : ZMod q // k ≠ 0} → ℝ := fun k ↦
    ‖(Complex.I / (q : ℂ)) *
      ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)‖ ^ 2
  have hsq_c : Summable fun l : {k : ZMod q // k ≠ 0} → ℕ ↦ ‖c l‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun l ↦ ?_)
      (summable_pi_prod_div_factorial s)
    have hw := norm_inv_sqrt_resolvent_le_one q μ hα0 hα1 l
    have hrewrite : c l =
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
          ∏ k : {k : ZMod q // k ≠ 0},
            (((Complex.I / (q : ℂ)) *
              ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
              (Real.sqrt ((l k).factorial : ℝ) : ℂ)) := by
      simp only [c, div_eq_mul_inv, Finset.prod_mul_distrib, mul_pow, Finset.prod_pow_eq_pow_sum]
      ring
    rw [hrewrite, norm_mul, mul_pow]
    calc ‖(1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ))‖ ^ 2 *
          ‖∏ k : {k : ZMod q // k ≠ 0},
            (((Complex.I / (q : ℂ)) *
              ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
              (Real.sqrt ((l k).factorial : ℝ) : ℂ))‖ ^ 2
        ≤ 1 ^ 2 * ∏ k : {k : ZMod q // k ≠ 0}, (s k) ^ (l k) / ((l k).factorial : ℝ) := by
          gcongr; rw [norm_prod, ← Finset.prod_pow]
          refine (Finset.prod_congr rfl fun k _ ↦ ?_).le
          rw [norm_div, norm_pow, div_pow, Complex.norm_real,
            Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
            pow_right_comm]
      _ = _ := by rw [one_pow, one_mul]
  have hfam := (orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem).orthogonalFamily
  have hs := ((hfam.summable_iff_norm_sq_summable c).mpr hsq_c).hasSum.const_smul Φ
  rw [transformedLimitFieldLp_apply]
  exact hs.congr_fun fun l ↦ by
    change _ • (hg_mem l).toLp _ = Φ • ((c l) • (hg_mem l).toLp _)
    rw [smul_smul]

/-- `transformedLimitFieldLp` has mean zero (`Proposition \ref{gftransform:00}`). -/
theorem integral_transformedLimitFieldLp (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (ω : {k : ZMod q // k ≠ 0} → ℝ) :
    ∫ ω', transformedLimitFieldLp q α μ g hg_mem ω ω' ∂P = 0 := by
  let oneLp : Lp ℂ 2 P := (memLp_const (1 : ℂ)).toLp (fun _ ↦ (1 : ℂ))
  have hint_eq : (∫ ω', transformedLimitFieldLp q α μ g hg_mem ω ω' ∂P) =
      ⟪oneLp, transformedLimitFieldLp q α μ g hg_mem ω⟫_ℂ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp] with ω' h1
    rw [h1, RCLike.inner_apply, map_one, mul_one]
  rw [hint_eq]
  have hs := ContinuousLinearMap.hasSum (innerSL ℂ oneLp)
    (hasSum_transformedLimitFieldLp q hg_ind hg_law hg_mem hα0 hα1 μ ω)
  have hzero (a : ℂ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
      ⟪oneLp, a • (hg_mem l).toLp (fun ω' ↦ (g l ω' : ℂ))⟫_ℂ = 0 := by
    rw [inner_smul_right, L2.inner_def]
    have hrew : (fun ω' ↦ ⟪oneLp ω', (hg_mem l).toLp (fun ω' ↦ (g l ω' : ℂ)) ω'⟫_ℂ) =ᵐ[P]
        fun ω' ↦ (g l ω' : ℂ) := by
      filter_upwards [(memLp_const (1 : ℂ)).coeFn_toLp, (hg_mem l).coeFn_toLp] with ω' h1 h2
      rw [h1, h2, RCLike.inner_apply, map_one, mul_one]
    rw [integral_congr_ae hrew, integral_complex_ofReal, (hg_law l).integral_eq,
      ProbabilityTheory.integral_id_gaussianReal, Complex.ofReal_zero, mul_zero]
  have huniq := (hs.congr_fun fun l ↦ by
    rw [innerSL_apply_apply]
    exact (hzero _ l).symm).unique hasSum_zero
  rw [innerSL_apply_apply] at huniq
  exact huniq

private lemma charFun_multinomialLimit_ext_eq (q : ℕ) [NeZero q]
    (v : {k : ZMod q // k ≠ 0} → ℝ) :
    charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))
        (WithLp.toLp 2 (fun j : ZMod q ↦ if hj : j = 0 then 0 else v ⟨j, hj⟩)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
        (WithLp.toLp 2 v) := by
  rw [ProbabilityTheory.charFun_multivariateGaussian (posSemidef_multinomialLimitCov q),
    ProbabilityTheory.charFun_multivariateGaussian (posSemidef_multinomialPlusCov q)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 2; simp only [dotProduct, Matrix.mulVec, multinomialLimitCov_apply,
    multinomialPlusCov_apply]
  have hsum : (∑ a : ZMod q, (if ha : a = 0 then (0 : ℝ) else v ⟨a, ha⟩) * ∑ b : ZMod q,
        1 / (q : ℝ) * ((if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
          (if hb : b = 0 then (0 : ℝ) else v ⟨b, hb⟩)) =
      ∑ a : {k : ZMod q // k ≠ 0}, v a * ∑ b : {k : ZMod q // k ≠ 0},
        1 / (q : ℝ) * ((if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) * v b := by
    rw [sum_zmod_ne_zero (fun a ↦ (if ha : a = 0 then (0 : ℝ) else v ⟨a, ha⟩) * ∑ b : ZMod q,
      1 / (q : ℝ) * ((if a = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
        (if hb : b = 0 then (0 : ℝ) else v ⟨b, hb⟩))]
    simp only [↓reduceDIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [a.2, ↓reduceDIte]; congr 1
    rw [sum_zmod_ne_zero (fun b ↦ 1 / (q : ℝ) *
      ((if a.1 = b then (1 : ℝ) else 0) - 1 / (q : ℝ)) *
      (if hb : b = 0 then (0 : ℝ) else v ⟨b, hb⟩))]
    simp only [↓reduceDIte, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [b.2, Subtype.ext_iff]
  exact congrArg (fun x : ℝ ↦ (x : ℂ) / 2) hsum

private lemma sum_extNonzero_mul_x (q : ℕ) [NeZero q] (v : {k : ZMod q // k ≠ 0} → ℝ)
    (x : EuclideanSpace ℝ (ZMod q)) :
    ∑ j : {k : ZMod q // k ≠ 0}, (v j : ℂ) * (x j.1 : ℂ) =
      ∑ j : ZMod q, ((if hj : j = 0 then 0 else v ⟨j, hj⟩ : ℝ) : ℂ) * (x j : ℂ) := by
  rw [sum_zmod_ne_zero (fun j ↦ ((if hj : j = 0 then 0 else v ⟨j, hj⟩ : ℝ) : ℂ) * (x j : ℂ))]
  simp only [↓reduceDIte, Complex.ofReal_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

private lemma sum_extNonzero_root (q : ℕ) [NeZero q] (v : {k : ZMod q // k ≠ 0} → ℝ) (m : ZMod q) :
    ∑ j : ZMod q, ((if hj : j = 0 then 0 else v ⟨j, hj⟩ : ℝ) : ℂ) * rootOfUnityPow q (m * j) =
      ∑ j : {k : ZMod q // k ≠ 0}, (v j : ℂ) * rootOfUnityPow q (m * j.1) := by
  rw [sum_zmod_ne_zero (fun j ↦ ((if hj : j = 0 then 0 else v ⟨j, hj⟩ : ℝ) : ℂ) *
    rootOfUnityPow q (m * j))]
  simp only [↓reduceDIte, Complex.ofReal_zero, zero_mul, zero_add]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]

private lemma integral_cexp_I_mul_mvHermiteLimit_ext (q : ℕ) [NeZero q]
    (ω : {k : ZMod q // k ≠ 0} → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (∫ x : EuclideanSpace ℝ (ZMod q),
      Complex.exp (Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * (x j.1 : ℂ)) *
        mvHermiteLimit q l x
      ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) *
        ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ a : {k : ZMod q // k ≠ 0}, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k) /
            ((l k).factorial : ℂ)) := by
  simp_rw [sum_extNonzero_mul_x q ω]
  rw [integral_cexp_I_mul_mvHermiteLimit, charFun_multinomialLimit_ext_eq q ω]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2
  exact sum_extNonzero_root q ω k.1

/-- Modewise single-density Fourier transform matching `gftransform:00` via
`integral_cexp_I_mul_mvHermiteLimit`. -/
theorem integral_cexp_I_mul_limitField_mode (q : ℕ) [NeZero q]
    {α : ℝ} (μ : Measure (StdSimplex ℝ (ZMod q)))
    (ω : {k : ZMod q // k ≠ 0} → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    ∫ x : EuclideanSpace ℝ (ZMod q),
        Complex.exp (Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * (x j.1 : ℂ)) *
          ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
            (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
            mvHermiteLimit q l x)
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) *
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
        ((Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
            (Real.sqrt ((l k).factorial : ℝ) : ℂ)) := by
  have hrew : (fun x : EuclideanSpace ℝ (ZMod q) ↦
        Complex.exp (Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * (x j.1 : ℂ)) *
          ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
            (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
            mvHermiteLimit q l x)) =
      fun x : EuclideanSpace ℝ (ZMod q) ↦
        ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ)) *
          (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ)) *
        (Complex.exp (Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * (x j.1 : ℂ)) *
          mvHermiteLimit q l x) := by ext x; ring
  rw [hrew, integral_const_mul, integral_cexp_I_mul_mvHermiteLimit_ext]
  have hprod_sqrt :
      (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
            ((l k).factorial : ℂ)) =
      ∏ k : {k : ZMod q // k ≠ 0},
        ((∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
          (Real.sqrt ((l k).factorial : ℝ) : ℂ)) := by
    have hsqrt_prod : (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) =
        ∏ k : {k : ZMod q // k ≠ 0}, (Real.sqrt ((l k).factorial : ℝ) : ℂ) := by
      rw [Real.sqrt_prod _ fun _ _ ↦ Nat.cast_nonneg _, Complex.ofReal_prod]
    have hfac_eq (k : {k : ZMod q // k ≠ 0}) : ((l k).factorial : ℂ) =
        (Real.sqrt ((l k).factorial : ℝ) : ℂ) * (Real.sqrt ((l k).factorial : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    have hne (k : {k : ZMod q // k ≠ 0}) : (Real.sqrt ((l k).factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
        (Nat.cast_pos.mpr (Nat.factorial_pos _))).ne'
    rw [hsqrt_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_; rw [hfac_eq k]; field_simp [hne k]
  rw [← hprod_sqrt]; ring

private lemma star_charFun_multinomialPlus (q : ℕ) [NeZero q]
    (ψ : {k : ZMod q // k ≠ 0} → ℝ) :
    star (charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
        (WithLp.toLp 2 ψ)) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
        (WithLp.toLp 2 (-ψ)) := by
  rw [ProbabilityTheory.charFun_multivariateGaussian (posSemidef_multinomialPlusCov q),
    ProbabilityTheory.charFun_multivariateGaussian (posSemidef_multinomialPlusCov q)]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Complex.star_def,
    ← Complex.exp_conj]
  congr 1
  have hneg : ((-ψ) ⬝ᵥ (multinomialPlusCov q).mulVec (-ψ)) =
      (ψ ⬝ᵥ (multinomialPlusCov q).mulVec ψ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.neg_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc -ψ a * ∑ x : {k : ZMod q // k ≠ 0}, multinomialPlusCov q a x * -ψ x
        = -(ψ a * ∑ x, -(multinomialPlusCov q a x * ψ x)) := by
            simp only [neg_mul, mul_neg]
      _ = ψ a * ∑ x, multinomialPlusCov q a x * ψ x := by
            rw [Finset.sum_neg_distrib, mul_neg, neg_neg]
  rw [map_neg, map_div₀, map_ofNat, Complex.conj_ofReal, hneg]

private lemma continuous_simplexCharFun_weights' (q : ℕ) [NeZero q] (k : ZMod q) :
    Continuous (fun p : StdSimplex ℝ (ZMod q) ↦ simplexCharFun q p.weights k) := by
  simp only [simplexCharFun_def]
  induction (Finset.univ : Finset (ZMod q)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact ((Complex.continuous_ofReal.comp ((continuous_apply j).comp
      (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (ZMod q)).continuous)).mul
      continuous_const).add ih

private lemma tsum_integral_prod_cexp_eq {q : ℕ} [NeZero q] {ΩY : Type*} [MeasurableSpace ΩY]
    {PY : Measure ΩY} [IsProbabilityMeasure PY] (Y : ΩY → ZMod q → ℂ)
    (hY_meas : ∀ k : {k : ZMod q // k ≠ 0}, Measurable fun y ↦ Y y k.1)
    {C : ℝ} (hY_bd : ∀ (y : ΩY) (k : {k : ZMod q // k ≠ 0}), ‖Y y k.1‖ ≤ C)
    (S : {k : ZMod q // k ≠ 0} → ℂ) :
    ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
        (∫ y : ΩY, ∏ k : {k : ZMod q // k ≠ 0}, (Y y k.1) ^ (l k) ∂PY) *
          ∏ k : {k : ZMod q // k ≠ 0}, (S k ^ (l k) / ((l k).factorial : ℂ)) =
      ∫ y : ΩY, Complex.exp (∑ k : {k : ZMod q // k ≠ 0}, Y y k.1 * S k) ∂PY := by
  let F : ({k : ZMod q // k ≠ 0} → ℕ) → ΩY → ℂ := fun l y ↦
    ∏ k : {k : ZMod q // k ≠ 0}, (Y y k.1 * S k) ^ (l k) / ((l k).factorial : ℂ)
  have hF_meas (l : {k : ZMod q // k ≠ 0} → ℕ) : AEStronglyMeasurable (F l) PY :=
    (Finset.measurable_prod Finset.univ fun k _ ↦
      (((hY_meas k).mul_const _).pow_const _).div_const _).aestronglyMeasurable
  let C' : ℝ := max C 0
  have hF_bd (l : {k : ZMod q // k ≠ 0} → ℕ) (y : ΩY) :
      ‖F l y‖ ≤ ∏ k : {k : ZMod q // k ≠ 0}, (C' * ‖S k‖) ^ (l k) / ((l k).factorial : ℝ) := by
    rw [norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    rw [norm_div, norm_pow, Complex.norm_natCast, norm_mul]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right ((hY_bd y k).trans (le_max_left _ _)) (norm_nonneg _)) _)
      (Nat.cast_nonneg _)
  have hswap := hasSum_integral_of_dominated_convergence (F := F)
    (fun l _ ↦ ∏ k : {k : ZMod q // k ≠ 0}, (C' * ‖S k‖) ^ (l k) / ((l k).factorial : ℝ))
    hF_meas (fun l ↦ ae_of_all _ fun y ↦ hF_bd l y)
    (ae_of_all _ fun _ ↦ summable_pi_prod_div_factorial (fun k ↦ C' * ‖S k‖))
    (integrable_const _)
    (ae_of_all _ fun y ↦ by
      have hpi := (hasSum_pi_prod_of_hasSum
        (fun (k : {k : ZMod q // k ≠ 0}) (n : ℕ) ↦ (Y y k.1 * S k) ^ n / (n.factorial : ℂ))
        (fun k ↦ Complex.exp (Y y k.1 * S k))
        (fun k ↦ by simpa [Complex.exp_eq_exp_ℂ] using
          NormedSpace.expSeries_div_hasSum_exp (Y y k.1 * S k))
        (fun k ↦ (Real.summable_pow_div_factorial ‖Y y k.1 * S k‖).congr fun n ↦ by
          rw [norm_div, norm_pow, Complex.norm_natCast])).1
      rwa [← Complex.exp_sum] at hpi)
  rw [← hswap.tsum_eq]
  refine tsum_congr fun l ↦ ?_
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [F]; rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]

private noncomputable def fourierBilinearKernel (q : ℕ) [NeZero q]
    (ω ψ : {k : ZMod q // k ≠ 0} → ℝ) (k : {k : ZMod q // k ≠ 0}) : ℂ :=
  (1 / (q : ℂ) ^ 2) * ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
    (ω a : ℂ) * (ψ b : ℂ) * rootOfUnityPow q (k.1 * a.1) * rootOfUnityPow q (-(k.1 * b.1))

private lemma fourierBilinearKernel_eq (q : ℕ) [NeZero q]
    (ω ψ : {k : ZMod q // k ≠ 0} → ℝ) (k : {k : ZMod q // k ≠ 0}) :
    fourierBilinearKernel q ω ψ k = (1 / (q : ℂ) ^ 2) *
      ((∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) *
        (∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1)))) := by
  dsimp only [fourierBilinearKernel]; congr 1
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

/-- **Double Fourier transform of `cov:55` (`GaussianCircle21SPARevision.tex:1654-1688`)**: for any
probability space `(ΩY, PY)` and bounded measurable family `Y : ΩY → ZMod q → ℂ`, the
double Fourier series over `mvHermiteLimit` equals the expected exponential of the bilinear
`Y`-kernel. -/
theorem doubleFourier_cov55_eq {q : ℕ} [NeZero q]
    {ΩY : Type*} [MeasurableSpace ΩY] {PY : Measure ΩY} [IsProbabilityMeasure PY]
    (Y : ΩY → ZMod q → ℂ)
    (hY_meas : ∀ k : {k : ZMod q // k ≠ 0}, Measurable fun y ↦ Y y k.1)
    {C : ℝ} (hY_bd : ∀ (y : ΩY) (k : {k : ZMod q // k ≠ 0}), ‖Y y k.1‖ ≤ C)
    (ω ψ : {k : ZMod q // k ≠ 0} → ℝ) :
    ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
      (∫ y : ΩY, ∏ k : {k : ZMod q // k ≠ 0}, (Y y k.1) ^ (l k) ∂PY) *
        (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
        (∫ x : EuclideanSpace ℝ (ZMod q),
          Complex.exp (Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ω j : ℂ) * (x j.1 : ℂ)) *
            mvHermiteLimit q l x
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) *
        (∫ x : EuclideanSpace ℝ (ZMod q),
          Complex.exp (-Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ψ j : ℂ) * (x j.1 : ℂ)) *
            star (mvHermiteLimit q l x)
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) *
        charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
          (WithLp.toLp 2 (-ψ)) *
        ∫ y : ΩY, Complex.exp ((1 / (q : ℂ) ^ 2) * ∑ k : {k : ZMod q // k ≠ 0},
          Y y k.1 * ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
            (ω a : ℂ) * (ψ b : ℂ) * rootOfUnityPow q (k.1 * a.1) *
              rootOfUnityPow q (-(k.1 * b.1))) ∂PY := by
  let Φω := charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
    (WithLp.toLp 2 ω)
  let Φnψ := charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
    (WithLp.toLp 2 (-ψ))
  have hexp_eq : (∫ y : ΩY, Complex.exp ((1 / (q : ℂ) ^ 2) * ∑ k : {k : ZMod q // k ≠ 0},
        Y y k.1 * ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
          (ω a : ℂ) * (ψ b : ℂ) * rootOfUnityPow q (k.1 * a.1) *
            rootOfUnityPow q (-(k.1 * b.1))) ∂PY) =
      ∫ y : ΩY, Complex.exp (∑ k : {k : ZMod q // k ≠ 0},
        Y y k.1 * fourierBilinearKernel q ω ψ k) ∂PY := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ congrArg Complex.exp ?_)
    dsimp only [fourierBilinearKernel]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp_eq, ← tsum_integral_prod_cexp_eq Y hY_meas hY_bd (fourierBilinearKernel q ω ψ),
    ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have h1 := integral_cexp_I_mul_mvHermiteLimit_ext q ω l
  have h2 : (∫ x : EuclideanSpace ℝ (ZMod q),
      Complex.exp (-Complex.I * ∑ j : {k : ZMod q // k ≠ 0}, (ψ j : ℂ) * (x j.1 : ℂ)) *
        star (mvHermiteLimit q l x)
      ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) =
      Φnψ * ((-Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
        ∏ k : {k : ZMod q // k ≠ 0},
          ((∑ b : {k : ZMod q // k ≠ 0}, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k) /
            ((l k).factorial : ℂ)) := by
    let ψExt : ZMod q → ℝ := fun j ↦ if hj : j = 0 then 0 else ψ ⟨j, hj⟩
    have hneg_ext : (fun j : ZMod q ↦ if hj : j = 0 then 0 else (-ψ) ⟨j, hj⟩) = -ψExt := by
      ext j; by_cases hj : j = 0 <;> simp [ψExt, hj]
    simp_rw [sum_extNonzero_mul_x q ψ]
    rw [integral_cexp_neg_I_mul_star_mvHermiteLimit, ← hneg_ext,
      charFun_multinomialLimit_ext_eq q (-ψ)]
    congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_; congr 2
    simp_rw [← neg_mul]; exact sum_extNonzero_root q ψ (-k.1)
  rw [h1, h2]
  have hI : (Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k) *
      ((-Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) =
      ∏ k : {k : ZMod q // k ≠ 0}, (1 / (q : ℂ) ^ 2) ^ (l k) := by
    rw [← mul_pow, show (Complex.I / (q : ℂ)) * (-Complex.I / (q : ℂ)) = 1 / (q : ℂ) ^ 2 by
      rw [div_mul_div_comm, mul_neg, Complex.I_mul_I]; ring, Finset.prod_pow_eq_pow_sum]
  have hfac_ne : (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hprod_S : ∏ k : {k : ZMod q // k ≠ 0},
        (fourierBilinearKernel q ω ψ k ^ (l k) / ((l k).factorial : ℂ)) =
      (∏ k : {k : ZMod q // k ≠ 0}, (1 / (q : ℂ) ^ 2) ^ (l k)) *
        (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
        (∏ k, ((∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k) / ((l k).factorial : ℂ))) *
        (∏ k, ((∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k) /
          ((l k).factorial : ℂ))) := by
    have hlhs : ∏ k : {k : ZMod q // k ≠ 0},
          (fourierBilinearKernel q ω ψ k ^ (l k) / ((l k).factorial : ℂ)) =
        (∏ k, (1 / (q : ℂ) ^ 2) ^ (l k)) *
          ((∏ k, (∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k)) *
            (∏ k, (∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k))) *
          (∏ k, ((l k).factorial : ℂ))⁻¹ := by
      simp_rw [fourierBilinearKernel_eq, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib,
        Finset.prod_inv_distrib]
    have hrhs : (∏ k : {k : ZMod q // k ≠ 0}, (1 / (q : ℂ) ^ 2) ^ (l k)) *
          (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
          (∏ k, ((∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k) / ((l k).factorial : ℂ))) *
          (∏ k, ((∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k) /
            ((l k).factorial : ℂ))) =
        (∏ k, (1 / (q : ℂ) ^ 2) ^ (l k)) *
          ((∏ k, ((l k).factorial : ℂ)) * (∏ k, ((l k).factorial : ℂ))⁻¹) *
          ((∏ k, (∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k)) *
            (∏ k, (∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k)) *
            (∏ k, ((l k).factorial : ℂ))⁻¹) := by
      simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]; ring
    have hfac1 : (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
        (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))⁻¹ = 1 := mul_inv_cancel₀ hfac_ne
    rw [hlhs, hrhs, hfac1, mul_one, mul_assoc]
  rw [← mul_assoc (Φω * Φnψ), hprod_S]
  have hlhs : (∫ y : ΩY, ∏ k, (Y y k.1) ^ (l k) ∂PY) * (∏ k, ((l k).factorial : ℂ)) *
        (Φω * (Complex.I / (q : ℂ)) ^ (∑ k, l k) *
          ∏ k, ((∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k) / ((l k).factorial : ℂ))) *
        (Φnψ * (-Complex.I / (q : ℂ)) ^ (∑ k, l k) *
          ∏ k, ((∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k) /
            ((l k).factorial : ℂ))) =
      Φω * Φnψ * (∫ y : ΩY, ∏ k, (Y y k.1) ^ (l k) ∂PY) *
        ((Complex.I / (q : ℂ)) ^ (∑ k, l k) * (-Complex.I / (q : ℂ)) ^ (∑ k, l k)) *
        (∏ k, ((l k).factorial : ℂ)) *
        (∏ k, ((∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) ^ (l k) / ((l k).factorial : ℂ))) *
        (∏ k, ((∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1))) ^ (l k) /
          ((l k).factorial : ℂ))) := by ring
  rw [hlhs, hI]; ring

/-- $L^2(P)$ inner product / covariance of `transformedLimitFieldLp` in series form. -/
theorem inner_transformedLimitFieldLp (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l, (deFinettiKappa q μ l).im = 0)
    (ω ψ : {k : ZMod q // k ≠ 0} → ℝ) :
    ∫ ω', transformedLimitFieldLp q α μ g hg_mem ω ω' *
        star (transformedLimitFieldLp q α μ g hg_mem ψ ω') ∂P =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) *
        charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
          (WithLp.toLp 2 (-ψ)) *
        ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
          (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
            ((1 / (q : ℂ) ^ 2) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) *
            ∏ k : {k : ZMod q // k ≠ 0},
              ((∑ a : {k : ZMod q // k ≠ 0}, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) *
                (∑ b : {k : ZMod q // k ≠ 0}, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1)))) ^
                  (l k) / ((l k).factorial : ℂ) := by
  rw [l2_integral_mul_star_eq_inner]
  let Φ (v : {k : ZMod q // k ≠ 0} → ℝ) : ℂ :=
    charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 v)
  let R (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
    (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l)) ^ (-((1 / 2 : ℝ) : ℂ))
  let Ipow (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
    (Complex.I / (q : ℂ)) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)
  let Mprod (v : {k : ZMod q // k ≠ 0} → ℝ) (l : {k : ZMod q // k ≠ 0} → ℕ) : ℂ :=
    ∏ k : {k : ZMod q // k ≠ 0},
      ((∑ j : {k : ZMod q // k ≠ 0}, (v j : ℂ) * rootOfUnityPow q (k.1 * j.1)) ^ (l k) /
        (Real.sqrt ((l k).factorial : ℝ) : ℂ))
  have horth := orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem
  have hω_sum := hasSum_transformedLimitFieldLp q hg_ind hg_law hg_mem hα0 hα1 μ ω
  have hψ_sum := hasSum_transformedLimitFieldLp q hg_ind hg_law hg_mem hα0 hα1 μ ψ
  have hs := ContinuousLinearMap.hasSum
    (innerSL ℂ (transformedLimitFieldLp q α μ g hg_mem ψ)) hω_sum
  have hts : ⟪transformedLimitFieldLp q α μ g hg_mem ψ,
        transformedLimitFieldLp q α μ g hg_mem ω⟫_ℂ =
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
        (Φ ω * (R l * Ipow l * Mprod ω l)) * star (Φ ψ * (R l * Ipow l * Mprod ψ l)) := by
    refine (hs.congr_fun fun l ↦ ?_).tsum_eq.symm
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_inner_hasSum horth hψ_sum l]
  rw [hts, ← tsum_mul_left]
  refine tsum_congr fun l ↦ ?_
  have hres : R l * star (R l) =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ := by
    let w : ℝ := 1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)
    have hw_pos : 0 < w := deFinetti_denom_pos' q μ hα0 hα1 l
    have hκ : ((deFinettiKappa q μ l).re : ℂ) = deFinettiKappa q μ l :=
      Complex.ext (by simp) (by simp [hreal l])
    have hwC : (w : ℂ) = 1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l) := by
      simp only [w, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
        Complex.ofReal_sub, hκ]
    have hcp : R l = (((w ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by
      dsimp only [R]; rw [← hwC, ← Complex.ofReal_neg, Complex.ofReal_cpow hw_pos.le]
    rw [hcp, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      ← Real.rpow_add hw_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, Complex.ofReal_inv, hwC]
  have hI : Ipow l * star (Ipow l) = (1 / (q : ℂ) ^ 2) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k) := by
    dsimp only [Ipow]; rw [star_pow, ← mul_pow]; congr 1
    simp only [star_div₀, Complex.star_def, Complex.conj_I, Complex.conj_natCast]
    rw [div_mul_div_comm, mul_neg, Complex.I_mul_I]; ring
  have hprod : Mprod ω l * star (Mprod ψ l) =
      ∏ k : {k : ZMod q // k ≠ 0},
        ((∑ a, (ω a : ℂ) * rootOfUnityPow q (k.1 * a.1)) *
          (∑ b, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1)))) ^ (l k) /
            ((l k).factorial : ℂ) := by
    dsimp only [Mprod]; rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hconj : star (∑ j : {k : ZMod q // k ≠ 0}, (ψ j : ℂ) * rootOfUnityPow q (k.1 * j.1)) =
        ∑ b : {k : ZMod q // k ≠ 0}, (ψ b : ℂ) * rootOfUnityPow q (-(k.1 * b.1)) := by
      rw [star_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, rootOfUnityPow_neg,
        mul_comm]
    rw [star_div₀, star_pow, hconj, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  calc (Φ ω * (R l * Ipow l * Mprod ω l)) * star (Φ ψ * (R l * Ipow l * Mprod ψ l))
      = (Φ ω * star (Φ ψ)) * ((R l * star (R l)) * (Ipow l * star (Ipow l)) *
          (Mprod ω l * star (Mprod ψ l))) := by simp only [star_mul]; ring
    _ = _ := by rw [star_charFun_multinomialPlus q ψ, hres, hI, hprod]

/-- **Covariance of the Fourier-transformed limit field (`\label{complexcov:000}`,
`GaussianCircle21SPARevision.tex:1631-1645`)**: for real $\kappa_l$, the $L^2(P)$ covariance of
`transformedLimitFieldLp` equals the geometric killing expectation of the exponential
point-process kernel. -/
theorem cov_transformedLimitFieldLp (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l, (deFinettiKappa q μ l).im = 0)
    (ω ψ : {k : ZMod q // k ≠ 0} → ℝ) :
    ∫ ω', transformedLimitFieldLp q α μ g hg_mem ω ω' *
        star (transformedLimitFieldLp q α μ g hg_mem ψ ω') ∂P =
      charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q)) (WithLp.toLp 2 ω) *
        charFun (ProbabilityTheory.multivariateGaussian 0 (multinomialPlusCov q))
          (WithLp.toLp 2 (-ψ)) *
        ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
          ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
            Complex.exp ((1 / (q : ℂ) ^ 2) * ∑ k : {k : ZMod q // k ≠ 0},
              meanPointProd q t pSeq k.1 *
                ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
                  (ω a : ℂ) * (ψ b : ℂ) * rootOfUnityPow q (k.1 * a.1) *
                    rootOfUnityPow q (-(k.1 * b.1)))
            ∂(Measure.pi fun _ : Fin t ↦ μ) := by
  rw [inner_transformedLimitFieldLp q hg_ind hg_law hg_mem hα0 hα1 μ hreal ω ψ]
  congr 1
  let ΩY := Σ t : ℕ, (Fin t → StdSimplex ℝ (ZMod q))
  let PY : Measure ΩY := Measure.sum fun t : ℕ ↦
    (ENNReal.ofReal ((1 - α) * α ^ t) • (Measure.pi fun _ : Fin t ↦ μ)).map
      (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t)
  let Y : ΩY → ZMod q → ℂ := fun y k ↦ meanPointProd q y.1 y.2 k
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1.le
  have hgeom : ∑' t : ℕ, (1 - α) * α ^ t = 1 := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hα0 hα1, mul_inv_cancel₀ (sub_ne_zero.mpr hα1.ne')]
  have hsum_nn : ∑' t : ℕ, ENNReal.ofReal ((1 - α) * α ^ t) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ mul_nonneg h1α (pow_nonneg hα0 t))
      ((summable_geometric_of_lt_one hα0 hα1).mul_left _), hgeom, ENNReal.ofReal_one]
  have hmk (t : ℕ) : Measurable (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t) :=
    Measurable.of_le_map (iInf_le _ t)
  have : IsProbabilityMeasure PY := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hterm (t : ℕ) : ((ENNReal.ofReal ((1 - α) * α ^ t) • (Measure.pi fun _ : Fin t ↦ μ)).map
        (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t)) Set.univ =
        ENNReal.ofReal ((1 - α) * α ^ t) := by
      rw [Measure.map_apply (hmk t) MeasurableSet.univ, Set.preimage_univ,
        smul_apply, smul_eq_mul, measure_univ, mul_one]
    simp_rw [hterm, hsum_nn]⟩
  have hY_meas (k : {k : ZMod q // k ≠ 0}) : Measurable (fun y : ΩY ↦ Y y k.1) := by
    intro s hs; rw [MeasurableSpace.measurableSet_iInf]; intro t
    change MeasurableSet ((fun pSeq : Fin t → StdSimplex ℝ (ZMod q) ↦ Y ⟨t, pSeq⟩ k.1) ⁻¹' s)
    simp only [Y, meanPointProd_def]
    exact (Finset.measurable_prod Finset.univ fun a _ ↦
      (continuous_simplexCharFun_weights' q k.1).measurable.comp (measurable_pi_apply a)) hs
  have hY_bd (y : ΩY) (k : {k : ZMod q // k ≠ 0}) : ‖Y y k.1‖ ≤ 1 := by
    dsimp only [Y]; rw [meanPointProd_def, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
      fun a _ ↦ norm_simplexCharFun_le_one (y.2 a) k.1
  have hG_meas : Measurable (fun y : ΩY ↦
      Complex.exp (∑ k : {k : ZMod q // k ≠ 0}, Y y k.1 * fourierBilinearKernel q ω ψ k)) :=
    Complex.continuous_exp.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ (hY_meas k).mul_const _)
  have hG_int : Integrable (fun y : ΩY ↦
      Complex.exp (∑ k : {k : ZMod q // k ≠ 0}, Y y k.1 * fourierBilinearKernel q ω ψ k)) PY :=
    Integrable.of_bound hG_meas.aestronglyMeasurable
      (Real.exp (∑ k : {k : ZMod q // k ≠ 0}, ‖fourierBilinearKernel q ω ψ k‖))
      (ae_of_all _ fun y ↦ by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ ↦ ?_)))
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hY_bd y k))
  have hRHS : (∫ y : ΩY, Complex.exp (∑ k : {k : ZMod q // k ≠ 0},
        Y y k.1 * fourierBilinearKernel q ω ψ k) ∂PY) =
      ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          Complex.exp ((1 / (q : ℂ) ^ 2) * ∑ k : {k : ZMod q // k ≠ 0},
            meanPointProd q t pSeq k.1 *
              ∑ a : {k : ZMod q // k ≠ 0}, ∑ b : {k : ZMod q // k ≠ 0},
                (ω a : ℂ) * (ψ b : ℂ) * rootOfUnityPow q (k.1 * a.1) *
                  rootOfUnityPow q (-(k.1 * b.1)))
          ∂(Measure.pi fun _ : Fin t ↦ μ) := by
    rw [integral_sum_measure hG_int]; refine tsum_congr fun t ↦ ?_
    rw [integral_map (hmk t).aemeasurable hG_meas.aestronglyMeasurable, integral_smul_measure,
      ENNReal.toReal_ofReal (mul_nonneg h1α (pow_nonneg hα0 t)), Complex.real_smul]
    push_cast; congr 1
    refine integral_congr_ae (ae_of_all _ fun pSeq ↦ congrArg Complex.exp ?_)
    dsimp only [Y, fourierBilinearKernel]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [← hRHS, ← tsum_integral_prod_cexp_eq Y hY_meas hY_bd (fourierBilinearKernel q ω ψ)]
  refine tsum_congr fun l ↦ ?_
  have hmom_Y : ∫ y : ΩY, ∏ k : {k : ZMod q // k ≠ 0}, (Y y k.1) ^ (l k) ∂PY =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ := by
    let P_prod : ΩY → ℂ := fun y ↦ ∏ k : {k : ZMod q // k ≠ 0}, (Y y k.1) ^ (l k)
    have hP_meas : Measurable P_prod :=
      Finset.measurable_prod Finset.univ fun k _ ↦ (hY_meas k).pow_const _
    have hP_int : Integrable P_prod PY :=
      Integrable.of_bound hP_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _)
          fun k _ ↦ by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hY_bd y k))
    rw [integral_sum_measure hP_int]
    have hterm_t (t : ℕ) :
        ∫ y, P_prod y ∂((ENNReal.ofReal ((1 - α) * α ^ t) • (Measure.pi fun _ : Fin t ↦ μ)).map
            (@Sigma.mk ℕ (fun t ↦ Fin t → StdSimplex ℝ (ZMod q)) t)) =
          ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t * (deFinettiKappa q μ l) ^ t := by
      rw [integral_map (hmk t).aemeasurable hP_meas.aestronglyMeasurable, integral_smul_measure,
        ENNReal.toReal_ofReal (mul_nonneg h1α (pow_nonneg hα0 t)), Complex.real_smul]
      change (((1 - α) * α ^ t : ℝ) : ℂ) *
        (∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          ∏ k, (meanPointProd q t pSeq k.1) ^ (l k) ∂(Measure.pi fun _ : Fin t ↦ μ)) = _
      rw [integral_pi_prod_meanPointProd]; push_cast; ring
    rw [tsum_congr hterm_t]
    exact (deFinettiKappa_resolvent_eq_tsum q μ hα0 hα1 l).symm
  rw [hmom_Y]
  simp_rw [fourierBilinearKernel_eq, mul_pow, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

end

end Papers.arxiv_2602_19469
