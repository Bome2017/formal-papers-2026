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

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2602_19469.CentralLimitBiorthogonality
public import Papers.arxiv_2602_19469.CentralLimitTransforms
public import Papers.arxiv_2602_19469.DeFinettiWalk
public import Papers.arxiv_2602_19469.GaussianFreeFields
public import Papers.arxiv_2602_19469.LimitPolynomials
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Central Limit Gaussian Field and $L^2(P)$ Series Convergence

Formalizes the finite-$d$ count-scaled de Finetti field, scale-factor
asymptotics ($h_l \sim d^{-|l|} \prod_k l_k!$), half-index point-process moment identity,
repaired modewise and truncated-covariance central limit theorems
(`Proposition \ref{gfclt:00}`), spatial mode orthonormality, and geometric-decay
$L^2(P)$ field construction from Subsection 4.4 (`GaussianCircle21SPARevision.tex`, lines
1532–1609) of Robert Griffiths and Shuhei Mano,
*A Class of Gaussian Fields on $\mathbb{Z}_q^d$*, `arXiv:2602.19469v2`, under standard Lean axioms.
-/

namespace Papers.arxiv_2602_19469

open scoped BigOperators ProbabilityTheory ENNReal ComplexConjugate Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Convexity

public section

attribute [local instance] stdSimplexMeasurableSpace stdSimplexBorelSpace

/-! ### 1. Finite-$d$ Count-Scaled de Finetti Field (`gfdef:87`) -/

/-- Count-scaled de Finetti Gaussian field $g_{m_+}((\theta_j))$ from **Proposition `gfclt:00`**
(`\label{gfdef:87}`, `GaussianCircle21SPARevision.tex:1558-1567`). -/
noncomputable def countScaledDeFinettiField (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) : ℂ :=
  (uniformMultinomialProb q d m : ℂ) * ∑ l ∈ nonzeroCountSet q d,
    (Real.sqrt (mvKrawtchoukScale q d l /
      (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
      mvKrawtchouk q l m * (g l ω : ℂ)

theorem countScaledDeFinettiField_def (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) :
    countScaledDeFinettiField q d α μ g = fun m ω ↦
      (uniformMultinomialProb q d m : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
          mvKrawtchouk q l m * (g l ω : ℂ) := (rfl)

@[simp]
theorem countScaledDeFinettiField_apply (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    countScaledDeFinettiField q d α μ g m ω =
      (uniformMultinomialProb q d m : ℂ) * ∑ l ∈ nonzeroCountSet q d,
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
          mvKrawtchouk q l m * (g l ω : ℂ) := (rfl)

private lemma countScaledDeFinettiField_eq_finsetSum (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    countScaledDeFinettiField q d α μ g m ω = ∑ l ∈ nonzeroCountSet q d,
      ((uniformMultinomialProb q d m : ℂ) * (Real.sqrt (mvKrawtchoukScale q d l /
        (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l m) * (g l ω : ℂ) := by
  rw [countScaledDeFinettiField_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact relation between `countScaledDeFinettiField` and `deFinettiCountField`. -/
theorem countScaledDeFinettiField_eq_mul_deFinettiCountField (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ) (m : ZMod q → ℕ) (ω : Ω) :
    countScaledDeFinettiField q d α μ g m ω =
      (uniformMultinomialProb q d m : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ) *
        deFinettiCountField q d α μ g m ω := by
  have hq : (0 : ℝ) < (q : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos q)) d
  have hsqrt : (Real.sqrt ((q : ℝ) ^ d) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq).ne'
  rw [countScaledDeFinettiField_apply, deFinettiCountField_apply]
  have hid : (Real.sqrt ((q : ℝ) ^ d) : ℂ) * (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ hsqrt
  calc (uniformMultinomialProb q d m : ℂ) * _ =
        (uniformMultinomialProb q d m : ℂ) * (((Real.sqrt ((q : ℝ) ^ d) : ℂ) *
          (Real.sqrt ((q : ℝ) ^ d) : ℂ)⁻¹) * _) := by rw [hid, one_mul]
    _ = _ := by ring

/-- `countScaledDeFinettiField` is a complex-valued Gaussian process (`IsGaussianProcess`). -/
theorem countScaledDeFinettiField_isGaussianProcess (q d : ℕ) [NeZero q] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) :
    ProbabilityTheory.IsGaussianProcess (countScaledDeFinettiField q d α μ g) P :=
  (isGaussianProcess_finsetSum_stdGaussian hg_ind hg_law (fun _ ↦ nonzeroCountSet q d) _).congr
    fun m ↦ Filter.Eventually.of_forall fun ω ↦
      (countScaledDeFinettiField_eq_finsetSum q d α μ g m ω).symm

/-- `countScaledDeFinettiField` has mean zero. -/
theorem integral_countScaledDeFinettiField (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q))) (m : ZMod q → ℕ) :
    ∫ ω, countScaledDeFinettiField q d α μ g m ω ∂P = 0 := by
  simp_rw [countScaledDeFinettiField_eq_finsetSum]
  exact integral_finsetSum_stdGaussian_eq_zero hg_law _ _

lemma deFinetti_denom_pos' (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    0 < 1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re) := by
  have hre : (deFinettiKappa q μ l).re ≤ 1 :=
    (Complex.re_le_norm _).trans (norm_deFinettiKappa_le_one q μ l)
  linarith [mul_nonneg (div_nonneg hα0 (sub_pos.mpr hα1).le) (sub_nonneg.mpr hre)]

private lemma c_sqrt_mul_star {r : ℝ} (hr : 0 ≤ r) :
    (Real.sqrt r : ℂ) * star (Real.sqrt r : ℂ) = (r : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]

private lemma c_inv_one_add_div_eq (α : ℝ) (κ : ℂ) :
    (1 + ((α * (1 - α)⁻¹ : ℝ) : ℂ) - ((α * (1 - α)⁻¹ : ℝ) : ℂ) * κ)⁻¹ =
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - κ))⁻¹ := by
  congr 1; rw [div_eq_mul_inv]; ring

/-- Exact finite-$d$ covariance of `countScaledDeFinettiField`. -/
theorem cov_countScaledDeFinettiField (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (hreal : ∀ l ∈ nonzeroCountSet q d, (deFinettiKappa q μ l).im = 0) (m n : ZMod q → ℕ) :
    ∫ ω, countScaledDeFinettiField q d α μ g m ω *
        star (countScaledDeFinettiField q d α μ g n ω) ∂P =
      (uniformMultinomialProb q d m : ℂ) * (uniformMultinomialProb q d n : ℂ) *
        ∑ l ∈ nonzeroCountSet q d,
          (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
            (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  have hq : (0 : ℝ) ≤ (q : ℝ) ^ d := pow_nonneg (Nat.cast_nonneg q) d
  have hrew : (fun ω ↦ countScaledDeFinettiField q d α μ g m ω *
        star (countScaledDeFinettiField q d α μ g n ω)) =
      fun ω ↦ ((uniformMultinomialProb q d m : ℂ) * (uniformMultinomialProb q d n : ℂ) *
        ((Real.sqrt ((q : ℝ) ^ d) : ℂ) * star (Real.sqrt ((q : ℝ) ^ d) : ℂ))) *
        (deFinettiCountField q d α μ g m ω * star (deFinettiCountField q d α μ g n ω)) := by
    ext ω
    rw [countScaledDeFinettiField_eq_mul_deFinettiCountField,
      countScaledDeFinettiField_eq_mul_deFinettiCountField]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
  rw [hrew, integral_const_mul, cov_deFinettiCountField q d hg_ind hg_law hα0 hα1 μ hreal m n,
    c_sqrt_mul_star hq]
  have hq_ne : (q : ℂ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne q))
  have hq_cast : (((q : ℝ) ^ d : ℝ) : ℂ) = (q : ℂ) ^ d := by push_cast; rfl
  have hsum : (∑ l ∈ nonzeroCountSet q d,
      (1 + ((α * (1 - α)⁻¹ : ℝ) : ℂ) - ((α * (1 - α)⁻¹ : ℝ) : ℂ) * deFinettiKappa q μ l)⁻¹ *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n)) =
      ∑ l ∈ nonzeroCountSet q d,
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [show (1 + ((α * (1 - α)⁻¹ : ℝ) : ℂ) -
            ((α * (1 - α)⁻¹ : ℝ) : ℂ) * deFinettiKappa q μ l)⁻¹ =
          (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ from
        c_inv_one_add_div_eq α (deFinettiKappa q μ l)]
  rw [hq_cast, ← mul_assoc, mul_assoc ((uniformMultinomialProb q d m : ℂ) *
      (uniformMultinomialProb q d n : ℂ)), mul_inv_cancel₀ hq_ne, mul_one]

/-- Truncated count-scaled de Finetti field restricted to mode set `S`. -/
noncomputable def countScaledDeFinettiFieldTrunc (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (S : Finset ({k : ZMod q // k ≠ 0} → ℕ)) (m : ZMod q → ℕ) (ω : Ω) : ℂ :=
  (uniformMultinomialProb q d m : ℂ) * ∑ l ∈ S ∩ nonzeroCountSet q d,
    (Real.sqrt (mvKrawtchoukScale q d l /
      (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
      mvKrawtchouk q l m * (g l ω : ℂ)

theorem countScaledDeFinettiFieldTrunc_def (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (S : Finset ({k : ZMod q // k ≠ 0} → ℕ)) :
    countScaledDeFinettiFieldTrunc q d α μ g S = fun m ω ↦
      (uniformMultinomialProb q d m : ℂ) * ∑ l ∈ S ∩ nonzeroCountSet q d,
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
          mvKrawtchouk q l m * (g l ω : ℂ) := (rfl)

@[simp]
theorem countScaledDeFinettiFieldTrunc_apply (q d : ℕ) [NeZero q] {Ω : Type*}
    (α : ℝ) (μ : Measure (StdSimplex ℝ (ZMod q)))
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (S : Finset ({k : ZMod q // k ≠ 0} → ℕ)) (m : ZMod q → ℕ) (ω : Ω) :
    countScaledDeFinettiFieldTrunc q d α μ g S m ω =
      (uniformMultinomialProb q d m : ℂ) * ∑ l ∈ S ∩ nonzeroCountSet q d,
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
          mvKrawtchouk q l m * (g l ω : ℂ) := (rfl)

/-- Finite-$d$ covariance of `countScaledDeFinettiFieldTrunc`. -/
theorem cov_countScaledDeFinettiFieldTrunc (q d : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (S : Finset ({k : ZMod q // k ≠ 0} → ℕ))
    (hreal : ∀ l ∈ S, (deFinettiKappa q μ l).im = 0) (m n : ZMod q → ℕ) :
    ∫ ω, countScaledDeFinettiFieldTrunc q d α μ g S m ω *
        star (countScaledDeFinettiFieldTrunc q d α μ g S n ω) ∂P =
      (uniformMultinomialProb q d m : ℂ) * (uniformMultinomialProb q d n : ℂ) *
        ∑ l ∈ S ∩ nonzeroCountSet q d,
          (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
            (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l m * star (mvKrawtchouk q l n) := by
  have hrew (m' : ZMod q → ℕ) (ω : Ω) :
      countScaledDeFinettiFieldTrunc q d α μ g S m' ω = ∑ l ∈ S ∩ nonzeroCountSet q d,
        ((uniformMultinomialProb q d m' : ℂ) * (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
          mvKrawtchouk q l m') * (g l ω : ℂ) := by
    rw [countScaledDeFinettiFieldTrunc_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hrew]
  rw [integral_finsetSum_mul_star_stdGaussian_self hg_ind hg_law (S ∩ nonzeroCountSet q d),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  let w : ℝ := mvKrawtchoukScale q d l / (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))
  have hw_nn : 0 ≤ w := div_nonneg (mvKrawtchoukScale_pos q d l).le
    (deFinetti_denom_pos' q μ hα0 hα1 l).le
  have hκ : ((deFinettiKappa q μ l).re : ℂ) = deFinettiKappa q μ l :=
    Complex.ext (by simp) (by simp [hreal l (Finset.mem_inter.mp hl).1])
  have hsq : (Real.sqrt w : ℂ) * (Real.sqrt w : ℂ) = (w : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hw_nn]
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  calc (uniformMultinomialProb q d m : ℂ) * (Real.sqrt w : ℂ) * mvKrawtchouk q l m *
        ((starRingEnd ℂ) (mvKrawtchouk q l n) *
          ((Real.sqrt w : ℂ) * (uniformMultinomialProb q d n : ℂ)))
      = (uniformMultinomialProb q d m : ℂ) * (uniformMultinomialProb q d n : ℂ) *
          ((Real.sqrt w : ℂ) * (Real.sqrt w : ℂ)) *
          mvKrawtchouk q l m * (starRingEnd ℂ) (mvKrawtchouk q l n) := by ring
    _ = (uniformMultinomialProb q d m : ℂ) * (uniformMultinomialProb q d n : ℂ) *
          (w : ℂ) * mvKrawtchouk q l m * (starRingEnd ℂ) (mvKrawtchouk q l n) := by rw [hsq]
    _ = _ := by
        simp only [w, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
          Complex.ofReal_mul, Complex.ofReal_sub, hκ]
        ring

/-! ### 2. Scale-Factor Asymptotics, `Yid:77`, and Repaired Modewise CLT (`gfclt:00`) -/

private lemma factorial_eq_sub_mul_prod (d N : ℕ) (hNd : N ≤ d) :
    d.factorial = (d - N).factorial * ∏ i ∈ Finset.range N, (d - i) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hstep : (d - (n + 1)).factorial * (d - n) = (d - n).factorial := by
      have hsub : d - n = (d - (n + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]; ring
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm _ _ (d - n), hstep,
      ← ih (Nat.le_of_succ_le hNd)]

/-- **Scale-factor asymptotics (`GaussianCircle21SPARevision.tex:1551`)**: for fixed $l$,
$d^{|l|} h_l \to \prod_{k \neq 0} l_k!$ as $d \to \infty$. -/
theorem tendsto_pow_mul_mvKrawtchoukScale (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) :
    Tendsto (fun d : ℕ ↦ (d : ℝ) ^ (∑ k : {k : ZMod q // k ≠ 0}, l k) *
        mvKrawtchoukScale q d l)
      atTop (𝓝 (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ))) := by
  let N := ∑ k : {k : ZMod q // k ≠ 0}, l k
  have hprod_lim : Tendsto (fun d : ℕ ↦ ∏ i ∈ Finset.range N, ((d : ℝ) / ((d : ℝ) - i)))
      atTop (𝓝 1) := by
    have hlim_i : ∀ i ∈ Finset.range N,
        Tendsto (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) - i)) atTop (𝓝 1) := fun i _ ↦ by
      have h1 : Tendsto (fun d : ℕ ↦ (1 : ℝ) - (i : ℝ) / d) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub
          ((tendsto_const_nhds (x := (i : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      have h1_inv : Tendsto (fun d : ℕ ↦ ((1 : ℝ) - (i : ℝ) / d)⁻¹) atTop (𝓝 1) := by
        simpa only [inv_one] using h1.inv₀ one_ne_zero
      refine h1_inv.congr' ?_
      filter_upwards [eventually_ge_atTop (i + 1)] with d hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsub0 : (d : ℝ) - i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : d ≠ i))
      field_simp [hd0, hsub0]
    simpa only [Finset.prod_const_one] using tendsto_finsetProd (Finset.range N) hlim_i
  have htot := hprod_lim.mul_const (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ))
  rw [one_mul] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop (N + 1)] with d hd
  have hfacR : (d.factorial : ℝ) =
      ((d - N).factorial : ℝ) * ∏ i ∈ Finset.range N, ((d : ℝ) - i) := by
    have h1 := congrArg (Nat.cast (R := ℝ)) (factorial_eq_sub_mul_prod d N (by omega))
    push_cast at h1; rw [h1]; congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by
      rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
  have hprod_ne : (∏ i ∈ Finset.range N, ((d : ℝ) - i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (by exact_mod_cast (by have := Finset.mem_range.mp hi; omega : d ≠ i))
  have hsub_ne : ((d - N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hl_ne : (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpow : ∏ _i ∈ Finset.range N, (d : ℝ) = (d : ℝ) ^ (∑ k, l k) := by simp [N]
  rw [mvKrawtchoukScale_def, inv_div]
  dsimp only [N] at hfacR hprod_ne hsub_ne ⊢
  rw [Finset.prod_div_distrib, hpow, hfacR]
  field_simp [hprod_ne, hsub_ne, hl_ne]

private lemma rpow_pos_mul_neg_half_eq_one (d N : ℕ) (hd : 1 ≤ d) :
    (Real.sqrt ((d : ℝ) ^ N) : ℂ) * ((d : ℂ) ^ (-(N : ℂ) / 2)) = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdiv : ((N : ℝ) * (1 / 2) : ℝ) = (N : ℝ) / 2 := by ring
  have hc : (((d : ℝ) ^ ((N : ℝ) * (1 / 2)) : ℝ) : ℂ) = (d : ℂ) ^ ((N : ℂ) / 2) := by
    rw [hdiv]
    simpa only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] using
      Complex.ofReal_cpow hd_pos.le ((N : ℝ) / 2)
  have hr : (Real.sqrt ((d : ℝ) ^ N) : ℂ) = (d : ℂ) ^ ((N : ℂ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, hc]
  rw [hr, ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr (by omega)),
    show (N : ℂ) / 2 + -(N : ℂ) / 2 = 0 by ring, Complex.cpow_zero]

private lemma tendsto_mode_core {q : ℕ} [NeZero q] (α : ℝ)
    (μ : Measure (StdSimplex ℝ (ZMod q))) (l : {k : ZMod q // k ≠ 0} → ℕ)
    (mSeq : ℕ → ZMod q → ℕ) (m : ZMod q → ℝ)
    (hmSeq : ∀ d, ∑ j : ZMod q, mSeq d j = d)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j))) :
    Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (((q : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (uniformMultinomialProb q d (mSeq d) : ℂ) *
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l (mSeq d))
      atTop
      (𝓝 ((limitDensity q fun k ↦ m k.1 : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹ *
        (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m)) := by
  have h1 : Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (((q : ℝ) - 1) / 2) *
      uniformMultinomialProb q d (mSeq d) : ℝ) : ℂ))
      atTop (𝓝 (limitDensity q fun k ↦ m k.1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_uniformMultinomialProb_localCLT mSeq m hmSeq hmLim)
  have h2 : Tendsto (fun d : ℕ ↦
      (Real.sqrt ((d : ℝ) ^ (∑ k, l k) * mvKrawtchoukScale q d l) : ℂ))
      atTop (𝓝 (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp (tendsto_pow_mul_mvKrawtchoukScale q l).sqrt
  have h3 := tendsto_mvKrawtchouk_scaleLimit q mSeq m hmLim l
  refine (((h1.mul_const
    (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹).mul h2).mul
    h3).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pow_nn : 0 ≤ (d : ℝ) ^ (∑ k, l k) := pow_nonneg (Nat.cast_nonneg d) _
  have hscale_nn : 0 ≤ mvKrawtchoukScale q d l := (mvKrawtchoukScale_pos q d l).le
  have hdiv_sqrt : (Real.sqrt (mvKrawtchoukScale q d l /
      (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) =
      (Real.sqrt (mvKrawtchoukScale q d l) : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹ := by
    rw [Real.sqrt_div hscale_nn, Complex.ofReal_div, div_eq_mul_inv]
  rw [Real.sqrt_mul hd_pow_nn, Complex.ofReal_mul, Complex.ofReal_mul, hdiv_sqrt]
  calc (((d : ℝ) ^ (((q : ℝ) - 1) / 2) : ℝ) : ℂ) * (uniformMultinomialProb q d (mSeq d) : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹ *
        ((Real.sqrt ((d : ℝ) ^ (∑ k, l k)) : ℂ) * (Real.sqrt (mvKrawtchoukScale q d l) : ℂ)) *
        (mvKrawtchouk q l (mSeq d) * (d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2))
      = (((d : ℝ) ^ (((q : ℝ) - 1) / 2) : ℝ) : ℂ) * (uniformMultinomialProb q d (mSeq d) : ℂ) *
          ((Real.sqrt (mvKrawtchoukScale q d l) : ℂ) *
            (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹) *
          mvKrawtchouk q l (mSeq d) *
          ((Real.sqrt ((d : ℝ) ^ (∑ k, l k)) : ℂ) *
            ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2))) := by ring
    _ = _ := by rw [rpow_pos_mul_neg_half_eq_one d (∑ k, l k) hd, mul_one]

/-- **Repaired Proposition `gfclt:00` (modewise scaling CLT,
`GaussianCircle21SPARevision.tex:1568-1580`)**: for `[NeZero q]`, $\alpha \in [0, 1)$, real
$\kappa_l$, and $(m^{(d)}_j - d/q)/\sqrt{d} \to \mathfrak{m}_j$, the $l$-th mode coefficient of
$d^{+(q-1)/2} g_{m^{(d)}_+}$ converges as $d \to \infty$ to
$\varphi(\mathfrak{m}_+; q) (1 + \frac{\alpha}{1-\alpha}(1 - \kappa_l))^{-1/2}
\sqrt{\prod_k l_k!} Q_l(\mathfrak{m}; (\theta_k); \infty)$, and equals the half-index
negative-binomial point-process moment form. -/
theorem tendsto_pos_pow_countScaledDeFinettiField_mode {q : ℕ} [NeZero q]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (hreal : (deFinettiKappa q μ l).im = 0)
    (mSeq : ℕ → ZMod q → ℕ) (m : ZMod q → ℝ)
    (hmSeq : ∀ d, ∑ j : ZMod q, mSeq d j = d)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j))) :
    Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (((q : ℝ) - 1) / 2) : ℝ) : ℂ) *
        (uniformMultinomialProb q d (mSeq d) : ℂ) *
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l (mSeq d))
      atTop
      (𝓝 ((limitDensity q fun k ↦ m k.1 : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹ *
        (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m)) ∧
    ((limitDensity q fun k ↦ m k.1 : ℂ) *
        (Real.sqrt (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re)) : ℂ)⁻¹ *
        (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m =
      (limitDensity q fun k ↦ m k.1 : ℂ) *
        (∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
          ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
            ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
            ∂(Measure.pi fun _ : Fin t ↦ μ)) *
        (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m) :=
  ⟨tendsto_mode_core α μ l mSeq m hmSeq hmLim,
   by rw [inv_sqrt_one_add_deFinettiKappa_eq_tsum q μ hα0 hα1 hreal]⟩

/-- **Literal `gfclt:00` exponent vanishing (`GaussianCircle21SPARevision.tex:1571`)**: for
$q \ge 2$, the paper's literal $d^{-(q-1)/2}$ scaling drives every $l$-th mode of $g_{m^{(d)}_+}$
to $0$. -/
theorem tendsto_neg_pow_countScaledDeFinettiField_mode_zero {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {α : ℝ} (μ : Measure (StdSimplex ℝ (ZMod q)))
    (l : {k : ZMod q // k ≠ 0} → ℕ)
    (mSeq : ℕ → ZMod q → ℕ) (m : ZMod q → ℝ)
    (hmSeq : ∀ d, ∑ j : ZMod q, mSeq d j = d)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j))) :
    Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (-(((q : ℝ) - 1) / 2)) : ℝ) : ℂ) *
        (uniformMultinomialProb q d (mSeq d) : ℂ) *
        (Real.sqrt (mvKrawtchoukScale q d l /
          (1 + (α / (1 - α)) * (1 - (deFinettiKappa q μ l).re))) : ℂ) *
        mvKrawtchouk q l (mSeq d))
      atTop (𝓝 0) := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hpow0 : Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (-((q : ℝ) - 1)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp
        ((tendsto_rpow_neg_atTop hq1).comp tendsto_natCast_atTop_atTop)
  have htot := hpow0.mul (tendsto_mode_core α μ l mSeq m hmSeq hmLim)
  rw [zero_mul] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hpow_split : (d : ℝ) ^ (-(((q : ℝ) - 1) / 2)) =
      (d : ℝ) ^ (-((q : ℝ) - 1)) * (d : ℝ) ^ (((q : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  rw [hpow_split, Complex.ofReal_mul]; ring

/-- **Half-index point-process moment identity (`GaussianCircle21SPARevision.tex:1602-1605`, v1
`\label{Yid:77}`)**: squaring the $\phi = 1/2$ negative-binomial point-process moment equals the
$\phi = 1$ geometric point-process moment. -/
theorem halfPointProcess_moment_sq_eq (q : ℕ) [NeZero q]
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (l : {k : ZMod q // k ≠ 0} → ℕ) :
    (∑' t : ℕ, ((TauCeti.Probability.negativeBinomialWeightReal (1 / 2) (1 - α) t : ℝ) : ℂ) *
        ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
          ∂(Measure.pi fun _ : Fin t ↦ μ)) ^ 2 =
      ∑' t : ℕ, ((1 - α : ℝ) : ℂ) * (α : ℂ) ^ t *
        ∫ pSeq : Fin t → StdSimplex ℝ (ZMod q),
          ∏ k : {k : ZMod q // k ≠ 0}, (meanPointProd q t pSeq k.1) ^ (l k)
          ∂(Measure.pi fun _ : Fin t ↦ μ) := by
  simp_rw [integral_pi_prod_meanPointProd, sq]
  rw [halflemma_prod_eq q μ hα0 hα1 l, deFinettiKappa_resolvent_eq_tsum q μ hα0 hα1 l]

/-- **Truncated `cov:55` CLT (`GaussianCircle21SPARevision.tex:1581-1592`)**: for any finite mode
set `S`, $d^{q-1}$ times the covariance of `countScaledDeFinettiFieldTrunc` converges to the
`S`-truncated `cov:55` covariance sum. -/
theorem tendsto_cov_countScaledDeFinettiField_trunc {q : ℕ} [NeZero q]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (μ : Measure (StdSimplex ℝ (ZMod q))) [IsProbabilityMeasure μ]
    (S : Finset ({k : ZMod q // k ≠ 0} → ℕ))
    (hreal : ∀ l ∈ S, (deFinettiKappa q μ l).im = 0)
    (mSeq nSeq : ℕ → ZMod q → ℕ) (m n : ZMod q → ℝ)
    (hmSeq : ∀ d, ∑ j : ZMod q, mSeq d j = d)
    (hnSeq : ∀ d, ∑ j : ZMod q, nSeq d j = d)
    (hmLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((mSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (m j)))
    (hnLim : ∀ j : ZMod q,
      Tendsto (fun d ↦ ((nSeq d j : ℝ) - (d : ℝ) / q) / Real.sqrt d) atTop (𝓝 (n j))) :
    Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ ((q : ℝ) - 1) : ℝ) : ℂ) *
        ∫ ω, countScaledDeFinettiFieldTrunc q d α μ g S (mSeq d) ω *
          star (countScaledDeFinettiFieldTrunc q d α μ g S (nSeq d) ω) ∂P)
      atTop
      (𝓝 ((limitDensity q fun k ↦ m k.1 : ℂ) * (limitDensity q fun k ↦ n k.1 : ℂ) *
        ∑ l ∈ S, (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
          mvHermiteLimit q l m * star (mvHermiteLimit q l n))) := by
  have hm_lim : Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (((q : ℝ) - 1) / 2) *
      uniformMultinomialProb q d (mSeq d) : ℝ) : ℂ))
      atTop (𝓝 (limitDensity q fun k ↦ m k.1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_uniformMultinomialProb_localCLT mSeq m hmSeq hmLim)
  have hn_lim : Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (((q : ℝ) - 1) / 2) *
      uniformMultinomialProb q d (nSeq d) : ℝ) : ℂ))
      atTop (𝓝 (limitDensity q fun k ↦ n k.1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_uniformMultinomialProb_localCLT nSeq n hnSeq hnLim)
  have hterm : ∀ l ∈ S, Tendsto (fun d : ℕ ↦
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
        (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l (mSeq d) *
        star (mvKrawtchouk q l (nSeq d)))
      atTop
      (𝓝 ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
        (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
        mvHermiteLimit q l m * star (mvHermiteLimit q l n))) := fun l _ ↦ by
    have hs1 : Tendsto (fun d : ℕ ↦ (((d : ℝ) ^ (∑ k, l k) * mvKrawtchoukScale q d l : ℝ) : ℂ))
        atTop (𝓝 (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ))) := by
      simpa only [Function.comp_def, Complex.ofReal_prod, Complex.ofReal_natCast] using
        (Complex.continuous_ofReal.tendsto _).comp (tendsto_pow_mul_mvKrawtchoukScale q l)
    have hprod := ((tendsto_const_nhds (x :=
      (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹)).mul hs1).mul
      ((tendsto_mvKrawtchouk_scaleLimit q mSeq m hmLim l).mul
        ((continuous_star.tendsto _).comp
          (tendsto_mvKrawtchouk_scaleLimit q nSeq n hnLim l)))
    have hprod' : Tendsto (fun d : ℕ ↦
        (1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (((d : ℝ) ^ (∑ k, l k) * mvKrawtchoukScale q d l : ℝ) : ℂ) *
          (mvKrawtchouk q l (mSeq d) * (d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2)) *
          star (mvKrawtchouk q l (nSeq d) * (d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2)))
        atTop
        (𝓝 ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
          mvHermiteLimit q l m * star (mvHermiteLimit q l n))) := by
      simpa only [Function.comp_def, mul_assoc] using hprod
    refine hprod'.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hstar : (((d : ℝ) ^ (∑ k, l k) : ℝ) : ℂ) *
        ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2)) *
        star ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2)) = 1 := by
      have h1 := rpow_pos_mul_neg_half_eq_one d (∑ k, l k) hd
      have h2 := c_sqrt_mul_star (pow_nonneg (Nat.cast_nonneg d) (∑ k, l k))
      have h3 : (Real.sqrt ((d : ℝ) ^ (∑ k, l k)) : ℂ) *
          star (Real.sqrt ((d : ℝ) ^ (∑ k, l k)) : ℂ) *
          ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2) *
            star ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2))) = 1 := by
        calc _ = ((Real.sqrt ((d : ℝ) ^ (∑ k, l k)) : ℂ) *
                ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2))) *
                star ((Real.sqrt ((d : ℝ) ^ (∑ k, l k)) : ℂ) *
                  ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2))) := by
              rw [star_mul]; ring
          _ = 1 := by rw [h1, star_one, mul_one]
      rw [h2] at h3
      simpa only [mul_assoc] using h3
    calc _ = ((1 + ((α / (1 - α) : ℝ) : ℂ) * (1 - deFinettiKappa q μ l))⁻¹ *
          (mvKrawtchoukScale q d l : ℂ) * mvKrawtchouk q l (mSeq d) *
          star (mvKrawtchouk q l (nSeq d))) *
          ((((d : ℝ) ^ (∑ k, l k) : ℝ) : ℂ) * ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2)) *
            star ((d : ℂ) ^ (-((∑ k, l k : ℕ) : ℂ) / 2))) := by
          simp only [star_mul, Complex.ofReal_mul]; ring
      _ = _ := by rw [hstar, mul_one]
  have htot := (hm_lim.mul hn_lim).mul (tendsto_finsetSum S hterm)
  let D : ℕ := max 1 (S.sup fun l ↦ ∑ k : {k : ZMod q // k ≠ 0}, l k)
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop D] with d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hd)
  have hS_sub : S ∩ nonzeroCountSet q d = S := by
    rw [Finset.inter_eq_left]
    intro l hl; rw [mem_nonzeroCountSet_iff]
    exact le_trans (Finset.le_sup (f := fun l ↦ ∑ k, l k) hl) (le_trans (le_max_right _ _) hd)
  rw [cov_countScaledDeFinettiFieldTrunc q d hg_ind hg_law hα0 hα1 μ S hreal, hS_sub]
  have hpow_d : (d : ℝ) ^ ((q : ℝ) - 1) =
      (d : ℝ) ^ (((q : ℝ) - 1) / 2) * (d : ℝ) ^ (((q : ℝ) - 1) / 2) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  rw [hpow_d]; simp only [Complex.ofReal_mul]; ring

/-! ### 3. Spatial Mode Orthonormality and Geometric-Decay $L^2(P)$ Field (`cov:55`) -/

lemma orthonormal_stdGaussian_Lp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g : ι → Ω → ℝ} (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P) :
    Orthonormal ℂ (fun l ↦ (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ))) := by
  classical
  rw [orthonormal_iff_ite]; intro l l'; rw [L2.inner_def]
  have hcongr : (∫ ω, ⟪(hg_mem l).toLp (fun ω ↦ (g l ω : ℂ)) ω,
        (hg_mem l').toLp (fun ω ↦ (g l' ω : ℂ)) ω⟫_ℂ ∂P) =
      ∫ ω, ((g l ω * g l' ω : ℝ) : ℂ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [(hg_mem l).coeFn_toLp, (hg_mem l').coeFn_toLp] with ω h1 h2
    rw [h1, h2, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [hcongr, integral_complex_ofReal]
  split_ifs with hll
  · subst hll; simp_rw [← sq]
    rw [integral_sq_eq_one_of_hasLaw_stdGaussian (hg_law l), Complex.ofReal_one]
  · rw [integral_mul_eq_zero_of_indep_stdGaussian (hg_ind.indepFun hll) (hg_law l) (hg_law l'),
      Complex.ofReal_zero]

lemma memLp_spatialMode (q : ℕ) [NeZero q] (l : {k : ZMod q // k ≠ 0} → ℕ) :
    MemLp (fun x : EuclideanSpace ℝ (ZMod q) ↦
        (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
          mvHermiteLimit q l x)
      2 (ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
  let P := ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)
  have hbd := (integrable_sum_norm_mvHermiteLimit_sq q).2
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (ZMod q) ↦
      mvHermiteLimit q l x) P := (continuous_mvHermiteLimit q l).aestronglyMeasurable
  have hnorm_le (x : EuclideanSpace ℝ (ZMod q)) :
      ‖mvHermiteLimit q l x‖ ≤ ∑' l₁ : {k : ZMod q // k ≠ 0} → ℕ, ‖mvHermiteLimit q l₁ x‖ := by
    have hF₀ := summable_hermiteDualTerm q x (fun _ ↦ 1) zero_le_one
      fun _ ↦ by simp only [one_pow, Finset.prod_const_one, norm_one, le_refl]
    have hsumm : Summable fun l₁ : {k : ZMod q // k ≠ 0} → ℕ ↦ ‖mvHermiteLimit q l₁ x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l₁ ↦ by
        have hts := (hasSum_hermiteDualTerm_l q x (fun _ ↦ 1) l₁).tsum_eq
        simp only [one_pow, Finset.prod_const_one, mul_one] at hts
        rw [← hts]; exact norm_tsum_le_tsum_norm (hF₀.1.prod_symm.prod_factor l₁))
        hF₀.1.prod_symm.prod
    exact hsumm.le_tsum l fun _ _ ↦ norm_nonneg _
  exact ((memLp_two_iff_integrable_sq_norm hmeas).mpr (hbd.mono' (hmeas.norm.pow 2)
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_le x) 2))).const_mul _

/-- **Orthonormality of spatial modes under the multinomial CLT law**: the functions
$x \mapsto \sqrt{\prod_{k \neq 0} l_k!}\,Q_l(x, (\theta_k); \infty)$ form an orthonormal family in
$L^2(\mathcal{N}(0, V))$. -/
theorem spatialModes_orthonormal_multinomialLimit (q : ℕ) [NeZero q] :
    Orthonormal ℂ (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
      (memLp_spatialMode q l).toLp (fun x : EuclideanSpace ℝ (ZMod q) ↦
        (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
          mvHermiteLimit q l x)) := by
  classical
  rw [orthonormal_iff_ite]; intro l l'; rw [L2.inner_def]
  have hcongr : (∫ x : EuclideanSpace ℝ (ZMod q),
        ⟪(memLp_spatialMode q l).toLp _ x, (memLp_spatialMode q l').toLp _ x⟫_ℂ
        ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q))) =
      ((Real.sqrt (∏ k, ((l k).factorial : ℝ)) : ℂ) *
        (Real.sqrt (∏ k, ((l' k).factorial : ℝ)) : ℂ)) *
        ∫ x : EuclideanSpace ℝ (ZMod q), mvHermiteLimit q l' x * star (mvHermiteLimit q l x)
          ∂(ProbabilityTheory.multivariateGaussian 0 (multinomialLimitCov q)) := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [(memLp_spatialMode q l).coeFn_toLp,
      (memLp_spatialMode q l').coeFn_toLp] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def]; ring
  rw [hcongr, integral_mvHermiteLimit_mul_star]
  by_cases hll' : l = l'
  · subst hll'; simp only [↓reduceIte]
    have hnn : 0 ≤ ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ) :=
      Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hne : (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn, Complex.ofReal_prod]
    simp_rw [Complex.ofReal_natCast]; exact mul_inv_cancel₀ hne
  · simp [hll', Ne.symm hll']

private lemma norm_mvKrawtchouk_le_multinomial {q : ℕ} [NeZero q]
    {l : {k : ZMod q // k ≠ 0} → ℕ} {a : ZMod q → ℕ}
    (ha : ∑ j : ZMod q, a j = ∑ k : {k : ZMod q // k ≠ 0}, l k) :
    ‖mvKrawtchouk q l a‖ ≤ (Nat.multinomial Finset.univ l : ℝ) := by
  let N := ∑ k : {k : ZMod q // k ≠ 0}, l k
  let z := canonicalIndexVec q N (restrictNonzero a) (sum_restrictNonzero_le ha)
  have hz_counts : counts z = a := by rw [counts_canonicalIndexVec, extendZero_restrictNonzero ha]
  have hfilt : (Finset.univ.filter fun r : Fin N → ZMod q ↦ nonzeroCounts r = l) =
      Finset.univ.filter fun r : Fin N → ZMod q ↦ counts r = extendZero N l := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ by rw [← h, extendZero_nonzeroCounts],
      fun h ↦ by rw [nonzeroCounts_eq_restrictNonzero, h, restrictNonzero_extendZero]⟩
  have hmult : (Nat.multinomial Finset.univ (extendZero N l) : ℂ) =
      (mvKrawtchoukScale q N l : ℂ)⁻¹ := by
    exact_mod_cast (mvKrawtchoukScale_inv_eq_multinomial le_rfl).symm
  have hdual := mvKrawtchouk_duality (sum_counts z) (le_rfl : ∑ k, l k ≤ N)
  rw [← nonzeroCounts_eq_restrictNonzero, hz_counts] at hdual
  have hmv : mvKrawtchouk q l a =
      ∑ r ∈ Finset.univ.filter (fun r : Fin N → ZMod q ↦ nonzeroCounts r = l),
        rootOfUnityPow q (innerZMod z r) := by
    rw [hfilt, Finset.sum_congr rfl fun r _ ↦ by rw [innerZMod_comm],
      sum_fiber_counts_rootOfUnityPow z (sum_extendZero le_rfl), hmult, mul_assoc,
      mul_left_comm (mvKrawtchoukScale q N l : ℂ)⁻¹, ← hdual, ← mul_assoc,
      scale_mul_inv_self, one_mul]
  have hcard : (Finset.univ.filter fun r : Fin N → ZMod q ↦ nonzeroCounts r = l).card =
      Nat.multinomial Finset.univ l := by
    rw [card_fiber_nonzeroCounts le_rfl]
    have hspec1 := Nat.multinomial_spec Finset.univ (extendZero N l)
    have hspec2 := Nat.multinomial_spec Finset.univ l
    rw [sum_extendZero le_rfl] at hspec1
    have hprod_eq : ∏ j : ZMod q, (extendZero N l j).factorial =
        ∏ k : {k : ZMod q // k ≠ 0}, (l k).factorial := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (0 : ZMod q)), extendZero_zero,
        Nat.sub_self, Nat.factorial_zero, one_mul]
      exact Finset.prod_bij
        (fun (j : ZMod q) hj ↦ (⟨j, (Finset.mem_erase.mp hj).1⟩ : {k : ZMod q // k ≠ 0}))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun j hj ↦ by rw [extendZero_of_ne_zero N l (Finset.mem_erase.mp hj).1])
    rw [hprod_eq] at hspec1
    have hpos : 0 < ∏ k : {k : ZMod q // k ≠ 0}, (l k).factorial :=
      Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
    nlinarith
  calc ‖mvKrawtchouk q l a‖
      ≤ ∑ _r ∈ Finset.univ.filter (fun r : Fin N → ZMod q ↦ nonzeroCounts r = l), (1 : ℝ) := by
        rw [hmv]; exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦
          norm_rootOfUnityPow _ _)
    _ = (Nat.multinomial Finset.univ l : ℝ) := by simp [hcard]

private lemma factorial_le_pow_self (N : ℕ) : N.factorial ≤ N ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (n + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))

private lemma multinomial_le_max_card_pow {ι : Type*} [Fintype ι] (l : ι → ℕ) :
    Nat.multinomial Finset.univ l ≤ (max 1 (Fintype.card ι)) ^ (∑ k : ι, l k) := by
  classical
  let N := ∑ k : ι, l k
  have hsum : ∑ l' ∈ Finset.piAntidiag (Finset.univ : Finset ι) N,
      Nat.multinomial Finset.univ l' = (Fintype.card ι) ^ N := by
    simpa using (Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset ι)
      (fun _ : ι ↦ (1 : ℕ)) N).symm
  exact ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    ((mem_piAntidiag_univ_iff l N).mpr rfl)).trans_eq hsum).trans
    (Nat.pow_le_pow_left (le_max_right _ _) N)

private lemma sqrt_pow_nat (x : ℝ) (hx : 0 ≤ x) (N : ℕ) : (Real.sqrt x) ^ N =
    Real.sqrt (x ^ N) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hx, mul_comm,
    Real.rpow_mul hx, Real.rpow_natCast]

private lemma sum_piAntidiag_hermite_le (q : ℕ) [NeZero q] (m : ZMod q → ℝ) (N : ℕ) :
    (Real.sqrt N) ^ N * ∑ a ∈ Finset.piAntidiag Finset.univ N,
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ) ≤
      (Real.sqrt (Real.exp 1)) ^ N * Real.exp (Real.sqrt N * ∑ j : ZMod q, |m j|) := by
  have hu : (0 : ℝ) ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hrew : (Real.sqrt N) ^ N * ∑ a ∈ Finset.piAntidiag Finset.univ N,
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ) =
      ∑ a ∈ Finset.piAntidiag Finset.univ N,
        ∏ j : ZMod q,
          |hermiteChebyshev q (a j) (m j)| * (Real.sqrt N) ^ (a j) / ((a j).factorial : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← (mem_piAntidiag_univ_iff a N).mp ha, ← Finset.prod_pow_eq_pow_sum,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hhb := hasSum_hermite_prod_bound q m hu
  have hsum_le : ∑ a ∈ Finset.piAntidiag Finset.univ N,
        ∏ j : ZMod q,
          |hermiteChebyshev q (a j) (m j)| * (Real.sqrt N) ^ (a j) / ((a j).factorial : ℝ) ≤
      ∏ j : ZMod q,
        ∑' n : ℕ, |hermiteChebyshev q n (m j)| * (Real.sqrt N) ^ n / (n.factorial : ℝ) := by
    rw [← hhb.tsum_eq]
    exact hhb.summable.sum_le_tsum _ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hexp_le : (∏ j : ZMod q, ∑' n : ℕ,
        |hermiteChebyshev q n (m j)| * (Real.sqrt N) ^ n / (n.factorial : ℝ)) ≤
      ∏ j : ZMod q, Real.exp (|m j| * Real.sqrt N + (Real.sqrt N) ^ 2 / (2 * q)) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ tsum_nonneg fun _ ↦ by positivity)
      fun j _ ↦ (summable_norm_hermiteChebyshev (q := q) (m j) hu).2
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hexp_eq : (∏ j : ZMod q, Real.exp (|m j| * Real.sqrt N + (Real.sqrt N) ^ 2 / (2 * q))) =
      (Real.sqrt (Real.exp 1)) ^ N * Real.exp (Real.sqrt N * ∑ j : ZMod q, |m j|) := by
    rw [← Real.exp_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, ← Finset.sum_mul, Real.sq_sqrt (Nat.cast_nonneg N),
      show (q : ℝ) * ((N : ℝ) / (2 * q)) = (N : ℝ) / 2 by field_simp [hq_ne],
      add_comm ((∑ j, |m j|) * Real.sqrt N), Real.exp_add, mul_comm (∑ j, |m j|) (Real.sqrt N)]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos 1), Real.log_exp,
      ← Real.exp_nat_mul]
    congr 1; ring
  exact hrew.le.trans (hsum_le.trans (hexp_le.trans_eq hexp_eq))

private lemma sqrt_factorial_mul_mvHermiteLimit_le (q : ℕ) [NeZero q]
    (l : {k : ZMod q // k ≠ 0} → ℕ) (m : ZMod q → ℝ) :
    Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) * ‖mvHermiteLimit q l m‖ ≤
      (Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1)) ^
          (∑ k : {k : ZMod q // k ≠ 0}, l k) *
        Real.exp (Real.sqrt (∑ k : {k : ZMod q // k ≠ 0}, l k) * ∑ j : ZMod q, |m j|) := by
  let N := ∑ k : {k : ZMod q // k ≠ 0}, l k
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · have hl0 : l = 0 := funext fun k ↦ Nat.eq_zero_of_le_zero
      ((Finset.single_le_sum (fun i _ ↦ Nat.zero_le (l i)) (Finset.mem_univ k)).trans_eq hN0)
    subst hl0
    have h0 : mvHermiteLimit q 0 m = 1 := by
      rw [mvHermiteLimit_eq_dual]; simp only [Pi.zero_apply, Finset.sum_const_zero]
      have huniv : Finset.piAntidiag (Finset.univ : Finset (ZMod q)) 0 = {0} := by
        ext a; simp [funext_iff]
      rw [huniv, Finset.sum_singleton, mvKrawtchouk_zero_left, mul_one]
      exact Finset.prod_eq_one fun j _ ↦ by simp [hermiteChebyshev_def, TauCeti.eval_hermiteℝ]
    simp only [Pi.zero_apply, Finset.sum_const_zero, Nat.factorial_zero, Finset.prod_const_one,
      Nat.cast_zero, Nat.cast_one, Real.sqrt_one, h0, norm_one, pow_zero, Real.sqrt_zero,
      zero_mul, Real.exp_zero, mul_one, le_refl]
  have hcard : Fintype.card {k : ZMod q // k ≠ 0} = q - 1 := by
    have h := sum_zmod_ne_zero (fun _ : ZMod q ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_one] at h
    have hc : Fintype.card {k : ZMod q // k ≠ 0} = ∑ _k : {k : ZMod q // k ≠ 0}, 1 := by simp
    omega
  have hmult_le : (Nat.multinomial Finset.univ l : ℝ) ≤ ((max 1 (q - 1) : ℕ) : ℝ) ^ N := by
    have hm := multinomial_le_max_card_pow l; rw [hcard] at hm; exact_mod_cast hm
  have hfac_spec : (Nat.multinomial Finset.univ l : ℝ) *
      ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ) = (N.factorial : ℝ) := by
    have h := Nat.multinomial_spec Finset.univ l; rw [mul_comm] at h; exact_mod_cast h
  have hQ_le : ‖mvHermiteLimit q l m‖ ≤ (Nat.multinomial Finset.univ l : ℝ) *
      ∑ a ∈ Finset.piAntidiag Finset.univ N,
        ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ) := by
    rw [mvHermiteLimit_eq_dual, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha ↦ ?_)
    rw [norm_mul, norm_prod, mul_comm (Nat.multinomial Finset.univ l : ℝ)]
    refine mul_le_mul ?_ (norm_mvKrawtchouk_le_multinomial ((mem_piAntidiag_univ_iff a N).mp ha))
      (norm_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
    exact (Finset.prod_congr rfl fun j _ ↦ by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]).le
  let u : ℝ := Real.sqrt N
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hNpos)
  have hfac_uN : Real.sqrt (N.factorial : ℝ) ≤ u ^ N := by
    rw [show u ^ N = Real.sqrt ((N : ℝ) ^ N) from sqrt_pow_nat N (Nat.cast_nonneg N) N]
    exact Real.sqrt_le_sqrt (by exact_mod_cast factorial_le_pow_self N)
  have hlead : Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) *
      (Nat.multinomial Finset.univ l : ℝ) ≤ u ^ N * (Real.sqrt ((max 1 (q - 1) : ℕ) : ℝ)) ^ N := by
    have hsq_eq : Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) *
        (Nat.multinomial Finset.univ l : ℝ) =
        Real.sqrt (N.factorial : ℝ) * Real.sqrt (Nat.multinomial Finset.univ l : ℝ) := by
      calc _ = (Real.sqrt (Nat.multinomial Finset.univ l : ℝ) *
              Real.sqrt (∏ k, ((l k).factorial : ℝ))) *
              Real.sqrt (Nat.multinomial Finset.univ l : ℝ) := by
            conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg (Nat.multinomial Finset.univ l))]
            ring
        _ = Real.sqrt (N.factorial : ℝ) * Real.sqrt (Nat.multinomial Finset.univ l : ℝ) := by
            rw [← Real.sqrt_mul (Nat.cast_nonneg _), hfac_spec]
    have hmult_sqrt : Real.sqrt (Nat.multinomial Finset.univ l : ℝ) ≤
        (Real.sqrt ((max 1 (q - 1) : ℕ) : ℝ)) ^ N := by
      rw [sqrt_pow_nat _ (Nat.cast_nonneg _) N]; exact Real.sqrt_le_sqrt hmult_le
    exact hsq_eq.le.trans
      (mul_le_mul hfac_uN hmult_sqrt (Real.sqrt_nonneg _) (pow_nonneg hu_pos.le _))
  calc Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) * ‖mvHermiteLimit q l m‖
      ≤ (Real.sqrt (∏ k, ((l k).factorial : ℝ)) * (Nat.multinomial Finset.univ l : ℝ)) *
          ∑ a ∈ Finset.piAntidiag Finset.univ N,
            ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hQ_le (Real.sqrt_nonneg _)
    _ ≤ (u ^ N * (Real.sqrt ((max 1 (q - 1) : ℕ) : ℝ)) ^ N) *
          ∑ a ∈ Finset.piAntidiag Finset.univ N,
            ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ) :=
        mul_le_mul_of_nonneg_right hlead (Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          by positivity)
    _ = (Real.sqrt ((max 1 (q - 1) : ℕ) : ℝ)) ^ N * (u ^ N * ∑ a ∈ Finset.piAntidiag Finset.univ N,
          ∏ j : ZMod q, |hermiteChebyshev q (a j) (m j)| / ((a j).factorial : ℝ)) := by ring
    _ ≤ (Real.sqrt ((max 1 (q - 1) : ℕ) : ℝ)) ^ N *
          ((Real.sqrt (Real.exp 1)) ^ N * Real.exp (u * ∑ j : ZMod q, |m j|)) :=
        mul_le_mul_of_nonneg_left (sum_piAntidiag_hermite_le q m N)
          (pow_nonneg (Real.sqrt_nonneg _) N)
    _ = _ := by
        dsimp only [N, u]
        rw [← mul_assoc, ← mul_pow, ← Real.sqrt_mul (by positivity), Nat.cast_sum]

lemma summable_pi_prod_div_factorial {ι : Type*} [Fintype ι] (s : ι → ℝ) :
    Summable fun l : ι → ℕ ↦ ∏ k : ι, (s k) ^ (l k) / ((l k).factorial : ℝ) := by
  have hpi := hasSum_pi_prod_of_hasSum
    (fun (k : ι) (n : ℕ) ↦ ((s k : ℂ) ^ n) / (n.factorial : ℂ))
    (fun k ↦ Complex.exp (s k : ℂ))
    (fun k ↦ by simpa [Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp (s k : ℂ))
    (fun k ↦ (Real.summable_pow_div_factorial ‖s k‖).congr fun n ↦ by
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_natCast])
  refine (Complex.hasSum_re hpi.1).summable.congr fun l ↦ ?_
  simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  rw [← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Geometric-decay summability (`cov:55` convergence criterion)**: if `‖c l‖ ≤ M * r ^ |l|`
with `0 ≤ r` and `r * Real.sqrt (max 1 (q - 1) * Real.exp 1) < 1`, then the spatial mode series is
absolutely summable at every `m : ZMod q → ℝ`. -/
theorem summable_norm_sqrt_factorial_mul_mvHermiteLimit (q : ℕ) [NeZero q]
    (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (M r : ℝ) (hr0 : 0 ≤ r)
    (hr : r * Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1) < 1)
    (hc : ∀ l, ‖c l‖ ≤ M * r ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) (m : ZMod q → ℝ) :
    Summable (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
      ‖c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m‖) := by
  let θ : ℝ := r * Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1)
  have hθ0 : 0 ≤ θ := mul_nonneg hr0 (Real.sqrt_nonneg _)
  let m₀ : ℝ := max θ (1 / 2)
  have hm₀_pos : 0 < m₀ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hm₀_lt : m₀ < 1 := max_lt hr (by norm_num)
  let η : ℝ := (1 + m₀) / 2
  have hm₀η : m₀ < η := by dsimp only [η]; linarith
  have hη0 : 0 < η := lt_trans hm₀_pos hm₀η
  have hη1 : η < 1 := by dsimp only [η]; linarith
  let ε : ℝ := Real.log (η / m₀)
  have hε_pos : 0 < ε := Real.log_pos ((one_lt_div hm₀_pos).mpr hm₀η)
  have hθ_exp : θ * Real.exp ε ≤ η := by
    rw [show Real.exp ε = η / m₀ from Real.exp_log (div_pos hη0 hm₀_pos),
      ← mul_div_assoc, div_le_iff₀ hm₀_pos, mul_comm θ η]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hη0.le
  let C : ℝ := ∑ j : ZMod q, |m j|
  have ham : ∀ N : ℕ, Real.sqrt N * C ≤ ε * (N : ℝ) + C ^ 2 / (4 * ε) := fun N ↦ by
    have hsq : 0 ≤ (Real.sqrt ε * Real.sqrt N - C / (2 * Real.sqrt ε)) ^ 2 := sq_nonneg _
    have hsq_exp : (Real.sqrt ε * Real.sqrt N - C / (2 * Real.sqrt ε)) ^ 2 =
        ε * (N : ℝ) - Real.sqrt N * C + C ^ 2 / (4 * ε) := by
      rw [sub_sq, mul_pow, div_pow, mul_pow, Real.sq_sqrt hε_pos.le,
        Real.sq_sqrt (Nat.cast_nonneg N)]
      field_simp [hε_pos.ne']; ring
    linarith
  have hmaj : Summable fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
      max M 0 * Real.exp (C ^ 2 / (4 * ε)) * ∏ k : {k : ZMod q // k ≠ 0}, η ^ (l k) := by
    have hC := (hasSum_pi_prod_of_hasSum (fun (_ : {k : ZMod q // k ≠ 0}) (n : ℕ) ↦ (η : ℂ) ^ n)
      (fun _ ↦ ((1 - η : ℝ)⁻¹ : ℂ))
      (fun _ ↦ by
        have hg := (hasSum_geometric_of_lt_one hη0.le hη1).map
          Complex.ofRealCLM Complex.continuous_ofReal
        simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_pow,
          Complex.ofReal_inv] using hg)
      (fun _ ↦ (summable_geometric_of_lt_one hη0.le hη1).congr fun n ↦ by
        rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hη0.le])).1
    exact ((Complex.hasSum_re hC).summable.congr fun l ↦ by
      simp_rw [← Complex.ofReal_pow]; rw [← Complex.ofReal_prod, Complex.ofReal_re]).mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun l ↦ ?_) hmaj
  have h1 : ‖c l‖ ≤ max M 0 * r ^ (∑ k, l k) :=
    (hc l).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr0 _))
  have hcast : Real.sqrt (∑ k : {k : ZMod q // k ≠ 0}, (l k : ℝ)) =
      Real.sqrt ((∑ k : {k : ZMod q // k ≠ 0}, l k : ℕ) : ℝ) := by rw [Nat.cast_sum]
  calc ‖c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m‖
      = ‖c l‖ * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) *
          ‖mvHermiteLimit q l m‖) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
          mul_assoc]
    _ ≤ (max M 0 * r ^ (∑ k, l k)) *
          ((Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1)) ^ (∑ k, l k) *
            Real.exp (Real.sqrt (∑ k, l k) * C)) :=
        mul_le_mul h1 (sqrt_factorial_mul_mvHermiteLimit_le q l m) (by positivity)
          (mul_nonneg (le_max_right _ _) (pow_nonneg hr0 _))
    _ = max M 0 * θ ^ (∑ k, l k) * Real.exp (Real.sqrt (∑ k, l k) * C) := by
        simp only [θ, mul_pow]; ring
    _ ≤ (max M 0 * θ ^ (∑ k, l k)) *
          (Real.exp (C ^ 2 / (4 * ε)) * (Real.exp ε) ^ (∑ k, l k)) := by
        gcongr
        rw [hcast, ← Real.exp_nat_mul, ← Real.exp_add, mul_comm ((∑ k, l k : ℕ) : ℝ) ε, add_comm]
        exact Real.exp_le_exp.mpr (ham (∑ k, l k))
    _ ≤ max M 0 * Real.exp (C ^ 2 / (4 * ε)) * ∏ k : {k : ZMod q // k ≠ 0}, η ^ (l k) := by
        rw [Finset.prod_pow_eq_pow_sum, show (max M 0 * θ ^ (∑ k, l k)) *
            (Real.exp (C ^ 2 / (4 * ε)) * (Real.exp ε) ^ (∑ k, l k)) =
            max M 0 * Real.exp (C ^ 2 / (4 * ε)) * (θ * Real.exp ε) ^ (∑ k, l k) by
            rw [mul_pow]; ring]
        gcongr

/-- Pointwise almost-sure absolute convergence of the spatial field series under geometric decay. -/
theorem ae_summable_limitDeFinettiField {q : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (M r : ℝ) (hr0 : 0 ≤ r)
    (hr : r * Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1) < 1)
    (hc : ∀ l, ‖c l‖ ≤ M * r ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) (m : ZMod q → ℝ) :
    ∀ᵐ ω ∂P, Summable fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
      ‖c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m * (g l ω : ℂ)‖ := by
  let a : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ := fun l ↦
    c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
      mvHermiteLimit q l m
  have hsum := summable_norm_sqrt_factorial_mul_mvHermiteLimit q c M r hr0 hr hc m
  have htsum : ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
      eLpNorm (fun ω ↦ a l * (g l ω : ℂ)) 2 P ≠ ∞ := by
    have hnorm : ∀ l, eLpNorm (fun ω ↦ a l * (g l ω : ℂ)) 2 P = ENNReal.ofReal ‖a l‖ := fun l ↦ by
      have hmem : MemLp (fun ω ↦ (g l ω : ℂ)) 2 P := (hg_law l).hasGaussianLaw.memLp_two.ofReal
      have he : eLpNorm (fun ω ↦ (g l ω : ℂ)) 2 P = 1 := by
        apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
        dsimp only
        rw [ENNReal.one_rpow,
          eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hmem.aestronglyMeasurable, ENNReal.toReal_ofNat, one_div,
          ENNReal.rpow_inv_rpow (by norm_num : (2 : ℝ) ≠ 0)]
        have hof := ofReal_integral_eq_lintegral_ofReal
          (hg_law l).hasGaussianLaw.memLp_two.integrable_sq
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        rw [integral_sq_eq_one_of_hasLaw_stdGaussian (hg_law l), ENNReal.ofReal_one] at hof
        refine (lintegral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)).trans hof.symm
        rw [ENNReal.rpow_two, ← eNorm_norm, Complex.norm_real, Real.norm_eq_abs,
          Real.eNorm_eq_ofReal_abs, abs_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs (g l ω)]
      change eLpNorm (a l • fun ω ↦ (g l ω : ℂ)) 2 P = _
      rw [eLpNorm_const_smul, he, mul_one, ← ofReal_norm]
    simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top one_le_two htsum] with ω hω
  exact hω.congr fun _ ↦ rfl

/-- $L^2(P)$-valued spatial limit field constructed from coefficient weights `c` and standard
Gaussian modes `g` (`gfclt:00`). -/
noncomputable def limitDeFinettiFieldLp (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ)
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P) (m : ZMod q → ℝ) : Lp ℂ 2 P :=
  ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
    (c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
      mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ))

theorem limitDeFinettiFieldLp_def (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ)
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P) :
    limitDeFinettiFieldLp q c g hg_mem = fun m ↦ ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
      (c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ)) := (rfl)

@[simp]
theorem limitDeFinettiFieldLp_apply (q : ℕ) [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ)
    (g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P) (m : ZMod q → ℝ) :
    limitDeFinettiFieldLp q c g hg_mem m = ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
      (c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ)) := (rfl)

private lemma summable_sq_of_summable_nonneg {ι : Type*} {f : ι → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf : Summable f) : Summable (fun i ↦ f i ^ 2) := by
  refine Summable.of_norm_bounded_eventually hf ?_
  filter_upwards [hf.tendsto_cofinite_zero.eventually
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))] with i hi
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_left (hf0 i) hi

/-- Under geometric coefficient decay, the orthogonal series defining `limitDeFinettiFieldLp`
converges unconditionally in $L^2(P)$. -/
theorem hasSum_limitDeFinettiFieldLp {q : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (M r : ℝ) (hr0 : 0 ≤ r)
    (hr : r * Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1) < 1)
    (hc : ∀ l, ‖c l‖ ≤ M * r ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) (m : ZMod q → ℝ) :
    HasSum (fun l : {k : ZMod q // k ≠ 0} → ℕ ↦
      (c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ)))
      (limitDeFinettiFieldLp q c g hg_mem m) := by
  have hfam := (orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem).orthogonalFamily
  exact (hfam.summable_iff_norm_sq_summable _).mpr
    (summable_sq_of_summable_nonneg (fun _ ↦ norm_nonneg _)
      (summable_norm_sqrt_factorial_mul_mvHermiteLimit q c M r hr0 hr hc m)) |>.hasSum

/-- Pointwise a.e. equality between `limitDeFinettiFieldLp` and the pointwise mode series under
geometric decay. -/
theorem limitDeFinettiFieldLp_ae_eq_tsum {q : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (M r : ℝ) (hr0 : 0 ≤ r)
    (hr : r * Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1) < 1)
    (hc : ∀ l, ‖c l‖ ≤ M * r ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) (m : ZMod q → ℝ) :
    (limitDeFinettiFieldLp q c g hg_mem m : Ω → ℂ) =ᵐ[P] fun ω ↦
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
        c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
          mvHermiteLimit q l m * (g l ω : ℂ) := by
  have horth := orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem
  have hsum := summable_norm_sqrt_factorial_mul_mvHermiteLimit q c M r hr0 hr hc m
  have htsum_enorm : ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
      ‖(c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ))‖ₑ ≠ ∞ := by
    have hnorm : ∀ l, ‖(c l * (Real.sqrt (∏ k, ((l k).factorial : ℝ)) : ℂ) *
          mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ))‖ₑ =
        ENNReal.ofReal ‖c l * (Real.sqrt (∏ k, ((l k).factorial : ℝ)) : ℂ) *
          mvHermiteLimit q l m‖ := fun l ↦ by rw [← ofReal_norm, norm_smul, horth.1 l, mul_one]
    simp_rw [hnorm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]; exact ENNReal.ofReal_ne_top
  have hcoe := Lp.coeFn_tsum htsum_enorm
  have hterm : ∀ l : {k : ZMod q // k ≠ 0} → ℕ,
      (fun ω : Ω ↦ ⇑((c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m) • (hg_mem l).toLp (fun ω ↦ (g l ω : ℂ))) ω) =ᵐ[P]
      fun ω ↦ c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ)) : ℂ) *
        mvHermiteLimit q l m * (g l ω : ℂ) := fun l ↦ by
    filter_upwards [Lp.coeFn_smul (c l * (Real.sqrt (∏ k : {k : ZMod q // k ≠ 0},
        ((l k).factorial : ℝ)) : ℂ) * mvHermiteLimit q l m)
      ((hg_mem l).toLp (fun ω ↦ (g l ω : ℂ))), (hg_mem l).coeFn_toLp] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
  filter_upwards [hcoe, ae_all_iff.mpr hterm] with ω h1 h2
  rw [limitDeFinettiFieldLp_apply, h1]; exact tsum_congr fun l ↦ h2 l

lemma l2_integral_mul_star_eq_inner {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u v : Lp ℂ 2 P) : ∫ ω, u ω * star (v ω) ∂P = ⟪v, u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [RCLike.inner_apply, Complex.star_def, mul_comm]

lemma orthonormal_inner_hasSum {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {e : ι → Lp ℂ 2 P} (he : Orthonormal ℂ e) {coeff : ι → ℂ} {x : Lp ℂ 2 P}
    (hx : HasSum (fun l ↦ coeff l • e l) x) (l : ι) :
    ⟪x, e l⟫_ℂ = star (coeff l) := by
  classical
  have hs := ContinuousLinearMap.hasSum (innerSL ℂ (e l)) hx
  have hterm : ∀ l', innerSL ℂ (e l) (coeff l' • e l') = if l' = l then coeff l else 0 :=
    fun l' ↦ by
    simp only [innerSL_apply_apply, inner_smul_right]
    by_cases hll' : l' = l
    · subst hll'; simp [he.1 l']
    · rw [he.2 (Ne.symm hll'), mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hll']
  have h1 : ⟪e l, x⟫_ℂ = coeff l :=
    (hs.congr_fun fun l' ↦ (hterm l').symm).unique (hasSum_ite_eq l _)
  rw [← inner_conj_symm, h1]; rfl

/-- **Convergent `cov:55` covariance series under geometric decay**: the $L^2(P)$ covariance of
`limitDeFinettiFieldLp` equals the infinite orthogonal series. -/
theorem cov_limitDeFinettiFieldLp {q : ℕ} [NeZero q] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {g : ({k : ZMod q // k ≠ 0} → ℕ) → Ω → ℝ}
    (hg_ind : ProbabilityTheory.iIndepFun g P)
    (hg_law : ∀ l, ProbabilityTheory.HasLaw (g l) (ProbabilityTheory.gaussianReal 0 1) P)
    (hg_mem : ∀ l, MemLp (fun ω ↦ (g l ω : ℂ)) 2 P)
    (c : ({k : ZMod q // k ≠ 0} → ℕ) → ℂ) (M r : ℝ) (hr0 : 0 ≤ r)
    (hr : r * Real.sqrt (((max 1 (q - 1) : ℕ) : ℝ) * Real.exp 1) < 1)
    (hc : ∀ l, ‖c l‖ ≤ M * r ^ (∑ k : {k : ZMod q // k ≠ 0}, l k)) (m n : ZMod q → ℝ) :
    ∫ ω, limitDeFinettiFieldLp q c g hg_mem m ω *
        star (limitDeFinettiFieldLp q c g hg_mem n ω) ∂P =
      ∑' l : {k : ZMod q // k ≠ 0} → ℕ,
        c l * star (c l) * (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
          mvHermiteLimit q l m * star (mvHermiteLimit q l n) := by
  rw [l2_integral_mul_star_eq_inner]
  have horth := orthonormal_stdGaussian_Lp hg_ind hg_law hg_mem
  have hm_sum := hasSum_limitDeFinettiFieldLp hg_ind hg_law hg_mem c M r hr0 hr hc m
  have hn_sum := hasSum_limitDeFinettiFieldLp hg_ind hg_law hg_mem c M r hr0 hr hc n
  have hs := ContinuousLinearMap.hasSum (innerSL ℂ (limitDeFinettiFieldLp q c g hg_mem n)) hm_sum
  refine (hs.congr_fun fun l ↦ ?_).tsum_eq.symm
  rw [innerSL_apply_apply, inner_smul_right, orthonormal_inner_hasSum horth hn_sum l]
  let s : ℝ := Real.sqrt (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℝ))
  have hsq : (s : ℂ) * star (s : ℂ) = ∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ) := by
    dsimp only [s]
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _), Complex.ofReal_prod]
    simp_rw [Complex.ofReal_natCast]
  have hcalc : (c l * (s : ℂ) * mvHermiteLimit q l m) *
        star (c l * (s : ℂ) * mvHermiteLimit q l n) =
      c l * star (c l) * (∏ k : {k : ZMod q // k ≠ 0}, ((l k).factorial : ℂ)) *
        mvHermiteLimit q l m * star (mvHermiteLimit q l n) := by
    calc (c l * (s : ℂ) * mvHermiteLimit q l m) *
          star (c l * (s : ℂ) * mvHermiteLimit q l n)
        = c l * star (c l) * ((s : ℂ) * star (s : ℂ)) *
            mvHermiteLimit q l m * star (mvHermiteLimit q l n) := by
          simp only [star_mul]; ring
      _ = _ := by rw [hsq]
  simpa only [mul_assoc] using hcalc.symm


end

end Papers.arxiv_2602_19469
