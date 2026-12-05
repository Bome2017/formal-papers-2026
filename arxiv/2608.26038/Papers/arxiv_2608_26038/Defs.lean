module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renjie Feng, Dong Yao, "Rotated semicircle
   laws for permanental roots of Gaussian random matrices", arXiv:2608.26038,
   https://arxiv.org/abs/2608.26038. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Basic
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Core Definitions for Rotated Semicircle Laws of Permanental Roots

Defines the permanental characteristic polynomial `permCharPoly`, normalized zero counting
measures `zeroCountingMeasure` and `normZeroCountingMeasure`, the rotated semicircle law
`rotatedSemicircle`, the GOE/GUE ensemble laws `gaussianEnsembleLaw`, the auxiliary `2 × 2`
Hermitian and complex Gaussian measures `herm2Measure` and `complexGaussMeasure`, the two-variable
weights `Gamma_{α, N}` and integrals `J_m^{(α)}`, Gaussian weighted `L²` polynomial norms,
scaled monic Hermite polynomials `π_{n, N}`, reproducing diagonal kernels `K_N(x, x)`, and
weighted Chebyshev numbers `t_N(w)`.

## Main declarations

* `Papers.«arxiv-2608.26038».permCharPoly`: permanental characteristic polynomial `Per(z I_N - A)`.
* `Papers.«arxiv-2608.26038».zeroCountingMeasure`,
  `Papers.«arxiv-2608.26038».normZeroCountingMeasure`: unnormalized and normalized zero counting
  measures of a complex polynomial.
* `Papers.«arxiv-2608.26038».stdSemicircle`, `Papers.«arxiv-2608.26038».rotI`,
  `Papers.«arxiv-2608.26038».rotatedSemicircle`: standard Wigner semicircle law and its
  `π / 2` rotation onto the imaginary axis.
* `Papers.«arxiv-2608.26038».gaussianEnsembleLaw`: GOE (`β = 1`) and GUE (`β = 2`) matrix laws.
* `Papers.«arxiv-2608.26038».herm2Measure`, `Papers.«arxiv-2608.26038».complexGaussMeasure`:
  auxiliary Gaussian laws `γ_{q, N}` on `Herm_2(ℂ)` and `γ_{η, N}` on `ℂ`.
* `Papers.«arxiv-2608.26038».ZAlpha`, `Papers.«arxiv-2608.26038».gammaPairLaw`,
  `Papers.«arxiv-2608.26038».JAlpha`: scalar Beta-type Gaussian normalizations and `J_m^{(α)}`.
* `Papers.«arxiv-2608.26038».gaussL2Sq`, `Papers.«arxiv-2608.26038».rotatedPoly`,
  `Papers.«arxiv-2608.26038».hermiteN`, `Papers.«arxiv-2608.26038».kappaBeta`:
  Gaussian weighted `L²` norm, rotated polynomial `R_N`, and moment constants `h_N`, `κ_{β, N}`.
* `Papers.«arxiv-2608.26038».scaledMonicHermite`, `Papers.«arxiv-2608.26038».scaledHermiteNorm`,
  `Papers.«arxiv-2608.26038».orthonormalHermiteN`, `Papers.«arxiv-2608.26038».hermiteDiagKernel`:
  scaled monic Hermite polynomials `π_{n, N}`, norms `h_{n, N}`, and Christoffel–Darboux diagonal.
* `Papers.«arxiv-2608.26038».weightedSupNorm`, `Papers.«arxiv-2608.26038».weightedChebyshevNum`:
  Gaussian weighted supremum norm `‖w^N M‖_ℝ` and weighted Chebyshev constants `t_N(w)`.

## Source correspondence

Corresponds to `PermanentalRoots.tex` (`arXiv:2608.26038`):
* Section 1 (`\label{eq:def-permanent}`): `permCharPoly`, `normZeroCountingMeasure`,
  `stdSemicircle`, `rotI`, `rotatedSemicircle`, `gaussianEnsembleLaw`.
* Section 2 (`\label{eq:aux-q-law}`, `\label{eq:eta-law}`, `Z_{α, N}`, `Γ_{α, N}`):
  `herm2OfCoords`, `herm2Measure`, `complexGaussMeasure`, `ZAlpha`, `gammaPairLaw`.
* Section 3 (`\label{eq:Z-alpha-base}`, `\label{eq:J-alpha-m}`, `‖M‖_N^2`, `R_N`, `h_N`,
  `κ_{β, N}`): `ZAlphaBase`, `JAlpha`, `gaussL2Sq`, `rotatedPoly`, `hermiteN`, `kappaBeta`.
* Section 4 (`\label{eq:scaled-monic-Hermite}`, `\label{eq:scaled-Hermite-norm}`, `K_N(x, x)`,
  `\label{eq:weighted-Chebyshev-number}`): `scaledMonicHermite`, `scaledHermiteNorm`,
  `orthonormalHermiteN`, `hermiteDiagKernel`, `weightedSupNorm`, `weightedChebyshevNum`.

-/

public section

noncomputable section

open Complex Matrix MeasureTheory Polynomial ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Real

namespace Papers.arxiv_2608_26038

/-! ### Permanental characteristic polynomial and zero counting measures -/

/-- The permanental characteristic polynomial `P_A(z) = Per(z I_N - A)` over `ℂ[X]`. -/
def permCharPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) : Polynomial ℂ :=
  Matrix.permanent (Matrix.scalar (Fin N) Polynomial.X - A.map Polynomial.C)

/-- Definitional expansion of `permCharPoly`. -/
theorem permCharPoly_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) :
    permCharPoly A = Matrix.permanent (Matrix.scalar (Fin N) Polynomial.X - A.map Polynomial.C) :=
  permCharPoly.eq_1 A

/-- Evaluating `permCharPoly A` at `z : ℂ` yields `Per(z I_N - A)`. -/
@[simp]
theorem eval_permCharPoly {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    (permCharPoly A).eval z = Matrix.permanent (Matrix.scalar (Fin N) z - A) := by
  rw [permCharPoly_def, Matrix.permanent, Matrix.permanent, ← Polynomial.coe_evalRingHom,
    map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : σ i = i <;> simp [Matrix.scalar_apply, hi]

/-- Unnormalized zero counting measure `∑_{z ∈ roots P} δ_z` of a complex polynomial `P`. -/
def zeroCountingMeasure (P : Polynomial ℂ) : Measure ℂ :=
  (P.roots.map Measure.dirac).sum

/-- Definitional expansion of `zeroCountingMeasure`. -/
theorem zeroCountingMeasure_def (P : Polynomial ℂ) :
    zeroCountingMeasure P = (P.roots.map Measure.dirac).sum :=
  zeroCountingMeasure.eq_1 P

/-- `zeroCountingMeasure P` is a finite measure for every complex polynomial `P`. -/
instance isFiniteMeasure_zeroCountingMeasure (P : Polynomial ℂ) :
    IsFiniteMeasure (zeroCountingMeasure P) := by
  rw [zeroCountingMeasure_def]
  induction P.roots using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.sum_zero]; infer_instance
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    infer_instance

/-- Total mass of `zeroCountingMeasure P` for any `P : ℂ[X]`. -/
theorem zeroCountingMeasure_univ (P : Polynomial ℂ) :
    zeroCountingMeasure P Set.univ = (P.natDegree : ℝ≥0∞) := by
  have hcard : P.roots.card = P.natDegree :=
    Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)
  rw [zeroCountingMeasure_def, ← hcard]
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, add_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ a), ih, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- Normalized zero counting measure `ν_P = (deg P)⁻¹ ∑ δ_{z_j}` as a probability measure on `ℂ`
for any `P : ℂ[X]` of positive degree. -/
def normZeroCountingMeasure (P : Polynomial ℂ) (hdeg : 0 < P.natDegree) :
    ProbabilityMeasure ℂ :=
  ⟨((P.natDegree : ℝ≥0∞)⁻¹) • zeroCountingMeasure P, by
    refine ⟨?_⟩
    rw [smul_apply, zeroCountingMeasure_univ P, smul_eq_mul,
      ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hdeg.ne') (ENNReal.natCast_ne_top _)]⟩

/-- Underlying measure of `normZeroCountingMeasure`. -/
theorem coe_normZeroCountingMeasure (P : Polynomial ℂ) (hdeg : 0 < P.natDegree) :
    (normZeroCountingMeasure P hdeg : Measure ℂ) =
      ((P.natDegree : ℝ≥0∞)⁻¹) • zeroCountingMeasure P :=
  congrArg Subtype.val (normZeroCountingMeasure.eq_1 P hdeg)

/-! ### Standard semicircle law, rotation map `m_i`, and Gaussian ensembles -/

/-- The standard Wigner semicircle law `μ_sc` on `ℝ` with density `(2π)⁻¹ √(4 - x²) 1_{[-2, 2]}`. -/
def stdSemicircle : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.semicircleReal 0 1, inferInstance⟩

/-- Definitional expansion of `stdSemicircle`. -/
theorem stdSemicircle_def :
    (stdSemicircle : Measure ℝ) = TauCeti.Probability.semicircleReal 0 1 :=
  congrArg Subtype.val stdSemicircle.eq_1

/-- Multiplication by `i` on `ℂ`, `m_i(z) = i * z`. -/
def rotI : ℂ → ℂ := fun z ↦ Complex.I * z

/-- Evaluation of `rotI`. -/
@[simp]
theorem rotI_apply (z : ℂ) : rotI z = Complex.I * z :=
  rotI.eq_1 z

/-- `rotI` is continuous. -/
@[fun_prop]
theorem continuous_rotI : Continuous rotI := by
  rw [funext rotI.eq_1]; fun_prop

/-- `rotI` is measurable. -/
@[fun_prop]
theorem measurable_rotI : Measurable rotI := continuous_rotI.measurable

/-- The rotated semicircle law `(m_i)_# μ_sc` on `ℂ`, pushing `stdSemicircle` along
`x ↦ i * (x : ℂ)`. -/
def rotatedSemicircle : ProbabilityMeasure ℂ :=
  ⟨(stdSemicircle : Measure ℝ).map (fun x : ℝ ↦ rotI (x : ℂ)), by
    refine ⟨?_⟩
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Underlying measure of `rotatedSemicircle`. -/
theorem coe_rotatedSemicircle :
    (rotatedSemicircle : Measure ℂ) =
      (stdSemicircle : Measure ℝ).map (fun x : ℝ ↦ rotI (x : ℂ)) :=
  congrArg Subtype.val rotatedSemicircle.eq_1

/-- The standard Gaussian ensemble probability measure `ℙ_{β, N}` on `N × N` complex matrices
(`β = 1` for GOE, `β = 2` for GUE), induced from i.i.d. standard normal real entries via
`TauCeti.Probability.gaussianEnsemble`. -/
def gaussianEnsembleLaw (β N : ℕ) : Measure (Matrix (Fin N) (Fin N) ℂ) :=
  (Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1)).map
    (fun g ↦ TauCeti.Probability.gaussianEnsemble β N g)

/-- Definitional expansion of `gaussianEnsembleLaw`. -/
theorem gaussianEnsembleLaw_def (β N : ℕ) :
    gaussianEnsembleLaw β N =
      (Measure.pi (fun _ : Fin N × Fin N ↦ gaussianReal 0 1)).map
        (fun g ↦ TauCeti.Probability.gaussianEnsemble β N g) :=
  gaussianEnsembleLaw.eq_1 β N

/-- `gaussianEnsembleLaw β N` is a probability measure. -/
instance isProbabilityMeasure_gaussianEnsembleLaw (β N : ℕ) :
    IsProbabilityMeasure (gaussianEnsembleLaw β N) := by
  rw [gaussianEnsembleLaw_def]
  have hm : Measurable (fun g : Fin N × Fin N → ℝ ↦
      TauCeti.Probability.gaussianEnsemble β N g) := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp_rw [TauCeti.Probability.gaussianEnsemble_apply]
    fun_prop
  refine ⟨?_⟩
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]

/-! ### Auxiliary `2 × 2` Hermitian Gaussian law `γ_{q, N}` and complex Gaussian law `γ_{η, N}` -/

/-- Parameterization of a `2 × 2` Hermitian matrix from real coordinates `(q₁₁, q₂₂, u, ω)`. -/
def herm2OfCoords (p : ℝ × ℝ × ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (p.1 : ℂ)
    else if i = 1 ∧ j = 1 then (p.2.1 : ℂ)
    else if i = 0 ∧ j = 1 then (p.2.2.1 : ℂ) + Complex.I * (p.2.2.2 : ℂ)
    else (p.2.2.1 : ℂ) - Complex.I * (p.2.2.2 : ℂ)

/-- Entry evaluation of `herm2OfCoords`. -/
@[simp]
theorem herm2OfCoords_zero_zero (p : ℝ × ℝ × ℝ × ℝ) : herm2OfCoords p 0 0 = (p.1 : ℂ) := by
  simp [herm2OfCoords]

/-- Entry `(1, 1)` of `herm2OfCoords`. -/
@[simp]
theorem herm2OfCoords_one_one (p : ℝ × ℝ × ℝ × ℝ) : herm2OfCoords p 1 1 = (p.2.1 : ℂ) := by
  simp [herm2OfCoords]

/-- Entry `(0, 1)` of `herm2OfCoords`. -/
@[simp]
theorem herm2OfCoords_zero_one (p : ℝ × ℝ × ℝ × ℝ) :
    herm2OfCoords p 0 1 = (p.2.2.1 : ℂ) + Complex.I * (p.2.2.2 : ℂ) := by
  simp [herm2OfCoords]

/-- Entry `(1, 0)` of `herm2OfCoords`. -/
@[simp]
theorem herm2OfCoords_one_zero (p : ℝ × ℝ × ℝ × ℝ) :
    herm2OfCoords p 1 0 = (p.2.2.1 : ℂ) - Complex.I * (p.2.2.2 : ℂ) := by
  simp [herm2OfCoords]

/-- `herm2OfCoords` is measurable. -/
@[fun_prop]
theorem measurable_herm2OfCoords : Measurable herm2OfCoords := by
  unfold herm2OfCoords
  fun_prop

/-- `herm2OfCoords` is continuous. -/
@[fun_prop]
theorem continuous_herm2OfCoords : Continuous herm2OfCoords := by
  unfold herm2OfCoords; apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> dsimp
  · exact Complex.continuous_ofReal.comp continuous_fst
  · exact (Complex.continuous_ofReal.comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).add
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  · exact (Complex.continuous_ofReal.comp
      (continuous_fst.comp (continuous_snd.comp continuous_snd))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  · exact Complex.continuous_ofReal.comp (continuous_fst.comp continuous_snd)

/-- Auxiliary Gaussian measure `γ_{q, N}` on `2 × 2` complex Hermitian matrices with density
`(N^2 / (2π^2)) exp(-(N / 2) Tr q^2) dq`. -/
def herm2Measure (N : ℕ) : Measure (Matrix (Fin 2) (Fin 2) ℂ) :=
  let vDiag : ℝ≥0 := NNReal.mk (N : ℝ)⁻¹ (by positivity)
  let vOff : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  ((gaussianReal 0 vDiag).prod ((gaussianReal 0 vDiag).prod
    ((gaussianReal 0 vOff).prod (gaussianReal 0 vOff)))).map herm2OfCoords

/-- Definitional expansion of `herm2Measure`. -/
theorem herm2Measure_def (N : ℕ) :
    herm2Measure N =
      let vDiag : ℝ≥0 := NNReal.mk (N : ℝ)⁻¹ (by positivity)
      let vOff : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
      ((gaussianReal 0 vDiag).prod ((gaussianReal 0 vDiag).prod
        ((gaussianReal 0 vOff).prod (gaussianReal 0 vOff)))).map herm2OfCoords :=
  herm2Measure.eq_1 N

/-- `herm2Measure N` is a probability measure. -/
instance isProbabilityMeasure_herm2Measure (N : ℕ) :
    IsProbabilityMeasure (herm2Measure N) := by
  rw [herm2Measure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply measurable_herm2OfCoords MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod,
    ← Set.univ_prod_univ, Measure.prod_prod]
  simp only [measure_univ, mul_one]

/-- Auxiliary complex Gaussian measure `γ_{η, N}` on `ℂ` with density
`(N / π) exp(-N |η|^2) d^2 η`. -/
def complexGaussMeasure (N : ℕ) : Measure ℂ :=
  let v : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
  ((gaussianReal 0 v).prod (gaussianReal 0 v)).map (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * p.2)

/-- Definitional expansion of `complexGaussMeasure`. -/
theorem complexGaussMeasure_def (N : ℕ) :
    complexGaussMeasure N =
      let v : ℝ≥0 := NNReal.mk (2 * (N : ℝ))⁻¹ (by positivity)
      ((gaussianReal 0 v).prod (gaussianReal 0 v)).map
        (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * p.2) :=
  complexGaussMeasure.eq_1 N

/-- `complexGaussMeasure N` is a probability measure. -/
instance isProbabilityMeasure_complexGaussMeasure (N : ℕ) :
    IsProbabilityMeasure (complexGaussMeasure N) := by
  rw [complexGaussMeasure_def]
  refine ⟨?_⟩
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]
  simp only [measure_univ, mul_one]

/-! ### Scalar Beta-Gaussian measures `Γ_{α, N}`, normalizations `Z_{α, N}`, and `J_m^{(α)}` -/

/-- Unnormalized weight `|y_1 - y_2|^α exp(-(N / 2)(y_1^2 + y_2^2))` on `ℝ × ℝ`. -/
def gammaKernelWeight (α : ℝ) (N : ℕ) (y : ℝ × ℝ) : ℝ :=
  |y.1 - y.2| ^ α * Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2))

/-- Evaluation of `gammaKernelWeight`. -/
@[simp]
theorem gammaKernelWeight_apply (α : ℝ) (N : ℕ) (y : ℝ × ℝ) :
    gammaKernelWeight α N y =
      |y.1 - y.2| ^ α * Real.exp (-((N : ℝ) / 2) * (y.1 ^ 2 + y.2 ^ 2)) :=
  gammaKernelWeight.eq_1 α N y

/-- Normalizing constant `Z_{α, N} = ∫_{ℝ^2} |y_1 - y_2|^α exp(-(N / 2)(y_1^2 + y_2^2)) dy`. -/
def ZAlpha (α : ℝ) (N : ℕ) : ℝ :=
  ∫ y : ℝ × ℝ, gammaKernelWeight α N y

/-- Definitional expansion of `ZAlpha`. -/
theorem ZAlpha_def (α : ℝ) (N : ℕ) : ZAlpha α N = ∫ y : ℝ × ℝ, gammaKernelWeight α N y :=
  ZAlpha.eq_1 α N

/-- Base constant `Z_α^∘ = Z_{α, 2} = 2^{α / 2} √π Γ((α + 1) / 2)`. -/
def ZAlphaBase (α : ℝ) : ℝ := ZAlpha α 2

/-- Definitional expansion of `ZAlphaBase`. -/
theorem ZAlphaBase_def (α : ℝ) : ZAlphaBase α = ZAlpha α 2 :=
  ZAlphaBase.eq_1 α

/-- Two-dimensional scalar measure
`dΓ_{α, N}(y_1, y_2) = Z_{α, N}⁻¹ |y_1 - y_2|^α exp(-(N / 2)(y_1^2 + y_2^2)) dy`. -/
def gammaPairLaw (α : ℝ) (N : ℕ) : Measure (ℝ × ℝ) :=
  volume.withDensity (fun y ↦ ENNReal.ofReal ((ZAlpha α N)⁻¹ * gammaKernelWeight α N y))

/-- Definitional expansion of `gammaPairLaw`. -/
theorem gammaPairLaw_def (α : ℝ) (N : ℕ) :
    gammaPairLaw α N =
      volume.withDensity (fun y ↦ ENNReal.ofReal ((ZAlpha α N)⁻¹ * gammaKernelWeight α N y)) :=
  gammaPairLaw.eq_1 α N

/-- Generating-function integral
`J_m^{(α)} = ∫_{ℝ^3} e^{-(X^2 + B_1^2 + B_2^2)} (X - i B_1)^m (X - i B_2)^m |B_1 - B_2|^α dX dB`. -/
def JAlpha (α : ℝ) (m : ℕ) : ℂ :=
  ∫ p : ℝ × ℝ × ℝ,
    ((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
      ((p.1 : ℂ) - Complex.I * p.2.1) ^ m * ((p.1 : ℂ) - Complex.I * p.2.2) ^ m

/-- Definitional expansion of `JAlpha`. -/
theorem JAlpha_def (α : ℝ) (m : ℕ) :
    JAlpha α m =
      ∫ p : ℝ × ℝ × ℝ,
        ((Real.exp (-(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2)) * |p.2.1 - p.2.2| ^ α : ℝ) : ℂ) *
          ((p.1 : ℂ) - Complex.I * p.2.1) ^ m * ((p.1 : ℂ) - Complex.I * p.2.2) ^ m :=
  JAlpha.eq_1 α m

/-! ### Gaussian `L²` polynomial norms, rotated polynomials, and Hermite kernels -/

/-- Gaussian weighted squared `L²` norm `‖M‖_N^2 = ∫_{ℝ} |M(x)|^2 e^{-N x^2 / 2} dx`. -/
def gaussL2Sq (N : ℕ) (M : Polynomial ℂ) : ℝ :=
  ∫ x : ℝ, ‖M.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2))

/-- Definitional expansion of `gaussL2Sq`. -/
theorem gaussL2Sq_def (N : ℕ) (M : Polynomial ℂ) :
    gaussL2Sq N M = ∫ x : ℝ, ‖M.eval (x : ℂ)‖ ^ 2 * Real.exp (-((N : ℝ) * x ^ 2 / 2)) :=
  gaussL2Sq.eq_1 N M

/-- Rotated polynomial `R_N(z) = i^{-N} P(i z)` associated to a degree-`N` polynomial `P`. -/
def rotatedPoly (N : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  Polynomial.C (Complex.I ^ (- (N : ℤ))) * P.comp (Polynomial.C Complex.I * Polynomial.X)

/-- Evaluation of `rotatedPoly`. -/
@[simp]
theorem eval_rotatedPoly (N : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    (rotatedPoly N P).eval z = Complex.I ^ (- (N : ℤ)) * P.eval (Complex.I * z) := by
  simp [rotatedPoly]

/-- Hermite normalization constant `h_N = √(2π) N! / N^{N + 1/2}`. -/
def hermiteN (N : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi) * (N.factorial : ℝ) / (N : ℝ) ^ ((N : ℝ) + 1 / 2)

/-- Definitional expansion of `hermiteN`. -/
theorem hermiteN_def (N : ℕ) :
    hermiteN N = Real.sqrt (2 * Real.pi) * (N.factorial : ℝ) / (N : ℝ) ^ ((N : ℝ) + 1 / 2) :=
  hermiteN.eq_1 N

/-- Second-moment excess factor `κ_{β, N} = (1 + 2 / β)_N / N!`. -/
def kappaBeta (β N : ℕ) : ℝ :=
  (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) / (N.factorial : ℝ)

/-- Definitional expansion of `kappaBeta`. -/
theorem kappaBeta_def (β N : ℕ) :
    kappaBeta β N = (ascPochhammer ℝ N).eval (1 + 2 / (β : ℝ)) / (N.factorial : ℝ) :=
  kappaBeta.eq_1 β N

/-- Scaled monic Hermite polynomial `π_{n, N}(x) = N^{-n/2} He_n(√N x)` over `ℂ[X]`. -/
def scaledMonicHermite (n N : ℕ) : Polynomial ℂ :=
  ((Polynomial.C ((Real.sqrt (N : ℝ))⁻¹ ^ n) *
    (TauCeti.hermiteℝ n).comp (Polynomial.C (Real.sqrt (N : ℝ)) * Polynomial.X)).map
      (algebraMap ℝ ℂ))

/-- Evaluation of `scaledMonicHermite` at a real `x`. -/
@[simp]
theorem eval_scaledMonicHermite_ofReal (n N : ℕ) (x : ℝ) :
    (scaledMonicHermite n N).eval (x : ℂ) =
      (((Real.sqrt (N : ℝ))⁻¹ ^ n * aeval (Real.sqrt (N : ℝ) * x) (Polynomial.hermite n) : ℝ) :
        ℂ) := by
  rw [scaledMonicHermite, Polynomial.eval_map_algebraMap, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_comp, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Complex.coe_algebraMap, ← Complex.ofReal_mul, Polynomial.aeval_def,
    ← RingHom.comp_id (algebraMap ℝ ℂ), ← Complex.coe_algebraMap,
    ← Polynomial.hom_eval₂ (TauCeti.hermiteℝ n) (RingHom.id ℝ) (algebraMap ℝ ℂ)
      (Real.sqrt (N : ℝ) * x),
    ← map_mul]
  congr 2
  exact TauCeti.eval_hermiteℝ n (Real.sqrt (N : ℝ) * x)

/-- Squared Gaussian `L²` norm `h_{n, N} = √(2π) n! / N^{n + 1/2}` of `π_{n, N}`. -/
def scaledHermiteNorm (n N : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi) * (n.factorial : ℝ) / (N : ℝ) ^ ((n : ℝ) + 1 / 2)

/-- Definitional expansion of `scaledHermiteNorm`. -/
theorem scaledHermiteNorm_def (n N : ℕ) :
    scaledHermiteNorm n N =
      Real.sqrt (2 * Real.pi) * (n.factorial : ℝ) / (N : ℝ) ^ ((n : ℝ) + 1 / 2) :=
  scaledHermiteNorm.eq_1 n N

/-- Orthonormal Hermite function `φ_{k, N}(x) = (N / 2)^{1/4} ψ_k(√(N / 2) x)` in `L²(ℝ)`. -/
def orthonormalHermiteN (k N : ℕ) (x : ℝ) : ℝ :=
  ((N : ℝ) / 2) ^ ((1 : ℝ) / 4) * TauCeti.hermiteFunction k (Real.sqrt ((N : ℝ) / 2) * x)

/-- Evaluation of `orthonormalHermiteN`. -/
@[simp]
theorem orthonormalHermiteN_apply (k N : ℕ) (x : ℝ) :
    orthonormalHermiteN k N x =
      ((N : ℝ) / 2) ^ ((1 : ℝ) / 4) * TauCeti.hermiteFunction k (Real.sqrt ((N : ℝ) / 2) * x) :=
  orthonormalHermiteN.eq_1 k N x

/-- Diagonal of the Hermite reproducing kernel `K_N(x, x) = ∑_{k=0}^N φ_{k, N}(x)^2`. -/
def hermiteDiagKernel (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), orthonormalHermiteN k N x ^ 2

/-- Evaluation of `hermiteDiagKernel`. -/
@[simp]
theorem hermiteDiagKernel_apply (N : ℕ) (x : ℝ) :
    hermiteDiagKernel N x = ∑ k ∈ Finset.range (N + 1), orthonormalHermiteN k N x ^ 2 :=
  hermiteDiagKernel.eq_1 N x

/-! ### Gaussian weighted supremum norm `‖w^N M‖_ℝ` and Chebyshev constants `t_N(w)` -/

/-- Weighted supremum norm `‖w^N M‖_ℝ = sup_{x ∈ ℝ} |M(x)| e^{-N x^2 / 4}`
for `w(x) = e^{-x^2/4}`. -/
def weightedSupNorm (N : ℕ) (M : Polynomial ℂ) : ℝ :=
  sSup (Set.range fun x : ℝ ↦ ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4)))

/-- Definitional expansion of `weightedSupNorm`. -/
theorem weightedSupNorm_def (N : ℕ) (M : Polynomial ℂ) :
    weightedSupNorm N M =
      sSup (Set.range fun x : ℝ ↦ ‖M.eval (x : ℂ)‖ * Real.exp (-((N : ℝ) * x ^ 2 / 4))) :=
  weightedSupNorm.eq_1 N M

/-- Weighted Chebyshev constant `t_N(w) = inf { ‖w^N M‖_ℝ : M monic of degree N }`. -/
def weightedChebyshevNum (N : ℕ) : ℝ :=
  sInf (Set.range fun M : {P : Polynomial ℂ // P.Monic ∧ P.natDegree = N} ↦
    weightedSupNorm N M.1)

/-- Definitional expansion of `weightedChebyshevNum`. -/
theorem weightedChebyshevNum_def (N : ℕ) :
    weightedChebyshevNum N =
      sInf (Set.range fun M : {P : Polynomial ℂ // P.Monic ∧ P.natDegree = N} ↦
        weightedSupNorm N M.1) :=
  weightedChebyshevNum.eq_1 N

end Papers.arxiv_2608_26038
