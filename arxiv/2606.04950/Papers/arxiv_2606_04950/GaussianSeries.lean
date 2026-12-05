module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Bernardi, Alberto Lanconelli, "The
   Tricomi equation in the hyperbolic half plane under additive space-time Gaussian White Noise
   perturbation", arXiv:2606.04950, https://arxiv.org/abs/2606.04950. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HilbertBasis
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Basic
public import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Brownian
public import PaperLib.Probability.StochasticProcess.Modification
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal

import PaperLib.Probability.Independence.KolmogorovMaximal.OneSeries
import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Modification
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.Analysis.InnerProductSpace.PolynomialCompleteness
import TauCeti.Analysis.InnerProductSpace.WeightedOrthogonalBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Double Gaussian Series, Smooth Half-Line Orthonormal Bases, and Kolmogorov Bridges

This module develops under standard Lean axioms the probabilistic and Hilbert-space foundations
for the mild random-field analysis of the stochastic Tricomi equation in `arXiv:2606.04950`:

1. **Independent standard Gaussian double arrays** (`IsStdGaussianArray`) and a concrete infinite
   product probability space witness (`stdGaussianArraySpace`, `stdGaussianArrayMeasure`,
   `stdGaussianArrayCoord`, `isStdGaussianArray_stdGaussianArrayCoord`).
2. **Smooth real orthonormal bases of $L^2([0, \infty))$** (`IsSmoothHalfLineONB`), Parseval and
   polarized Parseval identities on $[0, \infty)$ and $[0, t]$, a concrete Laguerre function witness
   (`laguerreHalfLineBasis`, `isSmoothHalfLineONB_laguerreHalfLineBasis`), and the Hermite $n = 0$
   Parseval necessity witness (`not_parseval_hermiteFunction_Ici_one`).
3. **Square partial sums of double Gaussian series** (`doubleGaussianPartialSum`,
   `doubleGaussianSum`): almost-sure convergence via L-shaped shells and the Khinchin–Kolmogorov
   one-series theorem, $L^2(\mathbb{P})$ convergence, mean, variance, polarized covariance,
   coefficient linearity, and preservation of `ProbabilityTheory.IsGaussianProcess`.
4. **Gaussian second-moment Kolmogorov continuity bridges** on $\mathbb{R}_{\ge 0}$ and
   $\mathbb{R}$: all-order increment moment scaling and locally $\gamma$-Hölder ($\gamma < 1 / 2$)
   modifications.

## Main declarations

* `Papers.arxiv_2606_04950.IsStdGaussianArray`, `Papers.arxiv_2606_04950.stdGaussianArraySpace`,
  `Papers.arxiv_2606_04950.stdGaussianArrayMeasure`,
  `Papers.arxiv_2606_04950.stdGaussianArrayCoord`,
  `Papers.arxiv_2606_04950.isStdGaussianArray_stdGaussianArrayCoord`.
* `Papers.arxiv_2606_04950.IsSmoothHalfLineONB`,
  `Papers.arxiv_2606_04950.laguerreHalfLineBasis`,
  `Papers.arxiv_2606_04950.isSmoothHalfLineONB_laguerreHalfLineBasis`,
  `Papers.arxiv_2606_04950.not_parseval_hermiteFunction_Ici_one`.
* `Papers.arxiv_2606_04950.doubleGaussianPartialSum`,
  `Papers.arxiv_2606_04950.doubleGaussianSum`,
  `Papers.arxiv_2606_04950.IsStdGaussianArray.ae_tendsto_doubleGaussianPartialSum`,
  `Papers.arxiv_2606_04950.IsStdGaussianArray.memLp_two_doubleGaussianSum`,
  `Papers.arxiv_2606_04950.IsStdGaussianArray.tendsto_eLpNorm_doubleGaussianPartialSum`,
  `Papers.arxiv_2606_04950.IsStdGaussianArray.integral_doubleGaussianSum_mul`,
  `Papers.arxiv_2606_04950.IsStdGaussianArray.covariance_doubleGaussianSum`,
  `Papers.arxiv_2606_04950.IsStdGaussianArray.isGaussianProcess_doubleGaussianSum`.
* `Papers.arxiv_2606_04950.integral_abs_sub_rpow_of_isGaussianProcess`,
  `Papers.arxiv_2606_04950.exists_holderModification_nnreal_of_isGaussianProcess`,
  `Papers.arxiv_2606_04950.exists_holderModification_real_of_isGaussianProcess`.

## Source correspondence

* `arXiv:2606.04950v1`, Section 1 (lines 251–260, 270–293, 319–335): noise basis hypotheses,
  square partial sums, Gaussian increment moment scaling, and path-continuity bridges.
* `arXiv:2606.04950v1`, Section 2 (lines 359–421) and Section 3 (lines 435–451): Parseval
  identities, $L^2(\mathbb{P})$ and $\mathbb{P}$-a.s. convergence, and series covariance.
* `arXiv:2606.04950v1`, Section 4 (lines 923–926, 1088–1100): Gaussian Kolmogorov continuity bridge
  on compact time intervals $[0, T]$ giving locally $\gamma$-Hölder modifications ($\gamma < 1/2$).

## Formalization Notes

* In `arXiv:2606.04950v1`, Section 1 (line 254) and Section 2 (lines 352, 371), the Hermite
  functions $\{\varphi_n\}$ are written with index $n \ge 1$ alongside $\widehat{\varphi}_n(\xi) =
  (-i)^n \varphi_n(\xi)$ and full $L^2(\mathbb{R})$ Parseval completeness. Omitting mode $n = 0$
  from `TauCeti.hermiteFunction` drops the Gaussian ground state and invalidates Parseval
  completeness (`not_parseval_hermiteFunction_Ici_one`); indexing over `ℕ` ($n \ge 0$) restores
  both.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Real Topology RealInnerProductSpace

namespace Papers.arxiv_2606_04950

private lemma inner_toLp_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    mul_comm]

private lemma norm_sq_toLp_real {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, inner_toLp_real hf hf]
  simp_rw [sq]

/-! ### 1. Independent standard Gaussian double array and concrete probability-space witness -/

section StdGaussianArray

/-- An array `z : ℕ → ℕ → Ω → ℝ` is an independent standard Gaussian double array under `P` if the
uncurried family `(m, n) ↦ z m n` is mutually independent under `P` and every entry `z m n` has the
standard normal distribution `ProbabilityTheory.gaussianReal 0 1`. -/
def IsStdGaussianArray {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z : ℕ → ℕ → Ω → ℝ) : Prop :=
  iIndepFun (fun p : ℕ × ℕ ↦ z p.1 p.2) P ∧ ∀ m n : ℕ, HasLaw (z m n) (gaussianReal 0 1) P

/-- Unfolded definition of `IsStdGaussianArray`. -/
theorem isStdGaussianArray_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (z : ℕ → ℕ → Ω → ℝ) :
    IsStdGaussianArray P z =
      (iIndepFun (fun p : ℕ × ℕ ↦ z p.1 p.2) P ∧
        ∀ m n : ℕ, HasLaw (z m n) (gaussianReal 0 1) P) := by rfl

/-- Equivalence characterization of `IsStdGaussianArray`. -/
@[simp, grind =]
theorem isStdGaussianArray_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z : ℕ → ℕ → Ω → ℝ} :
    IsStdGaussianArray P z ↔
      iIndepFun (fun p : ℕ × ℕ ↦ z p.1 p.2) P ∧
        ∀ m n : ℕ, HasLaw (z m n) (gaussianReal 0 1) P := by rfl

section API
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℕ → Ω → ℝ}

/-- Mutual independence of the uncurried family `(m, n) ↦ z m n`. -/
theorem IsStdGaussianArray.iIndepFun (hz : IsStdGaussianArray P z) :
    iIndepFun (fun p : ℕ × ℕ ↦ z p.1 p.2) P := hz.1

/-- Standard normal marginal law `HasLaw (z m n) (gaussianReal 0 1) P` of each entry. -/
theorem IsStdGaussianArray.hasLaw (hz : IsStdGaussianArray P z) (m n : ℕ) :
    HasLaw (z m n) (gaussianReal 0 1) P := hz.2 m n

/-- Any measure carrying an `IsStdGaussianArray` is a probability measure. -/
theorem IsStdGaussianArray.isProbabilityMeasure (hz : IsStdGaussianArray P z) :
    IsProbabilityMeasure P := hz.1.isProbabilityMeasure

/-- Almost-everywhere measurability of each entry `z m n`. -/
theorem IsStdGaussianArray.aemeasurable (hz : IsStdGaussianArray P z) (m n : ℕ) :
    AEMeasurable (z m n) P := (hz.2 m n).aemeasurable

/-- Every entry `z m n` has a Gaussian law (`HasGaussianLaw (z m n) P`). -/
theorem IsStdGaussianArray.hasGaussianLaw (hz : IsStdGaussianArray P z) (m n : ℕ) :
    HasGaussianLaw (z m n) P := (hz.2 m n).hasGaussianLaw

/-- The uncurried array `(p : ℕ × ℕ) ↦ z p.1 p.2` is a jointly Gaussian process. -/
theorem IsStdGaussianArray.isGaussianProcess_uncurry (hz : IsStdGaussianArray P z) :
    IsGaussianProcess (fun p : ℕ × ℕ ↦ z p.1 p.2) P where
  hasGaussianLaw I := (hz.1.restrict I).hasGaussianLaw fun p ↦ hz.hasGaussianLaw p.1.1 p.1.2

/-- Every entry `z m n` belongs to `Lp` for all finite exponents `p ≠ ∞`. -/
theorem IsStdGaussianArray.memLp (hz : IsStdGaussianArray P z) (m n : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (z m n) p P := (hz.hasGaussianLaw m n).memLp hp

/-- Every entry `z m n` is square-integrable (`MemLp (z m n) 2 P`). -/
theorem IsStdGaussianArray.memLp_two (hz : IsStdGaussianArray P z) (m n : ℕ) :
    MemLp (z m n) 2 P := (hz.hasGaussianLaw m n).memLp_two

/-- Every entry `z m n` is integrable under `P`. -/
theorem IsStdGaussianArray.integrable (hz : IsStdGaussianArray P z) (m n : ℕ) :
    Integrable (z m n) P := (hz.hasGaussianLaw m n).integrable

/-- Every entry `z m n` has expectation zero. -/
theorem IsStdGaussianArray.integral_eq_zero (hz : IsStdGaussianArray P z) (m n : ℕ) :
    ∫ ω, z m n ω ∂P = 0 := by
  simpa using (hz.2 m n).integral_comp (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable

/-- Every entry `z m n` has second moment equal to `1`. -/
theorem IsStdGaussianArray.integral_sq_eq_one (hz : IsStdGaussianArray P z) (m n : ℕ) :
    ∫ ω, (z m n ω) ^ 2 ∂P = 1 := by
  have h := (hz.2 m n).integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
  rw [Function.comp_def] at h
  rw [h, TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num

/-- Every entry `z m n` has variance equal to `1`. -/
theorem IsStdGaussianArray.variance_eq_one (hz : IsStdGaussianArray P z) (m n : ℕ) :
    variance (z m n) P = 1 := by
  have := hz.isProbabilityMeasure
  rw [variance_eq_sub (hz.memLp_two m n), hz.integral_eq_zero m n]
  simpa [Pi.pow_apply] using hz.integral_sq_eq_one m n

/-- Exact `L²(P)` orthogonality of the Gaussian array entries:
`∫ ω, z m n ω * z m' n' ω ∂P = if m = m' ∧ n = n' then 1 else 0`. -/
theorem IsStdGaussianArray.integral_mul_eq (hz : IsStdGaussianArray P z) (m n m' n' : ℕ) :
    ∫ ω, z m n ω * z m' n' ω ∂P = if m = m' ∧ n = n' then 1 else 0 := by
  by_cases h : m = m' ∧ n = n'
  · rcases h with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]; simpa only [sq] using hz.integral_sq_eq_one m n
  · rw [ite_eq_right h]
    have hp_ne : ((m, n) : ℕ × ℕ) ≠ (m', n') :=
      fun heq ↦ h ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    rw [(hz.1.indepFun hp_ne).integral_fun_mul_eq_mul_integral
      (hz.aemeasurable m n).aestronglyMeasurable (hz.aemeasurable m' n').aestronglyMeasurable,
      hz.integral_eq_zero m n, zero_mul]

/-- Exact covariance of two entries of `z`. -/
theorem IsStdGaussianArray.covariance_eq (hz : IsStdGaussianArray P z) (m n m' n' : ℕ) :
    covariance (z m n) (z m' n') P = if m = m' ∧ n = n' then 1 else 0 := by
  have := hz.isProbabilityMeasure
  rw [covariance_eq_sub (hz.memLp_two m n) (hz.memLp_two m' n'),
    hz.integral_eq_zero m n, zero_mul, sub_zero]
  exact hz.integral_mul_eq m n m' n'

end API

/-- Canonical sample space `ℕ × ℕ → ℝ` carrying an independent standard Gaussian double array. -/
abbrev stdGaussianArraySpace : Type := ℕ × ℕ → ℝ

/-- Infinite product probability measure `∏_{ℕ × ℕ} N(0, 1)` on `stdGaussianArraySpace`. -/
def stdGaussianArrayMeasure : Measure stdGaussianArraySpace :=
  Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)

/-- Unfolded definition of `stdGaussianArrayMeasure`. -/
theorem stdGaussianArrayMeasure_def :
    stdGaussianArrayMeasure = Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1) := by rfl

/-- Coordinate projections `(m, n) ↦ (ω ↦ ω (m, n))` on `stdGaussianArraySpace`. -/
def stdGaussianArrayCoord (m n : ℕ) (ω : stdGaussianArraySpace) : ℝ := ω (m, n)

/-- Unfolded definition of `stdGaussianArrayCoord`. -/
@[simp, grind =]
theorem stdGaussianArrayCoord_apply (m n : ℕ) (ω : stdGaussianArraySpace) :
    stdGaussianArrayCoord m n ω = ω (m, n) := by rfl

instance : IsProbabilityMeasure stdGaussianArrayMeasure := by
  rw [stdGaussianArrayMeasure_def]; infer_instance

/-- **Concrete non-vacuity witness for `IsStdGaussianArray`**: the coordinate projections on
`(ℕ × ℕ → ℝ, ∏ N(0, 1))` form an independent standard Gaussian double array. -/
theorem isStdGaussianArray_stdGaussianArrayCoord :
    IsStdGaussianArray stdGaussianArrayMeasure stdGaussianArrayCoord := by
  refine ⟨?_, fun m n ↦ ⟨(measurable_pi_apply (m, n)).aemeasurable, ?_⟩⟩
  · change iIndepFun (fun (p : ℕ × ℕ) (ω : ℕ × ℕ → ℝ) ↦ ω p)
      (Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1))
    exact iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
      (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  · change (Measure.infinitePi (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)).map
      (fun ω : ℕ × ℕ → ℝ ↦ ω (m, n)) = gaussianReal 0 1
    exact Measure.infinitePi_map_eval (fun _ : ℕ × ℕ ↦ gaussianReal 0 1) (m, n)

end StdGaussianArray

/-! ### 2. Smooth orthonormal basis of `L²([0, ∞))`, Laguerre witness, and Hermite `n = 0` check -/

section SmoothHalfLineONB

/-- A sequence `ψ : ℕ → ℝ → ℝ` is a smooth real orthonormal basis of `L²([0, ∞))` if every `ψ m` is
`C^∞` on `ℝ` and there exists a Hilbert basis of `Lp ℝ 2 (volume.restrict (Ici 0))` whose `m`-th
element agrees almost everywhere on `[0, ∞)` with `ψ m`. -/
def IsSmoothHalfLineONB (ψ : ℕ → ℝ → ℝ) : Prop :=
  (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ m)) ∧
    ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ici (0 : ℝ)))),
      ∀ m : ℕ, (b m : ℝ → ℝ) =ᵐ[volume.restrict (Ici (0 : ℝ))] ψ m

/-- Unfolded definition of `IsSmoothHalfLineONB`. -/
theorem isSmoothHalfLineONB_def (ψ : ℕ → ℝ → ℝ) :
    IsSmoothHalfLineONB ψ =
      ((∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ m)) ∧
        ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ici (0 : ℝ)))),
          ∀ m : ℕ, (b m : ℝ → ℝ) =ᵐ[volume.restrict (Ici (0 : ℝ))] ψ m) := by rfl

/-- Equivalence characterization of `IsSmoothHalfLineONB`. -/
@[simp, grind =]
theorem isSmoothHalfLineONB_iff {ψ : ℕ → ℝ → ℝ} :
    IsSmoothHalfLineONB ψ ↔
      (∀ m : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ m)) ∧
        ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ici (0 : ℝ)))),
          ∀ m : ℕ, (b m : ℝ → ℝ) =ᵐ[volume.restrict (Ici (0 : ℝ))] ψ m := by rfl

section HalfLineAPI
variable {ψ : ℕ → ℝ → ℝ}

/-- Every basis function `ψ m` of `IsSmoothHalfLineONB ψ` is `C^∞` on `ℝ`. -/
theorem IsSmoothHalfLineONB.contDiff (hψ : IsSmoothHalfLineONB ψ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (ψ m) := hψ.1 m

/-- Every basis function `ψ m` of `IsSmoothHalfLineONB ψ` is continuous on `ℝ`. -/
theorem IsSmoothHalfLineONB.continuous (hψ : IsSmoothHalfLineONB ψ) (m : ℕ) :
    Continuous (ψ m) := (hψ.contDiff m).continuous

/-- Every basis function `ψ m` belongs to `L²([0, ∞))`. -/
theorem IsSmoothHalfLineONB.memLp_two (hψ : IsSmoothHalfLineONB ψ) (m : ℕ) :
    MemLp (ψ m) 2 (volume.restrict (Ici (0 : ℝ))) :=
  let ⟨b, hb⟩ := hψ.2; (Lp.memLp (b m)).ae_eq (hb m)

private lemma inner_basis_toLp_eq_integral_Ici
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ici (0 : ℝ))))}
    (hb : ∀ m : ℕ, (b m : ℝ → ℝ) =ᵐ[volume.restrict (Ici (0 : ℝ))] ψ m)
    {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ici (0 : ℝ)))) (m : ℕ) :
    ⟪b m, hg.toLp g⟫ = ∫ s in Ici (0 : ℝ), g s * ψ m s := by
  have hm : MemLp (ψ m) 2 (volume.restrict (Ici (0 : ℝ))) := (Lp.memLp (b m)).ae_eq (hb m)
  have hbm : b m = hm.toLp (ψ m) := Lp.ext ((hb m).trans hm.coeFn_toLp.symm)
  rw [hbm, inner_toLp_real hm hg]; simp_rw [mul_comm (ψ m _)]

/-- Pointwise `L²([0, ∞))` orthonormality:
`∫ s in Ici 0, ψ m s * ψ k s = if m = k then 1 else 0`. -/
theorem IsSmoothHalfLineONB.integral_mul_eq (hψ : IsSmoothHalfLineONB ψ) (m k : ℕ) :
    ∫ s in Ici (0 : ℝ), ψ m s * ψ k s = if m = k then 1 else 0 := by
  obtain ⟨b, hb⟩ := hψ.2
  have hbm : b m = (hψ.memLp_two m).toLp (ψ m) :=
    Lp.ext ((hb m).trans (hψ.memLp_two m).coeFn_toLp.symm)
  rw [← inner_basis_toLp_eq_integral_Ici hb (hψ.memLp_two m) k, ← hbm,
    orthonormal_iff_ite.mp b.orthonormal k m]
  by_cases hmk : m = k
  · subst hmk; simp
  · rw [ite_eq_right (Ne.symm hmk), ite_eq_right hmk]

/-- Integrability of `s ↦ g s * ψ m s` on `[0, ∞)` for `g ∈ L²([0, ∞))`. -/
theorem IsSmoothHalfLineONB.integrableOn_mul (hψ : IsSmoothHalfLineONB ψ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ici (0 : ℝ)))) (m : ℕ) :
    IntegrableOn (fun s ↦ g s * ψ m s) (Ici (0 : ℝ)) :=
  hg.integrable_mul (hψ.memLp_two m)

/-- **Bessel / Parseval summability on `[0, ∞)`** for `g ∈ L²([0, ∞))`. -/
theorem IsSmoothHalfLineONB.summable_sq_integral_Ici (hψ : IsSmoothHalfLineONB ψ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ici (0 : ℝ)))) :
    Summable (fun m : ℕ ↦ (∫ s in Ici (0 : ℝ), g s * ψ m s) ^ 2) := by
  obtain ⟨b, hb⟩ := hψ.2
  refine (b.summable_norm_sq_inner (hg.toLp g)).congr fun m ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, inner_basis_toLp_eq_integral_Ici hb hg m]

/-- **Parseval's identity on `[0, ∞)`**: for `g ∈ L²([0, ∞))`,
`∑' m : ℕ, (∫ s in Ici 0, g s * ψ m s) ^ 2 = ∫ s in Ici 0, (g s) ^ 2`. -/
theorem IsSmoothHalfLineONB.tsum_sq_integral_Ici (hψ : IsSmoothHalfLineONB ψ) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ici (0 : ℝ)))) :
    ∑' m : ℕ, (∫ s in Ici (0 : ℝ), g s * ψ m s) ^ 2 = ∫ s in Ici (0 : ℝ), (g s) ^ 2 := by
  obtain ⟨b, hb⟩ := hψ.2
  have hcoef : (fun m : ℕ ↦ ‖⟪b m, hg.toLp g⟫‖ ^ 2) =
      fun m : ℕ ↦ (∫ s in Ici (0 : ℝ), g s * ψ m s) ^ 2 := by
    ext m; rw [Real.norm_eq_abs, sq_abs, inner_basis_toLp_eq_integral_Ici hb hg m]
  rw [← hcoef, b.tsum_norm_sq_inner (hg.toLp g), norm_sq_toLp_real hg]

/-- **Polarized Parseval summability on `[0, ∞)`** for `g₁, g₂ ∈ L²([0, ∞))`. -/
theorem IsSmoothHalfLineONB.summable_mul_integral_Ici (hψ : IsSmoothHalfLineONB ψ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ici (0 : ℝ))))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Ici (0 : ℝ)))) :
    Summable (fun m : ℕ ↦
      (∫ s in Ici (0 : ℝ), g₁ s * ψ m s) * (∫ s in Ici (0 : ℝ), g₂ s * ψ m s)) := by
  obtain ⟨b, hb⟩ := hψ.2
  refine (b.hasSum_inner_mul_inner (hg₁.toLp g₁) (hg₂.toLp g₂)).summable.congr fun m ↦ ?_
  rw [real_inner_comm (b m), inner_basis_toLp_eq_integral_Ici hb hg₁ m,
    inner_basis_toLp_eq_integral_Ici hb hg₂ m]

/-- **Polarized Parseval's identity on `[0, ∞)`** for `g₁, g₂ ∈ L²([0, ∞))`:
`∑' m : ℕ, (∫ s in Ici 0, g₁ s * ψ m s) * (∫ s in Ici 0, g₂ s * ψ m s) =
∫ s in Ici 0, g₁ s * g₂ s`. -/
theorem IsSmoothHalfLineONB.tsum_mul_integral_Ici (hψ : IsSmoothHalfLineONB ψ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ici (0 : ℝ))))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Ici (0 : ℝ)))) :
    ∑' m : ℕ, (∫ s in Ici (0 : ℝ), g₁ s * ψ m s) * (∫ s in Ici (0 : ℝ), g₂ s * ψ m s) =
      ∫ s in Ici (0 : ℝ), g₁ s * g₂ s := by
  obtain ⟨b, hb⟩ := hψ.2
  have hcoef : (fun m : ℕ ↦ ⟪hg₁.toLp g₁, b m⟫ * ⟪b m, hg₂.toLp g₂⟫) =
      fun m : ℕ ↦ (∫ s in Ici (0 : ℝ), g₁ s * ψ m s) * (∫ s in Ici (0 : ℝ), g₂ s * ψ m s) := by
    ext m
    rw [real_inner_comm (b m), inner_basis_toLp_eq_integral_Ici hb hg₁ m,
      inner_basis_toLp_eq_integral_Ici hb hg₂ m]
  rw [← hcoef, (b.hasSum_inner_mul_inner (hg₁.toLp g₁) (hg₂.toLp g₂)).tsum_eq,
    inner_toLp_real hg₁ hg₂]

private lemma memLp_indicator_Icc_Ici {t : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) :
    MemLp ((Icc (0 : ℝ) t).indicator f) 2 (volume.restrict (Ici (0 : ℝ))) := by
  rwa [memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet,
    Measure.restrict_restrict_of_subset Icc_subset_Ici_self]

private lemma integral_Ici_indicator_Icc_mul {t : ℝ} (ht : 0 ≤ t) (f h : ℝ → ℝ) :
    ∫ s in Ici (0 : ℝ), (Icc (0 : ℝ) t).indicator f s * h s = ∫ s in (0 : ℝ)..t, f s * h s := by
  have heq : (fun s ↦ (Icc (0 : ℝ) t).indicator f s * h s) =
      (Icc (0 : ℝ) t).indicator (fun s ↦ f s * h s) := by
    ext s; by_cases hs : s ∈ Icc (0 : ℝ) t <;> simp [hs]
  rw [heq, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr Icc_subset_Ici_self,
    intervalIntegral.integral_of_le ht, integral_Icc_eq_integral_Ioc]

/-- **Polarized Parseval summability on `[0, t]`** (`0 ≤ t`, interval integral form). -/
theorem IsSmoothHalfLineONB.summable_mul_intervalIntegral (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Icc (0 : ℝ) t)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc (0 : ℝ) t))) :
    Summable (fun m : ℕ ↦
      (∫ s in (0 : ℝ)..t, f₁ s * ψ m s) * (∫ s in (0 : ℝ)..t, f₂ s * ψ m s)) := by
  refine (hψ.summable_mul_integral_Ici (memLp_indicator_Icc_Ici hf₁)
    (memLp_indicator_Icc_Ici hf₂)).congr fun m ↦ ?_
  rw [integral_Ici_indicator_Icc_mul ht, integral_Ici_indicator_Icc_mul ht]

/-- **Polarized Parseval's identity on `[0, t]`** (`0 ≤ t`, interval integral form): for
`f₁, f₂ ∈ L²([0, t])`,
`∑' m : ℕ, (∫ s in 0..t, f₁ s * ψ m s) * (∫ s in 0..t, f₂ s * ψ m s) =
∫ s in 0..t, f₁ s * f₂ s`. -/
theorem IsSmoothHalfLineONB.tsum_mul_intervalIntegral (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : MemLp f₁ 2 (volume.restrict (Icc (0 : ℝ) t)))
    (hf₂ : MemLp f₂ 2 (volume.restrict (Icc (0 : ℝ) t))) :
    ∑' m : ℕ, (∫ s in (0 : ℝ)..t, f₁ s * ψ m s) * (∫ s in (0 : ℝ)..t, f₂ s * ψ m s) =
      ∫ s in (0 : ℝ)..t, f₁ s * f₂ s := by
  have hp := hψ.tsum_mul_integral_Ici (memLp_indicator_Icc_Ici hf₁) (memLp_indicator_Icc_Ici hf₂)
  simp_rw [integral_Ici_indicator_Icc_mul ht] at hp
  rw [hp]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  simp [hs]

/-- **Parseval's identity on `[0, t]`** (`0 ≤ t`, interval integral norm-square form). -/
theorem IsSmoothHalfLineONB.tsum_sq_intervalIntegral (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) :
    ∑' m : ℕ, (∫ s in (0 : ℝ)..t, f s * ψ m s) ^ 2 = ∫ s in (0 : ℝ)..t, (f s) ^ 2 := by
  simpa only [sq] using hψ.tsum_mul_intervalIntegral ht hf hf

/-- **Summability of squared `[0, t]` expansion coefficients** (`0 ≤ t`, `f ∈ L²([0, t])`). -/
theorem IsSmoothHalfLineONB.summable_sq_intervalIntegral (hψ : IsSmoothHalfLineONB ψ)
    {t : ℝ} (ht : 0 ≤ t) {f : ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Icc (0 : ℝ) t))) :
    Summable (fun m : ℕ ↦ (∫ s in (0 : ℝ)..t, f s * ψ m s) ^ 2) := by
  simpa only [sq] using hψ.summable_mul_intervalIntegral ht hf hf

end HalfLineAPI

/-- Smooth orthonormal Laguerre function `L_m^*(t) = Q_m^{(1, 1)}(t) e^{-t / 2}` on `ℝ`, forming a
smooth real orthonormal basis of `L²([0, ∞))`. -/
def laguerreHalfLineBasis (m : ℕ) (t : ℝ) : ℝ :=
  (Polynomial.orthonormalLaguerrePoly 1 1 m).eval t * Real.exp (-t / 2)

/-- Unfolded definition of `laguerreHalfLineBasis`. -/
theorem laguerreHalfLineBasis_def (m : ℕ) (t : ℝ) :
    laguerreHalfLineBasis m t =
      (Polynomial.orthonormalLaguerrePoly 1 1 m).eval t * Real.exp (-t / 2) := by rfl

/-- Zeroth Laguerre half-line basis function `laguerreHalfLineBasis 0 t = e^{-t / 2}`. -/
@[simp]
theorem laguerreHalfLineBasis_zero (t : ℝ) : laguerreHalfLineBasis 0 t = Real.exp (-t / 2) := by
  simp [laguerreHalfLineBasis_def]

private lemma restrict_Ici_withDensity_exp_neg_eq_gammaMeasure :
    (volume.restrict (Ici (0 : ℝ))).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (-t))) =
      gammaMeasure 1 1 := by
  rw [← withDensity_indicator measurableSet_Ici,
    TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal]
  congr 1; ext t
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem ht, TauCeti.Probability.gammaPDFReal_of_nonneg ht]; simp
  · rw [indicator_of_notMem ht, gammaPDFReal, ite_eq_right ht, ENNReal.ofReal_zero]

private lemma integral_orthonormalLaguerrePoly_mul_exp_neg_Ici (m k : ℕ) :
    ∫ t in Ici (0 : ℝ),
        (Polynomial.orthonormalLaguerrePoly 1 1 m).eval t *
          (Polynomial.orthonormalLaguerrePoly 1 1 k).eval t * Real.exp (-t) =
      if m = k then 1 else 0 := by
  rw [← Polynomial.integral_orthonormalLaguerrePoly_mul_gammaMeasure zero_lt_one zero_lt_one m k,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi zero_lt_one zero_lt_one,
    ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, one_mul,
    smul_eq_mul]
  ring

private lemma exp_moment_restrict_Ici_exp_neg :
    ∃ a : ℝ, 0 < a ∧ Integrable (fun t : ℝ ↦ Real.exp (a * |t|))
      ((volume.restrict (Ici (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (Real.exp (-t))) := by
  refine ⟨1 / 2, by positivity, ?_⟩
  rw [restrict_Ici_withDensity_exp_neg_eq_gammaMeasure]
  refine (TauCeti.Probability.integrable_exp_mul_id_gammaMeasure zero_lt_one zero_lt_one
    (by norm_num : (1 / 2 : ℝ) < 1)).congr ?_
  filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure 1 1] with t ht
  rw [abs_of_pos ht]

/-- **Concrete non-vacuity witness for `IsSmoothHalfLineONB`**: the Laguerre functions
`laguerreHalfLineBasis m t = Q_m(t) * exp(-t / 2)` are `C^∞` on `ℝ` and form a complete
orthonormal basis of `L²([0, ∞))`. -/
theorem isSmoothHalfLineONB_laguerreHalfLineBasis :
    IsSmoothHalfLineONB laguerreHalfLineBasis := by
  refine ⟨fun m ↦ ?_, ?_⟩
  · let P := Polynomial.orthonormalLaguerrePoly 1 1 m
    have hpoly : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ P.eval t) := by
      rw [show (fun t : ℝ ↦ P.eval t) =
        fun t : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * t ^ i from
          funext P.eval_eq_sum_range]
      exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)
    exact hpoly.mul (by fun_prop)
  · let f : ℕ → ℝ → ℝ := fun m t ↦ (Polynomial.orthonormalLaguerrePoly 1 1 m).eval t
    let w : ℝ → ℝ := fun t ↦ Real.exp (-t)
    let c : ℕ → ℝ := fun _ ↦ 1
    have hwpos : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), 0 < w t :=
      .of_forall fun t ↦ Real.exp_pos (-t)
    have hwm : AEMeasurable w (volume.restrict (Ici (0 : ℝ))) := by fun_prop
    have hc : ∀ m, 0 < c m := fun _ ↦ one_pos
    have hmem := fun m ↦ TauCeti.memLp_two_bareNormalized (𝕜 := ℝ)
      exp_moment_restrict_Ici_exp_neg (Polynomial.orthonormalLaguerrePoly 1 1) c m
    have hcomp := TauCeti.orthogonal_span_range_bareNormalizedLp_eq_bot (𝕜 := ℝ)
      (Polynomial.orthonormalLaguerrePoly 1 1) w c
      (Polynomial.degree_orthonormalLaguerrePoly zero_lt_one zero_lt_one)
      hc exp_moment_restrict_Ici_exp_neg hmem
    refine ⟨TauCeti.hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) f w c hwpos hwm hc
      integral_orthonormalLaguerrePoly_mul_exp_neg_Ici hmem hcomp, fun m ↦ ?_⟩
    filter_upwards [TauCeti.coeFn_hilbertBasisOfOrthogonalSystem (𝕜 := ℝ) f w c hwpos hwm hc
      integral_orthonormalLaguerrePoly_mul_exp_neg_Ici hmem hcomp m] with t ht
    have hexp : Real.exp (-t) = Real.exp (-t / 2) * Real.exp (-t / 2) := by
      rw [← Real.exp_add]; ring_nf
    have hsqrt : Real.sqrt (Real.exp (-t)) = Real.exp (-t / 2) := by
      rw [hexp]; exact Real.sqrt_mul_self (Real.exp_pos _).le
    simpa [laguerreHalfLineBasis_def, f, w, c, hsqrt] using ht

private lemma tsum_sq_integral_hermiteFunction_zero_mul_succ :
    ∑' n : ℕ, (∫ ξ : ℝ, TauCeti.hermiteFunction 0 ξ * TauCeti.hermiteFunction (n + 1) ξ) ^ 2 =
      0 := by
  have hzero : ∀ n : ℕ,
      (∫ ξ : ℝ, TauCeti.hermiteFunction 0 ξ * TauCeti.hermiteFunction (n + 1) ξ) ^ 2 = 0 := fun n ↦
    by rw [TauCeti.integral_hermiteFunction_mul_hermiteFunction 0 (n + 1),
      ite_eq_right (Nat.zero_ne_add_one n), sq, mul_zero]
  simp_rw [hzero]; exact tsum_zero

private lemma integral_sq_hermiteFunction_zero :
    ∫ ξ : ℝ, (TauCeti.hermiteFunction 0 ξ) ^ 2 = 1 := by
  simpa only [sq] using TauCeti.integral_hermiteFunction_zero_mul_self

/-- **Hermite `n = 0` necessity witness**: omitting mode `0` from `TauCeti.hermiteFunction` breaks
`L²(ℝ)` Parseval completeness (`0 ≠ 1` at `f = TauCeti.hermiteFunction 0`). -/
theorem not_parseval_hermiteFunction_Ici_one :
    ¬ ∀ f : ℝ → ℝ, MemLp f 2 (volume : Measure ℝ) →
      ∑' n : ℕ, (∫ ξ : ℝ, f ξ * TauCeti.hermiteFunction (n + 1) ξ) ^ 2 = ∫ ξ : ℝ, (f ξ) ^ 2 := by
  intro h
  have h0 := h (TauCeti.hermiteFunction 0) (TauCeti.memLp_two_hermiteFunction 0)
  rw [tsum_sq_integral_hermiteFunction_zero_mul_succ, integral_sq_hermiteFunction_zero] at h0
  exact zero_ne_one h0

end SmoothHalfLineONB

/-! ### 3. Square partial sums of double Gaussian series: `L²(P)`, a.s., and Gaussianity -/

section DoubleGaussianSeries

/-- Square partial sum `∑_{m < N} ∑_{n < N} c m n * z m n ω` of a double Gaussian series. -/
def doubleGaussianPartialSum {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ) (c : ℕ → ℕ → ℝ)
    (N : ℕ) (ω : Ω) : ℝ :=
  ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, c m n * z m n ω

/-- Unfolded definition of `doubleGaussianPartialSum`. -/
theorem doubleGaussianPartialSum_def {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ) (c : ℕ → ℕ → ℝ)
    (N : ℕ) (ω : Ω) :
    doubleGaussianPartialSum z c N ω =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, c m n * z m n ω := by rfl

/-- At `N = 0`, `doubleGaussianPartialSum` vanishes identically. -/
@[simp, grind =]
theorem doubleGaussianPartialSum_zero {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ) (c : ℕ → ℕ → ℝ) (ω : Ω) :
    doubleGaussianPartialSum z c 0 ω = 0 := by simp [doubleGaussianPartialSum_def]

/-- Canonical pointwise limit `limUnder atTop (fun N ↦ doubleGaussianPartialSum z c N ω)` of the
square partial sums of a double Gaussian series. -/
def doubleGaussianSum {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ) (c : ℕ → ℕ → ℝ) (ω : Ω) : ℝ :=
  limUnder atTop (fun N : ℕ ↦ doubleGaussianPartialSum z c N ω)

/-- Unfolded definition of `doubleGaussianSum`. -/
theorem doubleGaussianSum_def {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ) (c : ℕ → ℕ → ℝ) (ω : Ω) :
    doubleGaussianSum z c ω = limUnder atTop (fun N : ℕ ↦ doubleGaussianPartialSum z c N ω) := by
  rfl

/-- Equivalence between square-summability over `ℕ × ℕ` and iterated square-summability. -/
theorem summable_sq_uncurry_iff (c : ℕ → ℕ → ℝ) :
    Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2) ↔
      (∀ m : ℕ, Summable (fun n : ℕ ↦ (c m n) ^ 2)) ∧
        Summable (fun m : ℕ ↦ ∑' n : ℕ, (c m n) ^ 2) :=
  summable_prod_of_nonneg fun _ ↦ sq_nonneg _

/-- Iterated `tsum` formula for a square-summable real double array `c`. -/
theorem tsum_sq_uncurry_eq {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    ∑' p : ℕ × ℕ, (c p.1 p.2) ^ 2 = ∑' m : ℕ, ∑' n : ℕ, (c m n) ^ 2 :=
  hc.tsum_prod' ((summable_sq_uncurry_iff c).mp hc).1

/-- Cauchy–Schwarz summability of `p ↦ c₁ p.1 p.2 * c₂ p.1 p.2` for square-summable `c₁, c₂`. -/
theorem summable_mul_of_summable_sq {c₁ c₂ : ℕ → ℕ → ℝ}
    (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    Summable (fun p : ℕ × ℕ ↦ c₁ p.1 p.2 * c₂ p.1 p.2) := by
  refine Summable.of_norm_bounded ((hc₁.add hc₂).mul_left (1 / 2 : ℝ)) fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|c₁ p.1 p.2| - |c₂ p.1 p.2|), sq_abs (c₁ p.1 p.2), sq_abs (c₂ p.1 p.2)]

/-- Iterated `tsum` formula for the inner product of two square-summable real double arrays. -/
theorem tsum_mul_uncurry_eq {c₁ c₂ : ℕ → ℕ → ℝ}
    (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    ∑' p : ℕ × ℕ, c₁ p.1 p.2 * c₂ p.1 p.2 = ∑' m : ℕ, ∑' n : ℕ, c₁ m n * c₂ m n := by
  have habs := (summable_mul_of_summable_sq hc₁ hc₂).abs
  have hrow : ∀ m : ℕ, Summable (fun n : ℕ ↦ c₁ m n * c₂ m n) := fun m ↦
    ((summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mp habs).1 m |>.of_abs
  exact (summable_mul_of_summable_sq hc₁ hc₂).tsum_prod' hrow

private lemma summable_sq_add {c₁ c₂ : ℕ → ℕ → ℝ}
    (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2 + c₂ p.1 p.2) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_) ((hc₁.add hc₂).mul_left 2)
  nlinarith [sq_nonneg (c₁ p.1 p.2 - c₂ p.1 p.2)]

private lemma summable_sq_sub {c₁ c₂ : ℕ → ℕ → ℝ}
    (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2 - c₂ p.1 p.2) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun p ↦ ?_) ((hc₁.add hc₂).mul_left 2)
  nlinarith [sq_nonneg (c₁ p.1 p.2 + c₂ p.1 p.2)]

private def shellSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)) \ (Finset.range k ×ˢ Finset.range k)

private lemma mem_shellSet_iff {p : ℕ × ℕ} {k : ℕ} : p ∈ shellSet k ↔ max p.1 p.2 = k := by
  simp only [shellSet, Finset.mem_sdiff, Finset.mem_product, Finset.mem_range]; omega

private lemma pairwiseDisjoint_shellSet : (Set.univ : Set ℕ).PairwiseDisjoint shellSet := by
  intro i _ j _ hij; change Disjoint (shellSet i) (shellSet j); rw [Finset.disjoint_left]
  exact fun _ hpi hpj ↦ hij ((mem_shellSet_iff.mp hpi).symm.trans (mem_shellSet_iff.mp hpj))

private lemma biUnion_range_shellSet (N : ℕ) :
    (Finset.range N).biUnion shellSet = Finset.range N ×ˢ Finset.range N := by
  ext p; simp only [Finset.mem_biUnion, Finset.mem_range, mem_shellSet_iff, Finset.mem_product]
  exact ⟨fun ⟨k, hk, hmax⟩ ↦ by omega, fun ⟨h1, h2⟩ ↦ ⟨max p.1 p.2, by omega, rfl⟩⟩

private lemma doubleGaussianPartialSum_eq_sum_product {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ)
    (c : ℕ → ℕ → ℝ) (N : ℕ) (ω : Ω) :
    doubleGaussianPartialSum z c N ω =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, c p.1 p.2 * z p.1 p.2 ω := by
  rw [doubleGaussianPartialSum_def, ← Finset.sum_product']

private lemma doubleGaussianPartialSum_eq_sum_shells {Ω : Type*} (z : ℕ → ℕ → Ω → ℝ)
    (c : ℕ → ℕ → ℝ) (N : ℕ) (ω : Ω) :
    doubleGaussianPartialSum z c N ω =
      ∑ k ∈ Finset.range N, ∑ p ∈ shellSet k, c p.1 p.2 * z p.1 p.2 ω := by
  rw [doubleGaussianPartialSum_eq_sum_product, ← biUnion_range_shellSet N,
    Finset.sum_biUnion (pairwiseDisjoint_shellSet.subset (Set.subset_univ _))]

private lemma tendsto_range_product_atTop :
    Tendsto (fun N : ℕ ↦ Finset.range N ×ˢ Finset.range N) atTop atTop := by
  rw [tendsto_atTop_atTop]
  refine fun F ↦ ⟨F.sup (fun p ↦ max p.1 p.2 + 1), fun N hN p hp ↦ ?_⟩
  have hle : max p.1 p.2 + 1 ≤ N := (Finset.le_sup hp).trans hN
  simp only [Finset.mem_product, Finset.mem_range]; omega

section SeriesProofs
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {z : ℕ → ℕ → Ω → ℝ}

private lemma memLp_two_finsetSum_array (hz : IsStdGaussianArray P z)
    (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) :
    MemLp (fun ω ↦ ∑ p ∈ S, a p * z p.1 p.2 ω) 2 P :=
  memLp_finsetSum S fun p _ ↦ (hz.memLp_two p.1 p.2).const_mul (a p)

private lemma integral_finsetSum_array_eq_zero (hz : IsStdGaussianArray P z)
    (S : Finset (ℕ × ℕ)) (a : ℕ × ℕ → ℝ) :
    ∫ ω, (∑ p ∈ S, a p * z p.1 p.2 ω) ∂P = 0 := by
  rw [integral_finsetSum S fun p _ ↦ (hz.integrable p.1 p.2).const_mul (a p)]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [integral_const_mul, hz.integral_eq_zero p.1 p.2, mul_zero]

private lemma integral_finsetSum_mul_finsetSum_array (hz : IsStdGaussianArray P z)
    (S₁ S₂ : Finset (ℕ × ℕ)) (a₁ a₂ : ℕ × ℕ → ℝ) :
    ∫ ω, (∑ p ∈ S₁, a₁ p * z p.1 p.2 ω) * (∑ q ∈ S₂, a₂ q * z q.1 q.2 ω) ∂P =
      ∑ p ∈ S₁ ∩ S₂, a₁ p * a₂ p := by
  have hprod : ∀ p q : ℕ × ℕ,
      Integrable (fun ω ↦ (a₁ p * a₂ q) * (z p.1 p.2 ω * z q.1 q.2 ω)) P := fun p q ↦
    ((hz.memLp_two p.1 p.2).integrable_mul (hz.memLp_two q.1 q.2)).const_mul (a₁ p * a₂ q)
  have hexp : (fun ω ↦ (∑ p ∈ S₁, a₁ p * z p.1 p.2 ω) * (∑ q ∈ S₂, a₂ q * z q.1 q.2 ω)) =
      fun ω ↦ ∑ p ∈ S₁, ∑ q ∈ S₂, (a₁ p * a₂ q) * (z p.1 p.2 ω * z q.1 q.2 ω) := by
    ext ω; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, integral_finsetSum S₁ fun p _ ↦ integrable_finsetSum S₂ fun q _ ↦ hprod p q]
  have hinner : ∀ p ∈ S₁,
      ∫ ω, (∑ q ∈ S₂, (a₁ p * a₂ q) * (z p.1 p.2 ω * z q.1 q.2 ω)) ∂P =
        if p ∈ S₂ then a₁ p * a₂ p else 0 := by
    intro p _; rw [integral_finsetSum S₂ fun q _ ↦ hprod p q]
    have hq_eval : ∀ q ∈ S₂, ∫ ω, (a₁ p * a₂ q) * (z p.1 p.2 ω * z q.1 q.2 ω) ∂P =
        if p = q then a₁ p * a₂ q else 0 := fun q _ ↦ by
      rw [integral_const_mul, hz.integral_mul_eq p.1 p.2 q.1 q.2]
      by_cases hpq : p = q
      · subst hpq; simp
      · have hne : ¬(p.1 = q.1 ∧ p.2 = q.2) := by rwa [← Prod.ext_iff]
        rw [ite_eq_right hne, ite_eq_right hpq, mul_zero]
    rw [Finset.sum_congr rfl hq_eval, Finset.sum_ite_eq S₂ p (fun q ↦ a₁ p * a₂ q)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.filter_mem_eq_inter]

private lemma isGaussianProcess_finsetSum_array {S : Type*} (hz : IsStdGaussianArray P z)
    (J : S → Finset (ℕ × ℕ)) (a : S → ℕ × ℕ → ℝ) :
    IsGaussianProcess (fun s ω ↦ ∑ p ∈ J s, a s p * z p.1 p.2 ω) P :=
  hz.isGaussianProcess_uncurry.of_isGaussianProcess fun s ↦
    ⟨J s, ∑ q : J s, a s q.1 • ContinuousLinearMap.proj q, fun ω ↦ by
      simpa using (Finset.sum_attach (J s) (fun p ↦ a s p * z p.1 p.2 ω)).symm⟩

private lemma iIndepFun_shells (hz : IsStdGaussianArray P z) (c : ℕ → ℕ → ℝ) :
    ProbabilityTheory.iIndepFun (fun k ω ↦ ∑ p ∈ shellSet k, c p.1 p.2 * z p.1 p.2 ω) P := by
  have := hz.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ ∑ p ∈ shellSet k, c p.1 p.2 * z p.1 p.2 ω
  have hgp : IsGaussianProcess X P :=
    isGaussianProcess_finsetSum_array hz shellSet fun _ p ↦ c p.1 p.2
  rw [iIndepFun_iff_finset]; intro I
  refine (hgp.hasGaussianLaw I).iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  have hdisj : Disjoint (shellSet i.1) (shellSet j.1) :=
    pairwiseDisjoint_shellSet (Set.mem_univ _) (Set.mem_univ _) (Subtype.coe_ne_coe.mpr hij)
  change covariance (X i.1) (X j.1) P = 0
  rw [covariance_eq_sub (memLp_two_finsetSum_array hz (shellSet i.1) _)
      (memLp_two_finsetSum_array hz (shellSet j.1) _),
    integral_finsetSum_array_eq_zero hz, zero_mul, sub_zero]
  change ∫ ω, X i.1 ω * X j.1 ω ∂P = 0
  rw [integral_finsetSum_mul_finsetSum_array hz, Finset.disjoint_iff_inter_eq_empty.mp hdisj,
    Finset.sum_empty]

/-- Every square partial sum `doubleGaussianPartialSum z c N` belongs to `L²(P)`. -/
theorem IsStdGaussianArray.memLp_two_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    (c : ℕ → ℕ → ℝ) (N : ℕ) : MemLp (doubleGaussianPartialSum z c N) 2 P := by
  rw [show doubleGaussianPartialSum z c N =
      fun ω ↦ ∑ p ∈ Finset.range N ×ˢ Finset.range N, c p.1 p.2 * z p.1 p.2 ω from
    funext (doubleGaussianPartialSum_eq_sum_product z c N)]
  exact memLp_two_finsetSum_array hz _ _

/-- Every square partial sum `doubleGaussianPartialSum z c N` has expectation `0`. -/
theorem IsStdGaussianArray.integral_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    (c : ℕ → ℕ → ℝ) (N : ℕ) : ∫ ω, doubleGaussianPartialSum z c N ω ∂P = 0 := by
  simp_rw [doubleGaussianPartialSum_eq_sum_product]; exact integral_finsetSum_array_eq_zero hz _ _

/-- Exact second moment of a square partial sum `doubleGaussianPartialSum z c N`. -/
theorem IsStdGaussianArray.integral_sq_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    (c : ℕ → ℕ → ℝ) (N : ℕ) :
    ∫ ω, (doubleGaussianPartialSum z c N ω) ^ 2 ∂P =
      ∑ m ∈ Finset.range N, ∑ n ∈ Finset.range N, (c m n) ^ 2 := by
  simp_rw [doubleGaussianPartialSum_eq_sum_product, sq]
  rw [integral_finsetSum_mul_finsetSum_array hz, Finset.inter_self]
  simp_rw [← sq]
  exact Finset.sum_product (Finset.range N) (Finset.range N) (fun p ↦ (c p.1 p.2) ^ 2)

/-- **Almost-sure convergence of square partial sums of a double Gaussian series**: if
`∑_{m, n} c_{m, n} ^ 2 < ∞`, then `doubleGaussianPartialSum z c N ω` converges `P`-almost surely to
`doubleGaussianSum z c ω` as `N → ∞`. -/
theorem IsStdGaussianArray.ae_tendsto_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    ∀ᵐ ω ∂P, Tendsto (fun N ↦ doubleGaussianPartialSum z c N ω)
      atTop (𝓝 (doubleGaussianSum z c ω)) := by
  have := hz.isProbabilityMeasure
  let X : ℕ → Ω → ℝ := fun k ω ↦ ∑ p ∈ shellSet k, c p.1 p.2 * z p.1 p.2 ω
  let ι1 : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hι1_meas : Measurable ι1 := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hι1_norm : ∀ r : ℝ, ‖ι1 r‖ = |r| := fun r ↦ by
    rw [EuclideanSpace.norm_eq]; simp [ι1, Real.sqrt_sq_eq_abs]
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin 1) := fun k ↦ ι1 ∘ X k
  have hY_ind : ProbabilityTheory.iIndepFun Y P :=
    (iIndepFun_shells hz c).comp (fun _ ↦ ι1) (fun _ ↦ hι1_meas)
  have hX_Lp : ∀ k, MemLp (X k) 2 P := fun k ↦
    memLp_two_finsetSum_array hz (shellSet k) (fun p ↦ c p.1 p.2)
  have hlip : LipschitzWith 1 ι1 := LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, Real.dist_eq]
    rw [show ι1 a - ι1 b = ι1 (a - b) by ext; rfl, hι1_norm]
  have hY_Lp : ∀ k, MemLp (Y k) 2 P := fun k ↦
    hlip.comp_memLp (by ext; rfl) (hX_Lp k)
  have hY_mean : ∀ k, ∫ ω, Y k ω ∂P = 0 := fun k ↦ by
    let L1 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      { toFun := ι1, map_add' := fun _ _ ↦ by ext; rfl, map_smul' := fun _ _ ↦ by ext; rfl
        cont := hlip.continuous }
    change ∫ ω, L1 (X k ω) ∂P = 0
    rw [L1.integral_comp_comm ((hX_Lp k).integrable one_le_two),
      integral_finsetSum_array_eq_zero hz, map_zero]
  have hY_var : ∀ k, ∫ ω, ‖Y k ω‖ ^ 2 ∂P = ∑ p ∈ shellSet k, (c p.1 p.2) ^ 2 := fun k ↦ by
    have hpt : (fun ω ↦ ‖Y k ω‖ ^ 2) = fun ω ↦ X k ω * X k ω := by
      ext ω; change ‖ι1 (X k ω)‖ ^ 2 = X k ω * X k ω; rw [hι1_norm, sq_abs, sq]
    rw [hpt, integral_finsetSum_mul_finsetSum_array hz, Finset.inter_self]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have hY_sum : Summable (fun k ↦ ∫ ω, ‖Y k ω‖ ^ 2 ∂P) := by
    simp_rw [hY_var]
    refine summable_of_sum_range_le (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (c := ∑' p : ℕ × ℕ, (c p.1 p.2) ^ 2) fun N ↦ ?_
    rw [← Finset.sum_biUnion (pairwiseDisjoint_shellSet.subset (Set.subset_univ _)),
      biUnion_range_shellSet N]
    exact hc.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
  filter_upwards [ProbabilityTheory.ae_exists_tendsto_sum_range_of_summable_norm_sq
    hY_ind hY_Lp hY_mean hY_sum] with ω ⟨S, hS⟩
  have hproj : Tendsto (fun N ↦ (∑ k ∈ Finset.range N, Y k ω).ofLp 0) atTop (𝓝 (S.ofLp 0)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).tendsto S).comp hS
  have hsum_eq : (fun N ↦ (∑ k ∈ Finset.range N, Y k ω).ofLp 0) =
      fun N ↦ doubleGaussianPartialSum z c N ω := by
    ext N; rw [doubleGaussianPartialSum_eq_sum_shells]; simp [Y, ι1, X]
  rw [hsum_eq] at hproj
  rwa [doubleGaussianSum_def, hproj.limUnder_eq]

private lemma exists_lp_limit_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    ∃ L : Lp ℝ 2 P,
      Tendsto (fun N : ℕ ↦
        (hz.memLp_two_doubleGaussianPartialSum c N).toLp (doubleGaussianPartialSum z c N))
        atTop (𝓝 L) ∧
      (L : Ω → ℝ) =ᵐ[P] doubleGaussianSum z c := by
  let V : ℕ → Lp ℝ 2 P := fun N ↦
    (hz.memLp_two_doubleGaussianPartialSum c N).toLp (doubleGaussianPartialSum z c N)
  let a : ℕ → ℝ := fun N ↦ ∑ p ∈ Finset.range N ×ˢ Finset.range N, (c p.1 p.2) ^ 2
  have ha_cauchy : CauchySeq a := (hc.hasSum.comp tendsto_range_product_atTop).cauchySeq
  have hdist_sq : ∀ {M N : ℕ}, M ≤ N → ‖V N - V M‖ ^ 2 = a N - a M := by
    intro M N hMN
    have hsub : Finset.range M ×ˢ Finset.range M ⊆ Finset.range N ×ˢ Finset.range N :=
      Finset.product_subset_product (Finset.range_mono hMN) (Finset.range_mono hMN)
    set Δ := (Finset.range N ×ˢ Finset.range N) \ (Finset.range M ×ˢ Finset.range M)
    have hdiff_pt : ∀ ω, doubleGaussianPartialSum z c N ω - doubleGaussianPartialSum z c M ω =
        ∑ p ∈ Δ, c p.1 p.2 * z p.1 p.2 ω := fun ω ↦ by
      rw [doubleGaussianPartialSum_eq_sum_product, doubleGaussianPartialSum_eq_sum_product,
        Finset.sum_sdiff_eq_sub hsub]
    have hsub_toLp : V N - V M = ((hz.memLp_two_doubleGaussianPartialSum c N).sub
        (hz.memLp_two_doubleGaussianPartialSum c M)).toLp
        (doubleGaussianPartialSum z c N - doubleGaussianPartialSum z c M) :=
      (MemLp.toLp_sub _ _).symm
    rw [hsub_toLp, norm_sq_toLp_real]
    simp_rw [Pi.sub_apply, hdiff_pt, sq]
    rw [integral_finsetSum_mul_finsetSum_array hz, Finset.inter_self]
    simp_rw [← sq]; exact Finset.sum_sdiff_eq_sub hsub
  have hV_cauchy : CauchySeq V := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp ha_cauchy (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]
      have hlt := hK n hn m hm
      rw [Real.dist_eq, abs_of_nonneg (by
        have := hdist_sq hmn; linarith [sq_nonneg ‖V n - V m‖]), ← hdist_sq hmn] at hlt
      nlinarith [norm_nonneg (V n - V m)]
    · have hlt := hK m hm n hn
      rw [Real.dist_eq, abs_of_nonneg (by
        have := hdist_sq hnm; linarith [sq_nonneg ‖V m - V n‖]), ← hdist_sq hnm] at hlt
      nlinarith [norm_nonneg (V m - V n)]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hV_cauchy
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ ω ∂P, ∀ k : ℕ, (V (ns k) : Ω → ℝ) ω =
      doubleGaussianPartialSum z c (ns k) ω :=
    ae_all_iff.mpr fun k ↦ (hz.memLp_two_doubleGaussianPartialSum c (ns k)).coeFn_toLp
  refine ⟨L, hL, ?_⟩
  filter_upwards [hns_ae, hcoe_all, hz.ae_tendsto_doubleGaussianPartialSum hc] with ω h1 h2 h3
  exact tendsto_nhds_unique h1 ((h3.comp hns_mono.tendsto_atTop).congr fun k ↦ (h2 k).symm)

/-- **Square-integrability of `doubleGaussianSum`** under `∑_{m, n} c_{m, n} ^ 2 < ∞`. -/
theorem IsStdGaussianArray.memLp_two_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    MemLp (doubleGaussianSum z c) 2 P :=
  let ⟨L, _, hL_ae⟩ := exists_lp_limit_doubleGaussianPartialSum hz hc; (Lp.memLp L).ae_eq hL_ae

/-- Convergence in `Lp ℝ 2 P` of `doubleGaussianPartialSum z c N` to `doubleGaussianSum z c`. -/
theorem IsStdGaussianArray.tendsto_toLp_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    Tendsto (fun N : ℕ ↦
      (hz.memLp_two_doubleGaussianPartialSum c N).toLp (doubleGaussianPartialSum z c N))
      atTop (𝓝 ((hz.memLp_two_doubleGaussianSum hc).toLp (doubleGaussianSum z c))) := by
  obtain ⟨L, hL, hL_ae⟩ := exists_lp_limit_doubleGaussianPartialSum hz hc
  rwa [← Lp.ext (hL_ae.trans (hz.memLp_two_doubleGaussianSum hc).coeFn_toLp.symm)]

/-- **`L²(P)` `eLpNorm` convergence** of `doubleGaussianPartialSum z c N` to
`doubleGaussianSum z c`. -/
theorem IsStdGaussianArray.tendsto_eLpNorm_doubleGaussianPartialSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    Tendsto (fun N ↦ eLpNorm (doubleGaussianPartialSum z c N - doubleGaussianSum z c) 2 P)
      atTop (𝓝 0) := by
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).mp
    (hz.tendsto_toLp_doubleGaussianPartialSum hc)).congr fun N ↦ eLpNorm_congr_ae ?_
  filter_upwards [(hz.memLp_two_doubleGaussianPartialSum c N).coeFn_toLp,
    (hz.memLp_two_doubleGaussianSum hc).coeFn_toLp] with ω h1 h2
  simp [h1, h2]

/-- **Mean-square (`L²(P)` integral) convergence** of `doubleGaussianPartialSum z c N` to
`doubleGaussianSum z c`. -/
theorem IsStdGaussianArray.tendsto_integral_sq_sub_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    Tendsto (fun N ↦ ∫ ω, (doubleGaussianPartialSum z c N ω - doubleGaussianSum z c ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp
    (hz.tendsto_toLp_doubleGaussianPartialSum hc)).pow 2
  rw [zero_pow two_ne_zero] at h0
  refine h0.congr fun N ↦ ?_
  rw [← MemLp.toLp_sub (hz.memLp_two_doubleGaussianPartialSum c N)
    (hz.memLp_two_doubleGaussianSum hc), norm_sq_toLp_real]; rfl

/-- **Zero expectation** of `doubleGaussianSum z c`. -/
theorem IsStdGaussianArray.integral_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    ∫ ω, doubleGaussianSum z c ω ∂P = 0 := by
  have := hz.isProbabilityMeasure
  have hc1 : MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := memLp_const 1
  have hlim : Tendsto (fun N ↦ ⟪hc1.toLp _,
      (hz.memLp_two_doubleGaussianPartialSum c N).toLp (doubleGaussianPartialSum z c N)⟫)
      atTop (𝓝 ⟪hc1.toLp _, (hz.memLp_two_doubleGaussianSum hc).toLp (doubleGaussianSum z c)⟫) :=
    (continuous_const.inner continuous_id).tendsto _ |>.comp
      (hz.tendsto_toLp_doubleGaussianPartialSum hc)
  have hzero : ∀ N : ℕ, ⟪hc1.toLp _,
      (hz.memLp_two_doubleGaussianPartialSum c N).toLp (doubleGaussianPartialSum z c N)⟫ = 0 :=
    fun N ↦ by
      rw [inner_toLp_real]; simp_rw [one_mul]; exact hz.integral_doubleGaussianPartialSum c N
  have hS := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun N ↦ (hzero N).symm)
  rw [inner_toLp_real] at hS; simpa only [one_mul] using hS

/-- **Polarized second-moment identity** for two double Gaussian series:
`∫ ω, doubleGaussianSum z c₁ ω * doubleGaussianSum z c₂ ω ∂P =
∑' p : ℕ × ℕ, c₁ p.1 p.2 * c₂ p.1 p.2`. -/
theorem IsStdGaussianArray.integral_doubleGaussianSum_mul (hz : IsStdGaussianArray P z)
    {c₁ c₂ : ℕ → ℕ → ℝ} (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    ∫ ω, doubleGaussianSum z c₁ ω * doubleGaussianSum z c₂ ω ∂P =
      ∑' p : ℕ × ℕ, c₁ p.1 p.2 * c₂ p.1 p.2 := by
  have hinner_lim := Tendsto.inner (𝕜 := ℝ)
    (hz.tendsto_toLp_doubleGaussianPartialSum hc₁)
    (hz.tendsto_toLp_doubleGaussianPartialSum hc₂)
  have hinner_N : ∀ N : ℕ,
      ⟪(hz.memLp_two_doubleGaussianPartialSum c₁ N).toLp (doubleGaussianPartialSum z c₁ N),
       (hz.memLp_two_doubleGaussianPartialSum c₂ N).toLp (doubleGaussianPartialSum z c₂ N)⟫ =
      ∑ p ∈ Finset.range N ×ˢ Finset.range N, c₁ p.1 p.2 * c₂ p.1 p.2 := fun N ↦ by
    rw [inner_toLp_real]; simp_rw [doubleGaussianPartialSum_eq_sum_product]
    rw [integral_finsetSum_mul_finsetSum_array hz, Finset.inter_self]
  have htsum_lim :=
    ((summable_mul_of_summable_sq hc₁ hc₂).hasSum.comp tendsto_range_product_atTop).congr
      fun N ↦ (hinner_N N).symm
  rw [← inner_toLp_real (hz.memLp_two_doubleGaussianSum hc₁) (hz.memLp_two_doubleGaussianSum hc₂)]
  exact tendsto_nhds_unique hinner_lim htsum_lim

/-- **Exact second moment** of `doubleGaussianSum z c`. -/
theorem IsStdGaussianArray.integral_sq_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    ∫ ω, (doubleGaussianSum z c ω) ^ 2 ∂P = ∑' p : ℕ × ℕ, (c p.1 p.2) ^ 2 := by
  simpa only [sq] using hz.integral_doubleGaussianSum_mul hc hc

/-- **Exact variance** of `doubleGaussianSum z c`. -/
theorem IsStdGaussianArray.variance_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    variance (doubleGaussianSum z c) P = ∑' p : ℕ × ℕ, (c p.1 p.2) ^ 2 := by
  have := hz.isProbabilityMeasure
  rw [variance_eq_sub (hz.memLp_two_doubleGaussianSum hc), hz.integral_doubleGaussianSum hc]
  simpa [Pi.pow_apply] using hz.integral_sq_doubleGaussianSum hc

/-- **Polarized covariance** of two double Gaussian series. -/
theorem IsStdGaussianArray.covariance_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c₁ c₂ : ℕ → ℕ → ℝ} (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    covariance (doubleGaussianSum z c₁) (doubleGaussianSum z c₂) P =
      ∑' p : ℕ × ℕ, c₁ p.1 p.2 * c₂ p.1 p.2 := by
  have := hz.isProbabilityMeasure
  rw [covariance_eq_sub (hz.memLp_two_doubleGaussianSum hc₁) (hz.memLp_two_doubleGaussianSum hc₂),
    hz.integral_doubleGaussianSum hc₁, zero_mul, sub_zero]
  exact hz.integral_doubleGaussianSum_mul hc₁ hc₂

/-- **Linearity (`P`-a.e. subtraction)** of `doubleGaussianSum` in the coefficients. -/
theorem IsStdGaussianArray.doubleGaussianSum_sub_ae_eq (hz : IsStdGaussianArray P z)
    {c₁ c₂ : ℕ → ℕ → ℝ} (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    doubleGaussianSum z (fun m n ↦ c₁ m n - c₂ m n) =ᵐ[P]
      fun ω ↦ doubleGaussianSum z c₁ ω - doubleGaussianSum z c₂ ω := by
  filter_upwards [hz.ae_tendsto_doubleGaussianPartialSum (c := fun m n ↦ c₁ m n - c₂ m n)
      (summable_sq_sub hc₁ hc₂),
    hz.ae_tendsto_doubleGaussianPartialSum hc₁,
    hz.ae_tendsto_doubleGaussianPartialSum hc₂] with ω hsub h1 h2
  refine tendsto_nhds_unique hsub ((h1.sub h2).congr fun N ↦ ?_)
  simp only [doubleGaussianPartialSum_def, sub_mul, Finset.sum_sub_distrib]

/-- **Linearity (`P`-a.e. addition)** of `doubleGaussianSum` in the coefficients. -/
theorem IsStdGaussianArray.doubleGaussianSum_add_ae_eq (hz : IsStdGaussianArray P z)
    {c₁ c₂ : ℕ → ℕ → ℝ} (hc₁ : Summable (fun p : ℕ × ℕ ↦ (c₁ p.1 p.2) ^ 2))
    (hc₂ : Summable (fun p : ℕ × ℕ ↦ (c₂ p.1 p.2) ^ 2)) :
    doubleGaussianSum z (fun m n ↦ c₁ m n + c₂ m n) =ᵐ[P]
      fun ω ↦ doubleGaussianSum z c₁ ω + doubleGaussianSum z c₂ ω := by
  filter_upwards [hz.ae_tendsto_doubleGaussianPartialSum (c := fun m n ↦ c₁ m n + c₂ m n)
      (summable_sq_add hc₁ hc₂),
    hz.ae_tendsto_doubleGaussianPartialSum hc₁,
    hz.ae_tendsto_doubleGaussianPartialSum hc₂] with ω hadd h1 h2
  refine tendsto_nhds_unique hadd ((h1.add h2).congr fun N ↦ ?_)
  simp only [doubleGaussianPartialSum_def, add_mul, Finset.sum_add_distrib]

/-- **Linearity (`P`-a.e. scalar multiplication)** of `doubleGaussianSum` in the coefficients. -/
theorem IsStdGaussianArray.doubleGaussianSum_const_mul_ae_eq (hz : IsStdGaussianArray P z)
    (a : ℝ) {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    doubleGaussianSum z (fun m n ↦ a * c m n) =ᵐ[P]
      fun ω ↦ a * doubleGaussianSum z c ω := by
  have hca : Summable (fun p : ℕ × ℕ ↦ (a * c p.1 p.2) ^ 2) := by
    simpa only [mul_pow] using hc.mul_left (a ^ 2)
  filter_upwards [hz.ae_tendsto_doubleGaussianPartialSum (c := fun m n ↦ a * c m n) hca,
    hz.ae_tendsto_doubleGaussianPartialSum hc] with ω hmul h1
  refine tendsto_nhds_unique hmul ((h1.const_mul a).congr fun N ↦ ?_)
  simp only [doubleGaussianPartialSum_def, Finset.mul_sum, mul_assoc]

private lemma tendsto_sum_finset {α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset α) {g : α → ℕ → E} {l : α → E}
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, g i N) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma toLp_finset_smul_ae_eq {α : Type*} (s : Finset α) (w : α → ℝ) (f : α → Ω → ℝ)
    (hf : ∀ i : α, MemLp (f i) 2 P) :
    ((∑ i ∈ s, w i • (hf i).toLp (f i) : Lp ℝ 2 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ ∑ i ∈ s, w i * f i ω := by
  classical
  have hLp_eq : ∑ i ∈ s, w i • (hf i).toLp (f i) =
      (memLp_finsetSum s fun i _ ↦ (hf i).const_mul (w i)).toLp
        (fun ω ↦ ∑ i ∈ s, w i * f i ω) := by
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.ext ((Lp.coeFn_zero ℝ 2 P).trans (MemLp.coeFn_toLp _).symm)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
      exact MemLp.toLp_congr _ _ (.of_forall fun ω ↦ by simp [Finset.sum_insert ha])
  rw [hLp_eq]
  exact (memLp_finsetSum s fun i _ ↦ (hf i).const_mul (w i)).coeFn_toLp

private lemma variance_eq_norm_sq_of_ae_eq_zero_mean [IsProbabilityMeasure P]
    {W : Lp ℝ 2 P} {g : Ω → ℝ} (hg_ae : (W : Ω → ℝ) =ᵐ[P] g) (hg_mean : ∫ ω, g ω ∂P = 0) :
    Var[g; P] = ‖W‖ ^ 2 := by
  have hg_Lp : MemLp g 2 P := (Lp.memLp W).ae_eq hg_ae
  have hW_eq : W = hg_Lp.toLp g := Lp.ext (hg_ae.trans hg_Lp.coeFn_toLp.symm)
  rw [variance_eq_sub hg_Lp, hg_mean, hW_eq, norm_sq_toLp_real]; simp [sq]

/-- **`IsGaussianProcess` preservation for indexed families of double Gaussian series**: for any
index type `ι` and square-summable coefficient family `c : ι → ℕ → ℕ → ℝ`, the limiting random
field `(i, ω) ↦ doubleGaussianSum z (c i) ω` is a Gaussian process under `P`. -/
theorem IsStdGaussianArray.isGaussianProcess_doubleGaussianSum {ι : Type*}
    (hz : IsStdGaussianArray P z) {c : ι → ℕ → ℕ → ℝ}
    (hc : ∀ i : ι, Summable (fun p : ℕ × ℕ ↦ (c i p.1 p.2) ^ 2)) :
    IsGaussianProcess (fun i ω ↦ doubleGaussianSum z (c i) ω) P where
  hasGaussianLaw I := by
    have := hz.isProbabilityMeasure
    classical
    let YN : ℕ → Ω → I → ℝ := fun N ω i ↦ doubleGaussianPartialSum z (c i.1) N ω
    let Y : Ω → I → ℝ := fun ω i ↦ doubleGaussianSum z (c i.1) ω
    have hYN_gp : ∀ N : ℕ, HasGaussianLaw (YN N) P := fun N ↦ by
      have hgp : IsGaussianProcess (fun i : ι ↦ doubleGaussianPartialSum z (c i) N) P := by
        rw [show (fun i : ι ↦ doubleGaussianPartialSum z (c i) N) =
            fun i ω ↦ ∑ p ∈ Finset.range N ×ˢ Finset.range N, c i p.1 p.2 * z p.1 p.2 ω by
          ext i ω; exact doubleGaussianPartialSum_eq_sum_product z (c i) N ω]
        exact isGaussianProcess_finsetSum_array hz _ fun i p ↦ c i p.1 p.2
      exact hgp.hasGaussianLaw I
    have hY_meas : AEMeasurable Y P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz.memLp_two_doubleGaussianSum (hc i.1)).aemeasurable
    change HasGaussianLaw Y P
    rw [ProbabilityTheory.hasGaussianLaw_iff_charFunDual_map_eq hY_meas]; intro L
    have hYN_meas : ∀ N : ℕ, AEMeasurable (YN N) P := fun N ↦ (hYN_gp N).aemeasurable
    have hae_pi : ∀ᵐ ω ∂P, Tendsto (fun N ↦ YN N ω) atTop (𝓝 (Y ω)) := by
      filter_upwards [ae_all_iff.mpr fun i : I ↦
        hz.ae_tendsto_doubleGaussianPartialSum (hc i.1)] with ω hω
      exact tendsto_pi_nhds.mpr hω
    let φ : ℝ → ℂ := fun r ↦ Complex.exp ((r : ℂ) * Complex.I)
    have hφ_cont : Continuous φ :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    have hchar_lim : Tendsto (fun N ↦ charFunDual (P.map (YN N)) L)
        atTop (𝓝 (charFunDual (P.map Y) L)) := by
      have hpull_N : ∀ N, charFunDual (P.map (YN N)) L = ∫ ω, φ (L (YN N ω)) ∂P := fun N ↦ by
        rw [charFunDual_apply]
        exact integral_map (hYN_meas N) (hφ_cont.comp L.continuous).aestronglyMeasurable
      have hpull_Y : charFunDual (P.map Y) L = ∫ ω, φ (L (Y ω)) ∂P := by
        rw [charFunDual_apply]
        exact integral_map hY_meas (hφ_cont.comp L.continuous).aestronglyMeasurable
      simp_rw [hpull_N, hpull_Y]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (hφ_cont.measurable.comp L.continuous.measurable).comp_aemeasurable (hYN_meas N)
          |>.aestronglyMeasurable) (integrable_const 1)
        (fun _ ↦ .of_forall fun _ ↦ by simp [φ, Complex.norm_exp_ofReal_mul_I]) ?_
      filter_upwards [hae_pi] with ω hω
      exact (hφ_cont.tendsto _).comp ((L.continuous.tendsto _).comp hω)
    have hL_decomp : ∀ x : I → ℝ, L x = ∑ i : I, L (Pi.single i 1) * x i := fun x ↦ by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hmean_YN : ∀ N : ℕ, P[L ∘ YN N] = 0 := fun N ↦ by
      rw [show (L ∘ YN N) = fun ω ↦
          ∑ i : I, L (Pi.single i 1) * doubleGaussianPartialSum z (c i.1) N ω from
        funext fun ω ↦ hL_decomp (YN N ω), integral_finsetSum Finset.univ fun i _ ↦
          ((hz.memLp_two_doubleGaussianPartialSum (c i.1) N).integrable one_le_two).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul, hz.integral_doubleGaussianPartialSum, mul_zero]
    have hmean_Y : P[L ∘ Y] = 0 := by
      rw [show (L ∘ Y) = fun ω ↦ ∑ i : I, L (Pi.single i 1) * doubleGaussianSum z (c i.1) ω from
        funext fun ω ↦ hL_decomp (Y ω), integral_finsetSum Finset.univ fun i _ ↦
          ((hz.memLp_two_doubleGaussianSum (hc i.1)).integrable one_le_two).const_mul _]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_const_mul, hz.integral_doubleGaussianSum (hc i.1), mul_zero]
    let W_N : ℕ → Lp ℝ 2 P := fun N ↦ ∑ i : I, L (Pi.single i 1) •
      (hz.memLp_two_doubleGaussianPartialSum (c i.1) N).toLp (doubleGaussianPartialSum z (c i.1) N)
    let W : Lp ℝ 2 P := ∑ i : I, L (Pi.single i 1) •
      (hz.memLp_two_doubleGaussianSum (hc i.1)).toLp (doubleGaussianSum z (c i.1))
    have hW_tendsto : Tendsto W_N atTop (𝓝 W) := tendsto_sum_finset Finset.univ fun i _ ↦
      (hz.tendsto_toLp_doubleGaussianPartialSum (hc i.1)).const_smul (L (Pi.single i 1))
    have hWN_ae : ∀ N : ℕ, (W_N N : Ω → ℝ) =ᵐ[P] (L ∘ YN N) := fun N ↦ by
      filter_upwards [toLp_finset_smul_ae_eq Finset.univ (fun i : I ↦ L (Pi.single i 1))
        (fun i ↦ doubleGaussianPartialSum z (c i.1) N)
        (fun i ↦ hz.memLp_two_doubleGaussianPartialSum (c i.1) N)] with ω hω
      exact hω.trans (hL_decomp (YN N ω)).symm
    have hW_ae : (W : Ω → ℝ) =ᵐ[P] (L ∘ Y) := by
      filter_upwards [toLp_finset_smul_ae_eq Finset.univ (fun i : I ↦ L (Pi.single i 1))
        (fun i ↦ doubleGaussianSum z (c i.1))
        (fun i ↦ hz.memLp_two_doubleGaussianSum (hc i.1))] with ω hω
      exact hω.trans (hL_decomp (Y ω)).symm
    have hvar_lim : Tendsto (fun N ↦ Var[L ∘ YN N; P]) atTop (𝓝 (Var[L ∘ Y; P])) := by
      simp_rw [fun N ↦ variance_eq_norm_sq_of_ae_eq_zero_mean (hWN_ae N) (hmean_YN N),
        variance_eq_norm_sq_of_ae_eq_zero_mean hW_ae hmean_Y]
      exact ((continuous_pow 2).comp continuous_norm).tendsto W |>.comp hW_tendsto
    have hrhs_lim : Tendsto
        (fun N ↦ Complex.exp (((P[L ∘ YN N] : ℝ) : ℂ) * Complex.I - (Var[L ∘ YN N; P] : ℂ) / 2))
        atTop (𝓝 (Complex.exp (((P[L ∘ Y] : ℝ) : ℂ) * Complex.I - (Var[L ∘ Y; P] : ℂ) / 2))) := by
      simp_rw [hmean_YN, hmean_Y]
      have hcvar := ((Complex.continuous_ofReal.tendsto _).comp hvar_lim).div_const 2
      exact (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub hcvar)
    exact tendsto_nhds_unique hchar_lim
      (hrhs_lim.congr fun N ↦ ((hYN_gp N).charFunDual_map_eq L).symm)

/-- Single random variable specialization: `doubleGaussianSum z c` has a Gaussian law whenever `c`
is square-summable. -/
theorem IsStdGaussianArray.hasGaussianLaw_doubleGaussianSum (hz : IsStdGaussianArray P z)
    {c : ℕ → ℕ → ℝ} (hc : Summable (fun p : ℕ × ℕ ↦ (c p.1 p.2) ^ 2)) :
    HasGaussianLaw (doubleGaussianSum z c) P :=
  (hz.isGaussianProcess_doubleGaussianSum (fun _ : Unit ↦ hc)).hasGaussianLaw_eval ()

end SeriesProofs
end DoubleGaussianSeries

/-! ### 4. Gaussian second-moment Kolmogorov continuity bridges on `ℝ≥0` and `ℝ` -/

section GaussianKolmogorovBridges
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- All-order absolute moment formula for a centered real Gaussian random variable `Z`:
for every `0 < p`, `∫ ω, |Z ω| ^ p ∂P = stdGaussianAbsMoment p * (∫ ω, (Z ω) ^ 2 ∂P) ^ (p / 2)`. -/
theorem integral_abs_rpow_of_hasGaussianLaw {Z : Ω → ℝ} (hZ : HasGaussianLaw Z P)
    (hmean : ∫ ω, Z ω ∂P = 0) {p : ℝ} (hp : 0 < p) :
    ∫ ω, |Z ω| ^ p ∂P = stdGaussianAbsMoment p * (∫ ω, (Z ω) ^ 2 ∂P) ^ (p / 2) := by
  have := hZ.isProbabilityMeasure
  have hvar_eq : Var[Z; P] = ∫ ω, (Z ω) ^ 2 ∂P := by
    rw [variance_eq_sub hZ.memLp_two, hmean]; simp [sq]
  have hvar_nonneg : 0 ≤ ∫ ω, (Z ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  set v : ℝ≥0 := Var[Z; P].toNNReal
  have hv_coe : (v : ℝ) = ∫ ω, (Z ω) ^ 2 ∂P := by
    rw [Real.coe_toNNReal _ (hvar_eq ▸ hvar_nonneg), hvar_eq]
  have hlaw_int : ∫ ω, |Z ω| ^ p ∂P = ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 v := by
    have hmap := hZ.map_eq_gaussianReal; rw [hmean] at hmap
    change ∫ ω, |Z ω| ^ p ∂P = ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 Var[Z; P].toNNReal
    rw [← hmap, integral_map hZ.aemeasurable (f := fun z : ℝ ↦ |z| ^ p) (by fun_prop)]
  rw [hlaw_int]
  by_cases hv : v = 0
  · have hv0 : ∫ ω, (Z ω) ^ 2 ∂P = 0 := by rw [← hv_coe, hv, NNReal.coe_zero]
    rw [hv, gaussianReal_zero_var, integral_dirac, abs_zero, Real.zero_rpow hp.ne', hv0,
      Real.zero_rpow (half_pos hp).ne', mul_zero]
  · have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) := by
      rw [gaussianReal_map_const_mul]; congr 1
      · ring
      · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
    rw [hmap, integral_map (by fun_prop) (by fun_prop)]
    have hpull : (fun x : ℝ ↦ |√(v : ℝ) * x| ^ p) = fun x : ℝ ↦ (v : ℝ) ^ (p / 2) * |x| ^ p :=
      funext fun x ↦ by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
          Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg x), Real.sqrt_eq_rpow,
          ← Real.rpow_mul (NNReal.coe_nonneg v), show 1 / 2 * p = p / 2 by ring]
    rw [hpull, integral_const_mul, ← stdGaussianAbsMoment_def, hv_coe, mul_comm]

/-- **All-order increment moment identity for a centered real Gaussian process**: for every `0 < p`
and `s, t : ι`,
`∫ ω, |X t ω - X s ω| ^ p ∂P = stdGaussianAbsMoment p * (∫ ω, (X t ω - X s ω) ^ 2 ∂P) ^ (p / 2)`. -/
theorem integral_abs_sub_rpow_of_isGaussianProcess {ι : Type*} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : ι, ∫ ω, X t ω ∂P = 0)
    {p : ℝ} (hp : 0 < p) (s t : ι) :
    ∫ ω, |X t ω - X s ω| ^ p ∂P =
      stdGaussianAbsMoment p * (∫ ω, (X t ω - X s ω) ^ 2 ∂P) ^ (p / 2) := by
  have hsub_mean : ∫ ω, (X t ω - X s ω) ∂P = 0 := by
    rw [integral_sub (hX.hasGaussianLaw_eval t).integrable (hX.hasGaussianLaw_eval s).integrable,
      hmean t, hmean s, sub_zero]
  exact integral_abs_rpow_of_hasGaussianLaw hX.hasGaussianLaw_sub hsub_mean hp

/-- Exact `lintegral` `p`-th increment moment identity for a centered real Gaussian process. -/
theorem lintegral_edist_rpow_of_isGaussianProcess {ι : Type*} {X : ι → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : ι, ∫ ω, X t ω ∂P = 0)
    {p : ℝ} (hp : 0 < p) (s t : ι) :
    ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P =
      ENNReal.ofReal (stdGaussianAbsMoment p * (∫ ω, (X t ω - X s ω) ^ 2 ∂P) ^ (p / 2)) := by
  have hZ : HasGaussianLaw (fun ω ↦ X t ω - X s ω) P := hX.hasGaussianLaw_fun_sub
  have hmap := hZ.map_eq_gaussianReal
  have hmean_sub : P[fun ω ↦ X t ω - X s ω] = 0 := by
    rw [integral_sub (hX.hasGaussianLaw_eval t).integrable (hX.hasGaussianLaw_eval s).integrable,
      hmean t, hmean s, sub_zero]
  rw [hmean_sub] at hmap
  have hg := hmap ▸ integrable_abs_rpow_gaussianReal (Var[fun ω ↦ X t ω - X s ω; P].toNNReal) hp.le
  have hint_sub : Integrable (fun ω ↦ |X t ω - X s ω| ^ p) P :=
    (integrable_map_measure hg.aestronglyMeasurable hZ.aemeasurable).mp hg
  rw [← integral_abs_sub_rpow_of_isGaussianProcess hX hmean hp s t,
    ofReal_integral_eq_lintegral_ofReal hint_sub
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  refine lintegral_congr fun ω ↦ ?_
  rw [edist_dist, dist_comm, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]

/-- From a linear second-moment bound `∫ (X t - X s)^2 ≤ C * dist s t` on a centered real Gaussian
process, `X` satisfies `IsAEKolmogorovProcess` with parameters `(p, p / 2)` for every `0 < p`. -/
theorem isAEKolmogorovProcess_of_isGaussianProcess {ι : Type*} [PseudoMetricSpace ι]
    {X : ι → Ω → ℝ} (hX : IsGaussianProcess X P) (hmean : ∀ t : ι, ∫ ω, X t ω ∂P = 0)
    {C : ℝ} (hC : 0 ≤ C) (hsec : ∀ s t : ι, ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C * dist s t)
    {p : ℝ} (hp : 0 < p) :
    IsAEKolmogorovProcess X P p (p / 2) (stdGaussianAbsMoment p * C ^ (p / 2)).toNNReal := by
  let X' : ι → Ω → ℝ := fun t ↦ (hX.aemeasurable t).mk (X t)
  have hmod : ∀ t : ι, X t =ᵐ[P] X' t := fun t ↦ (hX.aemeasurable t).ae_eq_mk
  refine ⟨X', IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun t ↦ (hX.aemeasurable t).measurable_mk) (fun s t ↦ ?_) hp (half_pos hp), hmod⟩
  have hlint_eq : ∫⁻ ω, edist (X' s ω) (X' t ω) ^ p ∂P = ∫⁻ ω, edist (X s ω) (X t ω) ^ p ∂P := by
    refine lintegral_congr_ae ?_; filter_upwards [hmod s, hmod t] with ω hs ht; rw [hs, ht]
  rw [hlint_eq, lintegral_edist_rpow_of_isGaussianProcess hX hmean hp s t]
  have hmom_nn : 0 ≤ ∫ ω, (X t ω - X s ω) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hrpow : (∫ ω, (X t ω - X s ω) ^ 2 ∂P) ^ (p / 2) ≤ C ^ (p / 2) * dist s t ^ (p / 2) :=
    (Real.rpow_le_rpow hmom_nn (hsec s t) (half_pos hp).le).trans_eq (Real.mul_rpow hC dist_nonneg)
  have hprod : stdGaussianAbsMoment p * (∫ ω, (X t ω - X s ω) ^ 2 ∂P) ^ (p / 2) ≤
      (stdGaussianAbsMoment p * C ^ (p / 2)) * dist s t ^ (p / 2) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow (stdGaussianAbsMoment_nonneg p)
  have hconst_nn : 0 ≤ stdGaussianAbsMoment p * C ^ (p / 2) :=
    mul_nonneg (stdGaussianAbsMoment_nonneg p) (Real.rpow_nonneg hC _)
  refine (ENNReal.ofReal_le_ofReal hprod).trans_eq ?_
  rw [ENNReal.ofReal_mul hconst_nn, ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg (half_pos hp).le,
    ← edist_dist]; rfl

private lemma patch_holder_modifications_lt_half {ι α : Type*} [TopologicalSpace ι]
    [SeparableSpace ι] [PseudoMetricSpace ι] {B : α → Set ι} {X : ι → Ω → ℝ}
    (hseq : ∀ m : ℕ, ∃ Ym : ι → Ω → ℝ, IsModification P X Ym ∧ (∀ ω, Continuous (Ym · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 - 1 / (2 * (m : ℝ) + 4) →
        ∀ a : α, MemHolderOn γ (Ym · ω) (B a))) :
    ∃ Y : ι → Ω → ℝ, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ a : α, MemHolderOn γ (Y · ω) (B a)) ∧
      (∀ Z : ι → Ω → ℝ, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  classical
  choose Ym hYm_mod hYm_cont hYm_hold using hseq
  let Good : Ω → Prop := fun ω ↦ ∀ m : ℕ, ∀ t : ι, Ym 0 t ω = Ym m t ω
  have hind_all : ∀ᵐ ω ∂P, Good ω :=
    ae_all_iff.mpr fun m ↦ ((hYm_mod 0).symm.trans (hYm_mod m)).indistinguishable_of_continuous
      (.of_forall (hYm_cont 0)) (.of_forall (hYm_cont m))
  let Y : ι → Ω → ℝ := fun t ω ↦ if Good ω then Ym 0 t ω else 0
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun t ↦ by
    filter_upwards [hYm_mod 0 t, hind_all] with ω hω0 hgood
    simpa only [Y, ite_eq_left hgood] using hω0
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hgood : Good ω
    · rw [show (Y · ω) = (Ym 0 · ω) by ext; simp [Y, ite_eq_left hgood]]; exact hYm_cont 0 ω
    · rw [show (Y · ω) = fun _ ↦ 0 by ext; simp [Y, ite_eq_right hgood]]; exact continuous_const
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) (a : α) :
      MemHolderOn γ (Y · ω) (B a) := by
    by_cases hgood : Good ω
    · have hgap : 0 < 1 / 2 - (γ : ℝ) := sub_pos.mpr hγ
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 / 2 - (γ : ℝ)))
      have hm_pos : 0 < (m : ℝ) := (div_pos zero_lt_one hgap).trans hm
      have hm1 := one_div_lt_one_div_of_lt hm_pos (by linarith : (m : ℝ) < 2 * (m : ℝ) + 4)
      have hm2 : 1 / (m : ℝ) < 1 / 2 - (γ : ℝ) := (one_div_lt hm_pos hgap).mpr hm
      rw [show (Y · ω) = (Ym m · ω) by ext t; simp only [Y, ite_eq_left hgood]; exact hgood m t]
      exact hYm_hold m ω γ hγ₀ (by linarith) a
    · rw [show (Y · ω) = fun _ ↦ 0 by ext; simp [Y, ite_eq_right hgood]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (B a)⟩
  exact ⟨Y, hY_mod, hY_cont, hY_hold,
    fun _ hZ hZc ↦ (hZ.symm.trans hY_mod).indistinguishable_of_continuous hZc (.of_forall hY_cont)⟩

/-- **Gaussian Second-Moment Kolmogorov Continuity Bridge on `ℝ≥0`**: if `X : ℝ≥0 → Ω → ℝ` is a
centered Gaussian process whose increment second moments satisfy
`∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C_T * |(t : ℝ) - (s : ℝ)|` on every compact horizon `[0, T]`, then
`X` admits a Gaussian `P`-modification `Y` whose sample paths are everywhere continuous on `ℝ≥0`
and everywhere `γ`-Hölder on `Icc 0 T` (hence locally `γ`-Hölder on `ℝ≥0`) for every
`0 < γ < 1 / 2`, unique up to `Indistinguishable P`. -/
theorem exists_holderModification_nnreal_of_isGaussianProcess {X : ℝ≥0 → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ t : ℝ≥0, ∫ ω, X t ω ∂P = 0)
    (hsec : ∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧
      ∀ s t : ℝ≥0, s ≤ T → t ≤ T → ∫ ω, (X t ω - X s ω) ^ 2 ∂P ≤ C * |(t : ℝ) - (s : ℝ)|) :
    ∃ Y : ℝ≥0 → Ω → ℝ, IsModification P X Y ∧ IsGaussianProcess Y P ∧
      (∀ ω : Ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ T : ℝ≥0, MemHolderOn γ (Y · ω) (Icc 0 T)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ≥0 → Ω → ℝ, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  obtain ⟨Y, hY_mod, hY_cont, hY_hold, hY_uniq⟩ :=
    patch_holder_modifications_lt_half (B := fun T : ℝ≥0 ↦ Icc 0 T) (X := X) (P := P) fun m ↦ by
      have hpm : 0 < 2 * (m : ℝ) + 4 := by positivity
      have hqm : 1 < (2 * (m : ℝ) + 4) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      obtain ⟨Ym, hYm_mod, hYm_cont, hYm_hold, _, _⟩ :=
        exists_locallyHolder_modification_nnreal (X := X) (P := P)
          (p := 2 * (m : ℝ) + 4) (q := (2 * (m : ℝ) + 4) / 2) hqm fun K _ ↦ by
            obtain ⟨C_K, hCK_nn, hCK⟩ := hsec (K : ℝ≥0)
            refine ⟨_, isAEKolmogorovProcess_of_isGaussianProcess (hX.restrict (Icc 0 (K : ℝ≥0)))
              (fun t ↦ hmean t.1) hCK_nn (fun s t ↦ ?_) hpm⟩
            simpa [Subtype.dist_eq, NNReal.dist_eq, abs_sub_comm] using hCK s.1 t.1 s.2.2 t.2.2
      refine ⟨Ym, hYm_mod, hYm_cont, fun ω γ hγ₀ hγ T ↦ hYm_hold ω γ hγ₀ ?_ T⟩
      rwa [show ((2 * (m : ℝ) + 4) / 2 - 1) / (2 * (m : ℝ) + 4) =
        1 / 2 - 1 / (2 * (m : ℝ) + 4) by field_simp [hpm.ne']]
  exact ⟨Y, hY_mod, hX.congr hY_mod, hY_cont, hY_hold,
    fun ω γ hγ₀ hγ ↦ memHolderLocally_nnreal_iff.mpr (hY_hold ω γ hγ₀ hγ), hY_uniq⟩

private lemma exists_locallyHolder_modification_real {p q : ℝ} {X : ℝ → Ω → ℝ} (hq : 1 < q)
    (hX : ∀ K : ℕ, 1 ≤ K →
      ∃ M_K : ℝ≥0, IsAEKolmogorovProcess (fun x : Icc (-(K : ℝ)) (K : ℝ) ↦ X x) P p q M_K) :
    ∃ Y : ℝ → Ω → ℝ, IsModification P X Y ∧ (∀ ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p →
        ∀ K : ℝ, 0 ≤ K → MemHolderOn γ (Y · ω) (Icc (-K) K)) := by
  classical
  have hstage (k : ℕ) : ∃ Yk : Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) → Ω → ℝ,
      IsModification P (fun x : Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) ↦ X x) Yk ∧
      (∀ ω, Continuous (Yk · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < (q - 1) / p → MemHolder γ (Yk · ω)) := by
    obtain ⟨M_k, hXk⟩ := hX (k + 1) (Nat.succ_le_succ (Nat.zero_le k))
    have hab : (-((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    exact ⟨hXk.holderModificationIcc hab hq, hXk.isModification_holderModificationIcc hab hq,
      hXk.continuous_holderModificationIcc hab hq, hXk.memHolder_holderModificationIcc hab hq⟩
  choose Yk hYk_mod hYk_cont hYk_hold using hstage
  have hsub_mem {k m : ℕ} (hkm : k ≤ m) {x : ℝ}
      (hx : x ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)) :
      x ∈ Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) :=
      by exact_mod_cast Nat.add_le_add_right hkm 1
    exact ⟨by linarith [hx.1], hx.2.trans hle⟩
  let Coh : Ω → Prop := fun ω ↦ ∀ k m : ℕ, ∀ hkm : k ≤ m,
    ∀ (x : ℝ) (hx : x ∈ Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ)),
      Yk k ⟨x, hx⟩ ω = Yk m ⟨x, hsub_mem hkm hx⟩ ω
  have hcompat_all : ∀ᵐ ω ∂P, Coh ω :=
    ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun hkm ↦ by
      let incl : Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) →
          Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := fun x ↦ ⟨x.1, hsub_mem hkm x.2⟩
      have hincl_cont : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
      have hmod_km := (hYk_mod k).symm.trans ((hYk_mod m).reindex incl)
      filter_upwards [hmod_km.indistinguishable_of_continuous (.of_forall (hYk_cont k))
        (.of_forall fun ω ↦ (hYk_cont m ω).comp hincl_cont)] with ω hω x hx
      exact hω ⟨x, hx⟩
  have hceil_mem (x : ℝ) : x ∈ Icc (-((⌈|x|⌉₊ + 1 : ℕ) : ℝ)) ((⌈|x|⌉₊ + 1 : ℕ) : ℝ) :=
    abs_le.mp ((Nat.le_ceil |x|).trans (by norm_cast; omega))
  let Y : ℝ → Ω → ℝ := fun x ω ↦ if Coh ω then Yk ⌈|x|⌉₊ ⟨x, hceil_mem x⟩ ω else 0
  have hY_eq_stage (ω : Ω) (hω : Coh ω) (N : ℕ)
      (x : Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) : Y x.1 ω = Yk N x ω := by
    simp only [Y, ite_eq_left hω]
    rcases le_total ⌈|x.1|⌉₊ N with hle | hge
    · exact hω ⌈|x.1|⌉₊ N hle x.1 (hceil_mem x.1)
    · exact (hω N ⌈|x.1|⌉₊ hge x.1 x.2).symm
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < (q - 1) / p)
      (K : ℝ) (_ : 0 ≤ K) : MemHolderOn γ (Y · ω) (Icc (-K) K) := by
    by_cases hω : Coh ω
    · obtain ⟨C, hC⟩ := hYk_hold ⌈K⌉₊ ω γ hγ₀ hγ; refine ⟨C, fun s hs t ht ↦ ?_⟩
      have hKN : K ≤ ((⌈K⌉₊ + 1 : ℕ) : ℝ) := (Nat.le_ceil K).trans (by norm_cast; omega)
      have hsN : s ∈ Icc (-((⌈K⌉₊ + 1 : ℕ) : ℝ)) ((⌈K⌉₊ + 1 : ℕ) : ℝ) :=
        ⟨by linarith [hs.1], hs.2.trans hKN⟩
      have htN : t ∈ Icc (-((⌈K⌉₊ + 1 : ℕ) : ℝ)) ((⌈K⌉₊ + 1 : ℕ) : ℝ) :=
        ⟨by linarith [ht.1], ht.2.trans hKN⟩
      change edist (Y s ω) (Y t ω) ≤ (C : ℝ≥0∞) * edist s t ^ (γ : ℝ)
      rw [hY_eq_stage ω hω ⌈K⌉₊ ⟨s, hsN⟩, hY_eq_stage ω hω ⌈K⌉₊ ⟨t, htN⟩]
      exact hC ⟨s, hsN⟩ ⟨t, htN⟩
    · rw [show (Y · ω) = fun _ ↦ 0 by ext; simp [Y, ite_eq_right hω]]
      exact ⟨0, (HolderWith.const (C := 0)).holderOnWith (Icc (-K) K)⟩
  have hY_cont (ω : Ω) : Continuous (Y · ω) := by
    by_cases hω : Coh ω
    · refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      set N : ℕ := ⌈|x|⌉₊
      have hon : ContinuousOn (Y · ω) (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)) := by
        rw [continuousOn_iff_continuous_domRestrict,
          show (Icc (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ)).domRestrict (Y · ω) =
            fun s ↦ Yk N s ω from funext fun s ↦ hY_eq_stage ω hω N s]
        exact hYk_cont N ω
      have hx_in : x ∈ Ioo (-((N + 1 : ℕ) : ℝ)) ((N + 1 : ℕ) : ℝ) :=
        abs_lt.mp ((Nat.le_ceil |x|).trans_lt (by norm_cast; omega))
      exact hon.continuousAt (mem_of_superset (Ioo_mem_nhds hx_in.1 hx_in.2) Ioo_subset_Icc_self)
    · rw [show (Y · ω) = fun _ ↦ 0 by ext; simp [Y, ite_eq_right hω]]; exact continuous_const
  have hY_mod : IsModification P X Y := isModification_iff.mpr fun x ↦ by
    filter_upwards [hYk_mod ⌈|x|⌉₊ ⟨x, hceil_mem x⟩, hcompat_all] with ω hω_mod hω_coh
    simpa only [Y, ite_eq_left hω_coh] using hω_mod
  exact ⟨Y, hY_mod, hY_cont, hY_hold⟩

/-- **Gaussian Second-Moment Kolmogorov Continuity Bridge on `ℝ`**: if `X : ℝ → Ω → ℝ` is a
centered Gaussian process whose increment second moments satisfy
`∫ ω, (X x ω - X y ω) ^ 2 ∂P ≤ C_K * |x - y|` on every symmetric compact interval `[-K, K]`, then
`X` admits a Gaussian `P`-modification `Y` whose sample paths are everywhere continuous on `ℝ` and
locally `γ`-Hölder on `ℝ` (and `γ`-Hölder on `[-K, K]`) for every `0 < γ < 1 / 2`, unique up to
`Indistinguishable P`. -/
theorem exists_holderModification_real_of_isGaussianProcess {X : ℝ → Ω → ℝ}
    (hX : IsGaussianProcess X P) (hmean : ∀ x : ℝ, ∫ ω, X x ω ∂P = 0)
    (hsec : ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 ≤ C ∧
      ∀ x y : ℝ, x ∈ Icc (-K) K → y ∈ Icc (-K) K →
        ∫ ω, (X x ω - X y ω) ^ 2 ∂P ≤ C * |x - y|) :
    ∃ Y : ℝ → Ω → ℝ, IsModification P X Y ∧ IsGaussianProcess Y P ∧
      (∀ ω : Ω, Continuous (Y · ω)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 →
        ∀ K : ℝ, 0 ≤ K → MemHolderOn γ (Y · ω) (Icc (-K) K)) ∧
      (∀ (ω : Ω) (γ : ℝ≥0), 0 < (γ : ℝ) → (γ : ℝ) < 1 / 2 → MemHolderLocally γ (Y · ω)) ∧
      (∀ Z : ℝ → Ω → ℝ, IsModification P X Z →
        (∀ᵐ ω ∂P, Continuous (Z · ω)) → Z ≡ᵐ[P] Y) := by
  obtain ⟨Y, hY_mod, hY_cont, hY_hold_sub, hY_uniq⟩ :=
    patch_holder_modifications_lt_half
      (B := fun K : {K : ℝ // 0 ≤ K} ↦ Icc (-K.1) K.1) (X := X) (P := P) fun m ↦ by
      have hpm : 0 < 2 * (m : ℝ) + 4 := by positivity
      have hqm : 1 < (2 * (m : ℝ) + 4) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      obtain ⟨Ym, hYm_mod, hYm_cont, hYm_hold⟩ :=
        exists_locallyHolder_modification_real (X := X) (P := P)
          (p := 2 * (m : ℝ) + 4) (q := (2 * (m : ℝ) + 4) / 2) hqm fun K _ ↦ by
            obtain ⟨C_K, hCK_nn, hCK⟩ := hsec (K : ℝ) (Nat.cast_nonneg K)
            refine ⟨_, isAEKolmogorovProcess_of_isGaussianProcess
              (hX.restrict (Icc (-(K : ℝ)) (K : ℝ))) (fun x ↦ hmean x.1) hCK_nn (fun s t ↦ ?_) hpm⟩
            simpa [Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hCK t.1 s.1 t.2 s.2
      refine ⟨Ym, hYm_mod, hYm_cont, fun ω γ hγ₀ hγ K ↦ hYm_hold ω γ hγ₀ ?_ K.1 K.2⟩
      rwa [show ((2 * (m : ℝ) + 4) / 2 - 1) / (2 * (m : ℝ) + 4) =
        1 / 2 - 1 / (2 * (m : ℝ) + 4) by field_simp [hpm.ne']]
  have hY_hold (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2)
      (K : ℝ) (hK : 0 ≤ K) : MemHolderOn γ (Y · ω) (Icc (-K) K) :=
    hY_hold_sub ω γ hγ₀ hγ ⟨K, hK⟩
  have hY_loc (ω : Ω) (γ : ℝ≥0) (hγ₀ : 0 < (γ : ℝ)) (hγ : (γ : ℝ) < 1 / 2) :
      MemHolderLocally γ (Y · ω) := fun x ↦ by
    set K : ℝ := |x| + 1
    have hx_in : x ∈ Ioo (-K) K := abs_lt.mp (by dsimp [K]; linarith)
    exact ⟨Icc (-K) K, mem_of_superset (Ioo_mem_nhds hx_in.1 hx_in.2) Ioo_subset_Icc_self,
      hY_hold ω γ hγ₀ hγ K (by positivity)⟩
  exact ⟨Y, hY_mod, hX.congr hY_mod, hY_cont, hY_hold, hY_loc, hY_uniq⟩

end GaussianKolmogorovBridges

end Papers.arxiv_2606_04950
