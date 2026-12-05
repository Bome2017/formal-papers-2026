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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.HilbertSchmidt
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Reproducing Kernel Hilbert Space Preliminaries, Weighted Least Squares, and Sampling Norms

This module develops the foundational reproducing kernel Hilbert space (RKHS) embedding theory,
weighted least squares projection machinery, linear sampling numbers, and $L_p$ / uniform norm
interpolation inequalities under standard Lean axioms for `arXiv:2602.18719`.

## Main declarations

* `Papers.«arxiv-2602.18719».IsTraceClassEmbeddedRKHS`: mixin predicate for a complex RKHS `H` on
  `(D, μ)` continuously and injectively embedded into `L_2(D, μ)` with integrable kernel diagonal.
* `Papers.«arxiv-2602.18719».rkhsEmbeddingCLM`: the continuous linear injection `H →L[ℂ] Lp ℂ 2 μ`.
* `Papers.«arxiv-2602.18719».rkhsMaxEigenvalue`, `Papers.«arxiv-2602.18719».rkhsKernelTrace`,
  `Papers.«arxiv-2602.18719».rkhsEffectiveDim`: maximal embedding eigenvalue `λ`, kernel trace
  `Tr(K)`, and effective dimension `M = Tr(K) / λ`.
* `Papers.«arxiv-2602.18719».IsTraceClassEmbeddedRKHS.of_integrable`: Steinwart–Scovel criterion
  deriving `L_2`-boundedness directly from `MemLp`, injectivity, and integrable kernel diagonal.
* `Papers.«arxiv-2602.18719».exists_singularHilbertBasis`: existence of a countable Hilbert basis of
  left singular functions of `H ↪ L_2(D, μ)` with pairwise orthogonal `L_2` images, positive squared
  `L_2` norms summing to `Tr(K)` and attaining supremum `λ`, and pointwise `ℓ_2` / reproducing
  expansions.
* `Papers.«arxiv-2602.18719».instIsTraceClassEmbeddedRKHSSubmodule`: closed subspaces of a
  trace-class embedded RKHS inherit `IsTraceClassEmbeddedRKHS`.
* `Papers.«arxiv-2602.18719».rieszIntegralRep`: the Riesz representer `h ∈ H` of integration against
  a finite measure `μ`, satisfying `⟪h, f⟫_ℂ = ∫ x, f x ∂μ` and `h(y) = ∫ x, K(y, x) ∂μ`.
* `Papers.«arxiv-2602.18719».IsWeightedLeastSquares` and
  `Papers.«arxiv-2602.18719».weightedLeastSquares`: weighted empirical least squares approximation
  on a subspace `V ≤ (D → ℂ)`, together with existence, strict uniqueness, linearity in the data,
  idempotence on `V`, and weighted discrete norm contraction.
* `Papers.«arxiv-2602.18719».linearSamplingNumberL2`, `Papers.«arxiv-2602.18719».supNorm`,
  `Papers.«arxiv-2602.18719».mixedLpNorm`, and `Papers.«arxiv-2602.18719».lpNorm_le_interpolation`:
  linear `L_2` sampling numbers, uniform norm on `B(D)`, unified `L_p` / uniform norm for `p ≤ ∞`,
  and probability-space `L_p` interpolation between `L_2` and `B(D)`.

## Source correspondence

* Conditions (1)–(3) (`CDKU.tex`, lines 267–280) and Steinwart–Scovel Lemma 2.3:
  `kernel_diag_re_eq_norm_kerFun_sq`, `kernel_diag_re_nonneg`,
  `kernel_diag_eq_ofReal_norm_kerFun_sq`, `IsTraceClassEmbeddedRKHS`,
  `IsTraceClassEmbeddedRKHS.of_integrable`, `hilbertSchmidtNorm_sq_rkhsEmbeddingCLM`,
  `tsum_singularValue_sq_rkhsEmbeddingCLM`, `rkhsMaxEigenvalue_le_rkhsKernelTrace`.
* Left singular vector basis (`CDKU.tex`, lines 309–314): `exists_singularHilbertBasis`.
* Orthogonal-complement / closed-subspace inheritance (`CDKU.tex`, lines 485–487):
  `instIsTraceClassEmbeddedRKHSSubmodule`.
* Riesz representer of integration (`CDKU.tex`, lines 511–514, 532–536): `rieszIntegralRep`,
  `inner_rieszIntegralRep_left`, `rieszIntegralRep_apply`, `norm_rieszIntegralRep_le_sqrt_trace`.
* Weighted least squares (`CDKU.tex`, lines 454–457, 494–498, 545–553, 697–699):
  `IsWeightedLeastSquares`, `weightedLeastSquares`, `isWeightedLeastSquares_iff_eq`,
  `sum_weighted_sq_weightedLeastSquares_le`.
* Linear sampling numbers and `L_p` interpolation (`CDKU.tex`, lines 377, 570–576, 1144–1146):
  `linearSamplingNumberL2`, `supNorm`, `mixedLpNorm`, `lpNorm_le_interpolation`.

-/

@[expose] public section

namespace Papers.arxiv_2602_18719

open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal NNReal Topology

/-! ### Kernel diagonal identities -/

section KernelDiag

variable {D : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H D ℂ]

/-- The real part of the scalar reproducing kernel on the diagonal equals the squared `H`-norm of
the point-evaluation representer `RKHS.kerFun H x 1`. -/
@[simp, grind =]
theorem kernel_diag_re_eq_norm_kerFun_sq (x : D) :
    (RKHS.kernel H x x 1).re = ‖RKHS.kerFun H x 1‖ ^ 2 := by
  have h := RKHS.kernel_inner H x x (1 : ℂ) (1 : ℂ)
  rw [RCLike.inner_apply, one_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  simpa using (congrArg Complex.re h).trans (Complex.ofReal_re _)

/-- The scalar reproducing kernel on the diagonal is real and nonnegative. -/
theorem kernel_diag_re_nonneg (x : D) : 0 ≤ (RKHS.kernel H x x 1).re := by
  rw [kernel_diag_re_eq_norm_kerFun_sq]; positivity

/-- The imaginary part of the scalar reproducing kernel on the diagonal vanishes. -/
@[simp, grind =]
theorem kernel_diag_im_eq_zero (x : D) : (RKHS.kernel H x x 1).im = 0 := by
  have h := RKHS.kernel_inner H x x (1 : ℂ) (1 : ℂ)
  rw [RCLike.inner_apply, one_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow] at h
  have him : -(RKHS.kernel H x x 1).im = 0 := by
    simpa using (congrArg Complex.im h).trans (Complex.ofReal_im _)
  linarith

/-- The scalar reproducing kernel on the diagonal equals the coerced squared `H`-norm of the
point-evaluation representer. -/
theorem kernel_diag_eq_ofReal_norm_kerFun_sq (x : D) :
    RKHS.kernel H x x 1 = ((‖RKHS.kerFun H x 1‖ ^ 2 : ℝ) : ℂ) :=
  Complex.ext (by rw [kernel_diag_re_eq_norm_kerFun_sq, Complex.ofReal_re])
    (by rw [kernel_diag_im_eq_zero, Complex.ofReal_im])

/-- Operator norm of `RKHS.kerFun H x` on scalars agrees with the norm at `1`. -/
@[simp, grind =]
theorem norm_kerFun_eq_norm_kerFun_one (x : D) :
    ‖RKHS.kerFun H x‖ = ‖RKHS.kerFun H x 1‖ := by
  refine le_antisymm (opNorm_le_bound _ (norm_nonneg _) fun c ↦ ?_)
    (by simpa using (RKHS.kerFun H x).le_opNorm (1 : ℂ))
  have hc : c = c • (1 : ℂ) := by simp
  nth_rw 1 [hc]; rw [map_smul, norm_smul, mul_comm]

/-- Pointwise evaluation bound in a scalar RKHS: `‖f x‖ ≤ ‖f‖ * ‖RKHS.kerFun H x 1‖`. -/
theorem norm_apply_le_norm_mul_norm_kerFun_one (f : H) (x : D) :
    ‖f x‖ ≤ ‖f‖ * ‖RKHS.kerFun H x 1‖ := by
  calc ‖f x‖ ≤ ‖f‖ * √‖RKHS.kernel H x x‖ := RKHS.norm_apply_le f x
    _ = ‖f‖ * ‖RKHS.kerFun H x 1‖ := by
        rw [← RKHS.norm_kerFun_eq_sqrt_norm_kernel, norm_kerFun_eq_norm_kerFun_one]

/-- Squared pointwise evaluation bound in terms of the diagonal kernel value. -/
theorem norm_apply_sq_le_mul_kernel_diag_re (f : H) (x : D) :
    ‖f x‖ ^ 2 ≤ ‖f‖ ^ 2 * (RKHS.kernel H x x 1).re := by
  rw [kernel_diag_re_eq_norm_kerFun_sq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_apply_le_norm_mul_norm_kerFun_one f x) 2

/-- Bessel bound on finite orthonormal sums of RKHS evaluations:
`∑ i ∈ s, ‖v i x‖ ^ 2 ≤ ‖RKHS.kerFun H x 1‖ ^ 2` for any orthonormal family `v` in `H`. -/
theorem sum_norm_apply_sq_le_norm_kerFun_sq {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v)
    (s : Finset ι) (x : D) :
    ∑ i ∈ s, ‖v i x‖ ^ 2 ≤ ‖RKHS.kerFun H x 1‖ ^ 2 := by
  have heq (i : ι) : ‖v i x‖ ^ 2 = ‖⟪v i, RKHS.kerFun H x 1⟫_ℂ‖ ^ 2 := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, RCLike.norm_conj]
  simp_rw [heq]; exact hv.sum_inner_products_le (RKHS.kerFun H x 1)

/-- Pointwise Parseval identity for a Hilbert basis `b` of an RKHS `H`:
`HasSum (fun i ↦ ‖b i x‖ ^ 2) ((RKHS.kernel H x x 1).re)`. -/
theorem hasSum_norm_apply_sq_eq_kernel_diag_re {ι : Type*} (b : HilbertBasis ι ℂ H) (x : D) :
    HasSum (fun i : ι ↦ ‖b i x‖ ^ 2) ((RKHS.kernel H x x 1).re) := by
  rw [kernel_diag_re_eq_norm_kerFun_sq]
  have heq : (fun i : ι ↦ ‖b i x‖ ^ 2) = fun i : ι ↦ ‖⟪b i, RKHS.kerFun H x 1⟫_ℂ‖ ^ 2 := by
    ext i; rw [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, RCLike.norm_conj]
  rw [heq]; exact b.hasSum_norm_sq_inner (RKHS.kerFun H x 1)

/-- Pointwise `tsum` Parseval identity for a Hilbert basis `b` of an RKHS `H`:
`∑' i, ‖b i x‖ ^ 2 = (RKHS.kernel H x x 1).re`. -/
theorem tsum_norm_apply_sq_eq_kernel_diag_re {ι : Type*} (b : HilbertBasis ι ℂ H) (x : D) :
    ∑' i : ι, ‖b i x‖ ^ 2 = (RKHS.kernel H x x 1).re :=
  (hasSum_norm_apply_sq_eq_kernel_diag_re b x).tsum_eq

end KernelDiag

/-! ### Trace-class $L_2$-embedded RKHS -/

/-- Mixin predicate for a complex reproducing kernel Hilbert space `H` on `(D, μ)` that embeds
continuously and injectively into `L_2(D, μ)` and has integrable kernel diagonal. -/
class IsTraceClassEmbeddedRKHS {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] : Prop where
  /-- Every function in `H` belongs to `ℒ^2(μ)`. -/
  memLp_two : ∀ f : H, MemLp (⇑f) 2 μ
  /-- Uniform `L_2`-norm bound in terms of the `H`-norm. -/
  bounded_l2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ f : H, ∫ x, ‖f x‖ ^ 2 ∂μ ≤ C * ‖f‖ ^ 2
  /-- Nonzero elements of `H` have nonzero `L_2` seminorm. -/
  injective_l2 : ∀ f : H, f ≠ 0 → eLpNorm (⇑f) 2 μ ≠ 0
  /-- Finite trace condition `∫ x, Re K(x, x) ∂μ < ∞`. -/
  integrable_kernelDiag : Integrable (fun x ↦ (RKHS.kernel H x x 1).re) μ

/-- The kernel trace `Tr(K) = ∫ x, Re K(x, x) ∂μ` of a complex RKHS `H` with respect to `μ`. -/
noncomputable def rkhsKernelTrace {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] : ℝ :=
  ∫ x, (RKHS.kernel H x x 1).re ∂μ

/-- Unfolding lemma for `rkhsKernelTrace`. -/
theorem rkhsKernelTrace_def {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] : rkhsKernelTrace μ H = ∫ x, (RKHS.kernel H x x 1).re ∂μ := rfl

/-- The kernel trace `Tr(K)` equals `∫ x, ‖RKHS.kerFun H x 1‖ ^ 2 ∂μ`. -/
theorem rkhsKernelTrace_eq_integral_norm_kerFun_sq {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] : rkhsKernelTrace μ H = ∫ x, ‖RKHS.kerFun H x 1‖ ^ 2 ∂μ := by
  simp [rkhsKernelTrace_def]

/-- The kernel trace `Tr(K)` is always nonnegative. -/
theorem rkhsKernelTrace_nonneg {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] : 0 ≤ rkhsKernelTrace μ H :=
  integral_nonneg fun x ↦ kernel_diag_re_nonneg x

/-- Steinwart–Scovel constructor: `MemLp` membership, `L_2`-injectivity, and integrability of the
kernel diagonal already imply `bounded_l2` with constant `rkhsKernelTrace μ H`. -/
theorem IsTraceClassEmbeddedRKHS.of_integrable {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [RKHS ℂ H D ℂ]
    (hmem : ∀ f : H, MemLp (⇑f) 2 μ) (hinj : ∀ f : H, f ≠ 0 → eLpNorm (⇑f) 2 μ ≠ 0)
    (hint : Integrable (fun x ↦ (RKHS.kernel H x x 1).re) μ) :
    IsTraceClassEmbeddedRKHS μ H where
  memLp_two := hmem
  bounded_l2 := ⟨rkhsKernelTrace μ H, rkhsKernelTrace_nonneg μ H, fun f ↦ by
    calc ∫ x, ‖f x‖ ^ 2 ∂μ
      _ ≤ ∫ x, ‖f‖ ^ 2 * (RKHS.kernel H x x 1).re ∂μ :=
          integral_mono ((hmem f).integrable_norm_pow two_ne_zero) (hint.const_mul _)
            (norm_apply_sq_le_mul_kernel_diag_re f)
      _ = rkhsKernelTrace μ H * ‖f‖ ^ 2 := (integral_const_mul _ _).trans (mul_comm _ _)⟩
  injective_l2 := hinj
  integrable_kernelDiag := hint

section EmbeddingAPI

variable {D : Type*} [MeasurableSpace D] (μ : Measure D)
  (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H]

private theorem norm_toLp_sq_eq_integral {f : D → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hL2 : ‖hf.toLp f‖ ^ 2 = RCLike.re ⟪hf.toLp f, hf.toLp f⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  rw [hL2, L2.inner_def]
  have hae : (fun x ↦ ⟪(hf.toLp f : D → ℂ) x, (hf.toLp f : D → ℂ) x⟫_ℂ) =ᵐ[μ]
      fun x ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow]; rfl
  rw [integral_congr_ae hae, integral_complex_ofReal]
  exact Complex.ofReal_re _

/-- The canonical continuous linear embedding `H →L[ℂ] Lp ℂ 2 μ` of a trace-class embedded RKHS. -/
noncomputable def rkhsEmbeddingCLM : H →L[ℂ] Lp ℂ 2 μ :=
  LinearMap.mkContinuous
    { toFun f := (IsTraceClassEmbeddedRKHS.memLp_two (μ := μ) f).toLp (⇑f)
      map_add' := fun f g ↦ (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (RKHS.coe_add f g)))
        |>.trans (MemLp.toLp_add (IsTraceClassEmbeddedRKHS.memLp_two f)
          (IsTraceClassEmbeddedRKHS.memLp_two g))
      map_smul' := fun c f ↦ (MemLp.toLp_congr _ _ (Filter.EventuallyEq.of_eq (RKHS.coe_smul f c)))
        |>.trans (MemLp.toLp_const_smul c (IsTraceClassEmbeddedRKHS.memLp_two f)) }
    (Real.sqrt (IsTraceClassEmbeddedRKHS.bounded_l2 (μ := μ) (H := H)).choose)
    (fun f ↦ by
      obtain ⟨hC0, hC⟩ := (IsTraceClassEmbeddedRKHS.bounded_l2 (μ := μ) (H := H)).choose_spec
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow, Real.sq_sqrt hC0]
      exact (norm_toLp_sq_eq_integral μ (IsTraceClassEmbeddedRKHS.memLp_two f)).trans_le (hC f))

/-- Unfolding formula for `rkhsEmbeddingCLM` on an element `f ∈ H`. -/
@[simp, grind =]
theorem rkhsEmbeddingCLM_apply (f : H) :
    rkhsEmbeddingCLM μ H f = (IsTraceClassEmbeddedRKHS.memLp_two (μ := μ) f).toLp (⇑f) := rfl

/-- Almost-everywhere evaluation of `rkhsEmbeddingCLM μ H f` agrees with `f`. -/
theorem rkhsEmbeddingCLM_coeFn_ae (f : H) : ⇑(rkhsEmbeddingCLM μ H f) =ᵐ[μ] ⇑f :=
  (IsTraceClassEmbeddedRKHS.memLp_two f).coeFn_toLp

/-- Injectivity of the canonical `L_2` embedding `rkhsEmbeddingCLM μ H`. -/
theorem rkhsEmbeddingCLM_injective : Function.Injective (rkhsEmbeddingCLM μ H) := by
  rw [injective_iff_map_eq_zero]
  intro f hf; by_contra hne
  have hnorm : ‖rkhsEmbeddingCLM μ H f‖ = 0 := by rw [hf, norm_zero]
  rw [rkhsEmbeddingCLM_apply, Lp.norm_toLp, ENNReal.toReal_eq_zero_iff] at hnorm
  exact hnorm.elim (IsTraceClassEmbeddedRKHS.injective_l2 f hne)
    (IsTraceClassEmbeddedRKHS.memLp_two f).eLpNorm_ne_top

/-- The squared `L_2` norm of `rkhsEmbeddingCLM μ H f` equals `∫ x, ‖f x‖ ^ 2 ∂μ`. -/
@[grind =]
theorem norm_rkhsEmbeddingCLM_sq (f : H) : ‖rkhsEmbeddingCLM μ H f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ :=
  norm_toLp_sq_eq_integral μ (IsTraceClassEmbeddedRKHS.memLp_two f)

/-- The extended squared `L_2` norm of `rkhsEmbeddingCLM μ H f` equals
`ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ)`. -/
theorem enorm_rkhsEmbeddingCLM_sq (f : H) :
    ‖rkhsEmbeddingCLM μ H f‖ₑ ^ 2 = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_rkhsEmbeddingCLM_sq]

/-- Every element of a trace-class embedded RKHS has integrable squared norm. -/
theorem integrable_norm_sq (f : H) : Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (IsTraceClassEmbeddedRKHS.memLp_two f).integrable_norm_pow two_ne_zero

/-- The inner product in `Lp ℂ 2 μ` of embedded RKHS functions is `∫ x, ⟪f x, g x⟫_ℂ ∂μ`. -/
theorem inner_rkhsEmbeddingCLM (f g : H) :
    ⟪rkhsEmbeddingCLM μ H f, rkhsEmbeddingCLM μ H g⟫_ℂ = ∫ x, ⟪f x, g x⟫_ℂ ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [rkhsEmbeddingCLM_coeFn_ae μ H f, rkhsEmbeddingCLM_coeFn_ae μ H g] with x hfx hgx
  rw [hfx, hgx]

/-! ### Maximal eigenvalue, trace, and effective dimension -/

/-- The maximal embedding eigenvalue `λ := ‖rkhsEmbeddingCLM μ H‖ ^ 2` of `H` in `L_2(D, μ)`. -/
noncomputable def rkhsMaxEigenvalue : ℝ := ‖rkhsEmbeddingCLM μ H‖ ^ 2

/-- Unfolding lemma for `rkhsMaxEigenvalue`. -/
theorem rkhsMaxEigenvalue_def : rkhsMaxEigenvalue μ H = ‖rkhsEmbeddingCLM μ H‖ ^ 2 := rfl

/-- `rkhsMaxEigenvalue` is nonnegative. -/
theorem rkhsMaxEigenvalue_nonneg : 0 ≤ rkhsMaxEigenvalue μ H := by
  rw [rkhsMaxEigenvalue_def]; exact sq_nonneg _

/-- Squared `L_2` norm bound in terms of `rkhsMaxEigenvalue`:
`∫ x, ‖f x‖ ^ 2 ∂μ ≤ rkhsMaxEigenvalue μ H * ‖f‖ ^ 2`. -/
theorem integral_norm_sq_le_rkhsMaxEigenvalue_mul (f : H) :
    ∫ x, ‖f x‖ ^ 2 ∂μ ≤ rkhsMaxEigenvalue μ H * ‖f‖ ^ 2 := by
  rw [← norm_rkhsEmbeddingCLM_sq μ H f, rkhsMaxEigenvalue_def, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((rkhsEmbeddingCLM μ H).le_opNorm f) 2

/-- On a subsingleton RKHS, `rkhsMaxEigenvalue` vanishes. -/
@[simp]
theorem rkhsMaxEigenvalue_eq_zero_of_subsingleton [Subsingleton H] :
    rkhsMaxEigenvalue μ H = 0 := by
  have h0 : rkhsEmbeddingCLM μ H = 0 := by ext f; simp [Subsingleton.elim f 0]
  simp [rkhsMaxEigenvalue_def, h0]

/-- When `H` is nontrivial, `0 < rkhsMaxEigenvalue μ H`. -/
theorem rkhsMaxEigenvalue_pos [Nontrivial H] : 0 < rkhsMaxEigenvalue μ H := by
  obtain ⟨f, hf⟩ := exists_ne (0 : H)
  have hTf : rkhsEmbeddingCLM μ H f ≠ 0 := fun h ↦
    hf (rkhsEmbeddingCLM_injective μ H (h.trans (map_zero _).symm))
  have h0 : 0 < ‖rkhsEmbeddingCLM μ H f‖ := norm_pos_iff.mpr hTf
  have hle := (rkhsEmbeddingCLM μ H).le_opNorm f
  have hop : 0 < ‖rkhsEmbeddingCLM μ H‖ := by
    by_contra! hnp
    linarith [mul_nonpos_of_nonpos_of_nonneg hnp (norm_nonneg f)]
  rw [rkhsMaxEigenvalue_def]; positivity

/-- Rayleigh-quotient characterization of `rkhsMaxEigenvalue` on a nontrivial RKHS:
`rkhsMaxEigenvalue μ H = ⨆ (f : H) (_ : f ≠ 0), (∫ x, ‖f x‖ ^ 2 ∂μ) / ‖f‖ ^ 2`. -/
theorem rkhsMaxEigenvalue_eq_iSup [Nontrivial H] :
    rkhsMaxEigenvalue μ H = ⨆ (f : H) (_ : f ≠ 0), (∫ x, ‖f x‖ ^ 2 ∂μ) / ‖f‖ ^ 2 := by
  have hbdd : BddAbove (Set.range fun f : H ↦
      ⨆ (_ : f ≠ 0), (∫ x, ‖f x‖ ^ 2 ∂μ) / ‖f‖ ^ 2) := by
    refine ⟨rkhsMaxEigenvalue μ H, ?_⟩; rintro _ ⟨f, rfl⟩; dsimp only
    by_cases hf : f = 0
    · simp [hf, rkhsMaxEigenvalue_nonneg]
    · rw [ciSup_pos hf]
      exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hf) 2)).mpr
        (integral_norm_sq_le_rkhsMaxEigenvalue_mul μ H f)
  apply le_antisymm
  · set S := ⨆ (f : H) (_ : f ≠ 0), (∫ x, ‖f x‖ ^ 2 ∂μ) / ‖f‖ ^ 2
    obtain ⟨f₀, hf₀⟩ := exists_ne (0 : H)
    have hS0 : 0 ≤ S := by
      refine le_trans ?_ (le_ciSup hbdd f₀); rw [ciSup_pos hf₀]
      exact div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
    have hop : ‖rkhsEmbeddingCLM μ H‖ ≤ √S := by
      refine (rkhsEmbeddingCLM μ H).opNorm_le_bound (Real.sqrt_nonneg S) fun f ↦ ?_
      by_cases hf : f = 0
      · simp [hf]
      · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
        rw [mul_pow, Real.sq_sqrt hS0, norm_rkhsEmbeddingCLM_sq]
        have hle : (∫ x, ‖f x‖ ^ 2 ∂μ) / ‖f‖ ^ 2 ≤ S := by
          refine le_trans ?_ (le_ciSup hbdd f); rw [ciSup_pos hf]
        exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hf) 2)).mp hle
    calc rkhsMaxEigenvalue μ H = ‖rkhsEmbeddingCLM μ H‖ ^ 2 := rfl
      _ ≤ (√S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = S := Real.sq_sqrt hS0
  · refine ciSup_le fun f ↦ ?_
    by_cases hf : f = 0
    · simp [hf, rkhsMaxEigenvalue_nonneg]
    · rw [ciSup_pos hf]
      exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hf) 2)).mpr
        (integral_norm_sq_le_rkhsMaxEigenvalue_mul μ H f)

/-- The effective dimension `M := Tr(K) / λ` of `H` in `L_2(D, μ)`, guarded to `0` when `λ = 0`
(i.e. when `Subsingleton H`). -/
noncomputable def rkhsEffectiveDim : ℝ :=
  if rkhsMaxEigenvalue μ H = 0 then 0 else rkhsKernelTrace μ H / rkhsMaxEigenvalue μ H

/-- Unfolding lemma for `rkhsEffectiveDim`. -/
theorem rkhsEffectiveDim_def :
    rkhsEffectiveDim μ H =
      if rkhsMaxEigenvalue μ H = 0 then 0 else rkhsKernelTrace μ H / rkhsMaxEigenvalue μ H := rfl

/-- On a nontrivial trace-class embedded RKHS, `rkhsEffectiveDim` is `Tr(K) / λ`. -/
@[simp, grind =]
theorem rkhsEffectiveDim_of_nontrivial [Nontrivial H] :
    rkhsEffectiveDim μ H = rkhsKernelTrace μ H / rkhsMaxEigenvalue μ H := by
  rw [rkhsEffectiveDim_def, ite_eq_right_iff.mpr fun h ↦ absurd h (rkhsMaxEigenvalue_pos μ H).ne']

/-- On a subsingleton RKHS, `rkhsEffectiveDim` vanishes. -/
@[simp]
theorem rkhsEffectiveDim_of_subsingleton [Subsingleton H] : rkhsEffectiveDim μ H = 0 := by
  simp [rkhsEffectiveDim_def]

/-- `rkhsEffectiveDim` is always nonnegative. -/
theorem rkhsEffectiveDim_nonneg : 0 ≤ rkhsEffectiveDim μ H := by
  rw [rkhsEffectiveDim_def]; split_ifs
  · exact le_rfl
  · exact div_nonneg (rkhsKernelTrace_nonneg μ H) (rkhsMaxEigenvalue_nonneg μ H)

/-! ### Steinwart–Scovel Lemma 2.3 and singular Hilbert basis -/

/-- For any Hilbert basis `b : HilbertBasis ι ℂ H` (without assuming `Countable ι`), the
Hilbert–Schmidt energy of `rkhsEmbeddingCLM μ H` is bounded above by `ENNReal.ofReal Tr(K)`. -/
theorem hilbertSchmidtEnergy_rkhsEmbeddingCLM_le {ι : Type*} (b : HilbertBasis ι ℂ H) :
    (rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy b ≤ ENNReal.ofReal (rkhsKernelTrace μ H) := by
  classical
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  have hsum : ∑ i ∈ s, ‖rkhsEmbeddingCLM μ H (b i)‖ₑ ^ 2 =
      ENNReal.ofReal (∑ i ∈ s, ∫ x, ‖b i x‖ ^ 2 ∂μ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun i _ ↦ enorm_rkhsEmbeddingCLM_sq μ H (b i)
  rw [hsum]; refine ENNReal.ofReal_le_ofReal ?_
  rw [← integral_finsetSum s fun i _ ↦ integrable_norm_sq μ H (b i),
    rkhsKernelTrace_eq_integral_norm_kerFun_sq]
  refine integral_mono (integrable_finsetSum s fun i _ ↦ integrable_norm_sq μ H (b i)) ?_ fun x ↦
    sum_norm_apply_sq_le_norm_kerFun_sq b.orthonormal s x
  simpa [kernel_diag_re_eq_norm_kerFun_sq] using
    (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := H))

/-- The Hilbert–Schmidt energy of `rkhsEmbeddingCLM μ H` is strictly finite (`< ∞`) in any
Hilbert basis `b`. -/
theorem hilbertSchmidtEnergy_rkhsEmbeddingCLM_lt_top {ι : Type*} (b : HilbertBasis ι ℂ H) :
    (rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy b < ∞ :=
  (hilbertSchmidtEnergy_rkhsEmbeddingCLM_le μ H b).trans_lt ENNReal.ofReal_lt_top

/-- The Hilbert–Schmidt energy of `rkhsEmbeddingCLM μ H` is not `∞`. -/
theorem hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top {ι : Type*} (b : HilbertBasis ι ℂ H) :
    (rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy b ≠ ∞ :=
  (hilbertSchmidtEnergy_rkhsEmbeddingCLM_lt_top μ H b).ne

include μ in
/-- Every Hilbert basis `b : HilbertBasis ι ℂ H` of a trace-class embedded RKHS has a countable
index type `ι`, because `rkhsEmbeddingCLM μ H` is injective and has square-summable basis images. -/
theorem countable_of_hilbertBasis {ι : Type*} (b : HilbertBasis ι ℂ H) : Countable ι := by
  have hsum := ((rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy_ne_top_iff_summable b).mp
    (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b)
  have hsupp : (Function.support fun i : ι ↦ ‖rkhsEmbeddingCLM μ H (b i)‖ ^ 2) = Set.univ := by
    ext i; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, sq_eq_zero_iff,
      norm_eq_zero]
    intro h0
    have hbi : b i = 0 := rkhsEmbeddingCLM_injective μ H (h0.trans (map_zero _).symm)
    have h1 := b.orthonormal.1 i; simp [hbi] at h1
  exact Set.countable_univ_iff.mp (hsupp ▸ hsum.countable_support)

include μ in
/-- Every trace-class embedded RKHS is second-countable (and separable). -/
theorem secondCountableTopology_of_isTraceClassEmbeddedRKHS : SecondCountableTopology H := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℂ H
  have : Countable w := countable_of_hilbertBasis μ H b
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set H) := by
    have htop : (closure (Submodule.span ℂ (Set.range b) : Set H)) = Set.univ := by
      simpa only [Submodule.topologicalClosure_coe, Submodule.top_coe] using
        congrArg SetLike.coe b.dense_span
    rw [← htop, TopologicalSpace.isSeparable_closure]
    exact (Set.countable_range b).isSeparable.span
  have := TopologicalSpace.isSeparable_univ_iff.mp hsep
  exact UniformSpace.secondCountable_of_separable H

/-- Exact Tonelli trace identity: for any Hilbert basis `b : HilbertBasis ι ℂ H`, the sum of the
squared `L_2` norms `∑' i, ∫ x, ‖b i x‖ ^ 2 ∂μ` equals `rkhsKernelTrace μ H`. -/
theorem tsum_integral_norm_sq_eq_rkhsKernelTrace {ι : Type*} (b : HilbertBasis ι ℂ H) :
    ∑' i : ι, ∫ x, ‖b i x‖ ^ 2 ∂μ = rkhsKernelTrace μ H := by
  have : Countable ι := countable_of_hilbertBasis μ H b
  have hsum : Summable fun i : ι ↦ ∫ x, ‖b i x‖ ^ 2 ∂μ := by
    simpa only [norm_rkhsEmbeddingCLM_sq] using
      ((rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy_ne_top_iff_summable b).mp
        (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b)
  have hsum_abs : Summable fun i : ι ↦ ∫ x, ‖‖b i x‖ ^ 2‖ ∂μ := by
    simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hsum
  rw [integral_tsum_of_summable_integral_norm (fun i ↦ integrable_norm_sq μ H (b i)) hsum_abs]
  simp_rw [tsum_norm_apply_sq_eq_kernel_diag_re b]; rfl

/-- Exact Hilbert–Schmidt energy identity for `rkhsEmbeddingCLM μ H`:
`(rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy b = ENNReal.ofReal (rkhsKernelTrace μ H)`. -/
@[simp, grind =]
theorem hilbertSchmidtEnergy_rkhsEmbeddingCLM {ι : Type*} (b : HilbertBasis ι ℂ H) :
    (rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy b = ENNReal.ofReal (rkhsKernelTrace μ H) := by
  have hsum : Summable fun i : ι ↦ ∫ x, ‖b i x‖ ^ 2 ∂μ := by
    simpa only [norm_rkhsEmbeddingCLM_sq] using
      ((rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy_ne_top_iff_summable b).mp
        (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b)
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_def]; simp_rw [enorm_rkhsEmbeddingCLM_sq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hsum,
    tsum_integral_norm_sq_eq_rkhsKernelTrace μ H b]

/-- The squared Hilbert–Schmidt norm of `rkhsEmbeddingCLM μ H` equals `rkhsKernelTrace μ H`. -/
@[simp, grind =]
theorem hilbertSchmidtNorm_sq_rkhsEmbeddingCLM :
    (rkhsEmbeddingCLM μ H).hilbertSchmidtNorm ^ 2 = rkhsKernelTrace μ H := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  rw [(rkhsEmbeddingCLM μ H).sq_hilbertSchmidtNorm b, hilbertSchmidtEnergy_rkhsEmbeddingCLM μ H b,
    ENNReal.toReal_ofReal (rkhsKernelTrace_nonneg μ H)]

/-- The sum of the squared singular values (approximation numbers) of `rkhsEmbeddingCLM μ H`
equals `rkhsKernelTrace μ H`. -/
theorem tsum_singularValue_sq_rkhsEmbeddingCLM :
    ∑' k : ℕ, ((rkhsEmbeddingCLM μ H).singularValue k : ℝ) ^ 2 = rkhsKernelTrace μ H := by
  rw [← (rkhsEmbeddingCLM μ H).sq_hilbertSchmidtNorm_eq_tsum_singularValue_sq,
    hilbertSchmidtNorm_sq_rkhsEmbeddingCLM]

/-- The squared zeroth singular value of `rkhsEmbeddingCLM μ H` equals `rkhsMaxEigenvalue μ H`. -/
@[grind =]
theorem singularValue_zero_sq_rkhsEmbeddingCLM :
    ((rkhsEmbeddingCLM μ H).singularValue 0 : ℝ) ^ 2 = rkhsMaxEigenvalue μ H := by
  rw [(rkhsEmbeddingCLM μ H).singularValue_zero, coe_nnNorm, rkhsMaxEigenvalue_def]

/-- The singular values of `rkhsEmbeddingCLM μ H` are square-summable. -/
theorem summable_singularValue_sq_rkhsEmbeddingCLM :
    Summable fun k : ℕ ↦ ((rkhsEmbeddingCLM μ H).singularValue k : ℝ) ^ 2 := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  exact ((rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy_ne_top_iff_summable_singularValue_sq b).mp
    (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b)

/-- Steinwart–Scovel bound: the maximal embedding eigenvalue is at most the kernel trace,
`rkhsMaxEigenvalue μ H ≤ rkhsKernelTrace μ H`. -/
theorem rkhsMaxEigenvalue_le_rkhsKernelTrace :
    rkhsMaxEigenvalue μ H ≤ rkhsKernelTrace μ H := by
  rw [← singularValue_zero_sq_rkhsEmbeddingCLM, ← tsum_singularValue_sq_rkhsEmbeddingCLM]
  exact (summable_singularValue_sq_rkhsEmbeddingCLM μ H).le_tsum 0 fun _ _ ↦ sq_nonneg _

/-- On a nontrivial trace-class embedded RKHS, the effective dimension satisfies
`1 ≤ rkhsEffectiveDim μ H`. -/
theorem one_le_rkhsEffectiveDim [Nontrivial H] : 1 ≤ rkhsEffectiveDim μ H := by
  rw [rkhsEffectiveDim_of_nontrivial]
  exact (one_le_div (rkhsMaxEigenvalue_pos μ H)).mpr (rkhsMaxEigenvalue_le_rkhsKernelTrace μ H)

/-- The canonical embedding `rkhsEmbeddingCLM μ H` is a compact operator. -/
theorem isCompactOperator_rkhsEmbeddingCLM : IsCompactOperator (rkhsEmbeddingCLM μ H) := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  exact ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top
    (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b)

omit [MeasurableSpace D] in
/-- Pointwise `ℓ_2` membership of Hilbert-basis evaluations: for any `b : HilbertBasis ι ℂ H` and
`x : D`, the sequence `i ↦ b i x` belongs to `ℓ_2(ι)`. -/
theorem memℓp_hilbertBasis_eval {ι : Type*} (b : HilbertBasis ι ℂ H) (x : D) :
    Memℓp (fun i : ι ↦ b i x) 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simpa using (hasSum_norm_apply_sq_eq_kernel_diag_re b x).summable

omit [MeasurableSpace D] [CompleteSpace H] in
/-- Pointwise reproducing expansion along any Hilbert basis `b : HilbertBasis ι ℂ H`:
`HasSum (fun i ↦ ⟪b i, f⟫_ℂ * b i x) (f x)`. -/
theorem hasSum_inner_mul_eval {ι : Type*} (b : HilbertBasis ι ℂ H) (f : H) (x : D) :
    HasSum (fun i : ι ↦ ⟪b i, f⟫_ℂ * b i x) (f x) := by
  simpa only [RKHS.eval_apply, map_smul, smul_eq_mul, b.repr_apply_apply] using
    (RKHS.eval H x).hasSum (b.hasSum_repr f)

/-- Existence of a countable singular Hilbert basis of `H` whose images under `rkhsEmbeddingCLM μ H`
are pairwise orthogonal in `Lp ℂ 2 μ`, have strictly positive squared `L_2` norms summing to
`rkhsKernelTrace μ H` (and attaining supremum `rkhsMaxEigenvalue μ H` when `[Nontrivial H]`), and
satisfy pointwise `ℓ_2` and reproducing series expansions. -/
theorem exists_singularHilbertBasis :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H),
      Countable s ∧
      (Nontrivial H → Nonempty s) ∧
      Pairwise (fun i j : s ↦ ⟪rkhsEmbeddingCLM μ H (b i), rkhsEmbeddingCLM μ H (b j)⟫_ℂ = 0) ∧
      (∀ i : s, 0 < ∫ x, ‖b i x‖ ^ 2 ∂μ) ∧
      (∑' i : s, ∫ x, ‖b i x‖ ^ 2 ∂μ = rkhsKernelTrace μ H) ∧
      (∀ [Nontrivial H], (⨆ i : s, ∫ x, ‖b i x‖ ^ 2 ∂μ) = rkhsMaxEigenvalue μ H) ∧
      (∀ n : ℕ, ((rkhsEmbeddingCLM μ H).singularValue n : ℝ) =
        TauCeti.decreasingRearrangement (fun i : s ↦ √(∫ x, ‖b i x‖ ^ 2 ∂μ)) n) ∧
      (∀ x : D, Memℓp (fun i : s ↦ b i x) 2) ∧
      (∀ f : H, ∀ x : D, HasSum (fun i : s ↦ ⟪b i, f⟫_ℂ * b i x) (f x)) := by
  obtain ⟨s, b, _, horth⟩ :=
    (isCompactOperator_rkhsEmbeddingCLM μ H).exists_hilbertBasis_pairwise_inner_eq_zero
  have hs_count : Countable s := countable_of_hilbertBasis μ H b
  have hne : Nontrivial H → Nonempty s := fun _ ↦ by
    by_contra! hemp
    obtain ⟨f, hf⟩ := exists_ne (0 : H)
    have hf0 : ‖f‖ ^ 2 = 0 := by rw [← b.tsum_norm_sq_inner f]; simp
    exact hf (norm_eq_zero.mp (sq_eq_zero_iff.mp hf0))
  have hpos : ∀ i : s, 0 < ∫ x, ‖b i x‖ ^ 2 ∂μ := fun i ↦ by
    rw [← norm_rkhsEmbeddingCLM_sq μ H (b i)]
    have hbi0 : b i ≠ 0 := fun h ↦ by have h1 := b.orthonormal.1 i; simp [h] at h1
    have hTbi0 : rkhsEmbeddingCLM μ H (b i) ≠ 0 := fun h ↦
      hbi0 (rkhsEmbeddingCLM_injective μ H (h.trans (map_zero _).symm))
    exact pow_pos (norm_pos_iff.mpr hTbi0) 2
  have hsup : ∀ [Nontrivial H], (⨆ i : s, ∫ x, ‖b i x‖ ^ 2 ∂μ) = rkhsMaxEigenvalue μ H := by
    intro hnt; have : Nonempty s := hne hnt
    have hbdd : BddAbove (Set.range fun i : s ↦ ∫ x, ‖b i x‖ ^ 2 ∂μ) := ⟨rkhsMaxEigenvalue μ H, by
      rintro _ ⟨i, rfl⟩
      simpa [b.orthonormal.1 i] using integral_norm_sq_le_rkhsMaxEigenvalue_mul μ H (b i)⟩
    refine le_antisymm (ciSup_le fun i ↦ by
      simpa [b.orthonormal.1 i] using integral_norm_sq_le_rkhsMaxEigenvalue_mul μ H (b i)) ?_
    set S := ⨆ i : s, ∫ x, ‖b i x‖ ^ 2 ∂μ
    have hS0 : 0 ≤ S := (hpos (Classical.arbitrary s)).le.trans (le_ciSup hbdd _)
    have hop : ‖rkhsEmbeddingCLM μ H‖ ≤ √S :=
      (rkhsEmbeddingCLM μ H).opNorm_le_bound (Real.sqrt_nonneg S) fun _ ↦
        b.norm_apply_le_of_forall_inner_eq_zero horth (s := ∅) (fun i _ ↦ by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_rkhsEmbeddingCLM_sq]
          exact Real.sqrt_le_sqrt (le_ciSup hbdd i)) (by simp)
    calc rkhsMaxEigenvalue μ H = ‖rkhsEmbeddingCLM μ H‖ ^ 2 := rfl
      _ ≤ (√S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
      _ = S := Real.sq_sqrt hS0
  have hsing (n : ℕ) : ((rkhsEmbeddingCLM μ H).singularValue n : ℝ) =
      TauCeti.decreasingRearrangement (fun i : s ↦ √(∫ x, ‖b i x‖ ^ 2 ∂μ)) n := by
    rw [b.singularValue_eq_decreasingRearrangement horth n]; congr 2 with i
    rw [← Real.sqrt_sq (norm_nonneg (rkhsEmbeddingCLM μ H (b i))), norm_rkhsEmbeddingCLM_sq]
  exact ⟨s, b, hs_count, hne, horth, hpos, tsum_integral_norm_sq_eq_rkhsKernelTrace μ H b,
    hsup, hsing, memℓp_hilbertBasis_eval (H := H) b, hasSum_inner_mul_eval (H := H) b⟩

/-! ### Closed submodule inheritance -/

/-- Closed subspaces of a trace-class embedded RKHS inherit `IsTraceClassEmbeddedRKHS`. -/
instance instIsTraceClassEmbeddedRKHSSubmodule (H₀ : Submodule ℂ H) [CompleteSpace H₀] :
    IsTraceClassEmbeddedRKHS μ ↥H₀ := by
  refine IsTraceClassEmbeddedRKHS.of_integrable μ ↥H₀
    (fun f ↦ IsTraceClassEmbeddedRKHS.memLp_two (f : H))
    (fun f hf ↦ IsTraceClassEmbeddedRKHS.injective_l2 (f : H) (Submodule.coe_eq_zero.not.mpr hf)) ?_
  obtain ⟨w, b₀, -⟩ := exists_hilbertBasis ℂ ↥H₀
  set T₀ : ↥H₀ →L[ℂ] Lp ℂ 2 μ := (rkhsEmbeddingCLM μ H).comp H₀.subtypeL
  have hE₀ : T₀.hilbertSchmidtEnergy b₀ ≠ ∞ := by
    obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (hilbertSchmidtEnergy_rkhsEmbeddingCLM_ne_top μ H b) (by finiteness))
      ((rkhsEmbeddingCLM μ H).hilbertSchmidtEnergy_comp_le_right H₀.subtypeL b₀ b)
  have : Countable w := by
    have hsum := (T₀.hilbertSchmidtEnergy_ne_top_iff_summable b₀).mp hE₀
    have hsupp : (Function.support fun i : w ↦ ‖T₀ (b₀ i)‖ ^ 2) = Set.univ := by
      ext i; simp only [Function.mem_support, Set.mem_univ, iff_true, ne_eq, sq_eq_zero_iff,
        norm_eq_zero]
      intro h0
      have hbi : (b₀ i : H) = 0 := rkhsEmbeddingCLM_injective μ H (h0.trans (map_zero _).symm)
      have h1 := b₀.orthonormal.1 i; rw [← Submodule.norm_coe, hbi, norm_zero] at h1
      exact zero_ne_one h1
    exact Set.countable_univ_iff.mp (hsupp ▸ hsum.countable_support)
  have hmeas_re : AEStronglyMeasurable (fun x : D ↦ (RKHS.kernel (↥H₀) x x 1).re) μ := by
    have hcoe : (fun x : D ↦ (RKHS.kernel (↥H₀) x x 1).re) = fun x : D ↦ ∑' i : w, ‖b₀ i x‖ ^ 2 :=
      funext fun x ↦ (tsum_norm_apply_sq_eq_kernel_diag_re b₀ x).symm
    rw [hcoe]
    exact AEStronglyMeasurable.tsum fun i ↦
      (integrable_norm_sq μ H (b₀ i : H)).aestronglyMeasurable
  refine (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := H)).mono' hmeas_re
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (kernel_diag_re_nonneg x), kernel_diag_re_eq_norm_kerFun_sq,
    kernel_diag_re_eq_norm_kerFun_sq, RKHS.kerFun_submodule, ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (H₀.norm_orthogonalProjectionOnto_apply_le _) 2

/-- Trace monotonicity for closed subspaces of a trace-class embedded RKHS:
`rkhsKernelTrace μ ↥H₀ ≤ rkhsKernelTrace μ H`. -/
theorem rkhsKernelTrace_submodule_le (H₀ : Submodule ℂ H) [CompleteSpace H₀] :
    rkhsKernelTrace μ ↥H₀ ≤ rkhsKernelTrace μ H := by
  refine integral_mono
    (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := ↥H₀))
    (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := H)) fun x ↦ ?_
  rw [kernel_diag_re_eq_norm_kerFun_sq, kernel_diag_re_eq_norm_kerFun_sq,
    RKHS.kerFun_submodule, ContinuousLinearMap.comp_apply]
  exact pow_le_pow_left₀ (norm_nonneg _) (H₀.norm_orthogonalProjectionOnto_apply_le _) 2

/-- Additivity of the kernel trace across an orthogonal splitting `H = H₀ ⊕ H₀ᗮ`:
`rkhsKernelTrace μ ↥H₀ + rkhsKernelTrace μ ↥H₀ᗮ = rkhsKernelTrace μ H`. -/
theorem rkhsKernelTrace_orthogonal_add (H₀ : Submodule ℂ H) [CompleteSpace H₀] :
    rkhsKernelTrace μ ↥H₀ + rkhsKernelTrace μ ↥H₀ᗮ = rkhsKernelTrace μ H := by
  rw [rkhsKernelTrace_def, rkhsKernelTrace_def, rkhsKernelTrace_def,
    ← integral_add (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := ↥H₀))
      (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := ↥H₀ᗮ))]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h := congrArg (fun M ↦ (M x x 1).re) (RKHS.kernel_orthogonal (H := H) H₀)
  simp only [Matrix.sub_apply, sub_apply, Complex.sub_re] at h; linarith

/-! ### Riesz representer of integration -/

section RieszIntegralRep

variable [IsFiniteMeasure μ]

/-- Every function in a trace-class embedded RKHS over a finite measure space is
Bochner-integrable. -/
theorem integrable_of_isTraceClassEmbeddedRKHS (f : H) : Integrable (⇑f) μ :=
  memLp_one_iff_integrable.mp ((IsTraceClassEmbeddedRKHS.memLp_two f).mono_exponent one_le_two)

/-- Continuous linear functional `f ↦ ∫ x, f x ∂μ` on `H` when `μ` is a finite measure. -/
noncomputable def rkhsIntegralCLM : H →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := by
        change ∫ x, (f + g) x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ; rw [RKHS.coe_add]
        exact integral_add (integrable_of_isTraceClassEmbeddedRKHS μ H f)
          (integrable_of_isTraceClassEmbeddedRKHS μ H g)
      map_smul' c f := by
        simp only [RingHom.id_apply, smul_eq_mul]
        change ∫ x, (c • f) x ∂μ = c * ∫ x, f x ∂μ; rw [RKHS.coe_smul]
        exact integral_smul c (⇑f) }
    (√(rkhsMaxEigenvalue μ H) * μ.real Set.univ ^ ((1 : ℝ) / 2))
    fun f ↦ by
      have hf2 : MemLp (⇑f) 2 μ := IsTraceClassEmbeddedRKHS.memLp_two f
      have h1 : ‖∫ x, f x ∂μ‖ ≤ lpNorm (⇑f) 1 μ :=
        (norm_integral_le_integral_norm (⇑f)).trans_eq
          (lpNorm_one_eq_integral_norm hf2.aestronglyMeasurable).symm
      have h3 : lpNorm (⇑f) 1 μ ≤ lpNorm (⇑f) 2 μ * μ.real Set.univ ^ ((1 : ℝ) / 2) := by
        have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) one_le_two
          hf2.aestronglyMeasurable
        have hfin := ENNReal.mul_ne_top hf2.eLpNorm_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤
            1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) (measure_ne_top μ Set.univ))
        have htr := ENNReal.toReal_mono hfin he
        rw [ENNReal.toReal_mul, toReal_eLpNorm, toReal_eLpNorm, ← ENNReal.toReal_rpow] at htr
        convert htr using 2; norm_num [Measure.real]
      have h4 : lpNorm (⇑f) 2 μ ≤ √(rkhsMaxEigenvalue μ H) * ‖f‖ := by
        have hnorm : lpNorm (⇑f) 2 μ = ‖rkhsEmbeddingCLM μ H f‖ := by
          rw [rkhsEmbeddingCLM_apply, Lp.norm_toLp, toReal_eLpNorm]
        rw [hnorm, rkhsMaxEigenvalue_def, Real.sqrt_sq (norm_nonneg _)]
        exact (rkhsEmbeddingCLM μ H).le_opNorm f
      calc ‖∫ x, f x ∂μ‖ ≤ lpNorm (⇑f) 2 μ * μ.real Set.univ ^ ((1 : ℝ) / 2) := h1.trans h3
        _ ≤ (√(rkhsMaxEigenvalue μ H) * ‖f‖) * μ.real Set.univ ^ ((1 : ℝ) / 2) := by gcongr
        _ = √(rkhsMaxEigenvalue μ H) * μ.real Set.univ ^ ((1 : ℝ) / 2) * ‖f‖ := by ring

/-- Unfolding formula for `rkhsIntegralCLM`. -/
@[simp, grind =]
theorem rkhsIntegralCLM_apply (f : H) : rkhsIntegralCLM μ H f = ∫ x, f x ∂μ := rfl

/-- The Riesz representer `h ∈ H` of integration against a finite measure `μ`, uniquely
characterized by `∀ f : H, ⟪h, f⟫_ℂ = ∫ x, f x ∂μ`. -/
noncomputable def rieszIntegralRep : H :=
  (InnerProductSpace.toDual ℂ H).symm (rkhsIntegralCLM μ H)

/-- Unfolding lemma for `rieszIntegralRep`. -/
theorem rieszIntegralRep_def :
    rieszIntegralRep μ H = (InnerProductSpace.toDual ℂ H).symm (rkhsIntegralCLM μ H) := rfl

/-- Reproducing inner product on the left with `rieszIntegralRep`:
`⟪rieszIntegralRep μ H, f⟫_ℂ = ∫ x, f x ∂μ`. -/
@[simp, grind =]
theorem inner_rieszIntegralRep_left (f : H) : ⟪rieszIntegralRep μ H, f⟫_ℂ = ∫ x, f x ∂μ := by
  rw [rieszIntegralRep_def, InnerProductSpace.toDual_symm_apply, rkhsIntegralCLM_apply]

/-- Reproducing inner product on the right with `rieszIntegralRep`:
`⟪f, rieszIntegralRep μ H⟫_ℂ = star (∫ x, f x ∂μ)`. -/
@[simp, grind =]
theorem inner_rieszIntegralRep_right (f : H) :
    ⟪f, rieszIntegralRep μ H⟫_ℂ = star (∫ x, f x ∂μ) := by
  rw [← inner_conj_symm, inner_rieszIntegralRep_left, RCLike.star_def]

/-- Orthogonality to `rieszIntegralRep μ H` is equivalent to vanishing integral. -/
theorem inner_rieszIntegralRep_eq_zero_iff (f : H) :
    ⟪rieszIntegralRep μ H, f⟫_ℂ = 0 ↔ ∫ x, f x ∂μ = 0 := by
  rw [inner_rieszIntegralRep_left]

/-- Right-orthogonality to `rieszIntegralRep μ H` is equivalent to vanishing integral. -/
theorem inner_right_rieszIntegralRep_eq_zero_iff (f : H) :
    ⟪f, rieszIntegralRep μ H⟫_ℂ = 0 ↔ ∫ x, f x ∂μ = 0 := by
  rw [inner_rieszIntegralRep_right, star_eq_zero]

/-- Uniqueness of `rieszIntegralRep μ H`: any `h ∈ H` satisfying `∀ f, ⟪h, f⟫_ℂ = ∫ x, f x ∂μ`
equals `rieszIntegralRep μ H`. -/
theorem eq_rieszIntegralRep_of_forall_inner {h : H}
    (hh : ∀ f : H, ⟪h, f⟫_ℂ = ∫ x, f x ∂μ) : h = rieszIntegralRep μ H :=
  ext_inner_right ℂ fun f ↦ (hh f).trans (inner_rieszIntegralRep_left μ H f).symm

/-- Pointwise kernel-integral formula for `rieszIntegralRep`:
`rieszIntegralRep μ H y = ∫ x, RKHS.kernel H y x 1 ∂μ`. -/
theorem rieszIntegralRep_apply (y : D) :
    rieszIntegralRep μ H y = ∫ x, RKHS.kernel H y x 1 ∂μ := by
  have h1 : rieszIntegralRep μ H y = star ⟪rieszIntegralRep μ H, RKHS.kerFun H y 1⟫_ℂ := by
    rw [RKHS.inner_kerFun, RCLike.inner_apply, one_mul, RCLike.star_def, RCLike.conj_conj]
  rw [h1, inner_rieszIntegralRep_left]
  change star (∫ x, RKHS.kerFun H y 1 x ∂μ) = ∫ x, RKHS.kernel H y x 1 ∂μ
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [RKHS.kerFun_apply]
  have hinner := RKHS.kernel_inner H x y (1 : ℂ) (1 : ℂ)
  have hinner2 := RKHS.kernel_inner H y x (1 : ℂ) (1 : ℂ)
  rw [RCLike.inner_apply, one_mul] at hinner hinner2
  rw [← RCLike.conj_conj (RKHS.kernel H y x 1), hinner2, ← inner_conj_symm, ← hinner,
    RCLike.conj_conj]

/-- On a probability space `(D, μ)`, the `H`-norm of the Riesz integral representer is bounded by
`√(rkhsKernelTrace μ H)`. -/
theorem norm_rieszIntegralRep_le_sqrt_trace [IsProbabilityMeasure μ] :
    ‖rieszIntegralRep μ H‖ ≤ √(rkhsKernelTrace μ H) := by
  rw [rieszIntegralRep_def, LinearIsometryEquiv.norm_map]
  refine (rkhsIntegralCLM μ H).opNorm_le_bound (Real.sqrt_nonneg _) fun f ↦ ?_
  have hf_int := (integrable_of_isTraceClassEmbeddedRKHS μ H f).norm
  have hsq : Integrable (fun x ↦ ‖RKHS.kerFun H x 1‖ ^ 2) μ := by
    simpa [kernel_diag_re_eq_norm_kerFun_sq] using
      (IsTraceClassEmbeddedRKHS.integrable_kernelDiag (μ := μ) (H := H))
  have hm : AEStronglyMeasurable (fun x ↦ ‖RKHS.kerFun H x 1‖) μ := by
    have heq : (fun x ↦ ‖RKHS.kerFun H x 1‖) = fun x ↦ √(‖RKHS.kerFun H x 1‖ ^ 2) :=
      funext fun x ↦ (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]; exact Real.continuous_sqrt.comp_aestronglyMeasurable hsq.aestronglyMeasurable
  have hker2 : MemLp (fun x ↦ ‖RKHS.kerFun H x 1‖) 2 μ :=
    (memLp_two_iff_integrable_sq_norm hm).mpr (by simpa using hsq)
  have hker_int : Integrable (fun x ↦ ‖RKHS.kerFun H x 1‖) μ :=
    memLp_one_iff_integrable.mp (hker2.mono_exponent one_le_two)
  calc ‖rkhsIntegralCLM μ H f‖ ≤ ∫ x, ‖f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, ‖f‖ * ‖RKHS.kerFun H x 1‖ ∂μ :=
        integral_mono hf_int (hker_int.const_mul _) (norm_apply_le_norm_mul_norm_kerFun_one f)
    _ = ‖f‖ * ∫ x, ‖RKHS.kerFun H x 1‖ ∂μ := integral_const_mul _ _
    _ ≤ ‖f‖ * √(rkhsKernelTrace μ H) := by
        gcongr
        have htr : lpNorm (fun x ↦ ‖RKHS.kerFun H x 1‖) 1 μ ≤
            lpNorm (fun x ↦ ‖RKHS.kerFun H x 1‖) 2 μ :=
          ENNReal.toReal_mono hker2.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
        rw [lpNorm_one_eq_integral_norm hker2.aestronglyMeasurable,
          integral_congr_ae (.of_forall fun x ↦ Real.norm_of_nonneg (norm_nonneg _)),
          lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top
            hker2.aestronglyMeasurable] at htr
        simp only [ENNReal.toReal_ofNat, Real.norm_of_nonneg (norm_nonneg _), Real.rpow_two,
          ← rkhsKernelTrace_eq_integral_norm_kerFun_sq] at htr
        rwa [← one_div, ← Real.sqrt_eq_rpow] at htr
    _ = √(rkhsKernelTrace μ H) * ‖f‖ := mul_comm _ _

end RieszIntegralRep

end EmbeddingAPI

/-! ### Weighted least squares approximation -/

section WeightedLeastSquares

variable {D : Type*} {n : ℕ}

/-- Predicate stating that `fTilde : D → ℂ` is a weighted least squares approximant in a subspace
`V ≤ (D → ℂ)` to data `y : Fin n → ℂ` at sample points `x : Fin n → D` with weights
`w : Fin n → ℝ`. -/
def IsWeightedLeastSquares (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → ℂ) (fTilde : D → ℂ) : Prop :=
  fTilde ∈ V ∧
    ∀ g ∈ V, ∑ i : Fin n, w i * ‖y i - fTilde (x i)‖ ^ 2 ≤ ∑ i : Fin n, w i * ‖y i - g (x i)‖ ^ 2

/-- Unfolding lemma for `IsWeightedLeastSquares`. -/
theorem isWeightedLeastSquares_def (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → ℂ) (fTilde : D → ℂ) :
    IsWeightedLeastSquares V x w y fTilde ↔
      fTilde ∈ V ∧ ∀ g ∈ V,
        ∑ i : Fin n, w i * ‖y i - fTilde (x i)‖ ^ 2 ≤ ∑ i : Fin n, w i * ‖y i - g (x i)‖ ^ 2 :=
  Iff.rfl

/-- Weighted sample map `z ↦ (i ↦ √(w i) • z i)` into `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def weightedVecLM (w : Fin n → ℝ) :
    (Fin n → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun z := WithLp.toLp 2 fun i ↦ ((√(w i) : ℝ) : ℂ) * z i
  map_add' z₁ z₂ := by ext i; simp [mul_add]
  map_smul' c z := by ext i; simp [mul_left_comm]

/-- Coordinate evaluation of `weightedVecLM`. -/
@[simp, grind =]
theorem weightedVecLM_apply (w : Fin n → ℝ) (z : Fin n → ℂ) (i : Fin n) :
    weightedVecLM w z i = ((√(w i) : ℝ) : ℂ) * z i := rfl

/-- Squared Euclidean norm of `weightedVecLM w z` for nonnegative weights `w`. -/
theorem norm_sq_weightedVecLM {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i) (z : Fin n → ℂ) :
    ‖weightedVecLM w z‖ ^ 2 = ∑ i : Fin n, w i * ‖z i‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [weightedVecLM_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (hw i)]

/-- Weighted sample evaluation map `g ↦ (i ↦ √(w i) • g (x i))` from `V` into
`EuclideanSpace ℂ (Fin n)`. -/
noncomputable def weightedSampleEvalLM (V : Submodule ℂ (D → ℂ)) (x : Fin n → D)
    (w : Fin n → ℝ) : V →ₗ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun g := weightedVecLM w fun i ↦ (g : D → ℂ) (x i)
  map_add' g₁ g₂ := by ext i; simp [mul_add]
  map_smul' c g := by ext i; simp [mul_left_comm]

/-- Injectivity of `weightedSampleEvalLM` under positive weights and sample injectivity on `V`. -/
theorem weightedSampleEvalLM_injective {V : Submodule ℂ (D → ℂ)} {x : Fin n → D}
    {w : Fin n → ℝ} (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) :
    Function.Injective (weightedSampleEvalLM V x w) := by
  rw [injective_iff_map_eq_zero]; intro g hg
  suffices h0 : (g : D → ℂ) = 0 from Subtype.ext h0
  refine hinj (g : D → ℂ) g.2 fun i ↦ ?_
  have hi : weightedSampleEvalLM V x w g i = 0 := by rw [hg]; rfl
  rw [weightedSampleEvalLM, LinearMap.coe_mk, AddHom.coe_mk, weightedVecLM_apply,
    mul_eq_zero] at hi
  exact hi.resolve_left fun hsqrt ↦
    (Real.sqrt_pos.mpr (hw i)).ne' (Complex.ofReal_eq_zero.mp hsqrt)

/-- Linear weighted least squares map `(Fin n → ℂ) →ₗ[ℂ] (D → ℂ)` constructed by orthogonally
projecting `i ↦ √(w i) • y i` in `EuclideanSpace ℂ (Fin n)` onto the image of `V` and lifting
back along the sample-evaluation equivalence when `V` is finite-dimensional, weights are strictly
positive, and sample evaluation is injective on `V` (returning `0` outside that regime). -/
noncomputable def weightedLeastSquaresLM (V : Submodule ℂ (D → ℂ)) (x : Fin n → D)
    (w : Fin n → ℝ) : (Fin n → ℂ) →ₗ[ℂ] (D → ℂ) := by
  classical
  exact if h : FiniteDimensional ℂ V ∧ (∀ i, 0 < w i) ∧ (∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) then
    have : FiniteDimensional ℂ V := h.1
    let S := weightedSampleEvalLM V x w
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.range S
    have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
    let e : V ≃ₗ[ℂ] W := LinearEquiv.ofInjective S (weightedSampleEvalLM_injective h.2.1 h.2.2)
    V.subtype.comp (e.symm.toLinearMap.comp (W.orthogonalProjectionOnto.toLinearMap.comp
      (weightedVecLM w)))
  else 0

/-- Weighted least squares approximant in `V` to data `y` at sample points `x` with weights `w`,
defined via orthogonal projection in `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def weightedLeastSquares (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → ℂ) : D → ℂ :=
  weightedLeastSquaresLM V x w y

/-- Unfolding lemma for `weightedLeastSquares`. -/
theorem weightedLeastSquares_def (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → ℂ) : weightedLeastSquares V x w y = weightedLeastSquaresLM V x w y := rfl

/-- Additivity of `weightedLeastSquares` in the measurement vector `y`. -/
@[simp]
theorem weightedLeastSquares_add (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y₁ y₂ : Fin n → ℂ) :
    weightedLeastSquares V x w (y₁ + y₂) =
      weightedLeastSquares V x w y₁ + weightedLeastSquares V x w y₂ :=
  (weightedLeastSquaresLM V x w).map_add y₁ y₂

/-- Subtraction linearity of `weightedLeastSquares` in the measurement vector `y`. -/
@[simp]
theorem weightedLeastSquares_sub (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y₁ y₂ : Fin n → ℂ) :
    weightedLeastSquares V x w (y₁ - y₂) =
      weightedLeastSquares V x w y₁ - weightedLeastSquares V x w y₂ :=
  (weightedLeastSquaresLM V x w).map_sub y₁ y₂

/-- Scalar homogeneity of `weightedLeastSquares` in the measurement vector `y`. -/
@[simp]
theorem weightedLeastSquares_smul (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (c : ℂ) (y : Fin n → ℂ) :
    weightedLeastSquares V x w (c • y) = c • weightedLeastSquares V x w y :=
  (weightedLeastSquaresLM V x w).map_smul c y

/-- Zero measurements map to `0` under `weightedLeastSquares`. -/
@[simp]
theorem weightedLeastSquares_zero (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ) :
    weightedLeastSquares V x w 0 = 0 :=
  (weightedLeastSquaresLM V x w).map_zero

/-- `weightedLeastSquares V x w y` always belongs to `V`. -/
theorem weightedLeastSquares_mem (V : Submodule ℂ (D → ℂ)) (x : Fin n → D) (w : Fin n → ℝ)
    (y : Fin n → ℂ) : weightedLeastSquares V x w y ∈ V := by
  classical
  rw [weightedLeastSquares_def, weightedLeastSquaresLM]
  split_ifs
  · exact Submodule.coe_mem _
  · exact V.zero_mem

/-- Linear sampling basis expansion of `weightedLeastSquares`: there exist functions
`φ : Fin n → D → ℂ` in `V` such that `weightedLeastSquares V x w y = ∑ i, y i • φ i` for all `y`. -/
theorem exists_basis_weightedLeastSquares (V : Submodule ℂ (D → ℂ)) (x : Fin n → D)
    (w : Fin n → ℝ) :
    ∃ φ : Fin n → D → ℂ, (∀ i, φ i ∈ V) ∧
      ∀ y : Fin n → ℂ, weightedLeastSquares V x w y = ∑ i : Fin n, y i • φ i := by
  classical
  refine ⟨fun i ↦ weightedLeastSquares V x w (Pi.single i 1),
    fun i ↦ weightedLeastSquares_mem V x w _, fun y ↦ ?_⟩
  have hy : y = ∑ i : Fin n, y i • Pi.single i (1 : ℂ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [weightedLeastSquares_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (weightedLeastSquaresLM V x w).map_smul (y i) _

section WellPosedWLS

variable {V : Submodule ℂ (D → ℂ)} {x : Fin n → D} {w : Fin n → ℝ}

private theorem weightedSampleEval_weightedLeastSquares [hfd : FiniteDimensional ℂ V]
    (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) (y : Fin n → ℂ) :
    weightedVecLM w (fun i ↦ weightedLeastSquares V x w y (x i)) =
      (LinearMap.range (weightedSampleEvalLM V x w)).starProjection (weightedVecLM w y) := by
  classical
  have hcond : FiniteDimensional ℂ V ∧ (∀ i, 0 < w i) ∧ (∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) :=
    ⟨hfd, hw, hinj⟩
  set S := weightedSampleEvalLM V x w
  set W := LinearMap.range S
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  set e : V ≃ₗ[ℂ] W := LinearEquiv.ofInjective S (weightedSampleEvalLM_injective hw hinj)
  set p : W := W.orthogonalProjectionOnto (weightedVecLM w y)
  have hLM : weightedLeastSquares V x w y = (e.symm p : D → ℂ) := by
    rw [weightedLeastSquares_def, weightedLeastSquaresLM]
    split_ifs
    rfl
  rw [hLM]
  change S (e.symm p) = (p : EuclideanSpace ℂ (Fin n))
  have hp := congrArg Subtype.val (e.apply_symm_apply p)
  exact hp

/-- Existence: under positive weights and sample injectivity on finite-dimensional `V`,
`weightedLeastSquares V x w y` is a weighted least squares minimizer. -/
theorem isWeightedLeastSquares_weightedLeastSquares [FiniteDimensional ℂ V]
    (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) (y : Fin n → ℂ) :
    IsWeightedLeastSquares V x w y (weightedLeastSquares V x w y) := by
  refine ⟨weightedLeastSquares_mem V x w y, fun g hg ↦ ?_⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  set S := weightedSampleEvalLM V x w
  set W := LinearMap.range S
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  set u := weightedVecLM w y
  have hproj := weightedSampleEval_weightedLeastSquares hw hinj y
  have hgW : weightedVecLM w (fun i ↦ g (x i)) ∈ W := ⟨⟨g, hg⟩, rfl⟩
  have h1 : ∑ i : Fin n, w i * ‖y i - weightedLeastSquares V x w y (x i)‖ ^ 2 =
      ‖u - W.starProjection u‖ ^ 2 := by
    rw [← norm_sq_weightedVecLM hw0, ← hproj]; congr 2; ext i; simp [u, mul_sub]
  have h2 : ∑ i : Fin n, w i * ‖y i - g (x i)‖ ^ 2 =
      ‖u - weightedVecLM w (fun i ↦ g (x i))‖ ^ 2 := by
    rw [← norm_sq_weightedVecLM hw0]; congr 2; ext i; simp [u, mul_sub]
  rw [h1, h2]
  have horth : ⟪u - W.starProjection u, W.starProjection u - weightedVecLM w (fun i ↦ g (x i))⟫_ℂ =
      0 :=
    W.starProjection_inner_eq_zero u _ (W.sub_mem (W.starProjection_apply_mem u) hgW)
  have hsplit : u - weightedVecLM w (fun i ↦ g (x i)) =
      (u - W.starProjection u) + (W.starProjection u - weightedVecLM w (fun i ↦ g (x i))) := by
    abel
  rw [hsplit, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  nlinarith [norm_nonneg (W.starProjection u - weightedVecLM w (fun i ↦ g (x i)))]

/-- Strict uniqueness characterization: under positive weights and sample injectivity on
finite-dimensional `V`, `fTilde` solves weighted least squares if and only if
`fTilde = weightedLeastSquares V x w y`. -/
theorem isWeightedLeastSquares_iff_eq [FiniteDimensional ℂ V]
    (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0)
    (y : Fin n → ℂ) (fTilde : D → ℂ) :
    IsWeightedLeastSquares V x w y fTilde ↔ fTilde = weightedLeastSquares V x w y := by
  refine ⟨fun ⟨hfV, hmin⟩ ↦ ?_, fun h ↦ h ▸ isWeightedLeastSquares_weightedLeastSquares hw hinj y⟩
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  set S := weightedSampleEvalLM V x w
  set W := LinearMap.range S
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  set u := weightedVecLM w y
  set v := weightedVecLM w (fun i ↦ fTilde (x i))
  have hvW : v ∈ W := ⟨⟨fTilde, hfV⟩, rfl⟩
  have hproj := weightedSampleEval_weightedLeastSquares hw hinj y
  have hle : ‖u - v‖ ^ 2 ≤ ‖u - W.starProjection u‖ ^ 2 := by
    have h1 : ‖u - v‖ ^ 2 = ∑ i : Fin n, w i * ‖y i - fTilde (x i)‖ ^ 2 := by
      rw [← norm_sq_weightedVecLM hw0]; congr 2; ext i; simp [u, v, mul_sub]
    have h2 : ‖u - W.starProjection u‖ ^ 2 =
        ∑ i : Fin n, w i * ‖y i - weightedLeastSquares V x w y (x i)‖ ^ 2 := by
      rw [← norm_sq_weightedVecLM hw0, ← hproj]; congr 2; ext i; simp [u, mul_sub]
    rw [h1, h2]; exact hmin _ (weightedLeastSquares_mem V x w y)
  have horth : ⟪u - W.starProjection u, W.starProjection u - v⟫_ℂ = 0 :=
    W.starProjection_inner_eq_zero u _ (W.sub_mem (W.starProjection_apply_mem u) hvW)
  have hpyth : ‖u - v‖ ^ 2 = ‖u - W.starProjection u‖ ^ 2 + ‖W.starProjection u - v‖ ^ 2 := by
    have hsplit : u - v = (u - W.starProjection u) + (W.starProjection u - v) := by abel
    rw [hsplit, sq, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
  have hdiff0 : ‖W.starProjection u - v‖ ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
  have hveq : v = W.starProjection u :=
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))).symm
  have hdiffV : fTilde - weightedLeastSquares V x w y ∈ V :=
    V.sub_mem hfV (weightedLeastSquares_mem V x w y)
  refine sub_eq_zero.mp (hinj _ hdiffV fun i ↦ ?_)
  have hi : v i = (W.starProjection u) i := congrArg (fun z ↦ z i) hveq
  rw [← hproj] at hi; simp only [v, weightedVecLM_apply] at hi
  have hsub : ((√(w i) : ℝ) : ℂ) * (fTilde (x i) - weightedLeastSquares V x w y (x i)) = 0 := by
    linear_combination hi
  simpa [Pi.sub_apply] using (mul_eq_zero.mp hsub).resolve_left fun hsqrt ↦
    (Real.sqrt_pos.mpr (hw i)).ne' (Complex.ofReal_eq_zero.mp hsqrt)

/-- Existence and uniqueness of the weighted least squares approximant. -/
theorem existsUnique_isWeightedLeastSquares [FiniteDimensional ℂ V]
    (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) (y : Fin n → ℂ) :
    ∃! fTilde : D → ℂ, IsWeightedLeastSquares V x w y fTilde :=
  ⟨weightedLeastSquares V x w y, isWeightedLeastSquares_weightedLeastSquares hw hinj y,
    fun fTilde hf ↦ (isWeightedLeastSquares_iff_eq hw hinj y fTilde).mp hf⟩

/-- Projection / idempotence property on `V`: exact samples `i ↦ g (x i)` of `g ∈ V` recover `g`. -/
theorem weightedLeastSquares_eval_self [FiniteDimensional ℂ V]
    (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0)
    {g : D → ℂ} (hg : g ∈ V) :
    weightedLeastSquares V x w (fun i ↦ g (x i)) = g := by
  symm; rw [← isWeightedLeastSquares_iff_eq hw hinj]
  refine ⟨hg, fun _ _ ↦ ?_⟩
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i).le (sq_nonneg _)

/-- Weighted empirical norm contraction of `weightedLeastSquares`:
`∑ i, w i * ‖weightedLeastSquares V x w y (x i)‖ ^ 2 ≤ ∑ i, w i * ‖y i‖ ^ 2`. -/
theorem sum_weighted_sq_weightedLeastSquares_le [FiniteDimensional ℂ V]
    (hw : ∀ i, 0 < w i) (hinj : ∀ g ∈ V, (∀ i, g (x i) = 0) → g = 0) (y : Fin n → ℂ) :
    ∑ i : Fin n, w i * ‖weightedLeastSquares V x w y (x i)‖ ^ 2 ≤
      ∑ i : Fin n, w i * ‖y i‖ ^ 2 := by
  have hw0 : ∀ i, 0 ≤ w i := fun i ↦ (hw i).le
  set S := weightedSampleEvalLM V x w
  set W := LinearMap.range S
  have : CompleteSpace W := FiniteDimensional.completeSpace ℂ W
  rw [← norm_sq_weightedVecLM hw0, ← norm_sq_weightedVecLM hw0,
    weightedSampleEval_weightedLeastSquares hw hinj y]
  exact pow_le_pow_left₀ (norm_nonneg _) (W.norm_starProjection_apply_le _) 2

end WellPosedWLS

end WeightedLeastSquares

/-! ### Linear sampling numbers, uniform norm, and $L_p$ interpolation -/

section SamplingAndLp

/-- The linear `L_2` sampling number `g_n^{lin}(B_H, L_2(D, μ))` of the unit ball of a trace-class
embedded RKHS `H`, measuring the minimal worst-case `L_2` error among `n`-sample linear recovery
algorithms. -/
noncomputable def linearSamplingNumberL2 {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H] (n : ℕ) : ℝ :=
  sInf {err : ℝ | ∃ (x : Fin n → D) (φ : Fin n → Lp ℂ 2 μ),
    err = sSup ((fun f : H ↦ ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖) ''
      Metric.closedBall 0 1)}

/-- Unfolding lemma for `linearSamplingNumberL2`. -/
theorem linearSamplingNumberL2_def {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H] (n : ℕ) :
    linearSamplingNumberL2 μ H n =
      sInf {err : ℝ | ∃ (x : Fin n → D) (φ : Fin n → Lp ℂ 2 μ),
        err = sSup ((fun f : H ↦ ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖) ''
          Metric.closedBall 0 1)} := rfl

/-- For every choice of sample points `x` and reconstruction functions `φ`, the worst-case error set
on the unit ball `Metric.closedBall 0 1` of `H` is bounded above. -/
theorem bddAbove_linearSamplingError {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H] {n : ℕ}
    (x : Fin n → D) (φ : Fin n → Lp ℂ 2 μ) :
    BddAbove ((fun f : H ↦ ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖) ''
      Metric.closedBall 0 1) := by
  refine ⟨‖rkhsEmbeddingCLM μ H‖ + ∑ i : Fin n, ‖RKHS.kerFun H (x i) 1‖ * ‖φ i‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hf
  calc ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖
    _ ≤ ‖rkhsEmbeddingCLM μ H f‖ + ‖∑ i : Fin n, f (x i) • φ i‖ := norm_sub_le _ _
    _ ≤ ‖rkhsEmbeddingCLM μ H‖ * ‖f‖ + ∑ i : Fin n, ‖f (x i) • φ i‖ :=
        add_le_add ((rkhsEmbeddingCLM μ H).le_opNorm f) (norm_sum_le _ _)
    _ ≤ ‖rkhsEmbeddingCLM μ H‖ * 1 + ∑ i : Fin n, (1 * ‖RKHS.kerFun H (x i) 1‖) * ‖φ i‖ := by
        gcongr with i
        rw [norm_smul]; gcongr
        exact (norm_apply_le_norm_mul_norm_kerFun_one f (x i)).trans (by gcongr)
    _ = ‖rkhsEmbeddingCLM μ H‖ + ∑ i : Fin n, ‖RKHS.kerFun H (x i) 1‖ * ‖φ i‖ := by simp

/-- Upper-bound introduction rule for `linearSamplingNumberL2`: if sample points `x` and
reconstruction functions `φ` achieve `‖rkhsEmbeddingCLM μ H f - ∑ i, f (x i) • φ i‖ ≤ B` for every
`f` with `‖f‖ ≤ 1`, then `linearSamplingNumberL2 μ H n ≤ B`. -/
theorem linearSamplingNumberL2_le_of_exists {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H] {n : ℕ} {B : ℝ}
    (x : Fin n → D) (φ : Fin n → Lp ℂ 2 μ)
    (hB : ∀ f : H, ‖f‖ ≤ 1 → ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖ ≤ B) :
    linearSamplingNumberL2 μ H n ≤ B := by
  have h0 : (0 : H) ∈ Metric.closedBall (0 : H) 1 := by simp
  have hne_img : ((fun f : H ↦ ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x i) • φ i‖) ''
      Metric.closedBall 0 1).Nonempty := ⟨_, ⟨0, h0, rfl⟩⟩
  have hbdd_below : BddBelow {err : ℝ | ∃ (x' : Fin n → D) (φ' : Fin n → Lp ℂ 2 μ),
      err = sSup ((fun f : H ↦ ‖rkhsEmbeddingCLM μ H f - ∑ i : Fin n, f (x' i) • φ' i‖) ''
        Metric.closedBall 0 1)} := by
    refine ⟨0, ?_⟩; rintro err ⟨x', φ', rfl⟩
    exact (norm_nonneg _).trans (le_csSup (bddAbove_linearSamplingError μ H x' φ') ⟨0, h0, rfl⟩)
  refine (csInf_le hbdd_below ⟨x, φ, rfl⟩).trans (csSup_le hne_img ?_)
  rintro _ ⟨f, hf, rfl⟩
  exact hB f (by simpa [Metric.mem_closedBall, dist_zero_right] using hf)

/-- Nonnegativity of `linearSamplingNumberL2` when `D` is nonempty. -/
theorem linearSamplingNumberL2_nonneg {D : Type*} [MeasurableSpace D] [Nonempty D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H] (n : ℕ) :
    0 ≤ linearSamplingNumberL2 μ H n := by
  have h0 : (0 : H) ∈ Metric.closedBall (0 : H) 1 := by simp
  refine le_csInf ⟨_, ⟨fun _ ↦ Classical.arbitrary D, 0, rfl⟩⟩ ?_
  rintro err ⟨x, φ, rfl⟩
  exact (norm_nonneg _).trans (le_csSup (bddAbove_linearSamplingError μ H x φ) ⟨0, h0, rfl⟩)

/-- Nonnegativity of `linearSamplingNumberL2` at `n = 0` (without requiring `[Nonempty D]`). -/
theorem linearSamplingNumberL2_zero_nonneg {D : Type*} [MeasurableSpace D] (μ : Measure D)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H D ℂ] [IsTraceClassEmbeddedRKHS μ H] :
    0 ≤ linearSamplingNumberL2 μ H 0 := by
  have h0 : (0 : H) ∈ Metric.closedBall (0 : H) 1 := by simp
  refine le_csInf ⟨_, ⟨Fin.elim0, 0, rfl⟩⟩ ?_
  rintro err ⟨x, φ, rfl⟩
  exact (norm_nonneg _).trans (le_csSup (bddAbove_linearSamplingError μ H x φ) ⟨0, h0, rfl⟩)

/-! ### Pointwise supremum norm on $B(D)$ and unified $L_p$ / uniform norm -/

/-- The pointwise supremum norm `‖f‖_∞ = ⨆ x : D, ‖f x‖` for bounded functions `f ∈ B(D)`. -/
noncomputable def supNorm {D : Type*} (f : D → ℂ) : ℝ := ⨆ x : D, ‖f x‖

/-- Unfolding lemma for `supNorm`. -/
theorem supNorm_def {D : Type*} (f : D → ℂ) : supNorm f = ⨆ x : D, ‖f x‖ := rfl

/-- `supNorm 0 = 0`. -/
@[simp, grind =]
theorem supNorm_zero {D : Type*} : supNorm (0 : D → ℂ) = 0 := by simp [supNorm_def]

/-- Nonnegativity of `supNorm f` on a nonempty domain `D` when `Memℓp f ∞`. -/
theorem supNorm_nonneg {D : Type*} [Nonempty D] {f : D → ℂ} (hf : Memℓp f ∞) : 0 ≤ supNorm f :=
  (norm_nonneg (f (Classical.arbitrary D))).trans (le_ciSup (memℓp_infty_iff.mp hf) _)

/-- Pointwise evaluation bound `‖f x‖ ≤ supNorm f` for `f` with `Memℓp f ∞`. -/
theorem norm_apply_le_supNorm {D : Type*} {f : D → ℂ} (hf : Memℓp f ∞) (x : D) :
    ‖f x‖ ≤ supNorm f :=
  le_ciSup (memℓp_infty_iff.mp hf) x

/-- Least-upper-bound characterization of `supNorm f` on a nonempty domain `D`: if `‖f x‖ ≤ C`
for all `x`, then `supNorm f ≤ C`. -/
theorem supNorm_le_iff {D : Type*} [Nonempty D] {f : D → ℂ} (hf : Memℓp f ∞) {C : ℝ} :
    supNorm f ≤ C ↔ ∀ x : D, ‖f x‖ ≤ C :=
  ciSup_le_iff (memℓp_infty_iff.mp hf)

/-- Scalar homogeneity of `supNorm`: `supNorm (c • f) = ‖c‖ * supNorm f` when `Memℓp f ∞`. -/
@[simp, grind =]
theorem supNorm_smul {D : Type*} [Nonempty D] (c : ℂ) {f : D → ℂ} (hf : Memℓp f ∞) :
    supNorm (c • f) = ‖c‖ * supNorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm ((supNorm_le_iff (hf.const_smul c)).mpr fun x ↦ ?_) ?_
    · rw [Pi.smul_apply, norm_smul]; gcongr; exact norm_apply_le_supNorm hf x
    · refine (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp ((supNorm_le_iff hf).mpr fun x ↦ ?_)
      have hx := norm_apply_le_supNorm (hf.const_smul c) x
      rw [Pi.smul_apply, norm_smul] at hx
      exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mpr hx

/-- Negation invariance of `supNorm`. -/
@[simp, grind =]
theorem supNorm_neg {D : Type*} (f : D → ℂ) : supNorm (-f) = supNorm f := by simp [supNorm_def]

/-- Triangle inequality for `supNorm` on `B(D)`. -/
theorem supNorm_add_le {D : Type*} [Nonempty D] {f g : D → ℂ}
    (hf : Memℓp f ∞) (hg : Memℓp g ∞) : supNorm (f + g) ≤ supNorm f + supNorm g :=
  (supNorm_le_iff (hf.add hg)).mpr fun x ↦ (norm_add_le (f x) (g x)).trans
    (add_le_add (norm_apply_le_supNorm hf x) (norm_apply_le_supNorm hg x))

/-- Subtraction triangle inequality for `supNorm` on `B(D)`. -/
theorem supNorm_sub_le {D : Type*} [Nonempty D] {f g : D → ℂ}
    (hf : Memℓp f ∞) (hg : Memℓp g ∞) : supNorm (f - g) ≤ supNorm f + supNorm g := by
  simpa [sub_eq_add_neg] using supNorm_add_le hf hg.neg

/-- Unified norm matching the paper's convention for `2 ≤ p ≤ ∞`: equals the pointwise uniform norm
`supNorm f` on `B(D)` when `p = ∞`, and `MeasureTheory.lpNorm f p μ` when `p < ∞`. -/
noncomputable def mixedLpNorm {D : Type*} [MeasurableSpace D] (μ : Measure D) (p : ℝ≥0∞)
    (f : D → ℂ) : ℝ :=
  if p = ∞ then supNorm f else lpNorm f p μ

/-- Unfolding lemma for `mixedLpNorm`. -/
theorem mixedLpNorm_def {D : Type*} [MeasurableSpace D] (μ : Measure D) (p : ℝ≥0∞) (f : D → ℂ) :
    mixedLpNorm μ p f = if p = ∞ then supNorm f else lpNorm f p μ := rfl

/-- At `p = ∞`, `mixedLpNorm μ ∞ f` is `supNorm f`. -/
@[simp, grind =]
theorem mixedLpNorm_top {D : Type*} [MeasurableSpace D] (μ : Measure D) (f : D → ℂ) :
    mixedLpNorm μ ∞ f = supNorm f := rfl

/-- For `p ≠ ∞`, `mixedLpNorm μ p f` is `lpNorm f p μ`. -/
@[simp, grind =]
theorem mixedLpNorm_of_ne_top {D : Type*} [MeasurableSpace D] (μ : Measure D) {p : ℝ≥0∞}
    (hp : p ≠ ∞) (f : D → ℂ) : mixedLpNorm μ p f = lpNorm f p μ :=
  ite_eq_right_iff.mpr fun h ↦ absurd h hp

/-- At `p = 2`, `mixedLpNorm μ 2 f` is `lpNorm f 2 μ`. -/
@[grind =]
theorem mixedLpNorm_two {D : Type*} [MeasurableSpace D] (μ : Measure D) (f : D → ℂ) :
    mixedLpNorm μ 2 f = lpNorm f 2 μ :=
  mixedLpNorm_of_ne_top μ ENNReal.ofNat_ne_top f

/-- Essential-supremum vs pointwise-supremum bound: `lpNorm f ∞ μ ≤ supNorm f` for bounded `f` on
a nonempty domain. -/
theorem lpNorm_top_le_supNorm {D : Type*} [MeasurableSpace D] [Nonempty D] (μ : Measure D)
    {f : D → ℂ} (hf : Memℓp f ∞) : lpNorm f ∞ μ ≤ supNorm f := by
  by_cases hmeas : AEStronglyMeasurable f μ
  · have he : eLpNorm f ∞ μ ≤ ENNReal.ofReal (supNorm f) := by
      rw [eLpNorm_exponent_top hmeas, eLpNormEssSup]
      refine essSup_le_of_ae_le _ (.of_forall fun x ↦ ?_)
      dsimp only; rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_apply_le_supNorm hf x)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq
      (ENNReal.toReal_ofReal (supNorm_nonneg hf))
  · rw [lpNorm_of_not_aestronglyMeasurable hmeas]; exact supNorm_nonneg hf

/-- For every `p : ℝ≥0∞`, the measure-theoretic `lpNorm f p μ` is bounded above by
`mixedLpNorm μ p f` whenever `[Nonempty D]` and `Memℓp f ∞`. -/
theorem lpNorm_le_mixedLpNorm {D : Type*} [MeasurableSpace D] [Nonempty D] (μ : Measure D)
    (p : ℝ≥0∞) {f : D → ℂ} (hf : Memℓp f ∞) : lpNorm f p μ ≤ mixedLpNorm μ p f := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa using lpNorm_top_le_supNorm μ hf
  · simp [hp]

/-- Every bounded `AEStronglyMeasurable` function belongs to `MemLp f ∞ μ`. -/
theorem memLp_top_of_memℓp_infty {D : Type*} [MeasurableSpace D] (μ : Measure D)
    {f : D → ℂ} (hmeas : AEStronglyMeasurable f μ) (hf : Memℓp f ∞) : MemLp f ∞ μ := by
  rw [memLp_iff, eLpNorm_exponent_top hmeas, eLpNormEssSup]
  refine (essSup_le_of_ae_le (ENNReal.ofReal (supNorm f)) (.of_forall fun x ↦ ?_)).trans_lt
    ENNReal.ofReal_lt_top
  dsimp only; rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_apply_le_supNorm hf x)

/-- On a probability space `(D, μ)`, `lpNorm f p μ ≤ supNorm f` for every `p : ℝ≥0∞` and bounded
`f` on a nonempty domain. -/
theorem lpNorm_le_supNorm {D : Type*} [MeasurableSpace D] [Nonempty D] (μ : Measure D)
    [IsProbabilityMeasure μ] (p : ℝ≥0∞) {f : D → ℂ} (hf : Memℓp f ∞) :
    lpNorm f p μ ≤ supNorm f := by
  by_cases hmeas : AEStronglyMeasurable f μ
  · have htop := memLp_top_of_memℓp_infty μ hmeas hf
    exact (ENNReal.toReal_mono htop.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le le_top)).trans
      (lpNorm_top_le_supNorm μ hf)
  · rw [lpNorm_of_not_aestronglyMeasurable hmeas]; exact supNorm_nonneg hf

/-- Probability-space $L_p$ interpolation between $L_2$ and $B(D)$: for `2 < p < ∞`, an
`AEStronglyMeasurable` bounded function `f` satisfies
`lpNorm f p μ ≤ (lpNorm f 2 μ) ^ (2 / p.toReal) * (supNorm f) ^ (1 - 2 / p.toReal)`. -/
theorem lpNorm_le_interpolation {D : Type*} [MeasurableSpace D] [Nonempty D] (μ : Measure D)
    [IsProbabilityMeasure μ] {p : ℝ≥0∞} (hp2 : 2 < p) (hptop : p ≠ ∞) {f : D → ℂ}
    (hmeas : AEStronglyMeasurable f μ) (hf : Memℓp f ∞) :
    lpNorm f p μ ≤ (lpNorm f 2 μ) ^ (2 / p.toReal) * (supNorm f) ^ (1 - 2 / p.toReal) := by
  have hp0 : p ≠ 0 := (zero_lt_two.trans hp2).ne'
  have hp_real : 2 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.ofNat_ne_top hptop).mpr hp2
  have hp_pos : 0 < p.toReal := by linarith
  have hmem_top : MemLp f ∞ μ := memLp_top_of_memℓp_infty μ hmeas hf
  have hmem_p : MemLp f p μ := hmem_top.mono_exponent le_top
  have hmem_2 : MemLp f 2 μ := hmem_top.mono_exponent le_top
  have hsup0 : 0 ≤ supNorm f := supNorm_nonneg hf
  rcases eq_or_lt_of_le hsup0 with hsup_eq | _
  · have hfeq : f = 0 := funext fun x ↦ norm_eq_zero.mp <|
      le_antisymm ((norm_apply_le_supNorm hf x).trans_eq hsup_eq.symm) (norm_nonneg _)
    subst hfeq
    have hexp : 1 - 2 / p.toReal ≠ 0 := by linarith [(div_lt_one hp_pos).mpr hp_real]
    simp [Real.zero_rpow hexp]
  · have hptwise (x : D) : ‖f x‖ ^ p.toReal ≤ ‖f x‖ ^ 2 * (supNorm f) ^ (p.toReal - 2) := by
      rcases eq_or_lt_of_le (norm_nonneg (f x)) with hfx0 | hfx_pos
      · rw [← hfx0, Real.zero_rpow hp_pos.ne', sq, zero_mul, zero_mul]
      · have hsplit : p.toReal = 2 + (p.toReal - 2) := by ring
        conv_lhs => rw [hsplit, Real.rpow_add hfx_pos, Real.rpow_two]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) (norm_apply_le_supNorm hf x) (by linarith))
          (sq_nonneg _)
    have hint_p : Integrable (fun x ↦ ‖f x‖ ^ p.toReal) μ :=
      memLp_one_iff_integrable.mp (hmem_p.norm_rpow hp0 hptop)
    have hint_2 : Integrable (fun x ↦ ‖f x‖ ^ 2) μ := hmem_2.integrable_norm_pow two_ne_zero
    have hint_le : ∫ x, ‖f x‖ ^ p.toReal ∂μ ≤
        (∫ x, ‖f x‖ ^ 2 ∂μ) * (supNorm f) ^ (p.toReal - 2) :=
      (integral_mono hint_p (hint_2.mul_const _) hptwise).trans_eq (integral_mul_const _ _)
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hmeas,
      lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    have hI2_nn : 0 ≤ ∫ x, ‖f x‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hIp_nn : 0 ≤ ∫ x, ‖f x‖ ^ p.toReal ∂μ :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
    calc (∫ x, ‖f x‖ ^ p.toReal ∂μ) ^ p.toReal⁻¹
      _ ≤ ((∫ x, ‖f x‖ ^ 2 ∂μ) * (supNorm f) ^ (p.toReal - 2)) ^ p.toReal⁻¹ :=
          Real.rpow_le_rpow hIp_nn hint_le (inv_nonneg.mpr hp_pos.le)
      _ = (∫ x, ‖f x‖ ^ 2 ∂μ) ^ p.toReal⁻¹ * ((supNorm f) ^ (p.toReal - 2)) ^ p.toReal⁻¹ :=
          Real.mul_rpow hI2_nn (Real.rpow_nonneg hsup0 _)
      _ = ((∫ x, ‖f x‖ ^ 2 ∂μ) ^ (2⁻¹ : ℝ)) ^ (2 / p.toReal) *
            (supNorm f) ^ (1 - 2 / p.toReal) := by
          rw [← Real.rpow_mul hI2_nn, ← Real.rpow_mul hsup0]
          congr 2
          · ring
          · field_simp

end SamplingAndLp

/-! ### Canonical finite-domain benchmark instance -/

section BenchmarkInstance

/-- Canonical RKHS structure on `EuclideanSpace ℂ (Fin m)` viewed as functions `Fin m → ℂ` via
`EuclideanSpace.equiv (Fin m) ℂ`. -/
noncomputable local instance instRKHSEuclideanSpace (m : ℕ) :
    RKHS ℂ (EuclideanSpace ℂ (Fin m)) (Fin m) ℂ where
  coeCLM := (EuclideanSpace.equiv (Fin m) ℂ).toContinuousLinearMap
  coeCLM_injective := (EuclideanSpace.equiv (Fin m) ℂ).injective

/-- Canonical trace-class embedded RKHS instance on `EuclideanSpace ℂ (Fin (m + 1))` over the
uniform probability measure `(m + 1 : ℝ≥0∞)⁻¹ • Measure.count`. -/
local instance instIsTraceClassEmbeddedRKHSEuclideanSpace (m : ℕ)
    [MeasurableSpace (Fin (m + 1))] [MeasurableSingletonClass (Fin (m + 1))] :
    IsTraceClassEmbeddedRKHS (((m + 1 : ℝ≥0∞)⁻¹) • Measure.count)
      (EuclideanSpace ℂ (Fin (m + 1))) := by
  set μ : Measure (Fin (m + 1)) := ((m + 1 : ℝ≥0∞)⁻¹) • Measure.count
  have hc_ne : ((m + 1 : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (by simp)
  have hc_top : ((m + 1 : ℝ≥0∞)⁻¹) ≠ ∞ := ENNReal.inv_ne_top.mpr (by positivity)
  have : IsFiniteMeasure μ := by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ENat.toENNReal_coe, Fintype.card_fin]
    exact ENNReal.mul_lt_top hc_top.lt_top (by simp)
  refine IsTraceClassEmbeddedRKHS.of_integrable μ (EuclideanSpace ℂ (Fin (m + 1)))
    (fun _ ↦ MemLp.of_discrete) (fun f hf h0 ↦ ?_) Integrable.of_finite
  refine hf ?_
  have hae : (⇑f : Fin (m + 1) → ℂ) =ᵐ[μ] 0 := (eLpNorm_eq_zero_iff two_ne_zero).mp h0
  rw [Filter.EventuallyEq, ae_iff, smul_apply, smul_eq_mul, mul_eq_zero,
    or_iff_right hc_ne, Measure.count_eq_zero_iff, Set.eq_empty_iff_forall_notMem] at hae
  ext i
  by_contra hfi
  exact hae i hfi

/-- Non-vacuous benchmark verification: `EuclideanSpace ℂ (Fin (m + 1))` over the uniform
probability measure `(m + 1 : ℝ≥0∞)⁻¹ • Measure.count` on `Fin (m + 1)` has strictly positive
maximal eigenvalue and effective dimension at least `1`. -/
theorem rkhsEffectiveDim_euclideanSpace_uniform (m : ℕ)
    [MeasurableSpace (Fin (m + 1))] [MeasurableSingletonClass (Fin (m + 1))] :
    let μ : Measure (Fin (m + 1)) := ((m + 1 : ℝ≥0∞)⁻¹) • Measure.count
    0 < rkhsMaxEigenvalue μ (EuclideanSpace ℂ (Fin (m + 1))) ∧
      1 ≤ rkhsEffectiveDim μ (EuclideanSpace ℂ (Fin (m + 1))) :=
  ⟨rkhsMaxEigenvalue_pos _ _, one_le_rkhsEffectiveDim _ _⟩

end BenchmarkInstance

end Papers.arxiv_2602_18719
