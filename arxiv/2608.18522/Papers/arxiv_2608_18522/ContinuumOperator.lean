module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafid Umayer Murshed, Shahab Hamidi-Rad,
   Elahe Soltanaghai, Akshay Malhotra, "GCNO: Gramian Chebyshev Neural Operator for
   Physics-Based Compression of Wireless Channels", arXiv:2608.18522 (v1),
   https://arxiv.org/abs/2608.18522v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.IntegralOperator.HilbertSchmidtAdjoint
public import PaperLib.NumericalAnalysis.Quadrature.CubeMidpoint
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Operator.Banach

/-!
# Continuum `L²` Gramian Integral Operators and Chebyshev Operator Contraction

Constructs the multi-channel `L²` feature-field energy `kernelEnergy`, the continuum receive and
transmit Gramian kernels `leftGramKernel` and `rightGramKernel`, and the associated positive
semidefinite Hilbert-Schmidt integral operators `channelLeftGramOp` and `channelRightGramOp`.
Establishes compactness, self-adjointness, diagonal trace-energy identities, quadratic-form bounds,
regularized trace-normalized and shifted continuum operators `traceNormKernelOpLeft`,
`traceNormKernelOpRight`, `shiftedKernelOpLeft`, and `shiftedKernelOpRight`, Chebyshev operator
polynomials `clmChebyshevEval` with uniform operator-norm contraction, and a concrete rank-one
`L²([0, 1]¹)` witness attaining exact unit Chebyshev operator norm across all degrees.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `kernelEnergy`, `leftGramKernel`, `rightGramKernel`, `channelLeftGramOp`, `channelRightGramOp`:
  multi-channel `L²` energy, continuum Gramian kernels and operators, Hilbert-Schmidt kernel
  representations via `MeasureTheory.hilleTamarkinTwoCLM`, compactness, self-adjointness, diagonal
  trace-energy integral identities, and quadratic-form bounds.
- `traceNormKernelOpLeft`, `traceNormKernelOpRight`, `shiftedKernelOpLeft`, `shiftedKernelOpRight`:
  regularized trace-normalized and `[-1, 1]`-shifted continuum Gramian operators, self-adjointness,
  quadratic enclosures, and operator-norm contraction bounds.
- `clmChebyshevEval`, `spectrum_subset_Icc_of_isSelfAdjoint_of_norm_le_one`,
  `norm_clmChebyshevEval_le_one`, `norm_clmChebyshevEval_shiftedKernelOpLeft_le_one`,
  `norm_clmChebyshevEval_shiftedKernelOpRight_le_one`: Chebyshev operator polynomials on Hilbert
  spaces, spectral enclosure in `[-1, 1]`, and degree-independent operator-norm contraction.
- `continuumWitnessKernel`, `continuumWitness_kernelEnergy_eq`,
  `continuumWitness_action_and_contraction`: concrete rank-one kernel on `[0, 1]¹ × [0, 1]¹` with
  energy `1 / 9` and orthogonal `+1` / `-1` eigenfunctions attaining exact unit Chebyshev norm.

## Source correspondence

Formalizes the continuum Gramian kernels, operators, and Chebyshev contractions of
`arXiv:2608.18522v1`:

- `Sections/Appendix_B.tex`
  (`\label{app:gcno_operator_characterization}`, lines 225–272): `kernelEnergy`, `leftGramKernel`,
  `rightGramKernel`, `channelLeftGramOp`, `channelRightGramOp`, `traceNormKernelOpLeft`,
  `traceNormKernelOpRight`, `shiftedKernelOpLeft`, `shiftedKernelOpRight`, `clmChebyshevEval`,
  `norm_clmChebyshevEval_shiftedKernelOpLeft_le_one`,
  `norm_clmChebyshevEval_shiftedKernelOpRight_le_one`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal InnerProductSpace ComplexConjugate unitInterval

namespace Papers.arxiv_2608_18522

open Function Filter Topology MeasureTheory Quadrature

/-! ### 1. Multi-Channel `L²` Energy and Continuum Gramian Integral Operators -/

section ContinuumGrams

variable {Ω₁ Ω₂ 𝕜 ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [RCLike 𝕜] [Fintype ι]

private theorem lintegral_enorm_sq_lt_top {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ < ∞ := by
  have h := hf.eLpNorm_lt_top
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, h2] at h
  simpa only [ENNReal.rpow_two] using
    (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 h

private theorem lintegral_enorm_sq_eq_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (u : Lp 𝕜 2 μ) :
    (∫⁻ x, ‖u x‖ₑ ^ 2 ∂μ).toReal = ‖u‖ ^ 2 := by
  rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (Lp.aestronglyMeasurable u)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [h2, ← ENNReal.toReal_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem integrable_prod_mul_of_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {F : α → β → 𝕜} {u : α → 𝕜} {v : β → 𝕜}
    (hF : MemLp (uncurry F) 2 (μ.prod ν)) (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) :
    Integrable (uncurry fun x y ↦ F x y * (u x * v y)) (μ.prod ν) := by
  have hm : AEStronglyMeasurable (uncurry fun x y ↦ F x y * (u x * v y)) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul
      (hu.aestronglyMeasurable.comp_fst.mul hv.aestronglyMeasurable.comp_snd)
  refine ⟨hm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  have h1 : (fun z : α × β ↦ ‖uncurry (fun x y ↦ F x y * (u x * v y)) z‖ₑ) =
      fun z ↦ ‖uncurry F z‖ₑ * (‖u z.1‖ₑ * ‖v z.2‖ₑ) := funext fun z ↦ by
    simp [uncurry, eNorm_mul]
  have huv_lt : ∫⁻ z : α × β, (‖u z.1‖ₑ * ‖v z.2‖ₑ) ^ (2 : ℝ) ∂(μ.prod ν) < ∞ := by
    have heq : (fun z : α × β ↦ (‖u z.1‖ₑ * ‖v z.2‖ₑ) ^ (2 : ℝ)) =
        fun z ↦ ‖u z.1‖ₑ ^ (2 : ℝ) * ‖v z.2‖ₑ ^ (2 : ℝ) :=
      funext fun z ↦ ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
    rw [heq, lintegral_prod_mul (hu.aestronglyMeasurable.eNorm.pow_const _)
      (hv.aestronglyMeasurable.eNorm.pow_const _)]
    exact ENNReal.mul_lt_top (by simpa only [ENNReal.rpow_two] using lintegral_enorm_sq_lt_top hu)
      (by simpa only [ENNReal.rpow_two] using lintegral_enorm_sq_lt_top hv)
  rw [h1]
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.prod ν) hpq hF.aestronglyMeasurable.eNorm
    (hu.aestronglyMeasurable.eNorm.comp_fst.mul hv.aestronglyMeasurable.eNorm.comp_snd)).trans_lt
    (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity)
        (by simpa only [ENNReal.rpow_two] using (lintegral_enorm_sq_lt_top hF).ne))
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) huv_lt.ne))

/-- Total multi-channel Hilbert-Schmidt `L²` energy
`E(K) = ∑ c, ‖K_c‖_{L²(μ₁ × μ₂)}²`. -/
def kernelEnergy (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) : ℝ :=
  ∑ c : ι, (∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ 2 ∂(μ₁.prod μ₂)).toReal

/-- Definitional expansion of `kernelEnergy`. -/
theorem kernelEnergy_def (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) :
    kernelEnergy μ₁ μ₂ K =
      ∑ c : ι, (∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ 2 ∂(μ₁.prod μ₂)).toReal := by
  rfl

/-- `kernelEnergy` is always nonnegative. -/
theorem kernelEnergy_nonneg (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) :
    0 ≤ kernelEnergy μ₁ μ₂ K :=
  Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- For square-integrable kernels, `kernelEnergy` equals the sum of Bochner `L²` integrals. -/
theorem kernelEnergy_eq_sum_integral {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {K : ι → Ω₁ → Ω₂ → 𝕜} (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    kernelEnergy μ₁ μ₂ K = ∑ c : ι, ∫ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ ^ 2 ∂(μ₁.prod μ₂) := by
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have heq : ∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ 2 ∂(μ₁.prod μ₂) =
      ENNReal.ofReal (∫ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ ^ 2 ∂(μ₁.prod μ₂)) := by
    rw [ofReal_integral_eq_lintegral_ofReal (hK c).norm.integrable_sq
      (.of_forall fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun z ↦ by rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]

/-- Iterated Bochner integral representation of `kernelEnergy` over `Ω₁` then `Ω₂`. -/
theorem kernelEnergy_eq_sum_integral_prod {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] {K : ι → Ω₁ → Ω₂ → 𝕜}
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    kernelEnergy μ₁ μ₂ K = ∑ c : ι, ∫ x : Ω₁, ∫ y : Ω₂, ‖K c x y‖ ^ 2 ∂μ₂ ∂μ₁ := by
  rw [kernelEnergy_eq_sum_integral hK]
  exact Finset.sum_congr rfl fun c _ ↦ integral_prod _ (hK c).norm.integrable_sq

/-- Swapped iterated Bochner integral representation of `kernelEnergy` over `Ω₂` then `Ω₁`. -/
theorem kernelEnergy_eq_sum_integral_prod_symm {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] {K : ι → Ω₁ → Ω₂ → 𝕜}
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    kernelEnergy μ₁ μ₂ K = ∑ c : ι, ∫ y : Ω₂, ∫ x : Ω₁, ‖K c x y‖ ^ 2 ∂μ₁ ∂μ₂ := by
  rw [kernelEnergy_eq_sum_integral hK]
  exact Finset.sum_congr rfl fun c _ ↦ integral_prod_symm _ (hK c).norm.integrable_sq

/-- Conjugate-transpose invariance of `kernelEnergy`. -/
theorem kernelEnergy_conj_swap {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜) :
    kernelEnergy μ₂ μ₁ (fun c y x ↦ star (K c x y)) = kernelEnergy μ₁ μ₂ K := by
  simp only [kernelEnergy_def]
  refine Finset.sum_congr rfl fun c _ ↦ congrArg ENNReal.toReal ?_
  have hsw := (Measure.measurePreserving_swap (μ := μ₂) (ν := μ₁)).lintegral_comp_emb
    MeasurableEquiv.prodComm.measurableEmbedding (fun z : Ω₁ × Ω₂ ↦ ‖uncurry (K c) z‖ₑ ^ 2)
  refine (lintegral_congr fun z ↦ ?_).trans hsw
  simp [uncurry, eNorm_eq_nnNorm]

/-- Left multi-channel Gramian integral operator `∑ c, T_{K_c} T_{K_c}^*` on `Lp 𝕜 2 μ₁`. -/
def channelLeftGramOp {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    Lp 𝕜 2 μ₁ →L[𝕜] Lp 𝕜 2 μ₁ :=
  ∑ c : ι, (hilleTamarkinTwoCLM (K c) (hK c)).comp (hilleTamarkinTwoCLM (K c) (hK c)).adjoint

/-- Definitional expansion of `channelLeftGramOp`. -/
theorem channelLeftGramOp_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    channelLeftGramOp K hK =
      ∑ c : ι, (hilleTamarkinTwoCLM (K c) (hK c)).comp
        (hilleTamarkinTwoCLM (K c) (hK c)).adjoint := by
  rfl

/-- Right multi-channel Gramian integral operator `∑ c, T_{K_c}^* T_{K_c}` on `Lp 𝕜 2 μ₂`. -/
def channelRightGramOp {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    Lp 𝕜 2 μ₂ →L[𝕜] Lp 𝕜 2 μ₂ :=
  ∑ c : ι, (hilleTamarkinTwoCLM (K c) (hK c)).adjoint.comp (hilleTamarkinTwoCLM (K c) (hK c))

/-- Definitional expansion of `channelRightGramOp`. -/
theorem channelRightGramOp_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    channelRightGramOp K hK =
      ∑ c : ι, (hilleTamarkinTwoCLM (K c) (hK c)).adjoint.comp
        (hilleTamarkinTwoCLM (K c) (hK c)) := by
  rfl

/-- Expresses `channelRightGramOp K hK` as `channelLeftGramOp` of the conjugate-transposed
kernel. -/
theorem channelRightGramOp_eq_left {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    channelRightGramOp K hK =
      channelLeftGramOp (fun c y x ↦ star (K c x y)) (fun c ↦ memLp_conj_swap (hK c)) := by
  simp only [channelRightGramOp_def, channelLeftGramOp_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [adjoint_hilleTamarkinTwoCLM (K c) (hK c),
    adjoint_hilleTamarkinTwoCLM _ (memLp_conj_swap (hK c))]
  exact congrArg _
    (hilleTamarkinTwoCLM_congr_ae (hK c) _ (.of_forall fun z ↦ by simp [uncurry]))

/-- Left multi-channel Gramian integral kernel
`k_r(x, x') = ∑ c, ∫ y, K c x y * star (K c x' y) ∂μ₂`. -/
def leftGramKernel (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) (x x' : Ω₁) : 𝕜 :=
  ∑ c : ι, ∫ y : Ω₂, K c x y * star (K c x' y) ∂μ₂

omit [MeasurableSpace Ω₁] in
/-- Unapplied definitional expansion of `leftGramKernel`. -/
theorem leftGramKernel_def (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) :
    leftGramKernel μ₂ K = fun x x' ↦ ∑ c : ι, ∫ y : Ω₂, K c x y * star (K c x' y) ∂μ₂ := by
  rfl

omit [MeasurableSpace Ω₁] in
/-- Pointwise evaluation of `leftGramKernel`. -/
@[simp, grind =]
theorem leftGramKernel_apply (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) (x x' : Ω₁) :
    leftGramKernel μ₂ K x x' = ∑ c : ι, ∫ y : Ω₂, K c x y * star (K c x' y) ∂μ₂ := by
  rfl

/-- Right multi-channel Gramian integral kernel
`k_t(y, y') = ∑ c, ∫ x, star (K c x y) * K c x y' ∂μ₁`. -/
def rightGramKernel (μ₁ : Measure Ω₁) (K : ι → Ω₁ → Ω₂ → 𝕜) (y y' : Ω₂) : 𝕜 :=
  ∑ c : ι, ∫ x : Ω₁, star (K c x y) * K c x y' ∂μ₁

omit [MeasurableSpace Ω₂] in
/-- Unapplied definitional expansion of `rightGramKernel`. -/
theorem rightGramKernel_def (μ₁ : Measure Ω₁) (K : ι → Ω₁ → Ω₂ → 𝕜) :
    rightGramKernel μ₁ K = fun y y' ↦ ∑ c : ι, ∫ x : Ω₁, star (K c x y) * K c x y' ∂μ₁ := by
  rfl

omit [MeasurableSpace Ω₂] in
/-- Pointwise evaluation of `rightGramKernel`. -/
@[simp, grind =]
theorem rightGramKernel_apply (μ₁ : Measure Ω₁) (K : ι → Ω₁ → Ω₂ → 𝕜) (y y' : Ω₂) :
    rightGramKernel μ₁ K y y' = ∑ c : ι, ∫ x : Ω₁, star (K c x y) * K c x y' ∂μ₁ := by
  rfl

omit [MeasurableSpace Ω₁] in
/-- Conjugate symmetry of `leftGramKernel`. -/
theorem leftGramKernel_conj_symm (μ₂ : Measure Ω₂) (K : ι → Ω₁ → Ω₂ → 𝕜) (x x' : Ω₁) :
    star (leftGramKernel μ₂ K x' x) = leftGramKernel μ₂ K x x' := by
  rw [leftGramKernel_apply, leftGramKernel_apply, star_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← RCLike.star_def, star_mul, star_star, mul_comm]

omit [MeasurableSpace Ω₂] in
/-- Conjugate symmetry of `rightGramKernel`. -/
theorem rightGramKernel_conj_symm (μ₁ : Measure Ω₁) (K : ι → Ω₁ → Ω₂ → 𝕜) (y y' : Ω₂) :
    star (rightGramKernel μ₁ K y' y) = rightGramKernel μ₁ K y y' := by
  rw [rightGramKernel_apply, rightGramKernel_apply, star_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← RCLike.star_def, star_mul, star_star, mul_comm]

private theorem enorm_integral_mul_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → 𝕜} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ‖∫ x, f x * g x ∂μ‖ₑ ^ (2 : ℝ) ≤
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 (by norm_num)
  have hin : ‖∫ x, f x * g x ∂μ‖ₑ ≤
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    calc ‖∫ x, f x * g x ∂μ‖ₑ
        ≤ ∫⁻ x, ‖f x * g x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ := lintegral_congr fun x ↦ eNorm_mul _ _
      _ ≤ _ := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.eNorm hg.eNorm
  calc ‖∫ x, f x * g x ∂μ‖ₑ ^ (2 : ℝ)
      ≤ ((∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow hin (by positivity)
    _ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) * (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ∂μ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero]
        simp only [ENNReal.rpow_one]

private theorem memLp_leftGramKernel_single {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    MemLp (uncurry fun x x' ↦ ∫ y : Ω₂, K x y * star (K x' y) ∂μ₂) 2 (μ₁.prod μ₁) := by
  let K₀ : Ω₁ → Ω₂ → 𝕜 := curry (hK.aestronglyMeasurable.mk (uncurry K))
  have hK₀_meas : Measurable (uncurry K₀) :=
    hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hslice : ∀ᵐ x ∂μ₁, K x =ᵐ[μ₂] K₀ x :=
    Measure.ae_ae_of_ae_prod hK.aestronglyMeasurable.ae_eq_mk
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := μ₁) (ν := μ₁)).ae hslice
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := μ₁) (ν := μ₁)).ae hslice
  have hae_eq : (uncurry fun x x' ↦ ∫ y : Ω₂, K x y * star (K x' y) ∂μ₂) =ᵐ[μ₁.prod μ₁]
      fun z : Ω₁ × Ω₁ ↦ ∫ y : Ω₂, K₀ z.1 y * star (K₀ z.2 y) ∂μ₂ := by
    filter_upwards [h1, h2] with z hz1 hz2
    exact integral_congr_ae
      (hz1.mp (hz2.mono fun y hy2 hy1 ↦ by dsimp only [uncurry]; rw [hy1, hy2]))
  have hprod_meas : Measurable
      (uncurry fun (z : Ω₁ × Ω₁) (y : Ω₂) ↦ K₀ z.1 y * star (K₀ z.2 y)) :=
    (hK₀_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (continuous_star.measurable.comp (hK₀_meas.comp (measurable_fst.snd.prodMk measurable_snd)))
  have hmeas : AEStronglyMeasurable
      (uncurry fun x x' ↦ ∫ y : Ω₂, K x y * star (K x' y) ∂μ₂) (μ₁.prod μ₁) :=
    hprod_meas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable.congr hae_eq.symm
  have h2_eq : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas,
    h2_eq]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have hpt : ∀ᵐ z : Ω₁ × Ω₁ ∂(μ₁.prod μ₁),
      ‖(uncurry fun x x' ↦ ∫ y : Ω₂, K x y * star (K x' y) ∂μ₂) z‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ y, ‖K z.1 y‖ₑ ^ (2 : ℝ) ∂μ₂) * (∫⁻ y, ‖K z.2 y‖ₑ ^ (2 : ℝ) ∂μ₂) := by
    filter_upwards [h1, h2] with z hz1 hz2
    simpa only [uncurry, eNorm_eq_nnNorm, nnNorm_star] using enorm_integral_mul_sq_le
      ((hK₀_meas.comp measurable_prodMk_left).aemeasurable.congr hz1.symm)
      ((continuous_star.measurable.comp
        (hK₀_meas.comp measurable_prodMk_left)).aemeasurable.congr
        (hz2.symm.mono fun y hy ↦ congrArg star hy))
  have hrow_meas : AEMeasurable (fun x : Ω₁ ↦ ∫⁻ y : Ω₂, ‖K x y‖ₑ ^ (2 : ℝ) ∂μ₂) μ₁ :=
    ((hK₀_meas.eNorm.pow_const (2 : ℝ)).lintegral_prod_right').aemeasurable.congr
      (hslice.mono fun x hx ↦ lintegral_congr_ae
        (hx.symm.mono fun y hy ↦ by dsimp only [uncurry]; rw [hy]))
  have hK_lt : ∫⁻ x : Ω₁, ∫⁻ y : Ω₂, ‖K x y‖ₑ ^ (2 : ℝ) ∂μ₂ ∂μ₁ < ∞ := by
    have h := lintegral_enorm_sq_lt_top hK
    have hprod : ∫⁻ x : Ω₁, ∫⁻ y : Ω₂, ‖K x y‖ₑ ^ (2 : ℝ) ∂μ₂ ∂μ₁ =
        ∫⁻ z : Ω₁ × Ω₂, ‖uncurry K z‖ₑ ^ 2 ∂(μ₁.prod μ₂) := by
      simpa only [ENNReal.rpow_two, uncurry] using
        (lintegral_prod (fun z : Ω₁ × Ω₂ ↦ ‖uncurry K z‖ₑ ^ (2 : ℝ))
          (hK.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))).symm
    exact hprod ▸ h
  exact (calc
    ∫⁻ z : Ω₁ × Ω₁, ‖(uncurry fun x x' ↦ ∫ y : Ω₂, K x y * star (K x' y) ∂μ₂) z‖ₑ ^ (2 : ℝ)
        ∂(μ₁.prod μ₁)
      ≤ ∫⁻ z : Ω₁ × Ω₁,
          (∫⁻ y, ‖K z.1 y‖ₑ ^ (2 : ℝ) ∂μ₂) * (∫⁻ y, ‖K z.2 y‖ₑ ^ (2 : ℝ) ∂μ₂) ∂(μ₁.prod μ₁) :=
        lintegral_mono_ae hpt
    _ = (∫⁻ x : Ω₁, ∫⁻ y : Ω₂, ‖K x y‖ₑ ^ (2 : ℝ) ∂μ₂ ∂μ₁) *
          (∫⁻ x : Ω₁, ∫⁻ y : Ω₂, ‖K x y‖ₑ ^ (2 : ℝ) ∂μ₂ ∂μ₁) :=
        lintegral_prod_mul hrow_meas hrow_meas
    _ < ∞ := ENNReal.mul_lt_top hK_lt hK_lt).ne

/-- The left channel Gramian kernel `leftGramKernel μ₂ K` is square-integrable on `μ₁.prod μ₁`. -/
theorem memLp_leftGramKernel {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    MemLp (uncurry (leftGramKernel μ₂ K)) 2 (μ₁.prod μ₁) := by
  classical
  have hun : uncurry (leftGramKernel μ₂ K) =
      ∑ c ∈ (Finset.univ : Finset ι),
        uncurry fun x x' ↦ ∫ y : Ω₂, K c x y * star (K c x' y) ∂μ₂ := by
    ext ⟨x, x'⟩
    simp [uncurry]
  rw [hun]
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.sum_insert hc]
    exact (memLp_leftGramKernel_single (K c) (hK c)).add ih

/-- The right channel Gramian kernel `rightGramKernel μ₁ K` is square-integrable on `μ₂.prod μ₂`. -/
theorem memLp_rightGramKernel {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    MemLp (uncurry (rightGramKernel μ₁ K)) 2 (μ₂.prod μ₂) := by
  have heq : rightGramKernel μ₁ K = leftGramKernel μ₁ (fun c y x ↦ star (K c x y)) := by
    ext y y'
    simp
  rw [heq]
  exact memLp_leftGramKernel (fun c y x ↦ star (K c x y)) fun c ↦ memLp_conj_swap (hK c)

private theorem comp_adjoint_hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : Ω₁ → Ω₂ → 𝕜) (hK : MemLp (uncurry K) 2 (μ₁.prod μ₂)) :
    (hilleTamarkinTwoCLM K hK).comp (hilleTamarkinTwoCLM K hK).adjoint =
      hilleTamarkinTwoCLM (fun x x' ↦ ∫ y : Ω₂, K x y * star (K x' y) ∂μ₂)
        (memLp_leftGramKernel_single K hK) := by
  rw [adjoint_hilleTamarkinTwoCLM K hK]
  refine ContinuousLinearMap.ext fun φ ↦
    ((hilleTamarkinTwoCLM_eq_iff _ (memLp_leftGramKernel_single K hK)).2 ?_).symm
  let K_adj : Ω₂ → Ω₁ → 𝕜 := fun y x' ↦ star (K x' y)
  let hK_adj := memLp_conj_swap hK
  let ψ : Lp 𝕜 2 μ₂ := hilleTamarkinTwoCLM K_adj hK_adj φ
  have hK₀ : ∀ᵐ x ∂μ₁, Integrable (fun y ↦ ‖K x y‖ ^ 2) μ₂ := hK.norm.integrable_sq.prod_right_ae
  let K₀ : Ω₁ → Ω₂ → 𝕜 := curry (hK.aestronglyMeasurable.mk (uncurry K))
  have hK₀_meas : Measurable (uncurry K₀) :=
    hK.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hslice : ∀ᵐ x ∂μ₁, K x =ᵐ[μ₂] K₀ x :=
    Measure.ae_ae_of_ae_prod hK.aestronglyMeasurable.ae_eq_mk
  filter_upwards [coeFn_hilleTamarkinTwoCLM K hK ψ, hK₀, hslice]
    with x hx_Tψ hx_sq hx_slice
  rw [ContinuousLinearMap.comp_apply]
  have hKx_mem : MemLp (K x) 2 μ₂ := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      ((hK₀_meas.comp measurable_prodMk_left).aestronglyMeasurable.congr hx_slice.symm), h2]
    have h := ofReal_integral_eq_lintegral_ofReal hx_sq (.of_forall fun _ ↦ sq_nonneg _)
    have h' : ∫⁻ y, ‖K x y‖ₑ ^ (2 : ℝ) ∂μ₂ = ENNReal.ofReal (∫ y, ‖K x y‖ ^ 2 ∂μ₂) := by
      rw [h]
      refine lintegral_congr fun y ↦ ?_
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
    rw [h']
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  have hswap_int : Integrable
      (uncurry fun (y : Ω₂) (x' : Ω₁) ↦ K x y * (K_adj y x' * φ x')) (μ₂.prod μ₁) := by
    have h1 := integrable_prod_mul_of_memLp hK_adj hKx_mem (Lp.memLp φ)
    refine h1.congr (.of_forall fun ⟨y, x'⟩ ↦ ?_)
    simp only [uncurry]
    ring
  symm
  calc (hilleTamarkinTwoCLM K hK ψ : Ω₁ → 𝕜) x
      = ∫ y : Ω₂, K x y * ψ y ∂μ₂ := hx_Tψ
    _ = ∫ y : Ω₂, K x y * ∫ x' : Ω₁, K_adj y x' * φ x' ∂μ₁ ∂μ₂ :=
        integral_congr_ae ((coeFn_hilleTamarkinTwoCLM K_adj hK_adj φ).mono
          fun y hy ↦ by dsimp only; rw [hy])
    _ = ∫ y : Ω₂, ∫ x' : Ω₁, K x y * (K_adj y x' * φ x') ∂μ₁ ∂μ₂ := by
        simp_rw [← integral_const_mul]
    _ = ∫ x' : Ω₁, ∫ y : Ω₂, K x y * (K_adj y x' * φ x') ∂μ₂ ∂μ₁ :=
        integral_integral_swap hswap_int
    _ = ∫ x' : Ω₁, (∫ y : Ω₂, K x y * star (K x' y) ∂μ₂) * φ x' ∂μ₁ := by
        refine integral_congr_ae (.of_forall fun x' ↦ ?_)
        simp_rw [← integral_mul_const]
        exact integral_congr_ae (.of_forall fun y ↦ by dsimp only [K_adj]; ring)

/-- `channelLeftGramOp K hK` coincides with the Hilbert-Schmidt integral operator of
`leftGramKernel μ₂ K`. -/
theorem channelLeftGramOp_eq_hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    channelLeftGramOp K hK =
      hilleTamarkinTwoCLM (leftGramKernel μ₂ K) (memLp_leftGramKernel K hK) := by
  classical
  refine ContinuousLinearMap.ext fun φ ↦
    ((hilleTamarkinTwoCLM_eq_iff _ (memLp_leftGramKernel K hK)).2 ?_).symm
  have hcoe : ∀ᵐ x ∂μ₁, ∀ c : ι,
      ((hilleTamarkinTwoCLM (K c) (hK c)).comp (hilleTamarkinTwoCLM (K c) (hK c)).adjoint) φ x =
        ∫ x', (∫ y, K c x y * star (K c x' y) ∂μ₂) * φ x' ∂μ₁ := by
    rw [ae_all_iff]
    intro c
    rw [comp_adjoint_hilleTamarkinTwoCLM (K c) (hK c)]
    exact coeFn_hilleTamarkinTwoCLM _ (memLp_leftGramKernel_single (K c) (hK c)) φ
  have hint : ∀ᵐ x ∂μ₁, ∀ c : ι,
      Integrable (fun x' ↦ (∫ y, K c x y * star (K c x' y) ∂μ₂) * φ x') μ₁ := by
    rw [ae_all_iff]
    intro c
    refine (ae_integrable_hilleTamarkin_mul
      (isHilleTamarkinKernel_two_iff_memLp.1 (memLp_leftGramKernel_single (K c) (hK c)))
      (lpTwoEquivOfReal 𝕜 μ₁ φ)).mono fun x hx ↦ ?_
    exact hx.congr ((coeFn_lpTwoEquivOfReal μ₁ φ).mono fun x' hx' ↦ by dsimp only; rw [hx'])
  have hsum_fn : ∀ s : Finset ι,
      ((∑ c ∈ s, (hilleTamarkinTwoCLM (K c) (hK c)).comp
        (hilleTamarkinTwoCLM (K c) (hK c)).adjoint) φ : Ω₁ → 𝕜) =ᵐ[μ₁]
        ∑ c ∈ s, ((hilleTamarkinTwoCLM (K c) (hK c)).comp
          (hilleTamarkinTwoCLM (K c) (hK c)).adjoint φ : Ω₁ → 𝕜) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, zero_apply]
      exact Lp.coeFn_zero 𝕜 2 μ₁
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, add_apply, Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add
        ((hilleTamarkinTwoCLM (K a) (hK a)).comp (hilleTamarkinTwoCLM (K a) (hK a)).adjoint φ)
        ((∑ c ∈ s, (hilleTamarkinTwoCLM (K c) (hK c)).comp
          (hilleTamarkinTwoCLM (K c) (hK c)).adjoint) φ), ih] with x hx hih
      rw [hx, Pi.add_apply, Pi.add_apply, hih]
  have hsum : (channelLeftGramOp K hK φ : Ω₁ → 𝕜) =ᵐ[μ₁]
      ∑ c : ι, ((hilleTamarkinTwoCLM (K c) (hK c)).comp
        (hilleTamarkinTwoCLM (K c) (hK c)).adjoint φ : Ω₁ → 𝕜) :=
    hsum_fn Finset.univ
  filter_upwards [hsum, hcoe, hint] with x hx_sum hx_coe hx_int
  rw [hx_sum, Finset.sum_apply]
  simp_rw [leftGramKernel_apply, Finset.sum_mul,
    integral_finsetSum Finset.univ (fun c _ ↦ hx_int c)]
  exact Finset.sum_congr rfl fun c _ ↦ (hx_coe c).symm

/-- `channelRightGramOp K hK` coincides with the Hilbert-Schmidt integral operator of
`rightGramKernel μ₁ K`. -/
theorem channelRightGramOp_eq_hilleTamarkinTwoCLM {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    channelRightGramOp K hK =
      hilleTamarkinTwoCLM (rightGramKernel μ₁ K) (memLp_rightGramKernel K hK) := by
  rw [channelRightGramOp_eq_left K hK, channelLeftGramOp_eq_hilleTamarkinTwoCLM]
  exact hilleTamarkinTwoCLM_congr_ae _ (memLp_rightGramKernel K hK)
    (.of_forall fun ⟨y, y'⟩ ↦ by simp [uncurry])

/-- `channelLeftGramOp K hK` is a compact operator on `Lp 𝕜 2 μ₁`. -/
theorem isCompactOperator_channelLeftGramOp {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    IsCompactOperator (channelLeftGramOp K hK) := by
  rw [channelLeftGramOp_eq_hilleTamarkinTwoCLM K hK]
  exact isCompactOperator_hilleTamarkinTwoCLM _ (memLp_leftGramKernel K hK)

/-- `channelRightGramOp K hK` is a compact operator on `Lp 𝕜 2 μ₂`. -/
theorem isCompactOperator_channelRightGramOp {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SigmaFinite μ₁] [SigmaFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    IsCompactOperator (channelRightGramOp K hK) := by
  rw [channelRightGramOp_eq_hilleTamarkinTwoCLM K hK]
  exact isCompactOperator_hilleTamarkinTwoCLM _ (memLp_rightGramKernel K hK)

/-- Diagonal trace-energy integral identity for `leftGramKernel`:
`∫ x, leftGramKernel μ₂ K x x ∂μ₁ = kernelEnergy μ₁ μ₂ K`. -/
theorem integral_diag_leftGramKernel {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] {K : ι → Ω₁ → Ω₂ → 𝕜}
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    ∫ x : Ω₁, leftGramKernel μ₂ K x x ∂μ₁ = (kernelEnergy μ₁ μ₂ K : 𝕜) := by
  have hdiag : ∀ c x y, K c x y * star (K c x y) = ((‖K c x y‖ ^ 2 : ℝ) : 𝕜) := fun c x y ↦ by
    rw [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]
  have hterm : ∀ c : ι,
      (fun x : Ω₁ ↦ ∫ y : Ω₂, K c x y * star (K c x y) ∂μ₂) =
        fun x : Ω₁ ↦ ((∫ y : Ω₂, ‖K c x y‖ ^ 2 ∂μ₂ : ℝ) : 𝕜) := fun c ↦ funext fun x ↦ by
    simp_rw [hdiag, integral_ofReal]
  have hint : ∀ c ∈ (Finset.univ : Finset ι),
      Integrable (fun x : Ω₁ ↦ ∫ y : Ω₂, K c x y * star (K c x y) ∂μ₂) μ₁ := fun c _ ↦ by
    rw [hterm c]
    exact (hK c).norm.integrable_sq.integral_prod_left.ofReal
  simp_rw [leftGramKernel_apply, integral_finsetSum Finset.univ hint, hterm, integral_ofReal]
  rw [kernelEnergy_eq_sum_integral_prod hK, RCLike.ofReal_sum]

/-- Diagonal trace-energy integral identity for `rightGramKernel`:
`∫ y, rightGramKernel μ₁ K y y ∂μ₂ = kernelEnergy μ₁ μ₂ K`. -/
theorem integral_diag_rightGramKernel {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] {K : ι → Ω₁ → Ω₂ → 𝕜}
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    ∫ y : Ω₂, rightGramKernel μ₁ K y y ∂μ₂ = (kernelEnergy μ₁ μ₂ K : 𝕜) := by
  have heq : (fun y : Ω₂ ↦ rightGramKernel μ₁ K y y) =
      fun y : Ω₂ ↦ leftGramKernel μ₁ (fun c b a ↦ star (K c a b)) y y := funext fun y ↦ by
    simp
  rw [heq, integral_diag_leftGramKernel (fun c ↦ memLp_conj_swap (hK c)), kernelEnergy_conj_swap]

/-- `channelLeftGramOp K hK` is self-adjoint on `Lp 𝕜 2 μ₁`. -/
theorem isSelfAdjoint_channelLeftGramOp {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    IsSelfAdjoint (channelLeftGramOp K hK) := by
  rw [channelLeftGramOp_eq_hilleTamarkinTwoCLM K hK]
  exact isSelfAdjoint_hilleTamarkinTwoCLM_of_ae (memLp_leftGramKernel K hK)
    (.of_forall fun z ↦ leftGramKernel_conj_symm μ₂ K z.1 z.2)

/-- `channelRightGramOp K hK` is self-adjoint on `Lp 𝕜 2 μ₂`. -/
theorem isSelfAdjoint_channelRightGramOp {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) :
    IsSelfAdjoint (channelRightGramOp K hK) := by
  rw [channelRightGramOp_eq_hilleTamarkinTwoCLM K hK]
  exact isSelfAdjoint_hilleTamarkinTwoCLM_of_ae (memLp_rightGramKernel K hK)
    (.of_forall fun z ↦ rightGramKernel_conj_symm μ₁ K z.1 z.2)

private theorem inner_channelLeftGramOp_eq_sum_norm_sq {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (φ : Lp 𝕜 2 μ₁) :
    ⟪φ, channelLeftGramOp K hK φ⟫_𝕜 =
      ∑ c : ι, ((‖(hilleTamarkinTwoCLM (K c) (hK c)).adjoint φ‖ ^ 2 : ℝ) : 𝕜) := by
  rw [channelLeftGramOp_def, sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]

/-- Nonnegativity of the quadratic form of `channelLeftGramOp K hK`. -/
theorem re_inner_channelLeftGramOp_nonneg {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (φ : Lp 𝕜 2 μ₁) :
    0 ≤ RCLike.re ⟪φ, channelLeftGramOp K hK φ⟫_𝕜 := by
  rw [inner_channelLeftGramOp_eq_sum_norm_sq K hK φ, map_sum]
  exact Finset.sum_nonneg fun c _ ↦ by simp

/-- Upper quadratic-form bound for `channelLeftGramOp K hK` in terms of `kernelEnergy`. -/
theorem re_inner_channelLeftGramOp_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (φ : Lp 𝕜 2 μ₁) :
    RCLike.re ⟪φ, channelLeftGramOp K hK φ⟫_𝕜 ≤ kernelEnergy μ₁ μ₂ K * ‖φ‖ ^ 2 := by
  rw [inner_channelLeftGramOp_eq_sum_norm_sq K hK φ, map_sum, kernelEnergy_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun c _ ↦ ?_
  simp only [RCLike.ofReal_re]
  rw [adjoint_hilleTamarkinTwoCLM (K c) (hK c)]
  let K_adj : Ω₂ → Ω₁ → 𝕜 := fun y x ↦ star (K c x y)
  have hK_adj : MemLp (uncurry K_adj) 2 (μ₂.prod μ₁) := memLp_conj_swap (hK c)
  have hnorm_eq : ‖hilleTamarkinTwoCLM K_adj hK_adj φ‖ ^ 2 =
      (∫⁻ y : Ω₂, ‖∫ x : Ω₁, K_adj y x * φ x ∂μ₁‖ₑ ^ 2 ∂μ₂).toReal := by
    rw [← lintegral_enorm_sq_eq_norm_sq]
    refine congrArg ENNReal.toReal (lintegral_congr_ae
      ((coeFn_hilleTamarkinTwoCLM K_adj hK_adj φ).mono fun y hy ↦ ?_))
    simp only [hy]
  rw [hnorm_eq]
  have hle_enn : ∫⁻ y : Ω₂, ‖∫ x : Ω₁, K_adj y x * φ x ∂μ₁‖ₑ ^ (2 : ℝ) ∂μ₂ ≤
      (∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ (2 : ℝ) ∂(μ₁.prod μ₂)) *
        (∫⁻ x : Ω₁, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ₁) := by
    have hrow : ∀ᵐ y ∂μ₂, ‖∫ x : Ω₁, K_adj y x * φ x ∂μ₁‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ x : Ω₁, ‖K c x y‖ₑ ^ (2 : ℝ) ∂μ₁) * (∫⁻ x : Ω₁, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ₁) := by
      filter_upwards [Measure.ae_ae_of_ae_prod hK_adj.aestronglyMeasurable.ae_eq_mk] with y hy
      have hmK : AEMeasurable (K_adj y) μ₁ :=
        (hK_adj.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp
          measurable_prodMk_left).aemeasurable.congr (hy.mono fun x hx ↦ hx.symm)
      simpa only [K_adj, eNorm_eq_nnNorm, nnNorm_star] using
        enorm_integral_mul_sq_le hmK (Lp.aestronglyMeasurable φ).aemeasurable
    have hm_row2 : AEMeasurable (fun y : Ω₂ ↦ ∫⁻ x : Ω₁, ‖K c x y‖ₑ ^ (2 : ℝ) ∂μ₁) μ₂ :=
      (hK_adj.aestronglyMeasurable.eNorm.pow_const (2 : ℝ)).lintegral_prod_right'.congr
        (.of_forall fun y ↦ lintegral_congr fun x ↦ by simp [K_adj, eNorm_eq_nnNorm])
    have hswap_K : ∫⁻ y : Ω₂, ∫⁻ x : Ω₁, ‖K c x y‖ₑ ^ (2 : ℝ) ∂μ₁ ∂μ₂ =
        ∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ (2 : ℝ) ∂(μ₁.prod μ₂) :=
      (lintegral_prod_symm (fun z : Ω₁ × Ω₂ ↦ ‖uncurry (K c) z‖ₑ ^ (2 : ℝ))
        ((hK c).aestronglyMeasurable.eNorm.pow_const (2 : ℝ))).symm
    calc ∫⁻ y : Ω₂, ‖∫ x : Ω₁, K_adj y x * φ x ∂μ₁‖ₑ ^ (2 : ℝ) ∂μ₂
        ≤ ∫⁻ y : Ω₂, (∫⁻ x : Ω₁, ‖K c x y‖ₑ ^ (2 : ℝ) ∂μ₁) *
            (∫⁻ x : Ω₁, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ₁) ∂μ₂ := lintegral_mono_ae hrow
      _ = (∫⁻ y : Ω₂, ∫⁻ x : Ω₁, ‖K c x y‖ₑ ^ (2 : ℝ) ∂μ₁ ∂μ₂) *
            (∫⁻ x : Ω₁, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ₁) :=
          lintegral_mul_const'' _ hm_row2
      _ = (∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ (2 : ℝ) ∂(μ₁.prod μ₂)) *
            (∫⁻ x : Ω₁, ‖φ x‖ₑ ^ (2 : ℝ) ∂μ₁) := by rw [hswap_K]
  simp only [ENNReal.rpow_two] at hle_enn
  calc (∫⁻ y : Ω₂, ‖∫ x : Ω₁, K_adj y x * φ x ∂μ₁‖ₑ ^ 2 ∂μ₂).toReal
      ≤ ((∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ 2 ∂(μ₁.prod μ₂)) *
          (∫⁻ x : Ω₁, ‖φ x‖ₑ ^ 2 ∂μ₁)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top (lintegral_enorm_sq_lt_top (hK c)).ne
          (lintegral_enorm_sq_lt_top (Lp.memLp φ)).ne) hle_enn
    _ = (∫⁻ z : Ω₁ × Ω₂, ‖uncurry (K c) z‖ₑ ^ 2 ∂(μ₁.prod μ₂)).toReal * ‖φ‖ ^ 2 := by
        rw [ENNReal.toReal_mul, lintegral_enorm_sq_eq_norm_sq]

/-- Nonnegativity of the quadratic form of `channelRightGramOp K hK`. -/
theorem re_inner_channelRightGramOp_nonneg {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (ψ : Lp 𝕜 2 μ₂) :
    0 ≤ RCLike.re ⟪ψ, channelRightGramOp K hK ψ⟫_𝕜 := by
  rw [channelRightGramOp_eq_left K hK]
  exact re_inner_channelLeftGramOp_nonneg _ (fun c ↦ memLp_conj_swap (hK c)) ψ

/-- Upper quadratic-form bound for `channelRightGramOp K hK` in terms of `kernelEnergy`. -/
theorem re_inner_channelRightGramOp_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (ψ : Lp 𝕜 2 μ₂) :
    RCLike.re ⟪ψ, channelRightGramOp K hK ψ⟫_𝕜 ≤ kernelEnergy μ₁ μ₂ K * ‖ψ‖ ^ 2 := by
  rw [channelRightGramOp_eq_left K hK, ← kernelEnergy_conj_swap K]
  exact re_inner_channelLeftGramOp_le _ (fun c ↦ memLp_conj_swap (hK c)) ψ

end ContinuumGrams

/-! ### 2. Trace-Normalized and Shifted Continuum Operators -/

section TraceNormalizedAndChebyshev

variable {Ω₁ Ω₂ 𝕜 ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [RCLike 𝕜] [Fintype ι]

/-- Regularized trace-energy normalized left continuum Gramian operator
`(E(K) + η)⁻¹ • channelLeftGramOp K hK`. -/
def traceNormKernelOpLeft {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    Lp 𝕜 2 μ₁ →L[𝕜] Lp 𝕜 2 μ₁ :=
  (((kernelEnergy μ₁ μ₂ K + η : ℝ)⁻¹ : ℝ) : 𝕜) • channelLeftGramOp K hK

/-- Definitional expansion of `traceNormKernelOpLeft`. -/
theorem traceNormKernelOpLeft_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    traceNormKernelOpLeft K hK η =
      (((kernelEnergy μ₁ μ₂ K + η : ℝ)⁻¹ : ℝ) : 𝕜) • channelLeftGramOp K hK := by
  rfl

/-- Shifted left continuum Gramian operator
`2 • traceNormKernelOpLeft K hK η - id`. -/
def shiftedKernelOpLeft {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    Lp 𝕜 2 μ₁ →L[𝕜] Lp 𝕜 2 μ₁ :=
  (2 : 𝕜) • traceNormKernelOpLeft K hK η - ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ₁)

/-- Definitional expansion of `shiftedKernelOpLeft`. -/
theorem shiftedKernelOpLeft_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    shiftedKernelOpLeft K hK η =
      (2 : 𝕜) • traceNormKernelOpLeft K hK η - ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ₁) := by
  rfl

/-- Regularized trace-energy normalized right continuum Gramian operator
`(E(K) + η)⁻¹ • channelRightGramOp K hK`. -/
def traceNormKernelOpRight {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    Lp 𝕜 2 μ₂ →L[𝕜] Lp 𝕜 2 μ₂ :=
  (((kernelEnergy μ₁ μ₂ K + η : ℝ)⁻¹ : ℝ) : 𝕜) • channelRightGramOp K hK

/-- Definitional expansion of `traceNormKernelOpRight`. -/
theorem traceNormKernelOpRight_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    traceNormKernelOpRight K hK η =
      (((kernelEnergy μ₁ μ₂ K + η : ℝ)⁻¹ : ℝ) : 𝕜) • channelRightGramOp K hK := by
  rfl

/-- Shifted right continuum Gramian operator
`2 • traceNormKernelOpRight K hK η - id`. -/
def shiftedKernelOpRight {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    Lp 𝕜 2 μ₂ →L[𝕜] Lp 𝕜 2 μ₂ :=
  (2 : 𝕜) • traceNormKernelOpRight K hK η - ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ₂)

/-- Definitional expansion of `shiftedKernelOpRight`. -/
theorem shiftedKernelOpRight_def {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    shiftedKernelOpRight K hK η =
      (2 : 𝕜) • traceNormKernelOpRight K hK η - ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ₂) := by
  rfl

/-- `traceNormKernelOpLeft K hK η` is self-adjoint for every real `η`. -/
theorem isSelfAdjoint_traceNormKernelOpLeft {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    IsSelfAdjoint (traceNormKernelOpLeft K hK η) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', traceNormKernelOpLeft_def,
    map_smulₛₗ, (isSelfAdjoint_channelLeftGramOp K hK).adjoint_eq, RCLike.conj_ofReal]

/-- `shiftedKernelOpLeft K hK η` is self-adjoint for every real `η`. -/
theorem isSelfAdjoint_shiftedKernelOpLeft {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    IsSelfAdjoint (shiftedKernelOpLeft K hK η) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', shiftedKernelOpLeft_def, map_sub,
    map_smulₛₗ, (isSelfAdjoint_traceNormKernelOpLeft K hK η).adjoint_eq,
    ContinuousLinearMap.adjoint_id, map_ofNat]

/-- `traceNormKernelOpRight K hK η` is self-adjoint for every real `η`. -/
theorem isSelfAdjoint_traceNormKernelOpRight {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    IsSelfAdjoint (traceNormKernelOpRight K hK η) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', traceNormKernelOpRight_def,
    map_smulₛₗ, (isSelfAdjoint_channelRightGramOp K hK).adjoint_eq, RCLike.conj_ofReal]

/-- `shiftedKernelOpRight K hK η` is self-adjoint for every real `η`. -/
theorem isSelfAdjoint_shiftedKernelOpRight {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) (η : ℝ) :
    IsSelfAdjoint (shiftedKernelOpRight K hK η) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', shiftedKernelOpRight_def, map_sub,
    map_smulₛₗ, (isSelfAdjoint_traceNormKernelOpRight K hK η).adjoint_eq,
    ContinuousLinearMap.adjoint_id, map_ofNat]

private theorem re_inner_norm_smul_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {G : H →L[𝕜] H} {E η : ℝ} (hE : 0 ≤ E) (hη : 0 ≤ η)
    (hlow : ∀ x : H, 0 ≤ RCLike.re ⟪x, G x⟫_𝕜)
    (hhigh : ∀ x : H, RCLike.re ⟪x, G x⟫_𝕜 ≤ E * ‖x‖ ^ 2) (x : H) :
    0 ≤ RCLike.re ⟪x, (((E + η : ℝ)⁻¹ : ℝ) : 𝕜) • G x⟫_𝕜 ∧
      RCLike.re ⟪x, (((E + η : ℝ)⁻¹ : ℝ) : 𝕜) • G x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
  rw [inner_smul_right, RCLike.re_ofReal_mul]
  have hinv_nonneg : 0 ≤ (E + η)⁻¹ := inv_nonneg.2 (add_nonneg hE hη)
  refine ⟨mul_nonneg hinv_nonneg (hlow x), ?_⟩
  have hcoeff : (E + η)⁻¹ * E ≤ 1 := by
    rcases (add_nonneg hE hη).eq_or_lt with h0 | hpos
    · rw [← h0, inv_zero, zero_mul]
      exact zero_le_one
    · rw [inv_mul_le_iff₀ hpos, mul_one]
      linarith
  calc (E + η)⁻¹ * RCLike.re ⟪x, G x⟫_𝕜
      ≤ (E + η)⁻¹ * (E * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hhigh x) hinv_nonneg
    _ = ((E + η)⁻¹ * E) * ‖x‖ ^ 2 := by ring
    _ ≤ 1 * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
    _ = ‖x‖ ^ 2 := one_mul _

private theorem re_inner_shifted_bounds {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {T : H →L[𝕜] H}
    (hlow : ∀ x : H, 0 ≤ RCLike.re ⟪x, T x⟫_𝕜)
    (hhigh : ∀ x : H, RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2) (x : H) :
    -‖x‖ ^ 2 ≤ RCLike.re ⟪x, ((2 : 𝕜) • T - ContinuousLinearMap.id 𝕜 H) x⟫_𝕜 ∧
      RCLike.re ⟪x, ((2 : 𝕜) • T - ContinuousLinearMap.id 𝕜 H) x⟫_𝕜 ≤ ‖x‖ ^ 2 := by
  rw [sub_apply, smul_apply,
    ContinuousLinearMap.id_apply, inner_sub_right, map_sub, inner_smul_right]
  have h2 : (2 : 𝕜) = ((2 : ℝ) : 𝕜) := (RCLike.ofReal_ofNat 2).symm
  rw [h2, RCLike.re_ofReal_mul, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    RCLike.ofReal_re]
  exact ⟨by linarith [hlow x], by linarith [hhigh x]⟩

/-- Lower quadratic-form bound `0 ≤ Re ⟪φ, traceNormKernelOpLeft K hK η φ⟫` for `η ≥ 0`. -/
theorem re_inner_traceNormKernelOpLeft_nonneg {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (φ : Lp 𝕜 2 μ₁) :
    0 ≤ RCLike.re ⟪φ, traceNormKernelOpLeft K hK η φ⟫_𝕜 :=
  (re_inner_norm_smul_bounds (kernelEnergy_nonneg μ₁ μ₂ K) hη
    (re_inner_channelLeftGramOp_nonneg K hK) (re_inner_channelLeftGramOp_le K hK) φ).1

/-- Upper quadratic-form bound `Re ⟪φ, traceNormKernelOpLeft K hK η φ⟫ ≤ ‖φ‖ ^ 2` for `η ≥ 0`. -/
theorem re_inner_traceNormKernelOpLeft_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (φ : Lp 𝕜 2 μ₁) :
    RCLike.re ⟪φ, traceNormKernelOpLeft K hK η φ⟫_𝕜 ≤ ‖φ‖ ^ 2 :=
  (re_inner_norm_smul_bounds (kernelEnergy_nonneg μ₁ μ₂ K) hη
    (re_inner_channelLeftGramOp_nonneg K hK) (re_inner_channelLeftGramOp_le K hK) φ).2

/-- Lower quadratic-form bound `-‖φ‖ ^ 2 ≤ Re ⟪φ, shiftedKernelOpLeft K hK η φ⟫` for `η ≥ 0`. -/
theorem neg_norm_sq_le_re_inner_shiftedKernelOpLeft {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (φ : Lp 𝕜 2 μ₁) :
    -‖φ‖ ^ 2 ≤ RCLike.re ⟪φ, shiftedKernelOpLeft K hK η φ⟫_𝕜 :=
  (re_inner_shifted_bounds (re_inner_traceNormKernelOpLeft_nonneg K hK hη)
    (re_inner_traceNormKernelOpLeft_le K hK hη) φ).1

/-- Upper quadratic-form bound `Re ⟪φ, shiftedKernelOpLeft K hK η φ⟫ ≤ ‖φ‖ ^ 2` for `η ≥ 0`. -/
theorem re_inner_shiftedKernelOpLeft_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (φ : Lp 𝕜 2 μ₁) :
    RCLike.re ⟪φ, shiftedKernelOpLeft K hK η φ⟫_𝕜 ≤ ‖φ‖ ^ 2 :=
  (re_inner_shifted_bounds (re_inner_traceNormKernelOpLeft_nonneg K hK hη)
    (re_inner_traceNormKernelOpLeft_le K hK hη) φ).2

/-- Lower quadratic-form bound `0 ≤ Re ⟪ψ, traceNormKernelOpRight K hK η ψ⟫` for `η ≥ 0`. -/
theorem re_inner_traceNormKernelOpRight_nonneg {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (ψ : Lp 𝕜 2 μ₂) :
    0 ≤ RCLike.re ⟪ψ, traceNormKernelOpRight K hK η ψ⟫_𝕜 :=
  (re_inner_norm_smul_bounds (kernelEnergy_nonneg μ₁ μ₂ K) hη
    (re_inner_channelRightGramOp_nonneg K hK) (re_inner_channelRightGramOp_le K hK) ψ).1

/-- Upper quadratic-form bound `Re ⟪ψ, traceNormKernelOpRight K hK η ψ⟫ ≤ ‖ψ‖ ^ 2` for `η ≥ 0`. -/
theorem re_inner_traceNormKernelOpRight_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (ψ : Lp 𝕜 2 μ₂) :
    RCLike.re ⟪ψ, traceNormKernelOpRight K hK η ψ⟫_𝕜 ≤ ‖ψ‖ ^ 2 :=
  (re_inner_norm_smul_bounds (kernelEnergy_nonneg μ₁ μ₂ K) hη
    (re_inner_channelRightGramOp_nonneg K hK) (re_inner_channelRightGramOp_le K hK) ψ).2

/-- Lower quadratic-form bound `-‖ψ‖ ^ 2 ≤ Re ⟪ψ, shiftedKernelOpRight K hK η ψ⟫` for `η ≥ 0`. -/
theorem neg_norm_sq_le_re_inner_shiftedKernelOpRight {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (ψ : Lp 𝕜 2 μ₂) :
    -‖ψ‖ ^ 2 ≤ RCLike.re ⟪ψ, shiftedKernelOpRight K hK η ψ⟫_𝕜 :=
  (re_inner_shifted_bounds (re_inner_traceNormKernelOpRight_nonneg K hK hη)
    (re_inner_traceNormKernelOpRight_le K hK hη) ψ).1

/-- Upper quadratic-form bound `Re ⟪ψ, shiftedKernelOpRight K hK η ψ⟫ ≤ ‖ψ‖ ^ 2` for `η ≥ 0`. -/
theorem re_inner_shiftedKernelOpRight_le {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) (ψ : Lp 𝕜 2 μ₂) :
    RCLike.re ⟪ψ, shiftedKernelOpRight K hK η ψ⟫_𝕜 ≤ ‖ψ‖ ^ 2 :=
  (re_inner_shifted_bounds (re_inner_traceNormKernelOpRight_nonneg K hK hη)
    (re_inner_traceNormKernelOpRight_le K hK hη) ψ).2

private theorem norm_le_one_of_isSelfAdjoint_of_re_inner_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {T : H →L[𝕜] H}
    (hT : IsSelfAdjoint T) (hlow : ∀ x : H, -‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_𝕜)
    (hhigh : ∀ x : H, RCLike.re ⟪x, T x⟫_𝕜 ≤ ‖x‖ ^ 2) : ‖T‖ ≤ 1 := by
  rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  refine ciSup_le fun x ↦ ?_
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    inner_re_symm]
  by_cases hx : x = 0
  · simp [hx]
  · have hx2 : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hx)
    rw [abs_div, abs_of_pos hx2, div_le_one hx2, abs_le]
    exact ⟨hlow x, hhigh x⟩

/-- `traceNormKernelOpLeft K hK η` is a contraction in operator norm for `η ≥ 0`. -/
theorem norm_traceNormKernelOpLeft_le_one {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) :
    ‖traceNormKernelOpLeft K hK η‖ ≤ 1 :=
  norm_le_one_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_traceNormKernelOpLeft K hK η)
    (fun φ ↦ by linarith [re_inner_traceNormKernelOpLeft_nonneg K hK hη φ, sq_nonneg ‖φ‖])
    (re_inner_traceNormKernelOpLeft_le K hK hη)

/-- `shiftedKernelOpLeft K hK η` is a contraction in operator norm for `η ≥ 0`. -/
theorem norm_shiftedKernelOpLeft_le_one {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) :
    ‖shiftedKernelOpLeft K hK η‖ ≤ 1 :=
  norm_le_one_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_shiftedKernelOpLeft K hK η)
    (neg_norm_sq_le_re_inner_shiftedKernelOpLeft K hK hη)
    (re_inner_shiftedKernelOpLeft_le K hK hη)

/-- `traceNormKernelOpRight K hK η` is a contraction in operator norm for `η ≥ 0`. -/
theorem norm_traceNormKernelOpRight_le_one {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) :
    ‖traceNormKernelOpRight K hK η‖ ≤ 1 :=
  norm_le_one_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_traceNormKernelOpRight K hK η)
    (fun ψ ↦ by linarith [re_inner_traceNormKernelOpRight_nonneg K hK hη ψ, sq_nonneg ‖ψ‖])
    (re_inner_traceNormKernelOpRight_le K hK hη)

/-- `shiftedKernelOpRight K hK η` is a contraction in operator norm for `η ≥ 0`. -/
theorem norm_shiftedKernelOpRight_le_one {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    [SFinite μ₁] [SFinite μ₂] (K : ι → Ω₁ → Ω₂ → 𝕜)
    (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂)) {η : ℝ} (hη : 0 ≤ η) :
    ‖shiftedKernelOpRight K hK η‖ ≤ 1 :=
  norm_le_one_of_isSelfAdjoint_of_re_inner_le (isSelfAdjoint_shiftedKernelOpRight K hK η)
    (neg_norm_sq_le_re_inner_shiftedKernelOpRight K hK hη)
    (re_inner_shiftedKernelOpRight_le K hK hη)

end TraceNormalizedAndChebyshev

/-! ### 3. Chebyshev Operator Polynomials and Uniform Spectral Contraction -/

section ChebyshevOperator

variable {H 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Chebyshev polynomial of the first kind `T_q(A)` evaluated on a bounded Hilbert-space operator
`A : H →L[𝕜] H` via the three-term recurrence. -/
def clmChebyshevEval (A : H →L[𝕜] H) : ℕ → (H →L[𝕜] H)
  | 0 => 1
  | 1 => A
  | q + 2 => 2 * A * clmChebyshevEval A (q + 1) - clmChebyshevEval A q

/-- Definitional pattern-matching expansion of `clmChebyshevEval`. -/
theorem clmChebyshevEval_def (A : H →L[𝕜] H) (q : ℕ) :
    clmChebyshevEval A q = match q with
      | 0 => 1
      | 1 => A
      | k + 2 => 2 * A * clmChebyshevEval A (k + 1) - clmChebyshevEval A k := by
  cases q with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base case `T_0(A) = 1`. -/
@[simp, grind =]
theorem clmChebyshevEval_zero (A : H →L[𝕜] H) : clmChebyshevEval A 0 = 1 := by
  rfl

/-- Base case `T_1(A) = A`. -/
@[simp, grind =]
theorem clmChebyshevEval_one (A : H →L[𝕜] H) : clmChebyshevEval A 1 = A := by
  rfl

/-- Recurrence step `T_{q+2}(A) = 2 A T_{q+1}(A) - T_q(A)`. -/
@[simp, grind =]
theorem clmChebyshevEval_succ_succ (A : H →L[𝕜] H) (q : ℕ) :
    clmChebyshevEval A (q + 2) = 2 * A * clmChebyshevEval A (q + 1) - clmChebyshevEval A q := by
  rfl

/-- Equivalence between `clmChebyshevEval A q` and unital algebra evaluation
`Polynomial.aeval A (Polynomial.Chebyshev.T 𝕜 q)`. -/
theorem clmChebyshevEval_eq_aeval (A : H →L[𝕜] H) (q : ℕ) :
    clmChebyshevEval A q = Polynomial.aeval A (Polynomial.Chebyshev.T 𝕜 q) := by
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q ih1 ih2 =>
    have hcast2 : ((q + 2 : ℕ) : ℤ) = (q : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
    rw [clmChebyshevEval_succ_succ, hcast2, Polynomial.Chebyshev.T_add_two, ← hcast1]
    simp only [map_sub, map_mul, map_ofNat, Polynomial.aeval_X, ← ih1, ← ih2]

/-- Every bounded operator `A` commutes with `clmChebyshevEval A q`. -/
theorem commute_clmChebyshevEval (A : H →L[𝕜] H) (q : ℕ) :
    Commute A (clmChebyshevEval A q) := by
  rw [Commute, SemiconjBy]
  induction q using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more q ih1 ih2 =>
    rw [clmChebyshevEval_succ_succ, mul_sub, sub_mul, ← ih1]
    congr 1
    have h2A : A * (2 * A) = 2 * A * A := by simp [two_mul, mul_add, add_mul]
    rw [← mul_assoc, h2A, mul_assoc, ih2, ← mul_assoc]

/-- Adjoint equivariance of `clmChebyshevEval`: `(clmChebyshevEval A q).adjoint` equals
`clmChebyshevEval A.adjoint q`. -/
@[simp, grind =]
theorem adjoint_clmChebyshevEval [CompleteSpace H] (A : H →L[𝕜] H) (q : ℕ) :
    (clmChebyshevEval A q).adjoint = clmChebyshevEval A.adjoint q := by
  induction q using Nat.twoStepInduction with
  | zero => exact ContinuousLinearMap.adjoint_id
  | one => simp
  | more q ih1 ih2 =>
    rw [clmChebyshevEval_succ_succ, clmChebyshevEval_succ_succ, two_mul, add_mul, map_sub,
      map_add, ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, ih1, ih2,
      ← ContinuousLinearMap.mul_def, ← (commute_clmChebyshevEval A.adjoint (q + 1)).eq, ← add_mul,
      ← two_mul]

/-- If `A` is self-adjoint, then `clmChebyshevEval A q` is self-adjoint for every degree `q`. -/
theorem isSelfAdjoint_clmChebyshevEval [CompleteSpace H] {A : H →L[𝕜] H}
    (hA : IsSelfAdjoint A) (q : ℕ) : IsSelfAdjoint (clmChebyshevEval A q) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_clmChebyshevEval, hA.adjoint_eq]

private theorem clmChebyshevEval_real_eq_cfc {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {A : X →L[ℝ] X} (hA : IsSelfAdjoint A) (q : ℕ) :
    clmChebyshevEval A q = cfc (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ q).eval x) A := by
  induction q using Nat.twoStepInduction with
  | zero =>
    rw [clmChebyshevEval_zero,
      show (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (0 : ℕ)).eval x) = fun _ ↦ 1
        from funext fun _ ↦ by simp, cfc_const_one ℝ A]
  | one =>
    rw [clmChebyshevEval_one,
      show (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (1 : ℕ)).eval x) = id
        from funext fun _ ↦ by simp, cfc_id ℝ A]
  | more q ih1 ih2 =>
    have hcast2 : ((q + 2 : ℕ) : ℤ) = (q : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((q + 1 : ℕ) : ℤ) = (q : ℤ) + 1 := by push_cast; ring
    have h2A : 2 * A = cfc (fun x : ℝ ↦ 2 * x) A := by
      have h1 : (2 * A : X →L[ℝ] X) = (2 : ℝ) • cfc (id : ℝ → ℝ) A := by
        rw [cfc_id ℝ A]
        ext v
        simp [two_mul, two_smul]
      rw [h1, ← cfc_const_mul (2 : ℝ) id A]
      rfl
    have hprod : cfc (fun x : ℝ ↦ 2 * x) A *
        cfc (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ ((q : ℤ) + 1)).eval x) A =
        cfc (fun x : ℝ ↦ 2 * x * (Polynomial.Chebyshev.T ℝ ((q : ℤ) + 1)).eval x) A :=
      (cfc_mul (fun x : ℝ ↦ 2 * x)
        (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ ((q : ℤ) + 1)).eval x) A).symm
    rw [clmChebyshevEval_succ_succ, ih1, ih2, h2A, hcast1, hprod,
      ← cfc_sub (fun x : ℝ ↦ 2 * x * (Polynomial.Chebyshev.T ℝ ((q : ℤ) + 1)).eval x)
        (fun x : ℝ ↦ (Polynomial.Chebyshev.T ℝ (q : ℤ)).eval x) A]
    refine cfc_congr fun x _ ↦ ?_
    rw [hcast2, Polynomial.Chebyshev.T_add_two]
    simp

/-- For any self-adjoint contraction `A : H →L[𝕜] H`, the real spectrum satisfies
`spectrum ℝ A ⊆ [-1, 1]`. -/
theorem spectrum_subset_Icc_of_isSelfAdjoint_of_norm_le_one [CompleteSpace H]
    [Algebra ℝ (H →L[𝕜] H)] [IsScalarTower ℝ 𝕜 (H →L[𝕜] H)]
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hnorm : ‖A‖ ≤ 1) :
    spectrum ℝ A ⊆ Set.Icc (-1 : ℝ) 1 := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have hsp := ContinuousLinearMap.spectrum_restrictScalars A
  have hnorm_real : ‖A.restrictScalars ℝ‖ ≤ 1 := by
    have hiso := (ContinuousLinearMap.isometry_restrictScalarsStarAlgHom 𝕜 H).norm_map_of_map_zero
      (map_zero _) A
    simpa only [ContinuousLinearMap.restrictScalarsStarAlgHom_apply] using hiso.le.trans hnorm
  intro x hx
  rw [← hsp] at hx
  exact abs_le.1 (by simpa only [Real.norm_eq_abs] using
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le
      (A.restrictScalars ℝ) hx).trans hnorm_real)

/-- Chebyshev operator contraction: for every self-adjoint contraction `A : H →L[𝕜] H` and every
degree `q : ℕ`, `‖clmChebyshevEval A q‖ ≤ 1`. -/
theorem norm_clmChebyshevEval_le_one [CompleteSpace H]
    {A : H →L[𝕜] H} (hA : IsSelfAdjoint A) (hnorm : ‖A‖ ≤ 1) (q : ℕ) :
    ‖clmChebyshevEval A q‖ ≤ 1 := by
  let := InnerProductSpace.rclikeToReal 𝕜 H
  have hA_real : IsSelfAdjoint (A.restrictScalars ℝ) :=
    ContinuousLinearMap.isSelfAdjoint_restrictScalars_iff.2 hA
  have hnorm_real : ‖A.restrictScalars ℝ‖ ≤ 1 := by
    have hiso := (ContinuousLinearMap.isometry_restrictScalarsStarAlgHom 𝕜 H).norm_map_of_map_zero
      (map_zero _) A
    simpa only [ContinuousLinearMap.restrictScalarsStarAlgHom_apply] using hiso.le.trans hnorm
  have hcomm : (clmChebyshevEval A q).restrictScalars ℝ =
      clmChebyshevEval (A.restrictScalars ℝ) q := by
    induction q using Nat.twoStepInduction with
    | zero => rfl
    | one => rfl
    | more q ih1 ih2 =>
      rw [clmChebyshevEval_succ_succ, clmChebyshevEval_succ_succ]
      ext v
      simp only [ContinuousLinearMap.coe_restrictScalars', sub_apply,
        mul_apply_eq_comp, ← ih1, ← ih2]
      rfl
  have hiso_q := (ContinuousLinearMap.isometry_restrictScalarsStarAlgHom 𝕜 H).norm_map_of_map_zero
    (map_zero _) (clmChebyshevEval A q)
  rw [ContinuousLinearMap.restrictScalarsStarAlgHom_apply, hcomm,
    clmChebyshevEval_real_eq_cfc hA_real q] at hiso_q
  rw [← hiso_q]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx_norm : ‖x‖ ≤ 1 :=
    (IsometricContinuousFunctionalCalculus.norm_spectrum_le
      (A.restrictScalars ℝ) hx).trans hnorm_real
  obtain ⟨hx1, hx2⟩ := abs_le.1 (by simpa only [Real.norm_eq_abs] using hx_norm)
  rw [← Real.cos_arccos hx1 hx2, Polynomial.Chebyshev.T_real_cos, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

/-- Uniform Chebyshev operator-norm contraction for `shiftedKernelOpLeft K hK η` when `η ≥ 0`. -/
theorem norm_clmChebyshevEval_shiftedKernelOpLeft_le_one {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂))
    {η : ℝ} (hη : 0 ≤ η) (q : ℕ) :
    ‖clmChebyshevEval (shiftedKernelOpLeft K hK η) q‖ ≤ 1 :=
  norm_clmChebyshevEval_le_one (isSelfAdjoint_shiftedKernelOpLeft K hK η)
    (norm_shiftedKernelOpLeft_le_one K hK hη) q

/-- Uniform Chebyshev operator-norm contraction for `shiftedKernelOpRight K hK η` when `η ≥ 0`. -/
theorem norm_clmChebyshevEval_shiftedKernelOpRight_le_one {Ω₁ Ω₂ ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [Fintype ι]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [SFinite μ₁] [SFinite μ₂]
    (K : ι → Ω₁ → Ω₂ → 𝕜) (hK : ∀ c, MemLp (uncurry (K c)) 2 (μ₁.prod μ₂))
    {η : ℝ} (hη : 0 ≤ η) (q : ℕ) :
    ‖clmChebyshevEval (shiftedKernelOpRight K hK η) q‖ ≤ 1 :=
  norm_clmChebyshevEval_le_one (isSelfAdjoint_shiftedKernelOpRight K hK η)
    (norm_shiftedKernelOpRight_le_one K hK hη) q

end ChebyshevOperator

/-! ### 4. Concrete Rank-One `L²([0, 1]¹)` Continuum Contraction Witness -/

section ContinuumWitness

/-- Concrete single-channel rank-one continuous kernel `K(x, y) = x₀ y₀` on
`[0, 1]¹ × [0, 1]¹`. -/
def continuumWitnessKernel : Fin 1 → C((Fin 1 → I) × (Fin 1 → I), ℝ) :=
  fun _ ↦ ⟨fun p ↦ ((p.1 0 : I) : ℝ) * ((p.2 0 : I) : ℝ), by fun_prop⟩

/-- Pointwise evaluation of `continuumWitnessKernel`. -/
@[simp, grind =]
theorem continuumWitnessKernel_apply (c : Fin 1) (x y : Fin 1 → I) :
    continuumWitnessKernel c (x, y) = ((x 0 : I) : ℝ) * ((y 0 : I) : ℝ) := by
  rfl

private theorem integral_unitCubeOne_eq_interval (f : ℝ → ℝ) :
    ∫ x : Fin 1 → I, f ((x 0 : I) : ℝ) ∂(unitCubeMeasure 1) = ∫ t in (0 : ℝ)..1, f t := by
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) I)
      (unitCubeMeasure 1) (volume : Measure I) := by
    rw [unitCubeMeasure_eq_volume]
    exact volume_preserving_funUnique (Fin 1) I
  have heq : (fun x : Fin 1 → I ↦ f ((x 0 : I) : ℝ)) =
      fun x : Fin 1 → I ↦ f ((MeasurableEquiv.funUnique (Fin 1) I x : I) : ℝ) := by
    ext x
    simp [MeasurableEquiv.funUnique]
  rw [heq, hmp.integral_comp' (g := fun t : I ↦ f (t : ℝ)),
    TauCeti.intervalIntegral_eq_integral_unitInterval]

private theorem integral_unitCubeOne_sq :
    ∫ x : Fin 1 → I, ((x 0 : I) : ℝ) ^ 2 ∂(unitCubeMeasure 1) = 1 / 3 := by
  rw [integral_unitCubeOne_eq_interval (fun t : ℝ ↦ t ^ 2), integral_pow]
  norm_num

private theorem integral_unitCubeOne_id :
    ∫ x : Fin 1 → I, ((x 0 : I) : ℝ) ∂(unitCubeMeasure 1) = 1 / 2 := by
  rw [integral_unitCubeOne_eq_interval (fun t : ℝ ↦ t)]
  have h1 : ∫ t in (0 : ℝ)..1, t = ∫ t in (0 : ℝ)..1, t ^ 1 := by simp
  rw [h1, integral_pow]
  norm_num

private theorem integral_unitCubeOne_linear_mul (a b : ℝ) :
    ∫ x : Fin 1 → I, (a * ((x 0 : I) : ℝ) - b) * ((x 0 : I) : ℝ) ∂(unitCubeMeasure 1) =
      a / 3 - b / 2 := by
  have hi1 : Integrable (fun x : Fin 1 → I ↦ a * ((x 0 : I) : ℝ) ^ 2) (unitCubeMeasure 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun x : Fin 1 → I ↦ b * ((x 0 : I) : ℝ)) (unitCubeMeasure 1) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.of_compactSpace _)
  have hfn : (fun x : Fin 1 → I ↦ (a * ((x 0 : I) : ℝ) - b) * ((x 0 : I) : ℝ)) =
      fun x : Fin 1 → I ↦ a * ((x 0 : I) : ℝ) ^ 2 - b * ((x 0 : I) : ℝ) :=
    funext fun x ↦ by ring
  rw [hfn, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
    integral_unitCubeOne_sq, integral_unitCubeOne_id]
  ring

/-- Exact `L²` energy `E(K) = 1 / 9` for `continuumWitnessKernel`. -/
theorem continuumWitness_kernelEnergy_eq :
    kernelEnergy (unitCubeMeasure 1) (unitCubeMeasure 1)
      (fun c x y ↦ continuumWitnessKernel c (x, y)) = 1 / 9 := by
  have hK := fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (continuumWitnessKernel c)
  rw [kernelEnergy_eq_sum_integral_prod hK, Fin.sum_univ_one]
  have hinner : ∀ x : Fin 1 → I,
      ∫ y : Fin 1 → I, ‖continuumWitnessKernel 0 (x, y)‖ ^ 2 ∂(unitCubeMeasure 1) =
        ((x 0 : I) : ℝ) ^ 2 * (1 / 3) := fun x ↦ by
    have hfun : (fun y : Fin 1 → I ↦ ‖continuumWitnessKernel 0 (x, y)‖ ^ 2) =
        fun y : Fin 1 → I ↦ ((x 0 : I) : ℝ) ^ 2 * ((y 0 : I) : ℝ) ^ 2 := funext fun y ↦ by
      simp only [continuumWitnessKernel_apply, Real.norm_eq_abs, sq_abs]
      ring
    rw [hfun, integral_const_mul, integral_unitCubeOne_sq]
  simp_rw [hinner, integral_mul_const, integral_unitCubeOne_sq]
  norm_num

/-- Non-degenerate spectral action and exact unit-norm Chebyshev contraction
`‖clmChebyshevEval (shiftedKernelOpLeft K hK 0) q‖ = 1` for `continuumWitnessKernel` on
`Lp ℝ 2 (unitCubeMeasure 1)`, witnessed by two orthogonal eigenfunctions with eigenvalues `+1`
and `-1`. -/
theorem continuumWitness_action_and_contraction (q : ℕ) :
    ∃ φ₁ φ₂ : Lp ℝ 2 (unitCubeMeasure 1),
      φ₁ ≠ 0 ∧ φ₂ ≠ 0 ∧ ⟪φ₁, φ₂⟫_ℝ = 0 ∧
      clmChebyshevEval (shiftedKernelOpLeft
        (fun c x y ↦ continuumWitnessKernel c (x, y))
        (fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (continuumWitnessKernel c)) 0) q φ₁ = φ₁ ∧
      clmChebyshevEval (shiftedKernelOpLeft
        (fun c x y ↦ continuumWitnessKernel c (x, y))
        (fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (continuumWitnessKernel c)) 0) q φ₂ =
        ((-1 : ℝ) ^ q) • φ₂ ∧
      ‖clmChebyshevEval (shiftedKernelOpLeft
        (fun c x y ↦ continuumWitnessKernel c (x, y))
        (fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (continuumWitnessKernel c)) 0) q‖ = 1 := by
  let μ := unitCubeMeasure 1
  let K_fn : Fin 1 → (Fin 1 → I) → (Fin 1 → I) → ℝ :=
    fun c x y ↦ continuumWitnessKernel c (x, y)
  have hK := fun c ↦ memLp_continuousMap_cube (p := 2) 1 1 (continuumWitnessKernel c)
  let f₁ : (Fin 1 → I) → ℝ := fun x ↦ ((x 0 : I) : ℝ)
  let f₂ : (Fin 1 → I) → ℝ := fun x ↦ ((x 0 : I) : ℝ) - 2 / 3
  have hf₁_mem : MemLp f₁ 2 μ :=
    Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hf₂_mem : MemLp f₂ 2 μ :=
    Continuous.memLp_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  let φ₁ : Lp ℝ 2 μ := hf₁_mem.toLp f₁
  let φ₂ : Lp ℝ 2 μ := hf₂_mem.toLp f₂
  have hφ₁_ae : φ₁ =ᵐ[μ] f₁ := MemLp.coeFn_toLp hf₁_mem
  have hφ₂_ae : φ₂ =ᵐ[μ] f₂ := MemLp.coeFn_toLp hf₂_mem
  have hinner_eq : ∀ (u v : Lp ℝ 2 μ) (gu gv : (Fin 1 → I) → ℝ),
      u =ᵐ[μ] gu → v =ᵐ[μ] gv → ⟪u, v⟫_ℝ = ∫ x : Fin 1 → I, gu x * gv x ∂μ := by
    intro u v gu gv hu hv
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu, hv] with x hx1 hx2
    rw [hx1, hx2]
    simp [mul_comm]
  have hφ₁_ne : φ₁ ≠ 0 := by
    intro h0
    have hsq : ‖φ₁‖ ^ 2 = ∫ x : Fin 1 → I, f₁ x * f₁ x ∂μ := by
      rw [← real_inner_self_eq_norm_sq, hinner_eq φ₁ φ₁ f₁ f₁ hφ₁_ae hφ₁_ae]
    have hval : ∫ x : Fin 1 → I, f₁ x * f₁ x ∂μ = 1 / 3 := by
      simpa [f₁, sq] using integral_unitCubeOne_sq
    rw [h0, norm_zero, zero_pow two_ne_zero, hval] at hsq
    norm_num at hsq
  have hφ₂_ne : φ₂ ≠ 0 := by
    intro h0
    have hsq : ‖φ₂‖ ^ 2 = ∫ x : Fin 1 → I, f₂ x * f₂ x ∂μ := by
      rw [← real_inner_self_eq_norm_sq, hinner_eq φ₂ φ₂ f₂ f₂ hφ₂_ae hφ₂_ae]
    have hval : ∫ x : Fin 1 → I, f₂ x * f₂ x ∂μ = 1 / 9 := by
      have hfn : (fun x : Fin 1 → I ↦ f₂ x * f₂ x) =
          fun x : Fin 1 → I ↦ ((1 * ((x 0 : I) : ℝ) - 4 / 3) * ((x 0 : I) : ℝ)) + 4 / 9 :=
        funext fun x ↦ by simp [f₂]; ring
      have hi1 : Integrable
          (fun x : Fin 1 → I ↦ (1 * ((x 0 : I) : ℝ) - 4 / 3) * ((x 0 : I) : ℝ)) μ :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _)
      rw [hfn, integral_add hi1 (integrable_const _), integral_unitCubeOne_linear_mul]
      simp [μ]
      norm_num
    rw [h0, norm_zero, zero_pow two_ne_zero, hval] at hsq
    norm_num at hsq
  have horth : ⟪φ₁, φ₂⟫_ℝ = 0 := by
    rw [hinner_eq φ₁ φ₂ f₁ f₂ hφ₁_ae hφ₂_ae]
    have hfn : (fun x : Fin 1 → I ↦ f₁ x * f₂ x) =
        fun x : Fin 1 → I ↦ (1 * ((x 0 : I) : ℝ) - 2 / 3) * ((x 0 : I) : ℝ) :=
      funext fun x ↦ by simp [f₁, f₂]; ring
    rw [hfn, integral_unitCubeOne_linear_mul]
    norm_num
  have hGL_act : ∀ (ψ : Lp ℝ 2 μ) (g : (Fin 1 → I) → ℝ), ψ =ᵐ[μ] g →
      channelLeftGramOp K_fn hK ψ =ᵐ[μ]
        fun x : Fin 1 → I ↦
          ((1 / 3 : ℝ) * ∫ x' : Fin 1 → I, ((x' 0 : I) : ℝ) * g x' ∂μ) * ((x 0 : I) : ℝ) := by
    intro ψ g hψg
    rw [channelLeftGramOp_eq_hilleTamarkinTwoCLM K_fn hK]
    refine (coeFn_hilleTamarkinTwoCLM (leftGramKernel μ K_fn)
      (memLp_leftGramKernel K_fn hK) ψ).trans (.of_forall fun x ↦ ?_)
    have hker : ∀ x' : Fin 1 → I,
        leftGramKernel μ K_fn x x' = (1 / 3 : ℝ) * ((x 0 : I) : ℝ) * ((x' 0 : I) : ℝ) :=
      fun x' ↦ by
        rw [leftGramKernel_apply, Fin.sum_univ_one]
        have hfn : (fun y : Fin 1 → I ↦ K_fn 0 x y * star (K_fn 0 x' y)) =
            fun y : Fin 1 → I ↦ (((x 0 : I) : ℝ) * ((x' 0 : I) : ℝ)) * ((y 0 : I) : ℝ) ^ 2 :=
          funext fun y ↦ by simp [K_fn]; ring
        rw [hfn, integral_const_mul, integral_unitCubeOne_sq]
        ring
    have hae_mul : (fun x' : Fin 1 → I ↦ leftGramKernel μ K_fn x x' * ψ x') =ᵐ[μ]
        fun x' : Fin 1 → I ↦ ((1 / 3 : ℝ) * ((x 0 : I) : ℝ)) * (((x' 0 : I) : ℝ) * g x') := by
      filter_upwards [hψg] with x' hx'
      rw [hker x', hx']
      ring
    dsimp only [μ]
    rw [integral_congr_ae hae_mul, integral_const_mul]
    ring
  have hA1 : shiftedKernelOpLeft K_fn hK 0 φ₁ = φ₁ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub ((2 : ℝ) • traceNormKernelOpLeft K_fn hK 0 φ₁) φ₁,
      Lp.coeFn_smul (2 : ℝ) (traceNormKernelOpLeft K_fn hK 0 φ₁),
      Lp.coeFn_smul (RCLike.ofReal (K := ℝ)
        ((kernelEnergy (unitCubeMeasure 1) (unitCubeMeasure 1) K_fn + 0 : ℝ)⁻¹))
        (channelLeftGramOp K_fn hK φ₁),
      hGL_act φ₁ f₁ hφ₁_ae, hφ₁_ae] with x hsub hsm1 hsm2 hGL hx1
    rw [shiftedKernelOpLeft_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      hsub, Pi.sub_apply, hsm1, Pi.smul_apply, traceNormKernelOpLeft_def, smul_apply,
      hsm2, Pi.smul_apply, hGL, hx1]
    dsimp only [K_fn, f₁]
    rw [continuumWitness_kernelEnergy_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, add_zero]
    have hsq : ∫ x' : Fin 1 → I, ((x' 0 : I) : ℝ) * ((x' 0 : I) : ℝ) ∂(unitCubeMeasure 1) =
        1 / 3 := by
      simpa only [sq] using integral_unitCubeOne_sq
    rw [hsq]
    ring
  have hA2 : shiftedKernelOpLeft K_fn hK 0 φ₂ = -φ₂ := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub ((2 : ℝ) • traceNormKernelOpLeft K_fn hK 0 φ₂) φ₂,
      Lp.coeFn_smul (2 : ℝ) (traceNormKernelOpLeft K_fn hK 0 φ₂),
      Lp.coeFn_smul (RCLike.ofReal (K := ℝ)
        ((kernelEnergy (unitCubeMeasure 1) (unitCubeMeasure 1) K_fn + 0 : ℝ)⁻¹))
        (channelLeftGramOp K_fn hK φ₂),
      hGL_act φ₂ f₂ hφ₂_ae, Lp.coeFn_neg φ₂] with x hsub hsm1 hsm2 hGL hneg
    rw [shiftedKernelOpLeft_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
      hsub, Pi.sub_apply, hsm1, Pi.smul_apply, traceNormKernelOpLeft_def, smul_apply,
      hsm2, Pi.smul_apply, hGL, hneg]
    dsimp only [K_fn]
    rw [continuumWitness_kernelEnergy_eq]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_eq_mul, add_zero]
    have hzero : ∫ x' : Fin 1 → I, ((x' 0 : I) : ℝ) * f₂ x' ∂(unitCubeMeasure 1) = 0 := by
      have hfn : (fun x' : Fin 1 → I ↦ ((x' 0 : I) : ℝ) * f₂ x') =
          fun x' : Fin 1 → I ↦ (1 * ((x' 0 : I) : ℝ) - 2 / 3) * ((x' 0 : I) : ℝ) :=
        funext fun x' ↦ by simp [f₂]; ring
      rw [hfn, integral_unitCubeOne_linear_mul]
      norm_num
    rw [hzero, Pi.neg_apply]
    ring
  have hTq1 : ∀ r : ℕ, clmChebyshevEval (shiftedKernelOpLeft K_fn hK 0) r φ₁ = φ₁ := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hA1
    | more k ih1 ih2 =>
      rw [clmChebyshevEval_succ_succ, sub_apply, mul_apply_eq_comp, ih2, ih1]
      have h2 : (2 * shiftedKernelOpLeft K_fn hK 0) φ₁ = (2 : ℝ) • φ₁ := by
        simp [two_mul, two_smul, hA1]
      rw [h2, two_smul, add_sub_cancel_right]
  have hTq2 : ∀ r : ℕ,
      clmChebyshevEval (shiftedKernelOpLeft K_fn hK 0) r φ₂ = ((-1 : ℝ) ^ r) • φ₂ := by
    intro r
    induction r using Nat.twoStepInduction with
    | zero => simp
    | one => simpa using hA2
    | more k ih1 ih2 =>
      rw [clmChebyshevEval_succ_succ, sub_apply, mul_apply_eq_comp, ih2, ih1]
      have h2 : (2 * shiftedKernelOpLeft K_fn hK 0) (((-1 : ℝ) ^ (k + 1)) • φ₂) =
          (2 : ℝ) • (((-1 : ℝ) ^ (k + 1)) • (-φ₂)) := by
        simp [two_mul, two_smul, map_smul, hA2]
      rw [h2, smul_neg, smul_neg, smul_smul, ← neg_smul, ← sub_smul]
      congr 1
      ring
  have hnorm_eq : ‖clmChebyshevEval (shiftedKernelOpLeft K_fn hK 0) q‖ = 1 := by
    refine le_antisymm (norm_clmChebyshevEval_shiftedKernelOpLeft_le_one K_fn hK le_rfl q) ?_
    have hle := (clmChebyshevEval (shiftedKernelOpLeft K_fn hK 0) q).le_opNorm φ₁
    rw [hTq1 q] at hle
    exact le_of_mul_le_mul_right (by simpa using hle) (norm_pos_iff.2 hφ₁_ne)
  exact ⟨φ₁, φ₂, hφ₁_ne, hφ₂_ne, horth, hTq1 q, hTq2 q, hnorm_eq⟩

end ContinuumWitness

end Papers.arxiv_2608_18522

end
