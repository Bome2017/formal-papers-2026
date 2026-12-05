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

public import PaperLib.Analysis.OperatorSpace.Defs
public import PaperLib.NumericalAnalysis.Quadrature.CubeMidpoint
public import Papers.arxiv_2608_18522.BilateralFilter

import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Uniform Quadrature Weight Cancellation and Regularization Stability

Establishes exact uniform quadrature weight cancellation identities and spectral-norm perturbation
bounds for regularized trace-normalized left and right multi-channel Gramian matrices, together
with the discrete GCNO quadrature cancellation theorem and a concrete non-degenerate `Fin 2`
witness.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `sampledKernelMatrix`, `quadratureWeightedMatrix`: point-sampled and uniform quadrature-weighted
  discrete kernel matrices on finite node tuples.
- `traceNormOp_channelLeftGram_quadrature_eq`, `traceNormOp_channelLeftGram_quadrature_eq_inv`,
  `traceNormOp_channelLeftGram_quadrature_zero`,
  `l2OpNorm_traceNormOp_channelLeftGram_sub_zero_le`: exact quadrature weight cancellation and
  Euclidean spectral-norm regularization perturbation bound for `channelLeftGram`.
- `traceNormOp_channelRightGram_quadrature_eq`, `traceNormOp_channelRightGram_quadrature_eq_inv`,
  `traceNormOp_channelRightGram_quadrature_zero`,
  `l2OpNorm_traceNormOp_channelRightGram_sub_zero_le`: symmetric quadrature weight cancellation
  and spectral-norm perturbation bound for `channelRightGram`.
- `gcno_quadrature_weight_cancellation`: unified cancellation theorem for `gcnoNormalizedGramR`,
  `gcnoNormalizedGramT`, `gcnoShiftedOpR`, `gcnoShiftedOpT`, and `gcnoLinearCore` on uniform
  samplings of `[0, 1]¹ × [0, 1]¹`.
- `gcno_quadrature_cancellation_fin_two_witness`: concrete non-degenerate `Fin 2 × Fin 2` witness
  showing exact Gramian invariance and `2`-fold rescaling of `gcnoLinearCore`.

## Source correspondence

Formalizes the uniform quadrature weight cancellation analysis of `arXiv:2608.18522v1`:

- `Sections/Appendix_B.tex`
  (`\label{app:gcno_operator_characterization}`, lines 301–312):
  `traceNormOp_channelLeftGram_quadrature_eq`, `traceNormOp_channelLeftGram_quadrature_zero`,
  `l2OpNorm_traceNormOp_channelLeftGram_sub_zero_le`,
  `traceNormOp_channelRightGram_quadrature_eq`, `traceNormOp_channelRightGram_quadrature_zero`,
  `l2OpNorm_traceNormOp_channelRightGram_sub_zero_le`, `gcno_quadrature_weight_cancellation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix InnerProductSpace unitInterval

namespace Papers.arxiv_2608_18522

open MeasureTheory Quadrature Matrix

/-! ### 1. Polymorphic Multi-Channel Quadrature Weight Cancellation -/

section SampledMatrices

/-- Matrix of point-sampled kernel evaluations `(K_c(x_i, y_j))_{i, j}` on finite node tuples
`x : Fin N₁ → Ω₁` and `y : Fin N₂ → Ω₂`. -/
def sampledKernelMatrix {Ω₁ Ω₂ 𝕜 ι : Type*} {N₁ N₂ : ℕ} (K : ι → Ω₁ → Ω₂ → 𝕜)
    (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) : ι → Matrix (Fin N₁) (Fin N₂) 𝕜 :=
  fun c i j ↦ K c (x i) (y j)

/-- Definitional expansion of `sampledKernelMatrix`. -/
theorem sampledKernelMatrix_def {Ω₁ Ω₂ 𝕜 ι : Type*} {N₁ N₂ : ℕ} (K : ι → Ω₁ → Ω₂ → 𝕜)
    (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) :
    sampledKernelMatrix K x y = fun c i j ↦ K c (x i) (y j) := by rfl

/-- Entrywise evaluation of `sampledKernelMatrix`. -/
@[simp, grind =]
theorem sampledKernelMatrix_apply {Ω₁ Ω₂ 𝕜 ι : Type*} {N₁ N₂ : ℕ} (K : ι → Ω₁ → Ω₂ → 𝕜)
    (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) (c : ι) (i : Fin N₁) (j : Fin N₂) :
    sampledKernelMatrix K x y c i j = K c (x i) (y j) := by rfl

/-- Quadrature-weighted discrete kernel matrix `√(Δ₁ Δ₂) • sampledKernelMatrix K x y` associated
with uniform quadrature weights `Δ₁ = μ₁(Ω₁) / N₁` and `Δ₂ = μ₂(Ω₂) / N₂`. -/
def quadratureWeightedMatrix {Ω₁ Ω₂ 𝕜 ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [RCLike 𝕜] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {N₁ N₂ : ℕ}
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) :
    ι → Matrix (Fin N₁) (Fin N₂) 𝕜 :=
  fun c ↦ ((Real.sqrt ((μ₁.real Set.univ / N₁) * (μ₂.real Set.univ / N₂)) : ℝ) : 𝕜) •
    sampledKernelMatrix K x y c

/-- Definitional expansion of `quadratureWeightedMatrix`. -/
theorem quadratureWeightedMatrix_def {Ω₁ Ω₂ 𝕜 ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    [RCLike 𝕜] (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {N₁ N₂ : ℕ}
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) (c : ι) :
    quadratureWeightedMatrix μ₁ μ₂ K x y c =
      ((Real.sqrt ((μ₁.real Set.univ / N₁) * (μ₂.real Set.univ / N₂)) : ℝ) : 𝕜) •
        sampledKernelMatrix K x y c := by rfl

/-- Entrywise evaluation of `quadratureWeightedMatrix`. -/
@[simp, grind =]
theorem quadratureWeightedMatrix_apply {Ω₁ Ω₂ 𝕜 ι : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [RCLike 𝕜]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {N₁ N₂ : ℕ}
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂)
    (c : ι) (i : Fin N₁) (j : Fin N₂) :
    quadratureWeightedMatrix μ₁ μ₂ K x y c i j =
      ((Real.sqrt ((μ₁.real Set.univ / N₁) * (μ₂.real Set.univ / N₂)) : ℝ) : 𝕜) *
        K c (x i) (y j) := by rfl

end SampledMatrices

section QuadratureCancellation

variable {Ω₁ Ω₂ 𝕜 ι : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [RCLike 𝕜] [Fintype ι]

private theorem trace_eq_ofReal_re_of_isHermitian {m : Type*} [Fintype m]
    {M : Matrix m m 𝕜} (hM : M.IsHermitian) : M.trace = ((RCLike.re M.trace : ℝ) : 𝕜) := by
  rw [trace, map_sum, RCLike.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hii : star (M i i) = M i i := hM.apply i i
  rw [RCLike.star_def, RCLike.conj_eq_iff_re] at hii
  exact hii.symm

private theorem re_inner_channelLeftGram_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (K : ι → Matrix m n 𝕜) (v : EuclideanSpace 𝕜 m) :
    0 ≤ RCLike.re ⟪v, (channelLeftGram K).toEuclideanLin v⟫_𝕜 := by
  have hinner : ⟪v, (channelLeftGram K).toEuclideanLin v⟫_𝕜 =
      ∑ c : ι, ∑ k : n, ((‖∑ i : m, star (v.ofLp i) * K c i k‖ ^ 2 : ℝ) : 𝕜) := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply']
    have hswap : ∀ i : m,
        star (v.ofLp i) * ((channelLeftGram K).toEuclideanLin v).ofLp i =
          ∑ c : ι, ∑ k : n, (star (v.ofLp i) * K c i k) * (star (K c · k) ⬝ᵥ v.ofLp) := fun i ↦ by
      rw [toLpLin_apply]
      simp only [mulVec, dotProduct, channelLeftGram_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact show star (v.ofLp i) * (K c i k * star (K c j k) * v.ofLp j) =
        star (v.ofLp i) * K c i k * (star (K c j k) * v.ofLp j) by ring
    calc ∑ i : m, star (v.ofLp i) * ((channelLeftGram K).toEuclideanLin v).ofLp i
        = ∑ i : m, ∑ c : ι, ∑ k : n,
            (star (v.ofLp i) * K c i k) * (star (K c · k) ⬝ᵥ v.ofLp) :=
          Finset.sum_congr rfl fun i _ ↦ hswap i
      _ = ∑ c : ι, ∑ k : n, ∑ i : m,
            (star (v.ofLp i) * K c i k) * (star (K c · k) ⬝ᵥ v.ofLp) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ c : ι, ∑ k : n,
            (∑ i : m, star (v.ofLp i) * K c i k) * (star (K c · k) ⬝ᵥ v.ofLp) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            (Finset.sum_mul _ _ _).symm
      _ = ∑ c : ι, ∑ k : n, ((‖∑ i : m, star (v.ofLp i) * K c i k‖ ^ 2 : ℝ) : 𝕜) := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hconj : star (K c · k) ⬝ᵥ v.ofLp =
              star (∑ i : m, star (v.ofLp i) * K c i k) := by
            simp [dotProduct, star_sum, star_mul, mul_comm]
          rw [hconj, RCLike.star_def, RCLike.mul_conj]
          push_cast
          rfl
  rw [hinner]
  simp_rw [map_sum, RCLike.ofReal_re]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private theorem channelLeftGram_scaled_eq {N₁ N₂ : ℕ} {Δ₁ Δ₂ : ℝ} (hΔ : 0 ≤ Δ₁ * Δ₂)
    (K_mat : ι → Matrix (Fin N₁) (Fin N₂) 𝕜) :
    channelLeftGram (fun c ↦ ((Real.sqrt (Δ₁ * Δ₂) : ℝ) : 𝕜) • K_mat c) =
      ((Δ₁ * Δ₂ : ℝ) : 𝕜) • channelLeftGram K_mat := by
  have hsmul := channelLeftGram_smul (m := Fin N₁) (n := Fin N₂) (ι := ι)
    ((Real.sqrt (Δ₁ * Δ₂) : ℝ) : 𝕜) K_mat
  have ha : ((Real.sqrt (Δ₁ * Δ₂) : ℝ) : 𝕜) * star ((Real.sqrt (Δ₁ * Δ₂) : ℝ) : 𝕜) =
      ((Δ₁ * Δ₂ : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, Real.mul_self_sqrt hΔ]
  simpa only [Pi.smul_def, ha] using hsmul

/-- Exact quadrature weight cancellation identity for the regularized trace-normalized left
channel Gramian, expressed via the trace of `channelLeftGram (quadratureWeightedMatrix ...)`. -/
theorem traceNormOp_channelLeftGram_quadrature_eq
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) (ε : ℝ) :
    traceNormOp (channelLeftGram (sampledKernelMatrix K x y)) ε =
      ((RCLike.re (channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace +
          μ₁.real Set.univ * (μ₂.real Set.univ / N₂) * ε : ℝ)⁻¹ : 𝕜) •
        (channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y) +
          (((μ₁.real Set.univ / N₁) * (μ₂.real Set.univ / N₂) * ε : ℝ) : 𝕜) •
            (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)) := by
  set Δ₁ : ℝ := μ₁.real Set.univ / N₁
  set Δ₂ : ℝ := μ₂.real Set.univ / N₂
  set K_mat := sampledKernelMatrix K x y
  set X_mat := quadratureWeightedMatrix μ₁ μ₂ K x y
  have hN₁R : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have hN₂R : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
  have hΔ : 0 < Δ₁ * Δ₂ := mul_pos (div_pos hμ₁ hN₁R) (div_pos hμ₂ hN₂R)
  have hGX : channelLeftGram X_mat = ((Δ₁ * Δ₂ : ℝ) : 𝕜) • channelLeftGram K_mat :=
    channelLeftGram_scaled_eq hΔ.le K_mat
  have htrX := trace_eq_ofReal_re_of_isHermitian (isHermitian_channelLeftGram X_mat)
  have hGK : channelLeftGram K_mat = (((Δ₁ * Δ₂)⁻¹ : ℝ) : 𝕜) • channelLeftGram X_mat := by
    rw [hGX, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hΔ.ne', RCLike.ofReal_one, one_smul]
  have hM₁ : (N₁ : ℝ) * Δ₁ = μ₁.real Set.univ := mul_div_cancel₀ _ hN₁R.ne'
  have hreal : (Δ₁ * Δ₂)⁻¹ * RCLike.re (channelLeftGram X_mat).trace + ε * (N₁ : ℝ) =
      (Δ₁ * Δ₂)⁻¹ * (RCLike.re (channelLeftGram X_mat).trace + μ₁.real Set.univ * Δ₂ * ε) := by
    have hM₁' : μ₁.real Set.univ * Δ₂ * ε = (Δ₁ * Δ₂) * (ε * (N₁ : ℝ)) := by
      rw [← hM₁]; ring
    rw [hM₁', mul_add, ← mul_assoc, inv_mul_cancel₀ hΔ.ne', one_mul]
  have htrK : (channelLeftGram K_mat + (ε : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)).trace =
      (((Δ₁ * Δ₂)⁻¹ * (RCLike.re (channelLeftGram X_mat).trace +
        μ₁.real Set.univ * Δ₂ * ε) : ℝ) : 𝕜) := by
    rw [trace_add, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, hGK, trace_smul,
      smul_eq_mul]
    conv_lhs => rw [htrX]
    rw [← RCLike.ofReal_natCast, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add,
      hreal]
  rw [traceNormOp_def, htrK, ← RCLike.ofReal_inv, mul_inv, inv_inv,
    mul_comm (Δ₁ * Δ₂ : ℝ) _, RCLike.ofReal_mul, ← smul_smul, smul_add, ← hGX, smul_smul,
    ← RCLike.ofReal_mul, RCLike.ofReal_inv]

/-- Equivalent rescaled form of `traceNormOp_channelLeftGram_quadrature_eq` retaining inverse step
size `(μ₁(Ω₁) / N₁)⁻¹` in numerator and denominator. -/
theorem traceNormOp_channelLeftGram_quadrature_eq_inv
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) (ε : ℝ) :
    traceNormOp (channelLeftGram (sampledKernelMatrix K x y)) ε =
      (((μ₁.real Set.univ / N₁)⁻¹ *
          RCLike.re (channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace +
        N₁ * (μ₂.real Set.univ / N₂) * ε : ℝ)⁻¹ : 𝕜) •
        ((((μ₁.real Set.univ / N₁)⁻¹ : ℝ) : 𝕜) •
            channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y) +
          (((μ₂.real Set.univ / N₂) * ε : ℝ) : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)) := by
  have hN₁R : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have hΔ₁ : 0 < μ₁.real Set.univ / N₁ := div_pos hμ₁ hN₁R
  rw [traceNormOp_channelLeftGram_quadrature_eq μ₁ μ₂ hμ₁ hμ₂ hN₁ hN₂ K x y ε]
  set Δ₁ : ℝ := μ₁.real Set.univ / N₁
  set Δ₂ : ℝ := μ₂.real Set.univ / N₂
  set X_mat := quadratureWeightedMatrix μ₁ μ₂ K x y
  have hM₁ : μ₁.real Set.univ = N₁ * Δ₁ := (mul_div_cancel₀ _ hN₁R.ne').symm
  have hden : (Δ₁⁻¹ * RCLike.re (channelLeftGram X_mat).trace + N₁ * Δ₂ * ε)⁻¹ =
      Δ₁ * (RCLike.re (channelLeftGram X_mat).trace + μ₁.real Set.univ * Δ₂ * ε)⁻¹ := by
    calc (Δ₁⁻¹ * RCLike.re (channelLeftGram X_mat).trace + N₁ * Δ₂ * ε)⁻¹
        = (Δ₁⁻¹ * RCLike.re (channelLeftGram X_mat).trace + (Δ₁⁻¹ * Δ₁) * N₁ * Δ₂ * ε)⁻¹ := by
          rw [inv_mul_cancel₀ hΔ₁.ne', one_mul]
      _ = (Δ₁⁻¹ * (RCLike.re (channelLeftGram X_mat).trace + (N₁ * Δ₁) * Δ₂ * ε))⁻¹ := by
          congr 1; ring
      _ = Δ₁ * (RCLike.re (channelLeftGram X_mat).trace + μ₁.real Set.univ * Δ₂ * ε)⁻¹ := by
          rw [← hM₁, mul_inv, inv_inv]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  rw [← RCLike.ofReal_inv, ← RCLike.ofReal_inv, hden]
  simp only [RCLike.ofReal_mul, RCLike.ofReal_inv]
  have hinv : (Δ₁ : 𝕜) * (Δ₁ : 𝕜)⁻¹ = 1 := mul_inv_cancel₀ (RCLike.ofReal_ne_zero.2 hΔ₁.ne')
  let invDen : 𝕜 := (RCLike.re (channelLeftGram X_mat).trace + μ₁.real Set.univ * Δ₂ * ε : ℝ)
  let Iij : 𝕜 := (1 : Matrix (Fin N₁) (Fin N₁) 𝕜) i j
  calc invDen⁻¹ * (channelLeftGram X_mat i j + (Δ₁ : 𝕜) * (Δ₂ : 𝕜) * (ε : 𝕜) * Iij)
      = invDen⁻¹ * ((channelLeftGram X_mat i j * ((Δ₁ : 𝕜) * (Δ₁ : 𝕜)⁻¹)) +
          (Δ₁ : 𝕜) * (Δ₂ : 𝕜) * (ε : 𝕜) * Iij) := by rw [hinv, mul_one]
    _ = (Δ₁ : 𝕜) * invDen⁻¹ *
          ((Δ₁ : 𝕜)⁻¹ * channelLeftGram X_mat i j + (Δ₂ : 𝕜) * (ε : 𝕜) * Iij) := by ring

/-- At `ε = 0`, quadrature weights cancel identically in `traceNormOp (channelLeftGram ...)`. -/
theorem traceNormOp_channelLeftGram_quadrature_zero
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) :
    traceNormOp (channelLeftGram (sampledKernelMatrix K x y)) 0 =
      traceNormOp (channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y)) 0 := by
  rw [traceNormOp_channelLeftGram_quadrature_eq μ₁ μ₂ hμ₁ hμ₂ hN₁ hN₂ K x y 0]
  have htrX := trace_eq_ofReal_re_of_isHermitian
    (isHermitian_channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y))
  simp only [mul_zero, add_zero, RCLike.ofReal_zero, zero_smul, traceNormOp_def]
  conv_rhs => rw [htrX]

/-- Euclidean spectral-norm perturbation bound between `ε ≥ 0` and `ε = 0` for
`traceNormOp (channelLeftGram (sampledKernelMatrix K x y))`. -/
theorem l2OpNorm_traceNormOp_channelLeftGram_sub_zero_le
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) {ε : ℝ} (hε : 0 ≤ ε)
    (htr : 0 < RCLike.re (channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace) :
    l2OpNorm (traceNormOp (channelLeftGram (sampledKernelMatrix K x y)) ε -
        traceNormOp (channelLeftGram (sampledKernelMatrix K x y)) 0) ≤
      (μ₁.real Set.univ * μ₂.real Set.univ * ε) /
        (N₂ * RCLike.re (channelLeftGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace +
          μ₁.real Set.univ * μ₂.real Set.univ * ε) := by
  open scoped Matrix.Norms.L2Operator in
  let Δ₁ : ℝ := μ₁.real Set.univ / N₁
  let Δ₂ : ℝ := μ₂.real Set.univ / N₂
  let K_mat := sampledKernelMatrix K x y
  let X_mat := quadratureWeightedMatrix μ₁ μ₂ K x y
  change ‖traceNormOp (channelLeftGram K_mat) ε - traceNormOp (channelLeftGram K_mat) 0‖ ≤ _
  have hN₁R : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
  have hN₂R : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
  have hΔ : 0 < Δ₁ * Δ₂ := mul_pos (div_pos hμ₁ hN₁R) (div_pos hμ₂ hN₂R)
  let G := channelLeftGram K_mat
  have hGX : channelLeftGram X_mat = ((Δ₁ * Δ₂ : ℝ) : 𝕜) • G :=
    channelLeftGram_scaled_eq hΔ.le K_mat
  have hG_herm : G.IsHermitian := isHermitian_channelLeftGram K_mat
  let T : ℝ := RCLike.re G.trace
  have hT_eq : RCLike.re (channelLeftGram X_mat).trace = (Δ₁ * Δ₂) * T := by
    rw [hGX, trace_smul, smul_eq_mul, RCLike.re_ofReal_mul]
  have hT_pos : 0 < T := (mul_pos_iff_of_pos_left hΔ).1 (hT_eq ▸ htr)
  have hG_tr : G.trace = (T : 𝕜) := trace_eq_ofReal_re_of_isHermitian hG_herm
  have hden_pos : 0 < T + N₁ * ε := by positivity
  let M : Matrix (Fin N₁) (Fin N₁) 𝕜 :=
    (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜) - traceNormOp G 0
  have hdiff : traceNormOp G ε - traceNormOp G 0 = (((N₁ * ε) / (T + N₁ * ε) : ℝ) : 𝕜) • M := by
    have htr_eps : (G + (ε : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)).trace =
        (T : 𝕜) + (N₁ : 𝕜) * (ε : 𝕜) := by
      rw [trace_add, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin, hG_tr, mul_comm]
    have htr_zero : (G + (0 : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)).trace = (T : 𝕜) := by
      simp [hG_tr]
    rw [traceNormOp_def, traceNormOp_def, htr_eps]
    ext i j
    simp only [M, traceNormOp_def, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul, RCLike.ofReal_mul, RCLike.ofReal_div,
      RCLike.ofReal_add, RCLike.ofReal_natCast, RCLike.ofReal_inv, RCLike.ofReal_zero]
    rw [htr_zero]
    have hT_ne : (T : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 hT_pos.ne'
    have hden_ne : (T : 𝕜) + (N₁ : 𝕜) * (ε : 𝕜) ≠ 0 := by
      rw [← RCLike.ofReal_natCast, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
      exact RCLike.ofReal_ne_zero.2 hden_pos.ne'
    have hN₁_ne : (N₁ : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN₁.ne'
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, mul_one]
      field_simp
      ring
    · simp only [hij, ↓reduceIte, mul_zero, add_zero]
      field_simp
      ring
  have hM_norm : ‖M‖ ≤ 1 := by
    let B := traceNormOp G 0
    have hB_herm : B.IsHermitian := isHermitian_traceNormOp hG_herm 0
    have hB_tr : B.trace = 1 := trace_traceNormOp_of_ne_zero (by simp [hG_tr, hT_pos.ne'])
    have hsum_eig : ∑ j : Fin N₁, hB_herm.eigenvalues j = 1 := by
      have h1 := hB_herm.trace_pow_eq_sum_eigenvalues_pow 1
      simp only [pow_one, ← RCLike.ofReal_sum] at h1
      rw [hB_tr, ← RCLike.ofReal_one] at h1
      exact RCLike.ofReal_injective h1.symm
    have hB_eig_nonneg : ∀ j : Fin N₁, 0 ≤ hB_herm.eigenvalues j := fun j ↦ by
      let v := hB_herm.eigenvectorBasis j
      have hB_eq : B = ((T⁻¹ : ℝ) : 𝕜) • G := by simp [B, traceNormOp_def, hG_tr]
      have hsmul_v : (((T⁻¹ : ℝ) : 𝕜) • G).toEuclideanLin v =
          ((T⁻¹ : ℝ) : 𝕜) • G.toEuclideanLin v := by
        ext i
        simp [mulVec, dotProduct, Finset.mul_sum]
      have heig_eq : ((hB_herm.eigenvalues j : ℝ) : 𝕜) =
          ((T⁻¹ : ℝ) : 𝕜) * ⟪v, G.toEuclideanLin v⟫_𝕜 := by
        calc ((hB_herm.eigenvalues j : ℝ) : 𝕜)
            = ((hB_herm.eigenvalues j : ℝ) : 𝕜) * ⟪v, v⟫_𝕜 := by
                rw [inner_self_eq_norm_sq_to_K,
                  hB_herm.eigenvectorBasis.orthonormal.norm_eq_one j]
                simp
          _ = ⟪v, ((hB_herm.eigenvalues j : ℝ) : 𝕜) • v⟫_𝕜 := (inner_smul_right _ _ _).symm
          _ = ⟪v, B.toEuclideanLin v⟫_𝕜 := by
                dsimp only [v]
                rw [hB_herm.toEuclideanLin_eigenvectorBasis j]
          _ = ⟪v, (((T⁻¹ : ℝ) : 𝕜) • G).toEuclideanLin v⟫_𝕜 := by rw [hB_eq]
          _ = ((T⁻¹ : ℝ) : 𝕜) * ⟪v, G.toEuclideanLin v⟫_𝕜 := by
                rw [hsmul_v, inner_smul_right]
      have h1 := congrArg RCLike.re heig_eq
      rw [RCLike.ofReal_re, RCLike.re_ofReal_mul] at h1
      exact h1 ▸ mul_nonneg (inv_nonneg.2 hT_pos.le) (re_inner_channelLeftGram_nonneg K_mat v)
    have hM_eq : M = Unitary.conjStarAlgAut 𝕜 (Matrix (Fin N₁) (Fin N₁) 𝕜)
        hB_herm.eigenvectorUnitary
        (diagonal fun j : Fin N₁ ↦ (((N₁ : ℝ)⁻¹ - hB_herm.eigenvalues j : ℝ) : 𝕜)) := by
      change (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜) - B = _
      conv_lhs =>
        rhs
        rw [show B = hB_herm.eigenvectorUnitary.1 *
            diagonal (RCLike.ofReal ∘ hB_herm.eigenvalues) *
            star hB_herm.eigenvectorUnitary.1 from hB_herm.spectral_theorem]
      rw [Unitary.conjStarAlgAut_apply]
      have hdiag1 : (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜) =
          (hB_herm.eigenvectorUnitary.1 *
            diagonal (fun _ : Fin N₁ ↦ (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜))) *
            star hB_herm.eigenvectorUnitary.1 := by
        calc (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)
            = (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) •
                (hB_herm.eigenvectorUnitary.1 * star hB_herm.eigenvectorUnitary.1) := by
              rw [← Unitary.coe_star, Unitary.coe_mul_star_self]
          _ = hB_herm.eigenvectorUnitary.1 *
                ((((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) • star hB_herm.eigenvectorUnitary.1) :=
              (mul_smul_comm _ _ _).symm
          _ = hB_herm.eigenvectorUnitary.1 *
                (((((N₁ : ℝ)⁻¹ : ℝ) : 𝕜) • (1 : Matrix (Fin N₁) (Fin N₁) 𝕜)) *
                  star hB_herm.eigenvectorUnitary.1) := by
              rw [smul_mul_assoc, one_mul]
          _ = (hB_herm.eigenvectorUnitary.1 *
                diagonal (fun _ : Fin N₁ ↦ (((N₁ : ℝ)⁻¹ : ℝ) : 𝕜))) *
                star hB_herm.eigenvectorUnitary.1 := by
              rw [← mul_assoc, ← diagonal_one, ← diagonal_smul, Pi.smul_def]
              simp only [smul_eq_mul, mul_one]
      rw [hdiag1, ← sub_mul, ← mul_sub]
      congr 2
      ext i j
      by_cases hij : i = j <;> simp [hij]
    have hM_norm_eq : ‖M‖ =
        ‖fun j : Fin N₁ ↦ (((N₁ : ℝ)⁻¹ - hB_herm.eigenvalues j : ℝ) : 𝕜)‖ := by
      rw [hM_eq, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
        CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    rw [hM_norm_eq, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [RCLike.norm_ofReal, abs_le]
    have hj_nonneg : 0 ≤ hB_herm.eigenvalues j := hB_eig_nonneg j
    have hj_le : hB_herm.eigenvalues j ≤ 1 :=
      hsum_eig ▸ Finset.single_le_sum (fun i _ ↦ hB_eig_nonneg i) (Finset.mem_univ j)
    have hN1_inv_nonneg : 0 ≤ (N₁ : ℝ)⁻¹ := inv_nonneg.2 hN₁R.le
    have hN1_inv_le : (N₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN₁)
    exact ⟨by linarith, by linarith⟩
  let := Matrix.l2OpNormedAlgebraReal (n := Fin N₁) (𝕜 := 𝕜)
  rw [hdiff, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (div_nonneg (by positivity) hden_pos.le)]
  calc ((N₁ * ε) / (T + N₁ * ε)) * ‖M‖
      ≤ ((N₁ * ε) / (T + N₁ * ε)) * 1 :=
        mul_le_mul_of_nonneg_left hM_norm (div_nonneg (by positivity) hden_pos.le)
    _ = (μ₁.real Set.univ * μ₂.real Set.univ * ε) /
          (N₂ * RCLike.re (channelLeftGram X_mat).trace +
            μ₁.real Set.univ * μ₂.real Set.univ * ε) := by
        rw [mul_one, hT_eq]
        dsimp only [Δ₁, Δ₂]
        have hN₁' : (N₁ : ℝ) ≠ 0 := hN₁R.ne'
        have hN₂' : (N₂ : ℝ) ≠ 0 := hN₂R.ne'
        field_simp

private theorem channelRightGram_quadrature_aux
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) {N₁ N₂ : ℕ}
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) :
    channelRightGram (sampledKernelMatrix K x y) =
      channelLeftGram (sampledKernelMatrix (fun c b a ↦ star (K c a b)) y x) ∧
    channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y) =
      channelLeftGram (quadratureWeightedMatrix μ₂ μ₁ (fun c b a ↦ star (K c a b)) y x) := by
  refine ⟨by rw [← channelLeftGram_conjTranspose]; rfl, ?_⟩
  rw [← channelLeftGram_conjTranspose]
  congr 1
  ext c j i
  simp only [conjTranspose_apply, quadratureWeightedMatrix_apply]
  change (starRingEnd 𝕜)
      (((Real.sqrt ((μ₁.real Set.univ / N₁) * (μ₂.real Set.univ / N₂)) : ℝ) : 𝕜) *
        K c (x i) (y j)) =
    ((Real.sqrt ((μ₂.real Set.univ / N₂) * (μ₁.real Set.univ / N₁)) : ℝ) : 𝕜) *
      (starRingEnd 𝕜) (K c (x i) (y j))
  rw [map_mul, RCLike.conj_ofReal,
    mul_comm (μ₁.real Set.univ / (N₁ : ℝ)) (μ₂.real Set.univ / (N₂ : ℝ))]

/-- Exact quadrature weight cancellation identity for the regularized trace-normalized right
channel Gramian, expressed via the trace of `channelRightGram (quadratureWeightedMatrix ...)`. -/
theorem traceNormOp_channelRightGram_quadrature_eq
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) (ε : ℝ) :
    traceNormOp (channelRightGram (sampledKernelMatrix K x y)) ε =
      ((RCLike.re (channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace +
          μ₂.real Set.univ * (μ₁.real Set.univ / N₁) * ε : ℝ)⁻¹ : 𝕜) •
        (channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y) +
          (((μ₁.real Set.univ / N₁) * (μ₂.real Set.univ / N₂) * ε : ℝ) : 𝕜) •
            (1 : Matrix (Fin N₂) (Fin N₂) 𝕜)) := by
  obtain ⟨hK_eq, hX_eq⟩ := channelRightGram_quadrature_aux μ₁ μ₂ K x y
  rw [hK_eq, hX_eq, traceNormOp_channelLeftGram_quadrature_eq μ₂ μ₁ hμ₂ hμ₁ hN₂ hN₁
    (fun c b a ↦ star (K c a b)) y x ε,
    mul_comm (μ₂.real Set.univ / (N₂ : ℝ)) (μ₁.real Set.univ / (N₁ : ℝ))]

/-- Equivalent rescaled form of `traceNormOp_channelRightGram_quadrature_eq` retaining inverse step
size `(μ₂(Ω₂) / N₂)⁻¹` in numerator and denominator. -/
theorem traceNormOp_channelRightGram_quadrature_eq_inv
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) (ε : ℝ) :
    traceNormOp (channelRightGram (sampledKernelMatrix K x y)) ε =
      (((μ₂.real Set.univ / N₂)⁻¹ *
          RCLike.re (channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace +
        N₂ * (μ₁.real Set.univ / N₁) * ε : ℝ)⁻¹ : 𝕜) •
        ((((μ₂.real Set.univ / N₂)⁻¹ : ℝ) : 𝕜) •
            channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y) +
          (((μ₁.real Set.univ / N₁) * ε : ℝ) : 𝕜) • (1 : Matrix (Fin N₂) (Fin N₂) 𝕜)) := by
  obtain ⟨hK_eq, hX_eq⟩ := channelRightGram_quadrature_aux μ₁ μ₂ K x y
  rw [hK_eq, hX_eq,
    traceNormOp_channelLeftGram_quadrature_eq_inv μ₂ μ₁ hμ₂ hμ₁ hN₂ hN₁
      (fun c b a ↦ star (K c a b)) y x ε]

/-- At `ε = 0`, quadrature weights cancel identically in `traceNormOp (channelRightGram ...)`. -/
theorem traceNormOp_channelRightGram_quadrature_zero
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) :
    traceNormOp (channelRightGram (sampledKernelMatrix K x y)) 0 =
      traceNormOp (channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y)) 0 := by
  obtain ⟨hK_eq, hX_eq⟩ := channelRightGram_quadrature_aux μ₁ μ₂ K x y
  rw [hK_eq, hX_eq]
  exact traceNormOp_channelLeftGram_quadrature_zero μ₂ μ₁ hμ₂ hμ₁ hN₂ hN₁
    (fun c b a ↦ star (K c a b)) y x

/-- Euclidean spectral-norm perturbation bound between `ε ≥ 0` and `ε = 0` for
`traceNormOp (channelRightGram (sampledKernelMatrix K x y))`. -/
theorem l2OpNorm_traceNormOp_channelRightGram_sub_zero_le
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    (hμ₁ : 0 < μ₁.real Set.univ) (hμ₂ : 0 < μ₂.real Set.univ)
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (K : ι → Ω₁ → Ω₂ → 𝕜) (x : Fin N₁ → Ω₁) (y : Fin N₂ → Ω₂) {ε : ℝ} (hε : 0 ≤ ε)
    (htr : 0 < RCLike.re (channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace) :
    l2OpNorm (traceNormOp (channelRightGram (sampledKernelMatrix K x y)) ε -
        traceNormOp (channelRightGram (sampledKernelMatrix K x y)) 0) ≤
      (μ₁.real Set.univ * μ₂.real Set.univ * ε) /
        (N₁ * RCLike.re (channelRightGram (quadratureWeightedMatrix μ₁ μ₂ K x y)).trace +
          μ₁.real Set.univ * μ₂.real Set.univ * ε) := by
  obtain ⟨hK_eq, hX_eq⟩ := channelRightGram_quadrature_aux μ₁ μ₂ K x y
  rw [hK_eq, hX_eq]
  have htr' : 0 < RCLike.re (channelLeftGram
      (quadratureWeightedMatrix μ₂ μ₁ (fun c b a ↦ star (K c a b)) y x)).trace :=
    hX_eq ▸ htr
  refine (l2OpNorm_traceNormOp_channelLeftGram_sub_zero_le μ₂ μ₁ hμ₂ hμ₁ hN₂ hN₁
    (fun c b a ↦ star (K c a b)) y x hε htr').trans_eq ?_
  rw [mul_comm (μ₂.real Set.univ) (μ₁.real Set.univ)]

end QuadratureCancellation

/-! ### 2. GCNO Uniform Quadrature Weight Cancellation and Witness -/

section GCNOQuadratureCancellation

/-- Under uniform sampling on `[0, 1]¹ × [0, 1]¹` with step weights `Δ_r = 1 / N_r` and
`Δ_t = 1 / N_t`, the unweighted sampled matrices `K_mat c i j = X c (u i) (v j)` and the
area-weighted matrices `X_mat c = √(Δ_r * Δ_t) • K_mat c` produce identical normalized Gramians
at `ε = 0`, identical shifted operators `gcnoShiftedOpR` and `gcnoShiftedOpT`, exact rescaled
bilateral filter outputs, and exact regularized trace-normalized operators for any `ε : ℝ`. -/
theorem gcno_quadrature_weight_cancellation {C_in C_out Q N_r N_t : ℕ}
    (hr : 1 ≤ N_r) (ht : 1 ≤ N_t)
    (Θ : Fin C_out → Fin C_in → Fin (Q + 1) → Fin (Q + 1) → ℂ)
    (X : Fin C_in → (Fin 1 → I) → (Fin 1 → I) → ℂ)
    (u : Fin N_r → Fin 1 → I) (v : Fin N_t → Fin 1 → I)
    (ε : ℝ) (o : Fin C_out) :
    let Δ_r : ℝ := (unitCubeMeasure 1).real Set.univ / N_r
    let Δ_t : ℝ := (unitCubeMeasure 1).real Set.univ / N_t
    let K_mat : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ := fun c i j ↦ X c (u i) (v j)
    let X_mat : Fin C_in → Matrix (Fin N_r) (Fin N_t) ℂ :=
      fun c ↦ ((Real.sqrt (Δ_r * Δ_t) : ℝ) : ℂ) • K_mat c
    gcnoNormalizedGramR K_mat 0 = gcnoNormalizedGramR X_mat 0 ∧
      gcnoNormalizedGramT K_mat 0 = gcnoNormalizedGramT X_mat 0 ∧
      gcnoShiftedOpR K_mat 0 = gcnoShiftedOpR X_mat 0 ∧
      gcnoShiftedOpT K_mat 0 = gcnoShiftedOpT X_mat 0 ∧
      gcnoLinearCore Θ 0 K_mat o =
        (((Real.sqrt (Δ_r * Δ_t))⁻¹ : ℝ) : ℂ) • gcnoLinearCore Θ 0 X_mat o ∧
      gcnoNormalizedGramR K_mat ε =
        ((RCLike.re (gcnoReceiveGram X_mat).trace +
            (unitCubeMeasure 1).real Set.univ * Δ_t * ε : ℝ)⁻¹ : ℂ) •
          (gcnoReceiveGram X_mat +
            ((Δ_r * Δ_t * ε : ℝ) : ℂ) • (1 : Matrix (Fin N_r) (Fin N_r) ℂ)) ∧
      gcnoNormalizedGramT K_mat ε =
        ((RCLike.re (gcnoTransmitGram X_mat).trace +
            (unitCubeMeasure 1).real Set.univ * Δ_r * ε : ℝ)⁻¹ : ℂ) •
          (gcnoTransmitGram X_mat +
            ((Δ_r * Δ_t * ε : ℝ) : ℂ) • (1 : Matrix (Fin N_t) (Fin N_t) ℂ)) := by
  intro Δ_r Δ_t K_mat X_mat
  have hμ : (0 : ℝ) < (unitCubeMeasure 1).real Set.univ := by simp
  have hGL0 : gcnoNormalizedGramR K_mat 0 = gcnoNormalizedGramR X_mat 0 := by
    rw [gcnoNormalizedGramR_def, gcnoNormalizedGramR_def, gcnoReceiveGram_def, gcnoReceiveGram_def]
    exact traceNormOp_channelLeftGram_quadrature_zero
      (unitCubeMeasure 1) (unitCubeMeasure 1) hμ hμ hr ht X u v
  have hGR0 : gcnoNormalizedGramT K_mat 0 = gcnoNormalizedGramT X_mat 0 := by
    rw [gcnoNormalizedGramT_def, gcnoNormalizedGramT_def, gcnoTransmitGram_def,
      gcnoTransmitGram_def]
    exact traceNormOp_channelRightGram_quadrature_zero
      (unitCubeMeasure 1) (unitCubeMeasure 1) hμ hμ hr ht X u v
  have hAL0 : gcnoShiftedOpR K_mat 0 = gcnoShiftedOpR X_mat 0 := by
    simp only [gcnoShiftedOpR_def, shiftedGramOp_def, ← gcnoNormalizedGramR_def, hGL0]
  have hAR0 : gcnoShiftedOpT K_mat 0 = gcnoShiftedOpT X_mat 0 := by
    simp only [gcnoShiftedOpT_def, shiftedGramOp_def, ← gcnoNormalizedGramT_def, hGR0]
  have hcore0 : gcnoLinearCore Θ 0 K_mat o =
      (((Real.sqrt (Δ_r * Δ_t))⁻¹ : ℝ) : ℂ) • gcnoLinearCore Θ 0 X_mat o := by
    have hΔ : 0 < Δ_r * Δ_t := mul_pos (div_pos hμ (by exact_mod_cast hr))
      (div_pos hμ (by exact_mod_cast ht))
    have hs_ne : (Real.sqrt (Δ_r * Δ_t) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hΔ).ne'
    simp only [gcnoLinearCore_def, bilateralChebyshevFilter_def, ← gcnoReceiveGram_def,
      ← gcnoTransmitGram_def, ← gcnoShiftedOpR_def, ← gcnoShiftedOpT_def, hAL0, hAR0]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hXc : X_mat c = ((Real.sqrt (Δ_r * Δ_t) : ℝ) : ℂ) • K_mat c := rfl
    rw [hXc, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul, Complex.ofReal_inv]
    congr 1
    field_simp
  refine ⟨hGL0, hGR0, hAL0, hAR0, hcore0, ?_, ?_⟩
  · rw [gcnoNormalizedGramR_def, gcnoReceiveGram_def]
    exact traceNormOp_channelLeftGram_quadrature_eq
      (unitCubeMeasure 1) (unitCubeMeasure 1) hμ hμ hr ht X u v ε
  · rw [gcnoNormalizedGramT_def, gcnoTransmitGram_def]
    exact traceNormOp_channelRightGram_quadrature_eq
      (unitCubeMeasure 1) (unitCubeMeasure 1) hμ hμ hr ht X u v ε

/-- Concrete non-degenerate `Fin 2 × Fin 2` witness on `[0, 1]¹ × [0, 1]¹` illustrating
exact quadrature weight cancellation (`Δ_r * Δ_t = 1 / 4`, `√(Δ_r * Δ_t) = 1 / 2`) with nonzero
normalized Gramian and exact `2`-fold rescaling of `gcnoLinearCore`. -/
theorem gcno_quadrature_cancellation_fin_two_witness :
    ∃ (Θ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℂ)
      (X : Fin 1 → (Fin 1 → I) → (Fin 1 → I) → ℂ)
      (u v : Fin 2 → Fin 1 → I),
      let Δ_r : ℝ := (unitCubeMeasure 1).real Set.univ / 2
      let Δ_t : ℝ := (unitCubeMeasure 1).real Set.univ / 2
      let K_mat : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun c i j ↦ X c (u i) (v j)
      let X_mat : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
        fun c ↦ ((Real.sqrt (Δ_r * Δ_t) : ℝ) : ℂ) • K_mat c
      gcnoNormalizedGramR K_mat 0 ≠ 0 ∧
        gcnoShiftedOpR K_mat 0 = gcnoShiftedOpR X_mat 0 ∧
        gcnoShiftedOpT K_mat 0 = gcnoShiftedOpT X_mat 0 ∧
        gcnoLinearCore Θ 0 K_mat 0 ≠ 0 ∧
        gcnoLinearCore Θ 0 K_mat 0 = (2 : ℂ) • gcnoLinearCore Θ 0 X_mat 0 := by
  let Θ : Fin 1 → Fin 1 → Fin 2 → Fin 2 → ℂ :=
    fun _ _ p q ↦ if p = 1 ∧ q = 0 then 1 else 0
  let X : Fin 1 → (Fin 1 → I) → (Fin 1 → I) → ℂ :=
    fun _ a _ ↦ ((a 0 : I) : ℂ)
  let u : Fin 2 → Fin 1 → I := fun i _ ↦ if i = 0 then 0 else 1
  refine ⟨Θ, X, u, u, ?_⟩
  intro Δ_r Δ_t K_mat X_mat
  have hK : ∀ c i j, K_mat c i j = if i = 0 then 0 else 1 := fun c i j ↦ by
    change X c (u i) (u j) = _
    split_ifs with hi <;> simp [X, u, hi]
  have htr : (gcnoReceiveGram K_mat).trace = 2 := by
    rw [Matrix.trace, Fin.sum_univ_two]
    simp [hK]
  have hcancel := gcno_quadrature_weight_cancellation
    (N_r := 2) (N_t := 2) (by omega) (by omega) Θ X u u 0 0
  have hX_eq : (fun c : Fin 1 ↦
      ((Real.sqrt (((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ)) *
        ((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ))) : ℝ) : ℂ) • K_mat c) = X_mat := by
    ext c i j
    simp [X_mat, Δ_r, Δ_t]
  have hsqrt : (Real.sqrt (((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ)) *
      ((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ))))⁻¹ = 2 := by
    have hmeas : (unitCubeMeasure 1).real Set.univ = 1 := by simp
    rw [hmeas, Nat.cast_ofNat, show (1 / 2 : ℝ) * (1 / 2) = (1 / 2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 1) h0
    simp [htr, hK] at h11
  · rw [← hX_eq]
    exact hcancel.2.2.1
  · rw [← hX_eq]
    exact hcancel.2.2.2.1
  · intro h0
    have hval : gcnoLinearCore Θ 0 K_mat 0 1 1 = 1 := by
      rw [gcnoLinearCore_def, bilateralChebyshevFilter_apply]
      suffices 2 * ((channelLeftGram K_mat).trace⁻¹ * 2) - 1 = (1 : ℂ) by
        simpa [Fin.sum_univ_two, Θ, Matrix.mul_apply, hK]
      rw [← gcnoReceiveGram_def, htr]
      norm_num
    rw [h0] at hval
    norm_num at hval
  · have hc : gcnoLinearCore Θ 0 K_mat 0 =
        (((Real.sqrt (((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ)) *
          ((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ))))⁻¹ : ℝ) : ℂ) •
          gcnoLinearCore Θ 0
            (fun c : Fin 1 ↦
              ((Real.sqrt (((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ)) *
                ((unitCubeMeasure 1).real Set.univ / ((2 : ℕ) : ℝ))) : ℝ) : ℂ) • K_mat c) 0 :=
      hcancel.2.2.2.2.1
    rw [hX_eq, hsqrt] at hc
    push_cast at hc
    exact hc

end GCNOQuadratureCancellation

end Papers.arxiv_2608_18522

end
