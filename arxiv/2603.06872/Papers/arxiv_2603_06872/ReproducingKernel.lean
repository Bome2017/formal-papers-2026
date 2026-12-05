module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Boumediene Hamzi, Houman Owhadi, Umesh Vaidya, "Kernel Methods for Some Transport Equations with
Application to Learning Kernels for the Approximation of Koopman Eigenfunctions: A Unified Approach
via Variational Methods, Green's Functions and the Method of Characteristics", arXiv:2603.06872
(2026-03-06, v1), https://arxiv.org/abs/2603.06872v1. Original paper copyright (c) 2026 Boumediene
Hamzi, Houman Owhadi, Umesh Vaidya, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
proofs, and formalization notes translated into Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge

import TauCeti.LinearAlgebra.Matrix.PosSemidef

/-!
# Reproducing Kernel Hilbert Space Foundations, Variational Characterization, and GP Posteriors

Formalization under standard Lean axioms of the reproducing kernel Hilbert space (RKHS)
foundations from Section 2.1 and Appendix A of `arXiv:2603.06872v1` (all declarations in
`namespace Papers.arxiv_2603_06872`): scalar reproducing kernel uniqueness, Hermitian symmetry,
positive semidefiniteness, and inner-product identities; Lions's minimum-norm variational
characterization of point-evaluation representers; Moore–Aronszajn forward and converse theorems
and Kolmogorov feature-map realizations; and the pointwise RKHS sensitivity bound together with
closed-form Gaussian-process / kernel-ridge predictive mean and epistemic variance formulas.

## Main declarations

* `reproducing_kerFun_unique`, `scalarKernel_eq_of_reproducing`,
  `scalarKernel_eq_of_posSemidef_sub`, `scalarKernel_eq_of_linearIsometryEquiv`,
  `inner_kerFun_one`, `kernel_one_hermitian`, `posSemidef_kernel_one`, `prop1`,
  `inner_kerFun_one_real`: uniqueness, Hermitian symmetry, positive semidefiniteness, and kernel
  inner-product identities for scalar reproducing kernels.
* `minNormEvalRepresenter`, `minNormEvalRepresenter_apply_self`, `norm_minNormEvalRepresenter_sq`,
  `norm_minNormEvalRepresenter_sq_real`, `minNormEvalRepresenter_orthogonal_decomp`,
  `norm_minNormEvalRepresenter_lt`, `isLeast_norm_sq_apply_eq_one`,
  `isLeast_norm_sq_apply_eq_one_real`: Lions's minimum-norm variational characterization
  $\min_{u \in H,\, u(x)=1} \|u\|_H^2$ of the normalized reproducing kernel vector.
* `thm1_forward`, `thm1_forward_exists`, `posSemidef_of_symm_of_fin_sum`, `thm1_forward_real`,
  `rkhsOfContinuousPointEval`, `thm1_converse`, `thm1`, `thm4`, `thm4_continuous`,
  `rkhsOfContinuousPointEval_finTwo_witness`: Moore–Aronszajn forward and converse theorems and
  feature-map representations.
* `abs_sub_le_norm_sub_mul_sqrt_kernel`, `gpPredictiveMean`, `gpPredictiveVariance`,
  `gpPredictiveVariance_eq_residual_norm_sq`, `gpPredictiveVariance_nonneg`,
  `gpPredictiveVariance_le_kernel_diag`, `gpPredictiveMean_eq_gpKrrMinimizer_apply`,
  `existsUnique_gpKrrObjective_minimizer`, `gpPredictiveMean_eq_krrEstimator_apply`: pointwise
  RKHS error bound and closed-form Gaussian-process / kernel-ridge posterior mean and variance.

## Source correspondence

* `main_koopman.tex` (`arXiv:2603.06872v1`):
  - Section 2.1 (line 271, Lions minimum-norm variational problem): `minNormEvalRepresenter`,
    `minNormEvalRepresenter_apply_self`, `norm_minNormEvalRepresenter_sq`,
    `norm_minNormEvalRepresenter_sq_real`, `minNormEvalRepresenter_orthogonal_decomp`,
    `norm_minNormEvalRepresenter_lt`, `isLeast_norm_sq_apply_eq_one`,
    `isLeast_norm_sq_apply_eq_one_real`.
  - `\label{sect:A}` (Appendix A, lines 1964–2069):
    - `\label{prop1}` (lines 1986–1995): `reproducing_kerFun_unique`,
      `scalarKernel_eq_of_reproducing`, `scalarKernel_eq_of_posSemidef_sub`,
      `scalarKernel_eq_of_linearIsometryEquiv`, `inner_kerFun_one`, `kernel_one_hermitian`,
      `posSemidef_kernel_one`, `prop1`, `inner_kerFun_one_real`.
    - `\label{thm1}` (lines 2009–2016): `thm1_forward`, `thm1_forward_exists`,
      `posSemidef_of_symm_of_fin_sum`, `thm1_forward_real`, `rkhsOfContinuousPointEval`,
      `rkhsOfContinuousPointEval_coeCLM_apply`, `rkhsOfContinuousPointEval_reproducing`,
      `thm1_converse`, `thm1`, `rkhsOfContinuousPointEval_finTwo_witness`.
    - `\label{thm4}` (lines 2024–2029): `thm4`, `thm4_continuous`.
    - Bayesian predictive mean and variance (lines 2035–2055, eqs. 2047–2048): `gpPredictiveMean`,
      `gpPredictiveVariance`, `gpPredictiveVariance_eq_residual_norm_sq`,
      `gpPredictiveVariance_nonneg`, `gpPredictiveVariance_le_kernel_diag`,
      `gpPredictiveMean_eq_gpKrrMinimizer_apply`, `existsUnique_gpKrrObjective_minimizer`,
      `gpPredictiveMean_eq_krrEstimator_apply`.
    - `\label{eq:pointwise-bound}` (lines 2060–2065): `abs_sub_le_norm_sub_mul_sqrt_kernel`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_06872

open RKHS ComplexConjugate ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped BigOperators ComplexOrder InnerProductSpace NNReal

universe u v w

/-! ### 1. Properties of Scalar Reproducing Kernels -/

section LoewnerUniqueness

private lemma posSemidef_op_sub {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {A B : X → X → 𝕜}
    (h : Matrix.PosSemidef (A - B)) :
    (TauCeti.positiveDefiniteKernelOperator A -
      TauCeti.positiveDefiniteKernelOperator B).PosSemidef := by
  have heq : TauCeti.positiveDefiniteKernelOperator A -
      TauCeti.positiveDefiniteKernelOperator B =
      TauCeti.positiveDefiniteKernelOperator (A - B) := by
    refine Matrix.ext fun a b ↦ ContinuousLinearMap.ext_ring ?_
    rw [Matrix.sub_apply, sub_apply, TauCeti.positiveDefiniteKernelOperator_apply,
      TauCeti.positiveDefiniteKernelOperator_apply, TauCeti.positiveDefiniteKernelOperator_apply,
      Pi.sub_apply, Pi.sub_apply, sub_mul]
  exact heq ▸ TauCeti.posSemidef_positiveDefiniteKernelOperator h

/-- Uniqueness of scalar kernels via Loewner order antisymmetry: if both `K₂ - K₁` and `K₁ - K₂`
are positive semidefinite over `𝕜`, then `K₁ = K₂`. -/
theorem scalarKernel_eq_of_posSemidef_sub {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    {K₁ K₂ : X → X → 𝕜}
    (h₁₂ : Matrix.PosSemidef (K₂ - K₁)) (h₂₁ : Matrix.PosSemidef (K₁ - K₂)) : K₁ = K₂ := by
  have hEqOp := eq_of_posSemidef_sub_and_posSemidef_sub (posSemidef_op_sub h₁₂)
    (posSemidef_op_sub h₂₁)
  ext a b
  have h1 := congrArg (fun T : Matrix X X (𝕜 →L[𝕜] 𝕜) ↦ T a b 1) hEqOp
  rwa [TauCeti.positiveDefiniteKernelOperator_apply,
    TauCeti.positiveDefiniteKernelOperator_apply, mul_one, mul_one] at h1

end LoewnerUniqueness

section Prop1

variable {𝕜 : Type u} {X : Type v} {H : Type w}
  [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- Any family of vectors `k : X → H` satisfying `⟪k x, f⟫_𝕜 = f x` coincides with
`kerFun H x 1`. -/
theorem reproducing_kerFun_unique (k : X → H)
    (hk : ∀ (f : H) (x : X), ⟪k x, f⟫_𝕜 = f x) (x : X) : k x = kerFun H x 1 := by
  refine ext_inner_right 𝕜 fun f ↦ ?_
  rw [hk f x, kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one]

/-- Any scalar kernel `K : X → X → 𝕜` whose columns belong to `H` and reproduce point evaluations
coincides with `fun x y ↦ kernel H x y 1`. -/
theorem scalarKernel_eq_of_reproducing (K : X → X → 𝕜)
    (hK : ∀ x : X, ∃ kₓ : H, (∀ y : X, kₓ y = K y x) ∧ ∀ f : H, ⟪kₓ, f⟫_𝕜 = f x) :
    ∀ x y : X, K x y = kernel H x y 1 := by
  intro x y
  obtain ⟨kᵧ, hkᵧ_val, hkᵧ_rep⟩ := hK y
  have hkᵧ_eq : kᵧ = kerFun H y 1 := ext_inner_right 𝕜 fun f ↦ by
    rw [hkᵧ_rep f, kerFun_inner, RCLike.inner_apply, RingHom.map_one, mul_one]
  rw [← hkᵧ_val x, hkᵧ_eq, kerFun_apply]

/-- Two scalar RKHSs on `X → 𝕜` admitting a function-preserving linear isometric equivalence have
identical scalar reproducing kernels. -/
theorem scalarKernel_eq_of_linearIsometryEquiv {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] [CompleteSpace H'] [RKHS 𝕜 H' X 𝕜]
    (U : H ≃ₗᵢ[𝕜] H') (hU : ∀ (f : H) (x : X), U f x = f x) :
    ∀ x y : X, kernel H x y 1 = kernel H' x y 1 := by
  have hker := (exists_linearIsometryEquiv_coe_eq_iff_kernel_eq (H₁ := H) (H₂ := H')).mp ⟨U, hU⟩
  exact fun x y ↦ congrArg (fun M : Matrix X X (𝕜 →L[𝕜] 𝕜) ↦ M x y 1) hker

/-- Kernel inner-product identity: `⟪kerFun H x 1, kerFun H y 1⟫_𝕜 = kernel H x y 1`. -/
theorem inner_kerFun_one (x y : X) : ⟪kerFun H x 1, kerFun H y 1⟫_𝕜 = kernel H x y 1 := by
  rw [kerFun_inner, kerFun_apply, RCLike.inner_apply, RingHom.map_one, mul_one]

/-- Hermitian symmetry: `kernel H x y 1 = starRingEnd 𝕜 (kernel H y x 1)`. -/
theorem kernel_one_hermitian (x y : X) : kernel H x y 1 = starRingEnd 𝕜 (kernel H y x 1) := by
  rw [← inner_kerFun_one (H := H) x y, ← inner_kerFun_one (H := H) y x, inner_conj_symm]

/-- Positive semidefiniteness of the scalar reproducing kernel `fun x y ↦ kernel H x y 1`. -/
theorem posSemidef_kernel_one : Matrix.PosSemidef (fun x y : X ↦ kernel H x y 1) :=
  (TauCeti.posSemidef_of_scalar_rkhs_kernel_eq (H := H) (fun _ _ ↦ rfl)).1

/-- Fundamental properties of a scalar reproducing kernel: uniqueness, Hermitian symmetry,
positive semidefiniteness, and the reproducing kernel inner-product identity. -/
theorem prop1 :
    ((∀ k : X → H, (∀ (f : H) (x : X), ⟪k x, f⟫_𝕜 = f x) → ∀ x, k x = kerFun H x 1) ∧
      (∀ K : X → X → 𝕜,
        (∀ x : X, ∃ kₓ : H, (∀ y : X, kₓ y = K y x) ∧ ∀ f : H, ⟪kₓ, f⟫_𝕜 = f x) →
          ∀ x y : X, K x y = kernel H x y 1) ∧
      (∀ K₁ K₂ : X → X → 𝕜,
        Matrix.PosSemidef (K₂ - K₁) → Matrix.PosSemidef (K₁ - K₂) → K₁ = K₂)) ∧
    (∀ x y : X, kernel H x y 1 = starRingEnd 𝕜 (kernel H y x 1)) ∧
    Matrix.PosSemidef (fun x y : X ↦ kernel H x y 1) ∧
    (∀ x y : X, ⟪kerFun H x 1, kerFun H y 1⟫_𝕜 = kernel H x y 1) :=
  ⟨⟨reproducing_kerFun_unique, scalarKernel_eq_of_reproducing,
      fun _ _ h₁₂ h₂₁ ↦ scalarKernel_eq_of_posSemidef_sub h₁₂ h₂₁⟩,
    kernel_one_hermitian, posSemidef_kernel_one, inner_kerFun_one⟩

end Prop1

section Prop1Real

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Symmetry and kernel inner-product identity over `ℝ`:
`⟪kerFun H x 1, kerFun H y 1⟫_ℝ = kernel H y x 1`. -/
theorem inner_kerFun_one_real (x y : X) : ⟪kerFun H x 1, kerFun H y 1⟫_ℝ = kernel H y x 1 := by
  rw [inner_kerFun_one, kernel_one_hermitian (H := H) x y, starRingEnd_apply, star_trivial]

end Prop1Real

/-! ### 2. Lions's Minimum-Norm Variational Characterization of `kerFun` -/

section LionsMinNorm

variable {𝕜 : Type u} {X : Type v} {H : Type w}
  [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [RKHS 𝕜 H X 𝕜]

/-- Normalized reproducing kernel vector `(kernel H x x 1)⁻¹ • kerFun H x 1` achieving minimum
Hilbert-space norm among all `u : H` with `u x = 1` when `kernel H x x 1 ≠ 0`. -/
def minNormEvalRepresenter (x : X) : H := (kernel H x x 1)⁻¹ • kerFun H x 1

/-- Unfolding formula for `minNormEvalRepresenter`. -/
theorem minNormEvalRepresenter_def (x : X) :
    minNormEvalRepresenter (H := H) x = (kernel H x x 1)⁻¹ • kerFun H x 1 := by rfl

@[simp, grind =]
theorem minNormEvalRepresenter_apply (x y : X) :
    minNormEvalRepresenter (H := H) x y = (kernel H x x 1)⁻¹ * kernel H y x 1 := by
  rw [minNormEvalRepresenter_def, coe_smul, Pi.smul_apply, smul_eq_mul, kerFun_apply]

/-- When `kernel H x x 1 ≠ 0`, `minNormEvalRepresenter (H := H) x` evaluates to `1` at `x`. -/
theorem minNormEvalRepresenter_apply_self {x : X} (hx : kernel H x x 1 ≠ 0) :
    minNormEvalRepresenter (H := H) x x = 1 := by
  rw [minNormEvalRepresenter_apply, inv_mul_cancel₀ hx]

private lemma kernel_one_diag_eq_ofReal_norm_sq (x : X) :
    kernel H x x 1 = ((‖kerFun H x 1‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← inner_kerFun_one (H := H) x x, inner_self_eq_norm_sq_to_K]; norm_cast

/-- Squared norm of `minNormEvalRepresenter (H := H) x` when `kernel H x x 1 ≠ 0`:
`‖minNormEvalRepresenter (H := H) x‖ ^ 2 = (RCLike.re (kernel H x x 1))⁻¹`. -/
theorem norm_minNormEvalRepresenter_sq {x : X} (hx : kernel H x x 1 ≠ 0) :
    ‖minNormEvalRepresenter (H := H) x‖ ^ 2 = (RCLike.re (kernel H x x 1))⁻¹ := by
  have hdiag := kernel_one_diag_eq_ofReal_norm_sq (H := H) x
  have hr_ne : ‖kerFun H x 1‖ ^ 2 ≠ 0 := fun h0 ↦ hx (by rw [hdiag, h0, RCLike.ofReal_zero])
  rw [minNormEvalRepresenter_def, norm_smul, mul_pow, hdiag, norm_inv, RCLike.norm_ofReal,
    abs_of_nonneg (sq_nonneg _), RCLike.ofReal_re,
    sq (‖kerFun H x 1‖ ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ hr_ne, mul_one]

/-- Orthogonality of `minNormEvalRepresenter (H := H) x` against `{w : H | w x = 0}`. -/
theorem inner_minNormEvalRepresenter_eq_zero_of_apply_eq_zero (x : X) {w : H} (hw : w x = 0) :
    ⟪minNormEvalRepresenter (H := H) x, w⟫_𝕜 = 0 := by
  rw [minNormEvalRepresenter_def, inner_smul_left, kerFun_inner, hw, inner_zero_right, mul_zero]

/-- Orthogonal decomposition and Pythagorean identity along `minNormEvalRepresenter (H := H) x`
for any `u : H` satisfying `u x = 1`. -/
theorem minNormEvalRepresenter_orthogonal_decomp {x : X} (hx : kernel H x x 1 ≠ 0)
    {u : H} (hu : u x = 1) :
    (u - minNormEvalRepresenter (H := H) x) x = 0 ∧
      ⟪minNormEvalRepresenter (H := H) x, u - minNormEvalRepresenter (H := H) x⟫_𝕜 = 0 ∧
      ‖u‖ ^ 2 = ‖minNormEvalRepresenter (H := H) x‖ ^ 2 +
        ‖u - minNormEvalRepresenter (H := H) x‖ ^ 2 := by
  set v := minNormEvalRepresenter (H := H) x
  have hsub : (u - v) x = 0 := by
    rw [coe_sub, Pi.sub_apply, hu, minNormEvalRepresenter_apply_self hx, sub_self]
  have horth : ⟪v, u - v⟫_𝕜 = 0 := inner_minNormEvalRepresenter_eq_zero_of_apply_eq_zero x hsub
  refine ⟨hsub, horth, ?_⟩
  conv_lhs => rw [(add_sub_cancel v u).symm]
  rw [norm_add_sq (𝕜 := 𝕜), horth, map_zero, mul_zero, add_zero]

/-- Strict minimum-norm optimality of `minNormEvalRepresenter (H := H) x` over
`{u : H | u x = 1}`. -/
theorem norm_minNormEvalRepresenter_lt {x : X} (hx : kernel H x x 1 ≠ 0) {u : H} (hu : u x = 1)
    (hne : u ≠ minNormEvalRepresenter (H := H) x) :
    ‖minNormEvalRepresenter (H := H) x‖ < ‖u‖ := by
  obtain ⟨_, _, hpyth⟩ := minNormEvalRepresenter_orthogonal_decomp hx hu
  have hpos : 0 < ‖u - minNormEvalRepresenter (H := H) x‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg u) (by linarith)

/-- Lions's minimum-norm variational characterization: when `kernel H x x 1 ≠ 0`,
`(RCLike.re (kernel H x x 1))⁻¹` is the least value of `‖u‖ ^ 2` over `{u : H | u x = 1}`. -/
theorem isLeast_norm_sq_apply_eq_one {x : X} (hx : kernel H x x 1 ≠ 0) :
    IsLeast ((fun u : H ↦ ‖u‖ ^ 2) '' {u : H | u x = 1}) (RCLike.re (kernel H x x 1))⁻¹ := by
  refine ⟨⟨minNormEvalRepresenter (H := H) x, minNormEvalRepresenter_apply_self hx,
    norm_minNormEvalRepresenter_sq hx⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨_, _, hpyth⟩ := minNormEvalRepresenter_orthogonal_decomp hx hu
  rw [← norm_minNormEvalRepresenter_sq hx]
  linarith [sq_nonneg ‖u - minNormEvalRepresenter (H := H) x‖]

end LionsMinNorm

section LionsMinNormReal

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Real specialization of `norm_minNormEvalRepresenter_sq` when `0 < kernel H x x 1`. -/
theorem norm_minNormEvalRepresenter_sq_real {x : X} (hx : 0 < kernel H x x 1) :
    ‖minNormEvalRepresenter (H := H) x‖ ^ 2 = (kernel H x x 1)⁻¹ := by
  simpa using norm_minNormEvalRepresenter_sq (H := H) hx.ne'

/-- Real specialization of Lions's minimum-norm characterization for `0 < kernel H x x 1`. -/
theorem isLeast_norm_sq_apply_eq_one_real {x : X} (hx : 0 < kernel H x x 1) :
    IsLeast ((fun u : H ↦ ‖u‖ ^ 2) '' {u : H | u x = 1}) (kernel H x x 1)⁻¹ := by
  simpa using isLeast_norm_sq_apply_eq_one (H := H) hx.ne'

end LionsMinNormReal

/-! ### 3. Moore–Aronszajn Theorem and Feature Map Representation -/

section MooreAronszajn

/-- Forward Moore–Aronszajn realization: for any positive-semidefinite scalar kernel `K`,
`Matrix.PosSemidef.KolmogorovSpace hK` has reproducing kernel `K` at `1`. -/
theorem thm1_forward {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {K : X → X → 𝕜}
    (hK : Matrix.PosSemidef K) :
    ∀ x y : X, kernel (Matrix.PosSemidef.KolmogorovSpace hK) x y 1 = K x y := by
  let _ : Fact (TauCeti.positiveDefiniteKernelOperator K).PosSemidef :=
    ⟨TauCeti.posSemidef_positiveDefiniteKernelOperator hK⟩
  intro x y
  rw [OfKernel.kernel_ofKernel, TauCeti.positiveDefiniteKernelOperator_apply, mul_one]

/-- Existential Moore–Aronszajn realization: every positive-semidefinite scalar kernel
`K : X → X → 𝕜` is the reproducing kernel of a complete scalar RKHS. -/
theorem thm1_forward_exists {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {K : X → X → 𝕜}
    (hK : Matrix.PosSemidef K) :
    ∃ (H : Type (max u v)) (_ : NormedAddCommGroup H) (_ : InnerProductSpace 𝕜 H)
      (_ : CompleteSpace H) (_ : RKHS 𝕜 H X 𝕜), ∀ x y : X, kernel H x y 1 = K x y :=
  ((TauCeti.posSemidef_feature_rkhs_tfae K).out 1 4).mp hK

/-- Any symmetric real kernel satisfying nonnegative finite quadratic sums over `Fin q` is
positive semidefinite as a `Matrix X X ℝ`. -/
theorem posSemidef_of_symm_of_fin_sum {X : Type*} {K : X → X → ℝ}
    (hSymm : ∀ x y : X, K x y = K y x)
    (hNonneg : ∀ (q : ℕ) (x : Fin q → X) (α : Fin q → ℝ),
      0 ≤ ∑ i : Fin q, ∑ j : Fin q, α i * α j * K (x i) (x j)) :
    Matrix.PosSemidef K := by
  refine TauCeti.posSemidef_iff_finite_sum.{0, _, 0}.mpr ⟨fun a b ↦ ?_, fun {ι} _ v α ↦ ?_⟩
  · simpa only [star_trivial] using hSymm a b
  · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    have hq := hNonneg (Fintype.card ι) (v ∘ e) (α ∘ e)
    have hsum : (∑ i : ι, ∑ j : ι, star (α i) * K (v i) (v j) * α j) =
        ∑ i : Fin (Fintype.card ι), ∑ j : Fin (Fintype.card ι),
          (α ∘ e) i * (α ∘ e) j * K ((v ∘ e) i) ((v ∘ e) j) := by
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Function.comp_apply, star_trivial]; ring
    exact hsum ▸ hq

/-- Real Moore–Aronszajn forward statement from symmetry and finite nonnegative quadratic forms. -/
theorem thm1_forward_real {X : Type v} {K : X → X → ℝ}
    (hSymm : ∀ x y : X, K x y = K y x)
    (hNonneg : ∀ (q : ℕ) (x : Fin q → X) (α : Fin q → ℝ),
      0 ≤ ∑ i : Fin q, ∑ j : Fin q, α i * α j * K (x i) (x j)) :
    ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
      (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ), ∀ x y : X, kernel H x y 1 = K x y :=
  thm1_forward_exists (posSemidef_of_symm_of_fin_sum hSymm hNonneg)

section Converse

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical `RKHS ℝ H X ℝ` structure on a real inner-product space equipped with an injective
linear embedding `ι : H →ₗ[ℝ] (X → ℝ)` with bounded point evaluations. -/
@[instance_reducible]
def rkhsOfContinuousPointEval (ι : H →ₗ[ℝ] (X → ℝ)) (hι : Function.Injective ι)
    (hbound : ∀ x : X, ∃ κ > (0 : ℝ), ∀ f : H, |ι f x| ≤ κ * ‖f‖) : RKHS ℝ H X ℝ where
  coeCLM := ContinuousLinearMap.pi fun x ↦
    ((LinearMap.proj x).comp ι).mkContinuous (Classical.choose (hbound x)) fun f ↦ by
      simpa only [LinearMap.comp_apply, LinearMap.proj_apply, Real.norm_eq_abs] using
        (Classical.choose_spec (hbound x)).2 f
  coeCLM_injective := fun f g hfg ↦ hι (funext fun x ↦ congrFun hfg x)

/-- Unfolding formula for `rkhsOfContinuousPointEval` coercion at a point `x`. -/
theorem rkhsOfContinuousPointEval_coeCLM_apply (ι : H →ₗ[ℝ] (X → ℝ)) (hι : Function.Injective ι)
    (hbound : ∀ x : X, ∃ κ > (0 : ℝ), ∀ f : H, |ι f x| ≤ κ * ‖f‖) (f : H) (x : X) :
    (rkhsOfContinuousPointEval ι hι hbound).coeCLM f x = ι f x := by rfl

/-- On a complete real Hilbert space `H`, `rkhsOfContinuousPointEval` satisfies
`ι f x = ⟪f, kerFun H x 1⟫_ℝ`. -/
theorem rkhsOfContinuousPointEval_reproducing [CompleteSpace H] (ι : H →ₗ[ℝ] (X → ℝ))
    (hι : Function.Injective ι)
    (hbound : ∀ x : X, ∃ κ > (0 : ℝ), ∀ f : H, |ι f x| ≤ κ * ‖f‖) :
    let inst : RKHS ℝ H X ℝ := rkhsOfContinuousPointEval ι hι hbound
    ∀ (f : H) (x : X), ι f x = ⟪f, @kerFun ℝ _ X ℝ _ _ H _ _ inst _ _ x 1⟫_ℝ := by
  intro inst f x
  rw [@inner_kerFun ℝ _ X ℝ _ _ H _ _ inst _ _ x 1 f, RCLike.inner_apply, one_mul,
    starRingEnd_apply, star_trivial]
  exact (rkhsOfContinuousPointEval_coeCLM_apply ι hι hbound f x).symm

/-- Converse Moore–Aronszajn theorem: any complete real Hilbert space `H` embedded linearly and
injectively into `X → ℝ` with bounded point evaluations becomes an RKHS reproducing `ι`. -/
theorem thm1_converse [CompleteSpace H] (ι : H →ₗ[ℝ] (X → ℝ)) (hι : Function.Injective ι)
    (hbound : ∀ x : X, ∃ κ > (0 : ℝ), ∀ f : H, |ι f x| ≤ κ * ‖f‖) :
    ∃ (inst : RKHS ℝ H X ℝ),
      (∀ (f : H) (x : X), inst.coeCLM f x = ι f x) ∧
      (∀ (f : H) (x : X), ι f x = ⟪f, @kerFun ℝ _ X ℝ _ _ H _ _ inst _ _ x 1⟫_ℝ) :=
  ⟨rkhsOfContinuousPointEval ι hι hbound,
    rkhsOfContinuousPointEval_coeCLM_apply ι hι hbound,
    rkhsOfContinuousPointEval_reproducing ι hι hbound⟩

end Converse

/-- Combined Moore–Aronszajn forward and converse theorem on `X` over `ℝ`. -/
theorem thm1 (X : Type v) :
    (∀ K : X → X → ℝ, Matrix.PosSemidef K →
      ∃ (H : Type v) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
        (_ : CompleteSpace H) (_ : RKHS ℝ H X ℝ), ∀ x y : X, kernel H x y 1 = K x y) ∧
    (∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ι : H →ₗ[ℝ] (X → ℝ)), Function.Injective ι →
      (∀ x : X, ∃ κ > (0 : ℝ), ∀ f : H, |ι f x| ≤ κ * ‖f‖) →
      ∃ (inst : RKHS ℝ H X ℝ),
        (∀ (f : H) (x : X), inst.coeCLM f x = ι f x) ∧
        (∀ (f : H) (x : X), ι f x = ⟪f, @kerFun ℝ _ X ℝ _ _ H _ _ inst _ _ x 1⟫_ℝ)) :=
  ⟨fun _ hK ↦ thm1_forward_exists hK, fun _ _ _ _ ι hι hbound ↦ thm1_converse ι hι hbound⟩

/-- Feature map representation: any positive-semidefinite scalar kernel `K : X → X → 𝕜` admits a
Hilbert space `E` over `𝕜` and a feature map `Φ : X → E` with `⟪Φ x, Φ y⟫_𝕜 = K x y`. -/
theorem thm4 {𝕜 : Type u} [RCLike 𝕜] {X : Type v} {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) :
    ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : InnerProductSpace 𝕜 E)
      (_ : CompleteSpace E) (Φ : X → E), ∀ x y : X, ⟪Φ x, Φ y⟫_𝕜 = K x y :=
  ((TauCeti.posSemidef_feature_rkhs_tfae K).out 1 2).mp hK

/-- Continuous feature map representation: when a positive-semidefinite scalar kernel `K` is
jointly continuous, `Matrix.PosSemidef.kolmogorovFeature hK` is continuous and realizes `K`. -/
theorem thm4_continuous {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [TopologicalSpace X]
    {K : X → X → 𝕜} (hK : Matrix.PosSemidef K) (hKc : Continuous (Function.uncurry K)) :
    Continuous (Matrix.PosSemidef.kolmogorovFeature hK) ∧
      ∀ x y : X, ⟪Matrix.PosSemidef.kolmogorovFeature hK x,
        Matrix.PosSemidef.kolmogorovFeature hK y⟫_𝕜 = K x y :=
  ⟨Matrix.PosSemidef.continuous_kolmogorovFeature hK hKc,
    Matrix.PosSemidef.inner_kolmogorovFeature hK⟩

/-- Non-vacuity witness of `rkhsOfContinuousPointEval` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem rkhsOfContinuousPointEval_finTwo_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (inst : RKHS ℝ E E ℝ),
      (∀ x y : E, inst.coeCLM x y = ⟪x, y⟫_ℝ) ∧
      (∀ x y : E, ⟪x, y⟫_ℝ = ⟪x, @kerFun ℝ _ E ℝ _ _ E _ _ inst _ _ y 1⟫_ℝ) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let ι : E →ₗ[ℝ] (E → ℝ) :=
    { toFun := fun x y ↦ ⟪x, y⟫_ℝ
      map_add' := fun x₁ x₂ ↦ funext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ funext fun y ↦ real_inner_smul_left x y c }
  have hι : Function.Injective ι := fun x₁ x₂ h ↦ ext_inner_right ℝ fun y ↦ congrFun h y
  have hbound : ∀ y : E, ∃ κ > (0 : ℝ), ∀ x : E, |ι x y| ≤ κ * ‖x‖ := fun y ↦
    ⟨‖y‖ + 1, by positivity, fun x ↦ by
      calc |⟪x, y⟫_ℝ| ≤ ‖x‖ * ‖y‖ := abs_real_inner_le_norm x y
        _ ≤ ‖x‖ * (‖y‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg x)
        _ = (‖y‖ + 1) * ‖x‖ := mul_comm _ _⟩
  exact thm1_converse ι hι hbound

end MooreAronszajn

/-! ### 4. Pointwise Error Bound and Closed-Form Predictive Mean / Variance -/

section PredictivePosteriorBasic

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H X ℝ]

private def gpSampleEvalOp {n : ℕ} (pts : Fin n → X) : H →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i : Fin n ↦ eval H (pts i))

private lemma gpSampleEvalOp_apply {n : ℕ} (pts : Fin n → X) (f : H) (i : Fin n) :
    gpSampleEvalOp H pts f i = f (pts i) := by simp [gpSampleEvalOp]

/-- Unnormalized kernel-ridge / MAP objective `∑ i, (f (pts i) - y i) ^ 2 + σSq * ‖f‖ ^ 2`. -/
def gpKrrObjective {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ) (σSq : ℝ) (f : H) : ℝ :=
  (∑ i : Fin n, (f (pts i) - y i) ^ 2) + σSq * ‖f‖ ^ 2

/-- Unfolding formula for `gpKrrObjective`. -/
theorem gpKrrObjective_def {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ) (σSq : ℝ) (f : H) :
    gpKrrObjective H pts y σSq f = (∑ i : Fin n, (f (pts i) - y i) ^ 2) + σSq * ‖f‖ ^ 2 := by rfl

private lemma gpKrrObjective_eq_tikhonovFunctional {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ)
    (σSq : ℝ) (f : H) :
    gpKrrObjective H pts y σSq f =
      (gpSampleEvalOp H pts).tikhonovFunctional (WithLp.toLp 2 y) 0 σSq f := by
  rw [gpKrrObjective_def, tikhonovFunctional_def, sub_zero, PiLp.norm_sq_eq_of_L2]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [gpSampleEvalOp_apply, Real.norm_eq_abs, sq_abs]

end PredictivePosteriorBasic

section PredictivePosterior

variable {X : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

variable {H} in
/-- Pointwise RKHS error bound: `|f x - g x| ≤ ‖f - g‖ * √(kernel H x x 1)`. -/
theorem abs_sub_le_norm_sub_mul_sqrt_kernel (f g : H) (x : X) :
    |f x - g x| ≤ ‖f - g‖ * Real.sqrt (kernel H x x 1) := by
  have hnorm_ker : ‖kernel H x x‖ = kernel H x x 1 := by
    have hop : kernel H x x = kernel H x x 1 • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext_ring (by simp)
    have hnn : 0 ≤ kernel H x x 1 := by
      rw [← inner_kerFun_one (H := H) x x, real_inner_self_eq_norm_sq]; exact sq_nonneg _
    conv_lhs => rw [hop]
    rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, abs_of_nonneg hnn]
  have h := RKHS.norm_apply_le (f - g) x
  rwa [coe_sub, Pi.sub_apply, Real.norm_eq_abs, hnorm_ker] at h

private lemma adjoint_gpSampleEvalOp_apply {n : ℕ} (pts : Fin n → X)
    (α : EuclideanSpace ℝ (Fin n)) :
    (gpSampleEvalOp H pts).adjoint α = ∑ i : Fin n, α i • kerFun H (pts i) 1 := by
  refine ext_inner_right ℝ fun f ↦ ?_
  rw [adjoint_inner_left, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [gpSampleEvalOp_apply, real_inner_smul_left, kerFun_inner, RCLike.inner_apply,
    RCLike.inner_apply, conj_trivial, conj_trivial, mul_one, mul_comm]

/-- Empirical Gram operator `K_{nn} : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)`
with entries `kernel H (pts i) (pts j) 1`. -/
def gpGramOp {n : ℕ} (pts : Fin n → X) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (gpSampleEvalOp H pts).comp (gpSampleEvalOp H pts).adjoint

private lemma gpGramOp_eq_comp {n : ℕ} (pts : Fin n → X) :
    gpGramOp H pts = (gpSampleEvalOp H pts).comp (gpSampleEvalOp H pts).adjoint := rfl

variable {H} in
@[simp, grind =]
theorem gpGramOp_apply {n : ℕ} (pts : Fin n → X) (α : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gpGramOp H pts α i = ∑ j : Fin n, kernel H (pts i) (pts j) 1 * α j := by
  rw [gpGramOp_eq_comp, comp_apply, gpSampleEvalOp_apply, adjoint_gpSampleEvalOp_apply,
    ← eval_apply (H := H) (pts i), map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, eval_apply, kerFun_apply, smul_eq_mul, mul_comm]

/-- Positivity of the empirical Gram operator `gpGramOp H pts`. -/
theorem isPositive_gpGramOp {n : ℕ} (pts : Fin n → X) : (gpGramOp H pts).IsPositive := by
  have heq : gpGramOp H pts =
      (gpSampleEvalOp H pts).adjoint.adjoint.comp (gpSampleEvalOp H pts).adjoint := by
    rw [adjoint_adjoint, gpGramOp_eq_comp]
  exact heq ▸ isPositive_adjoint_comp_self (gpSampleEvalOp H pts).adjoint

/-- Shifted Gram resolvent `K_{nn} + σSq • I_n` as a bounded linear equivalence for `0 < σSq`. -/
def gpGramResolvent {n : ℕ} (pts : Fin n → X) {σSq : ℝ} (hσSq : 0 < σSq) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  posAddSmulEquiv (gpGramOp H pts) (isPositive_gpGramOp H pts) hσSq

variable {H} in
@[simp, grind =]
theorem gpGramResolvent_apply {n : ℕ} (pts : Fin n → X) {σSq : ℝ} (hσSq : 0 < σSq)
    (α : EuclideanSpace ℝ (Fin n)) :
    gpGramResolvent H pts hσSq α = gpGramOp H pts α + σSq • α :=
  posAddSmulEquiv_apply (gpGramOp H pts) (isPositive_gpGramOp H pts) hσSq α

/-- Cross-covariance vector `k_x = (kernel H x (pts 0) 1, …, kernel H x (pts (n - 1)) 1)`. -/
def gpKernelVec {n : ℕ} (pts : Fin n → X) (x : X) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ kernel H x (pts i) 1

variable {H} in
@[simp, grind =]
theorem gpKernelVec_apply {n : ℕ} (pts : Fin n → X) (x : X) (i : Fin n) :
    gpKernelVec H pts x i = kernel H x (pts i) 1 := by rfl

private lemma gpKernelVec_eq_gpSampleEvalOp_kerFun {n : ℕ} (pts : Fin n → X) (x : X) :
    gpKernelVec H pts x = gpSampleEvalOp H pts (kerFun H x 1) := by
  ext i
  rw [gpKernelVec_apply, gpSampleEvalOp_apply, kerFun_apply,
    kernel_one_hermitian (H := H) x (pts i), starRingEnd_apply, star_trivial]

/-- Closed-form Gaussian-process / kernel-ridge predictive mean
`m_n(x) = ⟪k_x, (K_{nn} + σ² I_n)⁻¹ y⟫` at test point `x : X`. -/
def gpPredictiveMean {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ) {σSq : ℝ} (hσSq : 0 < σSq)
    (x : X) : ℝ :=
  ⟪gpKernelVec H pts x, (gpGramResolvent H pts hσSq).symm (WithLp.toLp 2 y)⟫_ℝ

/-- Unfolding formula for `gpPredictiveMean`. -/
theorem gpPredictiveMean_def {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ) {σSq : ℝ} (hσSq : 0 < σSq)
    (x : X) :
    gpPredictiveMean H pts y hσSq x =
      ⟪gpKernelVec H pts x, (gpGramResolvent H pts hσSq).symm (WithLp.toLp 2 y)⟫_ℝ := by rfl

/-- Closed-form Gaussian-process posterior predictive variance
`s_n²(x) = K(x, x) - ⟪k_x, (K_{nn} + σ² I_n)⁻¹ k_x⟫` quantifying epistemic uncertainty at `x`. -/
def gpPredictiveVariance {n : ℕ} (pts : Fin n → X) {σSq : ℝ} (hσSq : 0 < σSq) (x : X) : ℝ :=
  kernel H x x 1 -
    ⟪gpKernelVec H pts x, (gpGramResolvent H pts hσSq).symm (gpKernelVec H pts x)⟫_ℝ

/-- Unfolding formula for `gpPredictiveVariance`. -/
theorem gpPredictiveVariance_def {n : ℕ} (pts : Fin n → X) {σSq : ℝ} (hσSq : 0 < σSq) (x : X) :
    gpPredictiveVariance H pts hσSq x =
      kernel H x x 1 -
        ⟪gpKernelVec H pts x, (gpGramResolvent H pts hσSq).symm (gpKernelVec H pts x)⟫_ℝ := by rfl

/-- Exact RKHS residual decomposition of `gpPredictiveVariance`: for
`α = (K_{nn} + σ² I_n)⁻¹ k_x`,
`s_n²(x) = ‖kerFun H x 1 - ∑ i, α_i • kerFun H (pts i) 1‖² + σ² ‖α‖²`. -/
theorem gpPredictiveVariance_eq_residual_norm_sq {n : ℕ} (pts : Fin n → X) {σSq : ℝ}
    (hσSq : 0 < σSq) (x : X) :
    let α := (gpGramResolvent H pts hσSq).symm (gpKernelVec H pts x)
    gpPredictiveVariance H pts hσSq x =
      ‖kerFun H x 1 - ∑ i : Fin n, α i • kerFun H (pts i) 1‖ ^ 2 + σSq * ‖α‖ ^ 2 := by
  intro α
  have hRα : gpGramOp H pts α + σSq • α = gpKernelVec H pts x := by
    simpa only [gpGramResolvent_apply] using
      (gpGramResolvent H pts hσSq).apply_symm_apply (gpKernelVec H pts x)
  have hadj : (gpSampleEvalOp H pts).adjoint α = ∑ i : Fin n, α i • kerFun H (pts i) 1 :=
    adjoint_gpSampleEvalOp_apply H pts α
  have hquad : ‖(gpSampleEvalOp H pts).adjoint α‖ ^ 2 + σSq * ‖α‖ ^ 2 =
      ⟪gpKernelVec H pts x, α⟫_ℝ := by
    have hga : gpSampleEvalOp H pts ((gpSampleEvalOp H pts).adjoint α) = gpGramOp H pts α := rfl
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      adjoint_inner_left (gpSampleEvalOp H pts), hga, real_inner_comm (gpGramOp H pts α) α,
      ← real_inner_smul_left, ← inner_add_left, hRα]
  have hcross : ⟪kerFun H x 1, (gpSampleEvalOp H pts).adjoint α⟫_ℝ =
      ⟪gpKernelVec H pts x, α⟫_ℝ := by
    rw [adjoint_inner_right, ← gpKernelVec_eq_gpSampleEvalOp_kerFun]
  rw [gpPredictiveVariance_def, ← hadj, norm_sub_sq_real, ← real_inner_self_eq_norm_sq,
    inner_kerFun_one, hcross]
  change kernel H x x 1 - ⟪gpKernelVec H pts x, α⟫_ℝ = _
  linarith

/-- Nonnegativity of the Gaussian-process predictive variance `gpPredictiveVariance`. -/
theorem gpPredictiveVariance_nonneg {n : ℕ} (pts : Fin n → X) {σSq : ℝ} (hσSq : 0 < σSq)
    (x : X) : 0 ≤ gpPredictiveVariance H pts hσSq x := by
  rw [gpPredictiveVariance_eq_residual_norm_sq H pts hσSq x]; positivity

/-- Upper bound `gpPredictiveVariance H pts hσSq x ≤ kernel H x x 1` by the prior variance. -/
theorem gpPredictiveVariance_le_kernel_diag {n : ℕ} (pts : Fin n → X) {σSq : ℝ} (hσSq : 0 < σSq)
    (x : X) : gpPredictiveVariance H pts hσSq x ≤ kernel H x x 1 := by
  set α := (gpGramResolvent H pts hσSq).symm (gpKernelVec H pts x)
  have hRα : gpGramOp H pts α + σSq • α = gpKernelVec H pts x := by
    simpa only [gpGramResolvent_apply] using
      (gpGramResolvent H pts hσSq).apply_symm_apply (gpKernelVec H pts x)
  have hnn : 0 ≤ ⟪gpKernelVec H pts x, α⟫_ℝ := by
    have hga : ⟪gpGramOp H pts α, α⟫_ℝ = ‖(gpSampleEvalOp H pts).adjoint α‖ ^ 2 := by
      change ⟪gpSampleEvalOp H pts ((gpSampleEvalOp H pts).adjoint α), α⟫_ℝ = _
      rw [real_inner_comm α, ← adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [← hRα, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hga]; positivity
  rw [gpPredictiveVariance_def]
  change kernel H x x 1 - ⟪gpKernelVec H pts x, α⟫_ℝ ≤ kernel H x x 1
  linarith

/-- Unique global minimizer of `gpKrrObjective H pts y σSq` for `0 < σSq`. -/
def gpKrrMinimizer {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ) {σSq : ℝ} (hσSq : 0 < σSq) : H :=
  (gpSampleEvalOp H pts).tikhonovMinimizer hσSq (WithLp.toLp 2 y) 0

/-- Existence and uniqueness of the global minimizer of
`fun f : H ↦ ∑ i, (f (pts i) - y i) ^ 2 + σSq * ‖f‖ ^ 2`, attained at `gpKrrMinimizer`. -/
theorem existsUnique_gpKrrObjective_minimizer {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ)
    {σSq : ℝ} (hσSq : 0 < σSq) :
    (∀ g : H, gpKrrObjective H pts y σSq (gpKrrMinimizer H pts y hσSq) ≤
        gpKrrObjective H pts y σSq g) ∧
      ∃! f : H, ∀ g : H, gpKrrObjective H pts y σSq f ≤ gpKrrObjective H pts y σSq g := by
  have hfun : gpKrrObjective H pts y σSq =
      (gpSampleEvalOp H pts).tikhonovFunctional (WithLp.toLp 2 y) 0 σSq :=
    funext (gpKrrObjective_eq_tikhonovFunctional H pts y σSq)
  rw [hfun]
  exact ⟨(gpSampleEvalOp H pts).tikhonovFunctional_tikhonovMinimizer_le hσSq (WithLp.toLp 2 y) 0,
    (gpSampleEvalOp H pts).existsUnique_forall_le_tikhonovFunctional hσSq (WithLp.toLp 2 y) 0⟩

/-- Representer formula and posterior-mean equivalence: `gpPredictiveMean H pts y hσSq x` equals
the evaluation at `x` of the unique regularized least-squares minimizer `gpKrrMinimizer`. -/
theorem gpPredictiveMean_eq_gpKrrMinimizer_apply {n : ℕ} (pts : Fin n → X) (y : Fin n → ℝ)
    {σSq : ℝ} (hσSq : 0 < σSq) (x : X) :
    gpPredictiveMean H pts y hσSq x = gpKrrMinimizer H pts y hσSq x := by
  set c := (gpGramResolvent H pts hσSq).symm (WithLp.toLp 2 y)
  have hRc : gpGramOp H pts c + σSq • c = WithLp.toLp 2 y := by
    simpa only [gpGramResolvent_apply] using
      (gpGramResolvent H pts hσSq).apply_symm_apply (WithLp.toLp 2 y)
  have hmin : (gpSampleEvalOp H pts).adjoint c = gpKrrMinimizer H pts y hσSq := by
    refine (gpSampleEvalOp H pts).eq_tikhonovMinimizer_of_normal_eq hσSq ?_
    have hgc : gpSampleEvalOp H pts ((gpSampleEvalOp H pts).adjoint c) = gpGramOp H pts c := rfl
    rw [smul_zero, add_zero, hgc, ← map_smul, ← map_add, hRc]
  have hrep : gpKrrMinimizer H pts y hσSq x =
      ⟪kerFun H x 1, gpKrrMinimizer H pts y hσSq⟫_ℝ := by
    rw [kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one]
  rw [hrep, ← hmin, adjoint_inner_right, ← gpKernelVec_eq_gpSampleEvalOp_kerFun]; rfl

/-- For any positive sample size `0 < n`, `gpPredictiveMean H pts y hσSq x` agrees with the
empirical `RKHS.krrEstimator` at regularization `lam = σSq / n`. -/
theorem gpPredictiveMean_eq_krrEstimator_apply {n : ℕ} (hn : 0 < n) (pts : Fin n → X)
    (y : Fin n → ℝ) {σSq : ℝ} (hσSq : 0 < σSq) (x : X) :
    gpPredictiveMean H pts y hσSq x =
      krrEstimator H pts y (div_pos hσSq (Nat.cast_pos.mpr hn)) x := by
  rw [gpPredictiveMean_eq_gpKrrMinimizer_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam : 0 < σSq / (n : ℝ) := div_pos hσSq hn_pos
  have heq : gpKrrMinimizer H pts y hσSq = krrEstimator H pts y hlam := by
    refine eq_krrEstimator_of_normal_eq H pts y hlam ?_
    have hnorm : (gpSampleEvalOp H pts).adjoint
          (gpSampleEvalOp H pts (gpKrrMinimizer H pts y hσSq)) +
        σSq • gpKrrMinimizer H pts y hσSq =
        (gpSampleEvalOp H pts).adjoint (WithLp.toLp 2 y) := by
      dsimp only [gpKrrMinimizer]
      simpa only [smul_zero, add_zero] using
        (gpSampleEvalOp H pts).tikhonovMinimizer_normal_eq hσSq (WithLp.toLp 2 y) 0
    have hscaled := congrArg (fun v : H ↦ (n : ℝ)⁻¹ • v) hnorm
    simp only [smul_add, smul_smul] at hscaled
    rw [empiricalCovOp_apply, empiricalRHS_def]
    have h1 : (gpSampleEvalOp H pts).adjoint
        (gpSampleEvalOp H pts (gpKrrMinimizer H pts y hσSq)) =
        ∑ i : Fin n, kerFun H (pts i) (gpKrrMinimizer H pts y hσSq (pts i)) := by
      rw [adjoint_gpSampleEvalOp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [gpSampleEvalOp_apply, ← map_smul, smul_eq_mul, mul_one]
    have h2 : (gpSampleEvalOp H pts).adjoint (WithLp.toLp 2 y) =
        ∑ i : Fin n, kerFun H (pts i) (y i) := by
      rw [adjoint_gpSampleEvalOp_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_toLp, ← map_smul, smul_eq_mul, mul_one]
    rwa [h1, h2, inv_mul_eq_div (n : ℝ) σSq] at hscaled
  rw [heq]

end PredictivePosterior

end Papers.arxiv_2603_06872
