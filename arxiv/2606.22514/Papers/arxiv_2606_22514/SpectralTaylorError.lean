module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Spectral.CompactCoercive
public import Papers.arxiv_2606_22514.Architecture

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Spectral Quadratic Taylor Error Bounds for Compact Self-Adjoint Operators

This module formalizes Theorem 3.1 (`\label{expansionerror}`, lines 440–475) of Jizu Huang,
Yue Qian, and Tao Zhou, *"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for
Evolution Partial Differential Equations"* (`arXiv:2606.22514v1`), together with the repaired
bounded-horizon and dissipative `O(dt^3)` bounds and an infinite-dimensional `ℓ²(ℕ, ℝ)` sharpness
counterexample.

## Main declarations

- **Scalar quadratic exponential Taylor remainder**:
  `expQuadraticRemainder`, `expQuadraticRemainder_eq_integral`,
  `abs_expQuadraticRemainder_le_of_nonpos`, `abs_expQuadraticRemainder_le`,
  `quartic_le_expQuadraticRemainder_of_nonneg`.
- **Compact self-adjoint Hilbert-basis spectral bounds**:
  `exists_hilbertBasis_eigendecomp_exp_and_taylor`,
  `norm_exp_sub_taylorLinearLayer_sq_eq_tsum`,
  `norm_exp_sub_taylorLinearLayer_le_global`,
  `norm_exp_sub_taylorLinearLayer_le_of_compact_isSelfAdjoint`,
  `norm_exp_sub_taylorLinearLayer_le_of_nonpos`.
- **Infinite-dimensional sharpness counterexample and non-vacuity witness**:
  `isSelfAdjoint_harmonicDiagOp`, `norm_harmonicDiagOp`,
  `not_exists_global_cubic_bound_harmonicDiagOp`,
  `exists_infiniteDim_compact_selfAdjoint_taylor_witness`.

## Source correspondence

From `pidosnet.tex` (`arXiv:2606.22514v1`), Section 3.4,
Theorem 3.1 (`\label{expansionerror}`,
Eqs. (26)–(29), lines 440–475): `expQuadraticRemainder`, `expQuadraticRemainder_eq_integral`,
`abs_expQuadraticRemainder_le`, `exists_hilbertBasis_eigendecomp_exp_and_taylor`,
`norm_exp_sub_taylorLinearLayer_sq_eq_tsum`, `norm_exp_sub_taylorLinearLayer_le_global`,
`norm_exp_sub_taylorLinearLayer_le_of_compact_isSelfAdjoint`,
`norm_exp_sub_taylorLinearLayer_le_of_nonpos`.

## Formalization Notes

- **Section 3.4, Theorem 3.1 and Eq. (29), line 470 (`arXiv:2606.22514v1`) — `dt`-dependence of
  the `exp(dt ‖L‖)` prefactor when `L` has positive eigenvalues**:
  Theorem 3.1 states that for any compact self-adjoint operator `L` on a Hilbert space `X` and any
  `u ∈ X` with `‖u‖ ≤ C₀`, `‖exp(dt L) u - (I + dt L + (dt^2 / 2) L^2) u‖ ≤ C dt^3` with `C`
  depending only on `‖u‖` and `‖L‖`. In the final step of Eq. (29) (line 470), the proof bounds
  `(|dt λ₁|^3 / 6 * exp(dt |λ₁|))^2 ∑ |u_k|^2 ≤ C dt^6`, absorbing `exp(2 dt |λ₁|)` into a
  `dt`-independent constant `C`.
  1. Without an upper bound on `dt` or a sign condition on the spectrum of `L`, no `dt`-independent
     constant `C` can hold across all `dt > 0`: on the infinite-dimensional Hilbert space
     `ℓ²(ℕ, ℝ)`, the harmonic diagonal operator `L = NumericalAnalysis.IsCoercive.harmonicDiagOp`
     is compact and self-adjoint, and the unit basis vector `u = lp.single 2 0 1` satisfies
     `‖u‖ = 1 ≤ 1`, yet no `C : ℝ` satisfies
     `‖exp(dt L) u - taylorLinearLayer L dt u‖ ≤ C dt^3` for all `dt > 0` because
     `exp(dt) - (1 + dt + dt^2 / 2) ≥ dt^4 / 24` (`not_exists_global_cubic_bound_harmonicDiagOp`).
  2. The exact proof bound from line 470 holds unconditionally for all `dt : ℝ` and `u : X` as
     `((‖L‖^3 / 6) * exp(|dt| * ‖L‖) * ‖u‖) * |dt|^3`
     (`norm_exp_sub_taylorLinearLayer_le_global`).
  3. On any bounded time-step horizon `dt ∈ [0, dtMax]`, this yields a genuine `dt`-independent
     prefactor `C = (‖L‖^3 / 6) * exp(dtMax * ‖L‖) * C₀`
     (`norm_exp_sub_taylorLinearLayer_le_of_compact_isSelfAdjoint`), and for dissipative compact
     self-adjoint operators (`⟪L v, v⟫_ℝ ≤ 0` for all `v`) the `dt`-independent bound
     `((‖L‖^3 / 6) * C₀) * dt^3` holds globally for all `dt ≥ 0` without any horizon restriction
     (`norm_exp_sub_taylorLinearLayer_le_of_nonpos`).
-/

@[expose] public section

open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2606_22514

/-! ### 1. Scalar Quadratic Exponential Remainder -/

section ScalarRemainder

/-- Scalar quadratic Taylor remainder `exp(x) - (1 + x + x^2 / 2)` of the real exponential. -/
noncomputable def expQuadraticRemainder (x : ℝ) : ℝ :=
  Real.exp x - (1 + x + x ^ 2 / 2)

lemma expQuadraticRemainder_def (x : ℝ) :
    expQuadraticRemainder x = Real.exp x - (1 + x + x ^ 2 / 2) := rfl

@[simp, grind =]
lemma expQuadraticRemainder_zero : expQuadraticRemainder 0 = 0 := by
  rw [expQuadraticRemainder_def]
  norm_num

/-- Exact integral remainder representation of `expQuadraticRemainder`:
`exp(x) - (1 + x + x^2 / 2) = (1 / 2) * ∫_0^x (x - s)^2 * exp(s) ds`. -/
theorem expQuadraticRemainder_eq_integral (x : ℝ) :
    expQuadraticRemainder x = (1 / 2) * ∫ s in (0 : ℝ)..x, (x - s) ^ 2 * Real.exp s := by
  let F : ℝ → ℝ := fun s ↦ ((x - s) ^ 2 + 2 * (x - s) + 2) * Real.exp s
  have hderiv : ∀ s : ℝ, HasDerivAt F ((x - s) ^ 2 * Real.exp s) s := fun s ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) s := by
      simpa using (hasDerivAt_const s x).fun_sub (hasDerivAt_id s)
    have hp : HasDerivAt (fun τ : ℝ ↦ (x - τ) ^ 2 + 2 * (x - τ) + 2)
        (-2 * (x - s) - 2) s := by
      convert ((hsub.pow 2).add (hsub.const_mul 2)).add (hasDerivAt_const s (2 : ℝ)) using 1
      ring
    convert hp.mul (Real.hasDerivAt_exp s) using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2 * Real.exp s) MeasureTheory.volume 0 x :=
    ((continuous_const.sub continuous_id).pow 2 |>.mul Real.continuous_exp).intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint,
    expQuadraticRemainder_def]
  simp only [F, sub_self, sub_zero, Real.exp_zero]
  ring

private lemma integral_sub_sq (a b x : ℝ) :
    ∫ s in a..b, (x - s) ^ 2 = ((x - a) ^ 3 - (x - b) ^ 3) / 3 := by
  let G : ℝ → ℝ := fun s ↦ -(x - s) ^ 3 / 3
  have hderiv : ∀ s : ℝ, HasDerivAt G ((x - s) ^ 2) s := fun s ↦ by
    have hsub : HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) s := by
      simpa using (hasDerivAt_const s x).fun_sub (hasDerivAt_id s)
    convert (hsub.pow 3).fun_neg.div_const (3 : ℝ) using 1
    ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2) MeasureTheory.volume a b :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
  simp only [G]
  ring

/-- Sharp non-exponential remainder bound on `(-∞, 0]`: for every `x ≤ 0`,
`|exp(x) - (1 + x + x^2 / 2)| ≤ |x|^3 / 6`. -/
theorem abs_expQuadraticRemainder_le_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    |expQuadraticRemainder x| ≤ |x| ^ 3 / 6 := by
  rw [expQuadraticRemainder_eq_integral, intervalIntegral.integral_symm]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2 * Real.exp s) MeasureTheory.volume x 0 :=
    ((continuous_const.sub continuous_id).pow 2 |>.mul Real.continuous_exp).intervalIntegrable x 0
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2) MeasureTheory.volume x 0 :=
    ((continuous_const.sub continuous_id).pow 2).intervalIntegrable x 0
  have hnonneg : 0 ≤ ∫ s in x..(0 : ℝ), (x - s) ^ 2 * Real.exp s :=
    intervalIntegral.integral_nonneg hx fun s _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg s)
  have hmono : ∫ s in x..(0 : ℝ), (x - s) ^ 2 * Real.exp s ≤ ∫ s in x..(0 : ℝ), (x - s) ^ 2 :=
    intervalIntegral.integral_mono_on hx hint1 hint2 fun s hs ↦
      mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr hs.2)
  rw [integral_sub_sq x 0 x, sub_self, sub_zero] at hmono
  rw [mul_neg, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    abs_of_nonneg hnonneg, abs_of_nonpos hx]
  linarith

/-- Global upper bound on the quadratic Taylor remainder of `exp`: for every `x : ℝ`,
`|exp(x) - (1 + x + x^2 / 2)| ≤ |x|^3 / 6 * exp(|x|)`. -/
theorem abs_expQuadraticRemainder_le (x : ℝ) :
    |expQuadraticRemainder x| ≤ |x| ^ 3 / 6 * Real.exp |x| := by
  rcases le_total x 0 with hx | hx
  · have hle := abs_expQuadraticRemainder_le_of_nonpos hx
    have hexp : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
    exact hle.trans (le_mul_of_one_le_right (by positivity) hexp)
  · rw [expQuadraticRemainder_eq_integral]
    have hint1 :
        IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2 * Real.exp s) MeasureTheory.volume 0 x :=
      ((continuous_const.sub continuous_id).pow 2 |>.mul Real.continuous_exp).intervalIntegrable 0 x
    have hint2 :
        IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2 * Real.exp x) MeasureTheory.volume 0 x :=
      (((continuous_const.sub continuous_id).pow 2).mul continuous_const).intervalIntegrable 0 x
    have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..x, (x - s) ^ 2 * Real.exp s :=
      intervalIntegral.integral_nonneg hx fun s _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg s)
    have hmono :
        ∫ s in (0 : ℝ)..x, (x - s) ^ 2 * Real.exp s ≤
          ∫ s in (0 : ℝ)..x, (x - s) ^ 2 * Real.exp x :=
      intervalIntegral.integral_mono_on hx hint1 hint2 fun s hs ↦
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs.2) (sq_nonneg _)
    rw [intervalIntegral.integral_mul_const, integral_sub_sq 0 x x, sub_zero, sub_self] at hmono
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hnonneg,
      abs_of_nonneg hx]
    linarith

/-- Quartic lower bound for nonnegative arguments: for every `x ≥ 0`,
`x ^ 4 / 24 ≤ expQuadraticRemainder x`. -/
theorem quartic_le_expQuadraticRemainder_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 4 / 24 ≤ expQuadraticRemainder x := by
  rw [expQuadraticRemainder_eq_integral]
  have hint1 :
      IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2 * (1 + s)) MeasureTheory.volume 0 x :=
    (((continuous_const.sub continuous_id).pow 2).mul
      (continuous_const.add continuous_id)).intervalIntegrable 0 x
  have hint2 :
      IntervalIntegrable (fun s : ℝ ↦ (x - s) ^ 2 * Real.exp s) MeasureTheory.volume 0 x :=
    ((continuous_const.sub continuous_id).pow 2 |>.mul Real.continuous_exp).intervalIntegrable 0 x
  have hmono :
      ∫ s in (0 : ℝ)..x, (x - s) ^ 2 * (1 + s) ≤
        ∫ s in (0 : ℝ)..x, (x - s) ^ 2 * Real.exp s :=
    intervalIntegral.integral_mono_on hx hint1 hint2 fun s _ ↦
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp s]) (sq_nonneg _)
  let H : ℝ → ℝ := fun s ↦
    x ^ 2 * s + (x ^ 2 - 2 * x) * (s ^ 2 / 2) + (1 - 2 * x) * (s ^ 3 / 3) + s ^ 4 / 4
  have hH_deriv : ∀ s : ℝ, HasDerivAt H ((x - s) ^ 2 * (1 + s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun τ : ℝ ↦ x ^ 2 * τ) (x ^ 2 * 1) s :=
      (hasDerivAt_id s).const_mul (x ^ 2)
    have h2 : HasDerivAt (fun τ : ℝ ↦ (x ^ 2 - 2 * x) * (τ ^ 2 / 2))
        ((x ^ 2 - 2 * x) * (((2 : ℕ) : ℝ) * s ^ (2 - 1) / 2)) s :=
      ((hasDerivAt_pow 2 s).div_const (2 : ℝ)).const_mul (x ^ 2 - 2 * x)
    have h3 : HasDerivAt (fun τ : ℝ ↦ (1 - 2 * x) * (τ ^ 3 / 3))
        ((1 - 2 * x) * (((3 : ℕ) : ℝ) * s ^ (3 - 1) / 3)) s :=
      ((hasDerivAt_pow 3 s).div_const (3 : ℝ)).const_mul (1 - 2 * x)
    have h4 : HasDerivAt (fun τ : ℝ ↦ τ ^ 4 / 4) (((4 : ℕ) : ℝ) * s ^ (4 - 1) / 4) s :=
      (hasDerivAt_pow 4 s).div_const (4 : ℝ)
    exact (((h1.fun_add h2).fun_add h3).fun_add h4).congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH_deriv s) hint1] at hmono
  have hH_val : H x - H 0 = x ^ 3 / 3 + x ^ 4 / 12 := by
    simp only [H]
    ring
  rw [hH_val] at hmono
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
  linarith

end ScalarRemainder

/-! ### 2. Compact Self-Adjoint Operator Taylor Error -/

section SpectralTaylorBounds

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [CompleteSpace X]

private lemma exp_sub_taylorLinearLayer_apply_of_apply_eq_smul (L : X →L[𝕜] X) {v : X} {μ : ℝ}
    (hv : L v = (μ : 𝕜) • v) (dt : ℝ) :
    (NormedSpace.exp ((dt : 𝕜) • L) - taylorLinearLayer L (dt : 𝕜)) v =
      (expQuadraticRemainder (dt * μ) : 𝕜) • v := by
  have hdtL : ((dt : 𝕜) • L) v = ((dt * μ : ℝ) : 𝕜) • v := by
    rw [FunLike.coe_smul, Pi.smul_apply, hv, smul_smul, RCLike.ofReal_mul]
  have hexp : NormedSpace.exp ((dt : 𝕜) • L) v = (Real.exp (dt * μ) : 𝕜) • v := by
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul ((dt : 𝕜) • L) hdtL, RCLike.exp_ofReal]
  have htay : taylorLinearLayer L (dt : 𝕜) v =
      ((1 + dt * μ + dt ^ 2 / 2 * μ ^ 2 : ℝ) : 𝕜) • v := by
    rw [taylorLinearLayer_apply, hv, map_smul, hv, smul_smul, smul_smul, smul_smul]
    nth_rw 1 [← one_smul 𝕜 v]
    rw [← add_smul, ← add_smul]
    congr 1
    push_cast
    ring
  rw [FunLike.coe_sub, Pi.sub_apply, hexp, htay, ← sub_smul, expQuadraticRemainder_def]
  congr 1
  push_cast
  ring

private lemma norm_exp_sub_taylorLinearLayer_le_of_eigenbasis {ι : Type*}
    (L : X →L[𝕜] X) (b : HilbertBasis ι 𝕜 X) (lam : ι → ℝ)
    (heig : ∀ i : ι, L (b i) = (lam i : 𝕜) • b i) {dt M : ℝ} (hM0 : 0 ≤ M)
    (hrem : ∀ i : ι, |expQuadraticRemainder (dt * lam i)| ≤ M) (u : X) :
    ‖NormedSpace.exp ((dt : 𝕜) • L) u - taylorLinearLayer L (dt : 𝕜) u‖ ≤ M * ‖u‖ := by
  let T : X →L[𝕜] X := NormedSpace.exp ((dt : 𝕜) • L) - taylorLinearLayer L (dt : 𝕜)
  let d : lp (fun _ : ι ↦ 𝕜) ∞ :=
    ⟨fun i ↦ (expQuadraticRemainder (dt * lam i) : 𝕜),
      memℓp_infty ⟨M, by
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [RCLike.norm_ofReal]
        exact hrem i⟩⟩
  have hd_norm : ‖d‖ ≤ M :=
    lp.norm_le_of_forall_le hM0 fun i ↦ by
      change ‖(expQuadraticRemainder (dt * lam i) : 𝕜)‖ ≤ M
      rw [RCLike.norm_ofReal]
      exact hrem i
  have hT_sum : HasSum (fun i : ι ↦ d i • b.repr u i • b i) (T u) :=
    T.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ d i)
      (fun i ↦ exp_sub_taylorLinearLayer_apply_of_apply_eq_smul L (heig i) dt) u
  have hdiag_sum :
      HasSum (fun i : ι ↦ (lp.diagonalCLM (p := 2) d (b.repr u) i) • b i)
        (b.repr.symm (lp.diagonalCLM (p := 2) d (b.repr u))) :=
    b.hasSum_repr_symm (lp.diagonalCLM (p := 2) d (b.repr u))
  have hTu_eq : T u = b.repr.symm (lp.diagonalCLM (p := 2) d (b.repr u)) := by
    refine hT_sum.unique ?_
    convert hdiag_sum using 1
    ext i
    rw [lp.diagonalCLM_apply, mul_smul]
  change ‖T u‖ ≤ M * ‖u‖
  calc ‖T u‖
      = ‖lp.diagonalCLM (p := 2) d (b.repr u)‖ := by
        rw [hTu_eq, LinearIsometryEquiv.norm_map]
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖b.repr u‖ :=
        (lp.diagonalCLM (p := 2) d).le_opNorm (b.repr u)
    _ = ‖d‖ * ‖u‖ := by
        rw [lp.norm_diagonalCLM, LinearIsometryEquiv.norm_map]
    _ ≤ M * ‖u‖ :=
        mul_le_mul_of_nonneg_right hd_norm (norm_nonneg u)

/-- Orthonormal eigenbasis expansion of `exp((dt : 𝕜) • L) u` and `taylorLinearLayer L (dt : 𝕜) u`
for a compact self-adjoint operator `L : X →L[𝕜] X` on a Hilbert space `X`. -/
theorem exists_hilbertBasis_eigendecomp_exp_and_taylor
    {L : X →L[𝕜] X} (hL_compact : IsCompactOperator L) (hL_sa : IsSelfAdjoint L) :
    ∃ (s : Set X) (b : HilbertBasis s 𝕜 X) (lam : s → ℝ),
      (∀ i : s, L (b i) = (lam i : 𝕜) • b i) ∧
      (∀ i : s, |lam i| ≤ ‖L‖) ∧
      ∀ (dt : ℝ) (u : X),
        HasSum (fun i : s ↦ (Real.exp (dt * lam i) : 𝕜) • (b.repr u i • b i))
          (NormedSpace.exp ((dt : 𝕜) • L) u) ∧
        HasSum
          (fun i : s ↦
            ((1 + dt * lam i + dt ^ 2 / 2 * (lam i) ^ 2 : ℝ) : 𝕜) • (b.repr u i • b i))
          (taylorLinearLayer L (dt : 𝕜) u) := by
  have hsymm : (L : X →ₗ[𝕜] X).IsSymmetric :=
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hL_sa
  obtain ⟨s, b, nu, hb, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hL_compact hsymm
  let lam : s → ℝ := fun i ↦ RCLike.re (nu i)
  have hlam_coe : ∀ i : s, (lam i : 𝕜) = nu i := fun i ↦ by
    have hconj : starRingEnd 𝕜 (nu i) = nu i :=
      hsymm.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev i))
    exact RCLike.conj_eq_iff_re.mp hconj
  have heig : ∀ i : s, L (b i) = (lam i : 𝕜) • b i := fun i ↦ by
    have hbi : b i = (i : X) := congrFun hb i
    rw [hbi, hlam_coe i]
    exact (hev i).apply_eq_smul
  have hlam_le : ∀ i : s, |lam i| ≤ ‖L‖ := fun i ↦ by
    have hnorm_bi : ‖b i‖ = 1 := b.orthonormal.1 i
    calc |lam i|
        = ‖(lam i : 𝕜)‖ * ‖b i‖ := by rw [RCLike.norm_ofReal, hnorm_bi, mul_one]
      _ = ‖(lam i : 𝕜) • b i‖ := (norm_smul _ _).symm
      _ = ‖L (b i)‖ := by rw [heig i]
      _ ≤ ‖L‖ * ‖b i‖ := L.le_opNorm (b i)
      _ = ‖L‖ := by rw [hnorm_bi, mul_one]
  refine ⟨s, b, lam, heig, hlam_le, fun dt u ↦ ⟨?_, ?_⟩⟩
  · refine (NormedSpace.exp ((dt : 𝕜) • L)).hasSum_smul_repr_of_apply_eq_smul b
      (fun i ↦ (Real.exp (dt * lam i) : 𝕜)) (fun i ↦ ?_) u
    have hdtL : ((dt : 𝕜) • L) (b i) = ((dt * lam i : ℝ) : 𝕜) • b i := by
      rw [FunLike.coe_smul, Pi.smul_apply, heig i, smul_smul, RCLike.ofReal_mul]
    rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul ((dt : 𝕜) • L) hdtL, RCLike.exp_ofReal]
  · refine (taylorLinearLayer L (dt : 𝕜)).hasSum_smul_repr_of_apply_eq_smul b
      (fun i ↦ ((1 + dt * lam i + dt ^ 2 / 2 * (lam i) ^ 2 : ℝ) : 𝕜)) (fun i ↦ ?_) u
    rw [taylorLinearLayer_apply, heig i, map_smul, heig i, smul_smul, smul_smul, smul_smul]
    nth_rw 1 [← one_smul 𝕜 (b i)]
    rw [← add_smul, ← add_smul]
    congr 1
    push_cast
    ring

/-- Parseval identity for the quadratic Taylor error in an orthonormal eigenbasis `(b, lam)` of `L`
with bounded real eigenvalues `|lam i| ≤ ‖L‖`: the squared norm error equals the unconditionally
convergent eigenmode sum `∑' i, |expQuadraticRemainder (dt * lam i)| ^ 2 * ‖b.repr u i‖ ^ 2`. -/
theorem norm_exp_sub_taylorLinearLayer_sq_eq_tsum {ι : Type*}
    (L : X →L[𝕜] X) (b : HilbertBasis ι 𝕜 X) (lam : ι → ℝ)
    (heig : ∀ i : ι, L (b i) = (lam i : 𝕜) • b i)
    (hlam : ∀ i : ι, |lam i| ≤ ‖L‖) (dt : ℝ) (u : X) :
    HasSum (fun i : ι ↦ |expQuadraticRemainder (dt * lam i)| ^ 2 * ‖b.repr u i‖ ^ 2)
      (‖NormedSpace.exp ((dt : 𝕜) • L) u - taylorLinearLayer L (dt : 𝕜) u‖ ^ 2) ∧
    ‖NormedSpace.exp ((dt : 𝕜) • L) u - taylorLinearLayer L (dt : 𝕜) u‖ ^ 2 =
      ∑' i : ι, |expQuadraticRemainder (dt * lam i)| ^ 2 * ‖b.repr u i‖ ^ 2 := by
  let T : X →L[𝕜] X := NormedSpace.exp ((dt : 𝕜) • L) - taylorLinearLayer L (dt : 𝕜)
  let M : ℝ := (|dt| * ‖L‖) ^ 3 / 6 * Real.exp (|dt| * ‖L‖)
  have hrem_bound : ∀ i : ι, |expQuadraticRemainder (dt * lam i)| ≤ M := fun i ↦ by
    have hle : |dt * lam i| ≤ |dt| * ‖L‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hlam i) (abs_nonneg dt)
    refine (abs_expQuadraticRemainder_le (dt * lam i)).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 3)
      (by norm_num)) (Real.exp_le_exp.mpr hle) (Real.exp_nonneg _) (by positivity)
  let d : lp (fun _ : ι ↦ 𝕜) ∞ :=
    ⟨fun i ↦ (expQuadraticRemainder (dt * lam i) : 𝕜),
      memℓp_infty ⟨M, by
        rintro _ ⟨i, rfl⟩
        dsimp only
        rw [RCLike.norm_ofReal]
        exact hrem_bound i⟩⟩
  have hT_sum : HasSum (fun i : ι ↦ d i • b.repr u i • b i) (T u) :=
    T.hasSum_smul_repr_of_apply_eq_smul b (fun i ↦ d i)
      (fun i ↦ exp_sub_taylorLinearLayer_apply_of_apply_eq_smul L (heig i) dt) u
  have hTu_eq : T u = b.repr.symm (lp.diagonalCLM (p := 2) d (b.repr u)) :=
    hT_sum.unique <| (b.hasSum_repr_symm (lp.diagonalCLM (p := 2) d (b.repr u))).congr_fun
      fun i ↦ by rw [lp.diagonalCLM_apply, mul_smul]
  have hrepr_Tu : ∀ i : ι, b.repr (T u) i = d i * b.repr u i := fun i ↦ by
    rw [hTu_eq, LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]
  have hparseval := RCLike.reCLM.hasSum (b.hasSum_inner_mul_inner (T u) (T u))
  have hsum : HasSum (fun i : ι ↦ |expQuadraticRemainder (dt * lam i)| ^ 2 * ‖b.repr u i‖ ^ 2)
      (‖T u‖ ^ 2) := by
    convert hparseval using 1
    · ext i
      rw [← inner_conj_symm (T u) (b i), ← b.repr_apply_apply (T u) i, hrepr_Tu i,
        RCLike.reCLM_apply, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re, norm_mul,
        mul_pow]
      change |expQuadraticRemainder (dt * lam i)| ^ 2 * ‖b.repr u i‖ ^ 2 =
        ‖(expQuadraticRemainder (dt * lam i) : 𝕜)‖ ^ 2 * ‖b.repr u i‖ ^ 2
      rw [RCLike.norm_ofReal]
    · rw [RCLike.reCLM_apply, inner_self_eq_norm_sq]
  exact ⟨hsum, hsum.tsum_eq.symm⟩

/-- Exact global quadratic Taylor error bound for any compact self-adjoint operator `L` on a
Hilbert space `X`: for every `dt : ℝ` and `u : X`, `‖exp((dt : 𝕜) • L) u - taylorLinearLayer L
(dt : 𝕜) u‖ ≤ (‖L‖^3 / 6 * exp(|dt| * ‖L‖) * ‖u‖) * |dt|^3`. -/
theorem norm_exp_sub_taylorLinearLayer_le_global
    {L : X →L[𝕜] X} (hL_compact : IsCompactOperator L) (hL_sa : IsSelfAdjoint L)
    (dt : ℝ) (u : X) :
    ‖NormedSpace.exp ((dt : 𝕜) • L) u - taylorLinearLayer L (dt : 𝕜) u‖ ≤
      (‖L‖ ^ 3 / 6 * Real.exp (|dt| * ‖L‖) * ‖u‖) * |dt| ^ 3 := by
  obtain ⟨s, b, lam, heig, hlam, -⟩ :=
    exists_hilbertBasis_eigendecomp_exp_and_taylor hL_compact hL_sa
  let M : ℝ := (|dt| * ‖L‖) ^ 3 / 6 * Real.exp (|dt| * ‖L‖)
  have hM0 : 0 ≤ M := by positivity
  have hrem : ∀ i : s, |expQuadraticRemainder (dt * lam i)| ≤ M := fun i ↦ by
    have hle : |dt * lam i| ≤ |dt| * ‖L‖ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hlam i) (abs_nonneg dt)
    refine (abs_expQuadraticRemainder_le (dt * lam i)).trans ?_
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 3)
      (by norm_num)) (Real.exp_le_exp.mpr hle) (Real.exp_nonneg _) (by positivity)
  refine (norm_exp_sub_taylorLinearLayer_le_of_eigenbasis L b lam heig hM0 hrem u).trans_eq ?_
  simp only [M]
  ring

/-- Repaired bounded-horizon `C * dt^3` quadratic Taylor error bound for any compact self-adjoint
operator `L` on a Hilbert space `X`: for `‖u‖ ≤ C₀` and `dt ∈ [0, dtMax]`, the error
`‖exp((dt : 𝕜) • L) u - taylorLinearLayer L (dt : 𝕜) u‖` is bounded by
`(‖L‖^3 / 6 * exp(dtMax * ‖L‖) * C₀) * dt^3` with a constant independent of `dt` on `[0, dtMax]`. -/
theorem norm_exp_sub_taylorLinearLayer_le_of_compact_isSelfAdjoint
    {L : X →L[𝕜] X} (hL_compact : IsCompactOperator L) (hL_sa : IsSelfAdjoint L)
    {C₀ dtMax : ℝ} {u : X} (hu : ‖u‖ ≤ C₀) {dt : ℝ} (hdt : dt ∈ Set.Icc 0 dtMax) :
    ‖NormedSpace.exp ((dt : 𝕜) • L) u - taylorLinearLayer L (dt : 𝕜) u‖ ≤
      (‖L‖ ^ 3 / 6 * Real.exp (dtMax * ‖L‖) * C₀) * dt ^ 3 := by
  have hdt0 : 0 ≤ dt := hdt.1
  have hdt_le : dt ≤ dtMax := hdt.2
  have hglob := norm_exp_sub_taylorLinearLayer_le_global hL_compact hL_sa dt u
  rw [abs_of_nonneg hdt0] at hglob
  refine hglob.trans ?_
  have hexp_le : Real.exp (dt * ‖L‖) ≤ Real.exp (dtMax * ‖L‖) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdt_le (norm_nonneg L))
  have hfac_le :
      ‖L‖ ^ 3 / 6 * Real.exp (dt * ‖L‖) * ‖u‖ ≤
        ‖L‖ ^ 3 / 6 * Real.exp (dtMax * ‖L‖) * C₀ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by positivity)) hu (norm_nonneg u)
      (by positivity)
  exact mul_le_mul_of_nonneg_right hfac_le (pow_nonneg hdt0 3)

end SpectralTaylorBounds

/-! ### 3. Dissipative Global Bound and Infinite-Dimensional Sharpness Counterexample -/

section DissipativeAndWitnesses

/-- Unbounded-horizon `C * dt^3` quadratic Taylor error bound for dissipative (`⟪L v, v⟫_ℝ ≤ 0`)
compact self-adjoint operators on a real Hilbert space: for `‖u‖ ≤ C₀` and all `dt ≥ 0`,
`‖exp(dt • L) u - taylorLinearLayer L dt u‖ ≤ (‖L‖^3 / 6 * C₀) * dt^3` with no upper restriction
on `dt`. -/
theorem norm_exp_sub_taylorLinearLayer_le_of_nonpos
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {L : X →L[ℝ] X} (hL_compact : IsCompactOperator L) (hL_sa : IsSelfAdjoint L)
    (hL_nonpos : ∀ v : X, ⟪L v, v⟫_ℝ ≤ 0) {C₀ : ℝ} {u : X} (hu : ‖u‖ ≤ C₀)
    {dt : ℝ} (hdt : 0 ≤ dt) :
    ‖NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u‖ ≤
      (‖L‖ ^ 3 / 6 * C₀) * dt ^ 3 := by
  obtain ⟨s, b, lam, heig, hlam, -⟩ :=
    exists_hilbertBasis_eigendecomp_exp_and_taylor (𝕜 := ℝ) hL_compact hL_sa
  let M : ℝ := ‖L‖ ^ 3 / 6 * dt ^ 3
  have hM0 : 0 ≤ M := by positivity
  have hrem : ∀ i : s, |expQuadraticRemainder (dt * lam i)| ≤ M := fun i ↦ by
    have hlam_nonpos : lam i ≤ 0 := by
      have hin := hL_nonpos (b i)
      rw [heig i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
        one_pow, mul_one] at hin
      exact hin
    have hprod_nonpos : dt * lam i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hdt hlam_nonpos
    have hle : |dt * lam i| ≤ dt * ‖L‖ := by
      rw [abs_mul, abs_of_nonneg hdt]
      exact mul_le_mul_of_nonneg_left (hlam i) hdt
    calc |expQuadraticRemainder (dt * lam i)|
        ≤ |dt * lam i| ^ 3 / 6 := abs_expQuadraticRemainder_le_of_nonpos hprod_nonpos
      _ ≤ (dt * ‖L‖) ^ 3 / 6 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hle 3) (by norm_num)
      _ = M := by
          simp only [M]
          ring
  have hbound := norm_exp_sub_taylorLinearLayer_le_of_eigenbasis (𝕜 := ℝ) L b lam heig hM0 hrem u
  have hmul : M * ‖u‖ ≤ M * C₀ := mul_le_mul_of_nonneg_left hu hM0
  exact hbound.trans (hmul.trans_eq (by simp only [M]; ring))

/-- The harmonic diagonal operator `IsCoercive.harmonicDiagOp` (`x ↦ (n ↦ x n / (n + 1))`) on
`ℓ²(ℕ, ℝ)` is self-adjoint. -/
theorem isSelfAdjoint_harmonicDiagOp : IsSelfAdjoint IsCoercive.harmonicDiagOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪IsCoercive.harmonicDiagOp x, y⟫_ℝ = ⟪x, IsCoercive.harmonicDiagOp y⟫_ℝ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [IsCoercive.harmonicDiagOp_apply, Real.inner_apply]
  ring

private lemma harmonicDiagOp_single_zero :
    IsCoercive.harmonicDiagOp (lp.single 2 0 (1 : ℝ)) = lp.single 2 0 (1 : ℝ) := by
  ext n
  rw [IsCoercive.harmonicDiagOp_apply, lp.single_apply]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [Pi.single_eq_of_ne hn]

/-- The operator norm of `IsCoercive.harmonicDiagOp` on `ℓ²(ℕ, ℝ)` equals `1`. -/
theorem norm_harmonicDiagOp : ‖IsCoercive.harmonicDiagOp‖ = 1 := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact IsCoercive.norm_harmonicDiagOp_le x
  · let e0 : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
    have he0_norm : ‖e0‖ = 1 := by
      rw [lp.norm_single (by norm_num), norm_one]
    have hle := IsCoercive.harmonicDiagOp.le_opNorm e0
    rw [harmonicDiagOp_single_zero, he0_norm, mul_one] at hle
    exact hle

/-- Unbounded-horizon sharpness counterexample on `ℓ²(ℕ, ℝ)`: although `IsCoercive.harmonicDiagOp`
is compact and self-adjoint and `u = lp.single 2 0 1` has `‖u‖ = 1`, there exists no global
constant `C : ℝ` bounding `‖exp(dt • harmonicDiagOp) u - taylorLinearLayer harmonicDiagOp dt u‖`
by `C * dt ^ 3` across all `dt > 0`. -/
theorem not_exists_global_cubic_bound_harmonicDiagOp :
    ¬ ∃ C : ℝ, ∀ dt : ℝ, 0 < dt →
      ‖NormedSpace.exp (dt • IsCoercive.harmonicDiagOp) (lp.single 2 0 (1 : ℝ)) -
        taylorLinearLayer IsCoercive.harmonicDiagOp dt (lp.single 2 0 (1 : ℝ))‖ ≤
          C * dt ^ 3 := by
  let u : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    rw [lp.norm_single (by norm_num), norm_one]
  have hu_eig : IsCoercive.harmonicDiagOp u = (1 : ℝ) • u := by
    rw [one_smul]
    exact harmonicDiagOp_single_zero
  rintro ⟨C, hC⟩
  let dt : ℝ := max 1 (24 * |C| + 1)
  have hdt_pos : 0 < dt := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiff :
      NormedSpace.exp (dt • IsCoercive.harmonicDiagOp) u -
          taylorLinearLayer IsCoercive.harmonicDiagOp dt u =
        expQuadraticRemainder dt • u := by
    have h := exp_sub_taylorLinearLayer_apply_of_apply_eq_smul (𝕜 := ℝ) (μ := 1)
      IsCoercive.harmonicDiagOp hu_eig dt
    rw [FunLike.coe_sub, Pi.sub_apply, mul_one] at h
    exact h
  have hspec := hC dt hdt_pos
  rw [hdiff, norm_smul, hu_norm, mul_one, Real.norm_eq_abs] at hspec
  have hquart := quartic_le_expQuadraticRemainder_of_nonneg hdt_pos.le
  have hle_abs : dt ^ 4 / 24 ≤ |C| * dt ^ 3 :=
    (hquart.trans (le_abs_self _)).trans (hspec.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hdt_pos.le 3)))
  have hdt3_pos : 0 < dt ^ 3 := pow_pos hdt_pos 3
  have hdiv : dt / 24 * dt ^ 3 ≤ |C| * dt ^ 3 := by
    linarith [show dt / 24 * dt ^ 3 = dt ^ 4 / 24 by ring]
  have hdt_le : dt / 24 ≤ |C| := le_of_mul_le_mul_right hdiv hdt3_pos
  have hdt_ge : 24 * |C| + 1 ≤ dt := le_max_right _ _
  linarith

/-- Infinite-dimensional `ℓ²(ℕ, ℝ)` non-vacuity and sharpness witness bundling infinite
dimensionality, compactness, self-adjointness, `‖L‖ = 1`, the repaired bounded-horizon `O(dt^3)`
error bound, the unbounded-horizon failure for positive eigenvalues, and the global `dt ≥ 0`
`O(dt^3)` bound for the dissipative operator `-L`. -/
theorem exists_infiniteDim_compact_selfAdjoint_taylor_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ L : lp (fun _ : ℕ ↦ ℝ) 2 →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 2,
        IsCompactOperator L ∧
        IsSelfAdjoint L ∧
        L ≠ 0 ∧
        (∀ (dtMax : ℝ) (u : lp (fun _ : ℕ ↦ ℝ) 2), ‖u‖ ≤ 1 → ∀ dt ∈ Set.Icc 0 dtMax,
          ‖NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u‖ ≤
            (1 / 6 * Real.exp dtMax) * dt ^ 3) ∧
        (∃ u : lp (fun _ : ℕ ↦ ℝ) 2, ‖u‖ = 1 ∧
          ¬ ∃ C : ℝ, ∀ dt : ℝ, 0 < dt →
            ‖NormedSpace.exp (dt • L) u - taylorLinearLayer L dt u‖ ≤ C * dt ^ 3) ∧
        (∀ (u : lp (fun _ : ℕ ↦ ℝ) 2), ‖u‖ ≤ 1 → ∀ dt : ℝ, 0 ≤ dt →
          ‖NormedSpace.exp (dt • (-L)) u - taylorLinearLayer (-L) dt u‖ ≤
            (1 / 6) * dt ^ 3) := by
  refine ⟨IsCoercive.not_finiteDimensional_lp_nat_real, IsCoercive.harmonicDiagOp,
    IsCoercive.isCompactOperator_harmonicDiagOp, isSelfAdjoint_harmonicDiagOp, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hnorm := norm_harmonicDiagOp
    rw [h0, norm_zero] at hnorm
    norm_num at hnorm
  · intro dtMax u hu dt hdt
    have h := norm_exp_sub_taylorLinearLayer_le_of_compact_isSelfAdjoint (𝕜 := ℝ)
      IsCoercive.isCompactOperator_harmonicDiagOp isSelfAdjoint_harmonicDiagOp hu hdt
    simp only [norm_harmonicDiagOp, one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq] at h
    exact h
  · refine ⟨lp.single 2 0 (1 : ℝ), ?_, not_exists_global_cubic_bound_harmonicDiagOp⟩
    rw [lp.norm_single (by norm_num), norm_one]
  · intro u hu dt hdt
    have hneg_nonpos : ∀ v : lp (fun _ : ℕ ↦ ℝ) 2, ⟪(-IsCoercive.harmonicDiagOp) v, v⟫_ℝ ≤ 0 :=
      fun v ↦ by
        rw [FunLike.coe_neg, Pi.neg_apply, inner_neg_left, Left.neg_nonpos_iff,
          lp.inner_eq_tsum]
        refine tsum_nonneg fun n ↦ ?_
        simp only [IsCoercive.harmonicDiagOp_apply, Real.inner_apply]
        have hpos : 0 < (n : ℝ) + 1 := by positivity
        rw [div_mul_eq_mul_div]
        exact div_nonneg (mul_self_nonneg (v n)) hpos.le
    have h := norm_exp_sub_taylorLinearLayer_le_of_nonpos
      IsCoercive.isCompactOperator_harmonicDiagOp.neg isSelfAdjoint_harmonicDiagOp.neg
      hneg_nonpos hu hdt
    rw [norm_neg, norm_harmonicDiagOp] at h
    exact h.trans_eq (by ring)

end DissipativeAndWitnesses

end Papers.arxiv_2606_22514
end
