module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weinan Wang, "A note on relativistic
   kinetic Schauder estimates", arXiv:2608.03126 (2026-08-04),
   https://arxiv.org/abs/2608.03126. Original paper copyright (c) 2026 Weinan Wang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2608_03126.Conjugation
public import Papers.arxiv_2608_03126.KolmogorovMode

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Relativistic Kinetic Counterexample and Failure of Momentum-Only Schauder Estimates

This module formalizes Section 3 of Weinan Wang's *A note on relativistic kinetic Schauder
estimates*:

1. **Counterexample family (`eq:rel-fN`, `cor`, `prop`)**: `relCounterexample` ($f_N$),
   `shiftedMode` ($\widehat{f}_N = 1 + f_N$), and `zeroSourceCoeff` ($c_N = s_N / \widehat{f}_N$).
2. **1D axis Hessian formula, lower bound, and finiteness**: explicit formula for
   `momHessian` along the $p_0$-axis, `-1` at $p = 0$, finiteness of `[D_p^2 f_N]_{C_p^\alpha}`,
   and the $c N^{\alpha / 3}$ lower bound on $\mathcal{Q}_{1/2}$.
3. **Theorem 3.1 (`thm:rel-counterexample`)**: bounds along $f_N$ and failure of the linear
   momentum-only Schauder estimate (`relCounterexample_theorem_bounds`,
   `no_momentum_only_linear_schauder`).
4. **Remark 3.2 (`rem:consistency`)**: `[s_N]_{C_x^{\alpha / 3}(\mathcal{Q}_1)} \asymp
   N^{\alpha / 3}` (`forcingMode_spatialHolderSeminorm_asymp`).
5. **Remark 3.3 (`rem:lorentz`)**: Lorentz-boost kinetic quasi-distance `lorentzKineticDist`,
   `lorentzHolderESeminorm`, `lorentzHolderSeminorm`, finiteness, and the $N^{\alpha / 3}$ lower
   bound on $D_p^2 f_N$.
6. **Corollary 3.4 (`cor:no-momentum-only-nonlinear-control`)**: failure of nonlinear
   momentum-only control (`no_momentum_only_nonlinear_schauder_fixed`,
   `no_momentum_only_nonlinear_schauder`).
7. **Proposition 3.5 (`prop:rel-zero-source`)**: zero-source variant with
   $[c_N]_{C_p^\alpha(\mathcal{Q}_1)} \le C_\alpha N^{(\alpha - 2)/3} \to 0$
   (`relCounterexample_zero_source`, `tendsto_zeroSourceCoeff_momentumHolderSeminorm`).

## Main declarations

* `Papers.arxiv_2608_03126.relCounterexample`, `Papers.arxiv_2608_03126.shiftedMode`,
  `Papers.arxiv_2608_03126.zeroSourceCoeff`
* `Papers.arxiv_2608_03126.contDiff_relCounterexample`,
  `Papers.arxiv_2608_03126.contDiff_shiftedMode`,
  `Papers.arxiv_2608_03126.isRelativisticSolutionOn_relCounterexample`,
  `Papers.arxiv_2608_03126.isRelativisticSolutionOn_shiftedMode`,
  `Papers.arxiv_2608_03126.shiftedMode_bounds_of_large`,
  `Papers.arxiv_2608_03126.contDiff_zeroSourceCoeff`,
  `Papers.arxiv_2608_03126.isRelativisticSolutionOn_zeroSource`
* `Papers.arxiv_2608_03126.momHessian_relCounterexample_axis_apply`,
  `Papers.arxiv_2608_03126.momHessian_relCounterexample_zero`,
  `Papers.arxiv_2608_03126.momentumHolderESeminorm_hessian_relCounterexample_lt_top`,
  `Papers.arxiv_2608_03126.momentumHolderSeminorm_hessian_relCounterexample_ge`
* `Papers.arxiv_2608_03126.relCounterexample_theorem_bounds`,
  `Papers.arxiv_2608_03126.no_momentum_only_linear_schauder`
* `Papers.arxiv_2608_03126.forcingMode_spatialHolderSeminorm_asymp`
* `Papers.arxiv_2608_03126.lorentzKineticDist`,
  `Papers.arxiv_2608_03126.lorentzHolderESeminorm`,
  `Papers.arxiv_2608_03126.lorentzHolderSeminorm`,
  `Papers.arxiv_2608_03126.lorentzHolderESeminorm_hessian_relCounterexample_lt_top`,
  `Papers.arxiv_2608_03126.lorentzHolderSeminorm_hessian_relCounterexample_ge`
* `Papers.arxiv_2608_03126.no_momentum_only_nonlinear_schauder_fixed`,
  `Papers.arxiv_2608_03126.no_momentum_only_nonlinear_schauder`
* `Papers.arxiv_2608_03126.relCounterexample_zero_source`,
  `Papers.arxiv_2608_03126.tendsto_zeroSourceCoeff_momentumHolderSeminorm`

## Source correspondence

Corresponds to `0803.tex` (`arXiv:2608.03126`, lines 184–434):

* `\label{eq:rel-fN}` (lines 192–198): `relCounterexample`,
  `isRelativisticSolutionOn_relCounterexample`.
* `\label{thm:rel-counterexample}` (lines 205–308): `momHessian_relCounterexample_axis_apply`,
  `momHessian_relCounterexample_zero`, `relCounterexample_theorem_bounds`,
  `no_momentum_only_linear_schauder`.
* `\label{rem:consistency}` (lines 310–316): `forcingMode_spatialHolderSeminorm_asymp`.
* `\label{rem:lorentz}` (lines 318–324): `lorentzKineticDist`, `lorentzHolderESeminorm`,
  `lorentzHolderSeminorm`, `lorentzHolderSeminorm_hessian_relCounterexample_ge`.
* `\label{cor:no-momentum-only-nonlinear-control}` (lines 326–377): `shiftedMode`,
  `no_momentum_only_nonlinear_schauder_fixed`, `no_momentum_only_nonlinear_schauder`.
* `\label{prop:rel-zero-source}` (lines 379–434): `zeroSourceCoeff`,
  `relCounterexample_zero_source`, `tendsto_zeroSourceCoeff_momentumHolderSeminorm`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_03126

open scoped ENNReal InnerProductSpace Topology Matrix Matrix.Norms.Frobenius MatrixOrder

/-! ### Section 1: Counterexample Family (`eq:rel-fN`, `cor`, `prop`) -/

section CounterexampleFamily

/-- Pulled-back one-frequency Kolmogorov mode $f_N(x, p) = u_N(x, \Phi(p))$. -/
def relCounterexample (N : ℝ) (x p : E3) : ℝ :=
  kolmogorovMode N x (MeasureTheory.relativisticVelocity p)

/-- Definitional equality for `relCounterexample`. -/
theorem relCounterexample_def (N : ℝ) (x p : E3) :
    relCounterexample N x p = kolmogorovMode N x (MeasureTheory.relativisticVelocity p) := rfl

/-- Shifted mode $\widehat{f}_N(x, p) = \widetilde{f}_N(x, p) = 1 + f_N(x, p)$. -/
def shiftedMode (N : ℝ) (x p : E3) : ℝ := 1 + relCounterexample N x p

/-- Definitional equality for `shiftedMode`. -/
theorem shiftedMode_def (N : ℝ) (x p : E3) :
    shiftedMode N x p = 1 + relCounterexample N x p := rfl

/-- Zeroth-order coefficient $c_N(x, p) = s_N(x) / \widehat{f}_N(x, p)$ for the zero-source
equation. -/
def zeroSourceCoeff (N : ℝ) (x p : E3) : ℝ := forcingMode N x / shiftedMode N x p

/-- Definitional equality for `zeroSourceCoeff`. -/
theorem zeroSourceCoeff_def (N : ℝ) (x p : E3) :
    zeroSourceCoeff N x p = forcingMode N x / shiftedMode N x p := rfl

/-- Smoothness (`ContDiff ℝ ⊤`) of `relCounterexample N` on $\mathbb{R} \times \mathbb{R}^3
\times \mathbb{R}^3$ for `0 < N`. -/
theorem contDiff_relCounterexample {N : ℝ} (hN : 0 < N) :
    ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ relCounterexample N z.2.1 z.2.2) := by
  have hcomp : ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦
      kolmogorovMode N z.2.1 (MeasureTheory.relativisticVelocity z.2.2)) :=
    (contDiff_kolmogorovMode hN).comp ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_relativisticVelocity.comp (contDiff_snd.comp contDiff_snd)))
  simpa [relCounterexample_def] using hcomp

/-- Smoothness (`ContDiff ℝ ⊤`) of `shiftedMode N` on $\mathbb{R} \times \mathbb{R}^3 \times
\mathbb{R}^3$ for `0 < N`. -/
theorem contDiff_shiftedMode {N : ℝ} (hN : 0 < N) :
    ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ shiftedMode N z.2.1 z.2.2) := by
  rw [show (fun z : ℝ × E3 × E3 ↦ shiftedMode N z.2.1 z.2.2) =
      fun z ↦ 1 + relCounterexample N z.2.1 z.2.2 from funext fun z ↦ shiftedMode_def _ _ _]
  exact contDiff_const.add (contDiff_relCounterexample hN)

/-- Classical solution property of `relCounterexample N` on $\mathcal{Q}_r$ for `0 < r` and
`0 < N`. -/
theorem isRelativisticSolutionOn_relCounterexample {r N : ℝ} (hr : 0 < r) (hN : 0 < N) :
    IsRelativisticSolutionOn r coeffA coeffB
      (fun z ↦ forcingMode N z.2.1) (fun z ↦ relCounterexample N z.2.1 z.2.2) := by
  let u : ℝ × E3 × E3 → ℝ := fun z ↦ kolmogorovMode N z.2.1 z.2.2
  let s : ℝ × E3 → ℝ := fun z ↦ forcingMode N z.2
  have hu : ContDiff ℝ ⊤ u := (contDiff_kolmogorovMode hN).comp
    ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))
  have hs : ContDiff ℝ ⊤ s := (contDiff_forcingMode N).comp contDiff_snd
  have hkolmo : ∀ t x v, IsKolmogorovSolutionAt (fun z ↦ s (z.1, z.2.1)) u t x v :=
    fun t x v ↦ by
      rw [isKolmogorovSolutionAt_def, timeDeriv_def, spaceGrad_def]
      exact kolmogorovMode_solves_pde hN t x v
  simpa only [u, s, relCounterexample_def] using
    isRelativisticSolutionOn_of_kolmogorov hr hu hs hkolmo

/-- Classical solution property of `shiftedMode N` on $\mathcal{Q}_r$ for `0 < r` and `0 < N`. -/
theorem isRelativisticSolutionOn_shiftedMode {r N : ℝ} (hr : 0 < r) (hN : 0 < N) :
    IsRelativisticSolutionOn r coeffA coeffB
      (fun z ↦ forcingMode N z.2.1) (fun z ↦ shiftedMode N z.2.1 z.2.2) := by
  have hrel := isRelativisticSolutionOn_relCounterexample hr hN
  rw [isRelativisticSolutionOn_def] at hrel ⊢
  rcases hrel with ⟨hr0, hf, hs, hsol⟩
  have hshift_eq : (fun z : ℝ × E3 × E3 ↦ shiftedMode N z.2.1 z.2.2) =
      fun z ↦ 1 + relCounterexample N z.2.1 z.2.2 := funext fun z ↦ shiftedMode_def _ _ _
  refine ⟨hr0, hshift_eq ▸ contDiffOn_const.add hf, hs, fun t x p hz ↦ ?_⟩
  have hderiv : derivWithin (fun _ : ℝ ↦ shiftedMode N x p) (Set.Ioc (-(r ^ 2)) 0) t =
      derivWithin (fun _ : ℝ ↦ relCounterexample N x p) (Set.Ioc (-(r ^ 2)) 0) t := by simp
  rw [hshift_eq, hderiv, spaceGrad_const_add, momHessian_const_add, momGrad_const_add]
  exact hsol t x p hz

private lemma norm_exp_I_mul_real (a : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  have hre : (Complex.I * (a : ℂ)).re = 0 := by simp [Complex.mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero]

private lemma abs_relCounterexample_le {N : ℝ} (hN : 0 < N) (x p : E3) :
    |relCounterexample N x p| ≤
      (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))) * N ^ (-(2 / 3 : ℝ)) := by
  rw [relCounterexample_def, kolmogorovMode_def]
  have hexp : ‖Complex.exp (Complex.I * (N : ℂ) * (x 0 : ℂ))‖ = 1 := by
    rw [show Complex.I * (N : ℂ) * (x 0 : ℂ) = Complex.I * ((N * x 0 : ℝ) : ℂ) by
      push_cast; ring]
    exact norm_exp_I_mul_real (N * x 0)
  calc |(Complex.exp (Complex.I * N * x 0) *
          kolmogorovIntegral N ((MeasureTheory.relativisticVelocity p) 0)).re|
      ≤ ‖Complex.exp (Complex.I * N * x 0) *
          kolmogorovIntegral N ((MeasureTheory.relativisticVelocity p) 0)‖ :=
        Complex.abs_re_le_norm _
    _ = ‖kolmogorovIntegral N ((MeasureTheory.relativisticVelocity p) 0)‖ := by
        rw [norm_mul, hexp, one_mul]
    _ ≤ (∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))) * N ^ (-(2 / 3 : ℝ)) :=
        norm_kolmogorovIntegral_le hN _

/-- Uniform pointwise bounds $1/2 \le \widehat{f}_N(x, p) \le 3/2$ for all sufficiently large $N$.
-/
theorem shiftedMode_bounds_of_large :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ x p : E3, 1 / 2 ≤ shiftedMode N x p ∧ shiftedMode N x p ≤ 3 / 2 := by
  let C₀ : ℝ := ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))
  have hC₀ : 0 < C₀ := integral_exp_neg_cubic_pos
  let N₀ : ℕ := max 1 (Nat.ceil ((2 * C₀) ^ 2))
  refine ⟨N₀, le_max_left _ _, fun N hN x p ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsqrt : 2 * C₀ ≤ Real.sqrt (N : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * C₀)]
    exact Real.sqrt_le_sqrt ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN))
  have hrpow : (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (Real.sqrt (N : ℝ))⁻¹ := by
    calc (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = (Real.sqrt (N : ℝ))⁻¹ := by rw [Real.rpow_neg hN_pos.le, Real.sqrt_eq_rpow]
  have habs : |relCounterexample (N : ℝ) x p| ≤ 1 / 2 := by
    calc |relCounterexample (N : ℝ) x p| ≤ C₀ * (N : ℝ) ^ (-(2 / 3 : ℝ)) :=
          abs_relCounterexample_le hN_pos x p
      _ ≤ C₀ * (Real.sqrt (N : ℝ))⁻¹ := mul_le_mul_of_nonneg_left hrpow hC₀.le
      _ ≤ C₀ / (2 * C₀) := by
          rw [← div_eq_mul_inv]; exact div_le_div_of_nonneg_left hC₀.le (by positivity) hsqrt
      _ = 1 / 2 := by field_simp [hC₀.ne']
  have hbounds := abs_le.mp habs
  rw [shiftedMode_def]; exact ⟨by linarith, by linarith⟩

/-- Smoothness (`ContDiff ℝ ⊤`) of `zeroSourceCoeff N` when `0 < N` and `shiftedMode N` never
vanishes. -/
theorem contDiff_zeroSourceCoeff {N : ℝ} (hN : 0 < N)
    (hne : ∀ x p : E3, shiftedMode N x p ≠ 0) :
    ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ zeroSourceCoeff N z.2.1 z.2.2) := by
  rw [show (fun z : ℝ × E3 × E3 ↦ zeroSourceCoeff N z.2.1 z.2.2) =
      fun z ↦ forcingMode N z.2.1 / shiftedMode N z.2.1 z.2.2 from
    funext fun z ↦ zeroSourceCoeff_def _ _ _]
  exact ((contDiff_forcingMode N).comp (contDiff_fst.comp contDiff_snd)).div
    (contDiff_shiftedMode hN) fun z ↦ hne z.2.1 z.2.2

/-- Classical zero-source solution property of `shiftedMode N` on $\mathcal{Q}_r$ with zeroth-order
coefficient `zeroSourceCoeff N`. -/
theorem isRelativisticSolutionOn_zeroSource {r N : ℝ} (hr : 0 < r) (hN : 0 < N)
    (hne : ∀ x p : E3, shiftedMode N x p ≠ 0) :
    IsRelativisticSolutionOn r coeffA coeffB
      (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2 * shiftedMode N z.2.1 z.2.2)
      (fun z ↦ shiftedMode N z.2.1 z.2.2) := by
  have hsrc : (fun z : ℝ × E3 × E3 ↦ zeroSourceCoeff N z.2.1 z.2.2 * shiftedMode N z.2.1 z.2.2) =
      fun z ↦ forcingMode N z.2.1 := by
    ext z; rw [zeroSourceCoeff_def, div_mul_cancel₀ _ (hne z.2.1 z.2.2)]
  rw [hsrc]; exact isRelativisticSolutionOn_shiftedMode hr hN

end CounterexampleFamily

/-! ### Section 2: 1D Axis Hessian Formula, Lower Bound, and Finiteness -/

section HessianAnalysis

private lemma norm_single_zero : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by
  simp [PiLp.norm_single]

private lemma single_zero_apply_zero : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 1 := by simp

private lemma relativisticVelocity_smul_single_zero (s : ℝ) :
    (MeasureTheory.relativisticVelocity (s • EuclideanSpace.single (0 : Fin 3) 1)) 0 =
      s / Real.sqrt (1 + s ^ 2) := by
  have hnorm : ‖s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ ^ 2 = s ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, norm_single_zero, mul_one, sq_abs]
  rw [MeasureTheory.relativisticVelocity_def, MeasureTheory.lorentzFactor_def, hnorm,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, single_zero_apply_zero,
    mul_one, inv_mul_eq_div]

private lemma deriv_deriv_axis_eq_momHessian {g : E3 → ℝ} (hg : ContDiff ℝ 2 g) (u : ℝ) :
    deriv (deriv (fun s : ℝ ↦ g (s • EuclideanSpace.single (0 : Fin 3) 1))) u =
      fderiv ℝ (fun q : E3 ↦ fderiv ℝ g q (EuclideanSpace.single (0 : Fin 3) 1))
        (u • EuclideanSpace.single (0 : Fin 3) 1) (EuclideanSpace.single (0 : Fin 3) 1) := by
  let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) 1
  have hline : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ t • e₀) e₀ s := fun s ↦ by
    simpa using (hasDerivAt_id s).smul_const e₀
  have hd1 : deriv (fun t : ℝ ↦ g (t • e₀)) = fun s ↦ fderiv ℝ g (s • e₀) e₀ := funext fun s ↦
    ((hg.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt s (hline s)).deriv
  rw [hd1]
  have hfderiv : Differentiable ℝ (fun q : E3 ↦ fderiv ℝ g q e₀) :=
    ((ContinuousLinearMap.apply ℝ ℝ e₀).contDiff.comp
      (hg.fderiv_right (m := 1) (by norm_num))).differentiable one_ne_zero
  exact ((hfderiv (u • e₀)).hasFDerivAt.comp_hasDerivAt u (hline u)).deriv

private lemma hasDerivAt_relVelAxis (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / Real.sqrt (1 + t ^ 2)) ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  have hprod := (hasDerivAt_id u).fun_mul (hinner.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl hpos.ne'))
  have hfun : (fun t : ℝ ↦ t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun t ↦ t / Real.sqrt (1 + t ^ 2) := by
    ext t; rw [Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  rw [show (fun t : ℝ ↦ id t * (1 + t ^ 2) ^ (-(1 / 2 : ℝ))) =
      fun t ↦ t / Real.sqrt (1 + t ^ 2) from hfun] at hprod
  refine hprod.congr_deriv ?_
  have hpow : (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) = (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + u ^ 2) := by
    rw [← Real.rpow_add_one hpos.ne']; norm_num
  rw [show -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by norm_num]
  calc 1 * (1 + u ^ 2) ^ (-(1 / 2 : ℝ)) +
        u * (2 * u * -(1 / 2 : ℝ) * (1 + u ^ 2) ^ (-(3 / 2 : ℝ)))
      = (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + u ^ 2) - u ^ 2 * (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) := by
          rw [hpow]; ring
    _ = (1 + u ^ 2) ^ (-(3 / 2 : ℝ)) := by ring

private lemma hasDerivAt_relVelAxisDeriv (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) ^ (-(3 / 2 : ℝ)))
      (-3 * u * (1 + u ^ 2) ^ (-(5 / 2 : ℝ))) u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hinner : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add 1
  refine (hinner.rpow_const (p := -(3 / 2 : ℝ)) (Or.inl hpos.ne')).congr_deriv ?_
  rw [show -(3 / 2 : ℝ) - 1 = -(5 / 2 : ℝ) by norm_num]; ring

/-- Explicit 1D axis formula for the $(0, 0)$ entry of `momHessian` of `relCounterexample N` at
$(0, 0, u e_0)$. -/
theorem momHessian_relCounterexample_axis_apply {N : ℝ} (hN : 0 < N) (u : ℝ) :
    momHessian (fun z ↦ relCounterexample N z.2.1 z.2.2) 0 0
      (u • EuclideanSpace.single 0 1) 0 0 =
      (deriv (deriv (kolmogorovIntegral N)) (u / Real.sqrt (1 + u ^ 2))).re *
          ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 +
        (deriv (kolmogorovIntegral N) (u / Real.sqrt (1 + u ^ 2))).re *
          (-3 * u * (1 + u ^ 2) ^ (-(5 / 2 : ℝ))) := by
  let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) 1
  let phi : ℝ → ℝ := fun t ↦ t / Real.sqrt (1 + t ^ 2)
  let phi' : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-(3 / 2 : ℝ))
  let phi'' : ℝ → ℝ := fun t ↦ -3 * t * (1 + t ^ 2) ^ (-(5 / 2 : ℝ))
  have hg : ContDiff ℝ 2 (fun q : E3 ↦ relCounterexample N 0 q) :=
    ((contDiff_relCounterexample hN).of_le le_top).comp
      ((contDiff_const (c := (0 : ℝ))).prodMk ((contDiff_const (c := (0 : E3))).prodMk contDiff_id))
  rw [momHessian_apply]
  change fderiv ℝ (fun q ↦ fderiv ℝ (fun q' ↦ relCounterexample N 0 q') q e₀) (u • e₀) e₀ = _
  rw [← deriv_deriv_axis_eq_momHessian hg u]
  have haxis : (fun t : ℝ ↦ relCounterexample N 0 (t • e₀)) =
      fun t : ℝ ↦ (kolmogorovIntegral N (phi t)).re := by
    ext t
    have hvel := relativisticVelocity_smul_single_zero t
    simp only [relCounterexample_def, kolmogorovMode_def, PiLp.zero_apply, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, one_mul, phi]
    change (kolmogorovIntegral N ((MeasureTheory.relativisticVelocity (t • e₀)) 0)).re = _
    rw [hvel]
  rw [haxis]
  have hI : ContDiff ℝ ⊤ (kolmogorovIntegral N) := contDiff_kolmogorovIntegral hN
  have hd_re : deriv (fun s : ℝ ↦ (kolmogorovIntegral N (phi s)).re) =
      fun t ↦ ((phi' t : ℂ) * deriv (kolmogorovIntegral N) (phi t)).re := by
    ext t
    have hs := (hI.differentiable (by simp) (phi t)).hasDerivAt.scomp t (hasDerivAt_relVelAxis t)
    rw [Complex.real_smul] at hs
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hs).deriv
  rw [hd_re]
  have hI' : Differentiable ℝ (deriv (kolmogorovIntegral N)) := by
    have hderiv_eq : deriv (kolmogorovIntegral N) = fun t ↦ fderiv ℝ (kolmogorovIntegral N) t 1 :=
      funext fun t ↦ ((hI.differentiable (by simp) t).hasFDerivAt.hasDerivAt.deriv).symm
    rw [hderiv_eq]
    exact ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).contDiff.comp
      ((hI.fderiv_right (m := 1) le_top).of_le le_rfl)).differentiable one_ne_zero
  have hd_phi' : HasDerivAt (fun t : ℝ ↦ (phi' t : ℂ)) (phi'' u : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_relVelAxisDeriv u)
  have hd_I' : HasDerivAt (fun t : ℝ ↦ deriv (kolmogorovIntegral N) (phi t))
      ((phi' u : ℂ) * deriv (deriv (kolmogorovIntegral N)) (phi u)) u := by
    have hs := (hI' (phi u)).hasDerivAt.scomp u (hasDerivAt_relVelAxis u)
    rwa [Complex.real_smul] at hs
  have hre2 : HasDerivAt (fun t ↦ ((phi' t : ℂ) * deriv (kolmogorovIntegral N) (phi t)).re)
      (((phi'' u : ℂ) * deriv (kolmogorovIntegral N) (phi u) +
        (phi' u : ℂ) * ((phi' u : ℂ) * deriv (deriv (kolmogorovIntegral N)) (phi u))).re) u :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt u (hd_phi'.fun_mul hd_I')
  rw [hre2.deriv]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]
  change phi'' u * (deriv (kolmogorovIntegral N) (phi u)).re +
      phi' u * (phi' u * (deriv (deriv (kolmogorovIntegral N)) (phi u)).re) = _
  ring

/-- Exact $(0, 0)$ momentum Hessian value at the origin $(0, 0, 0)$: equals $-1$ for all
`0 < N`. -/
theorem momHessian_relCounterexample_zero {N : ℝ} (hN : 0 < N) :
    momHessian (fun z ↦ relCounterexample N z.2.1 z.2.2) 0 0 0 0 0 = -1 := by
  have h := momHessian_relCounterexample_axis_apply hN 0
  simp only [zero_smul, zero_div, sq, mul_zero, add_zero, Real.one_rpow, mul_one] at h
  rw [h, deriv_deriv_kolmogorovIntegral_eq hN 0, mul_zero, deriv_deriv_normalizedIntegral_zero]
  simp

/-- Smoothness (`ContDiff ℝ ⊤`) of the momentum Hessian matrix $z \mapsto D_p^2 f(z)$ for any
$C^\infty$ function $f : \mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$. -/
theorem contDiff_momHessian {f : ℝ × E3 × E3 → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ momHessian f z.1 z.2.1 z.2.2) := by
  let L : E3 →L[ℝ] ℝ × E3 × E3 :=
    (ContinuousLinearMap.inr ℝ ℝ (E3 × E3)).comp (ContinuousLinearMap.inr ℝ E3 E3)
  have hL : ∀ t : ℝ, ∀ x q : E3, HasFDerivAt (fun q' : E3 ↦ (t, x, q')) L q := fun t x q ↦
    ((hasFDerivAt_const (𝕜 := ℝ) t q).prodMk
      ((hasFDerivAt_const (𝕜 := ℝ) x q).prodMk (hasFDerivAt_id (𝕜 := ℝ) q))).congr_fderiv
      (by ext w <;> simp [L])
  let g₁ : Fin 3 → ℝ × E3 × E3 → ℝ := fun j w ↦ fderiv ℝ f w (L (EuclideanSpace.single j 1))
  have hg₁ : ∀ j : Fin 3, ContDiff ℝ ⊤ (g₁ j) := fun j ↦
    (ContinuousLinearMap.apply ℝ ℝ (L (EuclideanSpace.single j 1))).contDiff.comp
      (hf.fderiv_right le_top)
  let g₂ : Fin 3 → Fin 3 → ℝ × E3 × E3 → ℝ :=
    fun i j w ↦ fderiv ℝ (g₁ j) w (L (EuclideanSpace.single i 1))
  have hg₂ : ∀ i j : Fin 3, ContDiff ℝ ⊤ (g₂ i j) := fun i j ↦
    (ContinuousLinearMap.apply ℝ ℝ (L (EuclideanSpace.single i 1))).contDiff.comp
      ((hg₁ j).fderiv_right le_top)
  have hsum : (fun z : ℝ × E3 × E3 ↦ momHessian f z.1 z.2.1 z.2.2) =
      fun z ↦ ∑ i : Fin 3, ∑ j : Fin 3,
        (g₂ i j z) • (Matrix.of fun a b : Fin 3 ↦ if a = i ∧ b = j then (1 : ℝ) else 0) := by
    ext z a b
    have hfun_eq : (fun q ↦ fderiv ℝ (fun q' ↦ f (z.1, z.2.1, q')) q
        (EuclideanSpace.single b 1)) = fun q ↦ g₁ b (z.1, z.2.1, q) := by
      ext q
      have hcomp := (hf.differentiable (by simp) (z.1, z.2.1, q)).hasFDerivAt.comp q
        (hL z.1 z.2.1 q)
      change fderiv ℝ (f ∘ fun q' ↦ (z.1, z.2.1, q')) q (EuclideanSpace.single b 1) = _
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    have hg_at := ((hg₁ b).differentiable (by simp) (z.1, z.2.1, z.2.2)).hasFDerivAt.comp z.2.2
      (hL z.1 z.2.1 z.2.2)
    rw [momHessian_apply, hfun_eq]
    change fderiv ℝ (g₁ b ∘ fun q ↦ (z.1, z.2.1, q)) z.2.2 (EuclideanSpace.single a 1) = _
    rw [hg_at.fderiv, ContinuousLinearMap.comp_apply]
    simp [g₂, Matrix.sum_apply, Matrix.of_apply, ite_and]
  rw [hsum]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hg₂ i j).smul contDiff_const

private lemma contDiff_kineticCylinder_lipschitz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : ℝ × E3 × E3 → F} (hh : ContDiff ℝ 1 h) {r : ℝ} (hr : 0 < r) :
    ∃ K : NNReal, LipschitzOnWith K h (kineticCylinder r) := by
  let S : Set (ℝ × E3 × E3) :=
    Set.Icc (-(r ^ 2)) 0 ×ˢ Metric.closedBall (0 : E3) (r ^ 3) ×ˢ Metric.closedBall (0 : E3) r
  have hS_compact : IsCompact S :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hS_conv : Convex ℝ S :=
    (convex_Icc _ _).prod ((convex_closedBall _ _).prod (convex_closedBall _ _))
  have hS_ne : S.Nonempty := ⟨((0 : ℝ), (0 : E3), (0 : E3)),
    ⟨⟨by linarith [sq_pos_of_pos hr], le_rfl⟩,
      Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self hr.le⟩⟩
  have hsub : kineticCylinder r ⊆ S := fun z hz ↦ by
    rw [mem_kineticCylinder_iff] at hz
    exact ⟨Set.Ioc_subset_Icc_self hz.1,
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz.2.1.le),
      Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hz.2.2.le)⟩
  obtain ⟨z₀, -, hz₀⟩ := hS_compact.exists_isMaxOn hS_ne
    (hh.continuous_fderiv one_ne_zero).norm.continuousOn
  exact ⟨⟨‖fderiv ℝ h z₀‖, norm_nonneg _⟩, (hS_conv.lipschitzOnWith_of_nnNorm_fderiv_le
    (fun z _ ↦ hh.differentiable one_ne_zero z) (fun z hz ↦ hz₀ hz)).mono hsub⟩

/-- Finiteness of the momentum $\alpha$-Hölder seminorm of $D_p^2 f_N$ on $\mathcal{Q}_{1/2}$
for $\alpha \le 1$ and $0 < N$. -/
theorem momentumHolderESeminorm_hessian_relCounterexample_lt_top
    {α N : ℝ} (hα : α ≤ 1) (hN : 0 < N) :
    momentumHolderESeminorm α (kineticCylinder (1 / 2))
      (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) < ⊤ := by
  let h : ℝ × E3 × E3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2
  obtain ⟨K, hlip⟩ := contDiff_kineticCylinder_lipschitz
    ((contDiff_momHessian (contDiff_relCounterexample hN)).of_le le_top)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine momentumHolderESeminorm_lt_top_of_bound (C := K) fun z hz p' hz' hpos hlt ↦ ?_
  have hnorm : ‖h z - h (z.1, z.2.1, p')‖ ≤ (K : ℝ) * ‖z.2.2 - p'‖ := by
    simpa [Prod.norm_def] using hlip.norm_sub_le hz hz'
  have hpow : ‖z.2.2 - p'‖ ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one (norm_nonneg _) (by linarith) (sub_nonneg.mpr hα)
  calc ‖h z - h (z.1, z.2.1, p')‖ / ‖z.2.2 - p'‖ ^ α
      ≤ ((K : ℝ) * ‖z.2.2 - p'‖) / ‖z.2.2 - p'‖ ^ α :=
        div_le_div_of_nonneg_right hnorm (Real.rpow_pos_of_pos hpos α).le
    _ = (K : ℝ) * ‖z.2.2 - p'‖ ^ (1 - α) := by rw [mul_div_assoc, Real.rpow_sub hpos, Real.rpow_one]
    _ ≤ K := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow K.coe_nonneg

private lemma one_sub_add_sq_neg_three_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ 1 - ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 ∧
      1 - ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ 7 * u := by
  have hpos : 0 < 1 + u ^ 2 := by positivity
  have hpow3 : ((1 + u ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 = ((1 + u ^ 2) ^ 3)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le]; norm_num
  rw [hpow3]
  have hcube : 1 ≤ (1 + u ^ 2) ^ 3 := one_le_pow₀ (by nlinarith)
  refine ⟨by linarith [inv_le_one_of_one_le₀ hcube], ?_⟩
  have hu2 : u ^ 2 ≤ u := by nlinarith
  have hu4 : u ^ 4 ≤ u ^ 2 := by rw [show u ^ 4 = u ^ 2 * u ^ 2 by ring]; nlinarith
  have hu6 : u ^ 6 ≤ u ^ 2 := by rw [show u ^ 6 = u ^ 2 * u ^ 4 by ring]; nlinarith
  have hdiff : (1 + u ^ 2) ^ 3 - 1 ≤ 7 * u := by
    linarith [show (1 + u ^ 2) ^ 3 - 1 = 3 * u ^ 2 + 3 * u ^ 4 + u ^ 6 by ring]
  calc 1 - ((1 + u ^ 2) ^ 3)⁻¹ = ((1 + u ^ 2) ^ 3 - 1) * ((1 + u ^ 2) ^ 3)⁻¹ := by
        field_simp [hcube]
    _ ≤ (7 * u) * 1 :=
        mul_le_mul hdiff (inv_le_one_of_one_le₀ hcube) (by positivity) (by positivity)
    _ = 7 * u := mul_one _

private lemma exists_momHessian_relCounterexample_witness :
    ∃ C₁ > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ p_N : E3, 0 < ‖p_N‖ ∧ ‖p_N‖ < 1 / 2 ∧
        ‖p_N‖ ≤ C₁ * (N : ℝ) ^ (-(1 / 3 : ℝ)) ∧
        1 / 4 ≤ ‖momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) 0 0 p_N -
          momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) 0 0 0‖ := by
  obtain ⟨Y, hY_pos, hY_gap⟩ := exists_pos_abs_re_deriv_deriv_normalizedIntegral_sub_ge
  let K₁ : ℝ := |(deriv (deriv normalizedIntegral) Y).re|
  let K₂ : ℝ := |(deriv normalizedIntegral Y).re|
  let δ : ℝ := min (1 / 4) (1 / (8 * (7 * K₁ + 3 * K₂) + 1))
  have hδ_pos : 0 < δ := by positivity
  let N₀ : ℕ := max 1 (Nat.ceil ((Y / δ) ^ 3))
  refine ⟨4 * Y / 3, by positivity, N₀, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hy_bound : Y * (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ δ := by
    have hpow : Y / δ ≤ (N : ℝ) ^ (1 / 3 : ℝ) := by
      have h1 : ((Y / δ) ^ 3) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow
        (by positivity)
        ((Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 _).trans hN)) (by norm_num)
      rwa [← Real.rpow_natCast (Y / δ) 3, ← Real.rpow_mul (by positivity),
        show ((3 : ℕ) : ℝ) * (1 / 3 : ℝ) = 1 by norm_num, Real.rpow_one] at h1
    rw [Real.rpow_neg hN_pos.le, mul_inv_le_iff₀ (Real.rpow_pos_of_pos hN_pos _)]
    calc Y = (Y / δ) * δ := by field_simp [hδ_pos.ne']
      _ ≤ (N : ℝ) ^ (1 / 3 : ℝ) * δ := mul_le_mul_of_nonneg_right hpow hδ_pos.le
      _ = δ * (N : ℝ) ^ (1 / 3 : ℝ) := mul_comm _ _
  let e₀ : E3 := EuclideanSpace.single (0 : Fin 3) 1
  set y_N : ℝ := Y * (N : ℝ) ^ (-(1 / 3 : ℝ))
  have hy_pos : 0 < y_N := by positivity
  have hy_q : y_N ≤ 1 / 4 := hy_bound.trans (min_le_left _ _)
  have hy_err : y_N ≤ 1 / (8 * (7 * K₁ + 3 * K₂) + 1) := hy_bound.trans (min_le_right _ _)
  set v_N : E3 := y_N • e₀
  set p_N : E3 := relMomentum v_N
  have hv_norm : ‖v_N‖ = y_N := by
    rw [norm_smul, Real.norm_of_nonneg hy_pos.le, norm_single_zero, mul_one]
  have hv_lt : ‖v_N‖ < 1 := by linarith
  have hsqrt_ge : 3 / 4 ≤ Real.sqrt (1 - ‖v_N‖ ^ 2) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_le_sqrt (by rw [hv_norm]; nlinarith)
  set u_N : ℝ := y_N / Real.sqrt (1 - ‖v_N‖ ^ 2)
  have hu_pos : 0 < u_N := div_pos hy_pos (by linarith)
  have hu_le : u_N ≤ (4 / 3) * y_N := by
    rw [div_le_iff₀ (by linarith)]
    calc y_N = (4 / 3) * y_N * (3 / 4) := by ring
      _ ≤ (4 / 3) * y_N * Real.sqrt (1 - ‖v_N‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsqrt_ge (by positivity)
  have hu_lt_half : u_N < 1 / 2 := by linarith
  have hp_eq : p_N = u_N • e₀ := by
    simp only [p_N, relMomentum_def, v_N, smul_smul, u_N, div_eq_inv_mul]
  have hp_norm : ‖p_N‖ = u_N := by
    rw [hp_eq, norm_smul, Real.norm_of_nonneg hu_pos.le, norm_single_zero, mul_one]
  have harg : (N : ℝ) ^ (1 / 3 : ℝ) * (u_N / Real.sqrt (1 + u_N ^ 2)) = Y := by
    have hphi : u_N / Real.sqrt (1 + u_N ^ 2) = y_N := by
      rw [← relativisticVelocity_smul_single_zero u_N, ← hp_eq,
        relativisticVelocity_relMomentum hv_lt]
      simp [v_N, e₀, PiLp.smul_apply]
    rw [hphi]; dsimp [y_N]; rw [mul_left_comm, ← Real.rpow_add hN_pos]; simp
  have hhess_p := momHessian_relCounterexample_axis_apply hN_pos u_N
  rw [← hp_eq, deriv_deriv_kolmogorovIntegral_eq hN_pos,
    deriv_kolmogorovIntegral_eq_rpow hN_pos, harg] at hhess_p
  have h1_sub := one_sub_add_sq_neg_three_le hu_pos.le (by linarith)
  have hre_mul : ((((N : ℝ) ^ (-(1 / 3 : ℝ)) : ℝ) : ℂ) * deriv normalizedIntegral Y).re =
      (N : ℝ) ^ (-(1 / 3 : ℝ)) * (deriv normalizedIntegral Y).re := by simp [Complex.mul_re]
  have hterm1 : |((deriv (deriv normalizedIntegral) Y).re *
      (((1 + u_N ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 - 1))| ≤ 7 * K₁ * u_N := by
    rw [abs_mul, abs_sub_comm, abs_of_nonneg h1_sub.1]
    exact (mul_le_mul_of_nonneg_left h1_sub.2 (abs_nonneg _)).trans_eq (by ring)
  have hterm2 : |(N : ℝ) ^ (-(1 / 3 : ℝ)) * (deriv normalizedIntegral Y).re *
      (-3 * u_N * (1 + u_N ^ 2) ^ (-(5 / 2 : ℝ)))| ≤ 3 * K₂ * u_N := by
    have hN_neg_rpow : (N : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hpow5_le : (1 + u_N ^ 2) ^ (-(5 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by norm_num)
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), abs_mul, abs_mul,
      show |(-3 : ℝ)| = 3 by norm_num, abs_of_nonneg hu_pos.le,
      abs_of_nonneg (by positivity : 0 ≤ (1 + u_N ^ 2) ^ (-(5 / 2 : ℝ)))]
    calc (N : ℝ) ^ (-(1 / 3 : ℝ)) * K₂ * (3 * u_N * (1 + u_N ^ 2) ^ (-(5 / 2 : ℝ)))
        ≤ 1 * K₂ * (3 * u_N * 1) := by gcongr
      _ = 3 * K₂ * u_N := by ring
  have hhess_p' :
      momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 p_N 0 0 =
        (deriv (deriv normalizedIntegral) Y).re * ((1 + u_N ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 +
          (N : ℝ) ^ (-(1 / 3 : ℝ)) * (deriv normalizedIntegral Y).re *
            (-3 * u_N * (1 + u_N ^ 2) ^ (-(5 / 2 : ℝ))) := by
    rw [hhess_p, hre_mul]
  let hp00 : ℝ := momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 p_N 0 0
  let h000 : ℝ := momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 0 0 0
  have herr_le : |hp00 - (deriv (deriv normalizedIntegral) Y).re| ≤ 1 / 4 := by
    have hdiff : hp00 - (deriv (deriv normalizedIntegral) Y).re =
        (deriv (deriv normalizedIntegral) Y).re * (((1 + u_N ^ 2) ^ (-(3 / 2 : ℝ))) ^ 2 - 1) +
        (N : ℝ) ^ (-(1 / 3 : ℝ)) * (deriv normalizedIntegral Y).re *
          (-3 * u_N * (1 + u_N ^ 2) ^ (-(5 / 2 : ℝ))) := by
      change momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 p_N 0 0 - _ = _
      rw [hhess_p']; ring
    have hfrac : (7 * K₁ + 3 * K₂) / (8 * (7 * K₁ + 3 * K₂) + 1) ≤ 1 / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsum_err : (7 * K₁ + 3 * K₂) * u_N ≤ 1 / 4 := by
      have hK_nonneg : 0 ≤ 7 * K₁ + 3 * K₂ := by positivity
      calc (7 * K₁ + 3 * K₂) * u_N ≤ (7 * K₁ + 3 * K₂) * ((4 / 3) * y_N) :=
            mul_le_mul_of_nonneg_left hu_le hK_nonneg
        _ = (4 / 3) * ((7 * K₁ + 3 * K₂) * y_N) := by ring
        _ ≤ (4 / 3) * ((7 * K₁ + 3 * K₂) * (1 / (8 * (7 * K₁ + 3 * K₂) + 1))) := by gcongr
        _ = (4 / 3) * ((7 * K₁ + 3 * K₂) / (8 * (7 * K₁ + 3 * K₂) + 1)) := by ring
        _ ≤ (4 / 3) * (1 / 8) := by gcongr
        _ ≤ 1 / 4 := by norm_num
    rw [hdiff]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ 7 * K₁ * u_N + 3 * K₂ * u_N := add_le_add hterm1 hterm2
      _ = (7 * K₁ + 3 * K₂) * u_N := by ring
      _ ≤ 1 / 4 := hsum_err
  have hzero : h000 = (deriv (deriv normalizedIntegral) 0).re := by
    change momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 0 0 0 = _
    rw [momHessian_relCounterexample_zero hN_pos, deriv_deriv_normalizedIntegral_zero]
    simp
  have hgap_entry : 1 / 4 ≤ |hp00 - h000| := by
    have htri := abs_sub_le (deriv (deriv normalizedIntegral) Y).re hp00
      (deriv (deriv normalizedIntegral) 0).re
    rw [abs_sub_comm hp00] at herr_le
    rw [hzero]; linarith
  have hfrob : |hp00 - h000| ≤ ‖momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2)
      0 0 p_N - momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 0‖ := by
    simpa only [hp00, h000, Matrix.sub_apply, Real.norm_eq_abs] using
      Matrix.norm_apply_le_frobenius_norm
        (momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 p_N -
          momHessian (fun w ↦ relCounterexample (N : ℝ) w.2.1 w.2.2) 0 0 0) 0 0
  refine ⟨p_N, hp_norm ▸ hu_pos, hp_norm ▸ hu_lt_half, ?_, hgap_entry.trans hfrob⟩
  rw [hp_norm]; exact hu_le.trans_eq (by dsimp [y_N]; ring)

private lemma rpow_lower_bound_of_witness {α C₁ : ℝ} (hα₀ : 0 < α) (hC₁ : 0 < C₁) {N : ℕ}
    (hN_pos : (0 : ℝ) < (N : ℝ)) {p_N : E3} (hp_pos : 0 < ‖p_N‖)
    (hp_le : ‖p_N‖ ≤ C₁ * (N : ℝ) ^ (-(1 / 3 : ℝ))) {M : ℝ} (hM : 1 / 4 ≤ M) :
    ((1 / 4) * C₁ ^ (-α)) * (N : ℝ) ^ (α / 3) ≤ M / ‖p_N‖ ^ α := by
  have hp_rpow : ‖p_N‖ ^ α ≤ C₁ ^ α * (N : ℝ) ^ (-(α / 3)) := by
    calc ‖p_N‖ ^ α ≤ (C₁ * (N : ℝ) ^ (-(1 / 3 : ℝ))) ^ α :=
          Real.rpow_le_rpow hp_pos.le hp_le hα₀.le
      _ = C₁ ^ α * (N : ℝ) ^ (-(α / 3)) := by
          rw [Real.mul_rpow hC₁.le (by positivity), ← Real.rpow_mul hN_pos.le,
            show -(1 / 3 : ℝ) * α = -(α / 3) by ring]
  calc ((1 / 4) * C₁ ^ (-α)) * (N : ℝ) ^ (α / 3)
      = (1 / 4) / (C₁ ^ α * (N : ℝ) ^ (-(α / 3))) := by
        rw [Real.rpow_neg hC₁.le, Real.rpow_neg hN_pos.le]; field_simp
    _ ≤ M / ‖p_N‖ ^ α :=
        div_le_div₀ (by positivity) hM (Real.rpow_pos_of_pos hp_pos α) hp_rpow

/-- Lower bound $[D_p^2 f_N]_{C_p^\alpha(\mathcal{Q}_{1/2})} \ge c N^{\alpha / 3}$ for all
sufficiently large $N$. -/
theorem momentumHolderSeminorm_hessian_relCounterexample_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (α / 3) ≤
        momentumHolderSeminorm α (kineticCylinder (1 / 2))
          (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hwit⟩ := exists_momHessian_relCounterexample_witness
  refine ⟨(1 / 4) * C₁ ^ (-α), by positivity, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < N₀) hN
  obtain ⟨p_N, hp_pos, hp_half, hp_le, hM⟩ := hwit N hN
  have hz : ((0 : ℝ), (0 : E3), p_N) ∈ kineticCylinder (1 / 2) := by
    rw [mem_kineticCylinder_iff]; exact ⟨⟨by norm_num, le_rfl⟩, by norm_num, hp_half⟩
  have hle := le_momentumHolderSeminorm_of_lt_top (α := α) (Q := kineticCylinder (1 / 2))
    (h := fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2)
    (z := (0, 0, p_N)) (p' := 0) hz (zero_mem_kineticCylinder (by norm_num))
    (by simpa using hp_pos) (by simpa using hp_half)
    (momentumHolderESeminorm_hessian_relCounterexample_lt_top hα₁.le hN_pos)
  rw [sub_zero] at hle
  exact (rpow_lower_bound_of_witness hα₀ hC₁ hN_pos hp_pos hp_le hM).trans hle

end HessianAnalysis

/-! ### Section 3: Theorem 3.1 (`thm:rel-counterexample`) -/

section MainTheorem

/-- **Theorem 3.1 (`thm:rel-counterexample`, quantitative bounds)**: for $\alpha \in (0, 1)$,
along $f_N$ we have $\|f_N\|_{L^\infty(\mathcal{Q}_1)} \le C N^{-2/3}$,
$[s_N]_{C_p^\alpha(\mathcal{Q}_1)} = 0$, and
$[D_p^2 f_N]_{C_p^\alpha(\mathcal{Q}_{1/2})} \ge c N^{\alpha / 3}$ for all large $N$. -/
theorem relCounterexample_theorem_bounds {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ C > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      IsRelativisticSolutionOn 1 coeffA coeffB
        (fun z ↦ forcingMode N z.2.1) (fun z ↦ relCounterexample N z.2.1 z.2.2) ∧
      cylinderLinfENorm (kineticCylinder 1) (fun z ↦ relCounterexample N z.2.1 z.2.2) < ⊤ ∧
      cylinderLinfNorm (kineticCylinder 1) (fun z ↦ relCounterexample N z.2.1 z.2.2) ≤
        C * (N : ℝ) ^ (-(2 / 3 : ℝ)) ∧
      momentumHolderSeminorm α (kineticCylinder 1) (fun z ↦ forcingMode N z.2.1) = 0 ∧
      momentumHolderESeminorm α (kineticCylinder (1 / 2))
        (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) < ⊤ ∧
      c * (N : ℝ) ^ (α / 3) ≤
        momentumHolderSeminorm α (kineticCylinder (1 / 2))
          (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) := by
  obtain ⟨c, hc, N₀, hN₀, hhess⟩ := momentumHolderSeminorm_hessian_relCounterexample_ge hα₀ hα₁
  let C : ℝ := ∫ r in Set.Ioi (0 : ℝ), Real.exp (-(r ^ 3 / 3))
  refine ⟨c, hc, C, integral_exp_neg_cubic_pos, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < N₀) hN
  refine ⟨isRelativisticSolutionOn_relCounterexample zero_lt_one hN_pos, ?_, ?_, ?_, ?_, hhess N hN⟩
  · exact cylinderLinfENorm_lt_top_of_bound fun z _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_relCounterexample_le hN_pos z.2.1 z.2.2
  · exact cylinderLinfNorm_le_of_bound (by positivity) fun z _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_relCounterexample_le hN_pos z.2.1 z.2.2
  · exact momentumHolderSeminorm_const_p fun _ _ _ _ ↦ rfl
  · exact momentumHolderESeminorm_hessian_relCounterexample_lt_top hα₁.le hN_pos

/-- **Theorem 3.1 (`thm:rel-counterexample`, linear failure)**: no linear Schauder estimate
$[D_p^2 f]_{C_p^\alpha(\mathcal{Q}_{1/2})} \le C (\|f\|_{L^\infty(\mathcal{Q}_1)} +
[s]_{C_p^\alpha(\mathcal{Q}_1)})$ can hold for all smooth solutions $(f, s)$ of the fixed
conjugation PDE on $\mathcal{Q}_1$. -/
theorem no_momentum_only_linear_schauder {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ ∃ C : ℝ, ∀ f s : ℝ × E3 × E3 → ℝ,
      IsRelativisticSolutionOn 1 coeffA coeffB s f →
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ s →
      momentumHolderSeminorm α (kineticCylinder (1 / 2))
        (fun z ↦ momHessian f z.1 z.2.1 z.2.2) ≤
        C * (cylinderLinfNorm (kineticCylinder 1) f +
          momentumHolderSeminorm α (kineticCylinder 1) s) := by
  rintro ⟨C₀, hEst⟩
  obtain ⟨c, hc, C, _, N₀, hN₀, hbounds⟩ := relCounterexample_theorem_bounds hα₀ hα₁
  let M : ℝ := max C₀ 0 * C
  let N : ℕ := max N₀ (Nat.ceil ((M / c + 1) ^ (3 / α)))
  have hN : N₀ ≤ N := le_max_left _ _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN₀.trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  obtain ⟨hsol, _, hlinf, hs0, _, hhess⟩ := hbounds N hN
  have hEstN := hEst _ _ hsol (contDiff_relCounterexample hN_pos)
    ((contDiff_forcingMode N).comp (contDiff_fst.comp contDiff_snd))
  rw [hs0, add_zero] at hEstN
  have hNrpow_neg : (N : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hrhs : C₀ * cylinderLinfNorm (kineticCylinder 1)
      (fun z ↦ relCounterexample N z.2.1 z.2.2) ≤ M := by
    calc C₀ * cylinderLinfNorm (kineticCylinder 1) (fun z ↦ relCounterexample N z.2.1 z.2.2)
        ≤ max C₀ 0 * cylinderLinfNorm (kineticCylinder 1)
            (fun z ↦ relCounterexample N z.2.1 z.2.2) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (cylinderLinfNorm_nonneg _ _)
      _ ≤ max C₀ 0 * (C * (N : ℝ) ^ (-(2 / 3 : ℝ))) :=
          mul_le_mul_of_nonneg_left hlinf (le_max_right _ _)
      _ ≤ max C₀ 0 * (C * 1) := by gcongr
      _ = M := by simp [M]
  have hM_nonneg : 0 ≤ M := by positivity
  have hgrow : M / c + 1 ≤ (N : ℝ) ^ (α / 3) := by
    have h1 : ((M / c + 1) ^ (3 / α)) ^ (α / 3) ≤ (N : ℝ) ^ (α / 3) :=
      Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right N₀ _)) (by positivity)
    rwa [← Real.rpow_mul (by positivity),
      show (3 / α) * (α / 3) = 1 by field_simp [hα₀.ne'], Real.rpow_one] at h1
  have hlhs : M < c * (N : ℝ) ^ (α / 3) := by
    calc M < c * (M / c + 1) := by field_simp [hc.ne']; linarith
      _ ≤ c * (N : ℝ) ^ (α / 3) := mul_le_mul_of_nonneg_left hgrow hc.le
  linarith

end MainTheorem

/-! ### Section 4: Remark 3.2 (`rem:consistency`) -/

section ConsistencyRemark

private lemma abs_cos_sub_cos_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv Real.cos x‖ ≤ (1 : ℝ) := fun x _ ↦ by
    rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one x
  simpa only [Real.norm_eq_abs, one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ Real.differentiableAt_cos) hderiv trivial trivial

/-- **Remark 3.2 (`rem:consistency`)**: sharp spatial Hölder asymptotics
$[s_N]_{C_x^{\alpha / 3}(\mathcal{Q}_1)} \asymp N^{\alpha / 3}$ for all $N \ge 1$ and
$\alpha \in (0, 1)$. -/
theorem forcingMode_spatialHolderSeminorm_asymp {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ C > 0, ∀ N : ℕ, 1 ≤ N →
      spatialHolderESeminorm (α / 3) (kineticCylinder 1) (fun z ↦ forcingMode N z.2.1) < ⊤ ∧
      c * (N : ℝ) ^ (α / 3) ≤
        spatialHolderSeminorm (α / 3) (kineticCylinder 1) (fun z ↦ forcingMode N z.2.1) ∧
      spatialHolderSeminorm (α / 3) (kineticCylinder 1) (fun z ↦ forcingMode N z.2.1) ≤
        C * (N : ℝ) ^ (α / 3) := by
  let β : ℝ := α / 3
  have hβ₀ : 0 < β := by positivity
  have hβ₁ : β < 1 := by dsimp [β]; linarith
  have hcos_lt : Real.cos (1 / 4) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ (by norm_num : (0 : ℝ) < 1 / 4)
    simpa only [Real.cos_zero] using h
  refine ⟨1 - Real.cos (1 / 4), sub_pos.mpr hcos_lt, 2, by norm_num, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hbound : ∀ z ∈ kineticCylinder 1, ∀ x' : E3,
      (z.1, x', z.2.2) ∈ kineticCylinder 1 → 0 < ‖z.2.1 - x'‖ → ‖z.2.1 - x'‖ < 1 / 2 →
      ‖forcingMode N z.2.1 - forcingMode N x'‖ / ‖z.2.1 - x'‖ ^ β ≤ 2 * (N : ℝ) ^ β := by
    intro z _ x' _ hpos _
    set d : ℝ := ‖z.2.1 - x'‖
    have hcoord : |z.2.1 0 - x' 0| ≤ d := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (z.2.1 - x') 0
    have hnum : ‖forcingMode N z.2.1 - forcingMode N x'‖ ≤ 2 * (N : ℝ) ^ β * d ^ β := by
      rw [Real.norm_eq_abs, forcingMode_def, forcingMode_def]
      rcases le_or_gt ((N : ℝ) * d) 1 with hNd | hNd
      · have hlip : |Real.cos ((N : ℝ) * z.2.1 0) - Real.cos ((N : ℝ) * x' 0)| ≤
            (N : ℝ) * d := (abs_cos_sub_cos_le_abs _ _).trans <| by
          rw [← mul_sub, abs_mul, abs_of_nonneg hN_pos.le]
          exact mul_le_mul_of_nonneg_left hcoord hN_pos.le
        have hrpow_le : (N : ℝ) * d ≤ ((N : ℝ) * d) ^ β := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_ge (mul_pos hN_pos hpos) hNd hβ₁.le
        calc _ ≤ ((N : ℝ) * d) ^ β := hlip.trans hrpow_le
          _ = (N : ℝ) ^ β * d ^ β := Real.mul_rpow hN_pos.le hpos.le
          _ ≤ 2 * (N : ℝ) ^ β * d ^ β := by
              nlinarith [Real.rpow_pos_of_pos hN_pos β, Real.rpow_pos_of_pos hpos β]
      · have hcos_sub : |Real.cos ((N : ℝ) * z.2.1 0) - Real.cos ((N : ℝ) * x' 0)| ≤ 2 :=
          (abs_sub _ _).trans
            ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num))
        calc _ ≤ 2 * 1 := by linarith
          _ ≤ 2 * ((N : ℝ) * d) ^ β :=
              mul_le_mul_of_nonneg_left (Real.one_le_rpow hNd.le hβ₀.le) (by norm_num)
          _ = 2 * (N : ℝ) ^ β * d ^ β := by rw [Real.mul_rpow hN_pos.le hpos.le]; ring
    simpa only [d] using (div_le_iff₀ (Real.rpow_pos_of_pos hpos β)).mpr hnum
  have hfin : spatialHolderESeminorm β (kineticCylinder 1) (fun z ↦ forcingMode N z.2.1) < ⊤ :=
    spatialHolderESeminorm_lt_top_of_bound hbound
  dsimp only [β] at hfin hbound ⊢
  refine ⟨hfin, ?_, spatialHolderSeminorm_le_of_bound (by positivity) hbound⟩
  let δ_N : ℝ := 1 / (4 * (N : ℝ))
  let x' : E3 := δ_N • EuclideanSpace.single (0 : Fin 3) 1
  have hδ_pos : 0 < δ_N := by positivity
  have hδ_le : δ_N ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]; linarith
  have hx'_norm : ‖(0 : E3) - x'‖ = δ_N := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg hδ_pos.le, norm_single_zero, mul_one]
  have hz' : ((0 : ℝ), x', (0 : E3)) ∈ kineticCylinder 1 := by
    rw [mem_kineticCylinder_iff]; refine ⟨⟨by norm_num, le_rfl⟩, ?_, by norm_num⟩
    rw [show ‖x'‖ = δ_N by simpa [zero_sub, norm_neg] using hx'_norm]; linarith
  have hle := le_spatialHolderSeminorm_of_lt_top (β := α / 3) (Q := kineticCylinder 1)
    (h := fun z ↦ forcingMode N z.2.1) (z := (0, 0, 0)) (x' := x')
    (zero_mem_kineticCylinder zero_lt_one) hz'
    (by change 0 < ‖(0 : E3) - x'‖; rw [hx'_norm]; exact hδ_pos)
    (by change ‖(0 : E3) - x'‖ < 1 / 2; rw [hx'_norm]; linarith) hfin
  have hdiff_val : ‖forcingMode N 0 - forcingMode N x'‖ = 1 - Real.cos (1 / 4) := by
    rw [forcingMode_def, forcingMode_def, PiLp.zero_apply, mul_zero, Real.cos_zero]
    have hx'0 : (N : ℝ) * x' 0 = 1 / 4 := by
      simp only [x', PiLp.smul_apply, smul_eq_mul, single_zero_apply_zero, mul_one, δ_N]
      field_simp [hN_pos.ne']
    rw [hx'0, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcos_lt.le)]
  have hfour : (1 : ℝ) ≤ (4 : ℝ) ^ (α / 3) := Real.one_le_rpow (by norm_num) hβ₀.le
  calc (1 - Real.cos (1 / 4)) * (N : ℝ) ^ (α / 3)
      ≤ (1 - Real.cos (1 / 4)) * ((4 : ℝ) ^ (α / 3) * (N : ℝ) ^ (α / 3)) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Real.rpow_pos_of_pos hN_pos _).le hfour)
          (sub_pos.mpr hcos_lt).le
    _ = (1 - Real.cos (1 / 4)) * (4 * (N : ℝ)) ^ (α / 3) := by
        rw [Real.mul_rpow (by norm_num) hN_pos.le]
    _ = (1 - Real.cos (1 / 4)) / δ_N ^ (α / 3) := by
        rw [show δ_N ^ (α / 3) = ((4 * (N : ℝ)) ^ (α / 3))⁻¹ by
          rw [show δ_N = (4 * (N : ℝ))⁻¹ from one_div _, Real.inv_rpow (by positivity)],
          div_inv_eq_mul]
    _ = ‖forcingMode N 0 - forcingMode N x'‖ / ‖(0 : E3) - x'‖ ^ (α / 3) := by
        rw [hdiff_val, hx'_norm]
    _ ≤ spatialHolderSeminorm (α / 3) (kineticCylinder 1) (fun z ↦ forcingMode N z.2.1) := hle

end ConsistencyRemark

/-! ### Section 5: Remark 3.3 (`rem:lorentz`) -/

section LorentzGeometry

/-- Canonical Lorentz-boost kinetic quasi-distance $d_L(z, z_0)$ from HSTT (5.6). -/
def lorentzKineticDist (z z₀ : ℝ × E3 × E3) : ℝ :=
  let tTilde := MeasureTheory.lorentzFactor z₀.2.2 * (z.1 - z₀.1) - ⟪z₀.2.2, z.2.1 - z₀.2.1⟫_ℝ
  let xTilde := (z.2.1 - z₀.2.1) + (⟪z₀.2.2, z.2.1 - z₀.2.1⟫_ℝ /
    (MeasureTheory.lorentzFactor z₀.2.2 + 1) - (z.1 - z₀.1)) • z₀.2.2
  let pTilde := z.2.2 + (⟪z.2.2, z₀.2.2⟫_ℝ /
    (MeasureTheory.lorentzFactor z₀.2.2 + 1) - MeasureTheory.lorentzFactor z.2.2) • z₀.2.2
  max (|tTilde| ^ (1 / 2 : ℝ)) (max (‖xTilde‖ ^ (1 / 3 : ℝ)) ‖pTilde‖)

/-- Definitional equality for `lorentzKineticDist`. -/
theorem lorentzKineticDist_def (z z₀ : ℝ × E3 × E3) :
    lorentzKineticDist z z₀ =
      max (|MeasureTheory.lorentzFactor z₀.2.2 * (z.1 - z₀.1) -
            ⟪z₀.2.2, z.2.1 - z₀.2.1⟫_ℝ| ^ (1 / 2 : ℝ))
        (max (‖(z.2.1 - z₀.2.1) +
            (⟪z₀.2.2, z.2.1 - z₀.2.1⟫_ℝ / (MeasureTheory.lorentzFactor z₀.2.2 + 1) -
              (z.1 - z₀.1)) • z₀.2.2‖ ^ (1 / 3 : ℝ))
          ‖z.2.2 +
            (⟪z.2.2, z₀.2.2⟫_ℝ / (MeasureTheory.lorentzFactor z₀.2.2 + 1) -
              MeasureTheory.lorentzFactor z.2.2) • z₀.2.2‖) := rfl

/-- Nonnegativity of `lorentzKineticDist`. -/
theorem lorentzKineticDist_nonneg (z z₀ : ℝ × E3 × E3) : 0 ≤ lorentzKineticDist z z₀ := by
  rw [lorentzKineticDist_def]
  exact le_trans (norm_nonneg _) (le_trans (le_max_right _ _) (le_max_right _ _))

/-- Vanishing of `lorentzKineticDist` on the diagonal $d_L(z, z) = 0$. -/
@[simp, grind =]
theorem lorentzKineticDist_self (z : ℝ × E3 × E3) : lorentzKineticDist z z = 0 := by
  rw [lorentzKineticDist_def]
  have hγ : 0 < MeasureTheory.lorentzFactor z.2.2 := MeasureTheory.lorentzFactor_pos z.2.2
  have hγ1 : MeasureTheory.lorentzFactor z.2.2 + 1 ≠ 0 := by linarith
  have hsq := MeasureTheory.sq_lorentzFactor z.2.2
  have hcoef : ⟪z.2.2, z.2.2⟫_ℝ / (MeasureTheory.lorentzFactor z.2.2 + 1) -
      MeasureTheory.lorentzFactor z.2.2 = -1 := by
    rw [real_inner_self_eq_norm_sq, show ‖z.2.2‖ ^ 2 = MeasureTheory.lorentzFactor z.2.2 ^ 2 - 1
      by linarith]
    field_simp [hγ1]; ring
  simp only [sub_self, mul_zero, inner_zero_right, zero_div, zero_smul, add_zero, abs_zero,
    norm_zero, hcoef, neg_one_smul, add_neg_cancel]
  rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]; simp

/-- Exact Euclidean momentum norm when time, space, and reference momentum vanish:
$d_L((t, x, p), (t, x, 0)) = \|p\|$. -/
@[simp, grind =]
theorem lorentzKineticDist_same_time_space_zero (t : ℝ) (x p : E3) :
    lorentzKineticDist (t, x, p) (t, x, 0) = ‖p‖ := by
  rw [lorentzKineticDist_def]
  simp only [sub_self, mul_zero, inner_zero_right, sub_zero, smul_zero, add_zero, abs_zero,
    norm_zero]
  rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), max_eq_right (norm_nonneg p),
    max_eq_right (norm_nonneg p)]

/-- Extended Lorentzian $\alpha$-Hölder seminorm $[h]_{C_L^\alpha(Q)}$ taking values in
$[0, \infty]$. -/
def lorentzHolderESeminorm {F : Type*} [SeminormedAddCommGroup F] (α : ℝ)
    (Q : Set (ℝ × E3 × E3)) (h : ℝ × E3 × E3 → F) : ℝ≥0∞ :=
  ⨆ (z ∈ Q) (z' ∈ Q) (_ : 0 < lorentzKineticDist z z' ∧ lorentzKineticDist z z' < 1 / 2),
    ENNReal.ofReal (‖h z - h z'‖ / lorentzKineticDist z z' ^ α)

/-- Real-valued Lorentzian $\alpha$-Hölder seminorm $[h]_{C_L^\alpha(Q)}$. -/
def lorentzHolderSeminorm {F : Type*} [SeminormedAddCommGroup F] (α : ℝ)
    (Q : Set (ℝ × E3 × E3)) (h : ℝ × E3 × E3 → F) : ℝ :=
  (lorentzHolderESeminorm α Q h).toReal

/-- Definitional equality for `lorentzHolderESeminorm`. -/
theorem lorentzHolderESeminorm_def {F : Type*} [SeminormedAddCommGroup F] (α : ℝ)
    (Q : Set (ℝ × E3 × E3)) (h : ℝ × E3 × E3 → F) :
    lorentzHolderESeminorm α Q h =
      ⨆ (z ∈ Q) (z' ∈ Q) (_ : 0 < lorentzKineticDist z z' ∧ lorentzKineticDist z z' < 1 / 2),
        ENNReal.ofReal (‖h z - h z'‖ / lorentzKineticDist z z' ^ α) := rfl

/-- Definitional equality for `lorentzHolderSeminorm`. -/
theorem lorentzHolderSeminorm_def {F : Type*} [SeminormedAddCommGroup F] (α : ℝ)
    (Q : Set (ℝ × E3 × E3)) (h : ℝ × E3 × E3 → F) :
    lorentzHolderSeminorm α Q h = (lorentzHolderESeminorm α Q h).toReal := rfl

private lemma lorentzBoost_inv (p₀ : E3) (τ : ℝ) (y : E3) :
    y = (y + (⟪p₀, y⟫_ℝ / (MeasureTheory.lorentzFactor p₀ + 1) - τ) • p₀) +
      (⟪p₀, y + (⟪p₀, y⟫_ℝ / (MeasureTheory.lorentzFactor p₀ + 1) - τ) • p₀⟫_ℝ /
        (MeasureTheory.lorentzFactor p₀ + 1) +
        (MeasureTheory.lorentzFactor p₀ * τ - ⟪p₀, y⟫_ℝ)) • p₀ := by
  let γ₀ := MeasureTheory.lorentzFactor p₀
  have hγ₀ : 0 < γ₀ := MeasureTheory.lorentzFactor_pos p₀
  have hγ₀1 : γ₀ + 1 ≠ 0 := by linarith
  have hsq : ‖p₀‖ ^ 2 = γ₀ ^ 2 - 1 := by linarith [MeasureTheory.sq_lorentzFactor p₀]
  rw [add_assoc, ← add_smul, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hsq]
  have hcoef : (⟪p₀, y⟫_ℝ / (γ₀ + 1) - τ) +
      ((⟪p₀, y⟫_ℝ + (⟪p₀, y⟫_ℝ / (γ₀ + 1) - τ) * (γ₀ ^ 2 - 1)) / (γ₀ + 1) +
        (γ₀ * τ - ⟪p₀, y⟫_ℝ)) = 0 := by field_simp [hγ₀1]; ring
  change y = y + _ • p₀; rw [hcoef, zero_smul, add_zero]

private lemma lorentzBoost_time_eq_sqrt (p p₀ : E3) :
    MeasureTheory.lorentzFactor p₀ * MeasureTheory.lorentzFactor p - ⟪p₀, p⟫_ℝ =
      Real.sqrt (1 + ‖p + (⟪p, p₀⟫_ℝ / (MeasureTheory.lorentzFactor p₀ + 1) -
        MeasureTheory.lorentzFactor p) • p₀‖ ^ 2) := by
  let γ := MeasureTheory.lorentzFactor p
  let γ₀ := MeasureTheory.lorentzFactor p₀
  have hγ : 0 < γ := MeasureTheory.lorentzFactor_pos p
  have hγ₀ : 0 < γ₀ := MeasureTheory.lorentzFactor_pos p₀
  have hγ₀1 : γ₀ + 1 ≠ 0 := by linarith
  have hsqp : ‖p‖ ^ 2 = γ ^ 2 - 1 := by linarith [MeasureTheory.sq_lorentzFactor p]
  have hsqp₀ : ‖p₀‖ ^ 2 = γ₀ ^ 2 - 1 := by linarith [MeasureTheory.sq_lorentzFactor p₀]
  have hpos_time : 0 < γ₀ * γ - ⟪p₀, p⟫_ℝ := by
    have hsq_lt : (‖p₀‖ * ‖p‖) ^ 2 < (γ₀ * γ) ^ 2 := by
      rw [mul_pow, mul_pow, hsqp, hsqp₀]; nlinarith [sq_nonneg ‖p₀‖, sq_nonneg ‖p‖]
    have hmul_lt : ‖p₀‖ * ‖p‖ < γ₀ * γ := by
      nlinarith [norm_nonneg p₀, norm_nonneg p, mul_pos hγ₀ hγ]
    linarith [(le_abs_self _).trans (abs_real_inner_le_norm p₀ p)]
  refine ((Real.sqrt_eq_iff_eq_sq (by positivity) hpos_time.le).mpr ?_).symm
  let c : ℝ := ⟪p, p₀⟫_ℝ / (γ₀ + 1) - γ
  have hnorm_sq : ‖p + c • p₀‖ ^ 2 = ‖p‖ ^ 2 + 2 * c * ⟪p₀, p⟫_ℝ + c ^ 2 * ‖p₀‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      real_inner_comm p p₀]; ring
  rw [show 1 + ‖p + c • p₀‖ ^ 2 = (γ₀ * γ - ⟪p₀, p⟫_ℝ) ^ 2 by
    rw [hnorm_sq, hsqp, hsqp₀]; dsimp [c]; rw [real_inner_comm p p₀]; field_simp [hγ₀1]; ring]

private lemma lorentzKineticDist_spatial_mom_le {z z' : ℝ × E3 × E3}
    (hp₀ : ‖z'.2.2‖ < 1 / 2) (hlt : lorentzKineticDist z z' < 1 / 2) :
    ‖z.2.1 - z'.2.1‖ ≤ 2 * lorentzKineticDist z z' ∧
      ‖z.2.2 - z'.2.2‖ ≤ 2 * lorentzKineticDist z z' := by
  set d := lorentzKineticDist z z'
  have hd0 : 0 ≤ d := lorentzKineticDist_nonneg z z'
  have hd1 : d ≤ 1 := by linarith
  have hγ₀_ge : 1 ≤ MeasureTheory.lorentzFactor z'.2.2 := by
    rw [MeasureTheory.lorentzFactor_def]
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖z'.2.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖z'.2.2‖])
  set tT := MeasureTheory.lorentzFactor z'.2.2 * (z.1 - z'.1) - ⟪z'.2.2, z.2.1 - z'.2.1⟫_ℝ
  set xT := (z.2.1 - z'.2.1) + (⟪z'.2.2, z.2.1 - z'.2.1⟫_ℝ /
    (MeasureTheory.lorentzFactor z'.2.2 + 1) - (z.1 - z'.1)) • z'.2.2
  set pT := z.2.2 + (⟪z.2.2, z'.2.2⟫_ℝ /
    (MeasureTheory.lorentzFactor z'.2.2 + 1) - MeasureTheory.lorentzFactor z.2.2) • z'.2.2
  have hd_eq : d = max (|tT| ^ (1 / 2 : ℝ)) (max (‖xT‖ ^ (1 / 3 : ℝ)) ‖pT‖) :=
    lorentzKineticDist_def z z'
  have htT_le : |tT| ≤ d := by
    rw [show |tT| = (|tT| ^ (1 / 2 : ℝ)) ^ 2 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]; norm_num]
    calc (|tT| ^ (1 / 2 : ℝ)) ^ 2 ≤ d ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) (hd_eq ▸ le_max_left _ _) 2
      _ ≤ d := by nlinarith
  have hxT_le : ‖xT‖ ≤ d := by
    rw [show ‖xT‖ = (‖xT‖ ^ (1 / 3 : ℝ)) ^ 3 by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; norm_num]
    have hxT_rpow : ‖xT‖ ^ (1 / 3 : ℝ) ≤ d := hd_eq ▸ le_trans (le_max_left _ _) (le_max_right _ _)
    have hd2 : d ^ 2 ≤ d := by nlinarith
    calc (‖xT‖ ^ (1 / 3 : ℝ)) ^ 3 ≤ d ^ 3 :=
          pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) hxT_rpow 3
      _ ≤ d := by nlinarith
  have hpT_le : ‖pT‖ ≤ d := hd_eq ▸ le_trans (le_max_right _ _) (le_max_right _ _)
  have hdiv_le : ∀ v : E3, ‖v‖ ≤ d →
      |⟪z'.2.2, v⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1)| ≤ (1 / 4) * d := fun v hv ↦ by
    rw [abs_div, abs_of_pos (by linarith : 0 < MeasureTheory.lorentzFactor z'.2.2 + 1)]
    calc |⟪z'.2.2, v⟫_ℝ| / (MeasureTheory.lorentzFactor z'.2.2 + 1)
        ≤ (‖z'.2.2‖ * ‖v‖) / 2 := div_le_div₀ (by positivity) (abs_real_inner_le_norm _ _)
          (by norm_num) (by linarith)
      _ ≤ ((1 / 2) * d) / 2 := by gcongr
      _ = (1 / 4) * d := by ring
  constructor
  · have hinv := lorentzBoost_inv z'.2.2 (z.1 - z'.1) (z.2.1 - z'.2.1)
    change z.2.1 - z'.2.1 = xT + (⟪z'.2.2, xT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + tT) •
      z'.2.2 at hinv
    rw [hinv]
    calc ‖xT + (⟪z'.2.2, xT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + tT) • z'.2.2‖
        ≤ ‖xT‖ + |⟪z'.2.2, xT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + tT| * ‖z'.2.2‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le xT
            ((⟪z'.2.2, xT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + tT) • z'.2.2)
      _ ≤ d + ((1 / 4) * d + d) * (1 / 2) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add (hdiv_le xT hxT_le) htT_le)
      _ ≤ 2 * d := by linarith
  · have hinv := lorentzBoost_inv z'.2.2 (MeasureTheory.lorentzFactor z.2.2) z.2.2
    rw [show z.2.2 + (⟪z'.2.2, z.2.2⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) -
        MeasureTheory.lorentzFactor z.2.2) • z'.2.2 = pT by
      simp only [pT, real_inner_comm z.2.2 z'.2.2]] at hinv
    set γT := MeasureTheory.lorentzFactor z'.2.2 * MeasureTheory.lorentzFactor z.2.2 -
      ⟪z'.2.2, z.2.2⟫_ℝ
    have hγT_eq : γT = Real.sqrt (1 + ‖pT‖ ^ 2) := lorentzBoost_time_eq_sqrt z.2.2 z'.2.2
    have hγT_ge : 1 ≤ γT := by
      rw [hγT_eq]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖pT‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖pT‖])
    have hγT_le : γT ≤ 1 + ‖pT‖ := by
      rw [hγT_eq]; exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [norm_nonneg pT]⟩
    have hsub : z.2.2 - z'.2.2 =
        pT + (⟪z'.2.2, pT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + (γT - 1)) • z'.2.2 := by
      calc z.2.2 - z'.2.2
          = (pT + (⟪z'.2.2, pT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + γT) • z'.2.2) -
              (1 : ℝ) • z'.2.2 := by rw [← hinv, one_smul]
        _ = pT + (⟪z'.2.2, pT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + (γT - 1)) •
              z'.2.2 := by rw [add_sub_assoc, ← sub_smul]; congr 1; ring_nf
    rw [hsub]
    have hγT_abs : |γT - 1| ≤ d := by rw [abs_of_nonneg (sub_nonneg.mpr hγT_ge)]; linarith
    calc ‖pT + (⟪z'.2.2, pT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + (γT - 1)) • z'.2.2‖
        ≤ ‖pT‖ + |⟪z'.2.2, pT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + (γT - 1)| *
            ‖z'.2.2‖ := by
          simpa [norm_smul, Real.norm_eq_abs] using norm_add_le pT
            ((⟪z'.2.2, pT⟫_ℝ / (MeasureTheory.lorentzFactor z'.2.2 + 1) + (γT - 1)) • z'.2.2)
      _ ≤ d + ((1 / 4) * d + d) * (1 / 2) := by
          gcongr; exact (abs_add_le _ _).trans (add_le_add (hdiv_le pT hpT_le) hγT_abs)
      _ ≤ 2 * d := by linarith

/-- Finiteness of the Lorentzian $\alpha$-Hölder seminorm of $D_p^2 f_N$ on $\mathcal{Q}_{1/2}$
for $0 \le \alpha \le 1$ and $0 < N$. -/
theorem lorentzHolderESeminorm_hessian_relCounterexample_lt_top
    {α N : ℝ} (_hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hN : 0 < N) :
    lorentzHolderESeminorm α (kineticCylinder (1 / 2))
      (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) < ⊤ := by
  let h : ℝ × E3 × E3 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2
  obtain ⟨K, hlip⟩ := contDiff_kineticCylinder_lipschitz
    ((contDiff_momHessian (contDiff_relCounterexample hN)).of_le le_top)
    (by norm_num : (0 : ℝ) < 1 / 2)
  refine (iSup₂_le fun z hz ↦ iSup₂_le fun z' hz' ↦ iSup_le fun ⟨hpos, hlt⟩ ↦ ?_).trans_lt
    (ENNReal.ofReal_lt_top (r := 2 * (K : ℝ)))
  refine ENNReal.ofReal_le_ofReal ?_
  have hmem_z := (mem_kineticCylinder_iff (1 / 2) z).mp hz
  have hmem_z' := (mem_kineticCylinder_iff (1 / 2) z').mp hz'
  obtain ⟨hx_bound, hp_bound⟩ := lorentzKineticDist_spatial_mom_le hmem_z'.2.2 hlt
  have hz_mem0 : ((0 : ℝ), z.2.1, z.2.2) ∈ kineticCylinder (1 / 2) := by
    rw [mem_kineticCylinder_iff]; exact ⟨⟨by norm_num, le_rfl⟩, hmem_z.2.1, hmem_z.2.2⟩
  have hz'_mem0 : ((0 : ℝ), z'.2.1, z'.2.2) ∈ kineticCylinder (1 / 2) := by
    rw [mem_kineticCylinder_iff]; exact ⟨⟨by norm_num, le_rfl⟩, hmem_z'.2.1, hmem_z'.2.2⟩
  have hnorm_diff : ‖h z - h z'‖ ≤ (K : ℝ) * (2 * lorentzKineticDist z z') := by
    have hprod_le : ‖((0 : ℝ), z.2.1, z.2.2) - ((0 : ℝ), z'.2.1, z'.2.2)‖ ≤
        2 * lorentzKineticDist z z' := by
      simp only [Prod.norm_def, Prod.fst_sub, sub_self, norm_zero, Prod.snd_sub,
        max_eq_right (le_max_of_le_left (norm_nonneg _))]
      exact max_le hx_bound hp_bound
    exact (hlip.norm_sub_le hz_mem0 hz'_mem0).trans
      (mul_le_mul_of_nonneg_left hprod_le K.coe_nonneg)
  have hpow : lorentzKineticDist z z' ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one hpos.le (by linarith) (sub_nonneg.mpr hα₁)
  calc ‖h z - h z'‖ / lorentzKineticDist z z' ^ α
      ≤ ((K : ℝ) * (2 * lorentzKineticDist z z')) / lorentzKineticDist z z' ^ α :=
        div_le_div_of_nonneg_right hnorm_diff (Real.rpow_pos_of_pos hpos α).le
    _ = 2 * (K : ℝ) * lorentzKineticDist z z' ^ (1 - α) := by
        rw [show (K : ℝ) * (2 * lorentzKineticDist z z') =
          2 * (K : ℝ) * lorentzKineticDist z z' by ring, mul_div_assoc,
          Real.rpow_sub hpos, Real.rpow_one]
    _ ≤ 2 * (K : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (by positivity)

/-- **Remark 3.3 (`rem:lorentz`)**: the $N^{\alpha / 3}$ lower bound also holds for the
Lorentzian Hölder seminorm $[D_p^2 f_N]_{C_L^\alpha(\mathcal{Q}_{1/2})}$. -/
theorem lorentzHolderSeminorm_hessian_relCounterexample_ge {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      c * (N : ℝ) ^ (α / 3) ≤
        lorentzHolderSeminorm α (kineticCylinder (1 / 2))
          (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) := by
  obtain ⟨C₁, hC₁, N₀, hN₀, hwit⟩ := exists_momHessian_relCounterexample_witness
  refine ⟨(1 / 4) * C₁ ^ (-α), by positivity, N₀, hN₀, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < N₀) hN
  obtain ⟨p_N, hp_pos, hp_half, hp_le, hM⟩ := hwit N hN
  have hz : ((0 : ℝ), (0 : E3), p_N) ∈ kineticCylinder (1 / 2) := by
    rw [mem_kineticCylinder_iff]; exact ⟨⟨by norm_num, le_rfl⟩, by norm_num, hp_half⟩
  have hfin := lorentzHolderESeminorm_hessian_relCounterexample_lt_top hα₀.le hα₁.le hN_pos
  have hdist : lorentzKineticDist ((0 : ℝ), (0 : E3), p_N) ((0 : ℝ), (0 : E3), (0 : E3)) =
      ‖p_N‖ := lorentzKineticDist_same_time_space_zero 0 0 p_N
  have hle : ‖momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) 0 0 p_N -
        momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) 0 0 0‖ / ‖p_N‖ ^ α ≤
      lorentzHolderSeminorm α (kineticCylinder (1 / 2))
        (fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2) := by
    simpa only [lorentzHolderSeminorm_def, hdist, ENNReal.toReal_ofReal
      (div_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))] using
      ENNReal.toReal_mono hfin.ne (le_iSup_of_le ((0 : ℝ), (0 : E3), p_N) (le_iSup_of_le hz
        (le_iSup_of_le ((0 : ℝ), (0 : E3), (0 : E3))
          (le_iSup_of_le (zero_mem_kineticCylinder (by norm_num))
            (le_iSup_of_le ⟨hdist.symm ▸ hp_pos, hdist.symm ▸ hp_half⟩ (le_refl _))))))
  exact (rpow_lower_bound_of_witness hα₀ hC₁ hN_pos hp_pos hp_le hM).trans hle

end LorentzGeometry

/-! ### Section 6: Corollary 3.4 (`cor:no-momentum-only-nonlinear-control`) -/

section NonlinearControlFailure

/-- **Corollary 3.4 (`cor:no-momentum-only-nonlinear-control`, fixed coefficients)**:
no function $\mathcal{F} : [0, \infty)^4 \to [0, \infty)$ bounded on bounded subsets can bound
$[D_p^2 f]_{C_p^\alpha(\mathcal{Q}_{1/2})}$ in terms of $\|f\|_{L^\infty(\mathcal{Q}_1)}$,
$\|s\|_{C_p^\beta(\mathcal{Q}_1)}$, $\|A\|_{C_p^\beta(B_1)}$, and $\|B\|_{C_p^\beta(B_1)}$ for all
smooth solutions $(f, s)$ with the fixed conjugation coefficients `(coeffA, coeffB)`. -/
theorem no_momentum_only_nonlinear_schauder_fixed {α β : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (_hβ₀ : 0 < β) (_hβ₁ : β < 1) :
    ¬ ∃ F : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ F a b c d) ∧
      (∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ a ∈ Set.Icc 0 R, ∀ b ∈ Set.Icc 0 R,
        ∀ c ∈ Set.Icc 0 R, ∀ d ∈ Set.Icc 0 R, F a b c d ≤ M) ∧
      ∀ f s : ℝ × E3 × E3 → ℝ,
        IsRelativisticSolutionOn 1 coeffA coeffB s f →
        ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ s →
        momentumHolderSeminorm α (kineticCylinder (1 / 2))
          (fun z ↦ momHessian f z.1 z.2.1 z.2.2) ≤
          F (cylinderLinfNorm (kineticCylinder 1) f)
            (momentumHolderNorm β (kineticCylinder 1) s)
            (momentumBallHolderNorm β (Metric.ball 0 1) coeffA)
            (momentumBallHolderNorm β (Metric.ball 0 1) coeffB) := by
  rintro ⟨F, _, hF_bdd, hEst⟩
  obtain ⟨c, hc, N₁, hN₁, hhess⟩ := momentumHolderSeminorm_hessian_relCounterexample_ge hα₀ hα₁
  obtain ⟨N₂, _, hshift_bd⟩ := shiftedMode_bounds_of_large
  let nA : ℝ := momentumBallHolderNorm β (Metric.ball 0 1) coeffA
  let nB : ℝ := momentumBallHolderNorm β (Metric.ball 0 1) coeffB
  let R : ℝ := max (3 / 2) (max 1 (max nA nB))
  obtain ⟨M, hM⟩ := hF_bdd R (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  let N : ℕ := max (max N₁ N₂) (Nat.ceil ((max M 0 / c + 1) ^ (3 / α)))
  have hN_N₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans (le_max_left _ _)
  have hN_N₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans (le_max_left _ _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < N₁) hN_N₁
  let f : ℝ × E3 × E3 → ℝ := fun z ↦ shiftedMode N z.2.1 z.2.2
  let s : ℝ × E3 × E3 → ℝ := fun z ↦ forcingMode N z.2.1
  have hf_linf_mem : cylinderLinfNorm (kineticCylinder 1) f ∈ Set.Icc 0 R :=
    ⟨cylinderLinfNorm_nonneg _ _, (cylinderLinfNorm_le_of_bound (by norm_num) fun z _ ↦ by
      have hb := hshift_bd N hN_N₂ z.2.1 z.2.2
      rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, hb.2⟩).trans (le_max_left _ _)⟩
  have hs_norm_mem : momentumHolderNorm β (kineticCylinder 1) s ∈ Set.Icc 0 R := by
    refine ⟨momentumHolderNorm_nonneg _ _ _, ?_⟩
    have hs_le : momentumHolderNorm β (kineticCylinder 1) s ≤ 1 := by
      rw [momentumHolderNorm_def, momentumHolderSeminorm_const_p fun _ _ _ _ ↦ rfl, add_zero]
      exact cylinderLinfNorm_le_of_bound zero_le_one fun z _ ↦ by
        simpa only [s, Real.norm_eq_abs, forcingMode_def] using Real.abs_cos_le_one _
    exact hs_le.trans ((le_max_left 1 _).trans (le_max_right _ _))
  have hnA_mem : nA ∈ Set.Icc 0 R := ⟨momentumBallHolderNorm_nonneg _ _ _,
    (le_max_left nA nB).trans ((le_max_right 1 _).trans (le_max_right _ _))⟩
  have hnB_mem : nB ∈ Set.Icc 0 R := ⟨momentumBallHolderNorm_nonneg _ _ _,
    (le_max_right nA nB).trans ((le_max_right 1 _).trans (le_max_right _ _))⟩
  have hhess_eq : (fun z : ℝ × E3 × E3 ↦ momHessian f z.1 z.2.1 z.2.2) =
      fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2 := by
    ext z i j
    rw [show f = fun w : ℝ × E3 × E3 ↦ (1 : ℝ) + relCounterexample N w.2.1 w.2.2 from
      funext fun w ↦ shiftedMode_def _ _ _, momHessian_const_add]
  have hF_le := hM _ hf_linf_mem _ hs_norm_mem _ hnA_mem _ hnB_mem
  have hEstN := hEst f s (isRelativisticSolutionOn_shiftedMode zero_lt_one hN_pos)
    (contDiff_shiftedMode hN_pos) ((contDiff_forcingMode N).comp (contDiff_fst.comp contDiff_snd))
  rw [hhess_eq] at hEstN
  have hgrow : max M 0 / c + 1 ≤ (N : ℝ) ^ (α / 3) := by
    have h1 : ((max M 0 / c + 1) ^ (3 / α)) ^ (α / 3) ≤ (N : ℝ) ^ (α / 3) :=
      Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right (max N₁ N₂) _)) (by positivity)
    rwa [← Real.rpow_mul (by positivity),
      show (3 / α) * (α / 3) = 1 by field_simp [hα₀.ne'], Real.rpow_one] at h1
  have hlhs : M < c * (N : ℝ) ^ (α / 3) := by
    calc M ≤ max M 0 := le_max_left _ _
      _ < c * (max M 0 / c + 1) := by field_simp [hc.ne']; linarith
      _ ≤ c * (N : ℝ) ^ (α / 3) := mul_le_mul_of_nonneg_left hgrow hc.le
  linarith [hhess N hN_N₁]

/-- **Corollary 3.4 (`cor:no-momentum-only-nonlinear-control`, uniformly elliptic class)**:
the same nonlinear momentum-only estimate fails over every uniformly elliptic class with
$\lambda \le 1$ and $8 \le \Lambda$. -/
theorem no_momentum_only_nonlinear_schauder {α β lam Lam : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hlam₀ : 0 < lam) (hlam₁ : lam ≤ 1) (hLam : 8 ≤ Lam) :
    ¬ ∃ F : ℝ → ℝ → ℝ → ℝ → ℝ,
      (∀ a b c d : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ F a b c d) ∧
      (∀ R : ℝ, 0 < R → ∃ M : ℝ, ∀ a ∈ Set.Icc 0 R, ∀ b ∈ Set.Icc 0 R,
        ∀ c ∈ Set.Icc 0 R, ∀ d ∈ Set.Icc 0 R, F a b c d ≤ M) ∧
      ∀ (A : E3 → Matrix (Fin 3) (Fin 3) ℝ) (B : E3 → E3) (s f : ℝ × E3 × E3 → ℝ),
        IsUniformlyEllipticCoeffs lam Lam (Metric.ball 0 1) A B →
        IsRelativisticSolutionOn 1 A B s f →
        ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ s →
        momentumHolderSeminorm α (kineticCylinder (1 / 2))
          (fun z ↦ momHessian f z.1 z.2.1 z.2.2) ≤
          F (cylinderLinfNorm (kineticCylinder 1) f)
            (momentumHolderNorm β (kineticCylinder 1) s)
            (momentumBallHolderNorm β (Metric.ball 0 1) A)
            (momentumBallHolderNorm β (Metric.ball 0 1) B) := by
  rintro ⟨F, hF_nonneg, hF_bdd, hEst⟩
  have hAB : IsUniformlyEllipticCoeffs lam Lam (Metric.ball 0 1) coeffA coeffB := by
    have h18 := isUniformlyEllipticCoeffs_coeffAB
    rw [isUniformlyEllipticCoeffs_def] at h18 ⊢
    rcases h18 with ⟨_, _, hA_sm, hB_sm, hbounds⟩
    refine ⟨hlam₀, by linarith, hA_sm, hB_sm, fun p hp ↦ ?_⟩
    rcases hbounds p hp with ⟨hsym, hlow, hup⟩
    refine ⟨hsym, ?_, ?_⟩
    · have hlam_le : lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤ (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [Matrix.le_iff, show (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) = (1 - lam) • (1 : Matrix (Fin 3) (Fin 3) ℝ) by
          ext i j; simp [sub_mul]]
        exact Matrix.PosSemidef.one.smul (α := ℝ) (sub_nonneg.mpr hlam₁)
      exact hlam_le.trans (by simpa only [one_smul] using hlow)
    · have hLam_ge : (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ≤
          Lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [Matrix.le_iff, show Lam • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
            (8 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) =
            (Lam - 8) • (1 : Matrix (Fin 3) (Fin 3) ℝ) by ext i j; simp [sub_mul]]
        exact Matrix.PosSemidef.one.smul (α := ℝ) (sub_nonneg.mpr hLam)
      exact hup.trans hLam_ge
  exact no_momentum_only_nonlinear_schauder_fixed hα₀ hα₁ hβ₀ hβ₁
    ⟨F, hF_nonneg, hF_bdd, fun f s hsol hf hs ↦ hEst coeffA coeffB s f hAB hsol hf hs⟩

end NonlinearControlFailure

/-! ### Section 7: Proposition 3.5 (`prop:rel-zero-source`) -/

section ZeroSourceVariant

/-- **Proposition 3.5 (`prop:rel-zero-source`)**: for $\alpha \in (0, 1)$ and all sufficiently
large $N$, the positive shifted mode $\widetilde{f}_N = 1 + f_N$ solves the zero-source equation
with zeroth-order coefficient $c_N = s_N / \widetilde{f}_N$, satisfying $1/2 \le \widetilde{f}_N
\le 3/2$, $\|c_N\|_{L^\infty(\mathcal{Q}_1)} \le 2$,
$[c_N]_{C_p^\alpha(\mathcal{Q}_1)} \le C_\alpha N^{(\alpha - 2)/3}$, and
$[D_p^2 \widetilde{f}_N]_{C_p^\alpha(\mathcal{Q}_{1/2})} \ge c N^{\alpha / 3}$. -/
theorem relCounterexample_zero_source {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ c > 0, ∃ C_α > 0, ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ shiftedMode N z.2.1 z.2.2) ∧
      ContDiff ℝ ⊤ (fun z : ℝ × E3 × E3 ↦ zeroSourceCoeff N z.2.1 z.2.2) ∧
      IsRelativisticSolutionOn 1 coeffA coeffB
        (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2 * shiftedMode N z.2.1 z.2.2)
        (fun z ↦ shiftedMode N z.2.1 z.2.2) ∧
      (∀ x p : E3, 1 / 2 ≤ shiftedMode N x p ∧ shiftedMode N x p ≤ 3 / 2) ∧
      (cylinderLinfENorm (kineticCylinder 1) (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2) < ⊤ ∧
        cylinderLinfNorm (kineticCylinder 1) (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2) ≤ 2) ∧
      (momentumHolderESeminorm α (kineticCylinder 1)
          (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2) < ⊤ ∧
        momentumHolderSeminorm α (kineticCylinder 1)
          (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2) ≤ C_α * (N : ℝ) ^ ((α - 2) / 3)) ∧
      (momentumHolderESeminorm α (kineticCylinder (1 / 2))
          (fun z ↦ momHessian (fun w ↦ shiftedMode N w.2.1 w.2.2) z.1 z.2.1 z.2.2) < ⊤ ∧
        c * (N : ℝ) ^ (α / 3) ≤
          momentumHolderSeminorm α (kineticCylinder (1 / 2))
            (fun z ↦ momHessian (fun w ↦ shiftedMode N w.2.1 w.2.2) z.1 z.2.1 z.2.2)) := by
  obtain ⟨c, hc, N₁, hN₁, hhess⟩ := momentumHolderSeminorm_hessian_relCounterexample_ge hα₀ hα₁
  obtain ⟨N₂, _, hshift_bd⟩ := shiftedMode_bounds_of_large
  obtain ⟨C₁, hC₁, hJ_holder⟩ := norm_normalizedIntegral_sub_le hα₀ hα₁
  refine ⟨c, hc, 4 * C₁, by positivity, max N₁ N₂, le_trans hN₁ (le_max_left _ _), fun N hN ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N := (le_max_left N₁ N₂).trans hN
  have hN_N₂ : N₂ ≤ N := (le_max_right N₁ N₂).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast lt_of_lt_of_le (by omega : 0 < N₁) hN_N₁
  have hbd := hshift_bd N hN_N₂
  have hne : ∀ x p : E3, shiftedMode N x p ≠ 0 := fun x p ↦ by linarith [(hbd x p).1]
  have hlinf_pt : ∀ z : ℝ × E3 × E3, ‖zeroSourceCoeff N z.2.1 z.2.2‖ ≤ 2 := fun z ↦ by
    rw [Real.norm_eq_abs, zeroSourceCoeff_def, abs_div, forcingMode_def,
      abs_of_pos (by linarith [(hbd z.2.1 z.2.2).1] : 0 < shiftedMode N z.2.1 z.2.2)]
    calc |Real.cos ((N : ℝ) * z.2.1 0)| / shiftedMode N z.2.1 z.2.2
        ≤ 1 / (1 / 2) := div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by norm_num)
          (hbd z.2.1 z.2.2).1
      _ = 2 := by norm_num
  have hholder_pt : ∀ z ∈ kineticCylinder 1, ∀ p' : E3,
      (z.1, z.2.1, p') ∈ kineticCylinder 1 → 0 < ‖z.2.2 - p'‖ → ‖z.2.2 - p'‖ < 1 / 2 →
      ‖zeroSourceCoeff N z.2.1 z.2.2 - zeroSourceCoeff N z.2.1 p'‖ / ‖z.2.2 - p'‖ ^ α ≤
        4 * C₁ * (N : ℝ) ^ ((α - 2) / 3) := by
    intro z _ p' _ hpos _
    have hdiff_c : zeroSourceCoeff N z.2.1 z.2.2 - zeroSourceCoeff N z.2.1 p' =
        forcingMode N z.2.1 * (relCounterexample N z.2.1 p' - relCounterexample N z.2.1 z.2.2) /
          (shiftedMode N z.2.1 z.2.2 * shiftedMode N z.2.1 p') := by
      rw [zeroSourceCoeff_def, zeroSourceCoeff_def, shiftedMode_def, shiftedMode_def]
      have h1 : 1 + relCounterexample N z.2.1 z.2.2 ≠ 0 := by
        simpa [shiftedMode_def] using hne z.2.1 z.2.2
      have h2 : 1 + relCounterexample N z.2.1 p' ≠ 0 := by
        simpa [shiftedMode_def] using hne z.2.1 p'
      field_simp [h1, h2]; ring
    have hden_ge : 1 / 4 ≤ shiftedMode N z.2.1 z.2.2 * shiftedMode N z.2.1 p' := by
      have h1 := (hbd z.2.1 z.2.2).1; have h2 := (hbd z.2.1 p').1; nlinarith
    have h4f : |zeroSourceCoeff N z.2.1 z.2.2 - zeroSourceCoeff N z.2.1 p'| ≤
        4 * |relCounterexample N z.2.1 z.2.2 - relCounterexample N z.2.1 p'| := by
      rw [hdiff_c, abs_div, abs_mul,
        abs_of_pos (by linarith : 0 < shiftedMode N z.2.1 z.2.2 * shiftedMode N z.2.1 p'),
        forcingMode_def, abs_sub_comm (relCounterexample N z.2.1 p')]
      calc _ ≤ (1 * |relCounterexample N z.2.1 z.2.2 - relCounterexample N z.2.1 p'|) /
            (1 / 4) := by gcongr; exact Real.abs_cos_le_one _
        _ = 4 * |relCounterexample N z.2.1 z.2.2 - relCounterexample N z.2.1 p'| := by ring
    have hexp : ‖Complex.exp (Complex.I * (N : ℂ) * (z.2.1 0 : ℂ))‖ = 1 := by
      rw [show Complex.I * (N : ℂ) * (z.2.1 0 : ℂ) =
        Complex.I * (((N : ℝ) * z.2.1 0 : ℝ) : ℂ) by push_cast; ring]
      exact norm_exp_I_mul_real ((N : ℝ) * z.2.1 0)
    have hf_diff : |relCounterexample N z.2.1 z.2.2 - relCounterexample N z.2.1 p'| ≤
        C₁ * (N : ℝ) ^ ((α - 2) / 3) * ‖z.2.2 - p'‖ ^ α := by
      rw [relCounterexample_def, relCounterexample_def, kolmogorovMode_def, kolmogorovMode_def,
        ← Complex.sub_re, ← mul_sub]
      have hcoord : |(MeasureTheory.relativisticVelocity z.2.2) 0 -
          (MeasureTheory.relativisticVelocity p') 0| ≤ ‖z.2.2 - p'‖ := by
        calc |(MeasureTheory.relativisticVelocity z.2.2) 0 -
              (MeasureTheory.relativisticVelocity p') 0|
            ≤ ‖MeasureTheory.relativisticVelocity z.2.2 -
                MeasureTheory.relativisticVelocity p'‖ := by
              simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le
                (MeasureTheory.relativisticVelocity z.2.2 -
                  MeasureTheory.relativisticVelocity p') 0
          _ ≤ ‖z.2.2 - p'‖ := norm_relativisticVelocity_sub_le _ _
      calc |(Complex.exp (Complex.I * N * z.2.1 0) *
              (kolmogorovIntegral N ((MeasureTheory.relativisticVelocity z.2.2) 0) -
                kolmogorovIntegral N ((MeasureTheory.relativisticVelocity p') 0))).re|
          ≤ ‖kolmogorovIntegral N ((MeasureTheory.relativisticVelocity z.2.2) 0) -
              kolmogorovIntegral N ((MeasureTheory.relativisticVelocity p') 0)‖ := by
            refine (Complex.abs_re_le_norm _).trans_eq ?_; rw [norm_mul, hexp, one_mul]
        _ = (N : ℝ) ^ (-(2 / 3 : ℝ)) *
              ‖normalizedIntegral ((N : ℝ) ^ (1 / 3 : ℝ) *
                  (MeasureTheory.relativisticVelocity z.2.2) 0) -
                normalizedIntegral ((N : ℝ) ^ (1 / 3 : ℝ) *
                  (MeasureTheory.relativisticVelocity p') 0)‖ := by
            rw [kolmogorovIntegral_eq_rpow_normalizedIntegral hN_pos,
              kolmogorovIntegral_eq_rpow_normalizedIntegral hN_pos, ← mul_sub, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        _ ≤ (N : ℝ) ^ (-(2 / 3 : ℝ)) * (C₁ * ((N : ℝ) ^ (1 / 3 : ℝ) * ‖z.2.2 - p'‖) ^ α) := by
            refine mul_le_mul_of_nonneg_left ((hJ_holder _ _).trans ?_) (by positivity)
            gcongr; rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hN_pos _)]
            exact mul_le_mul_of_nonneg_left hcoord (by positivity)
        _ = C₁ * (N : ℝ) ^ ((α - 2) / 3) * ‖z.2.2 - p'‖ ^ α := by
            rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul hN_pos.le,
              show (1 / 3 : ℝ) * α = α / 3 by ring,
              show (N : ℝ) ^ (-(2 / 3 : ℝ)) *
                  (C₁ * ((N : ℝ) ^ (α / 3) * ‖z.2.2 - p'‖ ^ α)) =
                C₁ * ((N : ℝ) ^ (-(2 / 3 : ℝ)) * (N : ℝ) ^ (α / 3)) * ‖z.2.2 - p'‖ ^ α by ring,
              ← Real.rpow_add hN_pos, show -(2 / 3 : ℝ) + α / 3 = (α - 2) / 3 by ring]
    rw [Real.norm_eq_abs, div_le_iff₀ (Real.rpow_pos_of_pos hpos α)]
    exact h4f.trans ((mul_le_mul_of_nonneg_left hf_diff (by norm_num)).trans_eq (by ring))
  have hhess_eq :
      (fun z : ℝ × E3 × E3 ↦ momHessian (fun w ↦ shiftedMode N w.2.1 w.2.2) z.1 z.2.1 z.2.2) =
        fun z ↦ momHessian (fun w ↦ relCounterexample N w.2.1 w.2.2) z.1 z.2.1 z.2.2 := by
    ext z i j
    rw [show (fun w : ℝ × E3 × E3 ↦ shiftedMode N w.2.1 w.2.2) =
      fun w ↦ (1 : ℝ) + relCounterexample N w.2.1 w.2.2 from funext fun w ↦ shiftedMode_def _ _ _,
      momHessian_const_add]
  refine ⟨contDiff_shiftedMode hN_pos, contDiff_zeroSourceCoeff hN_pos hne,
    isRelativisticSolutionOn_zeroSource zero_lt_one hN_pos hne, hbd,
    ⟨cylinderLinfENorm_lt_top_of_bound fun z _ ↦ hlinf_pt z,
      cylinderLinfNorm_le_of_bound (by norm_num) fun z _ ↦ hlinf_pt z⟩,
    ⟨momentumHolderESeminorm_lt_top_of_bound hholder_pt,
      momentumHolderSeminorm_le_of_bound (by positivity) hholder_pt⟩,
    ⟨hhess_eq ▸ momentumHolderESeminorm_hessian_relCounterexample_lt_top hα₁.le hN_pos,
      hhess_eq ▸ hhess N hN_N₁⟩⟩

/-- Asymptotic vanishing $[c_N]_{C_p^\alpha(\mathcal{Q}_1)} \to 0$ as $N \to \infty$ for
$\alpha \in (0, 1)$. -/
theorem tendsto_zeroSourceCoeff_momentumHolderSeminorm {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Filter.Tendsto
      (fun N : ℕ ↦ momentumHolderSeminorm α (kineticCylinder 1)
        (fun z ↦ zeroSourceCoeff N z.2.1 z.2.2))
      Filter.atTop (𝓝 0) := by
  obtain ⟨_, _, C_α, _, N₀, _, hprop⟩ := relCounterexample_zero_source hα₀ hα₁
  have htend_pow : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((α - 2) / 3)) Filter.atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_neg] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < -((α - 2) / 3))).comp
        tendsto_natCast_atTop_atTop
  have htend_rhs : Filter.Tendsto (fun N : ℕ ↦ C_α * (N : ℝ) ^ ((α - 2) / 3))
      Filter.atTop (𝓝 0) := by simpa only [mul_zero] using htend_pow.const_mul C_α
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (Filter.Eventually.of_forall fun N ↦ momentumHolderSeminorm_nonneg _ _ _) ?_
  filter_upwards [Filter.eventually_ge_atTop N₀] with N hN
  exact (hprop N hN).2.2.2.2.2.1.2

end ZeroSourceVariant

end Papers.arxiv_2608_03126

end
