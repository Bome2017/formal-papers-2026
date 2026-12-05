module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaorong Zou, "An attractive analytic
   solution of the Maxwell's equation", arXiv:2602.19191, https://arxiv.org/abs/2602.19191.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2602_19191.EigenDecomposition
public import «Papers».arxiv_2602_19191.SeriesCalculus

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Closed-Form Periodic Fourier Solution of Time-Domain Maxwell Equations

Formalizes Subsection 2.3 (Main Theorem, reduced difference formula, and conservation of
divergence) of `MAXWELL_CloseFormSolution_vacuum.tex`
(`arXiv:2602.19191v2`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `modeGeneralEvolution`, `modeGeneralEvolution_solves`,
  `modeGeneralEvolution_latticeWaveVec_periodic`, `modeGeneralEvolutionTimeDeriv`,
  `hasDerivAt_modeGeneralEvolution`, `norm_modeGeneralEvolution_le`,
  `norm_modeGeneralEvolutionTimeDeriv_le`, `modeGeneralEvolutionFDeriv`,
  `hasFDerivAt_modeGeneralEvolution`, `norm_modeGeneralEvolutionFDeriv_le`:
  single-mode evolution (`modeSingleEvolution`), periodicity, and uniform derivative bounds.
* `fourierInitialField`, `fourierMaxwellSolution`, `fourierMaxwellSolution_solves`,
  `fourierRealMaxwellSolution_solves`: closed-form periodic Fourier solution
  (`\eqref{eq:main_formula}`) under `\eqref{eq:abs_convergence_condition}`.
* `fourierMaxwellSolution_sub_initial`, `div3DC_fourierMaxwellSolution_sub_initial`,
  `realDiv3D_fourierRealMaxwellSolution_sub_initial`: reduced difference representation
  (`\eqref{eq:main_formula_v2}`) and conservation of divergence (`\eqref{maxsys b}`,
  Corollary `\ref{cor:conservation-divergence}`).
* `finiteFourierInitialField`, `finiteFourierMaxwellSolution`,
  `finiteFourierMaxwellSolution_solves`, `exists_fourierRealMaxwellSolution_nontrivial`:
  finite trigonometric polynomial specialization and non-vacuity witness.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_19191

open Electromagnetism Matrix
open scoped Matrix

/-! ### Single-Mode Evolution and Uniform Derivative Bounds -/

section GeneralModeEvolution

/-- Closed-form single-mode time evolution for arbitrary wave vector $w \in \mathbb{R}^3$ and
Fourier amplitude $a \in \mathbb{C}^3$, aliasing `modeSingleEvolution`. -/
noncomputable abbrev modeGeneralEvolution : ℝ → ℝ → Vec3R → Vec3C → ℝ → Vec3R → Vec3C :=
  modeSingleEvolution
lemma modeGeneralEvolution_def (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeGeneralEvolution μ ε w a t x = ∑ d : Fin 3, Complex.exp (-Complex.I *
      ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
        (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)) := rfl

/-- Initial value `modeGeneralEvolution μ ε w a 0 x = modePlaneWave w x • a`. -/
theorem modeGeneralEvolution_zero_time (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (x : Vec3R) :
    modeGeneralEvolution μ ε w a 0 x = modePlaneWave w x • a :=
  modeSingleEvolution_zero_time μ ε w a x

/-- Zero-frequency mode value `modeGeneralEvolution μ ε 0 a t x = a`. -/
@[simp] theorem modeGeneralEvolution_zero_waveVec (μ ε : ℝ) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeGeneralEvolution μ ε 0 a t x = a := by
  simp only [modeGeneralEvolution_def, curlEigVal_zero_vec, Complex.ofReal_zero, mul_zero,
    zero_div, Complex.exp_zero, one_smul, modePlaneWave_zero_vec]
  exact sum_modeCoeff_smul_curlEigVec 0 a

/-- Every single-mode evolution solves the complex Maxwell evolution problem with datum $a h(w)$. -/
theorem modeGeneralEvolution_solves {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (w : Vec3R) (a : Vec3C) :
    IsComplexMaxwellSolution μ ε (modeGeneralEvolution μ ε w a)
      (fun x ↦ modePlaneWave w x • a) :=
  modeSingleEvolution_solves hμ hε w a

/-- Spatial periodicity of `modeGeneralEvolution` on lattice wave vectors $w_{j,k,l}$. -/
theorem modeGeneralEvolution_latticeWaveVec_periodic {b : Vec3R} (hb : ∀ i, b i ≠ 0)
    (μ ε : ℝ) (m : Fin 3 → ℤ) (a : Vec3C) (t : ℝ) (x : Vec3R) (i : Fin 3) :
    modeGeneralEvolution μ ε (latticeWaveVec b m) a t (x + b i • stdBasisR i) =
      modeGeneralEvolution μ ε (latticeWaveVec b m) a t x := by
  simp only [modeGeneralEvolution_def, modePlaneWave_latticeWaveVec_periodic hb m x i]

/-- Explicit time derivative $\partial_t$ of `modeGeneralEvolution μ ε w a t x`. -/
noncomputable def modeGeneralEvolutionTimeDeriv (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) : Vec3C :=
  ∑ d : Fin 3, (-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) *
    Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
      (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))
lemma modeGeneralEvolutionTimeDeriv_def (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    modeGeneralEvolutionTimeDeriv μ ε w a t x = ∑ d : Fin 3,
      (-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) * Complex.exp (-Complex.I *
        ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
        (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)) := rfl

/-- Differentiability in time with explicit derivative `modeGeneralEvolutionTimeDeriv`. -/
theorem hasDerivAt_modeGeneralEvolution (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    HasDerivAt (fun s ↦ modeGeneralEvolution μ ε w a s x)
      (modeGeneralEvolutionTimeDeriv μ ε w a t x) t := by
  have hterm : ∀ d : Fin 3, HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I *
        ((s : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)))
      ((-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) * Complex.exp (-Complex.I *
          ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
        (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))) t := fun d ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have harg : HasDerivAt
        (fun s : ℝ ↦ -Complex.I * ((s : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))
        (-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) t := by
      simpa only [one_mul] using
        ((hlin.mul_const (curlEigVal w d : ℂ)).div_const (Real.sqrt (μ * ε) : ℂ)).const_mul
          (-Complex.I)
    simpa [mul_comm] using ((Complex.hasDerivAt_exp _).comp t harg).smul_const
      (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))
  simpa [modeGeneralEvolution_def, modeGeneralEvolutionTimeDeriv_def] using
    HasDerivAt.fun_sum fun d _ ↦ hterm d

/-- Pointwise bound `‖modeGeneralEvolution μ ε w a t x‖ ≤ 9 * ‖a‖` independent of $w, t, x$. -/
theorem norm_modeGeneralEvolution_le (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    ‖modeGeneralEvolution μ ε w a t x‖ ≤ 9 * ‖a‖ := by
  rw [modeGeneralEvolution_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d : Fin 3, ‖Complex.exp (-Complex.I *
          ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
            (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))‖
      ≤ ∑ _d : Fin 3, 3 * ‖a‖ := Finset.sum_le_sum fun d _ ↦ by
        rw [norm_smul, norm_exp_modeEvolution_factor, one_mul,
          smul_comm (modeCoeff w a d) (modePlaneWave w x), norm_smul, norm_modePlaneWave, one_mul]
        exact norm_modeCoeff_smul_curlEigVec_le w a d
    _ = 9 * ‖a‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Time-derivative norm bound
`‖modeGeneralEvolutionTimeDeriv μ ε w a t x‖ ≤ (9 / Real.sqrt (μ * ε)) * (euclidNormR w * ‖a‖)`. -/
theorem norm_modeGeneralEvolutionTimeDeriv_le (μ ε : ℝ)
    (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    ‖modeGeneralEvolutionTimeDeriv μ ε w a t x‖ ≤
      (9 / Real.sqrt (μ * ε)) * (euclidNormR w * ‖a‖) := by
  have hsqrt_nn : 0 ≤ Real.sqrt (μ * ε) := Real.sqrt_nonneg _
  rw [modeGeneralEvolutionTimeDeriv_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d : Fin 3, ‖(-Complex.I * ((curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)) *
          Complex.exp (-Complex.I *
            ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ)))) •
            (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d))‖
      ≤ ∑ _d : Fin 3, (euclidNormR w / Real.sqrt (μ * ε)) * (3 * ‖a‖) :=
        Finset.sum_le_sum fun d _ ↦ by
          rw [norm_smul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_div,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsqrt_nn,
            norm_exp_modeEvolution_factor, mul_one,
            smul_comm (modeCoeff w a d) (modePlaneWave w x), norm_smul, norm_modePlaneWave, one_mul]
          exact mul_le_mul (div_le_div_of_nonneg_right (norm_curlEigVal_le w d) hsqrt_nn)
            (norm_modeCoeff_smul_curlEigVec_le w a d) (norm_nonneg _)
            (div_nonneg (euclidNormR_nonneg w) hsqrt_nn)
    _ = (9 / Real.sqrt (μ * ε)) * (euclidNormR w * ‖a‖) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Explicit spatial Fr\'echet derivative $D_x$ of `modeGeneralEvolution μ ε w a t`. -/
noncomputable def modeGeneralEvolutionFDeriv (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) : Vec3R →L[ℝ] Vec3C :=
  ∑ d : Fin 3, Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) /
    (Real.sqrt (μ * ε) : ℂ))) •
      ((modePlaneWave w x • waveDotCLM w).smulRight (modeCoeff w a d • curlEigVec w d))
lemma modeGeneralEvolutionFDeriv_def (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    modeGeneralEvolutionFDeriv μ ε w a t x = ∑ d : Fin 3, Complex.exp (-Complex.I *
      ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
        ((modePlaneWave w x • waveDotCLM w).smulRight (modeCoeff w a d • curlEigVec w d)) := rfl

/-- Spatial Fr\'echet differentiability of `modeGeneralEvolution μ ε w a t` at every
$x \in \mathbb{R}^3$. -/
theorem hasFDerivAt_modeGeneralEvolution (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    HasFDerivAt (fun y ↦ modeGeneralEvolution μ ε w a t y)
      (modeGeneralEvolutionFDeriv μ ε w a t x) x := by
  have hterm : ∀ d : Fin 3, HasFDerivAt (fun y ↦ Complex.exp
        (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff w a d • (modePlaneWave w y • curlEigVec w d)))
      (Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
        ((modePlaneWave w x • waveDotCLM w).smulRight (modeCoeff w a d • curlEigVec w d))) x := by
    intro d
    rw [show (fun y ↦ Complex.exp
        (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff w a d • (modePlaneWave w y • curlEigVec w d))) =
        Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          fun y ↦ modePlaneWave w y • (modeCoeff w a d • curlEigVec w d) from
      funext fun y ↦ by simp only [Pi.smul_apply, smul_comm (modeCoeff w a d) (modePlaneWave w y)]]
    exact (hasFDerivAt_modePlaneWave_smul w (modeCoeff w a d • curlEigVec w d) x).const_smul _
  simpa [modeGeneralEvolution_def, modeGeneralEvolutionFDeriv_def] using
    HasFDerivAt.fun_sum fun d _ ↦ hterm d

/-- Spatial Fr\'echet derivative operator norm bound
`‖modeGeneralEvolutionFDeriv μ ε w a t x‖ ≤ 18 * (euclidNormR w * ‖a‖)`. -/
theorem norm_modeGeneralEvolutionFDeriv_le (μ ε : ℝ) (w : Vec3R) (a : Vec3C)
    (t : ℝ) (x : Vec3R) :
    ‖modeGeneralEvolutionFDeriv μ ε w a t x‖ ≤ 18 * (euclidNormR w * ‖a‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (by norm_num) (mul_nonneg (euclidNormR_nonneg w) (norm_nonneg a))) fun h ↦ ?_
  rw [modeGeneralEvolutionFDeriv_def]; simp only [sum_apply, smul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ d : Fin 3, ‖Complex.exp
          (-Complex.I * ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
            ((modePlaneWave w x • waveDotCLM w).smulRight (modeCoeff w a d • curlEigVec w d) h)‖
      ≤ ∑ _d : Fin 3, 6 * (euclidNormR w * ‖a‖) * ‖h‖ := Finset.sum_le_sum fun d _ ↦ by
        rw [norm_smul, norm_exp_modeEvolution_factor, one_mul]
        have hop := ContinuousLinearMap.le_opNorm
          ((modePlaneWave w x • waveDotCLM w).smulRight (modeCoeff w a d • curlEigVec w d)) h
        have hle := mul_le_mul_of_nonneg_right
          (norm_modePlaneWave_smul_fderiv_le w (modeCoeff w a d • curlEigVec w d) x)
          (norm_nonneg h)
        have hm := mul_le_mul_of_nonneg_left (norm_modeCoeff_smul_curlEigVec_le w a d)
          (euclidNormR_nonneg w)
        have hmc := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2)) (norm_nonneg h)
        linarith
    _ = 18 * (euclidNormR w * ‖a‖) * ‖h‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

end GeneralModeEvolution

/-! ### Main Theorem: Closed-Form Periodic Fourier Solution -/

section MainTheorem

/-- Periodic complex initial field $\mathbf{F}_0(x) = \sum_{j,k,l \in \mathbb{Z}} a_{j,k,l}
h(w_{j,k,l})(x)$ (`\eqref{eq:main_init}`). -/
noncomputable def fourierInitialField (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    Vec3C :=
  ∑' m : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b m) x • a m
lemma fourierInitialField_def (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    fourierInitialField b a x =
      ∑' m : Fin 3 → ℤ, modePlaneWave (latticeWaveVec b m) x • a m := rfl

/-- Eigenmode expansion of the initial Fourier series (`\eqref{eq:main_init}`). -/
theorem fourierInitialField_eq_tsum_eigenModes (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (x : Vec3R) :
    fourierInitialField b a x =
      ∑' m : Fin 3 → ℤ, ∑ d : Fin 3,
        modeCoeff (latticeWaveVec b m) (a m) d •
          (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d) := by
  rw [fourierInitialField_def]
  refine tsum_congr fun m ↦ ?_
  simp_rw [smul_comm (modeCoeff (latticeWaveVec b m) (a m) _)
    (modePlaneWave (latticeWaveVec b m) x)]
  rw [← Finset.smul_sum, sum_modeCoeff_smul_curlEigVec]

/-- Closed-form periodic Fourier solution (`\eqref{eq:main_formula}`):
$\mathbf{F}(t, x) = \sum_{j,k,l \in \mathbb{Z}} \sum_{d=0}^2
e^{-i t \mu_{d,w_{j,k,l}}/\sqrt{\mu\varepsilon}} \alpha_{j,k,l;d} v_{d,w_{j,k,l}}
h(w_{j,k,l})(x)$. -/
noncomputable def fourierMaxwellSolution (μ ε : ℝ) (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (t : ℝ) (x : Vec3R) : Vec3C :=
  ∑' m : Fin 3 → ℤ, modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x
lemma fourierMaxwellSolution_def (μ ε : ℝ) (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (t : ℝ) (x : Vec3R) :
    fourierMaxwellSolution μ ε b a t x =
      ∑' m : Fin 3 → ℤ, modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x := rfl

/-- Explicit double-sum expansion of `fourierMaxwellSolution` over $m \in \mathbb{Z}^3$ and
$d \in \mathrm{Fin}\,3$ (`\eqref{eq:main_formula}`). -/
theorem fourierMaxwellSolution_eq_tsum_modes (μ ε : ℝ) (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C)
    (t : ℝ) (x : Vec3R) :
    fourierMaxwellSolution μ ε b a t x =
      ∑' m : Fin 3 → ℤ, ∑ d : Fin 3, Complex.exp (-Complex.I * ((t : ℂ) *
        (curlEigVal (latticeWaveVec b m) d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff (latticeWaveVec b m) (a m) d •
            (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d)) := by
  simp only [fourierMaxwellSolution_def, modeGeneralEvolution_def]

/-- Spatial periodicity of `fourierMaxwellSolution` with periods $b = (b_x, b_y, b_z)$. -/
theorem fourierMaxwellSolution_periodic {b : Vec3R} (hb : ∀ i, b i ≠ 0) (μ ε : ℝ)
    (a : (Fin 3 → ℤ) → Vec3C) (t : ℝ) (x : Vec3R) (i : Fin 3) :
    fourierMaxwellSolution μ ε b a t (x + b i • stdBasisR i) =
      fourierMaxwellSolution μ ε b a t x := by
  rw [fourierMaxwellSolution_def, fourierMaxwellSolution_def]
  exact tsum_congr fun m ↦ modeGeneralEvolution_latticeWaveVec_periodic hb μ ε m (a m) t x i

/-- Main Theorem (Subsection 2.3): for $\mu, \varepsilon > 0$, positive periods $b_i > 0$, and
Fourier coefficients $(a_m)_{m \in \mathbb{Z}^3}$ satisfying `\eqref{eq:abs_convergence_condition}`
($\sum_m |w_m| \|a_m\| < \infty$), `fourierMaxwellSolution` solves the complex Maxwell evolution
problem with initial datum `fourierInitialField b a` and is spatially periodic with periods
$b = (b_x, b_y, b_z)$. -/
theorem fourierMaxwellSolution_solves {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) :
    IsComplexMaxwellSolution μ ε (fourierMaxwellSolution μ ε b a) (fourierInitialField b a) ∧
      ∀ t x i, fourierMaxwellSolution μ ε b a t (x + b i • stdBasisR i) =
        fourierMaxwellSolution μ ε b a t x := by
  have ha : Summable fun m ↦ ‖a m‖ := summable_norm_of_summable_waveVec_mul_norm hb hwa
  have hsum_val : ∀ t x, Summable fun m ↦ modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x :=
    fun t x ↦ .of_norm_bounded (ha.mul_left 9) fun m ↦
      norm_modeGeneralEvolution_le μ ε (latticeWaveVec b m) (a m) t x
  have hu_time : Summable fun m ↦
      (9 / Real.sqrt (μ * ε)) * (euclidNormR (latticeWaveVec b m) * ‖a m‖) :=
    hwa.mul_left (9 / Real.sqrt (μ * ε))
  have hu_space : Summable fun m ↦ 18 * (euclidNormR (latticeWaveVec b m) * ‖a m‖) :=
    hwa.mul_left 18
  have hsqrt_ne : (Real.sqrt (μ * ε) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos hμ hε)).ne'
  have hdt : ∀ t x, HasDerivAt (fun s ↦ fourierMaxwellSolution μ ε b a s x)
      (∑' m, modeGeneralEvolutionTimeDeriv μ ε (latticeWaveVec b m) (a m) t x) t :=
    fun t x ↦ hasDerivAt_tsum hu_time
      (fun m s ↦ hasDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) s x)
      (fun m s ↦ norm_modeGeneralEvolutionTimeDeriv_le μ ε (latticeWaveVec b m) (a m) s x)
      (hsum_val 0 x) t
  rw [isComplexMaxwellSolution_def]
  refine ⟨⟨fun t x ↦ (hasFDerivAt_tsum hu_space
      (fun m y ↦ hasFDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y)
      (fun m y ↦ norm_modeGeneralEvolutionFDeriv_le μ ε (latticeWaveVec b m) (a m) t y)
      (hsum_val t 0) x).differentiableAt,
    fun t x ↦ (hdt t x).differentiableAt, fun t x ↦ ?_, fun x ↦ ?_⟩,
    fourierMaxwellSolution_periodic (fun i ↦ (hb i).ne') μ ε a⟩
  · have hcurl := curl3DC_tsum hu_space
      (fun m y ↦ hasFDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y)
      (fun m y ↦ norm_modeGeneralEvolutionFDeriv_le μ ε (latticeWaveVec b m) (a m) t y)
      (hsum_val t 0) x
    have hm_eq : ∀ m, modeGeneralEvolutionTimeDeriv μ ε (latticeWaveVec b m) (a m) t x =
        (-Complex.I) • maxwellOpA μ ε (modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t) x :=
      fun m ↦ by
        have hm := ((isComplexMaxwellSolution_def _ _ _ _).mp
          (modeGeneralEvolution_solves hμ hε (latticeWaveVec b m) (a m))).2.2.1 t x
        rwa [timeDerivC_def,
          (hasDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x).deriv]
          at hm
    have hsum_curl : Summable fun m ↦
        curl3DC (modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t) x := by
      refine ((Summable.of_norm_bounded hu_time fun m ↦
        norm_modeGeneralEvolutionTimeDeriv_le μ ε (latticeWaveVec b m) (a m) t x).const_smul
          (Complex.I * (Real.sqrt (μ * ε) : ℂ))).congr fun m ↦ ?_
      rw [hm_eq m, maxwellOpA_def, smul_smul, smul_smul]
      have hcoef : Complex.I * (Real.sqrt (μ * ε) : ℂ) *
          (-Complex.I) * (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv]; field_simp [hsqrt_ne]; rw [Complex.I_sq]; norm_num
      rw [hcoef, one_smul]
    let L : Vec3C →L[ℝ] Vec3C :=
      ((-Complex.I * (((Real.sqrt (μ * ε))⁻¹ : ℝ) : ℂ)) •
        ContinuousLinearMap.id ℂ Vec3C).restrictScalars ℝ
    rw [timeDerivC_def, (hdt t x).deriv, maxwellOpA_def, smul_smul]
    change ∑' m, modeGeneralEvolutionTimeDeriv μ ε (latticeWaveVec b m) (a m) t x =
      L (curl3DC (fun y ↦ ∑' m, modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y) x)
    rw [hcurl, L.map_tsum hsum_curl]
    exact tsum_congr fun m ↦ by simpa [L, maxwellOpA_def, smul_smul] using hm_eq m
  · simp only [fourierMaxwellSolution_def, modeGeneralEvolution_zero_time, fourierInitialField_def]

/-- Real Maxwell solution $(\mathbf{H}, \mathbf{E})$ extracted from `fourierMaxwellSolution`
whenever the initial Fourier series equals $\sqrt{\varepsilon}\,\mathbf{E}_0 + i\sqrt{\mu}\,
\mathbf{H}_0$, together with spatial periodicity of $(\mathbf{H}, \mathbf{E})$ with periods
$b = (b_x, b_y, b_z)$. -/
theorem fourierRealMaxwellSolution_solves {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖)
    {H₀ E₀ : Vec3R → Vec3R}
    (hinit : fourierInitialField b a = maxwellComplexField μ ε (fun _ ↦ H₀) (fun _ ↦ E₀) 0) :
    IsRealMaxwellSolution μ ε
        (fun t x ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (fourierMaxwellSolution μ ε b a t x))
        (fun t x ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (fourierMaxwellSolution μ ε b a t x))
        H₀ E₀ ∧
      (∀ t x i, (Real.sqrt μ)⁻¹ • complexFieldIm
          (fourierMaxwellSolution μ ε b a t (x + b i • stdBasisR i)) =
          (Real.sqrt μ)⁻¹ • complexFieldIm (fourierMaxwellSolution μ ε b a t x)) ∧
      (∀ t x i, (Real.sqrt ε)⁻¹ • complexFieldRe
          (fourierMaxwellSolution μ ε b a t (x + b i • stdBasisR i)) =
          (Real.sqrt ε)⁻¹ • complexFieldRe (fourierMaxwellSolution μ ε b a t x)) := by
  obtain ⟨hF, hper⟩ := fourierMaxwellSolution_solves hμ hε hb hwa
  rw [hinit] at hF
  exact ⟨isRealMaxwellSolution_of_isComplexMaxwellSolution hμ hε hF,
    fun t x i ↦ by rw [hper t x i], fun t x i ↦ by rw [hper t x i]⟩

end MainTheorem

/-! ### Difference Formula, Divergence Conservation, and Finite Trigonometric Polynomials -/

section DifferenceAndDivergence

/-- Single-mode difference formula dropping the stationary $d = 0$ longitudinal mode since
$\mu_{0,w} = 0$. -/
theorem modeGeneralEvolution_sub_initial (μ ε : ℝ) (w : Vec3R) (a : Vec3C) (t : ℝ) (x : Vec3R) :
    modeGeneralEvolution μ ε w a t x - modePlaneWave w x • a =
      ∑ d ∈ ({1, 2} : Finset (Fin 3)),
        (Complex.exp (-Complex.I *
            ((t : ℂ) * (curlEigVal w d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) - 1) •
          (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)) := by
  have hinit : modePlaneWave w x • a =
      ∑ d : Fin 3, (1 : ℂ) • (modeCoeff w a d • (modePlaneWave w x • curlEigVec w d)) := by
    simp only [one_smul]
    simp_rw [smul_comm (modeCoeff w a _) (modePlaneWave w x)]
    rw [← Finset.smul_sum, sum_modeCoeff_smul_curlEigVec]
  rw [modeGeneralEvolution_def, hinit, ← Finset.sum_sub_distrib, Fin.sum_univ_three]
  simp only [curlEigVal_zero, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero,
    sub_self, zero_add, sub_smul, one_smul]
  rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]

/-- Series difference representation $\mathbf{F}(t, x) - \mathbf{F}(0, x)$ summed strictly over
the transverse modes $d \in \{1, 2\}$ (`\eqref{eq:main_formula_v2}`). -/
theorem fourierMaxwellSolution_sub_initial (μ ε : ℝ) {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖)
    (t : ℝ) (x : Vec3R) :
    fourierMaxwellSolution μ ε b a t x - fourierInitialField b a x =
      ∑' m : Fin 3 → ℤ, ∑ d ∈ ({1, 2} : Finset (Fin 3)),
        (Complex.exp (-Complex.I * ((t : ℂ) * (curlEigVal (latticeWaveVec b m) d : ℂ) /
          (Real.sqrt (μ * ε) : ℂ))) - 1) •
            (modeCoeff (latticeWaveVec b m) (a m) d •
              (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d)) := by
  have ha : Summable fun m ↦ ‖a m‖ := summable_norm_of_summable_waveVec_mul_norm hb hwa
  have hsum_F : Summable fun m ↦ modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x :=
    .of_norm_bounded (ha.mul_left 9) fun m ↦
      norm_modeGeneralEvolution_le μ ε (latticeWaveVec b m) (a m) t x
  have hsum_F0 : Summable fun m ↦ modePlaneWave (latticeWaveVec b m) x • a m :=
    .of_norm_bounded ha fun m ↦ by rw [norm_smul, norm_modePlaneWave, one_mul]
  rw [fourierMaxwellSolution_def, fourierInitialField_def, ← hsum_F.tsum_sub hsum_F0]
  exact tsum_congr fun m ↦ modeGeneralEvolution_sub_initial μ ε (latticeWaveVec b m) (a m) t x

private lemma differentiableAt_fourierMaxwellSolution (μ ε : ℝ) {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖)
    (t : ℝ) (x : Vec3R) :
    DifferentiableAt ℝ (fourierMaxwellSolution μ ε b a t) x :=
  (hasFDerivAt_tsum (hwa.mul_left 18)
    (fun m y ↦ hasFDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y)
    (fun m y ↦ norm_modeGeneralEvolutionFDeriv_le μ ε (latticeWaveVec b m) (a m) t y)
    (.of_norm_bounded ((summable_norm_of_summable_waveVec_mul_norm hb hwa).mul_left 9) fun m ↦
      norm_modeGeneralEvolution_le μ ε (latticeWaveVec b m) (a m) t 0) x).differentiableAt

/-- Complex conservation of divergence $\nabla \cdot (\mathbf{F}(t, \cdot) - \mathbf{F}_0) = 0$
(`Corollary \ref{cor:conservation-divergence}`). -/
theorem div3DC_fourierMaxwellSolution_sub_initial (μ ε : ℝ) {b : Vec3R} (hb : ∀ i, 0 < b i)
    {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖)
    (t : ℝ) (x : Vec3R) :
    div3DC (fun y ↦ fourierMaxwellSolution μ ε b a t y - fourierInitialField b a y) x = 0 := by
  have ha : Summable fun m ↦ ‖a m‖ := summable_norm_of_summable_waveVec_mul_norm hb hwa
  let D : (Fin 3 → ℤ) → Vec3R → Vec3C := fun m y ↦
    modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y -
      modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) 0 y
  have hsum_val : ∀ s y,
      Summable fun m ↦ modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) s y :=
    fun s y ↦ .of_norm_bounded (ha.mul_left 9) fun m ↦
      norm_modeGeneralEvolution_le μ ε (latticeWaveVec b m) (a m) s y
  have hrew : (fun y ↦ fourierMaxwellSolution μ ε b a t y - fourierInitialField b a y) =
      fun y ↦ ∑' m, D m y := funext fun y ↦ by
    have h0 : fourierInitialField b a y = fourierMaxwellSolution μ ε b a 0 y := by
      simp [fourierMaxwellSolution_def, fourierInitialField_def]
    rw [h0, fourierMaxwellSolution_def, fourierMaxwellSolution_def,
      ← (hsum_val t y).tsum_sub (hsum_val 0 y)]
  have hD_fd : ∀ m y, HasFDerivAt (D m)
      (modeGeneralEvolutionFDeriv μ ε (latticeWaveVec b m) (a m) t y -
        modeGeneralEvolutionFDeriv μ ε (latticeWaveVec b m) (a m) 0 y) y := fun m y ↦
    (hasFDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y).sub
      (hasFDerivAt_modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) 0 y)
  rw [hrew, div3DC_tsum (hwa.mul_left 36) hD_fd (fun m y ↦ (norm_sub_le _ _).trans (by
      linarith [norm_modeGeneralEvolutionFDeriv_le μ ε (latticeWaveVec b m) (a m) t y,
        norm_modeGeneralEvolutionFDeriv_le μ ε (latticeWaveVec b m) (a m) 0 y]))
    ((hsum_val t 0).sub (hsum_val 0 0)) x]
  have hdiv_zero : ∀ m, div3DC (D m) x = 0 := fun m ↦ by
    let c : Fin 3 → ℂ := fun d ↦ (Complex.exp (-Complex.I * ((t : ℂ) *
      (curlEigVal (latticeWaveVec b m) d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) - 1) *
        modeCoeff (latticeWaveVec b m) (a m) d
    let g : Fin 3 → Vec3R → Vec3C := fun d y ↦
      c d • (modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) d)
    have hfun : D m = fun y ↦ g 1 y + g 2 y := funext fun y ↦ by
      simp only [D, modeGeneralEvolution_zero_time, modeGeneralEvolution_sub_initial,
        Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), g, c, smul_smul, mul_assoc]
    have hmd : ∀ d : Fin 3, DifferentiableAt ℝ
        (fun y ↦ modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) d) x :=
      fun d ↦ (differentiableAt_planeWavePhase 1 (latticeWaveVec b m) x).smul_const _
    have hg_diff : ∀ d, DifferentiableAt ℝ (g d) x := fun d ↦ (hmd d).const_smul (c d)
    have hdiv_g : ∀ d : Fin 3, d ≠ 0 → div3DC (g d) x = 0 := fun d hd ↦ by
      change div3DC (fun y ↦ c d •
        (modePlaneWave (latticeWaveVec b m) y • curlEigVec (latticeWaveVec b m) d)) x = 0
      rw [div3DC_smul _ (hmd d), div3DC_curlEigVec_modePlaneWave _ hd x, mul_zero]
    rw [hfun, div3DC_add (hg_diff 1) (hg_diff 2), hdiv_g 1 (by decide), hdiv_g 2 (by decide),
      add_zero]
  simp [hdiv_zero]

/-- Real conservation of divergence $\nabla \cdot (\mathbf{H} - \mathbf{H}_0) = 0$ and
$\nabla \cdot (\mathbf{E} - \mathbf{E}_0) = 0$ (`\eqref{maxsys b}`,
`Corollary \ref{cor:conservation-divergence}`). -/
theorem realDiv3D_fourierRealMaxwellSolution_sub_initial {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    {b : Vec3R} (hb : ∀ i, 0 < b i) {a : (Fin 3 → ℤ) → Vec3C}
    (hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖)
    {H₀ E₀ : Vec3R → Vec3R}
    (hinit : fourierInitialField b a = maxwellComplexField μ ε (fun _ ↦ H₀) (fun _ ↦ E₀) 0)
    (t : ℝ) (x : Vec3R) :
    realDiv3D (fun y ↦
        (Real.sqrt μ)⁻¹ • complexFieldIm (fourierMaxwellSolution μ ε b a t y) - H₀ y) x = 0 ∧
      realDiv3D (fun y ↦
        (Real.sqrt ε)⁻¹ • complexFieldRe (fourierMaxwellSolution μ ε b a t y) - E₀ y) x = 0 := by
  have hsμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  let G : Vec3R → Vec3C := fun y ↦ fourierMaxwellSolution μ ε b a t y - fourierInitialField b a y
  have hdiff_G : DifferentiableAt ℝ G x := by
    have h0 : fourierInitialField b a = fourierMaxwellSolution μ ε b a 0 := funext fun y ↦ by
      simp [fourierMaxwellSolution_def, fourierInitialField_def]
    exact (differentiableAt_fourierMaxwellSolution μ ε hb hwa t x).sub
      (h0 ▸ differentiableAt_fourierMaxwellSolution μ ε hb hwa 0 x)
  have hproj : ∀ L : ℂ →L[ℝ] ℝ, DifferentiableAt ℝ (fun y i ↦ L (G y i)) x := fun L ↦
    differentiableAt_pi.mpr fun i ↦ L.differentiableAt.comp x (differentiableAt_pi.mp hdiff_G i)
  have hdiff_re : DifferentiableAt ℝ (fun y ↦ complexFieldRe (G y)) x := hproj Complex.reCLM
  have hdiff_im : DifferentiableAt ℝ (fun y ↦ complexFieldIm (G y)) x := hproj Complex.imCLM
  have mkC : ∀ {u : Vec3R → Vec3R}, DifferentiableAt ℝ u x →
      DifferentiableAt ℝ (fun y ↦ realToComplexVec (u y)) x := fun hu ↦
    differentiableAt_pi.mpr fun i ↦
      Complex.ofRealCLM.differentiableAt.comp x (differentiableAt_pi.mp hu i)
  have hsplit : div3DC G x = (realDiv3D (fun y ↦ complexFieldRe (G y)) x : ℂ) +
      Complex.I * (realDiv3D (fun y ↦ complexFieldIm (G y)) x : ℂ) := by
    have hdecomp : G = fun y ↦ realToComplexVec (complexFieldRe (G y)) +
        (Complex.I • fun z ↦ realToComplexVec (complexFieldIm (G z))) y :=
      funext fun y ↦ (realToComplexVec_re_add_I_smul_im _).symm
    conv_lhs => rw [hdecomp]
    rw [div3DC_add (mkC hdiff_re) ((mkC hdiff_im).const_smul Complex.I)]
    change div3DC (fun y ↦ realToComplexVec (complexFieldRe (G y))) x +
      div3DC (fun y ↦ Complex.I • realToComplexVec (complexFieldIm (G y))) x = _
    rw [div3DC_smul Complex.I (mkC hdiff_im), div3DC_realToComplexVec hdiff_re,
      div3DC_realToComplexVec hdiff_im]
  rw [div3DC_fourierMaxwellSolution_sub_initial μ ε hb hwa t x] at hsplit
  refine ⟨?_, ?_⟩
  · have him0 : realDiv3D (fun y ↦ complexFieldIm (G y)) x = 0 := by
      simpa using (congr_arg Complex.im hsplit).symm
    rw [show (fun y ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (fourierMaxwellSolution μ ε b a t y) -
        H₀ y) = fun y ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (G y) from funext fun y ↦ by
      rw [show H₀ y = (Real.sqrt μ)⁻¹ • complexFieldIm (fourierInitialField b a y) from by
        rw [hinit, complexFieldIm_maxwellComplexField μ ε, smul_smul, inv_mul_cancel₀ hsμ,
          one_smul], complexFieldIm_sub, smul_sub],
      realDiv3D_smul _ hdiff_im, him0, mul_zero]
  · have hre0 : realDiv3D (fun y ↦ complexFieldRe (G y)) x = 0 := by
      simpa using (congr_arg Complex.re hsplit).symm
    rw [show (fun y ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (fourierMaxwellSolution μ ε b a t y) -
        E₀ y) = fun y ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (G y) from funext fun y ↦ by
      rw [show E₀ y = (Real.sqrt ε)⁻¹ • complexFieldRe (fourierInitialField b a y) from by
        rw [hinit, complexFieldRe_maxwellComplexField μ ε, smul_smul, inv_mul_cancel₀ hsε,
          one_smul], complexFieldRe_sub, smul_sub],
      realDiv3D_smul _ hdiff_re, hre0, mul_zero]

/-- Finite trigonometric polynomial initial field supported on `S : Finset (Fin 3 → ℤ)`. -/
noncomputable def finiteFourierInitialField (S : Finset (Fin 3 → ℤ)) (b : Vec3R)
    (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) : Vec3C :=
  ∑ m ∈ S, modePlaneWave (latticeWaveVec b m) x • a m
lemma finiteFourierInitialField_def (S : Finset (Fin 3 → ℤ)) (b : Vec3R)
    (a : (Fin 3 → ℤ) → Vec3C) (x : Vec3R) :
    finiteFourierInitialField S b a x =
      ∑ m ∈ S, modePlaneWave (latticeWaveVec b m) x • a m := rfl

/-- Finite trigonometric polynomial closed-form Maxwell solution on `S : Finset (Fin 3 → ℤ)`. -/
noncomputable def finiteFourierMaxwellSolution (S : Finset (Fin 3 → ℤ)) (μ ε : ℝ) (b : Vec3R)
    (a : (Fin 3 → ℤ) → Vec3C) (t : ℝ) (x : Vec3R) : Vec3C :=
  ∑ m ∈ S, modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x
lemma finiteFourierMaxwellSolution_def (S : Finset (Fin 3 → ℤ)) (μ ε : ℝ) (b : Vec3R)
    (a : (Fin 3 → ℤ) → Vec3C) (t : ℝ) (x : Vec3R) :
    finiteFourierMaxwellSolution S μ ε b a t x =
      ∑ m ∈ S, modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t x := rfl

/-- Expansion of `finiteFourierMaxwellSolution` into $3 |S|$ explicit eigenmodes. -/
theorem finiteFourierMaxwellSolution_eq_sum_modes (S : Finset (Fin 3 → ℤ)) (μ ε : ℝ) (b : Vec3R)
    (a : (Fin 3 → ℤ) → Vec3C) (t : ℝ) (x : Vec3R) :
    finiteFourierMaxwellSolution S μ ε b a t x =
      ∑ m ∈ S, ∑ d : Fin 3, Complex.exp (-Complex.I * ((t : ℂ) *
        (curlEigVal (latticeWaveVec b m) d : ℂ) / (Real.sqrt (μ * ε) : ℂ))) •
          (modeCoeff (latticeWaveVec b m) (a m) d •
            (modePlaneWave (latticeWaveVec b m) x • curlEigVec (latticeWaveVec b m) d)) := by
  simp only [finiteFourierMaxwellSolution_def, modeGeneralEvolution_def]

/-- Finite trigonometric polynomial specialization of the Main Theorem with zero summability
hypotheses. -/
theorem finiteFourierMaxwellSolution_solves {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 < ε)
    (S : Finset (Fin 3 → ℤ)) (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) :
    IsComplexMaxwellSolution μ ε
      (finiteFourierMaxwellSolution S μ ε b a) (finiteFourierInitialField S b a) := by
  classical
  rw [isComplexMaxwellSolution_def]
  induction S using Finset.induction_on with
  | empty =>
    have hz : ∀ s, finiteFourierMaxwellSolution ∅ μ ε b a s = 0 := fun s ↦ funext fun y ↦ by
      simp [finiteFourierMaxwellSolution_def]
    have hzt : ∀ x, (fun s ↦ finiteFourierMaxwellSolution ∅ μ ε b a s x) = 0 := fun x ↦
      funext fun s ↦ by simp [finiteFourierMaxwellSolution_def]
    refine ⟨fun t _ ↦ hz t ▸ differentiableAt_const 0,
      fun _ x ↦ hzt x ▸ differentiableAt_const 0,
      fun t x ↦ by simp [timeDerivC_def, maxwellOpA_def, hz t, hzt x],
      fun _ ↦ by simp [finiteFourierMaxwellSolution_def, finiteFourierInitialField_def]⟩
  | insert m S' hm ih =>
    obtain ⟨ih_sp, ih_tm, ih_eq, _⟩ := ih
    have hmode := (isComplexMaxwellSolution_def _ _ _ _).mp
      (modeGeneralEvolution_solves hμ hε (latticeWaveVec b m) (a m))
    have hfun_t : ∀ x, (fun s ↦ finiteFourierMaxwellSolution (insert m S') μ ε b a s x) =
        fun s ↦ modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) s x +
          finiteFourierMaxwellSolution S' μ ε b a s x := fun x ↦ funext fun s ↦ by
      simp [finiteFourierMaxwellSolution_def, Finset.sum_insert hm]
    have hfun_x : ∀ t, finiteFourierMaxwellSolution (insert m S') μ ε b a t =
        fun y ↦ modeGeneralEvolution μ ε (latticeWaveVec b m) (a m) t y +
          finiteFourierMaxwellSolution S' μ ε b a t y := fun t ↦ funext fun y ↦ by
      simp [finiteFourierMaxwellSolution_def, Finset.sum_insert hm]
    refine ⟨fun t x ↦ hfun_x t ▸ (hmode.1 t x).add (ih_sp t x),
      fun t x ↦ hfun_t x ▸ (hmode.2.1 t x).add (ih_tm t x), fun t x ↦ ?_,
      fun _ ↦ by simp [finiteFourierMaxwellSolution_def, finiteFourierInitialField_def,
        Finset.sum_insert hm]⟩
    rw [timeDerivC_def, hfun_t x, deriv_fun_add (hmode.2.1 t x) (ih_tm t x),
      maxwellOpA_def, hfun_x t, curl3DC_add (hmode.1 t x) (ih_sp t x), smul_add, smul_add]
    exact congr_arg₂ (· + ·) (hmode.2.2.1 t x) (ih_eq t x)

/-- Non-vacuity witness for `fourierMaxwellSolution_solves` and
`fourierRealMaxwellSolution_solves` with positive parameters $\mu, \varepsilon, b_i > 0$ and
nonzero periodic initial data $(\mathbf{H}_0, \mathbf{E}_0)$. -/
theorem exists_fourierRealMaxwellSolution_nontrivial :
    ∃ (μ ε : ℝ) (b : Vec3R) (a : (Fin 3 → ℤ) → Vec3C) (H₀ E₀ : Vec3R → Vec3R),
      0 < μ ∧ 0 < ε ∧ (∀ i, 0 < b i) ∧
      (Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖) ∧
      H₀ ≠ 0 ∧ E₀ ≠ 0 ∧
      fourierInitialField b a = maxwellComplexField μ ε (fun _ ↦ H₀) (fun _ ↦ E₀) 0 ∧
      IsRealMaxwellSolution μ ε
        (fun t x ↦ (Real.sqrt μ)⁻¹ • complexFieldIm (fourierMaxwellSolution μ ε b a t x))
        (fun t x ↦ (Real.sqrt ε)⁻¹ • complexFieldRe (fourierMaxwellSolution μ ε b a t x))
        H₀ E₀ := by
  let b : Vec3R := ![1, 1, 1]; let m₀ : Fin 3 → ℤ := ![1, 0, 0]
  let v₀ : Vec3C := ![0, 1, Complex.I]; let a : (Fin 3 → ℤ) → Vec3C := Pi.single m₀ v₀
  let H₀ : Vec3R → Vec3R := fun x ↦ ![0, Real.sin (2 * Real.pi * x 0), Real.cos (2 * Real.pi * x 0)]
  let E₀ : Vec3R → Vec3R :=
    fun x ↦ ![0, Real.cos (2 * Real.pi * x 0), -Real.sin (2 * Real.pi * x 0)]
  have hb : ∀ i, 0 < b i := fun i ↦ by fin_cases i <;> norm_num [b]
  have hwa : Summable fun m ↦ euclidNormR (latticeWaveVec b m) * ‖a m‖ :=
    summable_of_ne_finset_zero (s := {m₀}) fun m hm ↦ by
      simp [a, Pi.single_eq_of_ne (Finset.notMem_singleton.mp hm)]
  have hH₀ : H₀ ≠ 0 := fun h ↦ by have h2 := congr_fun (congr_fun h 0) 2; simp [H₀] at h2
  have hE₀ : E₀ ≠ 0 := fun h ↦ by have h1 := congr_fun (congr_fun h 0) 1; simp [E₀] at h1
  have hinit : fourierInitialField b a = maxwellComplexField 1 1 (fun _ ↦ H₀) (fun _ ↦ E₀) 0 := by
    ext x i; rw [fourierInitialField_def, tsum_eq_single m₀]
    · have hdot : latticeWaveVec b m₀ ⬝ᵥ x = 2 * Real.pi * x 0 := by
        simp [latticeWaveVec, b, m₀, dotProduct, Fin.sum_univ_three]
      rw [modePlaneWave_apply, hdot, mul_comm Complex.I, Complex.exp_mul_I]
      fin_cases i <;>
        simp [a, v₀, maxwellComplexField, H₀, E₀, Complex.ofReal_cos, Complex.ofReal_sin] <;>
        ring_nf; rw [Complex.I_sq]; ring
    · intro m hm; simp [a, Pi.single_eq_of_ne hm]
  exact ⟨1, 1, b, a, H₀, E₀, one_pos, one_pos, hb, hwa, hH₀, hE₀, hinit,
    (fourierRealMaxwellSolution_solves one_pos one_pos hb hwa hinit).1⟩

end DifferenceAndDivergence

end Papers.arxiv_2602_19191
