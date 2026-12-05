module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Hernández, "Completeness of the
   Klein-Gordon oscillator eigenfunctions via Hermite and Laguerre polynomials",
   arXiv:2605.21791 (v1), https://arxiv.org/abs/2605.21791. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.HalfLineBasis
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2605_21791.Defs
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.Parseval

/-!
# Three-Dimensional Radial Klein--Gordon Oscillator Eigenfunctions and Half-Line Completeness

Formalizes the radial part of Section 3 (`\label{sec:3D}`) of `arXiv:2605.21791v1` inside
`namespace Papers.«arxiv-2605.21791»` (plain `public section`, standard Lean axioms):

* **Regularity & ODEs**: `continuous_kgoRadialEigenfun`, `continuousOn_kgoRadialEigenfun`,
  `tendsto_kgoRadialEigenfun_zero`, `tendsto_kgoRadialEigenfun_atTop`, `genLaguerre_kummer_ode`
  (`\eqref{eq:kummer}`), `kgoRadial_kummer_reduction`, `quantization_3D`
  (`\eqref{eq:quantization-3D}`), `radial_kgo_ode` (`\eqref{eq:radial-eq}`).
* **Unitary transport & `L²((0, ∞))` basis**: `quasiMeasurePreserving_mul_sq_Ioi`,
  `quasiMeasurePreserving_sqrt_div_Ioi`, `integral_comp_quad_Ioi`, `radialQuadL2Equiv`,
  `kgoRadialEigenfunLp`, `integral_Ioi_kgoRadialEigenfun_mul` (`\eqref{eq:radial-orthonorm}`),
  `orthonormal_kgoRadialEigenfunLp`, `kgoRadialHilbertBasis`,
  `hasSum_kgoRadialEigenfunLp_expansion`, `tsum_inner_mul_inner_kgoRadialEigenfunLp`.
* **Closure & delta Jacobian**: `laguerreFun_mul_laguerreFun_eq`, `laguerre_closure_Ioi`
  (`\eqref{eq:laguerre-closure}`), `radial_sum_partial`, `quadPushforwardTestFun`,
  `ofFun_quadPushforwardTestFun`, `delta_quad_scaling` (`\eqref{eq:delta-identity-3D}`),
  `delta_radial_jacobian_cancel`, `radial_closure_Ioi` (`\eqref{eq:radial-closure}`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set
open scoped Distributions ENNReal InnerProductSpace Nat Real Topology

namespace Papers.arxiv_2605_21791

/-! ### 1. Regularity, Boundary Conditions, Kummer ODE, and Radial KGO Equation -/

/-- Global continuity of the 3D radial eigenfunction `kgoRadialEigenfun m ω n_r ℓ` on `ℝ`. -/
theorem continuous_kgoRadialEigenfun (m ω : ℝ) (n_r ℓ : ℕ) :
    Continuous (kgoRadialEigenfun m ω n_r ℓ) := by
  rw [show kgoRadialEigenfun m ω n_r ℓ = fun r : ℝ ↦
      Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
          Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
        r ^ (ℓ + 1) * Real.exp (-(lambda m ω) ^ 2 * r ^ 2 / 2) *
        (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2) from
    funext (kgoRadialEigenfun_def m ω n_r ℓ)]
  fun_prop

/-- Continuity of `kgoRadialEigenfun m ω n_r ℓ` on `[0, ∞)`. -/
theorem continuousOn_kgoRadialEigenfun (m ω : ℝ) (n_r ℓ : ℕ) :
    ContinuousOn (kgoRadialEigenfun m ω n_r ℓ) (Ici 0) :=
  (continuous_kgoRadialEigenfun m ω n_r ℓ).continuousOn

/-- Right-hand boundary limit `R_{n_r, ℓ}(r) → 0` as `r → 0⁺`. -/
theorem tendsto_kgoRadialEigenfun_zero (m ω : ℝ) (n_r ℓ : ℕ) :
    Tendsto (kgoRadialEigenfun m ω n_r ℓ) (𝓝[>] 0) (𝓝 0) := by
  simpa [kgoRadialEigenfun_zero] using
    ((continuous_kgoRadialEigenfun m ω n_r ℓ).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Asymptotic boundary decay `R_{n_r, ℓ}(r) → 0` as `r → +∞` for `0 < m` and `0 < ω`. -/
theorem tendsto_kgoRadialEigenfun_atTop {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) :
    Tendsto (kgoRadialEigenfun m ω n_r ℓ) atTop (𝓝 0) := by
  set lam : ℝ := lambda m ω
  have hlam : 0 < lam := lambda_pos hm hω
  set C := Real.sqrt (2 * lam ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2))
  set P := genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r
  have heq : kgoRadialEigenfun m ω n_r ℓ =ᶠ[atTop] fun r : ℝ ↦
      ∑ j ∈ Finset.range (n_r + 1), (C * P.coeff j * lam ^ (2 * j)) *
        ((r ^ 2) ^ (((ℓ + 1 : ℝ) / 2) + j) * Real.exp (-(lam ^ 2 / 2) * r ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hdeg : P.natDegree < n_r + 1 :=
      (natDegree_genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).le.trans_lt (Nat.lt_succ_self n_r)
    rw [kgoRadialEigenfun_def, eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hhalf : (r ^ 2) ^ ((ℓ + 1 : ℝ) / 2) = r ^ (ℓ + 1) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast r (ℓ + 1)]
      congr 1; push_cast; ring
    rw [Real.rpow_add (sq_pos_of_pos hr), hhalf, Real.rpow_natCast, ← pow_mul, mul_comm 2 j,
      mul_pow, ← pow_mul, show -(lam ^ 2 / 2) * r ^ 2 = -(lam ^ 2 * r ^ 2 / 2) by ring]
    dsimp [C, lam, P]; ring
  refine Tendsto.congr' heq.symm ?_
  simpa using tendsto_finsetSum (Finset.range (n_r + 1)) fun j _ ↦
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((ℓ + 1 : ℝ) / 2) + j)
      (lam ^ 2 / 2) (by positivity)).comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul
      (C * P.coeff j * lam ^ (2 * j))

/-- **Kummer confluent hypergeometric equation** (`\eqref{eq:kummer}`) satisfied by the
generalized Laguerre polynomial `u(ρ) = L_{n_r}^{(ℓ + 1/2)}(ρ)`:
`ρ u''(ρ) + (ℓ + 3/2 - ρ) u'(ρ) + n_r u(ρ) = 0`. -/
theorem genLaguerre_kummer_ode (n_r ℓ : ℕ) (ρ : ℝ) :
    ρ * deriv (deriv (fun t ↦ (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval t)) ρ +
      ((ℓ : ℝ) + 3 / 2 - ρ) *
        deriv (fun t ↦ (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval t) ρ +
      (n_r : ℝ) * (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval ρ = 0 := by
  set P := genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r
  have hd1 : deriv (fun t : ℝ ↦ P.eval t) = fun t : ℝ ↦ P.derivative.eval t :=
    funext fun _ ↦ Polynomial.deriv P
  rw [show deriv (deriv fun t : ℝ ↦ P.eval t) ρ = P.derivative.derivative.eval ρ by
    rw [hd1]; exact Polynomial.deriv P.derivative, hd1]
  have hgen := congrArg (eval ρ) (genLaguerre_ode ℝ ((ℓ : ℝ) + 1 / 2) n_r)
  simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_zero] at hgen
  linear_combination hgen

/-- **Reduction of the radial operator to Kummer's operator**: for
`R(t) = C t^{ℓ+1} e^{-λ² t²/2} u(λ² t²)` with `u` twice differentiable at `ρ = λ² r²`,
`[-d²/dr² + ℓ(ℓ+1)/r² + m² ω² r²] R(r)` reduces directly to Kummer's operator on `u`. -/
theorem kgoRadial_kummer_reduction {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (ℓ : ℕ) (C : ℝ)
    {u : ℝ → ℝ} (hu : ∀ y : ℝ, DifferentiableAt ℝ u y) {r : ℝ} (hr : 0 < r)
    (hu' : DifferentiableAt ℝ (deriv u) (lambda m ω ^ 2 * r ^ 2)) :
    -deriv (deriv (fun t ↦
        C * t ^ (ℓ + 1) * Real.exp (-(lambda m ω ^ 2) * t ^ 2 / 2) *
          u (lambda m ω ^ 2 * t ^ 2))) r +
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + m ^ 2 * ω ^ 2 * r ^ 2) *
        (C * r ^ (ℓ + 1) * Real.exp (-(lambda m ω ^ 2) * r ^ 2 / 2) *
          u (lambda m ω ^ 2 * r ^ 2))) =
      C * r ^ (ℓ + 1) * Real.exp (-(lambda m ω ^ 2) * r ^ 2 / 2) *
        (m * ω * (2 * (ℓ : ℝ) + 3) * u (lambda m ω ^ 2 * r ^ 2) -
          4 * m * ω * (lambda m ω ^ 2 * r ^ 2 * deriv (deriv u) (lambda m ω ^ 2 * r ^ 2) +
            ((ℓ : ℝ) + 3 / 2 - lambda m ω ^ 2 * r ^ 2) *
              deriv u (lambda m ω ^ 2 * r ^ 2))) := by
  set a : ℝ := lambda m ω ^ 2
  set R : ℝ → ℝ := fun t ↦ C * t ^ (ℓ + 1) * Real.exp (-a * t ^ 2 / 2) * u (a * t ^ 2)
  have ha : a = m * ω := sq_lambda hm.le hω.le
  have harg : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ a * x ^ 2) (2 * a * t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_mul a).congr_deriv (by simp; ring)
  have hexp : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x ^ 2 / 2))
      (Real.exp (-a * t ^ 2 / 2) * (-a * t)) t := fun t ↦
    ((((hasDerivAt_pow 2 t).const_mul (-a)).div_const 2).congr_deriv (by simp; ring)).exp
  have hu_comp : ∀ t : ℝ,
      HasDerivAt (fun x ↦ u (a * x ^ 2)) (deriv u (a * t ^ 2) * (2 * a * t)) t :=
    fun t ↦ (hu (a * t ^ 2)).hasDerivAt.comp t (harg t)
  have htpow : ∀ t : ℝ, t ^ (ℓ + 1) * t = t ^ ℓ * t ^ 2 := fun t ↦ by rw [pow_succ, pow_two]; ring
  let Q : ℝ → ℝ := fun t ↦
    ((ℓ : ℝ) + 1 - a * t ^ 2) * u (a * t ^ 2) + 2 * a * t ^ 2 * deriv u (a * t ^ 2)
  have hR_deriv : deriv R = fun t : ℝ ↦ C * t ^ ℓ * Real.exp (-a * t ^ 2 / 2) * Q t := by
    ext t
    have hpe : HasDerivAt (fun x : ℝ ↦ C * x ^ (ℓ + 1) * Real.exp (-a * x ^ 2 / 2))
        (C * t ^ ℓ * Real.exp (-a * t ^ 2 / 2) * ((ℓ : ℝ) + 1 - a * t ^ 2)) t := by
      refine (((hasDerivAt_pow (ℓ + 1) t).const_mul C).mul (hexp t)).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      linear_combination -C * a * Real.exp (-a * t ^ 2 / 2) * htpow t
    refine ((hpe.mul (hu_comp t)).congr_deriv ?_).deriv
    dsimp [Q]
    linear_combination 2 * a * C * Real.exp (-a * t ^ 2 / 2) * deriv u (a * t ^ 2) * htpow t
  have hpre : HasDerivAt (fun t : ℝ ↦ C * t ^ ℓ * Real.exp (-a * t ^ 2 / 2))
      (C * ((ℓ : ℝ) * r ^ (ℓ - 1) * Real.exp (-a * r ^ 2 / 2) +
        r ^ ℓ * (Real.exp (-a * r ^ 2 / 2) * (-a * r)))) r :=
    (((hasDerivAt_pow ℓ r).const_mul C).mul (hexp r)).congr_deriv (by ring)
  have hQ : HasDerivAt Q ((-2 * a * r) * u (a * r ^ 2) + 2 * a * r * ((ℓ : ℝ) + 3 - a * r ^ 2) *
      deriv u (a * r ^ 2) + 4 * a ^ 2 * r ^ 3 * deriv (deriv u) (a * r ^ 2)) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (ℓ : ℝ) + 1 - a * t ^ 2) (-2 * a * r) r :=
      ((hasDerivAt_const r ((ℓ : ℝ) + 1)).sub (harg r)).congr_deriv (by ring)
    have h2at2 : HasDerivAt (fun t : ℝ ↦ 2 * a * t ^ 2) (4 * a * r) r :=
      ((hasDerivAt_pow 2 r).const_mul (2 * a)).congr_deriv (by simp; ring)
    refine ((hlin.mul (hu_comp r)).add
      (h2at2.mul (hu'.hasDerivAt.comp r (harg r)))).congr_deriv ?_
    dsimp only [Function.comp_apply]; ring
  have hR2 := hpre.mul hQ
  rw [show (fun t : ℝ ↦ C * t ^ ℓ * Real.exp (-a * t ^ 2 / 2)) * Q = deriv R from hR_deriv.symm]
    at hR2
  rw [hR2.deriv]
  have hrℓ : r ^ ℓ = r ^ (ℓ + 1) * r⁻¹ := by rw [pow_succ]; field_simp [hr.ne']
  have hrℓ_pred : (ℓ : ℝ) * r ^ (ℓ - 1) = (ℓ : ℝ) * r ^ (ℓ + 1) * r⁻¹ ^ 2 := by
    cases ℓ with | zero => simp | succ k => rw [Nat.add_sub_cancel]; field_simp [hr.ne']; ring
  dsimp only [Q]; rw [ha, hrℓ_pred, hrℓ]; field_simp [hr.ne']; ring

/-- **3D quantization condition** (`\eqref{eq:quantization-3D}`):
`(E_N² - m² + 3 m ω) / (2 m ω) = 2 n_r + ℓ + 3/2` for `N = 2 n_r + ℓ`. -/
theorem quantization_3D {m ω : ℝ} (hm : m ≠ 0) (hω : ω ≠ 0) (n_r ℓ : ℕ) :
    (energySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2 + 3 * m * ω) / (2 * m * ω) =
      2 * (n_r : ℝ) + (ℓ : ℝ) + 3 / 2 := by
  rw [energySq3D_def, principalQuantumNumber_def]; push_cast; field_simp [hm, hω]; ring

/-- Polynomial form of the 3D quantization condition for all `m, ω : ℝ`. -/
theorem energySq3D_sub_sq_add_three_mul (m ω : ℝ) (n_r ℓ : ℕ) :
    energySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2 + 3 * m * ω =
      2 * m * ω * (2 * (n_r : ℝ) + (ℓ : ℝ) + 3 / 2) := by
  rw [energySq3D_def, principalQuantumNumber_def]; push_cast; ring

/-- **Radial Klein--Gordon oscillator differential equation** (`\eqref{eq:radial-eq}`):
for `0 < m`, `0 < ω`, and `0 < r`,
`[-d²/dr² + ℓ(ℓ+1)/r² + m² ω² r²] R_{n_r, ℓ}(r) = (E_N² - m² + 3 m ω) R_{n_r, ℓ}(r)`. -/
theorem radial_kgo_ode {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) {r : ℝ} (hr : 0 < r) :
    -deriv (deriv (kgoRadialEigenfun m ω n_r ℓ)) r +
        (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 + m ^ 2 * ω ^ 2 * r ^ 2) *
          kgoRadialEigenfun m ω n_r ℓ r) =
      (energySq3D m ω (principalQuantumNumber n_r ℓ) - m ^ 2 + 3 * m * ω) *
        kgoRadialEigenfun m ω n_r ℓ r := by
  set C := Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2))
  set P := genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r
  have hu' : DifferentiableAt ℝ (deriv fun y : ℝ ↦ P.eval y) (lambda m ω ^ 2 * r ^ 2) := by
    rw [show deriv (fun y : ℝ ↦ P.eval y) = fun y : ℝ ↦ P.derivative.eval y from
      funext fun _ ↦ Polynomial.deriv P]
    exact P.derivative.differentiableAt
  rw [funext (kgoRadialEigenfun_def m ω n_r ℓ),
    kgoRadial_kummer_reduction hm hω ℓ C (fun _ ↦ P.differentiableAt) hr hu']
  linear_combination (4 * m * ω * (C * r ^ (ℓ + 1) *
      Real.exp (-(lambda m ω ^ 2) * r ^ 2 / 2))) *
      (-genLaguerre_kummer_ode n_r ℓ (lambda m ω ^ 2 * r ^ 2)) -
    (C * r ^ (ℓ + 1) * Real.exp (-(lambda m ω ^ 2) * r ^ 2 / 2) *
      P.eval (lambda m ω ^ 2 * r ^ 2)) * energySq3D_sub_sq_add_three_mul m ω n_r ℓ

/-! ### 2. Quadratic Half-Line Change of Variables and Unitary Equivalence -/

private lemma sqrt_mul_sq_div {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r) :
    Real.sqrt (c * r ^ 2 / c) = r := by rw [mul_div_cancel_left₀ _ hc.ne', Real.sqrt_sq hr]

private lemma mul_sq_sqrt_div {c ρ : ℝ} (hc : 0 < c) (hρ : 0 ≤ ρ) :
    c * (Real.sqrt (ρ / c)) ^ 2 = ρ := by
  rw [Real.sq_sqrt (div_nonneg hρ hc.le)]; field_simp [hc.ne']

private lemma mul_sq_image_Ioi {c : ℝ} (hc : 0 < c) :
    (fun r : ℝ ↦ c * r ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, hr, h⟩ ↦ h ▸ mul_pos hc (sq_pos_of_pos hr),
    fun hy ↦ ⟨Real.sqrt (y / c), Real.sqrt_pos.mpr (div_pos hy hc), mul_sq_sqrt_div hc hy.le⟩⟩

private lemma mul_sq_injOn_Ioi {c : ℝ} (hc : 0 < c) :
    InjOn (fun r : ℝ ↦ c * r ^ 2) (Ioi (0 : ℝ)) := fun _ hr₁ _ hr₂ h ↦ by
  have := mul_left_cancel₀ hc.ne' h; nlinarith [mem_Ioi.mp hr₁, mem_Ioi.mp hr₂]

private lemma mul_sq_hasDerivWithinAt_Ioi (c : ℝ) : ∀ r ∈ Ioi (0 : ℝ),
    HasDerivWithinAt (fun x : ℝ ↦ c * x ^ 2) (2 * c * r) (Ioi (0 : ℝ)) r := fun r _ ↦
  (((hasDerivAt_pow 2 r).const_mul c).congr_deriv (by simp; ring)).hasDerivWithinAt

private lemma lintegral_Ioi_eq_lintegral_mul_sq {c : ℝ} (hc : 0 < c) (h : ℝ → ℝ≥0∞) :
    ∫⁻ ρ in Ioi (0 : ℝ), h ρ =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * c * r) * h (c * r ^ 2) := by
  have hlint := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (mul_sq_hasDerivWithinAt_Ioi c) (mul_sq_injOn_Ioi hc) h
  rw [mul_sq_image_Ioi hc] at hlint
  exact hlint.trans (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
    rw [abs_of_nonneg (by have := mem_Ioi.mp hr; positivity)])

private lemma lintegral_indicator_Ioi_eq_zero {s : Set ℝ} (hs : MeasurableSet s)
    (hs0 : (volume.restrict (Ioi (0 : ℝ))) s = 0) :
    ∫⁻ y in Ioi (0 : ℝ), (s ∩ Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) y = 0 := by
  rw [lintegral_indicator (hs.inter measurableSet_Ioi), setLIntegral_one,
    Measure.restrict_apply (hs.inter measurableSet_Ioi),
    inter_eq_left.mpr inter_subset_right, ← Measure.restrict_apply hs, hs0]

/-- Forward quadratic scaling `r ↦ c * r ^ 2` (`0 < c`) preserves null sets on `(0, ∞)`. -/
theorem quasiMeasurePreserving_mul_sq_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun r : ℝ ↦ c * r ^ 2)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
  let f : ℝ → ℝ := fun r ↦ c * r ^ 2
  have hmeas : Measurable f := measurable_const.mul (measurable_id.pow_const 2)
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs)]
  let s' : Set ℝ := s ∩ Ioi (0 : ℝ)
  have hs'm : MeasurableSet s' := hs.inter measurableSet_Ioi
  have hlint := (lintegral_Ioi_eq_lintegral_mul_sq hc (s'.indicator fun _ ↦ (1 : ℝ≥0∞))).symm
  rw [lintegral_indicator_Ioi_eq_zero hs hs0] at hlint
  have hae := (lintegral_eq_zero_iff' ((measurable_const.mul measurable_id).ennreal_ofReal.mul
    ((measurable_one.indicator hs'm).comp hmeas)).aemeasurable).mp hlint
  have hae_pre : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), r ∉ f ⁻¹' s' := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with r hr h0 hm
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (2 * c * r) :=
      ENNReal.ofReal_pos.mpr (mul_pos (mul_pos two_pos hc) (mem_Ioi.mp hr))
    simp only [Pi.zero_apply, Pi.mul_apply, Function.comp_apply, mem_preimage] at h0 hm
    simp [indicator_of_mem hm, hpos.ne'] at h0
  refine measure_mono_null (t := (f ⁻¹' s') ∩ Ioi (0 : ℝ))
    (fun r ⟨hrs, hr0⟩ ↦ ⟨⟨hrs, mul_pos hc (sq_pos_of_pos (mem_Ioi.mp hr0))⟩, hr0⟩) ?_
  rw [← Measure.restrict_apply (hmeas hs'm)]
  simpa [Set.preimage, not_not] using ae_iff.mp hae_pre

/-- Inverse quadratic scaling `ρ ↦ √(ρ / c)` (`0 < c`) preserves null sets on `(0, ∞)`. -/
theorem quasiMeasurePreserving_sqrt_div_Ioi {c : ℝ} (hc : 0 < c) :
    QuasiMeasurePreserving (fun ρ : ℝ ↦ Real.sqrt (ρ / c))
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi (0 : ℝ))) := by
  classical
  let ψ : ℝ → ℝ := fun ρ ↦ Real.sqrt (ρ / c)
  have hmeas : Measurable ψ := (measurable_id.div_const c).sqrt
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hmeas hs, Measure.restrict_apply (hmeas hs)]
  let s' : Set ℝ := s ∩ Ioi (0 : ℝ)
  have hs'm : MeasurableSet s' := hs.inter measurableSet_Ioi
  have hae_s' : s'.indicator (fun _ ↦ (1 : ℝ≥0∞)) =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0 :=
    (lintegral_eq_zero_iff (measurable_one.indicator hs'm)).mp
      (lintegral_indicator_Ioi_eq_zero hs hs0)
  have hpre0 : volume ((ψ ⁻¹' s') ∩ Ioi (0 : ℝ)) = 0 := by
    rw [← Measure.restrict_apply (hmeas hs'm), ← setLIntegral_one,
      ← lintegral_indicator (hmeas hs'm), lintegral_Ioi_eq_lintegral_mul_sq hc]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_s'] with r hr h0
    have hψf : ψ (c * r ^ 2) = r := sqrt_mul_sq_div hc (mem_Ioi.mp hr).le
    change ENNReal.ofReal (2 * c * r) *
      (ψ ⁻¹' s').indicator (fun _ ↦ (1 : ℝ≥0∞)) (c * r ^ 2) = 0
    simp only [indicator_apply, mem_preimage, hψf, Pi.zero_apply] at h0 ⊢
    rw [h0, mul_zero]
  refine measure_mono_null (t := (ψ ⁻¹' s') ∩ Ioi (0 : ℝ))
    (fun ρ ⟨hρs, hρ0⟩ ↦ ⟨⟨hρs, Real.sqrt_pos.mpr (div_pos (mem_Ioi.mp hρ0) hc)⟩, hρ0⟩) hpre0

/-- **Quadratic half-line change of variables** for Bochner integrals on `(0, ∞)`:
`∫ r in Ioi 0, (2 * c * r) • g (c * r ^ 2) = ∫ ρ in Ioi 0, g ρ` for `0 < c`. -/
theorem integral_comp_quad_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} (hc : 0 < c) (g : ℝ → F) :
    ∫ r in Ioi (0 : ℝ), (2 * c * r) • g (c * r ^ 2) = ∫ ρ in Ioi (0 : ℝ), g ρ := by
  have h1 : ∫ r in Ioi (0 : ℝ), (2 * c * r) • g (c * r ^ 2) =
      c • ∫ r in Ioi (0 : ℝ), (2 * r ^ (2 - 1 : ℝ)) • g (c * r ^ (2 : ℝ)) := by
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    rw [← Real.rpow_natCast r 2, show (2 - 1 : ℝ) = 1 by norm_num, Real.rpow_one, smul_smul]
    congr 1; ring
  rw [h1, integral_comp_rpow_Ioi_of_pos (g := fun y : ℝ ↦ g (c * y)) zero_lt_two,
    integral_comp_mul_left_Ioi g 0 hc, mul_zero, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

private lemma eLpNorm_radialQuadForward_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) {g : ℝ → E}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ)))) :
    eLpNorm (fun r ↦ Real.sqrt (2 * c * r) • g (c * r ^ 2)) 2 (volume.restrict (Ioi (0 : ℝ))) =
      eLpNorm g 2 (volume.restrict (Ioi (0 : ℝ))) := by
  have hmeas_fwd : AEStronglyMeasurable (fun r ↦ Real.sqrt (2 * c * r) • g (c * r ^ 2))
      (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuous_const.mul continuous_id).sqrt.aestronglyMeasurable).smul
      (hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_mul_sq_Ioi hc))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hmeas_fwd,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg]
  refine congrArg (· ^ _) ?_
  have hlint := lintegral_Ioi_eq_lintegral_mul_sq hc (fun ρ ↦ ‖g ρ‖ₑ ^ (2 : ℝ))
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two] at hlint ⊢
  rw [hlint]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have h2cr : 0 ≤ 2 * c * r := by have := mem_Ioi.mp hr; positivity
  simp only [eNorm_smul, mul_pow, Real.eNorm_of_nonneg (Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt h2cr]

private lemma memLp_radialQuadForward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (g : Lp E 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun r ↦ Real.sqrt (2 * c * r) • (g : ℝ → E) (c * r ^ 2)) 2
      (volume.restrict (Ioi (0 : ℝ))) := by
  rw [memLp_iff, eLpNorm_radialQuadForward_eq hc (Lp.aestronglyMeasurable g)]
  exact Lp.eLpNorm_lt_top g

private lemma memLp_radialQuadBackward {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (h : Lp E 2 (volume.restrict (Ioi (0 : ℝ)))) :
    MemLp (fun ρ ↦ (Real.sqrt (2 * c * Real.sqrt (ρ / c)))⁻¹ • (h : ℝ → E) (Real.sqrt (ρ / c)))
      2 (volume.restrict (Ioi (0 : ℝ))) := by
  let g : ℝ → E := fun ρ ↦
    (Real.sqrt (2 * c * Real.sqrt (ρ / c)))⁻¹ • (h : ℝ → E) (Real.sqrt (ρ / c))
  have hmeas_back : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    (((measurable_const.mul (measurable_id.div_const c).sqrt).sqrt).inv.aestronglyMeasurable).smul
      ((Lp.aestronglyMeasurable h).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sqrt_div_Ioi hc))
  have hpull : (fun r ↦ Real.sqrt (2 * c * r) • g (c * r ^ 2))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))] (h : ℝ → E) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have h2cr : 0 < Real.sqrt (2 * c * r) :=
      Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hc) (mem_Ioi.mp hr))
    simp only [g, sqrt_mul_sq_div hc (mem_Ioi.mp hr).le, smul_smul, mul_inv_cancel₀ h2cr.ne',
      one_smul]
  rw [memLp_iff, ← eLpNorm_radialQuadForward_eq hc hmeas_back, eLpNorm_congr_ae hpull]
  exact Lp.eLpNorm_lt_top h

/-- **Unitary quadratic half-line equivalence** on `L²((0, ∞))` for `0 < c`:
`g(ρ) ↦ √(2 c r) g(c r²)` with inverse `h(r) ↦ (√(2 c √(ρ / c)))⁻¹ h(√(ρ / c))`. -/
def radialQuadL2Equiv (𝕜 : Type*) [RCLike 𝕜] {c : ℝ} (hc : 0 < c) :
    Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) ≃ₗᵢ[𝕜]
      Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) where
  toFun g := (memLp_radialQuadForward hc g).toLp _
  invFun h := (memLp_radialQuadBackward hc h).toLp _
  map_add' g₁ g₂ := by
    rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(Lp.coeFn_add g₁ g₂).comp_tendsto
      (quasiMeasurePreserving_mul_sq_Ioi hc).tendsto_ae] with r hr
    dsimp only [Function.comp_apply, Pi.add_apply] at hr ⊢; rw [hr, smul_add]
  map_smul' a g := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
    filter_upwards [(Lp.coeFn_smul a g).comp_tendsto
      (quasiMeasurePreserving_mul_sq_Ioi hc).tendsto_ae] with r hr
    dsimp only [Function.comp_apply, Pi.smul_apply] at hr ⊢; rw [hr, smul_comm]
  left_inv g := by
    refine Lp.ext ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      MemLp.coeFn_toLp (memLp_radialQuadBackward hc ((memLp_radialQuadForward hc g).toLp _)),
      (MemLp.coeFn_toLp (memLp_radialQuadForward hc g)).comp_tendsto
        (quasiMeasurePreserving_sqrt_div_Ioi hc).tendsto_ae] with ρ hρ h1ρ h2ρ
    have h2c : 0 < Real.sqrt (2 * c * Real.sqrt (ρ / c)) :=
      Real.sqrt_pos.mpr (by have := mem_Ioi.mp hρ; positivity)
    dsimp only [Function.comp_apply] at h2ρ
    rw [h1ρ, h2ρ, mul_sq_sqrt_div hc (mem_Ioi.mp hρ).le, smul_smul, inv_mul_cancel₀ h2c.ne',
      one_smul]
  right_inv h := by
    refine Lp.ext ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      MemLp.coeFn_toLp (memLp_radialQuadForward hc ((memLp_radialQuadBackward hc h).toLp _)),
      (MemLp.coeFn_toLp (memLp_radialQuadBackward hc h)).comp_tendsto
        (quasiMeasurePreserving_mul_sq_Ioi hc).tendsto_ae] with r hr h1r h2r
    have h2c : 0 < Real.sqrt (2 * c * r) :=
      Real.sqrt_pos.mpr (by have := mem_Ioi.mp hr; positivity)
    dsimp only [Function.comp_apply] at h2r
    rw [h1r, h2r, sqrt_mul_sq_div hc (mem_Ioi.mp hr).le, smul_smul, mul_inv_cancel₀ h2c.ne',
      one_smul]
  norm_map' g := (Lp.norm_toLp _ (memLp_radialQuadForward hc g)).trans <| by
    rw [Lp.norm_def, eLpNorm_radialQuadForward_eq hc (Lp.aestronglyMeasurable g)]

/-- Almost-everywhere action of `radialQuadL2Equiv` on `(0, ∞)`. -/
theorem coeFn_radialQuadL2Equiv (𝕜 : Type*) [RCLike 𝕜] {c : ℝ} (hc : 0 < c)
    (g : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⇑(radialQuadL2Equiv 𝕜 hc g) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r ↦ Real.sqrt (2 * c * r) • (g : ℝ → 𝕜) (c * r ^ 2) :=
  MemLp.coeFn_toLp (memLp_radialQuadForward hc g)

/-- Almost-everywhere action of `(radialQuadL2Equiv 𝕜 hc).symm` on `(0, ∞)`. -/
theorem coeFn_radialQuadL2Equiv_symm (𝕜 : Type*) [RCLike 𝕜] {c : ℝ} (hc : 0 < c)
    (h : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ⇑((radialQuadL2Equiv 𝕜 hc).symm h) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun ρ ↦ (Real.sqrt (2 * c * Real.sqrt (ρ / c)))⁻¹ • (h : ℝ → 𝕜) (Real.sqrt (ρ / c)) :=
  MemLp.coeFn_toLp (memLp_radialQuadBackward hc h)

/-! ### 3. Radial `L²((0, ∞))` Basis, Orthonormality, and Parseval Identities -/

private lemma inner_eq_integral_Ioi_of_ae {𝕜 : Type*} [RCLike 𝕜]
    {u v : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))} {f g : ℝ → 𝕜}
    (hu : (u : ℝ → 𝕜) =ᵐ[volume.restrict (Ioi (0 : ℝ))] f)
    (hv : (v : ℝ → 𝕜) =ᵐ[volume.restrict (Ioi (0 : ℝ))] g) :
    inner 𝕜 u v = ∫ r in Ioi (0 : ℝ), star (f r) * g r := by
  rw [L2.inner_def]
  exact integral_congr_ae (hu.mp (hv.mono fun r hr₂ hr₁ ↦ by
    simp only [hr₁, hr₂, RCLike.inner_apply, RCLike.star_def]; ring))

private lemma ae_coeFn_radialQuadL2Equiv_laguerreFunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (n_r ℓ : ℕ) :
    ⇑(radialQuadL2Equiv 𝕜 (sq_pos_of_pos (lambda_pos hm hω))
        (Real.laguerreFunLp 𝕜 (by linarith : -1 < (ℓ : ℝ) + 1 / 2) n_r))
      =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r ↦ algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r) := by
  have hc : 0 < lambda m ω ^ 2 := sq_pos_of_pos (lambda_pos hm hω)
  have hα : -1 < (ℓ : ℝ) + 1 / 2 := by linarith
  filter_upwards [coeFn_radialQuadL2Equiv 𝕜 hc (Real.laguerreFunLp 𝕜 hα n_r),
    ae_restrict_mem measurableSet_Ioi, (Real.coeFn_laguerreFunLp 𝕜 hα n_r).comp_tendsto
      (quasiMeasurePreserving_mul_sq_Ioi hc).tendsto_ae] with r hr hpos hval
  dsimp only [Function.comp_apply] at hval
  rw [hr, hval, kgoRadialEigenfun_eq_sqrt_mul_laguerreFun hm hω n_r ℓ (mem_Ioi.mp hpos),
    Algebra.smul_def, map_mul]

/-- Every radial eigenfunction `r ↦ algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r)` belongs to
`L²((0, ∞))` for `0 < m` and `0 < ω`. -/
theorem memLp_kgoRadialEigenfun_Ioi (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (n_r ℓ : ℕ) :
    MemLp (fun r ↦ algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r)) 2
      (volume.restrict (Ioi (0 : ℝ))) :=
  (Lp.memLp _).ae_eq (ae_coeFn_radialQuadL2Equiv_laguerreFunLp 𝕜 hm hω n_r ℓ)

/-- The radial Klein--Gordon oscillator eigenfunction `R_{n_r, ℓ}` as an element of
`Lp 𝕜 2 (volume.restrict (Ioi 0))`. -/
def kgoRadialEigenfunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ n_r : ℕ) : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ))) :=
  (memLp_kgoRadialEigenfun_Ioi 𝕜 hm hω n_r ℓ).toLp _

/-- Definitional unfolding of `kgoRadialEigenfunLp`. -/
theorem kgoRadialEigenfunLp_def (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ n_r : ℕ) :
    kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r = (memLp_kgoRadialEigenfun_Ioi 𝕜 hm hω n_r ℓ).toLp _ := by
  unfold kgoRadialEigenfunLp; rfl

/-- Almost-everywhere representative of `kgoRadialEigenfunLp` on `(0, ∞)`. -/
theorem coeFn_kgoRadialEigenfunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ n_r : ℕ) :
    ⇑(kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r ↦ algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r) :=
  (memLp_kgoRadialEigenfun_Ioi 𝕜 hm hω n_r ℓ).coeFn_toLp

/-- Exact transport relation: `kgoRadialEigenfunLp` is the image of `Real.laguerreFunLp` under
`radialQuadL2Equiv`. -/
theorem kgoRadialEigenfunLp_eq_radialQuadL2Equiv (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ℓ n_r : ℕ) :
    kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r =
      radialQuadL2Equiv 𝕜 (sq_pos_of_pos (lambda_pos hm hω))
        (Real.laguerreFunLp 𝕜 (by linarith : -1 < (ℓ : ℝ) + 1 / 2) n_r) :=
  Lp.ext ((coeFn_kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r).trans
    (ae_coeFn_radialQuadL2Equiv_laguerreFunLp 𝕜 hm hω n_r ℓ).symm)

/-- Exact `L²((0, ∞))` inner product of radial eigenfunctions. -/
theorem inner_kgoRadialEigenfunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ n_r n_r' : ℕ) :
    inner 𝕜 (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r') =
      if n_r = n_r' then 1 else 0 := by
  rw [kgoRadialEigenfunLp_eq_radialQuadL2Equiv 𝕜 hm hω ℓ n_r,
    kgoRadialEigenfunLp_eq_radialQuadL2Equiv 𝕜 hm hω ℓ n_r',
    LinearIsometryEquiv.inner_map_map, Real.inner_laguerreFunLp]

/-- **Radial orthonormality integral** (`\eqref{eq:radial-orthonorm}`):
`∫ r in Ioi 0, R_{n_r, ℓ}(r) * R_{n_r', ℓ}(r) = if n_r = n_r' then 1 else 0`. -/
theorem integral_Ioi_kgoRadialEigenfun_mul {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ n_r n_r' : ℕ) :
    ∫ r in Ioi (0 : ℝ), kgoRadialEigenfun m ω n_r ℓ r * kgoRadialEigenfun m ω n_r' ℓ r =
      if n_r = n_r' then 1 else 0 := by
  have h := inner_kgoRadialEigenfunLp ℝ hm hω ℓ n_r n_r'
  rw [inner_eq_integral_Ioi_of_ae (coeFn_kgoRadialEigenfunLp ℝ hm hω ℓ n_r)
    (coeFn_kgoRadialEigenfunLp ℝ hm hω ℓ n_r')] at h
  simpa using h

/-- Orthonormality of `{R_{n_r, ℓ}}_{n_r ∈ ℕ}` in `Lp 𝕜 2 (volume.restrict (Ioi 0))`. -/
theorem orthonormal_kgoRadialEigenfunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (ℓ : ℕ) :
    Orthonormal 𝕜 (kgoRadialEigenfunLp 𝕜 hm hω ℓ) :=
  orthonormal_iff_ite.mpr (inner_kgoRadialEigenfunLp 𝕜 hm hω ℓ)

/-- **Complete orthonormal radial Hilbert basis** `{R_{n_r, ℓ}}_{n_r ∈ ℕ}` of `L²((0, ∞))`,
obtained by transporting `Real.laguerreFunHilbertBasis` through `radialQuadL2Equiv`. -/
def kgoRadialHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ : ℕ) : HilbertBasis ℕ 𝕜 (Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :=
  (Real.laguerreFunHilbertBasis 𝕜 (by linarith : -1 < (ℓ : ℝ) + 1 / 2)).mapₗᵢ
    (radialQuadL2Equiv 𝕜 (sq_pos_of_pos (lambda_pos hm hω)))

/-- Definitional unfolding of `kgoRadialHilbertBasis`. -/
theorem kgoRadialHilbertBasis_def (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω)
    (ℓ : ℕ) :
    kgoRadialHilbertBasis 𝕜 hm hω ℓ =
      (Real.laguerreFunHilbertBasis 𝕜 (by linarith : -1 < (ℓ : ℝ) + 1 / 2)).mapₗᵢ
        (radialQuadL2Equiv 𝕜 (sq_pos_of_pos (lambda_pos hm hω))) := by
  unfold kgoRadialHilbertBasis; rfl

/-- The `n_r`-th vector of `kgoRadialHilbertBasis` is `kgoRadialEigenfunLp`. -/
@[simp]
theorem kgoRadialHilbertBasis_apply (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (ℓ n_r : ℕ) :
    kgoRadialHilbertBasis 𝕜 hm hω ℓ n_r = kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r := by
  rw [kgoRadialHilbertBasis_def, HilbertBasis.mapₗᵢ_apply, Real.laguerreFunHilbertBasis_apply,
    kgoRadialEigenfunLp_eq_radialQuadL2Equiv]

/-- Almost-everywhere representative of `kgoRadialHilbertBasis` on `(0, ∞)`. -/
theorem coeFn_kgoRadialHilbertBasis (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (ℓ n_r : ℕ) :
    ⇑(kgoRadialHilbertBasis 𝕜 hm hω ℓ n_r) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun r ↦ algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r) := by
  rw [kgoRadialHilbertBasis_apply]; exact coeFn_kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r

/-- Representation coordinates in `kgoRadialHilbertBasis`. -/
@[simp]
theorem kgoRadialHilbertBasis_repr_apply (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (ℓ : ℕ) (f : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) (n_r : ℕ) :
    (kgoRadialHilbertBasis 𝕜 hm hω ℓ).repr f n_r =
      inner 𝕜 (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) f := by
  simpa using (kgoRadialHilbertBasis 𝕜 hm hω ℓ).repr_apply_apply f n_r

/-- **Radial `L²((0, ∞))` expansion**: every radial `L²` function equals its unconditionally
convergent eigenfunction series. -/
theorem hasSum_kgoRadialEigenfunLp_expansion (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m)
    (hω : 0 < ω) (ℓ : ℕ) (f : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    HasSum (fun n_r : ℕ ↦ inner 𝕜 (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) f •
        kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) f := by
  simpa using (kgoRadialHilbertBasis 𝕜 hm hω ℓ).hasSum_repr f

/-- **Polarized radial Parseval identity** on `L²((0, ∞))`. -/
theorem tsum_inner_mul_inner_kgoRadialEigenfunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ℓ : ℕ) (f g : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∑' n_r : ℕ, inner 𝕜 f (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) *
        inner 𝕜 (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) g = inner 𝕜 f g := by
  simpa using (kgoRadialHilbertBasis 𝕜 hm hω ℓ).tsum_inner_mul_inner f g

/-- **Norm-squared radial Parseval identity** on `L²((0, ∞))`. -/
theorem tsum_norm_sq_inner_kgoRadialEigenfunLp (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ}
    (hm : 0 < m) (hω : 0 < ω) (ℓ : ℕ) (f : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∑' n_r : ℕ, ‖inner 𝕜 (kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r) f‖ ^ 2 = ‖f‖ ^ 2 := by
  simpa using (kgoRadialHilbertBasis 𝕜 hm hω ℓ).tsum_norm_sq_inner f

/-! ### 4. Laguerre Closure, Half-Line Delta Jacobian, and Radial Closure -/

private lemma inner_toLp_right_eq_integral_Ioi {𝕜 : Type*} [RCLike 𝕜] {g : ℝ → 𝕜}
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ))))
    {u : Lp 𝕜 2 (volume.restrict (Ioi (0 : ℝ)))} {ψ : ℝ → ℝ}
    (hu : (u : ℝ → 𝕜) =ᵐ[volume.restrict (Ioi (0 : ℝ))] fun r ↦ algebraMap ℝ 𝕜 (ψ r)) :
    inner 𝕜 u (hg.toLp g) = ∫ r in Ioi (0 : ℝ), algebraMap ℝ 𝕜 (ψ r) * g r := by
  rw [inner_eq_integral_Ioi_of_ae hu hg.coeFn_toLp]; simp [RCLike.star_def]

/-- Algebraic expansion of the Laguerre product `φ_n^{(α)}(ρ) φ_n^{(α)}(ρ')` matching the
kernel in `\eqref{eq:laguerre-closure}`. -/
theorem laguerreFun_mul_laguerreFun_eq {α : ℝ} (hα : -1 < α) (n : ℕ) {ρ ρ' : ℝ}
    (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') :
    Real.laguerreFun α n ρ * Real.laguerreFun α n ρ' =
      ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1)) *
        Real.exp (-(ρ + ρ') / 2) * (ρ * ρ') ^ (α / 2) *
        (genLaguerre ℝ α n).eval ρ * (genLaguerre ℝ α n).eval ρ' := by
  have hΓ : 0 ≤ Real.Gamma ((n : ℝ) + α + 1) :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).le
  set s := Real.sqrt ((n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1))
  have hsq : s ^ 2 = (n ! : ℝ) / Real.Gamma ((n : ℝ) + α + 1) := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-ρ / 2) * Real.exp (-ρ' / 2) = Real.exp (-(ρ + ρ') / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [Real.laguerreFun_def, Polynomial.unitLaguerrePoly_def, eval_mul, eval_C]
  rw [Real.mul_rpow hρ hρ', ← hexp]
  linear_combination ((genLaguerre ℝ α n).eval ρ * (genLaguerre ℝ α n).eval ρ' *
    ρ ^ (α / 2) * ρ' ^ (α / 2) * Real.exp (-ρ / 2) * Real.exp (-ρ' / 2)) * hsq

/-- **Half-line generalized Laguerre closure relation** (`\eqref{eq:laguerre-closure}`) tested
against arbitrary `f, g ∈ L²((0, ∞))` for any `-1 < α`:
`∑' n, (∫ ρ in Ioi 0, star (f ρ) * φ_n^{(α)}(ρ)) * (∫ ρ' in Ioi 0, φ_n^{(α)}(ρ') * g ρ')
  = ∫ ρ in Ioi 0, star (f ρ) * g ρ`. -/
theorem laguerre_closure_Ioi (𝕜 : Type*) [RCLike 𝕜] {α : ℝ} (hα : -1 < α) {f g : ℝ → 𝕜}
    (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∑' n : ℕ, (∫ ρ in Ioi (0 : ℝ), star (f ρ) * algebraMap ℝ 𝕜 (Real.laguerreFun α n ρ)) *
        (∫ ρ' in Ioi (0 : ℝ), algebraMap ℝ 𝕜 (Real.laguerreFun α n ρ') * g ρ') =
      ∫ ρ in Ioi (0 : ℝ), star (f ρ) * g ρ := by
  have hpars := Real.tsum_inner_mul_inner_laguerreFunLp 𝕜 hα (hf.toLp f) (hg.toLp g)
  rwa [inner_eq_integral_Ioi_of_ae hf.coeFn_toLp hg.coeFn_toLp,
    tsum_congr fun n ↦ by
      rw [inner_eq_integral_Ioi_of_ae hf.coeFn_toLp (Real.coeFn_laguerreFunLp 𝕜 hα n),
        inner_toLp_right_eq_integral_Ioi hg (Real.coeFn_laguerreFunLp 𝕜 hα n)]] at hpars

/-- Finite partial-sum factorization `\eqref{eq:radial-sum}` linking
`R_{n_r, ℓ}(r) R_{n_r, ℓ}(r')` to the Laguerre product at `ρ = λ² r²`, `ρ' = λ² r'²`. -/
theorem radial_sum_partial (m ω : ℝ) (N ℓ : ℕ) (r r' : ℝ) :
    ∑ n_r ∈ Finset.range N,
        kgoRadialEigenfun m ω n_r ℓ r * kgoRadialEigenfun m ω n_r ℓ r' =
      2 * lambda m ω ^ (2 * ℓ + 3) * (r * r') ^ (ℓ + 1) *
        Real.exp (-(lambda m ω) ^ 2 * (r ^ 2 + r' ^ 2) / 2) *
        ∑ n_r ∈ Finset.range N,
          ((n_r ! : ℝ) / Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2)) *
            (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2) *
            (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r' ^ 2) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n_r _ ↦ ?_
  have hlam : 0 ≤ lambda m ω := lambda_def m ω ▸ Real.sqrt_nonneg _
  have hΓ : 0 ≤ Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2) :=
    (Real.Gamma_pos_of_pos (by positivity)).le
  set s := Real.sqrt (2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2))
  have hsq : s ^ 2 = 2 * lambda m ω ^ (2 * ℓ + 3) * (n_r ! : ℝ) /
      Real.Gamma ((n_r : ℝ) + (ℓ : ℝ) + 3 / 2) := Real.sq_sqrt (by positivity)
  have hexp : Real.exp (-(lambda m ω) ^ 2 * r ^ 2 / 2) *
        Real.exp (-(lambda m ω) ^ 2 * r' ^ 2 / 2) =
      Real.exp (-(lambda m ω) ^ 2 * (r ^ 2 + r' ^ 2) / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [kgoRadialEigenfun_def, kgoRadialEigenfun_def, mul_pow, ← hexp]
  linear_combination ((genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r ^ 2) *
    (genLaguerre ℝ ((ℓ : ℝ) + 1 / 2) n_r).eval (lambda m ω ^ 2 * r' ^ 2) *
    r ^ (ℓ + 1) * r' ^ (ℓ + 1) * Real.exp (-(lambda m ω) ^ 2 * r ^ 2 / 2) *
    Real.exp (-(lambda m ω) ^ 2 * r' ^ 2 / 2)) * hsq

private lemma exists_pos_lower_bound_tsupport (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r ∈ tsupport (η : ℝ → ℝ), r₀ ≤ r := by
  by_cases hne : (tsupport (η : ℝ → ℝ)).Nonempty
  · obtain ⟨r₀, hm, hmin⟩ := η.hasCompactSupport.exists_isMinOn hne continuous_id.continuousOn
    exact ⟨r₀, mem_Ioi.mp (η.tsupport_subset hm), fun _ hr ↦ hmin hr⟩
  · exact ⟨1, zero_lt_one, fun r hr ↦ absurd ⟨r, hr⟩ hne⟩

private def quadPushforwardFun (c : ℝ) (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (ρ : ℝ) : ℝ :=
  (2 * c * Real.sqrt (ρ / c))⁻¹ * η (Real.sqrt (ρ / c))

private lemma contDiff_quadPushforwardFun {c : ℝ} (hc : 0 < c)
    (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (quadPushforwardFun c η) := by
  obtain ⟨r₀, hr₀, hmin⟩ := exists_pos_lower_bound_tsupport η
  rw [contDiff_iff_contDiffAt]
  intro ρ
  by_cases hlow : ρ < c * r₀ ^ 2
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hlow] with x hx
    have hlt : Real.sqrt (x / c) < r₀ := by
      by_cases hx0 : x ≤ 0
      · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hx0 hc.le)]; exact hr₀
      · rw [← Real.sqrt_sq hr₀.le]
        exact Real.sqrt_lt_sqrt (div_pos (lt_of_not_ge hx0) hc).le
          ((div_lt_iff₀ hc).mpr (by rw [mul_comm]; exact hx))
    rw [quadPushforwardFun, image_eq_zero_of_notMem_tsupport (fun hm ↦
      not_le_of_gt hlt (hmin _ hm)), mul_zero]
  · have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) (not_lt.mp hlow)
    have hrpow : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x / c) ^ (1 / 2 : ℝ)) ρ :=
      (contDiffAt_id.div_const c).rpow_const_of_ne (div_pos hρ0 hc).ne'
    have hden : 2 * c * (ρ / c) ^ (1 / 2 : ℝ) ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero hc.ne') (Real.rpow_pos_of_pos (div_pos hρ0 hc) _).ne'
    refine ((((contDiffAt_const (c := 2 * c)).mul hrpow).inv hden).mul
      ((η.contDiff.contDiffAt).comp ρ hrpow)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hρ0] with x _; dsimp [quadPushforwardFun]; rw [Real.sqrt_eq_rpow]

private lemma tsupport_quadPushforwardFun_subset {c : ℝ} (hc : 0 < c)
    (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    tsupport (quadPushforwardFun c η) ⊆ (fun r ↦ c * r ^ 2) '' tsupport (η : ℝ → ℝ) := by
  refine closure_minimal (fun ρ hρ ↦ ?_)
    (η.hasCompactSupport.image (continuous_const.mul (continuous_pow 2))).isClosed
  rw [Function.mem_support] at hρ
  have hsqrt_ne : Real.sqrt (ρ / c) ≠ 0 := fun h0 ↦ by simp [quadPushforwardFun, h0] at hρ
  have hρ_pos : 0 < ρ := not_le.mp fun hle ↦
    hsqrt_ne (Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hle hc.le))
  have hη_ne : η (Real.sqrt (ρ / c)) ≠ 0 := fun h0 ↦ by simp [quadPushforwardFun, h0] at hρ
  exact ⟨Real.sqrt (ρ / c), subset_closure (Function.mem_support.mpr hη_ne),
    mul_sq_sqrt_div hc hρ_pos.le⟩

/-- **Quadratic Jacobian pushforward** on test functions `𝓓((0, ∞), ℝ)`:
`(quadPushforwardTestFun hc η)(ρ) = (2 c √(ρ / c))⁻¹ η(√(ρ / c))`. -/
def quadPushforwardTestFun {c : ℝ} (hc : 0 < c) :
    𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) →ₗ[ℝ] 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ) where
  toFun η :=
    { toFun := quadPushforwardFun c η
      contDiff' := contDiff_quadPushforwardFun hc η
      hasCompactSupport' :=
        (η.hasCompactSupport.image (continuous_const.mul (continuous_pow 2))).of_isClosed_subset
          isClosed_closure (tsupport_quadPushforwardFun_subset hc η)
      tsupport_subset' := (tsupport_quadPushforwardFun_subset hc η).trans fun _ ⟨r, hr, h⟩ ↦
        h ▸ mul_pos hc (sq_pos_of_pos (mem_Ioi.mp (η.tsupport_subset hr))) }
  map_add' η₁ η₂ := by
    ext ρ; change quadPushforwardFun c (η₁ + η₂) ρ =
      quadPushforwardFun c η₁ ρ + quadPushforwardFun c η₂ ρ
    simp only [quadPushforwardFun, FunLike.coe_add, Pi.add_apply]; ring
  map_smul' a η := by
    ext ρ; change quadPushforwardFun c (a • η) ρ = a • quadPushforwardFun c η ρ
    simp only [quadPushforwardFun, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise evaluation of `quadPushforwardTestFun`. -/
@[simp]
theorem quadPushforwardTestFun_apply {c : ℝ} (hc : 0 < c)
    (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) (ρ : ℝ) :
    quadPushforwardTestFun hc η ρ = (2 * c * Real.sqrt (ρ / c))⁻¹ * η (Real.sqrt (ρ / c)) := by
  unfold quadPushforwardTestFun; rfl

/-- Pullback consistency of `quadPushforwardTestFun` on regular distributions
`Distribution.ofFun`: pairing `f` against `quadPushforwardTestFun hc η` equals pairing
`r ↦ f (c * r ^ 2)` against `η`. -/
theorem ofFun_quadPushforwardTestFun {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : LocallyIntegrableOn f (Ioi (0 : ℝ)) volume)
    (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    Distribution.ofFun ⟨Ioi (0 : ℝ), isOpen_Ioi⟩ f volume ⊤ (quadPushforwardTestFun hc η) =
      ∫ r in Ioi (0 : ℝ), η r * f (c * r ^ 2) := by
  rw [Distribution.ofFun_apply hf,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero (s := Ioi (0 : ℝ))
      (Eventually.of_forall fun _ hρ ↦ by
        simp [(quadPushforwardTestFun hc η).zero_on_compl hρ])]
  simp_rw [smul_eq_mul]
  rw [← integral_comp_quad_Ioi hc (fun ρ ↦ (quadPushforwardTestFun hc η) ρ * f ρ)]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  simp only [smul_eq_mul, quadPushforwardTestFun_apply, sqrt_mul_sq_div hc hr0.le]
  field_simp [(by positivity : 2 * c * r ≠ 0), hr0.ne']

/-- **Dirac delta Jacobian identity** (`\eqref{eq:delta-identity-3D}`):
for `0 < c` and `0 < r'`, `δ(c r² - c r'²) = δ(r - r') / (2 c r')` in `𝓓'((0, ∞), ℝ)`. -/
theorem delta_quad_scaling {c : ℝ} (hc : 0 < c) {r' : ℝ} (hr' : 0 < r')
    (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    Distribution.delta (c * r' ^ 2) (quadPushforwardTestFun hc η) =
      ((2 * c * r')⁻¹ • Distribution.delta r') η := by
  simp only [Distribution.delta_apply, quadPushforwardTestFun_apply,
    sqrt_mul_sq_div hc hr'.le, smul_apply, smul_eq_mul]

/-- Specialization of `delta_quad_scaling` at `c = λ²` (`\eqref{eq:delta-identity-3D}`). -/
theorem delta_quad_lambda_scaling {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) {r' : ℝ} (hr' : 0 < r')
    (η : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ)) :
    Distribution.delta (lambda m ω ^ 2 * r' ^ 2)
        (quadPushforwardTestFun (sq_pos_of_pos (lambda_pos hm hω)) η) =
      ((2 * lambda m ω ^ 2 * r')⁻¹ • Distribution.delta r') η :=
  delta_quad_scaling (sq_pos_of_pos (lambda_pos hm hω)) hr' η

/-- **Support cancellation step** (`\eqref{eq:radial-almost}`): multiplying by `2 λ² √(r r')`
against `(2 λ² r')⁻¹ δ(r - r')` cancels to `δ(r - r')`. -/
theorem delta_radial_jacobian_cancel {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) {r' : ℝ} (hr' : 0 < r')
    (η ψ : 𝓓(⟨Ioi (0 : ℝ), isOpen_Ioi⟩, ℝ))
    (hψ : ∀ r ∈ Ioi (0 : ℝ), ψ r = 2 * lambda m ω ^ 2 * Real.sqrt (r * r') * η r) :
    Distribution.delta (lambda m ω ^ 2 * r' ^ 2)
        (quadPushforwardTestFun (sq_pos_of_pos (lambda_pos hm hω)) ψ) =
      Distribution.delta r' η := by
  rw [delta_quad_lambda_scaling hm hω hr' ψ]
  simp only [smul_apply, Distribution.delta_apply, smul_eq_mul]
  rw [hψ r' hr', Real.sqrt_mul_self hr'.le]
  field_simp [(lambda_pos hm hω).ne', hr'.ne']

/-- **Radial closure relation** (`\eqref{eq:radial-closure}`) on `L²((0, ∞))`:
`∑' n_r, (∫ r in Ioi 0, star (f r) * R_{n_r, ℓ}(r)) * (∫ r' in Ioi 0, R_{n_r, ℓ}(r') * g r')
  = ∫ r in Ioi 0, star (f r) * g r`. -/
theorem radial_closure_Ioi (𝕜 : Type*) [RCLike 𝕜] {m ω : ℝ} (hm : 0 < m) (hω : 0 < ω) (ℓ : ℕ)
    {f g : ℝ → 𝕜} (hf : MemLp f 2 (volume.restrict (Ioi (0 : ℝ))))
    (hg : MemLp g 2 (volume.restrict (Ioi (0 : ℝ)))) :
    ∑' n_r : ℕ, (∫ r in Ioi (0 : ℝ), star (f r) *
          algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r)) *
        (∫ r' in Ioi (0 : ℝ), algebraMap ℝ 𝕜 (kgoRadialEigenfun m ω n_r ℓ r') * g r') =
      ∫ r in Ioi (0 : ℝ), star (f r) * g r := by
  have hpars := tsum_inner_mul_inner_kgoRadialEigenfunLp 𝕜 hm hω ℓ (hf.toLp f) (hg.toLp g)
  rwa [inner_eq_integral_Ioi_of_ae hf.coeFn_toLp hg.coeFn_toLp, tsum_congr fun n_r ↦ by
    rw [inner_eq_integral_Ioi_of_ae hf.coeFn_toLp (coeFn_kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r),
      inner_toLp_right_eq_integral_Ioi hg (coeFn_kgoRadialEigenfunLp 𝕜 hm hω ℓ n_r)]] at hpars

end Papers.arxiv_2605_21791
