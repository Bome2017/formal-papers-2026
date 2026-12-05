module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Duraisamy, "Fully Discrete Active
   Flux Method based on Transported Acoustic Increments for the Compressible Euler Equations",
   arXiv:2605.12915, https://arxiv.org/abs/2605.12915. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2605_12915.EulerInfra

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Nonlinear 2D Compressible Euler Benchmarks: Vortex, Acoustic Pulse, Shear, and Kelvin–Helmholtz

Formalization of Section 5 (`main.tex` L1397–1785) of Duraisamy (`arXiv:2605.12915v1`):

1. **Isentropic vortex exact nonlinear 2D Euler solution** (Sec. 5.1, L1403–1427):
   `isentropicVortexTemp`, `isentropicVortexPrim`, and `isentropicVortexPeriodicPrim` — strict
   physicality (general and at $\gamma = 7 / 5, \beta = 5$), zero mathematical entropy, Galilean
   invariance, $(10, 10)$-periodicity and temporal return at $\Delta t = 10$, and exact nonlinear
   2D Euler conservation laws $\partial_t \bm U + \partial_x \bm F + \partial_y \bm G = 0$.
2. **Radial Gaussian acoustic pulse** (Sec. 5.2, L1507–1576): `gaussianPulsePrim`, physicality,
   $O(2)$-radial invariance, zero velocity/footpoint displacement, and initial RB / transported
   point-update coincidence.
3. **Low-Mach shear layer and compressible Kelvin–Helmholtz instability** (Sec. 5.3–5.4,
   L1598–1718): `lowMachShearProfile`, `lowMachShearProfileDeriv`, `lowMachShearPrim`,
   `primVorticity2D`, `kelvinHelmholtzProfile`, and `kelvinHelmholtzPrim` — profile bounds, even
   symmetries, physicality, periodicity, global $C^1$ regularity, and zero mean vorticity.

## Main declarations

* `Papers.arxiv_2605_12915.isentropicVortexTemp`,
  `Papers.arxiv_2605_12915.isentropicVortexPrim`,
  `Papers.arxiv_2605_12915.isentropicVortexPeriodicPrim`,
  `Papers.arxiv_2605_12915.isPhysicalPrim2D_isentropicVortexPrim`,
  `Papers.arxiv_2605_12915.mathEntropy2D_isentropicVortexPrim`,
  `Papers.arxiv_2605_12915.isentropicVortexPeriodicPrim_return_ten`,
  `Papers.arxiv_2605_12915.hasDerivAt_isentropicVortex_nonlinearEuler2D`,
  `Papers.arxiv_2605_12915.hasDerivAt_isentropicVortex_benchmark_nonlinearEuler2D`
* `Papers.arxiv_2605_12915.gaussianPulsePrim`,
  `Papers.arxiv_2605_12915.isPhysicalPrim2D_gaussianPulsePrim`,
  `Papers.arxiv_2605_12915.gaussianPulsePrim_radial_invariant`,
  `Papers.arxiv_2605_12915.rbPointUpdate_eq_transported_on_gaussianPulse`
* `Papers.arxiv_2605_12915.lowMachShearProfile`,
  `Papers.arxiv_2605_12915.lowMachShearProfileDeriv`,
  `Papers.arxiv_2605_12915.lowMachShearPrim`,
  `Papers.arxiv_2605_12915.hasDerivAt_lowMachShearProfile`,
  `Papers.arxiv_2605_12915.primVorticity2D`,
  `Papers.arxiv_2605_12915.integral_primVorticity2D_lowMachShearPrim_eq_zero`
* `Papers.arxiv_2605_12915.kelvinHelmholtzProfile`,
  `Papers.arxiv_2605_12915.kelvinHelmholtzPrim`,
  `Papers.arxiv_2605_12915.isPhysicalPrim2D_kelvinHelmholtzPrim`,
  `Papers.arxiv_2605_12915.kelvinHelmholtzPrim_periodic`

## Source correspondence

* `main.tex` (`arXiv:2605.12915v1`):
  - Section 5.1 (L1403–1427): isentropic vortex exact nonlinear Euler benchmark
  - Section 5.2 (L1507–1576): radial Gaussian acoustic pulse
  - Section 5.3 (L1598–1648): low-Mach-number shear layer and vorticity integral
  - Section 5.4 (L1703–1724): compressible Kelvin–Helmholtz benchmark

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_12915

open NumericalAnalysis

/-! ### 1. Isentropic Vortex: Exact Smooth Solution of Nonlinear 2D Compressible Euler -/

section IsentropicVortex

/-- Temperature-like variable of the convecting 2D isentropic vortex (Sec. 5.1, L1417–1419):
$T(x, y, t) = 1 - \frac{(\gamma - 1)\beta^2}{8\gamma \pi^2}
\exp\!\bigl(1 - ((x - (x_0 + u_\infty t))^2 + (y - (y_0 + v_\infty t))^2)\bigr)$. -/
def isentropicVortexTemp (γ x₀ y₀ uInf vInf β x y t : ℝ) : ℝ :=
  1 - (γ - 1) * β ^ 2 / (8 * γ * Real.pi ^ 2) *
    Real.exp (1 - ((x - (x₀ + uInf * t)) ^ 2 + (y - (y₀ + vInf * t)) ^ 2))

/-- Definitional equation for `isentropicVortexTemp`. -/
theorem isentropicVortexTemp_def (γ x₀ y₀ uInf vInf β x y t : ℝ) :
    isentropicVortexTemp γ x₀ y₀ uInf vInf β x y t =
      1 - (γ - 1) * β ^ 2 / (8 * γ * Real.pi ^ 2) *
        Real.exp (1 - ((x - (x₀ + uInf * t)) ^ 2 + (y - (y₀ + vInf * t)) ^ 2)) := by rfl

/-- Primitive state $\bm W(x, y, t) = (\rho, u, v, p)^T$ of the 2D isentropic vortex convected by
background velocity $(u_\infty, v_\infty)$ from initial center $(x_0, y_0)$ with circulation
strength $\beta$ (Sec. 5.1, L1408–1425): $\rho = T^{1/(\gamma - 1)}$,
$u = u_\infty - \frac{\beta}{2\pi}\exp(\frac{1 - r^2}{2})(y - y_c(t))$,
$v = v_\infty + \frac{\beta}{2\pi}\exp(\frac{1 - r^2}{2})(x - x_c(t))$, $p = \rho^\gamma$. -/
def isentropicVortexPrim (γ x₀ y₀ uInf vInf β x y t : ℝ) : Fin 4 → ℝ :=
  let xtilde := x - (x₀ + uInf * t)
  let ytilde := y - (y₀ + vInf * t)
  let rSq := xtilde ^ 2 + ytilde ^ 2
  let ρ := isentropicVortexTemp γ x₀ y₀ uInf vInf β x y t ^ (1 / (γ - 1))
  ![ρ, uInf - (β / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2) * ytilde,
    vInf + (β / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2) * xtilde, ρ ^ γ]

/-- Definitional equation for `isentropicVortexPrim`. -/
theorem isentropicVortexPrim_def (γ x₀ y₀ uInf vInf β x y t : ℝ) :
    isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t =
      let xtilde := x - (x₀ + uInf * t)
      let ytilde := y - (y₀ + vInf * t)
      let rSq := xtilde ^ 2 + ytilde ^ 2
      let ρ := isentropicVortexTemp γ x₀ y₀ uInf vInf β x y t ^ (1 / (γ - 1))
      ![ρ, uInf - (β / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2) * ytilde,
        vInf + (β / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2) * xtilde, ρ ^ γ] := by rfl

/-- Strict positivity of `isentropicVortexTemp` everywhere on $\mathbb{R}^3$ whenever `1 < γ` and
`(γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2` (non-cavitation at the core $r = 0$). -/
theorem isentropicVortexTemp_pos {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (x₀ y₀ uInf vInf x y t : ℝ) :
    0 < isentropicVortexTemp γ x₀ y₀ uInf vInf β x y t := by
  rw [isentropicVortexTemp_def]
  have hden : 0 < 8 * γ * Real.pi ^ 2 := by positivity
  have hexp : Real.exp (1 - ((x - (x₀ + uInf * t)) ^ 2 + (y - (y₀ + vInf * t)) ^ 2)) ≤
      Real.exp 1 := Real.exp_le_exp.mpr
    (by linarith [add_nonneg (sq_nonneg (x - (x₀ + uInf * t))) (sq_nonneg (y - (y₀ + vInf * t)))])
  have hcoef : 0 ≤ (γ - 1) * β ^ 2 / (8 * γ * Real.pi ^ 2) :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg β)) hden.le
  have hle : (γ - 1) * β ^ 2 / (8 * γ * Real.pi ^ 2) *
      Real.exp (1 - ((x - (x₀ + uInf * t)) ^ 2 + (y - (y₀ + vInf * t)) ^ 2)) ≤
      (γ - 1) * β ^ 2 * Real.exp 1 / (8 * γ * Real.pi ^ 2) :=
    (mul_le_mul_of_nonneg_left hexp hcoef).trans_eq (by ring)
  linarith [(div_lt_one hden).mpr hβ]

/-- **Strict physical admissibility (`IsPhysicalPrim2D`) of `isentropicVortexPrim`** everywhere on
$\mathbb{R}^3$ whenever `1 < γ` and `(γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2`. -/
theorem isPhysicalPrim2D_isentropicVortexPrim {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (x₀ y₀ uInf vInf x y t : ℝ) :
    IsPhysicalPrim2D γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) := by
  have hρ : 0 < isentropicVortexTemp γ x₀ y₀ uInf vInf β x y t ^ (1 / (γ - 1)) :=
    Real.rpow_pos_of_pos (isentropicVortexTemp_pos hγ hβ x₀ y₀ uInf vInf x y t) _
  rw [isPhysicalPrim2D_iff, isentropicVortexPrim_def]
  exact ⟨hγ, hρ, Real.rpow_pos_of_pos hρ γ⟩

/-- The paper's benchmark vortex parameters $\gamma = 7 / 5$ and $\beta = 5$ satisfy the core
non-cavitation inequality $(\gamma - 1)\beta^2 e < 8\gamma \pi^2$. -/
theorem isentropicVortex_benchmark_noncavitation :
    ((7 / 5 : ℝ) - 1) * (5 : ℝ) ^ 2 * Real.exp 1 < 8 * (7 / 5 : ℝ) * Real.pi ^ 2 := by
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpi : 3 < Real.pi := Real.pi_gt_three
  nlinarith

/-- **Benchmark physicality**: at $\gamma = 7 / 5$ and $\beta = 5$ (Sec. 5.1, L1405–1406),
`isentropicVortexPrim` is strictly physical (`0 < ρ`, `0 < p`) everywhere on $\mathbb{R}^3$. -/
theorem isentropicVortexPrim_benchmark_physical (x₀ y₀ uInf vInf x y t : ℝ) :
    IsPhysicalPrim2D (7 / 5) (isentropicVortexPrim (7 / 5) x₀ y₀ uInf vInf 5 x y t) :=
  isPhysicalPrim2D_isentropicVortexPrim (by norm_num)
    isentropicVortex_benchmark_noncavitation x₀ y₀ uInf vInf x y t

/-- **Identically zero mathematical entropy** of `isentropicVortexPrim` everywhere on
$\mathbb{R}^3$ (Sec. 5.1). -/
theorem mathEntropy2D_isentropicVortexPrim {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (x₀ y₀ uInf vInf x y t : ℝ) :
    mathEntropy2D γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) = 0 :=
  mathEntropy2D_isentropic_eq_zero
    ((isPhysicalPrim2D_iff _ _).mp
      (isPhysicalPrim2D_isentropicVortexPrim hγ hβ x₀ y₀ uInf vInf x y t)).2.1 rfl

/-- **Galilean shift covariance**: translating $(x, y, t) \mapsto (x + u_\infty \tau,
y + v_\infty \tau, t + \tau)$ leaves `isentropicVortexPrim` invariant. -/
theorem isentropicVortexPrim_galilean (γ x₀ y₀ uInf vInf β x y t τ : ℝ) :
    isentropicVortexPrim γ x₀ y₀ uInf vInf β (x + uInf * τ) (y + vInf * τ) (t + τ) =
      isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t := by
  simp only [isentropicVortexPrim_def, isentropicVortexTemp_def,
    show x + uInf * τ - (x₀ + uInf * (t + τ)) = x - (x₀ + uInf * t) by ring,
    show y + vInf * τ - (y₀ + vInf * (t + τ)) = y - (y₀ + vInf * t) by ring]

/-- $(10, 10)$-periodic box extension of the convecting isentropic vortex on
$[0, 10] \times [-5, 5]$ (Sec. 5.1, L1404–1427), wrapping $(x - x_c(t), y - y_c(t))$ into
$[-5, 5)^2$ via `Int.fract`. -/
def isentropicVortexPeriodicPrim (γ x₀ y₀ uInf vInf β x y t : ℝ) : Fin 4 → ℝ :=
  isentropicVortexPrim γ 0 0 uInf vInf β
    (10 * Int.fract ((x - (x₀ + uInf * t) + 5) / 10) - 5)
    (10 * Int.fract ((y - (y₀ + vInf * t) + 5) / 10) - 5) 0

/-- Definitional equation for `isentropicVortexPeriodicPrim`. -/
theorem isentropicVortexPeriodicPrim_def (γ x₀ y₀ uInf vInf β x y t : ℝ) :
    isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β x y t =
      isentropicVortexPrim γ 0 0 uInf vInf β
        (10 * Int.fract ((x - (x₀ + uInf * t) + 5) / 10) - 5)
        (10 * Int.fract ((y - (y₀ + vInf * t) + 5) / 10) - 5) 0 := by rfl

/-- On the fundamental co-moving box $x - x_c(t) \in [-5, 5)$, $y - y_c(t) \in [-5, 5)$,
`isentropicVortexPeriodicPrim` agrees identically with `isentropicVortexPrim`. -/
theorem isentropicVortexPeriodicPrim_eq_on_fundamentalBox (γ x₀ y₀ uInf vInf β x y t : ℝ)
    (hx : -5 ≤ x - (x₀ + uInf * t) ∧ x - (x₀ + uInf * t) < 5)
    (hy : -5 ≤ y - (y₀ + vInf * t) ∧ y - (y₀ + vInf * t) < 5) :
    isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β x y t =
      isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t := by
  rw [isentropicVortexPeriodicPrim_def,
    Int.fract_eq_self.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩,
    show 10 * ((x - (x₀ + uInf * t) + 5) / 10) - 5 = x - (x₀ + uInf * t) by ring,
    show 10 * ((y - (y₀ + vInf * t) + 5) / 10) - 5 = y - (y₀ + vInf * t) by ring]
  simp only [isentropicVortexPrim_def, isentropicVortexTemp_def, mul_zero, add_zero, sub_zero]

/-- Exact $(10 m, 10 n)$ spatial lattice periodicity of `isentropicVortexPeriodicPrim`. -/
theorem isentropicVortexPeriodicPrim_periodic_int
    (γ x₀ y₀ uInf vInf β x y t : ℝ) (m n : ℤ) :
    isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β (x + 10 * (m : ℝ)) (y + 10 * (n : ℝ)) t =
      isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β x y t := by
  rw [isentropicVortexPeriodicPrim_def, isentropicVortexPeriodicPrim_def,
    show (x + 10 * (m : ℝ) - (x₀ + uInf * t) + 5) / 10 =
      (x - (x₀ + uInf * t) + 5) / 10 + (m : ℝ) by ring,
    show (y + 10 * (n : ℝ) - (y₀ + vInf * t) + 5) / 10 =
      (y - (y₀ + vInf * t) + 5) / 10 + (n : ℝ) by ring,
    Int.fract_add_intCast, Int.fract_add_intCast]

/-- Exact spatial $(10, 10)$-periodicity of `isentropicVortexPeriodicPrim` along both axes. -/
theorem isentropicVortexPeriodicPrim_periodic_ten (γ x₀ y₀ uInf vInf β x y t : ℝ) :
    isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β (x + 10) y t =
        isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β x y t ∧
      isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β x (y + 10) t =
        isentropicVortexPeriodicPrim γ x₀ y₀ uInf vInf β x y t :=
  ⟨by simpa using isentropicVortexPeriodicPrim_periodic_int γ x₀ y₀ uInf vInf β x y t 1 0,
   by simpa using isentropicVortexPeriodicPrim_periodic_int γ x₀ y₀ uInf vInf β x y t 0 1⟩

/-- **Exact one-period temporal return** of the benchmark periodic isentropic vortex after $10$
time units (`t ↦ t + 10`, Sec. 5.1, L1427). -/
theorem isentropicVortexPeriodicPrim_return_ten (x y t : ℝ) :
    isentropicVortexPeriodicPrim (7 / 5) 5 0 1 0 5 x y (t + 10) =
      isentropicVortexPeriodicPrim (7 / 5) 5 0 1 0 5 x y t := by
  rw [isentropicVortexPeriodicPrim_def, isentropicVortexPeriodicPrim_def,
    show (x - (5 + 1 * (t + 10)) + 5) / 10 =
      (x - (5 + 1 * t) + 5) / 10 + ((-1 : ℤ) : ℝ) by push_cast; ring,
    show (y - (0 + 0 * (t + 10)) + 5) / 10 = (y - (0 + 0 * t) + 5) / 10 by ring,
    Int.fract_add_intCast]

/-- **Exact nonlinear primitive 2D compressible Euler evolution** of `isentropicVortexPrim`:
for `1 < γ` and `(γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2`, at every
$(x, y, t) \in \mathbb{R}^3$, `isentropicVortexPrim` is differentiable in $(t, x, y)$ and
satisfies $\partial_t \bm W = \mathcal{L}^P_{\mathrm{SD}}(\gamma, \bm W, \partial_x \bm W,
\partial_y \bm W)$ identically via centrifugal pressure balance $\partial_x p / \rho = \Omega^2
\tilde x$, $\partial_y p / \rho = \Omega^2 \tilde y$, and $\partial_x u + \partial_y v = 0$. -/
theorem hasDerivAt_isentropicVortexPrim_semiDiscreteRHS {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (x₀ y₀ uInf vInf x y t : ℝ) :
    ∃ Wx Wy : Fin 4 → ℝ,
      (∀ k : Fin 4, HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β x y s k)
        (semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy k) t) ∧
      (∀ k : Fin 4, HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β s y t k)
        (Wx k) x) ∧
      (∀ k : Fin 4, HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β x s t k)
        (Wy k) y) := by
  have hγne : γ ≠ 0 := by linarith
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  let xt := x - (x₀ + uInf * t)
  let yt := y - (y₀ + vInf * t)
  let rSq := xt ^ 2 + yt ^ 2
  let Ω := (β / (2 * Real.pi)) * Real.exp ((1 - rSq) / 2)
  let T := isentropicVortexTemp γ x₀ y₀ uInf vInf β x y t
  have hT : 0 < T := isentropicVortexTemp_pos hγ hβ x₀ y₀ uInf vInf x y t
  let ρ := T ^ (1 / (γ - 1))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hT _
  have hΩsq : Ω ^ 2 = (β ^ 2 / (4 * Real.pi ^ 2)) * Real.exp (1 - rSq) := by
    dsimp [Ω]; rw [mul_pow, div_pow, mul_pow, ← Real.exp_nat_mul]
    congr 1; · ring
    · congr 1; push_cast; ring
  have hρ_pow : ρ ^ (γ - 1) = T := by
    dsimp [ρ]; rw [← Real.rpow_mul hT.le, one_div_mul_cancel hγ1, Real.rpow_one]
  have hT_pow : T * T ^ (1 / (γ - 1) - 1) = ρ := by
    dsimp [ρ]; nth_rw 1 [← Real.rpow_one T]; rw [← Real.rpow_add hT]; congr 1; ring
  have hxt_x : HasDerivAt (fun s ↦ s - (x₀ + uInf * t)) 1 x :=
    (hasDerivAt_id x).sub_const (x₀ + uInf * t)
  have hyt_y : HasDerivAt (fun s ↦ y - (y₀ + vInf * t)) 0 x := hasDerivAt_const x yt
  have hxt_y : HasDerivAt (fun s ↦ x - (x₀ + uInf * t)) 0 y := hasDerivAt_const y xt
  have hyt_y' : HasDerivAt (fun s ↦ s - (y₀ + vInf * t)) 1 y :=
    (hasDerivAt_id y).sub_const (y₀ + vInf * t)
  have hxt_t : HasDerivAt (fun s ↦ x - (x₀ + uInf * s)) (-uInf) t := by
    simpa using ((hasDerivAt_const t x₀).add ((hasDerivAt_id t).const_mul uInf)).const_sub x
  have hyt_t : HasDerivAt (fun s ↦ y - (y₀ + vInf * s)) (-vInf) t := by
    simpa using ((hasDerivAt_const t y₀).add ((hasDerivAt_id t).const_mul vInf)).const_sub y
  have hr_x : HasDerivAt (fun s ↦ (s - (x₀ + uInf * t)) ^ 2 + yt ^ 2) (2 * xt) x := by
    convert (hxt_x.pow 2).add (hasDerivAt_const x (yt ^ 2)) using 1; ring
  have hr_y : HasDerivAt (fun s ↦ xt ^ 2 + (s - (y₀ + vInf * t)) ^ 2) (2 * yt) y := by
    convert (hasDerivAt_const y (xt ^ 2)).add (hyt_y'.pow 2) using 1; ring
  have hr_t : HasDerivAt (fun s ↦ (x - (x₀ + uInf * s)) ^ 2 + (y - (y₀ + vInf * s)) ^ 2)
      (-2 * uInf * xt - 2 * vInf * yt) t := by
    convert (hxt_t.pow 2).add (hyt_t.pow 2) using 1; ring
  let cT := (γ - 1) * β ^ 2 / (8 * γ * Real.pi ^ 2)
  have hT_chain : ∀ {rfn : ℝ → ℝ} {dr s0 : ℝ}, HasDerivAt rfn dr s0 → rfn s0 = rSq →
      HasDerivAt (fun s ↦ 1 - cT * Real.exp (1 - rfn s)) (cT * Real.exp (1 - rSq) * dr) s0 := by
    intro rfn dr s0 hdr hr0
    have h2 : HasDerivAt (fun s ↦ Real.exp (1 - rfn s)) (Real.exp (1 - rSq) * (-dr)) s0 := by
      convert (hdr.const_sub 1).exp using 1; rw [hr0]
    convert (h2.const_mul cT).const_sub 1 using 1; ring
  have hΩ_chain : ∀ {rfn : ℝ → ℝ} {dr s0 : ℝ}, HasDerivAt rfn dr s0 → rfn s0 = rSq →
      HasDerivAt (fun s ↦ (β / (2 * Real.pi)) * Real.exp ((1 - rfn s) / 2))
        (-(1 / 2) * Ω * dr) s0 := by
    intro rfn dr s0 hdr hr0
    have h2 : HasDerivAt (fun s ↦ Real.exp ((1 - rfn s) / 2))
        (Real.exp ((1 - rSq) / 2) * (-dr / 2)) s0 := by
      convert ((hdr.const_sub 1).div_const 2).exp using 1; rw [hr0]
    convert h2.const_mul (β / (2 * Real.pi)) using 1; dsimp [Ω]; ring
  let dρFactor := (1 / (γ - 1)) * T ^ (1 / (γ - 1) - 1) * (cT * Real.exp (1 - rSq))
  have hTx : HasDerivAt (fun s ↦ isentropicVortexTemp γ x₀ y₀ uInf vInf β s y t)
      (cT * Real.exp (1 - rSq) * (2 * xt)) x := hT_chain hr_x rfl
  have hTy : HasDerivAt (fun s ↦ isentropicVortexTemp γ x₀ y₀ uInf vInf β x s t)
      (cT * Real.exp (1 - rSq) * (2 * yt)) y := hT_chain hr_y rfl
  have hTt : HasDerivAt (fun s ↦ isentropicVortexTemp γ x₀ y₀ uInf vInf β x y s)
      (cT * Real.exp (1 - rSq) * (-2 * uInf * xt - 2 * vInf * yt)) t := hT_chain hr_t rfl
  have hρx : HasDerivAt (fun s ↦ isentropicVortexTemp γ x₀ y₀ uInf vInf β s y t ^ (1 / (γ - 1)))
      (dρFactor * (2 * xt)) x := by convert hTx.rpow_const (Or.inl hT.ne') using 1; ring
  have hρy : HasDerivAt (fun s ↦ isentropicVortexTemp γ x₀ y₀ uInf vInf β x s t ^ (1 / (γ - 1)))
      (dρFactor * (2 * yt)) y := by convert hTy.rpow_const (Or.inl hT.ne') using 1; ring
  have hρt : HasDerivAt (fun s ↦ isentropicVortexTemp γ x₀ y₀ uInf vInf β x y s ^ (1 / (γ - 1)))
      (dρFactor * (-2 * uInf * xt - 2 * vInf * yt)) t := by
    convert hTt.rpow_const (Or.inl hT.ne') using 1; ring
  have hpx : HasDerivAt
      (fun s ↦ (isentropicVortexTemp γ x₀ y₀ uInf vInf β s y t ^ (1 / (γ - 1))) ^ γ)
      (γ * ρ ^ (γ - 1) * (dρFactor * (2 * xt))) x := by
    convert hρx.rpow_const (Or.inl hρ.ne') using 1; ring
  have hpy : HasDerivAt
      (fun s ↦ (isentropicVortexTemp γ x₀ y₀ uInf vInf β x s t ^ (1 / (γ - 1))) ^ γ)
      (γ * ρ ^ (γ - 1) * (dρFactor * (2 * yt))) y := by
    convert hρy.rpow_const (Or.inl hρ.ne') using 1; ring
  have hpt : HasDerivAt
      (fun s ↦ (isentropicVortexTemp γ x₀ y₀ uInf vInf β x y s ^ (1 / (γ - 1))) ^ γ)
      (γ * ρ ^ (γ - 1) * (dρFactor * (-2 * uInf * xt - 2 * vInf * yt))) t := by
    convert hρt.rpow_const (Or.inl hρ.ne') using 1; ring
  have hΩx := hΩ_chain hr_x rfl
  have hΩy := hΩ_chain hr_y rfl
  have hΩt := hΩ_chain hr_t rfl
  have hux : HasDerivAt (fun s ↦ uInf - (β / (2 * Real.pi)) *
        Real.exp ((1 - ((s - (x₀ + uInf * t)) ^ 2 + yt ^ 2)) / 2) * yt) (Ω * xt * yt) x := by
    convert (hΩx.mul hyt_y).const_sub uInf using 1; ring
  have huy : HasDerivAt (fun s ↦ uInf - (β / (2 * Real.pi)) *
        Real.exp ((1 - (xt ^ 2 + (s - (y₀ + vInf * t)) ^ 2)) / 2) * (s - (y₀ + vInf * t)))
      (Ω * yt ^ 2 - Ω) y := by
    convert (hΩy.mul hyt_y').const_sub uInf using 1; ring
  have hut : HasDerivAt (fun s ↦ uInf - (β / (2 * Real.pi)) *
        Real.exp ((1 - ((x - (x₀ + uInf * s)) ^ 2 + (y - (y₀ + vInf * s)) ^ 2)) / 2) *
        (y - (y₀ + vInf * s))) (-uInf * (Ω * xt * yt) - vInf * (Ω * yt ^ 2 - Ω)) t := by
    convert (hΩt.mul hyt_t).const_sub uInf using 1; ring
  have hvx : HasDerivAt (fun s ↦ vInf + (β / (2 * Real.pi)) *
        Real.exp ((1 - ((s - (x₀ + uInf * t)) ^ 2 + yt ^ 2)) / 2) * (s - (x₀ + uInf * t)))
      (-Ω * xt ^ 2 + Ω) x := by
    convert (hasDerivAt_const x vInf).add (hΩx.mul hxt_x) using 1; ring
  have hvy : HasDerivAt (fun s ↦ vInf + (β / (2 * Real.pi)) *
        Real.exp ((1 - (xt ^ 2 + (s - (y₀ + vInf * t)) ^ 2)) / 2) * xt) (-Ω * xt * yt) y := by
    convert (hasDerivAt_const y vInf).add (hΩy.mul hxt_y) using 1; ring
  have hvt : HasDerivAt (fun s ↦ vInf + (β / (2 * Real.pi)) *
        Real.exp ((1 - ((x - (x₀ + uInf * s)) ^ 2 + (y - (y₀ + vInf * s)) ^ 2)) / 2) *
        (x - (x₀ + uInf * s))) (-uInf * (-Ω * xt ^ 2 + Ω) - vInf * (-Ω * xt * yt)) t := by
    convert (hasDerivAt_const t vInf).add (hΩt.mul hxt_t) using 1; ring
  let Wx : Fin 4 → ℝ := ![dρFactor * (2 * xt), Ω * xt * yt, -Ω * xt ^ 2 + Ω,
    γ * ρ ^ (γ - 1) * (dρFactor * (2 * xt))]
  let Wy : Fin 4 → ℝ := ![dρFactor * (2 * yt), Ω * yt ^ 2 - Ω, -Ω * xt * yt,
    γ * ρ ^ (γ - 1) * (dρFactor * (2 * yt))]
  have hp_centrifugal : ∀ z : ℝ,
      γ * ρ ^ (γ - 1) * (dρFactor * (2 * z)) / ρ = Ω ^ 2 * z := fun z ↦ by
    have hnum : γ * ρ ^ (γ - 1) * (dρFactor * (2 * z)) =
        ρ * (γ / (γ - 1) * cT * Real.exp (1 - rSq) * (2 * z)) := by
      calc γ * ρ ^ (γ - 1) * (dρFactor * (2 * z))
          = (T * T ^ (1 / (γ - 1) - 1)) *
              (γ * (1 / (γ - 1)) * cT * Real.exp (1 - rSq) * (2 * z)) := by
              dsimp [dρFactor]; rw [hρ_pow]; ring
        _ = ρ * (γ / (γ - 1) * cT * Real.exp (1 - rSq) * (2 * z)) := by rw [hT_pow]; ring
    rw [hnum, mul_div_cancel_left₀ _ hρ.ne', hΩsq]; dsimp [cT]; field_simp [hγ1, hγne, hpi]; ring
  refine ⟨Wx, Wy, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · change HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β x y s 0)
        (semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 0) t
      rw [show semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 0 =
          dρFactor * (-2 * uInf * xt - 2 * vInf * yt) by
        rw [semiDiscretePrimRHS_zero]
        change -((uInf - Ω * yt) * (dρFactor * (2 * xt)) +
            (vInf + Ω * xt) * (dρFactor * (2 * yt)) + ρ * (Ω * xt * yt + -Ω * xt * yt)) =
          dρFactor * (-2 * uInf * xt - 2 * vInf * yt); ring]
      exact hρt
    · change HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β x y s 1)
        (semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 1) t
      rw [show semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 1 =
          -uInf * (Ω * xt * yt) - vInf * (Ω * yt ^ 2 - Ω) by
        rw [semiDiscretePrimRHS_one]
        change -((uInf - Ω * yt) * (Ω * xt * yt) + (vInf + Ω * xt) * (Ω * yt ^ 2 - Ω) +
            γ * ρ ^ (γ - 1) * (dρFactor * (2 * xt)) / ρ) =
          -uInf * (Ω * xt * yt) - vInf * (Ω * yt ^ 2 - Ω)
        rw [hp_centrifugal xt]; ring]
      exact hut
    · change HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β x y s 2)
        (semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 2) t
      rw [show semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 2 =
          -uInf * (-Ω * xt ^ 2 + Ω) - vInf * (-Ω * xt * yt) by
        rw [semiDiscretePrimRHS_two]
        change -((uInf - Ω * yt) * (-Ω * xt ^ 2 + Ω) + (vInf + Ω * xt) * (-Ω * xt * yt) +
            γ * ρ ^ (γ - 1) * (dρFactor * (2 * yt)) / ρ) =
          -uInf * (-Ω * xt ^ 2 + Ω) - vInf * (-Ω * xt * yt)
        rw [hp_centrifugal yt]; ring]
      exact hvt
    · change HasDerivAt (fun s ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β x y s 3)
        (semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 3) t
      rw [show semiDiscretePrimRHS γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t) Wx Wy 3 =
          γ * ρ ^ (γ - 1) * (dρFactor * (-2 * uInf * xt - 2 * vInf * yt)) by
        rw [semiDiscretePrimRHS_three]
        change -((uInf - Ω * yt) * (γ * ρ ^ (γ - 1) * (dρFactor * (2 * xt))) +
            (vInf + Ω * xt) * (γ * ρ ^ (γ - 1) * (dρFactor * (2 * yt))) +
            γ * ρ ^ γ * (Ω * xt * yt + -Ω * xt * yt)) =
          γ * ρ ^ (γ - 1) * (dρFactor * (-2 * uInf * xt - 2 * vInf * yt)); ring]
      exact hpt
  · intro k; fin_cases k
    · exact hρx
    · exact hux
    · exact hvx
    · exact hpx
  · intro k; fin_cases k
    · exact hρy
    · exact huy
    · exact hvy
    · exact hpy

/-- **Exact Nonlinear 2D Compressible Euler PDE Solution (`isentropicVortexPrim`)**:
whenever `1 < γ` and `(γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2` (in particular at the
benchmark parameters `γ = 7 / 5`, `β = 5`), the conservative state
`primToCons2D γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y t)` satisfies the nonlinear 2D
compressible Euler conservation laws $\partial_t \bm U + \partial_x \bm F(\bm U) +
\partial_y \bm G(\bm U) = 0$ componentwise at every $(x, y, t) \in \mathbb{R}^3$
(Sec. 5.1, L1403–1427). -/
theorem hasDerivAt_isentropicVortex_nonlinearEuler2D {γ β : ℝ} (hγ : 1 < γ)
    (hβ : (γ - 1) * β ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (x₀ y₀ uInf vInf x y t : ℝ) :
    ∃ Ut Fx Gy : Fin 4 → ℝ,
      (∀ k : Fin 4, HasDerivAt
        (fun s ↦ primToCons2D γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x y s) k) (Ut k) t) ∧
      (∀ k : Fin 4, HasDerivAt
        (fun s ↦ eulerFluxX2D γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β s y t) k) (Fx k) x) ∧
      (∀ k : Fin 4, HasDerivAt
        (fun s ↦ eulerFluxY2D γ (isentropicVortexPrim γ x₀ y₀ uInf vInf β x s t) k) (Gy k) y) ∧
      Ut + Fx + Gy = 0 := by
  have hphys := (isPhysicalPrim2D_iff _ _).mp
    (isPhysicalPrim2D_isentropicVortexPrim hγ hβ x₀ y₀ uInf vInf x y t)
  rcases hasDerivAt_isentropicVortexPrim_semiDiscreteRHS hγ hβ x₀ y₀ uInf vInf x y t with
    ⟨Wx, Wy, ht, hx, hy⟩
  exact hasDerivAt_primToCons2D_add_flux_div_eq_zero hγ.ne'
    (W := fun s u v ↦ isentropicVortexPrim γ x₀ y₀ uInf vInf β u v s) hphys.2.1.ne' ht hx hy

/-- Specialization of `hasDerivAt_isentropicVortex_nonlinearEuler2D` to the paper's benchmark
parameters $\gamma = 7 / 5$, $x_0 = 5$, $y_0 = 0$, $u_\infty = 1$, $v_\infty = 0$, $\beta = 5$. -/
theorem hasDerivAt_isentropicVortex_benchmark_nonlinearEuler2D (x y t : ℝ) :
    ∃ Ut Fx Gy : Fin 4 → ℝ,
      (∀ k : Fin 4, HasDerivAt
        (fun s ↦ primToCons2D (7 / 5) (isentropicVortexPrim (7 / 5) 5 0 1 0 5 x y s) k) (Ut k) t) ∧
      (∀ k : Fin 4, HasDerivAt
        (fun s ↦ eulerFluxX2D (7 / 5) (isentropicVortexPrim (7 / 5) 5 0 1 0 5 s y t) k) (Fx k) x) ∧
      (∀ k : Fin 4, HasDerivAt
        (fun s ↦ eulerFluxY2D (7 / 5) (isentropicVortexPrim (7 / 5) 5 0 1 0 5 x s t) k) (Gy k) y) ∧
      Ut + Fx + Gy = 0 :=
  hasDerivAt_isentropicVortex_nonlinearEuler2D (by norm_num)
    isentropicVortex_benchmark_noncavitation 5 0 1 0 x y t

end IsentropicVortex

/-! ### 2. Radial Gaussian Acoustic Pulse Benchmark -/

section GaussianPulse

/-- Initial primitive state of the 2D radial Gaussian acoustic pulse (Sec. 5.2, L1510–1515):
$\rho = 1 + A \exp(-\alpha(x^2 + y^2))$, $u = 0$, $v = 0$, $p = \gamma^{-1} \rho^\gamma$. -/
def gaussianPulsePrim (γ A α x y : ℝ) : Fin 4 → ℝ :=
  let ρ := 1 + A * Real.exp (-α * (x ^ 2 + y ^ 2))
  ![ρ, 0, 0, γ⁻¹ * ρ ^ γ]

/-- Definitional equation for `gaussianPulsePrim`. -/
theorem gaussianPulsePrim_def (γ A α x y : ℝ) :
    gaussianPulsePrim γ A α x y =
      let ρ := 1 + A * Real.exp (-α * (x ^ 2 + y ^ 2))
      ![ρ, 0, 0, γ⁻¹ * ρ ^ γ] := by rfl

/-- Density component of `gaussianPulsePrim`. -/
@[simp, grind =] theorem gaussianPulsePrim_zero (γ A α x y : ℝ) :
    gaussianPulsePrim γ A α x y 0 = 1 + A * Real.exp (-α * (x ^ 2 + y ^ 2)) := by rfl

/-- $x$-velocity component of `gaussianPulsePrim` vanishes identically. -/
@[simp, grind =] theorem gaussianPulsePrim_one (γ A α x y : ℝ) :
    gaussianPulsePrim γ A α x y 1 = 0 := by rfl

/-- $y$-velocity component of `gaussianPulsePrim` vanishes identically. -/
@[simp, grind =] theorem gaussianPulsePrim_two (γ A α x y : ℝ) :
    gaussianPulsePrim γ A α x y 2 = 0 := by rfl

/-- Pressure component of `gaussianPulsePrim`. -/
@[simp, grind =] theorem gaussianPulsePrim_three (γ A α x y : ℝ) :
    gaussianPulsePrim γ A α x y 3 = γ⁻¹ * (1 + A * Real.exp (-α * (x ^ 2 + y ^ 2))) ^ γ := by rfl

/-- Strict physical admissibility (`IsPhysicalPrim2D`) of `gaussianPulsePrim` whenever `1 < γ` and
`0 ≤ A`. -/
theorem isPhysicalPrim2D_gaussianPulsePrim {γ A : ℝ} (hγ : 1 < γ) (hA : 0 ≤ A) (α x y : ℝ) :
    IsPhysicalPrim2D γ (gaussianPulsePrim γ A α x y) := by
  have hρ : 0 < 1 + A * Real.exp (-α * (x ^ 2 + y ^ 2)) := by
    linarith [mul_nonneg hA (Real.exp_pos (-α * (x ^ 2 + y ^ 2))).le]
  rw [isPhysicalPrim2D_iff]
  exact ⟨hγ, hρ, mul_pos (inv_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hρ γ)⟩

/-- Benchmark physical admissibility of `gaussianPulsePrim` at $\gamma = 7 / 5$, $A = 1 / 4$,
$\alpha = 20$ (Sec. 5.2, L1514). -/
theorem gaussianPulsePrim_benchmark_physical (x y : ℝ) :
    IsPhysicalPrim2D (7 / 5) (gaussianPulsePrim (7 / 5) (1 / 4) 20 x y) :=
  isPhysicalPrim2D_gaussianPulsePrim (by norm_num) (by norm_num) 20 x y

/-- **$O(2)$-radial invariance**: `gaussianPulsePrim` depends on $(x, y)$ strictly through
$r^2 = x^2 + y^2$. -/
theorem gaussianPulsePrim_radial_invariant (γ A α : ℝ) {x₁ y₁ x₂ y₂ : ℝ}
    (hr : x₁ ^ 2 + y₁ ^ 2 = x₂ ^ 2 + y₂ ^ 2) :
    gaussianPulsePrim γ A α x₁ y₁ = gaussianPulsePrim γ A α x₂ y₂ := by
  simp only [gaussianPulsePrim_def, hr]

/-- Initial velocity vector `primVelocity2D` of `gaussianPulsePrim` vanishes everywhere. -/
@[simp, grind =] theorem primVelocity2D_gaussianPulsePrim (γ A α x y : ℝ) :
    primVelocity2D (gaussianPulsePrim γ A α x y) = 0 := by
  ext k; fin_cases k <;> simp

/-- **Zero initial convective footpoint displacement**: for `gaussianPulsePrim`,
`eulerConvectiveFoot2D` equals `P` identically (Sec. 5.2, L1533–1537). -/
theorem eulerConvectiveFoot2D_gaussianPulsePrim (γ A α τ : ℝ) (P : Fin 2 → ℝ) :
    eulerConvectiveFoot2D (fun Q ↦ gaussianPulsePrim γ A α (Q 0) (Q 1)) τ P = P := by
  rw [eulerConvectiveFoot2D_eq]; simp

/-- Two-step Picard advection `eulerPicardAdvect2D` acts as the identity on `gaussianPulsePrim`. -/
theorem eulerPicardAdvect2D_gaussianPulsePrim (γ A α τ : ℝ) (P : Fin 2 → ℝ) :
    eulerPicardAdvect2D (fun Q ↦ gaussianPulsePrim γ A α (Q 0) (Q 1)) τ P =
      gaussianPulsePrim γ A α (P 0) (P 1) := by
  rw [eulerPicardAdvect2D_eq_eval_foot, eulerConvectiveFoot2D_gaussianPulsePrim]

/-- **Exact initial-step coincidence of additive RB and transported point updates on
`gaussianPulsePrim`** (Sec. 5.2, L1568–1571). -/
theorem rbPointUpdate_eq_transported_on_gaussianPulse
    (γ A α τ : ℝ) (Δac : (Fin 2 → ℝ) → (Fin 4 → ℝ)) (P : Fin 2 → ℝ) :
    let Wfield : (Fin 2 → ℝ) → (Fin 4 → ℝ) := fun Q ↦ gaussianPulsePrim γ A α (Q 0) (Q 1)
    let Pf := eulerConvectiveFoot2D Wfield τ P
    rbPointUpdate (Wfield P + Δac P) (eulerPicardAdvect2D Wfield τ P) (Wfield P) =
        eulerPicardAdvect2D Wfield τ P + Δac Pf ∧
      eulerPicardAdvect2D Wfield τ P + Δac Pf = Wfield P + Δac P := by
  intro Wfield Pf
  rw [show Pf = P from eulerConvectiveFoot2D_gaussianPulsePrim γ A α τ P,
    show eulerPicardAdvect2D Wfield τ P = Wfield P from
      eulerPicardAdvect2D_gaussianPulsePrim γ A α τ P,
    rbPointUpdate_def, add_sub_cancel_right]
  exact ⟨rfl, rfl⟩

end GaussianPulse

/-! ### 3. Low-Mach Shear Layer and Compressible Kelvin–Helmholtz Instability -/

section ShearAndKelvinHelmholtz

/-- Smoothly-ramped shear transition profile $a(y)$ on $[-1 / 2, 1 / 2]$ (Sec. 5.3, L1604–1612). -/
def lowMachShearProfile (y : ℝ) : ℝ :=
  if -9 / 32 ≤ y ∧ y < -7 / 32 then (1 / 2) * (1 + Real.sin (16 * Real.pi * (y + 1 / 4)))
  else if -7 / 32 ≤ y ∧ y < 7 / 32 then 1
  else if 7 / 32 ≤ y ∧ y < 9 / 32 then (1 / 2) * (1 - Real.sin (16 * Real.pi * (y - 1 / 4)))
  else 0

/-- Definitional equation for `lowMachShearProfile`. -/
theorem lowMachShearProfile_def (y : ℝ) :
    lowMachShearProfile y =
      if -9 / 32 ≤ y ∧ y < -7 / 32 then (1 / 2) * (1 + Real.sin (16 * Real.pi * (y + 1 / 4)))
      else if -7 / 32 ≤ y ∧ y < 7 / 32 then 1
      else if 7 / 32 ≤ y ∧ y < 9 / 32 then (1 / 2) * (1 - Real.sin (16 * Real.pi * (y - 1 / 4)))
      else 0 := by rfl

/-- Exact derivative $a'(y)$ of `lowMachShearProfile` everywhere on $\mathbb{R}$. -/
def lowMachShearProfileDeriv (y : ℝ) : ℝ :=
  if y < -9 / 32 then 0
  else if y < -7 / 32 then 8 * Real.pi * Real.cos (16 * Real.pi * (y + 1 / 4))
  else if y < 7 / 32 then 0
  else if y < 9 / 32 then -(8 * Real.pi * Real.cos (16 * Real.pi * (y - 1 / 4)))
  else 0

/-- Definitional equation for `lowMachShearProfileDeriv`. -/
theorem lowMachShearProfileDeriv_def (y : ℝ) :
    lowMachShearProfileDeriv y =
      if y < -9 / 32 then 0
      else if y < -7 / 32 then 8 * Real.pi * Real.cos (16 * Real.pi * (y + 1 / 4))
      else if y < 7 / 32 then 0
      else if y < 9 / 32 then -(8 * Real.pi * Real.cos (16 * Real.pi * (y - 1 / 4)))
      else 0 := by rfl

/-- Initial primitive state of the perturbed low-Mach-number shear layer on $[0, 2] \times
[-1 / 2, 1 / 2]$ (Sec. 5.3, L1616–1624):
$\rho = \gamma + R(1 - 2 a(y))$, $u = M(1 - 2 a(y))$, $v = \delta M \sin(2\pi x)$, $p = 1$. -/
def lowMachShearPrim (γ R M δ x y : ℝ) : Fin 4 → ℝ :=
  let a := lowMachShearProfile y
  ![γ + R * (1 - 2 * a), M * (1 - 2 * a), δ * M * Real.sin (2 * Real.pi * x), 1]

/-- Definitional equation for `lowMachShearPrim`. -/
theorem lowMachShearPrim_def (γ R M δ x y : ℝ) :
    lowMachShearPrim γ R M δ x y =
      let a := lowMachShearProfile y
      ![γ + R * (1 - 2 * a), M * (1 - 2 * a), δ * M * Real.sin (2 * Real.pi * x), 1] := by rfl

private lemma ite_true {α : Type*} {p : Prop} [Decidable p] (hp : p) {a b : α} :
    (if p then a else b) = a := by
  cases ‹Decidable p› with | isTrue _ => rfl | isFalse h => exact absurd hp h

private lemma ite_false {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) {a b : α} :
    (if p then a else b) = b := by
  cases ‹Decidable p› with | isTrue h => exact absurd h hp | isFalse _ => rfl

private lemma lowMachShearProfile_eq_cascade (y : ℝ) :
    lowMachShearProfile y =
      if y < -9 / 32 then 0
      else if y < -7 / 32 then (1 / 2) * (1 + Real.sin (16 * Real.pi * (y + 1 / 4)))
      else if y < 7 / 32 then 1
      else if y < 9 / 32 then (1 / 2) * (1 - Real.sin (16 * Real.pi * (y - 1 / 4)))
      else 0 := by
  rw [lowMachShearProfile_def]
  by_cases h1 : y < -9 / 32
  · rw [ite_true h1, ite_false (fun h ↦ by linarith [h.1]),
      ite_false (fun h ↦ by linarith [h.1]), ite_false (fun h ↦ by linarith [h.1])]
  · rw [ite_false h1]
    by_cases h2 : y < -7 / 32
    · rw [ite_true h2, ite_true ⟨by linarith, h2⟩]
    · rw [ite_false h2, ite_false (by tauto)]
      by_cases h3 : y < 7 / 32
      · rw [ite_true h3, ite_true ⟨by linarith, h3⟩]
      · rw [ite_false h3, ite_false (by tauto)]
        by_cases h4 : y < 9 / 32
        · rw [ite_true h4, ite_true ⟨by linarith, h4⟩]
        · rw [ite_false h4, ite_false (by tauto)]

/-- Profile bounds $0 \le a(y) \le 1$ everywhere on $\mathbb{R}$ (Sec. 5.3). -/
theorem lowMachShearProfile_mem_Icc (y : ℝ) : lowMachShearProfile y ∈ Set.Icc (0 : ℝ) 1 := by
  rw [lowMachShearProfile_def]; split_ifs
  · exact ⟨by linarith [Real.neg_one_le_sin (16 * Real.pi * (y + 1 / 4))],
      by linarith [Real.sin_le_one (16 * Real.pi * (y + 1 / 4))]⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ⟨by linarith [Real.sin_le_one (16 * Real.pi * (y - 1 / 4))],
      by linarith [Real.neg_one_le_sin (16 * Real.pi * (y - 1 / 4))]⟩
  · exact ⟨le_rfl, zero_le_one⟩

/-- `lowMachShearProfile` vanishes outside $(-9 / 32, 9 / 32)$, in particular at $y = \pm 1 / 2$. -/
theorem lowMachShearProfile_eq_zero_of_abs_ge {y : ℝ} (hy : 9 / 32 ≤ |y|) :
    lowMachShearProfile y = 0 := by
  rw [lowMachShearProfile_eq_cascade]
  rcases le_abs.mp hy with hpos | hneg
  · split_ifs <;> first | rfl | linarith
  · split_ifs with h1 h2
    · rfl
    · have heq : y = -9 / 32 := by linarith
      rw [heq, show (16 : ℝ) * Real.pi * (-9 / 32 + 1 / 4) = -(Real.pi / 2) by ring,
        Real.sin_neg, Real.sin_pi_div_two]; ring
    · linarith
    · linarith
    · linarith

/-- Boundary vanishing of `lowMachShearProfile` at $y = -1 / 2$. -/
theorem lowMachShearProfile_neg_half : lowMachShearProfile (-1 / 2) = 0 :=
  lowMachShearProfile_eq_zero_of_abs_ge (by norm_num)

/-- Boundary vanishing of `lowMachShearProfile` at $y = 1 / 2$. -/
theorem lowMachShearProfile_half : lowMachShearProfile (1 / 2) = 0 :=
  lowMachShearProfile_eq_zero_of_abs_ge (by norm_num)

/-- Exact even symmetry $a(-y) = a(y)$ of `lowMachShearProfile` for every $y \in \mathbb{R}$. -/
theorem lowMachShearProfile_neg (y : ℝ) : lowMachShearProfile (-y) = lowMachShearProfile y := by
  rcases lt_trichotomy y (-9 / 32) with h1 | rfl | h1
  · rw [lowMachShearProfile_eq_zero_of_abs_ge (by rw [abs_neg, abs_of_neg (by linarith)]; linarith),
      lowMachShearProfile_eq_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)]
  · rw [neg_div, neg_neg, lowMachShearProfile_eq_zero_of_abs_ge (by norm_num),
      lowMachShearProfile_eq_zero_of_abs_ge (by norm_num)]
  · rcases lt_trichotomy y (-7 / 32) with h2 | rfl | h2
    · rw [lowMachShearProfile_eq_cascade, lowMachShearProfile_eq_cascade,
        ite_false (by linarith), ite_false (by linarith), ite_false (by linarith),
        ite_true (by linarith), ite_false (by linarith), ite_true h2,
        show 16 * Real.pi * (-y - 1 / 4) = -(16 * Real.pi * (y + 1 / 4)) by ring, Real.sin_neg]
      ring
    · rw [neg_div, neg_neg, lowMachShearProfile_eq_cascade, lowMachShearProfile_eq_cascade,
        ite_false (by norm_num), ite_false (by norm_num), ite_false (by norm_num),
        ite_true (by norm_num), ite_false (by norm_num), ite_false (by norm_num),
        ite_true (by norm_num), show (16 : ℝ) * Real.pi * (7 / 32 - 1 / 4) = -(Real.pi / 2) by ring,
        Real.sin_neg, Real.sin_pi_div_two]; norm_num
    · rcases lt_trichotomy y (7 / 32) with h3 | rfl | h3
      · rw [lowMachShearProfile_eq_cascade, lowMachShearProfile_eq_cascade,
          ite_false (by linarith), ite_false (by linarith), ite_true (by linarith),
          ite_false (by linarith), ite_false (by linarith), ite_true h3]
      · rw [lowMachShearProfile_eq_cascade, lowMachShearProfile_eq_cascade,
          ite_false (by norm_num), ite_false (by norm_num), ite_true (by norm_num),
          ite_false (by norm_num), ite_false (by norm_num), ite_false (by norm_num),
          ite_true (by norm_num),
          show (16 : ℝ) * Real.pi * (7 / 32 - 1 / 4) = -(Real.pi / 2) by ring,
          Real.sin_neg, Real.sin_pi_div_two]; norm_num
      · rcases lt_trichotomy y (9 / 32) with h4 | rfl | h4
        · rw [lowMachShearProfile_eq_cascade, lowMachShearProfile_eq_cascade,
            ite_false (by linarith), ite_true (by linarith), ite_false (by linarith),
            ite_false (by linarith), ite_false (by linarith), ite_true h4,
            show 16 * Real.pi * (-y + 1 / 4) = -(16 * Real.pi * (y - 1 / 4)) by ring, Real.sin_neg]
          ring
        · rw [lowMachShearProfile_eq_zero_of_abs_ge (by norm_num),
            lowMachShearProfile_eq_zero_of_abs_ge (by norm_num)]
        · rw [lowMachShearProfile_eq_zero_of_abs_ge
              (by rw [abs_neg, abs_of_pos (by linarith)]; linarith),
            lowMachShearProfile_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)]

/-- Strict physical admissibility (`IsPhysicalPrim2D`) of `lowMachShearPrim` whenever `1 < γ` and
`|R| < γ`. -/
theorem isPhysicalPrim2D_lowMachShearPrim {γ R : ℝ} (hγ : 1 < γ) (hR : |R| < γ) (M δ x y : ℝ) :
    IsPhysicalPrim2D γ (lowMachShearPrim γ R M δ x y) := by
  have ha := lowMachShearProfile_mem_Icc y
  have habs : |1 - 2 * lowMachShearProfile y| ≤ 1 :=
    abs_le.mpr ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hprod : |R * (1 - 2 * lowMachShearProfile y)| ≤ |R| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left habs (abs_nonneg R)).trans_eq (mul_one |R|)
  have hρ : 0 < γ + R * (1 - 2 * lowMachShearProfile y) := by linarith [(abs_le.mp hprod).1]
  rw [isPhysicalPrim2D_iff, lowMachShearPrim_def]; exact ⟨hγ, hρ, zero_lt_one⟩

/-- Benchmark physicality of `lowMachShearPrim` at $\gamma = 7 / 5$, $R = 10^{-3}$, $M = 10^{-2}$,
$\delta = 1 / 10$ (Sec. 5.3, L1623). -/
theorem lowMachShearPrim_benchmark_physical (x y : ℝ) :
    IsPhysicalPrim2D (7 / 5) (lowMachShearPrim (7 / 5) (1 / 1000) (1 / 100) (1 / 10) x y) :=
  isPhysicalPrim2D_lowMachShearPrim (by norm_num) (by norm_num) _ _ x y

/-- Spatial $x$-periodicity (with periods $1$ and $2$) and top-bottom $y = \pm 1 / 2$ boundary
matching of `lowMachShearPrim` on $[0, 2] \times [-1 / 2, 1 / 2]$. -/
theorem lowMachShearPrim_periodic (γ R M δ x y : ℝ) :
    lowMachShearPrim γ R M δ (x + 1) y = lowMachShearPrim γ R M δ x y ∧
      lowMachShearPrim γ R M δ (x + 2) y = lowMachShearPrim γ R M δ x y ∧
      lowMachShearPrim γ R M δ x (-1 / 2) = lowMachShearPrim γ R M δ x (1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [lowMachShearPrim_def,
      show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  · simp only [lowMachShearPrim_def,
      show 2 * Real.pi * (x + 2) = 2 * Real.pi * x + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  · simp only [lowMachShearPrim_def, lowMachShearProfile_neg_half, lowMachShearProfile_half]

private lemma hasDerivAt_ite_lt {c : ℝ} {f g f' g' : ℝ → ℝ}
    (hf : ∀ z, HasDerivAt f (f' z) z) (hg : ∀ z, HasDerivAt g (g' z) z)
    (hval : f c = g c) (hder : f' c = g' c) (y : ℝ) :
    HasDerivAt (fun z ↦ if z < c then f z else g z) (if y < c then f' y else g' y) y := by
  rcases lt_trichotomy c y with hcy | rfl | hyc
  · rw [ite_false (not_lt.mpr hcy.le)]
    exact (hg y).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hcy) fun z hz ↦ ite_false (not_lt.mpr hz.le))
  · rw [ite_false (lt_irrefl c)]
    have hleft : HasDerivWithinAt (fun z ↦ if z < c then f z else g z) (g' c) (Set.Iic c) c := by
      have h1 : HasDerivWithinAt f (g' c) (Set.Iic c) c := by
        rw [← hder]; exact (hf c).hasDerivWithinAt
      refine h1.congr (fun z hz ↦ ?_) (by rw [ite_false (lt_irrefl c), hval])
      rcases lt_or_eq_of_le hz with hlt | rfl
      · exact ite_true hlt
      · rw [ite_false (lt_irrefl z), hval]
    have hright : HasDerivWithinAt (fun z ↦ if z < c then f z else g z) (g' c) (Set.Ici c) c :=
      (hg c).hasDerivWithinAt.congr (fun z hz ↦ ite_false (not_lt.mpr hz)) (ite_false (lt_irrefl c))
    exact hasDerivWithinAt_univ.mp (by rw [← Set.Iic_union_Ici (a := c)]; exact hleft.union hright)
  · rw [ite_true hyc]
    exact (hf y).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hyc) fun z hz ↦ ite_true hz)

private lemma continuous_ite_lt {c : ℝ} {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hval : f c = g c) :
    Continuous (fun z ↦ if z < c then f z else g z) := by
  rw [continuous_iff_continuousAt]; intro y
  rcases lt_trichotomy c y with hcy | rfl | hyc
  · exact hg.continuousAt.congr
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hcy) fun z hz ↦ (ite_false (not_lt.mpr hz.le)).symm)
  · have hleft : ContinuousWithinAt (fun z ↦ if z < c then f z else g z) (Set.Iic c) c := by
      refine hf.continuousAt.continuousWithinAt.congr (fun z hz ↦ ?_)
        (by rw [ite_false (lt_irrefl c), hval])
      rcases lt_or_eq_of_le hz with hlt | rfl
      · exact ite_true hlt
      · rw [ite_false (lt_irrefl z), hval]
    have hright : ContinuousWithinAt (fun z ↦ if z < c then f z else g z) (Set.Ici c) c :=
      hg.continuousAt.continuousWithinAt.congr
        (fun z hz ↦ ite_false (not_lt.mpr hz)) (ite_false (lt_irrefl c))
    exact (continuousWithinAt_univ _ _).mp
      (by rw [← Set.Iic_union_Ici (a := c)]; exact hleft.union hright)
  · exact hf.continuousAt.congr
      (Filter.eventuallyEq_of_mem (Iio_mem_nhds hyc) fun z hz ↦ (ite_true hz).symm)

/-- Global $C^1$ differentiability: `lowMachShearProfile` has classical derivative
`lowMachShearProfileDeriv y` at every $y \in \mathbb{R}$. -/
theorem hasDerivAt_lowMachShearProfile (y : ℝ) :
    HasDerivAt lowMachShearProfile (lowMachShearProfileDeriv y) y := by
  rw [funext lowMachShearProfile_eq_cascade, lowMachShearProfileDeriv_def]
  have hd_ramp1 : ∀ z, HasDerivAt
      (fun s ↦ (1 / 2) * (1 + Real.sin (16 * Real.pi * (s + 1 / 4))))
      (8 * Real.pi * Real.cos (16 * Real.pi * (z + 1 / 4))) z := fun z ↦ by
    have harg : HasDerivAt (fun s ↦ 16 * Real.pi * (s + 1 / 4)) (16 * Real.pi) z := by
      simpa using ((hasDerivAt_id' z).add_const (1 / 4 : ℝ)).const_mul (16 * Real.pi)
    convert (harg.sin.const_add 1).const_mul (1 / 2 : ℝ) using 1; ring
  have hd_ramp2 : ∀ z, HasDerivAt
      (fun s ↦ (1 / 2) * (1 - Real.sin (16 * Real.pi * (s - 1 / 4))))
      (-(8 * Real.pi * Real.cos (16 * Real.pi * (z - 1 / 4)))) z := fun z ↦ by
    have harg : HasDerivAt (fun s ↦ 16 * Real.pi * (s - 1 / 4)) (16 * Real.pi) z := by
      simpa using ((hasDerivAt_id' z).sub_const (1 / 4 : ℝ)).const_mul (16 * Real.pi)
    convert (harg.sin.const_sub 1).const_mul (1 / 2 : ℝ) using 1; ring
  have hstep4 := hasDerivAt_ite_lt (c := 9 / 32) hd_ramp2 (fun z ↦ hasDerivAt_const z 0)
    (by rw [show (16 : ℝ) * Real.pi * (9 / 32 - 1 / 4) = Real.pi / 2 by ring,
          Real.sin_pi_div_two]; ring)
    (by rw [show (16 : ℝ) * Real.pi * (9 / 32 - 1 / 4) = Real.pi / 2 by ring,
          Real.cos_pi_div_two]; ring)
  have hstep3 := hasDerivAt_ite_lt (c := 7 / 32) (fun z ↦ hasDerivAt_const z 1) hstep4
    (by rw [ite_true (by norm_num : (7 / 32 : ℝ) < 9 / 32),
          show (16 : ℝ) * Real.pi * (7 / 32 - 1 / 4) = -(Real.pi / 2) by ring,
          Real.sin_neg, Real.sin_pi_div_two]; ring)
    (by rw [ite_true (by norm_num : (7 / 32 : ℝ) < 9 / 32),
          show (16 : ℝ) * Real.pi * (7 / 32 - 1 / 4) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]; ring)
  have hstep2 := hasDerivAt_ite_lt (c := -7 / 32) hd_ramp1 hstep3
    (by rw [ite_true (by norm_num : (-7 / 32 : ℝ) < 7 / 32),
          show (16 : ℝ) * Real.pi * (-7 / 32 + 1 / 4) = Real.pi / 2 by ring,
          Real.sin_pi_div_two]; ring)
    (by rw [ite_true (by norm_num : (-7 / 32 : ℝ) < 7 / 32),
          show (16 : ℝ) * Real.pi * (-7 / 32 + 1 / 4) = Real.pi / 2 by ring,
          Real.cos_pi_div_two]; ring)
  exact hasDerivAt_ite_lt (c := -9 / 32) (fun z ↦ hasDerivAt_const z 0) hstep2
    (by rw [ite_true (by norm_num : (-9 / 32 : ℝ) < -7 / 32),
          show (16 : ℝ) * Real.pi * (-9 / 32 + 1 / 4) = -(Real.pi / 2) by ring,
          Real.sin_neg, Real.sin_pi_div_two]; ring)
    (by rw [ite_true (by norm_num : (-9 / 32 : ℝ) < -7 / 32),
          show (16 : ℝ) * Real.pi * (-9 / 32 + 1 / 4) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]; ring) y

/-- `lowMachShearProfileDeriv` is globally continuous on $\mathbb{R}$. -/
theorem continuous_lowMachShearProfileDeriv : Continuous lowMachShearProfileDeriv := by
  rw [funext lowMachShearProfileDeriv_def]
  have hc4 := continuous_ite_lt (c := 9 / 32)
    (f := fun z : ℝ ↦ -(8 * Real.pi * Real.cos (16 * Real.pi * (z - 1 / 4)))) (g := fun _ ↦ 0)
    (by fun_prop) continuous_const
    (by rw [show (16 : ℝ) * Real.pi * (9 / 32 - 1 / 4) = Real.pi / 2 by ring,
          Real.cos_pi_div_two]; ring)
  have hc3 := continuous_ite_lt (c := 7 / 32) (f := fun _ ↦ 0) continuous_const hc4
    (by rw [ite_true (by norm_num : (7 / 32 : ℝ) < 9 / 32),
          show (16 : ℝ) * Real.pi * (7 / 32 - 1 / 4) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]; ring)
  have hc2 := continuous_ite_lt (c := -7 / 32)
    (f := fun z : ℝ ↦ 8 * Real.pi * Real.cos (16 * Real.pi * (z + 1 / 4))) (by fun_prop) hc3
    (by rw [ite_true (by norm_num : (-7 / 32 : ℝ) < 7 / 32),
          show (16 : ℝ) * Real.pi * (-7 / 32 + 1 / 4) = Real.pi / 2 by ring,
          Real.cos_pi_div_two]; ring)
  exact continuous_ite_lt (c := -9 / 32) (f := fun _ ↦ 0) continuous_const hc2
    (by rw [ite_true (by norm_num : (-9 / 32 : ℝ) < -7 / 32),
          show (16 : ℝ) * Real.pi * (-9 / 32 + 1 / 4) = -(Real.pi / 2) by ring,
          Real.cos_neg, Real.cos_pi_div_two]; ring)

/-- Two-dimensional scalar vorticity $\omega(x, y) = \partial_x v(x, y) - \partial_y u(x, y)$ of a
primitive Euler field `W : ℝ → ℝ → (Fin 4 → ℝ)` (Sec. 5.3, L1647). -/
def primVorticity2D (W : ℝ → ℝ → (Fin 4 → ℝ)) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ W s y 2) x - deriv (fun s ↦ W x s 1) y

/-- Definitional equation for `primVorticity2D`. -/
theorem primVorticity2D_def (W : ℝ → ℝ → (Fin 4 → ℝ)) (x y : ℝ) :
    primVorticity2D W x y = deriv (fun s ↦ W s y 2) x - deriv (fun s ↦ W x s 1) y := by rfl

/-- Explicit pointwise vorticity formula for `lowMachShearPrim` everywhere on $\mathbb{R}^2$:
$\omega(x, y) = 2\pi \delta M \cos(2\pi x) + 2 M a'(y)$. -/
theorem primVorticity2D_lowMachShearPrim (γ R M δ x y : ℝ) :
    primVorticity2D (lowMachShearPrim γ R M δ) x y =
      2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x) + 2 * M * lowMachShearProfileDeriv y := by
  rw [primVorticity2D_def]
  have hvx : HasDerivAt (fun s ↦ lowMachShearPrim γ R M δ s y 2)
      (2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x)) x := by
    change HasDerivAt (fun s ↦ δ * M * Real.sin (2 * Real.pi * s)) _ x
    have harg : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    convert harg.sin.const_mul (δ * M) using 1; ring
  have huy : HasDerivAt (fun s ↦ lowMachShearPrim γ R M δ x s 1)
      (-(2 * M * lowMachShearProfileDeriv y)) y := by
    change HasDerivAt (fun s ↦ M * (1 - 2 * lowMachShearProfile s)) _ y
    convert (((hasDerivAt_lowMachShearProfile y).const_mul 2).const_sub 1).const_mul M using 1
    ring
  rw [hvx.deriv, huy.deriv, sub_neg_eq_add]

/-- **Vanishing integrated vorticity of `lowMachShearPrim` on $[0, 2] \times [-1 / 2, 1 / 2]$**
(Sec. 5.3, L1647): both iterated domain integrals of `primVorticity2D (lowMachShearPrim γ R M δ)`
over $[0, 2] \times [-1 / 2, 1 / 2]$ equal `0` identically. -/
theorem integral_primVorticity2D_lowMachShearPrim_eq_zero (γ R M δ : ℝ) :
    (∫ x in (0 : ℝ)..2, ∫ y in (-1 / 2 : ℝ)..(1 / 2),
        primVorticity2D (lowMachShearPrim γ R M δ) x y) = 0 ∧
      (∫ y in (-1 / 2 : ℝ)..(1 / 2), ∫ x in (0 : ℝ)..2,
        primVorticity2D (lowMachShearPrim γ R M δ) x y) = 0 := by
  simp_rw [primVorticity2D_lowMachShearPrim]
  have hint_a : ∫ y in (-1 / 2 : ℝ)..(1 / 2), lowMachShearProfileDeriv y = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub' lowMachShearProfile
      (funext fun z ↦ (hasDerivAt_lowMachShearProfile z).deriv)
      (fun z _ ↦ (hasDerivAt_lowMachShearProfile z).differentiableAt)
      continuous_lowMachShearProfileDeriv.continuousOn,
      lowMachShearProfile_half, lowMachShearProfile_neg_half, sub_self]
  have hcos_cont : Continuous (fun x : ℝ ↦ 2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x)) := by
    fun_prop
  have hint_cos : ∫ x in (0 : ℝ)..2, 2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x) = 0 := by
    have hd : ∀ x : ℝ, HasDerivAt (fun s ↦ δ * M * Real.sin (2 * Real.pi * s))
        (2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x)) x := fun x ↦ by
      have harg : HasDerivAt (fun s ↦ 2 * Real.pi * s) (2 * Real.pi) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
      convert harg.sin.const_mul (δ * M) using 1; ring
    rw [intervalIntegral.integral_deriv_eq_sub' (fun s ↦ δ * M * Real.sin (2 * Real.pi * s))
      (funext fun x ↦ (hd x).deriv) (fun x _ ↦ (hd x).differentiableAt) hcos_cont.continuousOn,
      show (2 : ℝ) * Real.pi * 2 = 0 + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]; simp
  constructor
  · have hinner : ∀ x : ℝ, (∫ y in (-1 / 2 : ℝ)..(1 / 2),
        2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x) + 2 * M * lowMachShearProfileDeriv y) =
        2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x) := fun x ↦ by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((continuous_lowMachShearProfileDeriv.const_mul (2 * M)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hint_a, smul_eq_mul]
      ring
    simp_rw [hinner]; exact hint_cos
  · have hinner : ∀ y : ℝ, (∫ x in (0 : ℝ)..2,
        2 * Real.pi * δ * M * Real.cos (2 * Real.pi * x) + 2 * M * lowMachShearProfileDeriv y) =
        4 * M * lowMachShearProfileDeriv y := fun y ↦ by
      rw [intervalIntegral.integral_add (hcos_cont.intervalIntegrable _ _) intervalIntegrable_const,
        hint_cos, intervalIntegral.integral_const, smul_eq_mul]; ring
    simp_rw [hinner]; rw [intervalIntegral.integral_const_mul, hint_a, mul_zero]

/-- Smooth hyperbolic-tangent double shear profile
$B(y) = \tanh(15 y + 7.5) - \tanh(15 y - 7.5)$ for the compressible Kelvin–Helmholtz benchmark
(Sec. 5.4, L1708). -/
def kelvinHelmholtzProfile (y : ℝ) : ℝ := Real.tanh (15 * y + 7.5) - Real.tanh (15 * y - 7.5)

/-- Definitional equation for `kelvinHelmholtzProfile`. -/
theorem kelvinHelmholtzProfile_def (y : ℝ) :
    kelvinHelmholtzProfile y = Real.tanh (15 * y + 7.5) - Real.tanh (15 * y - 7.5) := by rfl

/-- Initial primitive state of the compressible Kelvin–Helmholtz configuration on $[-1, 1]^2$
(Sec. 5.4, L1711–1716): $\rho = \frac{1}{2} + \frac{3}{4} B(y)$, $u = \frac{1}{2}(B(y) - 1)$,
$v = \frac{1}{10} \sin(2\pi x)$, $p = 1$. -/
def kelvinHelmholtzPrim (x y : ℝ) : Fin 4 → ℝ :=
  let B := kelvinHelmholtzProfile y
  ![1 / 2 + (3 / 4) * B, (1 / 2) * (B - 1), (1 / 10) * Real.sin (2 * Real.pi * x), 1]

/-- Definitional equation for `kelvinHelmholtzPrim`. -/
theorem kelvinHelmholtzPrim_def (x y : ℝ) :
    kelvinHelmholtzPrim x y =
      let B := kelvinHelmholtzProfile y
      ![1 / 2 + (3 / 4) * B, (1 / 2) * (B - 1), (1 / 10) * Real.sin (2 * Real.pi * x), 1] := by
  rfl

/-- Strict bounds $0 < B(y) < 2$ for `kelvinHelmholtzProfile` everywhere on $\mathbb{R}$. -/
theorem kelvinHelmholtzProfile_bounds (y : ℝ) :
    0 < kelvinHelmholtzProfile y ∧ kelvinHelmholtzProfile y < 2 := by
  rw [kelvinHelmholtzProfile_def]
  have hlt : Real.tanh (15 * y - 7.5) < Real.tanh (15 * y + 7.5) :=
    Real.tanh_strictMono (by linarith)
  have h1 : 0 < 1 - Real.tanh (15 * y + 7.5) := by
    rw [Real.one_sub_tanh]; exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
  have h2 : 0 < 1 + Real.tanh (15 * y - 7.5) := by
    rw [Real.one_add_tanh]; exact div_pos (Real.exp_pos _) (Real.cosh_pos _)
  exact ⟨by linarith, by linarith⟩

/-- Even reflection symmetry $B(-y) = B(y)$ of `kelvinHelmholtzProfile`. -/
theorem kelvinHelmholtzProfile_neg (y : ℝ) :
    kelvinHelmholtzProfile (-y) = kelvinHelmholtzProfile y := by
  rw [kelvinHelmholtzProfile_def, kelvinHelmholtzProfile_def,
    show 15 * -y + (7.5 : ℝ) = -(15 * y - 7.5) by ring,
    show 15 * -y - (7.5 : ℝ) = -(15 * y + 7.5) by ring, Real.tanh_neg, Real.tanh_neg]
  ring

/-- **Strict density bounds and physical admissibility of `kelvinHelmholtzPrim`**: everywhere on
$\mathbb{R}^2$, $1 / 2 < \rho(x, y) < 2$, $p(x, y) = 1$, and `IsPhysicalPrim2D γ` holds for every
`1 < γ` (Sec. 5.4, L1711–1716). -/
theorem isPhysicalPrim2D_kelvinHelmholtzPrim {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    (1 / 2 : ℝ) < kelvinHelmholtzPrim x y 0 ∧ kelvinHelmholtzPrim x y 0 < 2 ∧
      kelvinHelmholtzPrim x y 3 = 1 ∧ IsPhysicalPrim2D γ (kelvinHelmholtzPrim x y) := by
  rcases kelvinHelmholtzProfile_bounds y with ⟨hB0, hB2⟩
  have hρ_low : (1 / 2 : ℝ) < kelvinHelmholtzPrim x y 0 := by
    change (1 / 2 : ℝ) < 1 / 2 + (3 / 4) * kelvinHelmholtzProfile y; linarith
  have hρ_high : kelvinHelmholtzPrim x y 0 < 2 := by
    change 1 / 2 + (3 / 4) * kelvinHelmholtzProfile y < 2; linarith
  rw [isPhysicalPrim2D_iff]
  exact ⟨hρ_low, hρ_high, rfl, hγ, by linarith, zero_lt_one⟩

/-- Spatial $x$-periodicity with period $1$ (and hence period $2$ across $[-1, 1]$) and top-bottom
$y = \pm 1$ boundary matching of `kelvinHelmholtzPrim` (Sec. 5.4, L1705–1716). -/
theorem kelvinHelmholtzPrim_periodic (x y : ℝ) :
    kelvinHelmholtzPrim (x + 1) y = kelvinHelmholtzPrim x y ∧
      kelvinHelmholtzPrim (x + 2) y = kelvinHelmholtzPrim x y ∧
      kelvinHelmholtzPrim x (-1) = kelvinHelmholtzPrim x 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [kelvinHelmholtzPrim_def,
      show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + (1 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  · simp only [kelvinHelmholtzPrim_def,
      show 2 * Real.pi * (x + 2) = 2 * Real.pi * x + (2 : ℤ) * (2 * Real.pi) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
  · simp only [kelvinHelmholtzPrim_def, kelvinHelmholtzProfile_neg]

end ShearAndKelvinHelmholtz

end Papers.arxiv_2605_12915

end
