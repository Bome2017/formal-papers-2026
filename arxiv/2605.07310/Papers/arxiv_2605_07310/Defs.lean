module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.PDE.Wave.DAlembert
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Definitions for 1D Semilinear Wave Equations with Spatial-Derivative Nonlinearity

Core mathematical definitions and basic weight estimates for the Cauchy problem
$$u_{tt} - u_{xx} = \frac{|u_x|^p}{\langle x \rangle^a} \quad \text{in } \mathbb{R} \times (0, T),$$
with initial data $u(x,0) = \varepsilon f(x)$, $u_t(x,0) = \varepsilon g(x)$, where $p > 1$,
$a \in \mathbb{R}$, $\varepsilon > 0$, and $\langle x \rangle = (1 + x^2)^{1/2}$.

## Main declarations

- `japaneseWeight`: spatial weight $\langle x \rangle^a = (1 + x^2)^{a/2}$.
- `freeWave1D` (built on `TauCeti.PDE.dAlembert`) and its derivatives `freeWave1D_t`,
  `freeWave1D_x`, `freeWave1D_tx`, `freeWave1D_tt`, `freeWave1D_xx`: d'Alembert free-wave
  solution $u^0$ and partial derivatives.
- `duhamelWave1D`, `duhamelWave1DDeriv`, `duhamelWave1DConjDeriv`: 1D Duhamel integral operator
  $L_a$ and its characteristic derivative operators $L_a'$, $\overline{L_a'}$.
- `aprioriFactor`: growth factor $E(T)$ appearing in the a priori estimate.
- `testPhi`, `testPsi`: exponential test functions $\phi(x) = e^x + e^{-x}$ and
  $\psi(x) = -e^x + e^{-x}$.
- `HasCompactInitialData`: regularity and support assumptions $(f, g) \in C_0^2(\mathbb{R}) \times
  C_0^1(\mathbb{R})$ with $\mathrm{supp}\, f, \mathrm{supp}\, g \subset [-R, R]$, $R \ge 1$.
- `IsClassicalSolution`: classical $C^2$ solution predicate on $\mathbb{R} \times [0, T)$.
- `lifespan`: maximal existence time $T(\varepsilon) \in [0, \infty]$.

## Source correspondence

- `arXiv:2605.07310`, Section 1: `IsClassicalSolution`, `lifespan`.
- `arXiv:2605.07310`, Section 2:
  `HasCompactInitialData`, `freeWave1D`, `duhamelWave1D`.
- `arXiv:2605.07310`, Section 4: `testPhi`, `testPsi`.
- `arXiv:2605.07310`, Section 5: `freeWave1D_t`, `freeWave1D_x`,
  `freeWave1D_tx`, `freeWave1D_tt`, `freeWave1D_xx`, `duhamelWave1DDeriv`,
  `duhamelWave1DConjDeriv`, `aprioriFactor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_07310

open Set MeasureTheory intervalIntegral
open scoped ENNReal

/-- Spatial weight $\langle x \rangle^a = (1 + x^2)^{a/2}$. -/
noncomputable def japaneseWeight (a x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (a / 2)

lemma japaneseWeight_def (a x : ℝ) :
    japaneseWeight a x = (1 + x ^ 2) ^ (a / 2) := by
  rfl

@[simp]
lemma japaneseWeight_zero (x : ℝ) : japaneseWeight 0 x = 1 := by
  simp [japaneseWeight]

lemma japaneseWeight_pos (a x : ℝ) : 0 < japaneseWeight a x := by
  rw [japaneseWeight_def]
  exact Real.rpow_pos_of_pos (by positivity) _

lemma japaneseWeight_nonneg (a x : ℝ) : 0 ≤ japaneseWeight a x :=
  (japaneseWeight_pos a x).le

@[simp]
lemma japaneseWeight_neg_arg (a x : ℝ) :
    japaneseWeight a (-x) = japaneseWeight a x := by
  simp [japaneseWeight]

lemma japaneseWeight_neg_exp (a x : ℝ) :
    japaneseWeight (-a) x = (japaneseWeight a x)⁻¹ := by
  rw [japaneseWeight_def, japaneseWeight_def]
  have h1 : (-a) / 2 = -(a / 2) := by ring
  rw [h1, Real.rpow_neg (by positivity)]

lemma japaneseWeight_mul_exp (a b x : ℝ) :
    japaneseWeight (a + b) x = japaneseWeight a x * japaneseWeight b x := by
  rw [japaneseWeight_def, japaneseWeight_def, japaneseWeight_def]
  have h1 : (a + b) / 2 = a / 2 + b / 2 := by ring
  rw [h1, Real.rpow_add (by positivity)]

/-- Weight absorption bound $|x| \langle x \rangle^{-(a+2)} \le \frac{1}{2} \langle x \rangle^{-a}$
for all $a, x \in \mathbb{R}$. -/
lemma abs_mul_japaneseWeight_neg_add_two_le (a x : ℝ) :
    |x| * japaneseWeight (-(a + 2)) x ≤ (1 / 2) * japaneseWeight (-a) x := by
  have h1 : -(a + 2) = -a + (-2) := by ring
  rw [h1, japaneseWeight_mul_exp, japaneseWeight_def (-2) x]
  have h2 : (-2 : ℝ) / 2 = -1 := by norm_num
  rw [h2, Real.rpow_neg_one]
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hhalf : |x| * (1 + x ^ 2)⁻¹ ≤ 1 / 2 := by
    rw [mul_inv_le_iff₀ hpos]
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hw : 0 ≤ japaneseWeight (-a) x := japaneseWeight_nonneg (-a) x
  calc |x| * (japaneseWeight (-a) x * (1 + x ^ 2)⁻¹)
    _ = (|x| * (1 + x ^ 2)⁻¹) * japaneseWeight (-a) x := by ring
    _ ≤ (1 / 2) * japaneseWeight (-a) x := mul_le_mul_of_nonneg_right hhalf hw

/-- Comparison between $\langle x \rangle^{-a}$ and $s^{-a}$ for $s \ge 1$ and
$x \in [s + R_0, s + R]$ with $0 < R_0 < R$. -/
lemma japaneseWeight_neg_bounds_on_strip {a R₀ R s x : ℝ}
    (hR₀ : 0 < R₀) (hs : 1 ≤ s) (hx₁ : s + R₀ ≤ x) (hx₂ : x ≤ s + R) :
    min ((2 * (R + 1)) ^ (-a)) 1 * s ^ (-a) ≤ japaneseWeight (-a) x ∧
      japaneseWeight (-a) x ≤ max ((2 * (R + 1)) ^ (-a)) 1 * s ^ (-a) := by
  have hs_pos : 0 < s := by linarith
  have hR : 0 < R := by linarith
  have hlow : s ^ 2 ≤ 1 + x ^ 2 := by nlinarith
  have hhigh : 1 + x ^ 2 ≤ (2 * (R + 1)) ^ 2 * s ^ 2 := by
    have hx_le : x ≤ (R + 1) * s := by nlinarith
    have hx2 : x ^ 2 ≤ ((R + 1) * s) ^ 2 := sq_le_sq' (by nlinarith) hx_le
    nlinarith [sq_nonneg s]
  have hbase_le :
      (2 * (R + 1)) ^ (-a) * s ^ (-a) = ((2 * (R + 1)) ^ 2 * s ^ 2) ^ ((-a) / 2) := by
    rw [Real.mul_rpow (sq_nonneg (2 * (R + 1))) (sq_nonneg s)]
    have hA : ((2 * (R + 1)) ^ 2) ^ ((-a) / 2) = (2 * (R + 1)) ^ (-a) := by
      rw [← Real.rpow_natCast (2 * (R + 1)) 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hS : (s ^ 2) ^ ((-a) / 2) = s ^ (-a) := by
      rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
      congr 1; ring
    rw [hA, hS]
  have hbase_ge : s ^ (-a) = (s ^ 2) ^ ((-a) / 2) := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le]
    congr 1; ring
  have hspow : 0 ≤ s ^ (-a) := Real.rpow_nonneg hs_pos.le _
  rw [japaneseWeight_def]
  by_cases ha : 0 ≤ -a
  · have h1 : (s ^ 2) ^ ((-a) / 2) ≤ (1 + x ^ 2) ^ ((-a) / 2) :=
      Real.rpow_le_rpow (by positivity) hlow (by linarith)
    have h2 : (1 + x ^ 2) ^ ((-a) / 2) ≤ ((2 * (R + 1)) ^ 2 * s ^ 2) ^ ((-a) / 2) :=
      Real.rpow_le_rpow (by positivity) hhigh (by linarith)
    refine ⟨?_, ?_⟩
    · calc min ((2 * (R + 1)) ^ (-a)) 1 * s ^ (-a)
        _ ≤ 1 * s ^ (-a) := mul_le_mul_of_nonneg_right (min_le_right _ _) hspow
        _ = (s ^ 2) ^ ((-a) / 2) := by linarith [hbase_ge]
        _ ≤ (1 + x ^ 2) ^ ((-a) / 2) := h1
    · calc (1 + x ^ 2) ^ ((-a) / 2)
        _ ≤ ((2 * (R + 1)) ^ 2 * s ^ 2) ^ ((-a) / 2) := h2
        _ = (2 * (R + 1)) ^ (-a) * s ^ (-a) := hbase_le.symm
        _ ≤ max ((2 * (R + 1)) ^ (-a)) 1 * s ^ (-a) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hspow
  · push Not at ha
    have h1 : ((2 * (R + 1)) ^ 2 * s ^ 2) ^ ((-a) / 2) ≤ (1 + x ^ 2) ^ ((-a) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hhigh (by linarith)
    have h2 : (1 + x ^ 2) ^ ((-a) / 2) ≤ (s ^ 2) ^ ((-a) / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
    refine ⟨?_, ?_⟩
    · calc min ((2 * (R + 1)) ^ (-a)) 1 * s ^ (-a)
        _ ≤ (2 * (R + 1)) ^ (-a) * s ^ (-a) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hspow
        _ = ((2 * (R + 1)) ^ 2 * s ^ 2) ^ ((-a) / 2) := hbase_le
        _ ≤ (1 + x ^ 2) ^ ((-a) / 2) := h1
    · calc (1 + x ^ 2) ^ ((-a) / 2)
        _ ≤ (s ^ 2) ^ ((-a) / 2) := h2
        _ = 1 * s ^ (-a) := by linarith [hbase_ge]
        _ ≤ max ((2 * (R + 1)) ^ (-a)) 1 * s ^ (-a) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hspow

/-- Critical-case lower bound $\langle y \rangle^{-1} \ge \frac{R_0}{2R} (s + R_0)^{-1}$ for
$0 \le s$, $1/2 < R_0 < R$, $1 \le R$, and $y \in [s + R_0, s + R]$. -/
lemma japaneseWeight_neg_one_ge_on_strip {R₀ R s y : ℝ}
    (hR₀ : 1 / 2 < R₀) (hR₀R : R₀ < R) (hR : 1 ≤ R) (hs : 0 ≤ s)
    (hy₁ : s + R₀ ≤ y) (hy₂ : y ≤ s + R) :
    (R₀ / (2 * R)) * (s + R₀)⁻¹ ≤ japaneseWeight (-1) y := by
  have h1y2 : 1 + y ^ 2 ≤ (1 + s + R) ^ 2 := by
    have hy2' : y ^ 2 ≤ (s + R) ^ 2 := sq_le_sq' (by linarith) hy₂
    nlinarith
  have h_jw : japaneseWeight (-1) y = ((1 + y ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by
    rw [japaneseWeight_neg_exp, japaneseWeight_def]
  have h_sqrt_le : (1 + y ^ 2) ^ ((1 : ℝ) / 2) ≤ 1 + s + R := by
    calc (1 + y ^ 2) ^ ((1 : ℝ) / 2)
      _ ≤ ((1 + s + R) ^ 2) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow (by positivity) h1y2 (by positivity)
      _ = 1 + s + R := by
        rw [← Real.rpow_natCast (1 + s + R) 2, ← Real.rpow_mul (by linarith)]
        norm_num
  have h_lin : (R₀ / (2 * R)) * (1 + s + R) ≤ s + R₀ := by
    have h2R : 0 < 2 * R := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h2R]
    nlinarith
  have hsR₀ : 0 < s + R₀ := by linarith
  have h1sR : 0 < 1 + s + R := by linarith
  rw [h_jw]
  calc (R₀ / (2 * R)) * (s + R₀)⁻¹
    _ ≤ (R₀ / (2 * R)) * ((R₀ / (2 * R)) * (1 + s + R))⁻¹ := by gcongr
    _ = (1 + s + R)⁻¹ := by
      have hpos : 0 < R₀ / (2 * R) := by positivity
      field_simp [hpos.ne', h1sR.ne']
    _ ≤ ((1 + y ^ 2) ^ ((1 : ℝ) / 2))⁻¹ := by gcongr

/-- Spatial-shift weight comparison $\langle x + \delta \rangle^{-a} \ge
(2 (1 + \delta^2))^{-|a|/2} \langle x \rangle^{-a}$. -/
lemma japaneseWeight_neg_shift_ge (a δ x : ℝ) :
    (2 * (1 + δ ^ 2)) ^ (-|a| / 2) * japaneseWeight (-a) x ≤ japaneseWeight (-a) (x + δ) := by
  have hc : 0 < 2 * (1 + δ ^ 2) := by positivity
  have hquad1 : 1 + (x + δ) ^ 2 ≤ 2 * (1 + δ ^ 2) * (1 + x ^ 2) := by
    nlinarith [sq_nonneg (x - δ), sq_nonneg (x * δ)]
  have hquad2 : 1 + x ^ 2 ≤ 2 * (1 + δ ^ 2) * (1 + (x + δ) ^ 2) := by
    calc 1 + x ^ 2 = 1 + ((x + δ) + (-δ)) ^ 2 := by ring
      _ ≤ 2 * (1 + (-δ) ^ 2) * (1 + (x + δ) ^ 2) := by
        nlinarith [sq_nonneg ((x + δ) - (-δ)), sq_nonneg ((x + δ) * (-δ))]
      _ = 2 * (1 + δ ^ 2) * (1 + (x + δ) ^ 2) := by ring
  rw [japaneseWeight_def, japaneseWeight_def]
  by_cases ha : 0 ≤ a
  · have habs : |a| = a := abs_of_nonneg ha
    rw [habs]
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) hquad1 (by linarith : (-a) / 2 ≤ 0)
    rw [Real.mul_rpow hc.le (by positivity)] at hpow
    exact hpow
  · push Not at ha
    have habs : |a| = -a := abs_of_neg ha
    rw [habs, neg_neg]
    have hpow := Real.rpow_le_rpow (by positivity) hquad2 (by linarith : 0 ≤ (-a) / 2)
    rw [Real.mul_rpow hc.le (by positivity)] at hpow
    have hinv : (2 * (1 + δ ^ 2)) ^ (a / 2) * (2 * (1 + δ ^ 2)) ^ ((-a) / 2) = 1 := by
      rw [← Real.rpow_add hc]
      have h0 : a / 2 + (-a) / 2 = 0 := by ring
      rw [h0, Real.rpow_zero]
    calc (2 * (1 + δ ^ 2)) ^ (a / 2) * (1 + x ^ 2) ^ ((-a) / 2)
      _ ≤ (2 * (1 + δ ^ 2)) ^ (a / 2) *
            ((2 * (1 + δ ^ 2)) ^ ((-a) / 2) * (1 + (x + δ) ^ 2) ^ ((-a) / 2)) :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hc.le _)
      _ = ((2 * (1 + δ ^ 2)) ^ (a / 2) * (2 * (1 + δ ^ 2)) ^ ((-a) / 2)) *
            (1 + (x + δ) ^ 2) ^ ((-a) / 2) := by ring
      _ = (1 + (x + δ) ^ 2) ^ ((-a) / 2) := by rw [hinv, one_mul]

/-- Comparison $(1 + |x|)^2 / 2 \le 1 + x^2 \le (1 + |x|)^2$, giving a two-sided bound between
$\langle x \rangle^\beta$ and $(1 + |x|)^\beta$. -/
lemma japaneseWeight_le_one_add_abs_pow (β x : ℝ) :
    japaneseWeight β x ≤ max (2 ^ (-β / 2)) 1 * (1 + |x|) ^ β := by
  have h1 : 0 < 1 + |x| := by positivity
  have hlow : (1 + |x|) ^ 2 / 2 ≤ 1 + x ^ 2 := by
    nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have hhigh : 1 + x ^ 2 ≤ (1 + |x|) ^ 2 := by
    nlinarith [abs_nonneg x, sq_abs x]
  have hsq : ((1 + |x|) ^ 2) ^ (β / 2) = (1 + |x|) ^ β := by
    rw [← Real.rpow_natCast (1 + |x|) 2, ← Real.rpow_mul h1.le]
    congr 1; ring
  rw [japaneseWeight_def]
  by_cases hβ : 0 ≤ β
  · calc (1 + x ^ 2) ^ (β / 2)
      _ ≤ ((1 + |x|) ^ 2) ^ (β / 2) :=
        Real.rpow_le_rpow (by positivity) hhigh (by linarith)
      _ = 1 * (1 + |x|) ^ β := by rw [hsq, one_mul]
      _ ≤ max (2 ^ (-β / 2)) 1 * (1 + |x|) ^ β :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg h1.le _)
  · push Not at hβ
    have hdiv : ((1 + |x|) ^ 2 / 2) ^ (β / 2) = 2 ^ (-β / 2) * (1 + |x|) ^ β := by
      rw [Real.div_rpow (sq_nonneg _) (by positivity), hsq, div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), neg_div, mul_comm]
    calc (1 + x ^ 2) ^ (β / 2)
      _ ≤ ((1 + |x|) ^ 2 / 2) ^ (β / 2) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hlow (by linarith)
      _ = 2 ^ (-β / 2) * (1 + |x|) ^ β := hdiv
      _ ≤ max (2 ^ (-β / 2)) 1 * (1 + |x|) ^ β :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg h1.le _)

/-- d'Alembert free-wave solution $u^0(x,t) = \frac{1}{2}(f(x+t) + f(x-t)) +
\frac{1}{2} \int_{x-t}^{x+t} g(y)\,dy$, defined via `TauCeti.PDE.dAlembert`. -/
noncomputable def freeWave1D (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  TauCeti.PDE.dAlembert f g t x

lemma freeWave1D_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D f g x t = TauCeti.PDE.dAlembert f g t x := by
  rfl

lemma freeWave1D_eq (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D f g x t =
      (f (x + t) + f (x - t)) / 2 + (∫ y in (x - t)..(x + t), g y) / 2 := by
  rw [freeWave1D_def, TauCeti.PDE.dAlembert_def]
  simp only [smul_eq_mul]
  ring

@[simp]
lemma freeWave1D_zero (f g : ℝ → ℝ) (x : ℝ) : freeWave1D f g x 0 = f x := by
  rw [freeWave1D_def, TauCeti.PDE.dAlembert_time_zero]

/-- Time derivative $u^0_t(x,t) = \frac{1}{2}(f'(x+t) - f'(x-t) + g(x+t) + g(x-t))$. -/
noncomputable def freeWave1D_t (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)) / 2

lemma freeWave1D_t_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D_t f g x t = (deriv f (x + t) - deriv f (x - t) + g (x + t) + g (x - t)) / 2 := by
  rfl

/-- Spatial derivative $u^0_x(x,t) = \frac{1}{2}(f'(x+t) + f'(x-t) + g(x+t) - g(x-t))$. -/
noncomputable def freeWave1D_x (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)) / 2

lemma freeWave1D_x_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D_x f g x t = (deriv f (x + t) + deriv f (x - t) + g (x + t) - g (x - t)) / 2 := by
  rfl

/-- Mixed second derivative
$u^0_{tx}(x,t) = \frac{1}{2}(f''(x+t) - f''(x-t) + g'(x+t) + g'(x-t))$. -/
noncomputable def freeWave1D_tx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) + deriv g (x + t) + deriv g (x - t)) / 2

lemma freeWave1D_tx_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D_tx f g x t =
      (deriv (deriv f) (x + t) - deriv (deriv f) (x - t) +
        deriv g (x + t) + deriv g (x - t)) / 2 := by
  rfl

/-- Second time derivative
$u^0_{tt}(x,t) = \frac{1}{2}(f''(x+t) + f''(x-t) + g'(x+t) - g'(x-t))$. -/
noncomputable def freeWave1D_tt (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) + deriv g (x + t) - deriv g (x - t)) / 2

lemma freeWave1D_tt_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D_tt f g x t =
      (deriv (deriv f) (x + t) + deriv (deriv f) (x - t) +
        deriv g (x + t) - deriv g (x - t)) / 2 := by
  rfl

/-- Second spatial derivative $u^0_{xx}(x,t) = u^0_{tt}(x,t)$. -/
noncomputable def freeWave1D_xx (f g : ℝ → ℝ) (x t : ℝ) : ℝ :=
  freeWave1D_tt f g x t

lemma freeWave1D_xx_def (f g : ℝ → ℝ) (x t : ℝ) :
    freeWave1D_xx f g x t = freeWave1D_tt f g x t := by
  rfl

lemma hasDerivAt_freeWave1D_time {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (x t : ℝ) : HasDerivAt (fun s ↦ freeWave1D f g x s) (freeWave1D_t f g x t) t := by
  have h := TauCeti.PDE.hasDerivAt_dAlembert_time hf hg t x
  have hfun : (fun s ↦ freeWave1D f g x s) = fun s ↦ TauCeti.PDE.dAlembert f g s x := by
    ext s; exact freeWave1D_def f g x s
  rw [hfun, freeWave1D_t_def]
  convert h using 1
  simp only [smul_eq_mul]
  ring

lemma hasDerivAt_freeWave1D_space {f g : ℝ → ℝ} (hf : Differentiable ℝ f) (hg : Continuous g)
    (x t : ℝ) : HasDerivAt (fun y ↦ freeWave1D f g y t) (freeWave1D_x f g x t) x := by
  have h := TauCeti.PDE.hasDerivAt_dAlembert_space hf hg t x
  have hfun : (fun y ↦ freeWave1D f g y t) = TauCeti.PDE.dAlembert f g t := by
    ext y; exact freeWave1D_def f g y t
  rw [hfun, freeWave1D_x_def]
  convert h using 1
  simp only [smul_eq_mul]
  ring

lemma contDiff_freeWave1D {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 2 (Function.uncurry (freeWave1D f g)) := by
  have h := TauCeti.PDE.contDiff_dAlembert hf hg
  have hswap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (p.2, p.1)) :=
    contDiff_snd.prodMk contDiff_fst
  have hfun : Function.uncurry (freeWave1D f g) =
      Function.uncurry (TauCeti.PDE.dAlembert f g) ∘ (fun p : ℝ × ℝ ↦ (p.2, p.1)) := by
    ext ⟨x, t⟩; exact freeWave1D_def f g x t
  rw [hfun]
  exact h.comp hswap

/-- 1D Duhamel integral operator
$L_a(v)(x,t) = \frac{1}{2} \int_0^t ds \int_{x-t+s}^{x+t-s} \frac{v(y,s)}{(1+y^2)^{a/2}}\,dy$. -/
noncomputable def duhamelWave1D (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v y s * japaneseWeight (-a) y) / 2

lemma duhamelWave1D_def (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWave1D a v x t =
      (∫ s in (0 : ℝ)..t, ∫ y in (x - t + s)..(x + t - s), v y s * japaneseWeight (-a) y) / 2 := by
  rfl

@[simp]
lemma duhamelWave1D_zero (a : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) : duhamelWave1D a v x 0 = 0 := by
  simp [duhamelWave1D]

/-- Characteristic time-derivative operator
$L_a'(v)(x,t) = \frac{1}{2} \int_0^t \left(\frac{v(x+t-s,s)}{\langle x+t-s \rangle^a} +
\frac{v(x-t+s,s)}{\langle x-t+s \rangle^a}\right)\,ds$. -/
noncomputable def duhamelWave1DDeriv (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, v (x + t - s) s * japaneseWeight (-a) (x + t - s)) / 2 +
    (∫ s in (0 : ℝ)..t, v (x - t + s) s * japaneseWeight (-a) (x - t + s)) / 2

lemma duhamelWave1DDeriv_def (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWave1DDeriv a v x t =
      (∫ s in (0 : ℝ)..t, v (x + t - s) s * japaneseWeight (-a) (x + t - s)) / 2 +
        (∫ s in (0 : ℝ)..t, v (x - t + s) s * japaneseWeight (-a) (x - t + s)) / 2 := by
  rfl

@[simp]
lemma duhamelWave1DDeriv_zero (a : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelWave1DDeriv a v x 0 = 0 := by
  simp [duhamelWave1DDeriv]

/-- Characteristic space-derivative operator
$\overline{L_a'}(v)(x,t) = \frac{1}{2} \int_0^t \left(\frac{v(x+t-s,s)}{\langle x+t-s \rangle^a} -
\frac{v(x-t+s,s)}{\langle x-t+s \rangle^a}\right)\,ds$. -/
noncomputable def duhamelWave1DConjDeriv (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, v (x + t - s) s * japaneseWeight (-a) (x + t - s)) / 2 -
    (∫ s in (0 : ℝ)..t, v (x - t + s) s * japaneseWeight (-a) (x - t + s)) / 2

lemma duhamelWave1DConjDeriv_def (a : ℝ) (v : ℝ → ℝ → ℝ) (x t : ℝ) :
    duhamelWave1DConjDeriv a v x t =
      (∫ s in (0 : ℝ)..t, v (x + t - s) s * japaneseWeight (-a) (x + t - s)) / 2 -
        (∫ s in (0 : ℝ)..t, v (x - t + s) s * japaneseWeight (-a) (x - t + s)) / 2 := by
  rfl

@[simp]
lemma duhamelWave1DConjDeriv_zero (a : ℝ) (v : ℝ → ℝ → ℝ) (x : ℝ) :
    duhamelWave1DConjDeriv a v x 0 = 0 := by
  simp [duhamelWave1DConjDeriv]

/-- A priori growth factor $E(T)$ appearing in the weighted characteristic integral bound:
$(T + 2R)^{1-a}$ if $a < 1$, $\log(T + 2R)$ if $a = 1$, and $1$ if $a > 1$. -/
noncomputable def aprioriFactor (a R T : ℝ) : ℝ :=
  if a < 1 then (T + 2 * R) ^ (1 - a)
  else if a = 1 then Real.log (T + 2 * R)
  else 1

lemma aprioriFactor_def (a R T : ℝ) :
    aprioriFactor a R T =
      if a < 1 then (T + 2 * R) ^ (1 - a)
      else if a = 1 then Real.log (T + 2 * R)
      else 1 := by
  rfl

lemma aprioriFactor_of_lt_one {a : ℝ} (ha : a < 1) (R T : ℝ) :
    aprioriFactor a R T = (T + 2 * R) ^ (1 - a) := by
  rw [aprioriFactor_def]
  simp [ha]

lemma aprioriFactor_of_eq_one (R T : ℝ) :
    aprioriFactor 1 R T = Real.log (T + 2 * R) := by
  rw [aprioriFactor_def]
  simp

lemma aprioriFactor_of_gt_one {a : ℝ} (ha : 1 < a) (R T : ℝ) :
    aprioriFactor a R T = 1 := by
  rw [aprioriFactor_def]
  have h1 : ¬ a < 1 := not_lt.mpr ha.le
  have h2 : a ≠ 1 := ha.ne'
  simp [h1, h2]

lemma aprioriFactor_pos {a R T : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T) :
    0 < aprioriFactor a R T := by
  rw [aprioriFactor_def]
  split_ifs with h1 h2
  · exact Real.rpow_pos_of_pos (by linarith) _
  · exact Real.log_pos (by linarith)
  · positivity

/-- Even exponential test function $\phi(x) = e^x + e^{-x}$. -/
noncomputable def testPhi (x : ℝ) : ℝ :=
  Real.exp x + Real.exp (-x)

lemma testPhi_def (x : ℝ) : testPhi x = Real.exp x + Real.exp (-x) := by
  rfl

lemma testPhi_pos (x : ℝ) : 0 < testPhi x := by
  rw [testPhi_def]; positivity

/-- Odd exponential test function $\psi(x) = -e^x + e^{-x}$. -/
noncomputable def testPsi (x : ℝ) : ℝ :=
  -Real.exp x + Real.exp (-x)

lemma testPsi_def (x : ℝ) : testPsi x = -Real.exp x + Real.exp (-x) := by
  rfl

lemma hasDerivAt_testPhi (x : ℝ) : HasDerivAt testPhi (-testPsi x) x := by
  have h : testPhi = fun y ↦ Real.exp y + Real.exp (-y) := by
    ext y; exact testPhi_def y
  rw [h, testPsi_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y) (Real.exp x) x := Real.hasDerivAt_exp x
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  convert h1.add h2 using 1
  ring

lemma hasDerivAt_testPsi (x : ℝ) : HasDerivAt testPsi (-testPhi x) x := by
  have h : testPsi = fun y ↦ -Real.exp y + Real.exp (-y) := by
    ext y; exact testPsi_def y
  rw [h, testPhi_def]
  have h1 : HasDerivAt (fun y : ℝ ↦ -Real.exp y) (-Real.exp x) x :=
    (Real.hasDerivAt_exp x).neg
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  convert h1.add h2 using 1
  ring

lemma abs_testPsi_le_testPhi (x : ℝ) : |testPsi x| ≤ testPhi x := by
  rw [testPsi_def, testPhi_def, abs_le]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

/-- Standing regularity and compact-support condition on initial data:
$(f, g) \in C_0^2(\mathbb{R}) \times C_0^1(\mathbb{R})$ with
$\mathrm{supp}\, f, \mathrm{supp}\, g \subset [-R, R]$ and $R \ge 1$. -/
structure HasCompactInitialData (f g : ℝ → ℝ) (R : ℝ) : Prop where
  one_le_R : 1 ≤ R
  contDiff_f : ContDiff ℝ 2 f
  contDiff_g : ContDiff ℝ 1 g
  supp_f : tsupport f ⊆ Icc (-R) R
  supp_g : tsupport g ⊆ Icc (-R) R

lemma HasCompactInitialData.f_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x : ℝ}
    (h : HasCompactInitialData f g R) (hx : R < |x|) : f x = 0 := by
  by_contra hfx
  have hx_mem : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hfx)
  have hx_icc := h.supp_f hx_mem
  rw [lt_abs] at hx
  rcases hx with hx | hx <;> linarith [hx_icc.1, hx_icc.2]

lemma HasCompactInitialData.g_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x : ℝ}
    (h : HasCompactInitialData f g R) (hx : R < |x|) : g x = 0 := by
  by_contra hgx
  have hx_mem : x ∈ tsupport g := subset_tsupport g (Function.mem_support.mpr hgx)
  have hx_icc := h.supp_g hx_mem
  rw [lt_abs] at hx
  rcases hx with hx | hx <;> linarith [hx_icc.1, hx_icc.2]

private lemma deriv_eq_zero_of_eq_zero_abs_gt {φ : ℝ → ℝ} {R x : ℝ}
    (hφ : ∀ y, R < |y| → φ y = 0) (hx : R < |x|) : deriv φ x = 0 := by
  have hev : φ =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
    have hopen : IsOpen {y : ℝ | R < |y|} := isOpen_lt continuous_const continuous_abs
    filter_upwards [hopen.mem_nhds hx] with y hy
    exact hφ y hy
  rw [hev.deriv_eq, deriv_const]

lemma HasCompactInitialData.deriv_f_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x : ℝ}
    (h : HasCompactInitialData f g R) (hx : R < |x|) : deriv f x = 0 :=
  deriv_eq_zero_of_eq_zero_abs_gt (fun _ hy ↦ h.f_eq_zero_of_abs_gt hy) hx

lemma HasCompactInitialData.deriv_deriv_f_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x : ℝ}
    (h : HasCompactInitialData f g R) (hx : R < |x|) : deriv (deriv f) x = 0 :=
  deriv_eq_zero_of_eq_zero_abs_gt (fun _ hy ↦ h.deriv_f_eq_zero_of_abs_gt hy) hx

lemma HasCompactInitialData.deriv_g_eq_zero_of_abs_gt {f g : ℝ → ℝ} {R x : ℝ}
    (h : HasCompactInitialData f g R) (hx : R < |x|) : deriv g x = 0 :=
  deriv_eq_zero_of_eq_zero_abs_gt (fun _ hy ↦ h.g_eq_zero_of_abs_gt hy) hx

/-- Classical $C^2$ solution of the 1D semilinear wave Cauchy problem
$$u_{tt} - u_{xx} = \frac{|u_x|^p}{\langle x \rangle^a} \quad \text{on } \mathbb{R} \times [0, T),$$
with $u(x,0) = \varepsilon f(x)$ and $u_t(x,0) = \varepsilon g(x)$. -/
structure IsClassicalSolution (p a ε T : ℝ) (f g : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  contDiffOn_u : ContDiffOn ℝ 2 (Function.uncurry u) (univ ×ˢ Ico 0 T)
  pde : ∀ x : ℝ, ∀ t ∈ Ioo 0 T,
    deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x =
      |deriv (fun y ↦ u y t) x| ^ p * japaneseWeight (-a) x
  init_u : ∀ x : ℝ, u x 0 = ε * f x
  init_ut : ∀ x : ℝ, HasDerivWithinAt (fun s ↦ u x s) (ε * g x) (Ici 0) 0

lemma IsClassicalSolution.mono {p a ε T₀ T : ℝ} {f g : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsClassicalSolution p a ε T f g u) (hT : T₀ ≤ T) :
    IsClassicalSolution p a ε T₀ f g u where
  contDiffOn_u := hu.contDiffOn_u.mono (prod_mono Subset.rfl (Ico_subset_Ico_right hT))
  pde x t ht := hu.pde x t ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩
  init_u := hu.init_u
  init_ut := hu.init_ut

/-- Maximal existence time (lifespan) $T(\varepsilon) \in [0, \infty]$ of a classical solution
to the Cauchy problem. -/
noncomputable def lifespan (p a ε : ℝ) (f g : ℝ → ℝ) : ℝ≥0∞ :=
  sSup { T : ℝ≥0∞ | ∀ T₀ : ℝ, 0 < T₀ → ENNReal.ofReal T₀ < T →
    ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T₀ f g u }

lemma lifespan_def (p a ε : ℝ) (f g : ℝ → ℝ) :
    lifespan p a ε f g =
      sSup { T : ℝ≥0∞ | ∀ T₀ : ℝ, 0 < T₀ → ENNReal.ofReal T₀ < T →
        ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T₀ f g u } := by
  rfl

lemma lifespan_le_of_not_exists {p a ε B : ℝ} {f g : ℝ → ℝ}
    (hno : ∀ T : ℝ, B < T → ¬ ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u) :
    lifespan p a ε f g ≤ ENNReal.ofReal B := by
  rw [lifespan_def]
  refine sSup_le fun T hT ↦ ?_
  by_contra hgt
  push Not at hgt
  rcases ENNReal.lt_iff_exists_real_btwn.mp hgt with ⟨T₀, _, hB_lt, hT₀_lt⟩
  have hT₀_pos : 0 < T₀ :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hB_lt)
  have hB_lt_T₀ : B < T₀ := (ENNReal.ofReal_lt_ofReal_iff hT₀_pos).mp hB_lt
  exact hno T₀ hB_lt_T₀ (hT T₀ hT₀_pos hT₀_lt)

lemma le_lifespan_of_exists {p a ε B : ℝ} {f g : ℝ → ℝ}
    (hex : ∀ T : ℝ, 0 < T → T < B → ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u) :
    ENNReal.ofReal B ≤ lifespan p a ε f g := by
  rw [lifespan_def]
  refine le_sSup fun T₀ hT₀_pos hT₀_lt ↦ ?_
  have hB_pos : 0 < B :=
    ENNReal.ofReal_pos.mp (lt_of_le_of_lt zero_le hT₀_lt)
  exact hex T₀ hT₀_pos ((ENNReal.ofReal_lt_ofReal_iff hB_pos).mp hT₀_lt)

lemma lifespan_eq_top_of_forall_exists {p a ε : ℝ} {f g : ℝ → ℝ}
    (hex : ∀ T : ℝ, 0 < T → ∃ u : ℝ → ℝ → ℝ, IsClassicalSolution p a ε T f g u) :
    lifespan p a ε f g = ⊤ := by
  rw [eq_top_iff, lifespan_def]
  refine le_sSup fun T₀ hT₀_pos _ ↦ hex T₀ hT₀_pos

end Papers.arxiv_2605_07310
