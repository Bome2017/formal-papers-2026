module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastien Andre-Sloan, Dibyakanti Kumar,
   Alejandro F Frangi, Anirbit Mukherjee, "Generalization Bounds for Physics-Informed Neural
   Networks for the Incompressible Navier-Stokes Equations", arXiv:2603.23072 (v1),
   https://arxiv.org/abs/2603.23072. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2603_23072.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Activation Function Regularity Bounds and Analytical Taylor–Green Vortex

Formalizes the concrete activation-function regularity constants of Remark 1 in Section 3
(`\label{sec:NSmainresult}`) and the analytical two-dimensional Taylor–Green vortex solution of
Section 6 (`\label{sec:num_experiments}`) of Andre-Sloan, Kumar, Frangi, and Mukherjee
(`arXiv:2603.23072v1`) under standard Lean axioms:

1. Hyperbolic tangent $\sigma = \tanh$: differentiability up to third order, closed derivative
   identities, origin values $c_0 = 0, c_1 = 1, c_2 = 0$, uniform bounds
   $B_\sigma = B_{\sigma'} = 1$, and global Lipschitz constants $L_\sigma = 1$,
   $L_{\sigma'} = 1$ (and the sharper Section 6 constant $L_{\sigma'} = 4 / 5$), $L_{\sigma''} = 2$.
2. Cubed hyperbolic tangent $\sigma = \tanh^3$ (`tanhCube`): differentiability up to third order,
   origin values $c_0 = c_1 = c_2 = 0$, uniform bounds $B_\sigma = 1, B_{\sigma'} = 3 / 4$, and
   global Lipschitz constants $L_\sigma = 3 / 4, L_{\sigma'} = 7 / 5, L_{\sigma''} = 6$.
3. Two-dimensional Taylor–Green vortex (`taylorGreenInit`, `taylorGreenVel`, `taylorGreenPress`):
   exact pointwise satisfaction of the incompressible Navier–Stokes system
   (`solvesIncompressibleNavierStokes_taylorGreen`) for every viscosity $\nu \in \mathbb{R}$ at
   unit density $\rho = 1$, together with continuity, measurability, norm bounds, and finite-measure
   integrability of `taylorGreenInit`.

## Main declarations

- `Papers.«arxiv-2603.23072».hasDerivAt_tanh`, `Papers.«arxiv-2603.23072».differentiable_tanh`,
  `Papers.«arxiv-2603.23072».differentiable_deriv_tanh`,
  `Papers.«arxiv-2603.23072».differentiable_deriv_deriv_tanh`,
  `Papers.«arxiv-2603.23072».deriv_tanh_eq`, `Papers.«arxiv-2603.23072».deriv_deriv_tanh_eq`,
  `Papers.«arxiv-2603.23072».abs_tanh_sub_le`, `Papers.«arxiv-2603.23072».abs_deriv_tanh_sub_le`,
  `Papers.«arxiv-2603.23072».abs_deriv_tanh_sub_le_four_fifths`,
  `Papers.«arxiv-2603.23072».abs_deriv_deriv_tanh_sub_le`: regularity and Lipschitz bounds for
  `Real.tanh`.
- `Papers.«arxiv-2603.23072».tanhCube`, `Papers.«arxiv-2603.23072».differentiable_tanhCube`,
  `Papers.«arxiv-2603.23072».differentiable_deriv_tanhCube`,
  `Papers.«arxiv-2603.23072».abs_deriv_tanhCube_le`,
  `Papers.«arxiv-2603.23072».abs_tanhCube_sub_le`,
  `Papers.«arxiv-2603.23072».abs_deriv_tanhCube_sub_le`,
  `Papers.«arxiv-2603.23072».abs_deriv_deriv_tanhCube_sub_le`: cubed hyperbolic tangent activation
  and its regularity bounds.
- `Papers.«arxiv-2603.23072».taylorGreenInit`, `Papers.«arxiv-2603.23072».taylorGreenVel`,
  `Papers.«arxiv-2603.23072».taylorGreenPress`,
  `Papers.«arxiv-2603.23072».solvesIncompressibleNavierStokes_taylorGreen`,
  `Papers.«arxiv-2603.23072».norm_taylorGreenInit_le`,
  `Papers.«arxiv-2603.23072».integrable_taylorGreenInit`: analytical 2D Taylor–Green vortex.

## Source correspondence

- `Sections/MainResults.tex` Remark 1(i) (`\label{sec:NSmainresult}`): `hasDerivAt_tanh`,
  `differentiable_tanh`, `deriv_tanh_eq`, `differentiable_deriv_tanh`, `deriv_deriv_tanh_eq`,
  `differentiable_deriv_deriv_tanh`, `deriv_tanh_zero`, `deriv_deriv_tanh_zero`, `tanh_pos_of_pos`,
  `tanh_one_pos`, `abs_tanh_le_one`, `abs_deriv_tanh_le_one`, `abs_tanh_sub_le`,
  `abs_deriv_tanh_sub_le`, `abs_deriv_deriv_tanh_sub_le`.
- `Sections/MainResults.tex` Remark 1(ii) (`\label{sec:NSmainresult}`): `tanhCube`,
  `hasDerivAt_tanhCube`, `differentiable_tanhCube`, `deriv_tanhCube_eq`,
  `differentiable_deriv_tanhCube`, `deriv_deriv_tanhCube_eq`,
  `differentiable_deriv_deriv_tanhCube`, `tanhCube_zero`, `deriv_tanhCube_zero`,
  `deriv_deriv_tanhCube_zero`, `tanhCube_one_pos`, `abs_tanhCube_lt_one`, `abs_tanhCube_le_one`,
  `abs_deriv_tanhCube_le`, `abs_tanhCube_sub_le`, `abs_deriv_tanhCube_sub_le`,
  `abs_deriv_deriv_tanhCube_sub_le`.
- `Sections/Experiments.tex` (`\label{sec:num_experiments}`): `abs_deriv_tanh_sub_le_four_fifths`,
  `taylorGreenInit`, `taylorGreenVel`, `taylorGreenPress`,
  `solvesIncompressibleNavierStokes_taylorGreen`, `continuous_taylorGreenInit`,
  `measurable_taylorGreenInit`, `norm_taylorGreenInit_le_one`, `norm_taylorGreenInit_le`,
  `integrable_taylorGreenInit`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2603_23072

open InnerProductSpace Laplacian MeasureTheory Set
open scoped BigOperators Gradient Laplacian RealInnerProductSpace

/-! ### 1. Hyperbolic Tangent Activation (`Real.tanh`, Remark 1(i)) -/

private lemma abs_sub_le_of_abs_deriv_le {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hbound : ∀ x, |f' x| ≤ L) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z _ ↦ (hf z).hasDerivWithinAt)
      (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hbound z)
      (mem_univ y) (mem_univ x)

/-- Pointwise derivative identity $\frac{d}{dx} \tanh x = 1 - \tanh^2 x$. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hfn : Real.tanh = fun y ↦ Real.sinh y / Real.cosh y :=
    funext Real.tanh_eq_sinh_div_cosh
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hdiv : HasDerivAt (fun y ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) hcosh
  have hval : (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2 =
      1 - Real.tanh x ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
  rwa [← hfn, hval] at hdiv

/-- Global differentiability of `Real.tanh` on $\mathbb{R}$. -/
theorem differentiable_tanh : Differentiable ℝ Real.tanh :=
  fun x ↦ (hasDerivAt_tanh x).differentiableAt

/-- Functional form of the first derivative: $\tanh' = x \mapsto 1 - \tanh^2 x$. -/
theorem deriv_tanh_eq : deriv Real.tanh = fun x ↦ 1 - Real.tanh x ^ 2 :=
  funext fun x ↦ (hasDerivAt_tanh x).deriv

private lemma hasDerivAt_deriv_tanh (x : ℝ) :
    HasDerivAt (deriv Real.tanh) (-2 * Real.tanh x * (1 - Real.tanh x ^ 2)) x := by
  rw [deriv_tanh_eq]
  have h : HasDerivAt (fun y ↦ 1 - Real.tanh y ^ 2)
      (0 - ((2 : ℕ) : ℝ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_tanh x).pow 2)
  have hval : 0 - ((2 : ℕ) : ℝ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2) =
      -2 * Real.tanh x * (1 - Real.tanh x ^ 2) := by ring
  rwa [hval] at h

/-- Global differentiability of `deriv Real.tanh` on $\mathbb{R}$. -/
theorem differentiable_deriv_tanh : Differentiable ℝ (deriv Real.tanh) :=
  fun x ↦ (hasDerivAt_deriv_tanh x).differentiableAt

/-- Functional form of the second derivative:
$\tanh'' = x \mapsto -2 \tanh x (1 - \tanh^2 x)$. -/
theorem deriv_deriv_tanh_eq :
    deriv (deriv Real.tanh) = fun x ↦ -2 * Real.tanh x * (1 - Real.tanh x ^ 2) :=
  funext fun x ↦ (hasDerivAt_deriv_tanh x).deriv

private lemma hasDerivAt_deriv_deriv_tanh (x : ℝ) :
    HasDerivAt (deriv (deriv Real.tanh))
      (-2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2)) x := by
  have hfn : deriv (deriv Real.tanh) = fun y ↦ -2 * Real.tanh y + 2 * Real.tanh y ^ 3 := by
    rw [deriv_deriv_tanh_eq]; ext y; ring
  rw [hfn]
  have h : HasDerivAt (fun y ↦ -2 * Real.tanh y + 2 * Real.tanh y ^ 3)
      (-2 * (1 - Real.tanh x ^ 2) +
        2 * (((3 : ℕ) : ℝ) * Real.tanh x ^ (3 - 1) * (1 - Real.tanh x ^ 2))) x :=
    ((hasDerivAt_tanh x).const_mul (-2 : ℝ)).add (((hasDerivAt_tanh x).pow 3).const_mul (2 : ℝ))
  have hval : -2 * (1 - Real.tanh x ^ 2) +
      2 * (((3 : ℕ) : ℝ) * Real.tanh x ^ (3 - 1) * (1 - Real.tanh x ^ 2)) =
      -2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2) := by ring
  rwa [hval] at h

/-- Global differentiability of `deriv (deriv Real.tanh)` on $\mathbb{R}$. -/
theorem differentiable_deriv_deriv_tanh : Differentiable ℝ (deriv (deriv Real.tanh)) :=
  fun x ↦ (hasDerivAt_deriv_deriv_tanh x).differentiableAt

/-- Value of the first derivative of `Real.tanh` at the origin: $\tanh'(0) = 1$. -/
theorem deriv_tanh_zero : deriv Real.tanh 0 = 1 := by
  simp [deriv_tanh_eq]

/-- Value of the second derivative of `Real.tanh` at the origin: $\tanh''(0) = 0$. -/
theorem deriv_deriv_tanh_zero : deriv (deriv Real.tanh) 0 = 0 := by
  simp [deriv_deriv_tanh_eq]

/-- Strict positivity $\tanh x > 0$ for every $x > 0$. -/
theorem tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  refine div_pos ?_ (Real.cosh_pos x)
  rw [Real.sinh_eq]
  linarith [Real.exp_lt_exp.mpr (show -x < x by linarith)]

/-- Strict positivity $\tanh 1 > 0$. -/
theorem tanh_one_pos : 0 < Real.tanh 1 :=
  tanh_pos_of_pos zero_lt_one

/-- Uniform magnitude bound $|\tanh x| \le 1$ on $\mathbb{R}$. -/
theorem abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 :=
  (Real.abs_tanh_lt_one x).le

/-- Uniform magnitude bound $|\tanh'(x)| \le 1$ on $\mathbb{R}$. -/
theorem abs_deriv_tanh_le_one (x : ℝ) : |deriv Real.tanh x| ≤ 1 := by
  rw [deriv_tanh_eq, abs_le]
  constructor <;> linarith [sq_nonneg (Real.tanh x), Real.tanh_sq_lt_one x]

private lemma abs_deriv_deriv_tanh_le_four_fifths (x : ℝ) :
    |deriv (deriv Real.tanh) x| ≤ 4 / 5 := by
  rw [deriv_deriv_tanh_eq]
  set u := Real.tanh x
  set t := u ^ 2
  have ht1 : t ≤ 1 := (Real.tanh_sq_lt_one x).le
  have hcert : 0 ≤ 8 + 25 * (4 - 3 * t) * (3 * t - 1) ^ 2 := by
    have h4 : 0 ≤ 4 - 3 * t := by linarith
    positivity
  have hsq : (-2 * u * (1 - u ^ 2)) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    have hid : 27 * 25 * ((4 / 5 : ℝ) ^ 2 - (-2 * u * (1 - u ^ 2)) ^ 2) =
        4 * (8 + 25 * (4 - 3 * t) * (3 * t - 1) ^ 2) := by
      dsimp only [t]; ring
    linarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma abs_deriv_deriv_tanh_le_one (x : ℝ) : |deriv (deriv Real.tanh) x| ≤ 1 :=
  (abs_deriv_deriv_tanh_le_four_fifths x).trans (by norm_num)

private lemma abs_deriv3_tanh_le_two (x : ℝ) :
    |-2 * (1 - Real.tanh x ^ 2) * (1 - 3 * Real.tanh x ^ 2)| ≤ 2 := by
  set t := Real.tanh x ^ 2
  have ht0 : 0 ≤ t := sq_nonneg (Real.tanh x)
  have ht1 : t ≤ 1 := (Real.tanh_sq_lt_one x).le
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg ht0 (show 0 ≤ 4 - 3 * t by linarith)]
  · nlinarith [sq_nonneg (3 * t - 2)]

/-- Global $1$-Lipschitz bound $|\tanh x - \tanh y| \le 1 \cdot |x - y|$. -/
theorem abs_tanh_sub_le (x y : ℝ) : |Real.tanh x - Real.tanh y| ≤ 1 * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_tanh
    (fun z ↦ by simpa [deriv_tanh_eq] using abs_deriv_tanh_le_one z) x y

/-- Global $1$-Lipschitz bound $|\tanh'(x) - \tanh'(y)| \le 1 \cdot |x - y|$. -/
theorem abs_deriv_tanh_sub_le (x y : ℝ) :
    |deriv Real.tanh x - deriv Real.tanh y| ≤ 1 * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_deriv_tanh
    (fun z ↦ by simpa [deriv_deriv_tanh_eq] using abs_deriv_deriv_tanh_le_one z) x y

/-- Sharp global $\frac{4}{5}$-Lipschitz bound $|\tanh'(x) - \tanh'(y)| \le \frac{4}{5} |x - y|$,
proving the sharper Section 6 constant $L_{\sigma'} = 0.8$ (`Sections/Experiments.tex`, line 17). -/
theorem abs_deriv_tanh_sub_le_four_fifths (x y : ℝ) :
    |deriv Real.tanh x - deriv Real.tanh y| ≤ (4 / 5) * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_deriv_tanh
    (fun z ↦ by simpa [deriv_deriv_tanh_eq] using abs_deriv_deriv_tanh_le_four_fifths z) x y

/-- Global $2$-Lipschitz bound $|\tanh''(x) - \tanh''(y)| \le 2 \cdot |x - y|$. -/
theorem abs_deriv_deriv_tanh_sub_le (x y : ℝ) :
    |deriv (deriv Real.tanh) x - deriv (deriv Real.tanh) y| ≤ 2 * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_deriv_deriv_tanh abs_deriv3_tanh_le_two x y

/-! ### 2. Cubed Hyperbolic Tangent Activation (`tanhCube`, Remark 1(ii)) -/

/-- The cubed hyperbolic tangent activation $\sigma(x) = \tanh^3 x$. -/
def tanhCube (x : ℝ) : ℝ :=
  Real.tanh x ^ 3

lemma tanhCube_def (x : ℝ) : tanhCube x = Real.tanh x ^ 3 := rfl

/-- Pointwise first derivative $\frac{d}{dx} (\tanh^3 x) = 3 \tanh^2 x (1 - \tanh^2 x)$. -/
theorem hasDerivAt_tanhCube (x : ℝ) :
    HasDerivAt tanhCube (3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2)) x := by
  have h : HasDerivAt tanhCube (((3 : ℕ) : ℝ) * Real.tanh x ^ (3 - 1) * (1 - Real.tanh x ^ 2)) x :=
    (hasDerivAt_tanh x).pow 3
  have hval : ((3 : ℕ) : ℝ) * Real.tanh x ^ (3 - 1) * (1 - Real.tanh x ^ 2) =
      3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) := by ring
  rwa [hval] at h

/-- Global differentiability of `tanhCube` on $\mathbb{R}$. -/
theorem differentiable_tanhCube : Differentiable ℝ tanhCube :=
  fun x ↦ (hasDerivAt_tanhCube x).differentiableAt

/-- Functional form of the first derivative of `tanhCube`. -/
theorem deriv_tanhCube_eq :
    deriv tanhCube = fun x ↦ 3 * Real.tanh x ^ 2 * (1 - Real.tanh x ^ 2) :=
  funext fun x ↦ (hasDerivAt_tanhCube x).deriv

private lemma hasDerivAt_deriv_tanhCube (x : ℝ) :
    HasDerivAt (deriv tanhCube)
      (6 * Real.tanh x * (1 - Real.tanh x ^ 2) * (1 - 2 * Real.tanh x ^ 2)) x := by
  have hfn : deriv tanhCube = fun y ↦ 3 * Real.tanh y ^ 2 - 3 * Real.tanh y ^ 4 := by
    rw [deriv_tanhCube_eq]; ext y; ring
  rw [hfn]
  have h : HasDerivAt (fun y ↦ 3 * Real.tanh y ^ 2 - 3 * Real.tanh y ^ 4)
      (3 * (((2 : ℕ) : ℝ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) -
        3 * (((4 : ℕ) : ℝ) * Real.tanh x ^ (4 - 1) * (1 - Real.tanh x ^ 2))) x :=
    (((hasDerivAt_tanh x).pow 2).const_mul 3).sub (((hasDerivAt_tanh x).pow 4).const_mul 3)
  have hval : 3 * (((2 : ℕ) : ℝ) * Real.tanh x ^ (2 - 1) * (1 - Real.tanh x ^ 2)) -
      3 * (((4 : ℕ) : ℝ) * Real.tanh x ^ (4 - 1) * (1 - Real.tanh x ^ 2)) =
      6 * Real.tanh x * (1 - Real.tanh x ^ 2) * (1 - 2 * Real.tanh x ^ 2) := by ring
  rwa [hval] at h

/-- Global differentiability of `deriv tanhCube` on $\mathbb{R}$. -/
theorem differentiable_deriv_tanhCube : Differentiable ℝ (deriv tanhCube) :=
  fun x ↦ (hasDerivAt_deriv_tanhCube x).differentiableAt

/-- Functional form of the second derivative of `tanhCube`:
$(\tanh^3)''(x) = 6 \tanh x (1 - \tanh^2 x) (1 - 2 \tanh^2 x)$. -/
theorem deriv_deriv_tanhCube_eq :
    deriv (deriv tanhCube) =
      fun x ↦ 6 * Real.tanh x * (1 - Real.tanh x ^ 2) * (1 - 2 * Real.tanh x ^ 2) :=
  funext fun x ↦ (hasDerivAt_deriv_tanhCube x).deriv

private lemma hasDerivAt_deriv_deriv_tanhCube (x : ℝ) :
    HasDerivAt (deriv (deriv tanhCube))
      (6 * (1 - Real.tanh x ^ 2) * (1 - 9 * Real.tanh x ^ 2 + 10 * Real.tanh x ^ 4)) x := by
  have hfn : deriv (deriv tanhCube) =
      fun y ↦ 6 * Real.tanh y - 18 * Real.tanh y ^ 3 + 12 * Real.tanh y ^ 5 := by
    rw [deriv_deriv_tanhCube_eq]; ext y; ring
  rw [hfn]
  have h : HasDerivAt (fun y ↦ 6 * Real.tanh y - 18 * Real.tanh y ^ 3 + 12 * Real.tanh y ^ 5)
      (6 * (1 - Real.tanh x ^ 2) -
        18 * (((3 : ℕ) : ℝ) * Real.tanh x ^ (3 - 1) * (1 - Real.tanh x ^ 2)) +
        12 * (((5 : ℕ) : ℝ) * Real.tanh x ^ (5 - 1) * (1 - Real.tanh x ^ 2))) x :=
    (((hasDerivAt_tanh x).const_mul 6).sub (((hasDerivAt_tanh x).pow 3).const_mul 18)).add
      (((hasDerivAt_tanh x).pow 5).const_mul 12)
  have hval : 6 * (1 - Real.tanh x ^ 2) -
      18 * (((3 : ℕ) : ℝ) * Real.tanh x ^ (3 - 1) * (1 - Real.tanh x ^ 2)) +
      12 * (((5 : ℕ) : ℝ) * Real.tanh x ^ (5 - 1) * (1 - Real.tanh x ^ 2)) =
      6 * (1 - Real.tanh x ^ 2) * (1 - 9 * Real.tanh x ^ 2 + 10 * Real.tanh x ^ 4) := by ring
  rwa [hval] at h

/-- Global differentiability of `deriv (deriv tanhCube)` on $\mathbb{R}$. -/
theorem differentiable_deriv_deriv_tanhCube : Differentiable ℝ (deriv (deriv tanhCube)) :=
  fun x ↦ (hasDerivAt_deriv_deriv_tanhCube x).differentiableAt

/-- Value of `tanhCube` at the origin: $\tanh^3(0) = 0$. -/
@[simp] theorem tanhCube_zero : tanhCube 0 = 0 := by
  simp [tanhCube_def]

/-- Value of the first derivative of `tanhCube` at the origin: $(\tanh^3)'(0) = 0$. -/
theorem deriv_tanhCube_zero : deriv tanhCube 0 = 0 := by
  simp [deriv_tanhCube_eq]

/-- Value of the second derivative of `tanhCube` at the origin: $(\tanh^3)''(0) = 0$. -/
theorem deriv_deriv_tanhCube_zero : deriv (deriv tanhCube) 0 = 0 := by
  simp [deriv_deriv_tanhCube_eq]

/-- Strict positivity $\tanh^3(1) > 0$. -/
theorem tanhCube_one_pos : 0 < tanhCube 1 := by
  rw [tanhCube_def]
  exact pow_pos tanh_one_pos 3

/-- Strict uniform bound $|\tanh^3 x| < 1$ on $\mathbb{R}$. -/
theorem abs_tanhCube_lt_one (x : ℝ) : |tanhCube x| < 1 := by
  rw [tanhCube_def, abs_pow]
  exact pow_lt_one₀ (abs_nonneg _) (Real.abs_tanh_lt_one x) (by decide)

/-- Uniform magnitude bound $|\tanh^3 x| \le 1$ on $\mathbb{R}$. -/
theorem abs_tanhCube_le_one (x : ℝ) : |tanhCube x| ≤ 1 :=
  (abs_tanhCube_lt_one x).le

/-- Uniform magnitude bound $|(\tanh^3)'(x)| \le \frac{3}{4}$ on $\mathbb{R}$. -/
theorem abs_deriv_tanhCube_le (x : ℝ) : |deriv tanhCube x| ≤ 3 / 4 := by
  rw [deriv_tanhCube_eq]
  set t := Real.tanh x ^ 2
  have ht0 : 0 ≤ t := sq_nonneg (Real.tanh x)
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr (Real.tanh_sq_lt_one x).le
  rw [abs_of_nonneg (by positivity)]
  nlinarith [sq_nonneg (t - 1 / 2)]

private lemma abs_deriv_deriv_tanhCube_le (x : ℝ) :
    |6 * Real.tanh x * (1 - Real.tanh x ^ 2) * (1 - 2 * Real.tanh x ^ 2)| ≤ 7 / 5 := by
  set u := Real.tanh x
  have ht0 : 0 ≤ u ^ 2 := sq_nonneg u
  have ht1 : 0 ≤ 1 - u ^ 2 := sub_nonneg.mpr (Real.tanh_sq_lt_one x).le
  have hcert : 0 ≤ (1 - u ^ 2) * (7 - 61 * u ^ 2 + 60 * (u ^ 2) ^ 2) ^ 2 +
      120 * (u ^ 2) ^ 3 * (1 - u ^ 2) +
      u ^ 2 * ((5 * u ^ 2 - 3 / 2) ^ 2 + 36 * (u ^ 2) ^ 2 + 3 / 4) := by positivity
  have hsq : (6 * u * (1 - u ^ 2) * (1 - 2 * u ^ 2)) ^ 2 ≤ (7 / 5 : ℝ) ^ 2 := by
    have hid : 25 * ((7 / 5 : ℝ) ^ 2 - (6 * u * (1 - u ^ 2) * (1 - 2 * u ^ 2)) ^ 2) =
        (1 - u ^ 2) * (7 - 61 * u ^ 2 + 60 * (u ^ 2) ^ 2) ^ 2 +
          120 * (u ^ 2) ^ 3 * (1 - u ^ 2) +
          u ^ 2 * ((5 * u ^ 2 - 3 / 2) ^ 2 + 36 * (u ^ 2) ^ 2 + 3 / 4) := by ring
    nlinarith
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by positivity))

private lemma abs_deriv3_tanhCube_le_six (x : ℝ) :
    |6 * (1 - Real.tanh x ^ 2) * (1 - 9 * Real.tanh x ^ 2 + 10 * Real.tanh x ^ 4)| ≤ 6 := by
  set t := Real.tanh x ^ 2
  have ht0 : 0 ≤ t := sq_nonneg (Real.tanh x)
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr (Real.tanh_sq_lt_one x).le
  have hlow_cert : 0 ≤ 2 * (1 - t) * ((2 * t - 1) ^ 2 + t ^ 2) + t ^ 2 := by positivity
  have hupp_cert : 0 ≤ t * ((3 * t - 3) ^ 2 + (t - 1 / 2) ^ 2 + 3 / 4) := by positivity
  have ht2 : Real.tanh x ^ 4 = t ^ 2 := by dsimp only [t]; ring
  rw [ht2, abs_le]
  constructor
  · have hid : 6 * (1 - t) * (1 - 9 * t + 10 * t ^ 2) + 6 =
        6 * (2 * (1 - t) * ((2 * t - 1) ^ 2 + t ^ 2) + t ^ 2) := by ring
    linarith
  · have hid : 6 - 6 * (1 - t) * (1 - 9 * t + 10 * t ^ 2) =
        6 * (t * ((3 * t - 3) ^ 2 + (t - 1 / 2) ^ 2 + 3 / 4)) := by ring
    linarith

/-- Global $\frac{3}{4}$-Lipschitz bound $|\tanh^3 x - \tanh^3 y| \le \frac{3}{4} |x - y|$. -/
theorem abs_tanhCube_sub_le (x y : ℝ) :
    |tanhCube x - tanhCube y| ≤ (3 / 4) * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_tanhCube
    (fun z ↦ by simpa [deriv_tanhCube_eq] using abs_deriv_tanhCube_le z) x y

/-- Global $\frac{7}{5}$-Lipschitz bound
$|(\tanh^3)'(x) - (\tanh^3)'(y)| \le \frac{7}{5} |x - y|$. -/
theorem abs_deriv_tanhCube_sub_le (x y : ℝ) :
    |deriv tanhCube x - deriv tanhCube y| ≤ (7 / 5) * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_deriv_tanhCube abs_deriv_deriv_tanhCube_le x y

/-- Global $6$-Lipschitz bound $|(\tanh^3)''(x) - (\tanh^3)''(y)| \le 6 |x - y|$. -/
theorem abs_deriv_deriv_tanhCube_sub_le (x y : ℝ) :
    |deriv (deriv tanhCube) x - deriv (deriv tanhCube) y| ≤ 6 * |x - y| :=
  abs_sub_le_of_abs_deriv_le hasDerivAt_deriv_deriv_tanhCube abs_deriv3_tanhCube_le_six x y

/-! ### 3. Analytical 2D Taylor–Green Vortex Solution (`\label{sec:num_experiments}`) -/

/-- Initial velocity field $\bm{f}_0(x, y) = (-\cos(\pi x)\sin(\pi y),\, \sin(\pi x)\cos(\pi y))$
of the two-dimensional Taylor–Green vortex on `SpacePoint 2`. -/
def taylorGreenInit (x : SpacePoint 2) : SpacePoint 2 :=
  WithLp.toLp 2 ![-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1),
    Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)]

lemma taylorGreenInit_def (x : SpacePoint 2) :
    taylorGreenInit x =
      WithLp.toLp 2 ![-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1),
        Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)] := rfl

@[simp] theorem taylorGreenInit_zero (x : SpacePoint 2) :
    taylorGreenInit x 0 = -Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1) := by
  simp [taylorGreenInit_def]

@[simp] theorem taylorGreenInit_one (x : SpacePoint 2) :
    taylorGreenInit x 1 = Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1) := by
  simp [taylorGreenInit_def]

/-- Space-time velocity field
$\bm{u}(x, y, t) = (-\cos(\pi x)\sin(\pi y),\, \sin(\pi x)\cos(\pi y)) e^{-2 \pi^2 \nu t}$
of the two-dimensional Taylor–Green vortex with viscosity $\nu$. -/
def taylorGreenVel (ν : ℝ) (xt : SpacePoint 2 × ℝ) : SpacePoint 2 :=
  WithLp.toLp 2
    ![-Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2),
      Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2)]

lemma taylorGreenVel_def (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    taylorGreenVel ν xt =
      WithLp.toLp 2
        ![-Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1) *
            Real.exp (-2 * Real.pi ^ 2 * ν * xt.2),
          Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1) *
            Real.exp (-2 * Real.pi ^ 2 * ν * xt.2)] := rfl

@[simp] theorem taylorGreenVel_zero (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    taylorGreenVel ν xt 0 =
      -Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) := by
  simp [taylorGreenVel_def]

@[simp] theorem taylorGreenVel_one (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    taylorGreenVel ν xt 1 =
      Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) := by
  simp [taylorGreenVel_def]

@[simp] theorem taylorGreenVel_at_zero (ν : ℝ) (x : SpacePoint 2) :
    taylorGreenVel ν (x, 0) = taylorGreenInit x := by
  ext i; fin_cases i <;> simp

/-- Space-time pressure field
$p(x, y, t) = -\frac{\rho}{4} (\cos(2\pi x) + \cos(2\pi y)) e^{-4 \pi^2 \nu t}$
of the two-dimensional Taylor–Green vortex with viscosity $\nu$ and density $\rho$. -/
def taylorGreenPress (ν ρ : ℝ) (xt : SpacePoint 2 × ℝ) : ℝ :=
  -(ρ / 4) * (Real.cos (2 * Real.pi * xt.1 0) + Real.cos (2 * Real.pi * xt.1 1)) *
    Real.exp (-4 * Real.pi ^ 2 * ν * xt.2)

lemma taylorGreenPress_def (ν ρ : ℝ) (xt : SpacePoint 2 × ℝ) :
    taylorGreenPress ν ρ xt =
      -(ρ / 4) * (Real.cos (2 * Real.pi * xt.1 0) + Real.cos (2 * Real.pi * xt.1 1)) *
        Real.exp (-4 * Real.pi ^ 2 * ν * xt.2) := rfl

/-- Continuity of `taylorGreenInit` on `SpacePoint 2`. -/
theorem continuous_taylorGreenInit : Continuous taylorGreenInit := by
  have hc0 : Continuous (fun x : SpacePoint 2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous (fun x : SpacePoint 2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ).continuous
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero]
    exact ((Real.continuous_cos.comp (continuous_const.mul hc0)).neg).mul
      (Real.continuous_sin.comp (continuous_const.mul hc1))
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact (Real.continuous_sin.comp (continuous_const.mul hc0)).mul
      (Real.continuous_cos.comp (continuous_const.mul hc1))

/-- Borel measurability of `taylorGreenInit` on `SpacePoint 2`. -/
theorem measurable_taylorGreenInit : Measurable taylorGreenInit :=
  continuous_taylorGreenInit.measurable

/-- Sharp unit Euclidean norm bound $\|\bm{f}_0(\bm{x})\|_2 \le 1$ for `taylorGreenInit`. -/
theorem norm_taylorGreenInit_le_one (x : SpacePoint 2) : ‖taylorGreenInit x‖ ≤ 1 := by
  have hsq : ‖taylorGreenInit x‖ ^ 2 ≤ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, taylorGreenInit_zero, taylorGreenInit_one]
    have h0 := Real.sin_sq_add_cos_sq (Real.pi * x 0)
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * x 1)
    nlinarith [mul_nonneg (sq_nonneg (Real.cos (Real.pi * x 0)))
        (sq_nonneg (Real.cos (Real.pi * x 1))),
      mul_nonneg (sq_nonneg (Real.sin (Real.pi * x 0)))
        (sq_nonneg (Real.sin (Real.pi * x 1)))]
  nlinarith [norm_nonneg (taylorGreenInit x)]

/-- Uniform Euclidean norm bound $\|\bm{f}_0(\bm{x})\|_2 \le \sqrt{2}$ for `taylorGreenInit`. -/
theorem norm_taylorGreenInit_le (x : SpacePoint 2) : ‖taylorGreenInit x‖ ≤ √2 :=
  (norm_taylorGreenInit_le_one x).trans (by rw [Real.le_sqrt zero_le_one zero_le_two]; norm_num)

/-- Bochner integrability of `taylorGreenInit` under any finite measure on `SpacePoint 2`. -/
theorem integrable_taylorGreenInit (D₂ : Measure (SpacePoint 2)) [IsFiniteMeasure D₂] :
    Integrable taylorGreenInit D₂ :=
  ⟨measurable_taylorGreenInit.aestronglyMeasurable,
    .of_bounded (Filter.Eventually.of_forall norm_taylorGreenInit_le)⟩

/-! ### 4. Separable Planar Calculus and Navier–Stokes Verification -/

private lemma hasFDerivAt_mul_coord {φ φ' ψ ψ' : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (x : SpacePoint 2) :
    HasFDerivAt (fun y : SpacePoint 2 ↦ φ (y 0) * ψ (y 1))
      ((φ' (x 0) * ψ (x 1)) • (EuclideanSpace.proj (0 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ) +
        (φ (x 0) * ψ' (x 1)) • (EuclideanSpace.proj (1 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ)) x := by
  let P0 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : SpacePoint 2 ↦ φ (y 0)) (φ' (x 0) • P0) x :=
    (hφ (x 0)).comp_hasFDerivAt x P0.hasFDerivAt
  have h1 : HasFDerivAt (fun y : SpacePoint 2 ↦ ψ (y 1)) (ψ' (x 1) • P1) x :=
    (hψ (x 1)).comp_hasFDerivAt x P1.hasFDerivAt
  have hmul : HasFDerivAt (fun y : SpacePoint 2 ↦ φ (y 0) * ψ (y 1))
      (φ (x 0) • (ψ' (x 1) • P1) + ψ (x 1) • (φ' (x 0) • P0)) x := h0.mul h1
  have hval : φ (x 0) • (ψ' (x 1) • P1) + ψ (x 1) • (φ' (x 0) • P0) =
      (φ' (x 0) * ψ (x 1)) • P0 + (φ (x 0) * ψ' (x 1)) • P1 := by
    ext v
    simp only [P0, P1, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
    ring
  rwa [hval] at hmul

private lemma laplacian_mul_coord {φ φ' φ'' ψ ψ' ψ'' : ℝ → ℝ}
    (hφ : ∀ s, HasDerivAt φ (φ' s) s) (hφ' : ∀ s, HasDerivAt φ' (φ'' s) s)
    (hψ : ∀ s, HasDerivAt ψ (ψ' s) s) (hψ' : ∀ s, HasDerivAt ψ' (ψ'' s) s)
    (x : SpacePoint 2) :
    Δ (fun y : SpacePoint 2 ↦ φ (y 0) * ψ (y 1)) x =
      φ'' (x 0) * ψ (x 1) + φ (x 0) * ψ'' (x 1) := by
  let P0 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hfst : fderiv ℝ (fun y : SpacePoint 2 ↦ φ (y 0) * ψ (y 1)) =
      fun y ↦ (φ' (y 0) * ψ (y 1)) • P0 + (φ (y 0) * ψ' (y 1)) • P1 :=
    funext fun y ↦ (hasFDerivAt_mul_coord hφ hψ y).fderiv
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hsnd := (((hasFDerivAt_mul_coord hφ' hψ x).smul_const P0).fun_add
    ((hasFDerivAt_mul_coord hφ hψ' x).smul_const P1)).fderiv
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) x, Fin.sum_univ_two]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hfst, hsnd]
  have hb00 : (b 0 : SpacePoint 2) 0 = 1 := by simp [b]
  have hb01 : (b 0 : SpacePoint 2) 1 = 0 := by simp [b]
  have hb10 : (b 1 : SpacePoint 2) 0 = 0 := by simp [b]
  have hb11 : (b 1 : SpacePoint 2) 1 = 1 := by simp [b]
  simp only [P0, P1, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, hb00, hb01, hb10, hb11]
  ring

private lemma hasDerivAt_sin_mul_const (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.sin (a * r)) (a * Real.cos (a * s)) s := by
  have h : HasDerivAt (fun r ↦ Real.sin (a * r)) (Real.cos (a * s) * (a * 1)) s :=
    (Real.hasDerivAt_sin (a * s)).comp s ((hasDerivAt_id s).const_mul a)
  have hval : Real.cos (a * s) * (a * 1) = a * Real.cos (a * s) := by ring
  rwa [hval] at h

private lemma hasDerivAt_cos_mul_const (a s : ℝ) :
    HasDerivAt (fun r ↦ Real.cos (a * r)) (-a * Real.sin (a * s)) s := by
  have h : HasDerivAt (fun r ↦ Real.cos (a * r)) (-Real.sin (a * s) * (a * 1)) s :=
    (Real.hasDerivAt_cos (a * s)).comp s ((hasDerivAt_id s).const_mul a)
  have hval : -Real.sin (a * s) * (a * 1) = -a * Real.sin (a * s) := by ring
  rwa [hval] at h

private lemma fderiv_taylorGreenVel_zero (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    fderiv ℝ (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, xt.2) 0) xt.1 =
      (Real.pi * Real.sin (Real.pi * xt.1 0) * Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) *
          Real.sin (Real.pi * xt.1 1)) •
        (EuclideanSpace.proj (0 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ) +
      (-Real.cos (Real.pi * xt.1 0) * Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) *
          (Real.pi * Real.cos (Real.pi * xt.1 1))) •
        (EuclideanSpace.proj (1 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ) := by
  set E := Real.exp (-2 * Real.pi ^ 2 * ν * xt.2)
  have hfn : (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, xt.2) 0) =
      fun y ↦ (-Real.cos (Real.pi * y 0) * E) * Real.sin (Real.pi * y 1) := by
    ext y; simp only [taylorGreenVel_zero]; ring
  have hφ : ∀ s, HasDerivAt (fun r ↦ -Real.cos (Real.pi * r) * E)
      (Real.pi * Real.sin (Real.pi * s) * E) s := fun s ↦ by
    have h := (hasDerivAt_cos_mul_const Real.pi s).fun_neg.mul_const E
    have hv : -(-Real.pi * Real.sin (Real.pi * s)) * E =
        Real.pi * Real.sin (Real.pi * s) * E := by ring
    rwa [hv] at h
  rw [hfn]
  exact (hasFDerivAt_mul_coord hφ (hasDerivAt_sin_mul_const Real.pi) xt.1).fderiv

private lemma fderiv_taylorGreenVel_one (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    fderiv ℝ (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, xt.2) 1) xt.1 =
      (Real.pi * Real.cos (Real.pi * xt.1 0) * Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) *
          Real.cos (Real.pi * xt.1 1)) •
        (EuclideanSpace.proj (0 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ) +
      (Real.sin (Real.pi * xt.1 0) * Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) *
          (-Real.pi * Real.sin (Real.pi * xt.1 1))) •
        (EuclideanSpace.proj (1 : Fin 2) : SpacePoint 2 →L[ℝ] ℝ) := by
  set E := Real.exp (-2 * Real.pi ^ 2 * ν * xt.2)
  have hfn : (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, xt.2) 1) =
      fun y ↦ (Real.sin (Real.pi * y 0) * E) * Real.cos (Real.pi * y 1) := by
    ext y; simp only [taylorGreenVel_one]; ring
  rw [hfn]
  exact (hasFDerivAt_mul_coord (fun s ↦ (hasDerivAt_sin_mul_const Real.pi s).mul_const E)
    (hasDerivAt_cos_mul_const Real.pi) xt.1).fderiv

private lemma timeDerivVel_taylorGreenVel (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    timeDerivVel (taylorGreenVel ν) xt 0 =
      2 * Real.pi ^ 2 * ν * Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) ∧
    timeDerivVel (taylorGreenVel ν) xt 1 =
      -2 * Real.pi ^ 2 * ν * Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) := by
  let c := -2 * Real.pi ^ 2 * ν
  have hexp : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * xt.2)) xt.2 := by
    have h : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * xt.2) * (c * 1)) xt.2 :=
      (Real.hasDerivAt_exp (c * xt.2)).comp xt.2 ((hasDerivAt_id xt.2).const_mul c)
    have hval : Real.exp (c * xt.2) * (c * 1) = c * Real.exp (c * xt.2) := by ring
    rwa [hval] at h
  constructor
  · rw [timeDerivVel_apply]
    have h0 := hexp.const_mul (-Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1))
    have hfn : (fun s ↦ taylorGreenVel ν (xt.1, s) 0) =
        fun s ↦ (-Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1)) *
          Real.exp (c * s) := by
      ext s; simp only [taylorGreenVel_zero, c]
    rw [hfn, h0.deriv]
    dsimp only [c]; ring
  · rw [timeDerivVel_apply]
    have h1 := hexp.const_mul (Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1))
    have hfn : (fun s ↦ taylorGreenVel ν (xt.1, s) 1) =
        fun s ↦ (Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1)) *
          Real.exp (c * s) := by
      ext s; simp only [taylorGreenVel_one, c]
    rw [hfn, h1.deriv]
    dsimp only [c]; ring

private lemma spatialLaplacianVel_taylorGreenVel (ν : ℝ) (xt : SpacePoint 2 × ℝ) :
    spatialLaplacianVel (taylorGreenVel ν) xt 0 =
      2 * Real.pi ^ 2 * Real.cos (Real.pi * xt.1 0) * Real.sin (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) ∧
    spatialLaplacianVel (taylorGreenVel ν) xt 1 =
      -2 * Real.pi ^ 2 * Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 1) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) := by
  set E := Real.exp (-2 * Real.pi ^ 2 * ν * xt.2)
  have hsin2 : ∀ s, HasDerivAt (fun r ↦ Real.pi * Real.cos (Real.pi * r))
      (-Real.pi ^ 2 * Real.sin (Real.pi * s)) s := fun s ↦ by
    have h := (hasDerivAt_cos_mul_const Real.pi s).const_mul Real.pi
    have hv : Real.pi * (-Real.pi * Real.sin (Real.pi * s)) =
        -Real.pi ^ 2 * Real.sin (Real.pi * s) := by ring
    rwa [hv] at h
  have hcos2 : ∀ s, HasDerivAt (fun r ↦ -Real.pi * Real.sin (Real.pi * r))
      (-Real.pi ^ 2 * Real.cos (Real.pi * s)) s := fun s ↦ by
    have h := (hasDerivAt_sin_mul_const Real.pi s).const_mul (-Real.pi)
    have hv : -Real.pi * (Real.pi * Real.cos (Real.pi * s)) =
        -Real.pi ^ 2 * Real.cos (Real.pi * s) := by ring
    rwa [hv] at h
  have hφ0 : ∀ s, HasDerivAt (fun r ↦ -Real.cos (Real.pi * r) * E)
      (Real.pi * Real.sin (Real.pi * s) * E) s := fun s ↦ by
    have h := (hasDerivAt_cos_mul_const Real.pi s).fun_neg.mul_const E
    have hv : -(-Real.pi * Real.sin (Real.pi * s)) * E =
        Real.pi * Real.sin (Real.pi * s) * E := by ring
    rwa [hv] at h
  have hφ0' : ∀ s, HasDerivAt (fun r ↦ Real.pi * Real.sin (Real.pi * r) * E)
      (Real.pi ^ 2 * Real.cos (Real.pi * s) * E) s := fun s ↦ by
    have h := ((hasDerivAt_sin_mul_const Real.pi s).const_mul Real.pi).mul_const E
    have hv : Real.pi * (Real.pi * Real.cos (Real.pi * s)) * E =
        Real.pi ^ 2 * Real.cos (Real.pi * s) * E := by ring
    rwa [hv] at h
  have hφ1 : ∀ s, HasDerivAt (fun r ↦ Real.sin (Real.pi * r) * E)
      (Real.pi * Real.cos (Real.pi * s) * E) s :=
    fun s ↦ (hasDerivAt_sin_mul_const Real.pi s).mul_const E
  have hφ1' : ∀ s, HasDerivAt (fun r ↦ Real.pi * Real.cos (Real.pi * r) * E)
      (-Real.pi ^ 2 * Real.sin (Real.pi * s) * E) s :=
    fun s ↦ (hsin2 s).mul_const E
  constructor
  · rw [spatialLaplacianVel_apply]
    have hfn : (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, xt.2) 0) =
        fun y ↦ (-Real.cos (Real.pi * y 0) * E) * Real.sin (Real.pi * y 1) := by
      ext y; simp only [taylorGreenVel_zero]; ring
    rw [hfn, laplacian_mul_coord hφ0 hφ0' (hasDerivAt_sin_mul_const Real.pi) hsin2 xt.1]
    ring
  · rw [spatialLaplacianVel_apply]
    have hfn : (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, xt.2) 1) =
        fun y ↦ (Real.sin (Real.pi * y 0) * E) * Real.cos (Real.pi * y 1) := by
      ext y; simp only [taylorGreenVel_one]; ring
    rw [hfn, laplacian_mul_coord hφ1 hφ1' (hasDerivAt_cos_mul_const Real.pi) hcos2 xt.1]
    ring

private lemma pressureGrad_taylorGreenPress (ν ρ : ℝ) (xt : SpacePoint 2 × ℝ) :
    pressureGrad (taylorGreenPress ν ρ) xt 0 =
      ρ * Real.pi * Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 0) *
        Real.exp (-4 * Real.pi ^ 2 * ν * xt.2) ∧
    pressureGrad (taylorGreenPress ν ρ) xt 1 =
      ρ * Real.pi * Real.sin (Real.pi * xt.1 1) * Real.cos (Real.pi * xt.1 1) *
        Real.exp (-4 * Real.pi ^ 2 * ν * xt.2) := by
  let E4 := Real.exp (-4 * Real.pi ^ 2 * ν * xt.2)
  let P0 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc0 :=
    (hasDerivAt_cos_mul_const (2 * Real.pi) (xt.1 0)).comp_hasFDerivAt xt.1 P0.hasFDerivAt
  have hc1 :=
    (hasDerivAt_cos_mul_const (2 * Real.pi) (xt.1 1)).comp_hasFDerivAt xt.1 P1.hasFDerivAt
  have hp : HasFDerivAt (fun y : SpacePoint 2 ↦ taylorGreenPress ν ρ (y, xt.2)) _ xt.1 :=
    ((hc0.fun_add hc1).const_mul (-(ρ / 4))).mul_const E4
  have hcomp : ∀ k : Fin 2, pressureGrad (taylorGreenPress ν ρ) xt k =
      fderiv ℝ (fun y ↦ taylorGreenPress ν ρ (y, xt.2)) xt.1 (EuclideanSpace.single k 1) := by
    intro k
    have hk : ∇ (fun y ↦ taylorGreenPress ν ρ (y, xt.2)) xt.1 k =
        ⟪∇ (fun y ↦ taylorGreenPress ν ρ (y, xt.2)) xt.1, EuclideanSpace.single k 1⟫ := by
      rw [EuclideanSpace.inner_single_right]; simp
    rw [pressureGrad_apply, hk, inner_gradient_left]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  constructor
  · rw [hcomp 0, hp.fderiv]
    have h2x : 2 * Real.pi * xt.1 0 = 2 * (Real.pi * xt.1 0) := by ring
    simp only [P0, P1, E4, add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
      ite_true, h10, ite_false, smul_eq_mul, h2x, Real.sin_two_mul]
    ring
  · rw [hcomp 1, hp.fderiv]
    have h2y : 2 * Real.pi * xt.1 1 = 2 * (Real.pi * xt.1 1) := by ring
    simp only [P0, P1, E4, add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply,
      h01, ite_false, ite_true, smul_eq_mul, h2y, Real.sin_two_mul]
    ring

private lemma differentiableAt_time_taylorGreenVel (ν : ℝ) (x : SpacePoint 2) (t : ℝ) (k : Fin 2) :
    DifferentiableAt ℝ (fun s ↦ taylorGreenVel ν (x, s) k) t := by
  let c := -2 * Real.pi ^ 2 * ν
  have hexp : DifferentiableAt ℝ (fun s ↦ Real.exp (c * s)) t :=
    ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).differentiableAt
  fin_cases k
  · simp only [Fin.zero_eta]
    have hfn : (fun s ↦ taylorGreenVel ν (x, s) 0) =
        fun s ↦ (-Real.cos (Real.pi * x 0) * Real.sin (Real.pi * x 1)) * Real.exp (c * s) := by
      ext s; simp only [taylorGreenVel_zero, c]
    rw [hfn]
    exact hexp.const_mul _
  · simp only [Fin.mk_one]
    have hfn : (fun s ↦ taylorGreenVel ν (x, s) 1) =
        fun s ↦ (Real.sin (Real.pi * x 0) * Real.cos (Real.pi * x 1)) * Real.exp (c * s) := by
      ext s; simp only [taylorGreenVel_one, c]
    rw [hfn]
    exact hexp.const_mul _

private lemma differentiableAt_space_taylorGreenVel (ν : ℝ) (x : SpacePoint 2) (t : ℝ)
    (k : Fin 2) : DifferentiableAt ℝ (fun y ↦ taylorGreenVel ν (y, t) k) x := by
  set E := Real.exp (-2 * Real.pi ^ 2 * ν * t)
  fin_cases k
  · simp only [Fin.zero_eta]
    have hfn : (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, t) 0) =
        fun y ↦ (-Real.cos (Real.pi * y 0) * E) * Real.sin (Real.pi * y 1) := by
      ext y; simp only [taylorGreenVel_zero]; ring
    rw [hfn]
    exact (hasFDerivAt_mul_coord
      (fun s ↦ (hasDerivAt_cos_mul_const Real.pi s).fun_neg.mul_const E)
      (hasDerivAt_sin_mul_const Real.pi) x).differentiableAt
  · simp only [Fin.mk_one]
    have hfn : (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, t) 1) =
        fun y ↦ (Real.sin (Real.pi * y 0) * E) * Real.cos (Real.pi * y 1) := by
      ext y; simp only [taylorGreenVel_one]; ring
    rw [hfn]
    exact (hasFDerivAt_mul_coord (fun s ↦ (hasDerivAt_sin_mul_const Real.pi s).mul_const E)
      (hasDerivAt_cos_mul_const Real.pi) x).differentiableAt

private lemma differentiableAt_fderiv_space_taylorGreenVel (ν : ℝ) (x : SpacePoint 2) (t : ℝ)
    (k : Fin 2) : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ taylorGreenVel ν (y, t) k)) x := by
  set E := Real.exp (-2 * Real.pi ^ 2 * ν * t)
  let P0 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsin2 : ∀ s, HasDerivAt (fun r ↦ Real.pi * Real.cos (Real.pi * r))
      (-Real.pi ^ 2 * Real.sin (Real.pi * s)) s := fun s ↦ by
    have h := (hasDerivAt_cos_mul_const Real.pi s).const_mul Real.pi
    have hv : Real.pi * (-Real.pi * Real.sin (Real.pi * s)) =
        -Real.pi ^ 2 * Real.sin (Real.pi * s) := by ring
    rwa [hv] at h
  have hcos2 : ∀ s, HasDerivAt (fun r ↦ -Real.pi * Real.sin (Real.pi * r))
      (-Real.pi ^ 2 * Real.cos (Real.pi * s)) s := fun s ↦ by
    have h := (hasDerivAt_sin_mul_const Real.pi s).const_mul (-Real.pi)
    have hv : -Real.pi * (Real.pi * Real.cos (Real.pi * s)) =
        -Real.pi ^ 2 * Real.cos (Real.pi * s) := by ring
    rwa [hv] at h
  fin_cases k
  · simp only [Fin.zero_eta]
    have hfn : fderiv ℝ (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, t) 0) =
        fun y ↦
          ((Real.pi * Real.sin (Real.pi * y 0) * E) * Real.sin (Real.pi * y 1)) • P0 +
          ((-Real.cos (Real.pi * y 0) * E) * (Real.pi * Real.cos (Real.pi * y 1))) • P1 :=
      funext fun y ↦ fderiv_taylorGreenVel_zero ν (y, t)
    rw [hfn]
    have hφ0' : ∀ s, HasDerivAt (fun r ↦ Real.pi * Real.sin (Real.pi * r) * E)
        (Real.pi * (Real.pi * Real.cos (Real.pi * s)) * E) s :=
      fun s ↦ ((hasDerivAt_sin_mul_const Real.pi s).const_mul Real.pi).mul_const E
    have hφ0 : ∀ s, HasDerivAt (fun r ↦ -Real.cos (Real.pi * r) * E)
        (-(-Real.pi * Real.sin (Real.pi * s)) * E) s :=
      fun s ↦ (hasDerivAt_cos_mul_const Real.pi s).fun_neg.mul_const E
    exact (((hasFDerivAt_mul_coord hφ0' (hasDerivAt_sin_mul_const Real.pi) x).smul_const P0).fun_add
      ((hasFDerivAt_mul_coord hφ0 hsin2 x).smul_const P1)).differentiableAt
  · simp only [Fin.mk_one]
    have hfn : fderiv ℝ (fun y : SpacePoint 2 ↦ taylorGreenVel ν (y, t) 1) =
        fun y ↦
          ((Real.pi * Real.cos (Real.pi * y 0) * E) * Real.cos (Real.pi * y 1)) • P0 +
          ((Real.sin (Real.pi * y 0) * E) * (-Real.pi * Real.sin (Real.pi * y 1))) • P1 :=
      funext fun y ↦ fderiv_taylorGreenVel_one ν (y, t)
    rw [hfn]
    have hφ1' : ∀ s, HasDerivAt (fun r ↦ Real.pi * Real.cos (Real.pi * r) * E)
        (-Real.pi ^ 2 * Real.sin (Real.pi * s) * E) s :=
      fun s ↦ (hsin2 s).mul_const E
    have hφ1 : ∀ s, HasDerivAt (fun r ↦ Real.sin (Real.pi * r) * E)
        (Real.pi * Real.cos (Real.pi * s) * E) s :=
      fun s ↦ (hasDerivAt_sin_mul_const Real.pi s).mul_const E
    exact (((hasFDerivAt_mul_coord hφ1' (hasDerivAt_cos_mul_const Real.pi) x).smul_const P0).fun_add
      ((hasFDerivAt_mul_coord hφ1 hcos2 x).smul_const P1)).differentiableAt

private lemma differentiableAt_space_taylorGreenPress (ν ρ : ℝ) (x : SpacePoint 2) (t : ℝ) :
    DifferentiableAt ℝ (fun y ↦ taylorGreenPress ν ρ (y, t)) x := by
  let E4 := Real.exp (-4 * Real.pi ^ 2 * ν * t)
  let P0 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let P1 : SpacePoint 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hc0 :=
    (hasDerivAt_cos_mul_const (2 * Real.pi) (x 0)).comp_hasFDerivAt x P0.hasFDerivAt
  have hc1 :=
    (hasDerivAt_cos_mul_const (2 * Real.pi) (x 1)).comp_hasFDerivAt x P1.hasFDerivAt
  exact (((hc0.fun_add hc1).const_mul (-(ρ / 4))).mul_const E4).differentiableAt

/-- The analytical two-dimensional Taylor–Green vortex solves the incompressible Navier–Stokes
system with viscosity $\nu$ and unit density $\rho = 1$ on $\mathbb{R}^2 \times \mathbb{R}$. -/
theorem solvesIncompressibleNavierStokes_taylorGreen (ν : ℝ) :
    SolvesIncompressibleNavierStokes ν taylorGreenInit (taylorGreenVel ν)
      (taylorGreenPress ν 1) := by
  rw [solvesIncompressibleNavierStokes_iff]
  refine ⟨differentiableAt_time_taylorGreenVel ν, differentiableAt_space_taylorGreenVel ν,
    differentiableAt_fderiv_space_taylorGreenVel ν, differentiableAt_space_taylorGreenPress ν 1,
    fun xt ↦ ?_, taylorGreenVel_at_zero ν, fun xt ↦ ?_⟩
  · obtain ⟨ht0, ht1⟩ := timeDerivVel_taylorGreenVel ν xt
    obtain ⟨hl0, hl1⟩ := spatialLaplacianVel_taylorGreenVel ν xt
    obtain ⟨hp0, hp1⟩ := pressureGrad_taylorGreenPress ν 1 xt
    have hexp_sq : Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) *
        Real.exp (-2 * Real.pi ^ 2 * ν * xt.2) =
        Real.exp (-4 * Real.pi ^ 2 * ν * xt.2) := by
      rw [← Real.exp_add]; congr 1; ring
    ext k
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.zero_apply, nsMomentumResidual_apply, ht0, hl0, hp0,
        convectiveDeriv_apply, inner_gradient_right, RCLike.conj_to_real]
      rw [fderiv_taylorGreenVel_zero]
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
        taylorGreenVel_zero, taylorGreenVel_one]
      have hsc1 := Real.sin_sq_add_cos_sq (Real.pi * xt.1 1)
      linear_combination
        -Real.pi * Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 0) *
          Real.exp (-4 * Real.pi ^ 2 * ν * xt.2) * hsc1 -
        Real.pi * Real.sin (Real.pi * xt.1 0) * Real.cos (Real.pi * xt.1 0) *
          (Real.sin (Real.pi * xt.1 1) ^ 2 + Real.cos (Real.pi * xt.1 1) ^ 2) * hexp_sq
    · simp only [Fin.mk_one, PiLp.zero_apply, nsMomentumResidual_apply, ht1, hl1, hp1,
        convectiveDeriv_apply, inner_gradient_right, RCLike.conj_to_real]
      rw [fderiv_taylorGreenVel_one]
      simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
        taylorGreenVel_zero, taylorGreenVel_one]
      have hsc0 := Real.sin_sq_add_cos_sq (Real.pi * xt.1 0)
      linear_combination
        -Real.pi * Real.sin (Real.pi * xt.1 1) * Real.cos (Real.pi * xt.1 1) *
          Real.exp (-4 * Real.pi ^ 2 * ν * xt.2) * hsc0 -
        Real.pi * Real.sin (Real.pi * xt.1 1) * Real.cos (Real.pi * xt.1 1) *
          (Real.sin (Real.pi * xt.1 0) ^ 2 + Real.cos (Real.pi * xt.1 0) ^ 2) * hexp_sq
  · rw [spatialDiv_def, Fin.sum_univ_two, fderiv_taylorGreenVel_zero, fderiv_taylorGreenVel_one]
    simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, PiLp.single_apply, ite_true,
      zero_ne_one, one_ne_zero, ite_false, smul_eq_mul]
    ring

end Papers.arxiv_2603_23072
