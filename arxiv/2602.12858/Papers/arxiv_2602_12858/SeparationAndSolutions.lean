module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Felski, Andreas Fring, "Conformal
   bi-Hamiltonian structure and integrability of an interacting Pais-Uhlenbeck oscillator",
   arXiv:2602.12858 (v1), https://arxiv.org/abs/2602.12858. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_12858.Basic
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Complex.Sqrt

/-!
# Classical Solutions, Quadrature Reduction, and Stäckel Separation

Formalizes Section 4 (`Classical solutions`, subsections 4.1–4.3) of `arXiv:2602.12858v1` for the
interacting Pais-Uhlenbeck oscillator and its integrable Hénon-Heiles counterpart.

## Main declarations

- `puConformalSingularSet`: singular hypersurface `3 β + 2 g² q² - 2 g q̈ = 0` where
  `puConformalFactor` degenerates (Section 4.1).
- `hhAlgebraicF`, `hhQuadraticA`, `hhQuadraticB`, `hhQuadraticC`,
  `hh1Hamiltonian_sq_momentum_eq`, `hh_slope_quadratic_eq_zero`, `quadratic_eq_zero_iff_roots`,
  `hh_dx_sq_quadrature`, `hh_time_quadrature_integral`: algebraic reduction to quadratures
  (Section 4.2, Eq. (33)–(39)).
- `hhKillingTensor`, `hhPotential2`, `hh2Hamiltonian_eq_killingTensor`, `stackelU`, `stackelV`,
  `hhRecursionOperator`, `hhPoissonJ1_mul_neg_self`, `hhRecursionConfigBlock`,
  `hhRecursionOperator_configBlock_eq`, `hhRecursionConfigBlock_eigenvalues`,
  `stackel_canonical_one_form`, `stackel_hh1HamiltonianC`, `stackel_hh2HamiltonianC`,
  `stackelMatrix`, `stackelPhi`, `stackelQuarticP4`, `stackel_separated_quartic`,
  `stackel_time_decoupling_sq`, `stackel_time_decoupling_signed`: Killing tensor and recursion
  operator eigenvalues, canonical Stäckel coordinates, quartic separation curves, and Stäckel
  time decoupling (Section 4.3, Eq. (40)–(56)).
- `degenerateE1`, `degenerateE2`, `degenerateDiscriminant`, `degenerateRootPlus`,
  `degenerateRootMinus`, `stackelQuarticP4_degenerate_factorization`, `ellipticF`, `ellipticPi`,
  `ellipticTau`, `ellipticTau_sub_eq_integral`, `neg_ellipticTau_sub_eq_integral`,
  `stackel_time_integral`, `stackelReconstructX`, `figure3_degenerate_params_nonvacuous`:
  degenerate-root factorization, incomplete elliptic integral evaluation, Stäckel time
  quadrature, trajectory reconstruction, and Figure 3 parameter instantiation (Eq. (57)–(64)).

## Source correspondence

- `ConformalbiH.tex`: Section 4, lines 505–747, equations
  `\label{p2}`, and Figure 3.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_12858

private lemma cons4_eval (a b c d : ℝ) :
    ![a, b, c, d] 0 = a ∧ ![a, b, c, d] 1 = b ∧ ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Section 4.1: Conformal Factor Singular Hypersurface -/

/-- Singular hypersurface `3 β + 2 g² q² - 2 g q̈ = 0` in phase space `(q, q̇, q̈, q⃛)` where
the denominator of `puConformalFactor` vanishes (Section 4.1). -/
def puConformalSingularSet (p : PUParams) : Set (Fin 4 → ℝ) :=
  {x | 3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2 = 0}

theorem mem_puConformalSingularSet_iff (p : PUParams) (x : Fin 4 → ℝ) :
    x ∈ puConformalSingularSet p ↔ 3 * p.β + 2 * p.g ^ 2 * x 0 ^ 2 - 2 * p.g * x 2 = 0 :=
  Iff.rfl

/-- Along `puConformalSingularSet`, the denominator of `puConformalFactor` vanishes. -/
theorem puConformalFactor_eq_zero_of_mem_singularSet {p : PUParams} {x : Fin 4 → ℝ}
    (hx : x ∈ puConformalSingularSet p) : puConformalFactor p x = 0 := by
  rw [puConformalFactor_def, (mem_puConformalSingularSet_iff p x).mp hx, div_zero]

/-- Off `puConformalSingularSet`, when `β ≠ 0`, `puConformalFactor` is nonzero. -/
theorem puConformalFactor_ne_zero_of_not_mem_singularSet {p : PUParams} {x : Fin 4 → ℝ}
    (hβ : p.β ≠ 0) (hx : x ∉ puConformalSingularSet p) : puConformalFactor p x ≠ 0 := by
  rw [puConformalFactor_def]
  exact div_ne_zero (mul_ne_zero (by norm_num) hβ) ((mem_puConformalSingularSet_iff p x).not.mp hx)

/-! ### Section 4.2: Algebraic Reduction to Quadratures -/

/-- Auxiliary polynomial `F(x, y, E₁) := 2 E₁ + 4 x³ + 2 x y² - α̃ x² - β̃ y²`. -/
def hhAlgebraicF (αTilde βTilde E₁ x y : ℝ) : ℝ :=
  2 * E₁ + 4 * x ^ 3 + 2 * x * y ^ 2 - αTilde * x ^ 2 - βTilde * y ^ 2

theorem hhAlgebraicF_def (αTilde βTilde E₁ x y : ℝ) :
    hhAlgebraicF αTilde βTilde E₁ x y =
      2 * E₁ + 4 * x ^ 3 + 2 * x * y ^ 2 - αTilde * x ^ 2 - βTilde * y ^ 2 := rfl

/-- Leading coefficient `A(x, y, E₁, E₂)` of the slope quadratic. -/
def hhQuadraticA (αTilde βTilde E₁ E₂ x y : ℝ) : ℝ :=
  16 * x ^ 4 + y ^ 4 - 2 * x * y ^ 2 * αTilde +
    x ^ 2 * (12 * y ^ 2 + αTilde * (αTilde - 4 * βTilde)) -
    8 * x ^ 3 * (αTilde - 2 * βTilde) + (8 * x - 2 * αTilde + 8 * βTilde) * E₁ - E₂

/-- Linear coefficient `B(x, y, E₁)` of the slope quadratic. -/
def hhQuadraticB (αTilde βTilde E₁ x y : ℝ) : ℝ :=
  4 * x ^ 2 * y * αTilde + 4 * y ^ 3 * βTilde - 16 * x ^ 3 * y - 8 * x * y ^ 3 - 8 * E₁ * y

/-- Constant coefficient `C(x, y, E₂)` of the slope quadratic. -/
def hhQuadraticC (αTilde βTilde E₂ x y : ℝ) : ℝ :=
  4 * x ^ 2 * y ^ 2 + y ^ 4 - 4 * x * y ^ 2 * βTilde -
    y ^ 2 * αTilde * βTilde + 4 * y ^ 2 * βTilde ^ 2 - E₂

/-- Product form `p² (1 + r²) = F(x, y, E₁)` of the first energy integral. -/
theorem hh1Hamiltonian_sq_momentum_mul {αTilde βTilde E₁ x y p r : ℝ}
    (hE₁ : hh1Hamiltonian αTilde βTilde ![x, y, p, r * p] = E₁) :
    p ^ 2 * (1 + r ^ 2) = hhAlgebraicF αTilde βTilde E₁ x y := by
  rcases cons4_eval x y p (r * p) with ⟨h0, h1, h2, h3⟩
  rw [hh1Hamiltonian_def, h0, h1, h2, h3] at hE₁
  rw [hhAlgebraicF_def]
  linear_combination 2 * hE₁

/-- Velocity-squared formula `p² = F(x, y, E₁) / (1 + r²)`. -/
theorem hh1Hamiltonian_sq_momentum_eq {αTilde βTilde E₁ x y p r : ℝ}
    (hE₁ : hh1Hamiltonian αTilde βTilde ![x, y, p, r * p] = E₁) :
    p ^ 2 = hhAlgebraicF αTilde βTilde E₁ x y / (1 + r ^ 2) := by
  rw [eq_div_iff (by positivity : 1 + r ^ 2 ≠ 0)]
  exact hh1Hamiltonian_sq_momentum_mul hE₁

/-- Eliminating `p²` from `ℋ₁ = E₁` and `ℋ₂ = E₂` yields `A r² + B r + C = 0`. -/
theorem hh_slope_quadratic_eq_zero {αTilde βTilde E₁ E₂ x y p r : ℝ}
    (hE₁ : hh1Hamiltonian αTilde βTilde ![x, y, p, r * p] = E₁)
    (hE₂ : hh2Hamiltonian αTilde βTilde ![x, y, p, r * p] = E₂) :
    hhQuadraticA αTilde βTilde E₁ E₂ x y * r ^ 2 +
      hhQuadraticB αTilde βTilde E₁ x y * r + hhQuadraticC αTilde βTilde E₂ x y = 0 := by
  have h1 := hh1Hamiltonian_sq_momentum_mul hE₁
  rcases cons4_eval x y p (r * p) with ⟨hz0, hz1, hz2, hz3⟩
  rw [hh2Hamiltonian_def, hz0, hz1, hz2, hz3] at hE₂
  rw [hhAlgebraicF_def] at h1
  dsimp only [hhQuadraticA, hhQuadraticB, hhQuadraticC]
  linear_combination (1 + r ^ 2) * hE₂ - ((4 * βTilde - αTilde + 4 * x) * r ^ 2 - 4 * y * r) * h1

/-- Quadratic root formula `r = (-B ± √(B² - 4 A C)) / (2 A)`. -/
theorem quadratic_eq_zero_iff_roots {A B C r : ℝ} (hA : A ≠ 0) (hdisc : 0 ≤ B ^ 2 - 4 * A * C) :
    A * r ^ 2 + B * r + C = 0 ↔
      r = (-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) ∨
        r = (-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A) := by
  have h2A : 2 * A ≠ 0 := mul_ne_zero two_ne_zero hA
  have hsq : Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 = B ^ 2 - 4 * A * C := Real.sq_sqrt hdisc
  constructor
  · intro h
    have hcomp : (2 * A * r + B) ^ 2 = Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 := by
      rw [hsq]
      linear_combination 4 * A * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hcomp with hpos | hneg
    · exact Or.inl ((eq_div_iff h2A).mpr (by linarith))
    · exact Or.inr ((eq_div_iff h2A).mpr (by linarith))
  · intro hr
    have hlin : (2 * A * r + B) ^ 2 = B ^ 2 - 4 * A * C := by
      rcases hr with rfl | rfl
      · have hpos : 2 * A * ((-B + Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) + B =
            Real.sqrt (B ^ 2 - 4 * A * C) := by field_simp; ring
        rw [hpos, hsq]
      · have hneg : 2 * A * ((-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) + B =
            -Real.sqrt (B ^ 2 - 4 * A * C) := by field_simp; ring
        calc
          (2 * A * ((-B - Real.sqrt (B ^ 2 - 4 * A * C)) / (2 * A)) + B) ^ 2 =
              (-Real.sqrt (B ^ 2 - 4 * A * C)) ^ 2 := by rw [hneg]
          _ = Real.sqrt (B ^ 2 - 4 * A * C) ^ 2 := neg_sq _
          _ = B ^ 2 - 4 * A * C := hsq
    have hzero : 4 * A * (A * r ^ 2 + B * r + C) = 0 := by linear_combination hlin
    exact (mul_eq_zero.mp hzero).resolve_left (mul_ne_zero (by norm_num) hA)

/-- Velocity quadrature `(dx / dt)² = F(x, y, E₁) / (1 + r²)` (Eq. (38)). -/
theorem hh_dx_sq_quadrature {αTilde βTilde E₁ : ℝ} {x y : ℝ → ℝ} {r t : ℝ}
    (hy : deriv y t = r * deriv x t)
    (hE₁ : hh1Hamiltonian αTilde βTilde ![x t, y t, deriv x t, deriv y t] = E₁) :
    (deriv x t) ^ 2 = hhAlgebraicF αTilde βTilde E₁ (x t) (y t) / (1 + r ^ 2) := by
  rw [hy] at hE₁
  exact hh1Hamiltonian_sq_momentum_eq hE₁

/-- Inverse velocity identity `(dx / dt)⁻¹ = √((1 + r²) / F)` connecting Eq. (38) and Eq. (39). -/
theorem hh_inv_deriv_eq_sqrt_quadrature {F r v : ℝ} (hv : 0 < v) (hF : 0 < F)
    (hsq : v ^ 2 = F / (1 + r ^ 2)) : v⁻¹ = Real.sqrt ((1 + r ^ 2) / F) := by
  have hr : 0 < 1 + r ^ 2 := by positivity
  refine eq_comm.mp ((Real.sqrt_eq_iff_mul_self_eq (by positivity) (inv_nonneg.mpr hv.le)).mpr ?_)
  rw [← sq, inv_pow, hsq, inv_div]

/-- Fundamental Theorem of Calculus integral form `t(x) - t(x₀) = ∫_{x₀}^x √((1 + r²) / F) ds`. -/
theorem hh_time_quadrature_integral {αTilde βTilde E₁ x₀ x : ℝ} {y r t : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.uIcc x₀ x,
      HasDerivAt t (Real.sqrt ((1 + r s ^ 2) / hhAlgebraicF αTilde βTilde E₁ s (y s))) s)
    (hint : IntervalIntegrable
      (fun s => Real.sqrt ((1 + r s ^ 2) / hhAlgebraicF αTilde βTilde E₁ s (y s)))
      MeasureTheory.volume x₀ x) :
    t x - t x₀ =
      ∫ s in x₀..x, Real.sqrt ((1 + r s ^ 2) / hhAlgebraicF αTilde βTilde E₁ s (y s)) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-! ### Section 4.3: Stäckel Separation of Variables and Killing Tensor -/

/-- Configuration-space Killing tensor `K^{ij}(x, y)` associated with `ℋ₂` (Eq. (41)). -/
def hhKillingTensor (αTilde βTilde x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -4 * y
    | 1, 0 => -4 * y
    | 1, 1 => 2 * (4 * βTilde - αTilde) + 8 * x

theorem hhKillingTensor_apply (αTilde βTilde x y : ℝ) (i j : Fin 2) :
    hhKillingTensor αTilde βTilde x y i j =
      match i, j with
      | 0, 0 => 0
      | 0, 1 => -4 * y
      | 1, 0 => -4 * y
      | 1, 1 => 2 * (4 * βTilde - αTilde) + 8 * x := rfl

/-- Configuration-space potential `V(x, y)` in `ℋ₂ = (1/2) K^{ij} p_i p_j + V(x, y)` (Eq. (40),
with the standard kinetic factor `1/2` noted after Eq. (42)). -/
def hhPotential2 (αTilde βTilde x y : ℝ) : ℝ :=
  (4 * βTilde - αTilde) * βTilde * y ^ 2 + 4 * x ^ 2 * y ^ 2 - 4 * x * y ^ 2 * βTilde + y ^ 4

/-- Decomposition of `ℋ₂` into the Killing tensor quadratic form and potential (Eq. (40)–(41)). -/
theorem hh2Hamiltonian_eq_killingTensor (αTilde βTilde x y px py : ℝ) :
    hh2Hamiltonian αTilde βTilde ![x, y, px, py] =
      (1 / 2) * (![px, py] ⬝ᵥ (hhKillingTensor αTilde βTilde x y).mulVec ![px, py]) +
        hhPotential2 αTilde βTilde x y := by
  rcases cons4_eval x y px py with ⟨h0, h1, h2, h3⟩
  rw [hh2Hamiltonian_def, h0, h1, h2, h3]
  simp only [hhPotential2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, hhKillingTensor_apply]
  ring

/-- Larger eigenvalue `u(x, y)` of the Killing tensor `K^{ij}` (Eq. (42)). -/
def stackelU (αTilde βTilde x y : ℝ) : ℝ :=
  4 * x - αTilde + 4 * βTilde + Real.sqrt (16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2)

/-- Smaller eigenvalue `v(x, y)` of the Killing tensor `K^{ij}` (Eq. (42)). -/
def stackelV (αTilde βTilde x y : ℝ) : ℝ :=
  4 * x - αTilde + 4 * βTilde - Real.sqrt (16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2)

/-- `stackelU` satisfies the characteristic equation `λ² - (8 x - 2 α̃ + 8 β̃) λ - 16 y² = 0`. -/
theorem stackelU_char_eq (αTilde βTilde x y : ℝ) :
    (stackelU αTilde βTilde x y) ^ 2 -
      (8 * x - 2 * αTilde + 8 * βTilde) * stackelU αTilde βTilde x y - 16 * y ^ 2 = 0 := by
  have hsq : Real.sqrt (16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2) ^ 2 =
      16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only [stackelU]
  linear_combination hsq

/-- `stackelV` satisfies the characteristic equation `λ² - (8 x - 2 α̃ + 8 β̃) λ - 16 y² = 0`. -/
theorem stackelV_char_eq (αTilde βTilde x y : ℝ) :
    (stackelV αTilde βTilde x y) ^ 2 -
      (8 * x - 2 * αTilde + 8 * βTilde) * stackelV αTilde βTilde x y - 16 * y ^ 2 = 0 := by
  have hsq : Real.sqrt (16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2) ^ 2 =
      16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only [stackelV]
  linear_combination hsq

/-- Coordinate inversion for `x` in terms of Stäckel variables `(u, v)`. -/
theorem stackel_coord_x_eq (αTilde βTilde x y : ℝ) :
    x = (stackelU αTilde βTilde x y + stackelV αTilde βTilde x y +
      2 * αTilde - 8 * βTilde) / 8 := by
  dsimp only [stackelU, stackelV]
  ring

/-- Coordinate inversion for `y²` in terms of Stäckel variables `(u, v)`. -/
theorem stackel_coord_y_sq_eq (αTilde βTilde x y : ℝ) :
    y ^ 2 = -(stackelU αTilde βTilde x y * stackelV αTilde βTilde x y) / 16 := by
  have hsq : Real.sqrt (16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2) ^ 2 =
      16 * y ^ 2 + (αTilde - 4 * βTilde - 4 * x) ^ 2 := Real.sq_sqrt (by positivity)
  dsimp only [stackelU, stackelV]
  linear_combination -(1 / 16 : ℝ) * hsq

/-- Real-slice reconstruction `y = ± (1 / 4) √(-u v)` when `u v ≤ 0`. -/
theorem stackel_real_y_eq_of_sq {u v y : ℝ} (huv : u * v ≤ 0) (hy : y ^ 2 = -(u * v) / 16) :
    y = (1 / 4) * Real.sqrt (-(u * v)) ∨ y = -(1 / 4) * Real.sqrt (-(u * v)) := by
  have hsq : Real.sqrt (-(u * v)) ^ 2 = -(u * v) := Real.sq_sqrt (neg_nonneg.mpr huv)
  have hsq' : y ^ 2 = ((1 / 4) * Real.sqrt (-(u * v))) ^ 2 := by
    linear_combination hy - (1 / 16 : ℝ) * hsq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
  · exact Or.inl hpos
  · exact Or.inr (by linarith)

/-- Recursion operator `R = J₂ J₁⁻¹ = J₂ (-J₁)` of the integrable Hénon-Heiles system
(Section 4.3, lines 599–605, 630). -/
def hhRecursionOperator (αTilde βTilde : ℝ) (z : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  hhPoissonJ2 αTilde βTilde z * (-hhPoissonJ1)

/-- Inverse identity `J₁ (-J₁) = I₄` showing `-hhPoissonJ1` is the matrix inverse `J₁⁻¹`. -/
theorem hhPoissonJ1_mul_neg_self : hhPoissonJ1 * (-hhPoissonJ1) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, hhPoissonJ1_def]

/-- Configuration-space `2 × 2` block of the recursion operator `R = J₂ J₁⁻¹` (Section 4.3,
lines 599–605, 630). -/
def hhRecursionConfigBlock (αTilde βTilde x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with
    | 0, 0 => 2 * (αTilde / 4 - βTilde - x)
    | 0, 1 => -y
    | 1, 0 => -y
    | 1, 1 => 0

/-- The top-left `2 × 2` configuration-space restriction of `R = J₂ J₁⁻¹` at `z = ![x, y, px, py]`
equals `hhRecursionConfigBlock αTilde βTilde x y`. -/
theorem hhRecursionOperator_configBlock_eq (αTilde βTilde x y px py : ℝ) (i j : Fin 2) :
    hhRecursionOperator αTilde βTilde ![x, y, px, py]
      (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
    hhRecursionConfigBlock αTilde βTilde x y i j := by
  fin_cases i <;> fin_cases j <;>
    simp [hhRecursionOperator, hhRecursionConfigBlock, Matrix.mul_apply, Fin.sum_univ_four,
      hhPoissonJ2_def, hhPoissonJ1_def]

/-- The scaled eigenvalues `-u / 4` and `-v / 4` are the roots of the characteristic polynomial
`λ² - tr(R_config) λ + det(R_config) = 0` of the configuration-space block of `R = J₂ J₁⁻¹`
(Section 4.3, line 630). -/
theorem hhRecursionConfigBlock_eigenvalues (αTilde βTilde x y : ℝ) :
    let trR := hhRecursionConfigBlock αTilde βTilde x y 0 0 +
      hhRecursionConfigBlock αTilde βTilde x y 1 1
    let detR := hhRecursionConfigBlock αTilde βTilde x y 0 0 *
        hhRecursionConfigBlock αTilde βTilde x y 1 1 -
      hhRecursionConfigBlock αTilde βTilde x y 0 1 *
        hhRecursionConfigBlock αTilde βTilde x y 1 0
    (-(stackelU αTilde βTilde x y / 4)) ^ 2 - trR * (-(stackelU αTilde βTilde x y / 4)) + detR = 0 ∧
      (-(stackelV αTilde βTilde x y / 4)) ^ 2 -
        trR * (-(stackelV αTilde βTilde x y / 4)) + detR = 0 := by
  have hu := stackelU_char_eq αTilde βTilde x y
  have hv := stackelV_char_eq αTilde βTilde x y
  dsimp only [hhRecursionConfigBlock, Matrix.of_apply]
  refine ⟨?_, ?_⟩
  · linear_combination (1 / 16 : ℝ) * hu
  · linear_combination (1 / 16 : ℝ) * hv

/-- Complexified first Hamiltonian `ℋ₁(x, y, p_x, p_y)` over `ℂ` (Eq. (46)). -/
def hh1HamiltonianC (αTilde βTilde x y px py : ℂ) : ℂ :=
  px ^ 2 / 2 + py ^ 2 / 2 + (αTilde / 2) * x ^ 2 + (βTilde / 2) * y ^ 2 - 2 * x ^ 3 - x * y ^ 2

/-- Complexified second Hamiltonian `ℋ₂(x, y, p_x, p_y)` over `ℂ` (Eq. (47)). -/
def hh2HamiltonianC (αTilde βTilde x y px py : ℂ) : ℂ :=
  (4 * βTilde - αTilde) * (py ^ 2 + βTilde * y ^ 2) +
    4 * (x ^ 2 * y ^ 2 - x * y ^ 2 * βTilde - y * px * py + x * py ^ 2) + y ^ 4

/-- Fourth-order polynomial auxiliary function `F(x) = (1/256) x (8 β̃ - x) (x + 2 α̃ - 8 β̃)²`
(Eq. (48)). -/
def stackelAuxF (αTilde βTilde x : ℝ) : ℝ :=
  (1 / 256) * x * (8 * βTilde - x) * (x + 2 * αTilde - 8 * βTilde) ^ 2

/-- Complexified auxiliary polynomial `F(x)` over `ℂ` (Eq. (48)). -/
def stackelAuxFC (αTilde βTilde x : ℂ) : ℂ :=
  (1 / 256) * x * (8 * βTilde - x) * (x + 2 * αTilde - 8 * βTilde) ^ 2

private lemma stackel_complex_sq_identities {s u v pu pv : ℂ} (hs : s ^ 2 = 1) :
    (s * (Complex.I / 4) * Complex.sqrt (u * v)) ^ 2 = -(u * v) / 16 ∧
      (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) ^ 2 =
        -64 * u * v * ((pu - pv) / (u - v)) ^ 2 ∧
      (s * (Complex.I / 4) * Complex.sqrt (u * v)) *
        (8 * (pu * u - pv * v) / (u - v)) *
        (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) =
        (-2 * u * v * (pu - pv) / (u - v)) * (8 * (pu * u - pv * v) / (u - v)) := by
  have hw := Complex.sq_sqrt (u * v)
  have hI := Complex.I_sq
  refine ⟨?_, ?_, ?_⟩
  · calc
      (s * (Complex.I / 4) * Complex.sqrt (u * v)) ^ 2 =
          s ^ 2 * Complex.I ^ 2 * Complex.sqrt (u * v) ^ 2 / 16 := by ring
      _ = -(u * v) / 16 := by rw [hs, hI, hw]; ring
  · calc
      (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) ^ 2 =
          64 * s ^ 2 * Complex.I ^ 2 * ((pu - pv) / (u - v)) ^ 2 *
            Complex.sqrt (u * v) ^ 2 := by ring
      _ = -64 * u * v * ((pu - pv) / (u - v)) ^ 2 := by rw [hs, hI, hw]; ring
  · calc
      (s * (Complex.I / 4) * Complex.sqrt (u * v)) * (8 * (pu * u - pv * v) / (u - v)) *
          (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) =
          2 * s ^ 2 * Complex.I ^ 2 * ((pu - pv) / (u - v)) *
            Complex.sqrt (u * v) ^ 2 * (8 * (pu * u - pv * v) / (u - v)) := by ring
      _ = (-2 * u * v * (pu - pv) / (u - v)) * (8 * (pu * u - pv * v) / (u - v)) := by
        rw [hs, hI, hw]; ring

/-- Canonical Liouville 1-form identity `p_x dx + p_y dy = p_u du + p_v dv` under the Stäckel
momentum transformation (Eq. (44)–(45)). -/
theorem stackel_canonical_one_form {s u v pu pv du dv dx dy : ℂ} (huv : u - v ≠ 0)
    (hdx : dx = (du + dv) / 8)
    (hdy : 2 * (s * (Complex.I / 4) * Complex.sqrt (u * v)) * dy = -(v * du + u * dv) / 16) :
    (8 * (pu * u - pv * v) / (u - v)) * dx +
      (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) * dy =
      pu * du + pv * dv := by
  have hpy_dy :
      (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) * dy =
        16 * ((pu - pv) / (u - v)) *
          (2 * (s * (Complex.I / 4) * Complex.sqrt (u * v)) * dy) := by ring
  rw [hdx, hpy_dy, hdy]
  field_simp
  ring

/-- Stäckel representation of the complexified first Hamiltonian `ℋ₁(u, v, p_u, p_v)` (Eq. (46)). -/
theorem stackel_hh1HamiltonianC {αTilde βTilde s u v pu pv : ℂ} (hs : s ^ 2 = 1)
    (huv : u - v ≠ 0) :
    hh1HamiltonianC αTilde βTilde ((u + v + 2 * αTilde - 8 * βTilde) / 8)
      (s * (Complex.I / 4) * Complex.sqrt (u * v)) (8 * (pu * u - pv * v) / (u - v))
      (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) =
      32 / (u - v) * (pu ^ 2 * u - pv ^ 2 * v) +
        (stackelAuxFC αTilde βTilde u - stackelAuxFC αTilde βTilde v) / (u - v) := by
  rcases stackel_complex_sq_identities (pu := pu) (pv := pv) hs with ⟨hy2, hpy2, _⟩
  dsimp only [hh1HamiltonianC, stackelAuxFC]
  rw [hy2, hpy2]
  field_simp
  ring

/-- Stäckel representation of the complexified second Hamiltonian `ℋ₂(u, v, p_u, p_v)`
(Eq. (47)). -/
theorem stackel_hh2HamiltonianC {αTilde βTilde s u v pu pv : ℂ} (hs : s ^ 2 = 1)
    (huv : u - v ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) :
    hh2HamiltonianC αTilde βTilde ((u + v + 2 * αTilde - 8 * βTilde) / 8)
      (s * (Complex.I / 4) * Complex.sqrt (u * v)) (8 * (pu * u - pv * v) / (u - v))
      (s * 8 * Complex.I * ((pu - pv) / (u - v)) * Complex.sqrt (u * v)) =
      32 * u * v / (u - v) * (pu ^ 2 - pv ^ 2) +
        (u * v / (u - v)) *
          (stackelAuxFC αTilde βTilde u / u - stackelAuxFC αTilde βTilde v / v) := by
  rcases stackel_complex_sq_identities (pu := pu) (pv := pv) hs with ⟨hy2, hpy2, hypy⟩
  have hy4 : (s * (Complex.I / 4) * Complex.sqrt (u * v)) ^ 4 = (-(u * v) / 16) ^ 2 := by
    calc
      (s * (Complex.I / 4) * Complex.sqrt (u * v)) ^ 4 =
          ((s * (Complex.I / 4) * Complex.sqrt (u * v)) ^ 2) ^ 2 := by ring
      _ = (-(u * v) / 16) ^ 2 := by rw [hy2]
  dsimp only [hh2HamiltonianC, stackelAuxFC]
  rw [hy2, hy4, hpy2, hypy]
  field_simp
  ring

/-- Stäckel matrix `S(u, v)` separating `(ℋ₁, ℋ₂)` (Eq. (49)). -/
def stackelMatrix (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 =>
    match i, j with
    | 0, 0 => u
    | 0, 1 => -1
    | 1, 0 => v
    | 1, 1 => -1

/-- Separated Stäckel spectral function `Φ(λ, μ) := 32 λ μ² + F(λ)` (Eq. (50)). -/
def stackelPhi (αTilde βTilde lam mu : ℝ) : ℝ :=
  32 * lam * mu ^ 2 + stackelAuxF αTilde βTilde lam

/-- Separated quartic polynomial `P₄(λ)` defining `8192 λ p_λ² = P₄(λ)`. -/
def stackelQuarticP4 (αTilde βTilde E₁ E₂ lam : ℝ) : ℝ :=
  lam ^ 4 + 4 * (αTilde - 6 * βTilde) * lam ^ 3 +
    4 * (αTilde - 12 * βTilde) * (αTilde - 4 * βTilde) * lam ^ 2 +
    32 * (8 * E₁ - (αTilde - 4 * βTilde) ^ 2 * βTilde) * lam - 256 * E₂

/-- Stäckel matrix relation `S(u, v) (E₁, E₂)ᵀ = (Φ(u, p_u), Φ(v, p_v))ᵀ` (Eq. (49)). -/
theorem stackelMatrix_mulVec_energies {αTilde βTilde u v pu pv E₁ E₂ : ℝ} (huv : u - v ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (hE₁ : E₁ = 32 / (u - v) * (pu ^ 2 * u - pv ^ 2 * v) +
      (stackelAuxF αTilde βTilde u - stackelAuxF αTilde βTilde v) / (u - v))
    (hE₂ : E₂ = 32 * u * v / (u - v) * (pu ^ 2 - pv ^ 2) +
      (u * v / (u - v)) * (stackelAuxF αTilde βTilde u / u - stackelAuxF αTilde βTilde v / v)) :
    (stackelMatrix u v).mulVec ![E₁, E₂] =
      ![stackelPhi αTilde βTilde u pu, stackelPhi αTilde βTilde v pv] := by
  ext i
  fin_cases i <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, stackelMatrix, stackelPhi,
        stackelAuxF]
      rw [hE₁, hE₂]
      dsimp only [stackelAuxF]
      field_simp
      ring

/-- Separated curve identity `8192 λ p_λ² = P₄(λ)`. -/
theorem stackel_separated_quartic {αTilde βTilde E₁ E₂ lam p_lam : ℝ}
    (hPhi : stackelPhi αTilde βTilde lam p_lam = lam * E₁ - E₂) :
    8192 * lam * p_lam ^ 2 = stackelQuarticP4 αTilde βTilde E₁ E₂ lam := by
  dsimp only [stackelPhi, stackelAuxF] at hPhi
  dsimp only [stackelQuarticP4]
  linear_combination 256 * hPhi

/-- Squared Stäckel time decoupling `(du / dτ)² = u P₄(u) / 2` and `(dv / dτ)² = v P₄(v) / 2`
along `dτ / dt = 1 / (u - v)`. -/
theorem stackel_time_decoupling_sq {αTilde βTilde E₁ E₂ u v pu pv du_dt dv_dt : ℝ}
    (huv : u - v ≠ 0) (hdu : du_dt = 64 * u * pu / (u - v))
    (hdv : dv_dt = -64 * v * pv / (u - v))
    (hPu : 8192 * u * pu ^ 2 = stackelQuarticP4 αTilde βTilde E₁ E₂ u)
    (hPv : 8192 * v * pv ^ 2 = stackelQuarticP4 αTilde βTilde E₁ E₂ v) :
    ((u - v) * du_dt) ^ 2 = u * stackelQuarticP4 αTilde βTilde E₁ E₂ u / 2 ∧
      ((u - v) * dv_dt) ^ 2 = v * stackelQuarticP4 αTilde βTilde E₁ E₂ v / 2 := by
  constructor
  · have hmul : (u - v) * du_dt = 64 * u * pu := by rw [hdu]; field_simp
    rw [hmul]
    linear_combination (u / 2) * hPu
  · have hmul : (u - v) * dv_dt = -64 * v * pv := by rw [hdv]; field_simp
    rw [hmul]
    linear_combination (v / 2) * hPv

private lemma sqrt_half_mul_eq {x P p : ℝ} (hx : 0 ≤ x) (hp : 0 ≤ p)
    (hP : 8192 * x * p ^ 2 = P) :
    (1 / Real.sqrt 2) * Real.sqrt (x * P) = 64 * x * p := by
  have hprod : x * P = 2 * (64 * x * p) ^ 2 := by linear_combination -x * hP
  rw [hprod, Real.sqrt_mul zero_le_two, Real.sqrt_sq (by positivity)]
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  field_simp

/-- Signed Stäckel time decoupling `du / dτ = √(u P₄(u)) / √2` and `dv / dτ = -√(v P₄(v)) / √2`
on the positive branch. -/
theorem stackel_time_decoupling_signed {αTilde βTilde E₁ E₂ u v pu pv du_dt dv_dt : ℝ}
    (huv : u - v ≠ 0) (hu : 0 ≤ u) (hv : 0 ≤ v) (hpu : 0 ≤ pu) (hpv : 0 ≤ pv)
    (hdu : du_dt = 64 * u * pu / (u - v)) (hdv : dv_dt = -64 * v * pv / (u - v))
    (hPu : 8192 * u * pu ^ 2 = stackelQuarticP4 αTilde βTilde E₁ E₂ u)
    (hPv : 8192 * v * pv ^ 2 = stackelQuarticP4 αTilde βTilde E₁ E₂ v) :
    (u - v) * du_dt = (1 / Real.sqrt 2) * Real.sqrt (u * stackelQuarticP4 αTilde βTilde E₁ E₂ u) ∧
      (u - v) * dv_dt =
        -(1 / Real.sqrt 2) * Real.sqrt (v * stackelQuarticP4 αTilde βTilde E₁ E₂ v) := by
  refine ⟨?_, ?_⟩
  · rw [sqrt_half_mul_eq hu hpu hPu, hdu]
    field_simp
  · rw [neg_mul, sqrt_half_mul_eq hv hpv hPv, hdv]
    field_simp

/-! ### Degenerate Root Factorization and Incomplete Elliptic Integral Solution -/

/-- First energy `E₁` giving a double root at `u = a₃` in `P₄(u)` (Eq. (58)). -/
def degenerateE1 (αTilde βTilde a₃ : ℝ) : ℝ :=
  -(1 / 64) * (2 * αTilde + a₃ - 8 * βTilde) *
    (-2 * βTilde * (2 * αTilde + 5 * a₃) + a₃ * (αTilde + a₃) + 16 * βTilde ^ 2)

/-- Second energy `E₂` giving a double root at `u = a₃` in `P₄(u)` (Eq. (59)). -/
def degenerateE2 (αTilde βTilde a₃ : ℝ) : ℝ :=
  -(1 / 256) * a₃ ^ 2 * (2 * αTilde + a₃ - 8 * βTilde) * (2 * αTilde + 3 * a₃ - 24 * βTilde)

/-- Discriminant under the square root for the simple roots `a_±` (Eq. (60)). -/
def degenerateDiscriminant (αTilde βTilde a₃ : ℝ) : ℝ :=
  8 * βTilde * (2 * αTilde + 3 * a₃) - 2 * a₃ * (2 * αTilde + a₃) - 48 * βTilde ^ 2

/-- Upper simple root `a_+` of the degenerate quartic `P₄(u)` (Eq. (60)). -/
def degenerateRootPlus (αTilde βTilde a₃ : ℝ) : ℝ :=
  12 * βTilde - 2 * αTilde - a₃ + Real.sqrt (degenerateDiscriminant αTilde βTilde a₃)

/-- Lower simple root `a_-` of the degenerate quartic `P₄(u)` (Eq. (60)). -/
def degenerateRootMinus (αTilde βTilde a₃ : ℝ) : ℝ :=
  12 * βTilde - 2 * αTilde - a₃ - Real.sqrt (degenerateDiscriminant αTilde βTilde a₃)

/-- Exact quartic factorization `P₄(u) = (u - a_+)(u - a_-)(u - a₃)²` (Eq. (57)). -/
theorem stackelQuarticP4_degenerate_factorization {αTilde βTilde a₃ : ℝ}
    (hdisc : 0 ≤ degenerateDiscriminant αTilde βTilde a₃) (u : ℝ) :
    stackelQuarticP4 αTilde βTilde (degenerateE1 αTilde βTilde a₃)
      (degenerateE2 αTilde βTilde a₃) u =
      (u - degenerateRootPlus αTilde βTilde a₃) *
        (u - degenerateRootMinus αTilde βTilde a₃) * (u - a₃) ^ 2 := by
  have hsq : Real.sqrt (degenerateDiscriminant αTilde βTilde a₃) ^ 2 =
      degenerateDiscriminant αTilde βTilde a₃ := Real.sq_sqrt hdisc
  dsimp only [stackelQuarticP4, degenerateE1, degenerateE2, degenerateRootPlus,
    degenerateRootMinus]
  have hdiff :
      (u - (12 * βTilde - 2 * αTilde - a₃ + Real.sqrt (degenerateDiscriminant αTilde βTilde a₃))) *
        (u - (12 * βTilde - 2 * αTilde - a₃ -
          Real.sqrt (degenerateDiscriminant αTilde βTilde a₃))) =
      (u - (12 * βTilde - 2 * αTilde - a₃)) ^ 2 -
        Real.sqrt (degenerateDiscriminant αTilde βTilde a₃) ^ 2 := by ring
  rw [hdiff, hsq]
  dsimp only [degenerateDiscriminant]
  ring

/-- Legendre incomplete elliptic integral of the first kind `F(φ | m)` (Eq. (61)). -/
def ellipticF (φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, 1 / Real.sqrt (1 - m * Real.sin θ ^ 2)

/-- Legendre incomplete elliptic integral of the third kind `Π(n; φ | m)` (Eq. (61)). -/
def ellipticPi (n φ m : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..φ, 1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - m * Real.sin θ ^ 2))

/-- Closed-form Stäckel time antiderivative `τ(u)` in terms of `ellipticF` and `ellipticPi`. -/
def ellipticTau (aMinus aPlus a₃ u : ℝ) : ℝ :=
  (2 * Real.sqrt 2 / (a₃ * Real.sqrt aMinus)) *
    (ellipticF (Real.arcsin (Real.sqrt (aMinus / u))) (aPlus / aMinus) -
      ellipticPi (a₃ / aMinus) (Real.arcsin (Real.sqrt (aMinus / u))) (aPlus / aMinus))

private lemma continuous_one_sub_mul_sin_sq (c : ℝ) :
    Continuous (fun θ => 1 - c * Real.sin θ ^ 2) :=
  continuous_const.sub (continuous_const.mul (Real.continuous_sin.pow 2))

private lemma sin_sq_le_of_mem_uIcc_arcsin {aMinus s θ : ℝ} (haMinus : 0 < aMinus)
    (hs : aMinus < s)
    (hθ : θ ∈ Set.uIcc 0 (Real.arcsin (Real.sqrt (aMinus / s)))) :
    Real.sin θ ^ 2 ≤ aMinus / s := by
  have hs_pos : 0 < s := lt_trans haMinus hs
  have hdiv_nonneg : 0 ≤ aMinus / s := div_nonneg haMinus.le hs_pos.le
  have hsqrt_nonneg : 0 ≤ Real.sqrt (aMinus / s) := Real.sqrt_nonneg _
  have hsqrt_le_one : Real.sqrt (aMinus / s) ≤ 1 :=
    Real.sqrt_le_one.mpr ((div_lt_one hs_pos).mpr hs).le
  have harc_nonneg : 0 ≤ Real.arcsin (Real.sqrt (aMinus / s)) :=
    Real.arcsin_nonneg.mpr hsqrt_nonneg
  have harc_le_pi2 : Real.arcsin (Real.sqrt (aMinus / s)) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  rw [Set.uIcc_of_le harc_nonneg] at hθ
  have hsin_nonneg : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (le_trans hθ.2 (by linarith [Real.pi_pos]))
  have hsin_le : Real.sin θ ≤ Real.sqrt (aMinus / s) := by
    calc
      Real.sin θ ≤ Real.sin (Real.arcsin (Real.sqrt (aMinus / s))) :=
        Real.monotoneOn_sin
          ⟨by linarith [Real.pi_pos, hθ.1], le_trans hθ.2 harc_le_pi2⟩
          ⟨by linarith [Real.pi_pos, harc_nonneg], harc_le_pi2⟩ hθ.2
      _ = Real.sqrt (aMinus / s) :=
        Real.sin_arcsin (by linarith [hsqrt_nonneg]) hsqrt_le_one
  calc
    Real.sin θ ^ 2 ≤ Real.sqrt (aMinus / s) ^ 2 := by nlinarith
    _ = aMinus / s := Real.sq_sqrt hdiv_nonneg

private lemma one_sub_mul_sin_sq_pos {aMinus c s θ : ℝ} (haMinus : 0 < aMinus)
    (hs : aMinus < s) (hcs : c < s)
    (hθ : θ ∈ Set.uIcc 0 (Real.arcsin (Real.sqrt (aMinus / s)))) :
    0 < 1 - (c / aMinus) * Real.sin θ ^ 2 := by
  have hs_pos : 0 < s := lt_trans haMinus hs
  have hsin := sin_sq_le_of_mem_uIcc_arcsin haMinus hs hθ
  by_cases hc : 0 ≤ c
  · have hprod : (c / aMinus) * Real.sin θ ^ 2 ≤ (c / aMinus) * (aMinus / s) :=
      mul_le_mul_of_nonneg_left hsin (div_nonneg hc haMinus.le)
    have hcancel : (c / aMinus) * (aMinus / s) = c / s := by field_simp [haMinus.ne', hs_pos.ne']
    have hlt : c / s < 1 := (div_lt_one hs_pos).mpr hcs
    linarith
  · push Not at hc
    have hprod : (c / aMinus) * Real.sin θ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_neg_of_neg_of_pos hc haMinus).le (sq_nonneg _)
    linarith

private lemma hasDerivAt_arcsin_sqrt_div {aMinus s : ℝ} (haMinus : 0 < aMinus)
    (hs : aMinus < s) :
    HasDerivAt (fun u => Real.arcsin (Real.sqrt (aMinus / u)))
      (-Real.sqrt aMinus / (2 * s * Real.sqrt (s - aMinus))) s := by
  have hs_pos : 0 < s := lt_trans haMinus hs
  have hdiv_pos : 0 < aMinus / s := div_pos haMinus hs_pos
  have hsqrt_nonneg : 0 ≤ Real.sqrt (aMinus / s) := Real.sqrt_nonneg _
  have hsqrt_lt_one : Real.sqrt (aMinus / s) < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hdiv_pos.le ((div_lt_one hs_pos).mpr hs)
  have h1 : HasDerivAt (fun u => aMinus / u) (-aMinus / s ^ 2) s := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv hs_pos.ne').const_mul aMinus
  have h2 := Real.hasDerivAt_sqrt hdiv_pos.ne'
  have h3 := Real.hasDerivAt_arcsin (by linarith [hsqrt_nonneg]) hsqrt_lt_one.ne
  have hsqrt_one_sub : Real.sqrt (1 - Real.sqrt (aMinus / s) ^ 2) =
      Real.sqrt (s - aMinus) / Real.sqrt s := by
    rw [Real.sq_sqrt hdiv_pos.le]
    have hsub : 1 - aMinus / s = (s - aMinus) / s := by field_simp [hs_pos.ne']
    rw [hsub, Real.sqrt_div (sub_pos.mpr hs).le s]
  refine (h3.comp s (h2.comp s h1)).congr_deriv ?_
  rw [hsqrt_one_sub, Real.sqrt_div haMinus.le s]
  field_simp [Real.sqrt_ne_zero'.mpr haMinus, Real.sqrt_ne_zero'.mpr hs_pos,
    Real.sqrt_ne_zero'.mpr (sub_pos.mpr hs)]
  rw [Real.sq_sqrt haMinus.le, Real.sq_sqrt hs_pos.le]
  ring

private lemma hasDerivAt_ellipticPi_endpoint (n m φ : ℝ) (hn : 1 - n * Real.sin φ ^ 2 ≠ 0)
    (hm : 0 < 1 - m * Real.sin φ ^ 2)
    (hint : IntervalIntegrable
      (fun θ => 1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - m * Real.sin θ ^ 2)))
      MeasureTheory.volume 0 φ) :
    HasDerivAt (fun x => ellipticPi n x m)
      (1 / ((1 - n * Real.sin φ ^ 2) * Real.sqrt (1 - m * Real.sin φ ^ 2))) φ := by
  have hmeas : StronglyMeasurableAtFilter
      (fun θ => 1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - m * Real.sin θ ^ 2)))
      (nhds φ) := by
    have hcont_den : Continuous
        (fun θ => (1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - m * Real.sin θ ^ 2)) :=
      (continuous_one_sub_mul_sin_sq n).mul (continuous_one_sub_mul_sin_sq m).sqrt
    exact (continuous_const.measurable.div hcont_den.measurable).stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  have hcontAt : ContinuousAt
      (fun θ => 1 / ((1 - n * Real.sin θ ^ 2) * Real.sqrt (1 - m * Real.sin θ ^ 2))) φ :=
    ContinuousAt.div continuousAt_const
      ((continuous_one_sub_mul_sin_sq n).mul
        (continuous_one_sub_mul_sin_sq m).sqrt).continuousAt
      (mul_ne_zero hn (Real.sqrt_pos.mpr hm).ne')
  simpa [ellipticPi] using intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

private lemma hasDerivAt_ellipticTau {aMinus aPlus a₃ s : ℝ} (haMinus : 0 < aMinus)
    (haPlus : aMinus < aPlus) (hs : aPlus < s) (ha₃_ne : a₃ ≠ 0) (ha₃ : a₃ < s) :
    HasDerivAt (ellipticTau aMinus aPlus a₃)
      (Real.sqrt 2 * (1 / Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2))) s := by
  have hs_gt_aMinus : aMinus < s := lt_trans haPlus hs
  have hs_pos : 0 < s := lt_trans haMinus hs_gt_aMinus
  set φ := Real.arcsin (Real.sqrt (aMinus / s))
  have hm_pos : ∀ θ ∈ Set.uIcc 0 φ, 0 < 1 - (aPlus / aMinus) * Real.sin θ ^ 2 :=
    fun θ hθ => one_sub_mul_sin_sq_pos haMinus hs_gt_aMinus hs hθ
  have hn_pos : ∀ θ ∈ Set.uIcc 0 φ, 0 < 1 - (a₃ / aMinus) * Real.sin θ ^ 2 :=
    fun θ hθ => one_sub_mul_sin_sq_pos haMinus hs_gt_aMinus ha₃ hθ
  have hcontPi : ContinuousOn
      (fun θ => 1 / ((1 - (a₃ / aMinus) * Real.sin θ ^ 2) *
        Real.sqrt (1 - (aPlus / aMinus) * Real.sin θ ^ 2))) (Set.uIcc 0 φ) :=
    ContinuousOn.div continuousOn_const
      ((continuous_one_sub_mul_sin_sq (a₃ / aMinus)).mul
        (continuous_one_sub_mul_sin_sq (aPlus / aMinus)).sqrt).continuousOn
      fun θ hθ => mul_ne_zero (hn_pos θ hθ).ne' (Real.sqrt_pos.mpr (hm_pos θ hθ)).ne'
  have hcontF : ContinuousOn
      (fun θ => 1 / ((1 - (0 : ℝ) * Real.sin θ ^ 2) *
        Real.sqrt (1 - (aPlus / aMinus) * Real.sin θ ^ 2))) (Set.uIcc 0 φ) :=
    ContinuousOn.div continuousOn_const
      ((continuous_one_sub_mul_sin_sq 0).mul
        (continuous_one_sub_mul_sin_sq (aPlus / aMinus)).sqrt).continuousOn
      fun θ hθ => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hm_pos θ hθ)).ne'
  have hdF : HasDerivAt (fun x => ellipticF x (aPlus / aMinus))
      (1 / ((1 - (0 : ℝ) * Real.sin φ ^ 2) *
        Real.sqrt (1 - (aPlus / aMinus) * Real.sin φ ^ 2))) φ := by
    have hEq : (fun x => ellipticF x (aPlus / aMinus)) =
        (fun x => ellipticPi 0 x (aPlus / aMinus)) :=
      funext fun x => by simp [ellipticF, ellipticPi]
    rw [hEq]
    exact hasDerivAt_ellipticPi_endpoint 0 (aPlus / aMinus) φ (by norm_num)
      (hm_pos φ Set.right_mem_uIcc) hcontF.intervalIntegrable
  have hdPi := hasDerivAt_ellipticPi_endpoint (a₃ / aMinus) (aPlus / aMinus) φ
    (hn_pos φ Set.right_mem_uIcc).ne' (hm_pos φ Set.right_mem_uIcc) hcontPi.intervalIntegrable
  have hd_tau := (((hdF.sub hdPi).comp s
    (hasDerivAt_arcsin_sqrt_div haMinus hs_gt_aMinus)).const_mul
    (2 * Real.sqrt 2 / (a₃ * Real.sqrt aMinus)))
  have hsin_sq : Real.sin φ ^ 2 = aMinus / s := by
    have hsqrt_le_one : Real.sqrt (aMinus / s) ≤ 1 :=
      Real.sqrt_le_one.mpr ((div_lt_one hs_pos).mpr hs_gt_aMinus).le
    rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg (aMinus / s)]) hsqrt_le_one,
      Real.sq_sqrt (div_nonneg haMinus.le hs_pos.le)]
  have h1m : Real.sqrt (1 - (aPlus / aMinus) * Real.sin φ ^ 2) =
      Real.sqrt (s - aPlus) / Real.sqrt s := by
    rw [hsin_sq]
    have heq : 1 - (aPlus / aMinus) * (aMinus / s) = (s - aPlus) / s := by
      field_simp [haMinus.ne', hs_pos.ne']
    rw [heq, Real.sqrt_div (sub_pos.mpr hs).le s]
  have h1n : 1 - (a₃ / aMinus) * Real.sin φ ^ 2 = (s - a₃) / s := by
    rw [hsin_sq]; field_simp [haMinus.ne', hs_pos.ne']
  have hsqrt_prod : Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2) =
      Real.sqrt s * Real.sqrt (s - aPlus) * Real.sqrt (s - aMinus) * (s - a₃) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq (sub_pos.mpr ha₃).le]
  refine hd_tau.congr_deriv ?_
  rw [h1m, h1n, hsqrt_prod, hsin_sq]
  field_simp [ha₃_ne, Real.sqrt_ne_zero'.mpr haMinus, Real.sqrt_ne_zero'.mpr hs_pos,
    Real.sqrt_ne_zero'.mpr (sub_pos.mpr hs), Real.sqrt_ne_zero'.mpr (sub_pos.mpr hs_gt_aMinus),
    (sub_pos.mpr ha₃).ne']
  rw [Real.sq_sqrt hs_pos.le]
  field_simp [hs_pos.ne']
  ring

/-- Fundamental Theorem of Calculus evaluation of the degenerate Stäckel quadrature
`τ(u) - τ(u₀) = √2 ∫_{u₀}^u ds / √(s (s - a_+) (s - a_-) (s - a₃)²)`. -/
theorem ellipticTau_sub_eq_integral {aMinus aPlus a₃ u₀ u : ℝ} (haMinus : 0 < aMinus)
    (haPlus : aMinus < aPlus) (hu₀ : aPlus < u₀) (hu : u₀ ≤ u) (ha₃_ne : a₃ ≠ 0)
    (ha₃ : a₃ < u₀) :
    ellipticTau aMinus aPlus a₃ u - ellipticTau aMinus aPlus a₃ u₀ =
      Real.sqrt 2 *
        ∫ s in u₀..u, 1 / Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2) := by
  have hderiv : ∀ s ∈ Set.uIcc u₀ u,
      HasDerivAt (ellipticTau aMinus aPlus a₃)
        (Real.sqrt 2 * (1 / Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2))) s := by
    intro s hs; rw [Set.uIcc_of_le hu] at hs
    exact hasDerivAt_ellipticTau haMinus haPlus (lt_of_lt_of_le hu₀ hs.1) ha₃_ne
      (lt_of_lt_of_le ha₃ hs.1)
  have hint : IntervalIntegrable
      (fun s => Real.sqrt 2 * (1 / Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2)))
      MeasureTheory.volume u₀ u := by
    refine ContinuousOn.intervalIntegrable (continuousOn_const.mul (ContinuousOn.div
      continuousOn_const ?_ ?_))
    · exact (((continuous_id.mul (continuous_id.sub continuous_const)).mul
        (continuous_id.sub continuous_const)).mul
        ((continuous_id.sub continuous_const).pow 2)).sqrt.continuousOn
    · intro s hs; rw [Set.uIcc_of_le hu] at hs
      have hs_p : 0 < s - aPlus := sub_pos.mpr (lt_of_lt_of_le hu₀ hs.1)
      have hs_m : 0 < s - aMinus := sub_pos.mpr (lt_trans haPlus (lt_of_lt_of_le hu₀ hs.1))
      have hs_0 : 0 < s := lt_trans haMinus (lt_trans haPlus (lt_of_lt_of_le hu₀ hs.1))
      have hs_3 : s - a₃ ≠ 0 := (sub_pos.mpr (lt_of_lt_of_le ha₃ hs.1)).ne'
      exact (Real.sqrt_pos.mpr (mul_pos (mul_pos (mul_pos hs_0 hs_p) hs_m)
        (sq_pos_of_ne_zero hs_3))).ne'
  rw [← intervalIntegral.integral_const_mul]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Corollary of `ellipticTau_sub_eq_integral` for negative degenerate root `a₃ < 0`. -/
theorem ellipticTau_sub_eq_integral_of_neg_a3 {aMinus aPlus a₃ u₀ u : ℝ} (haMinus : 0 < aMinus)
    (haPlus : aMinus < aPlus) (hu₀ : aPlus < u₀) (hu : u₀ ≤ u) (ha₃ : a₃ < 0) :
    ellipticTau aMinus aPlus a₃ u - ellipticTau aMinus aPlus a₃ u₀ =
      Real.sqrt 2 *
        ∫ s in u₀..u, 1 / Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2) :=
  ellipticTau_sub_eq_integral haMinus haPlus hu₀ hu ha₃.ne
    (lt_trans ha₃ (lt_trans haMinus (lt_trans haPlus hu₀)))

/-- Stäckel time quadrature for the `v` variable (`\label{ellipticFP}`, line 726):
`-(τ(v) - τ(v₀)) = -√2 ∫_{v₀}^v ds / √(s (s - a_+) (s - a_-) (s - a₃)²)`. -/
theorem neg_ellipticTau_sub_eq_integral {aMinus aPlus a₃ v₀ v : ℝ} (haMinus : 0 < aMinus)
    (haPlus : aMinus < aPlus) (hv₀ : aPlus < v₀) (hv : v₀ ≤ v) (ha₃_ne : a₃ ≠ 0)
    (ha₃ : a₃ < v₀) :
    -(ellipticTau aMinus aPlus a₃ v - ellipticTau aMinus aPlus a₃ v₀) =
      -Real.sqrt 2 *
        ∫ s in v₀..v, 1 / Real.sqrt (s * (s - aPlus) * (s - aMinus) * (s - a₃) ^ 2) := by
  rw [ellipticTau_sub_eq_integral haMinus haPlus hv₀ hv ha₃_ne ha₃, neg_mul]

/-- Conversion from Stäckel time `τ` to ordinary time `t` via `dt / dτ = u(τ) - v(τ)`, giving
`t(τ) - t(τ₀) = ∫_{τ₀}^τ [u(s) - v(s)] ds` (Section 4.3, Eq. (63), lines 728–730). -/
theorem stackel_time_integral {τ₀ τ : ℝ} {u v t : ℝ → ℝ}
    (hderiv : ∀ s ∈ Set.uIcc τ₀ τ, HasDerivAt t (u s - v s) s)
    (hint : IntervalIntegrable (fun s => u s - v s) MeasureTheory.volume τ₀ τ) :
    t τ - t τ₀ = ∫ s in τ₀..τ, (u s - v s) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- Reconstruction `x(t) = (u(τ(t)) + v(τ(t)) + 2 α̃ - 8 β̃) / 8` from separated trajectories
`u(τ), v(τ)` and time reparametrisation `τ(t)` (Eq. (64)). -/
def stackelReconstructX (αTilde βTilde : ℝ) (u v τ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (u (τ t) + v (τ t) + 2 * αTilde - 8 * βTilde) / 8

/-- When `u(s) = stackelU αTilde βTilde (x s) (y s)` and
`v(s) = stackelV αTilde βTilde (x s) (y s)`, `stackelReconstructX` recovers `x(τ(t))`
(Eq. (64)). -/
theorem stackelReconstructX_eq_x {αTilde βTilde : ℝ} {x y u v τ : ℝ → ℝ}
    (hu : ∀ s, u s = stackelU αTilde βTilde (x s) (y s))
    (hv : ∀ s, v s = stackelV αTilde βTilde (x s) (y s)) (t : ℝ) :
    stackelReconstructX αTilde βTilde u v τ t = x (τ t) := by
  dsimp only [stackelReconstructX]
  rw [hu, hv, ← stackel_coord_x_eq]

/-- Non-vacuity instantiation at the Figure 3 parameters `(α̃, β̃, a₃) = (41/10, 47/20, 83/5)`:
the roots satisfy `0 < a_- < a_+ < a₃` and `P₄(u) > 0` on `(a_+, a₃)`. -/
theorem figure3_degenerate_params_nonvacuous :
    0 < degenerateRootMinus (41 / 10) (47 / 20) (83 / 5) ∧
      degenerateRootMinus (41 / 10) (47 / 20) (83 / 5) <
        degenerateRootPlus (41 / 10) (47 / 20) (83 / 5) ∧
      degenerateRootPlus (41 / 10) (47 / 20) (83 / 5) < (83 / 5 : ℝ) ∧
      ∀ u : ℝ, degenerateRootPlus (41 / 10) (47 / 20) (83 / 5) < u → u < (83 / 5 : ℝ) →
        0 < stackelQuarticP4 (41 / 10) (47 / 20)
          (degenerateE1 (41 / 10) (47 / 20) (83 / 5))
          (degenerateE2 (41 / 10) (47 / 20) (83 / 5)) u := by
  have hdisc_val : degenerateDiscriminant (41 / 10) (47 / 20) (83 / 5) = (7 / 5 : ℝ) ^ 2 := by
    dsimp only [degenerateDiscriminant]; norm_num
  have hdisc_nonneg : 0 ≤ degenerateDiscriminant (41 / 10) (47 / 20) (83 / 5) := by
    rw [hdisc_val]; positivity
  have hsqrt : Real.sqrt (degenerateDiscriminant (41 / 10) (47 / 20) (83 / 5)) = 7 / 5 := by
    rw [hdisc_val, Real.sqrt_sq (by norm_num)]
  have haMinus : degenerateRootMinus (41 / 10) (47 / 20) (83 / 5) = 2 := by
    dsimp only [degenerateRootMinus]; rw [hsqrt]; norm_num
  have haPlus : degenerateRootPlus (41 / 10) (47 / 20) (83 / 5) = 24 / 5 := by
    dsimp only [degenerateRootPlus]; rw [hsqrt]; norm_num
  refine ⟨by linarith, by linarith, by linarith, fun u hu_gt hu_lt => ?_⟩
  rw [stackelQuarticP4_degenerate_factorization hdisc_nonneg u]
  have h1 : 0 < u - degenerateRootPlus (41 / 10) (47 / 20) (83 / 5) := sub_pos.mpr hu_gt
  have h2 : 0 < u - degenerateRootMinus (41 / 10) (47 / 20) (83 / 5) := by linarith
  have h3 : 0 < (u - (83 / 5 : ℝ)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hu_lt.ne)
  exact mul_pos (mul_pos h1 h2) h3

end Papers.arxiv_2602_12858
end
