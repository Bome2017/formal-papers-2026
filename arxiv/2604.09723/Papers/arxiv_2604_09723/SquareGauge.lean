module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09723.HypergeometricSeries
public import Papers.arxiv_2604_09723.MatrixField
public import Papers.arxiv_2604_09723.SummationLift

/-!
# General Square-Gauge, Pure Clausen Functoriality, and the Chaundy–Vidūnas ODE

This module formalizes Sections 4.3, 4.4, and 4.5 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`):

1. **General square-gauge for Gauss CMFs**: `squareGaugeMatrix`, `det_squareGaugeMatrix`,
   `squareGaugeGL`, `sym2Row_mul_squareGaugeMatrix`, `general_square_gauge_cocycle`, and
   `general_square_gauge_unique`.
2. **Differential component $M_\theta$ and Chaundy–Vidūnas ODE**:
   `sym2DiffMatrix`, `squareDiffCompanionMatrix`, `square_diff_gauge_formula`,
   `chaundyVidunasPoly`, `chaundy_vidunas_euler_op`, `gauss_square_coeff_recurrence`, the
   $\pi$-specialization, and
   `first_pi_formula_from_ambient_gauss_cmf`.
3. **Pure Clausen functoriality**:
   `clausen_hypergeometric_identity`, `clausenGaussParamShiftU`, `clausenGaussParamShiftV`,
   `clausen3F2ParamShiftU`, `clausen3F2ParamShiftV`, and `pure_clausen_functoriality`.

## Main declarations

- `squareGaugeMatrix`, `det_squareGaugeMatrix`, `squareGaugeGL`, `sym2Row_mul_squareGaugeMatrix`,
  `general_square_gauge_cocycle`, `general_square_gauge_unique`.
- `sym2DiffMatrix`, `squareDiffCompanionMatrix`, `square_diff_gauge_formula`,
  `chaundyVidunasPoly`, `chaundy_vidunas_euler_op`, `gauss_square_coeff_recurrence`.
- `pi_gauss_square_coeff_recurrence`, `pi_gauss_square_scaled_eq_a036917`,
  `first_pi_formula_from_ambient_gauss_cmf`.
- `clausen_hypergeometric_identity`, `pure_clausen_functoriality`.

## Source correspondence

- `\label{prop:general-square-gauge}`:
  `squareGaugeMatrix`, `det_squareGaugeMatrix`, `sym2Row_mul_squareGaugeMatrix`,
  `general_square_gauge_cocycle`, `general_square_gauge_unique`.
- `\label{cor:clausen-functoriality}`: `clausen_hypergeometric_identity`,
  `pure_clausen_functoriality`.
- `\label{thm:theta-bridge}`:
  `sym2DiffMatrix`, `squareDiffCompanionMatrix`, `square_diff_gauge_formula`,
  `chaundyVidunasPoly`, `chaundy_vidunas_euler_op`, `gauss_square_coeff_recurrence`,
  `pi_square_euler_ode_left`, `pi_square_euler_ode_right`, `pi_gauss_square_coeff_recurrence`,
  `pi_gauss_square_scaled_eq_a036917`.
- `\label{cor:first-pi-chain}`: `first_pi_formula_from_ambient_gauss_cmf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. General square-gauge for Gauss CMFs -/

section SquareGaugeMatrix
variable {F : Type*} [Field F]

/-- Rational basis-change matrix $\Phi(a, b, c; z)$ relating
$B_{\mathrm{sym}} = (f^2, f\theta f, (\theta f)^2)$ to $B_g = (g, \theta g, \theta^2 g)$ for
$g = f^2$. -/
def squareGaugeMatrix (a b c z : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![1, 0, 2 * a * b * z / (1 - z)],
    ![0, 2, 2 * ((a + b) * z - c + 1) / (1 - z)],
    ![0, 0, 2]]

/-- Definitional expansion of `squareGaugeMatrix`. -/
theorem squareGaugeMatrix_def (a b c z : F) :
    squareGaugeMatrix a b c z = Matrix.of ![![1, 0, 2 * a * b * z / (1 - z)],
      ![0, 2, 2 * ((a + b) * z - c + 1) / (1 - z)],
      ![0, 0, 2]] := rfl

@[simp, grind =] theorem squareGaugeMatrix_zero_zero (a b c z : F) :
    squareGaugeMatrix a b c z 0 0 = 1 := rfl
@[simp, grind =] theorem squareGaugeMatrix_zero_one (a b c z : F) :
    squareGaugeMatrix a b c z 0 1 = 0 := rfl
@[simp, grind =] theorem squareGaugeMatrix_zero_two (a b c z : F) :
    squareGaugeMatrix a b c z 0 2 = 2 * a * b * z / (1 - z) := rfl
@[simp, grind =] theorem squareGaugeMatrix_one_zero (a b c z : F) :
    squareGaugeMatrix a b c z 1 0 = 0 := rfl
@[simp, grind =] theorem squareGaugeMatrix_one_one (a b c z : F) :
    squareGaugeMatrix a b c z 1 1 = 2 := rfl
@[simp, grind =] theorem squareGaugeMatrix_one_two (a b c z : F) :
    squareGaugeMatrix a b c z 1 2 = 2 * ((a + b) * z - c + 1) / (1 - z) := rfl
@[simp, grind =] theorem squareGaugeMatrix_two_zero (a b c z : F) :
    squareGaugeMatrix a b c z 2 0 = 0 := rfl
@[simp, grind =] theorem squareGaugeMatrix_two_one (a b c z : F) :
    squareGaugeMatrix a b c z 2 1 = 0 := rfl
@[simp, grind =] theorem squareGaugeMatrix_two_two (a b c z : F) :
    squareGaugeMatrix a b c z 2 2 = 2 := rfl

/-- Determinant identity $\det \Phi(a, b, c; z) = 4$. -/
@[simp, grind =] theorem det_squareGaugeMatrix (a b c z : F) :
    (squareGaugeMatrix a b c z).det = 4 := by
  rw [Matrix.det_fin_three]
  simp only [squareGaugeMatrix_zero_zero, squareGaugeMatrix_zero_one, squareGaugeMatrix_zero_two,
    squareGaugeMatrix_one_zero, squareGaugeMatrix_one_one, squareGaugeMatrix_one_two,
    squareGaugeMatrix_two_zero, squareGaugeMatrix_two_one, squareGaugeMatrix_two_two]
  ring

/-- `squareGaugeMatrix a b c z` as an element of $\mathrm{GL}_3(F)$ over any characteristic-zero
field $F$. -/
def squareGaugeGL [CharZero F] (a b c z : F) : Matrix.GeneralLinearGroup (Fin 3) F :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (squareGaugeMatrix a b c z) (by
    rw [det_squareGaugeMatrix]; norm_num)

@[simp, grind =] theorem val_squareGaugeGL [CharZero F] (a b c z : F) :
    ((squareGaugeGL a b c z : Matrix.GeneralLinearGroup (Fin 3) F) : Matrix (Fin 3) (Fin 3) F) =
      squareGaugeMatrix a b c z := rfl

/-- **Proposition 4.4(a)**: whenever
$(f, \theta f, \theta^2 f)$ solves $(1 - z)\theta^2 f = a b z f + ((a + b)z - c + 1)\theta f$
($1 - z \ne 0$) and $g = f^2$, $\theta g = 2 f \theta f$,
$\theta^2 g = 2(\theta f)^2 + 2 f \theta^2 f$, the row basis
$B_{\mathrm{sym}} = (f^2, f \theta f, (\theta f)^2)$ transforms via
$B_{\mathrm{sym}} \, \Phi(a, b, c; z) = (g, \theta g, \theta^2 g)$. -/
theorem sym2Row_mul_squareGaugeMatrix (a b c z f df d2f : F) (hz : 1 - z ≠ 0)
    (hgauss : (1 - z) * d2f = a * b * z * f + ((a + b) * z - c + 1) * df) :
    sym2Row (Matrix.of fun _ : Unit ↦ ![f, df]) * squareGaugeMatrix a b c z =
      Matrix.of fun _ : Unit ↦ ![f ^ 2, 2 * f * df, 2 * df ^ 2 + 2 * f * d2f] := by
  have hd2f : d2f = (a * b * z * f + ((a + b) * z - c + 1) * df) / (1 - z) :=
    eq_div_of_mul_eq hz (by linear_combination hgauss)
  ext ⟨⟩ j
  fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_three]
  · simp [Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_three, squareGaugeMatrix, hd2f]
    field_simp [hz]
    ring

/-- **Proposition 4.4(b), cocycle transport**:
if $M^{(f)}$ is a rank-$2$ CMF and $\Phi \in \mathrm{GL}_3(K(\mathbf{x}))$, then the
gauge-transformed symmetric square $M^{(g)} := \mathrm{Sym}^2(M^{(f)}).\mathrm{gauge}(\Phi)$
satisfies
$M_u^{(g)} = \Phi^{-1} \, \mathrm{Sym}^2(M_u^{(f)}) \, \sigma_u(\Phi)$ for all $u \in \mathbb{Z}^d$.
-/
theorem general_square_gauge_cocycle {d : ℕ} {K : Type*} [Field K]
    (Mf : ConservativeMatrixField d 2 K)
    (Φ : Matrix.GeneralLinearGroup (Fin 3) (FractionRing (MvPolynomial (Fin d) K)))
    (u : Fin d → ℤ) :
    (Mf.sym2.gauge Φ).matrix u = Φ⁻¹ * sym2GL (Mf.matrix u) * glMvRatShift u Φ := rfl

/-- **Proposition 4.4(b), basis cancellation uniqueness**:
in a commutative algebra extension $\iota : F \to E$, if $B_f \, \iota(M_u^{(f)}) = \sigma_E(B_f)$,
$B_g = B_{\mathrm{sym}} \iota(\Phi)$, $B_g \, \iota(M_u^{(g)}) = \sigma_E(B_g)$ with
$\sigma_E \circ \iota = \iota \circ \sigma_F$, and $B_{\mathrm{sym}}$ is $F$-linearly independent
(a basis of the rank-$3$ D-finite module over $F$), then
$M_u^{(g)} = \Phi^{-1} \, \mathrm{Sym}^2(M_u^{(f)}) \, \sigma_F(\Phi)$. -/
theorem general_square_gauge_unique {E : Type*} [CommRing E]
    (ι : F →+* E) (σF : F ≃+* F) (σE : E →+* E)
    (hσ : ∀ r : F, σE (ι r) = ι (σF r))
    (Bf : Matrix Unit (Fin 2) E)
    (Mf : Matrix.GeneralLinearGroup (Fin 2) F)
    (Mg Φ : Matrix.GeneralLinearGroup (Fin 3) F)
    (hBf : Bf * (Mf : Matrix (Fin 2) (Fin 2) F).map ι = Bf.map σE)
    (hMg : (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) F).map ι) *
        (Mg : Matrix (Fin 3) (Fin 3) F).map ι =
      (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) F).map ι).map σE)
    (hbasis : ∀ C₁ C₂ : Matrix (Fin 3) (Fin 3) F,
      sym2Row Bf * C₁.map ι = sym2Row Bf * C₂.map ι → C₁ = C₂) :
    Mg = Φ⁻¹ * sym2GL Mf * Matrix.GeneralLinearGroup.map σF.toRingHom Φ := by
  have hsym : sym2Row Bf * (sym2GL Mf : Matrix (Fin 3) (Fin 3) F).map ι = (sym2Row Bf).map σE := by
    rw [val_sym2GL, sym2Matrix_map, sym2Row_mul_sym2Matrix, hBf, sym2Row_map]
  have hΦ_shift : ((Φ : Matrix (Fin 3) (Fin 3) F).map ι).map σE =
      ((Matrix.GeneralLinearGroup.map σF.toRingHom Φ : Matrix.GeneralLinearGroup (Fin 3) F) :
        Matrix (Fin 3) (Fin 3) F).map ι := by
    ext i j
    exact hσ (Φ i j)
  have hcancel : (Φ : Matrix (Fin 3) (Fin 3) F) * (Mg : Matrix (Fin 3) (Fin 3) F) =
      (sym2GL Mf : Matrix (Fin 3) (Fin 3) F) *
        ((Matrix.GeneralLinearGroup.map σF.toRingHom Φ : Matrix.GeneralLinearGroup (Fin 3) F) :
          Matrix (Fin 3) (Fin 3) F) := by
    apply hbasis
    rw [Matrix.map_mul, ← Matrix.mul_assoc, hMg, Matrix.map_mul, hΦ_shift, ← hsym,
      Matrix.mul_assoc, ← Matrix.map_mul]
  have hunit : Φ * Mg = sym2GL Mf * Matrix.GeneralLinearGroup.map σF.toRingHom Φ :=
    Units.ext hcancel
  rw [eq_inv_mul_of_mul_eq hunit, ← mul_assoc]

end SquareGaugeMatrix

/-! ### 2. Differential component `M_θ` and Chaundy–Vidūnas ODE -/

section ThetaBridge
variable {F : Type*} [Field F]

/-- Differential component matrix $M_{\theta,\mathrm{sym}}(a, b, c; z)$ describing the action of
$\theta = z \frac{\mathrm{d}}{\mathrm{d}z}$ on the symmetric-square basis
$B_{\mathrm{sym}} = (f^2, f\theta f, (\theta f)^2)$. -/
def sym2DiffMatrix (a b c z : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![0, a * b * z / (1 - z), 0],
    ![2, ((a + b) * z - c + 1) / (1 - z), 2 * a * b * z / (1 - z)],
    ![0, 1, 2 * ((a + b) * z - c + 1) / (1 - z)]]

/-- Companion differential matrix $M_\theta^{(g)}(a, b, c; z)$
describing the action of $\theta$ on $B_g = (g, \theta g, \theta^2 g)$ for $g = f^2$. -/
def squareDiffCompanionMatrix (a b c z : F) : Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![0, 0, 2 * a * b * z * (2 * c - 1 - 2 * (a + b) * z) / (1 - z) ^ 2],
    ![1, 0, (-2 * (a ^ 2 + 4 * a * b + b ^ 2) * z ^ 2 +
      (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1) * z -
      2 * (c - 1) ^ 2) / (1 - z) ^ 2],
    ![0, 1, 3 * ((a + b) * z - c + 1) / (1 - z)]]

/-- **Theorem 4.6(a)**: if $(f, \theta f, \theta^2 f)$ solves
$(1 - z)\theta^2 f = a b z f + ((a + b)z - c + 1)\theta f$ with $1 - z \ne 0$, then
$\theta(B_{\mathrm{sym}}) = B_{\mathrm{sym}} \, M_{\theta,\mathrm{sym}}(a, b, c; z)$. -/
theorem sym2Row_diff_eq_mul_sym2DiffMatrix (a b c z f df d2f : F) (hz : 1 - z ≠ 0)
    (hgauss : (1 - z) * d2f = a * b * z * f + ((a + b) * z - c + 1) * df) :
    Matrix.of (fun _ : Unit ↦ ![2 * f * df, df ^ 2 + f * d2f, 2 * df * d2f]) =
      sym2Row (Matrix.of fun _ : Unit ↦ ![f, df]) * sym2DiffMatrix a b c z := by
  have hd2f : d2f = (a * b * z * f + ((a + b) * z - c + 1) * df) / (1 - z) :=
    eq_div_of_mul_eq hz (by linear_combination hgauss)
  ext ⟨⟩ j
  fin_cases j
  · simp [sym2DiffMatrix, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [sym2DiffMatrix, Matrix.mul_apply, Fin.sum_univ_three, hd2f]
    field_simp [hz]
    ring
  · simp [sym2DiffMatrix, Matrix.mul_apply, Fin.sum_univ_three, hd2f]
    field_simp [hz]

/-- **Theorem 4.6(b), differential gauge identity**:
for parameters $a, b, c$ constant under $\theta$ and $\theta(z) = z$ ($1 - z \ne 0$),
$\Phi \, M_\theta^{(g)} = M_{\theta,\mathrm{sym}} \, \Phi + \theta(\Phi)$. -/
theorem square_diff_gauge_formula (a b c z : F) (hz : 1 - z ≠ 0) :
    let dΦ : Matrix (Fin 3) (Fin 3) F :=
      Matrix.of ![![0, 0, 2 * a * b * z / (1 - z) ^ 2],
        ![0, 0, 2 * (a + b - c + 1) * z / (1 - z) ^ 2],
        ![0, 0, 0]]
    squareGaugeMatrix a b c z * squareDiffCompanionMatrix a b c z =
      sym2DiffMatrix a b c z * squareGaugeMatrix a b c z + dΦ := by
  intro dΦ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, squareGaugeMatrix, squareDiffCompanionMatrix,
      sym2DiffMatrix, dΦ] <;>
    field_simp [hz] <;>
    ring

/-- Cubic polynomial $Q_{a, b, c}(T)$ appearing in the Chaundy–Vidūnas
third-order Euler differential operator $\mathcal{L}_{a,b,c}$. -/
def chaundyVidunasPoly {R : Type*} [CommRing R] (a b c : R) : R[X] :=
  C 4 * X ^ 3 + C (6 * (a + b + c - 1)) * X ^ 2 +
    C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) * X +
    C (4 * a * b * (2 * c - 1))

/-- **Theorem 4.6(b), Chaundy–Vidūnas third-order Euler ODE**:
over any characteristic-zero field $K$ with $c + n \ne 0$ for all $n \in \mathbb{N}$, the formal
square $g = {}_2F_1(a, b; c; X)^2 \in K\llbracket X\rrbracket$ is annihilated by
$\mathcal{L}_{a, b, c} = 2\theta(\theta + c - 1)(\theta + 2c - 2) - X Q_{a,b,c}(\theta) +
2 X^2 (\theta + a + b)(\theta + 2a)(\theta + 2b)$. -/
theorem chaundy_vidunas_euler_op {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hc : ∀ n : ℕ, c + (n : K) ≠ 0) :
    let g := (formalHypergeometric2F1 a b c) ^ 2
    let P₀ : K[X] := C 2 * X * (X + C (c - 1)) * (X + C (2 * c - 2))
    let P₂ : K[X] := C 2 * (X + C (a + b)) * (X + C (2 * a)) * (X + C (2 * b))
    evalPsTheta P₀ g - PowerSeries.X * evalPsTheta (chaundyVidunasPoly a b c) g +
      PowerSeries.X ^ 2 * evalPsTheta P₂ g = 0 := by
  intro g P₀ P₂
  set f := formalHypergeometric2F1 a b c
  have psTheta_C_mul : ∀ (r : K) (s : PowerSeries K),
      psTheta (PowerSeries.C r * s) = PowerSeries.C r * psTheta s := by
    intro r s; rw [psTheta_mul, psTheta_C, mul_zero, add_zero]
  have hode := formalHypergeometric2F1_gauss_ode a b c hc
  change (1 - PowerSeries.X) * psTheta (psTheta f) =
    PowerSeries.C (a * b) * PowerSeries.X * f +
      (PowerSeries.C (a + b) * PowerSeries.X - PowerSeries.C (c - 1)) * psTheta f at hode
  have hθg : psTheta g = 2 * f * psTheta f := psTheta_sq f
  have hθ2g : psTheta (psTheta g) = 2 * (psTheta f) ^ 2 + 2 * f * psTheta (psTheta f) := by
    have h2 : (2 : PowerSeries K) * f * psTheta f = PowerSeries.C 2 * (f * psTheta f) := by
      simp only [map_ofNat]; ring
    rw [hθg, h2, psTheta_C_mul, psTheta_mul, sq]
    simp only [map_ofNat]; ring
  have hθ3g : psTheta (psTheta (psTheta g)) =
      6 * psTheta f * psTheta (psTheta f) + 2 * f * psTheta (psTheta (psTheta f)) := by
    have h2 : (2 : PowerSeries K) * (psTheta f) ^ 2 + 2 * f * psTheta (psTheta f) =
        PowerSeries.C 2 * (psTheta f) ^ 2 + PowerSeries.C 2 * (f * psTheta (psTheta f)) := by
      simp only [map_ofNat]; ring
    rw [hθ2g, h2, map_add, psTheta_C_mul, psTheta_pow, psTheta_C_mul, psTheta_mul]
    simp only [map_ofNat]; ring
  -- Differentiate `(1 - X) * θ² f = a b X f + ((a + b) X - (c - 1)) * θ f` via `psTheta`
  have hode3 : (1 - PowerSeries.X) * psTheta (psTheta (psTheta f)) =
      PowerSeries.C (a * b) * PowerSeries.X * f +
        (PowerSeries.C (a * b + (a + b)) * PowerSeries.X) * psTheta f +
        (PowerSeries.C (a + b + 1) * PowerSeries.X - PowerSeries.C (c - 1)) *
          psTheta (psTheta f) := by
    have h1 := congrArg psTheta hode
    simp only [map_add, map_sub, psTheta_mul, psTheta_C, psTheta_X, psTheta_one] at h1
    calc (1 - PowerSeries.X) * psTheta (psTheta (psTheta f))
        = ((1 - PowerSeries.X) * psTheta (psTheta (psTheta f)) +
            psTheta (psTheta f) * (0 - PowerSeries.X)) +
            PowerSeries.X * psTheta (psTheta f) := by ring
      _ = PowerSeries.C (a * b) * PowerSeries.X * psTheta f +
            f * (PowerSeries.C (a * b) * PowerSeries.X + PowerSeries.X * 0) +
            (((PowerSeries.C a + PowerSeries.C b) * PowerSeries.X -
              (PowerSeries.C c - PowerSeries.C 1)) * psTheta (psTheta f) +
              psTheta f * ((PowerSeries.C a + PowerSeries.C b) * PowerSeries.X +
                PowerSeries.X * (0 + 0) - (0 - 0))) +
            PowerSeries.X * psTheta (psTheta f) := by rw [h1]
      _ = PowerSeries.C (a * b) * PowerSeries.X * f +
            (PowerSeries.C (a * b + (a + b)) * PowerSeries.X) * psTheta f +
            (PowerSeries.C (a + b + 1) * PowerSeries.X - PowerSeries.C (c - 1)) *
              psTheta (psTheta f) := by
          simp only [map_add, map_sub, map_one]; ring
  -- Now evaluate `P₀(θ)g - X Q(θ)g + X² P₂(θ)g` in terms of `f, θf, θ²f, θ³f`
  have hP₀ : evalPsTheta P₀ g =
      PowerSeries.C 2 * psTheta (psTheta (psTheta g)) +
        PowerSeries.C (6 * (c - 1)) * psTheta (psTheta g) +
        PowerSeries.C (4 * (c - 1) ^ 2) * psTheta g := by
    have hpoly : P₀ = C 2 * X ^ 3 + C (6 * (c - 1)) * X ^ 2 + C (4 * (c - 1) ^ 2) * X := by
      simp only [P₀, mul_add, add_mul, mul_assoc, map_sub, map_mul, map_pow, map_one, map_ofNat]
      ring
    rw [hpoly]
    simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow, evalPsTheta_X,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hQ : evalPsTheta (chaundyVidunasPoly a b c) g =
      PowerSeries.C 4 * psTheta (psTheta (psTheta g)) +
        PowerSeries.C (6 * (a + b + c - 1)) * psTheta (psTheta g) +
        PowerSeries.C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) *
          psTheta g +
        PowerSeries.C (4 * a * b * (2 * c - 1)) * g := by
    simp only [chaundyVidunasPoly, evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow,
      evalPsTheta_X, evalPsTheta_C, Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hP₂ : evalPsTheta P₂ g =
      PowerSeries.C 2 * psTheta (psTheta (psTheta g)) +
        PowerSeries.C (6 * (a + b)) * psTheta (psTheta g) +
        PowerSeries.C (4 * (a ^ 2 + 4 * a * b + b ^ 2)) * psTheta g +
        PowerSeries.C (8 * a * b * (a + b)) * g := by
    have hpoly : P₂ = C 2 * X ^ 3 + C (6 * (a + b)) * X ^ 2 +
        C (4 * (a ^ 2 + 4 * a * b + b ^ 2)) * X + C (8 * a * b * (a + b)) := by
      simp only [P₂, mul_add, add_mul, mul_assoc, map_add, map_mul, map_pow, map_ofNat]
      ring
    rw [hpoly]
    simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow, evalPsTheta_X, evalPsTheta_C,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [hP₀, hQ, hP₂, hθ3g, hθ2g, hθg]
  -- Collect `(1 - X) * θ²f` and `(1 - X) * θ³f` and substitute `hode` and `hode3`
  have hcomb :
      PowerSeries.C 2 *
          (6 * psTheta f * psTheta (psTheta f) + 2 * f * psTheta (psTheta (psTheta f))) +
        PowerSeries.C (6 * (c - 1)) * (2 * (psTheta f) ^ 2 + 2 * f * psTheta (psTheta f)) +
        PowerSeries.C (4 * (c - 1) ^ 2) * (2 * f * psTheta f) -
        PowerSeries.X *
          (PowerSeries.C 4 *
              (6 * psTheta f * psTheta (psTheta f) + 2 * f * psTheta (psTheta (psTheta f))) +
            PowerSeries.C (6 * (a + b + c - 1)) *
              (2 * (psTheta f) ^ 2 + 2 * f * psTheta (psTheta f)) +
            PowerSeries.C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) *
              (2 * f * psTheta f) +
            PowerSeries.C (4 * a * b * (2 * c - 1)) * g) +
        PowerSeries.X ^ 2 *
          (PowerSeries.C 2 *
              (6 * psTheta f * psTheta (psTheta f) + 2 * f * psTheta (psTheta (psTheta f))) +
            PowerSeries.C (6 * (a + b)) * (2 * (psTheta f) ^ 2 + 2 * f * psTheta (psTheta f)) +
            PowerSeries.C (4 * (a ^ 2 + 4 * a * b + b ^ 2)) * (2 * f * psTheta f) +
            PowerSeries.C (8 * a * b * (a + b)) * g) =
      PowerSeries.C 4 * (1 - PowerSeries.X) * f *
          ((1 - PowerSeries.X) * psTheta (psTheta (psTheta f))) +
        (PowerSeries.C 12 * (1 - PowerSeries.X) * psTheta f +
          (PowerSeries.C (12 * (c - 1)) - PowerSeries.C (12 * (a + b)) * PowerSeries.X) * f) *
            ((1 - PowerSeries.X) * psTheta (psTheta f)) +
        PowerSeries.C (12 * (c - 1)) * (1 - PowerSeries.X) * (psTheta f) ^ 2 -
        PowerSeries.C (12 * (a + b)) * PowerSeries.X * (1 - PowerSeries.X) * (psTheta f) ^ 2 +
        (PowerSeries.C (8 * (c - 1) ^ 2) * f * psTheta f -
          PowerSeries.X * PowerSeries.C (4 * (4 * a * b + 4 * a * c + 4 * b * c -
            3 * a - 3 * b - c + 1)) * f * psTheta f -
          PowerSeries.X * PowerSeries.C (4 * a * b * (2 * c - 1)) * g +
          PowerSeries.X ^ 2 * PowerSeries.C (8 * (a ^ 2 + 4 * a * b + b ^ 2)) *
            f * psTheta f +
          PowerSeries.X ^ 2 * PowerSeries.C (8 * a * b * (a + b)) * g) := by
    simp only [map_sub, map_add, map_mul, map_pow, map_ofNat]
    ring
  dsimp only [g, f] at hcomb hode3 ⊢
  have hode3' :
      PowerSeries.C 4 * (1 - PowerSeries.X) * formalHypergeometric2F1 a b c *
        ((1 - PowerSeries.X) * psTheta (psTheta (psTheta (formalHypergeometric2F1 a b c)))) =
      PowerSeries.C 4 * (1 - PowerSeries.X) * formalHypergeometric2F1 a b c *
        (PowerSeries.C (a * b) * PowerSeries.X * formalHypergeometric2F1 a b c +
          PowerSeries.C (a * b + (a + b)) * PowerSeries.X *
            psTheta (formalHypergeometric2F1 a b c)) +
      PowerSeries.C 4 * (PowerSeries.C (a + b + 1) * PowerSeries.X - PowerSeries.C (c - 1)) *
        formalHypergeometric2F1 a b c *
          ((1 - PowerSeries.X) * psTheta (psTheta (formalHypergeometric2F1 a b c))) := by
    rw [hode3]; ring
  rw [hcomb, hode3', hode]
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat] at hode3' hode ⊢
  ring

/-- **Theorem 4.6(c), general Gauss-square coefficient recurrence**:
for $g(X) = {}_2F_1(a, b; c; X)^2 = \sum_{n \ge 0} g_n X^n$ over a characteristic-zero field $K$
with $c + n \ne 0$, the coefficients satisfy
$2 n (n + c - 1) (n + 2c - 2) g_n - Q_{a,b,c}(n - 1) g_{n - 1} +
2 (n + a + b - 2) (n + 2a - 2) (n + 2b - 2) g_{n - 2} = 0$ for all $n \ge 2$. -/
theorem gauss_square_coeff_recurrence {K : Type*} [Field K] [CharZero K]
    (a b c : K) (hc : ∀ n : ℕ, c + (n : K) ≠ 0) (n : ℕ) (hn : 2 ≤ n) :
    let g_coeff := fun m ↦ PowerSeries.coeff m ((formalHypergeometric2F1 a b c) ^ 2)
    2 * (n : K) * ((n : K) + c - 1) * ((n : K) + 2 * c - 2) * g_coeff n -
      (chaundyVidunasPoly a b c).eval ((n : K) - 1) * g_coeff (n - 1) +
      2 * ((n : K) + a + b - 2) * ((n : K) + 2 * a - 2) * ((n : K) + 2 * b - 2) *
        g_coeff (n - 2) = 0 := by
  intro g_coeff
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hX2 : ∀ s : PowerSeries K,
      PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * s) = PowerSeries.coeff m s := by
    intro s; rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hode := chaundy_vidunas_euler_op a b c hc
  have hcoeff := congrArg (PowerSeries.coeff (m + 2)) hode
  simp only [map_sub, map_add, map_zero, coeff_evalPsTheta, PowerSeries.coeff_succ_X_mul, hX2,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcoeff
  simp only [g_coeff, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    Nat.cast_add, Nat.cast_ofNat, show (m : K) + 2 - 1 = (m : K) + 1 by ring]
  linear_combination hcoeff

/-- **Theorem 4.6(d), left Euler ODE for $(\tfrac{1}{2}, \tfrac{1}{2}, 1)$**:
$2\theta^3 g - X(2\theta + 1)(2\theta^2 + 2\theta + 1) g + 2 X^2 (\theta + 1)^3 g = 0$. -/
theorem pi_square_euler_ode_left :
    let g := (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2
    evalPsTheta (C 2 * X ^ 3) g -
      PowerSeries.X * evalPsTheta ((2 * X + 1) * (2 * X ^ 2 + 2 * X + 1)) g +
      PowerSeries.X ^ 2 * evalPsTheta (C 2 * (X + 1) ^ 3) g = 0 := by
  intro g
  have hc : ∀ n : ℕ, (1 : ℚ) + (n : ℚ) ≠ 0 := fun n ↦ by positivity
  have hode := chaundy_vidunas_euler_op (1 / 2 : ℚ) (1 / 2 : ℚ) 1 hc
  have hP₀ : C 2 * X * (X + C ((1 : ℚ) - 1)) * (X + C (2 * (1 : ℚ) - 2)) = C 2 * X ^ 3 := by
    apply Polynomial.funext; intro x; simp; ring
  have hQ : chaundyVidunasPoly (1 / 2 : ℚ) (1 / 2 : ℚ) 1 =
      (2 * X + 1) * (2 * X ^ 2 + 2 * X + 1) := by
    simp only [chaundyVidunasPoly]; apply Polynomial.funext; intro x; simp; ring
  have hP₂ : C 2 * (X + C ((1 / 2 : ℚ) + (1 / 2 : ℚ))) * (X + C (2 * (1 / 2 : ℚ))) *
      (X + C (2 * (1 / 2 : ℚ))) = C 2 * (X + 1) ^ 3 := by
    apply Polynomial.funext; intro x; simp; ring
  dsimp only [g]
  rw [← hP₀, ← hQ, ← hP₂]
  exact hode

/-- **Theorem 4.6(d), right Euler ODE for $(\tfrac{1}{2}, \tfrac{1}{2}, 1)$**:
$2\theta^3 g - (2\theta - 1)(2\theta^2 - 2\theta + 1)(X g) + 2 (\theta - 1)^3 (X^2 g) = 0$. -/
theorem pi_square_euler_ode_right :
    let g := (formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2
    evalPsTheta (C 2 * X ^ 3) g -
      evalPsTheta ((2 * X - 1) * (2 * X ^ 2 - 2 * X + 1)) (PowerSeries.X * g) +
      evalPsTheta (C 2 * (X - 1) ^ 3) (PowerSeries.X ^ 2 * g) = 0 := by
  intro g
  have h1 : (((2 * X - 1) * (2 * X ^ 2 - 2 * X + 1) : ℚ[X]).comp (X + 1)) =
      (2 * X + 1) * (2 * X ^ 2 + 2 * X + 1) := by
    apply Polynomial.funext; intro x; simp; ring
  have h2 : ((C 2 * (X - 1) ^ 3 : ℚ[X])).comp (X + C (2 : ℚ)) = C 2 * (X + 1) ^ 3 := by
    apply Polynomial.funext; intro x; simp; ring
  rw [evalPsTheta_X_mul, h1, evalPsTheta_X_pow_mul]
  simp only [Nat.cast_ofNat] at h2 ⊢
  rw [h2]
  exact pi_square_euler_ode_left

/-- **Theorem 4.6(d), coefficient recurrence**:
for $g(X) = {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; X)^2 = \sum_{n \ge 0} g_n X^n$,
$2 n^3 g_n - (2n - 1)(2n^2 - 2n + 1) g_{n - 1} + 2 (n - 1)^3 g_{n - 2} = 0$ for all $n \ge 2$. -/
theorem pi_gauss_square_coeff_recurrence (n : ℕ) (hn : 2 ≤ n) :
    let g_coeff := fun m ↦
      PowerSeries.coeff m ((formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2)
    2 * (n : ℚ) ^ 3 * g_coeff n -
      (2 * (n : ℚ) - 1) * (2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 1) * g_coeff (n - 1) +
      2 * ((n : ℚ) - 1) ^ 3 * g_coeff (n - 2) = 0 := by
  intro g_coeff
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hX2 : ∀ s : PowerSeries ℚ,
      PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * s) = PowerSeries.coeff m s := by
    intro s; rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hcoeff := congrArg (PowerSeries.coeff (m + 2)) pi_square_euler_ode_left
  simp only [map_sub, map_add, map_zero, coeff_evalPsTheta, PowerSeries.coeff_succ_X_mul, hX2,
    Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
    Polynomial.eval_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at hcoeff
  simp only [g_coeff, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega,
    Nat.cast_add, Nat.cast_ofNat]
  linear_combination hcoeff

/-- **Theorem 4.6(d), identification with `A036917`**:
$16^n [X^n] {}_2F_1(\tfrac{1}{2}, \tfrac{1}{2}; 1; X)^2 = \mathrm{a036917}(n)$
for all $n \in \mathbb{N}$, and $(A_n)$ satisfies
$n^3 A_n = 8(2n - 1)(2n^2 - 2n + 1) A_{n - 1} - 256 (n - 1)^3 A_{n - 2}$
for $n \ge 2$. -/
theorem pi_gauss_square_scaled_eq_a036917 (n : ℕ) :
    (16 : ℚ) ^ n *
        PowerSeries.coeff n ((formalHypergeometric2F1 (1 / 2 : ℚ) (1 / 2 : ℚ) 1) ^ 2) =
      (a036917 n : ℚ) := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    a036917_def, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hhalf : ∀ m : ℕ,
      (16 : ℚ) ^ m * ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (1 / 2 : ℚ) 1 m =
        ((Nat.centralBinom m : ℚ) ^ 2) := by
    intro m
    induction m with
    | zero => simp [ordinaryHypergeometricCoefficient]
    | succ m ih =>
      have hstep := mul_ordinaryHypergeometricCoefficient_succ (1 / 2 : ℚ) (1 / 2 : ℚ) 1 m
        (fun k _ ↦ by positivity)
      have hcb : (Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1) =
          2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
        rw [mul_comm]
        exact_mod_cast Nat.succ_mul_centralBinom_succ m
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hden : ((m : ℚ) + 1) * (1 + (m : ℚ)) ≠ 0 := by positivity
      have hratio : ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (1 / 2 : ℚ) 1 (m + 1) =
          ((1 / 2 + (m : ℚ)) * (1 / 2 + (m : ℚ))) / (((m : ℚ) + 1) * (1 + (m : ℚ))) *
            ordinaryHypergeometricCoefficient (1 / 2 : ℚ) (1 / 2 : ℚ) 1 m := by
        rw [div_mul_eq_mul_div, eq_div_iff hden]
        linear_combination hstep
      calc (16 : ℚ) ^ (m + 1) * ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 (m + 1)
          = 16 * (16 : ℚ) ^ m *
              (((1 / 2 + (m : ℚ)) * (1 / 2 + (m : ℚ))) / (((m : ℚ) + 1) * (1 + (m : ℚ))) *
                ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 m) := by
            rw [pow_succ', hratio]
        _ = (4 * (2 * (m : ℚ) + 1) ^ 2 / ((m : ℚ) + 1) ^ 2) *
              ((16 : ℚ) ^ m * ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 m) := by
            field_simp [hm1]; ring
        _ = (4 * (2 * (m : ℚ) + 1) ^ 2 / ((m : ℚ) + 1) ^ 2) * (Nat.centralBinom m : ℚ) ^ 2 := by
            rw [ih]
        _ = ((2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ)) / ((m : ℚ) + 1)) ^ 2 := by
            field_simp [hm1]; ring
        _ = (Nat.centralBinom (m + 1) : ℚ) ^ 2 := by
            rw [← hcb, mul_div_cancel_right₀ _ hm1]
  have h16 : (16 : ℚ) ^ n = (16 : ℚ) ^ k * (16 : ℚ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn]
  simp only [coeff_formalHypergeometric2F1, Nat.cast_mul, Nat.cast_pow]
  calc (16 : ℚ) ^ n *
        (ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 k *
          ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 (n - k))
      = ((16 : ℚ) ^ k * ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 k) *
          ((16 : ℚ) ^ (n - k) * ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) 1 (n - k)) := by
        rw [h16]; ring
    _ = (Nat.centralBinom k : ℚ) ^ 2 * (Nat.centralBinom (n - k) : ℚ) ^ 2 := by
        rw [hhalf k, hhalf (n - k)]

private theorem firstPiKernelOp_eq :
    firstPiKernelOp = order2OreOp ((X + 1) ^ 4) (-X * (2 * X + 3) * (2 * X ^ 2 + 6 * X + 5))
      (4 * X * (X + 1) * (X + 2) ^ 2) := rfl

/-- **Corollary 4.7**:
from the square Gauss differential operator at $(a, b, c) = (\tfrac{1}{2}, \tfrac{1}{2}, 1)$
(`pi_square_euler_ode_left`), scaling by $16^n$ yields $A_n = \mathrm{a036917}(n)$, rescaling
$c_n = n A_n / 32^n$ is annihilated by $L_2^{(1)}$, and partial summation $s_n = \sum_{k=0}^n c_k$
is annihilated by the first printed order-$3$ $\pi$-recurrence operator $L_3^{(\pi, 1)}$. -/
theorem first_pi_formula_from_ambient_gauss_cmf :
    let c : ℕ → ℚ := fun n ↦ (n : ℚ) * (a036917 n : ℚ) / (32 : ℚ) ^ n
    ratShiftAction firstPiKernelOp c = 0 ∧
      ratShiftAction firstPiOrder3Op (fun n ↦ ∑ k ∈ range (n + 1), c k) = 0 := by
  intro c
  have hA_rec : ∀ n : ℕ, 2 ≤ n →
      (n : ℚ) ^ 3 * (a036917 n : ℚ) =
        8 * (2 * (n : ℚ) - 1) * (2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 1) * (a036917 (n - 1) : ℚ) -
        256 * ((n : ℚ) - 1) ^ 3 * (a036917 (n - 2) : ℚ) := by
    intro n hn
    have hg := pi_gauss_square_coeff_recurrence n hn
    have h0 := pi_gauss_square_scaled_eq_a036917 n
    have h1 := pi_gauss_square_scaled_eq_a036917 (n - 1)
    have h2 := pi_gauss_square_scaled_eq_a036917 (n - 2)
    have hpow1 : (16 : ℚ) ^ n = 16 * (16 : ℚ) ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    have hpow2 : (16 : ℚ) ^ n = 256 * (16 : ℚ) ^ (n - 2) := by
      have : n = (n - 2) + 2 := by omega
      rw [this, pow_add, mul_comm]; norm_num
    have hmul := congrArg ((16 : ℚ) ^ n * ·) hg
    simp only [mul_zero] at hmul
    rw [← h0]
    have hterm1 : (16 : ℚ) ^ n *
        PowerSeries.coeff (n - 1) ((formalHypergeometric2F1 (1 / 2) (1 / 2) 1) ^ 2) =
        16 * (a036917 (n - 1) : ℚ) := by
      rw [hpow1, mul_assoc, h1]
    have hterm2 : (16 : ℚ) ^ n *
        PowerSeries.coeff (n - 2) ((formalHypergeometric2F1 (1 / 2) (1 / 2) 1) ^ 2) =
        256 * (a036917 (n - 2) : ℚ) := by
      rw [hpow2, mul_assoc, h2]
    linear_combination (1 / 2 : ℚ) * hmul +
      ((2 * (n : ℚ) - 1) * (2 * (n : ℚ) ^ 2 - 2 * (n : ℚ) + 1) / 2) * hterm1 -
      ((n : ℚ) - 1) ^ 3 * hterm2
  have hker : ratShiftAction firstPiKernelOp c = 0 := by
    ext n
    simp only [firstPiKernelOp_eq, order2OreOp_def, ratShiftAction_add, Pi.add_apply,
      Pi.zero_apply, ratShiftAction_mul, ratShiftAction_C, ratShiftAction_S, ratShiftAction_S_pow]
    cases n with
    | zero =>
      simp [c, a036917_zero, a036917_one]
    | succ m =>
      have hm3 : 2 ≤ m + 3 := by omega
      have hrec := hA_rec (m + 3) hm3
      simp only [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
        Nat.cast_add, Nat.cast_ofNat] at hrec
      have h32_1 : (32 : ℚ) ^ (m + 2) = 32 * (32 : ℚ) ^ (m + 1) := by rw [pow_succ']
      have h32_2 : (32 : ℚ) ^ (m + 3) = 1024 * (32 : ℚ) ^ (m + 1) := by
        have : m + 3 = (m + 1) + 2 := by omega
        rw [this, pow_add]; ring
      have h32_ne : (32 : ℚ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (by norm_num)
      have hidx2 : m + 1 + 1 = m + 2 := by omega
      have hidx3 : m + 1 + 2 = m + 3 := by omega
      dsimp only [c]
      rw [hidx2, hidx3, h32_1, h32_2]
      simp only [map_add, map_mul, map_pow, map_neg, map_ofNat, map_one,
        Polynomial.aeval_X, Nat.cast_add, Nat.cast_one]
      field_simp [h32_ne]
      linear_combination 128 * ((m : ℚ) + 1) * ((m : ℚ) + 2) * hrec
  exact ⟨hker, summation_lift_annihilates (1 / 4 : ℚ) firstPiKernelOp firstPiOrder3Op
    first_pi_recurrence_factorization c hker⟩

end ThetaBridge

/-! ### 3. Pure Clausen functoriality -/

section PureClausen

/-- **General Clausen hypergeometric identity**:
over any field $K$ of characteristic zero with $2a + 2b + n \ne 0$ for all $n \in \mathbb{N}$
(ensuring both lower parameters $2a + 2b$ and $a + b + \tfrac{1}{2}$ avoid non-positive integers),
${}_3F_2(2a, 2b, a + b; 2a + 2b, a + b + \tfrac{1}{2}; X) =
{}_2F_1(a, b; a + b + \tfrac{1}{2}; X)^2$ in $K\llbracket X\rrbracket$. -/
theorem clausen_hypergeometric_identity {K : Type*} [Field K] [CharZero K]
    (a b : K) (hden : ∀ n : ℕ, 2 * a + 2 * b + (n : K) ≠ 0) :
    formalHypergeometric3F2 ![2 * a, 2 * b, a + b] ![2 * a + 2 * b, a + b + 1 / 2] =
      (formalHypergeometric2F1 a b (a + b + 1 / 2)) ^ 2 := by
  have hc : ∀ n : ℕ, a + b + 1 / 2 + (n : K) ≠ 0 := by
    intro n hn0
    apply hden (2 * n + 1)
    push_cast
    linear_combination 2 * hn0
  let h_coeff : ℕ → K := fun m ↦
    PowerSeries.coeff m
      (formalHypergeometric3F2 ![2 * a, 2 * b, a + b] ![2 * a + 2 * b, a + b + 1 / 2])
  let g_coeff : ℕ → K := fun m ↦
    PowerSeries.coeff m ((formalHypergeometric2F1 a b (a + b + 1 / 2)) ^ 2)
  have hrec2 : ∀ m : ℕ,
      2 * ((m : K) + 1) * ((m : K) + 2 * a + 2 * b) * ((m : K) + a + b + 1 / 2) *
          h_coeff (m + 1) -
        2 * ((m : K) + 2 * a) * ((m : K) + 2 * b) * ((m : K) + a + b) * h_coeff m = 0 := by
    intro m
    have hk : (((m + 1).factorial : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    have hb : ∀ j : Fin 2,
        (ascPochhammer K (m + 1)).eval (![2 * a + 2 * b, a + b + 1 / 2] j) ≠ 0 := by
      intro j
      fin_cases j
      · change (ascPochhammer K (m + 1)).eval (2 * a + 2 * b) ≠ 0
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨k, _, hkj⟩
        exact hden k (by linear_combination hkj)
      · change (ascPochhammer K (m + 1)).eval (a + b + 1 / 2) ≠ 0
        rw [Ne, ascPochhammer_eval_eq_zero_iff]
        rintro ⟨k, _, hkj⟩
        exact hc k (by linear_combination hkj)
    have hstep := Hypergeometric.mul_generalizedCoeff_succ
      ![2 * a, 2 * b, a + b] ![2 * a + 2 * b, a + b + 1 / 2] 1 m hk hb
    simp only [Fin.prod_univ_two, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_one] at hstep
    dsimp only [h_coeff]
    rw [coeff_formalHypergeometric3F2, coeff_formalHypergeometric3F2]
    linear_combination 2 * hstep
  have h0 : h_coeff 0 = g_coeff 0 := by
    simp [h_coeff, g_coeff]
  have h1 : h_coeff 1 = g_coeff 1 := by
    have hr0 := hrec2 0
    have hh0 : h_coeff 0 = 1 := by simp [h_coeff]
    rw [hh0] at hr0
    simp only [Nat.cast_zero, zero_add] at hr0
    set f1 := ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) 1
    have hg1 : g_coeff 1 = 2 * f1 := by
      dsimp only [g_coeff]
      rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [coeff_formalHypergeometric2F1, Nat.sub_zero, Nat.sub_self]
      have hf0 : ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) 0 = 1 := by
        simp [ordinaryHypergeometricCoefficient]
      rw [hf0]
      change 1 * f1 + f1 * 1 = 2 * f1
      ring
    have hf1 : (a + b + 1 / 2) * f1 = a * b := by
      have hstep := mul_ordinaryHypergeometricCoefficient_succ a b (a + b + 1 / 2) 0 fun k _ ↦ hc k
      have hf0 : ordinaryHypergeometricCoefficient a b (a + b + 1 / 2) 0 = 1 := by
        simp [ordinaryHypergeometricCoefficient]
      rw [hf0] at hstep
      simp only [Nat.cast_zero, zero_add, add_zero, one_mul, mul_one] at hstep
      exact hstep
    have hd1 : 2 * (2 * a + 2 * b) * (a + b + 1 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (by simpa using hden 0)) (by simpa using hc 0)
    apply mul_left_cancel₀ hd1
    rw [hg1]
    linear_combination hr0 - 4 * (2 * a + 2 * b) * hf1
  ext n
  change h_coeff n = g_coeff n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    · have hh3 :
          2 * ((m + 2 : ℕ) : K) * (((m + 2 : ℕ) : K) + (a + b + 1 / 2) - 1) *
              (((m + 2 : ℕ) : K) + 2 * (a + b + 1 / 2) - 2) * h_coeff (m + 2) -
            (chaundyVidunasPoly a b (a + b + 1 / 2)).eval (((m + 2 : ℕ) : K) - 1) *
              h_coeff (m + 1) +
            2 * (((m + 2 : ℕ) : K) + a + b - 2) * (((m + 2 : ℕ) : K) + 2 * a - 2) *
              (((m + 2 : ℕ) : K) + 2 * b - 2) * h_coeff m = 0 := by
        have hr1 := hrec2 (m + 1)
        have hr0 := hrec2 m
        simp only [chaundyVidunasPoly, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat] at hr1 ⊢
        linear_combination hr1 - hr0
      have hg3 := gauss_square_coeff_recurrence a b (a + b + 1 / 2) hc (m + 2) (by omega)
      dsimp only at hg3
      simp only [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hg3
      change 2 * ((m + 2 : ℕ) : K) * (((m + 2 : ℕ) : K) + (a + b + 1 / 2) - 1) *
            (((m + 2 : ℕ) : K) + 2 * (a + b + 1 / 2) - 2) * g_coeff (m + 2) -
          (chaundyVidunasPoly a b (a + b + 1 / 2)).eval (((m + 2 : ℕ) : K) - 1) *
            g_coeff (m + 1) +
          2 * (((m + 2 : ℕ) : K) + a + b - 2) * (((m + 2 : ℕ) : K) + 2 * a - 2) *
            (((m + 2 : ℕ) : K) + 2 * b - 2) * g_coeff m = 0 at hg3
      rw [ih (m + 1) (by omega), ih m (by omega)] at hh3
      have hlead :
          2 * ((m + 2 : ℕ) : K) * (((m + 2 : ℕ) : K) + (a + b + 1 / 2) - 1) *
            (((m + 2 : ℕ) : K) + 2 * (a + b + 1 / 2) - 2) ≠ 0 := by
        have hm2 : ((m + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hc1 : ((m + 2 : ℕ) : K) + (a + b + 1 / 2) - 1 ≠ 0 := by
          intro h
          apply hc (m + 1)
          push_cast at h ⊢
          linear_combination h
        have hd1 : ((m + 2 : ℕ) : K) + 2 * (a + b + 1 / 2) - 2 ≠ 0 := by
          intro h
          apply hden (m + 1)
          push_cast at h ⊢
          linear_combination h
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm2) hc1) hd1
      apply mul_left_cancel₀ hlead
      linear_combination hh3 - hg3

/-- Parameter-preserving Gauss shift $u = (1, 0, 1)$ on $(a, b, c)$ preserving
$c = a + b + \tfrac{1}{2}$. -/
def clausenGaussParamShiftU : Fin 3 → ℤ := ![1, 0, 1]
/-- Parameter-preserving Gauss shift $v = (0, 1, 1)$ on $(a, b, c)$ preserving
$c = a + b + \tfrac{1}{2}$. -/
def clausenGaussParamShiftV : Fin 3 → ℤ := ![0, 1, 1]
/-- Induced ${}_3F_2$ parameter shift $U = (2, 0, 1; 2, 1)$ on
$(2a, 2b, a + b; 2a + 2b, a + b + \tfrac{1}{2})$. -/
def clausen3F2ParamShiftU : Fin 5 → ℤ := ![2, 0, 1, 2, 1]
/-- Induced ${}_3F_2$ parameter shift $V = (0, 2, 1; 2, 1)$ on
$(2a, 2b, a + b; 2a + 2b, a + b + \tfrac{1}{2})$. -/
def clausen3F2ParamShiftV : Fin 5 → ℤ := ![0, 2, 1, 2, 1]

/-- **Corollary 4.5**:
on the Clausen hyperplane $c = a + b + \tfrac{1}{2}$,
$h(a, b; z) = {}_3F_2(2a, 2b, a + b; 2a + 2b, a + b + \tfrac{1}{2}; z)$ equals
$f(a, b; z)^2 = {}_2F_1(a, b; a + b + \tfrac{1}{2}; z)^2$; the shifts $u = (1, 0, 1)$ and
$v = (0, 1, 1)$ preserve $c - a - b = \tfrac{1}{2}$ and induce $U = (2, 0, 1; 2, 1)$ and
$V = (0, 2, 1; 2, 1)$; and if a rank-$2$ Gauss CMF `M2F1` in basis $(f, \theta f)$ and a rank-$3$
${}_3F_2$-CMF `M3F2` in basis $(h, \theta h, \theta^2 h)$ are generated away from the rank-drop
locus with $h = f^2$, then
$M_U^{(3F_2)} = \Phi^{-1} \, \mathrm{Sym}^2(M_u^{(2F_1)}) \, \sigma_u(\Phi)$ and
$M_V^{(3F_2)} = \Phi^{-1} \, \mathrm{Sym}^2(M_v^{(2F_1)}) \, \sigma_v(\Phi)$ where
$\Phi = \Phi(a, b, a + b + \tfrac{1}{2}; z)$. -/
theorem pure_clausen_functoriality {d : ℕ} {K : Type*} [Field K]
    [CharZero (FractionRing (MvPolynomial (Fin d) K))]
    (a b z : FractionRing (MvPolynomial (Fin d) K))
    (hz : 1 - z ≠ 0)
    (hden : ∀ n : ℕ, 2 * a + 2 * b + (n : FractionRing (MvPolynomial (Fin d) K)) ≠ 0)
    (u v : Fin d → ℤ)
    (hu : mvRatShift u a = a + 1 ∧ mvRatShift u b = b)
    (hv : mvRatShift v a = a ∧ mvRatShift v b = b + 1)
    (M2F1 : ConservativeMatrixField d 2 K)
    (M3F2 : ConservativeMatrixField d 3 K)
    {E : Type*} [CommRing E]
    (ι : FractionRing (MvPolynomial (Fin d) K) →+* E)
    (θ : E →+ E) (hθ : ∀ x y : E, θ (x * y) = x * θ y + y * θ x)
    (σu σv : E →+* E)
    (hσu : ∀ r, σu (ι r) = ι (mvRatShift u r))
    (hσv : ∀ r, σv (ι r) = ι (mvRatShift v r))
    (f h : E)
    (hgauss : (1 - ι z) * θ (θ f) =
      ι (a * b * z) * f + ι ((a + b) * z - (a + b + 1 / 2) + 1) * θ f)
    (hh : h = f ^ 2)
    (hBf_u : (Matrix.of fun _ : Unit ↦ ![f, θ f]) *
        (M2F1.matrix u : Matrix (Fin 2) (Fin 2) _).map ι =
      (Matrix.of fun _ : Unit ↦ ![f, θ f]).map σu)
    (hBf_v : (Matrix.of fun _ : Unit ↦ ![f, θ f]) *
        (M2F1.matrix v : Matrix (Fin 2) (Fin 2) _).map ι =
      (Matrix.of fun _ : Unit ↦ ![f, θ f]).map σv)
    (hBh_u : (Matrix.of fun _ : Unit ↦ ![h, θ h, θ (θ h)]) *
        (M3F2.matrix u : Matrix (Fin 3) (Fin 3) _).map ι =
      (Matrix.of fun _ : Unit ↦ ![h, θ h, θ (θ h)]).map σu)
    (hBh_v : (Matrix.of fun _ : Unit ↦ ![h, θ h, θ (θ h)]) *
        (M3F2.matrix v : Matrix (Fin 3) (Fin 3) _).map ι =
      (Matrix.of fun _ : Unit ↦ ![h, θ h, θ (θ h)]).map σv)
    (hbasis : ∀ C₁ C₂ : Matrix (Fin 3) (Fin 3) (FractionRing (MvPolynomial (Fin d) K)),
      sym2Row (Matrix.of fun _ : Unit ↦ ![f, θ f]) * C₁.map ι =
        sym2Row (Matrix.of fun _ : Unit ↦ ![f, θ f]) * C₂.map ι → C₁ = C₂) :
    let Φ := squareGaugeGL a b (a + b + 1 / 2) z
    formalHypergeometric3F2 ![2 * a, 2 * b, a + b] ![2 * a + 2 * b, a + b + 1 / 2] =
        (formalHypergeometric2F1 a b (a + b + 1 / 2)) ^ 2 ∧
    (mvRatShift u (a + b + 1 / 2) = (a + 1) + b + 1 / 2 ∧
      mvRatShift v (a + b + 1 / 2) = a + (b + 1) + 1 / 2) ∧
    (mvRatShift u (2 * a) = 2 * a + 2 ∧ mvRatShift u (2 * b) = 2 * b ∧
      mvRatShift u (a + b) = (a + b) + 1 ∧ mvRatShift u (2 * a + 2 * b) = (2 * a + 2 * b) + 2 ∧
      mvRatShift u (a + b + 1 / 2) = (a + b + 1 / 2) + 1) ∧
    (mvRatShift v (2 * a) = 2 * a ∧ mvRatShift v (2 * b) = 2 * b + 2 ∧
      mvRatShift v (a + b) = (a + b) + 1 ∧ mvRatShift v (2 * a + 2 * b) = (2 * a + 2 * b) + 2 ∧
      mvRatShift v (a + b + 1 / 2) = (a + b + 1 / 2) + 1) ∧
    (M3F2.matrix u = Φ⁻¹ * sym2GL (M2F1.matrix u) * glMvRatShift u Φ ∧
      M3F2.matrix v = Φ⁻¹ * sym2GL (M2F1.matrix v) * glMvRatShift v Φ) := by
  intro Φ
  set Bf : Matrix Unit (Fin 2) E := Matrix.of fun _ : Unit ↦ ![f, θ f]
  set Bh : Matrix Unit (Fin 3) E := Matrix.of fun _ : Unit ↦ ![h, θ h, θ (θ h)]
  have hθh : θ h = 2 * f * θ f := by
    rw [hh, sq, hθ]; ring
  have hθ2 : ∀ x : E, θ (2 * x) = 2 * θ x := fun x ↦ by
    rw [two_mul, map_add, two_mul]
  have hθ2h : θ (θ h) = 2 * (θ f) ^ 2 + 2 * f * θ (θ f) := by
    rw [hθh, mul_assoc, hθ2, hθ]; ring
  have hinv : (1 - ι z) * ι ((1 - z)⁻¹) = 1 := by
    have h1 : 1 - ι z = ι (1 - z) := by rw [map_sub, map_one]
    rw [h1, ← map_mul, mul_inv_cancel₀ hz, map_one]
  have hBh_eq : sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) _).map ι = Bh := by
    ext ⟨⟩ j
    fin_cases j
    · simp [Bf, Bh, Φ, Matrix.mul_apply, Fin.sum_univ_three, hh]
    · simp [Bf, Bh, Φ, Matrix.mul_apply, Fin.sum_univ_three, hθh, map_ofNat]; ring
    · change (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) _).map ι) () 2 = Bh () 2
      have hBh2 : Bh () 2 = 2 * (θ f) ^ 2 + 2 * f * θ (θ f) := hθ2h
      rw [hBh2]
      simp only [Bf, Φ, val_squareGaugeGL, sym2Row_zero, sym2Row_one, sym2Row_two,
        Matrix.mul_apply, Fin.sum_univ_three, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        squareGaugeMatrix_zero_two, squareGaugeMatrix_one_two, squareGaugeMatrix_two_two,
        div_eq_mul_inv _ (1 - z), map_mul, map_ofNat]
      have hd2f : 2 * f * θ (θ f) =
          f ^ 2 * (2 * ι a * ι b * ι z * ι ((1 - z)⁻¹)) +
            f * θ f * (2 * ι ((a + b) * z - (a + b + 1 / 2) + 1) * ι ((1 - z)⁻¹)) := by
        calc 2 * f * θ (θ f)
            = 2 * f * (((1 - ι z) * ι ((1 - z)⁻¹)) * θ (θ f)) := by rw [hinv, one_mul]
          _ = 2 * f * ι ((1 - z)⁻¹) * ((1 - ι z) * θ (θ f)) := by ring
          _ = 2 * f * ι ((1 - z)⁻¹) *
                (ι (a * b * z) * f + ι ((a + b) * z - (a + b + 1 / 2) + 1) * θ f) := by
              rw [hgauss]
          _ = f ^ 2 * (2 * ι a * ι b * ι z * ι ((1 - z)⁻¹)) +
                f * θ f * (2 * ι ((a + b) * z - (a + b + 1 / 2) + 1) * ι ((1 - z)⁻¹)) := by
              simp only [map_mul]; ring
      linear_combination -hd2f
  have hMg_u : (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) _).map ι) *
      (M3F2.matrix u : Matrix (Fin 3) (Fin 3) _).map ι =
      (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) _).map ι).map σu := by
    rw [hBh_eq]; exact hBh_u
  have hMg_v : (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) _).map ι) *
      (M3F2.matrix v : Matrix (Fin 3) (Fin 3) _).map ι =
      (sym2Row Bf * (Φ : Matrix (Fin 3) (Fin 3) _).map ι).map σv := by
    rw [hBh_eq]; exact hBh_v
  refine ⟨clausen_hypergeometric_identity a b hden,
    ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp [map_add, map_ofNat, hu.1, hu.2]
  · simp [map_add, map_ofNat, hv.1, hv.2]
  · simp [map_mul, map_ofNat, hu.1]; ring
  · simp [map_mul, map_ofNat, hu.2]
  · simp [map_add, hu.1, hu.2]; ring
  · simp [map_add, map_mul, map_ofNat, hu.1, hu.2]; ring
  · simp [map_add, map_ofNat, hu.1, hu.2]; ring
  · simp [map_mul, map_ofNat, hv.1]
  · simp [map_mul, map_ofNat, hv.2]; ring
  · simp [map_add, hv.1, hv.2]; ring
  · simp [map_add, map_mul, map_ofNat, hv.1, hv.2]; ring
  · simp [map_add, map_ofNat, hv.1, hv.2]; ring
  · exact general_square_gauge_unique ι (mvRatShift u) σu hσu Bf
      (M2F1.matrix u) (M3F2.matrix u) Φ hBf_u hMg_u hbasis
  · exact general_square_gauge_unique ι (mvRatShift v) σv hσv Bf
      (M2F1.matrix v) (M3F2.matrix v) Φ hBf_v hMg_v hbasis

end PureClausen

end
end Papers.arxiv_2604_09723
