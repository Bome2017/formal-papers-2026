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

public import Papers.arxiv_2604_09723.KernelIdentifications

/-!
# Inverse Classification via the Accessory Parameter

This module formalizes Section 4.6 of Alex Shvets, *Order-3
$\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix Fields*
(`arXiv:2604.09723`):

1. **Formal derivation on `RatFunc F` and rational differential operators**:
   `ratFuncDeriv` ($F$-linear derivation on $F(z)$), `MonicOrder2DiffOp`, `MonicOrder3DiffOp`,
   `sym2DiffOp` ($\Sym^2(D^2 + p D + q) = D^3 + 3p D^2 + (2p^2 + p' + 4q) D + (4pq + 2q')$), and
   `gaussDiffOp`.
2. **Inverse classification**:
   - `fuchsian_sym2_indicial_uniqueness`: uniqueness of the one-parameter Fuchsian family
     $L_\lambda$ with $\Sym^2$-type Riemann scheme $\{0, \alpha, 2\alpha\}$ at $0$,
     $\{0, \beta, 2\beta\}$ at $1$, and $\{\gamma_1 + \gamma_2, 2\gamma_1, 2\gamma_2\}$ at $\infty$
     under $\alpha + \beta + \gamma_1 + \gamma_2 = 1$.
   - `fuchsian_sym2_euler_form`: Euler-form representation $\widetilde L_\lambda$.
   - `fuchsian_is_sym2_iff_accessory`: $(\exists a, b, c,\; L_\lambda =
     \Sym^2(\mathrm{Gauss}(a, b; c))) \iff \lambda = \lambda_0 := 2\gamma_1\gamma_2(1 - 2\alpha)$.
   - `fuchsian_sym2_param_recovery`: uniqueness of recovered Gauss parameters
     $c = 1 - \alpha$ and $\{a, b\} = \{\gamma_1, \gamma_2\}$ with
     $L_{\lambda_0} = \Sym^2(\mathrm{Gauss}(\gamma_1, \gamma_2; 1 - \alpha))$.
3. **Verification on the printed kernels**:
   `inverse_check_a036917` ($\lambda_0 = \tfrac{1}{2}$ at $(0, 0, \tfrac{1}{2}, \tfrac{1}{2})$) and
   `inverse_check_catalan` ($\lambda_0 = 2$ at $(-\tfrac{1}{2}, 0, \tfrac{1}{2}, 1)$).

## Main declarations

- `ratFuncDeriv`, `MonicOrder2DiffOp`, `MonicOrder3DiffOp`, `sym2DiffOp`, `gaussDiffOp`.
- `fuchsianSym2FamilyOp`, `fuchsian_sym2_indicial_uniqueness`, `fuchsian_sym2_euler_form`,
  `fuchsian_sym2_param_recovery`, `fuchsian_is_sym2_iff_accessory`.
- `inverse_check_a036917`, `inverse_check_catalan`.

## Source correspondence

- `\label{thm:inverse}`: `fuchsian_sym2_indicial_uniqueness`, `fuchsian_sym2_euler_form`,
  `fuchsian_sym2_param_recovery`, `fuchsian_is_sym2_iff_accessory`.
- `\label{rem:inverse-check}`: `inverse_check_a036917`, `inverse_check_catalan`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Polynomial
open scoped PowerSeries

/-! ### 1. Derivation on Rational Functions `RatFunc F` and Differential Operators -/

section RatFuncDeriv

variable {F : Type*} [Field F]

/-- Auxiliary quotient-rule formula on `F[X] × F[X]` used to define `ratFuncDeriv`. -/
private def ratFuncDerivAux (p q : F[X]) : RatFunc F :=
  RatFunc.mk (Polynomial.derivative p * q - p * Polynomial.derivative q) (q ^ 2)

private theorem ratFuncDerivAux_zero (p : F[X]) :
    ratFuncDerivAux p 0 = ratFuncDerivAux 0 1 := by
  simp [ratFuncDerivAux]

private theorem ratFuncDerivAux_scale {p q a : F[X]} (hq : q ≠ 0) (ha : a ≠ 0) :
    ratFuncDerivAux (a * p) (a * q) = ratFuncDerivAux p q := by
  have haq : a * q ≠ 0 := mul_ne_zero ha hq
  have haq2 : (a * q) ^ 2 ≠ 0 := pow_ne_zero 2 haq
  have hq2 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq
  dsimp only [ratFuncDerivAux]
  rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, div_eq_div_iff
    (RatFunc.algebraMap_ne_zero haq2) (RatFunc.algebraMap_ne_zero hq2)]
  simp only [Polynomial.derivative_mul, ← map_mul]
  congr 1
  ring

/-- Formal $F$-linear derivation $\frac{\mathrm{d}}{\mathrm{d}X}$ on the rational function field
`RatFunc F`. -/
@[no_expose]
def ratFuncDeriv : RatFunc F →ₗ[F] RatFunc F where
  toFun x := RatFunc.liftOn' x ratFuncDerivAux fun {_ _ _} hq ha ↦ ratFuncDerivAux_scale hq ha
  map_add' x y := by
    induction x using RatFunc.induction_on' with
    | _pq p₁ q₁ hq1 =>
      induction y using RatFunc.induction_on' with
      | _pq p₂ q₂ hq2 =>
        have hq12 : q₁ * q₂ ≠ 0 := mul_ne_zero hq1 hq2
        have hadd : RatFunc.mk p₁ q₁ + RatFunc.mk p₂ q₂ =
            RatFunc.mk (p₁ * q₂ + p₂ * q₁) (q₁ * q₂) := by
          rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div,
            div_add_div _ _ (RatFunc.algebraMap_ne_zero hq1) (RatFunc.algebraMap_ne_zero hq2),
            map_add, map_mul, map_mul, map_mul]
          ring
        rw [hadd,
          RatFunc.liftOn'_mk _ _ _ ratFuncDerivAux_zero (fun hq ha ↦ ratFuncDerivAux_scale hq ha),
          RatFunc.liftOn'_mk _ _ _ ratFuncDerivAux_zero (fun hq ha ↦ ratFuncDerivAux_scale hq ha),
          RatFunc.liftOn'_mk _ _ _ ratFuncDerivAux_zero (fun hq ha ↦ ratFuncDerivAux_scale hq ha)]
        dsimp only [ratFuncDerivAux]
        rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div,
          div_add_div _ _ (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq1))
            (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq2)),
          div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq12))
            (mul_ne_zero (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq1))
              (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq2)))]
        simp only [Polynomial.derivative_add, Polynomial.derivative_mul, ← map_add, ← map_mul]
        congr 1
        ring
  map_smul' c x := by
    induction x using RatFunc.induction_on' with
    | _pq p q hq =>
      have hsmul : c • RatFunc.mk p q = RatFunc.mk (Polynomial.C c * p) q := by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X] (RatFunc F) c,
          RatFunc.mk_eq_div, RatFunc.mk_eq_div, mul_div_assoc', ← map_mul,
          Polynomial.algebraMap_eq]
      rw [hsmul,
        RatFunc.liftOn'_mk _ _ _ ratFuncDerivAux_zero (fun hq ha ↦ ratFuncDerivAux_scale hq ha),
        RatFunc.liftOn'_mk _ _ _ ratFuncDerivAux_zero (fun hq ha ↦ ratFuncDerivAux_scale hq ha),
        RingHom.id_apply]
      dsimp only [ratFuncDerivAux]
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X] (RatFunc F) c,
        RatFunc.mk_eq_div, RatFunc.mk_eq_div, mul_div_assoc', ← map_mul,
        Polynomial.algebraMap_eq]
      simp only [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]
      congr 2
      ring

theorem ratFuncDeriv_mk (p q : F[X]) :
    ratFuncDeriv (RatFunc.mk p q) =
      RatFunc.mk (Polynomial.derivative p * q - p * Polynomial.derivative q) (q ^ 2) :=
  RatFunc.liftOn'_mk p q ratFuncDerivAux ratFuncDerivAux_zero
    (fun hq ha ↦ ratFuncDerivAux_scale hq ha)

theorem ratFuncDeriv_X :
    ratFuncDeriv (algebraMap F[X] (RatFunc F) Polynomial.X) = 1 := by
  rw [← RatFunc.mk_one, ratFuncDeriv_mk]
  simp

theorem ratFuncDeriv_algebraMap (c : F) :
    ratFuncDeriv (algebraMap F (RatFunc F) c) = 0 := by
  rw [IsScalarTower.algebraMap_apply F F[X] (RatFunc F) c, ← RatFunc.mk_one, ratFuncDeriv_mk]
  simp

@[simp] theorem ratFuncDeriv_one : ratFuncDeriv (1 : RatFunc F) = 0 := by
  simpa using ratFuncDeriv_algebraMap (1 : F)

theorem ratFuncDeriv_mul (x y : RatFunc F) :
    ratFuncDeriv (x * y) = x * ratFuncDeriv y + y * ratFuncDeriv x := by
  induction x using RatFunc.induction_on' with
  | _pq p₁ q₁ hq1 =>
    induction y using RatFunc.induction_on' with
    | _pq p₂ q₂ hq2 =>
      have hq12 : q₁ * q₂ ≠ 0 := mul_ne_zero hq1 hq2
      have hmul : RatFunc.mk p₁ q₁ * RatFunc.mk p₂ q₂ = RatFunc.mk (p₁ * p₂) (q₁ * q₂) := by
        rw [RatFunc.mk_eq_div, RatFunc.mk_eq_div, RatFunc.mk_eq_div, div_mul_div_comm,
          map_mul, map_mul]
      rw [hmul, ratFuncDeriv_mk, ratFuncDeriv_mk, ratFuncDeriv_mk]
      simp only [RatFunc.mk_eq_div]
      rw [div_mul_div_comm, div_mul_div_comm,
        div_add_div _ _ (mul_ne_zero (RatFunc.algebraMap_ne_zero hq1)
          (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq2)))
          (mul_ne_zero (RatFunc.algebraMap_ne_zero hq2)
            (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq1))),
        div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq12))
          (mul_ne_zero
            (mul_ne_zero (RatFunc.algebraMap_ne_zero hq1)
              (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq2)))
            (mul_ne_zero (RatFunc.algebraMap_ne_zero hq2)
              (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hq1))))]
      simp only [Polynomial.derivative_mul, ← map_add, ← map_mul]
      congr 1
      ring

theorem ratFuncDeriv_inv {x : RatFunc F} (hx : x ≠ 0) :
    ratFuncDeriv x⁻¹ = -ratFuncDeriv x / x ^ 2 := by
  have h := ratFuncDeriv_mul x x⁻¹
  rw [mul_inv_cancel₀ hx, ratFuncDeriv_one] at h
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  field_simp [hx, hx2] at h ⊢
  linear_combination -h

theorem ratFuncDeriv_div (x : RatFunc F) {y : RatFunc F} (hy : y ≠ 0) :
    ratFuncDeriv (x / y) = (ratFuncDeriv x * y - x * ratFuncDeriv y) / y ^ 2 := by
  rw [div_eq_mul_inv, ratFuncDeriv_mul, ratFuncDeriv_inv hy]
  have hy2 : y ^ 2 ≠ 0 := pow_ne_zero 2 hy
  field_simp [hy, hy2]
  ring

theorem ratFuncDeriv_pow (x : RatFunc F) (n : ℕ) :
    ratFuncDeriv (x ^ n) = (n : RatFunc F) * x ^ (n - 1) * ratFuncDeriv x := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ratFuncDeriv_mul, ih, Nat.cast_add, Nat.cast_one]
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ']
      ring

end RatFuncDeriv

/-! ### 2. Monic Rational Differential Operators and $\Sym^2$ -/

section DiffOps

/-- Monic second-order linear differential operator $M = D^2 + p(z) D + q(z)$ over a coefficient
ring $R$. -/
@[ext]
structure MonicOrder2DiffOp (R : Type*) where
  /-- Coefficient of $D$. -/
  p : R
  /-- Constant coefficient. -/
  q : R

/-- Monic third-order linear differential operator $L = D^3 + A(z) D^2 + B(z) D + C(z)$ over a
coefficient ring $R$. -/
@[ext]
structure MonicOrder3DiffOp (R : Type*) where
  /-- Coefficient of $D^2$. -/
  A : R
  /-- Coefficient of $D$. -/
  B : R
  /-- Constant coefficient. -/
  C : R

variable {F : Type*} [Field F]

/-- Symmetric square $\Sym^2(M) = D^3 + 3p\,D^2 + (2p^2 + p' + 4q)\,D + (4pq + 2q')$ of a monic
second-order operator $M = D^2 + p(z) D + q(z)$ over `RatFunc F`. -/
def sym2DiffOp (M : MonicOrder2DiffOp (RatFunc F)) : MonicOrder3DiffOp (RatFunc F) where
  A := 3 * M.p
  B := 2 * M.p ^ 2 + ratFuncDeriv M.p + 4 * M.q
  C := 4 * M.p * M.q + 2 * ratFuncDeriv M.q

/-- Monic Gauss hypergeometric differential operator
$D^2 + \left(\frac{c}{z} + \frac{a + b + 1 - c}{z - 1}\right) D + \frac{a b}{z(z - 1)}$
over `RatFunc F`. -/
def gaussDiffOp (a b c : F) : MonicOrder2DiffOp (RatFunc F) where
  p := let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    algebraMap F (RatFunc F) c / z +
      algebraMap F (RatFunc F) (a + b + 1 - c) / (z - 1)
  q := let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    algebraMap F (RatFunc F) (a * b) / (z * (z - 1))

end DiffOps

/-! ### 3. Inverse Classification via the Accessory Parameter -/

section InverseClassification

/-- Indicial polynomial at $z = 0$ for $L = D^3 + \left(\frac{u_0}{z} + \dots\right) D^2 +
\left(\frac{v_0}{z^2} + \dots\right) D + \dots$ with one zero exponent. -/
def indicialAtZero {R : Type*} [CommRing R] (u₀ v₀ r : R) : R :=
  r * ((r - 1) * (r - 2) + u₀ * (r - 1) + v₀)

/-- Indicial polynomial at $z = 1$ with one zero exponent. -/
def indicialAtOne {R : Type*} [CommRing R] (u₁ v₁ r : R) : R :=
  r * ((r - 1) * (r - 2) + u₁ * (r - 1) + v₁)

/-- Indicial polynomial at $z = \infty$ for $L = D^3 + A(z) D^2 + B(z) D + C(z)$. -/
def indicialAtInfty {R : Type*} [CommRing R] (u₀ u₁ v₀ v₁ v s t r : R) : R :=
  -r * (r + 1) * (r + 2) + (u₀ + u₁) * r * (r + 1) - (v₀ + v₁ + v) * r + (s + t)

/-- **Theorem 4.8(a), indicial uniqueness**:
over a field $F$ of characteristic zero with $\alpha + \beta + \gamma_1 + \gamma_2 = 1$, matching
the $\Sym^2$-type Riemann scheme $\{0, \alpha, 2\alpha\}$ at $0$, $\{0, \beta, 2\beta\}$ at $1$,
and $\{\gamma_1 + \gamma_2, 2\gamma_1, 2\gamma_2\}$ at $\infty$ uniquely determines
$u_0, v_0, u_1, v_1, v$, and $s + t$, leaving a single free accessory parameter
$\lambda = s$ with $t = 4\gamma_1\gamma_2(\gamma_1 + \gamma_2) - \lambda$. -/
theorem fuchsian_sym2_indicial_uniqueness {F : Type*} [Field F] [CharZero F]
    (α β γ₁ γ₂ : F) (hfuchs : α + β + γ₁ + γ₂ = 1) (u₀ u₁ v₀ v₁ v s t : F) :
    ((∀ r : F, indicialAtZero u₀ v₀ r = r * (r - α) * (r - 2 * α)) ∧
     (∀ r : F, indicialAtOne u₁ v₁ r = r * (r - β) * (r - 2 * β)) ∧
     (∀ r : F, indicialAtInfty u₀ u₁ v₀ v₁ v s t r =
       -(r - γ₁ - γ₂) * (r - 2 * γ₁) * (r - 2 * γ₂))) ↔
      u₀ = 3 - 3 * α ∧ v₀ = (1 - α) * (1 - 2 * α) ∧
      u₁ = 3 - 3 * β ∧ v₁ = (1 - β) * (1 - 2 * β) ∧
      v = 4 * (α * β + γ₁ * γ₂ + γ₁ + γ₂) ∧
      s + t = 4 * γ₁ * γ₂ * (γ₁ + γ₂) := by
  constructor
  · rintro ⟨h0, h1, hinf⟩
    have h0_1 := h0 1
    have h0_2 := h0 2
    simp only [indicialAtZero, sub_self, mul_zero, zero_add] at h0_1 h0_2
    have hv0 : v₀ = (1 - α) * (1 - 2 * α) := by linear_combination h0_1
    have hu0 : u₀ = 3 - 3 * α := by
      have : 2 * (u₀ + v₀) = 2 * (2 - α) * (2 - 2 * α) := by linear_combination h0_2
      linear_combination (1 / 2 : F) * this - hv0
    have h1_1 := h1 1
    have h1_2 := h1 2
    simp only [indicialAtOne, sub_self, mul_zero, zero_add] at h1_1 h1_2
    have hv1 : v₁ = (1 - β) * (1 - 2 * β) := by linear_combination h1_1
    have hu1 : u₁ = 3 - 3 * β := by
      have : 2 * (u₁ + v₁) = 2 * (2 - β) * (2 - 2 * β) := by linear_combination h1_2
      linear_combination (1 / 2 : F) * this - hv1
    have hi0 := hinf 0
    have hi1 := hinf 1
    simp only [indicialAtInfty, zero_mul, neg_zero, zero_add, mul_one] at hi0 hi1
    have hst : s + t = 4 * γ₁ * γ₂ * (γ₁ + γ₂) := by linear_combination hi0
    have hv : v = 4 * (α * β + γ₁ * γ₂ + γ₁ + γ₂) := by
      have hβ : β = 1 - α - γ₁ - γ₂ := by linear_combination hfuchs
      rw [hu0, hv0, hu1, hv1, hst] at hi1
      subst hβ
      linear_combination -hi1
    exact ⟨hu0, hv0, hu1, hv1, hv, hst⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, hst⟩
    refine ⟨fun r ↦ ?_, fun r ↦ ?_, fun r ↦ ?_⟩
    · simp only [indicialAtZero]; ring
    · simp only [indicialAtOne]; ring
    · have hβ : β = 1 - α - γ₁ - γ₂ := by linear_combination hfuchs
      simp only [indicialAtInfty]
      rw [hst, hβ]
      ring

/-- The one-parameter family $L_\lambda$ of monic third-order Fuchsian
operators on $\mathbb{P}^1 \setminus \{0, 1, \infty\}$ with $\Sym^2$-type Riemann scheme. -/
def fuchsianSym2FamilyOp {F : Type*} [Field F] (α β γ₁ γ₂ lam : F) :
    MonicOrder3DiffOp (RatFunc F) where
  A := let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    algebraMap F (RatFunc F) (3 - 3 * α) / z +
      algebraMap F (RatFunc F) (3 - 3 * β) / (z - 1)
  B := let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    algebraMap F (RatFunc F) ((1 - α) * (1 - 2 * α)) / z ^ 2 +
      algebraMap F (RatFunc F) ((1 - β) * (1 - 2 * β)) / (z - 1) ^ 2 +
      algebraMap F (RatFunc F) (4 * (α * β + γ₁ * γ₂ + γ₁ + γ₂)) / (z * (z - 1))
  C := let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    algebraMap F (RatFunc F) lam / (z ^ 2 * (z - 1)) +
      algebraMap F (RatFunc F) (4 * γ₁ * γ₂ * (γ₁ + γ₂) - lam) / (z * (z - 1) ^ 2)

/-- Polynomial $P_1(\theta)$ in the Euler form $\widetilde L_\lambda$. -/
def fuchsianSym2EulerP1 {R : Type*} [CommRing R] (α γ₁ γ₂ : R) : R[X] :=
  C (-2) * X ^ 3 + C (3 * (α - γ₁ - γ₂)) * X ^ 2 +
    C (4 * α * (γ₁ + γ₂) - 4 * γ₁ * γ₂ - α - γ₁ - γ₂) * X

/-- **Theorem 4.8(a), Euler form**:
multiplying $L_\lambda(z^n)$ by $z^{3 - n} (z - 1)^2$ yields the polynomial Euler operator
$\widetilde L_\lambda = \theta(\theta - \alpha)(\theta - 2\alpha) + z(P_1(\theta) - \lambda) +
z^2(\theta + \gamma_1 + \gamma_2)(\theta + 2\gamma_1)(\theta + 2\gamma_2)$. -/
theorem fuchsian_sym2_euler_form {F : Type*} [Field F]
    (α β γ₁ γ₂ lam : F) (hfuchs : α + β + γ₁ + γ₂ = 1) (n : F) :
    let L := fuchsianSym2FamilyOp α β γ₁ γ₂ lam
    let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
    let P₀ : F[X] := X * (X - C α) * (X - C (2 * α))
    let P₁ : F[X] := fuchsianSym2EulerP1 α γ₁ γ₂
    let P₂ : F[X] := (X + C (γ₁ + γ₂)) * (X + C (2 * γ₁)) * (X + C (2 * γ₂))
    (z - 1) ^ 2 * algebraMap F (RatFunc F) (n * (n - 1) * (n - 2)) +
      z * (z - 1) ^ 2 * L.A * algebraMap F (RatFunc F) (n * (n - 1)) +
      z ^ 2 * (z - 1) ^ 2 * L.B * algebraMap F (RatFunc F) n +
      z ^ 3 * (z - 1) ^ 2 * L.C =
      algebraMap F (RatFunc F) (P₀.eval n) +
        z * algebraMap F (RatFunc F) ((P₁ - C lam).eval n) +
        z ^ 2 * algebraMap F (RatFunc F) (P₂.eval n) := by
  intro L
  set z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
  intro P₀ P₁ P₂
  have hz : z ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hz1 : z - 1 ≠ 0 := by
    have hX1 : (Polynomial.X - 1 : F[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hmap : algebraMap F[X] (RatFunc F) (Polynomial.X - 1) = z - 1 := by
      simp [z]
    rw [← hmap]
    exact RatFunc.algebraMap_ne_zero hX1
  have hβ : β = 1 - α - γ₁ - γ₂ := by linear_combination hfuchs
  dsimp only [L, fuchsianSym2FamilyOp, P₀, P₁, P₂, fuchsianSym2EulerP1]
  have hz_def : algebraMap F[X] (RatFunc F) Polynomial.X = z := rfl
  rw [hz_def]
  have hev2 : ((2 : F[X]).eval n) = 2 := by simp
  have hev3 : ((3 : F[X]).eval n) = 3 := by simp
  have hev4 : ((4 : F[X]).eval n) = 4 := by simp
  have hevm2 : ((-2 : F[X]).eval n) = -2 := by simp
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hev2, hev3, hev4, hevm2,
    map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  rw [hβ]
  simp only [map_sub, map_one]
  set cN : RatFunc F := algebraMap F (RatFunc F) n
  set cA : RatFunc F := algebraMap F (RatFunc F) α
  set cG1 : RatFunc F := algebraMap F (RatFunc F) γ₁
  set cG2 : RatFunc F := algebraMap F (RatFunc F) γ₂
  set cL : RatFunc F := algebraMap F (RatFunc F) lam
  field_simp [hz, hz1]
  ring

private theorem fuchsian_sym2_eq_canonical_gauss_iff {F : Type*} [Field F] [CharZero F]
    (α β γ₁ γ₂ lam : F) (hfuchs : α + β + γ₁ + γ₂ = 1) :
    fuchsianSym2FamilyOp α β γ₁ γ₂ lam = sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α)) ↔
      lam = 2 * γ₁ * γ₂ * (1 - 2 * α) := by
  let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
  have hz : z ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hz1 : z - 1 ≠ 0 := by
    have hX1 : (Polynomial.X - 1 : F[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hmap : algebraMap F[X] (RatFunc F) (Polynomial.X - 1) = z - 1 := by simp [z]
    rw [← hmap]
    exact RatFunc.algebraMap_ne_zero hX1
  have hz_z1 : z * (z - 1) ≠ 0 := mul_ne_zero hz hz1
  have hβ : β = 1 - α - γ₁ - γ₂ := by linear_combination hfuchs
  have hdp : ratFuncDeriv (gaussDiffOp γ₁ γ₂ (1 - α)).p =
      -algebraMap F (RatFunc F) (1 - α) / z ^ 2 -
        algebraMap F (RatFunc F) (γ₁ + γ₂ + 1 - (1 - α)) / (z - 1) ^ 2 := by
    dsimp only [gaussDiffOp]
    change ratFuncDeriv (algebraMap F (RatFunc F) (1 - α) / z +
      algebraMap F (RatFunc F) (γ₁ + γ₂ + 1 - (1 - α)) / (z - 1)) = _
    rw [map_add, ratFuncDeriv_div _ hz, ratFuncDeriv_div _ hz1]
    dsimp only [z]
    simp only [ratFuncDeriv_algebraMap, ratFuncDeriv_X, map_sub, ratFuncDeriv_one, zero_mul,
      mul_one, zero_sub, sub_zero]
    field_simp [hz, hz1]
    ring
  have hdq : ratFuncDeriv (gaussDiffOp γ₁ γ₂ (1 - α)).q =
      -algebraMap F (RatFunc F) (γ₁ * γ₂) * (2 * z - 1) / (z ^ 2 * (z - 1) ^ 2) := by
    dsimp only [gaussDiffOp]
    change ratFuncDeriv (algebraMap F (RatFunc F) (γ₁ * γ₂) / (z * (z - 1))) = _
    rw [ratFuncDeriv_div _ hz_z1, ratFuncDeriv_algebraMap, zero_mul, zero_sub, ratFuncDeriv_mul,
      map_sub]
    dsimp only [z]
    simp only [ratFuncDeriv_X, ratFuncDeriv_one, sub_zero, mul_one]
    field_simp [hz, hz1]
    ring
  have hA : (fuchsianSym2FamilyOp α β γ₁ γ₂ lam).A =
      (sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α))).A := by
    dsimp only [fuchsianSym2FamilyOp, sym2DiffOp, gaussDiffOp]
    change algebraMap F (RatFunc F) (3 - 3 * α) / z +
        algebraMap F (RatFunc F) (3 - 3 * β) / (z - 1) =
      3 * (algebraMap F (RatFunc F) (1 - α) / z +
        algebraMap F (RatFunc F) (γ₁ + γ₂ + 1 - (1 - α)) / (z - 1))
    rw [hβ]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
    field_simp [hz, hz1]
    ring
  have hB : (fuchsianSym2FamilyOp α β γ₁ γ₂ lam).B =
      (sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α))).B := by
    dsimp only [fuchsianSym2FamilyOp, sym2DiffOp]
    rw [hdp]
    dsimp only [gaussDiffOp]
    change algebraMap F (RatFunc F) ((1 - α) * (1 - 2 * α)) / z ^ 2 +
        algebraMap F (RatFunc F) ((1 - β) * (1 - 2 * β)) / (z - 1) ^ 2 +
        algebraMap F (RatFunc F) (4 * (α * β + γ₁ * γ₂ + γ₁ + γ₂)) / (z * (z - 1)) =
      2 * (algebraMap F (RatFunc F) (1 - α) / z +
          algebraMap F (RatFunc F) (γ₁ + γ₂ + 1 - (1 - α)) / (z - 1)) ^ 2 +
        (-algebraMap F (RatFunc F) (1 - α) / z ^ 2 -
          algebraMap F (RatFunc F) (γ₁ + γ₂ + 1 - (1 - α)) / (z - 1) ^ 2) +
        4 * (algebraMap F (RatFunc F) (γ₁ * γ₂) / (z * (z - 1)))
    rw [hβ]
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
    field_simp [hz, hz1]
    ring
  have hC_diff : (fuchsianSym2FamilyOp α β γ₁ γ₂ lam).C -
      (sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α))).C =
      -algebraMap F (RatFunc F) (lam - 2 * γ₁ * γ₂ * (1 - 2 * α)) /
        (z ^ 2 * (z - 1) ^ 2) := by
    dsimp only [fuchsianSym2FamilyOp, sym2DiffOp]
    rw [hdq]
    dsimp only [gaussDiffOp]
    change algebraMap F (RatFunc F) lam / (z ^ 2 * (z - 1)) +
        algebraMap F (RatFunc F) (4 * γ₁ * γ₂ * (γ₁ + γ₂) - lam) / (z * (z - 1) ^ 2) -
      (4 * (algebraMap F (RatFunc F) (1 - α) / z +
          algebraMap F (RatFunc F) (γ₁ + γ₂ + 1 - (1 - α)) / (z - 1)) *
        (algebraMap F (RatFunc F) (γ₁ * γ₂) / (z * (z - 1))) +
        2 * (-algebraMap F (RatFunc F) (γ₁ * γ₂) * (2 * z - 1) / (z ^ 2 * (z - 1) ^ 2))) = _
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat]
    field_simp [hz, hz1]
    ring
  constructor
  · intro heq
    have hC0 : (fuchsianSym2FamilyOp α β γ₁ γ₂ lam).C -
        (sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α))).C = 0 :=
      sub_eq_zero.mpr (congrArg MonicOrder3DiffOp.C heq)
    rw [hC_diff, div_eq_zero_iff] at hC0
    rcases hC0 with hnum | hden
    · have hC_zero : algebraMap F (RatFunc F) (lam - 2 * γ₁ * γ₂ * (1 - 2 * α)) = 0 := by
        linear_combination -hnum
      have hinj : Function.Injective (algebraMap F (RatFunc F)) :=
        RingHom.injective (algebraMap F (RatFunc F))
      exact sub_eq_zero.mp (hinj (hC_zero.trans (map_zero (algebraMap F (RatFunc F))).symm))
    · exact absurd hden (mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero 2 hz1))
  · intro hlam
    ext
    · exact hA
    · exact hB
    · apply sub_eq_zero.mp
      rw [hC_diff, hlam, sub_self, map_zero, neg_zero, zero_div]

/-- **Theorem 4.8(c), parameter recovery and uniqueness**:
under $\alpha + \beta + \gamma_1 + \gamma_2 = 1$ over a field $F$ of characteristic zero, at
$\lambda_0 = 2\gamma_1\gamma_2(1 - 2\alpha)$ we have
$L_{\lambda_0} = \Sym^2(\mathrm{Gauss}(\gamma_1, \gamma_2; 1 - \alpha))$; and whenever
$L_\lambda = \Sym^2(\mathrm{Gauss}(a, b; c))$ for some $a, b, c \in F$, the Gauss parameters are
uniquely recovered (up to the upper-parameter symmetry $(a, b) \leftrightarrow (b, a)$) as
$c = 1 - \alpha$ and $(a, b) \in \{(\gamma_1, \gamma_2), (\gamma_2, \gamma_1)\}$. -/
theorem fuchsian_sym2_param_recovery {F : Type*} [Field F] [CharZero F]
    (α β γ₁ γ₂ : F) (hfuchs : α + β + γ₁ + γ₂ = 1) :
    fuchsianSym2FamilyOp α β γ₁ γ₂ (2 * γ₁ * γ₂ * (1 - 2 * α)) =
        sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α)) ∧
      ∀ lam a b c : F,
        fuchsianSym2FamilyOp α β γ₁ γ₂ lam = sym2DiffOp (gaussDiffOp a b c) →
          c = 1 - α ∧ ((a = γ₁ ∧ b = γ₂) ∨ (a = γ₂ ∧ b = γ₁)) := by
  have hcanon0 : fuchsianSym2FamilyOp α β γ₁ γ₂ (2 * γ₁ * γ₂ * (1 - 2 * α)) =
      sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α)) :=
    (fuchsian_sym2_eq_canonical_gauss_iff α β γ₁ γ₂ _ hfuchs).mpr rfl
  refine ⟨hcanon0, fun lam a b c heq ↦ ?_⟩
  let z : RatFunc F := algebraMap F[X] (RatFunc F) Polynomial.X
  have hz : z ≠ 0 := RatFunc.algebraMap_ne_zero Polynomial.X_ne_zero
  have hz1 : z - 1 ≠ 0 := by
    have hX1 : (Polynomial.X - 1 : F[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hmap : algebraMap F[X] (RatFunc F) (Polynomial.X - 1) = z - 1 := by simp [z]
    rw [← hmap]
    exact RatFunc.algebraMap_ne_zero hX1
  have hz_z1 : z * (z - 1) ≠ 0 := mul_ne_zero hz hz1
  have hmapC : ∀ r : F,
      algebraMap F[X] (RatFunc F) (Polynomial.C r) = algebraMap F (RatFunc F) r := fun r ↦ by
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
  have hA_eq := congrArg MonicOrder3DiffOp.A heq
  have hA_poly :
      Polynomial.C (3 - 3 * α) * (X - 1) + Polynomial.C (3 - 3 * β) * X =
        Polynomial.C (3 * c) * (X - 1) + Polynomial.C (3 * (a + b + 1 - c)) * X := by
    apply RatFunc.algebraMap_injective F
    dsimp only [fuchsianSym2FamilyOp, sym2DiffOp, gaussDiffOp] at hA_eq
    change algebraMap F (RatFunc F) (3 - 3 * α) / z +
        algebraMap F (RatFunc F) (3 - 3 * β) / (z - 1) =
      3 * (algebraMap F (RatFunc F) c / z +
        algebraMap F (RatFunc F) (a + b + 1 - c) / (z - 1)) at hA_eq
    have hmul := congrArg (fun w ↦ w * (z * (z - 1))) hA_eq
    field_simp [hz, hz1] at hmul
    simp only [map_add, map_mul, map_sub, map_one, map_ofNat, hmapC] at hmul ⊢
    dsimp only [z] at hmul
    linear_combination hmul
  have hev0 := congrArg (Polynomial.eval 0) hA_poly
  have hev1 := congrArg (Polynomial.eval 1) hA_poly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, mul_zero, add_zero, zero_sub,
    sub_self, zero_add, mul_one, mul_neg] at hev0 hev1
  have hc : c = 1 - α := by linear_combination (1 / 3 : F) * hev0
  have hab_sum : a + b = γ₁ + γ₂ := by linear_combination -(1 / 3 : F) * hev1 + hc - hfuchs
  have hp_eq : (gaussDiffOp a b c).p = (gaussDiffOp γ₁ γ₂ (1 - α)).p := by
    simp only [gaussDiffOp, hc, hab_sum]
  have hB_lam_indep : (fuchsianSym2FamilyOp α β γ₁ γ₂ lam).B =
      (fuchsianSym2FamilyOp α β γ₁ γ₂ (2 * γ₁ * γ₂ * (1 - 2 * α))).B := rfl
  have hB_canon : (fuchsianSym2FamilyOp α β γ₁ γ₂ lam).B =
      (sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α))).B :=
    hB_lam_indep.trans (congrArg MonicOrder3DiffOp.B hcanon0)
  have hB_both : (sym2DiffOp (gaussDiffOp a b c)).B =
      (sym2DiffOp (gaussDiffOp γ₁ γ₂ (1 - α))).B :=
    (congrArg MonicOrder3DiffOp.B heq).symm.trans hB_canon
  dsimp only [sym2DiffOp] at hB_both
  rw [hp_eq] at hB_both
  have hq4 : 4 * (gaussDiffOp a b c).q = 4 * (gaussDiffOp γ₁ γ₂ (1 - α)).q := by
    linear_combination hB_both
  have hab_mul : a * b = γ₁ * γ₂ := by
    dsimp only [gaussDiffOp] at hq4
    change 4 * (algebraMap F (RatFunc F) (a * b) / (z * (z - 1))) =
      4 * (algebraMap F (RatFunc F) (γ₁ * γ₂) / (z * (z - 1))) at hq4
    have hmul := congrArg (fun w ↦ w * (z * (z - 1))) hq4
    rw [mul_assoc, div_mul_cancel₀ _ hz_z1, mul_assoc, div_mul_cancel₀ _ hz_z1,
      ← map_ofNat (algebraMap F (RatFunc F)) 4, ← map_mul, ← map_mul] at hmul
    have h4 := RingHom.injective (algebraMap F (RatFunc F)) hmul
    linear_combination (1 / 4 : F) * h4
  have hprod : (a - γ₁) * (a - γ₂) = 0 := by
    linear_combination a * hab_sum - hab_mul
  rcases mul_eq_zero.mp hprod with ha1 | ha2
  · have ha : a = γ₁ := sub_eq_zero.mp ha1
    exact ⟨hc, Or.inl ⟨ha, by linear_combination hab_sum - ha⟩⟩
  · have ha : a = γ₂ := sub_eq_zero.mp ha2
    exact ⟨hc, Or.inr ⟨ha, by linear_combination hab_sum - ha⟩⟩

/-- **Theorem 4.8(b), $\Sym^2(\mathrm{Gauss})$ accessory locus**:
under $\alpha + \beta + \gamma_1 + \gamma_2 = 1$ over a field $F$ of characteristic zero, the
Fuchsian operator $L_\lambda$ is the symmetric square of *some* Gauss hypergeometric operator
$\mathrm{Gauss}(a, b; c)$ ($a, b, c \in F$) if and only if
$\lambda = \lambda_0 := 2\gamma_1\gamma_2(1 - 2\alpha)$. -/
theorem fuchsian_is_sym2_iff_accessory {F : Type*} [Field F] [CharZero F]
    (α β γ₁ γ₂ lam : F) (hfuchs : α + β + γ₁ + γ₂ = 1) :
    (∃ a b c : F, fuchsianSym2FamilyOp α β γ₁ γ₂ lam = sym2DiffOp (gaussDiffOp a b c)) ↔
      lam = 2 * γ₁ * γ₂ * (1 - 2 * α) := by
  constructor
  · rintro ⟨a, b, c, heq⟩
    have hrec := (fuchsian_sym2_param_recovery α β γ₁ γ₂ hfuchs).2 lam a b c heq
    have hgauss_eq : gaussDiffOp a b c = gaussDiffOp γ₁ γ₂ (1 - α) := by
      rcases hrec with ⟨hc, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
      · rw [hc, ha, hb]
      · rw [hc, ha, hb]
        ext
        · dsimp only [gaussDiffOp]; rw [add_comm γ₂ γ₁]
        · dsimp only [gaussDiffOp]; rw [mul_comm γ₂ γ₁]
    rw [hgauss_eq] at heq
    exact (fuchsian_sym2_eq_canonical_gauss_iff α β γ₁ γ₂ lam hfuchs).mp heq
  · intro hlam
    exact ⟨γ₁, γ₂, 1 - α,
      (fuchsian_sym2_eq_canonical_gauss_iff α β γ₁ γ₂ lam hfuchs).mpr hlam⟩

end InverseClassification

/-! ### 4. Verification on the Printed Kernels -/

section InverseCheck

/-- **Remark 4.9, first check**:
for the `A036917` Riemann scheme $(\alpha, \beta, \gamma_1, \gamma_2) = (0, 0, \tfrac{1}{2},
\tfrac{1}{2})$, the accessory criterion $\lambda_0 = 2\gamma_1\gamma_2(1 - 2\alpha)$ yields
$\lambda_0 = \tfrac{1}{2}$, and the Frobenius recurrence of $\widetilde L_{1/2}$ is
$n^3 g_n - \tfrac{1}{2}(2n - 1)(2n^2 - 2n + 1) g_{n - 1} + (n - 1)^3 g_{n - 2} = 0$, which under
$A_n = 16^n g_n$ reproduces the `A036917` recurrence. -/
theorem inverse_check_a036917 {F : Type*} [Field F] [CharZero F] (n : F) :
    let α : F := 0
    let γ₁ : F := 1 / 2
    let γ₂ : F := 1 / 2
    let lam₀ : F := 2 * γ₁ * γ₂ * (1 - 2 * α)
    let P₀ : F[X] := X * (X - C α) * (X - C (2 * α))
    let P₁ : F[X] := fuchsianSym2EulerP1 α γ₁ γ₂
    let P₂ : F[X] := (X + C (γ₁ + γ₂)) * (X + C (2 * γ₁)) * (X + C (2 * γ₂))
    lam₀ = 1 / 2 ∧
      P₀.eval n = n ^ 3 ∧
      (P₁ - C lam₀).eval (n - 1) = -(1 / 2 : F) * (2 * n - 1) * (2 * n ^ 2 - 2 * n + 1) ∧
      P₂.eval (n - 2) = (n - 1) ^ 3 := by
  intro α γ₁ γ₂ lam₀ P₀ P₁ P₂
  refine ⟨by dsimp [lam₀, α, γ₁, γ₂]; ring, ?_, ?_, ?_⟩
  · dsimp only [P₀, α]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  · dsimp only [P₁, lam₀, fuchsianSym2EulerP1, α, γ₁, γ₂]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  · dsimp only [P₂, γ₁, γ₂]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring

/-- **Remark 4.9, second check**:
for the Catalan Riemann scheme $(\alpha, \beta, \gamma_1, \gamma_2) = (-\tfrac{1}{2}, 0,
\tfrac{1}{2}, 1)$, the accessory criterion $\lambda_0 = 2\gamma_1\gamma_2(1 - 2\alpha)$ yields
$\lambda_0 = 2$ with recovered Gauss parameters $(a, b, c) = (\tfrac{1}{2}, 1, \tfrac{3}{2})$, and
the Frobenius recurrence of $\widetilde L_2$ reproduces the Catalan-kernel Gauss-square recurrence
$\tfrac{1}{2}\bigl(n(n + 1)(2n + 1) g_n - 4 n^3 g_{n - 1} + n(n - 1)(2n - 1) g_{n - 2}\bigr) = 0$.
-/
theorem inverse_check_catalan {F : Type*} [Field F] [CharZero F] (n : F) :
    let α : F := -(1 / 2)
    let γ₁ : F := 1 / 2
    let γ₂ : F := 1
    let lam₀ : F := 2 * γ₁ * γ₂ * (1 - 2 * α)
    let P₀ : F[X] := X * (X - C α) * (X - C (2 * α))
    let P₁ : F[X] := fuchsianSym2EulerP1 α γ₁ γ₂
    let P₂ : F[X] := (X + C (γ₁ + γ₂)) * (X + C (2 * γ₁)) * (X + C (2 * γ₂))
    lam₀ = 2 ∧
      (γ₁, γ₂, 1 - α) = (1 / 2, 1, 3 / 2) ∧
      P₀.eval n = (1 / 2 : F) * n * (n + 1) * (2 * n + 1) ∧
      (P₁ - C lam₀).eval (n - 1) = -2 * n ^ 3 ∧
      P₂.eval (n - 2) = (1 / 2 : F) * n * (n - 1) * (2 * n - 1) := by
  intro α γ₁ γ₂ lam₀ P₀ P₁ P₂
  refine ⟨by dsimp [lam₀, α, γ₁, γ₂]; ring,
    by dsimp [α, γ₁, γ₂]; norm_num, ?_, ?_, ?_⟩
  · dsimp only [P₀, α]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    ring
  · dsimp only [P₁, lam₀, fuchsianSym2EulerP1, α, γ₁, γ₂]
    simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C]
    ring
  · dsimp only [P₂, γ₁, γ₂]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    ring

end InverseCheck

end
end Papers.arxiv_2604_09723
