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

public import Papers.arxiv_2604_09723.BelyiScan

/-!
# Symmetric-Square Classification of the Belyi Scan Sequences

This module formalizes Section 5.3 of Alex Shvets,
*Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for Conservative Matrix
Fields* (`arXiv:2604.09723`), proving that every generating function
$A_r(x) = {}_2F_1(a, b; c; \phi_r(\lambda_r x))^2$ from Table 3 is a rational pullback of
$\Sym^2(\mathrm{Gauss}(a, b; c))$, falling into three differential order classes over
$\mathbb{Q}[x]$:

- **Class 1 (binomial collapse — rows `#5, #13`)**: annihilated by a nonzero polynomial ODE of
  order $1$ (`belyiScan_order_one_rows`).
- **Class 2 (quadratic algebraic — rows `#9, #11`)**: annihilated by a nonzero polynomial ODE
  of order at most $2$ (`belyiScan_order_le_two_rows`).
- **Class 3 (order-$3$ pullback cases — rows `#2, #3, #4, #10, #12, #14, #15`, and in fact all
  $11$ rows)**: annihilated by a nonzero polynomial ODE of order at most $3$
  (`belyiScan_order_le_three_rows`, `belyiScan_sym2_classification`).

## Main declarations

- `polyToPS`, `HasOrder1PolyODE`, `HasOrderLe2PolyODE`, `HasOrderLe3PolyODE`.
- `belyiScanSeries_eq_subst_sq`, `belyiScan_order_one_rows`, `belyiScan_order_le_two_rows`,
  `hasOrderLe3PolyODE_subst_rat`, `belyiScan_order_le_three_rows`,
  `belyiScan_sym2_classification`.

## Source correspondence

- `\label{prop:belyi-sym2}`: `belyiScanSeries_eq_subst_sq`, `belyiScan_order_one_rows`,
  `belyiScan_order_le_two_rows`, `belyiScan_order_le_three_rows`, `belyiScan_sym2_classification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

open scoped PowerSeries

/-! ### 1. Symmetric-Square Classification -/

section BelyiScanSym2Classification

/-- Embedding of a polynomial $p \in \mathbb{Q}[X]$ into formal power series
$\mathbb{Q}\llbracket X\rrbracket$ via $X \mapsto \mathrm{PowerSeries.X}$. -/
noncomputable def polyToPS (p : Polynomial ℚ) : PowerSeries ℚ :=
  Polynomial.aeval PowerSeries.X p

private theorem polyToPS_C (c : ℚ) : polyToPS (Polynomial.C c) = PowerSeries.C c :=
  Polynomial.aeval_C PowerSeries.X c

private theorem polyToPS_X : polyToPS Polynomial.X = PowerSeries.X :=
  Polynomial.aeval_X PowerSeries.X

private theorem coeff_polyToPS (p : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (polyToPS p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hadd : polyToPS (p + q) = polyToPS p + polyToPS q := map_add _ p q
    rw [hadd, map_add, Polynomial.coeff_add, ihp, ihq]
  | monomial k c =>
    simp only [polyToPS, Polynomial.aeval_monomial, Polynomial.coeff_monomial]
    change PowerSeries.coeff n (PowerSeries.C c * PowerSeries.X ^ k) = _
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
    by_cases h : n = k <;> simp [h]

theorem polyToPS_injective : Function.Injective polyToPS := by
  intro p q h
  ext n
  rw [← coeff_polyToPS p n, ← coeff_polyToPS q n, h]

theorem polyToPS_ne_zero_iff (p : Polynomial ℚ) : polyToPS p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro h hp; exact h (by simp [hp, polyToPS])
  · intro hp h; exact hp (polyToPS_injective (by simpa [polyToPS] using h))

theorem derivative_polyToPS (p : Polynomial ℚ) :
    d⁄dX (polyToPS p) = polyToPS (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hadd1 : polyToPS (p + q) = polyToPS p + polyToPS q := map_add _ p q
    have hadd2 : polyToPS (Polynomial.derivative (p + q)) =
        polyToPS (Polynomial.derivative p) + polyToPS (Polynomial.derivative q) := by
      rw [Polynomial.derivative_add]; exact map_add _ _ _
    rw [hadd1, hadd2, map_add, ihp, ihq]
  | monomial k c =>
    cases k with
    | zero =>
      have h0 : polyToPS (Polynomial.monomial 0 c) = PowerSeries.C c := by
        simp [polyToPS]
      have hd0 : Polynomial.derivative (Polynomial.monomial 0 c) = 0 := by
        rw [Polynomial.derivative_monomial]; simp
      rw [h0, hd0, PowerSeries.derivative_C]
      simp [polyToPS]
    | succ k =>
      have h1 : polyToPS (Polynomial.monomial (k + 1) c) =
          PowerSeries.C c * PowerSeries.X ^ (k + 1) := by
        simp [polyToPS, Polynomial.aeval_monomial]
      have h2 : polyToPS (Polynomial.derivative (Polynomial.monomial (k + 1) c)) =
          PowerSeries.C (c * ((k : ℚ) + 1)) * PowerSeries.X ^ k := by
        rw [Polynomial.derivative_monomial, Nat.add_sub_cancel]
        simp [polyToPS, Polynomial.aeval_monomial]
      rw [h1, h2, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero, PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_natCast,
        map_one]
      ring

/-- Predicate asserting that $A \in \mathbb{Q}\llbracket X\rrbracket$ is annihilated by a nonzero
first-order linear differential operator with polynomial coefficients:
$q_1(X) A'(X) + q_0(X) A(X) = 0$ with $q_1 \ne 0$. -/
def HasOrder1PolyODE (A : PowerSeries ℚ) : Prop :=
  ∃ q₁ q₀ : Polynomial ℚ, q₁ ≠ 0 ∧ polyToPS q₁ * (d⁄dX A) + polyToPS q₀ * A = 0

/-- Predicate asserting that $A \in \mathbb{Q}\llbracket X\rrbracket$ is annihilated by a nonzero
linear differential operator of order at most $2$ with polynomial coefficients. -/
def HasOrderLe2PolyODE (A : PowerSeries ℚ) : Prop :=
  ∃ q₂ q₁ q₀ : Polynomial ℚ, q₂ ≠ 0 ∧
    polyToPS q₂ * (d⁄dX (d⁄dX A)) + polyToPS q₁ * (d⁄dX A) + polyToPS q₀ * A = 0

/-- Predicate asserting that $A \in \mathbb{Q}\llbracket X\rrbracket$ is annihilated by a nonzero
linear differential operator of order at most $3$ with polynomial coefficients. -/
def HasOrderLe3PolyODE (A : PowerSeries ℚ) : Prop :=
  ∃ q₃ q₂ q₁ q₀ : Polynomial ℚ, q₃ ≠ 0 ∧
    polyToPS q₃ * (d⁄dX (d⁄dX (d⁄dX A))) + polyToPS q₂ * (d⁄dX (d⁄dX A)) +
      polyToPS q₁ * (d⁄dX A) + polyToPS q₀ * A = 0

theorem HasOrder1PolyODE.to_orderLe2 {A : PowerSeries ℚ} (h : HasOrder1PolyODE A) :
    HasOrderLe2PolyODE A := by
  rcases h with ⟨q₁, q₀, hq₁, hode⟩
  refine ⟨q₁, Polynomial.derivative q₁ + q₀, Polynomial.derivative q₀, hq₁, ?_⟩
  have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hode
  rw [map_add, map_zero, Derivation.leibniz, Derivation.leibniz,
    derivative_polyToPS, derivative_polyToPS] at hd
  simp only [smul_eq_mul] at hd
  have hq1_add : polyToPS (Polynomial.derivative q₁ + q₀) =
      polyToPS (Polynomial.derivative q₁) + polyToPS q₀ := map_add _ _ _
  rw [hq1_add]
  linear_combination hd

theorem HasOrderLe2PolyODE.to_orderLe3 {A : PowerSeries ℚ} (h : HasOrderLe2PolyODE A) :
    HasOrderLe3PolyODE A := by
  rcases h with ⟨q₂, q₁, q₀, hq₂, hode⟩
  refine ⟨q₂, Polynomial.derivative q₂ + q₁, Polynomial.derivative q₁ + q₀,
    Polynomial.derivative q₀, hq₂, ?_⟩
  have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hode
  rw [map_add, map_add, map_zero, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
    derivative_polyToPS, derivative_polyToPS, derivative_polyToPS] at hd
  simp only [smul_eq_mul] at hd
  have hq2_add : polyToPS (Polynomial.derivative q₂ + q₁) =
      polyToPS (Polynomial.derivative q₂) + polyToPS q₁ := map_add _ _ _
  have hq1_add : polyToPS (Polynomial.derivative q₁ + q₀) =
      polyToPS (Polynomial.derivative q₁) + polyToPS q₀ := map_add _ _ _
  rw [hq2_add, hq1_add]
  linear_combination hd

private theorem belyiScanSeries_eq (r : BelyiScanRowId) :
    belyiScanSeries r =
      let (a, b, c) := belyiScanParams r
      (PowerSeries.subst (belyiScanPullback r) (formalHypergeometric2F1 a b c)) ^ 2 := rfl

private theorem binomialNegSeries_eq (α : ℚ) :
    binomialNegSeries α = formalHypergeometric2F1 α (1 / 2) (1 / 2) := rfl

private theorem belyiScanParams_eq (r : BelyiScanRowId) :
    belyiScanParams r = match r with
      | .row2 => (1 / 2, 1 / 2, 2) | .row3 => (1 / 6, 2 / 3, 3 / 2)
      | .row4 => (1 / 3, 1 / 3, 1) | .row5 => (1 / 6, 1 / 2, 1 / 2)
      | .row9 => (1 / 4, 3 / 4, 1 / 2) | .row10 => (1 / 3, 2 / 3, 3 / 2)
      | .row11 => (1 / 4, 3 / 4, 3 / 2) | .row12 => (1 / 3, 2 / 3, 1)
      | .row13 => (1 / 3, 1 / 2, 1 / 2) | .row14 => (2 / 3, 2 / 3, 1)
      | .row15 => (1 / 2, 1 / 2, 1) := rfl

private theorem belyiScanParams_row5 : belyiScanParams .row5 = (1 / 6, 1 / 2, 1 / 2) := rfl
private theorem belyiScanParams_row9 : belyiScanParams .row9 = (1 / 4, 3 / 4, 1 / 2) := rfl
private theorem belyiScanParams_row11 : belyiScanParams .row11 = (1 / 4, 3 / 4, 3 / 2) := rfl
private theorem belyiScanParams_row13 : belyiScanParams .row13 = (1 / 3, 1 / 2, 1 / 2) := rfl

private theorem belyiScanPullback_row2 :
    belyiScanPullback .row2 = 16 * PowerSeries.X * invOneSubNatX 4 ^ 2 := rfl
private theorem belyiScanPullback_row9 :
    belyiScanPullback .row9 = 4 * PowerSeries.X * invOneSubNatX 1 ^ 2 := rfl
private theorem belyiScanPullback_row11 :
    belyiScanPullback .row11 = 108 * PowerSeries.X * invOneSubNatX 16 ^ 3 := rfl

private theorem chaundyVidunasPoly_eq {R : Type*} [CommRing R] (a b c : R) :
    chaundyVidunasPoly a b c =
      Polynomial.C 4 * Polynomial.X ^ 3 + Polynomial.C (6 * (a + b + c - 1)) * Polynomial.X ^ 2 +
        Polynomial.C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) *
          Polynomial.X + Polynomial.C (4 * a * b * (2 * c - 1)) := rfl

/-- Every row series $A_r(x)$ in Table 3 is the rational pullback along $\phi_r(\lambda_r x)$
of the symmetric-square generating function ${}_2F_1(a, b; c; z)^2$. -/
theorem belyiScanSeries_eq_subst_sq (r : BelyiScanRowId) :
    let (a, b, c) := belyiScanParams r
    belyiScanSeries r =
      PowerSeries.subst (belyiScanPullback r) ((formalHypergeometric2F1 a b c) ^ 2) := by
  rw [belyiScanSeries_eq]
  rcases belyiScanParams r with ⟨a, b, c⟩
  dsimp only
  rw [sq, sq, PowerSeries.subst_mul (ha := belyiScanPullback_hasSubst r)]

private theorem binomialNegSeries_coeff_succ (α : ℚ) (m : ℕ) :
    PowerSeries.coeff (m + 1) (binomialNegSeries α) =
      ((α + (m : ℚ)) / ((m : ℚ) + 1)) * PowerSeries.coeff m (binomialNegSeries α) := by
  rw [binomialNegSeries_eq, coeff_formalHypergeometric2F1, coeff_formalHypergeometric2F1]
  have h := mul_ordinaryHypergeometricCoefficient_succ α (1 / 2) (1 / 2) m (fun _ _ ↦ by positivity)
  have h12 : (1 / 2 : ℚ) + (m : ℚ) ≠ 0 := by positivity
  have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
  apply mul_left_cancel₀ (mul_ne_zero hm1 h12)
  calc ((m : ℚ) + 1) * ((1 / 2 : ℚ) + (m : ℚ)) *
        ordinaryHypergeometricCoefficient α (1 / 2) (1 / 2) (m + 1)
      = (α + (m : ℚ)) * ((1 / 2 : ℚ) + (m : ℚ)) *
          ordinaryHypergeometricCoefficient α (1 / 2) (1 / 2) m := h
    _ = ((m : ℚ) + 1) * ((1 / 2 : ℚ) + (m : ℚ)) *
          (((α + (m : ℚ)) / ((m : ℚ) + 1)) *
            ordinaryHypergeometricCoefficient α (1 / 2) (1 / 2) m) := by
        field_simp [h12, hm1]

private theorem binomialNegSeries_ode (α : ℚ) :
    (1 - PowerSeries.X) * (d⁄dX (binomialNegSeries α)) =
      PowerSeries.C α * binomialNegSeries α := by
  ext n
  rw [sub_mul, one_mul, PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp only [map_sub, PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_derivative,
      Nat.cast_zero, zero_add, mul_one, binomialNegSeries_coeff_succ]
    ring
  | succ m =>
    rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
      PowerSeries.coeff_derivative, binomialNegSeries_coeff_succ]
    push_cast
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    field_simp [hm1, hm2]
    ring

private theorem binomialNegSeries_sq (α : ℚ) :
    binomialNegSeries α ^ 2 = binomialNegSeries (2 * α) := by
  have hode2 : (1 - PowerSeries.X) * d⁄dX (binomialNegSeries α ^ 2) =
      PowerSeries.C (2 * α) * (binomialNegSeries α ^ 2) := by
    have hd : d⁄dX (binomialNegSeries α ^ 2) =
        2 * binomialNegSeries α * d⁄dX (binomialNegSeries α) := by
      rw [sq, Derivation.leibniz, smul_eq_mul, two_mul]; ring
    rw [hd]
    calc (1 - PowerSeries.X) * (2 * binomialNegSeries α * d⁄dX (binomialNegSeries α))
        = 2 * binomialNegSeries α * ((1 - PowerSeries.X) * d⁄dX (binomialNegSeries α)) := by ring
      _ = 2 * binomialNegSeries α * (PowerSeries.C α * binomialNegSeries α) := by
          rw [binomialNegSeries_ode]
      _ = PowerSeries.C (2 * α) * (binomialNegSeries α ^ 2) := by
          have hc : PowerSeries.C (2 * α) = 2 * PowerSeries.C α := by
            rw [map_mul]; rfl
          rw [hc, sq]; ring
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [sq, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        binomialNegSeries_eq, binomialNegSeries_eq, constantCoeff_formalHypergeometric2F1,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalHypergeometric2F1,
        mul_one]
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff m) hode2
      have h2 := congrArg (PowerSeries.coeff m) (binomialNegSeries_ode (2 * α))
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_C_mul] at h1 h2
      cases m with
      | zero =>
        simp only [PowerSeries.coeff_zero_X_mul, sub_zero, PowerSeries.coeff_derivative,
          Nat.cast_zero, zero_add, mul_one] at h1 h2
        have h0 := ih 0 (by omega)
        rw [h0] at h1
        linarith
      | succ k =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.coeff_derivative] at h1 h2
        have hk1 := ih (k + 1) (by omega)
        rw [hk1] at h1
        have hk2 : ((k + 1 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        apply mul_left_cancel₀ hk2
        push_cast at h1 h2 ⊢
        linear_combination h1 - h2

private theorem centralBinom_div_four_pow (m : ℕ) :
    (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m =
      (ascPochhammer ℚ m).eval (1 / 2) / (m.factorial : ℚ) := by
  induction m with
  | zero => simp [Nat.centralBinom]
  | succ m ih =>
    have hcb : (Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1) =
        2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
      have h1 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) = (2 * m + 1) * Nat.choose (2 * m) m := by
        rw [mul_comm]; exact (Nat.add_one_mul_choose_eq (2 * m) m).symm
      have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
        rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
        congr 1; omega
      have h4 : Nat.centralBinom (m + 1) = 2 * Nat.choose (2 * m + 1) m := by
        have hcb0 : Nat.centralBinom (m + 1) = Nat.choose (2 * m + 1 + 1) (m + 1) := by
          dsimp only [Nat.centralBinom]; congr 1
        rw [hcb0, Nat.choose_succ_succ, hsymm]; ring
      have hnat : Nat.centralBinom (m + 1) * (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m := by
        dsimp only [Nat.centralBinom] at h4 ⊢
        rw [hsymm] at h1
        rw [h4]
        linarith
      exact_mod_cast hnat
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have h4m : (4 : ℚ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hfac_ne : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [ascPochhammer_succ_eval, hfac, pow_succ]
    apply mul_left_cancel₀ hm1
    calc ((m : ℚ) + 1) * ((Nat.centralBinom (m + 1) : ℚ) / ((4 : ℚ) ^ m * 4))
        = ((Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1)) / ((4 : ℚ) ^ m * 4) := by ring
      _ = (2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ)) / ((4 : ℚ) ^ m * 4) := by
          rw [hcb]
      _ = ((1 / 2 : ℚ) + (m : ℚ)) * ((Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m) := by
          field_simp [h4m]; ring
      _ = ((1 / 2 : ℚ) + (m : ℚ)) *
            ((ascPochhammer ℚ m).eval (1 / 2) / (m.factorial : ℚ)) := by rw [ih]
      _ = ((m : ℚ) + 1) *
            ((ascPochhammer ℚ m).eval (1 / 2) * (1 / 2 + (m : ℚ)) /
              (((m : ℚ) + 1) * (m.factorial : ℚ))) := by
          field_simp [hm1, hfac_ne]

private theorem derivative_invOneSubNatX (ν : ℕ) :
    (1 - (ν : PowerSeries ℚ) * PowerSeries.X) ^ 2 * (d⁄dX (invOneSubNatX ν)) =
      (ν : PowerSeries ℚ) := by
  have hinv := one_sub_nat_X_mul_invOneSubNatX ν
  have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hinv
  have hν : (ν : PowerSeries ℚ) = PowerSeries.C (ν : ℚ) := rfl
  have hd_lin : d⁄dX (1 - (ν : PowerSeries ℚ) * PowerSeries.X) = -(ν : PowerSeries ℚ) := by
    rw [map_sub, PowerSeries.derivative_one, hν, Derivation.leibniz, PowerSeries.derivative_C,
      PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero, zero_sub]
  rw [Derivation.leibniz, hd_lin, PowerSeries.derivative_one, smul_eq_mul, smul_eq_mul] at hd
  have hmul := congrArg ((1 - (ν : PowerSeries ℚ) * PowerSeries.X) * ·) hd
  calc (1 - (ν : PowerSeries ℚ) * PowerSeries.X) ^ 2 * d⁄dX (invOneSubNatX ν)
      = (1 - (ν : PowerSeries ℚ) * PowerSeries.X) *
            ((1 - (ν : PowerSeries ℚ) * PowerSeries.X) * d⁄dX (invOneSubNatX ν) +
              invOneSubNatX ν * -(ν : PowerSeries ℚ)) +
          ((1 - (ν : PowerSeries ℚ) * PowerSeries.X) * invOneSubNatX ν) * (ν : PowerSeries ℚ) := by
        ring
    _ = (1 - (ν : PowerSeries ℚ) * PowerSeries.X) * 0 + 1 * (ν : PowerSeries ℚ) := by
        rw [hmul, hinv]
    _ = (ν : PowerSeries ℚ) := by ring

private theorem belyiScan_row5_or_13_order1 (k : ℕ) :
    HasOrder1PolyODE
      (PowerSeries.subst (27 * PowerSeries.X * invOneSubNatX 4 ^ 3)
        (binomialNegSeries ((k : ℚ) / 3))) := by
  let u : PowerSeries ℚ := 27 * PowerSeries.X * invOneSubNatX 4 ^ 3
  let P : PowerSeries ℚ := 1 - 4 * PowerSeries.X
  let Q : PowerSeries ℚ :=
    1 - 39 * PowerSeries.X + 48 * PowerSeries.X ^ 2 - 64 * PowerSeries.X ^ 3
  let A : PowerSeries ℚ := PowerSeries.subst u (binomialNegSeries ((k : ℚ) / 3))
  have hu : PowerSeries.HasSubst u := belyiScanPullback_hasSubst .row5
  have hPinv : P * invOneSubNatX 4 = 1 := by
    simpa [P] using one_sub_nat_X_mul_invOneSubNatX 4
  have hPdu : P ^ 4 * d⁄dX u = 27 * (1 + 8 * PowerSeries.X) := by
    have hdinv : P ^ 2 * d⁄dX (invOneSubNatX 4) = 4 := by
      simpa [P] using derivative_invOneSubNatX 4
    have hdu : d⁄dX u =
        27 * invOneSubNatX 4 ^ 3 +
          27 * PowerSeries.X * (3 * invOneSubNatX 4 ^ 2 * d⁄dX (invOneSubNatX 4)) := by
      have h27 : (27 : PowerSeries ℚ) = PowerSeries.C 27 := rfl
      dsimp only [u]
      rw [h27, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C,
        PowerSeries.derivative_X, PowerSeries.derivative_pow]
      simp only [smul_eq_mul, Nat.cast_ofNat, mul_one, ← h27]
      ring
    rw [hdu]
    calc P ^ 4 * (27 * invOneSubNatX 4 ^ 3 +
            27 * PowerSeries.X * (3 * invOneSubNatX 4 ^ 2 * d⁄dX (invOneSubNatX 4)))
        = 27 * P * (P * invOneSubNatX 4) ^ 3 +
            81 * PowerSeries.X * (P * invOneSubNatX 4) ^ 2 * (P ^ 2 * d⁄dX (invOneSubNatX 4)) := by
          ring
      _ = 27 * P * 1 ^ 3 + 81 * PowerSeries.X * 1 ^ 2 * 4 := by
          rw [hPinv, hdinv]
      _ = 27 * (1 + 8 * PowerSeries.X) := by
          dsimp only [P]; ring
  have h1subu : P ^ 3 * (1 - u) = Q := by
    calc P ^ 3 * (1 - u)
        = P ^ 3 - 27 * PowerSeries.X * (P * invOneSubNatX 4) ^ 3 := by
          dsimp only [u]; ring
      _ = P ^ 3 - 27 * PowerSeries.X * 1 ^ 3 := by rw [hPinv]
      _ = Q := by dsimp only [P, Q]; ring
  have hBode : (1 - u) * PowerSeries.subst u (d⁄dX (binomialNegSeries ((k : ℚ) / 3))) =
      PowerSeries.C ((k : ℚ) / 3) * A := by
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    have hsub := congrArg (PowerSeries.subst u) (binomialNegSeries_ode ((k : ℚ) / 3))
    rw [PowerSeries.subst_mul (ha := hu), PowerSeries.subst_sub hu, hc1,
      PowerSeries.subst_C 1, PowerSeries.subst_X hu, PowerSeries.subst_mul (ha := hu),
      PowerSeries.subst_C ((k : ℚ) / 3), hc1m] at hsub
    exact hsub
  have hdA : d⁄dX A = PowerSeries.subst u (d⁄dX (binomialNegSeries ((k : ℚ) / 3))) * d⁄dX u :=
    derivative_subst hu _
  let q₁ : Polynomial ℚ :=
    (1 - Polynomial.C 4 * Polynomial.X) *
      (1 - Polynomial.C 39 * Polynomial.X + Polynomial.C 48 * Polynomial.X ^ 2 -
        Polynomial.C 64 * Polynomial.X ^ 3)
  let q₀ : Polynomial ℚ := -Polynomial.C (9 * (k : ℚ)) * (1 + Polynomial.C 8 * Polynomial.X)
  refine ⟨q₁, q₀, ?_, ?_⟩
  · intro hq0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) hq0
    simp [q₁] at hev
  · have hq1PS : polyToPS q₁ = P * Q := by
      dsimp only [q₁, P, Q]
      simp only [polyToPS, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C,
        Polynomial.aeval_X]
      rfl
    have hq0PS : polyToPS q₀ = -PowerSeries.C (9 * (k : ℚ)) * (1 + 8 * PowerSeries.X) := by
      dsimp only [q₀]
      simp only [polyToPS, map_add, map_mul, map_neg, map_one, Polynomial.aeval_C,
        Polynomial.aeval_X]
      rfl
    rw [hq1PS, hq0PS, hdA]
    have hk_eq : PowerSeries.C ((k : ℚ) / 3) * 27 = PowerSeries.C (9 * (k : ℚ)) := by
      change PowerSeries.C ((k : ℚ) / 3) * PowerSeries.C 27 = PowerSeries.C (9 * (k : ℚ))
      rw [← map_mul]; congr 1; ring
    calc P * Q * (PowerSeries.subst u (d⁄dX (binomialNegSeries ((k : ℚ) / 3))) * d⁄dX u) +
          -PowerSeries.C (9 * (k : ℚ)) * (1 + 8 * PowerSeries.X) * A
        = (P ^ 3 * (1 - u)) *
            PowerSeries.subst u (d⁄dX (binomialNegSeries ((k : ℚ) / 3))) * (P * d⁄dX u) -
            PowerSeries.C (9 * (k : ℚ)) * (1 + 8 * PowerSeries.X) * A := by
          rw [h1subu]; ring
      _ = ((1 - u) * PowerSeries.subst u (d⁄dX (binomialNegSeries ((k : ℚ) / 3)))) *
            (P ^ 4 * d⁄dX u) -
            PowerSeries.C (9 * (k : ℚ)) * (1 + 8 * PowerSeries.X) * A := by
          ring
      _ = (PowerSeries.C ((k : ℚ) / 3) * A) * (27 * (1 + 8 * PowerSeries.X)) -
            PowerSeries.C (9 * (k : ℚ)) * (1 + 8 * PowerSeries.X) * A := by
          rw [hBode, hPdu]
      _ = (PowerSeries.C ((k : ℚ) / 3) * 27 - PowerSeries.C (9 * (k : ℚ))) *
            (1 + 8 * PowerSeries.X) * A := by
          ring
      _ = 0 := by
          rw [hk_eq, sub_self, zero_mul, zero_mul]

/-- **Proposition 5.2 (Class 1 — binomial collapse)**: rows `#5` and `#13` admit nonzero
first-order linear differential operators with polynomial coefficients. -/
theorem belyiScan_order_one_rows (r : BelyiScanRowId) (hr : r = .row5 ∨ r = .row13) :
    HasOrder1PolyODE (belyiScanSeries r) := by
  rcases hr with rfl | rfl
  · have hsq : belyiScanSeries .row5 =
        PowerSeries.subst (27 * PowerSeries.X * invOneSubNatX 4 ^ 3)
          (binomialNegSeries ((1 : ℕ) / 3)) := by
      have hu5 := belyiScanPullback_hasSubst .row5
      rw [belyiScanSeries_eq, belyiScanParams_row5]
      dsimp only
      rw [sq, ← PowerSeries.subst_mul (ha := hu5), ← sq]
      change PowerSeries.subst (27 * PowerSeries.X * invOneSubNatX 4 ^ 3)
        (binomialNegSeries (1 / 6) ^ 2) = _
      rw [binomialNegSeries_sq, show 2 * (1 / 6 : ℚ) = ((1 : ℕ) : ℚ) / 3 by norm_num]
    rw [hsq]
    exact belyiScan_row5_or_13_order1 1
  · have hsq : belyiScanSeries .row13 =
        PowerSeries.subst (27 * PowerSeries.X * invOneSubNatX 4 ^ 3)
          (binomialNegSeries ((2 : ℕ) / 3)) := by
      have hu13 := belyiScanPullback_hasSubst .row13
      rw [belyiScanSeries_eq, belyiScanParams_row13]
      dsimp only
      rw [sq, ← PowerSeries.subst_mul (ha := hu13), ← sq]
      change PowerSeries.subst (27 * PowerSeries.X * invOneSubNatX 4 ^ 3)
        (binomialNegSeries (1 / 3) ^ 2) = _
      rw [binomialNegSeries_sq, show 2 * (1 / 3 : ℚ) = ((2 : ℕ) : ℚ) / 3 by norm_num]
    rw [hsq]
    exact belyiScan_row5_or_13_order1 2

/-- Algebraic elimination helper for Class 2: if $p B' + q B = 0$ with $p \ne 0$ and
$s := r - q \ne 0$, then $Y := p B' + r B = s B$ is annihilated by
$p s Y' - (p s' - q s) Y = 0$. -/
private theorem first_order_shift_annihilator {B : PowerSeries ℚ} {p q r : Polynomial ℚ}
    (hB : polyToPS p * (d⁄dX B) + polyToPS q * B = 0) :
    let Y := polyToPS p * (d⁄dX B) + polyToPS r * B
    let s := r - q
    polyToPS (p * s) * (d⁄dX Y) -
      polyToPS (p * Polynomial.derivative s - q * s) * Y = 0 := by
  intro Y s
  have hY : Y = polyToPS s * B := by
    have hsub : polyToPS s = polyToPS r - polyToPS q := map_sub _ r q
    calc Y = (polyToPS p * (d⁄dX B) + polyToPS q * B) + (polyToPS r - polyToPS q) * B := by
          dsimp only [Y]; ring
      _ = 0 + polyToPS s * B := by rw [hB, hsub]
      _ = polyToPS s * B := zero_add _
  have hdY : d⁄dX Y = polyToPS (Polynomial.derivative s) * B + polyToPS s * (d⁄dX B) := by
    rw [hY, Derivation.leibniz, derivative_polyToPS]
    simp only [smul_eq_mul]
    ring
  rw [hdY, hY]
  simp only [polyToPS, map_mul, map_sub]
  have hB' : polyToPS p * d⁄dX B = -(polyToPS q * B) :=
    add_eq_zero_iff_eq_neg.mp hB
  calc polyToPS p * polyToPS s *
        (polyToPS (Polynomial.derivative s) * B + polyToPS s * d⁄dX B) -
        (polyToPS p * polyToPS (Polynomial.derivative s) - polyToPS q * polyToPS s) *
        (polyToPS s * B)
      = polyToPS s ^ 2 * (polyToPS p * d⁄dX B) +
          polyToPS q * polyToPS s ^ 2 * B := by ring
    _ = polyToPS s ^ 2 * (-(polyToPS q * B)) +
          polyToPS q * polyToPS s ^ 2 * B := by rw [hB']
    _ = 0 := by ring

private theorem ascPochhammer_half_ne_zero (n : ℕ) :
    (ascPochhammer ℚ n).eval (1 / 2) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_ne_zero ih (by positivity)

private theorem belyiScan_row9_order_le2 : HasOrderLe2PolyODE (belyiScanSeries .row9) := by
  let u : PowerSeries ℚ := belyiScanPullback .row9
  let B₁ : PowerSeries ℚ := PowerSeries.subst u (invOneSubNatX 1)
  let B₂ : PowerSeries ℚ := PowerSeries.subst u (binomialNegSeries (1 / 2))
  have hu : PowerSeries.HasSubst u := belyiScanPullback_hasSubst .row9
  have hA9 : 2 * belyiScanSeries .row9 = B₁ + B₂ := by
    have hbin : binomialNegSeries (1 / 2) =
        PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m := by
      ext m
      rw [binomialNegSeries_eq, coeff_formalHypergeometric2F1, PowerSeries.coeff_mk,
        ordinaryHypergeometricCoefficient,
        mul_inv_cancel_right₀ (ascPochhammer_half_ne_zero m), inv_mul_eq_div]
      exact (centralBinom_div_four_pow m).symm
    dsimp only [B₁, B₂, u]
    rw [belyiScanSeries_eq, belyiScanParams_row9]
    dsimp only
    rw [sq, ← PowerSeries.subst_mul (ha := hu), ← sq, two_mul,
      ← PowerSeries.subst_add hu, ← two_mul, schwarz_row9_sq,
      PowerSeries.subst_add hu, hbin]
  let P1 : PowerSeries ℚ := 1 - PowerSeries.X
  let Q9 : PowerSeries ℚ := 1 - 6 * PowerSeries.X + PowerSeries.X ^ 2
  have hP1inv : P1 * invOneSubNatX 1 = 1 := by
    simpa [P1] using one_sub_nat_X_mul_invOneSubNatX 1
  have hP1du : P1 ^ 3 * d⁄dX u = 4 * (1 + PowerSeries.X) := by
    have hdinv : P1 ^ 2 * d⁄dX (invOneSubNatX 1) = 1 := by
      simpa [P1] using derivative_invOneSubNatX 1
    have hdu : d⁄dX u =
        4 * invOneSubNatX 1 ^ 2 +
          4 * PowerSeries.X * (2 * invOneSubNatX 1 * d⁄dX (invOneSubNatX 1)) := by
      have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
      dsimp only [u]
      rw [belyiScanPullback_row9, h4, Derivation.leibniz, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
      simp only [smul_eq_mul, Nat.cast_ofNat, mul_one, ← h4]
      ring
    rw [hdu]
    calc P1 ^ 3 * (4 * invOneSubNatX 1 ^ 2 +
            4 * PowerSeries.X * (2 * invOneSubNatX 1 * d⁄dX (invOneSubNatX 1)))
        = 4 * P1 * (P1 * invOneSubNatX 1) ^ 2 +
            8 * PowerSeries.X * (P1 * invOneSubNatX 1) * (P1 ^ 2 * d⁄dX (invOneSubNatX 1)) := by
          ring
      _ = 4 * P1 * 1 ^ 2 + 8 * PowerSeries.X * 1 * 1 := by rw [hP1inv, hdinv]
      _ = 4 * (1 + PowerSeries.X) := by dsimp only [P1]; ring
  have h1subu : P1 ^ 2 * (1 - u) = Q9 := by
    calc P1 ^ 2 * (1 - u)
        = P1 ^ 2 - 4 * PowerSeries.X * (P1 * invOneSubNatX 1) ^ 2 := by
          dsimp only [u]; rw [belyiScanPullback_row9]; ring
      _ = P1 ^ 2 - 4 * PowerSeries.X * 1 ^ 2 := by rw [hP1inv]
      _ = Q9 := by dsimp only [P1, Q9]; ring
  let p : Polynomial ℚ :=
    (1 - Polynomial.X) * (1 - Polynomial.C 6 * Polynomial.X + Polynomial.X ^ 2)
  let q₁ : Polynomial ℚ := -Polynomial.C 4 * (1 + Polynomial.X)
  let q₂ : Polynomial ℚ := -Polynomial.C 2 * (1 + Polynomial.X)
  have hpPS : polyToPS p = P1 * Q9 := by
    dsimp only [p, P1, Q9]
    simp only [polyToPS, map_add, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rfl
  have hq1PS : polyToPS q₁ = -4 * (1 + PowerSeries.X) := by
    dsimp only [q₁]
    simp only [polyToPS, map_add, map_mul, map_neg, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rfl
  have hq2PS : polyToPS q₂ = -2 * (1 + PowerSeries.X) := by
    dsimp only [q₂]
    simp only [polyToPS, map_add, map_mul, map_neg, map_one, Polynomial.aeval_C,
      Polynomial.aeval_X]
    rfl
  have hB₁_ode : polyToPS p * d⁄dX B₁ + polyToPS q₁ * B₁ = 0 := by
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hnat1 : ((1 : ℕ) : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    have hinv := congrArg (PowerSeries.subst u) (one_sub_nat_X_mul_invOneSubNatX 1)
    rw [PowerSeries.subst_mul (ha := hu), PowerSeries.subst_sub hu, hc1,
      PowerSeries.subst_C 1, PowerSeries.subst_mul (ha := hu), hnat1,
      PowerSeries.subst_C 1, PowerSeries.subst_X hu, hc1m, one_mul] at hinv
    have hinv' : (1 - u) * B₁ = 1 := hinv
    have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hinv'
    rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one,
      zero_sub, smul_eq_mul, smul_eq_mul] at hd
    have hB1' : (1 - u) * d⁄dX B₁ - B₁ * d⁄dX u = 0 := by
      linear_combination hd
    rw [hpPS, hq1PS]
    calc P1 * Q9 * d⁄dX B₁ + -4 * (1 + PowerSeries.X) * B₁
        = P1 * (P1 ^ 2 * (1 - u)) * d⁄dX B₁ - (P1 ^ 3 * d⁄dX u) * B₁ := by
          rw [← h1subu, hP1du]; ring
      _ = P1 ^ 3 * ((1 - u) * d⁄dX B₁ - B₁ * d⁄dX u) := by ring
      _ = 0 := by rw [hB1', mul_zero]
  have hB₂_ode : polyToPS p * d⁄dX B₂ + polyToPS q₂ * B₂ = 0 := by
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    have hsub := congrArg (PowerSeries.subst u) (binomialNegSeries_ode (1 / 2))
    rw [PowerSeries.subst_mul (ha := hu), PowerSeries.subst_sub hu, hc1,
      PowerSeries.subst_C 1, PowerSeries.subst_X hu, PowerSeries.subst_mul (ha := hu),
      PowerSeries.subst_C (1 / 2 : ℚ), hc1m] at hsub
    have hsub' : (1 - u) * PowerSeries.subst u (d⁄dX (binomialNegSeries (1 / 2))) =
        PowerSeries.C (1 / 2 : ℚ) * B₂ := hsub
    have hc2 : PowerSeries.C (1 / 2 : ℚ) * 4 = 2 := by
      change PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C 4 = PowerSeries.C 2
      rw [← map_mul]; norm_num
    rw [hpPS, hq2PS, derivative_subst hu]
    calc P1 * Q9 * (PowerSeries.subst u (d⁄dX (binomialNegSeries (1 / 2))) * d⁄dX u) +
          -2 * (1 + PowerSeries.X) * B₂
        = ((1 - u) * PowerSeries.subst u (d⁄dX (binomialNegSeries (1 / 2)))) *
            (P1 ^ 3 * d⁄dX u) - 2 * (1 + PowerSeries.X) * B₂ := by
          rw [← h1subu]; ring
      _ = (PowerSeries.C (1 / 2 : ℚ) * B₂) * (4 * (1 + PowerSeries.X)) -
            2 * (1 + PowerSeries.X) * B₂ := by rw [hsub', hP1du]
      _ = (PowerSeries.C (1 / 2 : ℚ) * 4 - 2) * (1 + PowerSeries.X) * B₂ := by ring
      _ = 0 := by rw [hc2, sub_self, zero_mul, zero_mul]
  let s : Polynomial ℚ := q₁ - q₂
  let r₂ : Polynomial ℚ := p * (p * s)
  let r₁ : Polynomial ℚ :=
    p * s * (Polynomial.derivative p + q₁) - p * (p * Polynomial.derivative s - q₂ * s)
  let r₀ : Polynomial ℚ :=
    p * s * Polynomial.derivative q₁ - (p * Polynomial.derivative s - q₂ * s) * q₁
  have hr₂_ne : r₂ ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [r₂, s, p, q₁, q₂] at hev
    norm_num at hev
  refine ⟨r₂, r₁, r₀, hr₂_ne, ?_⟩
  have hY1 : polyToPS p * d⁄dX B₁ + polyToPS q₁ * B₁ = 0 := hB₁_ode
  have hY1_d : polyToPS p * d⁄dX (d⁄dX B₁) +
      polyToPS (Polynomial.derivative p + q₁) * d⁄dX B₁ +
      polyToPS (Polynomial.derivative q₁) * B₁ = 0 := by
    have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hY1
    rw [map_add, map_zero, Derivation.leibniz, Derivation.leibniz,
      derivative_polyToPS, derivative_polyToPS] at hd
    simp only [smul_eq_mul] at hd
    have hp_add : polyToPS (Polynomial.derivative p + q₁) =
        polyToPS (Polynomial.derivative p) + polyToPS q₁ := map_add _ _ _
    rw [hp_add]
    linear_combination hd
  have hY2_raw := first_order_shift_annihilator (r := q₁) hB₂_ode
  dsimp only at hY2_raw
  have hdY2 : d⁄dX (polyToPS p * d⁄dX B₂ + polyToPS q₁ * B₂) =
      polyToPS p * d⁄dX (d⁄dX B₂) +
        polyToPS (Polynomial.derivative p + q₁) * d⁄dX B₂ +
        polyToPS (Polynomial.derivative q₁) * B₂ := by
    have hp_add : polyToPS (Polynomial.derivative p + q₁) =
        polyToPS (Polynomial.derivative p) + polyToPS q₁ := map_add _ _ _
    rw [hp_add, map_add, Derivation.leibniz, Derivation.leibniz, derivative_polyToPS,
      derivative_polyToPS, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    ring
  rw [hdY2] at hY2_raw
  have hY2 :
      polyToPS (p * s) *
          (polyToPS p * d⁄dX (d⁄dX B₂) +
            polyToPS (Polynomial.derivative p + q₁) * d⁄dX B₂ +
            polyToPS (Polynomial.derivative q₁) * B₂) -
        polyToPS (p * Polynomial.derivative s - q₂ * s) *
          (polyToPS p * d⁄dX B₂ + polyToPS q₁ * B₂) = 0 := hY2_raw
  have h2C : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  have hA9_d1 : 2 * d⁄dX (belyiScanSeries .row9) = d⁄dX B₁ + d⁄dX B₂ := by
    have h1 := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hA9
    rw [h2C, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, ← h2C, map_add] at h1
    exact h1
  have hA9_d2 : 2 * d⁄dX (d⁄dX (belyiScanSeries .row9)) = d⁄dX (d⁄dX B₁) + d⁄dX (d⁄dX B₂) := by
    have h2 := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hA9_d1
    rw [h2C, Derivation.leibniz, PowerSeries.derivative_C, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero, ← h2C, map_add] at h2
    exact h2
  have hcomb : 2 * (polyToPS r₂ * d⁄dX (d⁄dX (belyiScanSeries .row9)) +
      polyToPS r₁ * d⁄dX (belyiScanSeries .row9) + polyToPS r₀ * belyiScanSeries .row9) = 0 := by
    have h2d2 : polyToPS r₂ * (2 * d⁄dX (d⁄dX (belyiScanSeries .row9))) =
        polyToPS r₂ * (d⁄dX (d⁄dX B₁) + d⁄dX (d⁄dX B₂)) := by rw [hA9_d2]
    have h2d1 : polyToPS r₁ * (2 * d⁄dX (belyiScanSeries .row9)) =
        polyToPS r₁ * (d⁄dX B₁ + d⁄dX B₂) := by rw [hA9_d1]
    have h2d0 : polyToPS r₀ * (2 * belyiScanSeries .row9) = polyToPS r₀ * (B₁ + B₂) := by rw [hA9]
    have hps_id : ∀ (A : PowerSeries ℚ),
        polyToPS r₂ * d⁄dX (d⁄dX A) + polyToPS r₁ * d⁄dX A + polyToPS r₀ * A =
        polyToPS (p * s) * (polyToPS p * d⁄dX (d⁄dX A) +
          polyToPS (Polynomial.derivative p + q₁) * d⁄dX A +
          polyToPS (Polynomial.derivative q₁) * A) -
        polyToPS (p * Polynomial.derivative s - q₂ * s) *
          (polyToPS p * d⁄dX A + polyToPS q₁ * A) := by
      intro A
      dsimp only [r₂, r₁, r₀]
      simp only [polyToPS, map_mul, map_sub]
      ring
    calc 2 * (polyToPS r₂ * d⁄dX (d⁄dX (belyiScanSeries .row9)) +
            polyToPS r₁ * d⁄dX (belyiScanSeries .row9) + polyToPS r₀ * belyiScanSeries .row9)
        = polyToPS r₂ * (2 * d⁄dX (d⁄dX (belyiScanSeries .row9))) +
            polyToPS r₁ * (2 * d⁄dX (belyiScanSeries .row9)) +
            polyToPS r₀ * (2 * belyiScanSeries .row9) := by ring
      _ = (polyToPS r₂ * d⁄dX (d⁄dX B₁) + polyToPS r₁ * d⁄dX B₁ + polyToPS r₀ * B₁) +
            (polyToPS r₂ * d⁄dX (d⁄dX B₂) + polyToPS r₁ * d⁄dX B₂ + polyToPS r₀ * B₂) := by
          rw [h2d2, h2d1, h2d0]; ring
      _ = 0 := by rw [hps_id B₁, hps_id B₂, hY1_d, hY1, hY2]; ring
  have h2ne : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have h0' := congrArg (PowerSeries.coeff 0) h0
    rw [h2C, PowerSeries.coeff_zero_C, map_zero] at h0'
    norm_num at h0'
  exact (mul_eq_zero.mp hcomb).resolve_left h2ne

private theorem belyiScan_row11_order_le2 : HasOrderLe2PolyODE (belyiScanSeries .row11) := by
  let u : PowerSeries ℚ := belyiScanPullback .row11
  let B : PowerSeries ℚ := PowerSeries.subst u (binomialNegSeries (-1 / 2))
  have hu : PowerSeries.HasSubst u := belyiScanPullback_hasSubst .row11
  have hBsq : B ^ 2 = 1 - u := by
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    have hpoch_neg1 : ∀ k : ℕ, (ascPochhammer ℚ (k + 2)).eval (-1) = 0 := by
      intro k
      induction k with
      | zero =>
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        norm_num
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ih, zero_mul]
    have hbin : binomialNegSeries (-1 / 2) ^ 2 = 1 - PowerSeries.X := by
      rw [binomialNegSeries_sq]
      ext n
      rw [binomialNegSeries_eq, coeff_formalHypergeometric2F1, ordinaryHypergeometricCoefficient]
      cases n with
      | zero =>
        simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ m =>
        cases m with
        | zero =>
          simp; norm_num
        | succ k =>
          simp only [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X,
            Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.reduceEqDiff, sub_self]
          rw [show 2 * (-1 / 2 : ℚ) = -1 by norm_num, hpoch_neg1 k]
          ring
    dsimp only [B]
    rw [sq, ← PowerSeries.subst_mul (ha := hu), ← sq, hbin, PowerSeries.subst_sub hu,
      PowerSeries.subst_X hu, hc1, PowerSeries.subst_C 1, hc1m, ← hc1]
  have hA11_rel : 54 * PowerSeries.X * belyiScanSeries .row11 - (1 - 16 * PowerSeries.X) ^ 3 =
      -(1 - 16 * PowerSeries.X) ^ 3 * B := by
    let s16 : PowerSeries ℚ := 1 - 16 * PowerSeries.X
    have hs16inv : s16 * invOneSubNatX 16 = 1 := by
      simpa [s16] using one_sub_nat_X_mul_invOneSubNatX 16
    have hu_eq : s16 ^ 3 * u = 108 * PowerSeries.X := by
      calc s16 ^ 3 * u
          = 108 * PowerSeries.X * (s16 * invOneSubNatX 16) ^ 3 := by
            dsimp only [u]; rw [belyiScanPullback_row11]; ring
        _ = 108 * PowerSeries.X * 1 ^ 3 := by rw [hs16inv]
        _ = 108 * PowerSeries.X := by ring
    have hcat_id : ∀ m : ℕ,
        (catalanNum m : ℚ) / (4 : ℚ) ^ m =
          -2 * ((ascPochhammer ℚ (m + 1)).eval (-1 / 2) / ((m + 1).factorial : ℚ)) := by
      intro m
      have hcb := centralBinom_div_four_pow m
      have hcat : (catalanNum m : ℚ) * ((m : ℚ) + 1) = (Nat.centralBinom m : ℚ) := by
        have hd := Nat.succ_dvd_centralBinom m
        have heq := Nat.div_mul_cancel hd
        exact_mod_cast heq
      have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
      have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hfac_succ : ((m + 1).factorial : ℚ) = ((m : ℚ) + 1) * (m.factorial : ℚ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hpoch : (ascPochhammer ℚ (m + 1)).eval (-1 / 2) =
          (-1 / 2 : ℚ) * (ascPochhammer ℚ m).eval (1 / 2) := by
        rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
        norm_num
      rw [hfac_succ, hpoch]
      apply mul_left_cancel₀ hm1
      calc ((m : ℚ) + 1) * ((catalanNum m : ℚ) / (4 : ℚ) ^ m)
          = ((catalanNum m : ℚ) * ((m : ℚ) + 1)) / (4 : ℚ) ^ m := by ring
        _ = (Nat.centralBinom m : ℚ) / (4 : ℚ) ^ m := by rw [hcat]
        _ = (ascPochhammer ℚ m).eval (1 / 2) / (m.factorial : ℚ) := hcb
        _ = ((m : ℚ) + 1) *
              (-2 * ((-1 / 2 : ℚ) * (ascPochhammer ℚ m).eval (1 / 2) /
                (((m : ℚ) + 1) * (m.factorial : ℚ)))) := by
          field_simp [hm1, hfac]
    have hseries_rel : PowerSeries.X *
        (PowerSeries.mk fun m ↦ (catalanNum m : ℚ) / (4 : ℚ) ^ m) =
        2 * (1 - binomialNegSeries (-1 / 2)) := by
      ext n
      cases n with
      | zero =>
        rw [PowerSeries.coeff_zero_X_mul]
        change 0 = PowerSeries.coeff 0 (PowerSeries.C (2 : ℚ) * (1 - binomialNegSeries (-1 / 2)))
        rw [PowerSeries.coeff_C_mul, map_sub, binomialNegSeries_eq,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_formalHypergeometric2F1]
        simp
      | succ m =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
        change (catalanNum m : ℚ) / (4 : ℚ) ^ m =
          PowerSeries.coeff (m + 1) (PowerSeries.C (2 : ℚ) * (1 - binomialNegSeries (-1 / 2)))
        rw [PowerSeries.coeff_C_mul, map_sub, binomialNegSeries_eq, coeff_formalHypergeometric2F1,
          ordinaryHypergeometricCoefficient]
        simp only [PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, zero_sub]
        rw [hcat_id m, mul_inv_cancel_right₀ (ascPochhammer_half_ne_zero (m + 1))]
        ring
    have hsubst_rel := congrArg (PowerSeries.subst u) hseries_rel
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    have hc2m : MvPowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := rfl
    rw [PowerSeries.subst_mul (ha := hu), PowerSeries.subst_X hu, hc2,
      PowerSeries.subst_mul (ha := hu), PowerSeries.subst_C 2, PowerSeries.subst_sub hu,
      hc1, PowerSeries.subst_C 1, hc2m, hc1m] at hsubst_rel
    have hA11_def : belyiScanSeries .row11 =
        PowerSeries.subst u (PowerSeries.mk fun m ↦ (catalanNum m : ℚ) / (4 : ℚ) ^ m) := by
      rw [belyiScanSeries_eq, belyiScanParams_row11]
      dsimp only
      rw [sq, ← PowerSeries.subst_mul (ha := hu), ← sq, schwarz_row11_sq]
    rw [← hA11_def] at hsubst_rel
    have hmul := congrArg (s16 ^ 3 * ·) hsubst_rel
    have hc2_half : PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C 2 = 1 := by
      rw [← map_mul]; norm_num
    have hc54 : PowerSeries.C (1 / 2 : ℚ) * (108 * PowerSeries.X) = 54 * PowerSeries.X := by
      have h108 : (108 : PowerSeries ℚ) = PowerSeries.C 108 := rfl
      have h54 : (54 : PowerSeries ℚ) = PowerSeries.C 54 := rfl
      rw [h108, h54, ← mul_assoc, ← map_mul]; norm_num
    calc 54 * PowerSeries.X * belyiScanSeries .row11 - s16 ^ 3
        = PowerSeries.C (1 / 2 : ℚ) * ((s16 ^ 3 * u) * belyiScanSeries .row11) - s16 ^ 3 := by
          rw [hu_eq, ← mul_assoc, hc54]
      _ = PowerSeries.C (1 / 2 : ℚ) * (s16 ^ 3 * (u * belyiScanSeries .row11)) - s16 ^ 3 := by
          ring
      _ = PowerSeries.C (1 / 2 : ℚ) * (s16 ^ 3 * (2 * (1 - B))) - s16 ^ 3 := by rw [hmul]
      _ = (PowerSeries.C (1 / 2 : ℚ) * PowerSeries.C 2) * s16 ^ 3 * (1 - B) - s16 ^ 3 := by
          rw [hc2]; ring
      _ = -s16 ^ 3 * B := by rw [hc2_half]; ring
  let s16 : PowerSeries ℚ := 1 - 16 * PowerSeries.X
  let Q11 : PowerSeries ℚ := (1 - 16 * PowerSeries.X) ^ 3 - 108 * PowerSeries.X
  have hs16inv : s16 * invOneSubNatX 16 = 1 := by
    simpa [s16] using one_sub_nat_X_mul_invOneSubNatX 16
  have h1subu : s16 ^ 3 * (1 - u) = Q11 := by
    calc s16 ^ 3 * (1 - u)
        = s16 ^ 3 - 108 * PowerSeries.X * (s16 * invOneSubNatX 16) ^ 3 := by
          dsimp only [u]; rw [belyiScanPullback_row11]; ring
      _ = s16 ^ 3 - 108 * PowerSeries.X * 1 ^ 3 := by rw [hs16inv]
      _ = Q11 := by dsimp only [s16, Q11]; ring
  have hs16du : s16 ^ 4 * d⁄dX u = 108 * (1 + 32 * PowerSeries.X) := by
    have hdinv : s16 ^ 2 * d⁄dX (invOneSubNatX 16) = 16 := by
      simpa [s16] using derivative_invOneSubNatX 16
    have hdu : d⁄dX u =
        108 * invOneSubNatX 16 ^ 3 +
          108 * PowerSeries.X * (3 * invOneSubNatX 16 ^ 2 * d⁄dX (invOneSubNatX 16)) := by
      have h108 : (108 : PowerSeries ℚ) = PowerSeries.C 108 := rfl
      dsimp only [u]
      rw [belyiScanPullback_row11, h108, Derivation.leibniz, Derivation.leibniz,
        PowerSeries.derivative_C, PowerSeries.derivative_X, PowerSeries.derivative_pow]
      simp only [smul_eq_mul, Nat.cast_ofNat, mul_one, ← h108]
      ring
    rw [hdu]
    calc s16 ^ 4 * (108 * invOneSubNatX 16 ^ 3 +
            108 * PowerSeries.X * (3 * invOneSubNatX 16 ^ 2 * d⁄dX (invOneSubNatX 16)))
        = 108 * s16 * (s16 * invOneSubNatX 16) ^ 3 +
            324 * PowerSeries.X * (s16 * invOneSubNatX 16) ^ 2 *
              (s16 ^ 2 * d⁄dX (invOneSubNatX 16)) := by ring
      _ = 108 * s16 * 1 ^ 3 + 324 * PowerSeries.X * 1 ^ 2 * 16 := by rw [hs16inv, hdinv]
      _ = 108 * (1 + 32 * PowerSeries.X) := by dsimp only [s16]; ring
  let pB : Polynomial ℚ :=
    Polynomial.C 2 * (1 - Polynomial.C 16 * Polynomial.X) *
      ((1 - Polynomial.C 16 * Polynomial.X) ^ 3 - Polynomial.C 108 * Polynomial.X)
  let qB : Polynomial ℚ := Polynomial.C 108 * (1 + Polynomial.C 32 * Polynomial.X)
  have hB_ode : polyToPS pB * d⁄dX B + polyToPS qB * B = 0 := by
    have hc1 : (1 : PowerSeries ℚ) = PowerSeries.C 1 := rfl
    have hc1m : MvPowerSeries.C (1 : ℚ) = (1 : PowerSeries ℚ) := rfl
    have hsub := congrArg (PowerSeries.subst u) (binomialNegSeries_ode (-1 / 2))
    rw [PowerSeries.subst_mul (ha := hu), PowerSeries.subst_sub hu, hc1,
      PowerSeries.subst_C 1, PowerSeries.subst_X hu, PowerSeries.subst_mul (ha := hu),
      PowerSeries.subst_C (-1 / 2 : ℚ), hc1m] at hsub
    have hsub' : (1 - u) * PowerSeries.subst u (d⁄dX (binomialNegSeries (-1 / 2))) =
        PowerSeries.C (-1 / 2 : ℚ) * B := hsub
    have h216 : (216 : PowerSeries ℚ) = PowerSeries.C 216 := rfl
    have hm108 : (-108 : PowerSeries ℚ) = PowerSeries.C (-108) := by
      rw [map_neg]; rfl
    have hc2 : PowerSeries.C (-1 / 2 : ℚ) * 216 = -108 := by
      rw [h216, hm108, ← map_mul]; norm_num
    have hpBPS : polyToPS pB = 2 * s16 * Q11 := by
      dsimp only [pB, s16, Q11]
      simp only [polyToPS, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C,
        Polynomial.aeval_X]
      rfl
    have hqBPS : polyToPS qB = 108 * (1 + 32 * PowerSeries.X) := by
      dsimp only [qB]
      simp only [polyToPS, map_add, map_mul, map_one, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [hpBPS, hqBPS, derivative_subst hu]
    calc 2 * s16 * Q11 * (PowerSeries.subst u (d⁄dX (binomialNegSeries (-1 / 2))) * d⁄dX u) +
          108 * (1 + 32 * PowerSeries.X) * B
        = 2 * ((1 - u) * PowerSeries.subst u (d⁄dX (binomialNegSeries (-1 / 2)))) *
            (s16 ^ 4 * d⁄dX u) + 108 * (1 + 32 * PowerSeries.X) * B := by
          rw [← h1subu]; ring
      _ = 2 * (PowerSeries.C (-1 / 2 : ℚ) * B) * (108 * (1 + 32 * PowerSeries.X)) +
            108 * (1 + 32 * PowerSeries.X) * B := by rw [hsub', hs16du]
      _ = (PowerSeries.C (-1 / 2 : ℚ) * 216 + 108) * (1 + 32 * PowerSeries.X) * B := by ring
      _ = 0 := by rw [hc2]; ring
  let fPoly : Polynomial ℚ := (1 - Polynomial.C 16 * Polynomial.X) ^ 3
  let pF : Polynomial ℚ := pB * fPoly
  let qF : Polynomial ℚ := qB * fPoly - pB * Polynomial.derivative fPoly
  have hF_ode :
      polyToPS pF * d⁄dX (polyToPS fPoly * B) + polyToPS qF * (polyToPS fPoly * B) = 0 := by
    rw [Derivation.leibniz, derivative_polyToPS]
    simp only [pF, qF, polyToPS, map_mul, map_sub, smul_eq_mul]
    have hB' : polyToPS pB * d⁄dX B = -(polyToPS qB * B) :=
      add_eq_zero_iff_eq_neg.mp hB_ode
    calc polyToPS pB * polyToPS fPoly *
          (polyToPS fPoly * d⁄dX B + B * polyToPS (Polynomial.derivative fPoly)) +
          (polyToPS qB * polyToPS fPoly - polyToPS pB * polyToPS (Polynomial.derivative fPoly)) *
          (polyToPS fPoly * B)
        = polyToPS fPoly ^ 2 * (polyToPS pB * d⁄dX B) +
            polyToPS qB * polyToPS fPoly ^ 2 * B := by ring
      _ = polyToPS fPoly ^ 2 * (-(polyToPS qB * B)) +
            polyToPS qB * polyToPS fPoly ^ 2 * B := by rw [hB']
      _ = 0 := by ring
  let R : Polynomial ℚ := pF * Polynomial.derivative fPoly + qF * fPoly
  have hR_ne : R ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [R, pF, qF, fPoly, pB, qB, Polynomial.derivative_pow] at hev
  let gPoly : Polynomial ℚ := Polynomial.C 54 * Polynomial.X
  let L₁_1 : Polynomial ℚ := pF * gPoly
  let L₁_0 : Polynomial ℚ := pF * Polynomial.derivative gPoly + qF * gPoly
  have hL1 : polyToPS L₁_1 * d⁄dX (belyiScanSeries .row11) +
      polyToPS L₁_0 * belyiScanSeries .row11 = polyToPS R := by
    have hfPS : polyToPS fPoly = (1 - 16 * PowerSeries.X) ^ 3 := by
      dsimp only [fPoly]
      simp only [polyToPS, map_sub, map_mul, map_pow, map_one, Polynomial.aeval_C,
        Polynomial.aeval_X]
      rfl
    have hgPS : polyToPS gPoly = 54 * PowerSeries.X := by
      dsimp only [gPoly]
      simp only [polyToPS, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    have hrel : polyToPS gPoly * belyiScanSeries .row11 - polyToPS fPoly =
        -(polyToPS fPoly * B) := by
      rw [hfPS, hgPS, ← neg_mul]; exact hA11_rel
    have hdrel := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hrel
    rw [map_sub, map_neg, Derivation.leibniz, Derivation.leibniz, derivative_polyToPS,
      derivative_polyToPS] at hdrel
    simp only [smul_eq_mul] at hdrel
    have hcomb :
        polyToPS L₁_1 * d⁄dX (belyiScanSeries .row11) +
          polyToPS L₁_0 * belyiScanSeries .row11 - polyToPS R =
        polyToPS pF *
          (polyToPS gPoly * d⁄dX (belyiScanSeries .row11) +
            belyiScanSeries .row11 * polyToPS (Polynomial.derivative gPoly) -
            polyToPS (Polynomial.derivative fPoly)) +
          polyToPS qF * (polyToPS gPoly * belyiScanSeries .row11 - polyToPS fPoly) := by
      simp only [L₁_1, L₁_0, R, polyToPS, map_mul, map_add]; ring
    rw [hdrel, hrel] at hcomb
    have hzero : polyToPS L₁_1 * d⁄dX (belyiScanSeries .row11) +
        polyToPS L₁_0 * belyiScanSeries .row11 - polyToPS R = 0 := by
      calc polyToPS L₁_1 * d⁄dX (belyiScanSeries .row11) +
            polyToPS L₁_0 * belyiScanSeries .row11 - polyToPS R
          = -(polyToPS pF * d⁄dX (polyToPS fPoly * B) +
              polyToPS qF * (polyToPS fPoly * B)) := by
            rw [hcomb, Derivation.leibniz, derivative_polyToPS]
            simp only [smul_eq_mul]
            ring
        _ = -0 := by rw [hF_ode]
        _ = 0 := neg_zero
    exact sub_eq_zero.mp hzero
  let q₂ : Polynomial ℚ := R * L₁_1
  let q₁ : Polynomial ℚ := R * (Polynomial.derivative L₁_1 + L₁_0) - Polynomial.derivative R * L₁_1
  let q₀ : Polynomial ℚ := R * Polynomial.derivative L₁_0 - Polynomial.derivative R * L₁_0
  refine ⟨q₂, q₁, q₀, mul_ne_zero hR_ne ?_, ?_⟩
  · intro h0
    have hev := congrArg (Polynomial.eval (1 : ℚ)) h0
    simp [L₁_1, gPoly, pF, fPoly, pB] at hev
    norm_num at hev
  · have hdL1 := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hL1
    rw [map_add, Derivation.leibniz, Derivation.leibniz, derivative_polyToPS,
      derivative_polyToPS, derivative_polyToPS] at hdL1
    simp only [smul_eq_mul] at hdL1
    have hkill :
        polyToPS R * d⁄dX (polyToPS R) - polyToPS (Polynomial.derivative R) * polyToPS R = 0 := by
      rw [derivative_polyToPS]; ring
    calc polyToPS q₂ * d⁄dX (d⁄dX (belyiScanSeries .row11)) +
          polyToPS q₁ * d⁄dX (belyiScanSeries .row11) +
          polyToPS q₀ * belyiScanSeries .row11
        = polyToPS R *
            (polyToPS L₁_1 * d⁄dX (d⁄dX (belyiScanSeries .row11)) +
              d⁄dX (belyiScanSeries .row11) * polyToPS (Polynomial.derivative L₁_1) +
              (polyToPS L₁_0 * d⁄dX (belyiScanSeries .row11) +
                belyiScanSeries .row11 * polyToPS (Polynomial.derivative L₁_0))) -
            polyToPS (Polynomial.derivative R) *
              (polyToPS L₁_1 * d⁄dX (belyiScanSeries .row11) +
                polyToPS L₁_0 * belyiScanSeries .row11) := by
          simp only [q₂, q₁, q₀, polyToPS, map_mul, map_sub, map_add]; ring
      _ = polyToPS R * d⁄dX (polyToPS R) -
            polyToPS (Polynomial.derivative R) * polyToPS R := by
          rw [hdL1]; rw [hL1]; rw [derivative_polyToPS]
      _ = 0 := hkill

/-- **Proposition 5.2 (Class 2 — quadratic algebraic)**: rows `#9` and `#11` admit nonzero
linear differential operators of order at most $2$ with polynomial coefficients. -/
theorem belyiScan_order_le_two_rows (r : BelyiScanRowId) (hr : r = .row9 ∨ r = .row11) :
    HasOrderLe2PolyODE (belyiScanSeries r) := by
  rcases hr with rfl | rfl
  · exact belyiScan_row9_order_le2
  · exact belyiScan_row11_order_le2

private theorem polyToPS_subst_ne_zero {u : PowerSeries ℚ}
    (hu : PowerSeries.HasSubst u) (hdu : d⁄dX u ≠ 0) :
    ∀ {p : Polynomial ℚ}, p ≠ 0 → PowerSeries.subst u (polyToPS p) ≠ 0 := by
  intro p
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind d ih =>
    intro hp0 hsub0
    cases hd : d with
    | zero =>
      have hp_eq := Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hd)
      have hc0 : p.coeff 0 ≠ 0 := fun h ↦ hp0 (by rw [hp_eq, h, map_zero])
      rw [hp_eq, polyToPS_C] at hsub0
      change PowerSeries.subst u (PowerSeries.C (p.coeff 0)) = 0 at hsub0
      rw [PowerSeries.subst_C] at hsub0
      have h0 := congrArg (PowerSeries.coeff 0) hsub0
      change PowerSeries.coeff 0 (PowerSeries.C (p.coeff 0)) = 0 at h0
      rw [PowerSeries.coeff_zero_C] at h0
      exact hc0 h0
    | succ d' =>
      have hp_deg_ne : p.natDegree ≠ 0 := by omega
      have hdp_ne : Polynomial.derivative p ≠ 0 := by
        intro hdp0
        have hdeg0 := Polynomial.derivative_eq_zero.mp hdp0
        omega
      have hdp_deg : (Polynomial.derivative p).natDegree < d := by
        have hlt := Polynomial.natDegree_derivative_lt hp_deg_ne
        omega
      have hd_sub := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hsub0
      rw [derivative_subst hu, derivative_polyToPS, map_zero] at hd_sub
      have hsub_dp0 : PowerSeries.subst u (polyToPS (Polynomial.derivative p)) = 0 :=
        (mul_eq_zero.mp hd_sub).resolve_right hdu
      exact ih (Polynomial.derivative p).natDegree hdp_deg rfl hdp_ne hsub_dp0

/-- Homogenized polynomial substitution $D(X)^M p(N(X)/D(X)) \in \mathbb{Q}[X]$. -/
private noncomputable def polySubstScale (M : ℕ) (N D p : Polynomial ℚ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (M + 1), Polynomial.C (p.coeff k) * N ^ k * D ^ (M - k)

private theorem polyToPS_polySubstScale {u : PowerSeries ℚ}
    (hu : PowerSeries.HasSubst u) {N D : Polynomial ℚ}
    (hND : polyToPS D * u = polyToPS N) (M : ℕ) (p : Polynomial ℚ) (hp : p.natDegree ≤ M) :
    polyToPS (polySubstScale M N D p) = polyToPS D ^ M * PowerSeries.subst u (polyToPS p) := by
  have hp_sum : polyToPS p =
      ∑ k ∈ Finset.range (M + 1), PowerSeries.C (p.coeff k) * PowerSeries.X ^ k := by
    conv_lhs => rw [p.as_sum_range' (M + 1) (Nat.lt_succ_of_le hp)]
    rw [polyToPS]
    simp only [map_sum, Polynomial.aeval_monomial]
    rfl
  rw [hp_sum]
  have hsubst_sum :
      PowerSeries.subst u
          (∑ k ∈ Finset.range (M + 1), PowerSeries.C (p.coeff k) * PowerSeries.X ^ k) =
        ∑ k ∈ Finset.range (M + 1), PowerSeries.C (p.coeff k) * u ^ k := by
    induction M + 1 with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      ext k; simp [PowerSeries.coeff_subst' hu]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, PowerSeries.subst_add hu, ih,
        PowerSeries.subst_mul (ha := hu), PowerSeries.subst_C (p.coeff m),
        PowerSeries.subst_pow hu, PowerSeries.subst_X hu]
      rfl
  rw [hsubst_sum, Finset.mul_sum]
  dsimp only [polySubstScale]
  rw [polyToPS]
  simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hD_split : polyToPS D ^ M = polyToPS D ^ k * polyToPS D ^ (M - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkM]
  change PowerSeries.C (p.coeff k) * polyToPS N ^ k * polyToPS D ^ (M - k) =
    polyToPS D ^ M * (PowerSeries.C (p.coeff k) * u ^ k)
  calc PowerSeries.C (p.coeff k) * polyToPS N ^ k * polyToPS D ^ (M - k)
      = PowerSeries.C (p.coeff k) * (polyToPS D * u) ^ k * polyToPS D ^ (M - k) := by
        rw [hND]
    _ = (polyToPS D ^ k * polyToPS D ^ (M - k)) * (PowerSeries.C (p.coeff k) * u ^ k) := by
        rw [mul_pow]; ring
    _ = polyToPS D ^ M * (PowerSeries.C (p.coeff k) * u ^ k) := by
        rw [← hD_split]

/-- **Rational pullback of an order-$3$ polynomial ODE**:
if $g \in \mathbb{Q}\llbracket Z\rrbracket$ satisfies an order-$3$ polynomial ODE and
$u(X) \in \mathbb{Q}\llbracket X\rrbracket$ is a nonconstant rational power series
($u(0) = 0$, $D(X) u(X) = N(X)$ with $D \ne 0$ and $N' D - N D' \ne 0$), then
$g(u(X))$ satisfies a nonzero polynomial ODE of order at most $3$. -/
theorem hasOrderLe3PolyODE_subst_rat {g u : PowerSeries ℚ}
    (hg : HasOrderLe3PolyODE g) (hu : PowerSeries.HasSubst u)
    {N D : Polynomial ℚ} (hD : D ≠ 0)
    (hND : polyToPS D * u = polyToPS N)
    (hW1_ne : Polynomial.derivative N * D - N * Polynomial.derivative D ≠ 0) :
    HasOrderLe3PolyODE (PowerSeries.subst u g) := by
  rcases hg with ⟨Q₃, Q₂, Q₁, Q₀, hQ₃, hode⟩
  let A : PowerSeries ℚ := PowerSeries.subst u g
  let W₁ : Polynomial ℚ := Polynomial.derivative N * D - N * Polynomial.derivative D
  let W₂ : Polynomial ℚ :=
    Polynomial.derivative W₁ * D - Polynomial.C 2 * W₁ * Polynomial.derivative D
  let W₃ : Polynomial ℚ :=
    Polynomial.derivative W₂ * D - Polynomial.C 3 * W₂ * Polynomial.derivative D
  have hD_ps_ne : polyToPS D ≠ 0 := (polyToPS_ne_zero_iff D).mpr hD
  have hW1_ps_ne : polyToPS W₁ ≠ 0 := (polyToPS_ne_zero_iff W₁).mpr hW1_ne
  have hW1_ps : polyToPS W₁ =
      polyToPS (Polynomial.derivative N) * polyToPS D -
        polyToPS N * polyToPS (Polynomial.derivative D) := by
    dsimp only [W₁]
    simp only [polyToPS, map_sub, map_mul]
  have hW2_ps : polyToPS W₂ =
      polyToPS (Polynomial.derivative W₁) * polyToPS D -
        2 * polyToPS W₁ * polyToPS (Polynomial.derivative D) := by
    dsimp only [W₂]
    simp only [polyToPS, map_sub, map_mul, Polynomial.aeval_C]
    rfl
  have hW3_ps : polyToPS W₃ =
      polyToPS (Polynomial.derivative W₂) * polyToPS D -
        3 * polyToPS W₂ * polyToPS (Polynomial.derivative D) := by
    dsimp only [W₃]
    simp only [polyToPS, map_sub, map_mul, Polynomial.aeval_C]
    rfl
  have hDu1 : polyToPS D ^ 2 * d⁄dX u = polyToPS W₁ := by
    have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hND
    rw [Derivation.leibniz, derivative_polyToPS, derivative_polyToPS] at hd
    simp only [smul_eq_mul] at hd
    calc polyToPS D ^ 2 * d⁄dX u
        = polyToPS D * (polyToPS D * d⁄dX u + u * polyToPS (Polynomial.derivative D)) -
            (polyToPS D * u) * polyToPS (Polynomial.derivative D) := by ring
      _ = polyToPS D * polyToPS (Polynomial.derivative N) -
            polyToPS N * polyToPS (Polynomial.derivative D) := by rw [hd, hND]
      _ = polyToPS W₁ := by rw [hW1_ps]; ring
  have hdu_ne : d⁄dX u ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hDu1
    exact hW1_ps_ne hDu1.symm
  have hDu2 : polyToPS D ^ 3 * d⁄dX (d⁄dX u) = polyToPS W₂ := by
    have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hDu1
    rw [Derivation.leibniz, PowerSeries.derivative_pow, derivative_polyToPS,
      derivative_polyToPS] at hd
    simp only [smul_eq_mul, Nat.cast_ofNat] at hd
    calc polyToPS D ^ 3 * d⁄dX (d⁄dX u)
        = polyToPS D * (polyToPS D ^ 2 * d⁄dX (d⁄dX u) +
            d⁄dX u * (2 * polyToPS D ^ 1 * polyToPS (Polynomial.derivative D))) -
            2 * (polyToPS D ^ 2 * d⁄dX u) * polyToPS (Polynomial.derivative D) := by ring
      _ = polyToPS D * polyToPS (Polynomial.derivative W₁) -
            2 * polyToPS W₁ * polyToPS (Polynomial.derivative D) := by rw [hd, hDu1]
      _ = polyToPS W₂ := by rw [hW2_ps]; ring
  have hDu3 : polyToPS D ^ 4 * d⁄dX (d⁄dX (d⁄dX u)) = polyToPS W₃ := by
    have hd := congrArg (d⁄dX : PowerSeries ℚ → PowerSeries ℚ) hDu2
    rw [Derivation.leibniz, PowerSeries.derivative_pow, derivative_polyToPS,
      derivative_polyToPS] at hd
    simp only [smul_eq_mul, Nat.cast_ofNat] at hd
    calc polyToPS D ^ 4 * d⁄dX (d⁄dX (d⁄dX u))
        = polyToPS D * (polyToPS D ^ 3 * d⁄dX (d⁄dX (d⁄dX u)) +
            d⁄dX (d⁄dX u) * (3 * polyToPS D ^ 2 * polyToPS (Polynomial.derivative D))) -
            3 * (polyToPS D ^ 3 * d⁄dX (d⁄dX u)) * polyToPS (Polynomial.derivative D) := by ring
      _ = polyToPS D * polyToPS (Polynomial.derivative W₂) -
            3 * polyToPS W₂ * polyToPS (Polynomial.derivative D) := by rw [hd, hDu2]
      _ = polyToPS W₃ := by rw [hW3_ps]; ring
  let M : ℕ := max (max Q₃.natDegree Q₂.natDegree) (max Q₁.natDegree Q₀.natDegree)
  let S₃ : Polynomial ℚ := polySubstScale M N D Q₃
  let S₂ : Polynomial ℚ := polySubstScale M N D Q₂
  let S₁ : Polynomial ℚ := polySubstScale M N D Q₁
  let S₀ : Polynomial ℚ := polySubstScale M N D Q₀
  have hS₃_ps : polyToPS S₃ = polyToPS D ^ M * PowerSeries.subst u (polyToPS Q₃) :=
    polyToPS_polySubstScale hu hND M Q₃ (le_trans (le_max_left _ _) (le_max_left _ _))
  have hS₂_ps : polyToPS S₂ = polyToPS D ^ M * PowerSeries.subst u (polyToPS Q₂) :=
    polyToPS_polySubstScale hu hND M Q₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hS₁_ps : polyToPS S₁ = polyToPS D ^ M * PowerSeries.subst u (polyToPS Q₁) :=
    polyToPS_polySubstScale hu hND M Q₁ (le_trans (le_max_left _ _) (le_max_right _ _))
  have hS₀_ps : polyToPS S₀ = polyToPS D ^ M * PowerSeries.subst u (polyToPS Q₀) :=
    polyToPS_polySubstScale hu hND M Q₀ (le_trans (le_max_right _ _) (le_max_right _ _))
  have hS₃_ne : S₃ ≠ 0 := by
    intro h0
    have hps0 : polyToPS S₃ = 0 := by simp [h0, polyToPS]
    rw [hS₃_ps] at hps0
    rcases mul_eq_zero.mp hps0 with hDm | hQ3u
    · exact hD_ps_ne (by by_contra h0'; exact pow_ne_zero M h0' hDm)
    · exact polyToPS_subst_ne_zero hu hdu_ne hQ₃ hQ3u
  let R₃ : Polynomial ℚ := S₃ * W₁ ^ 2 * D ^ 6
  let R₂ : Polynomial ℚ :=
    -Polynomial.C 3 * S₃ * W₁ * W₂ * D ^ 5 + S₂ * W₁ ^ 3 * D ^ 4
  let R₁ : Polynomial ℚ :=
    S₃ * (Polynomial.C 3 * W₂ ^ 2 - W₁ * W₃) * D ^ 4 -
      S₂ * W₁ ^ 2 * W₂ * D ^ 3 + S₁ * W₁ ^ 4 * D ^ 2
  let R₀ : Polynomial ℚ := S₀ * W₁ ^ 5
  refine ⟨R₃, R₂, R₁, R₀, mul_ne_zero (mul_ne_zero hS₃_ne (pow_ne_zero 2 hW1_ne))
    (pow_ne_zero 6 hD), ?_⟩
  let g₁ : PowerSeries ℚ := PowerSeries.subst u (d⁄dX g)
  let g₂ : PowerSeries ℚ := PowerSeries.subst u (d⁄dX (d⁄dX g))
  let g₃ : PowerSeries ℚ := PowerSeries.subst u (d⁄dX (d⁄dX (d⁄dX g)))
  have hA1 : d⁄dX A = g₁ * d⁄dX u := derivative_subst hu g
  have hA2 : d⁄dX (d⁄dX A) = g₂ * (d⁄dX u) ^ 2 + g₁ * d⁄dX (d⁄dX u) := by
    rw [hA1, Derivation.leibniz, derivative_subst hu (d⁄dX g)]
    simp only [smul_eq_mul]
    ring
  have hA3 : d⁄dX (d⁄dX (d⁄dX A)) =
      g₃ * (d⁄dX u) ^ 3 + 3 * g₂ * d⁄dX u * d⁄dX (d⁄dX u) + g₁ * d⁄dX (d⁄dX (d⁄dX u)) := by
    rw [hA2, map_add, Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_pow,
      derivative_subst hu (d⁄dX (d⁄dX g)), derivative_subst hu (d⁄dX g)]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  have hsub0 : PowerSeries.subst u (0 : PowerSeries ℚ) = 0 := by
    ext k; simp [PowerSeries.coeff_subst' hu]
  have hsub_ode := congrArg (PowerSeries.subst u) hode
  simp only [PowerSeries.subst_add hu, PowerSeries.subst_mul (ha := hu), hsub0] at hsub_ode
  have hR3_ps : polyToPS R₃ = polyToPS S₃ * polyToPS W₁ ^ 2 * polyToPS D ^ 6 := by
    dsimp only [R₃]; simp only [polyToPS, map_mul, map_pow]
  have hR2_ps : polyToPS R₂ =
      -3 * polyToPS S₃ * polyToPS W₁ * polyToPS W₂ * polyToPS D ^ 5 +
        polyToPS S₂ * polyToPS W₁ ^ 3 * polyToPS D ^ 4 := by
    dsimp only [R₂]
    simp only [polyToPS, map_add, map_mul, map_pow, map_neg, map_ofNat]
  have hR1_ps : polyToPS R₁ =
      polyToPS S₃ * (3 * polyToPS W₂ ^ 2 - polyToPS W₁ * polyToPS W₃) * polyToPS D ^ 4 -
        polyToPS S₂ * polyToPS W₁ ^ 2 * polyToPS W₂ * polyToPS D ^ 3 +
        polyToPS S₁ * polyToPS W₁ ^ 4 * polyToPS D ^ 2 := by
    dsimp only [R₁]
    simp only [polyToPS, map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hR0_ps : polyToPS R₀ = polyToPS S₀ * polyToPS W₁ ^ 5 := by
    dsimp only [R₀]; simp only [polyToPS, map_mul, map_pow]
  have hcomb :
      polyToPS R₃ * d⁄dX (d⁄dX (d⁄dX A)) + polyToPS R₂ * d⁄dX (d⁄dX A) +
        polyToPS R₁ * d⁄dX A + polyToPS R₀ * A =
      (polyToPS D ^ 2 * d⁄dX u) ^ 5 *
        (polyToPS D ^ M *
          (PowerSeries.subst u (polyToPS Q₃) * g₃ +
            PowerSeries.subst u (polyToPS Q₂) * g₂ +
            PowerSeries.subst u (polyToPS Q₁) * g₁ +
            PowerSeries.subst u (polyToPS Q₀) * A)) := by
    rw [hA3, hA2, hA1, hR3_ps, hR2_ps, hR1_ps, hR0_ps,
      ← hDu1, ← hDu2, ← hDu3, hS₃_ps, hS₂_ps, hS₁_ps, hS₀_ps]
    ring
  rw [hcomb]
  have hsub_ode' :
      PowerSeries.subst u (polyToPS Q₃) * g₃ +
        PowerSeries.subst u (polyToPS Q₂) * g₂ +
        PowerSeries.subst u (polyToPS Q₁) * g₁ +
        PowerSeries.subst u (polyToPS Q₀) * A = 0 := hsub_ode
  rw [hsub_ode', mul_zero, mul_zero]

private theorem psTheta_two_eq (f : PowerSeries ℚ) :
    psTheta (psTheta f) = PowerSeries.X ^ 2 * d⁄dX (d⁄dX f) + PowerSeries.X * d⁄dX f := by
  rw [psTheta_def, psTheta_def, Derivation.leibniz, PowerSeries.derivative_X]
  simp only [smul_eq_mul]
  ring

private theorem psTheta_three_eq (f : PowerSeries ℚ) :
    psTheta (psTheta (psTheta f)) =
      PowerSeries.X ^ 3 * d⁄dX (d⁄dX (d⁄dX f)) +
        3 * PowerSeries.X ^ 2 * d⁄dX (d⁄dX f) + PowerSeries.X * d⁄dX f := by
  rw [psTheta_def, psTheta_two_eq, map_add, Derivation.leibniz, Derivation.leibniz,
    PowerSeries.derivative_pow, PowerSeries.derivative_X]
  simp only [smul_eq_mul, Nat.cast_ofNat]
  ring

private theorem chaundy_vidunas_hasOrderLe3PolyODE (a b c : ℚ) (hc : ∀ n : ℕ, c + (n : ℚ) ≠ 0) :
    HasOrderLe3PolyODE ((formalHypergeometric2F1 a b c) ^ 2) := by
  have hcv := chaundy_vidunas_euler_op a b c hc
  dsimp only at hcv
  set g := (formalHypergeometric2F1 a b c) ^ 2
  let P₀ : Polynomial ℚ :=
    Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C (c - 1)) *
      (Polynomial.X + Polynomial.C (2 * c - 2))
  let P₂ : Polynomial ℚ :=
    Polynomial.C 2 * (Polynomial.X + Polynomial.C (a + b)) *
      (Polynomial.X + Polynomial.C (2 * a)) * (Polynomial.X + Polynomial.C (2 * b))
  have hP₀_exp : P₀ = Polynomial.C 2 * Polynomial.X ^ 3 +
      Polynomial.C (6 * (c - 1)) * Polynomial.X ^ 2 +
      Polynomial.C (4 * (c - 1) ^ 2) * Polynomial.X := by
    dsimp only [P₀]; simp only [map_sub, map_mul, map_pow, map_one, map_ofNat]; ring
  have hP₂_exp : P₂ = Polynomial.C 2 * Polynomial.X ^ 3 +
      Polynomial.C (6 * (a + b)) * Polynomial.X ^ 2 +
      Polynomial.C (4 * (a ^ 2 + 4 * a * b + b ^ 2)) * Polynomial.X +
      Polynomial.C (8 * a * b * (a + b)) := by
    dsimp only [P₂]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have hev0 : evalPsTheta P₀ g =
      PowerSeries.C 2 * psTheta (psTheta (psTheta g)) +
        PowerSeries.C (6 * (c - 1)) * psTheta (psTheta g) +
        PowerSeries.C (4 * (c - 1) ^ 2) * psTheta g := by
    rw [hP₀_exp]
    simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow, evalPsTheta_X,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hevQ : evalPsTheta (chaundyVidunasPoly a b c) g =
      PowerSeries.C 4 * psTheta (psTheta (psTheta g)) +
        PowerSeries.C (6 * (a + b + c - 1)) * psTheta (psTheta g) +
        PowerSeries.C (2 * (4 * a * b + 4 * a * c + 4 * b * c - 3 * a - 3 * b - c + 1)) *
          psTheta g +
        PowerSeries.C (4 * a * b * (2 * c - 1)) * g := by
    rw [chaundyVidunasPoly_eq]
    simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow,
      evalPsTheta_X, evalPsTheta_C, Function.iterate_succ_apply', Function.iterate_zero_apply]
  have hev2 : evalPsTheta P₂ g =
      PowerSeries.C 2 * psTheta (psTheta (psTheta g)) +
        PowerSeries.C (6 * (a + b)) * psTheta (psTheta g) +
        PowerSeries.C (4 * (a ^ 2 + 4 * a * b + b ^ 2)) * psTheta g +
        PowerSeries.C (8 * a * b * (a + b)) * g := by
    rw [hP₂_exp]
    simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow, evalPsTheta_X, evalPsTheta_C,
      Function.iterate_succ_apply', Function.iterate_zero_apply]
  let Q₃ : Polynomial ℚ := Polynomial.C 2 * Polynomial.X ^ 3 * (1 - Polynomial.X) ^ 2
  let Q₂ : Polynomial ℚ :=
    Polynomial.C (6 * c) * Polynomial.X ^ 2 -
      Polynomial.C (6 * (a + b + c + 1)) * Polynomial.X ^ 3 +
      Polynomial.C (6 * (a + b + 1)) * Polynomial.X ^ 4
  let Q₁ : Polynomial ℚ :=
    Polynomial.C (2 * c * (2 * c - 1)) * Polynomial.X -
      Polynomial.C (2 * (4 * a * b + 4 * a * c + 4 * b * c + 2 * c)) * Polynomial.X ^ 2 +
      Polynomial.C (2 * (2 * a ^ 2 + 8 * a * b + 2 * b ^ 2 + 3 * a + 3 * b + 1)) *
        Polynomial.X ^ 3
  let Q₀ : Polynomial ℚ :=
    -Polynomial.C (4 * a * b * (2 * c - 1)) * Polynomial.X +
      Polynomial.C (8 * a * b * (a + b)) * Polynomial.X ^ 2
  refine ⟨Q₃, Q₂, Q₁, Q₀, ?_, ?_⟩
  · intro h0
    have hev := congrArg (Polynomial.eval (2 : ℚ)) h0
    simp [Q₃] at hev
    norm_num at hev
  · rw [hev0, hevQ, hev2, psTheta_three_eq, psTheta_two_eq, psTheta_def] at hcv
    have halg : algebraMap ℚ (PowerSeries ℚ) = PowerSeries.C := rfl
    dsimp only [Q₃, Q₂, Q₁, Q₀]
    rw [polyToPS, polyToPS, polyToPS, polyToPS]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Polynomial.aeval_C, Polynomial.aeval_X, halg] at hcv ⊢
    linear_combination hcv

private theorem hypergeometric3F2_half_hasOrderLe3PolyODE :
    HasOrderLe3PolyODE (formalHypergeometric3F2 ![1 / 2, 1 / 2, 1 / 2] ![1, 1]) := by
  have hode := hypergeometric3F2_half_ode
  dsimp only at hode
  set H := formalHypergeometric3F2 (![1 / 2, 1 / 2, 1 / 2] : Fin 3 → ℚ) ![1, 1]
  have hexp : ((2 * Polynomial.X + 1 : Polynomial ℚ) ^ 3) =
      Polynomial.C 8 * Polynomial.X ^ 3 + Polynomial.C 12 * Polynomial.X ^ 2 +
        Polynomial.C 6 * Polynomial.X + Polynomial.C 1 := by
    simp only [map_ofNat, map_one]; ring
  rw [hexp] at hode
  simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_X_pow, evalPsTheta_X, evalPsTheta_C,
    Function.iterate_succ_apply', Function.iterate_zero_apply] at hode
  rw [psTheta_three_eq, psTheta_two_eq, psTheta_def] at hode
  let Q₃ : Polynomial ℚ := Polynomial.C 8 * Polynomial.X ^ 3 * (1 - Polynomial.X)
  let Q₂ : Polynomial ℚ := Polynomial.C 24 * Polynomial.X ^ 2 - Polynomial.C 36 * Polynomial.X ^ 3
  let Q₁ : Polynomial ℚ := Polynomial.C 8 * Polynomial.X - Polynomial.C 26 * Polynomial.X ^ 2
  let Q₀ : Polynomial ℚ := -Polynomial.X
  refine ⟨Q₃, Q₂, Q₁, Q₀, ?_, ?_⟩
  · intro h0
    have hev := congrArg (Polynomial.eval (2 : ℚ)) h0
    simp [Q₃] at hev
    norm_num at hev
  · dsimp only [Q₃, Q₂, Q₁, Q₀]
    rw [polyToPS, polyToPS, polyToPS, polyToPS]
    simp only [map_sub, map_mul, map_pow, map_neg, map_one, map_ofNat,
      Polynomial.aeval_X] at hode ⊢
    linear_combination hode

/-- **Proposition 5.2 (Class 3 — order-$3$ pullback cases)**: every row of Table 3 (in particular
rows `#2, #3, #4, #10, #12, #14, #15`) admits a nonzero linear differential operator of order at
most $3$ with polynomial coefficients. -/
theorem belyiScan_order_le_three_rows (r : BelyiScanRowId) :
    HasOrderLe3PolyODE (belyiScanSeries r) := by
  have hc_pos : ∀ r' : BelyiScanRowId, ∀ n : ℕ, (belyiScanParams r').2.2 + (n : ℚ) ≠ 0 := by
    have hc0 : ∀ r' : BelyiScanRowId, (0 : ℚ) < (belyiScanParams r').2.2 := fun r' ↦ by
      rw [belyiScanParams_eq]; cases r' <;> norm_num
    intro r' n; linarith [hc0 r', Nat.cast_nonneg (α := ℚ) n]
  have h16 : polyToPS ((1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 2) *
      belyiScanPullback .row2 = polyToPS (Polynomial.C (16 : ℚ) * Polynomial.X) := by
    have hinv := one_sub_nat_X_mul_invOneSubNatX 4
    have h4 : ((4 : ℕ) : PowerSeries ℚ) = 4 := rfl
    rw [h4] at hinv; rw [polyToPS, polyToPS]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    calc (1 - 4 * PowerSeries.X) ^ 2 * belyiScanPullback .row2
        = 16 * PowerSeries.X * ((1 - 4 * PowerSeries.X) * invOneSubNatX 4) ^ 2 := by
          rw [belyiScanPullback_row2]; ring
      _ = 16 * PowerSeries.X * 1 ^ 2 := by rw [hinv]
      _ = 16 * PowerSeries.X := by ring
  have h27 : polyToPS ((1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 3) *
      (27 * PowerSeries.X * invOneSubNatX 4 ^ 3) =
      polyToPS (Polynomial.C (27 : ℚ) * Polynomial.X) := by
    have hinv := one_sub_nat_X_mul_invOneSubNatX 4
    have h4 : ((4 : ℕ) : PowerSeries ℚ) = 4 := rfl
    rw [h4] at hinv; rw [polyToPS, polyToPS]
    simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]
    calc (1 - 4 * PowerSeries.X) ^ 3 * (27 * PowerSeries.X * invOneSubNatX 4 ^ 3)
        = 27 * PowerSeries.X * ((1 - 4 * PowerSeries.X) * invOneSubNatX 4) ^ 3 := by ring
      _ = 27 * PowerSeries.X * 1 ^ 3 := by rw [hinv]
      _ = 27 * PowerSeries.X := by ring
  have hW16 : Polynomial.derivative (Polynomial.C (16 : ℚ) * Polynomial.X) *
      (1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 2 -
      (Polynomial.C (16 : ℚ) * Polynomial.X) *
        Polynomial.derivative ((1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 2) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [Polynomial.derivative_pow] at this
  have hW27 : Polynomial.derivative (Polynomial.C (27 : ℚ) * Polynomial.X) *
      (1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 3 -
      (Polynomial.C (27 : ℚ) * Polynomial.X) *
        Polynomial.derivative ((1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 3) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ℚ)) h0
    simp [Polynomial.derivative_pow] at this
  have hD16 : ((1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 2 : Polynomial ℚ) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ℚ)) h0; simp at this
  have hD27 : ((1 - Polynomial.C (4 : ℚ) * Polynomial.X) ^ 3 : Polynomial ℚ) ≠ 0 := by
    intro h0; have := congrArg (Polynomial.eval (0 : ℚ)) h0; simp at this
  have h27_case : ∀ r' : BelyiScanRowId,
      belyiScanPullback r' = 27 * PowerSeries.X * invOneSubNatX 4 ^ 3 →
      HasOrderLe3PolyODE (belyiScanSeries r') := by
    intro r' hr'
    have hsq := belyiScanSeries_eq_subst_sq r'
    rcases hp : belyiScanParams r' with ⟨a, b, c⟩
    have hc' : ∀ n : ℕ, c + (n : ℚ) ≠ 0 := fun n ↦ by have h := hc_pos r' n; rw [hp] at h; exact h
    rw [hp] at hsq; dsimp only at hsq; rw [hsq, hr']
    exact hasOrderLe3PolyODE_subst_rat (chaundy_vidunas_hasOrderLe3PolyODE a b c hc')
      (hr' ▸ belyiScanPullback_hasSubst r') hD27 h27 hW27
  cases r with
  | row5 => exact (belyiScan_order_one_rows .row5 (Or.inl rfl)).to_orderLe2.to_orderLe3
  | row13 => exact (belyiScan_order_one_rows .row13 (Or.inr rfl)).to_orderLe2.to_orderLe3
  | row9 => exact (belyiScan_order_le_two_rows .row9 (Or.inl rfl)).to_orderLe3
  | row11 => exact (belyiScan_order_le_two_rows .row11 (Or.inr rfl)).to_orderLe3
  | row2 =>
    have hsq := belyiScanSeries_eq_subst_sq .row2
    rcases hp : belyiScanParams .row2 with ⟨a, b, c⟩
    have hc' : ∀ n : ℕ, c + (n : ℚ) ≠ 0 := fun n ↦ by
      have h := hc_pos .row2 n; rw [hp] at h; exact h
    rw [hp] at hsq; dsimp only at hsq; rw [hsq]
    exact hasOrderLe3PolyODE_subst_rat (chaundy_vidunas_hasOrderLe3PolyODE a b c hc')
      (belyiScanPullback_hasSubst .row2) hD16 h16 hW16
  | row3 | row4 | row10 | row12 | row14 => exact h27_case _ rfl
  | row15 =>
    rw [belyiScanSeries_row15_eq_3F2]
    let N15 : Polynomial ℚ := Polynomial.C (64 : ℚ) * Polynomial.X *
      (1 - Polynomial.C (4 : ℚ) * Polynomial.X) * (1 - Polynomial.C (8 : ℚ) * Polynomial.X) ^ 2
    have hsub15 : PowerSeries.HasSubst
        (64 * PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X) ^ 2 :
          PowerSeries ℚ) := PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have hW15 : Polynomial.derivative N15 * (1 : Polynomial ℚ) -
        N15 * Polynomial.derivative (1 : Polynomial ℚ) ≠ 0 := by
      intro h0; have := congrArg (Polynomial.eval (0 : ℚ)) h0
      simp [N15, Polynomial.derivative_pow] at this
    have hND15 : polyToPS (1 : Polynomial ℚ) *
        (64 * PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 8 * PowerSeries.X) ^ 2 :
          PowerSeries ℚ) = polyToPS N15 := by
      dsimp only [N15]; rw [polyToPS, polyToPS]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_X]; ring
    exact hasOrderLe3PolyODE_subst_rat
      hypergeometric3F2_half_hasOrderLe3PolyODE hsub15 one_ne_zero hND15 hW15

/-- **Proposition 5.2**: full three-class $\Sym^2$-pullback
classification of the $11$ rows of Table 3. -/
theorem belyiScan_sym2_classification :
    (∀ r : BelyiScanRowId,
      let (a, b, c) := belyiScanParams r
      belyiScanSeries r =
        PowerSeries.subst (belyiScanPullback r) ((formalHypergeometric2F1 a b c) ^ 2)) ∧
    (∀ r ∈ ([.row5, .row13] : List BelyiScanRowId),
      HasOrder1PolyODE (belyiScanSeries r)) ∧
    (∀ r ∈ ([.row9, .row11] : List BelyiScanRowId),
      HasOrderLe2PolyODE (belyiScanSeries r)) ∧
    (∀ r ∈ ([.row2, .row3, .row4, .row10, .row12, .row14, .row15] : List BelyiScanRowId),
      HasOrderLe3PolyODE (belyiScanSeries r)) := by
  refine ⟨belyiScanSeries_eq_subst_sq, ?_, ?_, fun r _ ↦ belyiScan_order_le_three_rows r⟩
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact belyiScan_order_one_rows r hr
  · intro r hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact belyiScan_order_le_two_rows r hr

end BelyiScanSym2Classification
end Papers.arxiv_2604_09723
