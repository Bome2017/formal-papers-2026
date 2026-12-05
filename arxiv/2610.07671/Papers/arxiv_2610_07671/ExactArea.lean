module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Evan Conway and James Harbour,
"The Area Asymptotics of (sn,n)-Dyck Paths", arXiv:2610.07671 (v1),
https://arxiv.org/abs/2610.07671v1. Original paper copyright (c) 2026 Evan Conway
and James Harbour, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2610_07671.TouchpointDecomp

import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Generating Function Equations and Exact Total Area Formula

This module solves the generating-function recurrence from `TouchpointDecomp` and extracts the
exact closed-form formula for the total area $A^s_n$ of $(sn, n)$-Dyck paths in Evan Conway and
James Harbour, *The Area Asymptotics of $(sn, n)$-Dyck Paths* (`arXiv:2610.07671v1`, Section 4).

## Main declarations

- `Papers.arxiv_2610_07671.fussCatalanRealSeries`,
  `Papers.arxiv_2610_07671.fussDyckAreaSeries`,
  `Papers.arxiv_2610_07671.centralFussChooseSeries`: generating functions $F(z)$, $A(z)$, and
  $G(z)$ in `PowerSeries ℝ`.
- `Papers.arxiv_2610_07671.one_sub_X_mul_pow_mul_fussCatalanRealSeries`,
  `Papers.arxiv_2610_07671.one_sub_mul_derivative_fussCatalanRealSeries`: algebraic and
  differential identities $(1 - z F(z)^s) F(z) = 1$ and
  $(1 - (s + 1) z F(z)^s) F'(z) = F(z)^{s+1}$.
- `Papers.arxiv_2610_07671.fussDyckAreaSeries_eq_functional`,
  `Papers.arxiv_2610_07671.fussCatalanRealSeries_add_mul_derivative`,
  `Papers.arxiv_2610_07671.fussDyckAreaSeries_eq_half_sub_mul`: functional equations
  $A(z) = \frac{1}{2} s z F'(z)(F(z) + s z F'(z)) = \frac{1}{2}(G(z) - F(z)) G(z)$.
- `Papers.arxiv_2610_07671.choose_succ_mul_add_one`,
  `Papers.arxiv_2610_07671.coeff_fussCatalanRealSeries_mul_centralFussChooseSeries`: binomial
  absorption and the convolution identity
  $\sum_{k=0}^{n} F^s_k \binom{(s + 1)(n - k)}{n - k} = \binom{(s + 1)n + 1}{n}$.
- `Papers.arxiv_2610_07671.fussDyckTotalArea_eq`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_one_eq`: exact total area formula
  $$A^s_n = \frac{1}{2}\left(\sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}
    - \binom{(s + 1)n + 1}{n}\right)$$
  and its $s = 1$ specialization $A^1_n = \frac{1}{2}\left(4^n - \binom{2n + 1}{n}\right)$.

## Source correspondence

- Section 4.1:
  `Papers.arxiv_2610_07671.fussCatalanRealSeries`,
  `Papers.arxiv_2610_07671.fussDyckAreaSeries`,
  `Papers.arxiv_2610_07671.centralFussChooseSeries`,
  `Papers.arxiv_2610_07671.one_sub_X_mul_pow_mul_fussCatalanRealSeries`,
  `Papers.arxiv_2610_07671.one_sub_mul_derivative_fussCatalanRealSeries`,
  `Papers.arxiv_2610_07671.fussDyckAreaSeries_eq_functional`,
  `Papers.arxiv_2610_07671.fussCatalanRealSeries_add_mul_derivative`,
  `Papers.arxiv_2610_07671.fussDyckAreaSeries_eq_half_sub_mul`.
- Section 4.2:
  `Papers.arxiv_2610_07671.choose_succ_mul_add_one`,
  `Papers.arxiv_2610_07671.coeff_fussCatalanRealSeries_mul_centralFussChooseSeries`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_eq`,
  `Papers.arxiv_2610_07671.fussDyckTotalArea_one_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_07671

open PaperLib

/-! ### Generating series and differential identities for $F(z)$ -/

/-- Ordinary generating function $F(z) = \sum_{n=0}^{\infty} F^s_n z^n \in \mathbb{R}\llbracket X
\rrbracket$ of the Fuss--Catalan numbers. -/
noncomputable def fussCatalanRealSeries (s : ℕ) : PowerSeries ℝ :=
  PowerSeries.fussCatalanSeries s

/-- Definitional unfolding of `fussCatalanRealSeries`. -/
theorem fussCatalanRealSeries_def (s : ℕ) :
    fussCatalanRealSeries s = PowerSeries.fussCatalanSeries s := rfl

@[simp]
theorem coeff_fussCatalanRealSeries (s n : ℕ) :
    PowerSeries.coeff n (fussCatalanRealSeries s) = (Nat.fussCatalan s n : ℝ) := by
  simp [fussCatalanRealSeries_def, PowerSeries.fussCatalanSeries_def]

/-- Ordinary generating function $A(z) = \sum_{n=0}^{\infty} A^s_n z^n \in \mathbb{R}\llbracket X
\rrbracket$ of the total areas of $(sn, n)$-Dyck paths. -/
noncomputable def fussDyckAreaSeries (s : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ fussDyckTotalArea s n

/-- Definitional unfolding of `fussDyckAreaSeries`. -/
theorem fussDyckAreaSeries_def (s : ℕ) :
    fussDyckAreaSeries s = PowerSeries.mk fun n ↦ fussDyckTotalArea s n := rfl

@[simp]
theorem coeff_fussDyckAreaSeries (s n : ℕ) :
    PowerSeries.coeff n (fussDyckAreaSeries s) = fussDyckTotalArea s n :=
  PowerSeries.coeff_mk _ _

@[simp]
theorem constantCoeff_fussDyckAreaSeries (s : ℕ) :
    PowerSeries.constantCoeff (fussDyckAreaSeries s) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_fussDyckAreaSeries,
    fussDyckTotalArea_zero_right]

/-- Ordinary generating function $G(z) = \sum_{n=0}^{\infty} \binom{(s + 1)n}{n} z^n \in
\mathbb{R}\llbracket X \rrbracket$. -/
noncomputable def centralFussChooseSeries (s : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ (((s + 1) * n).choose n : ℝ)

/-- Definitional unfolding of `centralFussChooseSeries`. -/
theorem centralFussChooseSeries_def (s : ℕ) :
    centralFussChooseSeries s = PowerSeries.mk fun n ↦ (((s + 1) * n).choose n : ℝ) := rfl

@[simp]
theorem coeff_centralFussChooseSeries (s n : ℕ) :
    PowerSeries.coeff n (centralFussChooseSeries s) = (((s + 1) * n).choose n : ℝ) :=
  PowerSeries.coeff_mk _ _

/-- Functional equation $F(z) = 1 + z F(z)^{s+1}$ in `PowerSeries ℝ` (Equation
`eq:fz_identities`). -/
theorem fussCatalanRealSeries_eq (s : ℕ) :
    fussCatalanRealSeries s = 1 + PowerSeries.X * (fussCatalanRealSeries s) ^ (s + 1) :=
  PowerSeries.fussCatalanSeries_eq_one_add_X_mul_pow s

/-- Left-inverse form $(1 - z F(z)^s) F(z) = 1$ (Equation `eq:fz_consequences`). -/
theorem one_sub_X_mul_pow_mul_fussCatalanRealSeries (s : ℕ) :
    (1 - PowerSeries.X * (fussCatalanRealSeries s) ^ s) * fussCatalanRealSeries s = 1 := by
  have hF := fussCatalanRealSeries_eq s
  calc
    (1 - PowerSeries.X * (fussCatalanRealSeries s) ^ s) * fussCatalanRealSeries s
        = fussCatalanRealSeries s - PowerSeries.X * (fussCatalanRealSeries s) ^ (s + 1) := by
          rw [pow_succ]; ring
    _ = 1 := by linear_combination hF

/-- Differentiated functional equation $(1 - (s + 1) z F(z)^s) F'(z) = F(z)^{s+1}$ (Equations
`eq:fz_identities` and `eq:fz_consequences`). -/
theorem one_sub_mul_derivative_fussCatalanRealSeries (s : ℕ) :
    (1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * (fussCatalanRealSeries s) ^ s) *
      PowerSeries.derivative (fussCatalanRealSeries s) =
    (fussCatalanRealSeries s) ^ (s + 1) := by
  let F := fussCatalanRealSeries s
  have hF : F = 1 + PowerSeries.X * F ^ (s + 1) := fussCatalanRealSeries_eq s
  have hd : PowerSeries.derivative F =
      F ^ (s + 1) +
        PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s * PowerSeries.derivative F := by
    conv_lhs => rw [hF]
    rw [map_add, PowerSeries.derivative_one, zero_add, Derivation.leibniz,
      PowerSeries.derivative_X, PowerSeries.derivative_pow]
    simp only [smul_eq_mul, Nat.add_sub_cancel, mul_one, map_natCast]
    push_cast
    ring
  calc
    (1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * PowerSeries.derivative F
        = PowerSeries.derivative F -
            PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s *
              PowerSeries.derivative F := by ring
    _ = F ^ (s + 1) := by linear_combination hd

/-! ### Solving the generating-function equation for $A(z)$ -/

/-- Functional equation $A(z) = \frac{1}{2} s z F'(z) (F(z) + s z F'(z))$ in `PowerSeries ℝ`
(Equation `eq:functional_transformed1`). -/
theorem fussDyckAreaSeries_eq_functional (s : ℕ) :
    fussDyckAreaSeries s =
      PowerSeries.C (1 / 2 : ℝ) *
        (PowerSeries.C (s : ℝ) * PowerSeries.X * PowerSeries.derivative (fussCatalanRealSeries s) *
          (fussCatalanRealSeries s +
            PowerSeries.C (s : ℝ) * PowerSeries.X *
              PowerSeries.derivative (fussCatalanRealSeries s))) := by
  let F := fussCatalanRealSeries s
  let D := PowerSeries.derivative F
  let A := fussDyckAreaSeries s
  have hC_succ : PowerSeries.C ((s + 1 : ℕ) : ℝ) = PowerSeries.C (s : ℝ) + 1 := by
    push_cast; rw [map_add, map_one]
  have hC_prod : PowerSeries.C ((s : ℝ) / 2) * PowerSeries.C ((s + 1 : ℕ) : ℝ) =
      PowerSeries.C ((s : ℝ) * ((s : ℝ) + 1) / 2) := by
    rw [← map_mul]; congr 1; push_cast; ring
  have hC_half : PowerSeries.C ((s : ℝ) / 2) =
      PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (s : ℝ) := by
    rw [← map_mul]; congr 1; ring
  have hrec : A =
      PowerSeries.C ((s : ℝ) / 2) * (PowerSeries.X * F ^ (s + 1)) +
      PowerSeries.C ((s : ℝ) * ((s : ℝ) + 1) / 2) * (PowerSeries.X ^ 2 * D * F ^ s) +
      PowerSeries.C ((s + 1 : ℕ) : ℝ) * (PowerSeries.X * A * F ^ s) := by
    ext n
    rcases n with _ | n
    · simp only [A, coeff_fussDyckAreaSeries, fussDyckTotalArea_zero_right, map_add, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul, mul_zero]
      have h0 : PowerSeries.coeff 0 (PowerSeries.X ^ 2 * (D * F ^ s)) = 0 := by
        have hmul :
            PowerSeries.X ^ 2 * (D * F ^ s) = PowerSeries.X * (PowerSeries.X * (D * F ^ s)) := by
          ring
        rw [hmul, PowerSeries.coeff_zero_X_mul]
      rw [h0, mul_zero, zero_add, add_zero]
    · simp only [map_add, PowerSeries.coeff_C_mul]
      have h1 : PowerSeries.coeff (n + 1) (PowerSeries.X * F ^ (s + 1)) =
          PowerSeries.coeff n (F ^ (s + 1)) := PowerSeries.coeff_succ_X_mul _ _
      have h2 : PowerSeries.coeff (n + 1) (PowerSeries.X ^ 2 * D * F ^ s) =
          PowerSeries.coeff n (PowerSeries.X * D * F ^ s) := by
        have hmul :
            PowerSeries.X ^ 2 * D * F ^ s = PowerSeries.X * (PowerSeries.X * D * F ^ s) := by
          ring
        rw [hmul, PowerSeries.coeff_succ_X_mul]
      have h3 : PowerSeries.coeff (n + 1) (PowerSeries.X * A * F ^ s) =
          PowerSeries.coeff n (A * F ^ s) := by
        have hmul : PowerSeries.X * A * F ^ s = PowerSeries.X * (A * F ^ s) := by ring
        rw [hmul, PowerSeries.coeff_succ_X_mul]
      rw [h1, h2, h3, coeff_fussDyckAreaSeries]
      simpa [F, D, A, fussCatalanRealSeries, fussDyckAreaSeries] using
        fussDyckTotalArea_succ s n
  have h1 : (1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * A =
      PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * F ^ s *
        (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) := by
    calc
      (1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * A
          = A - PowerSeries.C ((s + 1 : ℕ) : ℝ) * (PowerSeries.X * A * F ^ s) := by ring
      _ = PowerSeries.C ((s : ℝ) / 2) * (PowerSeries.X * F ^ (s + 1)) +
            PowerSeries.C ((s : ℝ) * ((s : ℝ) + 1) / 2) * (PowerSeries.X ^ 2 * D * F ^ s) := by
          linear_combination hrec
      _ = PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * F ^ s *
            (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) := by
          rw [pow_succ, ← hC_prod]; ring
  have hd_rel :
      (1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * D = F ^ (s + 1) :=
    one_sub_mul_derivative_fussCatalanRealSeries s
  have h2 : F ^ (s + 1) * A =
      F ^ s * (PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
        (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)) := by
    calc
      F ^ (s + 1) * A
          = ((1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * D) * A := by
            rw [hd_rel]
      _ = D * ((1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * A) := by ring
      _ = D * (PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * F ^ s *
            (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)) := by rw [h1]
      _ = F ^ s * (PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
            (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)) := by ring
  let Finv := 1 - PowerSeries.X * F ^ s
  have hFinv : Finv * F = 1 := one_sub_X_mul_pow_mul_fussCatalanRealSeries s
  have hFinv_pow : Finv ^ s * F ^ s = 1 := by
    rw [← mul_pow, hFinv, one_pow]
  have h3 : F * A =
      PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
        (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) := by
    calc
      F * A = (Finv ^ s * F ^ s) * (F * A) := by rw [hFinv_pow, one_mul]
      _ = Finv ^ s * (F ^ (s + 1) * A) := by rw [pow_succ]; ring
      _ = Finv ^ s * (F ^ s * (PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
            (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D))) := by rw [h2]
      _ = (Finv ^ s * F ^ s) * (PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
            (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)) := by ring
      _ = PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
            (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) := by
          rw [hFinv_pow, one_mul]
  have hfactor : Finv * (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) =
      F + PowerSeries.C (s : ℝ) * PowerSeries.X * D := by
    have hF : F = 1 + PowerSeries.X * F ^ (s + 1) := fussCatalanRealSeries_eq s
    calc
      Finv * (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)
          = Finv * F + PowerSeries.C (s : ℝ) * PowerSeries.X * D +
              PowerSeries.X *
                ((1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s) * D) := by
            dsimp only [Finv]; rw [hC_succ]; ring
      _ = 1 + PowerSeries.C (s : ℝ) * PowerSeries.X * D + PowerSeries.X * F ^ (s + 1) := by
          rw [hFinv, hd_rel]
      _ = F + PowerSeries.C (s : ℝ) * PowerSeries.X * D := by linear_combination -hF
  calc
    A = (Finv * F) * A := by rw [hFinv, one_mul]
    _ = Finv * (F * A) := by ring
    _ = Finv * (PowerSeries.C ((s : ℝ) / 2) * PowerSeries.X * D *
          (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)) := by rw [h3]
    _ = PowerSeries.C (1 / 2 : ℝ) * (PowerSeries.C (s : ℝ) * PowerSeries.X * D *
          (Finv * (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D))) := by
        rw [hC_half]; ring
    _ = PowerSeries.C (1 / 2 : ℝ) *
          (PowerSeries.C (s : ℝ) * PowerSeries.X * D *
            (F + PowerSeries.C (s : ℝ) * PowerSeries.X * D)) := by rw [hfactor]

/-- Generating-function identity $F(z) + s z F'(z) = G(z)$ (Equation
`eq:functional_simplification`). -/
theorem fussCatalanRealSeries_add_mul_derivative (s : ℕ) :
    fussCatalanRealSeries s +
      PowerSeries.C (s : ℝ) * PowerSeries.X * PowerSeries.derivative (fussCatalanRealSeries s) =
    centralFussChooseSeries s := by
  ext n
  rcases n with _ | n
  · simp [mul_assoc, fussCatalanRealSeries]
  · simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_fussCatalanRealSeries, coeff_centralFussChooseSeries]
    have hnat :
        (s * (n + 1) + 1) * Nat.fussCatalan s (n + 1) = ((s + 1) * (n + 1)).choose (n + 1) :=
      Nat.mul_fussCatalan_eq_choose s (n + 1)
    have hreal : ((s * (n + 1) + 1 : ℕ) : ℝ) * (Nat.fussCatalan s (n + 1) : ℝ) =
        (((s + 1) * (n + 1)).choose (n + 1) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hreal
    linarith

/-- Simplified generating-function identity $A(z) = \frac{1}{2}(G(z) - F(z)) G(z)$ (Equation
`eq:functional_transformed2`). -/
theorem fussDyckAreaSeries_eq_half_sub_mul (s : ℕ) :
    fussDyckAreaSeries s =
      PowerSeries.C (1 / 2 : ℝ) * ((centralFussChooseSeries s - fussCatalanRealSeries s) *
        centralFussChooseSeries s) := by
  have hG := fussCatalanRealSeries_add_mul_derivative s
  have hsz : PowerSeries.C (s : ℝ) * PowerSeries.X *
      PowerSeries.derivative (fussCatalanRealSeries s) =
      centralFussChooseSeries s - fussCatalanRealSeries s := by
    linear_combination hG
  rw [fussDyckAreaSeries_eq_functional s, hG, hsz]

/-! ### Binomial absorption, convolution identity, and exact area formula (`thm:exact_area`) -/

/-- **Binomial absorption identity** (Equation `eq:absorption`): for all $s, m \in \mathbb{N}$,
$$\binom{(s + 1)m + 1}{m} = \frac{(s + 1)m + 1}{s m + 1} \binom{(s + 1)m}{m}.$$ -/
theorem choose_succ_mul_add_one (s m : ℕ) :
    (((s + 1) * m + 1).choose m : ℝ) =
      (((s + 1) * m + 1 : ℝ) / ((s * m + 1 : ℝ))) * (((s + 1) * m).choose m : ℝ) := by
  have hden_ne : ((s * m + 1 : ℝ)) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
  have hnat : ((s + 1) * m + 1).choose m * (s * m + 1) =
      ((s + 1) * m + 1) * ((s + 1) * m).choose m := by
    have h := Nat.choose_mul_succ_eq ((s + 1) * m) m
    have hsub : (s + 1) * m + 1 - m = s * m + 1 := by rw [Nat.succ_mul]; omega
    rw [hsub] at h
    linarith
  exact_mod_cast hnat

/-- Product identity $F(z) G(z) = F(z) + (s + 1) z F'(z)$ in `PowerSeries ℝ`. -/
theorem fussCatalanRealSeries_mul_centralFussChooseSeries (s : ℕ) :
    fussCatalanRealSeries s * centralFussChooseSeries s =
      fussCatalanRealSeries s +
        PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X *
          PowerSeries.derivative (fussCatalanRealSeries s) := by
  let F := fussCatalanRealSeries s
  let D := PowerSeries.derivative F
  let G := centralFussChooseSeries s
  let U : PowerSeries ℝ := 1 - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ s
  have hC_succ : PowerSeries.C ((s + 1 : ℕ) : ℝ) = PowerSeries.C (s : ℝ) + 1 := by
    push_cast; rw [map_add, map_one]
  have hU_unit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [U]
  have hd_rel : U * D = F ^ (s + 1) := one_sub_mul_derivative_fussCatalanRealSeries s
  have hF : F = 1 + PowerSeries.X * F ^ (s + 1) := fussCatalanRealSeries_eq s
  have hUG : U * G = 1 := by
    have hG : G = F + PowerSeries.C (s : ℝ) * PowerSeries.X * D :=
      (fussCatalanRealSeries_add_mul_derivative s).symm
    calc
      U * G = U * (F + PowerSeries.C (s : ℝ) * PowerSeries.X * D) := by rw [hG]
      _ = F - PowerSeries.C (s : ℝ) * PowerSeries.X * F ^ (s + 1) - PowerSeries.X * F ^ (s + 1) +
            PowerSeries.C (s : ℝ) * PowerSeries.X * (U * D) := by
          dsimp only [U]; rw [hC_succ]; ring
      _ = F - PowerSeries.X * F ^ (s + 1) := by rw [hd_rel]; ring
      _ = 1 := by linear_combination hF
  have hURHS : U * (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) = F := by
    calc
      U * (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D)
          = F - PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * F ^ (s + 1) +
              PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * (U * D) := by
            dsimp only [U]; ring
      _ = F := by rw [hd_rel]; ring
  refine hU_unit.mul_left_cancel ?_
  calc
    U * (F * G) = F * (U * G) := by ring
    _ = F * 1 := by rw [hUG]
    _ = F := mul_one F
    _ = U * (F + PowerSeries.C ((s + 1 : ℕ) : ℝ) * PowerSeries.X * D) := hURHS.symm

/-- **Fuss--Catalan binomial convolution identity** (Equation `862`): for all $s, n \in \mathbb{N}$,
$$[F(z) G(z)]_n = \sum_{k=0}^{n} F^s_k \binom{(s + 1)(n - k)}{n - k}
  = \binom{(s + 1)n + 1}{n}.$$ -/
theorem coeff_fussCatalanRealSeries_mul_centralFussChooseSeries (s n : ℕ) :
    PowerSeries.coeff n (fussCatalanRealSeries s * centralFussChooseSeries s) =
      (((s + 1) * n + 1).choose n : ℝ) := by
  rw [fussCatalanRealSeries_mul_centralFussChooseSeries s]
  rcases n with _ | n
  · simp [mul_assoc, fussCatalanRealSeries]
  · simp only [map_add, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_fussCatalanRealSeries]
    have h1 : (Nat.fussCatalan s (n + 1) : ℝ) +
          ((s + 1 : ℕ) : ℝ) * ((Nat.fussCatalan s (n + 1) : ℝ) * ((n : ℝ) + 1)) =
        (((s + 1) * (n + 1) + 1 : ℕ) : ℝ) * (Nat.fussCatalan s (n + 1) : ℝ) := by
      push_cast; ring
    rw [h1]
    have hfc : ((s * (n + 1) + 1 : ℕ) : ℝ) * (Nat.fussCatalan s (n + 1) : ℝ) =
        (((s + 1) * (n + 1)).choose (n + 1) : ℝ) := by
      exact_mod_cast Nat.mul_fussCatalan_eq_choose s (n + 1)
    have hden_ne : ((s * (n + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [choose_succ_mul_add_one s (n + 1), ← hfc]
    push_cast
    field_simp [hden_ne]

/-- **Exact Total Area Formula (`thm:exact_area`)**: for all integers $s, n \ge 0$ (generalizing
$s \ge 1$ in Theorem 4.1),
$$A^s_n = \frac{1}{2} \left(
    \sum_{k=0}^{n} \binom{(s + 1)k}{k} \binom{(s + 1)(n - k)}{n - k}
    - \binom{(s + 1)n + 1}{n}
  \right).$$ -/
theorem fussDyckTotalArea_eq (s n : ℕ) :
    fussDyckTotalArea s n =
      (1 / 2 : ℝ) *
        ((∑ k ∈ Finset.range (n + 1),
            (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ)) -
          (((s + 1) * n + 1).choose n : ℝ)) := by
  have hcoeff := congrArg (PowerSeries.coeff n) (fussDyckAreaSeries_eq_half_sub_mul s)
  rw [sub_mul] at hcoeff
  simp only [coeff_fussDyckAreaSeries, PowerSeries.coeff_C_mul, map_sub] at hcoeff
  have hG2 : PowerSeries.coeff n (centralFussChooseSeries s * centralFussChooseSeries s) =
      ∑ k ∈ Finset.range (n + 1),
        (((s + 1) * k).choose k : ℝ) * (((s + 1) * (n - k)).choose (n - k) : ℝ) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hG2, coeff_fussCatalanRealSeries_mul_centralFussChooseSeries] at hcoeff
  exact hcoeff

/-- **Classical $s = 1$ specialization** (Section 4.2 remark): for all $n \in \mathbb{N}$,
$$A^1_n = \frac{1}{2} \left(4^n - \binom{2n + 1}{n}\right).$$ -/
theorem fussDyckTotalArea_one_eq (n : ℕ) :
    fussDyckTotalArea 1 n =
      (1 / 2 : ℝ) * ((4 : ℝ) ^ n - ((2 * n + 1).choose n : ℝ)) := by
  let F := fussCatalanRealSeries 1
  let G := centralFussChooseSeries 1
  have hF : F = 1 + PowerSeries.X * F ^ 2 := fussCatalanRealSeries_eq 1
  have hd_rel :
      (1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) * PowerSeries.derivative F = F ^ 2 := by
    simpa [F] using one_sub_mul_derivative_fussCatalanRealSeries 1
  have hG_rel : (1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) * G = 1 := by
    have hG : G = F + PowerSeries.X * PowerSeries.derivative F := by
      have h := (fussCatalanRealSeries_add_mul_derivative 1).symm
      simpa [F, G] using h
    calc
      (1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) * G
          = (1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) *
              (F + PowerSeries.X * PowerSeries.derivative F) := by rw [hG]
      _ = F - PowerSeries.C (2 : ℝ) * PowerSeries.X * F ^ 2 +
            PowerSeries.X *
              ((1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) * PowerSeries.derivative F) := by
          ring
      _ = F - PowerSeries.X * F ^ 2 := by
          rw [hd_rel, map_ofNat]
          ring
      _ = 1 := by linear_combination hF
  have hsq :
      (1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) ^ 2 =
        1 - PowerSeries.C (4 : ℝ) * PowerSeries.X := by
    calc
      (1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) ^ 2
          = 1 - PowerSeries.C (4 : ℝ) * PowerSeries.X * (F - PowerSeries.X * F ^ 2) := by
            simp only [map_ofNat]; ring
      _ = 1 - PowerSeries.C (4 : ℝ) * PowerSeries.X := by
          linear_combination -PowerSeries.C (4 : ℝ) * PowerSeries.X * hF
  have hG2_eq : (1 - PowerSeries.C (4 : ℝ) * PowerSeries.X) * (G * G) = 1 := by
    calc
      (1 - PowerSeries.C (4 : ℝ) * PowerSeries.X) * (G * G)
          = ((1 - PowerSeries.C (2 : ℝ) * PowerSeries.X * F) * G) ^ 2 := by rw [← hsq]; ring
      _ = 1 := by rw [hG_rel, one_pow]
  have hcoeff_G2 : ∀ m : ℕ, PowerSeries.coeff m (G * G) = (4 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      have c0 := congrArg PowerSeries.constantCoeff hG2_eq
      rw [map_mul, map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero,
        one_mul] at c0
      simpa using c0
    | succ m ihm =>
      have cm := congrArg (PowerSeries.coeff (m + 1)) hG2_eq
      simp only [sub_mul, one_mul, map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte,
        mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul] at cm
      rw [ihm] at cm
      rw [pow_succ]
      linarith
  have h1 := fussDyckTotalArea_eq 1 n
  have hsum :
      (∑ k ∈ Finset.range (n + 1),
          (((1 + 1) * k).choose k : ℝ) * (((1 + 1) * (n - k)).choose (n - k) : ℝ)) =
        PowerSeries.coeff n (G * G) := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [G]
  rw [hsum, hcoeff_G2] at h1
  simpa using h1

end Papers.arxiv_2610_07671
