module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damir Shamuratov, "Integral representations
   and asymptotic behaviors of the Multivariate Mittag-Leffler function", arXiv:2607.19103,
   https://arxiv.org/abs/2607.19103. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19103.ThreeVarIntegral

import Mathlib.Analysis.Asymptotics.Defs

/-!
# Sectorial Asymptotic Expansions of Multivariate, Three-Variable, and Two-Variable
# Mittag-Leffler Functions

Establishes the algebraic denominator decompositions eqs. `\label{5.11}`–`\label{5.15}` and
`\label{3 variable denominator}`, the remainder integral bounds eqs. `\label{5.18}`–`\label{5.21}`,
the complete sectorial asymptotic expansions of the $n$-variable Mittag-Leffler function
**Theorem 5.3**, their three-variable specialization **Theorem 4.1**, their two-variable
specialization **Lemma 2.3**, and
concrete joint non-vacuity checks on non-degenerate parameter tuples.

## Main declarations

- `Papers.arxiv_2607_19103.inv_sub_eq_geom_sum_add_rem` (eq. `\label{5.11}`),
  `Papers.arxiv_2607_19103.geom_sum_eq_sub_div` (eq. `\label{5.15}`),
  `Papers.arxiv_2607_19103.prod_inv_sub_eq_sum_subsets` (eqs. `\label{5.12}`–`\label{5.13}`),
  `Papers.arxiv_2607_19103.threeVar_inv_sub_eq_denom_decomp`
  (eq. `\label{3 variable denominator}`): algebraic denominator decompositions.
- `Papers.arxiv_2607_19103.asymptoticPrincipalSum`,
  `Papers.arxiv_2607_19103.asymptoticRemainderGauge`: the reciprocal-Gamma asymptotic series and
  multi-variable decay gauge.
- `Papers.arxiv_2607_19103.multivariateMittagLeffler_asymptotic_outer`,
  `multivariateMittagLeffler_asymptotic_inner`: **Theorem 5.3** in the outer and inner sectors.
- `Papers.arxiv_2607_19103.threeVarMittagLeffler_asymptotic_outer`,
  `Papers.arxiv_2607_19103.threeVarMittagLeffler_asymptotic_inner`: **Theorem 4.1**.
- `Papers.arxiv_2607_19103.twoVarMittagLeffler_asymptotic_outer`,
  `Papers.arxiv_2607_19103.twoVarMittagLeffler_asymptotic_inner`: **Lemma 2.3**.

## Source correspondence

* `main__3_.tex` (`arXiv:2607.19103`):
  - Section 2, Lemma 2.3.
  - Section 4, eq. `\label{3 variable denominator}`,
    Theorem 4.1.
  - Section 5, eqs. `\label{5.10}`–`\label{5.21}`, Theorem 5.3.

## Formalization Notes

See `README.md#formalization-notes`: the inner-sector asymptotic expansions (Lemma 2.3(i),
Theorem 4.1(ii), and Theorem 5.3(ii)) require pairwise distinct transformed poles
$z_l^{\alpha_i / \alpha_l} \ne z_i$ ($i \ne l$) and $\tau < \pi \min_{1 \le j \le n} \beta_j$
(respectively $\tau < \pi \min(\alpha, \beta)$ in Lemma 2.3(i) and
$\tau < \pi \min(\beta\gamma, \alpha\gamma, \alpha\beta)$ in Theorem 4.1(ii)).
-/

@[expose] public section

open Complex Filter MeasureTheory Set Asymptotics
open scoped Real Topology

namespace Papers.arxiv_2607_19103

/-! ### Algebraic Denominator Decompositions (Eqs. (5.11)–(5.15) & (4.2)) -/

/-- Algebraic geometric expansion identity eq. `\label{5.11}`:
$$\frac{1}{A - z} = -\sum_{k=1}^r \frac{A^{k-1}}{z^k} + \frac{A^r}{z^r (A - z)}.$$ -/
theorem inv_sub_eq_geom_sum_add_rem {A z : ℂ} (hz : z ≠ 0) (hAz : A ≠ z) (r : ℕ) :
    (A - z)⁻¹ =
      -(∑ k ∈ Finset.Icc 1 r, A ^ (k - 1) / z ^ k) + A ^ r / (z ^ r * (A - z)) := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
    rw [ih, hIcc, Finset.sum_insert hnot]
    simp only [Nat.add_sub_cancel]
    have hAz' : A - z ≠ 0 := sub_ne_zero.mpr hAz
    have hzr : z ^ r ≠ 0 := pow_ne_zero r hz
    have hzr1 : z ^ (r + 1) ≠ 0 := pow_ne_zero (r + 1) hz
    have hstep : A ^ r / (z ^ r * (A - z)) =
        -(A ^ r / z ^ (r + 1)) + A ^ (r + 1) / (z ^ (r + 1) * (A - z)) := by
      rw [pow_succ, pow_succ]
      field_simp [hz, hzr, hAz']
      ring
    rw [hstep]
    ring

/-- Algebraic sum identity eq. `\label{5.15}`:
$$-\sum_{k=1}^r \frac{A^{k-1}}{z^k} = \frac{z^r - A^r}{z^r (A - z)}.$$ -/
theorem geom_sum_eq_sub_div {A z : ℂ} (hz : z ≠ 0) (hAz : A ≠ z) (r : ℕ) :
    -(∑ k ∈ Finset.Icc 1 r, A ^ (k - 1) / z ^ k) =
      (z ^ r - A ^ r) / (z ^ r * (A - z)) := by
  have h := inv_sub_eq_geom_sum_add_rem hz hAz r
  have hzr : z ^ r ≠ 0 := pow_ne_zero r hz
  have hAz' : A - z ≠ 0 := sub_ne_zero.mpr hAz
  have hdiff : (A - z)⁻¹ - A ^ r / (z ^ r * (A - z)) = (z ^ r - A ^ r) / (z ^ r * (A - z)) := by
    field_simp [hzr, hAz']
  rw [← hdiff, h]
  ring

/-- Multivariate product expansion eqs. `\label{5.12}`–`\label{5.13}`:
$$\prod_{j=1}^n \frac{1}{A_j - z_j} =
  (-1)^n \sum_{k \in \prod_j [1, r_j]} \prod_{j=1}^n \frac{A_j^{k_j - 1}}{z_j^{k_j}} +
  \sum_{I \in \mathcal{P}([n]) \setminus \{\emptyset\}}
    \left(\prod_{j \in I} \frac{A_j^{r_j}}{z_j^{r_j}(A_j - z_j)}\right)
    \left(\prod_{j \notin I} \frac{z_j^{r_j} - A_j^{r_j}}{z_j^{r_j}(A_j - z_j)}\right).$$ -/
theorem prod_inv_sub_eq_sum_subsets {n : ℕ} (A z : Fin n → ℂ)
    (hz : ∀ j : Fin n, z j ≠ 0) (hAz : ∀ j : Fin n, A j ≠ z j) (r : Fin n → ℕ) :
    (∏ j : Fin n, (A j - z j)⁻¹) =
      ((-1 : ℂ) ^ n *
        ∑ k ∈ Finset.univ.pi (fun j : Fin n ↦ Finset.Icc 1 (r j)),
          ∏ j : Fin n, A j ^ (k j (Finset.mem_univ j) - 1) / z j ^ (k j (Finset.mem_univ j))) +
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        (∏ j ∈ I, A j ^ r j / (z j ^ r j * (A j - z j))) *
          (∏ j ∈ Finset.univ \ I, (z j ^ r j - A j ^ r j) / (z j ^ r j * (A j - z j))) := by
  let B : Fin n → ℂ := fun j ↦ -(∑ k ∈ Finset.Icc 1 (r j), A j ^ (k - 1) / z j ^ k)
  let C : Fin n → ℂ := fun j ↦ A j ^ r j / (z j ^ r j * (A j - z j))
  have hfac : ∀ j : Fin n, (A j - z j)⁻¹ = C j + B j := by
    intro j
    rw [add_comm]
    exact inv_sub_eq_geom_sum_add_rem (hz j) (hAz j) (r j)
  simp_rw [hfac, Fintype.prod_add]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
  congr 1
  · simp only [Finset.prod_empty, one_mul, Finset.compl_empty]
    have hB_prod : (∏ j : Fin n, B j) =
        (-1 : ℂ) ^ n * ∏ j : Fin n, ∑ k ∈ Finset.Icc 1 (r j), A j ^ (k - 1) / z j ^ k := by
      dsimp only [B]
      have hneg_prod : (∏ j : Fin n, -∑ k ∈ Finset.Icc 1 (r j), A j ^ (k - 1) / z j ^ k) =
          ∏ j : Fin n, (-1 : ℂ) * ∑ k ∈ Finset.Icc 1 (r j), A j ^ (k - 1) / z j ^ k :=
        Finset.prod_congr rfl fun j _ ↦ (neg_one_mul _).symm
      rw [hneg_prod, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hB_prod, Finset.prod_sum]
    refine congrArg ((-1 : ℂ) ^ n * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    exact Finset.prod_attach Finset.univ fun j ↦
      A j ^ (k j (Finset.mem_univ j) - 1) / z j ^ (k j (Finset.mem_univ j))
  · refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.compl_eq_univ_sdiff]
    dsimp only [B, C]
    congr 1
    exact Finset.prod_congr rfl fun j _ ↦ geom_sum_eq_sub_div (hz j) (hAz j) (r j)

/-- Three-variable algebraic denominator identity eq. `\label{3 variable denominator}` (`(4.2)`). -/
theorem threeVar_inv_sub_eq_denom_decomp {A₁ A₂ A₃ x y z : ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hAx : A₁ ≠ x) (hAy : A₂ ≠ y) (hAz : A₃ ≠ z)
    (r₁ r₂ r₃ : ℕ) :
    ((A₁ - x) * (A₂ - y) * (A₃ - z))⁻¹ =
      -(∑ n ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂, ∑ p ∈ Finset.Icc 1 r₃,
        (A₁ ^ (n - 1) * A₂ ^ (m - 1) * A₃ ^ (p - 1)) / (x ^ n * y ^ m * z ^ p)) +
      (x ^ r₁ * y ^ r₂ * A₃ ^ r₃ + x ^ r₁ * z ^ r₃ * A₂ ^ r₂ + y ^ r₂ * z ^ r₃ * A₁ ^ r₁ -
        (x ^ r₁ * A₂ ^ r₂ * A₃ ^ r₃ + y ^ r₂ * A₁ ^ r₁ * A₃ ^ r₃ + z ^ r₃ * A₁ ^ r₁ * A₂ ^ r₂) +
        A₁ ^ r₁ * A₂ ^ r₂ * A₃ ^ r₃) /
        (x ^ r₁ * y ^ r₂ * z ^ r₃ * (A₁ - x) * (A₂ - y) * (A₃ - z)) := by
  rw [mul_inv, mul_inv,
    inv_sub_eq_geom_sum_add_rem hx hAx r₁,
    inv_sub_eq_geom_sum_add_rem hy hAy r₂,
    inv_sub_eq_geom_sum_add_rem hz hAz r₃]
  set S₁ := ∑ n ∈ Finset.Icc 1 r₁, A₁ ^ (n - 1) / x ^ n
  set S₂ := ∑ m ∈ Finset.Icc 1 r₂, A₂ ^ (m - 1) / y ^ m
  set S₃ := ∑ p ∈ Finset.Icc 1 r₃, A₃ ^ (p - 1) / z ^ p
  have hS₁ : -S₁ = (x ^ r₁ - A₁ ^ r₁) / (x ^ r₁ * (A₁ - x)) := geom_sum_eq_sub_div hx hAx r₁
  have hS₂ : -S₂ = (y ^ r₂ - A₂ ^ r₂) / (y ^ r₂ * (A₂ - y)) := geom_sum_eq_sub_div hy hAy r₂
  have hS₃ : -S₃ = (z ^ r₃ - A₃ ^ r₃) / (z ^ r₃ * (A₃ - z)) := geom_sum_eq_sub_div hz hAz r₃
  have htriple : S₁ * S₂ * S₃ =
      ∑ n ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂, ∑ p ∈ Finset.Icc 1 r₃,
        (A₁ ^ (n - 1) * A₂ ^ (m - 1) * A₃ ^ (p - 1)) / (x ^ n * y ^ m * z ^ p) := by
    calc S₁ * S₂ * S₃
        = (∑ n ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂,
            (A₁ ^ (n - 1) / x ^ n) * (A₂ ^ (m - 1) / y ^ m)) * S₃ := by
          dsimp only [S₁, S₂]
          rw [Finset.sum_mul (R := ℂ) (s := Finset.Icc 1 r₁)]
          refine congrArg (· * S₃) (Finset.sum_congr rfl fun n _ ↦ ?_)
          rw [Finset.mul_sum (R := ℂ) (s := Finset.Icc 1 r₂)]
      _ = ∑ n ∈ Finset.Icc 1 r₁, ∑ m ∈ Finset.Icc 1 r₂, ∑ p ∈ Finset.Icc 1 r₃,
            (A₁ ^ (n - 1) * A₂ ^ (m - 1) * A₃ ^ (p - 1)) / (x ^ n * y ^ m * z ^ p) := by
          rw [Finset.sum_mul (R := ℂ) (s := Finset.Icc 1 r₁)]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_mul (R := ℂ) (s := Finset.Icc 1 r₂)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          dsimp only [S₃]
          rw [Finset.mul_sum (R := ℂ) (s := Finset.Icc 1 r₃)]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
  rw [← htriple]
  have h1 : (-S₁ + A₁ ^ r₁ / (x ^ r₁ * (A₁ - x))) * (-S₂ + A₂ ^ r₂ / (y ^ r₂ * (A₂ - y))) *
      (-S₃ + A₃ ^ r₃ / (z ^ r₃ * (A₃ - z))) =
      -(S₁ * S₂ * S₃) +
        (A₁ ^ r₁ / (x ^ r₁ * (A₁ - x))) * (-S₂) * (-S₃) +
        (-S₁) * (A₂ ^ r₂ / (y ^ r₂ * (A₂ - y))) * (-S₃) +
        (-S₁) * (-S₂) * (A₃ ^ r₃ / (z ^ r₃ * (A₃ - z))) +
        (A₁ ^ r₁ / (x ^ r₁ * (A₁ - x))) * (A₂ ^ r₂ / (y ^ r₂ * (A₂ - y))) * (-S₃) +
        (A₁ ^ r₁ / (x ^ r₁ * (A₁ - x))) * (-S₂) * (A₃ ^ r₃ / (z ^ r₃ * (A₃ - z))) +
        (-S₁) * (A₂ ^ r₂ / (y ^ r₂ * (A₂ - y))) * (A₃ ^ r₃ / (z ^ r₃ * (A₃ - z))) +
        (A₁ ^ r₁ / (x ^ r₁ * (A₁ - x))) * (A₂ ^ r₂ / (y ^ r₂ * (A₂ - y))) *
          (A₃ ^ r₃ / (z ^ r₃ * (A₃ - z))) := by ring
  rw [h1, hS₁, hS₂, hS₃]
  have hxr : x ^ r₁ ≠ 0 := pow_ne_zero r₁ hx
  have hyr : y ^ r₂ ≠ 0 := pow_ne_zero r₂ hy
  have hzr : z ^ r₃ ≠ 0 := pow_ne_zero r₃ hz
  have hAx' : A₁ - x ≠ 0 := sub_ne_zero.mpr hAx
  have hAy' : A₂ - y ≠ 0 := sub_ne_zero.mpr hAy
  have hAz' : A₃ - z ≠ 0 := sub_ne_zero.mpr hAz
  field_simp [hxr, hyr, hzr, hAx', hAy', hAz']
  ring

/-! ### Principal Asymptotic Sum and Decay Gauge -/

/-- Principal reciprocal-Gamma asymptotic expansion sum in Theorem 5.3:
$$(-1)^n \sum_{k_1=1}^{r_1} \cdots \sum_{k_n=1}^{r_n}
  \frac{\prod_{j=1}^n z_j^{-k_j}}{\Gamma\!\left(\mu - \sum_{j=1}^n k_j \alpha_j\right)}.$$ -/
noncomputable def asymptoticPrincipalSum {n : ℕ} (α : Fin n → ℝ) (μ : ℂ)
    (r : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  (-1 : ℂ) ^ n *
    ∑ k ∈ Finset.univ.pi (fun j : Fin n ↦ Finset.Icc 1 (r j)),
      (∏ j : Fin n, (z j ^ (k j (Finset.mem_univ j)))⁻¹) /
        Complex.Gamma (μ - ∑ j : Fin n, (α j : ℂ) * (k j (Finset.mem_univ j) : ℂ))

theorem asymptoticPrincipalSum_def {n : ℕ} (α : Fin n → ℝ) (μ : ℂ)
    (r : Fin n → ℕ) (z : Fin n → ℂ) :
    asymptoticPrincipalSum α μ r z =
      (-1 : ℂ) ^ n *
        ∑ k ∈ Finset.univ.pi (fun j : Fin n ↦ Finset.Icc 1 (r j)),
          (∏ j : Fin n, (z j ^ (k j (Finset.mem_univ j)))⁻¹) /
            Complex.Gamma (μ - ∑ j : Fin n, (α j : ℂ) * (k j (Finset.mem_univ j) : ℂ)) := rfl

/-- Multi-variable asymptotic remainder gauge
$\sum_{j=1}^n \|z_j\|^{-r_j} \prod_{p=1}^n \|z_p\|^{-1}$. -/
noncomputable def asymptoticRemainderGauge {n : ℕ} (r : Fin n → ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, (‖z j‖ ^ (r j))⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹

theorem asymptoticRemainderGauge_def {n : ℕ} (r : Fin n → ℕ) (z : Fin n → ℂ) :
    asymptoticRemainderGauge r z =
      ∑ j : Fin n, (‖z j‖ ^ (r j))⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹ := rfl

private lemma hankelLogPolarIntegral_monomial_eq_inv_Gamma {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {θ : ℝ}
    (hθ₁ : π * (∏ j : Fin n, α j) / 2 < θ) (hθ₂ : θ ≤ π * (∏ j : Fin n, α j))
    (k : Fin n → ℕ) :
    (2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
      Complex.hankelLogPolarIntegral 0 θ (fun w : ℂ ↦
        Complex.exp (Complex.exp (w / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
          (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * w) *
        ∏ j : Fin n, Complex.exp (((k j : ℂ) - 1) * (w / (betaScale α j : ℂ)))) =
      (Complex.Gamma (μ - ∑ j : Fin n, (α j : ℂ) * (k j : ℂ)))⁻¹ := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hbℂ : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hlog1 : Real.log 1 = 0 := Real.log_one
  have hgam := inv_Gamma_eq_hankelLogBranchIntegral (ε := 1) hb hθ₁ hθ₂
    (μ - ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))
  rw [hankelLogBranchIntegral_def, hlog1] at hgam
  rw [hgam]
  congr 2; ext w
  rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hsum_k : (∑ j : Fin n, ((k j : ℂ) - 1) * (w / (betaScale α j : ℂ))) =
      (((∑ j : Fin n, (α j : ℂ) * (k j : ℂ)) - (∑ j : Fin n, α j : ℝ)) / (b : ℂ)) * w := by
    have hterm : ∀ j : Fin n,
        ((k j : ℂ) - 1) * (w / (betaScale α j : ℂ)) =
          (((α j : ℂ) * (k j : ℂ) - (α j : ℂ)) / (b : ℂ)) * w := by
      intro j
      have hβℂ : (betaScale α j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα j).ne'
      have hβ_eq : (betaScale α j : ℂ) * (α j : ℂ) = (b : ℂ) := by
        exact_mod_cast betaScale_mul_self α j (hα j).ne'
      rw [← hβ_eq]
      field_simp [hβℂ, Complex.ofReal_ne_zero.mpr (hα j).ne']
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Complex.ofReal_sum]
  dsimp only [b] at hsum_k ⊢
  rw [hsum_k]
  have halg : (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * w +
      (((∑ j : Fin n, (α j : ℂ) * (k j : ℂ)) - (∑ j : Fin n, α j : ℝ)) /
        ((∏ j : Fin n, α j : ℝ) : ℂ)) * w =
      ((1 - (μ - ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) /
        ((∏ j : Fin n, α j : ℝ) : ℂ) - 1) * w + w := by
    field_simp [hbℂ]
    ring
  rw [add_assoc, add_assoc, halg]

private lemma hankelLogPolarIntegral_norm_le {θ : ℝ} (hθ : 0 ≤ θ) (f : ℂ → ℂ) :
    ‖Complex.hankelLogPolarIntegral 0 θ f‖ ≤
      (∫ u in Set.Ioi (0 : ℝ), ‖f ((u : ℂ) + (θ : ℂ) * I)‖) +
      (∫ u in Set.Ioi (0 : ℝ), ‖f ((u : ℂ) - (θ : ℂ) * I)‖) +
      ∫ ψ in Set.Ioc (-θ) θ, ‖f ((ψ : ℂ) * I)‖ := by
  rw [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le (by linarith)]
  have h1 : ‖(∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) + (θ : ℂ) * I)) -
      (∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) - (θ : ℂ) * I)) +
      I * ∫ ψ in Set.Ioc (-θ) θ, f ((0 : ℝ) + (ψ : ℂ) * I)‖ ≤
      ‖∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) + (θ : ℂ) * I)‖ +
      ‖∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) - (θ : ℂ) * I)‖ +
      ‖I * ∫ ψ in Set.Ioc (-θ) θ, f ((ψ : ℂ) * I)‖ := by
    calc _ ≤ ‖(∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) + (θ : ℂ) * I)) -
              (∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) - (θ : ℂ) * I))‖ +
            ‖I * ∫ ψ in Set.Ioc (-θ) θ, f ((0 : ℝ) + (ψ : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ ‖∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) + (θ : ℂ) * I)‖ +
            ‖∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) - (θ : ℂ) * I)‖ +
            ‖I * ∫ ψ in Set.Ioc (-θ) θ, f ((ψ : ℂ) * I)‖ := by
          simp only [Complex.ofReal_zero, zero_add]
          linarith [norm_sub_le (∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) + (θ : ℂ) * I))
            (∫ u in Set.Ioi (0 : ℝ), f ((u : ℂ) - (θ : ℂ) * I))]
  refine h1.trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  exact add_le_add (add_le_add (norm_integral_le_integral_norm _)
    (norm_integral_le_integral_norm _)) (norm_integral_le_integral_norm _)

private lemma integrableOn_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E} {S : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    IntegrableOn (fun a ↦ ∑ i ∈ s, f i a) S μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {ι α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → α → E} {S : Set α}
    (hf : ∀ i ∈ s, IntegrableOn (f i) S μ) :
    (∫ a in S, ∑ i ∈ s, f i a ∂μ) = ∑ i ∈ s, ∫ a in S, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma exists_hankel_weight_constant {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {θ : ℝ}
    (hθ₁ : π * (∏ j : Fin n, α j) / 2 < θ) (hθ₂ : θ ≤ π * (∏ j : Fin n, α j))
    (r : Fin n → ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Fin n → ℂ) (c : Fin n → ℝ),
      (∀ j : Fin n, 0 < c j) →
      (∀ j : Fin n, 2 ≤ ‖z j‖) →
      (∀ (j : Fin n) (w : ℂ), ((0 ≤ w.re ∧ |w.im| = θ) ∨ (w.re = 0 ∧ |w.im| ≤ θ)) →
        c j * ‖z j‖ ≤ ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖) →
      ‖(2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
        Complex.hankelLogPolarIntegral 0 θ (fun w : ℂ ↦
          Complex.exp (Complex.exp (w / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
            (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) * w) *
          ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            (∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
            (∏ j ∈ Finset.univ \ I,
              (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))))‖ ≤
        K * (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hθ₀ : 0 < θ := lt_trans (div_pos (mul_pos Real.pi_pos hb) two_pos) hθ₁
  let weight : ℂ → ℝ := fun w ↦
    ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
    (2 ^ n : ℝ) * ∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))
  have hweight_int_ray : ∀ s : ℝ, s = θ ∨ s = -θ →
      IntegrableOn (fun u : ℝ ↦ weight ((u : ℂ) + (s : ℂ) * I)) (Set.Ioi (0 : ℝ)) := by
    intro s hs
    have hprod_expand : ∀ u : ℝ,
        (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * u / betaScale α j))) =
        ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
          Real.exp ((∑ j ∈ J, (r j : ℝ) / betaScale α j) * u) := by
      intro u
      rw [Finset.prod_one_add (f := fun j : Fin n ↦ Real.exp ((r j : ℝ) * u / betaScale α j))
        (s := Finset.univ)]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      rw [← Real.exp_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have heq_sum : (fun u : ℝ ↦ weight ((u : ℂ) + (s : ℂ) * I)) =
        fun u : ℝ ↦ ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
          (2 ^ n : ℝ) * ‖Complex.exp (Complex.exp (((u : ℂ) + (s : ℂ) * I) / (b : ℂ)) +
            ((((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) +
              ((∑ j ∈ J, (r j : ℝ) / betaScale α j : ℝ) : ℂ)) *
              ((u : ℂ) + (s : ℂ) * I))‖ := by
      ext u
      dsimp only [weight]
      have hre : ((u : ℂ) + (s : ℂ) * I).re = u := by simp
      rw [hre, hprod_expand u, mul_assoc]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ ↦ ?_
      have hexp_re : Real.exp ((∑ j ∈ J, (r j : ℝ) / betaScale α j) * u) =
          ‖Complex.exp (((∑ j ∈ J, (r j : ℝ) / betaScale α j : ℝ) : ℂ) *
            ((u : ℂ) + (s : ℂ) * I))‖ := by
        rw [Complex.norm_exp]
        simp
      rw [hexp_re, mul_left_comm _ (2 ^ n : ℝ), ← norm_mul, ← Complex.exp_add]
      congr 3
      rw [add_assoc, ← add_mul]
    rw [heq_sum]
    refine integrableOn_finset_sum_aux _ fun J _ ↦ ?_
    have hbase := integrableOn_hankelPower_ray hb hθ₁ hθ₂ 0
      ((((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) +
        ((∑ j ∈ J, (r j : ℝ) / betaScale α j : ℝ) : ℂ)) s hs
    exact hbase.norm.const_mul (2 ^ n : ℝ)
  have hweight_int_arc : IntegrableOn (fun ψ : ℝ ↦ weight ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ) :=
    (Continuous.continuousOn (by dsimp only [weight]; fun_prop)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  let I_weight : ℝ :=
    (∫ u in Set.Ioi (0 : ℝ), weight ((u : ℂ) + (θ : ℂ) * I)) +
    (∫ u in Set.Ioi (0 : ℝ), weight ((u : ℂ) - (θ : ℂ) * I)) +
    ∫ ψ in Set.Ioc (-θ) θ, weight ((ψ : ℂ) * I)
  have hI_nn : 0 ≤ I_weight := by
    have hnn : ∀ w : ℂ, 0 ≤ weight w := fun w ↦ by
      dsimp only [weight]
      positivity
    exact add_nonneg (add_nonneg (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hnn _)
      (setIntegral_nonneg measurableSet_Ioi fun u _ ↦ hnn _))
      (setIntegral_nonneg measurableSet_Ioc fun ψ _ ↦ hnn _)
  let preNorm : ℝ := ‖(2 * (π : ℂ) * I * (b : ℂ))⁻¹‖
  refine ⟨preNorm * I_weight + 1, by positivity, ?_⟩
  intro z c hc hz2 hlb
  have hz_pos : ∀ j : Fin n, 0 < ‖z j‖ := fun j ↦ lt_of_lt_of_le two_pos (hz2 j)
  have hz_ge1 : ∀ j : Fin n, 1 ≤ ‖z j‖ := fun j ↦ le_trans one_le_two (hz2 j)
  let ker : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp (w / (b : ℂ)) +
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w) *
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
        (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
      (∏ j ∈ Finset.univ \ I,
        (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
        (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j)))
  have hpt_bd : ∀ w : ℂ, ((0 ≤ w.re ∧ |w.im| = θ) ∨ (w.re = 0 ∧ |w.im| ≤ θ)) →
      ‖ker w‖ ≤ weight w * (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z := by
    intro w hw
    dsimp only [ker]
    rw [norm_mul]
    have hsum_bd : ‖∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
        (∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
          (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
        (∏ j ∈ Finset.univ \ I,
          (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
          (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j)))‖ ≤
        (2 ^ n : ℝ) * (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
          (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z := by
      refine (norm_sum_le _ _).trans ?_
      have hterm_bd : ∀ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          ‖(∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
            (∏ j ∈ Finset.univ \ I,
              (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j)))‖ ≤
          (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
            (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z := by
        intro I hI
        have hI_ne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)
        obtain ⟨m, hm⟩ := hI_ne
        rw [norm_mul, norm_prod, norm_prod]
        have h_in_bd : ∀ j : Fin n,
            ‖Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖ ≤
            (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ *
              ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹) := by
          intro j
          rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
          have hre_j : ((r j : ℂ) * (w / (betaScale α j : ℂ))).re =
              (r j : ℝ) * w.re / betaScale α j := by
            simp [mul_div_assoc]
          rw [hre_j]
          have hden_ge : ‖z j‖ ^ r j * (c j * ‖z j‖) ≤
              ‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖ :=
            mul_le_mul_of_nonneg_left (hlb j w hw) (by positivity)
          have hden_pos : 0 < ‖z j‖ ^ r j * (c j * ‖z j‖) := by
            have := hz_pos j; have := hc j; positivity
          calc Real.exp ((r j : ℝ) * w.re / betaScale α j) /
                (‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖)
              ≤ Real.exp ((r j : ℝ) * w.re / betaScale α j) / (‖z j‖ ^ r j * (c j * ‖z j‖)) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_ge
            _ ≤ (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ *
                  ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹) := by
                have hle1 : Real.exp ((r j : ℝ) * w.re / betaScale α j) ≤
                    1 + Real.exp ((r j : ℝ) * w.re / betaScale α j) := by linarith
                calc Real.exp ((r j : ℝ) * w.re / betaScale α j) / (‖z j‖ ^ r j * (c j * ‖z j‖))
                    = Real.exp ((r j : ℝ) * w.re / betaScale α j) * (c j)⁻¹ *
                        ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹) := by
                      rw [div_eq_mul_inv, mul_inv, mul_inv]; ring
                  _ ≤ (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ *
                        ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹) := by
                      refine mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (hc j).le))
                        (by positivity)
        have h_out_bd : ∀ j : Fin n,
            ‖(z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖ ≤
            (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ * ‖z j‖⁻¹ := by
          intro j
          rw [norm_div, norm_mul, norm_pow]
          have hnum_le : ‖z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ ≤
              ‖z j‖ ^ r j * (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) := by
            have hre_j : ((r j : ℂ) * (w / (betaScale α j : ℂ))).re =
                (r j : ℝ) * w.re / betaScale α j := by
              simp [mul_div_assoc]
            have h1 : ‖z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ ≤
                ‖z j‖ ^ r j + Real.exp ((r j : ℝ) * w.re / betaScale α j) := by
              calc _ ≤ ‖z j ^ r j‖ + ‖Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ :=
                    norm_sub_le _ _
                _ = ‖z j‖ ^ r j + Real.exp ((r j : ℝ) * w.re / betaScale α j) := by
                    rw [norm_pow, Complex.norm_exp, hre_j]
            have hpow_ge1 : 1 ≤ ‖z j‖ ^ r j := one_le_pow₀ (hz_ge1 j)
            nlinarith [Real.exp_pos ((r j : ℝ) * w.re / betaScale α j)]
          have hden_ge : ‖z j‖ ^ r j * (c j * ‖z j‖) ≤
              ‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖ :=
            mul_le_mul_of_nonneg_left (hlb j w hw) (by positivity)
          have hden_pos : 0 < ‖z j‖ ^ r j * (c j * ‖z j‖) := by
            have := hz_pos j; have := hc j; positivity
          have hzr_ne : ‖z j‖ ^ r j ≠ 0 := pow_ne_zero _ (hz_pos j).ne'
          calc ‖z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ /
                (‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖)
              ≤ (‖z j‖ ^ r j * (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) /
                  (‖z j‖ ^ r j * (c j * ‖z j‖)) :=
                div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
            _ = (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ * ‖z j‖⁻¹ := by
                field_simp [hzr_ne]
        let f_in : Fin n → ℝ := fun j ↦
          (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ *
            ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹)
        let f_out : Fin n → ℝ := fun j ↦
          (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ * ‖z j‖⁻¹
        have hp1 : (∏ j ∈ I, ‖Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖) ≤
            ∏ j ∈ I, f_in j :=
          prod_le_prod_nonneg I (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ h_in_bd j)
        have hp2 : (∏ j ∈ Finset.univ \ I,
              ‖(z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
                (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖) ≤
            ∏ j ∈ Finset.univ \ I, f_out j :=
          prod_le_prod_nonneg (Finset.univ \ I) (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ h_out_bd j)
        have hfin_le_fout : ∀ j : Fin n, f_in j ≤ f_out j := by
          intro j
          dsimp only [f_in, f_out]
          have hpow_ge1 : (‖z j‖ ^ r j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (hz_ge1 j))
          have hmul1 : (‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹ ≤ ‖z j‖⁻¹ := by
            simpa using mul_le_mul_of_nonneg_right hpow_ge1 (inv_nonneg.mpr (hz_pos j).le)
          have hc_pos := hc j
          exact mul_le_mul_of_nonneg_left hmul1 (by positivity)
        have hsplit_I : (∏ j ∈ I, f_in j) * (∏ j ∈ Finset.univ \ I, f_out j) ≤
            (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
              (∏ j : Fin n, (c j)⁻¹) * ((‖z m‖ ^ r m)⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹) := by
          rw [← Finset.mul_prod_erase I f_in hm]
          have hrest_I : (∏ j ∈ I.erase m, f_in j) ≤ ∏ j ∈ I.erase m, f_out j :=
            prod_le_prod_nonneg (I.erase m)
              (fun j _ ↦ by dsimp only [f_in]; have := hc j; positivity)
              (fun j _ ↦ hfin_le_fout j)
          have hunion : I.erase m ∪ (Finset.univ \ I) = Finset.univ.erase m := by
            ext j; by_cases hjm : j = m <;> by_cases hjI : j ∈ I <;> simp [hjm, hjI, hm]
          have hdisj : Disjoint (I.erase m) (Finset.univ \ I) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
          have hprod_rest : (∏ j ∈ I.erase m, f_out j) * (∏ j ∈ Finset.univ \ I, f_out j) =
              ∏ j ∈ Finset.univ.erase m, f_out j := by
            rw [← Finset.prod_union hdisj, hunion]
          have hcalc_rhs : f_in m * (∏ j ∈ Finset.univ.erase m, f_out j) =
              (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * ((‖z m‖ ^ r m)⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹) := by
            have h_all : (∏ j : Fin n, f_out j) =
                (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                  (∏ j : Fin n, (c j)⁻¹) * (∏ p : Fin n, ‖z p‖⁻¹) := by
              dsimp only [f_out]
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            rw [← Finset.mul_prod_erase Finset.univ f_out (Finset.mem_univ m)] at h_all
            dsimp only [f_in, f_out] at h_all ⊢
            calc (1 + Real.exp ((r m : ℝ) * w.re / betaScale α m)) * (c m)⁻¹ *
                  ((‖z m‖ ^ r m)⁻¹ * ‖z m‖⁻¹) * ∏ j ∈ Finset.univ.erase m,
                    ((1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ * ‖z j‖⁻¹)
                = (‖z m‖ ^ r m)⁻¹ * ((1 + Real.exp ((r m : ℝ) * w.re / betaScale α m)) *
                    (c m)⁻¹ * ‖z m‖⁻¹ * ∏ j ∈ Finset.univ.erase m,
                    ((1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) *
                      (c j)⁻¹ * ‖z j‖⁻¹)) := by ring
              _ = (‖z m‖ ^ r m)⁻¹ *
                    ((∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                      (∏ j : Fin n, (c j)⁻¹) * (∏ p : Fin n, ‖z p‖⁻¹)) := by rw [h_all]
              _ = _ := by ring
          calc f_in m * (∏ j ∈ I.erase m, f_in j) * (∏ j ∈ Finset.univ \ I, f_out j)
              ≤ f_in m * (∏ j ∈ I.erase m, f_out j) * (∏ j ∈ Finset.univ \ I, f_out j) := by
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrest_I
                    (by dsimp only [f_in]; have := hc m; positivity))
                  (Finset.prod_nonneg fun j _ ↦ by dsimp only [f_out]; have := hc j; positivity)
            _ = f_in m * ((∏ j ∈ I.erase m, f_out j) * (∏ j ∈ Finset.univ \ I, f_out j)) := by ring
            _ = f_in m * (∏ j ∈ Finset.univ.erase m, f_out j) := by rw [hprod_rest]
            _ = _ := hcalc_rhs
        have hgauge_le : (‖z m‖ ^ r m)⁻¹ * (∏ p : Fin n, ‖z p‖⁻¹) ≤
            asymptoticRemainderGauge r z :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (‖z j‖ ^ r j)⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹)
            (fun j _ ↦ by positivity) (Finset.mem_univ m)
        calc (∏ j ∈ I, ‖Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
                (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖) *
              (∏ j ∈ Finset.univ \ I,
                ‖(z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
                  (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖)
            ≤ (∏ j ∈ I, f_in j) * (∏ j ∈ Finset.univ \ I, f_out j) :=
              mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (Finset.prod_nonneg fun j _ ↦ by dsimp only [f_in]; have := hc j; positivity)
          _ ≤ (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * ((‖z m‖ ^ r m)⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹) := hsplit_I
          _ ≤ (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z :=
              mul_le_mul_of_nonneg_left hgauge_le (by
                refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity)
                  (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le))
      have hcard_le :
          (((Finset.univ : Finset (Finset (Fin n))).erase ∅).card : ℝ) ≤ (2 ^ n : ℝ) := by
        have h1 : ((Finset.univ : Finset (Finset (Fin n))).erase ∅).card ≤
            (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_erase_le
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
        exact_mod_cast h1
      calc ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
            ‖(∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
                (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
              (∏ j ∈ Finset.univ \ I,
                (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
                (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j)))‖
          ≤ ∑ _I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
              (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z :=
            Finset.sum_le_sum hterm_bd
        _ = (((Finset.univ : Finset (Finset (Fin n))).erase ∅).card : ℝ) *
              ((∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ n : ℝ) * ((∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
              (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) :=
            mul_le_mul_of_nonneg_right hcard_le (by
              refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity)
                (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le)) ?_
              exact Finset.sum_nonneg fun j _ ↦ by positivity)
        _ = _ := by ring
    dsimp only [weight]
    calc ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
            (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
          ‖∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, _‖
        ≤ ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
            (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
          ((2 ^ n : ℝ) * (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
            (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) :=
          mul_le_mul_of_nonneg_left hsum_bd (norm_nonneg _)
      _ = _ := by ring
  let scale : ℝ := (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z
  have hscale_nn : 0 ≤ scale := mul_nonneg (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le)
    (Finset.sum_nonneg fun j _ ↦ by positivity)
  have hker_meas : Measurable ker := by
    dsimp only [ker]
    refine (Continuous.measurable (by fun_prop)).mul ?_
    refine Finset.measurable_sum _ fun I _ ↦ Measurable.mul ?_ ?_
    · refine Finset.measurable_prod _ fun j _ ↦
        Measurable.div (Continuous.measurable (by fun_prop)) ?_
      exact (measurable_const.mul ((Continuous.measurable (by fun_prop)).sub measurable_const))
    · refine Finset.measurable_prod _ fun j _ ↦
        Measurable.div (Continuous.measurable (by fun_prop)) ?_
      exact (measurable_const.mul ((Continuous.measurable (by fun_prop)).sub measurable_const))
  have hray_pos_bd : (∫ u in Set.Ioi (0 : ℝ), ‖ker ((u : ℂ) + (θ : ℂ) * I)‖) ≤
      (∫ u in Set.Ioi (0 : ℝ), weight ((u : ℂ) + (θ : ℂ) * I)) * scale := by
    have hcont_ray : Continuous fun u : ℝ ↦ (u : ℂ) + (θ : ℂ) * I := by fun_prop
    have hint_w : IntegrableOn (fun u : ℝ ↦ weight ((u : ℂ) + (θ : ℂ) * I) * scale) (Set.Ioi 0) :=
      (hweight_int_ray θ (Or.inl rfl)).mul_const scale
    have hint_k : IntegrableOn (fun u : ℝ ↦ ‖ker ((u : ℂ) + (θ : ℂ) * I)‖) (Set.Ioi 0) := by
      refine hint_w.mono' (hker_meas.norm.comp hcont_ray.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [scale]; rw [← mul_assoc]
      exact hpt_bd ((u : ℂ) + (θ : ℂ) * I)
        (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
    rw [← integral_mul_const]
    refine setIntegral_mono_on hint_k hint_w measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [scale]; rw [← mul_assoc]
    exact hpt_bd ((u : ℂ) + (θ : ℂ) * I)
      (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
  have hray_neg_bd : (∫ u in Set.Ioi (0 : ℝ), ‖ker ((u : ℂ) - (θ : ℂ) * I)‖) ≤
      (∫ u in Set.Ioi (0 : ℝ), weight ((u : ℂ) - (θ : ℂ) * I)) * scale := by
    have hcont_ray : Continuous fun u : ℝ ↦ (u : ℂ) - (θ : ℂ) * I := by fun_prop
    have hw_neg : IntegrableOn (fun u : ℝ ↦ weight ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0) := by
      refine (hweight_int_ray (-θ) (Or.inr rfl)).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      dsimp only
      have hw_eq : (u : ℂ) + ((-θ : ℝ) : ℂ) * I = (u : ℂ) - (θ : ℂ) * I := by push_cast; ring
      rw [hw_eq]
    have hint_w : IntegrableOn (fun u : ℝ ↦ weight ((u : ℂ) - (θ : ℂ) * I) * scale) (Set.Ioi 0) :=
      hw_neg.mul_const scale
    have hint_k : IntegrableOn (fun u : ℝ ↦ ‖ker ((u : ℂ) - (θ : ℂ) * I)‖) (Set.Ioi 0) := by
      refine hint_w.mono' (hker_meas.norm.comp hcont_ray.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [scale]; rw [← mul_assoc]
      exact hpt_bd ((u : ℂ) - (θ : ℂ) * I)
        (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
    rw [← integral_mul_const]
    refine setIntegral_mono_on hint_k hint_w measurableSet_Ioi fun u hu ↦ ?_
    dsimp only [scale]; rw [← mul_assoc]
    exact hpt_bd ((u : ℂ) - (θ : ℂ) * I)
      (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
  have harc_bd : (∫ ψ in Set.Ioc (-θ) θ, ‖ker ((ψ : ℂ) * I)‖) ≤
      (∫ ψ in Set.Ioc (-θ) θ, weight ((ψ : ℂ) * I)) * scale := by
    have hcont_arc : Continuous fun ψ : ℝ ↦ (ψ : ℂ) * I := by fun_prop
    have hint_w : IntegrableOn (fun ψ : ℝ ↦ weight ((ψ : ℂ) * I) * scale) (Set.Ioc (-θ) θ) :=
      hweight_int_arc.mul_const scale
    have hint_k : IntegrableOn (fun ψ : ℝ ↦ ‖ker ((ψ : ℂ) * I)‖) (Set.Ioc (-θ) θ) := by
      refine hint_w.mono' (hker_meas.norm.comp hcont_arc.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ hψ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      dsimp only [scale]; rw [← mul_assoc]
      exact hpt_bd ((ψ : ℂ) * I)
        (Or.inr ⟨by simp, by simpa using abs_le.mpr ⟨hψ.1.le, hψ.2⟩⟩)
    rw [← integral_mul_const]
    refine setIntegral_mono_on hint_k hint_w measurableSet_Ioc fun ψ hψ ↦ ?_
    dsimp only [scale]; rw [← mul_assoc]
    exact hpt_bd ((ψ : ℂ) * I)
      (Or.inr ⟨by simp, by simpa using abs_le.mpr ⟨hψ.1.le, hψ.2⟩⟩)
  have hcomb_bd : ‖Complex.hankelLogPolarIntegral 0 θ ker‖ ≤ I_weight * scale := by
    have h1 := hankelLogPolarIntegral_norm_le hθ₀.le ker
    dsimp only [I_weight]
    linarith
  rw [norm_mul]
  dsimp only [preNorm, ker, scale]
  calc ‖(2 * (π : ℂ) * I * (b : ℂ))⁻¹‖ * ‖Complex.hankelLogPolarIntegral 0 θ _‖
      ≤ ‖(2 * (π : ℂ) * I * (b : ℂ))⁻¹‖ *
          (I_weight * ((∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z)) :=
        mul_le_mul_of_nonneg_left hcomb_bd (norm_nonneg _)
    _ = (‖(2 * (π : ℂ) * I * (b : ℂ))⁻¹‖ * I_weight) *
          ((∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := by ring
    _ ≤ (‖(2 * (π : ℂ) * I * (b : ℂ))⁻¹‖ * I_weight + 1) *
          ((∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := by nlinarith
    _ = ((‖(2 * (π : ℂ) * I * (b : ℂ))⁻¹‖ * I_weight + 1) * (∏ j : Fin n, (c j)⁻¹)) *
          asymptoticRemainderGauge r z := by rw [← mul_assoc]

private lemma hankelLogPolarIntegral_zero_add {θ : ℝ} (hθ : 0 ≤ θ) {f g : ℂ → ℂ}
    (hf_pos : IntegrableOn (fun u : ℝ ↦ f ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0))
    (hg_pos : IntegrableOn (fun u : ℝ ↦ g ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0))
    (hf_neg : IntegrableOn (fun u : ℝ ↦ f ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0))
    (hg_neg : IntegrableOn (fun u : ℝ ↦ g ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0))
    (hf_arc : IntegrableOn (fun ψ : ℝ ↦ f ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ))
    (hg_arc : IntegrableOn (fun ψ : ℝ ↦ g ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ)) :
    Complex.hankelLogPolarIntegral 0 θ (fun w ↦ f w + g w) =
      Complex.hankelLogPolarIntegral 0 θ f + Complex.hankelLogPolarIntegral 0 θ g := by
  have hle : -θ ≤ θ := by linarith
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def,
    Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
  rw [integral_add hf_pos hg_pos, integral_add hf_neg hg_neg]
  have hf_arc' : IntegrableOn (fun ψ : ℝ ↦ f ((0 : ℝ) + (ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := by
    simpa using hf_arc
  have hg_arc' : IntegrableOn (fun ψ : ℝ ↦ g ((0 : ℝ) + (ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := by
    simpa using hg_arc
  rw [integral_add hf_arc' hg_arc']
  ring

private lemma hankelLogPolarIntegral_zero_const_mul {θ : ℝ} (hθ : 0 ≤ θ) (c : ℂ) (f : ℂ → ℂ) :
    Complex.hankelLogPolarIntegral 0 θ (fun w ↦ c * f w) =
      c * Complex.hankelLogPolarIntegral 0 θ f := by
  have hle : -θ ≤ θ := by linarith
  rw [Complex.hankelLogPolarIntegral_def, Complex.hankelLogPolarIntegral_def,
    intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_const_mul, integral_const_mul, integral_const_mul]
  ring

private lemma hankelLogPolarIntegral_zero_finset_sum {ι : Type*} (s : Finset ι) {θ : ℝ}
    (hθ : 0 ≤ θ) (f : ι → ℂ → ℂ)
    (hf_pos : ∀ i ∈ s, IntegrableOn (fun u : ℝ ↦ f i ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0))
    (hf_neg : ∀ i ∈ s, IntegrableOn (fun u : ℝ ↦ f i ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0))
    (hf_arc : ∀ i ∈ s, IntegrableOn (fun ψ : ℝ ↦ f i ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ)) :
    Complex.hankelLogPolarIntegral 0 θ (fun w ↦ ∑ i ∈ s, f i w) =
      ∑ i ∈ s, Complex.hankelLogPolarIntegral 0 θ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hle : -θ ≤ θ := by linarith
    simp [Complex.hankelLogPolarIntegral_def, intervalIntegral.integral_of_le hle]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have h1 := hankelLogPolarIntegral_zero_add hθ (f := f a) (g := fun w ↦ ∑ i ∈ s, f i w)
      (hf_pos a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s fun i hi ↦ hf_pos i (Finset.mem_insert_of_mem hi))
      (hf_neg a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s fun i hi ↦ hf_neg i (Finset.mem_insert_of_mem hi))
      (hf_arc a (Finset.mem_insert_self a s))
      (integrableOn_finset_sum_aux s fun i hi ↦ hf_arc i (Finset.mem_insert_of_mem hi))
    rw [h1, ih (fun i hi ↦ hf_pos i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_neg i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hf_arc i (Finset.mem_insert_of_mem hi))]

/-! ### Quantitative Remainder Bounds (Eqs. (1.6) & (5.21)) -/

private lemma integrableOn_monomial_hankel_ray {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {θ : ℝ}
    (hθ₁ : π * (∏ j : Fin n, α j) / 2 < θ) (hθ₂ : θ ≤ π * (∏ j : Fin n, α j))
    (k : Fin n → ℕ) (s : ℝ) (hs : s = θ ∨ s = -θ) :
    IntegrableOn (fun u : ℝ ↦
      Complex.exp (Complex.exp (((u : ℂ) + (s : ℂ) * I) / ((∏ j : Fin n, α j : ℝ) : ℂ)) +
        (((∑ j : Fin n, α j : ℝ) + 1 - μ) / ((∏ j : Fin n, α j : ℝ) : ℂ)) *
          ((u : ℂ) + (s : ℂ) * I)) *
      ∏ j : Fin n, Complex.exp (((k j : ℂ) - 1) *
        (((u : ℂ) + (s : ℂ) * I) / (betaScale α j : ℂ)))) (Set.Ioi 0) := by
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hbase := integrableOn_hankelPower_ray hb hθ₁ hθ₂ 0
    ((1 - (μ - ∑ j : Fin n, (α j : ℂ) * (k j : ℂ))) / (b : ℂ)) s hs
  refine hbase.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  rw [← Complex.exp_sum, ← Complex.exp_add]
  apply congrArg Complex.exp
  have hsum_k : (∑ j : Fin n, ((k j : ℂ) - 1) *
      (((u : ℂ) + (s : ℂ) * I) / (betaScale α j : ℂ))) =
      (((∑ j : Fin n, (α j : ℂ) * (k j : ℂ)) - (∑ j : Fin n, α j : ℝ)) / (b : ℂ)) *
        ((u : ℂ) + (s : ℂ) * I) := by
    have hterm : ∀ j : Fin n,
        ((k j : ℂ) - 1) * (((u : ℂ) + (s : ℂ) * I) / (betaScale α j : ℂ)) =
          (((α j : ℂ) * (k j : ℂ) - (α j : ℂ)) / (b : ℂ)) * ((u : ℂ) + (s : ℂ) * I) := by
      intro j
      have hβℂ : (betaScale α j : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (betaScale_pos hα j).ne'
      have hβ_eq : (betaScale α j : ℂ) * (α j : ℂ) = (b : ℂ) := by
        exact_mod_cast betaScale_mul_self α j (hα j).ne'
      rw [← hβ_eq]
      field_simp [hβℂ, Complex.ofReal_ne_zero.mpr (hα j).ne']
    simp_rw [hterm, ← Finset.sum_mul, ← Finset.sum_div, Finset.sum_sub_distrib, Complex.ofReal_sum]
  rw [hsum_k]
  simp only [b, Complex.ofReal_prod, Complex.ofReal_sum]
  have hprodℂ : (∏ i : Fin n, (α i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Complex.ofReal_ne_zero.mpr (hα j).ne'
  field_simp [hprodℂ]
  ring

lemma exists_kernel_decomp_constant {n : ℕ} {α : Fin n → ℝ}
    (hα : ∀ j : Fin n, 0 < α j) (μ : ℂ) {θ : ℝ}
    (hθ₁ : π * (∏ j : Fin n, α j) / 2 < θ) (hθ₂ : θ ≤ π * (∏ j : Fin n, α j))
    (r : Fin n → ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (z : Fin n → ℂ) (c : Fin n → ℝ),
      (∀ j : Fin n, 0 < c j) →
      (∀ j : Fin n, 2 ≤ ‖z j‖) →
      (∀ (j : Fin n) (w : ℂ), ((0 ≤ w.re ∧ |w.im| = θ) ∨ (w.re = 0 ∧ |w.im| ≤ θ)) →
        c j * ‖z j‖ ≤ ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖) →
      ‖(2 * (π : ℂ) * I * ((∏ j : Fin n, α j : ℝ) : ℂ))⁻¹ *
          Complex.hankelLogPolarIntegral 0 θ (multivariateHankelKernel α μ z) -
        asymptoticPrincipalSum α μ r z‖ ≤
        K * (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z := by
  obtain ⟨K, hK_pos, hK⟩ := exists_hankel_weight_constant hα μ hθ₁ hθ₂ r
  refine ⟨K, hK_pos, fun z c hc hz2 hlb ↦ ?_⟩
  let b : ℝ := ∏ j : Fin n, α j
  have hb : 0 < b := Finset.prod_pos fun j _ ↦ hα j
  have hθ₀ : 0 < θ := lt_trans (div_pos (mul_pos Real.pi_pos hb) two_pos) hθ₁
  have hz_pos : ∀ j : Fin n, 0 < ‖z j‖ := fun j ↦ lt_of_lt_of_le two_pos (hz2 j)
  have hz_ne : ∀ j : Fin n, z j ≠ 0 := fun j ↦ norm_pos_iff.mp (hz_pos j)
  let monom : (Fin n → ℕ) → ℂ → ℂ := fun k w ↦
    Complex.exp (Complex.exp (w / (b : ℂ)) +
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w) *
    ∏ j : Fin n, Complex.exp (((k j : ℂ) - 1) * (w / (betaScale α j : ℂ)))
  let rem : ℂ → ℂ := fun w ↦
    Complex.exp (Complex.exp (w / (b : ℂ)) +
      (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w) *
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
        (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
      (∏ j ∈ Finset.univ \ I,
        (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
        (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j)))
  have hker_split : ∀ w : ℂ, ((0 ≤ w.re ∧ |w.im| = θ) ∨ (w.re = 0 ∧ |w.im| ≤ θ)) →
      multivariateHankelKernel α μ z w =
        (∑ k ∈ Finset.univ.pi (fun j : Fin n ↦ Finset.Icc 1 (r j)),
          ((-1 : ℂ) ^ n * ∏ j : Fin n, (z j ^ (k j (Finset.mem_univ j)))⁻¹) *
            monom (fun j : Fin n ↦ k j (Finset.mem_univ j)) w) +
        rem w := by
    intro w hw
    have hAz : ∀ j : Fin n, Complex.exp (w / (betaScale α j : ℂ)) ≠ z j := by
      intro j heq
      have hpos_j : 0 < c j * ‖z j‖ := mul_pos (hc j) (hz_pos j)
      have hle_j := hlb j w hw
      rw [heq, sub_self, norm_zero] at hle_j
      linarith
    rw [multivariateHankelKernel_def, div_eq_mul_inv, ← Finset.prod_inv_distrib,
      prod_inv_sub_eq_sum_subsets _ z hz_ne hAz r, mul_add]
    congr 1
    · rw [← mul_assoc, mul_comm _ ((-1 : ℂ) ^ n), mul_assoc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      dsimp only [monom, b]
      have hprod_k : (∏ j : Fin n,
          Complex.exp (w / (betaScale α j : ℂ)) ^ (k j (Finset.mem_univ j) - 1) /
            z j ^ (k j (Finset.mem_univ j))) =
          (∏ j : Fin n, (z j ^ (k j (Finset.mem_univ j)))⁻¹) *
            ∏ j : Fin n, Complex.exp
              ((((k j (Finset.mem_univ j) : ℕ) : ℂ) - 1) * (w / (betaScale α j : ℂ))) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hge1 : 1 ≤ k j (Finset.mem_univ j) :=
          (Finset.mem_Icc.mp (Finset.mem_pi.mp hk j (Finset.mem_univ j))).1
        rw [div_eq_mul_inv, mul_comm, ← Complex.exp_nat_mul, Nat.cast_sub hge1, Nat.cast_one]
      rw [hprod_k]
      ring
    · dsimp only [rem, b]
      congr 1
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_nat_mul]
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← Complex.exp_nat_mul]
  have hmon_pos : ∀ k : Fin n → ℕ,
      IntegrableOn (fun u : ℝ ↦ monom k ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0) := fun k ↦
    integrableOn_monomial_hankel_ray hα μ hθ₁ hθ₂ k θ (Or.inl rfl)
  have hmon_neg : ∀ k : Fin n → ℕ,
      IntegrableOn (fun u : ℝ ↦ monom k ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0) := by
    intro k
    refine (integrableOn_monomial_hankel_ray hα μ hθ₁ hθ₂ k (-θ) (Or.inr rfl)).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    have hw_eq : (u : ℂ) + ((-θ : ℝ) : ℂ) * I = (u : ℂ) - (θ : ℂ) * I := by push_cast; ring
    dsimp only [monom, b]
    rw [hw_eq]
  have hmon_arc : ∀ k : Fin n → ℕ,
      IntegrableOn (fun ψ : ℝ ↦ monom k ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := fun k ↦
    (Continuous.continuousOn (by dsimp only [monom]; fun_prop)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hrem_meas : Measurable rem := by
    dsimp only [rem]
    refine (Continuous.measurable (by fun_prop)).mul ?_
    refine Finset.measurable_sum _ fun I _ ↦ Measurable.mul ?_ ?_
    · refine Finset.measurable_prod _ fun j _ ↦
        Measurable.div (Continuous.measurable (by fun_prop)) ?_
      exact measurable_const.mul ((Continuous.measurable (by fun_prop)).sub measurable_const)
    · refine Finset.measurable_prod _ fun j _ ↦
        Measurable.div (Continuous.measurable (by fun_prop)) ?_
      exact measurable_const.mul ((Continuous.measurable (by fun_prop)).sub measurable_const)
  let c_top : ℂ :=
    (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) +
      ((∑ j : Fin n, (r j : ℝ) / betaScale α j : ℝ) : ℂ)
  let C_dom : ℝ :=
    (4 ^ n : ℝ) * (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z
  have hC_dom_nn : 0 ≤ C_dom := by
    dsimp only [C_dom]
    refine mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le)) ?_
    exact Finset.sum_nonneg fun j _ ↦ by positivity
  have hrem_dom : ∀ w : ℂ, ((0 ≤ w.re ∧ |w.im| = θ) ∨ (w.re = 0 ∧ |w.im| ≤ θ)) →
      ‖rem w‖ ≤ C_dom * ‖Complex.exp (Complex.exp (w / (b : ℂ)) + c_top * w)‖ := by
    intro w hw
    have hw_re : 0 ≤ w.re := by rcases hw with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
    have h1_le_exp : ∀ j : Fin n,
        1 + Real.exp ((r j : ℝ) * w.re / betaScale α j) ≤
          2 * Real.exp ((r j : ℝ) * w.re / betaScale α j) := by
      intro j
      have harg_nn : 0 ≤ (r j : ℝ) * w.re / betaScale α j :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hw_re) (betaScale_pos hα j).le
      linarith [Real.one_le_exp harg_nn]
    have hprod_le : (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) ≤
        (2 ^ n : ℝ) * Real.exp ((∑ j : Fin n, (r j : ℝ) / betaScale α j) * w.re) := by
      calc (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)))
          ≤ ∏ j : Fin n, (2 * Real.exp ((r j : ℝ) * w.re / betaScale α j)) :=
            prod_le_prod_nonneg Finset.univ (fun _ _ ↦ by positivity) (fun j _ ↦ h1_le_exp j)
        _ = (2 ^ n : ℝ) * ∏ j : Fin n, Real.exp ((r j : ℝ) * w.re / betaScale α j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = (2 ^ n : ℝ) * Real.exp ((∑ j : Fin n, (r j : ℝ) / betaScale α j) * w.re) := by
            rw [← Real.exp_sum, Finset.sum_mul]
            congr 2
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            ring
    have hnorm_top : ‖Complex.exp (Complex.exp (w / (b : ℂ)) + c_top * w)‖ =
        ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
          (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
          Real.exp ((∑ j : Fin n, (r j : ℝ) / betaScale α j) * w.re) := by
      dsimp only [c_top]
      have hadd : Complex.exp (w / (b : ℂ)) +
          ((((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) +
            ((∑ j : Fin n, (r j : ℝ) / betaScale α j : ℝ) : ℂ)) * w =
          (Complex.exp (w / (b : ℂ)) +
            (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w) +
            ((∑ j : Fin n, (r j : ℝ) / betaScale α j : ℝ) : ℂ) * w := by ring
      rw [hadd, Complex.exp_add, norm_mul, Complex.norm_exp, Complex.norm_exp]
      congr 2
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hrem_norm : ‖rem w‖ ≤
        ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
          (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
        ((2 ^ n : ℝ) * (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
          (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := by
      dsimp only [rem]
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le _ _).trans ?_
      have hcard_le :
          (((Finset.univ : Finset (Finset (Fin n))).erase ∅).card : ℝ) ≤ (2 ^ n : ℝ) := by
        have h1 : ((Finset.univ : Finset (Finset (Fin n))).erase ∅).card ≤
            (Finset.univ : Finset (Finset (Fin n))).card := Finset.card_erase_le
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hterm_le : ∀ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
          ‖(∏ j ∈ I, Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))) *
            (∏ j ∈ Finset.univ \ I,
              (z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j)))‖ ≤
          (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
            (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z := by
        intro I hI
        obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hI)
        rw [norm_mul, norm_prod, norm_prod]
        let f_in : Fin n → ℝ := fun j ↦
          (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ *
            ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹)
        let f_out : Fin n → ℝ := fun j ↦
          (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ * ‖z j‖⁻¹
        have hp1 : (∏ j ∈ I, ‖Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ))) /
              (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖) ≤ ∏ j ∈ I, f_in j := by
          refine prod_le_prod_nonneg I (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          rw [norm_div, norm_mul, norm_pow, Complex.norm_exp]
          have hre_j : ((r j : ℂ) * (w / (betaScale α j : ℂ))).re =
              (r j : ℝ) * w.re / betaScale α j := by simp [mul_div_assoc]
          rw [hre_j]
          have hden_ge : ‖z j‖ ^ r j * (c j * ‖z j‖) ≤
              ‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖ :=
            mul_le_mul_of_nonneg_left (hlb j w hw) (by positivity)
          have hden_pos : 0 < ‖z j‖ ^ r j * (c j * ‖z j‖) := by
            have := hz_pos j; have := hc j; positivity
          calc Real.exp ((r j : ℝ) * w.re / betaScale α j) /
                (‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖)
              ≤ Real.exp ((r j : ℝ) * w.re / betaScale α j) / (‖z j‖ ^ r j * (c j * ‖z j‖)) :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hden_ge
            _ ≤ f_in j := by
                dsimp only [f_in]
                rw [div_eq_mul_inv, mul_inv, mul_inv]
                have hle1 : Real.exp ((r j : ℝ) * w.re / betaScale α j) ≤
                    1 + Real.exp ((r j : ℝ) * w.re / betaScale α j) := by linarith
                have hrear : Real.exp ((r j : ℝ) * w.re / betaScale α j) *
                    ((‖z j‖ ^ r j)⁻¹ * ((c j)⁻¹ * ‖z j‖⁻¹)) =
                    Real.exp ((r j : ℝ) * w.re / betaScale α j) * (c j)⁻¹ *
                      ((‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹) := by ring
                rw [hrear]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr (hc j).le)) (by positivity)
        have hp2 : (∏ j ∈ Finset.univ \ I,
              ‖(z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))) /
                (z j ^ r j * (Complex.exp (w / (betaScale α j : ℂ)) - z j))‖) ≤
            ∏ j ∈ Finset.univ \ I, f_out j := by
          refine prod_le_prod_nonneg (Finset.univ \ I) (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
          rw [norm_div, norm_mul, norm_pow]
          have hre_j : ((r j : ℂ) * (w / (betaScale α j : ℂ))).re =
              (r j : ℝ) * w.re / betaScale α j := by simp [mul_div_assoc]
          have hnum_le : ‖z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ ≤
              ‖z j‖ ^ r j * (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) := by
            have h1 : ‖z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ ≤
                ‖z j‖ ^ r j + Real.exp ((r j : ℝ) * w.re / betaScale α j) := by
              calc _ ≤ ‖z j ^ r j‖ + ‖Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ :=
                    norm_sub_le _ _
                _ = ‖z j‖ ^ r j + Real.exp ((r j : ℝ) * w.re / betaScale α j) := by
                    rw [norm_pow, Complex.norm_exp, hre_j]
            have hpow_ge1 : 1 ≤ ‖z j‖ ^ r j := one_le_pow₀ (le_trans one_le_two (hz2 j))
            nlinarith [Real.exp_pos ((r j : ℝ) * w.re / betaScale α j)]
          have hden_ge : ‖z j‖ ^ r j * (c j * ‖z j‖) ≤
              ‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖ :=
            mul_le_mul_of_nonneg_left (hlb j w hw) (by positivity)
          have hden_pos : 0 < ‖z j‖ ^ r j * (c j * ‖z j‖) := by
            have := hz_pos j; have := hc j; positivity
          have hzr_ne : ‖z j‖ ^ r j ≠ 0 := pow_ne_zero _ (hz_pos j).ne'
          calc ‖z j ^ r j - Complex.exp ((r j : ℂ) * (w / (betaScale α j : ℂ)))‖ /
                (‖z j‖ ^ r j * ‖Complex.exp (w / (betaScale α j : ℂ)) - z j‖)
              ≤ (‖z j‖ ^ r j * (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) /
                  (‖z j‖ ^ r j * (c j * ‖z j‖)) :=
                div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
            _ = f_out j := by dsimp only [f_out]; field_simp [hzr_ne]
        have hfin_le_fout : ∀ j : Fin n, f_in j ≤ f_out j := by
          intro j; dsimp only [f_in, f_out]
          have hpow_ge1 : (‖z j‖ ^ r j)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (one_le_pow₀ (le_trans one_le_two (hz2 j)))
          have hmul1 : (‖z j‖ ^ r j)⁻¹ * ‖z j‖⁻¹ ≤ ‖z j‖⁻¹ := by
            simpa using mul_le_mul_of_nonneg_right hpow_ge1 (inv_nonneg.mpr (hz_pos j).le)
          have hc_pos := hc j
          exact mul_le_mul_of_nonneg_left hmul1 (by positivity)
        rw [← Finset.mul_prod_erase I f_in hm] at hp1
        have hrest_I : (∏ j ∈ I.erase m, f_in j) ≤ ∏ j ∈ I.erase m, f_out j :=
          prod_le_prod_nonneg (I.erase m)
            (fun j _ ↦ by dsimp only [f_in]; have := hc j; positivity)
            (fun j _ ↦ hfin_le_fout j)
        have hunion : I.erase m ∪ (Finset.univ \ I) = Finset.univ.erase m := by
          ext j; by_cases hjm : j = m <;> by_cases hjI : j ∈ I <;> simp [hjm, hjI, hm]
        have hdisj : Disjoint (I.erase m) (Finset.univ \ I) := by
          rw [Finset.disjoint_left]; intro j hj1 hj2
          exact (Finset.mem_sdiff.mp hj2).2 (Finset.mem_of_mem_erase hj1)
        have hprod_rest : (∏ j ∈ I.erase m, f_out j) * (∏ j ∈ Finset.univ \ I, f_out j) =
            ∏ j ∈ Finset.univ.erase m, f_out j := by
          rw [← Finset.prod_union hdisj, hunion]
        have hcalc_rhs : f_in m * (∏ j ∈ Finset.univ.erase m, f_out j) =
            (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
              (∏ j : Fin n, (c j)⁻¹) * ((‖z m‖ ^ r m)⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹) := by
          have h_all : (∏ j : Fin n, f_out j) =
              (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * (∏ p : Fin n, ‖z p‖⁻¹) := by
            dsimp only [f_out]; rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
          rw [← Finset.mul_prod_erase Finset.univ f_out (Finset.mem_univ m)] at h_all
          dsimp only [f_in, f_out] at h_all ⊢
          calc (1 + Real.exp ((r m : ℝ) * w.re / betaScale α m)) * (c m)⁻¹ *
                ((‖z m‖ ^ r m)⁻¹ * ‖z m‖⁻¹) * ∏ j ∈ Finset.univ.erase m,
                  ((1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) * (c j)⁻¹ * ‖z j‖⁻¹)
              = (‖z m‖ ^ r m)⁻¹ * ((1 + Real.exp ((r m : ℝ) * w.re / betaScale α m)) *
                  (c m)⁻¹ * ‖z m‖⁻¹ * ∏ j ∈ Finset.univ.erase m,
                  ((1 + Real.exp ((r j : ℝ) * w.re / betaScale α j)) *
                    (c j)⁻¹ * ‖z j‖⁻¹)) := by ring
            _ = (‖z m‖ ^ r m)⁻¹ *
                  ((∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                    (∏ j : Fin n, (c j)⁻¹) * (∏ p : Fin n, ‖z p‖⁻¹)) := by rw [h_all]
            _ = _ := by ring
        have hgauge_le : (‖z m‖ ^ r m)⁻¹ * (∏ p : Fin n, ‖z p‖⁻¹) ≤
            asymptoticRemainderGauge r z :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (‖z j‖ ^ r j)⁻¹ * ∏ p : Fin n, ‖z p‖⁻¹)
            (fun j _ ↦ by positivity) (Finset.mem_univ m)
        calc (∏ j ∈ I, _) * (∏ j ∈ Finset.univ \ I, _)
            ≤ (f_in m * ∏ j ∈ I.erase m, f_in j) * ∏ j ∈ Finset.univ \ I, f_out j :=
              mul_le_mul hp1 hp2 (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                (mul_nonneg (by dsimp only [f_in]; have := hc m; positivity)
                  (Finset.prod_nonneg fun j _ ↦ by dsimp only [f_in]; have := hc j; positivity))
          _ ≤ (f_in m * ∏ j ∈ I.erase m, f_out j) * ∏ j ∈ Finset.univ \ I, f_out j :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrest_I (by dsimp only [f_in]; have := hc m; positivity))
                (Finset.prod_nonneg fun j _ ↦ by dsimp only [f_out]; have := hc j; positivity)
          _ = f_in m * (∏ j ∈ Finset.univ.erase m, f_out j) := by rw [mul_assoc, hprod_rest]
          _ = _ := hcalc_rhs
          _ ≤ _ := mul_le_mul_of_nonneg_left hgauge_le (by
                refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity)
                  (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le))
      calc ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, _
          ≤ ∑ _I ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
              (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z :=
            Finset.sum_le_sum hterm_le
        _ = (((Finset.univ : Finset (Finset (Fin n))).erase ∅).card : ℝ) *
              ((∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
                (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 ^ n : ℝ) * ((∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
              (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) :=
            mul_le_mul_of_nonneg_right hcard_le (by
              refine mul_nonneg (mul_nonneg (Finset.prod_nonneg fun j _ ↦ by positivity)
                (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le)) ?_
              exact Finset.sum_nonneg fun j _ ↦ by positivity)
        _ = _ := by ring
    dsimp only [C_dom]
    rw [hnorm_top]
    have h4 : (4 ^ n : ℝ) = (2 ^ n : ℝ) * (2 ^ n : ℝ) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    calc ‖rem w‖
        ≤ ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
              (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
            ((2 ^ n : ℝ) * (∏ j : Fin n, (1 + Real.exp ((r j : ℝ) * w.re / betaScale α j))) *
              (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := hrem_norm
      _ ≤ ‖Complex.exp (Complex.exp (w / (b : ℂ)) +
              (((∑ j : Fin n, α j : ℝ) + 1 - μ) / (b : ℂ)) * w)‖ *
            ((2 ^ n : ℝ) * ((2 ^ n : ℝ) *
                Real.exp ((∑ j : Fin n, (r j : ℝ) / betaScale α j) * w.re)) *
              (∏ j : Fin n, (c j)⁻¹) * asymptoticRemainderGauge r z) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hprod_le (by positivity))
              (Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (hc j).le))
            (Finset.sum_nonneg fun j _ ↦ by positivity)
      _ = _ := by rw [h4]; ring
  have hrem_pos : IntegrableOn (fun u : ℝ ↦ rem ((u : ℂ) + (θ : ℂ) * I)) (Set.Ioi 0) := by
    have hbase :=
      (integrableOn_hankelPower_ray hb hθ₁ hθ₂ 0 c_top θ (Or.inl rfl)).norm.const_mul C_dom
    have hdom : IntegrableOn (fun u : ℝ ↦
        C_dom * ‖Complex.exp (Complex.exp (((u : ℂ) + (θ : ℂ) * I) / (b : ℂ)) +
          c_top * ((u : ℂ) + (θ : ℂ) * I))‖) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun hbase (fun u _ ↦ rfl) measurableSet_Ioi
    refine hdom.mono' (hrem_meas.comp (by fun_prop : Continuous fun u : ℝ ↦
        (u : ℂ) + (θ : ℂ) * I).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hrem_dom ((u : ℂ) + (θ : ℂ) * I)
      (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
  have hrem_neg : IntegrableOn (fun u : ℝ ↦ rem ((u : ℂ) - (θ : ℂ) * I)) (Set.Ioi 0) := by
    have hbase :=
      (integrableOn_hankelPower_ray hb hθ₁ hθ₂ 0 c_top (-θ) (Or.inr rfl)).norm.const_mul C_dom
    have hdom : IntegrableOn (fun u : ℝ ↦
        C_dom * ‖Complex.exp (Complex.exp (((u : ℂ) - (θ : ℂ) * I) / (b : ℂ)) +
          c_top * ((u : ℂ) - (θ : ℂ) * I))‖) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun hbase (fun u _ ↦ ?_) measurableSet_Ioi
      have hw_eq : (u : ℂ) + ((-θ : ℝ) : ℂ) * I = (u : ℂ) - (θ : ℂ) * I := by push_cast; ring
      rw [hw_eq]
    refine hdom.mono' (hrem_meas.comp (by fun_prop : Continuous fun u : ℝ ↦
        (u : ℂ) - (θ : ℂ) * I).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact hrem_dom ((u : ℂ) - (θ : ℂ) * I)
      (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
  have hrem_arc : IntegrableOn (fun ψ : ℝ ↦ rem ((ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := by
    have hdom : IntegrableOn (fun ψ : ℝ ↦
        C_dom * ‖Complex.exp (Complex.exp (((ψ : ℂ) * I) / (b : ℂ)) +
          c_top * ((ψ : ℂ) * I))‖) (Set.Ioc (-θ) θ) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' (hrem_meas.comp (by fun_prop : Continuous fun ψ : ℝ ↦
        (ψ : ℂ) * I).measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with ψ hψ
    exact hrem_dom ((ψ : ℂ) * I)
      (Or.inr ⟨by simp, by simpa using abs_le.mpr ⟨hψ.1.le, hψ.2⟩⟩)
  let S_idx := Finset.univ.pi (fun j : Fin n ↦ Finset.Icc 1 (r j))
  let F_idx : (∀ j ∈ (Finset.univ : Finset (Fin n)), ℕ) → ℂ → ℂ := fun k w ↦
    ((-1 : ℂ) ^ n * ∏ j : Fin n, (z j ^ (k j (Finset.mem_univ j)))⁻¹) *
      monom (fun j : Fin n ↦ k j (Finset.mem_univ j)) w
  have hint_eq : Complex.hankelLogPolarIntegral 0 θ (multivariateHankelKernel α μ z) =
      (∑ k ∈ S_idx, Complex.hankelLogPolarIntegral 0 θ (F_idx k)) +
        Complex.hankelLogPolarIntegral 0 θ rem := by
    have hle : -θ ≤ θ := by linarith
    have hcongr_pos : (∫ u in Set.Ioi (0 : ℝ),
        multivariateHankelKernel α μ z ((u : ℂ) + (θ : ℂ) * I)) =
        ∫ u in Set.Ioi (0 : ℝ),
          ((∑ k ∈ S_idx, F_idx k ((u : ℂ) + (θ : ℂ) * I)) + rem ((u : ℂ) + (θ : ℂ) * I)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      exact hker_split ((u : ℂ) + (θ : ℂ) * I)
        (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
    have hcongr_neg : (∫ u in Set.Ioi (0 : ℝ),
        multivariateHankelKernel α μ z ((u : ℂ) - (θ : ℂ) * I)) =
        ∫ u in Set.Ioi (0 : ℝ),
          ((∑ k ∈ S_idx, F_idx k ((u : ℂ) - (θ : ℂ) * I)) + rem ((u : ℂ) - (θ : ℂ) * I)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      exact hker_split ((u : ℂ) - (θ : ℂ) * I)
        (Or.inl ⟨by simpa using hu.le, by simp [abs_of_pos hθ₀]⟩)
    have hcongr_arc : (∫ ψ in -θ..θ,
        multivariateHankelKernel α μ z ((0 : ℝ) + (ψ : ℂ) * I)) =
        ∫ ψ in -θ..θ,
          ((∑ k ∈ S_idx, F_idx k ((0 : ℝ) + (ψ : ℂ) * I)) + rem ((0 : ℝ) + (ψ : ℂ) * I)) := by
      refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
      rw [Set.uIcc_of_le hle] at hψ
      simp only [Complex.ofReal_zero, zero_add]
      exact hker_split ((ψ : ℂ) * I) (Or.inr ⟨by simp, by simpa using abs_le.mpr hψ⟩)
    have hsum_int_pos : IntegrableOn (fun u : ℝ ↦ ∑ k ∈ S_idx, F_idx k ((u : ℂ) + (θ : ℂ) * I))
        (Set.Ioi 0) :=
      integrableOn_finset_sum_aux S_idx fun k _ ↦
        (hmon_pos (fun j ↦ k j (Finset.mem_univ j))).const_mul _
    have hsum_int_neg : IntegrableOn (fun u : ℝ ↦ ∑ k ∈ S_idx, F_idx k ((u : ℂ) - (θ : ℂ) * I))
        (Set.Ioi 0) :=
      integrableOn_finset_sum_aux S_idx fun k _ ↦
        (hmon_neg (fun j ↦ k j (Finset.mem_univ j))).const_mul _
    have hsum_int_arc : IntegrableOn (fun ψ : ℝ ↦ ∑ k ∈ S_idx, F_idx k ((ψ : ℂ) * I))
        (Set.Ioc (-θ) θ) :=
      integrableOn_finset_sum_aux S_idx fun k _ ↦
        (hmon_arc (fun j ↦ k j (Finset.mem_univ j))).const_mul _
    have hrem_arc0 : IntegrableOn (fun ψ : ℝ ↦ rem ((0 : ℝ) + (ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := by
      simpa using hrem_arc
    have hsum_int_arc0 : IntegrableOn (fun ψ : ℝ ↦ ∑ k ∈ S_idx, F_idx k ((0 : ℝ) + (ψ : ℂ) * I))
        (Set.Ioc (-θ) θ) := by
      simpa using hsum_int_arc
    have hmon_arc0 : ∀ k : Fin n → ℕ,
        IntegrableOn (fun ψ : ℝ ↦ monom k ((0 : ℝ) + (ψ : ℂ) * I)) (Set.Ioc (-θ) θ) := fun k ↦ by
      simpa using hmon_arc k
    simp only [Complex.hankelLogPolarIntegral_def, hcongr_pos, hcongr_neg, hcongr_arc,
      intervalIntegral.integral_of_le hle]
    rw [integral_add hsum_int_pos hrem_pos, integral_add hsum_int_neg hrem_neg,
      integral_add hsum_int_arc0 hrem_arc0,
      integral_finset_sum_aux S_idx (fun k _ ↦ (hmon_pos _).const_mul _),
      integral_finset_sum_aux S_idx (fun k _ ↦ (hmon_neg _).const_mul _),
      integral_finset_sum_aux S_idx (fun k _ ↦ (hmon_arc0 _).const_mul _),
      mul_add, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hprin_eval : (2 * (π : ℂ) * I * (b : ℂ))⁻¹ *
      (∑ k ∈ S_idx, Complex.hankelLogPolarIntegral 0 θ (F_idx k)) =
      asymptoticPrincipalSum α μ r z := by
    rw [Finset.mul_sum, asymptoticPrincipalSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [F_idx]
    rw [hankelLogPolarIntegral_zero_const_mul hθ₀.le, ← mul_assoc,
      mul_comm ((2 * (π : ℂ) * I * (b : ℂ))⁻¹), mul_assoc,
      hankelLogPolarIntegral_monomial_eq_inv_Gamma hα μ hθ₁ hθ₂]
    ring
  dsimp only [b] at hint_eq hprin_eval
  rw [hint_eq, mul_add, hprin_eval, add_sub_cancel_left]
  exact hK z c hc hz2 hlb

end Papers.arxiv_2607_19103
