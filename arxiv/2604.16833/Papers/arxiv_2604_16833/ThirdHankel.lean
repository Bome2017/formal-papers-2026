module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Vasudevarao Allu and Shobhit Kumar,
"Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions",
arXiv:2604.16833 (arXiv:2604.16833v1), https://arxiv.org/abs/2604.16833v1.
Original paper copyright (c) 2026 Vasudevarao Allu and Shobhit Kumar, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2604_16833/README.md.
-/

public import Papers.arxiv_2604_16833.BernsteinTrivariate
public import Papers.arxiv_2604_16833.SchwarzSubordination

/-!
# Sharp Estimate of the Third Hankel Determinant $H_3(1)$ on $\mathcal{C}(\varphi_t)$

This module formalizes the sharp upper bound $|H_3(1)(f)| \le 1 / 144$ and its holomorphic
extremal realization over the Ma–Minda convex class `Complex.IsMaMindaConvex (quadMaMinda t)` from
Section 3 of Vasudevarao Allu and Shobhit Kumar, *Sharp Estimates of Hankel Determinants for
certain classes of convex univalent functions* (`arXiv:2604.16833v1`).

Combining the fifth-order subordination ODE formulas, the polynomial expansion
of $8640 H_3(1)$, the Prokhorov–Szynal decomposition
$8640 H_3(1) = A_1 + B_1 \eta + C_1 \eta^2 + D_1 \rho$, the triangle-inequality
reduction to `hankelThreeMajorant`, and the bivariate/trivariate Bernstein bound
`hankelThreeMajorant ≤ 60`, we prove `‖taylorHankelDet f 3 1‖ ≤ 1 / 144` for every
$t \in [0, 1 / 2]$ (and rational $t = m / n$ with $2 m \le n$), with equality attained on
`Metric.ball (0 : ℂ) 1` by the holomorphic convex function associated with $w(z) = z^3$.

## Main declarations

- `Papers.arxiv_2604_16833.taylorHankelDet_three_one_of_quadMaMinda_subord`,
  `Papers.arxiv_2604_16833.hankelThreeBlockA`, `Papers.arxiv_2604_16833.hankelThreeBlockB`,
  `Papers.arxiv_2604_16833.hankelThreeBlockC`, `Papers.arxiv_2604_16833.hankelThreeBlockD`,
  `Papers.arxiv_2604_16833.taylorHankelDet_three_one_prokhorov_repr`: identities
  `\label{eq:3.15}` and `\label{eq:3.16}` for $8640 H_3(1)$.
- `Papers.arxiv_2604_16833.norm_prokhorov_three_one_le_majorant`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_three_one_le`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_three_one_rat_le`: triangle-inequality bound and
  sharp estimate $|H_3(1)(f)| \le 1 / 144$ on $\mathcal{C}(\varphi_t)$ and
  $\mathcal{C}(\varphi_{m,n})$.
- `Papers.arxiv_2604_16833.schwarzCube`, `Papers.arxiv_2604_16833.extremalH3`,
  `Papers.arxiv_2604_16833.isMaMindaConvex_extremalH3`,
  `Papers.arxiv_2604_16833.deriv_extremalH3`,
  `Papers.arxiv_2604_16833.taylorHankelDet_extremalH3`: explicit cubic-subordination extremal
  function in $\mathcal{C}(\varphi_t)$ attaining $|H_3(1)| = 1 / 144$.
- `Papers.arxiv_2604_16833.isGreatest_norm_taylorHankelDet_three_one`,
  `Papers.arxiv_2604_16833.sSup_norm_taylorHankelDet_three_one`,
  `Papers.arxiv_2604_16833.isGreatest_norm_taylorHankelDet_three_one_rat`: bundled `IsGreatest`
  and `sSup` sharpness theorems on $\mathcal{C}(\varphi_t)$ and $\mathcal{C}(\varphi_{m,n})$.

## Source correspondence

In `GEN_CON_H.tex` (`arXiv:2604.16833v1`):

- Second main theorem (`GEN_CON_H.tex:953-962`, `2197-2200`):
  `norm_taylorHankelDet_three_one_le`, `norm_taylorHankelDet_three_one_rat_le`,
  `isGreatest_norm_taylorHankelDet_three_one`, `sSup_norm_taylorHankelDet_three_one`,
  `isGreatest_norm_taylorHankelDet_three_one_rat`.
- `\label{eq:3.15}` (`GEN_CON_H.tex:990-1001`):
  `taylorHankelDet_three_one_of_quadMaMinda_subord`.
- `\label{eq:3.16}` and triangle-inequality reduction (`GEN_CON_H.tex:1003-1054`):
  `hankelThreeBlockA`, `hankelThreeBlockB`, `hankelThreeBlockC`, `hankelThreeBlockD`,
  `taylorHankelDet_three_one_prokhorov_repr`, `norm_prokhorov_three_one_le_majorant`.
- Extremal sharpness (`GEN_CON_H.tex:2201-2266`): `schwarzCube`, `isSchwarzMap_schwarzCube`,
  `extremalH3`, `isMaMindaConvex_extremalH3`, `deriv_extremalH3`, `taylorHankelDet_extremalH3`.

## Formalization Notes

None in the statement of the main theorem or its extremal function.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

open Complex Filter Metric Set Topology

/-! ### 1. Algebraic identities `(3.15)`–`(3.16)` and sharp upper bound $|H_3(1)| \le 1 / 144$ -/

section ThirdHankelUpperBound

/-- Identity `\label{eq:3.15}` expressing $8640 H_3(1)(f)$ in terms of the Schwarz Taylor
coefficients $c_1, c_2, c_3, c_4$ and parameter $t$. -/
theorem taylorHankelDet_three_one_of_quadMaMinda_subord {t : ℝ} {f w : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hw : IsSchwarzMap w)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda t (w z)) :
    let c₁ := taylorCoeffZero w 1
    let c₂ := taylorCoeffZero w 2
    let c₃ := taylorCoeffZero w 3
    let c₄ := taylorCoeffZero w 4
    8640 * taylorHankelDet f 3 1 =
      -((1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3 : ℝ) : ℂ) * c₁ ^ 6 +
        6 * ((1 - 3 * t + 10 * t ^ 2 : ℝ) : ℂ) * c₁ ^ 4 * c₂ +
        ((-4 + 72 * t : ℝ) : ℂ) * c₂ ^ 3 +
        12 * ((1 - 3 * t + 12 * t ^ 2 : ℝ) : ℂ) * c₁ ^ 3 * c₃ +
        12 * ((3 - 8 * t : ℝ) : ℂ) * c₁ * c₂ * c₃ -
        60 * c₃ ^ 2 + 72 * c₂ * c₄ -
        3 * c₁ ^ 2 *
          (((7 - 8 * t + 56 * t ^ 2 : ℝ) : ℂ) * c₂ ^ 2 +
            12 * ((1 - 2 * t : ℝ) : ℂ) * c₄) := by
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_of_quadMaMinda_subord hf hdf_ne hw hode
  rw [taylorHankelDet_three_one_of_normalized hf.deriv_zero, ha2, ha3, ha4, ha5]
  push_cast
  ring

/-- Coefficient block $A_1(t, p_1, \gamma)$ in `\label{eq:3.16}`. -/
noncomputable def hankelThreeBlockA (t p₁ : ℝ) (γ : ℂ) : ℂ :=
  -((1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3 : ℝ) : ℂ) * (p₁ : ℂ) ^ 6 -
    6 * ((1 - 3 * t + 10 * t ^ 2 : ℝ) : ℂ) * γ * (p₁ : ℂ) ^ 4 * (-1 + (p₁ : ℂ) ^ 2) +
    12 * γ ^ 4 * (p₁ : ℂ) ^ 2 * (-1 + (p₁ : ℂ) ^ 2) ^ 2 -
    3 * γ ^ 2 * (p₁ : ℂ) ^ 2 * (-1 + (p₁ : ℂ) ^ 2) *
      (-7 + 3 * (p₁ : ℂ) ^ 2 + 8 * (t : ℂ) ^ 2 * (-7 + (p₁ : ℂ) ^ 2) +
        4 * (t : ℂ) * (2 + (p₁ : ℂ) ^ 2)) -
    4 * γ ^ 3 * (-1 + (p₁ : ℂ) ^ 2) *
      (-1 - 7 * (p₁ : ℂ) ^ 2 - (p₁ : ℂ) ^ 4 +
        6 * (t : ℂ) * (3 - 2 * (p₁ : ℂ) ^ 2 + 2 * (p₁ : ℂ) ^ 4))

/-- Coefficient block $B_1(t, p_1, \gamma)$ in `\label{eq:3.16}`. -/
noncomputable def hankelThreeBlockB (t p₁ : ℝ) (γ : ℂ) : ℂ :=
  12 * ((-1 + ‖γ‖ ^ 2 : ℝ) : ℂ) * (p₁ : ℂ) * (-1 + (p₁ : ℂ) ^ 2) *
    (((1 - 3 * t + 12 * t ^ 2 : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 +
      2 * γ ^ 2 * (-1 + (p₁ : ℂ) ^ 2) +
      3 * γ * (1 + (p₁ : ℂ) ^ 2) -
      4 * (t : ℂ) * γ * (2 + (p₁ : ℂ) ^ 2))

/-- Coefficient block $C_1(t, p_1, \gamma)$ in `\label{eq:3.16}`. -/
noncomputable def hankelThreeBlockC (t p₁ : ℝ) (γ : ℂ) : ℂ :=
  -12 * ((-1 + ‖γ‖ ^ 2 : ℝ) : ℂ) * (-1 + (p₁ : ℂ) ^ 2) *
    (5 - 5 * (p₁ : ℂ) ^ 2 + 5 * ((‖γ‖ ^ 2 : ℝ) : ℂ) * (-1 + (p₁ : ℂ) ^ 2) -
      3 * (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 +
        2 * γ * (-1 + (p₁ : ℂ) ^ 2)) * starRingEnd ℂ γ)

/-- Coefficient block $D_1(t, p_1, \gamma, \eta)$ in `\label{eq:3.16}`. -/
noncomputable def hankelThreeBlockD (t p₁ : ℝ) (γ η : ℂ) : ℂ :=
  36 * ((-1 + ‖γ‖ ^ 2 : ℝ) : ℂ) * ((-1 + ‖η‖ ^ 2 : ℝ) : ℂ) * (-1 + (p₁ : ℂ) ^ 2) *
    (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2))

/-- Identity `\label{eq:3.16}` rewriting the Prokhorov–Szynal substitution into `(3.15)` as
$A_1 + B_1 \eta + C_1 \eta^2 + D_1 \rho$. -/
theorem taylorHankelDet_three_one_prokhorov_repr (t p₁ : ℝ) (γ η ρ : ℂ)
    {c₁ c₂ c₃ c₄ : ℂ}
    (hc₁ : c₁ = (p₁ : ℂ))
    (hc₂ : c₂ = (1 - c₁ ^ 2) * γ)
    (hc₃ : c₃ = (1 - c₁ ^ 2) * (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) - c₁ * γ ^ 2))
    (hc₄ : c₄ = (1 - c₁ ^ 2) *
      (c₁ ^ 2 * γ ^ 3 -
        ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * (2 * c₁ * γ * η + starRingEnd ℂ γ * η ^ 2) +
        ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) * ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) * ρ)) :
    -((1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3 : ℝ) : ℂ) * c₁ ^ 6 +
        6 * ((1 - 3 * t + 10 * t ^ 2 : ℝ) : ℂ) * c₁ ^ 4 * c₂ +
        ((-4 + 72 * t : ℝ) : ℂ) * c₂ ^ 3 +
        12 * ((1 - 3 * t + 12 * t ^ 2 : ℝ) : ℂ) * c₁ ^ 3 * c₃ +
        12 * ((3 - 8 * t : ℝ) : ℂ) * c₁ * c₂ * c₃ -
        60 * c₃ ^ 2 + 72 * c₂ * c₄ -
        3 * c₁ ^ 2 *
          (((7 - 8 * t + 56 * t ^ 2 : ℝ) : ℂ) * c₂ ^ 2 +
            12 * ((1 - 2 * t : ℝ) : ℂ) * c₄) =
      hankelThreeBlockA t p₁ γ + hankelThreeBlockB t p₁ γ * η +
        hankelThreeBlockC t p₁ γ * η ^ 2 + hankelThreeBlockD t p₁ γ η * ρ := by
  subst hc₂ hc₃ hc₄ hc₁
  dsimp [hankelThreeBlockA, hankelThreeBlockB, hankelThreeBlockC, hankelThreeBlockD]
  push_cast
  ring

private lemma norm_ofReal_of_nonneg_aux {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ = r := by
  rw [Complex.norm_real, Real.norm_of_nonneg hr]

private lemma norm_add_four_le (z₁ z₂ z₃ z₄ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ := by
  have h1 := norm_add_le (z₁ + z₂ + z₃) z₄
  have h2 := norm_add_le (z₁ + z₂) z₃
  have h3 := norm_add_le z₁ z₂
  linarith

private lemma norm_add_five_le (z₁ z₂ z₃ z₄ z₅ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ := by
  have h1 := norm_add_le (z₁ + z₂ + z₃ + z₄) z₅
  have h2 := norm_add_four_le z₁ z₂ z₃ z₄
  linarith

/-- Triangle-inequality bound `‖A₁ + B₁ η + C₁ η² + D₁ ρ‖ ≤ hankelThreeMajorant p₁ ‖γ‖ ‖η‖ t` for
$p_1 \in [0, 1]$, $t \in [0, 1 / 2]$, and $\gamma, \eta, \rho$ in the closed unit disc. -/
theorem norm_prokhorov_three_one_le_majorant {t p₁ : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) (hp : p₁ ∈ Set.Icc (0 : ℝ) 1)
    {γ η ρ : ℂ} (hγ : ‖γ‖ ≤ 1) (hη : ‖η‖ ≤ 1) (hρ : ‖ρ‖ ≤ 1) :
    ‖hankelThreeBlockA t p₁ γ + hankelThreeBlockB t p₁ γ * η +
        hankelThreeBlockC t p₁ γ * η ^ 2 + hankelThreeBlockD t p₁ γ η * ρ‖ ≤
      hankelThreeMajorant p₁ ‖γ‖ ‖η‖ t := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 1 / 2 := ht.2
  have hp0 : 0 ≤ p₁ := hp.1
  have hp1 : p₁ ≤ 1 := hp.2
  have h1p : 0 ≤ 1 - p₁ ^ 2 := by nlinarith
  have h1γ : 0 ≤ 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  have h12t : 0 ≤ 1 - 2 * t := by linarith
  have hcA0 : 0 ≤ (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 := by
    have h1 : 0 ≤ 1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3 := by
      have hid : 1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3 =
          (3 * t - 1) ^ 2 + 12 * t ^ 2 + 4 * t ^ 3 := by ring
      rw [hid]
      positivity
    positivity
  have hcA1 : 0 ≤ 6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2) := by
    have h1 : 0 < 1 - 3 * t + 10 * t ^ 2 := by
      have hsq : 0 ≤ (3 * t - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    positivity
  have hcA2 : 0 ≤ 3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
      (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2)) := by
    have h1 : 0 < 7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2) := by
      have hid : 7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2) =
          (1 - p₁ ^ 2) * (3 + 4 * t + 8 * t ^ 2) + 48 * (t - 1 / 8) ^ 2 + 13 / 4 := by
        ring
      rw [hid]
      positivity
    positivity
  have hcA4 : 0 ≤ 12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2 := by positivity
  have hnormA : ‖hankelThreeBlockA t p₁ γ‖ ≤
      (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 +
        ‖γ‖ * (6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2)) +
        ‖γ‖ ^ 2 * (3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
          (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2))) +
        ‖γ‖ ^ 3 * (4 * (1 - p₁ ^ 2) *
          (1 + 7 * p₁ ^ 2 + p₁ ^ 4 + 6 * t * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4))) +
        ‖γ‖ ^ 4 * (12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2) := by
    let a₀ : ℝ := (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6
    let a₁ : ℝ := 6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2)
    let a₂ : ℝ := 3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
      (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2))
    let a₃₁ : ℝ := 4 * (1 - p₁ ^ 2) * (1 + 7 * p₁ ^ 2 + p₁ ^ 4)
    let a₃₂ : ℝ := 24 * t * (1 - p₁ ^ 2) * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4)
    let a₄ : ℝ := 12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2
    have ha₃₁ : 0 ≤ a₃₁ := by
      dsimp [a₃₁]
      positivity
    have ha₃₂ : 0 ≤ a₃₂ := by
      dsimp [a₃₂]
      have h1 : 0 < 3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4 := by
        have hid : 3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4 = 2 * (p₁ ^ 2 - 1 / 2) ^ 2 + 5 / 2 := by ring
        rw [hid]
        positivity
      positivity
    have hrew : hankelThreeBlockA t p₁ γ =
        -(a₀ : ℂ) + (a₁ : ℂ) * γ + -((a₂ : ℂ) * γ ^ 2) +
          ((-a₃₁ + a₃₂ : ℝ) : ℂ) * γ ^ 3 + (a₄ : ℂ) * γ ^ 4 := by
      dsimp [hankelThreeBlockA, a₀, a₁, a₂, a₃₁, a₃₂, a₄]
      push_cast
      ring
    rw [hrew]
    have h5 := norm_add_five_le (-(a₀ : ℂ)) ((a₁ : ℂ) * γ) (-((a₂ : ℂ) * γ ^ 2))
      (((-a₃₁ + a₃₂ : ℝ) : ℂ) * γ ^ 3) ((a₄ : ℂ) * γ ^ 4)
    rw [norm_neg, norm_neg, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow, norm_pow,
      norm_ofReal_of_nonneg_aux hcA0, norm_ofReal_of_nonneg_aux hcA1,
      norm_ofReal_of_nonneg_aux hcA2, Complex.norm_real, Real.norm_eq_abs,
      norm_ofReal_of_nonneg_aux hcA4] at h5
    have habs3 : |-a₃₁ + a₃₂| ≤ a₃₁ + a₃₂ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hmul3 : |-a₃₁ + a₃₂| * ‖γ‖ ^ 3 ≤ (a₃₁ + a₃₂) * ‖γ‖ ^ 3 :=
      mul_le_mul_of_nonneg_right habs3 (pow_nonneg (norm_nonneg γ) 3)
    have hsum : ‖-(a₀ : ℂ) + (a₁ : ℂ) * γ + -((a₂ : ℂ) * γ ^ 2) +
        ((-a₃₁ + a₃₂ : ℝ) : ℂ) * γ ^ 3 + (a₄ : ℂ) * γ ^ 4‖ ≤
        a₀ + ‖γ‖ * a₁ + ‖γ‖ ^ 2 * a₂ + ‖γ‖ ^ 3 * (a₃₁ + a₃₂) + ‖γ‖ ^ 4 * a₄ := by
      nlinarith
    have hrhs : a₀ + ‖γ‖ * a₁ + ‖γ‖ ^ 2 * a₂ + ‖γ‖ ^ 3 * (a₃₁ + a₃₂) + ‖γ‖ ^ 4 * a₄ =
        (1 - 6 * t + 21 * t ^ 2 + 4 * t ^ 3) * p₁ ^ 6 +
          ‖γ‖ * (6 * (1 - 3 * t + 10 * t ^ 2) * p₁ ^ 4 * (1 - p₁ ^ 2)) +
          ‖γ‖ ^ 2 * (3 * p₁ ^ 2 * (1 - p₁ ^ 2) *
            (7 - 3 * p₁ ^ 2 + 8 * t ^ 2 * (7 - p₁ ^ 2) - 4 * t * (2 + p₁ ^ 2))) +
          ‖γ‖ ^ 3 * (4 * (1 - p₁ ^ 2) *
            (1 + 7 * p₁ ^ 2 + p₁ ^ 4 + 6 * t * (3 - 2 * p₁ ^ 2 + 2 * p₁ ^ 4))) +
          ‖γ‖ ^ 4 * (12 * p₁ ^ 2 * (-1 + p₁ ^ 2) ^ 2) := by
      dsimp [a₀, a₁, a₂, a₃₁, a₃₂, a₄]
      ring
    rwa [hrhs] at hsum
  have hnormB : ‖hankelThreeBlockB t p₁ γ * η‖ ≤
      ‖η‖ * (12 * (1 - ‖γ‖ ^ 2) * p₁ * (1 - p₁ ^ 2) *
        ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * ‖γ‖ ^ 2 * (1 - p₁ ^ 2) +
          3 * ‖γ‖ * (1 + p₁ ^ 2) + 4 * t * ‖γ‖ * (2 + p₁ ^ 2))) := by
    let bfac : ℝ := 12 * (1 - ‖γ‖ ^ 2) * p₁ * (1 - p₁ ^ 2)
    let b₀ : ℝ := (1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2
    let b₁ : ℝ := 2 * (1 - p₁ ^ 2)
    let b₂ : ℝ := 3 * (1 + p₁ ^ 2)
    let b₃ : ℝ := 4 * t * (2 + p₁ ^ 2)
    have hbfac : 0 ≤ bfac := by
      dsimp [bfac]
      positivity
    have hb₀ : 0 ≤ b₀ := by
      dsimp [b₀]
      have hqt : 0 < 1 - 3 * t + 12 * t ^ 2 := by
        have hsq : 0 ≤ (3 * t - 1 / 2) ^ 2 := sq_nonneg _
        nlinarith
      positivity
    have hb₁ : 0 ≤ b₁ := by
      dsimp [b₁]
      positivity
    have hb₂ : 0 ≤ b₂ := by
      dsimp [b₂]
      positivity
    have hb₃ : 0 ≤ b₃ := by
      dsimp [b₃]
      positivity
    have hrew : hankelThreeBlockB t p₁ γ =
        (bfac : ℂ) * ((b₀ : ℂ) + -((b₁ : ℂ) * γ ^ 2) + (b₂ : ℂ) * γ + -((b₃ : ℂ) * γ)) := by
      dsimp [hankelThreeBlockB, bfac, b₀, b₁, b₂, b₃]
      push_cast
      ring
    rw [hrew, norm_mul, norm_mul, norm_ofReal_of_nonneg_aux hbfac]
    have h4 := norm_add_four_le (b₀ : ℂ) (-((b₁ : ℂ) * γ ^ 2)) ((b₂ : ℂ) * γ) (-((b₃ : ℂ) * γ))
    rw [norm_neg, norm_neg, norm_mul, norm_mul, norm_mul, norm_pow,
      norm_ofReal_of_nonneg_aux hb₀, norm_ofReal_of_nonneg_aux hb₁,
      norm_ofReal_of_nonneg_aux hb₂, norm_ofReal_of_nonneg_aux hb₃] at h4
    have hmul : bfac * ‖(b₀ : ℂ) + -((b₁ : ℂ) * γ ^ 2) + (b₂ : ℂ) * γ + -((b₃ : ℂ) * γ)‖ * ‖η‖ ≤
        bfac * (b₀ + b₁ * ‖γ‖ ^ 2 + b₂ * ‖γ‖ + b₃ * ‖γ‖) * ‖η‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hbfac) (norm_nonneg η)
    have hrhs : bfac * (b₀ + b₁ * ‖γ‖ ^ 2 + b₂ * ‖γ‖ + b₃ * ‖γ‖) * ‖η‖ =
        ‖η‖ * (12 * (1 - ‖γ‖ ^ 2) * p₁ * (1 - p₁ ^ 2) *
          ((1 - 3 * t + 12 * t ^ 2) * p₁ ^ 2 + 2 * ‖γ‖ ^ 2 * (1 - p₁ ^ 2) +
            3 * ‖γ‖ * (1 + p₁ ^ 2) + 4 * t * ‖γ‖ * (2 + p₁ ^ 2))) := by
      dsimp [bfac, b₀, b₁, b₂, b₃]
      ring
    rwa [hrhs] at hmul
  have hsub_core : ‖((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)‖ ≤
      (1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2) := by
    let s₁ : ℝ := (1 - 2 * t) * p₁ ^ 2
    let s₂ : ℝ := 2 * (1 - p₁ ^ 2)
    have hs₁ : 0 ≤ s₁ := by
      dsimp [s₁]
      positivity
    have hs₂ : 0 ≤ s₂ := by
      dsimp [s₂]
      positivity
    have hrew : ((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2) =
        (s₁ : ℂ) + -((s₂ : ℂ) * γ) := by
      dsimp [s₁, s₂]
      push_cast
      ring
    rw [hrew]
    have h2 := norm_add_le (s₁ : ℂ) (-((s₂ : ℂ) * γ))
    rw [norm_neg, norm_mul, norm_ofReal_of_nonneg_aux hs₁,
      norm_ofReal_of_nonneg_aux hs₂] at h2
    have hrhs : s₁ + s₂ * ‖γ‖ = (1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2) := by
      dsimp [s₁, s₂]
      ring
    rwa [hrhs] at h2
  have hnormC : ‖hankelThreeBlockC t p₁ γ * η ^ 2‖ ≤
      ‖η‖ ^ 2 * (12 * (1 - ‖γ‖ ^ 2) * (1 - p₁ ^ 2) *
        (5 * (1 - ‖γ‖ ^ 2) * (1 - p₁ ^ 2) +
          3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2)) * ‖γ‖)) := by
    let cfac : ℝ := 12 * (1 - ‖γ‖ ^ 2) * (1 - p₁ ^ 2)
    let c₀ : ℝ := 5 * (1 - ‖γ‖ ^ 2) * (1 - p₁ ^ 2)
    have hcfac : 0 ≤ cfac := by
      dsimp [cfac]
      positivity
    have hc₀ : 0 ≤ c₀ := by
      dsimp [c₀]
      positivity
    have hrew : hankelThreeBlockC t p₁ γ =
        -(cfac : ℂ) * ((c₀ : ℂ) -
          3 * (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)) *
            starRingEnd ℂ γ) := by
      dsimp [hankelThreeBlockC, cfac, c₀]
      push_cast
      ring
    rw [hrew, norm_mul, norm_pow, norm_mul, norm_neg, norm_ofReal_of_nonneg_aux hcfac]
    have hsub := norm_sub_le (c₀ : ℂ)
      (3 * (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)) *
        starRingEnd ℂ γ)
    rw [norm_ofReal_of_nonneg_aux hc₀, norm_mul, norm_mul, Complex.norm_ofNat,
      Complex.norm_conj] at hsub
    have h3 : 3 * ‖((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)‖ * ‖γ‖ ≤
        3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2)) * ‖γ‖ := by
      nlinarith [norm_nonneg γ, hsub_core]
    have hinner : ‖(c₀ : ℂ) -
        3 * (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)) *
          starRingEnd ℂ γ‖ ≤
        c₀ + 3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2)) * ‖γ‖ := by
      linarith
    have hmul : cfac * ‖(c₀ : ℂ) -
        3 * (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)) *
          starRingEnd ℂ γ‖ * ‖η‖ ^ 2 ≤
        cfac * (c₀ + 3 * ((1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2)) * ‖γ‖) * ‖η‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinner hcfac) (sq_nonneg ‖η‖)
    dsimp [cfac, c₀] at hmul ⊢
    linarith
  have hnormD : ‖hankelThreeBlockD t p₁ γ η * ρ‖ ≤
      36 * (1 - ‖γ‖ ^ 2) * (1 - ‖η‖ ^ 2) * (1 - p₁ ^ 2) *
        ((1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2)) := by
    let dfac : ℝ := 36 * (1 - ‖γ‖ ^ 2) * (1 - ‖η‖ ^ 2) * (1 - p₁ ^ 2)
    have hdfac : 0 ≤ dfac := by
      dsimp [dfac]
      positivity
    have hrew : hankelThreeBlockD t p₁ γ η =
        -(dfac : ℂ) * (((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)) := by
      dsimp [hankelThreeBlockD, dfac]
      push_cast
      ring
    rw [hrew, norm_mul, norm_mul, norm_neg, norm_ofReal_of_nonneg_aux hdfac]
    have h1 : dfac * ‖((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)‖ ≤
        dfac * ((1 - 2 * t) * p₁ ^ 2 + 2 * ‖γ‖ * (1 - p₁ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsub_core hdfac
    have h2 : dfac * ‖((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)‖ * ‖ρ‖ ≤
        dfac * ‖((1 - 2 * t : ℝ) : ℂ) * (p₁ : ℂ) ^ 2 + 2 * γ * (-1 + (p₁ : ℂ) ^ 2)‖ :=
      mul_le_of_le_one_right (mul_nonneg hdfac (norm_nonneg _)) hρ
    dsimp [dfac] at h1 h2 ⊢
    linarith
  have h4 := norm_add_four_le (hankelThreeBlockA t p₁ γ) (hankelThreeBlockB t p₁ γ * η)
    (hankelThreeBlockC t p₁ γ * η ^ 2) (hankelThreeBlockD t p₁ γ η * ρ)
  rw [hankelThreeMajorant_apply]
  linarith

/-- **Sharp third Hankel determinant bound on $\mathcal{C}(\varphi_t)$**: for every
$t \in [0, 1 / 2]$ and every $f \in \mathcal{C}(\varphi_t)$,
`‖taylorHankelDet f 3 1‖ ≤ 1 / 144`. -/
theorem norm_taylorHankelDet_three_one_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
    {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    ‖taylorHankelDet f 3 1‖ ≤ 1 / 144 := by
  obtain ⟨u, w, hu, hgu, hw, hc1_im, hc1_re, hode⟩ := exists_rotated_schwarz_nonneg_deriv hf
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  rw [← norm_taylorHankelDet_conj_unit_three_one hf.isNormalizedAnalytic hu]
  change ‖taylorHankelDet g 3 1‖ ≤ 1 / 144
  obtain ⟨hp1_le, γ, η, ρ, hγ, hη, hρ, hc2, hc3, hc4⟩ :=
    exists_prokhorovSzynal_schwarz_coeff_repr hw hc1_im hc1_re
  let p₁ : ℝ := (taylorCoeffZero w 1).re
  have hc1_eq : taylorCoeffZero w 1 = (p₁ : ℂ) := Complex.ext rfl hc1_im
  have hdet8640 := taylorHankelDet_three_one_of_quadMaMinda_subord
    hgu.isNormalizedAnalytic (fun z hz ↦ hgu.deriv_ne_zero hz) hw hode
  dsimp only at hdet8640
  rw [taylorHankelDet_three_one_prokhorov_repr t p₁ γ η ρ hc1_eq hc2 hc3 hc4] at hdet8640
  have hnorm8640 : 8640 * ‖taylorHankelDet g 3 1‖ = ‖(8640 : ℂ) * taylorHankelDet g 3 1‖ := by
    rw [norm_mul, Complex.norm_ofNat]
  have htri := norm_prokhorov_three_one_le_majorant ht ⟨hc1_re, hp1_le⟩ hγ hη hρ
  rw [← hdet8640, ← hnorm8640] at htri
  have h60 := hankelThreeMajorant_le_sixty ⟨hc1_re, hp1_le⟩ ⟨norm_nonneg γ, hγ⟩
    ⟨norm_nonneg η, hη⟩ ht
  linarith

/-- Rational-parameter third Hankel determinant bound: for `m n : ℕ` with `0 < n` and `2 * m ≤ n`,
every `f ∈ Complex.IsMaMindaConvex (quadMaMindaRat m n)` satisfies
`‖taylorHankelDet f 3 1‖ ≤ 1 / 144`. -/
theorem norm_taylorHankelDet_three_one_rat_le {m n : ℕ} (hn : 0 < n) (hmn : 2 * m ≤ n)
    {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMindaRat m n) f) :
    ‖taylorHankelDet f 3 1‖ ≤ 1 / 144 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have ht : (m : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (Nat.cast_nonneg m) hnR.le, (div_le_iff₀ hnR).mpr (by linarith)⟩
  rw [quadMaMindaRat_def] at hf
  exact norm_taylorHankelDet_three_one_le ht hf

end ThirdHankelUpperBound

/-! ### 2. Cubic-subordination extremal function and sharpness of $H_3(1)$ -/

section ThirdHankelExtremal

/-- The cubic Schwarz map $w(z) = z^3$ on `Metric.ball (0 : ℂ) 1`. -/
def schwarzCube (z : ℂ) : ℂ :=
  z ^ 3

/-- `schwarzCube` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_schwarzCube : IsSchwarzMap schwarzCube := by
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 3, fun z hz ↦ ?_, by simp [schwarzCube]⟩
  rw [mem_ball_zero_iff, schwarzCube, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

private lemma taylorCoeffZero_schwarzCube :
    taylorCoeffZero schwarzCube 1 = 0 ∧
      taylorCoeffZero schwarzCube 2 = 0 ∧
      taylorCoeffZero schwarzCube 3 = 1 ∧
      taylorCoeffZero schwarzCube 4 = 0 := by
  have heq : schwarzCube = fun z : ℂ ↦ z ^ 3 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    simp
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    simp
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    simp

/-- Extremal convex function $f_{3,t} \in \mathcal{C}(\varphi_t)$ realizing
$1 + z f''(z) / f'(z) = 1 + z^3 + t z^6$ via $w(z) = z^3$. -/
noncomputable def extremalH3 (t : ℝ) (z : ℂ) : ℂ :=
  subordConvexFun (quadMaMinda t) schwarzCube z

/-- Membership of `extremalH3 t` in `Complex.IsMaMindaConvex (quadMaMinda t)`. -/
theorem isMaMindaConvex_extremalH3 (t : ℝ) :
    IsMaMindaConvex (quadMaMinda t) (extremalH3 t) :=
  isMaMindaConvex_subordConvexFun (differentiableOn_quadMaMinda t) (quadMaMinda_zero t)
    isSchwarzMap_schwarzCube

/-- Closed-form derivative $f'_{3,t}(z) = \exp(z^3 / 3 + t z^6 / 6)$ on `Metric.ball (0 : ℂ) 1`. -/
theorem deriv_extremalH3 (t : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (extremalH3 t) z = Complex.exp (z ^ 3 / 3 + (t : ℂ) * z ^ 6 / 6) := by
  have hQ_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      subordLogKernel (quadMaMinda t) schwarzCube ζ = ζ ^ 3 / 3 + (t : ℂ) * ζ ^ 6 / 6 := by
    have hd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun u ↦ subordLogKernel (quadMaMinda t) schwarzCube u -
          (u ^ 3 / 3 + (t : ℂ) * u ^ 6 / 6)) 0 ζ := fun ζ hζ ↦ by
      have h1 := hasDerivAt_subordLogKernel (differentiableOn_quadMaMinda t)
        isSchwarzMap_schwarzCube hζ
      have hds_eq : dslope (quadMaMinda t ∘ schwarzCube) 0 ζ = ζ ^ 2 + (t : ℂ) * ζ ^ 5 := by
        by_cases hζ0 : ζ = 0
        · subst hζ0
          rw [dslope_same]
          have hc : HasDerivAt (quadMaMinda t ∘ schwarzCube) 0 0 := by
            have hcub : HasDerivAt schwarzCube 0 0 :=
              (hasDerivAt_pow 3 (0 : ℂ)).congr_deriv (by ring)
            exact ((hasDerivAt_quadMaMinda t (schwarzCube 0)).comp 0 hcub).congr_deriv (by ring)
          simp [hc.deriv]
        · rw [dslope_of_ne _ hζ0, slope_def_field]
          simp only [Function.comp_apply, schwarzCube, zero_pow (by decide : 3 ≠ 0),
            quadMaMinda_apply, sub_zero]
          field_simp [hζ0]
          ring
      have hp1 : HasDerivAt (fun u : ℂ ↦ u ^ 3 / 3) (ζ ^ 2) ζ :=
        ((hasDerivAt_pow 3 ζ).div_const 3).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u ^ 6 / 6) ((t : ℂ) * ζ ^ 5) ζ :=
        (((hasDerivAt_pow 6 ζ).const_mul (t : ℂ)).div_const 6).congr_deriv (by ring)
      exact (h1.sub (hp1.add hp2)).congr_deriv (by rw [hds_eq]; ring)
    intro ζ hζ
    refine sub_eq_zero.mp ?_
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) hζ (mem_ball_self one_pos)).trans (by simp)
  change deriv (subordConvexFun (quadMaMinda t) schwarzCube) z = _
  rw [(hasDerivAt_subordConvexFun (differentiableOn_quadMaMinda t)
    isSchwarzMap_schwarzCube hz).deriv, hQ_eq z hz]

/-- Exact Taylor coefficients $a_2 = 0, a_3 = 0, a_4 = 1 / 12, a_5 = 0$ and third Hankel
determinant $H_3(1)(f_{3,t}) = -1 / 144$, $|H_3(1)(f_{3,t})| = 1 / 144$. -/
theorem taylorHankelDet_extremalH3 (t : ℝ) :
    taylorCoeffZero (extremalH3 t) 2 = 0 ∧
      taylorCoeffZero (extremalH3 t) 3 = 0 ∧
      taylorCoeffZero (extremalH3 t) 4 = 1 / 12 ∧
      taylorCoeffZero (extremalH3 t) 5 = 0 ∧
      taylorHankelDet (extremalH3 t) 3 1 = -1 / 144 ∧
      ‖taylorHankelDet (extremalH3 t) 3 1‖ = 1 / 144 := by
  have hmc := isMaMindaConvex_extremalH3 t
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (extremalH3 t)) z / deriv (extremalH3 t) z =
        quadMaMinda t (schwarzCube z) :=
    fun z hz ↦ one_add_mul_deriv_div_subordConvexFun (differentiableOn_quadMaMinda t)
      (quadMaMinda_zero t) isSchwarzMap_schwarzCube hz
  obtain ⟨ha2, ha3, ha4, ha5⟩ := taylorCoeffZero_of_quadMaMinda_subord
    hmc.isNormalizedAnalytic (fun z hz ↦ hmc.deriv_ne_zero hz) isSchwarzMap_schwarzCube hode
  obtain ⟨hc1, hc2, hc3, hc4⟩ := taylorCoeffZero_schwarzCube
  rw [hc1] at ha2
  rw [hc1, hc2] at ha3
  rw [hc1, hc2, hc3] at ha4
  rw [hc1, hc2, hc3, hc4] at ha5
  have ha2' : taylorCoeffZero (extremalH3 t) 2 = 0 := by
    rw [ha2]
    norm_num
  have ha3' : taylorCoeffZero (extremalH3 t) 3 = 0 := by
    rw [ha3]
    norm_num
  have ha4' : taylorCoeffZero (extremalH3 t) 4 = 1 / 12 := by
    rw [ha4]
    norm_num
  have ha5' : taylorCoeffZero (extremalH3 t) 5 = 0 := by
    rw [ha5]
    norm_num
  have hdet : taylorHankelDet (extremalH3 t) 3 1 = -1 / 144 := by
    rw [taylorHankelDet_three_one_of_normalized hmc.isNormalizedAnalytic.deriv_zero,
      ha2', ha3', ha4', ha5']
    norm_num
  refine ⟨ha2', ha3', ha4', ha5', hdet, ?_⟩
  rw [hdet]
  norm_num

/-- **Bundled sharpness theorem for $|H_3(1)|$ on $\mathcal{C}(\varphi_t)$**: for every
$t \in [0, 1 / 2]$, `1 / 144` is the greatest value of `‖taylorHankelDet f 3 1‖` over
`f ∈ Complex.IsMaMindaConvex (quadMaMinda t)`. -/
theorem isGreatest_norm_taylorHankelDet_three_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsGreatest
      ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsMaMindaConvex (quadMaMinda t) f})
      (1 / 144) := by
  refine ⟨⟨extremalH3 t, isMaMindaConvex_extremalH3 t,
    (taylorHankelDet_extremalH3 t).2.2.2.2.2⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_three_one_le ht hf

/-- Supremum formulation of the sharp third Hankel determinant bound on $\mathcal{C}(\varphi_t)$.
-/
theorem sSup_norm_taylorHankelDet_three_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) '' {f | IsMaMindaConvex (quadMaMinda t) f}) =
      1 / 144 :=
  (isGreatest_norm_taylorHankelDet_three_one ht).csSup_eq

/-- Rational-parameter sharpness theorem for $|H_3(1)|$ on $\mathcal{C}(\varphi_{m,n})$ when
$0 < n$ and $2 m \le n$. -/
theorem isGreatest_norm_taylorHankelDet_three_one_rat {m n : ℕ} (hn : 0 < n) (hmn : 2 * m ≤ n) :
    IsGreatest
      ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) ''
        {f | IsMaMindaConvex (quadMaMindaRat m n) f})
      (1 / 144) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have ht : (m : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (Nat.cast_nonneg m) hnR.le, (div_le_iff₀ hnR).mpr (by linarith)⟩
  rw [quadMaMindaRat_def]
  exact isGreatest_norm_taylorHankelDet_three_one ht

end ThirdHankelExtremal

end Papers.arxiv_2604_16833
