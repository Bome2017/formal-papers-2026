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

public import Papers.arxiv_2604_16833.SchwarzSubordination

/-!
# Sharp Estimate of the Second Hankel Determinant $H_2(2)$ on $\mathcal{C}(\varphi_t)$

This module formalizes the sharp upper bound and extremal functions for the second Hankel
determinant $H_2(2)(f) = a_2 a_4 - a_3^2$ over the Ma–Minda convex class
`Complex.IsMaMindaConvex (quadMaMinda t)` from Section 3 of Vasudevarao Allu and Shobhit Kumar,
*Sharp Estimates of Hankel Determinants for certain classes of convex univalent functions*
(`arXiv:2604.16833v1`).

For $t \in [0, 1 / 2]$ (including rational $t = m / n$ with $2 m \le n$), every
$f \in \mathcal{C}(\varphi_t)$ satisfies
$$|H_2(2)(f)| \le \begin{cases}
  \dfrac{1}{36}, & 0 \le t \le \dfrac{1}{4}, \\[6pt]
  \dfrac{1}{144}\left(4 + \dfrac{(4 t - 1)^2}{8 + 20 t - 16 t^2}\right), &
    \dfrac{1}{4} \le t \le \dfrac{1}{2},
\end{cases}$$
with equality attained on `Metric.ball (0 : ℂ) 1` by the holomorphic realizations associated with
$w(z) = z^2$ for $0 \le t \le 1 / 4$ and $w_x(z) = z (x - z) / (1 - x z)$ with
$x = \sqrt{(4 t - 1) / (4 + 10 t - 8 t^2)}$ for $1 / 4 \le t \le 1 / 2$.

## Main declarations

- `Papers.arxiv_2604_16833.secondHankelBound`: the piecewise sharp upper bound on $|H_2(2)(f)|$
  for $t \in [0, 1 / 2]$.
- `Papers.arxiv_2604_16833.norm_taylorHankelDet_two_two_le`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_two_two_le_of_le_quarter`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_two_two_le_of_quarter_le`,
  `Papers.arxiv_2604_16833.norm_taylorHankelDet_two_two_rat_le`: sharp upper bounds for
  $f \in \mathcal{C}(\varphi_t)$ and $f \in \mathcal{C}(\varphi_{m,n})$.
- `Papers.arxiv_2604_16833.schwarzSq`, `Papers.arxiv_2604_16833.extremalH2Low`,
  `Papers.arxiv_2604_16833.extremalParamX`, `Papers.arxiv_2604_16833.schwarzMoebius`,
  `Papers.arxiv_2604_16833.extremalH2High`, `Papers.arxiv_2604_16833.extremalH2`: explicit
  holomorphic extremal functions in $\mathcal{C}(\varphi_t)$ attaining `secondHankelBound t`.
- `Papers.arxiv_2604_16833.isGreatest_norm_taylorHankelDet_two_two`,
  `Papers.arxiv_2604_16833.sSup_norm_taylorHankelDet_two_two`,
  `Papers.arxiv_2604_16833.isGreatest_norm_taylorHankelDet_two_two_rat`: bundled `IsGreatest`
  and `sSup` sharpness theorems on $\mathcal{C}(\varphi_t)$ and $\mathcal{C}(\varphi_{m,n})$.

## Source correspondence

In `GEN_CON_H.tex` (`arXiv:2604.16833v1`):

- First main theorem (`GEN_CON_H.tex:643-658`): `secondHankelBound`,
  `norm_taylorHankelDet_two_two_le`, `norm_taylorHankelDet_two_two_le_of_le_quarter`,
  `norm_taylorHankelDet_two_two_le_of_quarter_le`, `norm_taylorHankelDet_two_two_rat_le`,
  `isGreatest_norm_taylorHankelDet_two_two`, `sSup_norm_taylorHankelDet_two_two`,
  `isGreatest_norm_taylorHankelDet_two_two_rat`.
- `\label{eq:3.9}` (`GEN_CON_H.tex:685-689`): `taylorHankelDet_two_two_of_quadMaMinda_subord`.
- `\label{eq:3.10}` (`GEN_CON_H.tex:695-700`): `taylorHankelDet_two_two_prokhorov_repr`.
- `\label{eq:3.11}`, `\label{eq:3.12}` (`GEN_CON_H.tex:702-823`): `secondHankelAuxF1`,
  `secondHankelQuadPsi`, `norm_taylorHankelDet_two_two_le_secondHankelAuxF1`,
  `secondHankelAuxF1_le_quadPsi`, `secondHankelQuadPsi_le_bound`.
- Extremal sharpness (`GEN_CON_H.tex:824-952`): `schwarzSq`, `extremalH2Low`,
  `deriv_extremalH2Low`, `taylorHankelDet_extremalH2Low`, `extremalParamX`, `schwarzMoebius`,
  `extremalH2High`, `taylorCoeffZero_extremalH2High`, `norm_taylorHankelDet_extremalH2High`,
  `extremalH2`, `isMaMindaConvex_extremalH2`, `norm_taylorHankelDet_extremalH2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_16833

open Complex Filter Metric Set Topology

/-! ### 1. Piecewise bound and algebraic reduction of $144 H_2(2)$ -/

section UpperBound

/-- Piecewise sharp upper bound on `‖taylorHankelDet f 2 2‖` over
`Complex.IsMaMindaConvex (quadMaMinda t)`. -/
noncomputable def secondHankelBound (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 1 / 36
  else (1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2))

/-- Definitional formula for `secondHankelBound`. -/
theorem secondHankelBound_def (t : ℝ) :
    secondHankelBound t =
      if t ≤ 1 / 4 then 1 / 36
      else (1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2)) := by
  rfl

/-- Evaluation of `secondHankelBound t` on `[0, 1 / 4]`. -/
theorem secondHankelBound_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) :
    secondHankelBound t = 1 / 36 := by
  simp only [secondHankelBound_def, ht, ↓reduceIte]

/-- Evaluation of `secondHankelBound t` on `[1 / 4, 1 / 2]` (including continuity at `t = 1 / 4`).
-/
theorem secondHankelBound_of_quarter_le {t : ℝ} (ht : 1 / 4 ≤ t) :
    secondHankelBound t =
      (1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2)) := by
  rw [secondHankelBound_def]
  split_ifs with hle
  · have hteq : t = 1 / 4 := le_antisymm hle ht
    subst hteq
    norm_num
  · rfl

/-- Auxiliary quadratic majorant $F_1(y)$ in $y = \|\gamma\| \in [0, 1]$. -/
def secondHankelAuxF1 (t x y : ℝ) : ℝ :=
  (4 * t ^ 2 - t + 1) * x ^ 4 + (4 * t + 1) * x ^ 2 * (1 - x ^ 2) * y +
    (1 - x ^ 2) * (4 + 2 * x ^ 2 - 6 * x) * y ^ 2 + 6 * x * (1 - x ^ 2)

/-- Concave quadratic polynomial $\psi_t(s) = 4 + (4 t - 1) s + (4 t^2 - 5 t - 2) s^2$ in
$s = x^2 \in [0, 1]$. -/
def secondHankelQuadPsi (t s : ℝ) : ℝ :=
  4 + (4 * t - 1) * s + (4 * t ^ 2 - 5 * t - 2) * s ^ 2

/-- Identity `\label{eq:3.9}` expressing $144 H_2(2)(f)$ in terms of the Schwarz Taylor
coefficients $c_1, c_2, c_3$ and parameter $t$. -/
theorem taylorHankelDet_two_two_of_quadMaMinda_subord {t : ℝ} {f w : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hdf_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0)
    (hw : IsSchwarzMap w)
    (hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv f) z / deriv f z = quadMaMinda t (w z)) :
    let c₁ := taylorCoeffZero w 1
    let c₂ := taylorCoeffZero w 2
    let c₃ := taylorCoeffZero w 3
    144 * taylorHankelDet f 2 2 =
      ((4 * t + 1 : ℝ) : ℂ) * c₁ ^ 2 * c₂ + 6 * c₁ * c₃ - 4 * c₂ ^ 2 -
        ((4 * t ^ 2 - t + 1 : ℝ) : ℂ) * c₁ ^ 4 := by
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_of_quadMaMinda_subord hf hdf_ne hw hode
  rw [taylorHankelDet_two_two, ha2, ha3, ha4]
  push_cast
  ring

/-- Identity `\label{eq:3.10}` expressing $144 H_2(2)(f)$ in Prokhorov–Szynal coordinates
$(x, \gamma, \eta)$ when $c_1 = x \in \mathbb{R}$. -/
theorem taylorHankelDet_two_two_prokhorov_repr (t x : ℝ) (γ η : ℂ) :
    let c₁ : ℂ := (x : ℂ)
    let c₂ : ℂ := (1 - c₁ ^ 2) * γ
    let c₃ : ℂ := (1 - c₁ ^ 2) * (η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) - c₁ * γ ^ 2)
    ((4 * t + 1 : ℝ) : ℂ) * c₁ ^ 2 * c₂ + 6 * c₁ * c₃ - 4 * c₂ ^ 2 -
        ((4 * t ^ 2 - t + 1 : ℝ) : ℂ) * c₁ ^ 4 =
      -(((4 * t ^ 2 - t + 1) * x ^ 4 : ℝ) : ℂ) +
        (((4 * t + 1) * x ^ 2 * (1 - x ^ 2) : ℝ) : ℂ) * γ -
        ((2 * (1 - x ^ 2) * (2 + x ^ 2) : ℝ) : ℂ) * γ ^ 2 +
        ((6 * x * (1 - x ^ 2) * (1 - ‖γ‖ ^ 2) : ℝ) : ℂ) * η := by
  intro c₁ c₂ c₃
  dsimp [c₁, c₂, c₃]
  push_cast
  ring

/-- Triangle-inequality estimate `\label{eq:3.11}`–`\label{eq:3.12}` bounding the Prokhorov–Szynal
expression for $144 |H_2(2)|$ by `secondHankelAuxF1 t x ‖γ‖`. -/
theorem norm_prokhorov_two_two_le_secondHankelAuxF1 {t x : ℝ} (ht0 : 0 ≤ t)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {γ η : ℂ} (hγ : ‖γ‖ ≤ 1) (hη : ‖η‖ ≤ 1) :
    ‖-(((4 * t ^ 2 - t + 1) * x ^ 4 : ℝ) : ℂ) +
        (((4 * t + 1) * x ^ 2 * (1 - x ^ 2) : ℝ) : ℂ) * γ -
        ((2 * (1 - x ^ 2) * (2 + x ^ 2) : ℝ) : ℂ) * γ ^ 2 +
        ((6 * x * (1 - x ^ 2) * (1 - ‖γ‖ ^ 2) : ℝ) : ℂ) * η‖ ≤
      secondHankelAuxF1 t x ‖γ‖ := by
  let A : ℝ := (4 * t ^ 2 - t + 1) * x ^ 4
  let B : ℝ := (4 * t + 1) * x ^ 2 * (1 - x ^ 2)
  let C : ℝ := 2 * (1 - x ^ 2) * (2 + x ^ 2)
  let D : ℝ := 6 * x * (1 - x ^ 2) * (1 - ‖γ‖ ^ 2)
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have h1γ2 : 0 ≤ 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have h4t : 0 < 4 * t ^ 2 - t + 1 := by
    have hsq : 0 ≤ (2 * t - 1 / 4) ^ 2 := sq_nonneg _
    linarith
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    positivity
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have htri1 := norm_add_le
    (-(A : ℂ) + (B : ℂ) * γ - (C : ℂ) * γ ^ 2) ((D : ℂ) * η)
  have htri2 := norm_sub_le (-(A : ℂ) + (B : ℂ) * γ) ((C : ℂ) * γ ^ 2)
  have htri3 := norm_add_le (-(A : ℂ)) ((B : ℂ) * γ)
  have hnA : ‖-(A : ℂ)‖ = A := by
    rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hA]
  have hnB : ‖(B : ℂ) * γ‖ = B * ‖γ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hB]
  have hnC : ‖(C : ℂ) * γ ^ 2‖ = C * ‖γ‖ ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hC]
  have hnD : ‖(D : ℂ) * η‖ ≤ D := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hD]
    exact mul_le_of_le_one_right hD hη
  have hsum_eq : A + B * ‖γ‖ + C * ‖γ‖ ^ 2 + D = secondHankelAuxF1 t x ‖γ‖ := by
    dsimp [A, B, C, D, secondHankelAuxF1]
    ring
  change ‖-(A : ℂ) + (B : ℂ) * γ - (C : ℂ) * γ ^ 2 + (D : ℂ) * η‖ ≤ secondHankelAuxF1 t x ‖γ‖
  linarith

/-- Monotonicity bound $F_1(y) \le F_1(1) = \psi_t(x^2)$ on $y \in [0, 1]$ for $t \ge 0$ and
$x \in [0, 1]$. -/
theorem secondHankelAuxF1_le_quadPsi {t x y : ℝ} (ht0 : 0 ≤ t)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    secondHankelAuxF1 t x y ≤ secondHankelQuadPsi t (x ^ 2) := by
  have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hpoly : 0 ≤ 4 + 2 * x ^ 2 - 6 * x := by
    have hfac : 4 + 2 * x ^ 2 - 6 * x = 2 * (1 - x) * (2 - x) := by ring
    rw [hfac]
    nlinarith
  have hc1 : 0 ≤ (4 * t + 1) * x ^ 2 * (1 - x ^ 2) := by positivity
  have hc2 : 0 ≤ (1 - x ^ 2) * (4 + 2 * x ^ 2 - 6 * x) := mul_nonneg h1x2 hpoly
  have hy2 : y ^ 2 ≤ 1 := by nlinarith
  have hdiff : secondHankelQuadPsi t (x ^ 2) - secondHankelAuxF1 t x y =
      (4 * t + 1) * x ^ 2 * (1 - x ^ 2) * (1 - y) +
        (1 - x ^ 2) * (4 + 2 * x ^ 2 - 6 * x) * (1 - y ^ 2) := by
    dsimp [secondHankelAuxF1, secondHankelQuadPsi]
    ring
  nlinarith

/-- Sharp upper bound $\psi_t(s) \le 144 \cdot \mathrm{secondHankelBound}(t)$ for all
$s \in [0, 1]$ and $t \in [0, 1 / 2]$. -/
theorem secondHankelQuadPsi_le_bound {t s : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (hs0 : 0 ≤ s) :
    secondHankelQuadPsi t s ≤ 144 * secondHankelBound t := by
  have hconc : 4 * t ^ 2 - 5 * t - 2 < 0 := by nlinarith
  rw [secondHankelBound_def]
  split_ifs with hq
  · have hlin : (4 * t - 1) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hs0
    have hsq : (4 * t ^ 2 - 5 * t - 2) * s ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hconc.le (sq_nonneg s)
    dsimp [secondHankelQuadPsi]
    linarith
  · push Not at hq
    let A : ℝ := 2 + 5 * t - 4 * t ^ 2
    have hA_pos : 0 < A := by
      dsimp [A]
      linarith
    have hden4 : 8 + 20 * t - 16 * t ^ 2 = 4 * A := by
      dsimp [A]
      ring
    have hden2 : 4 + 10 * t - 8 * t ^ 2 = 2 * A := by
      dsimp [A]
      ring
    have hid : 144 * ((1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2))) -
        secondHankelQuadPsi t s =
        A * (s - (4 * t - 1) / (2 * A)) ^ 2 := by
      rw [hden4, secondHankelQuadPsi]
      field_simp [hA_pos.ne']
      dsimp [A]
      ring
    have hnonneg : 0 ≤ A * (s - (4 * t - 1) / (2 * A)) ^ 2 := by positivity
    linarith

/-- **Sharp second Hankel determinant bound on $\mathcal{C}(\varphi_t)$**: for every
$t \in [0, 1 / 2]$ and every $f \in \mathcal{C}(\varphi_t)$,
`‖taylorHankelDet f 2 2‖ ≤ secondHankelBound t`. -/
theorem norm_taylorHankelDet_two_two_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2))
    {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    ‖taylorHankelDet f 2 2‖ ≤ secondHankelBound t := by
  obtain ⟨u, w, hu, hgu, hw, hc1_im, hc1_re, hode⟩ := exists_rotated_schwarz_nonneg_deriv hf
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  rw [← norm_taylorHankelDet_conj_unit_two_two hf.isNormalizedAnalytic hu]
  change ‖taylorHankelDet g 2 2‖ ≤ secondHankelBound t
  obtain ⟨hx1, γ, η, _, hγ, hη, _, hc2, hc3, _⟩ :=
    exists_prokhorovSzynal_schwarz_coeff_repr hw hc1_im hc1_re
  let x : ℝ := (taylorCoeffZero w 1).re
  have hc1_eq : taylorCoeffZero w 1 = (x : ℂ) := Complex.ext rfl hc1_im
  have hdet144 := taylorHankelDet_two_two_of_quadMaMinda_subord
    hgu.isNormalizedAnalytic (fun z hz ↦ hgu.deriv_ne_zero hz) hw hode
  dsimp only at hdet144
  rw [hc2, hc3, hc1_eq] at hdet144
  rw [taylorHankelDet_two_two_prokhorov_repr t x γ η] at hdet144
  have hnorm144 : 144 * ‖taylorHankelDet g 2 2‖ = ‖(144 : ℂ) * taylorHankelDet g 2 2‖ := by
    rw [norm_mul, Complex.norm_ofNat]
  have hstep1 := norm_prokhorov_two_two_le_secondHankelAuxF1 ht.1 hc1_re hx1 hγ hη
  rw [← hdet144, ← hnorm144] at hstep1
  have hstep2 := secondHankelAuxF1_le_quadPsi ht.1 hc1_re hx1 (norm_nonneg γ) hγ
  have hstep3 := secondHankelQuadPsi_le_bound ht.1 ht.2 (sq_nonneg x)
  linarith

/-- Low-parameter specialization ($0 \le t \le 1 / 4$): `‖taylorHankelDet f 2 2‖ ≤ 1 / 36` for all
`f ∈ Complex.IsMaMindaConvex (quadMaMinda t)`. -/
theorem norm_taylorHankelDet_two_two_le_of_le_quarter {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) (1 / 4)) {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    ‖taylorHankelDet f 2 2‖ ≤ 1 / 36 := by
  have ht_half : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1, by linarith [ht.2]⟩
  simpa [secondHankelBound_of_le_quarter ht.2] using
    norm_taylorHankelDet_two_two_le ht_half hf

/-- High-parameter specialization ($1 / 4 \le t \le 1 / 2$):
`‖taylorHankelDet f 2 2‖ ≤ (1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2))` for all
`f ∈ Complex.IsMaMindaConvex (quadMaMinda t)`. -/
theorem norm_taylorHankelDet_two_two_le_of_quarter_le {t : ℝ}
    (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMinda t) f) :
    ‖taylorHankelDet f 2 2‖ ≤
      (1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2)) := by
  have ht_half : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.1], ht.2⟩
  rw [← secondHankelBound_of_quarter_le ht.1]
  exact norm_taylorHankelDet_two_two_le ht_half hf

/-- Rational-parameter second Hankel determinant bound: for `m n : ℕ` with `0 < n` and `2 * m ≤ n`,
every `f ∈ Complex.IsMaMindaConvex (quadMaMindaRat m n)` satisfies
`‖taylorHankelDet f 2 2‖ ≤ secondHankelBound ((m : ℝ) / (n : ℝ))`. -/
theorem norm_taylorHankelDet_two_two_rat_le {m n : ℕ} (hn : 0 < n) (hmn : 2 * m ≤ n)
    {f : ℂ → ℂ} (hf : IsMaMindaConvex (quadMaMindaRat m n) f) :
    ‖taylorHankelDet f 2 2‖ ≤ secondHankelBound ((m : ℝ) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have ht : (m : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (Nat.cast_nonneg m) hnR.le, (div_le_iff₀ hnR).mpr (by linarith)⟩
  rw [quadMaMindaRat_def] at hf
  exact norm_taylorHankelDet_two_two_le ht hf

end UpperBound

/-! ### 2. Explicit holomorphic extremal functions and sharpness of $H_2(2)$ -/

section ExtremalSharpness

/-- The quadratic Schwarz map $w(z) = z^2$ on `Metric.ball (0 : ℂ) 1`. -/
def schwarzSq (z : ℂ) : ℂ :=
  z ^ 2

/-- `schwarzSq` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_schwarzSq : IsSchwarzMap schwarzSq := by
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 2, fun z hz ↦ ?_, by simp [schwarzSq]⟩
  rw [mem_ball_zero_iff, schwarzSq, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

private lemma taylorCoeffZero_schwarzSq :
    taylorCoeffZero schwarzSq 1 = 0 ∧
      taylorCoeffZero schwarzSq 2 = 1 ∧
      taylorCoeffZero schwarzSq 3 = 0 := by
  have heq : schwarzSq = fun z : ℂ ↦ z ^ 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    simp
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
  · rw [taylorCoeffZero_def, heq, iteratedDeriv_fun_pow_zero]
    simp

/-- Low-regime extremal convex function $f_{2,\mathrm{low},t} \in \mathcal{C}(\varphi_t)$
realizing $1 + z f''(z) / f'(z) = 1 + z^2 + t z^4$ via $w(z) = z^2$. -/
noncomputable def extremalH2Low (t : ℝ) (z : ℂ) : ℂ :=
  subordConvexFun (quadMaMinda t) schwarzSq z

/-- Membership of `extremalH2Low t` in `Complex.IsMaMindaConvex (quadMaMinda t)`. -/
theorem isMaMindaConvex_extremalH2Low (t : ℝ) :
    IsMaMindaConvex (quadMaMinda t) (extremalH2Low t) :=
  isMaMindaConvex_subordConvexFun (differentiableOn_quadMaMinda t) (quadMaMinda_zero t)
    isSchwarzMap_schwarzSq

/-- Closed-form derivative $f'_{2,\mathrm{low},t}(z) = \exp(z^2 / 2 + t z^4 / 4)$ on
`Metric.ball (0 : ℂ) 1`. -/
theorem deriv_extremalH2Low (t : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    deriv (extremalH2Low t) z = Complex.exp (z ^ 2 / 2 + (t : ℂ) * z ^ 4 / 4) := by
  have hQ_eq : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      subordLogKernel (quadMaMinda t) schwarzSq ζ = ζ ^ 2 / 2 + (t : ℂ) * ζ ^ 4 / 4 := by
    have hd : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        HasDerivAt (fun u ↦ subordLogKernel (quadMaMinda t) schwarzSq u -
          (u ^ 2 / 2 + (t : ℂ) * u ^ 4 / 4)) 0 ζ := fun ζ hζ ↦ by
      have h1 := hasDerivAt_subordLogKernel (differentiableOn_quadMaMinda t)
        isSchwarzMap_schwarzSq hζ
      have hds_eq : dslope (quadMaMinda t ∘ schwarzSq) 0 ζ = ζ + (t : ℂ) * ζ ^ 3 := by
        by_cases hζ0 : ζ = 0
        · subst hζ0
          rw [dslope_same]
          have hc : HasDerivAt (quadMaMinda t ∘ schwarzSq) 0 0 := by
            have hsq : HasDerivAt schwarzSq 0 0 :=
              (hasDerivAt_pow 2 (0 : ℂ)).congr_deriv (by ring)
            exact ((hasDerivAt_quadMaMinda t (schwarzSq 0)).comp 0 hsq).congr_deriv (by ring)
          simp [hc.deriv]
        · rw [dslope_of_ne _ hζ0, slope_def_field]
          simp only [Function.comp_apply, schwarzSq, zero_pow two_ne_zero,
            quadMaMinda_apply, sub_zero]
          field_simp [hζ0]
          ring
      have hp1 : HasDerivAt (fun u : ℂ ↦ u ^ 2 / 2) ζ ζ :=
        ((hasDerivAt_pow 2 ζ).div_const 2).congr_deriv (by ring)
      have hp2 : HasDerivAt (fun u : ℂ ↦ (t : ℂ) * u ^ 4 / 4) ((t : ℂ) * ζ ^ 3) ζ :=
        (((hasDerivAt_pow 4 ζ).const_mul (t : ℂ)).div_const 4).congr_deriv (by ring)
      exact (h1.sub (hp1.add hp2)).congr_deriv (by rw [hds_eq]; ring)
    intro ζ hζ
    refine sub_eq_zero.mp ?_
    exact (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun u hu ↦ (hd u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hd u hu).deriv) hζ (mem_ball_self one_pos)).trans (by simp)
  change deriv (subordConvexFun (quadMaMinda t) schwarzSq) z = _
  rw [(hasDerivAt_subordConvexFun (differentiableOn_quadMaMinda t)
    isSchwarzMap_schwarzSq hz).deriv, hQ_eq z hz]

/-- Exact second Hankel determinant $H_2(2)(f_{2,\mathrm{low},t}) = -1 / 36$ and modulus $1 / 36$.
-/
theorem taylorHankelDet_extremalH2Low (t : ℝ) :
    taylorCoeffZero (extremalH2Low t) 2 = 0 ∧
      taylorCoeffZero (extremalH2Low t) 3 = 1 / 6 ∧
      taylorCoeffZero (extremalH2Low t) 4 = 0 ∧
      taylorHankelDet (extremalH2Low t) 2 2 = -1 / 36 ∧
      ‖taylorHankelDet (extremalH2Low t) 2 2‖ = 1 / 36 := by
  have hmc := isMaMindaConvex_extremalH2Low t
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (extremalH2Low t)) z / deriv (extremalH2Low t) z =
        quadMaMinda t (schwarzSq z) :=
    fun z hz ↦ one_add_mul_deriv_div_subordConvexFun (differentiableOn_quadMaMinda t)
      (quadMaMinda_zero t) isSchwarzMap_schwarzSq hz
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_of_quadMaMinda_subord
    hmc.isNormalizedAnalytic (fun z hz ↦ hmc.deriv_ne_zero hz) isSchwarzMap_schwarzSq hode
  obtain ⟨hc1, hc2, hc3⟩ := taylorCoeffZero_schwarzSq
  rw [hc1] at ha2
  rw [hc1, hc2] at ha3
  rw [hc1, hc2, hc3] at ha4
  have ha2' : taylorCoeffZero (extremalH2Low t) 2 = 0 := by
    rw [ha2]
    norm_num
  have ha3' : taylorCoeffZero (extremalH2Low t) 3 = 1 / 6 := by
    rw [ha3]
    norm_num
  have ha4' : taylorCoeffZero (extremalH2Low t) 4 = 0 := by
    rw [ha4]
    norm_num
  have hdet : taylorHankelDet (extremalH2Low t) 2 2 = -1 / 36 := by
    rw [taylorHankelDet_two_two, ha2', ha3', ha4']
    norm_num
  refine ⟨ha2', ha3', ha4', hdet, ?_⟩
  rw [hdet]
  norm_num

/-- Optimal parameter $x(t) = \sqrt{(4 t - 1) / (4 + 10 t - 8 t^2)}$ for the high-regime extremal
function on $t \in [1 / 4, 1 / 2]$. -/
noncomputable def extremalParamX (t : ℝ) : ℝ :=
  Real.sqrt ((4 * t - 1) / (4 + 10 * t - 8 * t ^ 2))

private lemma extremalParamX_bounds {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    0 ≤ extremalParamX t ∧ extremalParamX t < 1 ∧
      extremalParamX t ^ 2 = (4 * t - 1) / (4 + 10 * t - 8 * t ^ 2) := by
  have hnum : 0 ≤ 4 * t - 1 := by linarith [ht.1]
  have hden : 0 < 4 + 10 * t - 8 * t ^ 2 := by nlinarith [ht.1, ht.2]
  have hquot_nonneg : 0 ≤ (4 * t - 1) / (4 + 10 * t - 8 * t ^ 2) := div_nonneg hnum hden.le
  have hsq : extremalParamX t ^ 2 = (4 * t - 1) / (4 + 10 * t - 8 * t ^ 2) :=
    Real.sq_sqrt hquot_nonneg
  have hquot_lt : (4 * t - 1) / (4 + 10 * t - 8 * t ^ 2) < 1 := by
    rw [div_lt_one hden]
    nlinarith [ht.1, ht.2]
  have hx0 : 0 ≤ extremalParamX t := Real.sqrt_nonneg _
  have hx1 : extremalParamX t < 1 := by
    nlinarith [hsq, hquot_lt]
  exact ⟨hx0, hx1, hsq⟩

/-- Two-degree Blaschke–Möbius Schwarz map $w_x(z) = z (x - z) / (1 - x z)$ for real parameter
`x : ℝ`. -/
noncomputable def schwarzMoebius (x : ℝ) (z : ℂ) : ℂ :=
  z * ((x : ℂ) - z) / (1 - (x : ℂ) * z)

/-- Whenever `|x| < 1`, `schwarzMoebius x` belongs to `Complex.IsSchwarzMap`. -/
theorem isSchwarzMap_schwarzMoebius {x : ℝ} (hx : |x| < 1) :
    IsSchwarzMap (schwarzMoebius x) := by
  have hx2 : 0 < 1 - x ^ 2 := by
    have hlt := abs_lt.mp hx
    nlinarith
  have hdiff_norm : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      0 < ‖1 - (x : ℂ) * z‖ ^ 2 - ‖(x : ℂ) - z‖ ^ 2 := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    have hid : ‖1 - (x : ℂ) * z‖ ^ 2 - ‖(x : ℂ) - z‖ ^ 2 = (1 - x ^ 2) * (1 - ‖z‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, sub_re, one_re, mul_re, ofReal_re, ofReal_im, sub_im,
        one_im, mul_im, zero_mul, sub_zero]
      ring
    rw [hid]
    exact mul_pos hx2 hz2
  have hden_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (x : ℂ) * z ≠ 0 := fun z hz h0 ↦ by
    have hpos := hdiff_norm z hz
    rw [h0, norm_zero] at hpos
    nlinarith [sq_nonneg ‖(x : ℂ) - z‖]
  refine isSchwarzMap_iff.mpr ⟨?_, fun z hz ↦ ?_, by simp [schwarzMoebius]⟩
  · refine DifferentiableOn.div ?_ ?_ hden_ne
    · exact differentiableOn_id.mul ((differentiableOn_const (x : ℂ)).sub differentiableOn_id)
    · exact (differentiableOn_const 1).sub
        ((differentiableOn_const (x : ℂ)).mul differentiableOn_id)
  · have hpos := hdiff_norm z hz
    have hden_pos : 0 < ‖1 - (x : ℂ) * z‖ := norm_pos_iff.mpr (hden_ne z hz)
    have hnum_le : ‖(x : ℂ) - z‖ ≤ ‖1 - (x : ℂ) * z‖ := by
      nlinarith [norm_nonneg ((x : ℂ) - z)]
    have hq_le : ‖(x : ℂ) - z‖ / ‖1 - (x : ℂ) * z‖ ≤ 1 := (div_le_one hden_pos).mpr hnum_le
    rw [mem_ball_zero_iff, schwarzMoebius, norm_div, norm_mul, mul_div_assoc]
    exact (mul_le_of_le_one_right (norm_nonneg z) hq_le).trans_lt (mem_ball_zero_iff.mp hz)

private lemma taylorCoeffZero_schwarzMoebius {x : ℝ} (hx : |x| < 1) :
    taylorCoeffZero (schwarzMoebius x) 1 = (x : ℂ) ∧
      taylorCoeffZero (schwarzMoebius x) 2 = ((x ^ 2 - 1 : ℝ) : ℂ) ∧
      taylorCoeffZero (schwarzMoebius x) 3 = ((x ^ 3 - x : ℝ) : ℂ) ∧
      taylorCoeffZero (schwarzMoebius x) 4 = ((x ^ 4 - x ^ 2 : ℝ) : ℂ) := by
  have hw : IsSchwarzMap (schwarzMoebius x) := isSchwarzMap_schwarzMoebius hx
  have hw_an : AnalyticAt ℂ (schwarzMoebius x) 0 :=
    hw.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  let D : ℂ → ℂ := fun z ↦ 1 - (x : ℂ) * z
  let N : ℂ → ℂ := fun z ↦ (x : ℂ) * z - z ^ 2
  have hD_an : AnalyticAt ℂ D 0 := analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  have hD0 : D 0 = 1 := by simp [D]
  have hev : (fun z ↦ D z * schwarzMoebius x z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hpos : 0 < 1 - |(x : ℝ)| * ‖z‖ := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      rcases eq_or_lt_of_le (abs_nonneg x) with hx0 | hxpos
      · rw [← hx0, zero_mul]
        norm_num
      · have h1 : |x| * ‖z‖ < |x| * 1 := mul_lt_mul_of_pos_left hz_lt hxpos
        linarith
    have hden_ne : 1 - (x : ℂ) * z ≠ 0 := by
      intro h0
      have heq : (x : ℂ) * z = 1 := by linear_combination -h0
      have hn : ‖(x : ℂ) * z‖ = 1 := by simpa using congrArg norm heq
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hn
      linarith
    dsimp [D, N, schwarzMoebius]
    rw [mul_div_cancel₀ _ hden_ne]
    ring
  have hrec := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hw_an hD0 hev
  have hD1 : taylorCoeffZero D 1 = -(x : ℂ) := by
    dsimp [D]
    rw [taylorCoeffZero_one]
    have hd : HasDerivAt (fun z : ℂ ↦ 1 - (x : ℂ) * z) (-(x : ℂ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (x : ℂ)).const_sub 1
    exact hd.deriv
  have hD_gt : ∀ k : ℕ, 2 ≤ k → taylorCoeffZero D k = 0 := fun k hk ↦ by
    have hDeq : D = fun z : ℂ ↦ 1 + (-(x : ℂ) * z) := by
      ext z
      dsimp [D]
      ring
    rw [taylorCoeffZero_def, hDeq, iteratedDeriv_const_add (by omega),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero]
    simp [show k ≠ 1 by omega]
  have hN1 : taylorCoeffZero N 1 = (x : ℂ) := by
    dsimp [N]
    rw [taylorCoeffZero_one]
    have hd1 : HasDerivAt (fun z : ℂ ↦ (x : ℂ) * z) (x : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (x : ℂ)
    have hd2 : HasDerivAt (fun z : ℂ ↦ z ^ 2) 0 0 :=
      (hasDerivAt_pow 2 (0 : ℂ)).congr_deriv (by ring)
    exact (hd1.sub hd2).deriv.trans (sub_zero _)
  have hNeq : N = fun z : ℂ ↦ (x : ℂ) * z + (-1 : ℂ) * z ^ 2 := by
    ext z
    dsimp [N]
    ring
  have hN2 : taylorCoeffZero N 2 = -1 := by
    rw [taylorCoeffZero_def, hNeq,
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    norm_num [Nat.factorial]
  have hN_gt : ∀ k : ℕ, 3 ≤ k → taylorCoeffZero N k = 0 := fun k hk ↦ by
    rw [taylorCoeffZero_def, hNeq,
      iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero,
      iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
  have hw0 : taylorCoeffZero (schwarzMoebius x) 0 = 0 := by
    rw [taylorCoeffZero_zero, hw.map_zero]
  have hc1 : taylorCoeffZero (schwarzMoebius x) 1 = (x : ℂ) := by
    have hr := hrec 1
    rw [show Finset.Ico 1 (1 + 1) = {1} by decide, Finset.sum_singleton] at hr
    simp only [Nat.sub_self, hN1, hD1, hw0] at hr
    rw [hr]
    ring
  have hc2 : taylorCoeffZero (schwarzMoebius x) 2 = ((x ^ 2 - 1 : ℝ) : ℂ) := by
    have hr := hrec 2
    rw [show Finset.Ico 1 (2 + 1) = {1, 2} by decide, Finset.sum_pair (by decide)] at hr
    simp only [show (2 - 1 : ℕ) = 1 by rfl, Nat.sub_self,
      hN2, hD1, hD_gt 2 le_rfl, hw0, hc1] at hr
    rw [hr]
    push_cast
    ring
  have hc3 : taylorCoeffZero (schwarzMoebius x) 3 = ((x ^ 3 - x : ℝ) : ℂ) := by
    have hr := hrec 3
    rw [show Finset.Ico 1 (3 + 1) = {1, 2, 3} by decide,
      Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hr
    simp only [show (3 - 1 : ℕ) = 2 by rfl, show (3 - 2 : ℕ) = 1 by rfl, Nat.sub_self,
      hN_gt 3 le_rfl, hD1, hD_gt 2 le_rfl, hD_gt 3 (by decide), hw0, hc1, hc2] at hr
    rw [hr]
    push_cast
    ring
  have hc4 : taylorCoeffZero (schwarzMoebius x) 4 = ((x ^ 4 - x ^ 2 : ℝ) : ℂ) := by
    have hr := hrec 4
    rw [show Finset.Ico 1 (4 + 1) = {1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_pair (by decide)] at hr
    simp only [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
      show (4 - 3 : ℕ) = 1 by rfl, Nat.sub_self, hN_gt 4 (by decide), hD1,
      hD_gt 2 le_rfl, hD_gt 3 (by decide), hD_gt 4 (by decide), hw0, hc1, hc2, hc3] at hr
    rw [hr]
    push_cast
    ring
  exact ⟨hc1, hc2, hc3, hc4⟩

/-- High-regime extremal convex function $f_{2,\mathrm{high},t} \in \mathcal{C}(\varphi_t)$ for
$t \in [1 / 4, 1 / 2]$, defined via `subordConvexFun` with Schwarz witness
`schwarzMoebius (extremalParamX t)`. -/
noncomputable def extremalH2High (t : ℝ) (z : ℂ) : ℂ :=
  subordConvexFun (quadMaMinda t) (schwarzMoebius (extremalParamX t)) z

/-- Membership of `extremalH2High t` in `Complex.IsMaMindaConvex (quadMaMinda t)` for
`t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)`. -/
theorem isMaMindaConvex_extremalH2High {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    IsMaMindaConvex (quadMaMinda t) (extremalH2High t) := by
  obtain ⟨hx0, hx1, _⟩ := extremalParamX_bounds ht
  have habs : |extremalParamX t| < 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  exact isMaMindaConvex_subordConvexFun (differentiableOn_quadMaMinda t) (quadMaMinda_zero t)
    (isSchwarzMap_schwarzMoebius habs)

/-- Explicit origin Taylor coefficients $a_2, a_3, a_4$ of `extremalH2High t` for
$t \in [1 / 4, 1 / 2]$. -/
theorem taylorCoeffZero_extremalH2High {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    let x := extremalParamX t
    taylorCoeffZero (extremalH2High t) 2 = ((x / 2 : ℝ) : ℂ) ∧
      taylorCoeffZero (extremalH2High t) 3 = ((((2 + t) * x ^ 2 - 1) / 6 : ℝ) : ℂ) ∧
      taylorCoeffZero (extremalH2High t) 4 =
        (((x * ((6 + 7 * t) * x ^ 2 - (5 + 4 * t))) / 24 : ℝ) : ℂ) := by
  obtain ⟨hx0, hx1, _⟩ := extremalParamX_bounds ht
  have habs : |extremalParamX t| < 1 := by
    rw [abs_of_nonneg hx0]
    exact hx1
  have hw := isSchwarzMap_schwarzMoebius habs
  have hmc := isMaMindaConvex_extremalH2High ht
  have hode : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + z * deriv (deriv (extremalH2High t)) z / deriv (extremalH2High t) z =
        quadMaMinda t (schwarzMoebius (extremalParamX t) z) :=
    fun z hz ↦ one_add_mul_deriv_div_subordConvexFun (differentiableOn_quadMaMinda t)
      (quadMaMinda_zero t) hw hz
  obtain ⟨ha2, ha3, ha4, _⟩ := taylorCoeffZero_of_quadMaMinda_subord
    hmc.isNormalizedAnalytic (fun z hz ↦ hmc.deriv_ne_zero hz) hw hode
  obtain ⟨hc1, hc2, hc3, _⟩ := taylorCoeffZero_schwarzMoebius habs
  rw [hc1] at ha2
  rw [hc1, hc2] at ha3
  rw [hc1, hc2, hc3] at ha4
  refine ⟨?_, ?_, ?_⟩
  · rw [ha2]
    push_cast
    ring
  · rw [ha3]
    push_cast
    ring
  · rw [ha4]
    push_cast
    ring

/-- Exact attainment of the high-regime bound by `extremalH2High t` for $t \in [1 / 4, 1 / 2]$. -/
theorem norm_taylorHankelDet_extremalH2High {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2)) :
    ‖taylorHankelDet (extremalH2High t) 2 2‖ =
      (1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2)) := by
  obtain ⟨_, _, hx_sq⟩ := extremalParamX_bounds ht
  obtain ⟨ha2, ha3, ha4⟩ := taylorCoeffZero_extremalH2High ht
  have hden : 0 < 4 + 10 * t - 8 * t ^ 2 := by nlinarith [ht.1, ht.2]
  have hden2 : 0 < 8 + 20 * t - 16 * t ^ 2 := by linarith
  have hdet_eq : taylorHankelDet (extremalH2High t) 2 2 =
      ((-((1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2))) : ℝ) : ℂ) := by
    rw [taylorHankelDet_two_two, ha2, ha3, ha4]
    have hreal : (extremalParamX t / 2) *
          (extremalParamX t * ((6 + 7 * t) * extremalParamX t ^ 2 - (5 + 4 * t)) / 24) -
          (((2 + t) * extremalParamX t ^ 2 - 1) / 6) ^ 2 =
        -((1 / 144) * (4 + (4 * t - 1) * extremalParamX t ^ 2 +
          (4 * t ^ 2 - 5 * t - 2) * (extremalParamX t ^ 2) ^ 2)) := by
      ring
    have hval : 4 + (4 * t - 1) * extremalParamX t ^ 2 +
          (4 * t ^ 2 - 5 * t - 2) * (extremalParamX t ^ 2) ^ 2 =
        4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2) := by
      let D : ℝ := 4 + 10 * t - 8 * t ^ 2
      have hD_ne : D ≠ 0 := hden.ne'
      have hxD : extremalParamX t ^ 2 = (4 * t - 1) / D := hx_sq
      have h2D : 8 + 20 * t - 16 * t ^ 2 = 2 * D := by
        dsimp [D]
        ring
      rw [hxD, h2D]
      field_simp [hD_ne]
      dsimp [D]
      ring
    have htot : (extremalParamX t / 2) *
          (extremalParamX t * ((6 + 7 * t) * extremalParamX t ^ 2 - (5 + 4 * t)) / 24) -
          (((2 + t) * extremalParamX t ^ 2 - 1) / 6) ^ 2 =
        -((1 / 144) * (4 + (4 * t - 1) ^ 2 / (8 + 20 * t - 16 * t ^ 2))) := by
      rw [hreal, hval]
    exact_mod_cast htot
  rw [hdet_eq, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

/-- Unified extremal function $f_{2,t} \in \mathcal{C}(\varphi_t)$ attaining `secondHankelBound t`
across the entire Ma–Minda parameter range $t \in [0, 1 / 2]$. -/
noncomputable def extremalH2 (t : ℝ) (z : ℂ) : ℂ :=
  if t ≤ 1 / 4 then extremalH2Low t z else extremalH2High t z

/-- Membership of `extremalH2 t` in `Complex.IsMaMindaConvex (quadMaMinda t)` for every
$t \in [0, 1 / 2]$. -/
theorem isMaMindaConvex_extremalH2 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsMaMindaConvex (quadMaMinda t) (extremalH2 t) := by
  by_cases hq : t ≤ 1 / 4
  · have heq : extremalH2 t = extremalH2Low t := by
      ext z
      simp only [extremalH2, hq, ↓reduceIte]
    rw [heq]
    exact isMaMindaConvex_extremalH2Low t
  · push Not at hq
    have heq : extremalH2 t = extremalH2High t := by
      ext z
      simp only [extremalH2, not_le.mpr hq, ↓reduceIte]
    rw [heq]
    exact isMaMindaConvex_extremalH2High ⟨hq.le, ht.2⟩

/-- Exact attainment `‖taylorHankelDet (extremalH2 t) 2 2‖ = secondHankelBound t` for every
$t \in [0, 1 / 2]$. -/
theorem norm_taylorHankelDet_extremalH2 {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ‖taylorHankelDet (extremalH2 t) 2 2‖ = secondHankelBound t := by
  by_cases hq : t ≤ 1 / 4
  · have heq : extremalH2 t = extremalH2Low t := by
      ext z
      simp only [extremalH2, hq, ↓reduceIte]
    rw [heq, secondHankelBound_of_le_quarter hq]
    exact (taylorHankelDet_extremalH2Low t).2.2.2.2
  · push Not at hq
    have heq : extremalH2 t = extremalH2High t := by
      ext z
      simp only [extremalH2, not_le.mpr hq, ↓reduceIte]
    rw [heq, secondHankelBound_of_quarter_le hq.le]
    exact norm_taylorHankelDet_extremalH2High ⟨hq.le, ht.2⟩

/-- **Bundled sharpness theorem for $|H_2(2)|$ on $\mathcal{C}(\varphi_t)$**: for every
$t \in [0, 1 / 2]$, `secondHankelBound t` is the greatest value of `‖taylorHankelDet f 2 2‖`
over `f ∈ Complex.IsMaMindaConvex (quadMaMinda t)`. -/
theorem isGreatest_norm_taylorHankelDet_two_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    IsGreatest
      ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) '' {f | IsMaMindaConvex (quadMaMinda t) f})
      (secondHankelBound t) := by
  refine ⟨⟨extremalH2 t, isMaMindaConvex_extremalH2 ht, norm_taylorHankelDet_extremalH2 ht⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_two_two_le ht hf

/-- Supremum formulation of the sharp second Hankel determinant bound on $\mathcal{C}(\varphi_t)$.
-/
theorem sSup_norm_taylorHankelDet_two_two {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) '' {f | IsMaMindaConvex (quadMaMinda t) f}) =
      secondHankelBound t :=
  (isGreatest_norm_taylorHankelDet_two_two ht).csSup_eq

/-- Rational-parameter sharpness theorem for $|H_2(2)|$ on $\mathcal{C}(\varphi_{m,n})$ when
$0 < n$ and $2 m \le n$. -/
theorem isGreatest_norm_taylorHankelDet_two_two_rat {m n : ℕ} (hn : 0 < n) (hmn : 2 * m ≤ n) :
    IsGreatest
      ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) ''
        {f | IsMaMindaConvex (quadMaMindaRat m n) f})
      (secondHankelBound ((m : ℝ) / (n : ℝ))) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmR : (2 : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have ht : (m : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) :=
    ⟨div_nonneg (Nat.cast_nonneg m) hnR.le, (div_le_iff₀ hnR).mpr (by linarith)⟩
  rw [quadMaMindaRat_def]
  exact isGreatest_norm_taylorHankelDet_two_two ht

end ExtremalSharpness

end Papers.arxiv_2604_16833
