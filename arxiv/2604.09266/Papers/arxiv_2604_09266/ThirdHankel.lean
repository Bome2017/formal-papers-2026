module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Shobhit Kumar, "The
   second and third Hankel determinants for starlike MA--Minda subclass associated to quadratic
   polynomials", arXiv:2604.09266, https://arxiv.org/abs/2604.09266. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09266.CoeffsAndParam

import Papers.arxiv_2604_09266.BernsteinBounds

/-!
# Sharp Bound for the Third Hankel Determinant in $\mathcal{S}^*(\varphi)$

This module formalizes Theorem 3.2 of Allu and Kumar (`arXiv:2604.09266`), proving that every
function $f$ in the Ma–Minda starlike class associated with the quadratic symbol
$\varphi_t(z) = 1 + z + t z^2$ ($0 \le t \le 1/2$) — and in particular $\varphi_{m,n}(z) = 1 + z +
\frac{m}{n} z^2$ with $0 < m, 0 < n, 2 m \le n$ — satisfies $\lvert H_3(1) \rvert \le 1/9$, and
that this bound is sharp via the extremal function
$f_3(z) = z \exp(z^3 / 3 + \frac{t}{6} z^6)$.

## Main declarations

- `Papers.arxiv_2604_09266.thirdHankelExtremal`: the extremal function
  $z \mapsto z \exp(z^3 / 3 + (a / 6) z^6)$ corresponding to the Schwarz map $w(z) = z^3$.
- `Papers.arxiv_2604_09266.isMaMindaStarlike_quadPhi_thirdHankelExtremal`,
  `Papers.arxiv_2604_09266.isMaMindaStarlike_ratQuadPhi_thirdHankelExtremal`: Ma–Minda
  starlike membership of the extremal function.
- `Papers.arxiv_2604_09266.taylorCoeffZero_thirdHankelExtremal_two`,
  `Papers.arxiv_2604_09266.taylorCoeffZero_thirdHankelExtremal_three`,
  `Papers.arxiv_2604_09266.taylorCoeffZero_thirdHankelExtremal_four`,
  `Papers.arxiv_2604_09266.taylorCoeffZero_thirdHankelExtremal_five`,
  `Papers.arxiv_2604_09266.norm_taylorHankelDet_three_one_thirdHankelExtremal`: Taylor
  coefficients $a_2 = 0$, $a_3 = 0$, $a_4 = 1/3$, $a_5 = 0$ and $\lvert H_3(1) \rvert = 1/9$ for
  the extremal function.
- `Papers.arxiv_2604_09266.norm_taylorHankelDet_three_one_le_ninth_of_quadPhi`,
  `Papers.arxiv_2604_09266.norm_taylorHankelDet_three_one_le_ninth`,
  `Papers.arxiv_2604_09266.isGreatest_norm_taylorHankelDet_three_one_quadPhi`,
  `Papers.arxiv_2604_09266.isGreatest_norm_taylorHankelDet_three_one`,
  `Papers.arxiv_2604_09266.sSup_norm_taylorHankelDet_three_one`: Theorem 3.2 (`|H₃(1)| ≤ 1/9`
  and sharpness).

## Source correspondence

In `Gen_Bern_Starlike.tex`:
- Equations `(3.10)`–`(3.11)`, triangle inequality bound via `h3UpperPoly_le_16`, and Theorem 3.2
  (lines 956–1133, 2053–2060): `norm_taylorHankelDet_three_one_le_ninth_of_quadPhi`,
  `norm_taylorHankelDet_three_one_le_ninth`.
- Extremal function $f(z) = z \exp(z^3/3 + (m/6n) z^6)$ and sharpness check (lines 2061–2123):
  `thirdHankelExtremal`, `isMaMindaStarlike_quadPhi_thirdHankelExtremal`,
  `taylorCoeffZero_thirdHankelExtremal_*`, `norm_taylorHankelDet_three_one_thirdHankelExtremal`,
  `isGreatest_norm_taylorHankelDet_three_one`.

## Formalization Notes

Equations `(3.12)`–`(3.13)` and the displayed expressions `R₁`, `R₂` contain algebraic typos; the
proof here applies the triangle inequality directly to `(3.11)` to obtain the corrected bound
`h3UpperPoly p x y t ≤ 16` from `BernsteinBounds.lean`. See `Papers/arxiv_2604_09266/Errata.lean`
and `README.md#formalization-notes`.
-/

public section

open Complex Metric Set

namespace Papers.arxiv_2604_09266

/-! ### Extremal function $f_3(z) = z \exp(z^3 / 3 + (a / 6) z^6)$ -/

/-- Extremal function for the third Hankel determinant in $\mathcal{S}^*(\varphi_a)$:
$f_3(z) = z \exp(z^3 / 3 + (a / 6) z^6)$, satisfying $z f_3'(z) / f_3(z) = \varphi_a(z^3)$. -/
noncomputable def thirdHankelExtremal (a : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6)

/-- Definitional unfolding of `thirdHankelExtremal`. -/
theorem thirdHankelExtremal_def (a : ℝ) :
    thirdHankelExtremal a = fun z ↦ z * Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6) := by
  ext z
  rw [thirdHankelExtremal]

/-- Pointwise evaluation formula for `thirdHankelExtremal`. -/
theorem thirdHankelExtremal_apply (a : ℝ) (z : ℂ) :
    thirdHankelExtremal a z = z * Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6) := by
  rw [thirdHankelExtremal]

private lemma hasDerivAt_thirdHankelExtremal (a : ℝ) (z : ℂ) :
    HasDerivAt (thirdHankelExtremal a)
      (Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6) * (1 + z ^ 3 + (a : ℂ) * z ^ 6)) z := by
  rw [thirdHankelExtremal_def]
  have hpow3 : HasDerivAt (fun w : ℂ ↦ w ^ 3 / 3) (z ^ 2) z := by
    have h := ((hasDerivAt_id' z).pow 3).div_const (3 : ℂ)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hpow6 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w ^ 6 / 6) ((a : ℂ) * z ^ 5) z := by
    have h := (((hasDerivAt_id' z).pow 6).const_mul (a : ℂ)).div_const (6 : ℂ)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 3 / 3 + (a : ℂ) * w ^ 6 / 6))
      (Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6) * (z ^ 2 + (a : ℂ) * z ^ 5)) z :=
    (hpow3.fun_add hpow6).cexp
  exact ((hasDerivAt_id' z).fun_mul hexp).congr_deriv (by ring)

/-- `thirdHankelExtremal a` is entire (`Differentiable ℂ`). -/
theorem differentiable_thirdHankelExtremal (a : ℝ) :
    Differentiable ℂ (thirdHankelExtremal a) := fun z ↦
  (hasDerivAt_thirdHankelExtremal a z).differentiableAt

/-- `thirdHankelExtremal a` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_thirdHankelExtremal (a : ℝ) :
    IsNormalizedAnalytic (thirdHankelExtremal a) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨(differentiable_thirdHankelExtremal a).differentiableOn, ?_, ?_⟩
  · simp [thirdHankelExtremal_apply]
  · simpa using (hasDerivAt_thirdHankelExtremal a 0).deriv

private lemma dslope_thirdHankelExtremal_zero (a : ℝ) (z : ℂ) :
    dslope (thirdHankelExtremal a) 0 z = Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6) := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, (isNormalizedAnalytic_thirdHankelExtremal a).deriv_zero]
    simp
  · rw [(isNormalizedAnalytic_thirdHankelExtremal a).dslope_eq_div hz,
      thirdHankelExtremal_apply]
    field_simp [hz]

private lemma isSchwarzMap_cube : IsSchwarzMap (fun z : ℂ ↦ z ^ 3) := by
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 3, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

private lemma logDerivNormalized_thirdHankelExtremal (a : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (thirdHankelExtremal a) z = quadPhi a (z ^ 3) := by
  have hd_ne : dslope (thirdHankelExtremal a) 0 z ≠ 0 := by
    rw [dslope_thirdHankelExtremal_zero]
    exact Complex.exp_ne_zero _
  rw [(isNormalizedAnalytic_thirdHankelExtremal a).logDerivNormalized_eq_deriv_div_dslope hz hd_ne,
    (hasDerivAt_thirdHankelExtremal a z).deriv, dslope_thirdHankelExtremal_zero, quadPhi_apply]
  have hexp_ne : Complex.exp (z ^ 3 / 3 + (a : ℂ) * z ^ 6 / 6) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne]

/-- `thirdHankelExtremal a` belongs to `Complex.IsMaMindaStarlike (quadPhi a)` for every
`a : ℝ`. -/
theorem isMaMindaStarlike_quadPhi_thirdHankelExtremal (a : ℝ) :
    IsMaMindaStarlike (quadPhi a) (thirdHankelExtremal a) := by
  refine isMaMindaStarlike_iff.mpr ⟨isNormalizedAnalytic_thirdHankelExtremal a,
    fun z _ ↦ by rw [dslope_thirdHankelExtremal_zero]; exact Complex.exp_ne_zero _,
    isSubordinate_iff.mpr ⟨fun z ↦ z ^ 3, isSchwarzMap_cube, fun z hz ↦ ?_⟩⟩
  exact logDerivNormalized_thirdHankelExtremal a hz

/-- `thirdHankelExtremal ((m : ℝ) / n)` belongs to `Complex.IsMaMindaStarlike (ratQuadPhi m n)`.
-/
theorem isMaMindaStarlike_ratQuadPhi_thirdHankelExtremal (m n : ℕ) :
    IsMaMindaStarlike (ratQuadPhi m n) (thirdHankelExtremal ((m : ℝ) / n)) := by
  rw [ratQuadPhi_def]
  exact isMaMindaStarlike_quadPhi_thirdHankelExtremal ((m : ℝ) / n)

private lemma taylorCoeffZero_cube_eval (k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ 3) k = if k = 3 then 1 else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun n : ℕ ↦ if n = 3 then (1 : ℂ) else 0) (fun z _ ↦ ?_) k
  have hs : HasSum (fun n : ℕ ↦ (if n = 3 then (1 : ℂ) else 0) * z ^ n)
      ((if (3 : ℕ) = 3 then (1 : ℂ) else 0) * z ^ 3) :=
    hasSum_single 3 fun j hj ↦ by simp [hj]
  simpa using hs

private lemma coeffs_thirdHankelExtremal (a : ℝ) :
    taylorCoeffZero (thirdHankelExtremal a) 2 = 0 ∧
      taylorCoeffZero (thirdHankelExtremal a) 3 = 0 ∧
      taylorCoeffZero (thirdHankelExtremal a) 4 = 1 / 3 ∧
      taylorCoeffZero (thirdHankelExtremal a) 5 = 0 := by
  have h := coeffs_of_logDerivNormalized_eq_quadPhi_comp
    (isMaMindaStarlike_quadPhi_thirdHankelExtremal a) isSchwarzMap_cube
    (fun z hz ↦ logDerivNormalized_thirdHankelExtremal a hz)
  simp only [taylorCoeffZero_cube_eval] at h
  norm_num at h
  exact h

/-- Second Taylor coefficient of `thirdHankelExtremal a`: `a₂ = 0`. -/
theorem taylorCoeffZero_thirdHankelExtremal_two (a : ℝ) :
    taylorCoeffZero (thirdHankelExtremal a) 2 = 0 :=
  (coeffs_thirdHankelExtremal a).1

/-- Third Taylor coefficient of `thirdHankelExtremal a`: `a₃ = 0`. -/
theorem taylorCoeffZero_thirdHankelExtremal_three (a : ℝ) :
    taylorCoeffZero (thirdHankelExtremal a) 3 = 0 :=
  (coeffs_thirdHankelExtremal a).2.1

/-- Fourth Taylor coefficient of `thirdHankelExtremal a`: `a₄ = 1 / 3`. -/
theorem taylorCoeffZero_thirdHankelExtremal_four (a : ℝ) :
    taylorCoeffZero (thirdHankelExtremal a) 4 = 1 / 3 :=
  (coeffs_thirdHankelExtremal a).2.2.1

/-- Fifth Taylor coefficient of `thirdHankelExtremal a`: `a₅ = 0`. -/
theorem taylorCoeffZero_thirdHankelExtremal_five (a : ℝ) :
    taylorCoeffZero (thirdHankelExtremal a) 5 = 0 :=
  (coeffs_thirdHankelExtremal a).2.2.2

/-- Exact third Hankel determinant of `thirdHankelExtremal a`: `H₃(1)(f₃) = -1 / 9`. -/
theorem taylorHankelDet_three_one_thirdHankelExtremal (a : ℝ) :
    taylorHankelDet (thirdHankelExtremal a) 3 1 = -1 / 9 := by
  rw [taylorHankelDet_three_one_of_normalized
      (isNormalizedAnalytic_thirdHankelExtremal a).deriv_zero,
    taylorCoeffZero_thirdHankelExtremal_two, taylorCoeffZero_thirdHankelExtremal_three,
    taylorCoeffZero_thirdHankelExtremal_four, taylorCoeffZero_thirdHankelExtremal_five]
  norm_num

/-- Exact modulus of the third Hankel determinant for `thirdHankelExtremal a`:
`‖H₃(1)(f₃)‖ = 1 / 9`. -/
theorem norm_taylorHankelDet_three_one_thirdHankelExtremal (a : ℝ) :
    ‖taylorHankelDet (thirdHankelExtremal a) 3 1‖ = 1 / 9 := by
  rw [taylorHankelDet_three_one_thirdHankelExtremal]
  norm_num

/-! ### Triangle-inequality reduction from `(3.11)` to `h3UpperPoly` -/

private lemma h3_coeff_signs {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) :
    0 ≤ 1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3 ∧
      0 ≤ 3 - 2 * t + 21 * t ^ 2 ∧
      0 ≤ 9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2 ∧
      0 ≤ 3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t ∧
      0 ≤ 2 - 3 * t + 9 * t ^ 2 ∧
      0 ≤ 6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2 := by
  have hp2_le : p ^ 2 ≤ 1 := by nlinarith
  have h1 : 0 ≤ 1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3 := by
    have hq : 0 ≤ 1 - 3 * t + 9 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 6)]
    have hc : 0 ≤ 9 * t ^ 3 := by positivity
    linarith
  have h2 : 0 ≤ 3 - 2 * t + 21 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 21)]
  have h3 : 0 ≤ 9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2 := by
    have hid : 9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2 =
        (9 - 3 * t + 46 * t ^ 2) - p ^ 2 * (1 + 9 * t + 10 * t ^ 2) := by ring
    have hcoeff : 0 ≤ 1 + 9 * t + 10 * t ^ 2 := by positivity
    have hmul : p ^ 2 * (1 + 9 * t + 10 * t ^ 2) ≤ 1 * (1 + 9 * t + 10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hp2_le hcoeff
    have hdiff : 1 + 9 * t + 10 * t ^ 2 ≤ 9 - 3 * t + 46 * t ^ 2 := by
      linarith [sq_nonneg (6 * t - 1)]
    rw [hid]
    linarith
  have h4 : 0 ≤ 3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t := by
    have hid : 3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t =
        9 * (1 - 2 * t) + (6 + 8 * t) * p ^ 2 * (1 - p ^ 2) + 9 * p ^ 4 := by ring
    have h12t : 0 ≤ 9 * (1 - 2 * t) := by linarith
    have hp1mp : 0 ≤ (6 + 8 * t) * p ^ 2 * (1 - p ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith) (sq_nonneg p)) (by linarith)
    have hp4 : 0 ≤ 9 * p ^ 4 := by positivity
    rw [hid]
    linarith
  have h5 : 0 ≤ 2 - 3 * t + 9 * t ^ 2 := by nlinarith [sq_nonneg (t - 1 / 6)]
  have h6 : 0 ≤ 6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2 := by
    have h1' : 0 ≤ 6 - 7 * t := by linarith
    have h2' : 0 ≤ (3 - 2 * t) * p ^ 2 := mul_nonneg (by linarith) (sq_nonneg p)
    linarith
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Theorem 3.2: Sharp bound `|H₃(1)| ≤ 1 / 9` -/

/-- Upper bound on the third Hankel determinant (real-parameter form): for `0 ≤ t ≤ 1 / 2` and
every `f ∈ Complex.IsMaMindaStarlike (quadPhi t)`, `‖taylorHankelDet f 3 1‖ ≤ 1 / 9`. -/
theorem norm_taylorHankelDet_three_one_le_ninth_of_quadPhi {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) {f : ℂ → ℂ} (hf : IsMaMindaStarlike (quadPhi t) f) :
    ‖taylorHankelDet f 3 1‖ ≤ 1 / 9 := by
  obtain ⟨θ, ω, hg_star, hω, hlog_eq, hc1_im, hc1_nonneg, hc1_le_one, -, hH3_eq⟩ :=
    exists_schwarz_and_rotation_of_isMaMindaStarlike_quadPhi t hf
  rw [← hH3_eq]
  obtain ⟨γ, η, ρ, hγ, hη, hρ, hc2, hc3, hc4⟩ := schwarz_coeff_param_of_im_zero hω hc1_im
  let p : ℝ := (taylorCoeffZero ω 1).re
  let x : ℝ := ‖γ‖
  let y : ℝ := ‖η‖
  have hp0 : 0 ≤ p := hc1_nonneg
  have hp1 : p ≤ 1 := hc1_le_one
  have hx0 : 0 ≤ x := norm_nonneg γ
  have hx1 : x ≤ 1 := hγ
  have hy0 : 0 ≤ y := norm_nonneg η
  have hy1 : y ≤ 1 := hη
  have hx2 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hy2 : 0 ≤ 1 - y ^ 2 := by nlinarith
  have hp2 : 0 ≤ 1 - p ^ 2 := by nlinarith
  have hc1_eq : taylorCoeffZero ω 1 = (p : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (taylorCoeffZero ω 1)]
    rw [hc1_im, Complex.ofReal_zero, zero_mul, add_zero]
  let g : ℂ → ℂ := rotateNormalized θ f
  let A₁ : ℂ :=
    -(1 - 3 * (t : ℂ) + 9 * (t : ℂ) ^ 2 + 9 * (t : ℂ) ^ 3) * (p : ℂ) ^ 6 -
      (3 - 2 * (t : ℂ) + 21 * (t : ℂ) ^ 2) * γ * (p : ℂ) ^ 4 * (-1 + (p : ℂ) ^ 2) +
      2 * γ ^ 4 * (p : ℂ) ^ 2 * (-1 + (p : ℂ) ^ 2) ^ 2 -
      γ ^ 2 * (p : ℂ) ^ 2 * (-1 + (p : ℂ) ^ 2) *
        (-9 + (p : ℂ) ^ 2 + 2 * (t : ℂ) ^ 2 * (-23 + 5 * (p : ℂ) ^ 2) +
          (t : ℂ) * (3 + 9 * (p : ℂ) ^ 2)) -
      γ ^ 3 * (-1 + (p : ℂ) ^ 2) *
        (-3 * (3 + 2 * (p : ℂ) ^ 2 + (p : ℂ) ^ 4) +
          2 * (t : ℂ) * (9 - 4 * (p : ℂ) ^ 2 + 4 * (p : ℂ) ^ 4))
  let B₁ : ℂ :=
    4 * (-1 + ((x ^ 2 : ℝ) : ℂ)) * (p : ℂ) * (-1 + (p : ℂ) ^ 2) *
      ((2 - 3 * (t : ℂ) + 9 * (t : ℂ) ^ 2) * (p : ℂ) ^ 2 +
        γ ^ 2 * (-1 + (p : ℂ) ^ 2) +
        γ * (6 - 7 * (t : ℂ) + 3 * (p : ℂ) ^ 2 - 2 * (t : ℂ) * (p : ℂ) ^ 2))
  let C₁ : ℂ :=
    -2 * (-1 + ((x ^ 2 : ℝ) : ℂ)) * (-1 + (p : ℂ) ^ 2) *
      (8 - 8 * (p : ℂ) ^ 2 + 8 * ((x ^ 2 : ℝ) : ℂ) * (-1 + (p : ℂ) ^ 2) +
        9 * (-1 + (t : ℂ)) * (p : ℂ) ^ 2 * starRingEnd ℂ γ -
        9 * γ * (-1 + (p : ℂ) ^ 2) * starRingEnd ℂ γ)
  let D₁ : ℂ :=
    -18 * (-1 + ((x ^ 2 : ℝ) : ℂ)) * (-1 + ((y ^ 2 : ℝ) : ℂ)) * (-1 + (p : ℂ) ^ 2) *
      (γ + (-1 + (t : ℂ)) * (p : ℂ) ^ 2 - γ * (p : ℂ) ^ 2)
  have h144 : 144 * taylorHankelDet g 3 1 = A₁ + B₁ * η + C₁ * η ^ 2 + D₁ * ρ := by
    have h39 := hankelDet_three_one_eq_schwarz hg_star hω hlog_eq
    dsimp only at h39
    rw [h39, hc2, hc3, hc4, hc1_eq]
    dsimp only [A₁, B₁, C₁, D₁, x, y]
    push_cast
    ring
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := h3_coeff_signs hp0 hp1 ht0 ht1
  have hnorm_A :
      ‖A₁‖ ≤
        p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3) +
          p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2) * x +
          p ^ 2 * (1 - p ^ 2) *
            (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2) * x ^ 2 +
          (1 - p ^ 2) * (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t) *
            x ^ 3 +
          2 * p ^ 2 * (1 - p ^ 2) ^ 2 * x ^ 4 := by
    let c0 : ℝ := p ^ 6 * (1 - 3 * t + 9 * t ^ 2 + 9 * t ^ 3)
    let c1 : ℝ := p ^ 4 * (1 - p ^ 2) * (3 - 2 * t + 21 * t ^ 2)
    let c2 : ℝ := p ^ 2 * (1 - p ^ 2) *
      (9 - p ^ 2 - (3 + 9 * p ^ 2) * t + 2 * (23 - 5 * p ^ 2) * t ^ 2)
    let c3 : ℝ := (1 - p ^ 2) *
      (3 * (3 + 2 * p ^ 2 + p ^ 4) - 2 * (9 - 4 * p ^ 2 + 4 * p ^ 4) * t)
    let c4 : ℝ := 2 * p ^ 2 * (1 - p ^ 2) ^ 2
    have hA_eq : A₁ = -(c0 : ℂ) + (c1 : ℂ) * γ - (c2 : ℂ) * γ ^ 2 - (c3 : ℂ) * γ ^ 3 +
        (c4 : ℂ) * γ ^ 4 := by
      dsimp only [A₁, c0, c1, c2, c3, c4]
      push_cast
      ring
    rw [hA_eq]
    have hc0 : 0 ≤ c0 := mul_nonneg (by positivity) hs0
    have hc1 : 0 ≤ c1 := mul_nonneg (mul_nonneg (by positivity) hp2) hs1
    have hc2 : 0 ≤ c2 := mul_nonneg (mul_nonneg (by positivity) hp2) hs2
    have hc3 : 0 ≤ c3 := mul_nonneg hp2 hs3
    have hc4 : 0 ≤ c4 := by positivity
    have hn0 : ‖-(c0 : ℂ)‖ = c0 := by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hc0]
    have hn1 : ‖(c1 : ℂ) * γ‖ = c1 * x := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc1]
    have hn2 : ‖(c2 : ℂ) * γ ^ 2‖ = c2 * x ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc2, norm_pow]
    have hn3 : ‖(c3 : ℂ) * γ ^ 3‖ = c3 * x ^ 3 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc3, norm_pow]
    have hn4 : ‖(c4 : ℂ) * γ ^ 4‖ = c4 * x ^ 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc4, norm_pow]
    have ht1' := norm_add_le
      (-(c0 : ℂ) + (c1 : ℂ) * γ - (c2 : ℂ) * γ ^ 2 - (c3 : ℂ) * γ ^ 3) ((c4 : ℂ) * γ ^ 4)
    have ht2' := norm_sub_le (-(c0 : ℂ) + (c1 : ℂ) * γ - (c2 : ℂ) * γ ^ 2) ((c3 : ℂ) * γ ^ 3)
    have ht3' := norm_sub_le (-(c0 : ℂ) + (c1 : ℂ) * γ) ((c2 : ℂ) * γ ^ 2)
    have ht4' := norm_add_le (-(c0 : ℂ)) ((c1 : ℂ) * γ)
    linarith
  have hnorm_B :
      ‖B₁‖ ≤
        4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
          ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
            (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x) := by
    let fac : ℝ := 4 * (1 - x ^ 2) * p * (1 - p ^ 2)
    let b0 : ℝ := (2 - 3 * t + 9 * t ^ 2) * p ^ 2
    let b1 : ℝ := 6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2
    let b2 : ℝ := 1 - p ^ 2
    have hB_eq : B₁ = (fac : ℂ) * ((b0 : ℂ) - (b2 : ℂ) * γ ^ 2 + (b1 : ℂ) * γ) := by
      dsimp only [B₁, fac, b0, b1, b2]
      push_cast
      ring
    have hfac : 0 ≤ fac := by positivity
    have hb0 : 0 ≤ b0 := mul_nonneg hs4 (sq_nonneg p)
    have hb1 : 0 ≤ b1 := hs5
    have hb2 : 0 ≤ b2 := hp2
    rw [hB_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac]
    have hinner : ‖(b0 : ℂ) - (b2 : ℂ) * γ ^ 2 + (b1 : ℂ) * γ‖ ≤ b0 + b2 * x ^ 2 + b1 * x := by
      have ht1' := norm_add_le ((b0 : ℂ) - (b2 : ℂ) * γ ^ 2) ((b1 : ℂ) * γ)
      have ht2' := norm_sub_le (b0 : ℂ) ((b2 : ℂ) * γ ^ 2)
      have hn0 : ‖(b0 : ℂ)‖ = b0 := by rw [Complex.norm_real, Real.norm_of_nonneg hb0]
      have hn1 : ‖(b1 : ℂ) * γ‖ = b1 * x := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb1]
      have hn2 : ‖(b2 : ℂ) * γ ^ 2‖ = b2 * x ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb2, norm_pow]
      linarith
    exact mul_le_mul_of_nonneg_left hinner hfac
  have hnorm_C :
      ‖C₁‖ ≤
        2 * (1 - x ^ 2) * (1 - p ^ 2) *
          (8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2)) := by
    have hconj : γ * starRingEnd ℂ γ = (x : ℂ) ^ 2 := Complex.mul_conj' γ
    let fac : ℝ := 2 * (1 - x ^ 2) * (1 - p ^ 2)
    let c_pos : ℝ := 8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * (1 - p ^ 2) * x ^ 2
    let c_lin : ℝ := 9 * (1 - t) * p ^ 2
    have hC_eq : C₁ = -(fac : ℂ) * ((c_pos : ℂ) - (c_lin : ℂ) * starRingEnd ℂ γ) := by
      dsimp only [C₁, fac, c_pos, c_lin]
      push_cast
      linear_combination -18 * (1 - (x : ℂ) ^ 2) * (1 - (p : ℂ) ^ 2) ^ 2 * hconj
    have hfac : 0 ≤ fac := by positivity
    have hcpos : 0 ≤ c_pos := by positivity
    have hclin : 0 ≤ c_lin := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg p)
    rw [hC_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hfac]
    have hinner : ‖(c_pos : ℂ) - (c_lin : ℂ) * starRingEnd ℂ γ‖ ≤ c_pos + c_lin * x := by
      calc
        ‖(c_pos : ℂ) - (c_lin : ℂ) * starRingEnd ℂ γ‖
            ≤ ‖(c_pos : ℂ)‖ + ‖(c_lin : ℂ) * starRingEnd ℂ γ‖ := norm_sub_le _ _
        _ = c_pos + c_lin * x := by
            rw [Complex.norm_real, Real.norm_of_nonneg hcpos, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hclin, Complex.norm_conj]
    calc
      fac * ‖(c_pos : ℂ) - (c_lin : ℂ) * starRingEnd ℂ γ‖
          ≤ fac * (c_pos + c_lin * x) := mul_le_mul_of_nonneg_left hinner hfac
      _ = 2 * (1 - x ^ 2) * (1 - p ^ 2) *
            (8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2)) := by
          dsimp only [fac, c_pos, c_lin]; ring
  have hnorm_D :
      ‖D₁‖ ≤
        18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2) * ((1 - p ^ 2) * x + (1 - t) * p ^ 2) := by
    let fac : ℝ := 18 * (1 - x ^ 2) * (1 - y ^ 2) * (1 - p ^ 2)
    let d1 : ℝ := 1 - p ^ 2
    let d0 : ℝ := (1 - t) * p ^ 2
    have hD_eq : D₁ = (fac : ℂ) * ((d1 : ℂ) * γ - (d0 : ℂ)) := by
      dsimp only [D₁, fac, d1, d0]
      push_cast
      ring
    have hfac : 0 ≤ fac := by positivity
    have hd1 : 0 ≤ d1 := hp2
    have hd0 : 0 ≤ d0 := mul_nonneg (by linarith) (sq_nonneg p)
    rw [hD_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hfac]
    have hinner : ‖(d1 : ℂ) * γ - (d0 : ℂ)‖ ≤ d1 * x + d0 := by
      calc
        ‖(d1 : ℂ) * γ - (d0 : ℂ)‖ ≤ ‖(d1 : ℂ) * γ‖ + ‖(d0 : ℂ)‖ := norm_sub_le _ _
        _ = d1 * x + d0 := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd1, Complex.norm_real,
              Real.norm_of_nonneg hd0]
    exact mul_le_mul_of_nonneg_left hinner hfac
  have htri : ‖144 * taylorHankelDet g 3 1‖ ≤ ‖A₁‖ + ‖B₁‖ * y + ‖C₁‖ * y ^ 2 + ‖D₁‖ := by
    rw [h144]
    have hBη : ‖B₁ * η‖ = ‖B₁‖ * y := norm_mul B₁ η
    have hCη2 : ‖C₁ * η ^ 2‖ = ‖C₁‖ * y ^ 2 := by rw [norm_mul, norm_pow]
    have hDρ : ‖D₁ * ρ‖ ≤ ‖D₁‖ := by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg D₁) hρ
    have h1 := norm_add_le (A₁ + B₁ * η + C₁ * η ^ 2) (D₁ * ρ)
    have h2 := norm_add_le (A₁ + B₁ * η) (C₁ * η ^ 2)
    have h3 := norm_add_le A₁ (B₁ * η)
    linarith
  have hpoly : ‖A₁‖ + ‖B₁‖ * y + ‖C₁‖ * y ^ 2 + ‖D₁‖ ≤ h3UpperPoly p x y t := by
    have hBy : ‖B₁‖ * y ≤
        y * (4 * (1 - x ^ 2) * p * (1 - p ^ 2) *
          ((2 - 3 * t + 9 * t ^ 2) * p ^ 2 + (1 - p ^ 2) * x ^ 2 +
            (6 - 7 * t + 3 * p ^ 2 - 2 * t * p ^ 2) * x)) := by
      calc
        ‖B₁‖ * y = y * ‖B₁‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm_B hy0
    have hCy : ‖C₁‖ * y ^ 2 ≤
        y ^ 2 * (2 * (1 - x ^ 2) * (1 - p ^ 2) *
          (8 * (1 - x ^ 2) * (1 - p ^ 2) + 9 * x * ((1 - p ^ 2) * x + (1 - t) * p ^ 2))) := by
      calc
        ‖C₁‖ * y ^ 2 = y ^ 2 * ‖C₁‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hnorm_C (sq_nonneg y)
    rw [h3UpperPoly_apply]
    linarith
  have h16 := h3UpperPoly_le_16 hp0 hp1 hx0 hx1 hy0 hy1 ht0 ht1
  have hbound144 : ‖144 * taylorHankelDet g 3 1‖ ≤ 16 := htri.trans (hpoly.trans h16)
  rw [norm_mul, Complex.norm_ofNat] at hbound144
  linarith

/-- Upper bound on the third Hankel determinant: for positive integers `m, n` with `2 * m ≤ n`
and every `f ∈ Complex.IsMaMindaStarlike (ratQuadPhi m n)`,
`‖taylorHankelDet f 3 1‖ ≤ 1 / 9`. -/
theorem norm_taylorHankelDet_three_one_le_ninth {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 * m ≤ n) {f : ℂ → ℂ} (hf : IsMaMindaStarlike (ratQuadPhi m n) f) :
    ‖taylorHankelDet f 3 1‖ ≤ 1 / 9 := by
  have ht0 : (0 : ℝ) ≤ (m : ℝ) / n :=
    (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)).le
  have ht1 : (m : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    have h' : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  rw [ratQuadPhi_def] at hf
  exact norm_taylorHankelDet_three_one_le_ninth_of_quadPhi ht0 ht1 hf

/-- Sharpness (`IsGreatest`) of the `1 / 9` third Hankel determinant bound over
`Complex.IsMaMindaStarlike (quadPhi t)` for `0 ≤ t ≤ 1 / 2`. -/
theorem isGreatest_norm_taylorHankelDet_three_one_quadPhi {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) ''
      {f : ℂ → ℂ | IsMaMindaStarlike (quadPhi t) f}) (1 / 9) := by
  refine ⟨⟨thirdHankelExtremal t, isMaMindaStarlike_quadPhi_thirdHankelExtremal t,
    norm_taylorHankelDet_three_one_thirdHankelExtremal t⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_three_one_le_ninth_of_quadPhi ht0 ht1 hf

/-- Sharpness (`IsGreatest`) of the `1 / 9` third Hankel determinant bound over
`Complex.IsMaMindaStarlike (ratQuadPhi m n)` for positive integers `m, n` with `2 * m ≤ n`. -/
theorem isGreatest_norm_taylorHankelDet_three_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 * m ≤ n) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) ''
      {f : ℂ → ℂ | IsMaMindaStarlike (ratQuadPhi m n) f}) (1 / 9) := by
  refine ⟨⟨thirdHankelExtremal ((m : ℝ) / n),
    isMaMindaStarlike_ratQuadPhi_thirdHankelExtremal m n,
    norm_taylorHankelDet_three_one_thirdHankelExtremal ((m : ℝ) / n)⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_three_one_le_ninth hm hn hmn hf

/-- Exact supremum `sSup` of `‖H₃(1)(f)‖` over `IsMaMindaStarlike (ratQuadPhi m n)` is `1 / 9`.
-/
theorem sSup_norm_taylorHankelDet_three_one {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 * m ≤ n) :
    sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 3 1‖) ''
      {f : ℂ → ℂ | IsMaMindaStarlike (ratQuadPhi m n) f}) = 1 / 9 :=
  (isGreatest_norm_taylorHankelDet_three_one hm hn hmn).csSup_eq

/-- Joint non-vacuity witness for the third Hankel determinant bound: for `(m, n) = (1, 3)`
(`0 < m`, `0 < n`, `2 * m ≤ n`), `thirdHankelExtremal (1 / 3)` belongs to
`Complex.IsMaMindaStarlike (ratQuadPhi 1 3)` and attains `‖taylorHankelDet f 3 1‖ = 1 / 9`. -/
theorem exists_isMaMindaStarlike_ratQuadPhi_thirdHankel :
    ∃ f : ℂ → ℂ, IsMaMindaStarlike (ratQuadPhi 1 3) f ∧
      ‖taylorHankelDet f 3 1‖ = 1 / 9 :=
  ⟨thirdHankelExtremal (((1 : ℕ) : ℝ) / (3 : ℕ)),
    isMaMindaStarlike_ratQuadPhi_thirdHankelExtremal 1 3,
    norm_taylorHankelDet_three_one_thirdHankelExtremal (((1 : ℕ) : ℝ) / (3 : ℕ))⟩

end Papers.arxiv_2604_09266
