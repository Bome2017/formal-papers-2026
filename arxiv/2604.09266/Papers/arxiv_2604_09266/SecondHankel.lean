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

/-!
# Sharp Bound for the Second Hankel Determinant in $\mathcal{S}^*(\varphi)$

This module formalizes Theorem 3.1 of Allu and Kumar (`arXiv:2604.09266`), proving that every
function $f$ in the Ma–Minda starlike class associated with the quadratic symbol
$\varphi_t(z) = 1 + z + t z^2$ ($0 \le t \le 1/2$) — and in particular $\varphi_{m,n}(z) = 1 + z +
\frac{m}{n} z^2$ with $0 < m, 0 < n, 2 m \le n$ — satisfies $\lvert H_2(2) \rvert \le 1/4$, and
that this bound is sharp via the extremal function
$f_2(z) = z \exp(z^2 / 2 + \frac{t}{4} z^4)$.

## Main declarations

- `Papers.arxiv_2604_09266.secondHankelExtremal`: the extremal function
  $z \mapsto z \exp(z^2 / 2 + (a / 4) z^4)$ corresponding to the Schwarz map $w(z) = z^2$.
- `Papers.arxiv_2604_09266.isMaMindaStarlike_quadPhi_secondHankelExtremal`,
  `Papers.arxiv_2604_09266.isMaMindaStarlike_ratQuadPhi_secondHankelExtremal`: Ma–Minda
  starlike membership of the extremal function.
- `Papers.arxiv_2604_09266.taylorCoeffZero_secondHankelExtremal_two`,
  `Papers.arxiv_2604_09266.taylorCoeffZero_secondHankelExtremal_three`,
  `Papers.arxiv_2604_09266.taylorCoeffZero_secondHankelExtremal_four`,
  `Papers.arxiv_2604_09266.taylorCoeffZero_secondHankelExtremal_five`,
  `Papers.arxiv_2604_09266.norm_taylorHankelDet_two_two_secondHankelExtremal`: Taylor
  coefficients $a_2 = 0$, $a_3 = 1/2$, $a_4 = 0$, $a_5 = (1 + 2a)/8$ and $\lvert H_2(2) \rvert =
  1/4$ for the extremal function.
- `Papers.arxiv_2604_09266.norm_taylorHankelDet_two_two_le_quarter_of_quadPhi`,
  `Papers.arxiv_2604_09266.norm_taylorHankelDet_two_two_le_quarter`,
  `Papers.arxiv_2604_09266.isGreatest_norm_taylorHankelDet_two_two_quadPhi`,
  `Papers.arxiv_2604_09266.isGreatest_norm_taylorHankelDet_two_two`: Theorem 3.1 (`|H₂(2)| ≤ 1/4`
  and sharpness).

## Source correspondence

In `Gen_Bern_Starlike.tex`:
- Theorem 3.1 upper bound via Choi–Kim–Sugawa Lemma 2 and Prokhorov–Szynal Lemma 3 (lines
  660–887): `norm_taylorHankelDet_two_two_le_quarter_of_quadPhi`,
  `norm_taylorHankelDet_two_two_le_quarter`.
- Extremal function $f(z) = z \exp(z^2/2 + (m/4n) z^4)$ and sharpness check (lines 888–954):
  `secondHankelExtremal`, `isMaMindaStarlike_quadPhi_secondHankelExtremal`,
  `taylorCoeffZero_secondHankelExtremal_*`, `norm_taylorHankelDet_two_two_secondHankelExtremal`,
  `isGreatest_norm_taylorHankelDet_two_two`.

## Formalization Notes

None (uses the repaired Choi–Kim–Sugawa Lemma 2 from `CoeffsAndParam.lean`).
-/

public section

open Complex Metric Set

namespace Papers.arxiv_2604_09266

/-! ### Extremal function $f_2(z) = z \exp(z^2 / 2 + (a / 4) z^4)$ -/

/-- Extremal function for the second Hankel determinant in $\mathcal{S}^*(\varphi_a)$:
$f_2(z) = z \exp(z^2 / 2 + (a / 4) z^4)$, satisfying $z f_2'(z) / f_2(z) = \varphi_a(z^2)$. -/
noncomputable def secondHankelExtremal (a : ℝ) (z : ℂ) : ℂ :=
  z * Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4)

/-- Definitional unfolding of `secondHankelExtremal`. -/
theorem secondHankelExtremal_def (a : ℝ) :
    secondHankelExtremal a = fun z ↦ z * Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4) := by
  ext z
  rw [secondHankelExtremal]

/-- Pointwise evaluation formula for `secondHankelExtremal`. -/
theorem secondHankelExtremal_apply (a : ℝ) (z : ℂ) :
    secondHankelExtremal a z = z * Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4) := by
  rw [secondHankelExtremal]

private lemma hasDerivAt_secondHankelExtremal (a : ℝ) (z : ℂ) :
    HasDerivAt (secondHankelExtremal a)
      (Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4) * (1 + z ^ 2 + (a : ℂ) * z ^ 4)) z := by
  rw [secondHankelExtremal_def]
  have hpow2 : HasDerivAt (fun w : ℂ ↦ w ^ 2 / 2) z z := by
    have h := ((hasDerivAt_id' z).pow 2).div_const (2 : ℂ)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hpow4 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) * w ^ 4 / 4) ((a : ℂ) * z ^ 3) z := by
    have h := (((hasDerivAt_id' z).pow 4).const_mul (a : ℂ)).div_const (4 : ℂ)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  have hexp : HasDerivAt (fun w : ℂ ↦ Complex.exp (w ^ 2 / 2 + (a : ℂ) * w ^ 4 / 4))
      (Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4) * (z + (a : ℂ) * z ^ 3)) z :=
    (hpow2.fun_add hpow4).cexp
  exact ((hasDerivAt_id' z).fun_mul hexp).congr_deriv (by ring)

/-- `secondHankelExtremal a` is entire (`Differentiable ℂ`). -/
theorem differentiable_secondHankelExtremal (a : ℝ) :
    Differentiable ℂ (secondHankelExtremal a) := fun z ↦
  (hasDerivAt_secondHankelExtremal a z).differentiableAt

/-- `secondHankelExtremal a` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem isNormalizedAnalytic_secondHankelExtremal (a : ℝ) :
    IsNormalizedAnalytic (secondHankelExtremal a) := by
  refine isNormalizedAnalytic_iff.mpr
    ⟨(differentiable_secondHankelExtremal a).differentiableOn, ?_, ?_⟩
  · simp [secondHankelExtremal_apply]
  · simpa using (hasDerivAt_secondHankelExtremal a 0).deriv

private lemma dslope_secondHankelExtremal_zero (a : ℝ) (z : ℂ) :
    dslope (secondHankelExtremal a) 0 z = Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4) := by
  by_cases hz : z = 0
  · subst hz
    rw [dslope_same, (isNormalizedAnalytic_secondHankelExtremal a).deriv_zero]
    simp
  · rw [(isNormalizedAnalytic_secondHankelExtremal a).dslope_eq_div hz,
      secondHankelExtremal_apply]
    field_simp [hz]

private lemma isSchwarzMap_sq : IsSchwarzMap (fun z : ℂ ↦ z ^ 2) := by
  refine isSchwarzMap_iff.mpr ⟨differentiableOn_id.pow 2, fun z hz ↦ ?_, by simp⟩
  rw [mem_ball_zero_iff, norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (by decide)

private lemma logDerivNormalized_secondHankelExtremal (a : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (secondHankelExtremal a) z = quadPhi a (z ^ 2) := by
  have hd_ne : dslope (secondHankelExtremal a) 0 z ≠ 0 := by
    rw [dslope_secondHankelExtremal_zero]
    exact Complex.exp_ne_zero _
  rw [(isNormalizedAnalytic_secondHankelExtremal a).logDerivNormalized_eq_deriv_div_dslope hz hd_ne,
    (hasDerivAt_secondHankelExtremal a z).deriv, dslope_secondHankelExtremal_zero, quadPhi_apply]
  have hexp_ne : Complex.exp (z ^ 2 / 2 + (a : ℂ) * z ^ 4 / 4) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hexp_ne]

/-- `secondHankelExtremal a` belongs to `Complex.IsMaMindaStarlike (quadPhi a)` for every
`a : ℝ`. -/
theorem isMaMindaStarlike_quadPhi_secondHankelExtremal (a : ℝ) :
    IsMaMindaStarlike (quadPhi a) (secondHankelExtremal a) := by
  refine isMaMindaStarlike_iff.mpr ⟨isNormalizedAnalytic_secondHankelExtremal a,
    fun z _ ↦ by rw [dslope_secondHankelExtremal_zero]; exact Complex.exp_ne_zero _,
    isSubordinate_iff.mpr ⟨fun z ↦ z ^ 2, isSchwarzMap_sq, fun z hz ↦ ?_⟩⟩
  exact logDerivNormalized_secondHankelExtremal a hz

/-- `secondHankelExtremal ((m : ℝ) / n)` belongs to `Complex.IsMaMindaStarlike (ratQuadPhi m n)`.
-/
theorem isMaMindaStarlike_ratQuadPhi_secondHankelExtremal (m n : ℕ) :
    IsMaMindaStarlike (ratQuadPhi m n) (secondHankelExtremal ((m : ℝ) / n)) := by
  rw [ratQuadPhi_def]
  exact isMaMindaStarlike_quadPhi_secondHankelExtremal ((m : ℝ) / n)

private lemma taylorCoeffZero_sq_eval (k : ℕ) :
    taylorCoeffZero (fun z : ℂ ↦ z ^ 2) k = if k = 2 then 1 else 0 := by
  refine taylorCoeffZero_eq_of_hasSum_on_ball
    (a := fun n : ℕ ↦ if n = 2 then (1 : ℂ) else 0) (fun z _ ↦ ?_) k
  have hs : HasSum (fun n : ℕ ↦ (if n = 2 then (1 : ℂ) else 0) * z ^ n)
      ((if (2 : ℕ) = 2 then (1 : ℂ) else 0) * z ^ 2) :=
    hasSum_single 2 fun j hj ↦ by simp [hj]
  simpa using hs

private lemma coeffs_secondHankelExtremal (a : ℝ) :
    taylorCoeffZero (secondHankelExtremal a) 2 = 0 ∧
      taylorCoeffZero (secondHankelExtremal a) 3 = 1 / 2 ∧
      taylorCoeffZero (secondHankelExtremal a) 4 = 0 ∧
      taylorCoeffZero (secondHankelExtremal a) 5 = ((1 + 2 * (a : ℂ)) / 8) := by
  have h := coeffs_of_logDerivNormalized_eq_quadPhi_comp
    (isMaMindaStarlike_quadPhi_secondHankelExtremal a) isSchwarzMap_sq
    (fun z hz ↦ logDerivNormalized_secondHankelExtremal a hz)
  simp only [taylorCoeffZero_sq_eval] at h
  norm_num at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2]
  ring

/-- Second Taylor coefficient of `secondHankelExtremal a`: `a₂ = 0`. -/
theorem taylorCoeffZero_secondHankelExtremal_two (a : ℝ) :
    taylorCoeffZero (secondHankelExtremal a) 2 = 0 :=
  (coeffs_secondHankelExtremal a).1

/-- Third Taylor coefficient of `secondHankelExtremal a`: `a₃ = 1 / 2`. -/
theorem taylorCoeffZero_secondHankelExtremal_three (a : ℝ) :
    taylorCoeffZero (secondHankelExtremal a) 3 = 1 / 2 :=
  (coeffs_secondHankelExtremal a).2.1

/-- Fourth Taylor coefficient of `secondHankelExtremal a`: `a₄ = 0`. -/
theorem taylorCoeffZero_secondHankelExtremal_four (a : ℝ) :
    taylorCoeffZero (secondHankelExtremal a) 4 = 0 :=
  (coeffs_secondHankelExtremal a).2.2.1

/-- Fifth Taylor coefficient of `secondHankelExtremal a`: `a₅ = (1 + 2 * a) / 8`
(equals `(n + 2m) / (8n)` for `a = m / n`). -/
theorem taylorCoeffZero_secondHankelExtremal_five (a : ℝ) :
    taylorCoeffZero (secondHankelExtremal a) 5 = (1 + 2 * (a : ℂ)) / 8 :=
  (coeffs_secondHankelExtremal a).2.2.2

/-- Exact second Hankel determinant of `secondHankelExtremal a`: `H₂(2)(f₂) = -1 / 4`. -/
theorem taylorHankelDet_two_two_secondHankelExtremal (a : ℝ) :
    taylorHankelDet (secondHankelExtremal a) 2 2 = -1 / 4 := by
  rw [hankelDet_two_two, taylorCoeffZero_secondHankelExtremal_two,
    taylorCoeffZero_secondHankelExtremal_three, taylorCoeffZero_secondHankelExtremal_four]
  norm_num

/-- Exact modulus of the second Hankel determinant for `secondHankelExtremal a`:
`‖H₂(2)(f₂)‖ = 1 / 4`. -/
theorem norm_taylorHankelDet_two_two_secondHankelExtremal (a : ℝ) :
    ‖taylorHankelDet (secondHankelExtremal a) 2 2‖ = 1 / 4 := by
  rw [taylorHankelDet_two_two_secondHankelExtremal]
  norm_num

/-! ### Theorem 3.1: Sharp bound `|H₂(2)| ≤ 1 / 4` -/

/-- Upper bound on the second Hankel determinant (real-parameter version): for `0 ≤ t ≤ 1 / 2`
and every `f ∈ Complex.IsMaMindaStarlike (quadPhi t)`, `‖taylorHankelDet f 2 2‖ ≤ 1 / 4`. -/
theorem norm_taylorHankelDet_two_two_le_quarter_of_quadPhi {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) {f : ℂ → ℂ} (hf : IsMaMindaStarlike (quadPhi t) f) :
    ‖taylorHankelDet f 2 2‖ ≤ 1 / 4 := by
  obtain ⟨θ, ω, hg_star, hω, hlog_eq, hc1_im, hc1_nonneg, hc1_le_one, hH2_eq, -⟩ :=
    exists_schwarz_and_rotation_of_isMaMindaStarlike_quadPhi t hf
  rw [← hH2_eq]
  obtain ⟨γ, η, _, hγ, hη, _, hc2, hc3, -⟩ := schwarz_coeff_param_of_im_zero hω hc1_im
  let p : ℝ := (taylorCoeffZero ω 1).re
  have hp0 : 0 ≤ p := hc1_nonneg
  have hp1 : p ≤ 1 := hc1_le_one
  have hc1_eq : taylorCoeffZero ω 1 = (p : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im (taylorCoeffZero ω 1)]
    rw [hc1_im, Complex.ofReal_zero, zero_mul, add_zero]
  let g : ℂ → ℂ := rotateNormalized θ f
  have h12 :
      12 * taylorHankelDet g 2 2 =
        -((1 + 3 * (t : ℂ) ^ 2) * (p : ℂ) ^ 4) +
          (2 * (t : ℂ) * (p : ℂ) ^ 2 * (1 - (p : ℂ) ^ 2)) * γ +
          (-3 + 2 * (p : ℂ) ^ 2 + (p : ℂ) ^ 4) * γ ^ 2 +
          (4 * η * (p : ℂ) * (1 - (p : ℂ) ^ 2)) * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) := by
    have h33 := hankelDet_two_two_eq_schwarz hg_star hω hlog_eq
    dsimp only at h33
    rw [h33, hc2, hc3, hc1_eq]
    ring
  have hbound12 : ‖12 * taylorHankelDet g 2 2‖ ≤ 3 := by
    rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
    · have h0 : 12 * taylorHankelDet g 2 2 = -3 * γ ^ 2 := by
        rw [h12, ← hp_zero]
        simp
      have hγ2 : ‖γ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg γ]
      rw [h0, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow]
      linarith
    · rcases eq_or_lt_of_le hp1 with hp_one | hp_lt_one
      · have h1 : 12 * taylorHankelDet g 2 2 = -((1 + 3 * t ^ 2 : ℝ) : ℂ) := by
          rw [h12, hp_one]
          push_cast
          ring
        rw [h1, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg t]
      · let d : ℝ := 4 * p * (1 - p ^ 2)
        have hd_pos : 0 < d := by
          have h1mp : 0 < 1 - p ^ 2 := by nlinarith
          positivity
        let Ar : ℝ := -(1 + 3 * t ^ 2) * p ^ 4 / d
        let Br : ℝ := 2 * t * p ^ 2 * (1 - p ^ 2) / d
        let Cr : ℝ := (-3 + 2 * p ^ 2 + p ^ 4) / d
        have h12_scaled :
            12 * taylorHankelDet g 2 2 =
              (d : ℂ) * ((Ar : ℂ) + (Br : ℂ) * γ + (Cr : ℂ) * γ ^ 2) +
                (d : ℂ) * η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ) := by
          rw [h12]
          have hpC : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_pos.ne'
          have h1mpC : (1 - (p : ℂ) ^ 2) ≠ 0 := by
            exact_mod_cast show 1 - p ^ 2 ≠ 0 by nlinarith
          dsimp only [Ar, Br, Cr, d]
          push_cast
          field_simp [hpC, h1mpC]
        have htri :
            ‖12 * taylorHankelDet g 2 2‖ ≤
              d * (‖(Ar : ℂ) + (Br : ℂ) * γ + (Cr : ℂ) * γ ^ 2‖ + 1 - ‖γ‖ ^ 2) := by
          have htri0 := norm_add_le
            ((d : ℂ) * ((Ar : ℂ) + (Br : ℂ) * γ + (Cr : ℂ) * γ ^ 2))
            ((d : ℂ) * η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ))
          rw [← h12_scaled] at htri0
          have hn1 : ‖(d : ℂ) * ((Ar : ℂ) + (Br : ℂ) * γ + (Cr : ℂ) * γ ^ 2)‖ =
              d * ‖(Ar : ℂ) + (Br : ℂ) * γ + (Cr : ℂ) * γ ^ 2‖ := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
          have h1mγ : 0 ≤ 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
          have hn2 : ‖(d : ℂ) * η * ((1 - ‖γ‖ ^ 2 : ℝ) : ℂ)‖ ≤ d * (1 - ‖γ‖ ^ 2) := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg hd_pos.le, Real.norm_of_nonneg h1mγ]
            have hdn : 0 ≤ d * (1 - ‖γ‖ ^ 2) := mul_nonneg hd_pos.le h1mγ
            calc
              d * ‖η‖ * (1 - ‖γ‖ ^ 2) = ‖η‖ * (d * (1 - ‖γ‖ ^ 2)) := by ring
              _ ≤ 1 * (d * (1 - ‖γ‖ ^ 2)) := mul_le_mul_of_nonneg_right hη hdn
              _ = d * (1 - ‖γ‖ ^ 2) := one_mul _
          linarith
        have hγ_mem : γ ∈ Metric.closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hγ
        have hCKS_le := choiKimSugawa_max_le Ar Br Cr hγ_mem
        have hAr_nonpos : Ar ≤ 0 := by
          dsimp only [Ar]
          have hnum : -(1 + 3 * t ^ 2) * p ^ 4 ≤ 0 := by
            nlinarith [sq_nonneg t, sq_nonneg (p ^ 2)]
          exact div_nonpos_of_nonpos_of_nonneg hnum hd_pos.le
        have hCr_nonpos : Cr ≤ 0 := by
          dsimp only [Cr]
          have hnum : -3 + 2 * p ^ 2 + p ^ 4 ≤ 0 := by nlinarith
          exact div_nonpos_of_nonpos_of_nonneg hnum hd_pos.le
        have hBr_nonneg : 0 ≤ Br := by
          dsimp only [Br]
          have h1mp : 0 ≤ 1 - p ^ 2 := by nlinarith
          exact div_nonneg (by positivity) hd_pos.le
        have hAC : 0 ≤ Ar * Cr := mul_nonneg_of_nonpos_of_nonpos hAr_nonpos hCr_nonpos
        have hBr_eq : Br = t * p / 2 := by
          dsimp only [Br, d]
          have h1mp : 1 - p ^ 2 ≠ 0 := by nlinarith
          field_simp [hp_pos.ne', h1mp]
          ring
        have hCr_eq : Cr = -(3 + p ^ 2) / (4 * p) := by
          dsimp only [Cr, d]
          have hfac : -3 + 2 * p ^ 2 + p ^ 4 = -(3 + p ^ 2) * (1 - p ^ 2) := by ring
          have h1mp : 1 - p ^ 2 ≠ 0 := by nlinarith
          rw [hfac]
          field_simp [hp_pos.ne', h1mp]
        have hB_cond : 2 * (1 - |Cr|) ≤ |Br| := by
          rw [abs_of_nonneg hBr_nonneg, abs_of_nonpos hCr_nonpos, hBr_eq, hCr_eq]
          have hneg : -(3 + p ^ 2) / (4 * p) = -((3 + p ^ 2) / (4 * p)) := by ring
          rw [hneg, neg_neg]
          have h4p : 2 * (1 - (3 + p ^ 2) / (4 * p)) = (4 * p - 3 - p ^ 2) / (2 * p) := by
            field_simp [hp_pos.ne']
            ring
          rw [h4p, div_le_div_iff₀ (by positivity) (by positivity)]
          have hnum_neg : 4 * p - 3 - p ^ 2 < 0 := by
            have hfac : 4 * p - 3 - p ^ 2 = -((1 - p) * (3 - p)) := by ring
            have hp1_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
            have hp3_pos : 0 < 3 - p := by linarith
            rw [hfac]
            nlinarith
          have hrhs_nonneg : 0 ≤ t * p * (2 * p) := by positivity
          nlinarith
        have hY_eq := choiKimSugawa_case_mul_nonneg hAC hB_cond
        have hd_sum : d * (|Ar| + |Br| + |Cr|) =
            3 - 2 * (1 - t) * p ^ 2 - t * (2 - 3 * t) * p ^ 4 := by
          rw [abs_of_nonpos hAr_nonpos, abs_of_nonneg hBr_nonneg, abs_of_nonpos hCr_nonpos]
          dsimp only [Ar, Br, Cr]
          field_simp [hd_pos.ne']
          ring
        have hF_le : 3 - 2 * (1 - t) * p ^ 2 - t * (2 - 3 * t) * p ^ 4 ≤ 3 := by
          have h1t : 0 ≤ 2 * (1 - t) * p ^ 2 := mul_nonneg (by linarith) (sq_nonneg p)
          have h23t : 0 ≤ t * (2 - 3 * t) * p ^ 4 :=
            mul_nonneg (mul_nonneg ht0 (by linarith)) (by positivity)
          linarith
        calc
          ‖12 * taylorHankelDet g 2 2‖
              ≤ d * (‖(Ar : ℂ) + (Br : ℂ) * γ + (Cr : ℂ) * γ ^ 2‖ + 1 - ‖γ‖ ^ 2) := htri
          _ ≤ d * choiKimSugawaY Ar Br Cr := mul_le_mul_of_nonneg_left hCKS_le hd_pos.le
          _ = d * (|Ar| + |Br| + |Cr|) := by rw [hY_eq]
          _ = 3 - 2 * (1 - t) * p ^ 2 - t * (2 - 3 * t) * p ^ 4 := hd_sum
          _ ≤ 3 := hF_le
  rw [norm_mul, Complex.norm_ofNat] at hbound12
  linarith

/-- Upper bound on the second Hankel determinant: for positive integers `m, n` with `2 * m ≤ n`
and every `f ∈ Complex.IsMaMindaStarlike (ratQuadPhi m n)`,
`‖taylorHankelDet f 2 2‖ ≤ 1 / 4`. -/
theorem norm_taylorHankelDet_two_two_le_quarter {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 * m ≤ n) {f : ℂ → ℂ} (hf : IsMaMindaStarlike (ratQuadPhi m n) f) :
    ‖taylorHankelDet f 2 2‖ ≤ 1 / 4 := by
  have ht0 : (0 : ℝ) ≤ (m : ℝ) / n :=
    (div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)).le
  have ht1 : (m : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    have h' : (2 * m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
    linarith
  rw [ratQuadPhi_def] at hf
  exact norm_taylorHankelDet_two_two_le_quarter_of_quadPhi ht0 ht1 hf

/-- Sharpness (`IsGreatest`) of the `1 / 4` second Hankel determinant bound over
`Complex.IsMaMindaStarlike (quadPhi t)` for `0 ≤ t ≤ 1 / 2`. -/
theorem isGreatest_norm_taylorHankelDet_two_two_quadPhi {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1 / 2) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) ''
      {f : ℂ → ℂ | IsMaMindaStarlike (quadPhi t) f}) (1 / 4) := by
  refine ⟨⟨secondHankelExtremal t, isMaMindaStarlike_quadPhi_secondHankelExtremal t,
    norm_taylorHankelDet_two_two_secondHankelExtremal t⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_two_two_le_quarter_of_quadPhi ht0 ht1 hf

/-- Sharpness (`IsGreatest`) of the `1 / 4` second Hankel determinant bound over
`Complex.IsMaMindaStarlike (ratQuadPhi m n)` for positive integers `m, n` with `2 * m ≤ n`. -/
theorem isGreatest_norm_taylorHankelDet_two_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 * m ≤ n) :
    IsGreatest ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) ''
      {f : ℂ → ℂ | IsMaMindaStarlike (ratQuadPhi m n) f}) (1 / 4) := by
  refine ⟨⟨secondHankelExtremal ((m : ℝ) / n),
    isMaMindaStarlike_ratQuadPhi_secondHankelExtremal m n,
    norm_taylorHankelDet_two_two_secondHankelExtremal ((m : ℝ) / n)⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact norm_taylorHankelDet_two_two_le_quarter hm hn hmn hf

/-- Exact supremum `sSup` of `‖H₂(2)(f)‖` over `IsMaMindaStarlike (ratQuadPhi m n)` is `1 / 4`.
-/
theorem sSup_norm_taylorHankelDet_two_two {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : 2 * m ≤ n) :
    sSup ((fun f : ℂ → ℂ ↦ ‖taylorHankelDet f 2 2‖) ''
      {f : ℂ → ℂ | IsMaMindaStarlike (ratQuadPhi m n) f}) = 1 / 4 :=
  (isGreatest_norm_taylorHankelDet_two_two hm hn hmn).csSup_eq

/-- Joint non-vacuity witness for the second Hankel determinant bound: for `(m, n) = (1, 3)`
(`0 < m`, `0 < n`, `2 * m ≤ n`), `secondHankelExtremal (1 / 3)` belongs to
`Complex.IsMaMindaStarlike (ratQuadPhi 1 3)` and attains `‖taylorHankelDet f 2 2‖ = 1 / 4`. -/
theorem exists_isMaMindaStarlike_ratQuadPhi_secondHankel :
    ∃ f : ℂ → ℂ, IsMaMindaStarlike (ratQuadPhi 1 3) f ∧
      ‖taylorHankelDet f 2 2‖ = 1 / 4 :=
  ⟨secondHankelExtremal (((1 : ℕ) : ℝ) / (3 : ℕ)),
    isMaMindaStarlike_ratQuadPhi_secondHankelExtremal 1 3,
    norm_taylorHankelDet_two_two_secondHankelExtremal (((1 : ℕ) : ℝ) / (3 : ℕ))⟩

end Papers.arxiv_2604_09266
