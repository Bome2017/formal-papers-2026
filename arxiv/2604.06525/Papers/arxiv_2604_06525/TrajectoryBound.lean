module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ji, Guanghui Lan, "Stochastic
   Auto-conditioned Fast Gradient Methods with Optimal Rates", arXiv:2604.06525,
   https://arxiv.org/abs/2604.06525. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_06525.OneStepAnalysis

/-!
# Trajectory-Wise Convergence Guarantee (Proposition 1)

This module formalizes Proposition 1 (`\label{thm:main-expectation}`, eq. `(eqn:final-iterate)`)
of `arXiv:2604.06525` together with its unrelaxed sharp version (`prop_main_trajectory_unrelaxed`)
that preserves both the exact unrelaxed noise sum `16 β η_k² Δ_k / (a_{k-1} ζ_k Γ_k (1 + γ_k))`
and the sharp `β² (2 - β)` coefficient on `‖z_k - y_{k-1}‖²`.

## Main declarations

* `Papers.«arxiv-2604.06525».smoothness_fluctuation_young`
* `Papers.«arxiv-2604.06525».zetaSeq_le_two_sub_beta`
* `Papers.«arxiv-2604.06525».noise_coeff_relax`
* `Papers.«arxiv-2604.06525».prop_main_trajectory_unrelaxed`
* `Papers.«arxiv-2604.06525».prop_main_trajectory`

## Source correspondence

* `main.tex` (`arXiv:2604.06525`),
  Section 4.1, `\label{thm:main-expectation}` and eqs. `(eqn:prop-intermediate-3)`,
  `(eqn:noise-initial)`, `(eqn:final-iterate)`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2604_06525

section Proposition1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Weighted Young bound for the local smoothness fluctuation term
(eq. `(eqn:prop-intermediate-3)`): for `xPrev = (τ / (1 + τ)) • xPrev2 + (1 / (1 + τ)) • zPrev`,
`(1 / 2) β η τ (Ltilde - Lpop) / aPrev * ‖xPrev - xPrev2‖² ≤
(9 n β² λ (Ltilde - Lpop)² / (aPrev τ²) + η² aPrev2 / (36 λ n)) *
(‖zPrev - xStar‖² / aPrev2 + ‖xStar - xPrev2‖² / aPrev3)`. -/
theorem smoothness_fluctuation_young {xPrev2 xPrev zPrev xStar : E}
    {β η τ Ltilde Lpop aPrev aPrev2 aPrev3 lam nR : ℝ}
    (hβ : 0 ≤ β) (hη : 0 ≤ η) (hτ : 0 < τ) (hlam : 0 < lam) (hn : 0 < nR)
    (haPrev : 0 < aPrev) (haPrev2 : 0 < aPrev2) (haPrev3 : 0 < aPrev3)
    (ha32 : aPrev3 ≤ aPrev2) (ha21 : aPrev2 ≤ aPrev)
    (hx : xPrev = (τ / (1 + τ)) • xPrev2 + (1 / (1 + τ)) • zPrev) :
    (1 / 2) * β * η * τ * (Ltilde - Lpop) / aPrev * ‖xPrev - xPrev2‖ ^ 2 ≤
      (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
        η ^ 2 * aPrev2 / (36 * lam * nR)) *
      (‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3) := by
  have h1τ : 0 < 1 + τ := by linarith
  have hdiff : xPrev - xPrev2 = (1 / (1 + τ)) • (zPrev - xPrev2) := by
    rw [hx, smul_sub]
    have h1 : τ / (1 + τ) - 1 = -(1 / (1 + τ)) := by field_simp [h1τ.ne']; ring
    calc
      (τ / (1 + τ)) • xPrev2 + (1 / (1 + τ)) • zPrev - xPrev2
        = (τ / (1 + τ) - 1) • xPrev2 + (1 / (1 + τ)) • zPrev := by rw [sub_smul, one_smul]; abel
      _ = (1 / (1 + τ)) • zPrev - (1 / (1 + τ)) • xPrev2 := by rw [h1, neg_smul]; abel
  have hnorm_eq : ‖xPrev - xPrev2‖ ^ 2 = ‖zPrev - xPrev2‖ ^ 2 / (1 + τ) ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos h1τ), mul_pow, one_div,
      inv_pow, inv_mul_eq_div]
  have hsq_nn : 0 ≤ (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
      η ^ 2 * aPrev2 / (36 * lam * nR)) *
      (‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3) := by positivity
  by_cases hsign : Ltilde - Lpop ≤ 0
  · have hlhs_nonpos : (1 / 2) * β * η * τ * (Ltilde - Lpop) / aPrev * ‖xPrev - xPrev2‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsign) haPrev.le) (sq_nonneg _)
    exact hlhs_nonpos.trans hsq_nn
  · push Not at hsign
    have hτ_le : τ / (1 + τ) ^ 2 ≤ 1 / τ := by
      rw [div_le_div_iff₀ (by positivity) hτ]
      nlinarith
    have hyoung : (β * (Ltilde - Lpop) / τ) * η ≤
        9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) +
        η ^ 2 * aPrev2 / (36 * lam * nR) := by
      set A : ℝ := 3 * Real.sqrt (lam * nR / aPrev2) * (β * (Ltilde - Lpop) / τ)
      set B : ℝ := η * Real.sqrt (aPrev2 / (36 * lam * nR))
      have hsq : 0 ≤ (A - B) ^ 2 := sq_nonneg _
      have hprod : 2 * A * B = (β * (Ltilde - Lpop) / τ) * η := by
        dsimp only [A, B]
        have h1 : Real.sqrt (lam * nR / aPrev2) * Real.sqrt (aPrev2 / (36 * lam * nR)) = 1 / 6 := by
          rw [← Real.sqrt_mul (by positivity)]
          have hcan : lam * nR / aPrev2 * (aPrev2 / (36 * lam * nR)) = 1 / 36 := by
            field_simp [hlam.ne', hn.ne', haPrev2.ne']
          rw [hcan, show (1 / 36 : ℝ) = (1 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc
          2 * (3 * Real.sqrt (lam * nR / aPrev2) * (β * (Ltilde - Lpop) / τ)) *
              (η * Real.sqrt (aPrev2 / (36 * lam * nR)))
            = 6 * (Real.sqrt (lam * nR / aPrev2) * Real.sqrt (aPrev2 / (36 * lam * nR))) *
                ((β * (Ltilde - Lpop) / τ) * η) := by ring
          _ = (β * (Ltilde - Lpop) / τ) * η := by rw [h1]; ring
      have hA2 : A ^ 2 = 9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) := by
        dsimp only [A]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), div_pow]
        ring
      have hB2 : B ^ 2 = η ^ 2 * aPrev2 / (36 * lam * nR) := by
        dsimp only [B]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
      linarith [hsq, hprod, hA2, hB2]
    have hsplit_norm : ‖zPrev - xPrev2‖ ^ 2 ≤
        2 * ‖zPrev - xStar‖ ^ 2 + 2 * ‖xStar - xPrev2‖ ^ 2 := by
      have heq : zPrev - xPrev2 = (zPrev - xStar) + (xStar - xPrev2) := by abel
      rw [heq]
      exact norm_add_sq_le_two_mul _ _
    have h1 : (1 / 2) * β * η * τ * (Ltilde - Lpop) / aPrev * ‖xPrev - xPrev2‖ ^ 2 ≤
        ‖zPrev - xPrev2‖ ^ 2 / (2 * aPrev) * ((β * (Ltilde - Lpop) / τ) * η) := by
      rw [hnorm_eq]
      have hrew1 : (1 / 2) * β * η * τ * (Ltilde - Lpop) / aPrev *
          (‖zPrev - xPrev2‖ ^ 2 / (1 + τ) ^ 2) =
          (‖zPrev - xPrev2‖ ^ 2 / (2 * aPrev) * (β * (Ltilde - Lpop) * η)) *
            (τ / (1 + τ) ^ 2) := by ring
      have hrew2 : ‖zPrev - xPrev2‖ ^ 2 / (2 * aPrev) * ((β * (Ltilde - Lpop) / τ) * η) =
          (‖zPrev - xPrev2‖ ^ 2 / (2 * aPrev) * (β * (Ltilde - Lpop) * η)) * (1 / τ) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hτ_le (by positivity)
    have h2 : ‖zPrev - xPrev2‖ ^ 2 / (2 * aPrev) * ((β * (Ltilde - Lpop) / τ) * η) ≤
        ((‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) / aPrev) *
          (9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) +
            η ^ 2 * aPrev2 / (36 * lam * nR)) := by
      have hle1 : ‖zPrev - xPrev2‖ ^ 2 / (2 * aPrev) ≤
          (‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) / aPrev := by
        rw [div_le_div_iff₀ (by positivity) haPrev]
        nlinarith [hsplit_norm]
      exact mul_le_mul hle1 hyoung (by positivity) (by positivity)
    have h3 : ((‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) / aPrev) *
          (9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) +
            η ^ 2 * aPrev2 / (36 * lam * nR)) ≤
        (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
          η ^ 2 * aPrev2 / (36 * lam * nR)) *
        (‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3) := by
      have hfac1 : (9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) +
          η ^ 2 * aPrev2 / (36 * lam * nR)) / aPrev ≤
          (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
            η ^ 2 * aPrev2 / (36 * lam * nR)) / aPrev2 := by
        rw [add_div, add_div]
        refine add_le_add ?_ ?_
        · exact le_of_eq (by field_simp [haPrev.ne', haPrev2.ne', hτ.ne'])
        · exact div_le_div_of_nonneg_left (by positivity) haPrev2 ha21
      have hsum_le : (‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) / aPrev2 ≤
          ‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3 := by
        rw [add_div]
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) haPrev3 ha32)
      calc
        ((‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) / aPrev) *
            (9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) +
              η ^ 2 * aPrev2 / (36 * lam * nR))
          = (‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) *
              ((9 * lam * nR * β ^ 2 * (Ltilde - Lpop) ^ 2 / (aPrev2 * τ ^ 2) +
                η ^ 2 * aPrev2 / (36 * lam * nR)) / aPrev) := by ring
        _ ≤ (‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) *
              ((9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
                η ^ 2 * aPrev2 / (36 * lam * nR)) / aPrev2) :=
            mul_le_mul_of_nonneg_left hfac1 (by positivity)
        _ = (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
              η ^ 2 * aPrev2 / (36 * lam * nR)) *
              ((‖zPrev - xStar‖ ^ 2 + ‖xStar - xPrev2‖ ^ 2) / aPrev2) := by ring
        _ ≤ (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τ ^ 2) +
              η ^ 2 * aPrev2 / (36 * lam * nR)) *
              (‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
    exact h1.trans (h2.trans h3)

/-- Bound `zetaSeq β γ k ≤ 2 - β` for any `β ∈ (0, 1)` and `γ ≥ 0` bounded above by `1`. -/
theorem zetaSeq_le_two_sub_beta {β : ℝ} {γ : ℕ → ℝ} (hβ1 : β < 1)
    (hγ0 : ∀ j, 0 ≤ γ j) (hγ1 : ∀ j, γ j ≤ 1) (k : ℕ) :
    zetaSeq β γ k ≤ 2 - β := by
  rw [zetaSeq_def, div_le_iff₀ (by linarith [hγ0 (k - 1)])]
  nlinarith [hγ0 (k - 1), hγ1 k]

/-- Relaxation of the noise coefficient (eq. `(eqn:noise-initial)`):
`16 * β * η_k² / (a_{k-1} ζ_k Γ_k (1 + γ_k)) ≤ 8 * η_{k-1}² / (a_{k-1} β Γ_{k-1})`
for `k ≥ 2`, `γ ∈ [0, 1]`, `β ∈ (0, 1)`, and `0 ≤ η_k ≤ 2 (1 - β) η_{k-1}`. -/
theorem noise_coeff_relax {β ηPrev ηCurr aPrev : ℝ} {γ : ℕ → ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hγ0 : ∀ j, 0 ≤ γ j) (hγ1 : ∀ j, γ j ≤ 1)
    (haPrev : 0 < aPrev) (hηCurr_nn : 0 ≤ ηCurr) (hη_step : ηCurr ≤ 2 * (1 - β) * ηPrev) :
    16 * β * ηCurr ^ 2 / (aPrev * zetaSeq β γ k * gammaProd (fun _ ↦ β) γ k * (1 + γ k)) ≤
      8 * ηPrev ^ 2 / (aPrev * β * gammaProd (fun _ ↦ β) γ (k - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hG1 : 0 < gammaProd (fun _ ↦ β) γ (m + 1) :=
    gammaProd_pos (fun _ ↦ hβ1) hγ0 (m + 1)
  have h1γ1 : 0 < 1 + γ (m + 1) := by linarith [hγ0 (m + 1)]
  have h1γ2 : 0 < 1 + γ (m + 2) := by linarith [hγ0 (m + 2)]
  have hγ2β_nn : 0 ≤ γ (m + 2) * (1 - β) := mul_nonneg (hγ0 (m + 2)) (by linarith)
  have h1γ2β : 0 < 1 + γ (m + 2) * (1 - β) := by linarith
  have hden_eq : zetaSeq β γ (m + 2) * gammaProd (fun _ ↦ β) γ (m + 2) * (1 + γ (m + 2)) =
      gammaProd (fun _ ↦ β) γ (m + 1) * (1 + γ (m + 2) * (1 - β)) ^ 2 / (1 + γ (m + 1)) := by
    rw [zetaSeq_def, gammaProd_succ_succ]
    simp only [show m + 2 - 1 = m + 1 from rfl]
    field_simp [h1γ1.ne', h1γ2.ne']
    ring
  have hη_sq : ηCurr ^ 2 ≤ 4 * (1 - β) ^ 2 * ηPrev ^ 2 := by
    have h1 := pow_le_pow_left₀ hηCurr_nn hη_step 2
    nlinarith
  have hbb : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
  have hbb2 : 4 * (1 + γ (m + 1)) * β ^ 2 * (1 - β) ^ 2 ≤ 1 / 2 := by
    have h1 : β ^ 2 * (1 - β) ^ 2 ≤ 1 / 16 := by
      have : (β * (1 - β)) ^ 2 ≤ (1 / 4) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hβ0.le (by linarith)) hbb 2
      nlinarith
    have h2 : 1 + γ (m + 1) ≤ 2 := by linarith [hγ1 (m + 1)]
    nlinarith
  have hden_ge : 1 ≤ (1 + γ (m + 2) * (1 - β)) ^ 2 := by nlinarith
  rw [show m + 2 - 1 = m + 1 from rfl]
  have hlhs_eq : 16 * β * ηCurr ^ 2 /
      (aPrev * zetaSeq β γ (m + 2) * gammaProd (fun _ ↦ β) γ (m + 2) * (1 + γ (m + 2))) =
      16 * β * (1 + γ (m + 1)) * ηCurr ^ 2 /
        (aPrev * gammaProd (fun _ ↦ β) γ (m + 1) * (1 + γ (m + 2) * (1 - β)) ^ 2) := by
    rw [mul_assoc aPrev, mul_assoc aPrev, hden_eq]
    field_simp [haPrev.ne', hG1.ne', h1γ1.ne', h1γ2β.ne']
  rw [hlhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hstep_num :
      16 * β * (1 + γ (m + 1)) * ηCurr ^ 2 * (aPrev * β * gammaProd (fun _ ↦ β) γ (m + 1)) ≤
      8 * ηPrev ^ 2 * (aPrev * gammaProd (fun _ ↦ β) γ (m + 1)) := by
    have h1 : 16 * β ^ 2 * (1 + γ (m + 1)) * ηCurr ^ 2 ≤
        16 * β ^ 2 * (1 + γ (m + 1)) * (4 * (1 - β) ^ 2 * ηPrev ^ 2) :=
      mul_le_mul_of_nonneg_left hη_sq (by positivity)
    have h2 : 16 * β ^ 2 * (1 + γ (m + 1)) * (4 * (1 - β) ^ 2 * ηPrev ^ 2) =
        16 * (4 * (1 + γ (m + 1)) * β ^ 2 * (1 - β) ^ 2) * ηPrev ^ 2 := by ring
    have h3 : 16 * (4 * (1 + γ (m + 1)) * β ^ 2 * (1 - β) ^ 2) * ηPrev ^ 2 ≤
        8 * ηPrev ^ 2 := by nlinarith [sq_nonneg ηPrev]
    have h4 : 16 * β ^ 2 * (1 + γ (m + 1)) * ηCurr ^ 2 ≤ 8 * ηPrev ^ 2 :=
      h1.trans (h2.trans_le h3)
    have h5 := mul_le_mul_of_nonneg_right h4
      (by positivity : 0 ≤ aPrev * gammaProd (fun _ ↦ β) γ (m + 1))
    linarith
  have hden_mul : 8 * ηPrev ^ 2 * (aPrev * gammaProd (fun _ ↦ β) γ (m + 1)) ≤
      8 * ηPrev ^ 2 *
        (aPrev * gammaProd (fun _ ↦ β) γ (m + 1) * (1 + γ (m + 2) * (1 - β)) ^ 2) := by
    have hnn : 0 ≤ 8 * ηPrev ^ 2 * (aPrev * gammaProd (fun _ ↦ β) γ (m + 1)) := by positivity
    nlinarith
  exact hstep_num.trans hden_mul

/-- Single-step weighted inequality for `prop_main_trajectory_unrelaxed` (factored out for
modularity and fast elaboration). -/
private theorem prop_main_trajectory_step [CompleteSpace E] {X : Set E} {f h : E → ℝ}
    {gradF : E → E}
    (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h)
    {xPrev2 xPrev yPrev2 yPrev yCurr zPrev zCurr y₀ : E}
    {gPrev gCurr gBarPrev gBarCurr xStar : E}
    {tRem Ltilde Lpop ηPrev ηCurr τPrev aCurr aPrev aPrev2 aPrev3 β lam nR : ℝ}
    {γ : ℕ → ℝ} {k : ℕ} (hk2 : 2 ≤ k)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam) (hn : 0 < nR)
    (hγ : ∀ j, 0 ≤ γ j)
    (hτ1 : 0 < τPrev) (hη_prev : 0 < ηPrev) (hη_curr : 0 < ηCurr)
    (haPrev3 : 0 < aPrev3) (ha32 : aPrev3 ≤ aPrev2) (ha21 : aPrev2 ≤ aPrev) (ha10 : aPrev ≤ aCurr)
    (hxPrev2_mem : xPrev2 ∈ X) (hxPrev_mem : xPrev ∈ X) (hzPrev_mem : zPrev ∈ X)
    (hxStar_mem : xStar ∈ X)
    (hΨ_nn : 0 ≤ compositeObj f h xPrev - compositeObj f h xStar)
    (hgradPrev : HasGradientAt f (gradF xPrev) xPrev)
    (hxPrev : xPrev = (τPrev / (1 + τPrev)) • xPrev2 + (1 / (1 + τPrev)) • zPrev)
    (hyPrev : yPrev = (1 - (if k = 2 then 0 else β)) • yPrev2 + (if k = 2 then 0 else β) • zPrev)
    (hyCurr : yCurr = (1 - β) • yPrev + β • zCurr)
    (hoptCurr : h zCurr - h xStar ≤
      ⟪gCurr + ηCurr⁻¹ • (zCurr - yPrev) + (γ k / ηCurr) • (zCurr - y₀), xStar - zCurr⟫)
    (hoptPrev : h zPrev - h zCurr ≤
      ⟪gPrev + ηPrev⁻¹ • (zPrev - yPrev2) + (γ (k - 1) / ηPrev) • (zPrev - y₀), zCurr - zPrev⟫)
    (ht_nn : 0 ≤ tRem) (ht_zero : tRem = 0 → gBarCurr - gBarPrev = 0)
    (hLtilde : Ltilde * ‖xPrev - xPrev2‖ ^ 2 = 2 * tRem)
    (hLpop : Lpop * ‖xPrev - xPrev2‖ ^ 2 =
      2 * (f xPrev2 - f xPrev - ⟪gradF xPrev, xPrev2 - xPrev⟫))
    (hstep1 : ηCurr ≤ 2 * (1 - (if k = 2 then 0 else β)) * (1 - β) * ηPrev)
    (hstep2 : ηCurr * empLocalSmooth (gBarCurr - gBarPrev) tRem ≤ zetaSeq β γ k * τPrev / 8)
    (hstep3 : ηCurr * γ (k - 1) ≤ 2 * γ k * ηPrev) :
    let ΓCurr := gammaProd (fun _ ↦ β) γ k
    let ΓPrev := gammaProd (fun _ ↦ β) γ (k - 1)
    let Ψ := compositeObj f h
    let Δ := gradNoiseSq (gCurr - gradF xPrev) (gPrev - gradF xPrev2)
      (gBarCurr - gradF xPrev) (gBarPrev - gradF xPrev2)
    β * ηCurr * (τPrev + 1) * (Ψ xPrev - Ψ xStar) / (aCurr * ΓCurr * (1 + γ k)) -
      β * ηCurr * τPrev * (Ψ xPrev2 - Ψ xStar) / (aPrev * ΓCurr * (1 + γ k)) +
      (‖yCurr - xStar‖ ^ 2 / (2 * aPrev * ΓCurr) -
        ‖yPrev - xStar‖ ^ 2 / (2 * aPrev2 * ΓPrev)) +
      (if k = 2 then 0 else β ^ 2 * (2 - β) * ‖zCurr - yPrev‖ ^ 2 /
        (4 * aPrev * ΓCurr * (1 + γ k))) +
      (β * (1 - β) ^ 2 / (4 * aCurr * ΓCurr * (1 + γ k)) * ‖zCurr - yPrev‖ ^ 2 -
        if k = 2 then β / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ‖zPrev - yPrev2‖ ^ 2
        else β * (1 - β) ^ 2 / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ‖zPrev - yPrev2‖ ^ 2) ≤
      β * γ k * ‖y₀ - xStar‖ ^ 2 / (2 * aPrev * ΓCurr * (1 + γ k)) +
      β * ηCurr * ⟪gCurr - gradF xPrev, xStar - zPrev⟫ / (aPrev * ΓCurr * (1 + γ k)) +
      16 * β * ηCurr ^ 2 * Δ / (aPrev * zetaSeq β γ k * ΓCurr * (1 + γ k)) +
      (1 / (ΓCurr * (1 + γ k))) *
        (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τPrev ^ 2) +
          ηCurr ^ 2 * aPrev2 / (36 * lam * nR)) *
        (‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3) := by
  intro ΓCurr ΓPrev Ψ Δ
  have haPrev2 : 0 < aPrev2 := lt_of_lt_of_le haPrev3 ha32
  have haPrev : 0 < aPrev := lt_of_lt_of_le haPrev2 ha21
  have haCurr : 0 < aCurr := lt_of_lt_of_le haPrev ha10
  have hGk : 0 < ΓCurr := gammaProd_pos (fun _ ↦ hβ1) hγ k
  have hGprev : 0 < ΓPrev := gammaProd_pos (fun _ ↦ hβ1) hγ (k - 1)
  have h1γk : 0 < 1 + γ k := by linarith [hγ k]
  have hζ : 0 < zetaSeq β γ k := zetaSeq_pos hβ1 hγ k
  let βPrev : ℝ := if k = 2 then 0 else β
  have hβPrev1 : βPrev < 1 := by dsimp only [βPrev]; split_ifs <;> linarith
  have hrec := one_step_recursion hf_conv hh_conv hβPrev1 hβ0
    (hγ (k - 1)) (hγ k) hη_prev hη_curr hτ1.le hζ
    hxPrev2_mem hxPrev_mem hzPrev_mem hxStar_mem hgradPrev
    hxPrev hyPrev hyCurr hoptCurr hoptPrev
    ht_nn ht_zero hLtilde hLpop hstep1 hstep2 hstep3
  set w : ℝ := β / (aPrev * ΓCurr * (1 + γ k))
  have hw : 0 < w := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hrec hw.le
  -- Product identities for `ΓCurr`
  have hG_rec : ΓCurr = ΓPrev * (1 - β * γ k / (1 + γ k)) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
    exact gammaProd_succ_succ (fun _ ↦ β) γ m
  have hcoef_yPrev : w * ((1 + γ k * (1 - β)) / (2 * β)) = 1 / (2 * aPrev * ΓPrev) := by
    dsimp only [w]
    rw [hG_rec]
    have hfac : 1 - β * γ k / (1 + γ k) = (1 + γ k * (1 - β)) / (1 + γ k) := by
      field_simp [h1γk.ne']; ring
    rw [hfac]
    have h1γβ : 1 + γ k * (1 - β) ≠ 0 := by
      have : 0 ≤ γ k * (1 - β) := mul_nonneg (hγ k) (by linarith)
      linarith
    field_simp [haPrev.ne', hGprev.ne', h1γk.ne', hβ0.ne', h1γβ]
  have hcoef_yCurr : w * ((1 + γ k) / (2 * β)) = 1 / (2 * aPrev * ΓCurr) := by
    dsimp only [w]
    field_simp [haPrev.ne', hGk.ne', h1γk.ne', hβ0.ne']
  have hmono_yPrev : ‖yPrev - xStar‖ ^ 2 / (2 * aPrev * ΓPrev) ≤
      ‖yPrev - xStar‖ ^ 2 / (2 * aPrev2 * ΓPrev) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha21 (by norm_num)) hGprev.le)
  have hmono_Ψ : β * ηCurr * (τPrev + 1) * (Ψ xPrev - Ψ xStar) / (aCurr * ΓCurr * (1 + γ k)) ≤
      w * (ηCurr * ((τPrev + 1) * (Ψ xPrev - Ψ xStar))) := by
    have heq : w * (ηCurr * ((τPrev + 1) * (Ψ xPrev - Ψ xStar))) =
        β * ηCurr * (τPrev + 1) * (Ψ xPrev - Ψ xStar) / (aPrev * ΓCurr * (1 + γ k)) := by
      dsimp only [w]; ring
    rw [heq]
    refine div_le_div_of_nonneg_left (mul_nonneg (by positivity) hΨ_nn) (by positivity) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha10 hGk.le) h1γk.le
  -- Bound the `‖zCurr - yPrev‖²` and `‖zPrev - yPrev2‖²` terms
  have hζ_id : zetaSeq β γ k / (ΓCurr * (1 + γ k)) = 1 / (ΓPrev * (1 + γ (k - 1))) := by
    have h1 := zetaSeq_div_gammaProd_mul hβ1 hγ (k := k - 1) (by omega)
    rwa [show k - 1 + 1 = k by omega] at h1
  have hcoeff_z_nonneg : 0 ≤ 1 - zetaSeq β γ k + 2 * γ k * (1 - β) := by
    rw [zetaSeq_def]
    have hd : 0 < 1 + γ (k - 1) := by linarith [hγ (k - 1)]
    have heq : 1 - (1 + γ k * (1 - β)) / (1 + γ (k - 1)) + 2 * γ k * (1 - β) =
        (γ (k - 1) + γ k * (1 - β) * (1 + 2 * γ (k - 1))) / (1 + γ (k - 1)) := by
      field_simp [hd.ne']; ring
    rw [heq]
    exact div_nonneg (add_nonneg (hγ (k - 1))
      (mul_nonneg (mul_nonneg (hγ k) (by linarith)) (by linarith [hγ (k - 1)]))) hd.le
  have hcoef_zCurr_le :
      (if k = 2 then 0 else β ^ 2 * (2 - β) * ‖zCurr - yPrev‖ ^ 2 /
        (4 * aPrev * ΓCurr * (1 + γ k))) +
      β * (1 - β) ^ 2 / (4 * aCurr * ΓCurr * (1 + γ k)) * ‖zCurr - yPrev‖ ^ 2 ≤
      w * ((1 / 2 - zetaSeq β γ k / 4 + γ k * (1 - β) / 2) * ‖zCurr - yPrev‖ ^ 2) := by
    have h1 : 1 / 2 - zetaSeq β γ k / 4 + γ k * (1 - β) / 2 =
        1 / 4 + (1 - zetaSeq β γ k + 2 * γ k * (1 - β)) / 4 := by ring
    have h2 : (1 / 4 : ℝ) = (1 - β) ^ 2 / 4 + β * (2 - β) / 4 := by ring
    have hΦ_le : β * (1 - β) ^ 2 / (4 * aCurr * ΓCurr * (1 + γ k)) * ‖zCurr - yPrev‖ ^ 2 ≤
        w * ((1 - β) ^ 2 / 4 * ‖zCurr - yPrev‖ ^ 2) := by
      have heq1 : β * (1 - β) ^ 2 / (4 * aCurr * ΓCurr * (1 + γ k)) * ‖zCurr - yPrev‖ ^ 2 =
          β * (1 - β) ^ 2 * ‖zCurr - yPrev‖ ^ 2 / (4 * aCurr * ΓCurr * (1 + γ k)) := by ring
      have heq2 : w * ((1 - β) ^ 2 / 4 * ‖zCurr - yPrev‖ ^ 2) =
          β * (1 - β) ^ 2 * ‖zCurr - yPrev‖ ^ 2 / (4 * aPrev * ΓCurr * (1 + γ k)) := by
        dsimp only [w]; field_simp [haPrev.ne', hGk.ne', h1γk.ne']
      rw [heq1, heq2]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha10 (by norm_num)) hGk.le) h1γk.le
    have hrem_nn : 0 ≤ w * ((1 - zetaSeq β γ k + 2 * γ k * (1 - β)) / 4 *
        ‖zCurr - yPrev‖ ^ 2) := by positivity
    have hextra : (if k = 2 then 0 else β ^ 2 * (2 - β) * ‖zCurr - yPrev‖ ^ 2 /
        (4 * aPrev * ΓCurr * (1 + γ k))) ≤
        w * (β * (2 - β) / 4 * ‖zCurr - yPrev‖ ^ 2) := by
      split_ifs
      · exact mul_nonneg hw.le (mul_nonneg (div_nonneg (mul_nonneg hβ0.le (by linarith))
          (by norm_num)) (sq_nonneg _))
      · dsimp only [w]
        exact le_of_eq (by field_simp [haPrev.ne', hGk.ne', h1γk.ne'])
    calc
      (if k = 2 then 0 else β ^ 2 * (2 - β) * ‖zCurr - yPrev‖ ^ 2 /
          (4 * aPrev * ΓCurr * (1 + γ k))) +
        β * (1 - β) ^ 2 / (4 * aCurr * ΓCurr * (1 + γ k)) * ‖zCurr - yPrev‖ ^ 2
        ≤ w * (β * (2 - β) / 4 * ‖zCurr - yPrev‖ ^ 2) +
            w * ((1 - β) ^ 2 / 4 * ‖zCurr - yPrev‖ ^ 2) := add_le_add hextra hΦ_le
      _ ≤ w * (β * (2 - β) / 4 * ‖zCurr - yPrev‖ ^ 2) +
            w * ((1 - β) ^ 2 / 4 * ‖zCurr - yPrev‖ ^ 2) +
            w * ((1 - zetaSeq β γ k + 2 * γ k * (1 - β)) / 4 * ‖zCurr - yPrev‖ ^ 2) :=
          le_add_of_nonneg_right hrem_nn
      _ = w * ((1 / 2 - zetaSeq β γ k / 4 + γ k * (1 - β) / 2) * ‖zCurr - yPrev‖ ^ 2) := by
          rw [h1, h2]; ring
  have h1γprev : 0 < 1 + γ (k - 1) := by linarith [hγ (k - 1)]
  have hcoef_zPrev_eq :
      w * (zetaSeq β γ k * (1 - βPrev) ^ 2 / 4 * ‖zPrev - yPrev2‖ ^ 2) =
      if k = 2 then β / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ‖zPrev - yPrev2‖ ^ 2
      else β * (1 - β) ^ 2 / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ‖zPrev - yPrev2‖ ^ 2 := by
    have hζ_mul : w * (zetaSeq β γ k / 4) = β / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) := by
      dsimp only [w]
      calc
        β / (aPrev * ΓCurr * (1 + γ k)) * (zetaSeq β γ k / 4)
          = (β / (4 * aPrev)) * (zetaSeq β γ k / (ΓCurr * (1 + γ k))) := by
              field_simp [haPrev.ne', hGk.ne', h1γk.ne']
        _ = (β / (4 * aPrev)) * (1 / (ΓPrev * (1 + γ (k - 1)))) := by rw [hζ_id]
        _ = β / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) := by
              field_simp [haPrev.ne', hGprev.ne', h1γprev.ne']
    dsimp only [βPrev]
    split_ifs
    · calc
        w * (zetaSeq β γ k * (1 - 0) ^ 2 / 4 * ‖zPrev - yPrev2‖ ^ 2)
          = (w * (zetaSeq β γ k / 4)) * ‖zPrev - yPrev2‖ ^ 2 := by ring
        _ = β / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ‖zPrev - yPrev2‖ ^ 2 := by rw [hζ_mul]
    · calc
        w * (zetaSeq β γ k * (1 - β) ^ 2 / 4 * ‖zPrev - yPrev2‖ ^ 2)
          = (w * (zetaSeq β γ k / 4)) * ((1 - β) ^ 2 * ‖zPrev - yPrev2‖ ^ 2) := by ring
        _ = β / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ((1 - β) ^ 2 * ‖zPrev - yPrev2‖ ^ 2) := by
            rw [hζ_mul]
        _ = β * (1 - β) ^ 2 / (4 * aPrev * ΓPrev * (1 + γ (k - 1))) * ‖zPrev - yPrev2‖ ^ 2 := by
            ring
  -- Smoothness fluctuation bound via `smoothness_fluctuation_young`
  have hfluct := smoothness_fluctuation_young (xStar := xStar) (Ltilde := Ltilde) (Lpop := Lpop)
    hβ0.le hη_curr.le hτ1 hlam hn haPrev haPrev2 haPrev3 ha32 ha21 hxPrev
  have hfluct_scaled : w * ((1 / 2) * ηCurr * τPrev * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2) ≤
      (1 / (ΓCurr * (1 + γ k))) *
        (9 * nR * β ^ 2 * lam * (Ltilde - Lpop) ^ 2 / (aPrev * τPrev ^ 2) +
          ηCurr ^ 2 * aPrev2 / (36 * lam * nR)) *
        (‖zPrev - xStar‖ ^ 2 / aPrev2 + ‖xStar - xPrev2‖ ^ 2 / aPrev3) := by
    have heq : w * ((1 / 2) * ηCurr * τPrev * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2) =
        (1 / (ΓCurr * (1 + γ k))) *
          ((1 / 2) * β * ηCurr * τPrev * (Ltilde - Lpop) / aPrev * ‖xPrev - xPrev2‖ ^ 2) := by
      dsimp only [w]; field_simp [haPrev.ne', hGk.ne', h1γk.ne']
    rw [heq, mul_assoc (1 / (ΓCurr * (1 + γ k)))]
    exact mul_le_mul_of_nonneg_left hfluct (by positivity)
  -- Linearize `hscaled` and assemble
  have hinner_flip : -(w * (ηCurr * ⟪gCurr - gradF xPrev, zPrev - xStar⟫)) =
      β * ηCurr * ⟪gCurr - gradF xPrev, xStar - zPrev⟫ / (aPrev * ΓCurr * (1 + γ k)) := by
    rw [show zPrev - xStar = -(xStar - zPrev) by abel, inner_neg_right]
    dsimp only [w]; ring
  have hnoise_eq : w * (16 * ηCurr ^ 2 / zetaSeq β γ k * Δ) =
      16 * β * ηCurr ^ 2 * Δ / (aPrev * zetaSeq β γ k * ΓCurr * (1 + γ k)) := by
    dsimp only [w]; field_simp [haPrev.ne', hζ.ne', hGk.ne', h1γk.ne']
  have hanchor_eq : w * (γ k / 2 * ‖y₀ - xStar‖ ^ 2) =
      β * γ k * ‖y₀ - xStar‖ ^ 2 / (2 * aPrev * ΓCurr * (1 + γ k)) := by
    dsimp only [w]; field_simp [haPrev.ne', hGk.ne', h1γk.ne']
  have hΨ_prev_eq : w * (ηCurr * (τPrev * (Ψ xPrev2 - Ψ xStar))) =
      β * ηCurr * τPrev * (Ψ xPrev2 - Ψ xStar) / (aPrev * ΓCurr * (1 + γ k)) := by
    dsimp only [w]; ring
  have hyPrev_eq' : w * ((1 + γ k * (1 - β)) / (2 * β) * ‖yPrev - xStar‖ ^ 2) =
      ‖yPrev - xStar‖ ^ 2 / (2 * aPrev * ΓPrev) := by
    rw [← mul_assoc, hcoef_yPrev]; ring
  have hyCurr_eq' : w * ((1 + γ k) / (2 * β) * ‖yCurr - xStar‖ ^ 2) =
      ‖yCurr - xStar‖ ^ 2 / (2 * aPrev * ΓCurr) := by
    rw [← mul_assoc, hcoef_yCurr]; ring
  have hscaled_exp :
      w * (ηCurr * ((τPrev + 1) * (Ψ xPrev - Ψ xStar))) -
        w * (ηCurr * (τPrev * (Ψ xPrev2 - Ψ xStar))) ≤
      w * ((1 + γ k * (1 - β)) / (2 * β) * ‖yPrev - xStar‖ ^ 2) -
        w * ((1 + γ k) / (2 * β) * ‖yCurr - xStar‖ ^ 2) +
        w * (γ k / 2 * ‖y₀ - xStar‖ ^ 2) -
        w * (ηCurr * ⟪gCurr - gradF xPrev, zPrev - xStar⟫) +
        w * (zetaSeq β γ k * (1 - βPrev) ^ 2 / 4 * ‖zPrev - yPrev2‖ ^ 2) -
        w * ((1 / 2 - zetaSeq β γ k / 4 + γ k * (1 - β) / 2) * ‖zCurr - yPrev‖ ^ 2) +
        w * (16 * ηCurr ^ 2 / zetaSeq β γ k * Δ) +
        w * ((1 / 2) * ηCurr * τPrev * (Ltilde - Lpop) * ‖xPrev - xPrev2‖ ^ 2) := by
    linarith [hscaled]
  rw [hyPrev_eq', hyCurr_eq', hanchor_eq, hnoise_eq, hΨ_prev_eq, hcoef_zPrev_eq] at hscaled_exp
  linarith [hscaled_exp, hinner_flip, hmono_yPrev, hmono_Ψ, hcoef_zCurr_le, hfluct_scaled]

/-- **Trajectory-wise convergence guarantee (unrelaxed sharp form of Proposition 1)**:
retains both the unrelaxed noise sum `16 β η_k² Δ_k / (a_{k-1} ζ_k Γ_k (1 + γ_k))` and the
strong `β² (2 - β)` coefficient on `‖z_k - y_{k-1}‖²` (needed for the exact constants of Theorem 1
and Corollary 1 and the repaired bounds of Theorems 2–4). -/
theorem prop_main_trajectory_unrelaxed [CompleteSpace E] {X : Set E} {f h : E → ℝ} {gradF : E → E}
    (hX_conv : Convex ℝ X) (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h)
    (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
    {x y z g gBarPrev gBarCurr : ℕ → E}
    {tRem Ltilde Lpop η τ γ a : ℕ → ℝ} {n : ℕ → ℕ}
    {β lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hγ : ∀ j, 0 ≤ γ j)
    (hτ : ∀ k ∈ Finset.Icc 1 N, 0 < τ k)
    (hη_pos : ∀ k ∈ Finset.Icc 1 (N + 1), 0 < η k)
    (ha_pos : 0 < a 0) (ha_mono : Monotone a)
    (hn_pos : ∀ k ∈ Finset.Icc 1 N, 1 ≤ n k)
    (hx0 : x 0 ∈ X) (hy0 : y 0 = x 0) (hy1 : y 1 = y 0)
    (hz_mem : ∀ k ∈ Finset.Icc 1 (N + 1), z k ∈ X)
    (hx_rec : ∀ k ∈ Finset.Icc 1 N,
      x k = (τ k / (1 + τ k)) • x (k - 1) + (1 / (1 + τ k)) • z k)
    (hy_rec : ∀ k ∈ Finset.Icc 2 (N + 1),
      y k = (1 - β) • y (k - 1) + β • z k)
    (hz_opt : ∀ k ∈ Finset.Icc 1 (N + 1), ∀ w ∈ X,
      h (z k) - h w ≤
        ⟪g k + (η k)⁻¹ • (z k - y (k - 1)) + (γ k / η k) • (z k - y 0), w - z k⟫)
    (ht_nn : ∀ k ∈ Finset.Icc 1 N, 0 ≤ tRem k)
    (ht_zero : ∀ k ∈ Finset.Icc 1 N, tRem k = 0 → gBarCurr k - gBarPrev k = 0)
    (hLtilde : ∀ k ∈ Finset.Icc 1 N, Ltilde k * ‖x k - x (k - 1)‖ ^ 2 = 2 * tRem k)
    (hLpop : ∀ k ∈ Finset.Icc 1 N,
      Lpop k * ‖x k - x (k - 1)‖ ^ 2 =
        2 * (f (x (k - 1)) - f (x k) - ⟪gradF (x k), x (k - 1) - x k⟫))
    (hη_smooth : ∀ k ∈ Finset.Icc 2 (N + 1),
      η k * empLocalSmooth (gBarCurr (k - 1) - gBarPrev (k - 1)) (tRem (k - 1)) ≤
        zetaSeq β γ k * τ (k - 1) / 8)
    (hη_tel : ∀ k ∈ Finset.Icc 2 N,
      η (k + 1) * τ k / (gammaProd (fun _ ↦ β) γ (k + 1) * (1 + γ (k + 1))) ≤
        η k * (τ (k - 1) + 1) / (gammaProd (fun _ ↦ β) γ k * (1 + γ k)))
    (hη_2 : η 2 ≤ 2 * (1 - β) * η 1)
    (hη_growth : ∀ k ∈ Finset.Icc 3 (N + 1), η k ≤ 2 * (1 - β) ^ 2 * η (k - 1))
    (hη_γ : ∀ k ∈ Finset.Icc 2 (N + 1), η k * γ (k - 1) ≤ 2 * γ k * η (k - 1))
    {xStar s₀ : E} (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) (x 0)) :
    let Γ := gammaProd (fun _ ↦ β) γ
    let Ψ := compositeObj f h
    let Δ := fun k ↦ gradNoiseSq (g k - gradF (x (k - 1))) (g (k - 1) - gradF (x (k - 2)))
      (gBarCurr (k - 1) - gradF (x (k - 1))) (gBarPrev (k - 1) - gradF (x (k - 2)))
    η (N + 1) * β * (τ N + 1) * (Ψ (x N) - Ψ xStar) / (a (N + 1) * (1 + γ (N + 1)) * Γ (N + 1)) +
      ‖y (N + 1) - xStar‖ ^ 2 / (2 * a N * Γ (N + 1)) +
      ∑ k ∈ Finset.Icc 3 (N + 1),
        β ^ 2 * (2 - β) * ‖z k - y (k - 1)‖ ^ 2 / (4 * a (k - 1) * Γ k * (1 + γ k)) ≤
      β * η 2 * τ 1 * (Ψ (x 0) - Ψ xStar) / (a 0 * (1 + γ 2) * Γ 2) +
      ‖xStar - y 0‖ ^ 2 / 2 *
        (2 / a 0 + ∑ k ∈ Finset.Icc 2 (N + 1), β * γ k / (a (k - 1) * Γ k * (1 + γ k))) +
      η 1 ^ 2 * ‖g 1 + s₀‖ ^ 2 / (a 0 * (1 + γ 1) ^ 3) +
      η 1 * (⟪g 1, xStar - x 0⟫ + h xStar - h (x 0)) / (a 0 * (1 + γ 1) ^ 2) +
      ∑ k ∈ Finset.Icc 2 (N + 1),
        β * η k * ⟪g k - gradF (x (k - 1)), xStar - z (k - 1)⟫ / (a (k - 1) * Γ k * (1 + γ k)) +
      ∑ k ∈ Finset.Icc 2 (N + 1),
        16 * β * η k ^ 2 * Δ k / (a (k - 1) * zetaSeq β γ k * Γ k * (1 + γ k)) +
      ∑ k ∈ Finset.Icc 2 (N + 1),
        (1 / (Γ k * (1 + γ k))) *
          (9 * (n (k - 1) : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) - Lpop (k - 1)) ^ 2 /
              (a (k - 1) * τ (k - 1) ^ 2) +
            η k ^ 2 * a (k - 2) / (36 * lam * (n (k - 1) : ℝ))) *
          (‖z (k - 1) - xStar‖ ^ 2 / a (k - 2) + ‖xStar - x (k - 2)‖ ^ 2 / a (k - 3)) := by
  intro Γ Ψ Δ
  -- Prove `x k ∈ X` for all `k ≤ N` by induction
  have hx_mem : ∀ k ≤ N, x k ∈ X := by
    intro k hk
    induction k with
    | zero => exact hx0
    | succ m ih =>
      have hm : m + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos m, hk⟩
      have hτm : 0 < τ (m + 1) := hτ (m + 1) hm
      have h1τ : 0 < 1 + τ (m + 1) := by linarith
      rw [hx_rec (m + 1) hm, Nat.add_sub_cancel]
      exact hX_conv (ih (by omega)) (hz_mem (m + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos m, by omega⟩))
        (div_nonneg hτm.le h1τ.le) (div_nonneg zero_le_one h1τ.le)
        (by field_simp [h1τ.ne']; ring)
  have hΨ_nn : ∀ k ≤ N, 0 ≤ Ψ (x k) - Ψ xStar := fun k hk ↦
    sub_nonneg.mpr (hxStar.2 (x k) (hx_mem k hk))
  have ha_pos_all : ∀ k, 0 < a k := fun k ↦ lt_of_lt_of_le ha_pos (ha_mono (Nat.zero_le k))
  let Φ : ℕ → ℝ := fun k ↦ β * (1 - β) ^ 2 / (4 * a k * Γ k * (1 + γ k)) * ‖z k - y (k - 1)‖ ^ 2
  have hstep_weighted : ∀ k ∈ Finset.Icc 2 (N + 1),
      β * η k * (τ (k - 1) + 1) * (Ψ (x (k - 1)) - Ψ xStar) / (a k * Γ k * (1 + γ k)) -
      β * η k * τ (k - 1) * (Ψ (x (k - 2)) - Ψ xStar) / (a (k - 1) * Γ k * (1 + γ k)) +
      (‖y k - xStar‖ ^ 2 / (2 * a (k - 1) * Γ k) -
        ‖y (k - 1) - xStar‖ ^ 2 / (2 * a (k - 2) * Γ (k - 1))) +
      (if k = 2 then 0 else β ^ 2 * (2 - β) * ‖z k - y (k - 1)‖ ^ 2 /
        (4 * a (k - 1) * Γ k * (1 + γ k))) +
      (Φ k - if k = 2 then β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 else Φ (k - 1)) ≤
      β * γ k * ‖y 0 - xStar‖ ^ 2 / (2 * a (k - 1) * Γ k * (1 + γ k)) +
      β * η k * ⟪g k - gradF (x (k - 1)), xStar - z (k - 1)⟫ / (a (k - 1) * Γ k * (1 + γ k)) +
      16 * β * η k ^ 2 * Δ k / (a (k - 1) * zetaSeq β γ k * Γ k * (1 + γ k)) +
      (1 / (Γ k * (1 + γ k))) *
        (9 * (n (k - 1) : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) - Lpop (k - 1)) ^ 2 /
            (a (k - 1) * τ (k - 1) ^ 2) +
          η k ^ 2 * a (k - 2) / (36 * lam * (n (k - 1) : ℝ))) *
        (‖z (k - 1) - xStar‖ ^ 2 / a (k - 2) + ‖xStar - x (k - 2)‖ ^ 2 / a (k - 3)) := by
    intro k hk
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N + 1 := (Finset.mem_Icc.mp hk).2
    have hk1_mem : k - 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hyPrev_eq : y (k - 1) =
        (1 - (if k = 2 then 0 else β)) • y (k - 2) + (if k = 2 then 0 else β) • z (k - 1) := by
      split_ifs with h2
      · subst h2; simp [hy1]
      · have hk3 : k - 1 ∈ Finset.Icc 2 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        simpa [show k - 1 - 1 = k - 2 by omega] using hy_rec (k - 1) hk3
    have hstep1 : η k ≤ 2 * (1 - (if k = 2 then 0 else β)) * (1 - β) * η (k - 1) := by
      split_ifs with h2
      · subst h2; simpa using hη_2
      · have hk3 : k ∈ Finset.Icc 3 (N + 1) := Finset.mem_Icc.mpr ⟨by omega, hkN⟩
        have := hη_growth k hk3
        nlinarith
    have hoptCurr := hz_opt k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩) xStar hxStar.1
    have hoptPrev := hz_opt (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (z k)
      (hz_mem k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩))
    rw [show k - 1 - 1 = k - 2 by omega] at hoptPrev
    have hxPrev_eq := hx_rec (k - 1) hk1_mem
    have hLtilde_eq := hLtilde (k - 1) hk1_mem
    have hLpop_eq := hLpop (k - 1) hk1_mem
    rw [show k - 1 - 1 = k - 2 by omega] at hxPrev_eq hLtilde_eq hLpop_eq
    have hst := prop_main_trajectory_step hf_conv hh_conv hk2 hβ0 hβ1 hlam
      (Nat.cast_pos.mpr (hn_pos (k - 1) hk1_mem)) hγ
      (hτ (k - 1) hk1_mem)
      (hη_pos (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (hη_pos k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩))
      (ha_pos_all (k - 3)) (ha_mono (by omega : k - 3 ≤ k - 2))
      (ha_mono (by omega : k - 2 ≤ k - 1)) (ha_mono (by omega : k - 1 ≤ k))
      (hx_mem (k - 2) (by omega)) (hx_mem (k - 1) (by omega))
      (hz_mem (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hxStar.1
      (hΨ_nn (k - 1) (by omega))
      (hgradF (x (k - 1)) (hx_mem (k - 1) (by omega)))
      hxPrev_eq hyPrev_eq (hy_rec k hk) hoptCurr hoptPrev
      (ht_nn (k - 1) hk1_mem) (ht_zero (k - 1) hk1_mem)
      hLtilde_eq hLpop_eq hstep1 (hη_smooth k hk) (hη_γ k hk)
    have hif_eq :
        (if k = 2 then
          β / (4 * a (k - 1) * Γ (k - 1) * (1 + γ (k - 1))) * ‖z (k - 1) - y (k - 2)‖ ^ 2
         else
          β * (1 - β) ^ 2 / (4 * a (k - 1) * Γ (k - 1) * (1 + γ (k - 1))) *
            ‖z (k - 1) - y (k - 2)‖ ^ 2) =
        (if k = 2 then β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 else Φ (k - 1)) := by
      split_ifs with h2
      · subst h2; rfl
      · dsimp only [Φ]; rw [show k - 1 - 1 = k - 2 by omega]
    dsimp only at hst
    rwa [hif_eq] at hst
  -- Sum `hstep_weighted` over `k ∈ Icc 2 (N + 1)`
  have hsum := Finset.sum_le_sum hstep_weighted
  -- Telescope 1: objective values `Ψ(x_k) - Ψ(xStar)`
  have htel_Ψ :
      β * η (N + 1) * (τ N + 1) * (Ψ (x N) - Ψ xStar) / (a (N + 1) * Γ (N + 1) * (1 + γ (N + 1))) -
      β * η 2 * τ 1 * (Ψ (x 0) - Ψ xStar) / (a 1 * Γ 2 * (1 + γ 2)) ≤
      ∑ k ∈ Finset.Icc 2 (N + 1),
        (β * η k * (τ (k - 1) + 1) * (Ψ (x (k - 1)) - Ψ xStar) / (a k * Γ k * (1 + γ k)) -
          β * η k * τ (k - 1) * (Ψ (x (k - 2)) - Ψ xStar) / (a (k - 1) * Γ k * (1 + γ k))) := by
    suffices h : ∀ M : ℕ, 1 ≤ M → M ≤ N →
        β * η (M + 1) * (τ M + 1) * (Ψ (x M) - Ψ xStar) /
            (a (M + 1) * Γ (M + 1) * (1 + γ (M + 1))) -
        β * η 2 * τ 1 * (Ψ (x 0) - Ψ xStar) / (a 1 * Γ 2 * (1 + γ 2)) ≤
        ∑ k ∈ Finset.Icc 2 (M + 1),
          (β * η k * (τ (k - 1) + 1) * (Ψ (x (k - 1)) - Ψ xStar) / (a k * Γ k * (1 + γ k)) -
            β * η k * τ (k - 1) * (Ψ (x (k - 2)) - Ψ xStar) / (a (k - 1) * Γ k * (1 + γ k))) by
      exact h N hN le_rfl
    intro M hM1 hMN
    induction M with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        have h22 : Finset.Icc 2 2 = {2} := by decide
        rw [h22, Finset.sum_singleton]
      | succ q =>
        have ih' := ih (by omega) (by omega)
        rw [show q + 1 + 1 + 1 = (q + 2) + 1 from rfl,
          Finset.sum_Icc_succ_top (by omega : 2 ≤ q + 3)]
        have htel_step := hη_tel (q + 2) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        have hdiff_nn : 0 ≤
            β * η (q + 2) * (τ (q + 1) + 1) * (Ψ (x (q + 1)) - Ψ xStar) /
              (a (q + 2) * Γ (q + 2) * (1 + γ (q + 2))) -
            β * η (q + 3) * τ (q + 2) * (Ψ (x (q + 1)) - Ψ xStar) /
              (a (q + 2) * Γ (q + 3) * (1 + γ (q + 3))) := by
          have haq2 : (a (q + 2)) ≠ 0 := (ha_pos_all (q + 2)).ne'
          have hGq2 : (Γ (q + 2)) ≠ 0 := (gammaProd_pos (fun _ ↦ hβ1) hγ (q + 2)).ne'
          have hGq3 : (Γ (q + 3)) ≠ 0 := (gammaProd_pos (fun _ ↦ hβ1) hγ (q + 3)).ne'
          have h1γq2 : (1 + γ (q + 2)) ≠ 0 := (by linarith [hγ (q + 2)] : 0 < 1 + γ (q + 2)).ne'
          have h1γq3 : (1 + γ (q + 3)) ≠ 0 := (by linarith [hγ (q + 3)] : 0 < 1 + γ (q + 3)).ne'
          have heq : β * η (q + 2) * (τ (q + 1) + 1) * (Ψ (x (q + 1)) - Ψ xStar) /
                (a (q + 2) * Γ (q + 2) * (1 + γ (q + 2))) -
              β * η (q + 3) * τ (q + 2) * (Ψ (x (q + 1)) - Ψ xStar) /
                (a (q + 2) * Γ (q + 3) * (1 + γ (q + 3))) =
              (β * (Ψ (x (q + 1)) - Ψ xStar) / a (q + 2)) *
                (η (q + 2) * (τ (q + 1) + 1) / (Γ (q + 2) * (1 + γ (q + 2))) -
                  η (q + 3) * τ (q + 2) / (Γ (q + 3) * (1 + γ (q + 3)))) := by
            field_simp [haq2, hGq2, hGq3, h1γq2, h1γq3]
          rw [heq]
          exact mul_nonneg
            (div_nonneg (mul_nonneg hβ0.le (hΨ_nn (q + 1) (by omega))) (ha_pos_all _).le)
            (sub_nonneg.mpr htel_step)
        simp only [show q + 2 + 1 - 1 = q + 2 from rfl, show q + 2 + 1 - 2 = q + 1 from rfl,
          show q + 1 + 1 = q + 2 from rfl] at ih' ⊢
        linarith
  -- Telescope 2: `‖y_k - xStar‖² / (2 a_{k-1} Γ_k)`
  have htel_y :
      ∑ k ∈ Finset.Icc 2 (N + 1),
        (‖y k - xStar‖ ^ 2 / (2 * a (k - 1) * Γ k) -
          ‖y (k - 1) - xStar‖ ^ 2 / (2 * a (k - 2) * Γ (k - 1))) =
      ‖y (N + 1) - xStar‖ ^ 2 / (2 * a N * Γ (N + 1)) -
        ‖y 1 - xStar‖ ^ 2 / (2 * a 0 * Γ 1) := by
    suffices h : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 2 (M + 1),
          (‖y k - xStar‖ ^ 2 / (2 * a (k - 1) * Γ k) -
            ‖y (k - 1) - xStar‖ ^ 2 / (2 * a (k - 2) * Γ (k - 1))) =
        ‖y (M + 1) - xStar‖ ^ 2 / (2 * a M * Γ (M + 1)) -
          ‖y 1 - xStar‖ ^ 2 / (2 * a 0 * Γ 1) from h N hN
    intro M hM
    induction M with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        have h22 : Finset.Icc 2 2 = {2} := by decide
        rw [h22, Finset.sum_singleton]
      | succ q =>
        rw [show q + 1 + 1 + 1 = (q + 2) + 1 from rfl,
          Finset.sum_Icc_succ_top (by omega : 2 ≤ q + 3), ih (by omega)]
        simp only [show q + 2 + 1 - 1 = q + 2 from rfl, show q + 2 + 1 - 2 = q + 1 from rfl,
          show q + 1 + 1 = q + 2 from rfl]
        ring
  -- Telescope 3: `Φ_k`
  have htel_Φ :
      ∑ k ∈ Finset.Icc 2 (N + 1),
        (Φ k - if k = 2 then β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 else Φ (k - 1)) =
      Φ (N + 1) - β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 := by
    suffices h : ∀ M : ℕ, 1 ≤ M →
        ∑ k ∈ Finset.Icc 2 (M + 1),
          (Φ k - if k = 2 then β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 else Φ (k - 1)) =
        Φ (M + 1) - β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 from h N hN
    intro M hM
    induction M with
    | zero => omega
    | succ r ih =>
      cases r with
      | zero =>
        have h22 : Finset.Icc 2 2 = {2} := by decide
        rw [h22, Finset.sum_singleton]
        simp
      | succ q =>
        rw [show q + 1 + 1 + 1 = (q + 2) + 1 from rfl,
          Finset.sum_Icc_succ_top (by omega : 2 ≤ q + 3), ih (by omega)]
        have hne : q + 3 ≠ 2 := by omega
        simp only [hne, ↓reduceIte, show q + 3 - 1 = q + 2 from rfl]
        ring
  -- Split `if k = 2 then 0 else ...` sum into `Icc 3 (N + 1)`
  have hsum_z :
      ∑ k ∈ Finset.Icc 2 (N + 1),
        (if k = 2 then (0 : ℝ) else
          β ^ 2 * (2 - β) * ‖z k - y (k - 1)‖ ^ 2 / (4 * a (k - 1) * Γ k * (1 + γ k))) =
      ∑ k ∈ Finset.Icc 3 (N + 1),
        β ^ 2 * (2 - β) * ‖z k - y (k - 1)‖ ^ 2 / (4 * a (k - 1) * Γ k * (1 + γ k)) := by
    have hsplit : Finset.Icc 2 (N + 1) = insert 2 (Finset.Icc 3 (N + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : (2 : ℕ) ∉ Finset.Icc 3 (N + 1) := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    simp only [↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hne : k ≠ 2 := by have := (Finset.mem_Icc.mp hk).1; omega
    simp only [hne, ↓reduceIte]
  -- Initial bounds (`prop-1-intermediate-2` and `prop-1-intermediate-3`)
  have hG2 : 0 < Γ 2 := gammaProd_pos (fun _ ↦ hβ1) hγ 2
  have hG1 : Γ 1 = 1 := gammaProd_one _ _
  have h1γ2 : 0 < 1 + γ 2 := by linarith [hγ 2]
  have h1γ1 : 0 < 1 + γ 1 := by linarith [hγ 1]
  have hΦ_nn : 0 ≤ Φ (N + 1) := by
    dsimp only [Φ]
    have hGN1 : 0 < Γ (N + 1) := gammaProd_pos (fun _ ↦ hβ1) hγ (N + 1)
    have h1γN1 : 0 < 1 + γ (N + 1) := by linarith [hγ (N + 1)]
    have haN1 : 0 < a (N + 1) := ha_pos_all (N + 1)
    positivity
  have hinit_Ψ : β * η 2 * τ 1 * (Ψ (x 0) - Ψ xStar) / (a 1 * Γ 2 * (1 + γ 2)) ≤
      β * η 2 * τ 1 * (Ψ (x 0) - Ψ xStar) / (a 0 * (1 + γ 2) * Γ 2) := by
    have hrew : a 0 * (1 + γ 2) * Γ 2 = a 0 * Γ 2 * (1 + γ 2) := by ring
    rw [hrew]
    refine div_le_div_of_nonneg_left
      (mul_nonneg (mul_nonneg (mul_nonneg hβ0.le
        (hη_pos 2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).le)
        (hτ 1 (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)).le) (hΨ_nn 0 (Nat.zero_le N)))
      (by positivity) ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (ha_mono (Nat.zero_le 1)) hG2.le) h1γ2.le
  have hinit_z1 : β / (4 * a 1 * Γ 1 * (1 + γ 1)) * ‖z 1 - y 0‖ ^ 2 ≤
      ‖z 1 - x 0‖ ^ 2 / (4 * a 0 * (1 + γ 1)) := by
    rw [hy0, hG1, mul_one]
    have h1 : β * ‖z 1 - x 0‖ ^ 2 ≤ ‖z 1 - x 0‖ ^ 2 := by nlinarith [sq_nonneg ‖z 1 - x 0‖]
    have h2 : 4 * a 0 * (1 + γ 1) ≤ 4 * a 1 * (1 + γ 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (ha_mono (Nat.zero_le 1)) (by norm_num)) h1γ1.le
    calc
      β / (4 * a 1 * (1 + γ 1)) * ‖z 1 - x 0‖ ^ 2
        = (β * ‖z 1 - x 0‖ ^ 2) / (4 * a 1 * (1 + γ 1)) := by ring
      _ ≤ ‖z 1 - x 0‖ ^ 2 / (4 * a 0 * (1 + γ 1)) :=
          div_le_div₀ (sq_nonneg _) h1 (by positivity) h2
  have hopt1 := hz_opt 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) xStar hxStar.1
  rw [Nat.sub_self, hy0] at hopt1
  have hprox1 := initial_prox_step_bound (hη_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    (hγ 1) ha_pos hx0 (hz_mem 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)) hs₀ hopt1
  have hy1_term : ‖y 1 - xStar‖ ^ 2 / (2 * a 0 * Γ 1) +
      ‖x 0 - xStar‖ ^ 2 / (2 * a 0 * (1 + γ 1)) ≤
      ‖xStar - y 0‖ ^ 2 / 2 * (2 / a 0) := by
    rw [hy1, hy0, hG1, mul_one, norm_sub_rev (x 0) xStar]
    have hle : ‖xStar - x 0‖ ^ 2 / (2 * a 0 * (1 + γ 1)) ≤ ‖xStar - x 0‖ ^ 2 / (2 * a 0) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (le_mul_of_one_le_right (by positivity) (by linarith [hγ 1]))
    linarith [show ‖xStar - x 0‖ ^ 2 / (2 * a 0) + ‖xStar - x 0‖ ^ 2 / (2 * a 0) =
      ‖xStar - x 0‖ ^ 2 / 2 * (2 / a 0) by ring]
  -- Expand sums in `hsum` and rewrite anchor sum
  simp only [Finset.sum_add_distrib] at hsum
  rw [htel_y, htel_Φ, hsum_z] at hsum
  have hanchor_sum :
      ∑ k ∈ Finset.Icc 2 (N + 1), β * γ k * ‖y 0 - xStar‖ ^ 2 / (2 * a (k - 1) * Γ k * (1 + γ k)) =
      ‖xStar - y 0‖ ^ 2 / 2 *
        ∑ k ∈ Finset.Icc 2 (N + 1), β * γ k / (a (k - 1) * Γ k * (1 + γ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [norm_sub_rev (y 0) xStar]
    have hak1 : a (k - 1) ≠ 0 := (ha_pos_all (k - 1)).ne'
    have hGk : Γ k ≠ 0 := (gammaProd_pos (fun _ ↦ hβ1) hγ k).ne'
    have h1γk : 1 + γ k ≠ 0 := (by linarith [hγ k] : 0 < 1 + γ k).ne'
    field_simp [hak1, hGk, h1γk]
  rw [hanchor_sum] at hsum
  have hlhs_comm :
      η (N + 1) * β * (τ N + 1) * (Ψ (x N) - Ψ xStar) / (a (N + 1) * (1 + γ (N + 1)) * Γ (N + 1)) =
      β * η (N + 1) * (τ N + 1) * (Ψ (x N) - Ψ xStar) /
        (a (N + 1) * Γ (N + 1) * (1 + γ (N + 1))) := by ring
  rw [hlhs_comm, mul_add (‖xStar - y 0‖ ^ 2 / 2)]
  linarith [hsum, htel_Ψ, hΦ_nn, hinit_Ψ, hinit_z1, hprox1, hy1_term]

/-- **Proposition 1 (`\label{thm:main-expectation}`, eq. `(eqn:final-iterate)`)**:
direct corollary of `prop_main_trajectory_unrelaxed` via `ζ_k ≤ 2 - β` and `noise_coeff_relax`. -/
theorem prop_main_trajectory [CompleteSpace E] {X : Set E} {f h : E → ℝ} {gradF : E → E}
    (hX_conv : Convex ℝ X) (hf_conv : ConvexOn ℝ X f) (hh_conv : ConvexOn ℝ X h)
    (hgradF : ∀ x ∈ X, HasGradientAt f (gradF x) x)
    {x y z g gBarPrev gBarCurr : ℕ → E}
    {tRem Ltilde Lpop η τ γ a : ℕ → ℝ} {n : ℕ → ℕ}
    {β lam : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hlam : 0 < lam)
    (hγ0 : ∀ j, 0 ≤ γ j) (hγ1 : ∀ j, γ j ≤ 1)
    (hτ : ∀ k ∈ Finset.Icc 1 N, 0 < τ k)
    (hη_pos : ∀ k ∈ Finset.Icc 1 (N + 1), 0 < η k)
    (ha_pos : 0 < a 0) (ha_mono : Monotone a)
    (hn_pos : ∀ k ∈ Finset.Icc 1 N, 1 ≤ n k)
    (hx0 : x 0 ∈ X) (hy0 : y 0 = x 0) (hy1 : y 1 = y 0)
    (hz_mem : ∀ k ∈ Finset.Icc 1 (N + 1), z k ∈ X)
    (hx_rec : ∀ k ∈ Finset.Icc 1 N,
      x k = (τ k / (1 + τ k)) • x (k - 1) + (1 / (1 + τ k)) • z k)
    (hy_rec : ∀ k ∈ Finset.Icc 2 (N + 1),
      y k = (1 - β) • y (k - 1) + β • z k)
    (hz_opt : ∀ k ∈ Finset.Icc 1 (N + 1), ∀ w ∈ X,
      h (z k) - h w ≤
        ⟪g k + (η k)⁻¹ • (z k - y (k - 1)) + (γ k / η k) • (z k - y 0), w - z k⟫)
    (ht_nn : ∀ k ∈ Finset.Icc 1 N, 0 ≤ tRem k)
    (ht_zero : ∀ k ∈ Finset.Icc 1 N, tRem k = 0 → gBarCurr k - gBarPrev k = 0)
    (hLtilde : ∀ k ∈ Finset.Icc 1 N, Ltilde k * ‖x k - x (k - 1)‖ ^ 2 = 2 * tRem k)
    (hLpop : ∀ k ∈ Finset.Icc 1 N,
      Lpop k * ‖x k - x (k - 1)‖ ^ 2 =
        2 * (f (x (k - 1)) - f (x k) - ⟪gradF (x k), x (k - 1) - x k⟫))
    (hη_smooth : ∀ k ∈ Finset.Icc 2 (N + 1),
      η k * empLocalSmooth (gBarCurr (k - 1) - gBarPrev (k - 1)) (tRem (k - 1)) ≤
        zetaSeq β γ k * τ (k - 1) / 8)
    (hη_tel : ∀ k ∈ Finset.Icc 2 N,
      η (k + 1) * τ k / (gammaProd (fun _ ↦ β) γ (k + 1) * (1 + γ (k + 1))) ≤
        η k * (τ (k - 1) + 1) / (gammaProd (fun _ ↦ β) γ k * (1 + γ k)))
    (hη_2 : η 2 ≤ 2 * (1 - β) * η 1)
    (hη_growth : ∀ k ∈ Finset.Icc 3 (N + 1), η k ≤ 2 * (1 - β) ^ 2 * η (k - 1))
    (hη_γ : ∀ k ∈ Finset.Icc 2 (N + 1), η k * γ (k - 1) ≤ 2 * γ k * η (k - 1))
    {xStar s₀ : E} (hxStar : IsMinimizerOn X (compositeObj f h) xStar)
    (hs₀ : s₀ ∈ TauCeti.subdifferential (innerₗ E) (hExt X h) (x 0)) :
    let Γ := gammaProd (fun _ ↦ β) γ
    let Ψ := compositeObj f h
    let Δ := fun k ↦ gradNoiseSq (g k - gradF (x (k - 1))) (g (k - 1) - gradF (x (k - 2)))
      (gBarCurr (k - 1) - gradF (x (k - 1))) (gBarPrev (k - 1) - gradF (x (k - 2)))
    η (N + 1) * β * (τ N + 1) * (Ψ (x N) - Ψ xStar) / (a (N + 1) * (1 + γ (N + 1)) * Γ (N + 1)) +
      ‖y (N + 1) - xStar‖ ^ 2 / (2 * a N * Γ (N + 1)) +
      ∑ k ∈ Finset.Icc 3 (N + 1),
        β ^ 2 * zetaSeq β γ k * ‖z k - y (k - 1)‖ ^ 2 / (4 * a (k - 1) * Γ k * (1 + γ k)) ≤
      β * η 2 * τ 1 * (Ψ (x 0) - Ψ xStar) / (a 0 * (1 + γ 2) * Γ 2) +
      ‖xStar - y 0‖ ^ 2 / 2 *
        (2 / a 0 + ∑ k ∈ Finset.Icc 2 (N + 1), β * γ k / (a (k - 1) * Γ k * (1 + γ k))) +
      η 1 ^ 2 * ‖g 1 + s₀‖ ^ 2 / (a 0 * (1 + γ 1) ^ 3) +
      η 1 * (⟪g 1, xStar - x 0⟫ + h xStar - h (x 0)) / (a 0 * (1 + γ 1) ^ 2) +
      ∑ k ∈ Finset.Icc 2 (N + 1),
        β * η k * ⟪g k - gradF (x (k - 1)), xStar - z (k - 1)⟫ / (a (k - 1) * Γ k * (1 + γ k)) +
      ∑ k ∈ Finset.Icc 2 (N + 1),
        8 * η (k - 1) ^ 2 * Δ k / (a (k - 1) * β * Γ (k - 1)) +
      ∑ k ∈ Finset.Icc 2 (N + 1),
        (1 / (Γ k * (1 + γ k))) *
          (9 * (n (k - 1) : ℝ) * β ^ 2 * lam * (Ltilde (k - 1) - Lpop (k - 1)) ^ 2 /
              (a (k - 1) * τ (k - 1) ^ 2) +
            η k ^ 2 * a (k - 2) / (36 * lam * (n (k - 1) : ℝ))) *
          (‖z (k - 1) - xStar‖ ^ 2 / a (k - 2) + ‖xStar - x (k - 2)‖ ^ 2 / a (k - 3)) := by
  intro Γ Ψ Δ
  have hmain := prop_main_trajectory_unrelaxed hX_conv hf_conv hh_conv hgradF hN hβ0 hβ1 hlam
    hγ0 hτ hη_pos ha_pos ha_mono hn_pos hx0 hy0 hy1 hz_mem hx_rec hy_rec hz_opt
    ht_nn ht_zero hLtilde hLpop hη_smooth hη_tel hη_2 hη_growth hη_γ hxStar hs₀
  dsimp only at hmain
  have hz_le :
      ∑ k ∈ Finset.Icc 3 (N + 1),
        β ^ 2 * zetaSeq β γ k * ‖z k - y (k - 1)‖ ^ 2 / (4 * a (k - 1) * Γ k * (1 + γ k)) ≤
      ∑ k ∈ Finset.Icc 3 (N + 1),
        β ^ 2 * (2 - β) * ‖z k - y (k - 1)‖ ^ 2 / (4 * a (k - 1) * Γ k * (1 + γ k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have ha_k : 0 < a (k - 1) := lt_of_lt_of_le ha_pos (ha_mono (Nat.zero_le _))
    have hG_k : 0 < Γ k := gammaProd_pos (fun _ ↦ hβ1) hγ0 k
    have h1γ : 0 < 1 + γ k := by linarith [hγ0 k]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hζ := zetaSeq_le_two_sub_beta hβ1 hγ0 hγ1 k
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hζ (sq_nonneg β)) (sq_nonneg _)
  have hnoise_le :
      ∑ k ∈ Finset.Icc 2 (N + 1),
        16 * β * η k ^ 2 * Δ k / (a (k - 1) * zetaSeq β γ k * Γ k * (1 + γ k)) ≤
      ∑ k ∈ Finset.Icc 2 (N + 1),
        8 * η (k - 1) ^ 2 * Δ k / (a (k - 1) * β * Γ (k - 1)) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkN : k ≤ N + 1 := (Finset.mem_Icc.mp hk).2
    have ha_k : 0 < a (k - 1) := lt_of_lt_of_le ha_pos (ha_mono (Nat.zero_le _))
    have hη_curr : 0 < η k := hη_pos k (Finset.mem_Icc.mpr ⟨by omega, hkN⟩)
    have hη_prev : 0 < η (k - 1) := hη_pos (k - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hstep : η k ≤ 2 * (1 - β) * η (k - 1) := by
      rcases eq_or_lt_of_le hk2 with rfl | hk3
      · exact hη_2
      · have h1 := hη_growth k (Finset.mem_Icc.mpr ⟨hk3, hkN⟩)
        nlinarith
    have hcoef := noise_coeff_relax hk2 hβ0 hβ1 hγ0 hγ1 ha_k hη_curr.le hstep
    have hΔ_nn : 0 ≤ Δ k := gradNoiseSq_nonneg _ _ _ _
    have h1 : 16 * β * η k ^ 2 * Δ k / (a (k - 1) * zetaSeq β γ k * Γ k * (1 + γ k)) =
        (16 * β * η k ^ 2 / (a (k - 1) * zetaSeq β γ k * Γ k * (1 + γ k))) * Δ k := by ring
    have h2 : 8 * η (k - 1) ^ 2 * Δ k / (a (k - 1) * β * Γ (k - 1)) =
        (8 * η (k - 1) ^ 2 / (a (k - 1) * β * Γ (k - 1))) * Δ k := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_right hcoef hΔ_nn
  linarith [hmain, hz_le, hnoise_le]

end Proposition1

end Papers.arxiv_2604_06525
