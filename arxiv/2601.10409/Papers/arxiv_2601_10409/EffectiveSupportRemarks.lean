module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marcin Kotowski and Michał Oszmaniec, "Tight bounds on recurrence time in closed quantum systems",
arXiv:2601.10409 (v3), https://arxiv.org/abs/2601.10409. Original paper copyright (c) 2026 Marcin
Kotowski and Michał Oszmaniec, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
licensors is implied. See README.md. -/

public import Papers.arxiv_2601_10409.EffectiveSupportRecurrence

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Two-Timescale Qutrit Slow-Recurrence Remark

Formalization of the Appendix slow-recurrence remark (,
`PRL_appendix.tex:204-206`) of Marcin Kotowski and Michał Oszmaniec, *"Tight bounds on recurrence
time in closed quantum systems"* (`arXiv:2601.10409v3`), constructing the two-timescale qutrit
`twoTimescaleQutrit` and proving its effective-support, trace-distance, two-regime exit/recurrence,
and slow-recurrence separation properties.

## Main declarations

* `twoTimescaleQutrit`, `twoTimescaleQutrit_def`, `isPureStateVec_twoTimescaleQutrit`: two-timescale
  qutrit pure state vector with squared amplitudes `(1 / 2, 1 / 2 - δ, δ)`.
* `effectiveSupport_twoTimescaleQutrit_le_two`, `effectiveSupport_twoTimescaleQutrit_eq_two`:
  `δ`-effective support of `twoTimescaleQutrit` is `2` for `0 ≤ δ < 1 / 2`.
* `pureTraceDist_twoTimescaleQutrit_sq`: exact squared trace-distance formula along diagonal
  eigenvalue evolution `![0, lam₂, lam₃]`.
* `twoTimescaleQutrit_fast_and_slow_regimes`: quantitative fast- and slow-regime bounds on
  `exitTime` and `recTime`.
* `exists_twoTimescaleQutrit_slow_recurrence_gap`: existence of arbitrarily long recurrence-free
  slow intervals `[t_lo, t_hi]` compared to `exitTime x ψ₀ ε`.

## Source correspondence

*  (`PRL_appendix.tex:204-206`) ↔ `twoTimescaleQutrit`,
  `twoTimescaleQutrit_def`, `isPureStateVec_twoTimescaleQutrit`,
  `effectiveSupport_twoTimescaleQutrit_le_two`, `effectiveSupport_twoTimescaleQutrit_eq_two`,
  `pureTraceDist_twoTimescaleQutrit_sq`, `twoTimescaleQutrit_fast_and_slow_regimes`,
  `exists_twoTimescaleQutrit_slow_recurrence_gap`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2601_10409

open scoped InnerProductSpace Matrix

section EffectiveSupportRemarks

private lemma exp_I_mul_ofReal_re_im (u : ℝ) :
    (Complex.exp (Complex.I * (u : ℂ))).re = Real.cos u ∧
      (Complex.exp (Complex.I * (u : ℂ))).im = Real.sin u := by
  rw [mul_comm, Complex.exp_ofReal_mul_I]
  exact ⟨by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im],
    by simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]⟩

private lemma one_sub_cos_le_sq_div_two (θ : ℝ) : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by
  have h : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    nth_rw 1 [show θ = 2 * (θ / 2) by ring]; rw [Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := Real.sin_sq_le_sq
  linarith

private lemma lt_of_sq_lt_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b := by
  nlinarith

private lemma le_of_sq_le_sq_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  nlinarith

private lemma cos_nonpos_of_mem_Icc_pi_div_two {θ : ℝ}
    (hlo : Real.pi / 2 ≤ θ) (hhi : θ ≤ 3 * Real.pi / 2) : Real.cos θ ≤ 0 := by
  have hsub : θ - Real.pi ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have hcos := Real.cos_nonneg_of_mem_Icc hsub
  rw [Real.cos_sub_pi] at hcos
  linarith

/-- The two-timescale qutrit state (, `PRL_appendix.tex:204-206`) with
squared amplitudes `(1 / 2, 1 / 2 - δ, δ)`. -/
@[expose]
noncomputable def twoTimescaleQutrit (δ : ℝ) (_hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1 / 2) :
    EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 ![((Real.sqrt (1 / 2) : ℝ) : ℂ), ((Real.sqrt (1 / 2 - δ) : ℝ) : ℂ),
    ((Real.sqrt δ : ℝ) : ℂ)]

theorem twoTimescaleQutrit_def (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    twoTimescaleQutrit δ hδ0 hδ1 =
      WithLp.toLp 2 ![((Real.sqrt (1 / 2) : ℝ) : ℂ), ((Real.sqrt (1 / 2 - δ) : ℝ) : ℂ),
        ((Real.sqrt δ : ℝ) : ℂ)] :=
  rfl

private lemma twoTimescaleQutrit_norm_sq (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    ‖twoTimescaleQutrit δ hδ0 hδ1 0‖ ^ 2 = 1 / 2 ∧
    ‖twoTimescaleQutrit δ hδ0 hδ1 1‖ ^ 2 = 1 / 2 - δ ∧
    ‖twoTimescaleQutrit δ hδ0 hδ1 2‖ ^ 2 = δ := by
  have h12 : 0 ≤ (1 / 2 : ℝ) - δ := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp [twoTimescaleQutrit, Complex.norm_real]
  · simp [twoTimescaleQutrit, Complex.norm_real]
    simpa [one_div] using Real.sq_sqrt h12
  · simp [twoTimescaleQutrit, Complex.norm_real, Real.sq_sqrt hδ0]

/-- `twoTimescaleQutrit δ hδ0 hδ1` is a pure quantum state vector. -/
theorem isPureStateVec_twoTimescaleQutrit (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    IsPureStateVec (twoTimescaleQutrit δ hδ0 hδ1) := by
  rcases twoTimescaleQutrit_norm_sq δ hδ0 hδ1 with ⟨h0, h1, h2⟩
  rw [isPureStateVec_iff_sum_norm_sq, Fin.sum_univ_three, h0, h1, h2]; ring

/-- The `δ`-effective support of `twoTimescaleQutrit δ hδ0 hδ1` is at most `2`
(, `PRL_appendix.tex:204-206`). -/
theorem effectiveSupport_twoTimescaleQutrit_le_two (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    effectiveSupport (twoTimescaleQutrit δ hδ0 hδ1) δ ≤ 2 := by
  rcases twoTimescaleQutrit_norm_sq δ hδ0 hδ1 with ⟨h0, h1, _⟩
  let S : Finset (Fin 3) := {0, 1}
  have hS_mass : 1 - δ ≤ ∑ i ∈ S, ‖twoTimescaleQutrit δ hδ0 hδ1 i‖ ^ 2 := by
    have hsum : ∑ i ∈ S, ‖twoTimescaleQutrit δ hδ0 hδ1 i‖ ^ 2 =
        ‖twoTimescaleQutrit δ hδ0 hδ1 0‖ ^ 2 + ‖twoTimescaleQutrit δ hδ0 hδ1 1‖ ^ 2 := by
      simp [S]
    rw [hsum, h0, h1]; linarith
  exact (effectiveSupport_le_card_of_le hS_mass).trans_eq (by decide : S.card = 2)

/-- Exact squared trace-distance evolution formula for the two-timescale qutrit
(, `PRL_appendix.tex:204-206`) under eigenvalues `![0, lam₂, lam₃]`. -/
theorem pureTraceDist_twoTimescaleQutrit_sq (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (lam₂ lam₃ t : ℝ) :
    let a := twoTimescaleQutrit δ hδ0 hδ1
    pureTraceDist a (eigenEvolveVec ![0, lam₂, lam₃] t a) ^ 2 =
      (1 / 2 - δ) * (1 - Real.cos (lam₂ * t)) +
        δ * (1 - Real.cos (lam₃ * t)) +
        2 * δ * (1 / 2 - δ) * (1 - Real.cos ((lam₂ - lam₃) * t)) := by
  intro a
  rcases twoTimescaleQutrit_norm_sq δ hδ0 hδ1 with ⟨ha0, ha1, ha2⟩
  rw [pureTraceDist_sq_eigenEvolveVec (isPureStateVec_twoTimescaleQutrit δ hδ0 hδ1) t,
    Fin.sum_univ_three]
  rw [show (‖a 0‖ : ℂ) ^ 2 = ((‖a 0‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (‖a 1‖ : ℂ) ^ 2 = ((‖a 1‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    show (‖a 2‖ : ℂ) ^ 2 = ((‖a 2‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl, ha0, ha1, ha2]
  have hexp_re_im : ∀ u : ℝ, (Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))).re = Real.cos (u * t) ∧
      (Complex.exp (-Complex.I * (u : ℂ) * (t : ℂ))).im = -Real.sin (u * t) := fun u ↦ by
    rw [show -Complex.I * (u : ℂ) * (t : ℂ) = Complex.I * ((-(u * t) : ℝ) : ℂ) by
      push_cast; ring]
    simpa [Real.cos_neg, Real.sin_neg] using exp_I_mul_ofReal_re_im (-(u * t))
  have hlam0 : (![0, lam₂, lam₃] : Fin 3 → ℝ) 0 = 0 := rfl
  have hlam1 : (![0, lam₂, lam₃] : Fin 3 → ℝ) 1 = lam₂ := rfl
  have hlam2 : (![0, lam₂, lam₃] : Fin 3 → ℝ) 2 = lam₃ := rfl
  rw [hlam0, hlam1, hlam2]
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ((0 : ℝ) : ℂ) * (t : ℂ)) +
    ((1 / 2 - δ : ℝ) : ℂ) * Complex.exp (-Complex.I * (lam₂ : ℂ) * (t : ℂ)) +
    (δ : ℂ) * Complex.exp (-Complex.I * (lam₃ : ℂ) * (t : ℂ))
  have hmul_re : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).re = r * w.re := fun r w ↦ by simp
  have hmul_im : ∀ (r : ℝ) (w : ℂ), ((r : ℂ) * w).im = r * w.im := fun r w ↦ by simp
  have hz_re : z.re = 1 / 2 + (1 / 2 - δ) * Real.cos (lam₂ * t) + δ * Real.cos (lam₃ * t) := by
    dsimp only [z]
    rw [Complex.add_re, Complex.add_re, hmul_re, hmul_re, hmul_re,
      (hexp_re_im 0).1, (hexp_re_im lam₂).1, (hexp_re_im lam₃).1, zero_mul, Real.cos_zero,
      mul_one]
  have hz_im : z.im = -((1 / 2 - δ) * Real.sin (lam₂ * t) + δ * Real.sin (lam₃ * t)) := by
    dsimp only [z]
    rw [Complex.add_im, Complex.add_im, hmul_im, hmul_im, hmul_im,
      (hexp_re_im 0).2, (hexp_re_im lam₂).2, (hexp_re_im lam₃).2, zero_mul, Real.sin_zero,
      neg_zero, mul_zero, zero_add]
    ring
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  change 1 - ‖z‖ ^ 2 = _
  rw [hnorm_sq, hz_re, hz_im]
  have hcs2 := Real.cos_sq_add_sin_sq (lam₂ * t)
  have hcs3 := Real.cos_sq_add_sin_sq (lam₃ * t)
  have hsub := Real.cos_sub (lam₂ * t) (lam₃ * t)
  rw [show lam₂ * t - lam₃ * t = (lam₂ - lam₃) * t by ring] at hsub
  linear_combination -(1 / 2 - δ) ^ 2 * hcs2 - δ ^ 2 * hcs3 +
    2 * δ * (1 / 2 - δ) * hsub

/-- When `δ < 1 / 2`, `effectiveSupport (twoTimescaleQutrit δ hδ0 hδ1) δ = 2` exactly
(, `PRL_appendix.tex:204-206`). -/
theorem effectiveSupport_twoTimescaleQutrit_eq_two (δ : ℝ) (hδ0 : 0 ≤ δ) (hδlt : δ < 1 / 2) :
    effectiveSupport (twoTimescaleQutrit δ hδ0 hδlt.le) δ = 2 := by
  refine le_antisymm (effectiveSupport_twoTimescaleQutrit_le_two δ hδ0 hδlt.le) ?_
  rcases twoTimescaleQutrit_norm_sq δ hδ0 hδlt.le with ⟨h0, h1, h2⟩
  rcases exists_finset_card_eq_effectiveSupport (isPureStateVec_twoTimescaleQutrit δ hδ0 hδlt.le)
    hδ0 with ⟨S, hScard, hSmass⟩
  rw [← hScard]
  by_contra! hlt
  have hle1 : S.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0' | h1'
  · rw [Finset.card_eq_zero.mp h0', Finset.sum_empty] at hSmass; linarith
  · rcases Finset.card_eq_one.mp h1' with ⟨k, rfl⟩
    rw [Finset.sum_singleton] at hSmass
    fin_cases k
    · change 1 - δ ≤ ‖twoTimescaleQutrit δ hδ0 hδlt.le 0‖ ^ 2 at hSmass; linarith
    · change 1 - δ ≤ ‖twoTimescaleQutrit δ hδ0 hδlt.le 1‖ ^ 2 at hSmass; linarith
    · change 1 - δ ≤ ‖twoTimescaleQutrit δ hδ0 hδlt.le 2‖ ^ 2 at hSmass; linarith

/-- Quantitative two-regime behavior of the two-timescale qutrit (,
`PRL_appendix.tex:204-206`): with `δ = (3 / 4) * ε ^ 2`, `0 < ε < 1 / 4`, `0 < lam₃`, and
`0 < lam₂ ≤ ε * lam₃ / (4 * π)`, the `ε`-exit time sits in `[1 / lam₃, π / lam₃]` and first
recurrence occurs by `2 * π / lam₃`, whereas the `2 * ε`-exit time satisfies
`2 * ε / lam₂ ≤ t_exit(2 * ε)` and no recurrence occurs anywhere on the slow-regime interval
`[π / (2 * lam₂), 3 * π / (2 * lam₂)]`. -/
theorem twoTimescaleQutrit_fast_and_slow_regimes {ε lam₂ lam₃ : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < 1 / 4) (hlam₂ : 0 < lam₂) (hlam₃ : 0 < lam₃)
    (hsep : lam₂ ≤ ε * lam₃ / (4 * Real.pi)) :
    let δ : ℝ := (3 / 4 : ℝ) * ε ^ 2
    let hδ0 : 0 ≤ δ := by positivity
    let hδ1 : δ ≤ 1 / 2 := by dsimp only [δ]; nlinarith
    let a := twoTimescaleQutrit δ hδ0 hδ1
    let ψ₀ : PureState 3 := ⟨a, isPureStateVec_twoTimescaleQutrit δ hδ0 hδ1⟩
    let lam : Fin 3 → ℝ := ![0, lam₂, lam₃]
    let x : ℝ → PureState 3 := fun t ↦ eigenEvolvePureState lam t ψ₀
    effectiveSupport a δ = 2 ∧
    HasFiniteExitTime x ψ₀ ε ∧
    1 / lam₃ ≤ exitTime x ψ₀ ε ∧
    exitTime x ψ₀ ε ≤ Real.pi / lam₃ ∧
    recTime x ψ₀ ε ≤ 2 * Real.pi / lam₃ ∧
    HasFiniteExitTime x ψ₀ (2 * ε) ∧
    2 * ε / lam₂ ≤ exitTime x ψ₀ (2 * ε) ∧
    ∀ t ∈ Set.Icc (Real.pi / (2 * lam₂)) (3 * Real.pi / (2 * lam₂)), ε < dist ψ₀ (x t) := by
  intro δ hδ0 hδ1 a ψ₀ lam x
  have hε_sq_lt : ε ^ 2 < 1 / 16 := by nlinarith
  have hδlt : δ < 1 / 2 := by dsimp only [δ]; linarith
  have hε_sq_pos : 0 < ε ^ 2 := sq_pos_of_pos hε0
  have hx0 : x 0 = ψ₀ := Subtype.ext (by simp [x, eigenEvolvePureState_coe])
  have hcont : Continuous x := continuous_eigenEvolvePureState lam ψ₀
  have hdist_sq : ∀ t : ℝ, dist ψ₀ (x t) ^ 2 =
      (1 / 2 - δ) * (1 - Real.cos (lam₂ * t)) +
        δ * (1 - Real.cos (lam₃ * t)) +
        2 * δ * (1 / 2 - δ) * (1 - Real.cos ((lam₂ - lam₃) * t)) := fun t ↦ by
    rw [PureState.dist_eq]
    dsimp only [x]
    rw [eigenEvolvePureState_coe]
    dsimp only [ψ₀, a, lam]
    exact pureTraceDist_twoTimescaleQutrit_sq δ hδ0 hδ1 lam₂ lam₃ t
  have hcos_ge0 : ∀ u : ℝ, 0 ≤ 1 - Real.cos u := fun u ↦ sub_nonneg.mpr (Real.cos_le_one u)
  have hpi_mem : ε ≤ dist ψ₀ (x (Real.pi / lam₃)) := by
    have hsq : ε ^ 2 < dist ψ₀ (x (Real.pi / lam₃)) ^ 2 := by
      have ht1 := mul_nonneg (by linarith : 0 ≤ 1 / 2 - δ) (hcos_ge0 (lam₂ * (Real.pi / lam₃)))
      have ht3 := mul_nonneg
        (mul_nonneg (by positivity : 0 ≤ 2 * δ) (by linarith : 0 ≤ 1 / 2 - δ))
        (hcos_ge0 ((lam₂ - lam₃) * (Real.pi / lam₃)))
      have hlam3_pi : lam₃ * (Real.pi / lam₃) = Real.pi := mul_div_cancel₀ _ hlam₃.ne'
      have hsq_ge : 2 * δ ≤ dist ψ₀ (x (Real.pi / lam₃)) ^ 2 := by
        rw [hdist_sq, hlam3_pi, Real.cos_pi]; linarith
      have h2d : ε ^ 2 < 2 * δ := by dsimp only [δ]; linarith
      linarith
    exact (lt_of_sq_lt_sq_nonneg dist_nonneg hsq).le
  have hfin : HasFiniteExitTime x ψ₀ ε := ⟨Real.pi / lam₃, div_pos Real.pi_pos hlam₃, hpi_mem⟩
  have hexit_le : exitTime x ψ₀ ε ≤ Real.pi / lam₃ :=
    exitTime_le_of_mem (div_pos Real.pi_pos hlam₃) hpi_mem
  have hlam₂_le : lam₂ ≤ ε * lam₃ := by
    have h1 : 1 ≤ 4 * Real.pi := by linarith [Real.two_le_pi]
    calc
      lam₂ ≤ ε * lam₃ / (4 * Real.pi) := hsep
      _ ≤ ε * lam₃ / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one h1
      _ = ε * lam₃ := div_one _
  have hupper_t : ∀ t : ℝ, 0 ≤ t → dist ψ₀ (x t) ≤ ε * lam₃ * t := fun t ht ↦ by
    have h1 := one_sub_cos_le_sq_div_two (lam₂ * t)
    have h2 := one_sub_cos_le_sq_div_two (lam₃ * t)
    have h3 := one_sub_cos_le_sq_div_two ((lam₂ - lam₃) * t)
    have hlam2_sq : (lam₂ * t) ^ 2 ≤ (ε * lam₃ * t) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hlam₂.le hlam₂_le 2) (sq_nonneg t)
    have hlam_diff_sq : ((lam₂ - lam₃) * t) ^ 2 ≤ (lam₃ * t) ^ 2 := by
      have hlam2_2 : lam₂ ≤ 2 * lam₃ := by
        calc
          lam₂ ≤ ε * lam₃ := hlam₂_le
          _ ≤ 2 * lam₃ := mul_le_mul_of_nonneg_right (by linarith) hlam₃.le
      have hsq_lam : (lam₂ - lam₃) ^ 2 ≤ lam₃ ^ 2 := by nlinarith
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right hsq_lam (sq_nonneg t)
    have hcoef_bd : 2 * δ * (1 / 2 - δ) ≤ δ := by linarith [sq_nonneg δ]
    have hsq_bd : dist ψ₀ (x t) ^ 2 ≤ (ε * lam₃ * t) ^ 2 := by
      rw [hdist_sq]
      have ht1 : (1 / 2 - δ) * (1 - Real.cos (lam₂ * t)) ≤ 1 / 4 * (ε * lam₃ * t) ^ 2 := by
        calc
          (1 / 2 - δ) * (1 - Real.cos (lam₂ * t))
              ≤ (1 / 2) * ((lam₂ * t) ^ 2 / 2) :=
                mul_le_mul (by linarith) h1 (hcos_ge0 _) (by norm_num)
          _ ≤ (1 / 2) * ((ε * lam₃ * t) ^ 2 / 2) := by linarith
          _ = 1 / 4 * (ε * lam₃ * t) ^ 2 := by ring
      have ht2 : δ * (1 - Real.cos (lam₃ * t)) ≤ (3 / 8 : ℝ) * (ε * lam₃ * t) ^ 2 := by
        calc
          δ * (1 - Real.cos (lam₃ * t)) ≤ δ * ((lam₃ * t) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left h2 hδ0
          _ = (3 / 8 : ℝ) * (ε * lam₃ * t) ^ 2 := by dsimp only [δ]; ring
      have ht3 : 2 * δ * (1 / 2 - δ) * (1 - Real.cos ((lam₂ - lam₃) * t)) ≤
          (3 / 8 : ℝ) * (ε * lam₃ * t) ^ 2 := by
        calc
          2 * δ * (1 / 2 - δ) * (1 - Real.cos ((lam₂ - lam₃) * t))
              ≤ δ * ((lam₃ * t) ^ 2 / 2) :=
                mul_le_mul hcoef_bd (h3.trans (div_le_div_of_nonneg_right hlam_diff_sq zero_le_two))
                  (hcos_ge0 _) hδ0
          _ = (3 / 8 : ℝ) * (ε * lam₃ * t) ^ 2 := by dsimp only [δ]; ring
      linarith
    exact le_of_sq_le_sq_nonneg (by positivity) hsq_bd
  have hexit_ge : 1 / lam₃ ≤ exitTime x ψ₀ ε := by
    by_contra! hlt
    have hexit_nn : 0 ≤ exitTime x ψ₀ ε := exitTime_nonneg x ψ₀ ε
    have hdeq : dist ψ₀ (x (exitTime x ψ₀ ε)) = ε :=
      dist_exitTime_eq hcont hx0 hε0 hfin
    have hbd := hupper_t (exitTime x ψ₀ ε) hexit_nn
    have hlt_eps : ε * lam₃ * exitTime x ψ₀ ε < ε := by
      calc
        ε * lam₃ * exitTime x ψ₀ ε < (ε * lam₃) * (1 / lam₃) :=
          mul_lt_mul_of_pos_left hlt (mul_pos hε0 hlam₃)
        _ = ε := by field_simp [hlam₃.ne']
    linarith
  have hrec_le : recTime x ψ₀ ε ≤ 2 * Real.pi / lam₃ := by
    have hexit_lt : exitTime x ψ₀ ε < 2 * Real.pi / lam₃ :=
      hexit_le.trans_lt (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hlam₃)
    have hret_mem : dist ψ₀ (x (2 * Real.pi / lam₃)) ≤ ε := by
      let t_r := 2 * Real.pi / lam₃
      have hlam3_2pi : lam₃ * t_r = 2 * Real.pi := by
        dsimp [t_r]; field_simp [hlam₃.ne']
      have hcos3 : Real.cos (lam₃ * t_r) = 1 := by rw [hlam3_2pi, Real.cos_two_pi]
      have hcos_diff : Real.cos ((lam₂ - lam₃) * t_r) = Real.cos (lam₂ * t_r) := by
        rw [show (lam₂ - lam₃) * t_r = lam₂ * t_r - 2 * Real.pi by
          rw [sub_mul, hlam3_2pi]]
        exact Real.cos_sub_two_pi (lam₂ * t_r)
      have ht_r_le : lam₂ * t_r ≤ ε / 2 := by
        have hm := (le_div_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hsep
        dsimp [t_r]; rw [mul_div_assoc', div_le_iff₀ hlam₃]; linarith
      have hsq_le : dist ψ₀ (x t_r) ^ 2 ≤ ε ^ 2 := by
        rw [hdist_sq, hcos3, sub_self, mul_zero, add_zero, hcos_diff]
        have hfac : (1 / 2 - δ) * (1 - Real.cos (lam₂ * t_r)) +
            2 * δ * (1 / 2 - δ) * (1 - Real.cos (lam₂ * t_r)) =
            (1 / 2 - δ) * (1 + 2 * δ) * (1 - Real.cos (lam₂ * t_r)) := by ring
        rw [hfac]
        have hcoef : (1 / 2 - δ) * (1 + 2 * δ) ≤ 1 / 2 := by linarith [sq_nonneg δ]
        have hcos_bd := one_sub_cos_le_sq_div_two (lam₂ * t_r)
        have hsq_lam2 : (lam₂ * t_r) ^ 2 ≤ (ε / 2) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hlam₂.le (div_nonneg (by positivity) hlam₃.le)) ht_r_le 2
        calc
          (1 / 2 - δ) * (1 + 2 * δ) * (1 - Real.cos (lam₂ * t_r))
              ≤ (1 / 2) * ((lam₂ * t_r) ^ 2 / 2) :=
                mul_le_mul hcoef hcos_bd (hcos_ge0 _) (by norm_num)
          _ ≤ (1 / 2) * ((ε / 2) ^ 2 / 2) := by linarith
          _ = ε ^ 2 / 16 := by ring
          _ ≤ ε ^ 2 := by linarith
      exact le_of_sq_le_sq_nonneg hε0.le hsq_le
    exact recTime_le_of_mem hexit_lt hret_mem
  have hpi2_mem : 2 * ε ≤ dist ψ₀ (x (Real.pi / lam₂)) := by
    have hsq : (2 * ε) ^ 2 ≤ dist ψ₀ (x (Real.pi / lam₂)) ^ 2 := by
      have hlam2_pi : lam₂ * (Real.pi / lam₂) = Real.pi := mul_div_cancel₀ _ hlam₂.ne'
      have ht2 := mul_nonneg hδ0 (hcos_ge0 (lam₃ * (Real.pi / lam₂)))
      have ht3 := mul_nonneg
        (mul_nonneg (by positivity : 0 ≤ 2 * δ) (by linarith : 0 ≤ 1 / 2 - δ))
        (hcos_ge0 ((lam₂ - lam₃) * (Real.pi / lam₂)))
      have hge : 1 - 2 * δ ≤ dist ψ₀ (x (Real.pi / lam₂)) ^ 2 := by
        rw [hdist_sq, hlam2_pi, Real.cos_pi]; linarith
      have h2d : (2 * ε) ^ 2 ≤ 1 - 2 * δ := by dsimp only [δ]; linarith
      linarith
    exact le_of_sq_le_sq_nonneg dist_nonneg hsq
  have hfin2 : HasFiniteExitTime x ψ₀ (2 * ε) :=
    ⟨Real.pi / lam₂, div_pos Real.pi_pos hlam₂, hpi2_mem⟩
  have hexit2_ge : 2 * ε / lam₂ ≤ exitTime x ψ₀ (2 * ε) := by
    by_contra! hlt
    have hexit2_nn : 0 ≤ exitTime x ψ₀ (2 * ε) := exitTime_nonneg x ψ₀ (2 * ε)
    have hdeq : dist ψ₀ (x (exitTime x ψ₀ (2 * ε))) = 2 * ε :=
      dist_exitTime_eq hcont hx0 (by positivity) hfin2
    let ht := exitTime x ψ₀ (2 * ε)
    have hcos_bd := one_sub_cos_le_sq_div_two (lam₂ * ht)
    have hcos3_bd : 1 - Real.cos (lam₃ * ht) ≤ 2 := by linarith [Real.neg_one_le_cos (lam₃ * ht)]
    have hcos23_bd : 1 - Real.cos ((lam₂ - lam₃) * ht) ≤ 2 := by
      linarith [Real.neg_one_le_cos ((lam₂ - lam₃) * ht)]
    have hlam2_ht_lt : (lam₂ * ht) ^ 2 < (2 * ε) ^ 2 := by
      have hmul : lam₂ * ht < 2 * ε := by
        have := mul_lt_mul_of_pos_left hlt hlam₂
        rwa [mul_div_cancel₀ _ hlam₂.ne'] at this
      exact pow_lt_pow_left₀ hmul (mul_nonneg hlam₂.le hexit2_nn) (by decide : 2 ≠ 0)
    have hsq_lt : dist ψ₀ (x ht) ^ 2 < (2 * ε) ^ 2 := by
      rw [hdist_sq]
      have h1 : (1 / 2 - δ) * (1 - Real.cos (lam₂ * ht)) ≤ (1 / 2) * ((lam₂ * ht) ^ 2 / 2) :=
        mul_le_mul (by linarith) hcos_bd (hcos_ge0 _) (by norm_num)
      have h2 : δ * (1 - Real.cos (lam₃ * ht)) ≤ 2 * δ := by
        calc
          δ * (1 - Real.cos (lam₃ * ht)) ≤ δ * 2 := mul_le_mul_of_nonneg_left hcos3_bd hδ0
          _ = 2 * δ := by ring
      have h3 : 2 * δ * (1 / 2 - δ) * (1 - Real.cos ((lam₂ - lam₃) * ht)) ≤
          4 * δ * (1 / 2 - δ) := by
        calc
          2 * δ * (1 / 2 - δ) * (1 - Real.cos ((lam₂ - lam₃) * ht))
              ≤ 2 * δ * (1 / 2 - δ) * 2 :=
                mul_le_mul_of_nonneg_left hcos23_bd
                  (mul_nonneg (by positivity : 0 ≤ 2 * δ) (by linarith : 0 ≤ 1 / 2 - δ))
          _ = 4 * δ * (1 / 2 - δ) := by ring
      have h23 : 2 * δ + 4 * δ * (1 / 2 - δ) ≤ 3 * ε ^ 2 := by
        have h4 : 2 * δ + 4 * δ * (1 / 2 - δ) ≤ 4 * δ := by linarith [sq_nonneg δ]
        have h4d : 4 * δ = 3 * ε ^ 2 := by dsimp only [δ]; ring
        linarith
      linarith
    rw [hdeq] at hsq_lt
    exact lt_irrefl _ hsq_lt
  have hslow_sep : ∀ t ∈ Set.Icc (Real.pi / (2 * lam₂)) (3 * Real.pi / (2 * lam₂)),
      ε < dist ψ₀ (x t) := fun t ht ↦ by
    have hlo : Real.pi / 2 ≤ lam₂ * t := by
      have := mul_le_mul_of_nonneg_left ht.1 hlam₂.le
      rwa [show lam₂ * (Real.pi / (2 * lam₂)) = Real.pi / 2 by field_simp [hlam₂.ne']] at this
    have hhi : lam₂ * t ≤ 3 * Real.pi / 2 := by
      have := mul_le_mul_of_nonneg_left ht.2 hlam₂.le
      rwa [show lam₂ * (3 * Real.pi / (2 * lam₂)) = 3 * Real.pi / 2 by
        field_simp [hlam₂.ne']] at this
    have hcos_np : Real.cos (lam₂ * t) ≤ 0 := cos_nonpos_of_mem_Icc_pi_div_two hlo hhi
    have ht2 := mul_nonneg hδ0 (hcos_ge0 (lam₃ * t))
    have ht3 := mul_nonneg
      (mul_nonneg (by positivity : 0 ≤ 2 * δ) (by linarith : 0 ≤ 1 / 2 - δ))
      (hcos_ge0 ((lam₂ - lam₃) * t))
    have hsq_ge : 1 / 2 - δ ≤ dist ψ₀ (x t) ^ 2 := by
      rw [hdist_sq]
      have h1 : 1 / 2 - δ ≤ (1 / 2 - δ) * (1 - Real.cos (lam₂ * t)) :=
        le_mul_of_one_le_right (by linarith) (by linarith)
      linarith
    have hsq_gt : ε ^ 2 < 1 / 2 - δ := by dsimp only [δ]; linarith
    have hdist_gt : ε ^ 2 < dist ψ₀ (x t) ^ 2 := by linarith
    exact lt_of_sq_lt_sq_nonneg dist_nonneg hdist_gt
  exact ⟨effectiveSupport_twoTimescaleQutrit_eq_two δ hδ0 hδlt,
    hfin, hexit_ge, hexit_le, hrec_le, hfin2, hexit2_ge, hslow_sep⟩

/-- Slow-recurrence separation theorem (, `PRL_appendix.tex:204-206`):
for any `0 < ε < 1 / 4`, `0 < lam₃`, and factor `M : ℝ`, choosing `lam₂ > 0` sufficiently small
makes the recurrence-free slow interval `[t_lo, t_hi]` have duration
`t_hi - t_lo > M * exitTime x ψ₀ ε`, while `effectiveSupport a δ = 2`,
`1 / lam₃ ≤ exitTime x ψ₀ ε ≤ π / lam₃`, `recTime x ψ₀ ε ≤ 2 * π / lam₃ < t_lo`, and
`∀ t ∈ [t_lo, t_hi], ε < dist ψ₀ (x t)`. -/
theorem exists_twoTimescaleQutrit_slow_recurrence_gap {ε lam₃ : ℝ}
    (hε0 : 0 < ε) (hε_hi : ε < 1 / 4) (hlam₃ : 0 < lam₃) (M : ℝ) :
    let δ : ℝ := (3 / 4 : ℝ) * ε ^ 2
    let hδ0 : 0 ≤ δ := by positivity
    let hδ1 : δ ≤ 1 / 2 := by dsimp only [δ]; nlinarith
    let a := twoTimescaleQutrit δ hδ0 hδ1
    let ψ₀ : PureState 3 := ⟨a, isPureStateVec_twoTimescaleQutrit δ hδ0 hδ1⟩
    ∃ lam₂ : ℝ, 0 < lam₂ ∧
      let lam : Fin 3 → ℝ := ![0, lam₂, lam₃]
      let x : ℝ → PureState 3 := fun t ↦ eigenEvolvePureState lam t ψ₀
      let t_lo : ℝ := Real.pi / (2 * lam₂)
      let t_hi : ℝ := 3 * Real.pi / (2 * lam₂)
      effectiveSupport a δ = 2 ∧
      1 / lam₃ ≤ exitTime x ψ₀ ε ∧
      exitTime x ψ₀ ε ≤ Real.pi / lam₃ ∧
      recTime x ψ₀ ε ≤ 2 * Real.pi / lam₃ ∧
      recTime x ψ₀ ε < t_lo ∧
      M * exitTime x ψ₀ ε < t_hi - t_lo ∧
      ∀ t ∈ Set.Icc t_lo t_hi, ε < dist ψ₀ (x t) := by
  intro δ hδ0 hδ1 a ψ₀
  let K : ℝ := max (|M| + 1) (4 * Real.pi / ε)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let lam₂ : ℝ := lam₃ / (2 * K)
  have hlam₂_pos : 0 < lam₂ := div_pos hlam₃ (by positivity)
  have hsep : lam₂ ≤ ε * lam₃ / (4 * Real.pi) := by
    have hK_ge : 4 * Real.pi / ε ≤ K := le_max_right _ _
    have h2K : 4 * Real.pi / ε ≤ 2 * K := by linarith
    calc
      lam₂ = lam₃ / (2 * K) := rfl
      _ ≤ lam₃ / (4 * Real.pi / ε) := div_le_div_of_nonneg_left hlam₃.le (by positivity) h2K
      _ = ε * lam₃ / (4 * Real.pi) := by field_simp [Real.pi_pos.ne', hε0.ne']
  obtain ⟨hsupp, _, hexit_ge, hexit_le, hrec_le, _, _, hsep_int⟩ :=
    twoTimescaleQutrit_fast_and_slow_regimes hε0 hε_hi hlam₂_pos hlam₃ hsep
  refine ⟨lam₂, hlam₂_pos, hsupp, hexit_ge, hexit_le, hrec_le, ?_, ?_, hsep_int⟩
  · have hK_ge4 : 4 ≤ K := by
      have : 4 * Real.pi / ε ≥ 4 * 2 / (1 / 4) := by
        have hpi : 2 ≤ Real.pi := Real.two_le_pi
        rw [ge_iff_le, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 4) hε0]
        nlinarith
      linarith [le_max_right (|M| + 1) (4 * Real.pi / ε)]
    have hrec_lt : 2 * Real.pi / lam₃ < Real.pi / (2 * lam₂) := by
      rw [show Real.pi / (2 * lam₂) = K * Real.pi / lam₃ by
        dsimp [lam₂]; field_simp [hlam₃.ne', hK_pos.ne']]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) Real.pi_pos) hlam₃
    exact hrec_le.trans_lt hrec_lt
  · have hM_lt : M < K := lt_of_le_of_lt (le_abs_self M)
      (lt_of_lt_of_le (lt_add_one |M|) (le_max_left _ _))
    have hsub : 3 * Real.pi / (2 * lam₂) - Real.pi / (2 * lam₂) = Real.pi / lam₂ := by ring
    have hexit_nn : 0 ≤ exitTime (fun t ↦ eigenEvolvePureState ![0, lam₂, lam₃] t ψ₀) ψ₀ ε :=
      exitTime_nonneg _ _ _
    have hprod_le : M * exitTime (fun t ↦ eigenEvolvePureState ![0, lam₂, lam₃] t ψ₀) ψ₀ ε ≤
        |M| * (Real.pi / lam₃) := by
      calc
        M * exitTime (fun t ↦ eigenEvolvePureState ![0, lam₂, lam₃] t ψ₀) ψ₀ ε
            ≤ |M| * exitTime (fun t ↦ eigenEvolvePureState ![0, lam₂, lam₃] t ψ₀) ψ₀ ε :=
              mul_le_mul_of_nonneg_right (le_abs_self M) hexit_nn
        _ ≤ |M| * (Real.pi / lam₃) := mul_le_mul_of_nonneg_left hexit_le (abs_nonneg M)
    have hgap_lt : |M| * (Real.pi / lam₃) < Real.pi / lam₂ := by
      rw [show Real.pi / lam₂ = (2 * K) * (Real.pi / lam₃) by
        dsimp [lam₂]; field_simp [hlam₃.ne', hK_pos.ne']]
      have hlt_K : |M| < 2 * K := by linarith [le_max_left (|M| + 1) (4 * Real.pi / ε)]
      exact mul_lt_mul_of_pos_right hlt_K (div_pos Real.pi_pos hlam₃)
    linarith

end EffectiveSupportRemarks

end Papers.arxiv_2601_10409

end
