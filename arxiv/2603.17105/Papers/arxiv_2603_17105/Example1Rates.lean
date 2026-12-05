module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Dumitru, Laurentiu Leustean,
   "Quantitative asymptotic regularity and $T$-asymptotic regularity for the inexact generalized
   Halpern iteration", arXiv:2603.17105v2, https://arxiv.org/abs/2603.17105v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17105.Example1
public import Papers.arxiv_2603_17105.MainTheorems

import Mathlib.Tactic.Positivity

/-!
# Example 1: Exponential, Polynomial, and Quadratic Regularity Rates

This module formalizes the quantitative asymptotic regularity and $T$-asymptotic regularity
rates for Example 1 (Subsection 5.1) of Dumitru and Leu\c{s}tean (`arXiv:2603.17105v2`, updated
`2026-07-15`):

* Uniform constant `ex1Const` (`K_p = \lceil 2 K_p^0 \rceil + 2 \lceil \|r^*\| \rceil + 1`,
  Equation (16)) and perturbation modulus `ex1Chi` (Equation (17)).
* Proposition 5.3: exponential rates `ex1Phi` and `ex1Psi` under `(Q1 \delta_n)`.
* Proposition 5.4: polynomial rates `ex1PhiStar` and `ex1PsiStar` under `(Q1^* \delta_n)`.
* Quadratic rates `ex1_kanzowShehu_rates` for the Kanzow--Shehu iteration (`\rho = 0`,
  `f = \mathrm{const}\ u`), and Corollary 5.5 (`ex1TildePhi`, `ex1TildePsi`,
  `ex1_kanzowShehu_exact_rates`) when additionally `r^* = 0`.

## Main declarations

* `Papers.arxiv_2603_17105.ex1Const`, `Papers.arxiv_2603_17105.ex1Const_def`,
  `Papers.arxiv_2603_17105.ex1Const_eq`.
* `Papers.arxiv_2603_17105.ex1Chi`, `Papers.arxiv_2603_17105.ex1Chi_def`,
  `Papers.arxiv_2603_17105.ex1Phi`, `Papers.arxiv_2603_17105.ex1Phi_def`,
  `Papers.arxiv_2603_17105.ex1Psi`, `Papers.arxiv_2603_17105.ex1Psi_def`.
* `Papers.arxiv_2603_17105.ex1PhiStar`, `Papers.arxiv_2603_17105.ex1PhiStar_def`,
  `Papers.arxiv_2603_17105.ex1PsiStar`, `Papers.arxiv_2603_17105.ex1PsiStar_def`.
* `Papers.arxiv_2603_17105.ex1TildePhi`, `Papers.arxiv_2603_17105.ex1TildePhi_def`,
  `Papers.arxiv_2603_17105.ex1TildePsi`, `Papers.arxiv_2603_17105.ex1TildePsi_def`.
* `Papers.arxiv_2603_17105.ex1_asymptoticRegularity_rate_Q1`,
  `Papers.arxiv_2603_17105.ex1_tAsymptoticRegularity_rate_Q1`.
* `Papers.arxiv_2603_17105.ex1_asymptoticRegularity_rate_Q1s`,
  `Papers.arxiv_2603_17105.ex1_tAsymptoticRegularity_rate_Q1s`.
* `Papers.arxiv_2603_17105.ex1_kanzowShehu_rates`,
  `Papers.arxiv_2603_17105.ex1_kanzowShehu_exact_rates`.

## Source correspondence

Corresponds to `Dumitru+Leustean-main.tex`, Subsection 5.1 (`arXiv:2603.17105v2`, updated
`2026-07-15`): Equations (16)–(17), Propositions 5.3 and 5.4, Kanzow--Shehu quadratic
specialization, and Corollary 5.5.
-/

public section

namespace Papers.arxiv_2603_17105

/-! ### 1. Explicit Constants and Rate Constructors for Example 1 -/

section RateDefinitions

/-- Constant `K_p = ⌈2 K_p^0⌉₊ + 2 ⌈‖r^*‖⌉₊ + 1` for Example 1 (`\eqref{def-ex1-Kp}`). -/
@[expose]
noncomputable def ex1Const {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ)
    (x₀ p rStar : X) : ℕ :=
  halpernConst f ρ x₀ p 0 (2 * Nat.ceil ‖rStar‖)

/-- Definitional expansion of `ex1Const`. -/
theorem ex1Const_def {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ) (x₀ p rStar : X) :
    ex1Const f ρ x₀ p rStar = halpernConst f ρ x₀ p 0 (2 * Nat.ceil ‖rStar‖) :=
  rfl

/-- Explicit ceiling formula `\eqref{def-ex1-Kp}` for `ex1Const`. -/
theorem ex1Const_eq {X : Type*} [NormedAddCommGroup X] (f : X → X) (ρ : ℝ) (x₀ p rStar : X) :
    ex1Const f ρ x₀ p rStar =
      Nat.ceil (2 * halpernBoundZero f ρ x₀ p) + 2 * Nat.ceil ‖rStar‖ + 1 := by
  rw [ex1Const_def, halpernConst_def, Nat.cast_zero, add_zero]

/-- Combined perturbation Cauchy modulus `χ(k)` for Example 1 (`\eqref{def-ex1-chi}`). -/
@[expose]
noncomputable def ex1Chi (Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) : ℕ :=
  max (Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1))
    (Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1))))

/-- Definitional expansion of `ex1Chi`. -/
theorem ex1Chi_def (Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1Chi Kp lam rStarNorm k =
      max (Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1))
        (Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1)))) :=
  rfl

/-- Evaluation formula for `ex1Chi`. -/
@[simp, grind =] theorem ex1Chi_apply (Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1Chi Kp lam rStarNorm k =
      max (Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1))
        (Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1)))) := rfl

/-- Exponential rate of asymptotic regularity `Φ(k)` for Example 1 (`\label{prop1-ex1-1}`). -/
@[expose]
noncomputable def ex1Phi (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil ((J : ℝ) * Real.exp
    (((Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * k + 1) : ℝ) + 1 +
      (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1 : ℕ) : ℝ))) -
    J

/-- Definitional expansion of `ex1Phi`. -/
theorem ex1Phi_def (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1Phi ρ J Kp lam rStarNorm k =
      Nat.ceil ((J : ℝ) * Real.exp
        (((Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1 : ℕ) : ℝ))) -
        J := rfl

/-- Evaluation formula for `ex1Phi`. -/
@[simp, grind =] theorem ex1Phi_apply (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1Phi ρ J Kp lam rStarNorm k =
      Nat.ceil ((J : ℝ) * Real.exp
        (((Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * k + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * ((k : ℝ) + 1))) : ℝ)) / (1 - ρ)) + 1 : ℕ) : ℝ))) -
        J := rfl

/-- Exponential rate of `T`-asymptotic regularity `Ψ(k)` for Example 1 (`\label{prop1-ex1-1}`). -/
@[expose]
noncomputable def ex1Psi (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) : ℕ :=
  max (ex1Phi ρ J Kp lam rStarNorm (3 * k + 2))
    (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1)

/-- Definitional expansion of `ex1Psi`. -/
theorem ex1Psi_def (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1Psi ρ J Kp lam rStarNorm k =
      max (ex1Phi ρ J Kp lam rStarNorm (3 * k + 2))
        (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) := rfl

/-- Evaluation formula for `ex1Psi`. -/
@[simp, grind =] theorem ex1Psi_apply (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1Psi ρ J Kp lam rStarNorm k =
      max (ex1Phi ρ J Kp lam rStarNorm (3 * k + 2))
        (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) := rfl

/-- Polynomial rate of asymptotic regularity `Φ^*(k)` for Example 1 (`\label{prop1-ex1-2}`). -/
@[expose]
noncomputable def ex1PhiStar (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) : ℕ :=
  Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
    ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) - J

/-- Definitional expansion of `ex1PhiStar`. -/
theorem ex1PhiStar_def (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1PhiStar ρ J Kp lam rStarNorm k =
      Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
        ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) - J := rfl

/-- Evaluation formula for `ex1PhiStar`. -/
@[simp, grind =] theorem ex1PhiStar_apply (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1PhiStar ρ J Kp lam rStarNorm k =
      Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * k + 1) : ℝ) + (J : ℝ) + 2) *
        ((4 * (Kp : ℝ) * ((k : ℝ) + 1)) ^ (1 / (1 - ρ)))) - J := rfl

/-- Polynomial rate of `T`-asymptotic regularity `Ψ^*(k)` for Example 1 (`\label{prop1-ex1-2}`). -/
@[expose]
noncomputable def ex1PsiStar (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) : ℕ :=
  max (ex1PhiStar ρ J Kp lam rStarNorm (3 * k + 2))
    (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1)

/-- Definitional expansion of `ex1PsiStar`. -/
theorem ex1PsiStar_def (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1PsiStar ρ J Kp lam rStarNorm k =
      max (ex1PhiStar ρ J Kp lam rStarNorm (3 * k + 2))
        (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) := rfl

/-- Evaluation formula for `ex1PsiStar`. -/
@[simp, grind =] theorem ex1PsiStar_apply (ρ : ℝ) (J Kp : ℕ) (lam rStarNorm : ℝ) (k : ℕ) :
    ex1PsiStar ρ J Kp lam rStarNorm k =
      max (ex1PhiStar ρ J Kp lam rStarNorm (3 * k + 2))
        (Nat.ceil (3 * rStarNorm * ((k : ℝ) + 1)) + 1) := rfl

/-- Quadratic rate of asymptotic regularity `Φ̃(k)` for the exact Kanzow--Shehu specialization of
Example 1 (`\label{cor-ex1-rrhozero}`). -/
@[expose]
noncomputable def ex1TildePhi (J Kp : ℕ) (lam : ℝ) (k : ℕ) : ℕ :=
  4 * Kp * Nat.ceil (12 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) * (k + 1) +
    48 * Kp ^ 2 * (k + 1) ^ 2 + 4 * Kp * (J + 2) * (k + 1) - J

/-- Definitional expansion of `ex1TildePhi`. -/
theorem ex1TildePhi_def (J Kp : ℕ) (lam : ℝ) (k : ℕ) :
    ex1TildePhi J Kp lam k =
      4 * Kp * Nat.ceil (12 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) * (k + 1) +
        48 * Kp ^ 2 * (k + 1) ^ 2 + 4 * Kp * (J + 2) * (k + 1) - J := rfl

/-- Evaluation formula for `ex1TildePhi`. -/
@[simp, grind =] theorem ex1TildePhi_apply (J Kp : ℕ) (lam : ℝ) (k : ℕ) :
    ex1TildePhi J Kp lam k =
      4 * Kp * Nat.ceil (12 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) * (k + 1) +
        48 * Kp ^ 2 * (k + 1) ^ 2 + 4 * Kp * (J + 2) * (k + 1) - J := rfl

/-- Quadratic rate of `T`-asymptotic regularity `Ψ̃(k) = Φ̃(3k + 2)` for the exact Kanzow--Shehu
specialization of Example 1 (`\label{cor-ex1-rrhozero}`). -/
@[expose]
noncomputable def ex1TildePsi (J Kp : ℕ) (lam : ℝ) (k : ℕ) : ℕ :=
  ex1TildePhi J Kp lam (3 * k + 2)

/-- Definitional expansion of `ex1TildePsi`. -/
theorem ex1TildePsi_def (J Kp : ℕ) (lam : ℝ) (k : ℕ) :
    ex1TildePsi J Kp lam k = ex1TildePhi J Kp lam (3 * k + 2) := rfl

/-- Evaluation formula for `ex1TildePsi`. -/
@[simp, grind =] theorem ex1TildePsi_apply (J Kp : ℕ) (lam : ℝ) (k : ℕ) :
    ex1TildePsi J Kp lam k = ex1TildePhi J Kp lam (3 * k + 2) := rfl

end RateDefinitions

/-! ### 2. Rate Comparison Helpers -/

section RateHelpers

private lemma isRateOfConvergence_mono {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} {l : X}
    {φ ψ : ℕ → ℕ} (hφ : IsRateOfConvergence x l φ) (hφψ : ∀ k, φ k ≤ ψ k) :
    IsRateOfConvergence x l ψ :=
  fun k n hn ↦ hφ k n ((hφψ k).trans hn)

private lemma isRateOfAsymptoticRegularity_mono {X : Type*} [NormedAddCommGroup X]
    {x : ℕ → X} {φ ψ : ℕ → ℕ} (hφ : IsRateOfAsymptoticRegularity x φ)
    (hφψ : ∀ k, φ k ≤ ψ k) :
    IsRateOfAsymptoticRegularity x ψ :=
  isRateOfAsymptoticRegularity_iff_norm_sub.mpr
    (isRateOfConvergence_mono (isRateOfAsymptoticRegularity_iff_norm_sub.mp hφ) hφψ)

private lemma ex1Chi_mono (Kp : ℕ) {lam rStarNorm : ℝ} (hlam₀ : 0 ≤ lam) (hr : 0 ≤ rStarNorm) :
    Monotone (ex1Chi Kp lam rStarNorm) := by
  intro a b hab
  have hab_r : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hab
  refine max_le (le_max_of_le_left ?_) (le_max_of_le_right ?_)
  · refine add_le_add (Nat.ceil_mono ?_) (Nat.mul_le_mul_left _ (Nat.succ_le_succ hab))
    exact mul_le_mul_of_nonneg_left hab_r (by positivity)
  · refine Nat.ceil_mono (Real.sqrt_le_sqrt ?_)
    exact mul_le_mul_of_nonneg_left hab_r (by positivity)

private lemma nat_sub_one_cast_add_one {n : ℕ} (hn : 1 ≤ n) :
    ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
  exact_mod_cast Nat.sub_add_cancel hn

private lemma halpernChi_ex1_le (Kp : ℕ) (hKp : 1 ≤ Kp) (lam rStarNorm : ℝ) (k : ℕ) :
    halpernChi Kp (fun m ↦ m + 1)
        (fun m ↦ Nat.ceil (lam * ((m : ℝ) + 1)))
        (fun m ↦ Nat.ceil ((lam + 1) * ((m : ℝ) + 1)))
        (fun m ↦ Nat.ceil (Real.sqrt (rStarNorm * ((m : ℝ) + 1)))) k ≤
      ex1Chi Kp lam rStarNorm k := by
  rw [halpernChi_apply, ex1Chi_apply]
  have h6' : 1 ≤ 6 * Kp * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKp) (Nat.succ_pos k)
  have hnat_r : ((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1 = 6 * (Kp : ℝ) * ((k : ℝ) + 1) := by
    rw [nat_sub_one_cast_add_one h6']; push_cast; ring
  have hσ₂ : (6 * Kp * (k + 1) - 1) + 1 ≤
      Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1) := by
    rw [Nat.sub_add_cancel h6']; exact Nat.le_add_left _ _
  have hθ₁ : Nat.ceil (lam * (((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1)) ≤
      Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1) := by
    rw [hnat_r,
      show lam * (6 * (Kp : ℝ) * ((k : ℝ) + 1)) = 6 * lam * (Kp : ℝ) * ((k : ℝ) + 1) by ring]
    exact Nat.le_add_right _ _
  have hγ₁ : Nat.ceil ((lam + 1) * (((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1)) ≤
      Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1) := by
    rw [hnat_r, show (lam + 1) * (6 * (Kp : ℝ) * ((k : ℝ) + 1)) =
      6 * lam * (Kp : ℝ) * ((k : ℝ) + 1) + ((6 * Kp * (k + 1) : ℕ) : ℝ) by push_cast; ring]
    refine (Nat.ceil_add_le _ _).trans ?_; rw [Nat.ceil_natCast]
  have hlam₁ : Nat.ceil (Real.sqrt (rStarNorm * (((2 * k + 1 : ℕ) : ℝ) + 1))) ≤
      Nat.ceil (Real.sqrt (2 * rStarNorm * ((k : ℝ) + 1))) := by
    refine Nat.ceil_mono (le_of_eq (congrArg Real.sqrt ?_)); push_cast; ring
  exact max_le (hσ₂.trans (le_max_left _ _))
    (max_le (hθ₁.trans (le_max_left _ _))
      (max_le (hγ₁.trans (le_max_left _ _)) (hlam₁.trans (le_max_right _ _))))

private lemma one_le_four_mul_rpow {ρ : ℝ} {Kp : ℕ} (hρ₁ : ρ < 1) (hKp : 1 ≤ Kp) (m : ℕ) :
    (1 : ℝ) ≤ (4 * (Kp : ℝ) * ((m : ℝ) + 1)) ^ (1 / (1 - ρ)) := by
  have h1 : (1 : ℝ) ≤ 4 * (Kp : ℝ) * ((m : ℝ) + 1) := by
    have : (1 : ℝ) ≤ (Kp : ℝ) := by exact_mod_cast hKp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact Real.one_le_rpow h1 (div_nonneg zero_le_one (sub_pos.mpr hρ₁).le)

private lemma ex1_halpernPhi_le {ρ lam rStarNorm : ℝ} {J Kp : ℕ} (hρ₁ : ρ < 1) (hKp : 1 ≤ Kp)
    (m : ℕ) :
    halpernPhi ρ Kp
        (fun n ↦ Nat.ceil ((J : ℝ) * Real.exp (n : ℝ)) - J)
        (fun i ↦ i + 1)
        (fun i ↦ Nat.ceil (lam * ((i : ℝ) + 1)))
        (fun i ↦ Nat.ceil ((lam + 1) * ((i : ℝ) + 1)))
        (fun i ↦ Nat.ceil (Real.sqrt (rStarNorm * ((i : ℝ) + 1)))) m ≤
      ex1Phi ρ J Kp lam rStarNorm m := by
  rw [halpernPhi_apply, congrFun (maxPrefix_eq_self_of_mono (monotone_ceil_mul_exp_sub J)) _,
    ex1Phi_apply]
  refine Nat.sub_le_sub_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.ceil_mono ?_) 1)))
    (Nat.cast_nonneg J))) J
  refine div_le_div_of_nonneg_right ?_ (sub_pos.mpr hρ₁).le
  have hchi_r : (halpernChi Kp (fun i ↦ i + 1) (fun i ↦ Nat.ceil (lam * ((i : ℝ) + 1)))
      (fun i ↦ Nat.ceil ((lam + 1) * ((i : ℝ) + 1)))
      (fun i ↦ Nat.ceil (Real.sqrt (rStarNorm * ((i : ℝ) + 1)))) (2 * m + 1) : ℝ) ≤
      (ex1Chi Kp lam rStarNorm (2 * m + 1) : ℝ) := by
    exact_mod_cast halpernChi_ex1_le Kp hKp lam rStarNorm (2 * m + 1)
  linarith

private lemma ex1_halpernPhiStar_le {ρ lam rStarNorm : ℝ} {J Kp : ℕ} (hρ₁ : ρ < 1) (hKp : 1 ≤ Kp)
    (m : ℕ) :
    halpernPhiStar Kp
        (fun i r ↦ Nat.ceil (((i : ℝ) + (J : ℝ) + 1) * ((r : ℝ) + 1) ^ (1 / (1 - ρ))) - J - 1)
        (fun i ↦ i + 1)
        (fun i ↦ Nat.ceil (lam * ((i : ℝ) + 1)))
        (fun i ↦ Nat.ceil ((lam + 1) * ((i : ℝ) + 1)))
        (fun i ↦ Nat.ceil (Real.sqrt (rStarNorm * ((i : ℝ) + 1)))) m ≤
      ex1PhiStar ρ J Kp lam rStarNorm m := by
  rw [halpernPhiStar_apply, ex1PhiStar_apply]
  have h4k_1 : 1 ≤ 4 * Kp * (m + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKp) (Nat.succ_pos m)
  have h4k_cast : ((4 * Kp * (m + 1) - 1 : ℕ) : ℝ) + 1 = 4 * (Kp : ℝ) * ((m : ℝ) + 1) := by
    rw [nat_sub_one_cast_add_one h4k_1]; push_cast; ring
  rw [h4k_cast]
  set c0 := halpernChi Kp (fun i ↦ i + 1) (fun i ↦ Nat.ceil (lam * ((i : ℝ) + 1)))
    (fun i ↦ Nat.ceil ((lam + 1) * ((i : ℝ) + 1)))
    (fun i ↦ Nat.ceil (Real.sqrt (rStarNorm * ((i : ℝ) + 1)))) (2 * m + 1)
  have hchi : c0 ≤ ex1Chi Kp lam rStarNorm (2 * m + 1) :=
    halpernChi_ex1_le Kp hKp lam rStarNorm (2 * m + 1)
  have hrpow := one_le_four_mul_rpow hρ₁ hKp m
  have hceil_ge_J1 : J + 1 ≤ Nat.ceil
      ((((c0 + 1 : ℕ) : ℝ) + (J : ℝ) + 1) * ((4 * (Kp : ℝ) * ((m : ℝ) + 1)) ^ (1 / (1 - ρ)))) := by
    have hleft : ((J + 1 : ℕ) : ℝ) ≤ (((c0 + 1 : ℕ) : ℝ) + (J : ℝ) + 1) := by push_cast; linarith
    exact Nat.cast_le.mp
      ((hleft.trans (le_mul_of_one_le_right (by positivity) hrpow)).trans (Nat.le_ceil _))
  have hmono_ceil : Nat.ceil
      ((((c0 + 1 : ℕ) : ℝ) + (J : ℝ) + 1) * ((4 * (Kp : ℝ) * ((m : ℝ) + 1)) ^ (1 / (1 - ρ)))) ≤
      Nat.ceil (((ex1Chi Kp lam rStarNorm (2 * m + 1) : ℝ) + (J : ℝ) + 2) *
        ((4 * (Kp : ℝ) * ((m : ℝ) + 1)) ^ (1 / (1 - ρ)))) := by
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
    push_cast
    have : (c0 : ℝ) ≤ (ex1Chi Kp lam rStarNorm (2 * m + 1) : ℝ) := by exact_mod_cast hchi
    linarith
  omega

private lemma ex1_gamma2_le_ex1Chi {lam rStarNorm : ℝ} {Kp : ℕ} (hKp : 1 ≤ Kp) (hlam₀ : 0 ≤ lam)
    (hr : 0 ≤ rStarNorm) (k : ℕ) :
    Nat.ceil ((lam + 1) * (((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1)) ≤
      ex1Chi Kp lam rStarNorm (2 * (3 * k + 2) + 1) := by
  have h6' : 1 ≤ 6 * Kp * (k + 1) := Nat.mul_pos (Nat.mul_pos (by omega) hKp) (Nat.succ_pos k)
  have hnat : ((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1 = 6 * (Kp : ℝ) * ((k : ℝ) + 1) := by
    rw [nat_sub_one_cast_add_one h6']; push_cast; ring
  calc
    Nat.ceil ((lam + 1) * (((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1))
      = Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1) + ((6 * Kp * (k + 1) : ℕ) : ℝ)) := by
          rw [hnat]; congr 1; push_cast; ring
    _ ≤ Nat.ceil (6 * lam * (Kp : ℝ) * ((k : ℝ) + 1)) + 6 * Kp * (k + 1) := by
          refine (Nat.ceil_add_le _ _).trans ?_; rw [Nat.ceil_natCast]
    _ ≤ ex1Chi Kp lam rStarNorm k := by rw [ex1Chi_apply]; exact le_max_left _ _
    _ ≤ ex1Chi Kp lam rStarNorm (2 * (3 * k + 2) + 1) := ex1Chi_mono Kp hlam₀ hr (by omega)

end RateHelpers

/-! ### 3. Main Rate Theorems for Example 1 (`\label{prop1-ex1-1}`, `\label{prop1-ex1-2}`,
and `\label{cor-ex1-rrhozero}`) -/

section MainRates

/-- Exponential rate of asymptotic regularity `ex1Phi` for Example 1 (`\label{prop1-ex1-1}`(i)). -/
theorem ex1_asymptoticRegularity_rate_Q1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ lam : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : 1 ≤ J) (hP : 1 ≤ P) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ (J : ℝ) - 1) :
    IsRateOfAsymptoticRegularity
      (inexactGenHalpern T f (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P rStar) x₀)
      (ex1Phi ρ J (ex1Const f ρ x₀ p rStar) lam ‖rStar‖) := by
  have hrate := inexactGenHalpern_asymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_ex1 hJ hlam₀ hlam₁)
    (ex1_sum_defect_zero hJ lam).1 (ex1_sum_defect_zero hJ lam).2
    (ex1_delta_isRateOfDivergence hJ) (ex1_delta_isSeriesCauchyModulus hJ)
    (ex1_alpha_isSeriesCauchyModulus hJ hlam₀) (ex1_beta_isSeriesCauchyModulus hJ hlam₀)
    (ex1_residual_sub_isSeriesCauchyModulus hP rStar)
    (ex1_residual_series_upperBound hP rStar).1 (ex1_residual_series_upperBound hP rStar).2
  rw [← ex1Const_def] at hrate
  exact isRateOfAsymptoticRegularity_mono hrate fun k ↦
    ex1_halpernPhi_le hρ₁ (halpernConst_ge_one _ _ _ _ _ _) k

/-- Exponential rate of `T`-asymptotic regularity `ex1Psi` for Example 1
(`\label{prop1-ex1-1}`(ii)). -/
theorem ex1_tAsymptoticRegularity_rate_Q1 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ lam : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : 1 ≤ J) (hP : 1 ≤ P) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ (J : ℝ) - 1) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P rStar) x₀ n -
        T (inexactGenHalpern T f (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
          (ex1Residual P rStar) x₀ n)‖) 0
      (ex1Psi ρ J (ex1Const f ρ x₀ p rStar) lam ‖rStar‖) := by
  have hrate := inexactGenHalpern_tAsymptoticRegularity_rate_Q1_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_ex1 hJ hlam₀ hlam₁)
    (ex1_sum_defect_zero hJ lam).1 (ex1_sum_defect_zero hJ lam).2
    (ex1_delta_isRateOfDivergence hJ) (ex1_delta_isSeriesCauchyModulus hJ)
    (ex1_alpha_isSeriesCauchyModulus hJ hlam₀) (ex1_beta_isSeriesCauchyModulus hJ hlam₀)
    (ex1_residual_sub_isSeriesCauchyModulus hP rStar)
    (ex1_residual_series_upperBound hP rStar).1 (ex1_residual_series_upperBound hP rStar).2
    (ex1_beta_isRateOfConvergence hJ hlam₀) (ex1_residual_isSeriesCauchyModulus hP rStar)
  rw [← ex1Const_def] at hrate
  set Kp := ex1Const f ρ x₀ p rStar
  have hKp_pos : 1 ≤ Kp := halpernConst_ge_one _ _ _ _ _ _
  refine isRateOfConvergence_mono hrate fun k ↦ ?_
  rw [halpernPsi_apply, ex1Psi_apply]
  have hphi_le := ex1_halpernPhi_le (J := J) (lam := lam) (rStarNorm := ‖rStar‖) hρ₁ hKp_pos
    (3 * k + 2)
  have hγ₂_le :
      Nat.ceil ((lam + 1) * (((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1)) ≤
        ex1Phi ρ J Kp lam ‖rStar‖ (3 * k + 2) := by
    have hγ_le_χ := ex1_gamma2_le_ex1Chi hKp_pos hlam₀ (norm_nonneg rStar) k
    have harg : ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) ≤
        Nat.ceil (((ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + 1 +
          (Nat.ceil (Real.log (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1))) : ℝ)) /
            (1 - ρ)) + 1 := by
      have hdiv : (ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) ≤
          ((ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + 1 +
            (Nat.ceil (Real.log (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1))) : ℝ)) /
              (1 - ρ) := by
        rw [le_div_iff₀ (sub_pos.mpr hρ₁)]
        nlinarith [hρ₀, Nat.cast_nonneg (α := ℝ) (ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1)),
          Nat.cast_nonneg (α := ℝ)
            (Nat.ceil (Real.log (4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1))))]
      have hceil := Nat.cast_le.mp (hdiv.trans (Nat.le_ceil _))
      omega
    exact hγ_le_χ.trans (harg.trans (le_ceil_mul_exp_sub hJ _))
  have hlam₂_le :
      Nat.ceil (‖rStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1)) + 1 =
        Nat.ceil (3 * ‖rStar‖ * ((k : ℝ) + 1)) + 1 := by congr 2; push_cast; ring
  exact max_le (hphi_le.trans (le_max_left _ _))
    (max_le (hγ₂_le.trans (le_max_left _ _)) (hlam₂_le.le.trans (le_max_right _ _)))

/-- Polynomial rate of asymptotic regularity `ex1PhiStar` for Example 1 (`\label{prop1-ex1-2}`(i)).
-/
theorem ex1_asymptoticRegularity_rate_Q1s {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ lam : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : 1 ≤ J) (hP : 1 ≤ P) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ (J : ℝ) - 1) :
    IsRateOfAsymptoticRegularity
      (inexactGenHalpern T f (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P rStar) x₀)
      (ex1PhiStar ρ J (ex1Const f ρ x₀ p rStar) lam ‖rStar‖) := by
  have hrate := inexactGenHalpern_asymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_ex1 hJ hlam₀ hlam₁)
    (ex1_sum_defect_zero hJ lam).1 (ex1_sum_defect_zero hJ lam).2
    (ex1_delta_isProductDecayModulus hρ₀ hρ₁) (ex1_delta_isSeriesCauchyModulus hJ)
    (ex1_alpha_isSeriesCauchyModulus hJ hlam₀) (ex1_beta_isSeriesCauchyModulus hJ hlam₀)
    (ex1_residual_sub_isSeriesCauchyModulus hP rStar)
    (ex1_residual_series_upperBound hP rStar).1 (ex1_residual_series_upperBound hP rStar).2
  rw [← ex1Const_def] at hrate
  exact isRateOfAsymptoticRegularity_mono hrate fun k ↦
    ex1_halpernPhiStar_le hρ₁ (halpernConst_ge_one _ _ _ _ _ _) k

/-- Polynomial rate of `T`-asymptotic regularity `ex1PsiStar` for Example 1
(`\label{prop1-ex1-2}`(ii)). -/
theorem ex1_tAsymptoticRegularity_rate_Q1s {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T f : X → X} {ρ lam : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hf : ∀ x y : X, ‖f x - f y‖ ≤ ρ * ‖x - y‖)
    (hJ : 1 ≤ J) (hP : 1 ≤ P) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ (J : ℝ) - 1) :
    IsRateOfConvergence
      (fun n ↦ ‖inexactGenHalpern T f (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P rStar) x₀ n -
        T (inexactGenHalpern T f (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
          (ex1Residual P rStar) x₀ n)‖) 0
      (ex1PsiStar ρ J (ex1Const f ρ x₀ p rStar) lam ‖rStar‖) := by
  have hrate := inexactGenHalpern_tAsymptoticRegularity_rate_Q1s_of_bound x₀ hT hp hρ₀ hρ₁ hf
    (isHalpernParam_ex1 hJ hlam₀ hlam₁)
    (ex1_sum_defect_zero hJ lam).1 (ex1_sum_defect_zero hJ lam).2
    (ex1_delta_isProductDecayModulus hρ₀ hρ₁) (ex1_delta_isSeriesCauchyModulus hJ)
    (ex1_alpha_isSeriesCauchyModulus hJ hlam₀) (ex1_beta_isSeriesCauchyModulus hJ hlam₀)
    (ex1_residual_sub_isSeriesCauchyModulus hP rStar)
    (ex1_residual_series_upperBound hP rStar).1 (ex1_residual_series_upperBound hP rStar).2
    (ex1_beta_isRateOfConvergence hJ hlam₀) (ex1_residual_isSeriesCauchyModulus hP rStar)
  rw [← ex1Const_def] at hrate
  set Kp := ex1Const f ρ x₀ p rStar
  have hKp_pos : 1 ≤ Kp := halpernConst_ge_one _ _ _ _ _ _
  refine isRateOfConvergence_mono hrate fun k ↦ ?_
  rw [halpernPsiStar_apply, ex1PsiStar_apply]
  have hphi_le := ex1_halpernPhiStar_le (J := J) (lam := lam) (rStarNorm := ‖rStar‖) hρ₁ hKp_pos
    (3 * k + 2)
  have hγ₂_le :
      Nat.ceil ((lam + 1) * (((6 * Kp * (k + 1) - 1 : ℕ) : ℝ) + 1)) ≤
        ex1PhiStar ρ J Kp lam ‖rStar‖ (3 * k + 2) := by
    have hγ_le_χ := ex1_gamma2_le_ex1Chi hKp_pos hlam₀ (norm_nonneg rStar) k
    rw [ex1PhiStar_apply]
    have hmul : ((ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) + J + 2 : ℕ) : ℝ) ≤
        ((ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + (J : ℝ) + 2) *
          ((4 * (Kp : ℝ) * (((3 * k + 2 : ℕ) : ℝ) + 1)) ^ (1 / (1 - ρ))) := by
      have hleft : ((ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) + J + 2 : ℕ) : ℝ) =
          (ex1Chi Kp lam ‖rStar‖ (2 * (3 * k + 2) + 1) : ℝ) + (J : ℝ) + 2 := by push_cast; ring
      rw [hleft]
      exact le_mul_of_one_le_right (by positivity) (one_le_four_mul_rpow hρ₁ hKp_pos (3 * k + 2))
    have hceil := Nat.cast_le.mp (hmul.trans (Nat.le_ceil _))
    omega
  have hlam₂_le :
      Nat.ceil (‖rStar‖ * (((3 * k + 2 : ℕ) : ℝ) + 1)) + 1 =
        Nat.ceil (3 * ‖rStar‖ * ((k : ℝ) + 1)) + 1 := by congr 2; push_cast; ring
  exact max_le (hphi_le.trans (le_max_left _ _))
    (max_le (hγ₂_le.trans (le_max_left _ _)) (hlam₂_le.le.trans (le_max_right _ _)))

/-- Quadratic rates of ($T$-)asymptotic regularity for the Kanzow--Shehu iteration in Example 1
with residuals (`ρ = 0`, `f = const u`). -/
theorem ex1_kanzowShehu_rates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (u : X) {lam : ℝ} {J P : ℕ} (rStar : X) (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hJ : 1 ≤ J) (hP : 1 ≤ P) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ (J : ℝ) - 1) :
    let Kp := Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 2 * Nat.ceil ‖rStar‖ + 1
    IsRateOfAsymptoticRegularity
      (kanzowShehuIter T u (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P rStar) x₀)
      (ex1PhiStar 0 J Kp lam ‖rStar‖) ∧
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P rStar) x₀ n -
        T (kanzowShehuIter T u (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
          (ex1Residual P rStar) x₀ n)‖) 0
      (ex1PsiStar 0 J Kp lam ‖rStar‖) := by
  have hf : ∀ x y : X, ‖(fun _ ↦ u) x - (fun _ ↦ u) y‖ ≤ (0 : ℝ) * ‖x - y‖ := fun x y ↦ by
    simp only [sub_self, norm_zero, zero_mul, le_refl]
  have hKp : ex1Const (fun _ ↦ u) 0 x₀ p rStar =
      Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 2 * Nat.ceil ‖rStar‖ + 1 := by
    rw [ex1Const_eq, halpernBoundZero_const]
  have h1 :=
    ex1_asymptoticRegularity_rate_Q1s rStar x₀ hT hp le_rfl zero_lt_one hf hJ hP hlam₀ hlam₁
  have h2 :=
    ex1_tAsymptoticRegularity_rate_Q1s rStar x₀ hT hp le_rfl zero_lt_one hf hJ hP hlam₀ hlam₁
  rw [hKp] at h1 h2
  exact ⟨h1, h2⟩

/-- Quadratic rates `ex1TildePhi` and `ex1TildePsi` for the exact Kanzow--Shehu specialization of
Example 1 (`r^* = 0`, `ρ = 0`, `f = const u`, `\label{cor-ex1-rrhozero}`). -/
theorem ex1_kanzowShehu_exact_rates {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : X → X} (u : X) {lam : ℝ} {J P : ℕ} (x₀ : X) {p : X}
    (hT : LipschitzWith 1 T) (hp : Function.IsFixedPt T p)
    (hJ : 1 ≤ J) (hP : 1 ≤ P) (hlam₀ : 0 ≤ lam) (hlam₁ : lam ≤ (J : ℝ) - 1) :
    let Kp := Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1
    IsRateOfAsymptoticRegularity
      (kanzowShehuIter T u (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P (0 : X)) x₀)
      (ex1TildePhi J Kp lam) ∧
    IsRateOfConvergence
      (fun n ↦ ‖kanzowShehuIter T u (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
        (ex1Residual P (0 : X)) x₀ n -
        T (kanzowShehuIter T u (ex1Alpha J lam) (ex1Beta J lam) (ex1Delta J)
          (ex1Residual P (0 : X)) x₀ n)‖) 0
      (ex1TildePsi J Kp lam) := by
  obtain ⟨h1, h2⟩ := ex1_kanzowShehu_rates u (0 : X) x₀ hT hp hJ hP hlam₀ hlam₁
  simp only [norm_zero, Nat.ceil_zero, mul_zero, add_zero] at h1 h2
  set Kp := Nat.ceil (2 * max ‖x₀ - p‖ (max ‖u - p‖ ‖p‖)) + 1
  have hPhi_eq : ∀ k : ℕ, ex1PhiStar 0 J Kp lam 0 k = ex1TildePhi J Kp lam k := by
    intro k
    rw [ex1PhiStar_apply, ex1TildePhi_apply, ex1Chi_apply]
    have hsqrt : Nat.ceil (Real.sqrt (2 * (0 : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 1))) = 0 := by simp
    rw [hsqrt, Nat.max_zero, sub_zero, div_one, Real.rpow_one]
    have harg : 6 * lam * (Kp : ℝ) * (((2 * k + 1 : ℕ) : ℝ) + 1) =
        12 * lam * (Kp : ℝ) * ((k : ℝ) + 1) := by push_cast; ring
    rw [harg]
    set C := Nat.ceil (12 * lam * (Kp : ℝ) * ((k : ℝ) + 1))
    have hnat_prod :
        (((C + 6 * Kp * ((2 * k + 1) + 1) : ℕ) : ℝ) + (J : ℝ) + 2) *
          (4 * (Kp : ℝ) * ((k : ℝ) + 1)) =
        (((4 * Kp * C * (k + 1) + 48 * Kp ^ 2 * (k + 1) ^ 2 +
          4 * Kp * (J + 2) * (k + 1) : ℕ) : ℝ)) := by push_cast; ring
    rw [hnat_prod, Nat.ceil_natCast]
  have hPsi_eq : ∀ k : ℕ, ex1PsiStar 0 J Kp lam 0 k = ex1TildePsi J Kp lam k := by
    intro k
    rw [ex1PsiStar_apply, ex1TildePsi_apply, hPhi_eq (3 * k + 2)]
    have hzero : Nat.ceil (3 * (0 : ℝ) * ((k : ℝ) + 1)) + 1 = 1 := by simp
    rw [hzero, max_eq_left, ex1TildePhi_apply]
    have hKp_pos : 1 ≤ Kp := Nat.le_add_left 1 _
    have h1 : 1 ≤ 4 * Kp * (J + 2) * (3 * k + 2 + 1) - J := by
      have hprod : 4 * 1 * (J + 2) * 3 ≤ 4 * Kp * (J + 2) * (3 * k + 2 + 1) := by gcongr; omega
      dsimp only [Kp] at hprod ⊢
      omega
    exact h1.trans (Nat.sub_le_sub_right (Nat.le_add_left _ _) J)
  exact ⟨isRateOfAsymptoticRegularity_mono h1 fun k ↦ (hPhi_eq k).le,
    isRateOfConvergence_mono h2 fun k ↦ (hPsi_eq k).le⟩

end MainRates

end Papers.arxiv_2603_17105
