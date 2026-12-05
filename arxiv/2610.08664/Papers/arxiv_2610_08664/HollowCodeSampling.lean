module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R. Albrecht, Benjamin Benčina,
   Russell W. F. Lai, "Algorithms for Sampling Self-Orthogonal and Totally Self-Orthogonal Codes
   in Odd Characteristic", arXiv:2610.08664 (v1), https://arxiv.org/abs/2610.08664. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_08664.SampleLCD
public import Papers.arxiv_2610_08664.SelfOrthogonalSampling

import PaperLib.Algebra.BigOperators.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hollow-Code Sampling (`SampleCode`), Failure Bounds, and Equidistribution

Formalizes the algebraic equidistribution and failure-bound core of Section 3.3.4
(`def:algo:samplecode`, `fig:algo:samplecode`, `thm:algo:samplecode` parts 1–3) of
Albrecht–Benčina–Lai (`arXiv:2610.08664v1`, plus `hollow.py` L192–221) under standard Lean axioms.
Conditioned uniformity of `SampleCode` (`thm:algo:samplecode` part 4) and `SampleHollow`
(`def:algo:samplehollow`, `cor:algo:samplehollow`, self-orthogonal/self-dual samplers, and concrete
witnesses) live in `Papers.«arxiv-2610.08664».SampleHollow`:

1. **Direct algebraic hollow square-class equidistribution**: positivity of `hollowTypedMass` and
   `hollowMass`, together with the direct bound
   `|hollowTypedMass 1 - hollowTypedMass (-1)| / hollowMass ≤ 2 * q ^ (-(k - h) / 2)` for
   `h < k`, `2 * k ≤ n`, `3 ≤ q`.
2. **`SampleCode` (`def:algo:samplecode`, `fig:algo:samplecode`)**: two-stage sampler calling
   `retryPMF k (sampleLCD ...)` followed by `h` iterative `retryPMF k (sampleHullTrial ...)`
   extensions and final `GL_k` basis randomization, with full support soundness.
3. **Step probabilities, abort equivalence, and Weierstrass failure bounds**: exact stage-wise
   failure probabilities (`hullTrialNoneProb`, `hullStageNoneProb`), exact abort characterization
   `sampleCode ... none = 1 ↔ 2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`, and explicit
   multiplicative and Weierstrass failure bounds `< 1`.

## Source correspondence

* `self-orthogonal.tex` (`arXiv:2610.08664v1`), `hollow.py`:
  `\label{def:algo:samplecode}`, `\label{fig:algo:samplecode}`, `\label{thm:algo:samplecode}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2610_08664

open Matrix Submodule
open scoped Matrix BigOperators ENNReal NNReal

/-! ### 1. Direct Algebraic Hollow Square-Class Equidistribution -/

section HollowEquidistribution

private lemma sign_pow_pm_one_rat {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    (ε : ℚ) ^ j = 1 ∨ (ε : ℚ) ^ j = -1 := by
  have hsq : ((ε : ℚ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    rcases hε with rfl | rfl <;> norm_num
  exact sq_eq_one_iff.mp hsq

private lemma mul_sign_pow_pm_one_rat {ε χ : ℤ} (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1)
    (j : ℕ) : (χ : ℚ) * (ε : ℚ) ^ j = 1 ∨ (χ : ℚ) * (ε : ℚ) ^ j = -1 := by
  rcases hχ with rfl | rfl <;> rcases sign_pow_pm_one_rat hε j with hs | hs <;> simp [hs]

private lemma pow_three_le_q_pow_rat {q : ℕ} (hq : 3 ≤ q) {m : ℕ} (hm : 1 ≤ m) :
    (3 : ℚ) ≤ (q : ℚ) ^ m := by
  have hq3 : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq
  calc (3 : ℚ) = (3 : ℚ) ^ 1 := (pow_one 3).symm
    _ ≤ (q : ℚ) ^ 1 := pow_le_pow_left₀ (by norm_num) hq3 1
    _ ≤ (q : ℚ) ^ m := pow_le_pow_right₀ (by linarith) hm

private lemma q_pow_add_sign_ge_two {q m : ℕ} {s : ℚ} (hq : 3 ≤ q) (hm : 1 ≤ m)
    (hs : s = 1 ∨ s = -1) : (2 : ℚ) ≤ (q : ℚ) ^ m + s := by
  have hqm := pow_three_le_q_pow_rat hq hm
  rcases hs with rfl | rfl <;> linarith

private lemma hullMassFactor_pos {q n t h ℓ : ℕ} (hq : 3 ≤ q) (hℓ : 1 ≤ ℓ) :
    (0 : ℚ) < Submodule.hullMassFactor q n t h ℓ := by
  rw [Submodule.hullMassFactor_def]
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  refine Finset.prod_pos fun i _ ↦ ?_
  have hexp_num : 1 ≤ n - t - 2 * (i + 1) + ℓ := by omega
  have hnum : (0 : ℚ) < (q : ℚ) ^ (n - t - 2 * (i + 1) + ℓ) - 1 := by
    have := pow_three_le_q_pow_rat hq hexp_num; linarith
  have hden : (0 : ℚ) < (q : ℚ) ^ t * ((q : ℚ) ^ (i + 1) - 1) := by
    have := pow_three_le_q_pow_rat hq (by omega : 1 ≤ i + 1)
    exact mul_pos (pow_pos hq0 t) (by linarith)
  exact div_pos hnum hden

private lemma qBinom_sq_pos_rat' (q : ℕ) {M R : ℕ} (hRM : R ≤ M) :
    (0 : ℚ) < qBinom ((q : ℚ) ^ 2) M R := by
  have hmap : ((qBinom (q ^ 2) M R : ℕ) : ℚ) = qBinom ((q : ℚ) ^ 2) M R := by
    have h := RingHom.map_qBinom (Nat.castRingHom ℚ) (q ^ 2) M R
    change ((qBinom (q ^ 2) M R : ℕ) : ℚ) = qBinom (((q ^ 2 : ℕ) : ℚ)) M R at h
    rwa [Nat.cast_pow] at h
  rw [← hmap]; exact_mod_cast Nat.qBinom_pos (q ^ 2) hRM

/-- When `h = k`, `Submodule.hollowTypedMass q ε n k k (-1) = 0`. -/
theorem hollowTypedMass_selfOrthogonal_neg_one (q : ℕ) (ε : ℤ) (n k : ℕ) :
    Submodule.hollowTypedMass q ε n k k (-1) = 0 := by
  rw [Submodule.hollowTypedMass_def]; dsimp only
  by_cases hk0 : k = 0
  · subst hk0; simp [Submodule.lcdTypedMass_def]
  · simp [hk0, Submodule.lcdTypedMass_def]

/-- Positivity of `Submodule.hollowTypedMass q ε n k h χ` outside the impossible self-dual regime
`2 * k = n ∧ h = k ∧ ε ^ k ≠ 1`. -/
theorem hollowTypedMass_pos {q n k h : ℕ} {ε χ : ℤ} (hq : 3 ≤ q) (hhk : h ≤ k) (hk : 2 * k ≤ n)
    (hε : ε = 1 ∨ ε = -1) (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ ε ^ k ≠ 1)) :
    (0 : ℚ) < Submodule.hollowTypedMass q ε n k h χ := by
  by_cases hh0 : h = 0
  · subst hh0; rw [Submodule.hollowTypedMass_zero_hull]
    exact lcdTypedMass_pos hq hk hε hχ (fun hk0 ↦ hχk hk0.symm)
  · rw [Submodule.hollowTypedMass_def]
    dsimp only; simp only [hh0, ↓reduceIte]
    set t := k - h
    have h2t : 2 * t ≤ n := by omega
    have hlcd := lcdTypedMass_pos hq h2t hε hχ (fun ht0 ↦ hχk (by omega))
    by_cases hodd : (n - t) % 2 = 1
    · simp only [hodd, ↓reduceIte]
      have hfac := hullMassFactor_pos (q := q) (n := n) (t := t) (h := h) (ℓ := 1) hq (le_refl 1)
      exact mul_pos hfac hlcd
    · simp only [hodd, ↓reduceIte]
      have hfac := hullMassFactor_pos (q := q) (n := n) (t := t) (h := h) (ℓ := 2) hq (by decide)
      have hden := q_pow_add_sign_ge_two hq (by omega : 1 ≤ (n - t) / 2)
        (mul_sign_pow_pm_one_rat hε hχ ((n - t) / 2))
      have hnum : (0 : ℚ) < (q : ℚ) ^ ((n - t) / 2 - h) +
          (χ : ℚ) * (ε : ℚ) ^ ((n - t) / 2) := by
        by_cases hgt : 1 ≤ (n - t) / 2 - h
        · linarith [q_pow_add_sign_ge_two hq hgt (mul_sign_pow_pm_one_rat hε hχ ((n - t) / 2))]
        · have hhk_eq : h = k := by omega
          have hn_eq : 2 * k = n := by omega
          have hχ1 : χ = 1 := hχk hhk_eq
          have hεk : ε ^ k = 1 := by
            by_contra hne1; exact hne ⟨hn_eq, hhk_eq, hne1⟩
          have hnt_div : (n - t) / 2 = k := by omega
          have hsub0 : (n - t) / 2 - h = 0 := by omega
          rw [hsub0, pow_zero, hχ1, Int.cast_one, one_mul, hnt_div,
            show ((ε : ℚ) ^ k) = ((ε ^ k : ℤ) : ℚ) by push_cast; rfl, hεk]
          norm_num
      exact mul_pos (mul_pos hfac (div_pos hnum (by linarith))) hlcd

/-- Positivity of `Submodule.hollowMass q ε n k h` outside the impossible self-dual regime
`2 * k = n ∧ h = k ∧ ε ^ k ≠ 1`. -/
theorem hollowMass_pos {q n k h : ℕ} {ε : ℤ} (hq : 3 ≤ q) (hhk : h ≤ k) (hk : 2 * k ≤ n)
    (hε : ε = 1 ∨ ε = -1) (hne : ¬ (2 * k = n ∧ h = k ∧ ε ^ k ≠ 1)) :
    (0 : ℚ) < Submodule.hollowMass q ε n k h := by
  rw [← Submodule.hollowTypedMass_pos_add_neg hq hhk (by omega) hε]
  have h1 := hollowTypedMass_pos hq hhk hk hε (Or.inl rfl) (fun _ ↦ rfl) hne
  by_cases heq : h = k
  · subst heq; rw [hollowTypedMass_selfOrthogonal_neg_one, add_zero]; exact h1
  · have h2 := hollowTypedMass_pos hq hhk hk hε (Or.inr rfl) (fun h0 ↦ (heq h0).elim) hne
    linarith

private lemma abs_pow_sign_mul_pos_rat {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) {x : ℚ}
    (hx : 0 < x) : |(ε : ℚ) ^ j * x| = x := by
  rw [abs_mul, abs_of_pos hx]; rcases sign_pow_pm_one_rat hε j with h | h <;> simp [h]

private lemma hollowTypedMass_sub_div_add_even_even_rat {q m r h : ℕ} {ε : ℤ} (hq : 3 ≤ q)
    (hr1 : 1 ≤ r) (hh1 : 1 ≤ h) (hrm : 2 * r + h ≤ m) (hε : ε = 1 ∨ ε = -1) :
    |Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h 1 -
        Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h (-1)| /
      (Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h 1 +
        Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h (-1)) ≤ 2 / (q : ℚ) ^ r := by
  have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  set t := 2 * r; set b := m - r
  have hbm : r + b = m := by omega
  have hfac := hullMassFactor_pos (q := q) (n := 2 * m) (t := t) (h := h) (ℓ := 2) hq (by decide)
  have hBin := qBinom_sq_pos_rat' q (by omega : r ≤ m)
  have hden_m := q_pow_add_sign_ge_two hq (by omega : 1 ≤ m) (sign_pow_pm_one_rat hε m)
  set K₀ : ℚ := (1 / 2 : ℚ) * Submodule.hullMassFactor q (2 * m) t h 2 *
    (q : ℚ) ^ (t * (2 * m - t) / 2) * qBinom ((q : ℚ) ^ 2) m r / ((q : ℚ) ^ m + (ε : ℚ) ^ m)
  have hK₀_pos : 0 < K₀ := div_pos (by positivity) (by linarith)
  have hsimp : ∀ χ : ℤ, χ = 1 ∨ χ = -1 →
      Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h χ =
        K₀ * (((q : ℚ) ^ r + (χ : ℚ) * (ε : ℚ) ^ r) *
          ((q : ℚ) ^ (b - h) + (χ : ℚ) * (ε : ℚ) ^ b)) := fun χ hχ ↦ by
    have hdb := q_pow_add_sign_ge_two hq (by omega : 1 ≤ b) (mul_sign_pow_pm_one_rat hε hχ b)
    rw [Submodule.hollowTypedMass_def]; dsimp only
    rw [Nat.add_sub_cancel, show 2 * r = t from rfl]
    simp only [show h ≠ 0 by omega, show (2 * m - t) % 2 = 0 by omega,
      show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, show (2 * m - t) / 2 = b by omega]
    rw [Submodule.lcdTypedMass_def]
    simp only [show t ≠ 0 by omega, show ¬ (2 * m < t) by omega, show t % 2 = 0 by omega,
      show (2 * m) % 2 = 0 by omega, show (0 : ℕ) ≠ 1 by decide, false_and, and_false,
      ↓reduceIte, show t / 2 = r by omega, show 2 * m / 2 = m by omega,
      show (2 * m - t) / 2 = b by omega]
    dsimp [K₀]; field_simp [(by linarith : (q : ℚ) ^ b + (χ : ℚ) * (ε : ℚ) ^ b ≠ 0),
      (by linarith : (q : ℚ) ^ m + (ε : ℚ) ^ m ≠ 0)]
  have hq_exp : (q : ℚ) ^ r * (q : ℚ) ^ (b - h) = (q : ℚ) ^ (m - h) := by
    rw [← pow_add, show r + (b - h) = m - h by omega]
  have hε_prod : (ε : ℚ) ^ r * (ε : ℚ) ^ b = (ε : ℚ) ^ m := by rw [← pow_add, hbm]
  have hsub_eq : Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h 1 -
      Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h (-1) =
      (2 * K₀) * ((ε : ℚ) ^ r * (q : ℚ) ^ (b - h) + (ε : ℚ) ^ b * (q : ℚ) ^ r) := by
    rw [hsimp 1 (Or.inl rfl), hsimp (-1) (Or.inr rfl)]; push_cast; ring
  have hadd_eq : Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h 1 +
      Submodule.hollowTypedMass q ε (2 * m) (2 * r + h) h (-1) =
      (2 * K₀) * ((q : ℚ) ^ (m - h) + (ε : ℚ) ^ m) := by
    rw [hsimp 1 (Or.inl rfl), hsimp (-1) (Or.inr rfl)]; push_cast
    linear_combination 2 * K₀ * (hq_exp + hε_prod)
  have hden_mh := q_pow_add_sign_ge_two hq (by omega : 1 ≤ m - h) (sign_pow_pm_one_rat hε m)
  rw [hsub_eq, hadd_eq, abs_mul, abs_of_pos (by linarith : 0 < 2 * K₀),
    mul_div_mul_left _ _ (by linarith : 2 * K₀ ≠ 0),
    div_le_div_iff₀ (by linarith) (pow_pos hq0 r)]
  have hqrr : (q : ℚ) ^ r * (q : ℚ) ^ r = (q : ℚ) ^ (2 * r) := by rw [← pow_add, two_mul]
  rcases eq_or_lt_of_le (by omega : r ≤ b - h) with hrb | hrb
  · rcases sign_pow_pm_one_rat hε m with hm_pos | hm_neg
    · have hnum_le : |(ε : ℚ) ^ r * (q : ℚ) ^ (b - h) + (ε : ℚ) ^ b * (q : ℚ) ^ r| ≤
          2 * (q : ℚ) ^ r := (abs_add_le _ _).trans_eq (by
        rw [abs_pow_sign_mul_pos_rat hε r (pow_pos hq0 (b - h)),
          abs_pow_sign_mul_pos_rat hε b (pow_pos hq0 r), ← hrb, two_mul])
      calc |(ε : ℚ) ^ r * (q : ℚ) ^ (b - h) + (ε : ℚ) ^ b * (q : ℚ) ^ r| * (q : ℚ) ^ r
          ≤ (2 * (q : ℚ) ^ r) * (q : ℚ) ^ r := mul_le_mul_of_nonneg_right hnum_le (by positivity)
        _ = 2 * (q : ℚ) ^ (m - h) := by rw [show m - h = 2 * r by omega, ← hqrr]; ring
        _ ≤ 2 * ((q : ℚ) ^ (m - h) + (ε : ℚ) ^ m) := by rw [hm_pos]; linarith
    · have hsum0 : (ε : ℚ) ^ r + (ε : ℚ) ^ b = 0 := by
        rcases sign_pow_pm_one_rat hε r with h1 | h1 <;>
          rcases sign_pow_pm_one_rat hε b with h2 | h2 <;>
          rw [h1, h2] at hε_prod ⊢ <;> linarith
      rw [← hrb, ← add_mul, hsum0, zero_mul, abs_zero, zero_mul]; positivity
  · have hnum_le : |(ε : ℚ) ^ r * (q : ℚ) ^ (b - h) + (ε : ℚ) ^ b * (q : ℚ) ^ r| ≤
        (q : ℚ) ^ (b - h) + (q : ℚ) ^ r := (abs_add_le _ _).trans_eq (by
      rw [abs_pow_sign_mul_pos_rat hε r (pow_pos hq0 (b - h)),
        abs_pow_sign_mul_pos_rat hε b (pow_pos hq0 r)])
    have h2r := pow_three_le_q_pow_rat hq hr1
    have hqba := pow_three_le_q_pow_rat hq (by omega : 1 ≤ b - h - r)
    have h9 : (9 : ℚ) ≤ (q : ℚ) ^ (2 * r) := by rw [← hqrr]; nlinarith
    have hq_mh : (q : ℚ) ^ (2 * r) + 2 ≤ (q : ℚ) ^ (m - h) := by
      calc (q : ℚ) ^ (2 * r) + 2 ≤ (q : ℚ) ^ (2 * r) * (q : ℚ) ^ (b - h - r) := by nlinarith
        _ = (q : ℚ) ^ (m - h) := by rw [← pow_add, show 2 * r + (b - h - r) = m - h by omega]
    have hden_ge : (q : ℚ) ^ (m - h) - 1 ≤ (q : ℚ) ^ (m - h) + (ε : ℚ) ^ m := by
      rcases sign_pow_pm_one_rat hε m with hm1 | hm1 <;> rw [hm1] <;> linarith
    calc |(ε : ℚ) ^ r * (q : ℚ) ^ (b - h) + (ε : ℚ) ^ b * (q : ℚ) ^ r| * (q : ℚ) ^ r
        ≤ ((q : ℚ) ^ (b - h) + (q : ℚ) ^ r) * (q : ℚ) ^ r :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = (q : ℚ) ^ (m - h) + (q : ℚ) ^ (2 * r) := by
          rw [add_mul, mul_comm ((q : ℚ) ^ (b - h)), hq_exp, hqrr]
      _ ≤ 2 * ((q : ℚ) ^ (m - h) - 1) := by linarith
      _ ≤ 2 * ((q : ℚ) ^ (m - h) + (ε : ℚ) ^ m) := by linarith

/-- Direct algebraic hollow square-class equidistribution bound: for `3 ≤ q`, `h < k`,
`2 * k ≤ n`, and `ε ∈ {±1}`,
`|hollowTypedMass q ε n k h 1 - hollowTypedMass q ε n k h (-1)| / hollowMass q ε n k h
  ≤ 2 * q ^ (-(k - h) / 2)`. -/
theorem abs_hollowTypedMass_sub_div_hollowMass_le {q n k h : ℕ} {ε : ℤ} (hq : 3 ≤ q)
    (hhk : h < k) (hk : 2 * k ≤ n) (hε : ε = 1 ∨ ε = -1) :
    |(Submodule.hollowTypedMass q ε n k h 1 : ℝ) -
        (Submodule.hollowTypedMass q ε n k h (-1) : ℝ)| /
        (Submodule.hollowMass q ε n k h : ℝ) ≤
      2 * (q : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) := by
  by_cases hh0 : h = 0
  · subst hh0
    rw [Submodule.hollowTypedMass_zero_hull, Submodule.hollowTypedMass_zero_hull,
      ← Submodule.hollowTypedMass_pos_add_neg hq (Nat.zero_le k) (by omega) hε,
      Submodule.hollowTypedMass_zero_hull, Submodule.hollowTypedMass_zero_hull,
      Submodule.lcdTypedMass_pos_add_neg hq (by omega) hε, Nat.sub_zero, ← neg_div]
    exact abs_lcdTypedMass_sub_div_lcdMass_le hq hhk hk hε
  · set t := k - h
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
    rw [← Submodule.hollowTypedMass_pos_add_neg hq hhk.le (by omega) hε, Rat.cast_add]
    by_cases hodd_nt : (n - t) % 2 = 1
    · have hfac_real : (0 : ℝ) < (Submodule.hullMassFactor q n t h 1 : ℝ) := by
        exact_mod_cast hullMassFactor_pos (q := q) (n := n) (t := t) (h := h) (ℓ := 1) hq le_rfl
      have hexp : ∀ χ : ℤ, Submodule.hollowTypedMass q ε n k h χ =
          Submodule.hullMassFactor q n t h 1 * Submodule.lcdTypedMass q ε n t χ := fun χ ↦ by
        rw [Submodule.hollowTypedMass_def]; dsimp only
        simp only [hh0, hodd_nt, ↓reduceIte, show k - h = t from rfl]
      rw [hexp 1, hexp (-1), ← Rat.cast_add, ← mul_add,
        Submodule.lcdTypedMass_pos_add_neg hq (by omega) hε, ← Rat.cast_sub, ← mul_sub,
        Rat.cast_mul, Rat.cast_mul, abs_mul, abs_of_pos hfac_real,
        mul_div_mul_left _ _ hfac_real.ne', Rat.cast_sub, ← neg_div]
      exact abs_lcdTypedMass_sub_div_lcdMass_le hq (by omega) (by omega) hε
    · have hnt_even : (n - t) % 2 = 0 := by omega
      rcases Nat.even_or_odd t with ⟨r, hr⟩ | ⟨r, hr⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
        have hreal := (Rat.cast_le (K := ℝ)).mpr (hollowTypedMass_sub_div_add_even_even_rat
          hq (by omega : 1 ≤ r) (by omega : 1 ≤ h) (by omega : 2 * r + h ≤ m) hε)
        rw [← (by omega : k = 2 * r + h)] at hreal
        rw [show -(((k - h : ℕ) : ℝ) / 2) = -(r : ℝ) by
            rw [show k - h = 2 * r by omega]; push_cast; ring,
          Real.rpow_neg hq0.le, Real.rpow_natCast, ← div_eq_mul_inv]
        simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_pow,
          Rat.cast_natCast, Rat.cast_ofNat] using hreal
      · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
        set a := (2 * m + 1 - t) / 2
        have hfac := hullMassFactor_pos (q := q) (n := 2 * m + 1) (t := t) (h := h) (ℓ := 2) hq
          (by decide)
        have hBin := qBinom_sq_pos_rat' q (by omega : (t - 1) / 2 ≤ m)
        set K₀ : ℚ := (1 / 2 : ℚ) * Submodule.hullMassFactor q (2 * m + 1) t h 2 *
          (q : ℚ) ^ (t * (2 * m + 1 - t) / 2) * qBinom ((q : ℚ) ^ 2) m ((t - 1) / 2)
        have hK₀_pos : 0 < K₀ := by dsimp [K₀]; positivity
        have hsimp : ∀ χ : ℤ, χ = 1 ∨ χ = -1 →
            Submodule.hollowTypedMass q ε (2 * m + 1) k h χ =
              K₀ * ((q : ℚ) ^ (a - h) + (χ : ℚ) * (ε : ℚ) ^ a) := fun χ hχ ↦ by
          have hda := q_pow_add_sign_ge_two hq (by omega : 1 ≤ a)
            (mul_sign_pow_pm_one_rat hε hχ a)
          rw [Submodule.hollowTypedMass_def]; dsimp only; rw [show k - h = t from rfl]
          simp only [show h ≠ 0 by omega, hnt_even, zero_ne_one, ↓reduceIte,
            show (2 * m + 1 - t) / 2 = a from rfl]
          rw [Submodule.lcdTypedMass_def]
          simp only [show t ≠ 0 by omega, show ¬ (2 * m + 1 < t) by omega,
            show t % 2 = 1 by omega, show (2 * m + 1) % 2 = 1 by omega,
            show (1 : ℕ) ≠ 0 by decide, and_false, and_self, ↓reduceIte,
            show (2 * m + 1 - 1) / 2 = m by omega, show (2 * m + 1 - t) / 2 = a from rfl]
          dsimp [K₀]; field_simp [(by linarith : (q : ℚ) ^ a + (χ : ℚ) * (ε : ℚ) ^ a ≠ 0)]
        have hrat_eq : |Submodule.hollowTypedMass q ε (2 * m + 1) k h 1 -
              Submodule.hollowTypedMass q ε (2 * m + 1) k h (-1)| /
            (Submodule.hollowTypedMass q ε (2 * m + 1) k h 1 +
              Submodule.hollowTypedMass q ε (2 * m + 1) k h (-1)) = ((q : ℚ) ^ (a - h))⁻¹ := by
          have ha_eps : |(ε : ℚ) ^ a| = 1 := by
            rcases sign_pow_pm_one_rat hε a with h1 | h1 <;> simp [h1]
          rw [hsimp 1 (Or.inl rfl), hsimp (-1) (Or.inr rfl)]; push_cast
          rw [show K₀ * ((q : ℚ) ^ (a - h) + 1 * (ε : ℚ) ^ a) -
              K₀ * ((q : ℚ) ^ (a - h) + -1 * (ε : ℚ) ^ a) = (2 * K₀) * (ε : ℚ) ^ a by ring,
            show K₀ * ((q : ℚ) ^ (a - h) + 1 * (ε : ℚ) ^ a) +
              K₀ * ((q : ℚ) ^ (a - h) + -1 * (ε : ℚ) ^ a) = (2 * K₀) * (q : ℚ) ^ (a - h) by ring,
            abs_mul, abs_of_pos (by linarith : 0 < 2 * K₀), ha_eps, mul_one,
            div_mul_eq_div_div, div_self (by linarith : 2 * K₀ ≠ 0), one_div]
        have hreal_eq : |((Submodule.hollowTypedMass q ε (2 * m + 1) k h 1 : ℚ) : ℝ) -
              ((Submodule.hollowTypedMass q ε (2 * m + 1) k h (-1) : ℚ) : ℝ)| /
              (((Submodule.hollowTypedMass q ε (2 * m + 1) k h 1 : ℚ) : ℝ) +
                ((Submodule.hollowTypedMass q ε (2 * m + 1) k h (-1) : ℚ) : ℝ)) =
            ((q : ℝ) ^ (a - h))⁻¹ := by
          simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_inv,
            Rat.cast_pow, Rat.cast_natCast] using congrArg ((↑) : ℚ → ℝ) hrat_eq
        have hta : ((k - h : ℕ) : ℝ) / 2 ≤ ((a - h : ℕ) : ℝ) := by
          have : ((k - h : ℕ) : ℝ) ≤ 2 * ((a - h : ℕ) : ℝ) := by
            exact_mod_cast (by omega : t ≤ 2 * (a - h))
          linarith
        have hinv_le : ((q : ℝ) ^ (a - h))⁻¹ ≤ (q : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) := by
          rw [Real.rpow_neg hq0.le]
          refine inv_anti₀ (Real.rpow_pos_of_pos hq0 _) ?_
          rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le hq1 hta
        rw [hreal_eq]
        exact hinv_le.trans (by linarith [Real.rpow_pos_of_pos hq0 (-(((k - h : ℕ) : ℝ) / 2))])

/-- Deviation of `hollowTypedMass q ε n k h χ / hollowMass q ε n k h` from `1 / 2` is at most
`q ^ (-(k - h) / 2)` for `3 ≤ q`, `h < k`, `2 * k ≤ n`, `ε, χ ∈ {±1}`. -/
theorem abs_hollowTypedMass_div_hollowMass_sub_one_half_le {q n k h : ℕ} {ε χ : ℤ}
    (hq : 3 ≤ q) (hhk : h < k) (hk : 2 * k ≤ n) (hε : ε = 1 ∨ ε = -1)
    (hχ : χ = 1 ∨ χ = -1) :
    |((Submodule.hollowTypedMass q ε n k h χ : ℚ) : ℝ) /
        ((Submodule.hollowMass q ε n k h : ℚ) : ℝ) - 1 / 2| ≤
      (q : ℝ) ^ (-(((k - h : ℕ) : ℝ) / 2)) := by
  have hpos : (0 : ℝ) < (Submodule.hollowMass q ε n k h : ℝ) := by
    exact_mod_cast hollowMass_pos hq hhk.le hk hε (fun h ↦ hhk.ne h.2.1)
  have hsum : (Submodule.hollowTypedMass q ε n k h 1 : ℝ) +
      (Submodule.hollowTypedMass q ε n k h (-1) : ℝ) = (Submodule.hollowMass q ε n k h : ℝ) := by
    exact_mod_cast Submodule.hollowTypedMass_pos_add_neg hq hhk.le (by omega) hε
  have hhalf : |((Submodule.hollowTypedMass q ε n k h χ : ℚ) : ℝ) /
        ((Submodule.hollowMass q ε n k h : ℚ) : ℝ) - 1 / 2| =
      (1 / 2 : ℝ) * (|(Submodule.hollowTypedMass q ε n k h 1 : ℝ) -
        (Submodule.hollowTypedMass q ε n k h (-1) : ℝ)| /
        (Submodule.hollowMass q ε n k h : ℝ)) := by
    conv_rhs => rw [← abs_of_pos hpos, ← abs_div, ← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ← abs_mul]
    rcases hχ with rfl | rfl
    · congr 1; field_simp [hpos.ne']; linarith
    · rw [← abs_neg]; congr 1; field_simp [hpos.ne']; linarith
  rw [hhalf]
  linarith [mul_le_mul_of_nonneg_left
    (abs_hollowTypedMass_sub_div_hollowMass_le hq hhk hk hε) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

end HollowEquidistribution

/-! ### 2. `SampleCode` Algorithm Definition, Support Soundness, and Block-Diagonal `GL` API -/

section SampleCodeDefinition

/-- Single hull-extension trial at step `i`: verifies that `A` is full-row-rank with hull dimension
`i` and `2 ≤ (algoDual A * (algoDual A)ᵀ).rank`, draws `o ← sampleSelfOrthogonal (algoDual A)`,
and returns `some (appendRow A y)` iff `o = some y` and `y ∉ A.generatedBy.euclideanHull`. -/
def sampleHullTrial (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {m n : ℕ} (i : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    PMF (Option (Matrix (Fin (m + 1)) (Fin n) K)) := by
  classical
  exact if hA : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
      2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank then
    (sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2).bind
      fun o ↦ match o with
        | none => PMF.pure none
        | some y =>
            if y ∈ A.generatedBy.euclideanHull then PMF.pure none
            else PMF.pure (some (appendRow A y))
  else PMF.pure none

/-- Definitional expansion of `sampleHullTrial`. -/
theorem sampleHullTrial_def (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    {m n : ℕ} (i : ℕ) (A : Matrix (Fin m) (Fin n) K) :
    sampleHullTrial K i A = by
      classical
      exact if hA : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
          2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank then
        (sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2).bind
          fun o ↦ match o with
            | none => PMF.pure none
            | some y =>
                if y ∈ A.generatedBy.euclideanHull then PMF.pure none
                else PMF.pure (some (appendRow A y))
      else PMF.pure none := by
  classical exact sampleHullTrial.eq_def K i A

/-- Stage 2 of `SampleCode`: starting from `retryPMF k (sampleLCD K n k₀ χ)` (`i = 0`), executes
`i` sequential hull-extension steps, each retrying `sampleHullTrial` up to `k` times. -/
def sampleCodeStage2 (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k k₀ : ℕ) (χ : ℤ) : (i : ℕ) → PMF (Option (Matrix (Fin (k₀ + i)) (Fin n) K))
  | 0 => retryPMF k (sampleLCD K n k₀ χ)
  | i + 1 =>
      (sampleCodeStage2 K n k k₀ χ i).bind fun o ↦ match o with
        | none => PMF.pure none
        | some A => retryPMF k (sampleHullTrial K i A)

/-- Base case (`i = 0`) of `sampleCodeStage2`. -/
@[simp] theorem sampleCodeStage2_zero (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k k₀ : ℕ) (χ : ℤ) :
    sampleCodeStage2 K n k k₀ χ 0 = retryPMF k (sampleLCD K n k₀ χ) :=
  sampleCodeStage2.eq_1 K n k k₀ χ

/-- Inductive step (`i + 1`) of `sampleCodeStage2`. -/
theorem sampleCodeStage2_succ (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n k k₀ : ℕ) (χ : ℤ) (i : ℕ) :
    sampleCodeStage2 K n k k₀ χ (i + 1) =
      (sampleCodeStage2 K n k k₀ χ i).bind fun o ↦ match o with
        | none => PMF.pure none
        | some A => retryPMF k (sampleHullTrial K i A) := by
  rw [sampleCodeStage2.eq_2]; rfl

/-- Algorithm `SampleCode(n, k, h, q, χ)` (`def:algo:samplecode`, `fig:algo:samplecode`):
when `h ≤ k`, samples a `(k - h)`-dimensional LCD matrix via `retryPMF k (sampleLCD K n (k - h) χ)`,
extends the hull `h` times via `sampleCodeStage2`, and multiplies on the left by a uniformly random
basis change `U ∈ GL (Fin k) K`. -/
def sampleCode (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n k h : ℕ) (χ : ℤ) : PMF (Option (Matrix (Fin k) (Fin n) K)) :=
  if hh : h ≤ k then
    let σ : Fin k ≃ Fin (k - h + h) := finCongr (Nat.sub_add_cancel hh).symm
    (sampleCodeStage2 K n k (k - h) χ h).bind fun o ↦ match o with
      | none => PMF.pure none
      | some A =>
          (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
            some ((U : Matrix (Fin k) (Fin k) K) * A.submatrix σ id)
  else PMF.pure none

/-- Definitional expansion of `sampleCode` when `h ≤ k`. -/
theorem sampleCode_of_le (K : Type*) [Field K] [Fintype K] [DecidableEq K] [Invertible (2 : K)]
    (n : ℕ) {k h : ℕ} (hh : h ≤ k) (χ : ℤ) :
    sampleCode K n k h χ =
      (sampleCodeStage2 K n k (k - h) χ h).bind fun o ↦ match o with
        | none => PMF.pure none
        | some A =>
            (PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
              some ((U : Matrix (Fin k) (Fin k) K) *
                A.submatrix (finCongr (Nat.sub_add_cancel hh).symm) id) := by
  rw [sampleCode.eq_def]; simp only [hh, ↓reduceDIte]; rfl

private lemma appendRow_last_row {K : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (y : Fin n → K) : (appendRow A y).row ⟨m, Nat.lt_succ_self m⟩ = y := by
  ext j
  rw [appendRow_def, Matrix.row_apply, Matrix.submatrix_apply, id_eq]
  have hfin : (finSumFinEquiv (m := m) (n := 1)).symm ⟨m, Nat.lt_succ_self m⟩ = Sum.inr 0 :=
    (finSumFinEquiv (m := m) (n := 1)).symm_apply_eq.mpr (Fin.ext (by simp))
  rw [hfin]; simp

/-- Appending a row to a fixed matrix `A` is injective in the appended row vector. -/
theorem appendRow_injective {K : Type*} {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    Function.Injective (appendRow A) := fun y₁ y₂ h ↦ by
  have := congrArg (fun M : Matrix (Fin (m + 1)) (Fin n) K ↦ M.row ⟨m, Nat.lt_succ_self m⟩) h
  simpa only [appendRow_last_row] using this

private lemma appendRow_mem_typedHollowMatFinset' {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n m i : ℕ} {χ : ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n m i χ) {y : Fin n → K}
    (hy : y ∈ dualSoDiffHullFinset A.generatedBy) :
    appendRow A y ∈ typedHollowMatFinset K n (m + 1) (i + 1) χ := by
  rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, hχ⟩
  rcases mem_dualSoDiffHullFinset.mp hy with ⟨hyCd, hyy, hyH⟩
  have hyA : y ∉ A.generatedBy := fun hmem ↦ hyH (Submodule.mem_euclideanHull.mpr ⟨hmem, hyCd⟩)
  refine mem_typedHollowMatFinset.mpr ⟨linearIndependent_appendRow hli hyA, ?_, ?_⟩
  · rw [appendRow_generatedBy, Submodule.euclideanHull_sup_span_singleton hyCd hyy,
      Submodule.finrank_sup_span_singleton hyH, hh]
  · rw [appendRow_generatedBy, Submodule.euclideanSquareClass_sup_span_singleton hyCd hyy hyH, hχ]

private lemma sampleHullTrial_support_some {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {m n i : ℕ} {A : Matrix (Fin m) (Fin n) K}
    {B : Matrix (Fin (m + 1)) (Fin n) K} (hB : some B ∈ (sampleHullTrial K i A).support) :
    (LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
        2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank) ∧
      ∃ y ∈ dualSoDiffHullFinset A.generatedBy, B = appendRow A y := by
  classical
  rw [sampleHullTrial_def] at hB
  split_ifs at hB with hA
  · rw [PMF.mem_support_bind_iff] at hB
    rcases hB with ⟨o, ho, hB_in⟩
    rcases o with _ | y
    · simp at hB_in
    · dsimp only at hB_in
      split_ifs at hB_in with hyH
      · simp at hB_in
      · rw [PMF.mem_support_iff, PMF.pure_apply] at hB_in
        have hBeq : B = appendRow A y := by
          by_contra hne
          have h0 : (PMF.pure (some (appendRow A y))) (some B) = 0 := by
            simp [PMF.pure_apply, hne]
          exact hB_in h0
        have hso := sampleSelfOrthogonal_support_spec (algoDual A)
          (linearIndependent_algoDual_row A) hA.2.2 ho
        rw [mem_soVariety, algoDual_generatedBy] at hso
        exact ⟨hA, y, mem_dualSoDiffHullFinset.mpr ⟨hso.1, hso.2, hyH⟩, hBeq⟩
  · simp at hB

/-- Stage 2 support soundness: every matrix returned by `sampleCodeStage2 K n k k₀ χ i` belongs
to `typedHollowMatFinset K n (k₀ + i) i χ`. -/
theorem sampleCodeStage2_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k k₀ : ℕ} (hk : 0 < k) {χ : ℤ} (hk₀ : k₀ = 0 → χ = 1) :
    ∀ (i : ℕ) {A : Matrix (Fin (k₀ + i)) (Fin n) K},
      some A ∈ (sampleCodeStage2 K n k k₀ χ i).support →
        A ∈ typedHollowMatFinset K n (k₀ + i) i χ
  | 0, A, hA => by
      rw [sampleCodeStage2_zero] at hA
      have hspec := sampleLCD_support_spec K hk₀ (retryPMF_support_some hA)
      exact mem_typedHollowMatFinset.mpr
        ⟨hspec.1, Submodule.finrank_eq_zero.mpr (Submodule.euclideanHull_eq_bot_iff_isLCD.mpr
          hspec.2.1), hspec.2.2⟩
  | i + 1, B, hB => by
      rw [sampleCodeStage2_succ, PMF.mem_support_bind_iff] at hB
      rcases hB with ⟨o, ho, hB_in⟩
      rcases o with _ | A
      · simp at hB_in
      · have hA_mem := sampleCodeStage2_support_spec K hk hk₀ i ho
        rcases (sampleHullTrial_support_some (retryPMF_support_some hB_in)).2 with ⟨y, hy, rfl⟩
        exact appendRow_mem_typedHollowMatFinset' hA_mem hy

/-- Support correctness (`thm:algo:samplecode`, part 2): every matrix output by `sampleCode` has
`h ≤ k`, full row rank, hull dimension `h`, and Euclidean square class `χ`. -/
theorem sampleCode_support_spec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hk : 0 < k) {χ : ℤ} (hχk : h = k → χ = 1)
    {A : Matrix (Fin k) (Fin n) K} (hA : some A ∈ (sampleCode K n k h χ).support) :
    h ≤ k ∧ LinearIndependent K A.row ∧ A.generatedBy.hullDim = h ∧
      A.generatedBy.euclideanSquareClass = χ := by
  by_cases hh : h ≤ k
  · rw [sampleCode_of_le K n hh χ, PMF.mem_support_bind_iff] at hA
    rcases hA with ⟨o, ho, hU⟩
    rcases o with _ | A₀
    · simp at hU
    · rw [PMF.mem_support_map_iff] at hU
      rcases hU with ⟨U, _, hA_eq⟩
      obtain rfl := Option.some.inj hA_eq
      have hA₀ := mem_typedHollowMatFinset.mp (sampleCodeStage2_support_spec K hk
        (fun hk0 ↦ hχk (by omega)) h ho)
      let σ : Fin k ≃ Fin (k - h + h) := finCongr (Nat.sub_add_cancel hh).symm
      have hsub_gen : (A₀.submatrix σ id).generatedBy = A₀.generatedBy :=
        Matrix.generatedBy_submatrix_rows_eq_of_surjective A₀ σ σ.surjective
      have hsub_li : LinearIndependent K (A₀.submatrix σ id).row := hA₀.1.comp σ σ.injective
      have hU_li : LinearIndependent K ((U : Matrix (Fin k) (Fin k) K) * A₀.submatrix σ id).row :=
        Matrix.vecMul_injective_iff.mp fun a b hab ↦ by
          have h1 : (a ᵥ* (U : Matrix (Fin k) (Fin k) K)) ᵥ* A₀.submatrix σ id =
              (b ᵥ* (U : Matrix (Fin k) (Fin k) K)) ᵥ* A₀.submatrix σ id := by
            simpa [Matrix.vecMul_vecMul] using hab
          simpa [Matrix.vecMul_vecMul] using congrArg
            (· ᵥ* ((U⁻¹ : GL (Fin k) K) : Matrix (Fin k) (Fin k) K))
            (Matrix.vecMul_injective_iff.mpr hsub_li h1)
      have hU_gen : ((U : Matrix (Fin k) (Fin k) K) * A₀.submatrix σ id).generatedBy =
          A₀.generatedBy := by
        rw [Matrix.generatedBy_mul_eq_of_isUnit _ _ ⟨U, rfl⟩, hsub_gen]
      exact ⟨hh, hU_li, by rw [Submodule.hullDim_def, hU_gen]; exact hA₀.2.1, hU_gen ▸ hA₀.2.2⟩
  · exfalso; rw [sampleCode.eq_def] at hA; simp [hh] at hA

end SampleCodeDefinition

/-! ### 3. `SampleCode` Step Probability, Abort Equivalence, and Failure Bounds -/

section SampleCodeFailureBounds

private lemma tsum_option_ennreal {α : Type*} (f : Option α → ℝ≥0∞) :
    ∑' o : Option α, f o = f none + ∑' a : α, f (some a) := by
  have hsplit := tsum_eq_add_tsum_ite (f := f) none
  let g : Option α → ℝ≥0∞ := fun x ↦ @ite ℝ≥0∞ (x = none) (Classical.propDecidable _) 0 (f x)
  have hinj : (∑' a : α, g (some a)) = ∑' o : Option α, g o :=
    Function.Injective.tsum_eq (Option.some_injective α)
      (by rintro (_ | a) hx <;> [simp [g] at hx; exact ⟨a, rfl⟩])
  rw [← show (∑' a : α, g (some a)) = ∑' a : α, f (some a) from tsum_congr fun a ↦ by simp [g],
    hinj]
  exact hsplit

private lemma tsum_some_eq_one_sub_none' {α : Type*} (μ : PMF (Option α)) :
    ∑' a : α, μ (some a) = 1 - μ none :=
  ENNReal.eq_sub_of_add_eq (μ.apply_ne_top none)
    (by rw [add_comm, ← tsum_option_ennreal, μ.tsum_coe])

/-- An `Option`-valued PMF that does not abort with probability `1` supports at least one `some`. -/
theorem exists_some_mem_support_of_none_ne_one {α : Type*} (μ : PMF (Option α))
    (h : μ none ≠ 1) : ∃ a : α, some a ∈ μ.support := by
  by_contra! hall
  have h0 : ∑' a : α, μ (some a) = 0 := tsum_eq_zero_iff.mpr fun a ↦
    Classical.byContradiction fun hne ↦ hall a ((PMF.mem_support_iff μ (some a)).mpr hne)
  rw [tsum_some_eq_one_sub_none', tsub_eq_zero_iff_le] at h0
  exact h (le_antisymm (μ.coe_le_one none) h0)

private lemma finrank_generatedBy_of_li' {K : Type*} [Field K] {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hli : LinearIndependent K A.row) :
    Module.finrank K A.generatedBy = m := by
  rw [A.generatedBy_eq_span_rows, finrank_span_eq_card hli, Fintype.card_fin]

private lemma finrank_euclideanDual_of_li {K : Type*} [Field K] {n m : ℕ}
    {A : Matrix (Fin m) (Fin n) K} (hli : LinearIndependent K A.row) :
    Module.finrank K A.generatedBy.euclideanDual = n - m := by
  have hsum := A.generatedBy.finrank_add_finrank_euclideanDual
  rw [Fintype.card_fin, finrank_generatedBy_of_li' hli] at hsum; omega

private lemma rank_algoDual_mul_transpose_of_mem {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n m i : ℕ} {χ : ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n m i χ) :
    ((algoDual A) * (algoDual A)ᵀ).rank = n - m - i := by
  rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, _⟩
  rw [Matrix.rank_mul_transpose_eq_sub_hullDim_generatedBy (linearIndependent_algoDual_row A),
    algoDual_generatedBy, Submodule.hullDim_euclideanDual, Submodule.hullDim_def, hh,
    finrank_euclideanDual_of_li hli]

/-- At stage `i < h` of `SampleCode`, the dual Gram matrix `(algoDual A) * (algoDual A)ᵀ` has
rank at least `2`. -/
theorem two_le_rank_algoDual_mul_transpose_of_mem {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {n k h i : ℕ} {χ : ℤ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hi : i < h)
    {A : Matrix (Fin (k - h + i)) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n (k - h + i) i χ) :
    2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank := by
  rw [rank_algoDual_mul_transpose_of_mem hA]; omega

private lemma sign_pow_pm_one_int {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : ℕ) :
    ε ^ j = 1 ∨ ε ^ j = -1 := by
  refine sq_eq_one_iff.mp ?_
  rw [← pow_mul, mul_comm, pow_mul]; rcases hε with rfl | rfl <;> norm_num

private lemma pos_lcdNonzeroIsotropicCount_of_two_le {q t : ℕ} {ε s : ℤ} (hq : 3 ≤ q)
    (hε : ε = 1 ∨ ε = -1) (hs : s = 1 ∨ s = -1) (ht : 2 ≤ t)
    (hne : ¬ (t = 2 ∧ s * ε = -1)) :
    0 < Submodule.lcdNonzeroIsotropicCount q ε s t := by
  rw [Submodule.lcdNonzeroIsotropicCount_def]
  have ht0 : t ≠ 0 := by omega
  by_cases hodd : t % 2 = 1
  · simp only [ht0, hodd, ↓reduceIte]
    have hpow : (9 : ℤ) ≤ (q : ℤ) ^ (t - 1) := by
      exact_mod_cast le_trans (Nat.pow_le_pow_left hq 2)
        (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ t - 1))
    linarith
  · simp only [ht0, hodd, ↓reduceIte]
    set r := t / 2
    have hs_prod : s * ε ^ r = 1 ∨ s * ε ^ r = -1 := by
      rcases hs with rfl | rfl <;> rcases sign_pow_pm_one_int hε r with hr | hr <;> simp [hr]
    by_cases hr_eq : r = 1
    · have hse : s * ε = 1 := by
        rcases hs with rfl | rfl <;> rcases hε with rfl | rfl
        · rfl
        · exact (hne ⟨by omega, rfl⟩).elim
        · exact (hne ⟨by omega, rfl⟩).elim
        · rfl
      rw [hr_eq, pow_one, Nat.sub_self, pow_zero, pow_one, hse]; omega
    · have hq_r : (9 : ℤ) ≤ (q : ℤ) ^ r := by
        exact_mod_cast le_trans (Nat.pow_le_pow_left hq 2)
          (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ r))
      have hq_r1 : (3 : ℤ) ≤ (q : ℤ) ^ (r - 1) := by
        exact_mod_cast le_trans (Nat.pow_le_pow_left hq 1)
          (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ r - 1))
      rcases hs_prod with h1 | h1 <;> rw [h1] <;> exact mul_pos (by linarith) (by linarith)

/-- Nonemptiness of `TypedHollowMatSet K n (k - h + i) i χ` for every stage `i ≤ h` outside the
impossible self-dual parameter regime `2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`. -/
theorem nonempty_typedHollowMatSet_stage2 (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (hk : 2 * k ≤ n) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    ∀ i ≤ h, Nonempty (TypedHollowMatSet K n (k - h + i) i χ)
  | 0, _ => by
      simpa using nonempty_typedHollowMatSet_zero K (by omega : 2 * (k - h) ≤ n) hχ
        (fun h0 ↦ hχk (by omega))
  | i + 1, hi => by
      have hne_i := nonempty_typedHollowMatSet_stage2 K hhk hk hχ hχk hne i (by omega)
      rw [show k - h + (i + 1) = (k - h + i) + 1 by omega]
      refine (nonempty_typedHollowMatSet_succ_iff (by omega : i ≤ k - h + i) hne_i).mpr ?_
      have hε := quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α := K)))
      have hs : χ * quadraticChar K (-1) ^ i = 1 ∨ χ * quadraticChar K (-1) ^ i = -1 := by
        rcases hχ with rfl | rfl <;> rcases sign_pow_pm_one_int hε i with h1 | h1 <;>
          rw [h1] <;> [left; right; right; left] <;> norm_num
      refine pos_lcdNonzeroIsotropicCount_of_two_le (FiniteField.three_le_natCard (K := K))
        hε hs (by omega) ?_
      rintro ⟨ht2, hprod⟩
      have hh_eq : h = k := by omega
      have hpow : quadraticChar K (-1) ^ k = -1 := by
        rw [← (by omega : i + 1 = k), pow_succ]; simpa [hχk hh_eq] using hprod
      exact hne ⟨by omega, hh_eq, by omega⟩

private lemma card_hullFinset_eq {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    (hullFinset C).card = Nat.card K ^ Module.finrank K C.euclideanHull := by
  classical
  rw [hullFinset_def, Finset.filter_congr_decidable, ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  have heq : {v : Fin n → K // v ∈ C.euclideanHull} ≃ ↥C.euclideanHull :=
    ⟨fun v ↦ ⟨v.1, v.2⟩, fun v ↦ ⟨v.1, v.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq, Module.natCard_eq_pow_finrank (K := K)]

private lemma card_soVarietyFinset_eq {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (C : Submodule K (Fin n → K)) :
    (soVarietyFinset C).card = Nat.card {v : Fin n → K // v ∈ soVariety C} := by
  classical
  rw [soVarietyFinset_def, Finset.filter_congr_decidable, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-- Disjoint decomposition `V(C^⊥) = hull(C) ⊔ (V(C^⊥) \ hull(C))`. -/
theorem soVarietyFinset_euclideanDual_eq_union {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] {n : ℕ} (C : Submodule K (Fin n → K)) :
    Disjoint (hullFinset C) (dualSoDiffHullFinset C) ∧
      soVarietyFinset C.euclideanDual = hullFinset C ∪ dualSoDiffHullFinset C := by
  refine ⟨Finset.disjoint_left.mpr fun _ _ hv2 ↦ (mem_dualSoDiffHullFinset.mp hv2).2.2
      (mem_hullFinset.mp ‹_›), Finset.ext fun v ↦ ?_⟩
  rw [Finset.mem_union, mem_soVarietyFinset, mem_soVariety, mem_hullFinset,
    mem_dualSoDiffHullFinset]
  constructor
  · rintro ⟨hvD, hvv⟩
    by_cases hvH : v ∈ C.euclideanHull <;> [exact Or.inl hvH; exact Or.inr ⟨hvD, hvv, hvH⟩]
  · rintro (hvH | ⟨hvD, hvv, _⟩)
    · exact ⟨(Submodule.mem_euclideanHull.mp hvH).2, Submodule.mem_euclideanDual.mp
        (Submodule.mem_euclideanHull.mp hvH).2 v (C.euclideanHull_le_self hvH)⟩
    · exact ⟨hvD, hvv⟩

private lemma card_soVarietyFinset_euclideanDual_of_mem {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {n m i : ℕ} {χ : ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n m i χ) :
    ((soVarietyFinset A.generatedBy.euclideanDual).card : ℤ) =
      (Nat.card K : ℤ) ^ i *
        (1 + Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
          (χ * quadraticChar K (-1) ^ i) (n - m - i)) := by
  rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, hχ⟩
  have h := Submodule.natCard_selfOrthogonal_eq A.generatedBy.euclideanDual
  rw [Submodule.euclideanHull_euclideanDual, Submodule.euclideanSquareClass_euclideanDual,
    hh, hχ, finrank_euclideanDual_of_li hli] at h
  rw [card_soVarietyFinset_eq]
  have heq : {v : Fin n → K // v ∈ soVariety A.generatedBy.euclideanDual} ≃
      {x : Fin n → K // x ∈ A.generatedBy.euclideanDual ∧ x ⬝ᵥ x = 0} :=
    ⟨fun v ↦ ⟨v.1, mem_soVariety.mp v.2⟩, fun x ↦ ⟨x.1, mem_soVariety.mpr x.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr heq]
  exact h

/-- Core dual-variety vs hull ratio bound (`thm:algo:samplecode`, L636–656):
at every stage `i < h` outside the impossible self-dual regime,
`|hull(A)| / |V_{A^⊥}| ≤ q⁻¹`. Covers both `dim(A^⊥) - hull(A) ≥ 3` (`lem:code:variety:nsols`)
and the self-dual final step `2 * k = n ∧ h = k ∧ ε^k = 1 ∧ i = k - 1`
(`Submodule.natCard_selfOrthogonal_eq`). -/
theorem card_hullFinset_div_card_soVarietyFinset_le {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {n k h i : ℕ} (hhk : h ≤ k) (hk : 2 * k ≤ n)
    (hi : i < h) {χ : ℤ} (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1))
    {A : Matrix (Fin (k - h + i)) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n (k - h + i) i χ) :
    ((hullFinset A.generatedBy).card : ℝ) /
        ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ) ≤
      (Nat.card K : ℝ)⁻¹ := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hq_pos : (0 : ℝ) < Nat.card K := by exact_mod_cast (by omega : 0 < Nat.card K)
  have hS_pos : (0 : ℝ) < (soVarietyFinset A.generatedBy.euclideanDual).card := by
    exact_mod_cast Finset.card_pos.mpr (nonempty_soVarietyFinset _)
  have hmul_nat : Nat.card K * (hullFinset A.generatedBy).card ≤
      (soVarietyFinset A.generatedBy.euclideanDual).card := by
    rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, _⟩
    rw [card_hullFinset_eq, hh, ← pow_succ']
    by_cases h3 : 3 ≤ n - (k - h + i) - i
    · have hdim : i + 1 ≤ Module.finrank K A.generatedBy.euclideanDual - 2 := by
        rw [finrank_euclideanDual_of_li hli]; omega
      have hvar := pow_sub_two_le_natCard_soVariety A.generatedBy.euclideanDual
      rw [← card_soVarietyFinset_eq] at hvar
      exact (Nat.pow_le_pow_right (by omega : 0 < Nat.card K) hdim).trans hvar
    · have hh_eq : h = k := by omega
      have hεk : quadraticChar K (-1) ^ k = 1 :=
        Classical.byContradiction fun hne1 ↦ hne ⟨by omega, hh_eq, hne1⟩
      have hcard_int := card_soVarietyFinset_euclideanDual_of_mem hA
      have hprod1 : (χ * quadraticChar K (-1) ^ i) * quadraticChar K (-1) = 1 := by
        rw [hχk hh_eq, one_mul, ← pow_succ, show i + 1 = k by omega, hεk]
      have hcount : Submodule.lcdNonzeroIsotropicCount (Nat.card K) (quadraticChar K (-1))
          (χ * quadraticChar K (-1) ^ i) 2 = 2 * (Nat.card K : ℤ) - 2 := by
        rw [Submodule.lcdNonzeroIsotropicCount_def]
        simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) % 2 = 0 by decide,
          show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, show (2 : ℕ) / 2 = 1 by decide,
          pow_one, Nat.sub_self, pow_zero, hprod1]; ring
      rw [show n - (k - h + i) - i = 2 by omega, hcount] at hcard_int
      have hle_int : (Nat.card K : ℤ) ^ (i + 1) ≤
          ((soVarietyFinset A.generatedBy.euclideanDual).card : ℤ) := by
        rw [hcard_int, pow_succ]
        exact mul_le_mul_of_nonneg_left (by omega) (pow_nonneg (by omega) i)
      exact_mod_cast hle_int
  have hmul_real : ((hullFinset A.generatedBy).card : ℝ) * (Nat.card K : ℝ) ≤
      ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ) := by
    exact_mod_cast (by simpa only [mul_comm] using hmul_nat :
      (hullFinset A.generatedBy).card * Nat.card K ≤
        (soVarietyFinset A.generatedBy.euclideanDual).card)
  rw [div_le_iff₀ hS_pos, inv_eq_one_div, one_div_mul_eq_div, le_div_iff₀ hq_pos]
  exact hmul_real

private lemma sampleSelfOrthogonal_some_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (hli : LinearIndependent K A.row)
    (hrank : 2 ≤ (A * Aᵀ).rank) (v : Fin n → K) :
    sampleSelfOrthogonal A hli hrank (some v) =
      (1 - sampleSelfOrthogonal A hli hrank none) *
        PMF.uniformFinset (soVarietyFinset A.generatedBy)
          (nonempty_soVarietyFinset A.generatedBy) v := by
  have hlt := sampleSelfOrthogonal_none_lt_one A hli hrank
  have hcond := congrArg (fun μ : PMF (Fin n → K) ↦ μ v)
    (condSomePMF_sampleSelfOrthogonal A hli hrank hlt.ne)
  rw [condSomePMF_apply] at hcond
  have hmul := congrArg (· * (1 - sampleSelfOrthogonal A hli hrank none)) hcond
  rw [ENNReal.div_mul_cancel (tsub_pos_iff_lt.mpr hlt).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)] at hmul
  exact hmul.trans (mul_comm _ _)

/-- Exact probability of `some B` under `sampleHullTrial K i A`. -/
theorem sampleHullTrial_some_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {m n i : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
      2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank) (B : Matrix (Fin (m + 1)) (Fin n) K) :
    sampleHullTrial K i A (some B) =
      if ∃ y ∈ dualSoDiffHullFinset A.generatedBy, appendRow A y = B then
        (1 - sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2 none) *
          ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹
      else 0 := by
  classical
  rw [sampleHullTrial_def]
  split_ifs with hex
  · obtain ⟨y, hy, rfl⟩ := hex
    rw [PMF.bind_apply]
    have hyH : y ∉ A.generatedBy.euclideanHull := (mem_dualSoDiffHullFinset.mp hy).2.2
    have hyV : y ∈ soVarietyFinset A.generatedBy.euclideanDual :=
      (soVarietyFinset_euclideanDual_eq_union A.generatedBy).2 ▸ Finset.mem_union_right _ hy
    rw [tsum_eq_single (some y)]
    · simp only [hyH, ↓reduceIte, PMF.pure_apply_self, mul_one, sampleSelfOrthogonal_some_eq,
        algoDual_generatedBy, PMF.uniformFinset_apply_of_mem _ hyV]
    · rintro (_ | z) hz <;> dsimp only
      · simp
      · by_cases hzH : z ∈ A.generatedBy.euclideanHull
        · simp [hzH]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzH), PMF.pure_apply_of_ne _ _
            fun h ↦ hz (congrArg some (appendRow_injective A (Option.some.inj h)).symm), mul_zero]
  · rw [PMF.bind_apply, tsum_eq_zero_iff]; rintro (_ | z) <;> dsimp only
    · simp
    · by_cases hzH : z ∈ A.generatedBy.euclideanHull
      · simp [hzH]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzH), PMF.pure_apply]
        split_ifs with heq
        · by_cases hzV : z ∈ soVarietyFinset A.generatedBy.euclideanDual
          · rcases Finset.mem_union.mp ((soVarietyFinset_euclideanDual_eq_union A.generatedBy).2 ▸
                hzV) with h1 | h2
            · exact (hzH (mem_hullFinset.mp h1)).elim
            · exact (hex ⟨z, h2, (Option.some.inj heq).symm⟩).elim
          · simp [sampleSelfOrthogonal_some_eq, algoDual_generatedBy,
              PMF.uniformFinset_apply_of_notMem _ hzV]
        · simp

/-- Exact abort probability of `sampleHullTrial K i A`. -/
theorem sampleHullTrial_none_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {m n i : ℕ} {A : Matrix (Fin m) (Fin n) K}
    (hA : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
      2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank) :
    sampleHullTrial K i A none =
      sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2 none +
        (1 - sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2 none) *
          ((hullFinset A.generatedBy).card : ℝ≥0∞) *
          ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹ := by
  classical
  rw [sampleHullTrial_def]
  split_ifs
  rw [PMF.bind_apply, tsum_option_ennreal]
  dsimp only; simp only [PMF.pure_apply_self, mul_one]
  congr 1
  rw [tsum_eq_sum (s := hullFinset A.generatedBy) fun y hy ↦ by
    have hyH : y ∉ A.generatedBy.euclideanHull := fun h ↦ hy (mem_hullFinset.mpr h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hyH)]; simp]
  have hterm : ∀ y ∈ hullFinset A.generatedBy,
      sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2 (some y) *
          (if y ∈ A.generatedBy.euclideanHull then PMF.pure none
            else PMF.pure (some (appendRow A y))) none =
        (1 - sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hA.2.2 none) *
          ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹ := fun y hy ↦ by
    have hyV : y ∈ soVarietyFinset A.generatedBy.euclideanDual :=
      (soVarietyFinset_euclideanDual_eq_union A.generatedBy).2 ▸ Finset.mem_union_left _ hy
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (mem_hullFinset.mp hy) h), PMF.pure_apply_self,
      mul_one, sampleSelfOrthogonal_some_eq, algoDual_generatedBy,
      PMF.uniformFinset_apply_of_mem _ hyV]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_assoc,
    mul_left_comm ((hullFinset A.generatedBy).card : ℝ≥0∞), ← mul_assoc]

private lemma two_mul_natCard_sub_one_cast_eq' {K : Type*} [Field K] [Finite K]
    [Invertible (2 : K)] :
    ((2 * Nat.card K - 1 : ℕ) : ℝ≥0∞) = 2 * (Nat.card K : ℝ≥0∞) - 1 := by
  have hq3 := FiniteField.three_le_natCard (K := K)
  refine ENNReal.eq_sub_of_add_eq ENNReal.one_ne_top ?_
  exact_mod_cast (by omega : (2 * Nat.card K - 1) + 1 = 2 * Nat.card K)

private lemma sampleSSOTrial_none_eq {K : Type*} [Field K] [Fintype K]
    [Invertible (2 : K)] {k n : ℕ} (hk : 2 ≤ k) (G : Matrix (Fin k) (Fin n) K)
    (hli : LinearIndependent K G.row)
    (hdisc : FiniteField.conicDiscr (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 2, by omega⟩)
      (2 * (G.row ⟨k - 2, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩))
      (G.row ⟨k - 1, by omega⟩ ⬝ᵥ G.row ⟨k - 1, by omega⟩) ≠ 0) :
    sampleSSOTrial hk G hdisc none =
      1 - ((soVarietyFinset G.generatedBy).card : ℝ≥0∞) *
        ((Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) * (2 * (Nat.card K : ℝ≥0∞) - 1)⁻¹) := by
  classical
  have hq3 := FiniteField.three_le_natCard (K := K)
  have hq0 : (Nat.card K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let M : ℕ := 2 * Nat.card K - 1
  have hM0 : (M : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard_fn : (Fintype.card (Fin (k - 2) → K) : ℝ≥0∞)⁻¹ =
      (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) := by
    rw [Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      Nat.cast_pow, ENNReal.inv_pow]
  have htrial_sum : sampleSSOTrial hk G hdisc none =
      ∑ c : Fin (k - 2) → K, (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) *
        (1 - ((ssoConicSolutions hk G c).card : ℝ≥0∞) / (M : ℝ≥0∞)) := by
    rw [sampleSSOTrial_def, PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [PMF.uniformFintype_apply, hcard_fn, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hmap0 : ((PMF.uniformFinset (ssoConicSolutions hk G c)
        (nonempty_ssoConicSolutions hk G hdisc c)).map
        fun p ↦ some (combineVec c p.1 p.2 ᵥ* G)) none = 0 := by
      rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
    simp only [↓reduceIte, Bool.false_eq_true, bernoulliBoolPMF_true, bernoulliBoolPMF_false,
      PMF.pure_apply_self, mul_one, hmap0, mul_zero, zero_add]; rfl
  let φ : (Σ c : Fin (k - 2) → K, {p : K × K // p ∈ ssoConicSolutions hk G c}) →
      {v : Fin n → K // v ∈ soVarietyFinset G.generatedBy} :=
    fun ⟨c, p⟩ ↦ ⟨combineVec c p.1.1 p.1.2 ᵥ* G, mem_soVarietyFinset.mpr
      ((mem_ssoConicSolutions_iff_mem_soVariety hk G c p.1.1 p.1.2).mp p.2)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun ⟨c₁, ⟨⟨x₁, y₁⟩, _⟩⟩ ⟨c₂, ⟨⟨x₂, y₂⟩, _⟩⟩ h ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · obtain ⟨rfl, rfl, rfl⟩ := (combineVec_injective_iff hk).mp
        (Matrix.vecMul_injective_iff.mpr hli (congrArg Subtype.val h))
      rfl
    · obtain ⟨x, hx⟩ := Matrix.mem_generatedBy_iff.mp
        (mem_soVariety.mp (mem_soVarietyFinset.mp hv)).1
      let c : Fin (k - 2) → K := fun j ↦ x ⟨j.1, by omega⟩
      let p : K × K := (x ⟨k - 2, by omega⟩, x ⟨k - 1, by omega⟩)
      have hcomb : combineVec c p.1 p.2 = x := funext fun i ↦ by
        rw [combineVec_def]; dsimp only; split_ifs with h1 h2
        · rfl
        · exact congrArg x (Fin.ext h2.symm)
        · exact congrArg x (Fin.ext (by change k - 1 = i.1; have := i.isLt; omega))
      exact ⟨⟨c, ⟨p, (mem_ssoConicSolutions_iff_mem_soVariety hk G c p.1 p.2).mpr
        (by rw [hcomb, hx]; exact mem_soVarietyFinset.mp hv)⟩⟩,
        Subtype.ext ((congrArg (· ᵥ* G) hcomb).trans hx)⟩
  have hcard_eq : (soVarietyFinset G.generatedBy).card =
      ∑ c : Fin (k - 2) → K, (ssoConicSolutions hk G c).card := by
    rw [← Fintype.card_coe (soVarietyFinset G.generatedBy),
      ← Fintype.card_congr (Equiv.ofBijective φ hbij), Fintype.card_sigma]
    simp_rw [Fintype.card_coe]
  have hsum_one : ∑ c : Fin (k - 2) → K, (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) *
      ((1 - ((ssoConicSolutions hk G c).card : ℝ≥0∞) / (M : ℝ≥0∞)) +
        ((ssoConicSolutions hk G c).card : ℝ≥0∞) / (M : ℝ≥0∞)) = 1 := by
    have hadd : ∀ c : Fin (k - 2) → K,
        (1 - ((ssoConicSolutions hk G c).card : ℝ≥0∞) / (M : ℝ≥0∞)) +
          ((ssoConicSolutions hk G c).card : ℝ≥0∞) / (M : ℝ≥0∞) = 1 := fun c ↦ by
      have hle : ((ssoConicSolutions hk G c).card : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
        exact_mod_cast card_ssoConicSolutions_le_two_mul_sub_one hk G hdisc c
      exact tsub_add_cancel_of_le (ENNReal.div_le_of_le_mul (by rwa [one_mul]))
    simp_rw [hadd, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.cast_pow,
      ← mul_pow, ENNReal.mul_inv_cancel hq0 (ENNReal.natCast_ne_top _), one_pow]
  have hsum_succ : ∑ c : Fin (k - 2) → K, (Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) *
      (((ssoConicSolutions hk G c).card : ℝ≥0∞) / (M : ℝ≥0∞)) =
      ((soVarietyFinset G.generatedBy).card : ℝ≥0∞) *
        ((Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) * (2 * (Nat.card K : ℝ≥0∞) - 1)⁻¹) := by
    simp_rw [div_eq_mul_inv, mul_left_comm ((Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2)), ← Finset.sum_mul,
      ← Nat.cast_sum, ← hcard_eq]
    rw [show (M : ℝ≥0∞) = 2 * (Nat.card K : ℝ≥0∞) - 1 from two_mul_natCard_sub_one_cast_eq']
  have hne_top : ((soVarietyFinset G.generatedBy).card : ℝ≥0∞) *
      ((Nat.card K : ℝ≥0∞)⁻¹ ^ (k - 2) * (2 * (Nat.card K : ℝ≥0∞) - 1)⁻¹) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hq0))
      (ENNReal.inv_ne_top.mpr (by rw [← two_mul_natCard_sub_one_cast_eq']; exact hM0)))
  refine ENNReal.eq_sub_of_add_eq hne_top ?_
  rw [htrial_sum, ← hsum_succ, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]; exact hsum_one

private def ssoTargetVarietyCard (q n m i : ℕ) (ε χ : ℤ) : ℕ :=
  ((q : ℤ) ^ i *
    (1 + Submodule.lcdNonzeroIsotropicCount q ε (χ * ε ^ i) (n - m - i))).toNat

private def ssoNoneProb (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n m i : ℕ) (χ : ℤ) : ℝ≥0∞ :=
  if (n - m) - i = 2 ∧ χ * quadraticChar K (-1) ^ i ≠ quadraticChar K (-1) then 0
  else (1 - (ssoTargetVarietyCard (Nat.card K) n m i (quadraticChar K (-1)) χ : ℝ≥0∞) *
      ((Nat.card K : ℝ≥0∞)⁻¹ ^ (n - m - 2) * (2 * (Nat.card K : ℝ≥0∞) - 1)⁻¹)) ^ n

/-- Closed-form matrix-independent abort probability of a single hull-extension trial for a matrix
in `typedHollowMatFinset K n m i χ`. -/
def hullTrialNoneProb (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n m i : ℕ) (χ : ℤ) : ℝ≥0∞ :=
  let p := ssoNoneProb K n m i χ
  p + (1 - p) * ((Nat.card K ^ i : ℕ) : ℝ≥0∞) *
    ((ssoTargetVarietyCard (Nat.card K) n m i (quadraticChar K (-1)) χ : ℝ≥0∞)⁻¹)

private lemma sampleSelfOrthogonal_algoDual_none_eq {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Invertible (2 : K)] {n m i : ℕ} {χ : ℤ} {A : Matrix (Fin m) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n m i χ) (hrank : 2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank) :
    sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank none =
      ssoNoneProb K n m i χ := by
  rcases mem_typedHollowMatFinset.mp hA with ⟨hli, hh, hχ⟩
  set k' := n - Module.finrank K A.generatedBy
  have hk2 := two_le_of_rank_mul_transpose (algoDual A) hrank
  let i1 : Fin k' := ⟨k' - 2, by omega⟩; let i2 : Fin k' := ⟨k' - 1, by omega⟩
  have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have hVcard : (soVarietyFinset A.generatedBy.euclideanDual).card =
      ssoTargetVarietyCard (Nat.card K) n m i (quadraticChar K (-1)) χ := by
    rw [ssoTargetVarietyCard, ← card_soVarietyFinset_euclideanDual_of_mem hA, Int.toNat_natCast]
  have hisNone : (findPlaneH (algoDual A) i1 i2 hi12 (linearIndependent_algoDual_row A)
        hrank).isNone ↔
      (n - m) - i = 2 ∧ χ * quadraticChar K (-1) ^ i ≠ quadraticChar K (-1) := by
    rw [findPlaneH_isNone_iff, algoDual_generatedBy, Submodule.euclideanHull_euclideanDual,
      Submodule.euclideanSquareClass_euclideanDual, finrank_euclideanDual_of_li hli, hh, hχ]
  rw [ssoNoneProb.eq_def]
  cases hfp : findPlaneH (algoDual A) i1 i2 hi12 (linearIndependent_algoDual_row A) hrank with
  | none =>
      have hcond := hisNone.mp (by rw [hfp, Option.isNone_none])
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
        sampleSelfOrthogonal_none _ _ _ hfp, PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun _ _ ↦ by simp
  | some G =>
      have hcond : ¬ ((n - m) - i = 2 ∧ χ * quadraticChar K (-1) ^ i ≠ quadraticChar K (-1)) :=
        mt hisNone.mpr (by rw [hfp]; simp)
      have hG := (lem_algo_findplane_hyper (algoDual A) i1 i2 hi12
        (linearIndependent_algoDual_row A) hrank).2 G hfp
      rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, sampleSelfOrthogonal_some _ _ _ G hfp,
        retryPMF_none, sampleSSOTrial_none_eq hk2 G hG.2.1 hG.2.2.2.1,
        hG.1, algoDual_generatedBy, hVcard, finrank_generatedBy_of_li' hli]

/-- For every matrix `A ∈ typedHollowMatFinset K n (k - h + i) i χ` at stage `i < h`, the abort
probability of `sampleHullTrial K i A` depends only on `(n, k, h, i, χ)`. -/
theorem sampleHullTrial_none_eq_of_mem {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h i : ℕ} {χ : ℤ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hi : i < h)
    {A : Matrix (Fin (k - h + i)) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n (k - h + i) i χ) :
    sampleHullTrial K i A none = hullTrialNoneProb K n (k - h + i) i χ := by
  have hAm := mem_typedHollowMatFinset.mp hA
  have hrank := two_le_rank_algoDual_mul_transpose_of_mem hhk h2k hi hA
  have hA_ok : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
      2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank :=
    ⟨hAm.1, by rw [Submodule.hullDim_def, hAm.2.1], hrank⟩
  have hHcard : (hullFinset A.generatedBy).card = Nat.card K ^ i := by
    rw [card_hullFinset_eq, hAm.2.1]
  have hVcard : (soVarietyFinset A.generatedBy.euclideanDual).card =
      ssoTargetVarietyCard (Nat.card K) n (k - h + i) i (quadraticChar K (-1)) χ := by
    rw [ssoTargetVarietyCard, ← card_soVarietyFinset_euclideanDual_of_mem hA, Int.toNat_natCast]
  rw [sampleHullTrial_none_eq hA_ok, sampleSelfOrthogonal_algoDual_none_eq hA hrank, hHcard,
    hVcard]
  rfl

private lemma sampleHullTrial_none_lt_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h i : ℕ} {χ : ℤ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k)
    (hi : i < h) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1))
    {A : Matrix (Fin (k - h + i)) (Fin n) K}
    (hA : A ∈ typedHollowMatFinset K n (k - h + i) i χ) :
    (sampleHullTrial K i A none).toReal <
      (2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹ ∧
      (2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹ ≤ 5 / 6 := by
  have hAm := mem_typedHollowMatFinset.mp hA
  have hrank := two_le_rank_algoDual_mul_transpose_of_mem hhk h2k hi hA
  have hA_ok : LinearIndependent K A.row ∧ A.generatedBy.hullDim = i ∧
      2 ≤ ((algoDual A) * (algoDual A)ᵀ).rank :=
    ⟨hAm.1, by rw [Submodule.hullDim_def, hAm.2.1], hrank⟩
  set μ := sampleSelfOrthogonal (algoDual A) (linearIndependent_algoDual_row A) hrank
  have hμ_lt1 := sampleSelfOrthogonal_none_lt_one (algoDual A) (linearIndependent_algoDual_row A)
    hrank
  have hμ_rpow := sampleSelfOrthogonal_none_lt_rpow (algoDual A)
    (linearIndependent_algoDual_row A) hrank (by omega : 1 ≤ n)
  have hratio := card_hullFinset_div_card_soVarietyFinset_le hhk h2k hi hχk hne hA
  have hS_pos : 0 < (soVarietyFinset A.generatedBy.euclideanDual).card :=
    Finset.card_pos.mpr (nonempty_soVarietyFinset _)
  have hq3 : (3 : ℝ) ≤ Nat.card K := by exact_mod_cast FiniteField.three_le_natCard (K := K)
  have h2n_real : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have h2n : (2 : ℝ) ^ (-(n : ℝ) / 2) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hqi : (Nat.card K : ℝ)⁻¹ ≤ 1 / 3 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have htoReal : (sampleHullTrial K i A none).toReal = (μ none).toReal +
      (1 - (μ none).toReal) * (((hullFinset A.generatedBy).card : ℝ) /
        ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ)) := by
    rw [sampleHullTrial_none_eq hA_ok]
    have h2 : (1 - μ none) * ((hullFinset A.generatedBy).card : ℝ≥0∞) *
        ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ≥0∞)⁻¹ ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self)
        (ENNReal.natCast_ne_top _)) (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hS_pos.ne'))
    rw [ENNReal.toReal_add hμ_lt1.ne_top h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le hμ_lt1.le ENNReal.one_ne_top, ENNReal.toReal_one,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_assoc,
      div_eq_mul_inv]
  have hmul_le : (1 - (μ none).toReal) * (((hullFinset A.generatedBy).card : ℝ) /
      ((soVarietyFinset A.generatedBy.euclideanDual).card : ℝ)) ≤ (Nat.card K : ℝ)⁻¹ :=
    (mul_le_of_le_one_left (by positivity)
      (sub_le_self 1 (ENNReal.toReal_nonneg (a := μ none)))).trans hratio
  exact ⟨by linarith, by linarith⟩

/-- Matrix-independent abort probability of the `k`-trial retry loop at hull-extension stage `i`. -/
def hullStageNoneProb (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k h i : ℕ) (χ : ℤ) : ℝ≥0∞ :=
  (hullTrialNoneProb K n (k - h + i) i χ) ^ k

/-- Definitional expansion of `hullStageNoneProb`. -/
theorem hullStageNoneProb_def (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (n k h i : ℕ) (χ : ℤ) :
    hullStageNoneProb K n k h i χ = (hullTrialNoneProb K n (k - h + i) i χ) ^ k :=
  hullStageNoneProb.eq_def K n k h i χ

/-- Upper bound on the stage-`i` hull-extension abort probability `hullStageNoneProb`. -/
theorem hullStageNoneProb_lt_bound {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h i : ℕ} {χ : ℤ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k)
    (hi : i < h) (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    (hullStageNoneProb K n k h i χ).toReal <
        ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k ∧
      ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k ≤ (5 / 6 : ℝ) ^ k ∧
      hullStageNoneProb K n k h i χ < 1 := by
  obtain ⟨A, hAm⟩ := nonempty_typedHollowMatSet_stage2 K hhk h2k hχ hχk hne i hi.le
  have hA : A ∈ typedHollowMatFinset K n (k - h + i) i χ := mem_typedHollowMatFinset.mpr hAm
  have hb := sampleHullTrial_none_lt_bound hhk h2k hk0 hi hχk hne hA
  have heq := sampleHullTrial_none_eq_of_mem hhk h2k hi hA
  have htoReal : (hullStageNoneProb K n k h i χ).toReal =
      (sampleHullTrial K i A none).toReal ^ k := by
    rw [hullStageNoneProb, ← heq, ENNReal.toReal_pow]
  have hpow_lt : (sampleHullTrial K i A none).toReal ^ k <
      ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k :=
    pow_lt_pow_left₀ hb.1 ENNReal.toReal_nonneg hk0.ne'
  have hpow_56 : ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k ≤ (5 / 6 : ℝ) ^ k :=
    pow_le_pow_left₀ (by positivity) hb.2 k
  have hne_top : hullStageNoneProb K n k h i χ ≠ ∞ := by
    rw [hullStageNoneProb, ← heq]; exact ENNReal.pow_ne_top (PMF.apply_ne_top _ _)
  have hlt1 : hullStageNoneProb K n k h i χ < 1 :=
    (ENNReal.toReal_lt_toReal hne_top ENNReal.one_ne_top).mp (by
      simpa [htoReal] using hpow_lt.trans_le
        (hpow_56.trans (pow_lt_one₀ (by norm_num) (by norm_num) hk0.ne').le))
  exact ⟨htoReal ▸ hpow_lt, hpow_56, hlt1⟩

private lemma stage2_succ_none_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h i : ℕ} {χ : ℤ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k)
    (hi : i < h) (hχk : h = k → χ = 1) :
    sampleCodeStage2 K n k (k - h) χ (i + 1) none =
      sampleCodeStage2 K n k (k - h) χ i none +
        (1 - sampleCodeStage2 K n k (k - h) χ i none) * hullStageNoneProb K n k h i χ := by
  have hk₀ : k - h = 0 → χ = 1 := fun h0 ↦ hχk (by omega)
  rw [sampleCodeStage2_succ, PMF.bind_apply, tsum_option_ennreal]
  dsimp only; simp only [PMF.pure_apply_self, mul_one]
  rw [← tsum_some_eq_one_sub_none', ← ENNReal.tsum_mul_right]
  refine congrArg (sampleCodeStage2 K n k (k - h) χ i none + ·) (tsum_congr fun A ↦ ?_)
  by_cases hAsup : some A ∈ (sampleCodeStage2 K n k (k - h) χ i).support
  · rw [retryPMF_none, sampleHullTrial_none_eq_of_mem hhk h2k hi
      (sampleCodeStage2_support_spec K hk0 hk₀ i hAsup)]; rfl
  · rw [PMF.mem_support_iff, not_not] at hAsup; simp [hAsup]

/-- Exact multiplicative success-probability formula for `sampleCodeStage2` after `i ≤ h` steps. -/
theorem sampleCodeStage2_none_toReal_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} {χ : ℤ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k)
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    ∀ i ≤ h, 1 - (sampleCodeStage2 K n k (k - h) χ i none).toReal =
      (1 - (sampleLCD K n (k - h) χ none).toReal ^ k) *
        ∏ j ∈ Finset.range i, (1 - (hullStageNoneProb K n k h j χ).toReal)
  | 0, _ => by
      rw [sampleCodeStage2_zero, retryPMF_none, ENNReal.toReal_pow,
        Finset.prod_range_zero, mul_one]
  | i + 1, hi => by
      have ih := sampleCodeStage2_none_toReal_eq hhk h2k hk0 hχ hχk hne i (by omega)
      have heq := stage2_succ_none_eq (K := K) (i := i) hhk h2k hk0 (by omega : i < h) hχk
      have hlt_β := (hullStageNoneProb_lt_bound (K := K) (i := i)
        hhk h2k hk0 (by omega : i < h) hχ hχk hne).2.2
      have hne_top2 : (1 - sampleCodeStage2 K n k (k - h) χ i none) *
          hullStageNoneProb K n k h i χ ≠ ∞ :=
        ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) hlt_β.ne_top
      have htoReal : (sampleCodeStage2 K n k (k - h) χ (i + 1) none).toReal =
          (sampleCodeStage2 K n k (k - h) χ i none).toReal +
            (1 - (sampleCodeStage2 K n k (k - h) χ i none).toReal) *
              (hullStageNoneProb K n k h i χ).toReal := by
        rw [heq, ENNReal.toReal_add (PMF.apply_ne_top _ _) hne_top2, ENNReal.toReal_mul,
          ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]
      rw [htoReal, show 1 - ((sampleCodeStage2 K n k (k - h) χ i none).toReal +
            (1 - (sampleCodeStage2 K n k (k - h) χ i none).toReal) *
              (hullStageNoneProb K n k h i χ).toReal) =
          (1 - (sampleCodeStage2 K n k (k - h) χ i none).toReal) *
            (1 - (hullStageNoneProb K n k h i χ).toReal) by ring,
        ih, Finset.prod_range_succ, mul_assoc]

/-- Failure probability of `sampleCode` equals failure probability of `sampleCodeStage2`
at `h`. -/
theorem sampleCode_none_eq_stage2_none (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] (n : ℕ) {k h : ℕ} (hh : h ≤ k) (χ : ℤ) :
    sampleCode K n k h χ none = sampleCodeStage2 K n k (k - h) χ h none := by
  rw [sampleCode_of_le K n hh χ, PMF.bind_apply, tsum_eq_single none]
  · simp
  · rintro (_ | A) hA
    · exact (hA rfl).elim
    · have h0 : ((PMF.uniformFintype (GL (Fin k) K)).map fun U : GL (Fin k) K ↦
          some ((U : Matrix (Fin k) (Fin k) K) *
            A.submatrix (finCongr (Nat.sub_add_cancel hh).symm) id)) none = 0 := by
        rw [PMF.map_apply, tsum_fintype]; exact Finset.sum_eq_zero fun _ _ ↦ by simp
      simp [h0]

/-- Stage 2 of `sampleCode` aborts with probability strictly less than `1` outside the impossible
self-dual regime `2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`. -/
theorem sampleCodeStage2_none_lt_one (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    ∀ i ≤ h, sampleCodeStage2 K n k (k - h) χ i none < 1 := fun i hi ↦ by
  have h1_lt : (sampleLCD K n (k - h) χ none).toReal < 1 := by
    have hlt := sampleLCD_none_lt_one K (by omega : 2 * (k - h) ≤ n) hχ (fun h0 ↦ hχk (by omega))
    simpa using (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mpr hlt
  have hprod_pos : 0 < ∏ j ∈ Finset.range i, (1 - (hullStageNoneProb K n k h j χ).toReal) := by
    refine Finset.prod_pos fun j hj ↦ sub_pos.mpr ?_
    have hlt := (hullStageNoneProb_lt_bound hhk h2k hk0 (i := j)
      ((Finset.mem_range.mp hj).trans_le hi) hχ hχk hne).2.2
    simpa using (ENNReal.toReal_lt_toReal hlt.ne_top ENNReal.one_ne_top).mpr hlt
  have hsub_pos : 0 < 1 - (sampleCodeStage2 K n k (k - h) χ i none).toReal := by
    rw [sampleCodeStage2_none_toReal_eq hhk h2k hk0 hχ hχk hne i hi]
    exact mul_pos (sub_pos.mpr (pow_lt_one₀ ENNReal.toReal_nonneg h1_lt hk0.ne')) hprod_pos
  exact (ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) ENNReal.one_ne_top).mp
    (by simpa using (by linarith : (sampleCodeStage2 K n k (k - h) χ i none).toReal < 1))

/-- Outside the impossible self-dual regime, `sampleCode` aborts with probability `< 1`. -/
theorem sampleCode_none_lt_one (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    sampleCode K n k h χ none < 1 :=
  sampleCode_none_eq_stage2_none K n hhk χ ▸
    sampleCodeStage2_none_lt_one K hhk h2k hk0 hχ hχk hne h le_rfl

/-- Exact abort equivalence (`thm:algo:samplecode`, part 1): under `h ≤ k`, `2 * k ≤ n`, `0 < k`,
`χ ∈ {±1}`, `h = k → χ = 1`, `sampleCode` always aborts (`none = 1`) iff
`2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1`. -/
theorem sampleCode_none_eq_one_iff (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1) :
    sampleCode K n k h χ none = 1 ↔ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1) := by
  refine ⟨fun h1 ↦ Classical.byContradiction fun hne ↦
      (sampleCode_none_lt_one K hhk h2k hk0 hχ hχk hne).ne h1, fun himp ↦ ?_⟩
  by_contra hne1
  obtain ⟨A, hAsup⟩ := exists_some_mem_support_of_none_ne_one _ hne1
  obtain ⟨_, hli, hh, _⟩ := sampleCode_support_spec K hk0 hχk hAsup
  have hdim := finrank_generatedBy_of_li' hli
  rw [Submodule.hullDim_def] at hh
  have hsd : A.generatedBy.IsSelfDual :=
    Submodule.isSelfDual_iff_isSelfOrthogonal_and_two_mul_finrank_eq.mpr
      ⟨Submodule.euclideanHull_eq_self_iff_isSelfOrthogonal.mp
        (Submodule.eq_of_le_of_finrank_eq A.generatedBy.euclideanHull_le_self (by omega)),
        by rw [Fintype.card_fin, hdim, himp.1]⟩
  have hex : ∃ C : Submodule K (Fin n → K), C.IsSelfDual := ⟨A.generatedBy, hsd⟩
  rw [Submodule.exists_isSelfDual_iff (by rw [Fintype.card_fin]; exact himp.1.symm)] at hex
  exact himp.2.2 hex

/-- Explicit Weierstrass upper bound on `sampleCode` failure probability (`thm:algo:samplecode`,
part 3): `(sampleCode K n k h χ none).toReal ≤ (sampleLCD K n (k - h) χ none).toReal ^ k +
h * (2 ^ (-n / 2) + q⁻¹) ^ k`. -/
theorem sampleCode_none_le_weierstrass (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    [Invertible (2 : K)] {n k h : ℕ} (hhk : h ≤ k) (h2k : 2 * k ≤ n) (hk0 : 0 < k) {χ : ℤ}
    (hχ : χ = 1 ∨ χ = -1) (hχk : h = k → χ = 1)
    (hne : ¬ (2 * k = n ∧ h = k ∧ quadraticChar K (-1) ^ k ≠ 1)) :
    (sampleCode K n k h χ none).toReal ≤
      (sampleLCD K n (k - h) χ none).toReal ^ k +
        (h : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k := by
  rw [sampleCode_none_eq_stage2_none K n hhk χ]
  set q₀ : ℝ := (sampleLCD K n (k - h) χ none).toReal ^ k
  set a : ℕ → ℝ := fun j ↦ (hullStageNoneProb K n k h j χ).toReal
  have ha_nn : ∀ j ∈ Finset.range h, 0 ≤ a j := fun _ _ ↦ ENNReal.toReal_nonneg
  have hw := Finset.one_sub_sum_le_prod_one_sub ha_nn fun j hj ↦ by
    have hlt := (hullStageNoneProb_lt_bound hhk h2k hk0 (Finset.mem_range.mp hj) hχ hχk hne).2.2
    simpa [a] using (ENNReal.toReal_mono ENNReal.one_ne_top hlt.le)
  have hmul : (1 - q₀) * (1 - ∑ j ∈ Finset.range h, a j) ≤
      1 - (sampleCodeStage2 K n k (k - h) χ h none).toReal := by
    rw [sampleCodeStage2_none_toReal_eq hhk h2k hk0 hχ hχk hne h le_rfl]
    have hq0_le1 : q₀ ≤ 1 := pow_le_one₀ ENNReal.toReal_nonneg
      (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one _ _))
    exact mul_le_mul_of_nonneg_left hw (by linarith)
  have hq0_nn : 0 ≤ q₀ := pow_nonneg ENNReal.toReal_nonneg k
  have hlin : 1 - q₀ - ∑ j ∈ Finset.range h, a j ≤
      (1 - q₀) * (1 - ∑ j ∈ Finset.range h, a j) := by
    have hmul_eq : (1 - q₀) * (1 - ∑ j ∈ Finset.range h, a j) =
        (1 - q₀ - ∑ j ∈ Finset.range h, a j) + q₀ * ∑ j ∈ Finset.range h, a j := by ring
    linarith [mul_nonneg hq0_nn (Finset.sum_nonneg ha_nn)]
  have hsum_le : ∑ j ∈ Finset.range h, a j ≤
      (h : ℝ) * ((2 : ℝ) ^ (-(n : ℝ) / 2) + (Nat.card K : ℝ)⁻¹) ^ k :=
    (Finset.sum_le_sum fun j hj ↦
      (hullStageNoneProb_lt_bound hhk h2k hk0 (Finset.mem_range.mp hj) hχ hχk hne).1.le).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  linarith

end SampleCodeFailureBounds

end Papers.arxiv_2610_08664

end
