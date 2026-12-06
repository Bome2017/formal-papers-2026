/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.BestBWitness
public import Papers.arxiv_2610_36207.MainDiameter
public import Papers.arxiv_2610_36207.SmallK0Witness
public import Papers.arxiv_2610_36207.SmallSidon
public import Papers.arxiv_2610_36207.StepEnsemble

/-!
# Unconditional Step-Ensemble Diameter Bounds, WT-Triples, and Sidon Corollaries

Unconditional improved diameter bounds for $\gamma$-Golomb rulers and Sidon sets under standard
Lean axioms from the explicit strong WT-triple `(2, 16 / 9, 5 / 9)` as well as the verified
Appendix A rational matrix certificates `(3, smallK0Alpha, smallK0Beta)` (`SmallK0Witness`) and
`(10, bestBAlpha, bestBBeta)` (`BestBWitness`), yielding OGR-free unconditional proofs of
Lemma 1 and Corollary 3.

## Main declarations

* `Papers.arxiv_2610_36207.addDiam_ge_of_stepEnsemble_unconditional`,
  `Papers.arxiv_2610_36207.addDiam_ge_sidon_of_stepEnsemble_unconditional`,
  `Papers.arxiv_2610_36207.addDiam_ge_sidon_lt_two_unconditional`: unconditional diameter lower
  bounds from `(2, 16 / 9, 5 / 9)` achieving leading second-order coefficient
  `8 * √5 / 9 < 2`.
* `Papers.arxiv_2610_36207.smallK0Alpha`, `Papers.arxiv_2610_36207.smallK0Beta`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_smallK0`,
  `Papers.arxiv_2610_36207.isWTTriple_smallK0`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_smallK0_rounded`,
  `Papers.arxiv_2610_36207.two_mul_sqrt_smallK0_le`,
  `Papers.arxiv_2610_36207.threshold_smallK0_le`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_smallK0_of_discrete_matrices`: exact rational
  constants, numeric bounds, discrete bridge, and unconditional WT-triple proofs for
  `(3, smallK0Alpha, smallK0Beta)` and `(3, 1.630563, 0.547610)`.
* `Papers.arxiv_2610_36207.bestBAlpha`, `Papers.arxiv_2610_36207.bestBBeta`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_bestB`,
  `Papers.arxiv_2610_36207.isWTTriple_bestB`,
  `Papers.arxiv_2610_36207.two_mul_sqrt_bestB_le`,
  `Papers.arxiv_2610_36207.threshold_bestB_le`,
  `Papers.arxiv_2610_36207.isWTTriple_bestB_of_discrete_matrices`,
  `Papers.arxiv_2610_36207.isStrongWTTriple_bestB_of_discrete_matrices`,
  `Papers.arxiv_2610_36207.lem_wtTriples_strong`: exact rational constants, numeric bounds,
  discrete bridges, unconditional WT-triple proofs for `(10, bestBAlpha, bestBBeta)`, and the
  unconditional three-triple summary Lemma 1.
* `Papers.arxiv_2610_36207.addDiam_ge_sidon_of_isWTTriple`,
  `Papers.arxiv_2610_36207.addDiam_ge_golomb_one_of_isWTTriple`,
  `Papers.arxiv_2610_36207.addDiam_ge_sidon_weak_of_isWTTriple`,
  `Papers.arxiv_2610_36207.addDiam_ge_golomb_one_weak_of_isWTTriple`: unconditional OGR-free
  Sidon diameter lower bounds combining Lindström's small-Sidon bounds for `#A ≤ 32` (`#A ≤ 82`)
  with the verified `υ = 3` WT-triple bound for `30 ≤ #A`.
* `Papers.arxiv_2610_36207.card_le_sidon_of_isWTTriple`,
  `Papers.arxiv_2610_36207.card_le_golomb_one_of_isWTTriple`,
  `Papers.arxiv_2610_36207.card_le_sidon_repaired`,
  `Papers.arxiv_2610_36207.card_le_sidon_repaired_of_thirty_le`,
  `Papers.arxiv_2610_36207.card_le_sidon_exact_of_large`,
  `Papers.arxiv_2610_36207.card_le_sidon_exact_of_le_32_or_large`: unconditional OGR-free Sidon
  interval-cardinality upper bounds, including the full verbatim `+ 0.447` bound across all `N`
  and `#A`.
* `Papers.arxiv_2610_36207.addDiam_ge_sidon_asymptotic_of_isWTTriple`,
  `Papers.arxiv_2610_36207.addDiam_ge_golomb_asymptotic_of_isWTTriple`,
  `Papers.arxiv_2610_36207.card_le_golomb_asymptotic_of_one_le`,
  `Papers.arxiv_2610_36207.card_le_sidon_asymptotic_of_isWTTriple`,
  `Papers.arxiv_2610_36207.card_le_golomb_asymptotic_of_isWTTriple`,
  `Papers.arxiv_2610_36207.card_le_sidon_asymptotic_repaired`,
  `Papers.arxiv_2610_36207.card_le_sidon_asymptotic_of_table`,
  `Papers.arxiv_2610_36207.card_le_sidon_asymptotic_of_exact`: unconditional asymptotic Sidon and
  $\gamma$-Golomb diameter and interval-cardinality bounds from `(10, 0.944814, 0.941259)` and
  `(10, bestBAlpha, bestBBeta)`, including the full verbatim `+ 0.44466` bound for all `1 ≤ γ` and
  `max 483 (γ + 1) ≤ #A`.

## Source correspondence

Corresponds to Corollaries 1, 2, 3,
Lemma 1, and Claim 6 of `main.tex`
(`arXiv:2610.36207`).

## Formalization Notes

* In Corollary 1 (`main.tex` line 484), the specific algebraic deduction from
  Eq. (4) or Eq. (1) fails at `(k, N) = (30, 617)`. Optimizing the
  witness scaling parameter inside Theorem 2.1 via
  `card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple` yields `#A ≤ √N + √(α * β * (#A - 1))`, which
  together with `card_le_sidon_of_le_32` proves the exact `+ 0.447` bound unconditionally for all
  `N` and `#A` in `card_le_sidon_of_isWTTriple`.
* In Corollary 2 and Corollary 3 (`main.tex` lines 490--492), the specific
  algebraic deduction from Eq. (1) fails at `γ = 1` below `#A = 9350` (witnessed
  at `(483, 213700)`). Using `card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple` directly proves the
  exact `+ 0.44466` bound unconditionally for all `1 ≤ γ` and `max 483 (γ + 1) ≤ #A` in
  `card_le_golomb_asymptotic_of_one_le` and `card_le_sidon_asymptotic_of_isWTTriple`.
* Claim 6 states `(10, α₀, β₀)` as a WT-triple while Lemma 1 and
  Table 1 list `(10, 0.944814, 0.941259)` as a strong WT-triple; `BestBWitness`
  establishes `IsStrongWTTriple` directly, and we provide both `IsStrongWTTriple` and `IsWTTriple`
  theorems.
-/

public section

namespace Papers.arxiv_2610_36207

open Finset
open scoped Finset

section UnconditionalStepEnsembleBounds

private lemma stepEnsemble_threshold_18 :
    4 * (1 + 2 * Real.sqrt ((5 / 9 : ℝ) / (16 / 9))) ^ 2 ≤ 18 := by
  have hdiv : (5 / 9 : ℝ) / (16 / 9) = (1 / 4) ^ 2 * 5 := by ring
  have hsqrt : Real.sqrt ((5 / 9 : ℝ) / (16 / 9)) = Real.sqrt 5 / 4 := by
    rw [hdiv, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have h5_le : Real.sqrt 5 ≤ 9 / 4 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [hsqrt]
  linarith [show 4 * (1 + 2 * (Real.sqrt 5 / 4)) ^ 2 = 4 + 4 * Real.sqrt 5 + Real.sqrt 5 ^ 2 by
    ring]

private lemma sqrt_sixteen_ninths_mul_five_ninths :
    Real.sqrt ((16 / 9 : ℝ) * (5 / 9)) = 4 * Real.sqrt 5 / 9 := by
  rw [show (16 / 9 : ℝ) * (5 / 9) = (4 / 9) ^ 2 * 5 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Unconditional improved diameter lower bounds for `γ`-Golomb rulers (`1 ≤ γ`, `γ + 1 ≤ #A`,
`18 ≤ #A`) proved purely under standard Lean axioms from the explicit step-function strong
WT-triple `(2, 16 / 9, 5 / 9)`, achieving leading second-order constant `8 * √5 / 9 < 2`. -/
theorem addDiam_ge_of_stepEnsemble_unconditional {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ}
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : γ + 1 ≤ #A) (hk18 : 18 ≤ #A) :
    (#A : ℝ) ^ 2 / (γ : ℝ) *
        (1 / (1 + ((#A : ℝ) - (γ : ℝ)) * (#A : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * Real.sqrt 5 / 9)) -
          (4 * Real.sqrt 5 / 9) / (#A : ℝ) ^ (1 / 2 : ℝ)) - 1 ≤ (addDiam A : ℝ) ∧
      ((#A : ℝ) ^ 2 - (8 * Real.sqrt 5 / 9) * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) ≤
        (addDiam A : ℝ) := by
  have hWT : IsWTTriple 2 (16 / 9) (5 / 9) :=
    isStrongWTTriple_two_sixteen_ninths_five_ninths.isWTTriple
  have hk0 : 4 * (1 + 2 * Real.sqrt ((5 / 9 : ℝ) / (16 / 9))) ^ 2 ≤ (#A : ℝ) :=
    stepEnsemble_threshold_18.trans (by exact_mod_cast hk18)
  refine ⟨?_, ?_⟩
  · have hexp := addDiam_ge_of_isWTTriple hγ hG hk hWT hk0
    rwa [sqrt_sixteen_ninths_mul_five_ninths] at hexp
  · have hpuis := addDiam_ge_puiseux_of_isWTTriple hγ hG hk hWT hk0 (by norm_num)
    rw [sqrt_sixteen_ninths_mul_five_ninths] at hpuis
    have hγ_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
    have hγ_ge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
    have hk_ge18 : (18 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk18
    have hr_ge4 : (4 : ℝ) ≤ Real.sqrt (#A : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith)
    have h5_ge2 : (2 : ℝ) ≤ Real.sqrt 5 :=
      Real.le_sqrt_of_sq_le (by norm_num)
    set k : ℝ := (#A : ℝ); set g : ℝ := (γ : ℝ); set r : ℝ := Real.sqrt k
    have hrem_nn : 0 ≤ ((16 / 9 : ℝ) * (5 / 9)) * k +
        (4 * Real.sqrt 5 / 9) * (g - (16 / 9) * (5 / 9)) * r +
        ((16 / 9) * (5 / 9)) * ((16 / 9) * (5 / 9) - 2 * g) - g := by
      have hid : ((16 / 9 : ℝ) * (5 / 9)) * k +
          (4 * Real.sqrt 5 / 9) * (g - (16 / 9) * (5 / 9)) * r +
          ((16 / 9) * (5 / 9)) * ((16 / 9) * (5 / 9) - 2 * g) - g =
          (80 / 81) * (k - 18) + (4 * Real.sqrt 5 / 729) * r +
            (g - 1) * ((4 * Real.sqrt 5 / 9) * r - 241 / 81) + 103519 / 6561 := by ring
      have hg_coef : 0 ≤ (4 * Real.sqrt 5 / 9) * r - 241 / 81 := by nlinarith
      have hg_term : 0 ≤ (g - 1) * ((4 * Real.sqrt 5 / 9) * r - 241 / 81) :=
        mul_nonneg (by linarith) hg_coef
      rw [hid]
      nlinarith
    have hdiv_le : (k ^ 2 - (8 * Real.sqrt 5 / 9) * k ^ (3 / 2 : ℝ)) / g ≤
        (k ^ 2 - 2 * (4 * Real.sqrt 5 / 9) * k ^ (3 / 2 : ℝ) + ((16 / 9) * (5 / 9)) * k +
          (4 * Real.sqrt 5 / 9) * (g - (16 / 9) * (5 / 9)) * r +
          ((16 / 9) * (5 / 9)) * ((16 / 9) * (5 / 9) - 2 * g) - g) / g :=
      div_le_div_of_nonneg_right (by linarith) hγ_pos.le
    exact hdiv_le.trans hpuis

/-- Unconditional Sidon specialization of `addDiam_ge_of_stepEnsemble_unconditional` for finite
Sidon sets `A : Finset ℤ` with `18 ≤ #A`. -/
theorem addDiam_ge_sidon_of_stepEnsemble_unconditional {A : Finset ℤ}
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk18 : 18 ≤ #A) :
    (#A : ℝ) ^ 2 *
        (1 / (1 + ((#A : ℝ) - 1) * (#A : ℝ) ^ (-(3 / 2 : ℝ)) * (4 * Real.sqrt 5 / 9)) -
          (4 * Real.sqrt 5 / 9) / (#A : ℝ) ^ (1 / 2 : ℝ)) - 1 ≤ (addDiam A : ℝ) ∧
      (#A : ℝ) ^ 2 - (8 * Real.sqrt 5 / 9) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) := by
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have h := addDiam_ge_of_stepEnsemble_unconditional le_rfl hG (by omega) hk18
  simpa using h

/-- Unconditional global Sidon diameter lower bound strictly beating the Erdős--Turán constant `2`
for all `1 ≤ #A`: every nonempty finite Sidon set `A : Finset ℤ` satisfies
`(#A)^2 - (8 * √5 / 9) * (#A)^(3/2) ≤ addDiam A` with `8 * √5 / 9 < 2`. -/
theorem addDiam_ge_sidon_lt_two_unconditional {A : Finset ℤ} (hA : 1 ≤ #A)
    (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - (8 * Real.sqrt 5 / 9) * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) ∧
      8 * Real.sqrt 5 / 9 < 2 := by
  have h5_lt : Real.sqrt 5 < 9 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, by linarith⟩
  rcases le_or_gt #A 17 with h17 | h18
  · rcases eq_or_lt_of_le hA with h1 | h2
    · have hD0 : (0 : ℝ) ≤ (addDiam A : ℝ) := Nat.cast_nonneg _
      have h5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      rw [← h1]; norm_num; linarith
    · have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
      have hcmt := addDiam_ge_caicedoMartosTrujillo (γ := 1) le_rfl (by omega) hG
      rw [Nat.cast_one, div_one] at hcmt
      set r : ℝ := Real.sqrt (#A : ℝ)
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr_ge : (7 / 5 : ℝ) ≤ r := Real.le_sqrt_of_sq_le
        (by linarith [show (2 : ℝ) ≤ (#A : ℝ) by exact_mod_cast h2,
          show ((7 / 5 : ℝ) ^ 2) ≤ 2 by norm_num])
      have hr_le : r ≤ 33 / 8 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by linarith [show (#A : ℝ) ≤ 17 by exact_mod_cast h17,
          show (17 : ℝ) ≤ (33 / 8 : ℝ) ^ 2 by norm_num]⟩
      have hk_eq : (#A : ℝ) = r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg #A)).symm
      have hkr_eq : (#A : ℝ) ^ (3 / 2 : ℝ) = r ^ 3 := rpow_three_halves (Nat.cast_nonneg #A)
      have h5_ge : (223 / 100 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
      have hr3_le : r ^ 3 ≤ (33 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hr0 hr_le 3
      have hr2_ge : (7 / 5 : ℝ) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (by norm_num) hr_ge 2
      have hgap : (2 - 8 * Real.sqrt 5 / 9) * r ^ 3 ≤ r ^ 2 + r - 2 := by
        have hc : 2 - 8 * Real.sqrt 5 / 9 ≤ 2 - 8 * (223 / 100) / 9 := by linarith
        have hm : (2 - 8 * Real.sqrt 5 / 9) * r ^ 3 ≤
            (2 - 8 * (223 / 100) / 9) * (33 / 8 : ℝ) ^ 3 := by
          calc (2 - 8 * Real.sqrt 5 / 9) * r ^ 3
              ≤ (2 - 8 * (223 / 100) / 9) * r ^ 3 :=
                mul_le_mul_of_nonneg_right hc (pow_nonneg hr0 3)
            _ ≤ (2 - 8 * (223 / 100) / 9) * (33 / 8 : ℝ) ^ 3 :=
                mul_le_mul_of_nonneg_left hr3_le (by norm_num)
        linarith
      rw [hkr_eq, hk_eq] at hcmt ⊢
      linarith
  · exact (addDiam_ge_sidon_of_stepEnsemble_unconditional hS h18).2

end UnconditionalStepEnsembleBounds

section ExactWTTripleConstants

/-- Exact rational excess table parameter `α` for the `υ = 3` strong WT-triple with cardinality
threshold below `30`. -/
@[nolint defsWithUnderscore]
noncomputable def smallK0Alpha : ℝ :=
  (193779720907921494583047135253 : ℝ) / (3 * 2 ^ 95)

/-- Definitional unfolding of `smallK0Alpha`. -/
theorem smallK0Alpha_def :
    smallK0Alpha = (193779720907921494583047135253 : ℝ) / (3 * 2 ^ 95) := by rfl

/-- Exact rational window $L^2$ parameter `β` for the `υ = 3` strong WT-triple with cardinality
threshold below `30`. -/
@[nolint defsWithUnderscore]
noncomputable def smallK0Beta : ℝ :=
  (12202340518338097915331656565 : ℝ) / (9 * 2 ^ 91)

/-- Definitional unfolding of `smallK0Beta`. -/
theorem smallK0Beta_def :
    smallK0Beta = (12202340518338097915331656565 : ℝ) / (9 * 2 ^ 91) := by rfl

/-- Upper bound `smallK0Alpha ≤ 1.630563`. -/
theorem smallK0Alpha_le : smallK0Alpha ≤ 1.630563 := by
  rw [smallK0Alpha_def]; norm_num

/-- Upper bound `smallK0Beta ≤ 0.547610`. -/
theorem smallK0Beta_le : smallK0Beta ≤ 0.547610 := by
  rw [smallK0Beta_def]; norm_num

/-- Second-order constant bound `2 * √(smallK0Alpha * smallK0Beta) ≤ 1.8898801`. -/
theorem two_mul_sqrt_smallK0_le :
    2 * Real.sqrt (smallK0Alpha * smallK0Beta) ≤ 1.8898801 := by
  have hsqrt : Real.sqrt (smallK0Alpha * smallK0Beta) ≤ 1.8898801 / 2 := by
    rw [Real.sqrt_le_iff, smallK0Alpha_def, smallK0Beta_def]
    norm_num
  linarith

/-- Cardinality threshold bound `4 * (1 + 3 * √(smallK0Beta / smallK0Alpha))^2 ≤ 29.9986982`. -/
theorem threshold_smallK0_le :
    4 * (1 + 3 * Real.sqrt (smallK0Beta / smallK0Alpha)) ^ 2 ≤ 29.9986982 := by
  let x : ℝ := smallK0Beta / smallK0Alpha
  have hx_nn : 0 ≤ x := by dsimp [x]; rw [smallK0Alpha_def, smallK0Beta_def]; positivity
  have hr_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx_nn
  have hr_le : Real.sqrt x ≤ (29.9986982 - 4 - 36 * x) / 24 := by
    rw [Real.sqrt_le_iff]; dsimp [x]; rw [smallK0Alpha_def, smallK0Beta_def]; norm_num
  have hexp : 4 * (1 + 3 * Real.sqrt x) ^ 2 = 4 + 24 * Real.sqrt x + 36 * Real.sqrt x ^ 2 := by
    ring
  change 4 * (1 + 3 * Real.sqrt x) ^ 2 ≤ 29.9986982
  rw [hexp, hr_sq]
  linarith

/-- Discrete `K = 5` step-ensemble bridge at `υ = 3`: any `5`-atom nonnegative step-function
ensemble `(p, G, H)` satisfying the discrete WT-triple matrix constraints with parameters
`α ≤ smallK0Alpha` and `β ≤ smallK0Beta` yields `IsStrongWTTriple 3 smallK0Alpha smallK0Beta`. -/
theorem isStrongWTTriple_smallK0_of_discrete_matrices {N : ℕ} (hN : 0 < N)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : α ≤ smallK0Alpha) (hβ : β ≤ smallK0Beta)
    {p : Fin 5 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin 5 → Fin N → ℝ} {H : Fin 5 → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin 5) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (3 / (N : ℝ)) = 1)
    (hG_nonneg : ∀ i j, 0 ≤ G i j) (hH_nonneg : ∀ i j, 0 ≤ H i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (3 / (N : ℝ)) ≤ 2 * 3 + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (3 / (N : ℝ)) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin 5, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (3 / (N : ℝ))) :
    IsStrongWTTriple 3 smallK0Alpha smallK0Beta :=
  (isStrongWTTriple_of_discrete_matrices (by norm_num) hN (by norm_num) hα_pos hβ_pos
    hp_nonneg hp_sum hH_mid hG_norm hG_nonneg hH_nonneg hA_le hB_le hconv_grid).mono hα hβ

/-- Monotonicity reduction from `(3, smallK0Alpha, smallK0Beta)` to the rounded strong WT-triple
`(3, 1.630563, 0.547610)`. -/
theorem IsStrongWTTriple.table_smallk0_of_exact
    (h : IsStrongWTTriple 3 smallK0Alpha smallK0Beta) :
    IsStrongWTTriple 3 1.630563 0.547610 :=
  h.mono smallK0Alpha_le smallK0Beta_le

/-- Monotonicity reduction from `(3, smallK0Alpha, smallK0Beta)` to the rounded WT-triple
`(3, 1.630563, 0.547610)`. -/
theorem IsWTTriple.table_smallk0_of_exact
    (h : IsWTTriple 3 smallK0Alpha smallK0Beta) :
    IsWTTriple 3 1.630563 0.547610 :=
  h.mono smallK0Alpha_le smallK0Beta_le

/-- Unconditional proof of Appendix Claim 5: `(3, smallK0Alpha, smallK0Beta)`
is a strong WT-triple under standard Lean axioms. -/
theorem isStrongWTTriple_smallK0 :
    IsStrongWTTriple 3 smallK0Alpha smallK0Beta :=
  isStrongWTTriple_smallK0_rational.mono
    (by rw [smallK0Alpha_def]; norm_num) (by rw [smallK0Beta_def]; norm_num)

/-- Unconditional WT-triple specialization of `isStrongWTTriple_smallK0`. -/
theorem isWTTriple_smallK0 : IsWTTriple 3 smallK0Alpha smallK0Beta :=
  isStrongWTTriple_smallK0.isWTTriple

/-- Unconditional rounded strong WT-triple `(3, 1.630563, 0.547610)` from `Table 1`. -/
theorem isStrongWTTriple_smallK0_rounded : IsStrongWTTriple 3 1.630563 0.547610 :=
  isStrongWTTriple_smallK0.table_smallk0_of_exact

/-- Exact rational excess table parameter `α₀` for the asymptotic `υ = 10` WT-triple. -/
@[nolint defsWithUnderscore]
noncomputable def bestBAlpha : ℝ :=
  (((((24534927811575735074232072732714727979451900637084863352122 : ℝ) * 10 ^ 59 +
    68095831410090107899954872437715855867237470270581061955550) * 10 ^ 59 +
    70756187862800085525830942972173964247560024026270654818106) * 10 ^ 59 +
    70864505766255992189006831208767880323636547985259235591445) * 10 ^ 59 +
    13867197246825055699735993342348910137052272035579462663787) /
  (((((25968024015819018585255749413962888050874260032839104696162 : ℝ) * 10 ^ 59 +
    7527338283601181039792274031559691376644227380078582776222) * 10 ^ 59 +
    47583366127645288213594143153013277322919052741726652238862) * 10 ^ 59 +
    15485406618227891413397956115521280961039716282295125506672) * 10 ^ 59 +
    24642669840915160749996375246335775289250052685000000000000)

/-- Definitional unfolding of `bestBAlpha`. -/
theorem bestBAlpha_def :
    bestBAlpha =
      (((((24534927811575735074232072732714727979451900637084863352122 : ℝ) * 10 ^ 59 +
        68095831410090107899954872437715855867237470270581061955550) * 10 ^ 59 +
        70756187862800085525830942972173964247560024026270654818106) * 10 ^ 59 +
        70864505766255992189006831208767880323636547985259235591445) * 10 ^ 59 +
        13867197246825055699735993342348910137052272035579462663787) /
      (((((25968024015819018585255749413962888050874260032839104696162 : ℝ) * 10 ^ 59 +
        7527338283601181039792274031559691376644227380078582776222) * 10 ^ 59 +
        47583366127645288213594143153013277322919052741726652238862) * 10 ^ 59 +
        15485406618227891413397956115521280961039716282295125506672) * 10 ^ 59 +
        24642669840915160749996375246335775289250052685000000000000) := by rfl

/-- Exact rational window $L^2$ parameter `β₀` for the asymptotic `υ = 10` WT-triple. -/
@[nolint defsWithUnderscore]
noncomputable def bestBBeta : ℝ :=
  (1772130384572488116897712811968136530510904755768535954960651 : ℝ) /
    1882725390027397260273972602940280969126497650532485399838720

/-- Definitional unfolding of `bestBBeta`. -/
theorem bestBBeta_def :
    bestBBeta =
      (1772130384572488116897712811968136530510904755768535954960651 : ℝ) /
        1882725390027397260273972602940280969126497650532485399838720 := by rfl

/-- Upper bound `bestBAlpha ≤ 0.944814`. -/
theorem bestBAlpha_le : bestBAlpha ≤ 0.944814 := by
  rw [bestBAlpha_def]; norm_num

/-- Upper bound `bestBBeta ≤ 0.941259`. -/
theorem bestBBeta_le : bestBBeta ≤ 0.941259 := by
  rw [bestBBeta_def]; norm_num

/-- Second-order constant bound `2 * √(bestBAlpha * bestBBeta) ≤ 1.88607`. -/
theorem two_mul_sqrt_bestB_le :
    2 * Real.sqrt (bestBAlpha * bestBBeta) ≤ 1.88607 := by
  have hsqrt : Real.sqrt (bestBAlpha * bestBBeta) ≤ 1.88607 / 2 := by
    rw [Real.sqrt_le_iff, bestBAlpha_def, bestBBeta_def]
    norm_num
  linarith

/-- Cardinality threshold bound `4 * (1 + 10 * √(bestBBeta / bestBAlpha))^2 ≤ 482.4`. -/
theorem threshold_bestB_le :
    4 * (1 + 10 * Real.sqrt (bestBBeta / bestBAlpha)) ^ 2 ≤ 482.4 := by
  have hα_lb : (0.944813 : ℝ) ≤ bestBAlpha := by rw [bestBAlpha_def]; norm_num
  have hdiv : bestBBeta / bestBAlpha ≤ 0.941259 / 0.944813 :=
    div_le_div₀ (by norm_num) bestBBeta_le (by norm_num) hα_lb
  have hsqrt : Real.sqrt (bestBBeta / bestBAlpha) ≤ 99812 / 100000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hdiv.trans (by norm_num)⟩
  have h0 : 0 ≤ 1 + 10 * Real.sqrt (bestBBeta / bestBAlpha) := by positivity
  have h1 : 4 * (1 + 10 * (99812 / 100000 : ℝ)) ^ 2 ≤ 482.4 := by norm_num
  nlinarith

/-- Discrete `K = 6` step-ensemble bridge at `υ = 10` for `IsWTTriple`: any `6`-atom step-function
ensemble `(p, G, H)` with `G ≥ 0` satisfying the discrete WT-triple matrix constraints with
`α ≤ bestBAlpha` and `β ≤ bestBBeta` yields `IsWTTriple 10 bestBAlpha bestBBeta`. -/
theorem isWTTriple_bestB_of_discrete_matrices {N : ℕ} (hN : 0 < N)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : α ≤ bestBAlpha) (hβ : β ≤ bestBBeta)
    {p : Fin 6 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin 6 → Fin N → ℝ} {H : Fin 6 → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin 6) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (10 / (N : ℝ)) = 1)
    (hG_nonneg : ∀ i j, 0 ≤ G i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (10 / (N : ℝ)) ≤ 2 * 10 + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (10 / (N : ℝ)) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin 6, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (10 / (N : ℝ))) :
    IsWTTriple 10 bestBAlpha bestBBeta :=
  (isWTTriple_of_discrete_matrices (by norm_num) hN (by norm_num) hα_pos hβ_pos
    hp_nonneg hp_sum hH_mid hG_norm hG_nonneg hA_le hB_le hconv_grid).mono hα hβ

/-- Discrete `K = 6` step-ensemble bridge at `υ = 10` for `IsStrongWTTriple`: any `6`-atom
nonnegative step-function ensemble `(p, G, H)` satisfying the discrete WT-triple matrix constraints
with `α ≤ bestBAlpha` and `β ≤ bestBBeta` yields `IsStrongWTTriple 10 bestBAlpha bestBBeta`. -/
theorem isStrongWTTriple_bestB_of_discrete_matrices {N : ℕ} (hN : 0 < N)
    {α β : ℝ} (hα_pos : 0 < α) (hβ_pos : 0 < β)
    (hα : α ≤ bestBAlpha) (hβ : β ≤ bestBBeta)
    {p : Fin 6 → ℝ} (hp_nonneg : ∀ i, 0 ≤ p i) (hp_sum : ∑ i, p i = 1)
    {G : Fin 6 → Fin N → ℝ} {H : Fin 6 → Fin (3 * N) → ℝ}
    (hH_mid : ∀ (i : Fin 6) (j : Fin (3 * N)), N ≤ j.1 → j.1 < 2 * N → H i j = 1)
    (hG_norm : ∀ i, ∑ j : Fin N, G i j * (10 / (N : ℝ)) = 1)
    (hG_nonneg : ∀ i j, 0 ≤ G i j) (hH_nonneg : ∀ i j, 0 ≤ H i j)
    (hA_le : ∑ i, p i * (∑ j : Fin (3 * N), H i j ^ 2) * (10 / (N : ℝ)) ≤ 2 * 10 + α)
    (hB_le : ∑ i, p i * (∑ j : Fin N, G i j ^ 2) * (10 / (N : ℝ)) ≤ β)
    (hconv_grid : ∀ j : Fin (2 * N + 1),
      1 ≤ ∑ i : Fin 6, p i * (∑ a : Fin N, G i a * H i ⟨j.1 + a.1, by omega⟩) * (10 / (N : ℝ))) :
    IsStrongWTTriple 10 bestBAlpha bestBBeta :=
  (isStrongWTTriple_of_discrete_matrices (by norm_num) hN (by norm_num) hα_pos hβ_pos
    hp_nonneg hp_sum hH_mid hG_norm hG_nonneg hH_nonneg hA_le hB_le hconv_grid).mono hα hβ

/-- Monotonicity reduction from `(10, bestBAlpha, bestBBeta)` to the rounded strong WT-triple
`(10, 0.944814, 0.941259)`. -/
theorem IsStrongWTTriple.table_bestb_of_exact
    (h : IsStrongWTTriple 10 bestBAlpha bestBBeta) :
    IsStrongWTTriple 10 0.944814 0.941259 :=
  h.mono bestBAlpha_le bestBBeta_le

/-- Monotonicity reduction from `(10, bestBAlpha, bestBBeta)` to the rounded WT-triple
`(10, 0.944814, 0.941259)`. -/
theorem IsWTTriple.table_bestb_of_exact
    (h : IsWTTriple 10 bestBAlpha bestBBeta) :
    IsWTTriple 10 0.944814 0.941259 :=
  h.mono bestBAlpha_le bestBBeta_le

/-- Unconditional proof of Appendix Claim 6 (strong form):
`(10, bestBAlpha, bestBBeta)` is a strong WT-triple under standard Lean axioms. -/
theorem isStrongWTTriple_bestB :
    IsStrongWTTriple 10 bestBAlpha bestBBeta :=
  isStrongWTTriple_bestB_rational.mono
    (by rw [bestBAlpha_def]; norm_num) (by rw [bestBBeta_def]; norm_num)

/-- Unconditional WT-triple form of Appendix Claim 6. -/
theorem isWTTriple_bestB : IsWTTriple 10 bestBAlpha bestBBeta :=
  isStrongWTTriple_bestB.isWTTriple

/-- Unconditional proof of Lemma 1 and Table 1:
`(1, 1, 1)`, `(3, 1.630563, 0.547610)`, and `(10, 0.944814, 0.941259)` are all strong WT-triples
under standard Lean axioms. -/
theorem lem_wtTriples_strong :
    IsStrongWTTriple 1 1 1 ∧
      IsStrongWTTriple 3 1.630563 0.547610 ∧
      IsStrongWTTriple 10 0.944814 0.941259 :=
  ⟨isStrongWTTriple_one_one_one, isStrongWTTriple_smallK0_rounded, isStrongWTTriple_bestB_rounded⟩

end ExactWTTripleConstants

section ExplicitCorollaries

private lemma sidon_threshold_thirty :
    4 * (1 + 3 * Real.sqrt (0.547610 / 1.630563)) ^ 2 ≤ 30 := by
  have hsqrt : Real.sqrt (0.547610 / 1.630563) ≤ 17386 / 30000 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h1 : 4 * (1 + 3 * (17386 / 30000 : ℝ)) ^ 2 ≤ 30 := by norm_num
  have h0 : 0 ≤ 1 + 3 * Real.sqrt (0.547610 / 1.630563) := by positivity
  nlinarith

private lemma golomb_threshold_483 :
    4 * (1 + 10 * Real.sqrt (0.941259 / 0.944814)) ^ 2 ≤ 483 := by
  have hsqrt : Real.sqrt (0.941259 / 0.944814) ≤ 1997 / 2000 := by
    rw [Real.sqrt_le_iff]; norm_num
  have h1 : 4 * (1 + 10 * (1997 / 2000 : ℝ)) ^ 2 ≤ 483 := by norm_num
  have h0 : 0 ≤ 1 + 10 * Real.sqrt (0.941259 / 0.944814) := by positivity
  nlinarith

private lemma addDiam_ge_golomb_one_of_thirty_le
    {A : Finset ℤ} (hG : IsAddGolomb 1 (A : Set ℤ)) (hk : 30 ≤ #A) :
    (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ≤
      (addDiam A : ℝ) := by
  have hk_real : (30 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk
  have hbase := addDiam_ge_of_isWTTriple' (γ := 1) le_rfl hG (by omega)
    isStrongWTTriple_smallK0_rounded.isWTTriple (sidon_threshold_thirty.trans hk_real)
  rw [Nat.cast_one, div_one] at hbase
  set k : ℝ := (#A : ℝ); set r : ℝ := Real.sqrt k
  set c : ℝ := Real.sqrt (1.630563 * 0.547610)
  have hk_pos : 0 < k := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_le : c ≤ 0.945 := by rw [Real.sqrt_le_iff]; norm_num
  have harg_le : (k - 1) * c / (k * r) ≤ 0.945 / r := by
    have h2 : (k - 1) * c / (k * r) ≤ k * 0.945 / (k * r) :=
      div_le_div_of_nonneg_right (by nlinarith) (mul_pos hk_pos hr_pos).le
    rwa [mul_div_mul_left _ _ hk_pos.ne'] at h2
  have hden1 : 0 < 1 + (k - 1) * c / (k * r) := by
    have : 0 ≤ k - 1 := by linarith
    positivity
  have hinv : 1 / (1 + 0.945 / r) ≤ 1 / (1 + (k - 1) * c / (k * r)) :=
    one_div_le_one_div_of_le hden1 (add_le_add le_rfl harg_le)
  have hdiv : c / r ≤ 0.945 / r := div_le_div_of_nonneg_right hc_le hr_pos.le
  have hcmp : k ^ 2 * (1 / (1 + 0.945 / r) - 0.945 / r) - 1 ≤
      k ^ 2 * (1 / (1 + (k - 1) * c / (k * r)) - c / r) - 1 := by gcongr
  exact hcmp.trans hbase

private lemma sidon_weak_le_explicit {A : Finset ℤ} (hA : 2 ≤ #A) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤
      (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 := by
  set k : ℝ := (#A : ℝ); set r : ℝ := Real.sqrt k
  have hk_ge2 : 2 ≤ k := by dsimp [k]; exact_mod_cast hA
  have hk_pos : 0 < k := by linarith
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
  have hr_ge : (7 / 5 : ℝ) ≤ r :=
    Real.le_sqrt_of_sq_le (by linarith [show ((7 / 5 : ℝ) ^ 2) ≤ 2 by norm_num])
  have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hkr : k ^ (3 / 2 : ℝ) = k * r := by
    rw [rpow_three_halves hk_pos.le, pow_succ', Real.sq_sqrt hk_pos.le, mul_comm]
  have hden_pos : 0 < r + 0.945 := by linarith
  have hid : k ^ 2 * (1 / (1 + 0.945 / r) - 0.945 / r) - 1 - (k ^ 2 - 1.89 * (k * r)) =
      (0.945 ^ 2 * r ^ 3 - r - 0.945) / (r + 0.945) := by
    rw [← hr_sq]; field_simp [hr_pos.ne', hden_pos.ne']; ring
  have hnum_nn : 0 ≤ 0.945 ^ 2 * r ^ 3 - r - 0.945 := by
    have : 2 * r ≤ r ^ 3 := by rw [pow_succ', hr_sq]; nlinarith
    nlinarith
  rw [hkr]; linarith [div_nonneg hnum_nn hden_pos.le]

/-- Unconditional explicit Sidon diameter lower bound with zero external
optimal-Golomb-ruler assumptions: every finite Sidon set `A : Finset ℤ` with `2 ≤ #A` satisfies
`(#A)^2 - 1.89 * (#A)^(3/2) ≤ (#A)^2 * (1 / (1 + 0.945 / √#A) - 0.945 / √#A) - 1 ≤ addDiam A`. -/
theorem addDiam_ge_sidon_of_isWTTriple
    {A : Finset ℤ} (hA : 2 ≤ #A) (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤
        (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ∧
      (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ≤
        (addDiam A : ℝ) := by
  refine ⟨sidon_weak_le_explicit hA, ?_⟩
  rcases le_or_gt #A 32 with h32 | h33
  · exact addDiam_ge_sidon_of_le_32 (by omega) h32 hS
  · exact addDiam_ge_golomb_one_of_thirty_le ((isAddGolomb_one_iff_isAddSidon _).mpr hS) (by omega)

/-- Convenience `IsAddGolomb 1` form of `addDiam_ge_sidon_of_isWTTriple`. -/
theorem addDiam_ge_golomb_one_of_isWTTriple
    {A : Finset ℤ} (hA : 2 ≤ #A) (hG : IsAddGolomb 1 (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤
        (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ∧
      (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ≤
        (addDiam A : ℝ) :=
  addDiam_ge_sidon_of_isWTTriple hA ((isAddGolomb_one_iff_isAddSidon _).mp hG)

/-- Unconditional weakened Sidon diameter lower bound: every finite Sidon set `A : Finset ℤ` with
`1 ≤ #A` satisfies `(#A)^2 - 1.89 * (#A)^(3/2) ≤ addDiam A`. -/
theorem addDiam_ge_sidon_weak_of_isWTTriple
    {A : Finset ℤ} (hA : 1 ≤ #A) (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) := by
  rcases le_or_gt #A 82 with h82 | h83
  · exact addDiam_ge_sidon_weak_of_le_82 hA h82 hS
  · exact (sidon_weak_le_explicit (by omega)).trans
      (addDiam_ge_golomb_one_of_thirty_le ((isAddGolomb_one_iff_isAddSidon _).mpr hS) (by omega))

/-- Convenience `IsAddGolomb 1` form of `addDiam_ge_sidon_weak_of_isWTTriple`. -/
theorem addDiam_ge_golomb_one_weak_of_isWTTriple
    {A : Finset ℤ} (hA : 1 ≤ #A) (hG : IsAddGolomb 1 (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) :=
  addDiam_ge_sidon_weak_of_isWTTriple hA ((isAddGolomb_one_iff_isAddSidon _).mp hG)

private lemma card_le_poly_core (k r g c u c_ub c0 C g_min r_min a : ℝ)
    (hr_sq : r ^ 2 = k) (hg_pos : 0 < g) (hg_min : g_min ≤ g)
    (hc_ub_pos : 0 < c_ub) (hc_nn : 0 ≤ c) (hc_le : c ≤ c_ub)
    (hc0 : 0 ≤ c0) (hd0 : 0 ≤ C - c0 ^ 2 / 4) (ha0 : 0 ≤ a)
    (ha_sq : 8 * a ≤ (C - c0 ^ 2 / 4) ^ 2) (hr_min_pos : 0 < r_min) (hr_ge : r_min ≤ r)
    (hkg_nn : 0 ≤ r ^ 2 - g) (hu_nn : 0 ≤ u)
    (hM_min : 0 ≤ r_min - (C - c0 ^ 2 / 4) / (2 * r_min) - a / r_min ^ 3)
    (h_lb : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ u ^ 4 / g)
    (hpoly : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 16 * ((r_min + t) ^ 15 * ((r_min + t) ^ 4 - c_ub * (r_min + t) ^ 3 -
            c_ub ^ 2 * ((r_min + t) ^ 2 - g_min))) -
          (2 * (r_min + t) ^ 4 - c0 * (r_min + t) ^ 3 -
            (C - c0 ^ 2 / 4) * (r_min + t) ^ 2 - 2 * a) ^ 4 *
            ((r_min + t) ^ 3 + c_ub * ((r_min + t) ^ 2 - g_min))) :
    k ≤ u ^ 2 + c0 * u + C := by
  have hr_pos : 0 < r := hr_min_pos.trans_le hr_ge
  have hden1_pos : 0 < 1 + (r ^ 2 - g) * c / (r ^ 2 * r) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg hkg_nn hc_nn) (pow_pos hr_pos 3).le)
  have hD_pos : 0 < r ^ 3 + c_ub * (r ^ 2 - g) :=
    add_pos_of_pos_of_nonneg (pow_pos hr_pos 3) (mul_nonneg hc_ub_pos.le hkg_nn)
  have h1_eq : 1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r) =
      (r ^ 3 + c_ub * (r ^ 2 - g)) / r ^ 3 := by field_simp [hr_pos.ne']
  have h2 : (r ^ 2 - g) * c / (r ^ 2 * r) ≤ (r ^ 2 - g) * c_ub / (r ^ 2 * r) := by gcongr
  have h3 : 1 / (1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r)) - c_ub / r ≤
      1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r := by
    have hi := one_div_le_one_div_of_le hden1_pos (add_le_add le_rfl h2)
    have hd := div_le_div_of_nonneg_right hc_le hr_pos.le
    linarith
  have h4 : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r)) - c_ub / r) ≤ u ^ 4 / g :=
    (mul_le_mul_of_nonneg_left h3 (div_nonneg (pow_pos hr_pos 4).le hg_pos.le)).trans h_lb
  have hcmp_ub : r ^ 4 * (1 / (1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r)) - c_ub / r) ≤ u ^ 4 := by
    have hmul := mul_le_mul_of_nonneg_left h4 hg_pos.le
    calc r ^ 4 * (1 / (1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r)) - c_ub / r)
        = g * (r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r)) - c_ub / r)) := by
            field_simp [hg_pos.ne']
      _ ≤ g * (u ^ 4 / g) := hmul
      _ = u ^ 4 := by field_simp [hg_pos.ne']
  have hpoly_ub : r ^ 3 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g)) ≤
      u ^ 4 * (r ^ 3 + c_ub * (r ^ 2 - g)) := by
    have hid_lhs : r ^ 4 * (1 / (1 + (r ^ 2 - g) * c_ub / (r ^ 2 * r)) - c_ub / r) =
        r ^ 3 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g)) /
          (r ^ 3 + c_ub * (r ^ 2 - g)) := by
      rw [h1_eq, one_div_div]; field_simp [hr_pos.ne', hD_pos.ne']; ring
    rw [hid_lhs] at hcmp_ub; exact (div_le_iff₀ hD_pos).mp hcmp_ub
  by_contra! hgt
  rw [← hr_sq] at hgt
  have hsq_lt : (u + c0 / 2) ^ 2 < r ^ 2 - (C - c0 ^ 2 / 4) := by linarith
  let M : ℝ := r - (C - c0 ^ 2 / 4) / (2 * r) - a / r ^ 3
  have hM_sq : r ^ 2 - (C - c0 ^ 2 / 4) ≤ M ^ 2 := by
    have hidM : M ^ 2 - (r ^ 2 - (C - c0 ^ 2 / 4)) =
        ((C - c0 ^ 2 / 4) ^ 2 - 8 * a) / (4 * r ^ 2) +
          a * (C - c0 ^ 2 / 4) / r ^ 4 + a ^ 2 / r ^ 6 := by
      dsimp [M]; field_simp [hr_pos.ne']; ring
    have h1a : 0 ≤ ((C - c0 ^ 2 / 4) ^ 2 - 8 * a) / (4 * r ^ 2) :=
      div_nonneg (by linarith) (by positivity)
    have h2a : 0 ≤ a * (C - c0 ^ 2 / 4) / r ^ 4 := div_nonneg (mul_nonneg ha0 hd0) (by positivity)
    have h3a : 0 ≤ a ^ 2 / r ^ 6 := div_nonneg (sq_nonneg a) (pow_pos hr_pos 6).le
    linarith
  have hM_nn : 0 ≤ M := by
    have h1a := div_le_div_of_nonneg_left hd0 (by positivity) (by linarith : 2 * r_min ≤ 2 * r)
    have h2a := div_le_div_of_nonneg_left ha0 (pow_pos hr_min_pos 3)
      (pow_le_pow_left₀ hr_min_pos.le hr_ge 3)
    dsimp [M]; linarith
  have hu_half_lt : u + c0 / 2 < M := by
    have huc_nn : 0 ≤ u + c0 / 2 := add_nonneg hu_nn (div_nonneg hc0 zero_le_two)
    nlinarith [lt_of_lt_of_le hsq_lt hM_sq]
  have hu4_lt : u ^ 4 < (M - c0 / 2) ^ 4 := pow_lt_pow_left₀ (by linarith) hu_nn (by norm_num)
  have hM_eq : M - c0 / 2 =
      (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) / (2 * r ^ 3) := by
    dsimp [M]; field_simp [hr_pos.ne']; ring
  have h16_lt : 16 * r ^ 12 * u ^ 4 <
      (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4 := by
    rw [hM_eq, div_pow, show (2 * r ^ 3) ^ 4 = 16 * r ^ 12 by ring] at hu4_lt
    have := (lt_div_iff₀ (mul_pos (by norm_num) (pow_pos hr_pos 12))).mp hu4_lt
    linarith
  have hcontra1 : 16 * r ^ 15 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g)) <
      (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4 *
        (r ^ 3 + c_ub * (r ^ 2 - g)) := by
    calc 16 * r ^ 15 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g))
        = 16 * r ^ 12 * (r ^ 3 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g))) := by ring
      _ ≤ 16 * r ^ 12 * (u ^ 4 * (r ^ 3 + c_ub * (r ^ 2 - g))) :=
          mul_le_mul_of_nonneg_left hpoly_ub (mul_nonneg (by norm_num) (pow_pos hr_pos 12).le)
      _ = (16 * r ^ 12 * u ^ 4) * (r ^ 3 + c_ub * (r ^ 2 - g)) := by ring
      _ < _ := mul_lt_mul_of_pos_right h16_lt hD_pos
  have hpoly_at_r := hpoly (r - r_min) (sub_nonneg.mpr hr_ge)
  rw [show r_min + (r - r_min) = r by ring] at hpoly_at_r
  have hg_cmp : 0 ≤ (16 * (r ^ 15 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g))) -
        (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4 *
          (r ^ 3 + c_ub * (r ^ 2 - g))) -
      (16 * (r ^ 15 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g_min))) -
        (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4 *
          (r ^ 3 + c_ub * (r ^ 2 - g_min))) := by
    have hdiff : (16 * (r ^ 15 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g))) -
          (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4 *
            (r ^ 3 + c_ub * (r ^ 2 - g))) -
        (16 * (r ^ 15 * (r ^ 4 - c_ub * r ^ 3 - c_ub ^ 2 * (r ^ 2 - g_min))) -
          (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4 *
            (r ^ 3 + c_ub * (r ^ 2 - g_min))) =
        (g - g_min) * c_ub * (16 * c_ub * r ^ 15 +
          (2 * r ^ 4 - c0 * r ^ 3 - (C - c0 ^ 2 / 4) * r ^ 2 - 2 * a) ^ 4) := by ring
    rw [hdiff]; positivity
  linarith

private lemma card_le_of_shifted_poly {γ : ℕ} (hγ : 1 ≤ γ) {N : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hG : IsAddGolomb γ (A : Set ℤ))
    {υ α β : ℝ} (hWT : IsWTTriple υ α β) (hk_ge : γ + 1 ≤ #A)
    (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ))
    (c_ub c0 C g_min r_min a : ℝ) (hg_min : g_min ≤ (γ : ℝ))
    (hc_ub_pos : 0 < c_ub) (hc_ub : α * β ≤ c_ub ^ 2)
    (hc0 : 0 ≤ c0) (hd0 : 0 ≤ C - c0 ^ 2 / 4) (ha0 : 0 ≤ a)
    (ha_sq : 8 * a ≤ (C - c0 ^ 2 / 4) ^ 2)
    (hr_min_pos : 0 < r_min) (hr_min_sq : r_min ^ 2 ≤ (#A : ℝ))
    (hM_min : 0 ≤ r_min - (C - c0 ^ 2 / 4) / (2 * r_min) - a / r_min ^ 3)
    (hpoly : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 16 * ((r_min + t) ^ 15 * ((r_min + t) ^ 4 - c_ub * (r_min + t) ^ 3 -
            c_ub ^ 2 * ((r_min + t) ^ 2 - g_min))) -
          (2 * (r_min + t) ^ 4 - c0 * (r_min + t) ^ 3 -
            (C - c0 ^ 2 / 4) * (r_min + t) ^ 2 - 2 * a) ^ 4 *
            ((r_min + t) ^ 3 + c_ub * ((r_min + t) ^ 2 - g_min))) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
      c0 * ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ) + C := by
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hdiam_le : (addDiam A : ℝ) + 1 ≤ (N : ℝ) := by
    have hmin : (1 : ℤ) ≤ A.min' hA_ne := (Finset.mem_Icc.mp (hA (A.min'_mem hA_ne))).1
    have hmax : A.max' hA_ne ≤ (N : ℤ) := (Finset.mem_Icc.mp (hA (A.max'_mem hA_ne))).2
    exact_mod_cast (by rw [coe_addDiam hA_ne]; omega : (addDiam A : ℤ) + 1 ≤ (N : ℤ))
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have h0 : (0 : ℝ) ≤ (addDiam A : ℝ) := Nat.cast_nonneg _; linarith
  have hg_pos : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hWT_lb := addDiam_ge_of_isWTTriple' hγ hG hk_ge hWT hk0
  set k : ℝ := (#A : ℝ); set r : ℝ := Real.sqrt k; set g : ℝ := (γ : ℝ)
  set c : ℝ := Real.sqrt (α * β); set u : ℝ := (g * (N : ℝ)) ^ (1 / 4 : ℝ)
  have hk_pos : 0 < k := by dsimp [k]; exact_mod_cast (by omega : 0 < #A)
  have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hu_sq : u ^ 2 = Real.sqrt (g * (N : ℝ)) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hg_pos.le hN_pos.le),
      show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  have hu_pow4 : u ^ 4 = g * (N : ℝ) := by
    dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hg_pos.le hN_pos.le),
      show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hkg_nn : 0 ≤ r ^ 2 - g := by
    have : (γ : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : γ ≤ #A)
    rw [hr_sq]; dsimp [k, g]; linarith
  have h_lb : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ u ^ 4 / g := by
    rw [← hr_sq] at hWT_lb
    have h1 : r ^ 4 / g * (1 / (1 + (r ^ 2 - g) * c / (r ^ 2 * r)) - c / r) ≤ (N : ℝ) := by
      rw [show (r ^ 2) ^ 2 = r ^ 4 by ring] at hWT_lb; linarith
    rwa [hu_pow4, mul_div_cancel_left₀ _ hg_pos.ne']
  rw [← hu_sq]
  exact card_le_poly_core k r g c u c_ub c0 C g_min r_min a hr_sq hg_pos hg_min hc_ub_pos
    (Real.sqrt_nonneg _) (Real.sqrt_le_iff.mpr ⟨hc_ub_pos.le, hc_ub⟩) hc0 hd0 ha0 ha_sq
    hr_min_pos (Real.le_sqrt_of_sq_le hr_min_sq) hkg_nn
    (Real.rpow_nonneg (mul_nonneg hg_pos.le hN_pos.le) _) hM_min h_lb hpoly

private lemma card_le_of_shifted_poly_deg10 {γ : ℕ} (hγ : 1 ≤ γ) {N : ℕ} {A : Finset ℤ}
    (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ)) (hG : IsAddGolomb γ (A : Set ℤ))
    {υ α β : ℝ} (hWT : IsWTTriple υ α β) (hk_ge : γ + 1 ≤ #A)
    (hk0 : 4 * (1 + υ * Real.sqrt (β / α)) ^ 2 ≤ (#A : ℝ))
    (c_ub c0 C g_min r_min : ℝ) (hg_min : g_min ≤ (γ : ℝ))
    (hc_ub_pos : 0 < c_ub) (hc_ub : α * β ≤ c_ub ^ 2)
    (hc0 : 0 ≤ c0) (hd0 : 0 ≤ C - c0 ^ 2 / 4)
    (hr_min_pos : 0 < r_min) (hr_min_sq : r_min ^ 2 ≤ (#A : ℝ))
    (hM_min : 0 ≤ r_min - (C - c0 ^ 2 / 4) / (2 * r_min))
    (hpoly : ∀ t : ℝ, 0 ≤ t →
      0 ≤ 16 * ((r_min + t) ^ 7 * ((r_min + t) ^ 4 - c_ub * (r_min + t) ^ 3 -
            c_ub ^ 2 * ((r_min + t) ^ 2 - g_min))) -
          (2 * (r_min + t) ^ 2 - c0 * (r_min + t) - (C - c0 ^ 2 / 4)) ^ 4 *
            ((r_min + t) ^ 3 + c_ub * ((r_min + t) ^ 2 - g_min))) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
      c0 * ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ) + C := by
  refine card_le_of_shifted_poly hγ hA hG hWT hk_ge hk0 c_ub c0 C g_min r_min 0
    hg_min hc_ub_pos hc_ub hc0 hd0 le_rfl (by simpa using sq_nonneg _) hr_min_pos hr_min_sq
    (by simpa using hM_min) (fun t ht ↦ ?_)
  have hid : 16 * ((r_min + t) ^ 15 * ((r_min + t) ^ 4 - c_ub * (r_min + t) ^ 3 -
        c_ub ^ 2 * ((r_min + t) ^ 2 - g_min))) -
      (2 * (r_min + t) ^ 4 - c0 * (r_min + t) ^ 3 -
        (C - c0 ^ 2 / 4) * (r_min + t) ^ 2 - 2 * 0) ^ 4 *
        ((r_min + t) ^ 3 + c_ub * ((r_min + t) ^ 2 - g_min)) =
      (r_min + t) ^ 8 * (16 * ((r_min + t) ^ 7 * ((r_min + t) ^ 4 - c_ub * (r_min + t) ^ 3 -
          c_ub ^ 2 * ((r_min + t) ^ 2 - g_min))) -
        (2 * (r_min + t) ^ 2 - c0 * (r_min + t) - (C - c0 ^ 2 / 4)) ^ 4 *
          ((r_min + t) ^ 3 + c_ub * ((r_min + t) ^ 2 - g_min))) := by ring
  rw [hid]; exact mul_nonneg (pow_nonneg (by linarith) 8) (hpoly t ht)

/-- Unconditional repaired Sidon interval-cardinality upper bound for `30 ≤ #A`: every Sidon set
`A ⊆ [1, N]` with `30 ≤ #A` satisfies `#A ≤ √N + 0.945 * N^(1/4) + 0.472`. -/
theorem card_le_sidon_repaired_of_thirty_le
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 30 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.472 := by
  have hk_real : (30 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have hbase := card_le_of_shifted_poly_deg10 (γ := 1) le_rfl hA hG
    isStrongWTTriple_smallK0_rounded.isWTTriple (by omega)
    (sidon_threshold_thirty.trans hk_real) (8993 / 9517) 0.945 0.472 1 (547 / 100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (fun t ht ↦ ?_)
  · simpa using hbase
  · have hid : 16 * ((547 / 100 + t) ^ 7 * ((547 / 100 + t) ^ 4 -
          8993 / 9517 * (547 / 100 + t) ^ 3 -
          (8993 / 9517) ^ 2 * ((547 / 100 + t) ^ 2 - 1))) -
        (2 * (547 / 100 + t) ^ 2 - 0.945 * (547 / 100 + t) - (0.472 - 0.945 ^ 2 / 4)) ^ 4 *
          ((547 / 100 + t) ^ 3 + 8993 / 9517 * ((547 / 100 + t) ^ 2 - 1)) =
      ((4851892030769356230373235746752745065817 : ℝ) /
        (59358110679040000000000000000000000 : ℝ)) + t * (
      ((615555955250583442287967375295594955221 : ℝ) /
        (5935811067904 * 10 ^ 20 : ℝ)) + t * (
      ((1651124181379834616736863505661967743 : ℝ) /
        (1187162213580800000000000000000 : ℝ)) + t * (
      ((10074330627245826663134939837658187 : ℝ) / (11871622135808000000000000000 : ℝ)) + t * (
      ((5528906536012809825947423917229 : ℝ) / (18549409587200000000000000 : ℝ)) + t * (
      ((759147613109525967754928119 : ℝ) / (11593380992000000000000 : ℝ)) + t * (
      ((106612326424012665742491 : ℝ) / (11593380992000000000 : ℝ)) + t * (
      ((233753557825332694391 : ℝ) / (289834524800000000 : ℝ)) + t * (
      ((7348428899808273 : ℝ) / (181146578000000 : ℝ)) + t * (
      ((104104567491 : ℝ) / (113216611250 : ℝ)) + t * (
      ((452 : ℝ) / (237925 : ℝ)))))))))))) := by ring
    rw [hid]; positivity

/-- Unconditional unified repaired Sidon interval-cardinality upper bound for all cardinalities
`#A` with zero external optimal-Golomb-ruler assumptions: every Sidon set `A ⊆ [1, N]` satisfies
`#A ≤ √N + 0.945 * N^(1/4) + 0.472`. -/
theorem card_le_sidon_repaired
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.472 := by
  rcases le_or_gt #A 32 with h32 | h33
  · have hsmall := card_le_sidon_of_le_32 h32 hS fun a ha ↦ Finset.mem_Icc.mp (hA ha)
    linarith
  · exact card_le_sidon_repaired_of_thirty_le hA hS (by omega)

/-- Unconditional exact `+ 0.447` Sidon interval-cardinality upper bound for `920 ≤ #A` from the
`υ = 3` WT-triple alone: any Sidon set `A ⊆ [1, N]` with `920 ≤ #A` satisfies
`#A ≤ √N + 0.945 * N^(1/4) + 0.447`. -/
theorem card_le_sidon_exact_of_large
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 920 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 := by
  have hk_real : (920 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have hbase := card_le_of_shifted_poly (γ := 1) le_rfl hA hG
    isStrongWTTriple_smallK0_rounded.isWTTriple (by omega)
    (sidon_threshold_thirty.trans (by linarith)) (8993 / 9517) 0.945 0.447 1 (30331 / 1000)
    (31 / 5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num) (fun t ht ↦ ?_)
  · simpa using hbase
  · have hid : 16 * ((30331 / 1000 + t) ^ 15 * ((30331 / 1000 + t) ^ 4 -
          8993 / 9517 * (30331 / 1000 + t) ^ 3 -
          (8993 / 9517) ^ 2 * ((30331 / 1000 + t) ^ 2 - 1))) -
        (2 * (30331 / 1000 + t) ^ 4 - 0.945 * (30331 / 1000 + t) ^ 3 -
          (0.447 - 0.945 ^ 2 / 4) * (30331 / 1000 + t) ^ 2 - 2 * (31 / 5000)) ^ 4 *
          ((30331 / 1000 + t) ^ 3 + 8993 / 9517 * ((30331 / 1000 + t) ^ 2 - 1)) =
      (((33892603163902326059849794208195460495 : ℝ) * 10 ^ 50 +
          37213728179460274408704411858365290672310536239497) /
        (4637352396800000000000000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((3473008874253905464424880572444821498 : ℝ) * 10 ^ 50 +
          48210047426078157336712912855160275081570832893281) /
        ((46373523968 : ℝ) * 10 ^ 53)) + t * (
      (((1861442864243979355903906062791645 : ℝ) * 10 ^ 50 +
          19073473054262627534447207997159161283093623079111) /
        (4637352396800000000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((469849161745607158787985511779 : ℝ) * 10 ^ 50 +
          3390449421911818127856599536218458523080840318487) /
        (4637352396800000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((7406980951129881981400029 : ℝ) * 10 ^ 50 +
          60169465738570780274594982466440955122518289860737) /
        (463735239680000000000000000000000000000000000000000000 : ℝ)) + t * (
      ((408259533692207782390812457194107639022774116524432043833571641037403173 : ℝ) /
        (2318676198400000000000000000000000000000000000000000 : ℝ)) + t * (
      ((33391755668103703389488912418188434761071781229663836450699786472519 : ℝ) /
        (2318676198400000000000000000000000000000000000000 : ℝ)) + t * (
      ((2098068129800353087244416255955938508435370851634277745025030119 : ℝ) /
        (2318676198400000000000000000000000000000000000 : ℝ)) + t * (
      ((206856324954588851882690707850226099692828985312974554911181 : ℝ) /
        (4637352396800000000000000000000000000000000 : ℝ)) + t * (
      ((1619798652457287404681618574410185759693113345790449473 : ℝ) /
        (927470479360000000000000000000000000000 : ℝ)) + t * (
      ((253257161068360962388439495150273679875215657635451 : ℝ) /
        (4637352396800000000000000000000000000 : ℝ)) + t * (
      ((6324229134784283251151327038864679713040205483 : ℝ) /
        (4637352396800000000000000000000000 : ℝ)) + t * (
      ((7836377138752950104056777624466349386173 : ℝ) /
        (289834524800000000000000000000 : ℝ)) + t * (
      ((59481087332458444345480419241307 : ℝ) / (141520764062500000000000 : ℝ)) + t * (
      ((4541892835616114689714996901 : ℝ) / (905732890000000000000 : ℝ)) + t * (
      ((1606294356714719083901659 : ℝ) / (36229315600000000000 : ℝ)) + t * (
      ((1239401448191490249 : ℝ) / (4528664450000000 : ℝ)) + t * (
      ((595965562073 : ℝ) / (566083056250 : ℝ)) + t * (
      ((452 : ℝ) / (237925 : ℝ)))))))))))))))))))) := by ring
    rw [hid]; positivity

/-- Unconditional asymptotic `γ`-Golomb diameter lower bounds: every
`γ`-Golomb ruler `A` with `1 ≤ γ` and `max 483 (γ + 1) ≤ #A` satisfies both the explicit `0.94304`
diameter lower bound and `((#A)^2 - 1.88607 * (#A)^(3/2)) / γ ≤ addDiam A`. -/
theorem addDiam_ge_golomb_asymptotic_of_isWTTriple
    {γ : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ} (hG : IsAddGolomb γ (A : Set ℤ))
    (hk : max 483 (γ + 1) ≤ #A) :
    (#A : ℝ) ^ 2 / (γ : ℝ) *
        (1 / (1 + 0.94304 * ((#A : ℝ) - (γ : ℝ)) * (#A : ℝ) ^ (-(3 / 2 : ℝ))) -
          0.94304 / Real.sqrt (#A : ℝ)) - 1 ≤ (addDiam A : ℝ) ∧
      ((#A : ℝ) ^ 2 - 1.88607 * (#A : ℝ) ^ (3 / 2 : ℝ)) / (γ : ℝ) ≤ (addDiam A : ℝ) := by
  have hk_483 : (483 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
  have hbase := addDiam_ge_of_isWTTriple' hγ hG (le_trans (le_max_right _ _) hk)
    isStrongWTTriple_bestB_rounded.isWTTriple (golomb_threshold_483.trans hk_483)
  set k : ℝ := (#A : ℝ); set r : ℝ := Real.sqrt k; set g : ℝ := (γ : ℝ)
  set c : ℝ := Real.sqrt (0.944814 * 0.941259)
  have hk_pos : 0 < k := by linarith
  have hg_pos : 0 < g := by dsimp [g]; exact_mod_cast (Nat.zero_lt_one.trans_le hγ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hk_pos
  have hr_ge : (219 / 10 : ℝ) ≤ r :=
    Real.le_sqrt_of_sq_le (by linarith [show ((219 / 10 : ℝ) ^ 2) ≤ 483 by norm_num])
  have hr_sq : r ^ 2 = k := Real.sq_sqrt hk_pos.le
  have hkr : k ^ (3 / 2 : ℝ) = k * r := by
    rw [rpow_three_halves hk_pos.le, pow_succ', Real.sq_sqrt hk_pos.le, mul_comm]
  have hkr_neg : k ^ (-(3 / 2 : ℝ)) = (k * r)⁻¹ := by rw [Real.rpow_neg hk_pos.le, hkr]
  have hkg_nn : 0 ≤ k - g := by
    have : γ < #A := by have := le_trans (le_max_right _ _) hk; omega
    have : g < k := by dsimp [g, k]; exact_mod_cast this
    linarith
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc_ub : c ≤ 3791 / 4020 := by rw [Real.sqrt_le_iff]; norm_num
  have hden_c_pos : 0 < 1 + (k - g) * c / (k * r) :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (div_nonneg (mul_nonneg hkg_nn hc_pos.le) (mul_pos hk_pos hr_pos).le)
  have hcmp_ub (c' : ℝ) (hc' : c ≤ c') :
      k ^ 2 / g * (1 / (1 + (k - g) * c' / (k * r)) - c' / r) - 1 ≤ (addDiam A : ℝ) := by
    have h1 : (k - g) * c / (k * r) ≤ (k - g) * c' / (k * r) := by gcongr
    have h2 : 1 / (1 + (k - g) * c' / (k * r)) - c' / r ≤
        1 / (1 + (k - g) * c / (k * r)) - c / r := by
      have hi := one_div_le_one_div_of_le hden_c_pos (add_le_add le_rfl h1)
      have hd := div_le_div_of_nonneg_right hc' hr_pos.le
      linarith
    exact ((sub_le_sub_right (mul_le_mul_of_nonneg_left h2
      (div_nonneg (sq_nonneg k) hg_pos.le)) 1)).trans hbase
  refine ⟨?_, ?_⟩
  · have h1 := hcmp_ub 0.94304 (hc_ub.trans (by norm_num))
    rwa [hkr_neg, show 0.94304 * (k - g) * (k * r)⁻¹ = (k - g) * 0.94304 / (k * r) by ring]
  · have h1 := hcmp_ub (3791 / 4020) hc_ub
    set c' : ℝ := 3791 / 4020
    have hc'_pos : 0 < c' := by dsimp [c']; norm_num
    have hD'_pos : 0 < r ^ 3 + c' * (r ^ 2 - g) :=
      add_pos_of_pos_of_nonneg (pow_pos hr_pos 3)
        (mul_nonneg hc'_pos.le (by rw [hr_sq]; exact hkg_nn))
    have h1_eq : 1 + (r ^ 2 - g) * c' / (r ^ 2 * r) = (r ^ 3 + c' * (r ^ 2 - g)) / r ^ 3 := by
      field_simp [hr_pos.ne']
    have hid : k ^ 2 / g * (1 / (1 + (k - g) * c' / (k * r)) - c' / r) - 1 -
        (k ^ 2 - 1.88607 * (k * r)) / g =
        (c' * g ^ 2 + g * r ^ 2 * (c' * r ^ 2 + (c' * (c' - 1.88607) - 1) * r - c') +
          r ^ 5 * ((1.88607 - 2 * c') * r + c' * (1.88607 - c'))) /
          (g * (r ^ 3 + c' * (r ^ 2 - g))) := by
      rw [← hr_sq, show r ^ 2 * r = r ^ 2 * r from rfl, h1_eq, one_div_div]
      field_simp [hg_pos.ne', hr_pos.ne', hD'_pos.ne']; ring
    have hquad1 : 0 ≤ c' * r ^ 2 + (c' * (c' - 1.88607) - 1) * r - c' := by
      dsimp [c']; rw [show r = 219 / 10 + (r - 219 / 10) by ring]
      nlinarith [sub_nonneg.mpr hr_ge]
    have hlin2 : 0 ≤ (1.88607 - 2 * c') * r + c' * (1.88607 - c') := by
      dsimp [c']; nlinarith
    have hnum_nn : 0 ≤ c' * g ^ 2 + g * r ^ 2 * (c' * r ^ 2 + (c' * (c' - 1.88607) - 1) * r - c') +
        r ^ 5 * ((1.88607 - 2 * c') * r + c' * (1.88607 - c')) :=
      add_nonneg (add_nonneg (mul_nonneg hc'_pos.le (sq_nonneg g))
        (mul_nonneg (mul_nonneg hg_pos.le (sq_nonneg r)) hquad1))
        (mul_nonneg (pow_pos hr_pos 5).le hlin2)
    have hdiv_nn := div_nonneg hnum_nn (mul_pos hg_pos hD'_pos).le
    rw [hkr]; linarith

/-- Unconditional asymptotic Sidon diameter lower bound for `483 ≤ #A`:
every finite Sidon set `A : Finset ℤ` with `483 ≤ #A` satisfies
`(#A)^2 - 1.88607 * (#A)^(3/2) ≤ addDiam A`. -/
theorem addDiam_ge_sidon_asymptotic_of_isWTTriple
    {A : Finset ℤ} (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 483 ≤ #A) :
    (#A : ℝ) ^ 2 - 1.88607 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) := by
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have h := (addDiam_ge_golomb_asymptotic_of_isWTTriple le_rfl hG (by omega)).2
  simpa using h

/-- Unconditional asymptotic `γ`-Golomb interval-cardinality upper bound (Corollary 3,
`2 ≤ γ`, `max 483 (γ + 1) ≤ #A`): any `γ`-Golomb ruler `A ⊆ [1, N]` with `2 ≤ γ` and
`max 483 (γ + 1) ≤ #A` satisfies `#A ≤ √(γ * N) + 0.94304 * (γ * N)^(1/4) + 0.44466`. -/
theorem card_le_golomb_asymptotic_of_isWTTriple
    {γ N : ℕ} (hγ : 2 ≤ γ) {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : max 483 (γ + 1) ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
      0.94304 * ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ) + 0.44466 := by
  have hk_483 : (483 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
  have hγ_ge2 : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hbase := card_le_of_shifted_poly_deg10 (by omega) hA hG
    isStrongWTTriple_bestB_rounded.isWTTriple (le_trans (le_max_right _ _) hk)
    (golomb_threshold_483.trans hk_483) (3791 / 4020)
    0.94304 0.44466 2 (219 / 10) hγ_ge2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by linarith) (by norm_num) (fun t ht ↦ ?_)
  · exact hbase
  · have hid : 16 * ((219 / 10 + t) ^ 7 * ((219 / 10 + t) ^ 4 -
          3791 / 4020 * (219 / 10 + t) ^ 3 -
          (3791 / 4020) ^ 2 * ((219 / 10 + t) ^ 2 - 2))) -
        (2 * (219 / 10 + t) ^ 2 - 0.94304 * (219 / 10 + t) - (0.44466 - 0.94304 ^ 2 / 4)) ^ 4 *
          ((219 / 10 + t) ^ 3 + 3791 / 4020 * ((219 / 10 + t) ^ 2 - 2)) =
      ((10386092422536133347252202436971705520207919861214657 : ℝ) /
        (16053915023803710937500000000000000000000 : ℝ)) + t * (
      ((24039485362948034460613432125351629307711411132517 : ℝ) /
        (100336968898773193359375000000000000000 : ℝ)) + t * (
      ((415733925335291915333022260564605923670091113331 : ℝ) /
        (10702610015869140625000000000000000000 : ℝ)) + t * (
      ((28918048167656929052270357200754201490279960853 : ℝ) /
        (8026957511901855468750000000000000000 : ℝ)) + t * (
      ((5598133697158908816005199145726674780871 : ℝ) /
        (26756525039672851562500000000000 : ℝ)) + t * (
      ((16707854930054071791413638558087889 : ℝ) / (2140522003173828125000000000 : ℝ)) + t * (
      ((18858162553835045719722292591 : ℝ) / (102745056152343750000000 : ℝ)) + t * (
      ((311559617140161819057493 : ℝ) / (123294067382812500000 : ℝ)) + t * (
      ((464771958635088 : ℝ) / (27398681640625 : ℝ)) + t * (
      ((14278136537 : ℝ) / (394541015625 : ℝ)) + t * (
      ((104 : ℝ) / (628125 : ℝ)))))))))))) := by ring
    rw [hid]; positivity

/-- Unconditional repaired asymptotic Sidon interval-cardinality upper bound (`483 ≤ #A`): every
Sidon set `A ⊆ [1, N]` with `483 ≤ #A` satisfies `#A ≤ √N + 0.94304 * N^(1/4) + 0.448`. -/
theorem card_le_sidon_asymptotic_repaired
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 483 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.94304 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.448 := by
  have hk_483 : (483 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have hbase := card_le_of_shifted_poly_deg10 (γ := 1) le_rfl hA hG
    isStrongWTTriple_bestB_rounded.isWTTriple (by omega)
    (golomb_threshold_483.trans hk_483) (3791 / 4020) 0.94304 0.448 1 (219 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (fun t ht ↦ ?_)
  · simpa using hbase
  · have hid : 16 * ((219 / 10 + t) ^ 7 * ((219 / 10 + t) ^ 4 -
          3791 / 4020 * (219 / 10 + t) ^ 3 -
          (3791 / 4020) ^ 2 * ((219 / 10 + t) ^ 2 - 1))) -
        (2 * (219 / 10 + t) ^ 2 - 0.94304 * (219 / 10 + t) - (0.448 - 0.94304 ^ 2 / 4)) ^ 4 *
          ((219 / 10 + t) ^ 3 + 3791 / 4020 * ((219 / 10 + t) ^ 2 - 1)) =
      ((49955988651353752626241494824673607341971672199 : ℝ) /
        (20903535187244415283203125000000000000 : ℝ)) + t * (
      ((1093036339094695968417303186699815615570734869 : ℝ) /
        (130647094920277595520019531250000000 : ℝ)) + t * (
      ((118015184713065949575299159573327188723196451 : ℝ) /
        (41807070374488830566406250000000000 : ℝ)) + t * (
      ((4527533051615318661715432414204856483559971 : ℝ) /
        (10451767593622207641601562500000000 : ℝ)) + t * (
      ((48155687911931772735244588536989675617 : ℝ) /
        (1254212111234664916992187500000 : ℝ)) + t * (
      ((107313331604351844972309880895639 : ℝ) / (50168484449386596679687500 : ℝ)) + t * (
      ((164160251012843608682415067 : ℝ) / (2140522003173828125000 : ℝ)) + t * (
      ((13362970584078577400273 : ℝ) / (7705879211425781250 : ℝ)) + t * (
      ((3762999150014903 : ℝ) / (164392089843750 : ℝ)) + t * (
      ((56446680287 : ℝ) / (394541015625 : ℝ)) + t * (
      ((104 : ℝ) / (628125 : ℝ)))))))))))) := by ring
    rw [hid]; positivity

/-- Unconditional exact `+ 0.447` Sidon interval-cardinality upper bound when
`#A ≤ 32 ∨ 483 ≤ #A`: any Sidon set `A ⊆ [1, N]` with `#A ≤ 32 ∨ 483 ≤ #A` satisfies
`#A ≤ √N + 0.945 * N^(1/4) + 0.447`. -/
theorem card_le_sidon_exact_of_le_32_or_large
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : #A ≤ 32 ∨ 483 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 := by
  rcases hk with h32 | h483
  · exact card_le_sidon_of_le_32 h32 hS fun a ha ↦ Finset.mem_Icc.mp (hA ha)
  · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < #A)
    have ha_mem := Finset.mem_Icc.mp (hA ha)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN14 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hasym := card_le_sidon_asymptotic_repaired hA hS h483
    linarith

/-- Unconditional asymptotic `+ 0.44466` Sidon interval-cardinality upper bound from rounded
Table 1 WT-triple parameters (`11050 ≤ #A`): any Sidon set `A ⊆ [1, N]` with `11050 ≤ #A`
satisfies `#A ≤ √N + 0.94304 * N^(1/4) + 0.44466`. -/
theorem card_le_sidon_asymptotic_of_table
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 11050 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.94304 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.44466 := by
  have hk_real : (11050 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have hbase := card_le_of_shifted_poly (γ := 1) le_rfl hA hG
    isStrongWTTriple_bestB_rounded.isWTTriple (by omega)
    (golomb_threshold_483.trans (by linarith)) (3791 / 4020) 0.94304 0.44466 1 (1051 / 10)
    (3 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (fun t ht ↦ ?_)
  · simpa using hbase
  · have hid : 16 * ((1051 / 10 + t) ^ 15 * ((1051 / 10 + t) ^ 4 -
          3791 / 4020 * (1051 / 10 + t) ^ 3 -
          (3791 / 4020) ^ 2 * ((1051 / 10 + t) ^ 2 - 1))) -
        (2 * (1051 / 10 + t) ^ 4 - 0.94304 * (1051 / 10 + t) ^ 3 -
          (0.44466 - 0.94304 ^ 2 / 4) * (1051 / 10 + t) ^ 2 - 2 * (3 / 500)) ^ 4 *
          ((1051 / 10 + t) ^ 3 + 3791 / 4020 * ((1051 / 10 + t) ^ 2 - 1)) =
      (((9650204213415697062886919831 : ℝ) * 10 ^ 50 +
          56740047429796937586530718010975745486116620146829) /
        (1605391502380371093750000000000000000000000000000 : ℝ)) + t * (
      (((4857713155386887123621048686 : ℝ) * 10 ^ 50 +
          58447609481746532668055498836856310324476399397411) /
        (60202181339263916015625000000000000000000000000 : ℝ)) + t * (
      (((120891549506770190312532598 : ℝ) * 10 ^ 50 +
          9648482241215279537473620541582784972135546252479) /
        (9632349014282226562500000000000000000000000000 : ℝ)) + t * (
      (((29592363613605308515312 : ℝ) * 10 ^ 50 +
          57346498423104804441080954672006650153666524093789) /
        (32107830047607421875000000000000000000000000 : ℝ)) + t * (
      ((203757382035108868035985042785388495191239324995251568778886625288757443 : ℝ) /
        (48161745071411132812500000000000000000000000 : ℝ)) + t * (
      ((817952706828241327609434374182074014370546262606122909374570675410363 : ℝ) /
        (6020218133926391601562500000000000000000000 : ℝ)) + t * (
      ((866571230412317788394021252588085052907568755124058761906888769767 : ℝ) /
        (267565250396728515625000000000000000000000 : ℝ)) + t * (
      ((21323997241371932456462765604479103791741025226619571531715603 : ℝ) /
        (359416007995605468750000000000000000000 : ℝ)) + t * (
      ((1643332533144313233408234584873378660661259515381329643401107 : ℝ) /
        (1926469802856445312500000000000000000000 : ℝ)) + t * (
      ((97772565957535283299529329427717942429483305678256634341 : ℝ) /
        (10033696889877319335937500000000000000 : ℝ)) + t * (
      ((42833299313025756585243315309227409961735118076601826567 : ℝ) /
        (481617450714111328125000000000000000000 : ℝ)) + t * (
      ((15615590184768921423076123185880749025644659874922559 : ℝ) /
        (24080872535705566406250000000000000000 : ℝ)) + t * (
      ((301441059578728671861629282515400335545412613 : ℝ) /
        (80269575119018554687500000000000 : ℝ)) + t * (
      ((328647966084826030062964620079155291001 : ℝ) /
        (19264698028564453125000000000 : ℝ)) + t * (
      ((18342151748304920323314676971773 : ℝ) / (308235168457031250000000 : ℝ)) + t * (
      ((6324836688367948109485831 : ℝ) / (41098022460937500000 : ℝ)) + t * (
      ((68554406454412792 : ℝ) / (246588134765625 : ℝ)) + t * (
      ((123553796537 : ℝ) / (394541015625 : ℝ)) + t * (
      ((104 : ℝ) / (628125 : ℝ)))))))))))))))))))) := by ring
    rw [hid]; positivity

/-- Unconditional asymptotic `+ 0.44466` Sidon interval-cardinality upper bound from exact
rational WT-triple parameters (`9350 ≤ #A`): any Sidon set `A ⊆ [1, N]` with `9350 ≤ #A` satisfies
`#A ≤ √N + 0.94304 * N^(1/4) + 0.44466`. -/
theorem card_le_sidon_asymptotic_of_exact
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 9350 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.94304 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.44466 := by
  have hk_real : (9350 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hk
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  have hk0_exact : 4 * (1 + 10 * Real.sqrt (bestBBeta / bestBAlpha)) ^ 2 ≤ (#A : ℝ) :=
    threshold_bestB_le.trans (by linarith)
  have hmul_ub : bestBAlpha * bestBBeta ≤ (94303386 / 10 ^ 8 : ℝ) ^ 2 := by
    rw [bestBAlpha_def, bestBBeta_def]; norm_num
  have hbase := card_le_of_shifted_poly (γ := 1) le_rfl hA hG isWTTriple_bestB (by omega) hk0_exact
    (94303386 / 10 ^ 8) 0.94304 0.44466 1 (96695 / 1000) (617 / 100000)
    (by norm_num) (by norm_num) hmul_ub (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by norm_num) (fun t ht ↦ ?_)
  · simpa using hbase
  · have hid : 16 * ((96695 / 1000 + t) ^ 15 * ((96695 / 1000 + t) ^ 4 -
          94303386 / 10 ^ 8 * (96695 / 1000 + t) ^ 3 -
          (94303386 / 10 ^ 8) ^ 2 * ((96695 / 1000 + t) ^ 2 - 1))) -
        (2 * (96695 / 1000 + t) ^ 4 - 0.94304 * (96695 / 1000 + t) ^ 3 -
          (0.44466 - 0.94304 ^ 2 / 4) * (96695 / 1000 + t) ^ 2 - 2 * (617 / 100000)) ^ 4 *
          ((96695 / 1000 + t) ^ 3 + 94303386 / 10 ^ 8 * ((96695 / 1000 + t) ^ 2 - 1)) =
      (((32194215364818440305558450720139551115196970 : ℝ) * 10 ^ 50 +
          2139944460634049184649671429278885280255921848597) /
        (781250000000000000000000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((17989241956576904792400137165985125647050354 : ℝ) * 10 ^ 50 +
          69146426599968514463131269325140594671425102380771) /
        (781250000000000000000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((1911822853265317492309156972367029278886 : ℝ) * 10 ^ 50 +
          7385996831323700943630761470969149959020284627661) /
        (488281250000000000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((764346979989957011054484367655286883 : ℝ) * 10 ^ 50 +
          88828619161618872117598715928818945869626769439039) /
        (2441406250000000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((381649009569066780306564028245634 : ℝ) * 10 ^ 50 +
          21330628037142774593429433526023354588479077615491) /
        (24414062500000000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((333170155318091499553298462384 : ℝ) * 10 ^ 50 +
          27457960855665518468351766456521978997605164523189) /
        (610351562500000000000000000000000000000000000000000000 : ℝ)) + t * (
      (((4316838149756412793638830 : ℝ) * 10 ^ 50 +
          38072923703127382655043638258311154855474941293723) /
        (305175781250000000000000000000000000000000000000000 : ℝ)) + t * (
      ((42978915272762301752952763001378431446001040915292381658567376187248829 : ℝ) /
        (1525878906250000000000000000000000000000000000000 : ℝ)) + t * (
      ((13432960359646681399686039532538391329898552101593002688093205555179 : ℝ) /
        (30517578125000000000000000000000000000000000000 : ℝ)) + t * (
      ((833894150332877835359905420229508843192345895227140111842136833 : ℝ) /
        (152587890625000000000000000000000000000000000 : ℝ)) + t * (
      ((51698701049595081479759991845111047099690139026896315482659 : ℝ) /
        (953674316406250000000000000000000000000000 : ℝ)) + t * (
      ((16387230720291214668382426624133119223858206000223881 : ℝ) /
        (38146972656250000000000000000000000000 : ℝ)) + t * (
      ((8251197700647951667103123347940997592636226479 : ℝ) /
        (3051757812500000000000000000000000 : ℝ)) + t * (
      ((325896962688006402157401763422761715221 : ℝ) /
        (24414062500000000000000000000 : ℝ)) + t * (
      ((123548632097610492259263671522409 : ℝ) / (2441406250000000000000000 : ℝ)) + t * (
      ((2778119917052088311727359 : ℝ) / (19531250000000000000 : ℝ)) + t * (
      ((8727206954320163437 : ℝ) / (31250000000000000 : ℝ)) + t * (
      ((53422552905751 : ℝ) / (156250000000000 : ℝ)) + t * (
      ((307 : ℝ) / (1562500 : ℝ)))))))))))))))))))) := by ring
    rw [hid]; positivity

/-- Unconditional repaired asymptotic `γ`-Golomb interval-cardinality upper bound covering all
`1 ≤ γ` and `max 483 (γ + 1) ≤ #A`: any `γ`-Golomb ruler `A ⊆ [1, N]` satisfies
`#A ≤ √(γ * N) + 0.94304 * (γ * N)^(1/4) + 0.448`. -/
theorem card_le_golomb_asymptotic_repaired
    {γ N : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : max 483 (γ + 1) ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
      0.94304 * ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ) + 0.448 := by
  rcases eq_or_lt_of_le hγ with rfl | hγ2
  · have hS := (isAddGolomb_one_iff_isAddSidon _).mp hG
    have h483 : 483 ≤ #A := le_trans (le_max_left _ _) hk
    simpa using card_le_sidon_asymptotic_repaired hA hS h483
  · have h2 := card_le_golomb_asymptotic_of_isWTTriple hγ2 hA hG hk
    linarith

private lemma card_le_of_sqrt_sub_quad {g u k c c0 C : ℝ}
    (hu_nn : 0 ≤ u) (hgk : g ≤ k) (hc0_nn : 0 ≤ c0)
    (hk_le : k ≤ u ^ 2 + c * Real.sqrt (k - g))
    (hquad : ∀ s : ℝ, 0 ≤ s →
      0 ≤ (c0 ^ 2 - c ^ 2) * s ^ 2 + c * (2 * C - c0 ^ 2) * s + (c0 ^ 2 * g - C ^ 2)) :
    k ≤ u ^ 2 + c0 * u + C := by
  set s : ℝ := Real.sqrt (k - g)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = k - g := Real.sq_sqrt (sub_nonneg.mpr hgk)
  have h1 : s ^ 2 + g - c * s ≤ u ^ 2 := by linarith
  have h2 : (c * s - C) ^ 2 ≤ c0 ^ 2 * (s ^ 2 + g - c * s) := by linarith [hquad s hs_nn]
  have h3 : (c * s - C) ^ 2 ≤ (c0 * u) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg c0)
    linarith [show c0 ^ 2 * u ^ 2 = (c0 * u) ^ 2 by ring]
  have h4 : c * s - C ≤ c0 * u :=
    (abs_le_of_sq_le_sq' h3 (mul_nonneg hc0_nn hu_nn)).2
  linarith

private lemma rpow_one_fourth_sq_eq_sqrt {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ (1 / 4 : ℝ)) : ℝ) ^ 2 = Real.sqrt x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
    show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]

/-- Unconditional verbatim Sidon interval-cardinality upper bound (Corollary 1) for all
`N` and all finite Sidon sets `A ⊆ [1, N]`:
`(#A : ℝ) ≤ √N + 0.945 * N^(1/4) + 0.447`. -/
theorem card_le_sidon_of_isWTTriple
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 := by
  rcases le_or_gt #A 32 with h32 | h33
  · exact card_le_sidon_of_le_32 h32 hS fun a ha ↦ Finset.mem_Icc.mp (hA ha)
  · have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
    have hk_real : (30 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (by omega : 30 ≤ #A)
    have hbase := card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple (γ := 1) le_rfl hA hG (by omega)
      isStrongWTTriple_smallK0_rounded.isWTTriple (sidon_threshold_thirty.trans hk_real)
    have hmul :
        Real.sqrt (1.630563 * 0.547610 * ((#A : ℝ) - 1)) =
          Real.sqrt (1.630563 * 0.547610) * Real.sqrt ((#A : ℝ) - 1) :=
      Real.sqrt_mul (by norm_num) _
    rw [Nat.cast_one, one_mul] at hbase
    rw [hmul] at hbase
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hu_sq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) :=
      rpow_one_fourth_sq_eq_sqrt hN_nn
    have hc_sq : Real.sqrt (1.630563 * 0.547610) ^ 2 = 1.630563 * 0.547610 :=
      Real.sq_sqrt (by norm_num)
    rw [← hu_sq] at hbase
    have hle := card_le_of_sqrt_sub_quad (g := 1) (u := (N : ℝ) ^ (1 / 4 : ℝ))
      (k := (#A : ℝ)) (c := Real.sqrt (1.630563 * 0.547610)) (c0 := 0.945) (C := 0.447)
      (Real.rpow_nonneg hN_nn _) (by exact_mod_cast (by omega : 1 ≤ #A)) (by norm_num)
      hbase fun s hs ↦ ?_
    · rw [hu_sq] at hle; exact hle
    · rw [hc_sq]
      have hc_nn : 0 ≤ Real.sqrt (1.630563 * 0.547610) := Real.sqrt_nonneg _
      have hcoef1 : (0 : ℝ) ≤ 0.945 ^ 2 - 1.630563 * 0.547610 := by norm_num
      have hcoef2 : (0 : ℝ) ≤ 2 * 0.447 - 0.945 ^ 2 := by norm_num
      have hcoef3 : (0 : ℝ) ≤ 0.945 ^ 2 * 1 - 0.447 ^ 2 := by norm_num
      positivity

/-- Convenience `IsAddGolomb 1` form of `card_le_sidon_of_isWTTriple`. -/
theorem card_le_golomb_one_of_isWTTriple
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hG : IsAddGolomb 1 (A : Set ℤ)) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 :=
  card_le_sidon_of_isWTTriple hA ((isAddGolomb_one_iff_isAddSidon _).mp hG)

/-- Unconditional verbatim asymptotic `γ`-Golomb interval-cardinality upper bound
(Corollary 3) covering all `1 ≤ γ` and `max 483 (γ + 1) ≤ #A`: any `γ`-Golomb ruler
`A ⊆ [1, N]` satisfies `#A ≤ √(γ * N) + 0.94304 * (γ * N)^(1/4) + 0.44466`. -/
theorem card_le_golomb_asymptotic_of_one_le
    {γ N : ℕ} (hγ : 1 ≤ γ) {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hG : IsAddGolomb γ (A : Set ℤ)) (hk : max 483 (γ + 1) ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt ((γ : ℝ) * (N : ℝ)) +
      0.94304 * ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ) + 0.44466 := by
  have hk_483 : (483 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hk)
  have hγk : γ + 1 ≤ #A := le_trans (le_max_right _ _) hk
  have hbase := card_le_sqrt_mul_add_sqrt_sub_of_isWTTriple hγ hA hG hγk
    isStrongWTTriple_bestB_rounded.isWTTriple (golomb_threshold_483.trans hk_483)
  set c : ℝ := Real.sqrt (0.944814 * 0.941259)
  have hmul :
      Real.sqrt (0.944814 * 0.941259 * ((#A : ℝ) - (γ : ℝ))) =
        c * Real.sqrt ((#A : ℝ) - (γ : ℝ)) :=
    Real.sqrt_mul (by norm_num) _
  rw [hmul] at hbase
  have hgN_nn : 0 ≤ (γ : ℝ) * (N : ℝ) := mul_nonneg (Nat.cast_nonneg γ) (Nat.cast_nonneg N)
  have hu_sq : (((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt ((γ : ℝ) * (N : ℝ)) :=
    rpow_one_fourth_sq_eq_sqrt hgN_nn
  have hc_sq : c ^ 2 = 0.944814 * 0.941259 := Real.sq_sqrt (by norm_num)
  have hc_ub : c ≤ 0.943035 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [← hu_sq] at hbase
  have hle := card_le_of_sqrt_sub_quad (g := (γ : ℝ)) (u := ((γ : ℝ) * (N : ℝ)) ^ (1 / 4 : ℝ))
    (k := (#A : ℝ)) (c := c) (c0 := 0.94304) (C := 0.44466)
    (Real.rpow_nonneg hgN_nn _) (by exact_mod_cast (by omega : γ ≤ #A)) (by norm_num)
    hbase fun s hs ↦ ?_
  · rw [hu_sq] at hle; exact hle
  · have hγ_ge1 : (1 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
    have hcs_ge :
        0.943035 * (2 * 0.44466 - 0.94304 ^ 2) * s ≤
          c * (2 * 0.44466 - 0.94304 ^ 2) * s := by
      have hneg : 2 * (0.44466 : ℝ) - 0.94304 ^ 2 ≤ 0 := by norm_num
      nlinarith
    have hg_ge : (0.94304 : ℝ) ^ 2 * 1 - 0.44466 ^ 2 ≤
        0.94304 ^ 2 * (γ : ℝ) - 0.44466 ^ 2 := by nlinarith
    have hid :
        (0.94304 ^ 2 - c ^ 2) * s ^ 2 +
            0.943035 * (2 * 0.44466 - 0.94304 ^ 2) * s +
            (0.94304 ^ 2 * 1 - 0.44466 ^ 2 : ℝ) =
          (0.94304 ^ 2 - 0.944814 * 0.941259) *
              (s + 0.943035 * (2 * 0.44466 - 0.94304 ^ 2) /
                (2 * (0.94304 ^ 2 - 0.944814 * 0.941259))) ^ 2 +
            (4 * (0.94304 ^ 2 - 0.944814 * 0.941259) * (0.94304 ^ 2 - 0.44466 ^ 2) -
              (0.943035 * (2 * 0.44466 - 0.94304 ^ 2)) ^ 2) /
              (4 * (0.94304 ^ 2 - 0.944814 * 0.941259)) := by
      rw [hc_sq]; ring
    have hpos :
        0 ≤ (0.94304 ^ 2 - c ^ 2) * s ^ 2 +
          0.943035 * (2 * 0.44466 - 0.94304 ^ 2) * s +
          (0.94304 ^ 2 * 1 - 0.44466 ^ 2 : ℝ) := by
      rw [hid]
      have hA : (0 : ℝ) ≤ 0.94304 ^ 2 - 0.944814 * 0.941259 := by norm_num
      have hD : (0 : ℝ) ≤ 4 * (0.94304 ^ 2 - 0.944814 * 0.941259) * (0.94304 ^ 2 - 0.44466 ^ 2) -
          (0.943035 * (2 * 0.44466 - 0.94304 ^ 2)) ^ 2 := by norm_num
      positivity
    linarith

/-- Unconditional verbatim asymptotic Sidon interval-cardinality upper bound
(Corollary 2) for `483 ≤ #A`: any Sidon set `A ⊆ [1, N]` with `483 ≤ #A` satisfies
`#A ≤ √N + 0.94304 * N^(1/4) + 0.44466`. -/
theorem card_le_sidon_asymptotic_of_isWTTriple
    {N : ℕ} {A : Finset ℤ} (hA : A ⊆ Finset.Icc (1 : ℤ) (N : ℤ))
    (hS : Set.IsAddSidon (A : Set ℤ)) (hk : 483 ≤ #A) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.94304 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.44466 := by
  have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
  simpa using card_le_golomb_asymptotic_of_one_le (γ := 1) le_rfl hA hG (by omega)

end ExplicitCorollaries

end Papers.arxiv_2610_36207
