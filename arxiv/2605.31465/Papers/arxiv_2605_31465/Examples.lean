module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Fauss, H. Vincent Poor, and
   Abdelhak M. Zoubir, "The Nonparametric Kiefer--Weiss Problem", arXiv:2605.31465 (v1),
   https://arxiv.org/abs/2605.31465. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2605_31465.ExamplesBellman
public import Papers.arxiv_2605_31465.ExamplesBounds
public import Papers.arxiv_2605_31465.LimitedRandomness

/-!
# The Nonparametric Kiefer–Weiss Problem: Early-Conjecture Disproofs and Trajectories

This module formalizes the Section 7.3 Bernoulli early-conjecture disproofs (`manuscript.tex:587`)
and trajectory illustrations (`manuscript.tex:638-652`) of Michael Fauss, H. Vincent Poor, and
Abdelhak M. Zoubir, *The Nonparametric Kiefer--Weiss Problem* (`arXiv:2605.31465v1`), under
standard Lean axioms:

1. **Early-conjecture disproofs (`manuscript.tex:587`)**: explicit FSST and policy-mixture bounds
   refuting `\rho_0(z, c) \le \rho(z, c) \le \rho_0(z, c + 1)`.
2. **Section 7 trajectory illustrations (`manuscript.tex:638-652`)**: exact FSST reduction along a
   unit-likelihood-ratio Gaussian trajectory (`c₀ = 20`) and likelihood-ratio, initial budget, and
   continuation-probability transition laws along the Bernoulli all-ones trajectory (`c₀ = 10`).
3. **Appendix G and Appendix H refutations (`manuscript.tex:996-1020, 1043`)**:
   explicit Bernoulli(`1/3` vs `2/3`) counterexample proving that the auxiliary finite-`k`
   iterates `\tilde{\rho}_k` (`tildeRho`) in Appendix G need not be piecewise linear with
   integer breakpoints (`tildeRho_bernoulli_one_not_affine_Icc_two_three`), plus the concrete
   Bernoulli instantiation of the Appendix H monotonicity refutation
   (`not_monotoneOn_minimalStoppingCost_bernoulli_one`).

## Source correspondence

`manuscript.tex`:
* Section 7.3 (line 587): `minimalStoppingCost_bernoulli_one_one`,
  `minimalStoppingCost_bernoulli_two_one_le`, `minimalStoppingCost_bernoulli_half_one_le`,
  `minimalStoppingCost_bernoulli_one_two_le`, `minimalStoppingCost_bernoulli_one_three_halves_le`,
  `minimalStoppingCost_bernoulli_four_one_le`, `bernoulli_disproves_literal_early_conjecture`,
  `bernoulli_disproves_intended_conjecture_z_one`, `bernoulli_disproves_intended_conjecture_nat`.
* Section 7.3 (lines 638-652): `exp_half_sub_half`, `budgetState_stdGaussian_unitLR`,
  `optStoppingPolicy_prob_stdGaussian_unitLR`, `budgetState_bernoulliThird_allOnes_fst`,
  `mStar_bernoulliThird_two_le_nine`, `budgetState_bernoulliThird_allOnes_snd_le_two`,
  `one_sub_optStoppingPolicy_prob_succ_of_le`.
* Appendix G (`\label{eq:rho_tilde_k_recursion}`, lines 996-1020) and Appendix H (line 1043):
  `tildeRho`, `tildeRho_zero`, `tildeRho_succ`, `tildeRho_bernoulli_one_not_affine_Icc_two_three`,
  `not_monotoneOn_minimalStoppingCost_bernoulli_one`.

## Formalization notes

* Section 7.3 (`manuscript.tex:587`): early-conjecture disproofs (explicitly acknowledged and
  refuted by the authors).
* Appendix G (`manuscript.tex:996-1020`): `tildeRho_bernoulli_one_not_affine_Icc_two_three` shows
  that `\tilde{\rho}_1(1, \bullet)` is strictly non-affine on `[2, 3]` in the Bernoulli model.
* Appendix H (`manuscript.tex:1043`): `not_monotoneOn_minimalStoppingCost_bernoulli_one`
  instantiates the general refutation of `\rho(z, \bullet)` being non-decreasing on `[m*(z), ∞)`.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2605_31465

/-! ### 1. Bernoulli FSST Computations and Early-Conjecture Disproofs (`manuscript.tex:587`) -/

section EarlyConjectureDisproof

private lemma stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ {z : ℝ} (hz : 0 ≤ z)
    (N : ℕ) :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure z
        (fixedSampleStoppingPolicy Bool (N + 1)) =
      (1 / 3 : ℝ) * stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (2 * z)
          (fixedSampleStoppingPolicy Bool N) +
        (2 / 3 : ℝ) * stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (z / 2)
          (fixedSampleStoppingPolicy Bool N) := by
  rw [stoppingCost_eq_one_step bernoulliThirdMeasure bernoulliTwoThirdsMeasure hz
    (fixedSampleStoppingPolicy Bool (N + 1))]
  have hp0 : (fixedSampleStoppingPolicy Bool (N + 1)).prob 0 Fin.elim0 = 0 := by simp
  have hshift : ∀ b : Bool,
      shiftStoppingPolicy (fixedSampleStoppingPolicy Bool (N + 1)) b =
        fixedSampleStoppingPolicy Bool N :=
    fun b ↦ by ext t u; simp [shiftStoppingPolicy_prob, fixedSampleStoppingPolicy_prob]
  rw [hp0, zero_mul, sub_zero, one_mul, zero_add]
  simp_rw [hshift]
  rw [integral_bernoulliThirdMeasure, stepLR_bernoulliThird_true, stepLR_bernoulliThird_false]
  simp only [smul_eq_mul]
  rw [mul_comm z 2, show z * (1 / 2) = z / 2 by ring]

private lemma stoppingCost_bernoulli_fixedSampleStoppingPolicy_zero (z : ℝ) :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure z
        (fixedSampleStoppingPolicy Bool 0) = kwCap z :=
  stoppingCost_eq_kwCap_of_mem_feasibleStoppingPolicies_zero bernoulliThirdMeasure
    bernoulliTwoThirdsMeasure z
    (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies Nat.cast_zero.le)

private lemma stoppingCost_bernoulli_fixedSampleStoppingPolicy_one {z : ℝ} (hz : 0 ≤ z) :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure z
        (fixedSampleStoppingPolicy Bool 1) =
      (1 / 3 : ℝ) * kwCap (2 * z) + (2 / 3 : ℝ) * kwCap (z / 2) := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ hz 0,
    stoppingCost_bernoulli_fixedSampleStoppingPolicy_zero,
    stoppingCost_bernoulli_fixedSampleStoppingPolicy_zero]

private lemma stoppingCost_bernoulli_fsst_one_of_two_le {z : ℝ} (hz : 2 ≤ z) :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure z
        (fixedSampleStoppingPolicy Bool 1) = 1 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_one (by linarith),
    kwCap_of_one_le (by linarith), kwCap_of_one_le (by linarith)]
  norm_num

private lemma stoppingCost_bernoulli_fsst_two_of_four_le {z : ℝ} (hz : 4 ≤ z) :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure z
        (fixedSampleStoppingPolicy Bool 2) = 1 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by linarith) 1,
    stoppingCost_bernoulli_fsst_one_of_two_le (by linarith),
    stoppingCost_bernoulli_fsst_one_of_two_le (by linarith)]
  norm_num

private lemma stoppingCost_bernoulli_one_one :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
        (fixedSampleStoppingPolicy Bool 1) = 2 / 3 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_one zero_le_one,
    kwCap_of_one_le (by norm_num), kwCap_of_le_one (by norm_num)]
  norm_num

private lemma stoppingCost_bernoulli_half_one :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 2)
        (fixedSampleStoppingPolicy Bool 1) = 1 / 2 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_one (by norm_num),
    kwCap_of_one_le (by norm_num), kwCap_of_le_one (by norm_num)]
  norm_num

private lemma stoppingCost_bernoulli_one_two :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
        (fixedSampleStoppingPolicy Bool 2) = 2 / 3 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ zero_le_one 1]
  norm_num
  rw [stoppingCost_bernoulli_fsst_one_of_two_le (by norm_num), stoppingCost_bernoulli_half_one]
  norm_num

private lemma stoppingCost_bernoulli_two_two :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2
        (fixedSampleStoppingPolicy Bool 2) = 7 / 9 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by norm_num) 1]
  norm_num
  rw [stoppingCost_bernoulli_fsst_one_of_two_le (by norm_num), stoppingCost_bernoulli_one_one]
  norm_num

private lemma stoppingCost_bernoulli_four_three :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4
        (fixedSampleStoppingPolicy Bool 3) = 23 / 27 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by norm_num) 2]
  norm_num
  rw [stoppingCost_bernoulli_fsst_two_of_four_le (by norm_num), stoppingCost_bernoulli_two_two]
  norm_num

/-- Exact optimal cost `ρ(1, 1) = 2 / 3` in the Bernoulli(`1/3` vs `2/3`) model. -/
theorem minimalStoppingCost_bernoulli_one_one :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 1 = 2 / 3 := by
  have hbell := minimalStoppingCost_bellman bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    zero_le_one zero_lt_one
  rw [max_self, kwCap_one, div_one, ← unlimitedRandGain_mStar_eq_supUnlimitedRandGain
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure zero_le_one,
    mStar_bernoulliThird_one, Nat.cast_one, unlimitedRandGain_bernoulliThird_one_one] at hbell
  linarith

private lemma unlimitedRandGain_bernoulliThird_two_two_ge :
    1 / 9 ≤ unlimitedRandGain bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 2 := by
  rw [unlimitedRandGain_apply, kwCap_of_one_le (by norm_num : (1 : ℝ) ≤ 2),
    integral_bernoulliThirdMeasure, stepLR_bernoulliThird_true, stepLR_bernoulliThird_false]
  simp only [smul_eq_mul]
  norm_num [minimalStoppingCost_bernoulli_one_one]
  have h4 := minimalStoppingCost_le_kwCap bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    (by norm_num : (0 : ℝ) ≤ 4) 1
  rw [kwCap_of_one_le (by norm_num : (1 : ℝ) ≤ 4)] at h4
  linarith

/-- Explicit upper bound `ρ(2, 1) ≤ 8 / 9` in the Bernoulli(`1/3` vs `2/3`) model. -/
theorem minimalStoppingCost_bernoulli_two_one_le :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 1 ≤ 8 / 9 := by
  have hbell := minimalStoppingCost_bellman bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    (by norm_num : (0 : ℝ) ≤ 2) zero_lt_one
  rw [max_self, kwCap_of_one_le (by norm_num : (1 : ℝ) ≤ 2), div_one] at hbell
  have hle := unlimitedRandGain_le_supUnlimitedRandGain bernoulliThirdMeasure
    bernoulliTwoThirdsMeasure (by norm_num : (0 : ℝ) ≤ 2) le_rfl (by norm_num : (1 : ℝ) ≤ 2)
  rw [← hbell] at hle
  linarith [unlimitedRandGain_bernoulliThird_two_two_ge]

/-- Explicit upper bound `ρ(1 / 2, 1) ≤ 4 / 9` via involution symmetry. -/
theorem minimalStoppingCost_bernoulli_half_one_le :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 2) 1 ≤ 4 / 9 := by
  have hsymm := minimalStoppingCost_inv_of_involution (funext Bool.not_not) Measurable.of_discrete
    bernoulliThirdMeasure_map_not bernoulliTwoThirdsMeasure_map_not
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure (by norm_num : (0 : ℝ) < 2) 1
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hsymm
  linarith [minimalStoppingCost_bernoulli_two_one_le]

/-- Explicit upper bound `ρ(1, 2) ≤ 16 / 27` in the Bernoulli(`1/3` vs `2/3`) model. -/
theorem minimalStoppingCost_bernoulli_one_two_le :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 2 ≤ 16 / 27 := by
  have hbell := minimalStoppingCost_bellman bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    zero_le_one (by norm_num : (0 : ℝ) < 2)
  rw [max_eq_right (by norm_num : (1 : ℝ) ≤ 2), kwCap_one] at hbell
  have hle := unlimitedRandGain_le_supUnlimitedRandGain bernoulliThirdMeasure
    bernoulliTwoThirdsMeasure zero_le_one (by norm_num : (1 : ℝ) ≤ 2)
    (Set.mem_Ici.mpr le_rfl)
  rw [← hbell, unlimitedRandGain_apply, kwCap_one, integral_bernoulliThirdMeasure,
    stepLR_bernoulliThird_true, stepLR_bernoulliThird_false] at hle
  simp only [one_mul, smul_eq_mul] at hle
  norm_num at hle
  linarith [minimalStoppingCost_bernoulli_two_one_le, minimalStoppingCost_bernoulli_half_one_le]

/-- Explicit upper bound `ρ(1, 3 / 2) ≤ 17 / 27` by piecewise linearity on `[1, 2]`. -/
theorem minimalStoppingCost_bernoulli_one_three_halves_le :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (3 / 2) ≤ 17 / 27 := by
  have hlin := minimalStoppingCost_eq_of_mem_Icc bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    zero_le_one (n := 1) (c := 3 / 2) (by constructor <;> norm_num)
  norm_num [minimalStoppingCost_bernoulli_one_one] at hlin
  linarith [minimalStoppingCost_bernoulli_one_two_le]

/-- Explicit upper bound `ρ(4, 1) ≤ 77 / 81` via mixing `N = 0` and `N = 3` with weight `2 / 3`. -/
theorem minimalStoppingCost_bernoulli_four_one_le :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 1 ≤ 77 / 81 := by
  have hγ : (2 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  let ψmix := mixStoppingPolicy (fixedSampleStoppingPolicy Bool 0)
    (fixedSampleStoppingPolicy Bool 3) (2 / 3) hγ
  have hmem : ψmix ∈ feasibleStoppingPolicies Bool 1 := by
    have hcomb : (2 / 3 : ℝ) * 0 + (1 - 2 / 3) * 3 = 1 := by norm_num
    rw [← hcomb]
    exact mixStoppingPolicy_mem_feasibleStoppingPolicies le_rfl (by norm_num)
      (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies Nat.cast_zero.le)
      (fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies (by norm_num : ((3 : ℕ) : ℝ) ≤ 3))
      (2 / 3) hγ
  have hle := minimalStoppingCost_le_stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure
    (by norm_num : (0 : ℝ) ≤ 4) hmem
  rw [stoppingCost_mixStoppingPolicy bernoulliThirdMeasure bernoulliTwoThirdsMeasure
      (by norm_num : (0 : ℝ) ≤ 4),
    stoppingCost_bernoulli_fixedSampleStoppingPolicy_zero, kwCap_of_one_le (by norm_num),
    stoppingCost_bernoulli_four_three] at hle
  linarith

/-- **Refutation of the literal early conjecture** (`\rho_0(z, c) \le \rho(z, c)`,
`manuscript.tex:587`) in the Bernoulli model at `z = 1, c = 2` and `z = 1, c = 3 / 2`. -/
theorem bernoulli_disproves_literal_early_conjecture :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 2 <
        finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 2 0 ∧
      minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (3 / 2) <
        finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (3 / 2) 0 := by
  have hfsst2 :
      finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 2 0 = 2 / 3 := by
    rw [finiteRandStoppingCost_zero bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
      zero_le_one (by norm_num)]
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    rw [hfl, stoppingCost_bernoulli_one_two]
  have hfsst32 :
      finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (3 / 2) 0 =
        2 / 3 := by
    rw [finiteRandStoppingCost_zero bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
      zero_le_one (by norm_num)]
    have hfl : ⌊(3 / 2 : ℝ)⌋₊ = 1 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    rw [hfl, stoppingCost_bernoulli_one_one]
  exact ⟨by linarith [minimalStoppingCost_bernoulli_one_two_le],
    by linarith [minimalStoppingCost_bernoulli_one_three_halves_le]⟩

/-- **Refutation of the intended early conjecture at `z = 1, c = 3 / 2`** (`manuscript.tex:587`):
`\rho(1, 3 / 2) \le 17 / 27 < 2 / 3 = \rho_0(1, 3 / 2 + 1)`. -/
theorem bernoulli_disproves_intended_conjecture_z_one :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (3 / 2) <
      finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 (3 / 2 + 1) 0 := by
  rw [finiteRandStoppingCost_zero bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    zero_le_one (by norm_num)]
  have hfl : ⌊(3 / 2 + 1 : ℝ)⌋₊ = 2 :=
    (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
  rw [hfl, stoppingCost_bernoulli_one_two]
  linarith [minimalStoppingCost_bernoulli_one_three_halves_le]

/-- **Refutation of the intended early conjecture at integer budget `c = 1` and `z = 4`**
(`manuscript.tex:587`): `\rho(4, 1) \le 77 / 81 < 1 = \rho_0(4, 2) = \rho_0(4, 1)`. -/
theorem bernoulli_disproves_intended_conjecture_nat :
    minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 1 <
        finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 ((1 : ℝ) + 1) 0 ∧
      minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 1 <
        finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 1 0 := by
  have h2 :
      finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 ((1 : ℝ) + 1) 0 =
        1 := by
    rw [finiteRandStoppingCost_zero bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
      (by norm_num) (by norm_num)]
    have hfl : ⌊(1 : ℝ) + 1⌋₊ = 2 :=
      (Nat.floor_eq_iff (by norm_num)).mpr (by constructor <;> norm_num)
    rw [hfl, stoppingCost_bernoulli_fsst_two_of_four_le (by norm_num)]
  have h1 :
      finiteRandStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 4 1 0 = 1 := by
    rw [finiteRandStoppingCost_zero bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
      (by norm_num) (by norm_num), Nat.floor_one,
      stoppingCost_bernoulli_fsst_one_of_two_le (by norm_num)]
  exact ⟨by linarith [minimalStoppingCost_bernoulli_four_one_le],
    by linarith [minimalStoppingCost_bernoulli_four_one_le]⟩

end EarlyConjectureDisproof

/-! ### 2. Section 7 Trajectory Illustrations (`manuscript.tex:638-652`) -/

section TrajectoryIllustrations

/-- Exact exponential identity `exp(1/2 - 1/2) = 1` matching `x_t = 1/2` under
`stepLR_stdGaussian_ae_volume`. -/
theorem exp_half_sub_half : Real.exp ((1 / 2 : ℝ) - 1 / 2) = 1 := by
  rw [sub_self, Real.exp_zero]

/-- **Gaussian constant unit-LR trajectory (`manuscript.tex:638`)**: starting from `z₀ = 1` and
`c₀ = 20`, along any trajectory `x` with `∀ t, stepLR (x t) = 1`, the optimal budget state is
`(1, 20 - t)` (`20 - t` truncated at `0`). -/
theorem budgetState_stdGaussian_unitLR {x : ℕ → ℝ}
    (hx : ∀ t : ℕ, stepLR stdGaussianMeasure unitMeanGaussianMeasure (x t) = 1) (t : ℕ) :
    budgetState stdGaussianMeasure unitMeanGaussianMeasure
        (mStar stdGaussianMeasure unitMeanGaussianMeasure) 1 20 t (seqPrefix t x) =
      (1, ((20 - t : ℕ) : ℝ)) := by
  induction t with
  | zero => simp [budgetState_zero]
  | succ t ih =>
    have hinit : Fin.init (seqPrefix (t + 1) x) = seqPrefix t x := by
      ext i; simp [Fin.init_def, seqPrefix_apply]
    rw [budgetState_succ, hinit, ih, budgetStepState_apply, seqPrefix_apply,
      hx (Fin.last t), mul_one, mStar_stdGaussian_one, Nat.cast_one]
    congr 1; dsimp only
    by_cases ht : t < 20
    · rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ 20 - t)),
        show 20 - (t + 1) = (20 - t) - 1 by omega, Nat.cast_sub (by omega : 1 ≤ 20 - t),
        Nat.cast_one]
    · have h0 : 20 - t = 0 := by omega
      have h0' : 20 - (t + 1) = 0 := by omega
      rw [h0, h0', Nat.cast_zero, max_eq_right zero_le_one, sub_self]

/-- **Gaussian FSST reduction (`manuscript.tex:638`)**: along any unit-LR trajectory starting from
`z₀ = 1` and `c₀ = 20`, `optStoppingPolicy` has the exact stagewise stopping probabilities of the
deterministic `20`-sample FSST. -/
theorem optStoppingPolicy_prob_stdGaussian_unitLR {x : ℕ → ℝ}
    (hx : ∀ t : ℕ, stepLR stdGaussianMeasure unitMeanGaussianMeasure (x t) = 1) (t : ℕ) :
    (optStoppingPolicy stdGaussianMeasure unitMeanGaussianMeasure
        unitMeanGaussianMeasure_ac_stdGaussianMeasure 1 20 (by norm_num)).prob t (seqPrefix t x) =
      (fixedSampleStoppingPolicy ℝ 20).prob t (seqPrefix t x) := by
  rw [optStoppingPolicy_def, budgetStoppingPolicy_prob, budgetState_stdGaussian_unitLR hx t]
  dsimp only
  rw [mStar_stdGaussian_one, Nat.cast_one, fixedSampleStoppingPolicy_prob]
  by_cases ht : 20 ≤ t
  · have h0 : 20 - t = 0 := by omega
    rw [h0, Nat.cast_zero, zero_div, sub_zero, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  · have h1 : 1 ≤ 20 - t := by omega
    have hpos : (0 : ℝ) < ((20 - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 20 - t)
    rw [max_eq_left (by exact_mod_cast h1 : (1 : ℝ) ≤ ((20 - t : ℕ) : ℝ)), div_self hpos.ne',
      sub_self, ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- **Bernoulli all-ones trajectory likelihood ratio (`manuscript.tex:652`)**: along
`x := fun _ ↦ true` from `z₀ = 1`, `z_t = 2 ^ t` for all `t`. -/
theorem budgetState_bernoulliThird_allOnes_fst (c₀ : ℝ) (t : ℕ) :
    (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
        (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure) 1 c₀ t
        (seqPrefix t (fun _ : ℕ ↦ true))).1 =
      (2 : ℝ) ^ t := by
  induction t with
  | zero => simp [budgetState_zero]
  | succ t ih =>
    have hinit : Fin.init (seqPrefix (t + 1) (fun _ : ℕ ↦ true)) =
        seqPrefix t (fun _ : ℕ ↦ true) := by
      ext i; simp [Fin.init_def, seqPrefix_apply]
    rw [budgetState_succ, hinit, budgetStepState_apply, ih, seqPrefix_apply,
      stepLR_bernoulliThird_true, pow_succ]

/-- In the Bernoulli(`1/3` vs `2/3`) model, `m*(2) ≤ 9`. -/
theorem mStar_bernoulliThird_two_le_nine :
    mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 ≤ 9 := by
  by_contra hgt
  have hm10 : (10 : ℝ) ≤ (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 : ℝ) := by
    exact_mod_cast (by omega : 10 ≤ mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2)
  have hinv := unlimitedRandGain_le_inv bernoulliThirdMeasure bernoulliTwoThirdsMeasure
    (by norm_num : (0 : ℝ) ≤ 2) (by linarith :
      (0 : ℝ) < (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 : ℝ))
  have hdiv : 1 / (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2 : ℝ) ≤ 1 / 10 :=
    div_le_div_of_nonneg_left zero_le_one (by norm_num) hm10
  have heq := unlimitedRandGain_mStar_eq_supUnlimitedRandGain
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure (by norm_num : (0 : ℝ) ≤ 2)
  have hle := unlimitedRandGain_le_supUnlimitedRandGain bernoulliThirdMeasure
    bernoulliTwoThirdsMeasure (by norm_num : (0 : ℝ) ≤ 2) le_rfl (by norm_num : (1 : ℝ) ≤ 2)
  linarith [unlimitedRandGain_bernoulliThird_two_two_ge]

/-- **Bernoulli all-ones trajectory initial budget (`manuscript.tex:652`)**: starting from
`(z₀, c₀) = (1, 10)` along `x_t = true`, `c_t = 10 - t` for `t ≤ 2`. -/
theorem budgetState_bernoulliThird_allOnes_snd_le_two {t : ℕ} (ht : t ≤ 2) :
    (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
        (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure) 1 10 t
        (seqPrefix t (fun _ : ℕ ↦ true))).2 =
      10 - (t : ℝ) := by
  have h0 : (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
      (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure) 1 10 0
      (seqPrefix 0 (fun _ : ℕ ↦ true))).2 = 10 := by simp [budgetState_zero]
  have h1 : (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
      (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure) 1 10 1
      (seqPrefix 1 (fun _ : ℕ ↦ true))).2 = 9 := by
    have hinit : Fin.init (seqPrefix 1 (fun _ : ℕ ↦ true)) = seqPrefix 0 (fun _ ↦ true) := by
      ext i; exact Fin.elim0 i
    rw [budgetState_succ, hinit, budgetStepState_apply, budgetState_zero, mStar_bernoulliThird_one]
    norm_num
  have h2 : (budgetState bernoulliThirdMeasure bernoulliTwoThirdsMeasure
      (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure) 1 10 2
      (seqPrefix 2 (fun _ : ℕ ↦ true))).2 = 8 := by
    have hinit : Fin.init (seqPrefix 2 (fun _ : ℕ ↦ true)) = seqPrefix 1 (fun _ ↦ true) := by
      ext i; simp [Fin.init_def, seqPrefix_apply]
    rw [budgetState_succ, hinit, budgetStepState_apply, budgetState_bernoulliThird_allOnes_fst, h1]
    have hm2 : (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure ((2 : ℝ) ^ 1) : ℝ) ≤ 9 := by
      rw [pow_one]; exact_mod_cast mStar_bernoulliThird_two_le_nine
    rw [max_eq_left hm2]; norm_num
  interval_cases t
  · rw [h0]; norm_num
  · rw [h1]; norm_num
  · rw [h2]; norm_num

/-- **Continuation-probability transition law (`manuscript.tex:652`)**: whenever
`c_s ≤ m*(z_s)` and `c_{s+1} ≤ m*(z_{s+1})`, the stage-`(s + 1)` continuation probability of
`optStoppingPolicy` equals `(m*(z_s) - 1) / m*(z_{s+1})`. -/
theorem one_sub_optStoppingPolicy_prob_succ_of_le {X : Type*} [MeasurableSpace X]
    {P₀ P₁ : Measure X} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀)
    {z₀ c₀ : ℝ} (hc₀ : 0 ≤ c₀) (x : ℕ → X) (s : ℕ)
    (hcs : (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ s (seqPrefix s x)).2 ≤
      (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ s (seqPrefix s x)).1 : ℝ))
    (hcs1 : (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ (s + 1) (seqPrefix (s + 1) x)).2 ≤
      (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ (s + 1) (seqPrefix (s + 1) x)).1 : ℝ)) :
    let z := fun k ↦ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ k (seqPrefix k x)).1
    1 - (optStoppingPolicy P₀ P₁ hP z₀ c₀ hc₀).prob (s + 1) (seqPrefix (s + 1) x) =
      ((mStar P₀ P₁ (z s) : ℝ) - 1) / (mStar P₀ P₁ (z (s + 1)) : ℝ) := by
  intro z
  rw [optStoppingPolicy_def, budgetStoppingPolicy_prob]
  dsimp only [z]
  have hinit : Fin.init (seqPrefix (s + 1) x) = seqPrefix s x := by
    ext i; simp [Fin.init_def, seqPrefix_apply]
  have hc_succ :
      (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ (s + 1) (seqPrefix (s + 1) x)).2 =
        (mStar P₀ P₁ (budgetState P₀ P₁ (mStar P₀ P₁) z₀ c₀ s (seqPrefix s x)).1 : ℝ) - 1 := by
    rw [budgetState_succ, hinit, budgetStepState_apply, max_eq_right hcs]
  rw [max_eq_right hcs1, hc_succ]
  ring

end TrajectoryIllustrations

/-! ### 3. Appendix G (`\tilde{\rho}_k`) & Appendix H Refutations (`manuscript.tex:996, 1043`) -/

section AppendixGErratum

/-- Auxiliary sequence `\tilde{\rho}_k` from Appendix G `\eqref{eq:rho_tilde_k_recursion}`
(`manuscript.tex:998`), initialized at `\tilde{\rho}_0 = \rho_0`. -/
noncomputable def tildeRho {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) :
    ℕ → ℝ → ℝ → ℝ
  | 0, z, c => finiteRandStoppingCost P₀ P₁ z c 0
  | k + 1, z, c =>
      kwCap z - c * ⨆ b ∈ Set.Ici (max 1 c),
        (kwCap z - ∫ x₀, tildeRho P₀ P₁ k (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b

/-- Base case `\tilde{\rho}_0(z, c) = \rho_0(z, c)`. -/
@[simp, grind =]
theorem tildeRho_zero {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (z c : ℝ) :
    tildeRho P₀ P₁ 0 z c = finiteRandStoppingCost P₀ P₁ z c 0 := by rfl

/-- Step recurrence `\eqref{eq:rho_tilde_k_recursion}` for `\tilde{\rho}_{k+1}`. -/
@[simp, grind =]
theorem tildeRho_succ {X : Type*} [MeasurableSpace X] (P₀ P₁ : Measure X) (k : ℕ) (z c : ℝ) :
    tildeRho P₀ P₁ (k + 1) z c =
      kwCap z - c * ⨆ b ∈ Set.Ici (max 1 c),
        (kwCap z - ∫ x₀, tildeRho P₀ P₁ k (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b := by rfl

private lemma stoppingCost_fixedSampleStoppingPolicy_succ_local {X : Type*}
    [MeasurableSpace X] (P₀ P₁ : Measure X) [IsProbabilityMeasure P₀] {z : ℝ} (hz : 0 ≤ z)
    (N : ℕ) :
    stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X (N + 1)) =
      ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀) (fixedSampleStoppingPolicy X N) ∂P₀ := by
  rw [stoppingCost_eq_one_step P₀ P₁ hz (fixedSampleStoppingPolicy X (N + 1))]
  have hshift : ∀ x₀ : X,
      shiftStoppingPolicy (fixedSampleStoppingPolicy X (N + 1)) x₀ =
        fixedSampleStoppingPolicy X N :=
    fun x₀ ↦ by ext t u; simp [shiftStoppingPolicy_prob, fixedSampleStoppingPolicy_prob]
  simp [hshift]

private lemma tildeRho_one_gain_eq_fsst {X : Type*} [MeasurableSpace X] {P₀ P₁ : Measure X}
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] (hP : P₁ ≪ P₀) {z : ℝ} (hz : 0 ≤ z)
    {b : ℝ} (hb : 1 ≤ b) :
    (kwCap z - ∫ x₀, tildeRho P₀ P₁ 0 (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b =
      (kwCap z -
        stoppingCost P₀ P₁ z (fixedSampleStoppingPolicy X ⌊b⌋₊)) / b := by
  have hcongr :
      ∫ x₀, tildeRho P₀ P₁ 0 (z * stepLR P₀ P₁ x₀) (b - 1) ∂P₀ =
        ∫ x₀, stoppingCost P₀ P₁ (z * stepLR P₀ P₁ x₀)
          (fixedSampleStoppingPolicy X ⌊b - 1⌋₊) ∂P₀ := by
    refine integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only
    rw [tildeRho_zero, finiteRandStoppingCost_zero hP (mul_nonneg hz (stepLR_nonneg P₀ P₁ x₀))
      (sub_nonneg.mpr hb)]
  have hfl : ⌊b - 1⌋₊ + 1 = ⌊b⌋₊ := by
    have h := Nat.floor_add_one (a := b - 1) (sub_nonneg.mpr hb)
    rw [sub_add_cancel] at h
    exact h.symm
  rw [hcongr, ← stoppingCost_fixedSampleStoppingPolicy_succ_local P₀ P₁ hz ⌊b - 1⌋₊, hfl]

private lemma stoppingCost_bernoulli_quarter_one :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 4)
        (fixedSampleStoppingPolicy Bool 1) = 1 / 4 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_one (by norm_num),
    kwCap_of_le_one (by norm_num), kwCap_of_le_one (by norm_num)]
  norm_num

private lemma stoppingCost_bernoulli_half_two :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 2)
        (fixedSampleStoppingPolicy Bool 2) = 7 / 18 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by norm_num) 1]
  norm_num
  rw [stoppingCost_bernoulli_one_one, stoppingCost_bernoulli_quarter_one]
  norm_num

private lemma stoppingCost_bernoulli_one_three :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
        (fixedSampleStoppingPolicy Bool 3) = 14 / 27 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ zero_le_one 2]
  norm_num
  rw [stoppingCost_bernoulli_two_two, stoppingCost_bernoulli_half_two]
  norm_num

private lemma stoppingCost_bernoulli_quarter_two :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 4)
        (fixedSampleStoppingPolicy Bool 2) = 1 / 4 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by norm_num) 1]
  norm_num
  have h8 : stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 8)
      (fixedSampleStoppingPolicy Bool 1) = 1 / 8 := by
    rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_one (by norm_num),
      kwCap_of_le_one (by norm_num), kwCap_of_le_one (by norm_num)]
    norm_num
  rw [stoppingCost_bernoulli_half_one, h8]
  norm_num

private lemma stoppingCost_bernoulli_half_three :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure (1 / 2)
        (fixedSampleStoppingPolicy Bool 3) = 7 / 18 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by norm_num) 2]
  norm_num
  rw [stoppingCost_bernoulli_one_two, stoppingCost_bernoulli_quarter_two]
  norm_num

private lemma stoppingCost_bernoulli_two_three :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 2
        (fixedSampleStoppingPolicy Bool 3) = 7 / 9 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ (by norm_num) 2]
  norm_num
  rw [stoppingCost_bernoulli_fsst_two_of_four_le (by norm_num), stoppingCost_bernoulli_one_two]
  norm_num

private lemma stoppingCost_bernoulli_one_four :
    stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
        (fixedSampleStoppingPolicy Bool 4) = 14 / 27 := by
  rw [stoppingCost_bernoulli_fixedSampleStoppingPolicy_succ zero_le_one 3]
  norm_num
  rw [stoppingCost_bernoulli_two_three, stoppingCost_bernoulli_half_three]
  norm_num

private lemma bernoulli_tildeGain_le_of_ge_five_halves {b : ℝ} (hb : 5 / 2 ≤ b) :
    (kwCap (1 : ℝ) -
        stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
          (fixedSampleStoppingPolicy Bool ⌊b⌋₊)) / b ≤ 13 / 81 := by
  let P₀ := bernoulliThirdMeasure
  let P₁ := bernoulliTwoThirdsMeasure
  have hb0 : 0 < b := by linarith
  have h1 : kwCap (1 : ℝ) = 1 := kwCap_one
  rw [h1]
  by_cases h3 : b < 3
  · have hfl : ⌊b⌋₊ = 2 :=
      (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; constructor <;> linarith)
    rw [hfl, stoppingCost_bernoulli_one_two]
    have hdiv : (1 - (2 / 3 : ℝ)) / b ≤ (1 - (2 / 3 : ℝ)) / (5 / 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
    linarith
  · have h3_le : 3 ≤ b := le_of_not_gt h3
    by_cases h4 : b < 4
    · have hfl : ⌊b⌋₊ = 3 :=
        (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; constructor <;> linarith)
      rw [hfl, stoppingCost_bernoulli_one_three]
      have hdiv : (1 - (14 / 27 : ℝ)) / b ≤ (1 - (14 / 27 : ℝ)) / 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3_le
      linarith
    · have h4_le : 4 ≤ b := le_of_not_gt h4
      by_cases h5 : b < 5
      · have hfl : ⌊b⌋₊ = 4 :=
          (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; constructor <;> linarith)
        rw [hfl, stoppingCost_bernoulli_one_four]
        have hdiv : (1 - (14 / 27 : ℝ)) / b ≤ (1 - (14 / 27 : ℝ)) / 4 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) h4_le
        linarith
      · have h5_le : 5 ≤ b := le_of_not_gt h5
        by_cases h6 : b < 6
        · have hfl : ⌊b⌋₊ = 5 :=
            (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; constructor <;> linarith)
          rw [hfl]
          have hmem := fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies
            (X := Bool) (c := 5) le_rfl
          have hmin := (minimalStoppingCost_bernoulli_one_five_gt).trans_le
            (minimalStoppingCost_le_stoppingCost P₀ P₁ zero_le_one hmem)
          have hnum : 1 - stoppingCost P₀ P₁ 1 (fixedSampleStoppingPolicy Bool 5) < 4 / 5 := by
            linarith
          have hdiv := div_lt_div_of_pos_right hnum (by linarith : 0 < b)
          have hdiv2 : (4 / 5 : ℝ) / b ≤ (4 / 5 : ℝ) / 5 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) h5_le
          linarith
        · have h6_le : 6 ≤ b := le_of_not_gt h6
          by_cases h7 : b < 7
          · have hfl : ⌊b⌋₊ = 6 :=
              (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; constructor <;> linarith)
            rw [hfl]
            have hmem := fixedSampleStoppingPolicy_mem_feasibleStoppingPolicies
              (X := Bool) (c := 6) le_rfl
            have hmin := (minimalStoppingCost_bernoulli_one_six_gt).trans_le
              (minimalStoppingCost_le_stoppingCost P₀ P₁ zero_le_one hmem)
            have hnum : 1 - stoppingCost P₀ P₁ 1 (fixedSampleStoppingPolicy Bool 6) < 8 / 9 := by
              linarith
            have hdiv := div_lt_div_of_pos_right hnum (by linarith : 0 < b)
            have hdiv2 : (8 / 9 : ℝ) / b ≤ (8 / 9 : ℝ) / 6 :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6_le
            linarith
          · have h7_le : 7 ≤ b := le_of_not_gt h7
            have hnn : 0 ≤ stoppingCost P₀ P₁ 1 (fixedSampleStoppingPolicy Bool ⌊b⌋₊) :=
              stoppingCost_nonneg P₀ P₁ zero_le_one _
            have hdiv : (1 - stoppingCost P₀ P₁ 1 (fixedSampleStoppingPolicy Bool ⌊b⌋₊)) / b ≤
                1 / b := div_le_div_of_nonneg_right (by linarith) hb0.le
            have hdiv2 : (1 : ℝ) / b ≤ 1 / 7 :=
              div_le_div_of_nonneg_left zero_le_one (by norm_num) h7_le
            linarith

private lemma bernoulli_tildeGain_le_of_ge_two {b : ℝ} (hb : 2 ≤ b) :
    (kwCap (1 : ℝ) -
        stoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1
          (fixedSampleStoppingPolicy Bool ⌊b⌋₊)) / b ≤ 1 / 6 := by
  by_cases h52 : 5 / 2 ≤ b
  · exact (bernoulli_tildeGain_le_of_ge_five_halves h52).trans (by norm_num)
  · have hfl : ⌊b⌋₊ = 2 :=
      (Nat.floor_eq_iff (by linarith)).mpr (by norm_num; constructor <;> linarith)
    rw [kwCap_one, hfl, stoppingCost_bernoulli_one_two]
    have hdiv : (1 - (2 / 3 : ℝ)) / b ≤ (1 - (2 / 3 : ℝ)) / 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hb
    linarith

/-- **Appendix G Erratum (`manuscript.tex:996-1020`)**: in the Bernoulli(`1/3` vs `2/3`) model,
the auxiliary iterate `\tilde{\rho}_1(1, \bullet)` from `\eqref{eq:rho_tilde_k_recursion}` is
**not** piecewise linear on integer intervals `[n, n + 1]`: on `[2, 3]`,
`\tilde{\rho}_1(1, 2) = 2 / 3`, `\tilde{\rho}_1(1, 5 / 2) > 16 / 27`, and
`\tilde{\rho}_1(1, 3) ≤ 14 / 27`, so the midpoint strictly exceeds the chord average. -/
theorem tildeRho_bernoulli_one_not_affine_Icc_two_three :
    let rt := tildeRho bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 1
    rt 2 = 2 / 3 ∧ 16 / 27 < rt (5 / 2) ∧ rt 3 ≤ 14 / 27 ∧
      (rt 2 + rt 3) / 2 < rt (5 / 2) ∧
      ¬ ∀ c ∈ Set.Icc (2 : ℝ) 3,
          rt c = (1 - (c - 2)) * rt 2 + (c - 2) * rt 3 := by
  intro rt
  let P₀ := bernoulliThirdMeasure
  let P₁ := bernoulliTwoThirdsMeasure
  let hP := bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
  let f : ℝ → ℝ := fun b ↦
    (kwCap (1 : ℝ) - ∫ x₀, tildeRho P₀ P₁ 0 (1 * stepLR P₀ P₁ x₀) (b - 1) ∂P₀) / b
  let g : ℝ → ℝ := fun b ↦
    (kwCap (1 : ℝ) - stoppingCost P₀ P₁ 1 (fixedSampleStoppingPolicy Bool ⌊b⌋₊)) / b
  have hfg : ∀ {b : ℝ}, 1 ≤ b → f b = g b :=
    fun {b} hb ↦ tildeRho_one_gain_eq_fsst hP zero_le_one hb
  have hsup_cong : ∀ {a : ℝ}, 1 ≤ a →
      (⨆ b ∈ Set.Ici a, f b) = ⨆ b ∈ Set.Ici a, g b := fun {a} ha ↦ by
    refine iSup_congr fun b ↦ ?_
    by_cases hb : b ∈ Set.Ici a
    · simp only [ciSup_pos hb]; exact hfg (ha.trans (Set.mem_Ici.mp hb))
    · simp only [ciSup_neg hb]
  have hrt_two : rt 2 = 2 / 3 := by
    change tildeRho P₀ P₁ 1 1 2 = 2 / 3
    rw [tildeRho_succ, max_eq_right (by norm_num : (1 : ℝ) ≤ 2)]
    change kwCap (1 : ℝ) - 2 * (⨆ b ∈ Set.Ici (2 : ℝ), f b) = 2 / 3
    rw [hsup_cong (by norm_num), kwCap_one]
    have hsup : (⨆ b ∈ Set.Ici (2 : ℝ), g b) = 1 / 6 := by
      have hbdd : BddAbove (Set.range fun b : ℝ ↦ ⨆ (_ : b ∈ Set.Ici (2 : ℝ)), g b) := by
        refine ⟨1 / 6, ?_⟩
        rintro _ ⟨b, rfl⟩
        exact Real.iSup_le (fun hb ↦ bernoulli_tildeGain_le_of_ge_two (Set.mem_Ici.mp hb))
          (by norm_num)
      refine le_antisymm ?_ ?_
      · exact Real.iSup_le (fun b ↦ Real.iSup_le (fun hb ↦
          bernoulli_tildeGain_le_of_ge_two (Set.mem_Ici.mp hb)) (by norm_num)) (by norm_num)
      · have hval : g 2 = 1 / 6 := by
          dsimp only [g]
          rw [kwCap_one,
            show ⌊(2 : ℝ)⌋₊ = 2 from (Nat.floor_eq_iff (by norm_num)).mpr ⟨le_rfl, by norm_num⟩,
            stoppingCost_bernoulli_one_two]
          norm_num
        calc (1 / 6 : ℝ) = g 2 := hval.symm
          _ = ⨆ (_ : (2 : ℝ) ∈ Set.Ici 2), g 2 := by rw [ciSup_pos (Set.mem_Ici.mpr le_rfl)]
          _ ≤ ⨆ b ∈ Set.Ici (2 : ℝ), g b := le_ciSup hbdd 2
    rw [hsup]; norm_num
  have hrt_mid : 16 / 27 < rt (5 / 2) := by
    change 16 / 27 < tildeRho P₀ P₁ 1 1 (5 / 2)
    rw [tildeRho_succ, max_eq_right (by norm_num : (1 : ℝ) ≤ 5 / 2)]
    change 16 / 27 < kwCap (1 : ℝ) - (5 / 2) * (⨆ b ∈ Set.Ici (5 / 2 : ℝ), f b)
    rw [hsup_cong (by norm_num), kwCap_one]
    have hsup_le : (⨆ b ∈ Set.Ici (5 / 2 : ℝ), g b) ≤ 13 / 81 :=
      Real.iSup_le (fun b ↦ Real.iSup_le (fun hb ↦
        bernoulli_tildeGain_le_of_ge_five_halves (Set.mem_Ici.mp hb)) (by norm_num))
        (by norm_num)
    linarith
  have hrt_three : rt 3 ≤ 14 / 27 := by
    change tildeRho P₀ P₁ 1 1 3 ≤ 14 / 27
    rw [tildeRho_succ, max_eq_right (by norm_num : (1 : ℝ) ≤ 3)]
    change kwCap (1 : ℝ) - 3 * (⨆ b ∈ Set.Ici (3 : ℝ), f b) ≤ 14 / 27
    rw [hsup_cong (by norm_num), kwCap_one]
    have hbdd : BddAbove (Set.range fun b : ℝ ↦ ⨆ (_ : b ∈ Set.Ici (3 : ℝ)), g b) := by
      refine ⟨1 / 6, ?_⟩
      rintro _ ⟨b, rfl⟩
      exact Real.iSup_le (fun hb ↦
        bernoulli_tildeGain_le_of_ge_two (by linarith [Set.mem_Ici.mp hb])) (by norm_num)
    have hval : g 3 = 13 / 81 := by
      dsimp only [g]
      rw [kwCap_one,
        show ⌊(3 : ℝ)⌋₊ = 3 from (Nat.floor_eq_iff (by norm_num)).mpr ⟨le_rfl, by norm_num⟩,
        stoppingCost_bernoulli_one_three]
      norm_num
    have hge : 13 / 81 ≤ ⨆ b ∈ Set.Ici (3 : ℝ), g b := by
      calc (13 / 81 : ℝ) = g 3 := hval.symm
        _ = ⨆ (_ : (3 : ℝ) ∈ Set.Ici 3), g 3 := by rw [ciSup_pos (Set.mem_Ici.mpr le_rfl)]
        _ ≤ ⨆ b ∈ Set.Ici (3 : ℝ), g b := le_ciSup hbdd 3
    linarith
  refine ⟨hrt_two, hrt_mid, hrt_three, by linarith, fun haff ↦ ?_⟩
  have h52 := haff (5 / 2) (by constructor <;> norm_num)
  linarith

/-- **Appendix H Erratum (Bernoulli instantiation, `manuscript.tex:1043`)**: in the
Bernoulli(`1/3` vs `2/3`) model, `c ↦ \rho(1, c)` is strictly decreasing at `c = 1 = m*(1)`
and fails `MonotoneOn` on `[m*(1), ∞)`. -/
theorem not_monotoneOn_minimalStoppingCost_bernoulli_one :
    ¬ MonotoneOn
        (fun c ↦ minimalStoppingCost bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 c)
        (Set.Ici (mStar bernoulliThirdMeasure bernoulliTwoThirdsMeasure 1 : ℝ)) :=
  not_monotoneOn_minimalStoppingCost_c_Ici_mStar
    bernoulliTwoThirdsMeasure_ac_bernoulliThirdMeasure
    bernoulliThirdMeasure_ac_bernoulliTwoThirdsMeasure
    (by rw [klDiv_bernoulliThird_bernoulliTwoThirds]; positivity) zero_lt_one

end AppendixGErratum

end Papers.arxiv_2605_31465
