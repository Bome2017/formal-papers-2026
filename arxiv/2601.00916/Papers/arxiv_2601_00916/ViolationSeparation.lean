module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chanatip Sujsuntinukul, Christophe
   Chesneau, "Variants of the Damascus inequality", arXiv:2601.00916 (v4),
   https://arxiv.org/abs/2601.00916, DOI: https://doi.org/10.1007/s11139-026-01345-1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2601_00916.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2601_00916.Counterexamples

/-!
# Higher-Dimensional Non-Separation and Shifted-Ball Negativity for `I_n^m`

This module formalizes concrete counterexample, non-separation, and shifted-ball negativity
results from Section 5 (`Non-solutions discussion`) of `arXiv:2601.00916v4`:
- Explicit membership `(1/2, 3/2, 4/3) ∈ I_6^3` (Example 5.4, Figure `\ref{example}`).
- Failure of separation from `{x_j = 1}` in higher dimensions (Section 5, lines 690–692): already
  for `(m, n) = (4, 5)`—and whenever `(4 ≤ m ∧ 4 ≤ n)`, `(5 ≤ m ∧ 2 ≤ n)`, or
  `(7 ≤ m ∧ 1 ≤ n)`—no `δ > 0` separates `I_n^m` from `{x_j = 1}`.
- Claim 5.3 (`\label{Claim1}`, Section 5, lines 546–548; proof lines 575–599): negativity of
  `S_n^3` on translated closed `ℓ^∞`-balls `B_∞((ρ̃, 1/ρ̃, 1), ε_f)` for `0 < ρ̃ < ρ`, together
  with a non-vacuity witness for the reference ball around `(ρ, 1/ρ, 1)`.

## Main declarations

- `Papers.«arxiv-2601.00916».example_three_six_violation`
- `Papers.«arxiv-2601.00916».not_exists_uniform_separation_from_one`
- `Papers.«arxiv-2601.00916».not_exists_separation_from_one_of_padding`
- `Papers.«arxiv-2601.00916».damascusSum_three_neg_on_shifted_closedBall`
- `Papers.«arxiv-2601.00916».exists_ref_ball_damascusSum_three_lt`
-/

public section

namespace Papers.arxiv_2601_00916

/-! ### Example 5.4 and failure of separation from `{x_j = 1}` -/

/-- Example 5.4 (Figure `\ref{example}`): `(1/2, 3/2, 4/3) ∈ I_6^3`. -/
theorem example_three_six_violation :
    vec3 (1 / 2) (3 / 2) (4 / 3) ∈ violationSet 3 6 :=
  vec3_half_three_halves_four_thirds_mem_violationSet (by norm_num)

/-- Section 5 (lines 690–692): separation of `I_n^m` from `{x_j = 1}` fails already for
`(m, n) = (4, 5)`, because padding `(1/2, 3/2, 4/3) ∈ I_5^3` with `1` yields
`(1/2, 3/2, 4/3, 1) ∈ I_5^4`, whose last coordinate equals `1`. -/
theorem not_exists_uniform_separation_from_one :
    ∃ m n : ℕ, 1 ≤ m ∧ 1 ≤ n ∧
      ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ violationSet m n, ∀ j : Fin m, δ < |x j - 1| := by
  refine ⟨4, 5, by decide, by decide, ?_⟩
  rintro ⟨δ, hδ_pos, hunif⟩
  have hmem3 : vec3 (1 / 2) (3 / 2) (4 / 3) ∈ violationSet 3 5 :=
    vec3_half_three_halves_four_thirds_mem_violationSet (by norm_num)
  have hmem4 : Fin.snoc (vec3 (1 / 2) (3 / 2) (4 / 3)) 1 ∈ violationSet 4 5 :=
    violationSet_snoc_one hmem3
  have hsep := hunif _ hmem4 (Fin.last 3)
  simp only [Fin.snoc_last, sub_self, abs_zero] at hsep
  linarith

private lemma exists_mem_violationSet_last_eq_one_of_add {m₀ n : ℕ}
    (hx₀ : ∃ x₀ : Fin m₀ → ℝ, x₀ ∈ violationSet m₀ n) (k : ℕ) :
    ∃ x ∈ violationSet (m₀ + k + 1) n, x (Fin.last (m₀ + k)) = 1 := by
  induction k with
  | zero =>
    obtain ⟨x₀, hx₀⟩ := hx₀
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) x₀ 1, violationSet_snoc_one hx₀, ?_⟩
    simp only [Nat.add_zero, Fin.snoc_last]
  | succ k ih =>
    obtain ⟨x, hx, _⟩ := ih
    refine ⟨Fin.snoc (α := fun _ ↦ ℝ) x 1, violationSet_snoc_one hx, ?_⟩
    simp only [Fin.snoc_last]

/-- Section 5 (lines 690–692) and Remark 4.2 (`\label{rmk1}`): by inductive padding with `1`
from the violation witnesses in `I_n^3` (`n ≥ 4`), `I_n^4` (`n ≥ 2`), and `I_n^6` (`n ≥ 1`), no
`δ > 0` separates `I_n^m` from `{x_j = 1}` whenever `(4 ≤ m ∧ 4 ≤ n)`, `(5 ≤ m ∧ 2 ≤ n)`, or
`(7 ≤ m ∧ 1 ≤ n)`. -/
theorem not_exists_separation_from_one_of_padding {m n : ℕ}
    (h : (4 ≤ m ∧ 4 ≤ n) ∨ (5 ≤ m ∧ 2 ≤ n) ∨ (7 ≤ m ∧ 1 ≤ n)) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ violationSet m n, ∀ j : Fin m, δ < |x j - 1| := by
  have hex : ∃ x ∈ violationSet m n, ∃ j : Fin m, x j = 1 := by
    rcases h with ⟨hm4, hn4⟩ | ⟨hm5, hn2⟩ | ⟨hm7, hn1⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = 3 + k + 1 := ⟨m - 4, by omega⟩
      have hx₀ : ∃ x₀ : Fin 3 → ℝ, x₀ ∈ violationSet 3 n := by
        obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ := exists_violation_three_of_four_le hn4
        exact ⟨x₀, mem_violationSet_iff.mpr ⟨hx₀_mem, hx₀_pos⟩⟩
      obtain ⟨x, hx, hlast⟩ := exists_mem_violationSet_last_eq_one_of_add hx₀ k
      exact ⟨x, hx, Fin.last (3 + k), hlast⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = 4 + k + 1 := ⟨m - 5, by omega⟩
      have hx₀ : ∃ x₀ : Fin 4 → ℝ, x₀ ∈ violationSet 4 n := by
        obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ :=
          exists_violation_of_four_le_two_le_or_six_le (m := 4) (Or.inl ⟨le_rfl, hn2⟩)
        exact ⟨x₀, mem_violationSet_iff.mpr ⟨hx₀_mem, hx₀_pos⟩⟩
      obtain ⟨x, hx, hlast⟩ := exists_mem_violationSet_last_eq_one_of_add hx₀ k
      exact ⟨x, hx, Fin.last (4 + k), hlast⟩
    · obtain ⟨k, rfl⟩ : ∃ k, m = 6 + k + 1 := ⟨m - 7, by omega⟩
      have hx₀ : ∃ x₀ : Fin 6 → ℝ, x₀ ∈ violationSet 6 n := by
        obtain ⟨x₀, hx₀_mem, hx₀_pos⟩ :=
          exists_violation_of_four_le_two_le_or_six_le (m := 6) (Or.inr ⟨le_rfl, hn1⟩)
        exact ⟨x₀, mem_violationSet_iff.mpr ⟨hx₀_mem, hx₀_pos⟩⟩
      obtain ⟨x, hx, hlast⟩ := exists_mem_violationSet_last_eq_one_of_add hx₀ k
      exact ⟨x, hx, Fin.last (6 + k), hlast⟩
  rintro ⟨δ, hδ_pos, hsep⟩
  obtain ⟨x, hx, j, hj⟩ := hex
  have hbad := hsep x hx j
  rw [hj] at hbad
  simp only [sub_self, abs_zero] at hbad
  linarith

/-! ### Shifted ball negativity (Claim 5.3, `\label{Claim1}`, Section 5, lines 546–548) -/

private lemma abs_pow_lt_of_abs_lt_one_div_hundred {x : ℝ} (hx : |x| < 1 / 100)
    {k : ℕ} (hk : 4 ≤ k) : |x ^ k| < 1 / 100 := by
  rw [abs_pow]
  calc
    |x| ^ k ≤ (1 / 100 : ℝ) ^ k := pow_le_pow_left₀ (abs_nonneg x) hx.le k
    _ ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    _ < 1 / 100 := by norm_num

/-- Claim 5.3 (`\label{Claim1}`, Section 5, lines 546–548; proof lines 575–599): if
`S_n^3 < -3/4` on the closed `ℓ^∞`-ball of radius `ε_f < 1/100` around `(ρ, ρ⁻¹, 1)` (with
`0 < ρ < 1/4`), then `S_n^3 < 0` on the translated closed `ℓ^∞`-ball of radius `ε_f` around
`(ρ̃, ρ̃⁻¹, 1)` for every `0 < ρ̃ < ρ`. -/
theorem damascusSum_three_neg_on_shifted_closedBall {n : ℕ} (hn : 4 ≤ n)
    {ρ εf ρtilde : ℝ} (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1 / 4)
    (hε_pos : 0 < εf) (hε_lt : εf < 1 / 100)
    (hball : ∀ p ∈ Metric.closedBall (vec3 ρ ρ⁻¹ 1) εf, damascusSum 3 n p < -3 / 4)
    (hρtilde_pos : 0 < ρtilde) (hρtilde_lt : ρtilde < ρ) :
    ∀ p ∈ Metric.closedBall (vec3 ρtilde ρtilde⁻¹ 1) εf, damascusSum 3 n p < 0 := by
  intro p hp
  rw [Metric.mem_closedBall, dist_pi_le_iff hε_pos.le] at hp
  have hp0_abs : |p 0 - ρtilde| ≤ εf := by simpa [Real.dist_eq] using hp 0
  have hp1_abs : |p 1 - ρtilde⁻¹| ≤ εf := by simpa [Real.dist_eq] using hp 1
  have hp2_abs : |p 2 - 1| ≤ εf := by simpa [Real.dist_eq] using hp 2
  obtain ⟨hp0_lo, hp0_hi⟩ := abs_le.mp hp0_abs
  obtain ⟨hp1_lo, _⟩ := abs_le.mp hp1_abs
  let q : Fin 3 → ℝ := vec3 (p 0 + ρ - ρtilde) (p 1 + ρ⁻¹ - ρtilde⁻¹) (p 2)
  have hq_mem : q ∈ Metric.closedBall (vec3 ρ ρ⁻¹ 1) εf := by
    rw [Metric.mem_closedBall, dist_pi_le_iff hε_pos.le]
    intro j
    fin_cases j <;> dsimp
    · have h0 : q 0 - ρ = p 0 - ρtilde := by simp [q]; ring
      rw [Real.dist_eq, h0]
      exact hp0_abs
    · have h1 : q 1 - ρ⁻¹ = p 1 - ρtilde⁻¹ := by simp [q]; ring
      rw [Real.dist_eq, h1]
      exact hp1_abs
    · have h2 : q 2 - 1 = p 2 - 1 := rfl
      rw [Real.dist_eq, h2]
      exact hp2_abs
  have hq_sum : damascusSum 3 n q < -3 / 4 := hball q hq_mem
  have hρ_inv_gt : 4 < ρ⁻¹ := by
    rw [lt_inv_comm₀ (by norm_num) hρ_pos]
    linarith
  have hinv_lt : ρ⁻¹ < ρtilde⁻¹ := inv_strictAnti₀ hρtilde_pos hρtilde_lt
  have hq1_ge : 2 ≤ q 1 := by
    change 2 ≤ p 1 + ρ⁻¹ - ρtilde⁻¹
    linarith
  have hq1_lt_p1 : q 1 < p 1 := by
    change p 1 + ρ⁻¹ - ρtilde⁻¹ < p 1
    linarith
  have ht1 : damascusTerm n (p 1) < damascusTerm n (q 1) :=
    strictAntiOn_damascusTerm_Ici_two (by omega) hq1_ge (hq1_ge.trans hq1_lt_p1.le) hq1_lt_p1
  have hp0_lt_q0 : p 0 < q 0 := by
    change p 0 < p 0 + ρ - ρtilde
    linarith
  have hq0_lt_half : q 0 < 1 / 2 := by
    change p 0 + ρ - ρtilde < 1 / 2
    linarith
  have ht0_diff : damascusTerm n (p 0) - damascusTerm n (q 0) < 1 / 5 := by
    by_cases hp0_pos : 0 < p 0
    · have ht0 : damascusTerm n (p 0) < damascusTerm n (q 0) :=
        strictMonoOn_damascusTerm_Ioc (by omega) ⟨hp0_pos, by linarith⟩
          ⟨hp0_pos.trans hp0_lt_q0, by linarith⟩ hp0_lt_q0
      linarith
    · push Not at hp0_pos
      have hp0_small : |p 0| < 1 / 100 := abs_lt.mpr ⟨by linarith, by linarith⟩
      obtain ⟨hpn_lo, hpn_hi⟩ := abs_lt.mp (abs_pow_lt_of_abs_lt_one_div_hundred hp0_small hn)
      obtain ⟨hpn1_lo, hpn1_hi⟩ :=
        abs_lt.mp (abs_pow_lt_of_abs_lt_one_div_hundred hp0_small (by omega : 4 ≤ n + 1))
      have htp0 : damascusTerm n (p 0) < -9 / 10 := by
        rw [damascusTerm_def, div_lt_iff₀ (by linarith)]
        linarith
      have htq0 : -11 / 10 ≤ damascusTerm n (q 0) := by
        rcases le_total 0 (q 0) with hq0_nonneg | hq0_nonpos
        · have hqn : 0 ≤ q 0 ^ n := pow_nonneg hq0_nonneg n
          have hqn1 : 0 ≤ q 0 ^ (n + 1) := pow_nonneg hq0_nonneg (n + 1)
          rw [damascusTerm_def, le_div_iff₀ (by positivity)]
          linarith
        · have hq0_small : |q 0| < 1 / 100 := abs_lt.mpr ⟨by linarith, by linarith⟩
          obtain ⟨hqn_lo, _⟩ := abs_lt.mp (abs_pow_lt_of_abs_lt_one_div_hundred hq0_small hn)
          obtain ⟨hqn1_lo, _⟩ :=
            abs_lt.mp (abs_pow_lt_of_abs_lt_one_div_hundred hq0_small (by omega : 4 ≤ n + 1))
          rw [damascusTerm_def, le_div_iff₀ (by linarith)]
          linarith
      linarith
  have hq2_eq : q 2 = p 2 := rfl
  rw [damascusSum_def, Fin.sum_univ_three]
  rw [damascusSum_def, Fin.sum_univ_three, hq2_eq] at hq_sum
  linarith

/-- Non-vacuity witness for the reference ball in Claim 5.3 (`\label{Claim1}`): for every `n ≥ 4`,
taking `ρ = 1/16` yields a radius `ε_f ∈ (0, 1/100)` such that `S_n^3 < -3/4` everywhere on
`B_∞((ρ, ρ⁻¹, 1), ε_f)`. -/
theorem exists_ref_ball_damascusSum_three_lt {n : ℕ} (hn : 4 ≤ n) :
    ∃ ρ εf : ℝ, 0 < ρ ∧ ρ < 1 / 4 ∧ 0 < εf ∧ εf < 1 / 100 ∧
      ∀ p ∈ Metric.closedBall (vec3 ρ ρ⁻¹ 1) εf, damascusSum 3 n p < -3 / 4 := by
  let x₀ : Fin 3 → ℝ := vec3 (1 / 16) (1 / 16 : ℝ)⁻¹ 1
  have hx₀_nonneg : ∀ j : Fin 3, 0 ≤ x₀ j := by
    intro j
    fin_cases j <;> norm_num [x₀]
  have hx₀_lt : damascusSum 3 n x₀ < -3 / 4 := by
    have h1 : damascusTerm n (1 / 16) ≤ (1 / 16 - 1) / ((1 / 16 : ℝ) ^ 2 + 1) :=
      damascusTerm_le_linear_of_le_one (by omega) (by norm_num) (by norm_num)
    have h2 : damascusTerm n (1 / 16 : ℝ)⁻¹ ≤ ((1 / 16 : ℝ)⁻¹)⁻¹ :=
      damascusTerm_le_inv_of_one_le (by norm_num)
    have h3 : damascusTerm n 1 = 0 := damascusTerm_one n
    have hsum : damascusSum 3 n x₀ =
        damascusTerm n (1 / 16) + damascusTerm n (1 / 16 : ℝ)⁻¹ + damascusTerm n 1 := by
      simp [x₀, damascusSum_vec3]
    linarith
  have hcont : ContinuousWithinAt (damascusSum 3 n) {x : Fin 3 → ℝ | ∀ j, 0 ≤ x j} x₀ :=
    continuousOn_damascusSum 3 n x₀ hx₀_nonneg
  obtain ⟨r, hr_pos, hr_ball⟩ :=
    Metric.continuousWithinAt_iff.mp hcont (-3 / 4 - damascusSum 3 n x₀) (by linarith)
  refine ⟨1 / 16, min (1 / 200 : ℝ) (r / 2), by norm_num, by norm_num, by positivity,
    lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
  intro p hp
  rw [Metric.mem_closedBall] at hp
  have hp_nonneg : ∀ j : Fin 3, 0 ≤ p j := by
    intro j
    have hj : dist (p j) (x₀ j) ≤ 1 / 200 :=
      (dist_le_pi_dist p x₀ j).trans (hp.trans (min_le_left _ _))
    rw [Real.dist_eq] at hj
    obtain ⟨hj_lo, _⟩ := abs_le.mp hj
    fin_cases j <;> norm_num [x₀] at hj_lo ⊢ <;> linarith
  have hp_dist : dist p x₀ < r :=
    lt_of_le_of_lt (hp.trans (min_le_right _ _)) (by linarith)
  have hdist_val :
      dist (damascusSum 3 n p) (damascusSum 3 n x₀) < -3 / 4 - damascusSum 3 n x₀ :=
    hr_ball hp_nonneg hp_dist
  rw [Real.dist_eq] at hdist_val
  linarith [(abs_lt.mp hdist_val).2]

end Papers.arxiv_2601_00916
