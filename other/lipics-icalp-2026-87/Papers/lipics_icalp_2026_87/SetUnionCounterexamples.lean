module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klim Efremenko, Gillat Kol, Raghuvansh R.
   Saxena, and Zhijun Zhang, "White-Box Adversarial Streaming Lower Bounds Beyond Two-Party
   Communication", lipics-icalp-2026-87, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2026.87.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2026_87.HypergeometricTail
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 4.2 Counterexamples for `lipics-icalp-2026-87`

Compiling counterexamples refuting the unproven binomial inequality and the `p > 1`
uniform-resampling hybrid tail estimate `2 / 2 ^ (t * (1 - w))` in Section 4.2 of
`lipics-icalp-2026-87`.

## Main results

* `Papers.lipics_icalp_2026_87.kSubsets_sdiff_lt_ge_markov`: Markov lower bound on the
  small-remainder tail when `S` is uniform over `kSubsets n t`.
* `Papers.lipics_icalp_2026_87.section42_binom_ineq_counterexample`: refutation of the binomial
  inequality in Section 4.2 (`n = 12, k = 3, t = 2, w = 3/4`).
* `Papers.lipics_icalp_2026_87.section42_hybrid_tail_counterexample`: refutation of the
  `2 / 2^(t * (1 - w))` and `o(1/k)` uniform-resampling tail claim when `w = 1 - k^{-(p-1)}/2` and
  `n = 2 * k * t`.
-/

public section

namespace Papers.lipics_icalp_2026_87

open Finset

private lemma sum_card_sdiff_kSubsets {n t : ℕ} (ht1 : 1 ≤ t) (X' : Finset (Fin n)) :
    ∑ S ∈ kSubsets n t, (S \ X').card = (n - X'.card) * (n - 1).choose (t - 1) := by
  have h1 : ∀ S : Finset (Fin n), (S \ X').card =
      ∑ a ∈ Finset.univ \ X', (if a ∈ S then 1 else 0) := by
    intro S
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1
    ext a
    simp [and_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have hconst : ∀ a ∈ Finset.univ \ X',
      (∑ S ∈ kSubsets n t, if a ∈ S then 1 else 0) = (n - 1).choose (t - 1) := by
    intro a _
    rw [Finset.sum_boole, Nat.cast_id]
    have hcard_er : ((Finset.univ : Finset (Fin n)).erase a).card = n - 1 := by
      rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
    rw [← hcard_er, ← card_powersetCard]
    refine Finset.card_bij (fun S _ => S.erase a)
      (fun S hS => ?_) (fun S₁ hS₁ S₂ hS₂ h => ?_) (fun T hT => ?_)
    · rcases mem_filter.mp hS with ⟨hSk, haS⟩
      rw [mem_kSubsets] at hSk
      rw [mem_powersetCard]
      refine ⟨fun x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ _⟩, ?_⟩
      rw [card_erase_of_mem haS, hSk]
    · rcases mem_filter.mp hS₁ with ⟨_, ha₁⟩
      rcases mem_filter.mp hS₂ with ⟨_, ha₂⟩
      have := congrArg (insert a) h
      rwa [insert_erase ha₁, insert_erase ha₂] at this
    · rw [mem_powersetCard] at hT
      have haT : a ∉ T := fun hmem => (mem_erase.mp (hT.1 hmem)).1 rfl
      refine ⟨insert a T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
        mem_insert_self a T⟩, erase_insert haT⟩
      rw [card_insert_of_notMem haT, hT.2]
      omega
  rw [sum_congr rfl hconst, sum_const, smul_eq_mul, card_sdiff, inter_univ, card_univ,
    Fintype.card_fin]

/-- Markov lower bound on the small-remainder tail when `S` is uniform over `kSubsets n t`. -/
theorem kSubsets_sdiff_lt_ge_markov {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (X' : Finset (Fin n)) {T : ℝ} (hT : 0 < T) :
    1 - ((t : ℝ) * ((n - X'.card : ℕ) : ℝ) / ((n : ℝ) * T)) ≤
      (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ) /
        (n.choose t : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le ht1 htn)
  have hchoose_pos : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos htn
  have hsum_eq : ∑ S ∈ kSubsets n t, ((S \ X').card : ℝ) =
      ((t : ℝ) * ((n - X'.card : ℕ) : ℝ) / (n : ℝ)) * (n.choose t : ℝ) := by
    have hid : ∑ S ∈ kSubsets n t, ((S \ X').card : ℝ) =
        (((n - X'.card) * (n - 1).choose (t - 1) : ℕ) : ℝ) := by
      exact_mod_cast sum_card_sdiff_kSubsets ht1 X'
    rw [hid, Nat.cast_mul]
    have hbinom : (t : ℝ) * (n.choose t : ℝ) = (n : ℝ) * ((n - 1).choose (t - 1) : ℝ) := by
      have : t * n.choose t = n * (n - 1).choose (t - 1) := by
        obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
        change (t' + 1) * (n' + 1).choose (t' + 1) = (n' + 1) * n'.choose t'
        linarith [Nat.add_one_mul_choose_eq n' t']
      exact_mod_cast this
    field_simp
    nlinarith
  have hlower : T * (((kSubsets n t).filter fun S => T ≤ ((S \ X').card : ℝ)).card : ℝ) ≤
      ∑ S ∈ kSubsets n t, ((S \ X').card : ℝ) := by
    calc T * (((kSubsets n t).filter fun S => T ≤ ((S \ X').card : ℝ)).card : ℝ)
        = ∑ _S ∈ (kSubsets n t).filter (fun S => T ≤ ((S \ X').card : ℝ)), T := by
          rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (kSubsets n t).filter (fun S => T ≤ ((S \ X').card : ℝ)), ((S \ X').card : ℝ) :=
          sum_le_sum fun S hS => (mem_filter.mp hS).2
      _ ≤ ∑ S ∈ kSubsets n t, ((S \ X').card : ℝ) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have hpart : ((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card +
      ((kSubsets n t).filter fun S => T ≤ ((S \ X').card : ℝ)).card = n.choose t := by
    rw [← card_kSubsets n t]
    have heq := Finset.card_filter_add_card_filter_not (s := kSubsets n t)
      (p := fun S => ((S \ X').card : ℝ) < T)
    have hcomp : ((kSubsets n t).filter fun a => ¬ ((a \ X').card : ℝ) < T) =
        ((kSubsets n t).filter fun S => T ≤ ((S \ X').card : ℝ)) := by
      ext S
      simp [not_lt]
    rwa [hcomp] at heq
  have hpart_r :
      (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ) +
      (((kSubsets n t).filter fun S => T ≤ ((S \ X').card : ℝ)).card : ℝ) = (n.choose t : ℝ) := by
    exact_mod_cast hpart
  have hineq : T * ((n.choose t : ℝ) -
      (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ)) ≤
      ((t : ℝ) * ((n - X'.card : ℕ) : ℝ) / (n : ℝ)) * (n.choose t : ℝ) := by
    have hcomp : ((n.choose t : ℝ) -
        (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ)) =
        (((kSubsets n t).filter fun S => T ≤ ((S \ X').card : ℝ)).card : ℝ) := by
      linarith
    rw [hcomp, ← hsum_eq]
    exact hlower
  have hdiv1 : T * (1 - (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ) /
      (n.choose t : ℝ)) ≤ (t : ℝ) * ((n - X'.card : ℕ) : ℝ) / (n : ℝ) := by
    calc T * (1 - (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ) /
            (n.choose t : ℝ))
        = (T * ((n.choose t : ℝ) -
            (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ))) /
            (n.choose t : ℝ) := by field_simp
      _ ≤ (((t : ℝ) * ((n - X'.card : ℕ) : ℝ) / (n : ℝ)) * (n.choose t : ℝ)) /
            (n.choose t : ℝ) := by gcongr
      _ = (t : ℝ) * ((n - X'.card : ℕ) : ℝ) / (n : ℝ) := by field_simp
  have hdiv : 1 - (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < T).card : ℝ) /
      (n.choose t : ℝ) ≤ (t : ℝ) * ((n - X'.card : ℕ) : ℝ) / ((n : ℝ) * T) := by
    rw [le_div_iff₀ (mul_pos hn_pos hT)]
    rw [le_div_iff₀ hn_pos] at hdiv1
    linarith
  linarith

/-- Refutation of the algebraic binomial step in Section 4.2 of `lipics-icalp-2026-87` (line 90):
for `n = 12, k = 3, t = 2, w = 3/4` (which satisfies `2 * k * t ≤ n`), dropping the factor
`t.choose u` makes the LHS strictly exceed the RHS (`9 / 11 > 5 / 11`). -/
theorem section42_binom_ineq_counterexample :
    let n : ℕ := 12
    let k : ℕ := 3
    let t : ℕ := 2
    let w : ℝ := 3 / 4
    2 * k * t ≤ n ∧
      ((∑ u ∈ Finset.range (Nat.ceil ((t : ℝ) * w)),
          ((n.choose u : ℝ) * (((k - 1) * t).choose (t - u) : ℝ))) / (n.choose t : ℝ) >
        ∑ u ∈ Finset.range (Nat.ceil ((t : ℝ) * w)),
          (((k - 1) * t).choose (t - u) : ℝ) / ((n - u).choose (t - u) : ℝ)) := by
  refine ⟨by norm_num, ?_⟩
  have hceil : Nat.ceil (((2 : ℕ) : ℝ) * (3 / 4 : ℝ)) = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    norm_num
  simp only [hceil, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]

/-- Refutation of Section 4.2's uniform-resampling tail bound `2 / 2 ^ (t * (1 - w))` (even for
zero-communication protocols `C = 0`) when `w = 1 - k^{-(p-1)}/2` and `n = 2 * k * t` (as in
Lemma 10 with `p = 2, k = 10, t = 60, w = 19/20, |X'| = (k - 1) * t = 540`): the true tail
probability is at least `8 / 19 > 1 / 4 = 2 / 2 ^ (t * (1 - w))` (and also exceeds `1 / k`). -/
theorem section42_hybrid_tail_counterexample :
    let k : ℕ := 10
    let t : ℕ := 60
    let n : ℕ := 2 * k * t
    let w : ℝ := 1 - (k : ℝ) ^ (-((2 : ℝ) - 1)) / 2
    ∃ X' : Finset (Fin n), X'.card = (k - 1) * t ∧ 2 * k * t ≤ n ∧
      (2 : ℝ) / (2 : ℝ) ^ ((t : ℝ) * (1 - w)) <
        (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < (t : ℝ) * w).card : ℝ) /
          (n.choose t : ℝ) ∧
      (1 : ℝ) / (k : ℝ) <
        (((kSubsets n t).filter fun S => ((S \ X').card : ℝ) < (t : ℝ) * w).card : ℝ) /
          (n.choose t : ℝ) := by
  obtain ⟨X', _, hX'card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin 1200)))
    (by simp : 540 ≤ (Finset.univ : Finset (Fin 1200)).card)
  refine ⟨X', hX'card, le_rfl, ?_, ?_⟩
  · have hw : (1 : ℝ) - ((10 : ℕ) : ℝ) ^ (-((2 : ℝ) - 1)) / 2 = 19 / 20 := by
      norm_num [Real.rpow_neg_one]
    have hmark := kSubsets_sdiff_lt_ge_markov (n := 1200) (t := 60) (by norm_num) (by norm_num)
      X' (T := (60 : ℝ) * (19 / 20)) (by norm_num)
    rw [hX'card] at hmark
    have hcalc :
        (1 : ℝ) - ((60 : ℝ) * (((1200 - 540 : ℕ) : ℝ)) / ((1200 : ℝ) * ((60 : ℝ) * (19 / 20)))) =
        8 / 19 := by norm_num
    have hexp : (2 : ℝ) / (2 : ℝ) ^ ((60 : ℝ) * (1 - 19 / 20 : ℝ)) = 1 / 4 := by
      norm_num
    rw [hw]
    linarith
  · have hw : (1 : ℝ) - ((10 : ℕ) : ℝ) ^ (-((2 : ℝ) - 1)) / 2 = 19 / 20 := by
      norm_num [Real.rpow_neg_one]
    have hmark := kSubsets_sdiff_lt_ge_markov (n := 1200) (t := 60) (by norm_num) (by norm_num)
      X' (T := (60 : ℝ) * (19 / 20)) (by norm_num)
    rw [hX'card] at hmark
    have hcalc :
        (1 : ℝ) - ((60 : ℝ) * (((1200 - 540 : ℕ) : ℝ)) / ((1200 : ℝ) * ((60 : ℝ) * (19 / 20)))) =
        8 / 19 := by norm_num
    rw [hw]
    linarith

end Papers.lipics_icalp_2026_87
