module

/- Source paper attribution (adapted work):
   Adapted from: Zichao Dong, Minghui Ouyang, and Lan Wei, "Sharp bounds on k-wise
   generalizations of oddtowns and eventowns", arXiv:2606.11139 (2026-06-09),
   https://arxiv.org/abs/2606.11139. Copyright (c) 2026 Zichao Dong, Minghui Ouyang,
   and Lan Wei, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2606_11139.CanonicalVectors
public import Papers.arxiv_2606_11139.ClassicalTowns

/-!
# Errata and Sharpness Counterexamples for `arXiv:2606.11139`

This module formalizes compiling counterexamples on genuine carriers
(`Papers.arxiv_2606_11139.IsAlphaTown`, `Papers.arxiv_2606_11139.townMax`, and
`Papers.arxiv_2606_11139.canonicalLevel`) documenting a statement discrepancy in
Theorem 3 (`\label{thm:main}`, lines 234–244 and line 276) of Dong, Ouyang, and Wei,
*Sharp bounds on $k$-wise generalizations of oddtowns and eventowns*
(`odd_even_town.tex`).

Specifically, `\label{thm:main}` quantifies over every positive integer $k \in \mathbb{N}_+$
and every $\alpha \in \mathbb{F}_2^k$, and states that in the level-$0$ cases
($\mathrm{lv}(\alpha) = 0$) the extremal size satisfies $f_\alpha(n) = 2^{\lfloor n/2 \rfloor}$
for $\alpha = (0, \dots, 0)$ and $f_\alpha(n) = 2^{\lfloor (n-1)/2 \rfloor}$ for
$\alpha = (1, \dots, 1)$ as $n \to \infty$. When $k = 1$, however, no pairwise intersection
condition is imposed: both $\alpha = (0)$ and $\alpha = (1)$ satisfy
`canonicalLevel α = 0`, yet `townMax α n = 2 ^ (n - 1)`
for every `1 ≤ n` (`Papers.arxiv_2606_11139.townMax_fin_one_zero` and
`Papers.arxiv_2606_11139.townMax_fin_one_one`), witnessed directly by
`Papers.arxiv_2606_11139.evenSubsetsFin n` and `Papers.arxiv_2606_11139.oddSubsetsFin n`. Thus
both level-$0$ formulas strictly fail for all `n ≥ 3` and are not asymptotically equivalent to
`2 ^ (n / 2)` or `2 ^ ((n - 1) / 2)` (their ratios tend to `Filter.atTop`). Requiring `2 ≤ k` is
both necessary and sufficient for the level-$0$ asymptotic claim
(`Papers.arxiv_2606_11139.thm_main_level_zero_repaired` and
`Papers.arxiv_2606_11139.thm_main_level_zero_iff_two_le`).

## Main declarations

- `Papers.arxiv_2606_11139.exists_isAlphaTown_fin_one_counterexample_families`
- `Papers.arxiv_2606_11139.thm_main_k_one_zero_concrete_counterexample`
- `Papers.arxiv_2606_11139.thm_main_k_one_zero_forall_ge_three`
- `Papers.arxiv_2606_11139.tendsto_townMax_fin_one_zero_div_atTop`
- `Papers.arxiv_2606_11139.thm_main_k_one_zero_not_isEquivalent`
- `Papers.arxiv_2606_11139.thm_main_k_one_one_concrete_counterexample`
- `Papers.arxiv_2606_11139.thm_main_k_one_one_forall_ge_three`
- `Papers.arxiv_2606_11139.tendsto_townMax_fin_one_one_div_atTop`
- `Papers.arxiv_2606_11139.thm_main_k_one_one_not_isEquivalent`
- `Papers.arxiv_2606_11139.not_thm_main_without_two_le_k`
- `Papers.arxiv_2606_11139.thm_main_level_zero_repaired`
- `Papers.arxiv_2606_11139.thm_main_level_zero_iff_two_le`

## Source correspondence

From `odd_even_town.tex` (`arXiv:2606.11139`, 2026-06-09):

- Level-$0$ clauses of Theorem 3 (`\label{thm:main}`, lines 234–244; level-$0$ discussion,
  line 276): refuted for $k = 1$ by
  `Papers.arxiv_2606_11139.exists_isAlphaTown_fin_one_counterexample_families`,
  `Papers.arxiv_2606_11139.thm_main_k_one_zero_concrete_counterexample`,
  `Papers.arxiv_2606_11139.thm_main_k_one_zero_forall_ge_three`,
  `Papers.arxiv_2606_11139.thm_main_k_one_zero_not_isEquivalent`,
  `Papers.arxiv_2606_11139.thm_main_k_one_one_concrete_counterexample`,
  `Papers.arxiv_2606_11139.thm_main_k_one_one_forall_ge_three`,
  `Papers.arxiv_2606_11139.thm_main_k_one_one_not_isEquivalent`, and
  `Papers.arxiv_2606_11139.not_thm_main_without_two_le_k`;
  repaired for `2 ≤ k` in `Papers.arxiv_2606_11139.thm_main_level_zero_repaired` and
  `Papers.arxiv_2606_11139.thm_main_level_zero_iff_two_le`.
-/

@[expose] public section

namespace Papers.arxiv_2606_11139

/-! ### Private Helpers -/

private lemma cast_two_pow_div_eq {a b : ℕ} (hab : b ≤ a) :
    ((2 ^ a : ℕ) : ℝ) / ((2 ^ b : ℕ) : ℝ) = ((2 ^ (a - b) : ℕ) : ℝ) := by
  have hpow : 2 ^ a = 2 ^ (a - b) * 2 ^ b := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  have hne : ((2 ^ b : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero b (by omega))
  rw [hpow, Nat.cast_mul, mul_div_cancel_right₀ _ hne]

private lemma tendsto_two_pow_sub_div_two_atTop (c : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ ((2 ^ ((n - c) / 2) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_ge B
  refine Filter.eventually_atTop.mpr ⟨2 * N + c, fun n hn ↦ ?_⟩
  have hle : N ≤ 2 ^ ((n - c) / 2) :=
    (show N ≤ (n - c) / 2 by omega).trans Nat.lt_two_pow_self.le
  exact hN.trans (Nat.cast_le.mpr hle)

private lemma not_isEquivalent_of_tendsto_div_atTop {u v : ℕ → ℝ}
    (hv : ∀ n, v n ≠ 0)
    (htend : Filter.Tendsto (fun n ↦ u n / v n) Filter.atTop Filter.atTop) :
    ¬ Asymptotics.IsEquivalent Filter.atTop u v := by
  intro hequiv
  have h1 : Filter.Tendsto (u / v) Filter.atTop (nhds 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one (Filter.Eventually.of_forall hv)).mp hequiv
  have hge : ∀ᶠ n in Filter.atTop, (2 : ℝ) ≤ u n / v n :=
    Filter.tendsto_atTop.mp htend 2
  have hdist : ∀ᶠ n in Filter.atTop, dist (u n / v n) 1 < 1 :=
    Metric.tendsto_nhds.mp h1 1 zero_lt_one
  obtain ⟨n, hn2, hnd⟩ := (hge.and hdist).exists
  rw [Real.dist_eq] at hnd
  have hlt : u n / v n - 1 < 1 := (le_abs_self _).trans_lt hnd
  have hlt2 : u n / v n < 2 := by
    simpa [one_add_one_eq_two] using sub_lt_iff_lt_add.mp hlt
  exact not_le_of_gt hlt2 hn2

/-! ### 1. Genuine `IsAlphaTown` Witness Families for `k = 1` -/

section WitnessFamilies

/-- Explicit `IsAlphaTown` witness families on `Fin n` for `3 ≤ n`: `evenSubsetsFin n` is a
`(0 : Fin 1 → ZMod 2)`-town and `oddSubsetsFin n` is a `(fun _ : Fin 1 ↦ 1)`-town, with
cardinalities strictly exceeding `2 ^ (n / 2)` and `2 ^ ((n - 1) / 2)`, respectively. -/
theorem exists_isAlphaTown_fin_one_counterexample_families {n : ℕ} (hn : 3 ≤ n) :
    (IsAlphaTown (0 : Fin 1 → ZMod 2) (evenSubsetsFin n) ∧
      2 ^ (n / 2) < (evenSubsetsFin n).card) ∧
    (IsAlphaTown (fun _ : Fin 1 ↦ 1) (oddSubsetsFin n) ∧
      2 ^ ((n - 1) / 2) < (oddSubsetsFin n).card) := by
  refine ⟨⟨isAlphaTown_zero_evenSubsetsFin n, ?_⟩, ⟨isAlphaTown_one_oddSubsetsFin n, ?_⟩⟩
  · rw [card_evenSubsetsFin (by omega)]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  · rw [card_oddSubsetsFin (by omega)]
    exact Nat.pow_lt_pow_right (by omega) (by omega)

end WitnessFamilies

/-! ### 2. `k = 1, α = (0)` Counterexamples -/

section KOneZero

/-- Concrete counterexample for `k = 1`, `α = (0 : Fin 1 → ZMod 2)`: `canonicalLevel α = 0`
and `α = 0`, yet `townMax α 3 = 4 ≠ 2 ^ (3 / 2)` and `townMax α 4 = 8 ≠ 2 ^ (4 / 2)`. -/
theorem thm_main_k_one_zero_concrete_counterexample :
    let α : Fin 1 → ZMod 2 := 0
    canonicalLevel α = 0 ∧ α = 0 ∧
      townMax α 3 = 4 ∧ townMax α 3 ≠ 2 ^ (3 / 2) ∧
      townMax α 4 = 8 ∧ townMax α 4 ≠ 2 ^ (4 / 2) := by
  refine ⟨canonicalLevel_zero 1, rfl, ?_, ?_, ?_, ?_⟩
  · simpa using townMax_fin_one_zero (n := 3) (by omega)
  · rw [townMax_fin_one_zero (n := 3) (by omega)]; decide
  · simpa using townMax_fin_one_zero (n := 4) (by omega)
  · rw [townMax_fin_one_zero (n := 4) (by omega)]; decide

/-- For every `n ≥ 3`, `2 ^ (n / 2) < townMax (0 : Fin 1 → ZMod 2) n`. -/
theorem thm_main_k_one_zero_forall_ge_three {n : ℕ} (hn : 3 ≤ n) :
    2 ^ (n / 2) < townMax (0 : Fin 1 → ZMod 2) n := by
  rw [townMax_fin_one_zero (by omega)]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- The ratio `(townMax (0 : Fin 1 → ZMod 2) n : ℝ) / ((2 ^ (n / 2) : ℕ) : ℝ)` diverges to
`Filter.atTop` as `n → ∞`. -/
theorem tendsto_townMax_fin_one_zero_div_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦ (townMax (0 : Fin 1 → ZMod 2) n : ℝ) / ((2 ^ (n / 2) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  refine (tendsto_two_pow_sub_div_two_atTop 1).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [townMax_fin_one_zero hn, cast_two_pow_div_eq (by omega)]
  congr 2
  omega

/-- For `k = 1` and `α = (0 : Fin 1 → ZMod 2)`, `townMax α n` is not asymptotically equivalent
to `2 ^ (n / 2)` as `n → ∞`. -/
theorem thm_main_k_one_zero_not_isEquivalent :
    ¬ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (townMax (0 : Fin 1 → ZMod 2) n : ℝ))
      (fun n : ℕ ↦ ((2 ^ (n / 2) : ℕ) : ℝ)) :=
  not_isEquivalent_of_tendsto_div_atTop
    (fun n ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega)))
    tendsto_townMax_fin_one_zero_div_atTop

end KOneZero

/-! ### 3. `k = 1, α = (1)` Counterexamples -/

section KOneOne

/-- Concrete counterexample for `k = 1`, `α = (fun _ : Fin 1 ↦ (1 : ZMod 2))`:
`canonicalLevel α = 0` and `α = fun _ ↦ 1`, yet `townMax α 3 = 4 ≠ 2 ^ ((3 - 1) / 2)`. -/
theorem thm_main_k_one_one_concrete_counterexample :
    let α : Fin 1 → ZMod 2 := fun _ ↦ 1
    canonicalLevel α = 0 ∧ α = (fun _ ↦ 1) ∧
      townMax α 3 = 4 ∧ townMax α 3 ≠ 2 ^ ((3 - 1) / 2) := by
  refine ⟨(canonicalLevel_eq_zero_iff _).mpr (Or.inr rfl), rfl, ?_, ?_⟩
  · simpa using townMax_fin_one_one (n := 3) (by omega)
  · rw [townMax_fin_one_one (n := 3) (by omega)]; decide

/-- For every `n ≥ 3`, `2 ^ ((n - 1) / 2) < townMax (fun _ : Fin 1 ↦ (1 : ZMod 2)) n`. -/
theorem thm_main_k_one_one_forall_ge_three {n : ℕ} (hn : 3 ≤ n) :
    2 ^ ((n - 1) / 2) < townMax (fun _ : Fin 1 ↦ (1 : ZMod 2)) n := by
  rw [townMax_fin_one_one (by omega)]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

/-- The ratio
`(townMax (fun _ : Fin 1 ↦ (1 : ZMod 2)) n : ℝ) / ((2 ^ ((n - 1) / 2) : ℕ) : ℝ)` diverges to
`Filter.atTop` as `n → ∞`. -/
theorem tendsto_townMax_fin_one_one_div_atTop :
    Filter.Tendsto
      (fun n : ℕ ↦
        (townMax (fun _ : Fin 1 ↦ (1 : ZMod 2)) n : ℝ) / ((2 ^ ((n - 1) / 2) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  refine (tendsto_two_pow_sub_div_two_atTop 0).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [townMax_fin_one_one hn, cast_two_pow_div_eq (by omega)]
  congr 2
  omega

/-- For `k = 1` and `α = (fun _ : Fin 1 ↦ (1 : ZMod 2))`, `townMax α n` is not asymptotically
equivalent to `2 ^ ((n - 1) / 2)` as `n → ∞`. -/
theorem thm_main_k_one_one_not_isEquivalent :
    ¬ Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (townMax (fun _ : Fin 1 ↦ (1 : ZMod 2)) n : ℝ))
      (fun n : ℕ ↦ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ)) :=
  not_isEquivalent_of_tendsto_div_atTop
    (fun n ↦ Nat.cast_ne_zero.mpr (pow_ne_zero _ (by omega)))
    tendsto_townMax_fin_one_one_div_atTop

end KOneOne

/-! ### 4. Combined Refutation and Sharp `2 ≤ k` Repair -/

section Summary

/-- Refutation of the `k ≥ 1`-unrestricted level-`0` asymptotic claim of `\label{thm:main}`:
for `k = 1`, both level-`0` vectors violate the stated asymptotic equivalences. -/
theorem not_thm_main_without_two_le_k :
    ¬ ∀ (k : ℕ), 1 ≤ k → ∀ (α : Fin k → ZMod 2), canonicalLevel α = 0 →
      (α = 0 → Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ (n / 2) : ℕ) : ℝ))) ∧
      (α = (fun _ ↦ 1) → Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ))) := by
  intro h
  exact thm_main_k_one_zero_not_isEquivalent ((h 1 le_rfl 0 (canonicalLevel_zero 1)).1 rfl)

/-- Repaired level-`0` statement under `2 ≤ k`: every `α : Fin k → ZMod 2` with
`canonicalLevel α = 0` equals either `0` (with exact and asymptotic extremal size `2 ^ (n / 2)`)
or `fun _ ↦ 1` (with exact extremal size `2 ^ ((n - 1) / 2)` for `1 ≤ n` and asymptotic
equivalence as `n → ∞`). -/
theorem thm_main_level_zero_repaired {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ZMod 2)
    (hlev : canonicalLevel α = 0) :
    (α = 0 ∧ (∀ n : ℕ, townMax α n = 2 ^ (n / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ (n / 2) : ℕ) : ℝ))) ∨
    (α = (fun _ ↦ 1) ∧ (∀ n : ℕ, 1 ≤ n → townMax α n = 2 ^ ((n - 1) / 2)) ∧
      Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ))) := by
  rcases (canonicalLevel_eq_zero_iff α).mp hlev with rfl | rfl
  · refine Or.inl ⟨rfl, fun n ↦ townMax_zero_eq_two_pow_half hk n, ?_⟩
    refine Filter.EventuallyEq.isEquivalent (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only
    rw [townMax_zero_eq_two_pow_half hk n]
  · refine Or.inr ⟨rfl, fun n hn ↦ townMax_one_eq_two_pow_pred_half hk hn, ?_⟩
    refine Filter.EventuallyEq.isEquivalent ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [townMax_one_eq_two_pow_pred_half hk hn]

/-- For `1 ≤ k`, the level-`0` asymptotic clauses of `\label{thm:main}` hold for every
`α : Fin k → ZMod 2` with `canonicalLevel α = 0` if and only if `2 ≤ k`. -/
theorem thm_main_level_zero_iff_two_le {k : ℕ} (hk : 1 ≤ k) :
    (∀ (α : Fin k → ZMod 2), canonicalLevel α = 0 →
      (α = 0 → Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ (n / 2) : ℕ) : ℝ))) ∧
      (α = (fun _ ↦ 1) → Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ ↦ (townMax α n : ℝ))
        (fun n : ℕ ↦ ((2 ^ ((n - 1) / 2) : ℕ) : ℝ)))) ↔ 2 ≤ k := by
  refine ⟨fun h ↦ ?_, fun hk2 α hlev ↦ ?_⟩
  · by_contra hlt
    have hk1 : k = 1 := by omega
    subst hk1
    exact thm_main_k_one_zero_not_isEquivalent ((h 0 (canonicalLevel_zero 1)).1 rfl)
  · rcases thm_main_level_zero_repaired hk2 α hlev with ⟨rfl, _, heq⟩ | ⟨rfl, _, heq⟩
    · refine ⟨fun _ ↦ heq, fun h1 ↦ ?_⟩
      exact False.elim (zero_ne_one (α := ZMod 2) (by simpa using congrFun h1 ⟨0, by omega⟩))
    · refine ⟨fun h0 ↦ ?_, fun _ ↦ heq⟩
      exact False.elim (one_ne_zero (α := ZMod 2) (by simpa using congrFun h0 ⟨0, by omega⟩))

end Summary

end Papers.arxiv_2606_11139
