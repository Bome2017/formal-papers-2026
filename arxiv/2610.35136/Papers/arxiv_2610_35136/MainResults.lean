module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sharp Bounds for
   Graph-Codes Avoiding Complete Bipartite Differences", arXiv:2610.35136 (v1),
   https://arxiv.org/abs/2610.35136. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2610_35136.Defs
public import Papers.arxiv_2610_35136.LinearConstruction
public import Papers.arxiv_2610_35136.UpperBound

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Classification and Optimal Linear Codimension for Complete Bipartite Graph-Codes

This module proves the main results of `arXiv:2610.35136v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
* Theorem 1.1: complete asymptotic and exact classification of `d^{lin}_{K_{s,t}}(n)` and
  `d_{K_{s,t}}(n)` for all positive integers `s, t`.
* Corollary 1.2: exact optimal binary linear codimension `r_{s,t}(n) = 1` when `s, t` are both
  odd, and `r_{s,t}(n) ≤ h * ⌈log₂ n⌉` (`n ≥ s + t`) with `r_{s,t}(n) - h * log₂ n = O(1)`
  otherwise.
* Joint intended-domain non-vacuity and concrete code witnesses across odd–odd, mixed-parity, and
  even–even regimes (`K_{3,3}`, `K_{3,4}`, `K_{2,4}`).

## Source correspondence

`paper.tex` (`arXiv:2610.35136v1`, Section 1.1):
* Theorem 1.1 (`paper.tex:117-146`)
* Corollary 1.2 (`paper.tex:159-170`)
-/

public section

namespace Papers.arxiv_2610_35136

open scoped symmDiff Filter

/-! ### 1. Exact Largest-Even Exponent and `⌈log₂ n⌉` Correspondence -/

/-- The largest even part size divided by `2` when at least one of `s, t` is even (`0` when both
are odd). -/
def halfMaxEvenPart (s t : ℕ) : ℕ :=
  if Even s ∧ Even t then max s t / 2
  else if Even s then s / 2
  else if Even t then t / 2
  else 0

theorem halfMaxEvenPart_def (s t : ℕ) :
    halfMaxEvenPart s t =
      if Even s ∧ Even t then max s t / 2
      else if Even s then s / 2
      else if Even t then t / 2
      else 0 := by
  dsimp [halfMaxEvenPart]

theorem halfMaxEvenPart_comm (s t : ℕ) :
    halfMaxEvenPart s t = halfMaxEvenPart t s := by
  by_cases hs : Even s <;> by_cases ht : Even t
  · simp [halfMaxEvenPart_def, hs, ht, max_comm]
  · simp [halfMaxEvenPart_def, hs, ht]
  · simp [halfMaxEvenPart_def, hs, ht]
  · simp [halfMaxEvenPart_def, hs, ht]

theorem two_mul_halfMaxEvenPart_eq {s t : ℕ} (heven : Even s ∨ Even t) :
    2 * halfMaxEvenPart s t =
      if Even s ∧ Even t then max s t else if Even s then s else t := by
  by_cases hs : Even s <;> by_cases ht : Even t
  · simp only [halfMaxEvenPart_def, hs, ht, and_self, ↓reduceIte]
    rcases le_total s t with hst | hts
    · rw [max_eq_right hst]
      obtain ⟨k, hk⟩ := ht
      omega
    · rw [max_eq_left hts]
      obtain ⟨k, hk⟩ := hs
      omega
  · simp only [halfMaxEvenPart_def, hs, ht, and_false, ↓reduceIte]
    obtain ⟨k, hk⟩ := hs
    omega
  · simp only [halfMaxEvenPart_def, hs, ht, false_and, ↓reduceIte]
    obtain ⟨k, hk⟩ := ht
    omega
  · exact absurd heven (not_or.mpr ⟨hs, ht⟩)

theorem halfMaxEvenPart_pos {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (heven : Even s ∨ Even t) :
    1 ≤ halfMaxEvenPart s t := by
  have h2 := two_mul_halfMaxEvenPart_eq heven
  by_cases hs_ev : Even s <;> by_cases ht_ev : Even t
  · simp only [hs_ev, ht_ev, and_self, ↓reduceIte] at h2
    omega
  · simp only [hs_ev, ht_ev, and_false, ↓reduceIte] at h2
    omega
  · simp only [hs_ev, ht_ev, false_and, ↓reduceIte] at h2
    omega
  · exact absurd heven (not_or.mpr ⟨hs_ev, ht_ev⟩)

@[simp]
theorem halfMaxEvenPart_odd_odd {s t : ℕ} (hs : Odd s) (ht : Odd t) :
    halfMaxEvenPart s t = 0 := by
  have hns : ¬ Even s := Nat.not_even_iff_odd.mpr hs
  have hnt : ¬ Even t := Nat.not_even_iff_odd.mpr ht
  simp [halfMaxEvenPart_def, hns, hnt]

@[simp]
theorem halfMaxEvenPart_even_odd {s t : ℕ} (hs : Even s) (ht : Odd t) :
    halfMaxEvenPart s t = s / 2 := by
  have hnt : ¬ Even t := Nat.not_even_iff_odd.mpr ht
  simp [halfMaxEvenPart_def, hs, hnt]

@[simp]
theorem halfMaxEvenPart_odd_even {s t : ℕ} (hs : Odd s) (ht : Even t) :
    halfMaxEvenPart s t = t / 2 := by
  have hns : ¬ Even s := Nat.not_even_iff_odd.mpr hs
  simp [halfMaxEvenPart_def, hns, ht]

@[simp]
theorem halfMaxEvenPart_even_even {s t : ℕ} (hs : Even s) (ht : Even t) :
    halfMaxEvenPart s t = max s t / 2 := by
  simp [halfMaxEvenPart_def, hs, ht]

theorem nat_clog_two_eq_natCeil_logb (n : ℕ) (hn : 1 ≤ n) :
    Nat.clog 2 n = ⌈Real.logb 2 (n : ℝ)⌉₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  apply le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    have hceil : Real.logb 2 (n : ℝ) ≤ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hrpow : (n : ℝ) ≤ (2 : ℝ) ^ (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn_pos).mp hceil
    rw [Real.rpow_natCast] at hrpow
    exact_mod_cast hrpow
  · refine Nat.ceil_le.mpr ?_
    rw [Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hn_pos, Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) n

/-! ### 2. Main Classification Theorem (Theorem 1.1) -/

/-- Even-part asymptotic upper bound for general `s, t` when at least one of `s, t` is even. -/
theorem graphCodeDensity_isBigO_of_even {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (heven : Even s ∨ Even t) :
    (fun n : ℕ ↦ graphCodeDensity s t n) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(halfMaxEvenPart s t : ℝ))) := by
  set h : ℕ := halfMaxEvenPart s t
  have hh1 : 1 ≤ h := halfMaxEvenPart_pos hs ht heven
  have h2 := two_mul_halfMaxEvenPart_eq heven
  by_cases hs_ev : Even s <;> by_cases ht_ev : Even t
  · simp only [hs_ev, ht_ev, and_self, ↓reduceIte] at h2
    rcases le_total s t with hst | hts
    · rw [max_eq_right hst] at h2
      rw [← h2]
      exact graphCodeDensity_even_isBigO hs hh1
    · rw [max_eq_left hts] at h2
      rw [← h2]
      simpa only [graphCodeDensity_comm] using graphCodeDensity_even_isBigO ht hh1
  · simp only [hs_ev, ht_ev, and_false, ↓reduceIte] at h2
    rw [← h2]
    simpa only [graphCodeDensity_comm] using graphCodeDensity_even_isBigO ht hh1
  · simp only [hs_ev, ht_ev, false_and, ↓reduceIte] at h2
    rw [← h2]
    exact graphCodeDensity_even_isBigO hs hh1
  · exact absurd heven (not_or.mpr ⟨hs_ev, ht_ev⟩)

/-- **Complete bipartite graph-code classification (Theorem 1.1, explicit bounds and `IsTheta`)**:
Fix positive integers `s, t`.
* If both `s` and `t` are odd, then `d^{lin}_{K_{s,t}}(n) = d_{K_{s,t}}(n) = 1 / 2` for every
  `n ≥ s + t`.
* If at least one of `s, t` is even and `2h` is the largest even integer among `s, t`, then there
  exist constants `0 < c_{s,t}` and `0 < C_{s,t}` such that for all sufficiently large `n`,
  `c_{s,t} * n^(-h) ≤ d^{lin}_{K_{s,t}}(n) ≤ d_{K_{s,t}}(n) ≤ C_{s,t} * n^(-h)`, and hence both
  `d^{lin}_{K_{s,t}}(n) = Θ(n^(-h))` and `d_{K_{s,t}}(n) = Θ(n^(-h))`. -/
theorem completeBipartite_classification {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ((Odd s ∧ Odd t) →
      ∀ n : ℕ, s + t ≤ n →
        linearGraphCodeDensity s t n = 1 / 2 ∧ graphCodeDensity s t n = 1 / 2) ∧
    ((Even s ∨ Even t) →
      let h : ℕ := halfMaxEvenPart s t
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
          c * (n : ℝ) ^ (-(h : ℝ)) ≤ linearGraphCodeDensity s t n ∧
          linearGraphCodeDensity s t n ≤ graphCodeDensity s t n ∧
          graphCodeDensity s t n ≤ C * (n : ℝ) ^ (-(h : ℝ))) ∧
      (fun n : ℕ ↦ linearGraphCodeDensity s t n) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) ∧
      (fun n : ℕ ↦ graphCodeDensity s t n) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ)))) := by
  refine ⟨fun ⟨hs_odd, ht_odd⟩ n hn ↦ ?_, fun heven ↦ ?_⟩
  · exact ⟨linearGraphCodeDensity_odd_odd_eq_half hs_odd ht_odd hn,
      graphCodeDensity_odd_odd_eq_half hs_odd ht_odd hn⟩
  · dsimp only
    set h : ℕ := halfMaxEvenPart s t
    have h2 : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t :=
      two_mul_halfMaxEvenPart_eq heven
    have h_upper_O : (fun n : ℕ ↦ graphCodeDensity s t n) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) :=
      graphCodeDensity_isBigO_of_even hs ht heven
    have h_lower_O : (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦ linearGraphCodeDensity s t n) :=
      linearGraphCodeDensity_isBigO_of_even hs ht heven h2
    have h_lin_le_graph : (fun n : ℕ ↦ linearGraphCodeDensity s t n) =O[Filter.atTop]
        (fun n : ℕ ↦ graphCodeDensity s t n) := by
      refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [one_mul, Real.norm_of_nonneg (linearGraphCodeDensity_nonneg s t n),
        Real.norm_of_nonneg (graphCodeDensity_nonneg s t n)]
      exact linearGraphCodeDensity_le_graphCodeDensity s t n
    have h_lin_upper_O : (fun n : ℕ ↦ linearGraphCodeDensity s t n) =O[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) :=
      h_lin_le_graph.trans h_upper_O
    have h_arb_lower_O : (fun n : ℕ ↦ (n : ℝ) ^ (-(h : ℝ))) =O[Filter.atTop]
        (fun n : ℕ ↦ graphCodeDensity s t n) :=
      h_lower_O.trans h_lin_le_graph
    obtain ⟨C, hC_pos, hC_ev⟩ := Asymptotics.isBigO_iff'.mp h_upper_O
    rw [Filter.eventually_atTop] at hC_ev
    obtain ⟨N₁, hN₁⟩ := hC_ev
    let c : ℝ := (2 : ℝ) ^ (-(h : ℝ))
    have hc_pos : 0 < c := by positivity
    let N : ℕ := max N₁ (s + t)
    refine ⟨⟨c, C, hc_pos, hC_pos, N, fun n hn ↦ ?_⟩,
      h_lin_upper_O.antisymm h_lower_O, h_upper_O.antisymm h_arb_lower_O⟩
    have hn₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
    have hnst : s + t ≤ n := le_trans (le_max_right _ _) hn
    have hlow : c * (n : ℝ) ^ (-(h : ℝ)) ≤ linearGraphCodeDensity s t n :=
      linearGraphCodeDensity_rpow_ge_of_even hs ht heven h2 hnst
    have hmid : linearGraphCodeDensity s t n ≤ graphCodeDensity s t n :=
      linearGraphCodeDensity_le_graphCodeDensity s t n
    have hup0 := hN₁ n hn₁
    have hup : graphCodeDensity s t n ≤ C * (n : ℝ) ^ (-(h : ℝ)) := by
      rwa [Real.norm_of_nonneg (graphCodeDensity_nonneg s t n),
        Real.norm_of_nonneg (by positivity)] at hup0
    exact ⟨hlow, hmid, hup⟩

/-- **Four-case asymptotic classification for `d_{K_{s,t}}(n)` (Theorem 1.1)**:
* `s, t` both odd: `d_{K_{s,t}}(n) = 1 / 2` for `n ≥ s + t`;
* `s` even, `t` odd: `d_{K_{s,t}}(n) = Θ(n^(-s/2))`;
* `s` odd, `t` even: `d_{K_{s,t}}(n) = Θ(n^(-t/2))`;
* `s, t` both even: `d_{K_{s,t}}(n) = Θ(n^(-max{s,t}/2))`. -/
theorem graphCodeDensity_four_case_classification {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ((Odd s ∧ Odd t) → ∀ n : ℕ, s + t ≤ n → graphCodeDensity s t n = 1 / 2) ∧
    ((Even s ∧ Odd t) →
      (fun n : ℕ ↦ graphCodeDensity s t n) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-((s / 2 : ℕ) : ℝ)))) ∧
    ((Odd s ∧ Even t) →
      (fun n : ℕ ↦ graphCodeDensity s t n) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-((t / 2 : ℕ) : ℝ)))) ∧
    ((Even s ∧ Even t) →
      (fun n : ℕ ↦ graphCodeDensity s t n) =Θ[Filter.atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (-((max s t / 2 : ℕ) : ℝ)))) := by
  have hmain := completeBipartite_classification hs ht
  refine ⟨fun h n hn ↦ (hmain.1 h n hn).2, fun ⟨hs_ev, ht_odd⟩ ↦ ?_,
    fun ⟨hs_odd, ht_ev⟩ ↦ ?_, fun ⟨hs_ev, ht_ev⟩ ↦ ?_⟩
  · simpa [hs_ev, ht_odd] using (hmain.2 (Or.inl hs_ev)).2.2
  · simpa [hs_odd, ht_ev] using (hmain.2 (Or.inr ht_ev)).2.2
  · simpa [hs_ev, ht_ev] using (hmain.2 (Or.inl hs_ev)).2.2

/-- Unified `Asymptotics.IsTheta` classification `(n : ℝ) ^ (-(halfMaxEvenPart s t : ℝ))` when at
least one of `s, t` is even. -/
theorem graphCodeDensity_isTheta_even {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (heven : Even s ∨ Even t) :
    (fun n : ℕ ↦ graphCodeDensity s t n) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(halfMaxEvenPart s t : ℝ))) :=
  (completeBipartite_classification hs ht).2 heven |>.2.2

/-! ### 3. Optimal Linear Codimension (Corollary 1.2) -/

/-- **Optimal binary linear codimension (Corollary 1.2)**:
Fix positive integers `s, t`.
* If both `s` and `t` are odd, then `r_{s,t}(n) = 1` for every `n ≥ s + t`.
* If at least one of `s, t` is even and `2h` is the largest even part size, then for every
  `n ≥ s + t`, `r_{s,t}(n) ≤ h * ⌈log₂ n⌉` (stated identically with `Nat.clog 2 n` and with
  `⌈Real.logb 2 n⌉₊`), and `r_{s,t}(n) - h * log₂ n = O(1)` as `n → ∞`. -/
theorem optimal_linear_codimension {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ((Odd s ∧ Odd t) →
      ∀ n : ℕ, s + t ≤ n → minLinearCodimension s t n = 1) ∧
    ((Even s ∨ Even t) →
      let h : ℕ := halfMaxEvenPart s t
      (∀ n : ℕ, s + t ≤ n →
        minLinearCodimension s t n ≤ h * ⌈Real.logb 2 (n : ℝ)⌉₊ ∧
        minLinearCodimension s t n ≤ h * Nat.clog 2 n) ∧
      (fun n : ℕ ↦ (minLinearCodimension s t n : ℝ) - (h : ℝ) * Real.logb 2 (n : ℝ))
        =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ))) := by
  refine ⟨fun ⟨hs_odd, ht_odd⟩ n hn ↦ minLinearCodimension_odd_odd_eq_one hs_odd ht_odd hn,
    fun heven ↦ ?_⟩
  dsimp only
  set h : ℕ := halfMaxEvenPart s t
  have h2 : 2 * h = if Even s ∧ Even t then max s t else if Even s then s else t :=
    two_mul_halfMaxEvenPart_eq heven
  have hupper_all : ∀ n : ℕ, s + t ≤ n →
      minLinearCodimension s t n ≤ h * ⌈Real.logb 2 (n : ℝ)⌉₊ ∧
      minLinearCodimension s t n ≤ h * Nat.clog 2 n := by
    intro n hn
    have hclog : minLinearCodimension s t n ≤ h * Nat.clog 2 n :=
      minLinearCodimension_le_of_even hs ht heven h2 hn
    have hceil : h * Nat.clog 2 n = h * ⌈Real.logb 2 (n : ℝ)⌉₊ := by
      rw [nat_clog_two_eq_natCeil_logb n (by omega)]
    exact ⟨hceil ▸ hclog, hclog⟩
  refine ⟨hupper_all, ?_⟩
  obtain ⟨⟨c, C, hc_pos, hC_pos, N, hbound⟩, _⟩ :=
    (completeBipartite_classification hs ht).2 heven
  have hC_ge : ∀ n : ℕ, N ≤ n → graphCodeDensity s t n ≤ C * (n : ℝ) ^ (-(h : ℝ)) :=
    fun n hn ↦ (hbound n hn).2.2
  let M : ℝ := max (h : ℝ) (Real.logb 2 C)
  have hbound_diff : ∀ᶠ n : ℕ in Filter.atTop,
      ‖(minLinearCodimension s t n : ℝ) - (h : ℝ) * Real.logb 2 (n : ℝ)‖ ≤ M := by
    refine Filter.eventually_atTop.mpr ⟨max N (max (s + t) 2), fun n hn ↦ ?_⟩
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hnst : s + t ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn1
    have hceil_lt : (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) < Real.logb 2 (n : ℝ) + 1 :=
      Nat.ceil_lt_add_one hlog_nonneg
    have hr_le : (minLinearCodimension s t n : ℝ) ≤
        (h : ℝ) * (Real.logb 2 (n : ℝ) + 1) := by
      have hle_nat : minLinearCodimension s t n ≤ h * ⌈Real.logb 2 (n : ℝ)⌉₊ :=
        (hupper_all n hnst).1
      have hle_real : (minLinearCodimension s t n : ℝ) ≤
          (h : ℝ) * (⌈Real.logb 2 (n : ℝ)⌉₊ : ℝ) := by
        exact_mod_cast hle_nat
      exact hle_real.trans (mul_le_mul_of_nonneg_left hceil_lt.le (Nat.cast_nonneg h))
    have h_top : (minLinearCodimension s t n : ℝ) - (h : ℝ) * Real.logb 2 (n : ℝ) ≤ (h : ℝ) := by
      linarith
    have hdens_le : (2 : ℝ) ^ (-(minLinearCodimension s t n : ℝ)) ≤
        C * (n : ℝ) ^ (-(h : ℝ)) := by
      have hlin := (linearGraphCodeDensity_le_graphCodeDensity s t n).trans (hC_ge n hnN)
      rw [linearGraphCodeDensity_eq_inv_two_pow_minLinearCodimension, inv_pow,
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)] at hlin
      exact hlin
    have hC_pos' : 0 < C * (n : ℝ) ^ (-(h : ℝ)) := by positivity
    have hlog_dens : -(minLinearCodimension s t n : ℝ) ≤
        Real.logb 2 (C * (n : ℝ) ^ (-(h : ℝ))) := by
      rw [← Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        (x := -(minLinearCodimension s t n : ℝ))]
      exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hdens_le
    have hlog_prod :
        Real.logb 2 (C * (n : ℝ) ^ (-(h : ℝ))) =
          Real.logb 2 C - (h : ℝ) * Real.logb 2 (n : ℝ) := by
      rw [Real.logb_mul hC_pos.ne' (by positivity),
        Real.logb_rpow_eq_mul_logb_of_pos hn_pos]
      ring
    rw [hlog_prod] at hlog_dens
    have h_bot : -(Real.logb 2 C) ≤
        (minLinearCodimension s t n : ℝ) - (h : ℝ) * Real.logb 2 (n : ℝ) := by
      linarith
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [le_max_right (h : ℝ) (Real.logb 2 C)],
      by linarith [le_max_left (h : ℝ) (Real.logb 2 C)]⟩
  refine Asymptotics.IsBigO.of_bound M ?_
  filter_upwards [hbound_diff] with n hn
  simpa only [norm_one, mul_one] using hn

/-! ### 4. Joint Intended-Domain Non-Vacuity and Concrete Witnesses -/

/-- Joint intended-domain non-vacuity and concrete code witness across all three parity regimes of
`arXiv:2610.35136v1`:
1. Odd–odd (`K_{3,3}` on `n = 6` vertices): `linearGraphCodeDensity = graphCodeDensity = 1 / 2` and
   `minLinearCodimension = 1`, witnessed by `evenEdgeCode 6`.
2. Mixed parity (`K_{3,4}` on `n = 7` vertices): `even s ∨ even t` with `h = 2`,
   `minLinearCodimension ≤ 2 * ⌈log₂ 7⌉ = 6`, witnessed by a concrete binary linear code.
3. Even–even (`K_{2,4}` on `n = 6` vertices): `Even 2 ∧ Even 4` with `h = 2`,
   `minLinearCodimension ≤ 2 * ⌈log₂ 6⌉ = 6`, witnessed by a concrete binary linear code. -/
theorem exists_joint_intended_domain_witnesses :
    (minLinearCodimension 3 3 6 = 1 ∧
      linearGraphCodeDensity 3 3 6 = 1 / 2 ∧
      graphCodeDensity 3 3 6 = 1 / 2 ∧
      IsCompleteBipartiteCode 3 3 6 (codeGraphs (evenEdgeCode 6)) ∧
      linearCodeCodim (evenEdgeCode 6) = 1) ∧
    (halfMaxEvenPart 3 4 = 2 ∧
      minLinearCodimension 3 4 7 ≤ 6 ∧
      ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge 7),
        IsCompleteBipartiteCode 3 4 7 (codeGraphs C) ∧ linearCodeCodim C ≤ 6) ∧
    (halfMaxEvenPart 2 4 = 2 ∧
      minLinearCodimension 2 4 6 ≤ 6 ∧
      ∃ C : TauCeti.LinearCode (ZMod 2) (NonDiagEdge 6),
        IsCompleteBipartiteCode 2 4 6 (codeGraphs C) ∧ linearCodeCodim C ≤ 6) := by
  have hodd := completeBipartite_classification (s := 3) (t := 3) (by decide) (by decide)
  have hcodim := optimal_linear_codimension (s := 3) (t := 3) (by decide) (by decide)
  have h33 := hodd.1 ⟨by decide, by decide⟩ 6 (by decide)
  have hr33 := hcodim.1 ⟨by decide, by decide⟩ 6 (by decide)
  have hE33 : IsCompleteBipartiteCode 3 3 6 (codeGraphs (evenEdgeCode 6)) :=
    isCompleteBipartiteCode_evenEdgeCode (by decide) (by decide)
  have hEc33 : linearCodeCodim (evenEdgeCode 6) = 1 :=
    linearCodeCodim_evenEdgeCode (by decide)
  have h34_h : halfMaxEvenPart 3 4 = 2 := by
    rw [halfMaxEvenPart_odd_even (by decide) (by decide)]
  have h24_h : halfMaxEvenPart 2 4 = 2 := by
    rw [halfMaxEvenPart_even_even (by decide) (by decide)]
    decide
  have hclog7 : Nat.clog 2 7 = 3 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by decide : 7 ≤ 2 ^ 3)
    · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide : 2 ^ 2 < 7)
  have hclog6 : Nat.clog 2 6 = 3 := by
    apply le_antisymm
    · exact Nat.clog_le_of_le_pow (by decide : 6 ≤ 2 ^ 3)
    · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by decide : 2 ^ 2 < 6)
  have hr34 : minLinearCodimension 3 4 7 ≤ 6 := by
    have h := (optimal_linear_codimension (s := 3) (t := 4)
      (by decide) (by decide)).2 (Or.inr (by decide)) |>.1 7 (by decide) |>.2
    simpa [h34_h, hclog7] using h
  obtain ⟨C34, hC34, hC34c⟩ := exists_linearCode_even_codimension_le (u := 3) (h := 2) (n := 7)
    (by decide) (by decide) (Or.inl (by decide)) (by decide)
  rw [hclog7] at hC34c
  have hr24 : minLinearCodimension 2 4 6 ≤ 6 := by
    have h := (optimal_linear_codimension (s := 2) (t := 4)
      (by decide) (by decide)).2 (Or.inl (by decide)) |>.1 6 (by decide) |>.2
    simpa [h24_h, hclog6] using h
  obtain ⟨C24, hC24, hC24c⟩ := exists_linearCode_even_codimension_le (u := 2) (h := 2) (n := 6)
    (by decide) (by decide) (Or.inr ⟨by decide, by decide⟩) (by decide)
  rw [hclog6] at hC24c
  exact ⟨⟨hr33, h33.1, h33.2, hE33, hEc33⟩,
    ⟨h34_h, hr34, C34, hC34, hC34c⟩,
    ⟨h24_h, hr24, C24, hC24, hC24c⟩⟩

end Papers.arxiv_2610_35136
