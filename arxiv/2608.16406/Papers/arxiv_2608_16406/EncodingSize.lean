module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agon Hajdari, Johannes Niederhauser,
   "SATisfying the High School Identities but not Wilkie's Identity", arXiv:2608.16406,
   https://arxiv.org/abs/2608.16406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_16406.SATDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Rational Clause Counts, Asymptotics, and Table 2 Instance Sizes

Formal verification of the rational clause count formulas, asymptotic bounds, and Table 2 entries
in Section 3 of arXiv:2608.16406 (*SATisfying the High School Identities but not Wilkie's
Identity*, `main.tex:444–509`), building on the exact integer lengths in `SATDefs`.

## Main results

* `length_funcClauses_rat`: `F(n) = (2n^2 + n)(n^2 - n + 2)/2` (`main.tex:458–459`).
* `length_wilkieCNF_rat`: `C(n) = 3n^7 + 3n^6 + n^4 + (25/2)n^3 + (61/2)n^2 + 3n + 36`
  (`main.tex:485–486`).
* `varCount_isTheta`, `clauseCount_isTheta`: `V(n) = Θ(n^3)` and `C(n) = Θ(n^7)` (`main.tex:488`).
* `table2_sizes`: all seven rows of Table 2 (`tab:sizes`, `main.tex:492–509`) for `n = 5, …, 11`.
-/

public section

namespace Papers.arxiv_2608_16406

open Asymptotics Filter

/-! ### Exact Rational Clause Count Formulas (`main.tex:459, 486`) -/

/-- Functionality clause count in `ℚ`: `F(n) = (2n^2 + n)(n^2 - n + 2)/2` (`main.tex:459`). -/
public theorem length_funcClauses_rat (n : ℕ) :
    ((funcClauses n).length : ℚ) =
      ((2 * (n : ℚ) ^ 2 + n) * ((n : ℚ) ^ 2 - n + 2)) / 2 := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (length_funcClauses_mul_two n)
  cases n with
  | zero => simp [length_funcClauses_zero]
  | succ m =>
    have hsub : ((m + 1) - 1 : ℕ) = m := rfl
    rw [hsub] at h
    push_cast at h ⊢
    linarith

/-- **Total clause count formula in `ℚ`** (`main.tex:486`):
`C(n) = 3n^7 + 3n^6 + n^4 + (25/2)n^3 + (61/2)n^2 + 3n + 36`. -/
public theorem length_wilkieCNF_rat (n : ℕ) (hn : 5 ≤ n) :
    ((wilkieCNF n hn).length : ℚ) =
      3 * (n : ℚ) ^ 7 + 3 * (n : ℚ) ^ 6 + (n : ℚ) ^ 4 +
        (25 / 2 : ℚ) * (n : ℚ) ^ 3 + (61 / 2 : ℚ) * (n : ℚ) ^ 2 + 3 * (n : ℚ) + 36 := by
  have h := congrArg (fun k : ℕ ↦ (k : ℚ)) (length_wilkieCNF_mul_two n hn)
  push_cast at h
  linarith

/-! ### Asymptotic Complexity (`main.tex:488`) -/

/-- Asymptotic variable count: `V(n) = Θ(n^3)` (`main.tex:488`). -/
public theorem varCount_isTheta :
    (fun n : ℕ ↦ (Fintype.card (WilkieVar n) : ℝ)) =Θ[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 3) := by
  constructor
  · rw [isBigO_iff]
    refine ⟨29, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
    rw [card_wilkieVar]
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle1 : (n : ℝ) ≤ (n : ℝ) ^ 3 := le_self_pow₀ hnr (by omega)
    have hle2 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hnr (by omega)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith
  · rw [isBigO_iff]
    refine ⟨1 / 2, eventually_atTop.2 ⟨1, fun n hn ↦ ?_⟩⟩
    rw [card_wilkieVar]
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ 2 + 26 * (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith

/-- Asymptotic clause count: `C(n) = Θ(n^7)` (`main.tex:488`). -/
public theorem clauseCount_isTheta :
    (fun n : ℕ ↦ if h : 5 ≤ n then ((wilkieCNF n h).length : ℝ) else 0) =Θ[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ 7) := by
  constructor
  · rw [isBigO_iff]
    refine ⟨90, eventually_atTop.2 ⟨5, fun n hn ↦ ?_⟩⟩
    simp only [hn, ↓reduceDIte]
    have h2 : (2 : ℝ) * ((wilkieCNF n hn).length : ℝ) =
        6 * (n : ℝ) ^ 7 + 6 * (n : ℝ) ^ 6 + 2 * (n : ℝ) ^ 4 +
          25 * (n : ℝ) ^ 3 + 61 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 72 := by
      exact_mod_cast length_wilkieCNF_mul_two n hn
    have hnr : (1 : ℝ) ≤ (n : ℝ) := by
      have : 1 ≤ n := by omega
      exact_mod_cast this
    have hp1 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ hnr
    have hp2 : (n : ℝ) ≤ (n : ℝ) ^ 7 := le_self_pow₀ hnr (by omega)
    have hp3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ hnr (by omega)
    have hp4 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ hnr (by omega)
    have hp5 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ hnr (by omega)
    have hp6 : (n : ℝ) ^ 6 ≤ (n : ℝ) ^ 7 := pow_le_pow_right₀ hnr (by omega)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · rw [isBigO_iff]
    refine ⟨1 / 3, eventually_atTop.2 ⟨5, fun n hn ↦ ?_⟩⟩
    simp only [hn, ↓reduceDIte]
    have h2 : (2 : ℝ) * ((wilkieCNF n hn).length : ℝ) =
        6 * (n : ℝ) ^ 7 + 6 * (n : ℝ) ^ 6 + 2 * (n : ℝ) ^ 4 +
          25 * (n : ℝ) ^ 3 + 61 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 72 := by
      exact_mod_cast length_wilkieCNF_mul_two n hn
    have hpos : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hnonneg : (0 : ℝ) ≤ 6 * (n : ℝ) ^ 6 + 2 * (n : ℝ) ^ 4 +
        25 * (n : ℝ) ^ 3 + 61 * (n : ℝ) ^ 2 + 6 * (n : ℝ) + 72 := by positivity
    linarith

/-! ### Table 2 Exact Instance Sizes (`tab:sizes`, `main.tex:492–509`) -/

/-- Exact instance sizes `(V(n), C(n))` for all seven rows of Table 2 (`tab:sizes`,
`main.tex:498–504`): `n = 5, 6, 7, 8, 9, 10, 11`. -/
public theorem table2_sizes :
    (Fintype.card (WilkieVar 5) = 405 ∧ (wilkieCNF 5 (by omega)).length = 284251) ∧
    (Fintype.card (WilkieVar 6) = 624 ∧ (wilkieCNF 6 (by omega)).length = 984924) ∧
    (Fintype.card (WilkieVar 7) = 917 ∧ (wilkieCNF 7 (by omega)).length = 2831816) ∧
    (Fintype.card (WilkieVar 8) = 1296 ∧ (wilkieCNF 8 (by omega)).length = 7090396) ∧
    (Fintype.card (WilkieVar 9) = 1773 ∧ (wilkieCNF 9 (by omega)).length = 15961437) ∧
    (Fintype.card (WilkieVar 10) = 2360 ∧ (wilkieCNF 10 (by omega)).length = 33025616) ∧
    (Fintype.card (WilkieVar 11) = 3069 ∧ (wilkieCNF 11 (by omega)).length = 63811234) := by
  have hC : ∀ (n : ℕ) (hn : 5 ≤ n) (m : ℕ),
      6 * n ^ 7 + 6 * n ^ 6 + 2 * n ^ 4 + 25 * n ^ 3 + 61 * n ^ 2 + 6 * n + 72 = 2 * m →
      (wilkieCNF n hn).length = m := by
    intro n hn m hm
    have h2 := length_wilkieCNF_mul_two n hn
    omega
  refine ⟨⟨?_, hC 5 _ _ (by norm_num)⟩, ⟨?_, hC 6 _ _ (by norm_num)⟩,
    ⟨?_, hC 7 _ _ (by norm_num)⟩, ⟨?_, hC 8 _ _ (by norm_num)⟩,
    ⟨?_, hC 9 _ _ (by norm_num)⟩, ⟨?_, hC 10 _ _ (by norm_num)⟩,
    ⟨?_, hC 11 _ _ (by norm_num)⟩⟩ <;>
    (rw [card_wilkieVar]; norm_num)

end Papers.arxiv_2608_16406
