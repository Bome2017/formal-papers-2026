module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Munaro, "Subdivided expanders and
   counterexamples to the Tree Product Conjecture", arXiv:2608.04659 (v1),
   https://arxiv.org/abs/2608.04659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PolynomialGrowth

import Papers.arxiv_2608_04659.ProductSeparator
import Papers.arxiv_2608_04659.SubdivisionGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counterexamples to the Tree Product Conjecture for Every `d ≥ 2`

Formalizes §4 of `arXiv:2608.04659v1`:
- `not_treeProductConjectureAt_of_two_le` (`arxiv_v1.tex:532`): for every integer `d ≥ 2`,
  `SimpleGraph.TreeProductConjectureAt d` fails.
- `not_treeProductConjecture`: disproof of the full `SimpleGraph.TreeProductConjecture`
  (Campbell et al., 2023; `conj:tree-product`).
-/

public section

namespace Papers.arxiv_2608_04659

section MainTheorems

/-- **Main Theorem (`arxiv_v1.tex:532`)**:
For every integer `d ≥ 2`, the fixed-dimension Tree Product Conjecture
`SimpleGraph.TreeProductConjectureAt d` does not hold. -/
theorem not_treeProductConjectureAt_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    ¬ SimpleGraph.TreeProductConjectureAt d := by
  have hd1 : 1 ≤ d := by omega
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  obtain ⟨C, c, hC1, hc_pos, V, _, G, hmono, hpoly, hsep_lb⟩ := large_sep_poly_growth hdR
  intro hconj
  obtain ⟨g, h, hgh_pos, hspec⟩ := hconj.apply
  let s : ℕ := g C
  let a : ℕ := h C
  obtain ⟨hs1, ha1⟩ := hgh_pos C hC1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha1
  let B : ℝ := 4 * (a : ℝ) * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) / c
  let M : ℕ := Nat.ceil B + 1
  let j : ℕ := 2 ^ M
  have hB_lt_M : B < (M : ℝ) := by
    have h1 : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have h2 : (M : ℝ) = (Nat.ceil B : ℝ) + 1 := by
      dsimp only [M]
      rw [Nat.cast_add, Nat.cast_one]
    linarith
  have hj_card : (2 : ℕ) ^ M ≤ Fintype.card (V j) := hmono.id_le j
  have hj_pos : 0 < Fintype.card (V j) := by
    have hpow : 0 < 2 ^ M := pow_pos (by decide) M
    omega
  have hj_posR : (0 : ℝ) < (Fintype.card (V j) : ℝ) := Nat.cast_pos.mpr hj_pos
  have hpow_le : (2 : ℝ) ^ M ≤ (Fintype.card (V j) : ℝ) := by exact_mod_cast hj_card
  have hM_le_log : (M : ℝ) ≤ Real.logb 2 (Fintype.card (V j) : ℝ) := by
    calc
      (M : ℝ) = Real.logb 2 ((2 : ℝ) ^ M) := by
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (Fintype.card (V j) : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le
  have hB_lt_log : B < Real.logb 2 (Fintype.card (V j) : ℝ) := hB_lt_M.trans_le hM_le_log
  have hconst_lt : 4 * (a : ℝ) * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) <
      c * Real.logb 2 (Fintype.card (V j) : ℝ) := by
    have hmul := (div_lt_iff₀ hc_pos).mp hB_lt_log
    linarith
  obtain ⟨W, T, hT, hsub⟩ := hspec C hC1 (G j) (hpoly j)
  obtain ⟨A, Bsep, hAB_bal, hAB_le⟩ :=
    product_of_trees_separator hd1 hs1 ha_pos hT (G j) hsub
  have hAB_ge := hsep_lb j A Bsep hAB_bal
  rw [Nat.card_eq_fintype_card] at hAB_le
  have hpow_pos : 0 < (Fintype.card (V j) : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
    Real.rpow_pos_of_pos hj_posR _
  have hmul_lt :
      4 * (a : ℝ) * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
          (Fintype.card (V j) : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) <
        (c * Real.logb 2 (Fintype.card (V j) : ℝ)) *
          (Fintype.card (V j) : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) :=
    mul_lt_mul_of_pos_right hconst_lt hpow_pos
  have hle_chain :
      (c * Real.logb 2 (Fintype.card (V j) : ℝ)) *
          (Fintype.card (V j) : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) ≤
        4 * (a : ℝ) * (d : ℝ) * (3 * (s : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) *
          (Fintype.card (V j) : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) := by
    have heq :
        (c * Real.logb 2 (Fintype.card (V j) : ℝ)) *
            (Fintype.card (V j) : ℝ) ^ (1 - (1 : ℝ) / (d : ℝ)) =
          c * (Fintype.card (V j) : ℝ) ^ (1 - 1 / (d : ℝ)) *
            Real.logb 2 (Fintype.card (V j) : ℝ) := by
      simp only [one_div]
      ring
    rw [heq]
    exact hAB_ge.trans hAB_le
  linarith

/-- Disproof of the full **Tree Product Conjecture** (`SimpleGraph.TreeProductConjecture`,
Campbell et al., 2023; `conj:tree-product`), obtained from `not_treeProductConjectureAt_of_two_le`
at `d = 2`. -/
theorem not_treeProductConjecture : ¬ SimpleGraph.TreeProductConjecture := by
  intro h
  exact not_treeProductConjectureAt_of_two_le (d := 2) le_rfl
    (SimpleGraph.treeProductConjecture_iff_forall.mp h 2 (by decide))

end MainTheorems

end Papers.arxiv_2608_04659
