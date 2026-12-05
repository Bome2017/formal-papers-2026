module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satoru Iwata, Haruto Konno, "A Unified
   Approach to Minimizing Symmetric Submodular Functions", arXiv:2605.01473,
   https://arxiv.org/abs/2605.01473. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01473.Orderings

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Necessary Ranges of `α` for Special Pairs and Non-Vacuity Witnesses

This module formalizes Section 6 of Satoru Iwata and Haruto Konno,
*A Unified Approach to Minimizing Symmetric Submodular Functions* (`arXiv:2605.01473`),
establishing the exact sharpness of the parameter ranges for `α`-orderings:

- **Proposition 1**:
  `exists_not_isContractiblePair_of_not_mem_Icc` — for every `α ∉ [-1, 1]`, there exist a finite
  ground set `Fin n` (`n ≥ 2`), a symmetric submodular graph cut function `f : Finset (Fin n) → ℝ`,
  and an `α`-ordering `v : Fin n ≃ Fin n` whose last two elements do not form a contractible pair.
- **Proposition 2**:
  `exists_not_isPendentPair_of_ne_neg_one` — for every `α ≠ -1`, the last two elements of an
  `α`-ordering need not form a pendent pair.
- **Proposition 3**:
  `exists_not_isFlatPair_of_ne_one` — for every `α ≠ 1`, the last two elements of an `α`-ordering
  need not form a flat pair.

It also provides concrete non-degenerate joint-hypothesis witnesses for the main ordering theorems.
-/

public section

open Finset

namespace Papers.arxiv_2605_01473

section GraphCutBuilders

variable {V : Type*} [Fintype V] [DecidableEq V]

private def singleEdgeCap (u v : V) (w : ℝ) : Sym2 V → ℝ :=
  fun p ↦ if p = s(u, v) then w else 0

private theorem pairCutCapacity_singleEdgeCap (u v : V) (w : ℝ) (S : Finset V) :
    TauCeti.pairCutCapacity (singleEdgeCap u v w) S =
      if (u ∈ S ↔ v ∉ S) then w else 0 := by
  classical
  rw [TauCeti.pairCutCapacity_def]
  have hterm : ∀ p : Sym2 V,
      (if p.Crosses (S : Set V) then singleEdgeCap u v w p else 0) =
      if p = s(u, v) then (if (u ∈ S ↔ v ∉ S) then w else 0) else 0 := by
    intro p
    by_cases hp : p = s(u, v)
    · subst hp
      simp only [singleEdgeCap, ↓reduceIte, Sym2.crosses_mk_iff, Finset.mem_coe]
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [hu, hv]
    · simp [singleEdgeCap, hp]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' Finset.univ s(u, v)]
  simp only [mem_univ, ↓reduceIte]

private theorem isSymmSubmodular_singleEdgeCut (u v : V) {w : ℝ} (hw : 0 ≤ w) :
    TauCeti.IsSymmSubmodular (fun S : Finset V ↦ if (u ∈ S ↔ v ∉ S) then w else 0) := by
  have heq : (fun S : Finset V ↦ if (u ∈ S ↔ v ∉ S) then w else 0) =
      TauCeti.pairCutCapacity (singleEdgeCap u v w) := by
    funext S
    exact (pairCutCapacity_singleEdgeCap u v w S).symm
  rw [heq]
  refine TauCeti.isSymmSubmodular_pairCutCapacity (singleEdgeCap u v w) fun x y _ ↦ ?_
  simp only [singleEdgeCap]
  split_ifs
  · exact hw
  · exact le_rfl

private theorem isSymmSubmodular_add {f g : Finset V → ℝ}
    (hf : TauCeti.IsSymmSubmodular f) (hg : TauCeti.IsSymmSubmodular g) :
    TauCeti.IsSymmSubmodular (fun S ↦ f S + g S) :=
  ⟨fun S ↦ by rw [hf.symm S, hg.symm S], hf.submodular.add hg.submodular⟩

private def edgeTerm (u v : V) (w : ℝ) (S : Finset V) : ℝ :=
  if (u ∈ S ↔ v ∉ S) then w else 0

private theorem isSymmSubmodular_edgeTerm (u v : V) {w : ℝ} (hw : 0 ≤ w) :
    TauCeti.IsSymmSubmodular (edgeTerm u v w) :=
  isSymmSubmodular_singleEdgeCut u v hw

end GraphCutBuilders

/-! ### Case 1 & Proposition 2 Graph on `Fin 4` -/

section GraphFour

/-- Cut function of the 4-vertex graph in Case 1 of Proposition 1 and Proposition 2
(`main.tex`, Section 6): edges `{p₁, p₄}` (weight `1`), `{p₂, p₃}` (weight `1`), and
`{p₃, p₄}` (weight `κ`). -/
private def cutGraph4 (κ : ℝ) (S : Finset (Fin 4)) : ℝ :=
  edgeTerm (0 : Fin 4) 3 1 S + edgeTerm (1 : Fin 4) 2 1 S + edgeTerm (2 : Fin 4) 3 κ S

private theorem isSymmSubmodular_cutGraph4 {κ : ℝ} (hκ : 0 ≤ κ) :
    TauCeti.IsSymmSubmodular (cutGraph4 κ) :=
  isSymmSubmodular_add
    (isSymmSubmodular_add
      (isSymmSubmodular_edgeTerm 0 3 zero_le_one)
      (isSymmSubmodular_edgeTerm 1 2 zero_le_one))
    (isSymmSubmodular_edgeTerm 2 3 hκ)

private theorem cutGraph4_isAlphaOrdering {α : ℝ} (hα : -1 < α) :
    IsAlphaOrdering α (cutGraph4 (2 / (1 + α))) (Equiv.refl (Fin 4)) := by
  set κ : ℝ := 2 / (1 + α)
  have h1p : 0 < 1 + α := by linarith
  have hκpos : 0 < κ := div_pos two_pos h1p
  have hκeq : (1 + α) * κ = 2 := mul_div_cancel₀ 2 (ne_of_gt h1p)
  have hp0 : prefixSet (Equiv.refl (Fin 4)) 0 = ∅ := prefixSet_zero _
  have hp1 : prefixSet (Equiv.refl (Fin 4)) 1 = {0} := by
    ext x; simp only [mem_prefixSet_iff, Equiv.refl_symm, Equiv.refl_apply, mem_singleton]
    fin_cases x <;> decide
  have hp2 : prefixSet (Equiv.refl (Fin 4)) 2 = {0, 1} := by
    ext x; simp only [mem_prefixSet_iff, Equiv.refl_symm, Equiv.refl_apply, mem_insert,
      mem_singleton]
    fin_cases x <;> decide
  rw [isAlphaOrdering_iff]
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd hij (by decide)
    | exact le_rfl
    | (simp only [Equiv.refl_apply, hp0, hp1, hp2, cutGraph4, edgeTerm];
       first | (norm_num; done) | (norm_num; nlinarith))

end GraphFour

/-! ### Case 2 & Case 3 Graph on `Fin 5` -/

section GraphFiveContractible

/-- Cut function of the 5-vertex graph in Cases 2 and 3 of Proposition 1 (`main.tex`, Section 6):
edges `{p₁, p₂}` (weight `w₁₂`), `{p₁, p₃}` (weight `1`), `{p₁, p₅}` (weight `2`),
`{p₃, p₄}` (weight `w₃₄`), `{p₃, p₅}` (weight `1`). -/
private def cutGraph5 (w₁₂ w₃₄ : ℝ) (S : Finset (Fin 5)) : ℝ :=
  edgeTerm (0 : Fin 5) 1 w₁₂ S + edgeTerm (0 : Fin 5) 2 1 S + edgeTerm (0 : Fin 5) 4 2 S +
    edgeTerm (2 : Fin 5) 3 w₃₄ S + edgeTerm (2 : Fin 5) 4 1 S

private theorem isSymmSubmodular_cutGraph5 {w₁₂ w₃₄ : ℝ} (h12 : 0 ≤ w₁₂) (h34 : 0 ≤ w₃₄) :
    TauCeti.IsSymmSubmodular (cutGraph5 w₁₂ w₃₄) :=
  isSymmSubmodular_add
    (isSymmSubmodular_add
      (isSymmSubmodular_add
        (isSymmSubmodular_add
          (isSymmSubmodular_edgeTerm 0 1 h12)
          (isSymmSubmodular_edgeTerm 0 2 zero_le_one))
        (isSymmSubmodular_edgeTerm 0 4 (by norm_num)))
      (isSymmSubmodular_edgeTerm 2 3 h34))
    (isSymmSubmodular_edgeTerm 2 4 zero_le_one)

private theorem prefixSet_refl_fin5 :
    prefixSet (Equiv.refl (Fin 5)) 0 = ∅ ∧
    prefixSet (Equiv.refl (Fin 5)) 1 = {0} ∧
    prefixSet (Equiv.refl (Fin 5)) 2 = {0, 1} ∧
    prefixSet (Equiv.refl (Fin 5)) 3 = {0, 1, 2} ∧
    prefixSet (Equiv.refl (Fin 5)) 4 = {0, 1, 2, 3} := by
  refine ⟨prefixSet_zero _, ?_, ?_, ?_, ?_⟩ <;>
    (ext x; simp only [mem_prefixSet_iff, Equiv.refl_symm, Equiv.refl_apply, mem_insert,
      mem_singleton]; fin_cases x <;> decide)

private theorem isAlphaOrdering_refl_fin5_of_steps {α : ℝ} {f : Finset (Fin 5) → ℝ}
    (h0 : ∀ j : Fin 5, f {0} + α * f {0} ≤ f {j} + α * f {j})
    (h1 : ∀ j : Fin 5, 1 ≤ j → f ({0} ∪ {1}) + α * f {1} ≤ f ({0} ∪ {j}) + α * f {j})
    (h2 : ∀ j : Fin 5, 2 ≤ j → f ({0, 1} ∪ {2}) + α * f {2} ≤ f ({0, 1} ∪ {j}) + α * f {j})
    (h3 : f ({0, 1, 2} ∪ {3}) + α * f {3} ≤ f ({0, 1, 2} ∪ {4}) + α * f {4}) :
    IsAlphaOrdering α f (Equiv.refl (Fin 5)) := by
  obtain ⟨hp0, hp1, hp2, hp3, _⟩ := prefixSet_refl_fin5
  rw [isAlphaOrdering_iff]
  intro i j hij
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by fin_cases i <;> decide
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · simpa only [Equiv.refl_apply, Fin.val_zero, hp0, empty_union] using h0 j
  · simpa only [Equiv.refl_apply, Fin.val_one, hp1] using h1 j hij
  · simpa only [Equiv.refl_apply, Fin.val_two, hp2] using h2 j hij
  · have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by fin_cases j <;> decide
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact absurd hij (by decide)
    · exact le_rfl
    · simpa only [Equiv.refl_apply, show (3 : Fin 5).val = 3 from rfl, hp3] using h3
  · have hj : j = 4 := by omega
    subst hj
    exact le_rfl

private theorem cutGraph5_case2_isAlphaOrdering {α : ℝ} (hlo : -2 < α) (hhi : α < -1) :
    IsAlphaOrdering α (cutGraph5 (1 + 2 / (-1 - α)) (1 + 2 / (-1 - α))) (Equiv.refl (Fin 5)) := by
  set κ : ℝ := 1 + 2 / (-1 - α)
  have hden : 0 < -1 - α := by linarith
  have hκeq : (-1 - α) * κ = 1 - α := by
    have h1 : (-1 - α) * (2 / (-1 - α)) = 2 := mul_div_cancel₀ 2 (ne_of_gt hden)
    calc (-1 - α) * κ = (-1 - α) * 1 + (-1 - α) * (2 / (-1 - α)) := by ring
      _ = (-1 - α) + 2 := by rw [mul_one, h1]
      _ = 1 - α := by ring
  have hκgt3 : 3 < κ := by
    have hlt1 : -1 - α < 1 := by linarith
    have h2 : 2 < 2 / (-1 - α) := by
      rw [lt_div_iff₀ hden]
      linarith
    linarith
  have hgap : 0 < (1 - α) * κ + 3 * α - 1 := by
    have hmul : (-1 - α) * ((1 - α) * κ + 3 * α - 1) = 2 * (2 - (α + 1) ^ 2) := by
      calc (-1 - α) * ((1 - α) * κ + 3 * α - 1)
          = (1 - α) * ((-1 - α) * κ) + (-1 - α) * (3 * α - 1) := by ring
        _ = (1 - α) * (1 - α) + (-1 - α) * (3 * α - 1) := by rw [hκeq]
        _ = 2 * (2 - (α + 1) ^ 2) := by ring
    have hsq : (α + 1) ^ 2 < 1 := by nlinarith
    have hpos : 0 < (-1 - α) * ((1 - α) * κ + 3 * α - 1) := by
      rw [hmul]; linarith
    exact pos_of_mul_pos_right hpos (le_of_lt hden)
  refine isAlphaOrdering_refl_fin5_of_steps ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;>
      (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; nlinarith))
  · intro j hj; fin_cases j
    all_goals first
      | exact absurd hj (by decide)
      | (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; nlinarith))
  · intro j hj; fin_cases j
    all_goals first
      | exact absurd hj (by decide)
      | (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; nlinarith))
  · simp only [cutGraph5, edgeTerm]; norm_num; nlinarith

private theorem cutGraph5_case3_isAlphaOrdering {α : ℝ} (hα : α ≤ -2) :
    IsAlphaOrdering α (cutGraph5 7 4) (Equiv.refl (Fin 5)) := by
  refine isAlphaOrdering_refl_fin5_of_steps ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;>
      (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; linarith))
  · intro j hj; fin_cases j
    all_goals first
      | exact absurd hj (by decide)
      | (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; linarith))
  · intro j hj; fin_cases j
    all_goals first
      | exact absurd hj (by decide)
      | (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; linarith))
  · simp only [cutGraph5, edgeTerm]; norm_num; linarith

private theorem cutGraph5_not_contractible {w₁₂ w₃₄ : ℝ} (h12 : 3 ≤ w₁₂) (h34 : 3 ≤ w₃₄) :
    ¬ IsContractiblePair (cutGraph5 w₁₂ w₃₄) (3 : Fin 5) (4 : Fin 5) := by
  intro hc
  let X : Finset (Fin 5) := {2, 3}
  have hXsub : X ⊂ Finset.univ := by decide
  have hXcard : (X ∩ {3, 4}).card = 1 := by decide
  have hle := (isContractiblePair_iff.mp hc).2 X hXsub hXcard
  have hmin : (3 : ℝ) ≤ (Finset.univ : Finset (Fin 5)).inf' ⟨3, mem_univ 3⟩
      (fun x ↦ cutGraph5 w₁₂ w₃₄ {x}) := by
    refine Finset.le_inf' _ _ fun x _ ↦ ?_
    fin_cases x <;>
      (simp only [cutGraph5, edgeTerm]; first | (norm_num; done) | (norm_num; linarith))
  have hXval : cutGraph5 w₁₂ w₃₄ X = 2 := by
    simp only [X, cutGraph5, edgeTerm]
    norm_num
  linarith

end GraphFiveContractible

/-! ### Proposition 3 Path Graph on `Fin 5` -/

section PathFiveFlat

/-- Cut function of the 5-vertex path graph in Proposition 3 (`main.tex`, Section 6):
edges `{p₁, p₂}` (weight `1`), `{p₂, p₃}` (weight `1`), `{p₃, p₄}` (weight `κ`),
`{p₄, p₅}` (weight `1`). -/
private def cutPath5 (κ : ℝ) (S : Finset (Fin 5)) : ℝ :=
  edgeTerm (0 : Fin 5) 1 1 S + edgeTerm (1 : Fin 5) 2 1 S +
    edgeTerm (2 : Fin 5) 3 κ S + edgeTerm (3 : Fin 5) 4 1 S

private theorem isSymmSubmodular_cutPath5 {κ : ℝ} (hκ : 0 ≤ κ) :
    TauCeti.IsSymmSubmodular (cutPath5 κ) :=
  isSymmSubmodular_add
    (isSymmSubmodular_add
      (isSymmSubmodular_add
        (isSymmSubmodular_edgeTerm 0 1 zero_le_one)
        (isSymmSubmodular_edgeTerm 1 2 zero_le_one))
      (isSymmSubmodular_edgeTerm 2 3 hκ))
    (isSymmSubmodular_edgeTerm 3 4 zero_le_one)

private theorem cutPath5_isAlphaOrdering {α κ : ℝ} (hlo : -1 ≤ α) (hhi : α < 1)
    (hκ1 : 1 < κ) (hκ2 : (1 + α) * κ ≤ 2) :
    IsAlphaOrdering α (cutPath5 κ) (Equiv.refl (Fin 5)) := by
  refine isAlphaOrdering_refl_fin5_of_steps ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;>
      (simp only [cutPath5, edgeTerm]; first | (norm_num; done) | (norm_num; nlinarith))
  · intro j hj; fin_cases j
    all_goals first
      | exact absurd hj (by decide)
      | (simp only [cutPath5, edgeTerm]; first | (norm_num; done) | (norm_num; nlinarith))
  · intro j hj; fin_cases j
    all_goals first
      | exact absurd hj (by decide)
      | (simp only [cutPath5, edgeTerm]; first | (norm_num; done) | (norm_num; nlinarith))
  · simp only [cutPath5, edgeTerm]; norm_num; nlinarith

private theorem cutPath5_not_flat {κ : ℝ} (hκ : 1 < κ) :
    ¬ IsFlatPair (cutPath5 κ) (3 : Fin 5) (4 : Fin 5) := by
  intro hf
  let X : Finset (Fin 5) := {2, 3}
  have hXsub : X ⊂ Finset.univ := by decide
  have hXcard : (X ∩ {3, 4}).card = 1 := by decide
  have hle := (isFlatPair_iff.mp hf).2 X hXsub hXcard
  have hmin : 1 + κ ≤ X.inf' (nonempty_of_card_inter_pair_eq_one hXcard)
      (fun x ↦ cutPath5 κ {x}) := by
    refine Finset.le_inf' _ _ fun x hx ↦ ?_
    simp only [X, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;>
      (simp only [cutPath5, edgeTerm]; first | (norm_num; done) | (norm_num; linarith))
  have hXval : cutPath5 κ X = 2 := by
    simp only [X, cutPath5, edgeTerm]
    norm_num
  linarith

end PathFiveFlat

/-! ### Propositions 1, 2, and 3 (`main.tex`, Section 6) -/

section MainPropositions

/-- **Proposition 1** (`main.tex`, Section 6):
for any `α ∉ [-1, 1]`, there exists a finite ground set `Fin n` (`n ≥ 2`), a symmetric submodular
function `f : Finset (Fin n) → ℝ`, and an `α`-ordering `v : Fin n ≃ Fin n` with respect to `f`
such that `(v_{n-1}, v_n)` is not a contractible pair. -/
theorem exists_not_isContractiblePair_of_not_mem_Icc {α : ℝ} (hα : α ∉ Set.Icc (-1 : ℝ) 1) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (f : Finset (Fin n) → ℝ) (v : Fin n ≃ Fin n),
      TauCeti.IsSymmSubmodular f ∧ IsAlphaOrdering α f v ∧
        ¬ IsContractiblePair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  have hcases : 1 < α ∨ α < -1 := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hα
    exact hα.symm
  rcases hcases with hgt1 | hltneg1
  · -- Case 1: α > 1
    set κ : ℝ := 2 / (1 + α)
    have h1p : 0 < 1 + α := by linarith
    have hκpos : 0 < κ := div_pos two_pos h1p
    have hκlt1 : κ < 1 := by
      rw [div_lt_one h1p]
      linarith
    refine ⟨4, by omega, cutGraph4 κ, Equiv.refl (Fin 4),
      isSymmSubmodular_cutGraph4 (le_of_lt hκpos),
      cutGraph4_isAlphaOrdering (by linarith), ?_⟩
    intro hc
    let X : Finset (Fin 4) := {0, 3}
    have hXsub : X ⊂ Finset.univ := by decide
    have hXcard : (X ∩ {2, 3}).card = 1 := by decide
    have hle := (isContractiblePair_iff.mp hc).2 X hXsub hXcard
    have hmin : (1 : ℝ) ≤ (Finset.univ : Finset (Fin 4)).inf' ⟨2, mem_univ 2⟩
        (fun x ↦ cutGraph4 κ {x}) := by
      refine Finset.le_inf' _ _ fun x _ ↦ ?_
      fin_cases x <;>
        (simp only [cutGraph4, edgeTerm]; first | (norm_num; done) | (norm_num; linarith))
    have hXval : cutGraph4 κ X = κ := by
      simp only [X, cutGraph4, edgeTerm]
      norm_num
    linarith
  · by_cases hlt2 : α ≤ -2
    · -- Case 3: α ≤ -2
      exact ⟨5, by omega, cutGraph5 7 4, Equiv.refl (Fin 5),
        isSymmSubmodular_cutGraph5 (by norm_num) (by norm_num),
        cutGraph5_case3_isAlphaOrdering hlt2,
        cutGraph5_not_contractible (by norm_num) (by norm_num)⟩
    · -- Case 2: -2 < α < -1
      have hgt2 : -2 < α := lt_of_not_ge hlt2
      set κ : ℝ := 1 + 2 / (-1 - α)
      have hden : 0 < -1 - α := by linarith
      have hκgt3 : 3 < κ := by
        have h2 : 2 < 2 / (-1 - α) := by
          rw [lt_div_iff₀ hden]
          linarith
        linarith
      exact ⟨5, by omega, cutGraph5 κ κ, Equiv.refl (Fin 5),
        isSymmSubmodular_cutGraph5 (by linarith) (by linarith),
        cutGraph5_case2_isAlphaOrdering hgt2 hltneg1,
        cutGraph5_not_contractible (le_of_lt hκgt3) (le_of_lt hκgt3)⟩

/-- **Proposition 2** (`main.tex`, Section 6):
for any `α ≠ -1`, there exists a finite ground set `Fin n` (`n ≥ 2`), a symmetric submodular
function `f : Finset (Fin n) → ℝ`, and an `α`-ordering `v : Fin n ≃ Fin n` with respect to `f`
such that `(v_{n-1}, v_n)` is not a pendent pair. -/
theorem exists_not_isPendentPair_of_ne_neg_one {α : ℝ} (hα : α ≠ -1) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (f : Finset (Fin n) → ℝ) (v : Fin n ≃ Fin n),
      TauCeti.IsSymmSubmodular f ∧ IsAlphaOrdering α f v ∧
        ¬ IsPendentPair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  by_cases hmem : α ∈ Set.Icc (-1 : ℝ) 1
  · have hgt : -1 < α := lt_of_le_of_ne hmem.1 hα.symm
    set κ : ℝ := 2 / (1 + α)
    have hκpos : 0 < κ := div_pos two_pos (by linarith)
    refine ⟨4, by omega, cutGraph4 κ, Equiv.refl (Fin 4),
      isSymmSubmodular_cutGraph4 (le_of_lt hκpos),
      cutGraph4_isAlphaOrdering hgt, ?_⟩
    intro hp
    let X : Finset (Fin 4) := {0, 3}
    have hXsub : X ⊂ Finset.univ := by decide
    have hXcard : (X ∩ {2, 3}).card = 1 := by decide
    have hle := (isPendentPair_iff.mp hp).2 X hXsub hXcard
    have h3 : (⟨4 - 1, by omega⟩ : Fin 4) = 3 := by decide
    have hle' : cutGraph4 κ {3} ≤ cutGraph4 κ X := by
      simpa only [Equiv.refl_apply, h3] using hle
    have hXval : cutGraph4 κ X = κ := by
      simp only [X, cutGraph4, edgeTerm]; norm_num
    have hv4 : cutGraph4 κ {3} = 1 + κ := by
      simp only [cutGraph4, edgeTerm]; norm_num
    linarith
  · obtain ⟨n, hn, f, v, hf, hv, hnc⟩ := exists_not_isContractiblePair_of_not_mem_Icc hmem
    exact ⟨n, hn, f, v, hf, hv, fun hp ↦ hnc hp.isContractiblePair⟩

/-- **Proposition 3** (`main.tex`, Section 6):
for any `α ≠ 1`, there exists a finite ground set `Fin n` (`n ≥ 2`), a symmetric submodular
function `f : Finset (Fin n) → ℝ`, and an `α`-ordering `v : Fin n ≃ Fin n` with respect to `f`
such that `(v_{n-1}, v_n)` is not a flat pair. -/
theorem exists_not_isFlatPair_of_ne_one {α : ℝ} (hα : α ≠ 1) :
    ∃ (n : ℕ) (hn : 2 ≤ n) (f : Finset (Fin n) → ℝ) (v : Fin n ≃ Fin n),
      TauCeti.IsSymmSubmodular f ∧ IsAlphaOrdering α f v ∧
        ¬ IsFlatPair f (v ⟨n - 2, by omega⟩) (v ⟨n - 1, by omega⟩) := by
  by_cases hmem : α ∈ Set.Icc (-1 : ℝ) 1
  · have hlt : α < 1 := lt_of_le_of_ne hmem.2 hα
    by_cases heq : α = -1
    · subst heq
      exact ⟨5, by omega, cutPath5 2, Equiv.refl (Fin 5),
        isSymmSubmodular_cutPath5 (by norm_num),
        cutPath5_isAlphaOrdering le_rfl (by norm_num) (by norm_num) (by norm_num),
        cutPath5_not_flat (by norm_num)⟩
    · have hgt : -1 < α := lt_of_le_of_ne hmem.1 (Ne.symm heq)
      set κ : ℝ := 2 / (1 + α)
      have h1p : 0 < 1 + α := by linarith
      have hκ1 : 1 < κ := by
        rw [one_lt_div h1p]
        linarith
      have hκ2 : (1 + α) * κ ≤ 2 := le_of_eq (mul_div_cancel₀ 2 (ne_of_gt h1p))
      exact ⟨5, by omega, cutPath5 κ, Equiv.refl (Fin 5),
        isSymmSubmodular_cutPath5 (by linarith),
        cutPath5_isAlphaOrdering hmem.1 hlt hκ1 hκ2,
        cutPath5_not_flat hκ1⟩
  · obtain ⟨n, hn, f, v, hf, hv, hnc⟩ := exists_not_isContractiblePair_of_not_mem_Icc hmem
    exact ⟨n, hn, f, v, hf, hv, fun hf' ↦ hnc hf'.isContractiblePair⟩

end MainPropositions

/-! ### Non-Degenerate Intended-Domain Witnesses -/

section Witnesses

/-- Non-degenerate intended-domain joint witness on `Fin 4`: the weighted graph cut function
`cutGraph4 2` is non-constant symmetric submodular, admits an explicit `0`-ordering (MC-ordering)
`Equiv.refl (Fin 4)` whose last two vertices `(2, 3)` form a contractible pair (and in fact every
`α`-ordering for `α = 0` witnesses Theorem 4 and Corollary 1), while `f {0, 3} = 2` is strictly
between `f {0} = 1` and `f {2} = 3`. -/
theorem witness_nondegenerate_mcOrdering :
    ∃ (f : Finset (Fin 4) → ℝ) (v : Fin 4 ≃ Fin 4),
      TauCeti.IsSymmSubmodular f ∧ IsMCOrdering f v ∧
        IsContractiblePair f (v 2) (v 3) ∧
        f {0} ≠ f {2} ∧ IsNontrivialMinimizer f {0} := by
  refine ⟨cutGraph4 2, Equiv.refl (Fin 4), isSymmSubmodular_cutGraph4 (by norm_num), ?_, ?_, ?_, ?_⟩
  · have hord := cutGraph4_isAlphaOrdering (α := 0) (by norm_num)
    have h2 : (2 : ℝ) / (1 + 0) = 2 := by norm_num
    rw [h2] at hord
    exact isAlphaOrdering_zero_iff.mp hord
  · have hord := cutGraph4_isAlphaOrdering (α := 0) (by norm_num)
    have h2 : (2 : ℝ) / (1 + 0) = 2 := by norm_num
    rw [h2] at hord
    exact isContractiblePair_of_isMCOrdering (by omega)
      (isSymmSubmodular_cutGraph4 (by norm_num)) (isAlphaOrdering_zero_iff.mp hord)
  · simp only [cutGraph4, edgeTerm]; norm_num
  · rw [isNontrivialMinimizer_iff]
    refine ⟨by simp [Cslib.WeightedCut.IsNonTrivialCut], fun X hX ↦ ?_⟩
    have h0 : cutGraph4 2 {0} = 1 := by simp only [cutGraph4, edgeTerm]; norm_num
    rw [h0]
    rcases hX with ⟨hne, hnu⟩
    by_cases h03 : (0 : Fin 4) ∈ X ↔ (3 : Fin 4) ∉ X
    · have ht1 : edgeTerm (0 : Fin 4) 3 1 X = 1 := by simp [edgeTerm, h03]
      have ht2 : 0 ≤ edgeTerm (1 : Fin 4) 2 1 X := by
        simp only [edgeTerm]; split_ifs <;> norm_num
      have ht3 : 0 ≤ edgeTerm (2 : Fin 4) 3 2 X := by
        simp only [edgeTerm]; split_ifs <;> norm_num
      simp only [cutGraph4]
      linarith
    · by_cases h12 : (1 : Fin 4) ∈ X ↔ (2 : Fin 4) ∉ X
      · have ht1 : 0 ≤ edgeTerm (0 : Fin 4) 3 1 X := by
          simp [edgeTerm, h03]
        have ht2 : edgeTerm (1 : Fin 4) 2 1 X = 1 := by simp [edgeTerm, h12]
        have ht3 : 0 ≤ edgeTerm (2 : Fin 4) 3 2 X := by
          simp only [edgeTerm]; split_ifs <;> norm_num
        simp only [cutGraph4]
        linarith
      · have h23 : (2 : Fin 4) ∈ X ↔ (3 : Fin 4) ∉ X := by
          have h03' : (0 : Fin 4) ∈ X ↔ (3 : Fin 4) ∈ X := by tauto
          have h12' : (1 : Fin 4) ∈ X ↔ (2 : Fin 4) ∈ X := by tauto
          by_contra hsame
          have h23' : (2 : Fin 4) ∈ X ↔ (3 : Fin 4) ∈ X := by tauto
          by_cases h3 : (3 : Fin 4) ∈ X
          · apply hnu
            ext x
            fin_cases x <;> simp_all
          · obtain ⟨x, hx⟩ := hne
            fin_cases x <;> simp_all
        have ht1 : 0 ≤ edgeTerm (0 : Fin 4) 3 1 X := by
          simp [edgeTerm, h03]
        have ht2 : 0 ≤ edgeTerm (1 : Fin 4) 2 1 X := by
          simp [edgeTerm, h12]
        have ht3 : edgeTerm (2 : Fin 4) 3 2 X = 2 := by simp [edgeTerm, h23]
        simp only [cutGraph4]
        linarith

end Witnesses

end Papers.arxiv_2605_01473
