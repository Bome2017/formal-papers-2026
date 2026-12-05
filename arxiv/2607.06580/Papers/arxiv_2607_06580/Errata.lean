module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiwo O. Sangodapo, "Picture Fuzzy
   Multigroups", arXiv:2607.06580 (v1), https://arxiv.org/abs/2607.06580. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06580.PictureFuzzySubgroup
public import Papers.arxiv_2607_06580.PictureFuzzyMultiset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Source Statement Counterexamples for `arXiv:2607.06580v1`

This module formalizes concrete, self-contained counterexamples on genuine carriers for four
source statement discrepancies in Taiwo O. Sangodapo, *Picture Fuzzy Multigroups* (`PFMG.tex`,
`arXiv:2607.06580v1`), under standard Lean axioms:

1. **Theorem 2.2(ii), (v), (vii) (`PFMG.tex:154, 157, 159`)** (`counterexample_thm2_2_ii`,
   `counterexample_thm2_2_v`, `counterexample_thm2_2_vii`): explicit `PictureFuzzy.PFS Unit`
   witnesses showing that the slice inclusion in (ii) is reversed, the union inclusion in (v)
   requires $s \le 0$ because $(Q \cup R).\mathrm{neu} = Q.\mathrm{neu} \wedge R.\mathrm{neu}$,
   and the total-universe cut in (vii) is $C_{0,0,1}(Q) = Y$ rather than $C_{1,0,0}(Q) = Y$.
2. **Theorem 3.1(v) as printed (`PFMG.tex:181, 284`)** (`counterexample_thm3_1_v`): on
   `C = Multiplicative (ZMod 3)`, a unit-sum-bounded `PictureFuzzyMultiset C` showing that
   $D \circ D$ need not agree with $D^{-1} \circ D^{-1}$ (the outer inverse in $(D \circ E)^{-1}$
   is omitted in print).
3. **Theorem 3.4 as printed (`PFMG.tex:394–396`)** (`counterexample_thm3_4_printed`): on
   `C = Multiplicative ℤ`, a unit-sum-bounded `PictureFuzzyMultiset C` satisfying the printed
   $g_1 g_2^{-1}$ vs. $g_2^{-1}$ inequalities for all $g_1, g_2 \in C$ (which encode submonoid
   closure rather than subgroup closure) while failing inversion symmetry at
   `Multiplicative.ofAdd 1`.
4. **Theorem 3.5 under the universal-over-$k$ reading of Definition 3.4 (`PFMG.tex:451–456`)**
   (`counterexample_thm3_5_universal_reading`): on `C = Multiplicative (ZMod 2)`, a valid
   variable-length picture fuzzy multigroup whose universal-over-$k$ $(d, r, s, t)$-cut set
   contains `Multiplicative.ofAdd 1` but omits `Multiplicative.ofAdd 0`, hence is not a subgroup.

## Main declarations

- `witnessThm2_2_ii`, `counterexample_thm2_2_ii`.
- `witnessThm2_2_v_left`, `witnessThm2_2_v_right`, `counterexample_thm2_2_v`.
- `witnessThm2_2_vii`, `counterexample_thm2_2_vii`.
- `witnessThm3_1_v`, `counterexample_thm3_1_v`.
- `witnessThm3_4`, `counterexample_thm3_4_printed`.
- `witnessThm3_5`, `universalCutSetThm3_5`, `counterexample_thm3_5_universal_reading`.

## Source correspondence

All references correspond to `PFMG.tex` (`arXiv:2607.06580v1`):

- Theorem 2.2(ii), (v), (vii) (`PFMG.tex:154, 157, 159`, cited from Dutta and Ganju):
  `counterexample_thm2_2_ii`, `counterexample_thm2_2_v`, `counterexample_thm2_2_vii`.
- Theorem 3.1(v) (`PFMG.tex:181, 284`): `counterexample_thm3_1_v`.
- Theorem 3.4 (`PFMG.tex:394–396`): `counterexample_thm3_4_printed`.
- Definition 3.4 and Theorem 3.5 (`PFMG.tex:451–456`): `counterexample_thm3_5_universal_reading`.
-/

public section

namespace Papers.arxiv_2607_06580

section Theorem22Counterexamples

/-- Constant picture fuzzy set on `Unit` with positive grade `0.2`, neutral grade `0.2`, and
negative grade `0.2`, witnessing the failure of Theorem 2.2(ii) (`PFMG.tex:154`). -/
def witnessThm2_2_ii : PictureFuzzy.PFS Unit where
  pos _ := 0.2
  neu _ := 0.2
  neg _ := 0.2
  pos_nonneg _ := by norm_num
  neu_nonneg _ := by norm_num
  neg_nonneg _ := by norm_num
  pos_add_neu_add_neg_le_one _ := by norm_num

/-- **Counterexample to Theorem 2.2(ii) (`PFMG.tex:154`)**: for `Q = witnessThm2_2_ii` with
constant grades `(0.2, 0.2, 0.2)`, we have `0.2 + 0.2 + 0.2 ≤ 1`, yet `()` lies in
`Q.cutSet 0.2 0.2 0.2` and not in `Q.cutSet 0.2 (1 - 0.2 - 0.2) 0.2`. -/
theorem counterexample_thm2_2_ii :
    (0.2 : ℝ) + 0.2 + 0.2 ≤ 1 ∧
      ¬ (witnessThm2_2_ii.cutSet 0.2 0.2 0.2 ⊆
        witnessThm2_2_ii.cutSet 0.2 (1 - 0.2 - 0.2) 0.2) := by
  refine ⟨by norm_num, fun hsub ↦ ?_⟩
  have hmem : () ∈ witnessThm2_2_ii.cutSet 0.2 0.2 0.2 := by
    rw [PictureFuzzy.PFS.mem_cutSet]
    dsimp only [witnessThm2_2_ii]
    norm_num
  have hmem' := hsub hmem
  rw [PictureFuzzy.PFS.mem_cutSet] at hmem'
  dsimp only [witnessThm2_2_ii] at hmem'
  linarith [hmem'.2.1]

/-- First constant picture fuzzy set on `Unit` with grades `(0.5, 0.4, 0.1)` for
`counterexample_thm2_2_v`. -/
def witnessThm2_2_v_left : PictureFuzzy.PFS Unit where
  pos _ := 0.5
  neu _ := 0.4
  neg _ := 0.1
  pos_nonneg _ := by norm_num
  neu_nonneg _ := by norm_num
  neg_nonneg _ := by norm_num
  pos_add_neu_add_neg_le_one _ := by norm_num

/-- Second constant picture fuzzy set on `Unit` with grades `(0.5, 0.1, 0.1)` for
`counterexample_thm2_2_v`. -/
def witnessThm2_2_v_right : PictureFuzzy.PFS Unit where
  pos _ := 0.5
  neu _ := 0.1
  neg _ := 0.1
  pos_nonneg _ := by norm_num
  neu_nonneg _ := by norm_num
  neg_nonneg _ := by norm_num
  pos_add_neu_add_neg_le_one _ := by norm_num

/-- **Counterexample to Theorem 2.2(v) (`PFMG.tex:157`)**: without `s ≤ 0`, the union cut set
`(Q.union R).cutSet 0.5 0.4 0.1` fails to contain `Q.cutSet 0.5 0.4 0.1 ∪ R.cutSet 0.5 0.4 0.1`
because `(Q.union R).neu () = min 0.4 0.1 = 0.1 < 0.4`. -/
theorem counterexample_thm2_2_v :
    ¬ (witnessThm2_2_v_left.cutSet 0.5 0.4 0.1 ∪ witnessThm2_2_v_right.cutSet 0.5 0.4 0.1 ⊆
      (witnessThm2_2_v_left.union witnessThm2_2_v_right).cutSet 0.5 0.4 0.1) := by
  intro hsub
  have hmemL : () ∈ witnessThm2_2_v_left.cutSet 0.5 0.4 0.1 := by
    rw [PictureFuzzy.PFS.mem_cutSet]
    dsimp only [witnessThm2_2_v_left]
    norm_num
  have hmemU := hsub (Or.inl hmemL)
  rw [PictureFuzzy.PFS.mem_cutSet, PictureFuzzy.PFS.neu_union] at hmemU
  dsimp only [witnessThm2_2_v_left, witnessThm2_2_v_right] at hmemU
  linarith [hmemU.2.1, min_le_right (0.4 : ℝ) 0.1]

/-- Constant picture fuzzy set on `Unit` with grades `(0.5, 0, 0)`, witnessing the failure of
Theorem 2.2(vii) (`PFMG.tex:159`). -/
def witnessThm2_2_vii : PictureFuzzy.PFS Unit where
  pos _ := 0.5
  neu _ := 0
  neg _ := 0
  pos_nonneg _ := by norm_num
  neu_nonneg _ := le_rfl
  neg_nonneg _ := le_rfl
  pos_add_neu_add_neg_le_one _ := by norm_num

/-- **Counterexample to Theorem 2.2(vii) (`PFMG.tex:159`)**: for `Q = witnessThm2_2_vii` with
constant grades `(0.5, 0, 0)`, `Q.cutSet 1 0 0` is empty and hence unequal to `Set.univ`. -/
theorem counterexample_thm2_2_vii :
    witnessThm2_2_vii.cutSet 1 0 0 ≠ Set.univ := by
  intro huniv
  have hmem : () ∈ witnessThm2_2_vii.cutSet 1 0 0 := by
    rw [huniv]
    trivial
  rw [PictureFuzzy.PFS.mem_cutSet] at hmem
  dsimp only [witnessThm2_2_vii] at hmem
  norm_num at hmem

end Theorem22Counterexamples

section Theorem31vCounterexample

/-- Unit-sum-bounded picture fuzzy multiset on `Multiplicative (ZMod 3)` assigning the length-`1`
grade `(1, 0, 0)` at `Multiplicative.ofAdd (1 : ZMod 3)` and `[]` elsewhere. -/
def witnessThm3_1_v : PictureFuzzyMultiset (Multiplicative (ZMod 3)) where
  pos g := if g = Multiplicative.ofAdd (1 : ZMod 3) then [1] else []
  neu g := if g = Multiplicative.ofAdd (1 : ZMod 3) then [0] else []
  neg g := if g = Multiplicative.ofAdd (1 : ZMod 3) then [0] else []
  pos_length_eq g := by split_ifs <;> rfl
  neg_length_eq g := by split_ifs <;> rfl
  bound := 1
  neu_length_le g := by split_ifs <;> simp

private lemma witnessThm3_1_v_posCount (g : Multiplicative (ZMod 3)) (k : ℕ) :
    witnessThm3_1_v.posCount g k =
      if g = Multiplicative.ofAdd (1 : ZMod 3) ∧ k = 0 then 1 else 0 := by
  rw [PictureFuzzyMultiset.posCount_def]
  dsimp only [witnessThm3_1_v]
  by_cases hg : g = Multiplicative.ofAdd (1 : ZMod 3)
  · subst hg
    rcases k with _ | k <;> simp
  · simp [hg]

private lemma witnessThm3_1_v_neuCount (g : Multiplicative (ZMod 3)) (k : ℕ) :
    witnessThm3_1_v.neuCount g k = 0 := by
  rw [PictureFuzzyMultiset.neuCount_def]
  dsimp only [witnessThm3_1_v]
  by_cases hg : g = Multiplicative.ofAdd (1 : ZMod 3)
  · subst hg
    rcases k with _ | k <;> simp
  · simp [hg]

private lemma witnessThm3_1_v_negCount (g : Multiplicative (ZMod 3)) (k : ℕ) :
    witnessThm3_1_v.negCount g k = 0 := by
  rw [PictureFuzzyMultiset.negCount_def]
  dsimp only [witnessThm3_1_v]
  by_cases hg : g = Multiplicative.ofAdd (1 : ZMod 3)
  · subst hg
    rcases k with _ | k <;> simp
  · simp [hg]

/-- **Counterexample to Theorem 3.1(v) as printed (`PFMG.tex:181, 284`)**: on
`C = Multiplicative (ZMod 3)`, `witnessThm3_1_v` satisfies `IsUnitSumBounded`, yet
`D.comp D` has positive count `1` at `(Multiplicative.ofAdd 2, 0)` while `D.inv.comp D.inv` has
positive count `0` there. -/
theorem counterexample_thm3_1_v :
    witnessThm3_1_v.IsUnitSumBounded ∧
      ¬ ((witnessThm3_1_v.comp witnessThm3_1_v).CountEq
        (witnessThm3_1_v.inv.comp witnessThm3_1_v.inv)) := by
  refine ⟨?_, fun hceq ↦ ?_⟩
  · rw [PictureFuzzyMultiset.isUnitSumBounded_iff]
    intro g k
    rw [witnessThm3_1_v_posCount, witnessThm3_1_v_neuCount, witnessThm3_1_v_negCount]
    split_ifs <;> norm_num
  · set a₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
    set a₂ : Multiplicative (ZMod 3) := Multiplicative.ofAdd (2 : ZMod 3)
    have hcomp_pos :
        (witnessThm3_1_v.comp witnessThm3_1_v).posCount a₂ 0 = 1 := by
      rw [PictureFuzzyMultiset.posCount_comp_left]
      apply le_antisymm
      · refine ciSup_le fun g₂ ↦ ?_
        exact (min_le_left _ _).trans (witnessThm3_1_v.posCount_le_one g₂ 0)
      · have hbdd : BddAbove (Set.range fun g₂ : Multiplicative (ZMod 3) ↦
            min (witnessThm3_1_v.posCount g₂ 0)
              (witnessThm3_1_v.posCount (g₂⁻¹ * a₂) 0)) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨g₂, rfl⟩
          exact (min_le_left _ _).trans (witnessThm3_1_v.posCount_le_one g₂ 0)
        have hterm : min (witnessThm3_1_v.posCount a₁ 0)
            (witnessThm3_1_v.posCount (a₁⁻¹ * a₂) 0) = 1 := by
          have ha : a₁⁻¹ * a₂ = a₁ := by
            dsimp only [a₁, a₂]
            rw [← ofAdd_neg, ← ofAdd_add]
            decide
          rw [ha, witnessThm3_1_v_posCount]
          simp [a₁]
        rw [← hterm]
        exact le_ciSup hbdd a₁
    have hinv_pos :
        (witnessThm3_1_v.inv.comp witnessThm3_1_v.inv).posCount a₂ 0 = 0 := by
      rw [(witnessThm3_1_v.inv).posCount_comp_left witnessThm3_1_v.inv a₂ 0]
      have hzero : ∀ g₂ : Multiplicative (ZMod 3),
          min (witnessThm3_1_v.inv.posCount g₂ 0)
            (witnessThm3_1_v.inv.posCount (g₂⁻¹ * a₂) 0) = 0 := by
        intro g₂
        rw [PictureFuzzyMultiset.posCount_inv, witnessThm3_1_v_posCount,
          PictureFuzzyMultiset.posCount_inv, witnessThm3_1_v_posCount]
        by_cases h1 : g₂⁻¹ = a₁
        · have h2 : (a₁ * a₂)⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 3) := by
            dsimp only [a₁, a₂]
            rw [← ofAdd_add, ← ofAdd_neg]
            decide
          rw [h1]
          simp only [h2, false_and, ↓reduceIte]
          split_ifs <;> norm_num
        · have h1' : g₂⁻¹ ≠ Multiplicative.ofAdd (1 : ZMod 3) := h1
          simp only [h1', false_and, ↓reduceIte]
          split_ifs <;> norm_num
      simp only [hzero, ciSup_const]
    rw [PictureFuzzyMultiset.countEq_iff] at hceq
    have heq := (hceq a₂ 0).1
    rw [hcomp_pos, hinv_pos] at heq
    norm_num at heq

end Theorem31vCounterexample

section Theorem34Counterexample

/-- Unit-sum-bounded picture fuzzy multiset on `Multiplicative ℤ` assigning length-`1` grades
`(1, 0, 0)` to `Multiplicative.ofAdd n` for `0 ≤ n` and `(0, 0, 1)` for `n < 0`. -/
def witnessThm3_4 : PictureFuzzyMultiset (Multiplicative ℤ) where
  pos g := if 0 ≤ Multiplicative.toAdd g then [1] else [0]
  neu _ := [0]
  neg g := if 0 ≤ Multiplicative.toAdd g then [0] else [1]
  pos_length_eq g := by split_ifs <;> rfl
  neg_length_eq g := by split_ifs <;> rfl
  bound := 1
  neu_length_le _ := le_rfl

private lemma witnessThm3_4_posCount (g : Multiplicative ℤ) (k : ℕ) :
    witnessThm3_4.posCount g k = if k = 0 ∧ 0 ≤ Multiplicative.toAdd g then 1 else 0 := by
  rcases k with _ | k <;> by_cases h : 0 ≤ Multiplicative.toAdd g <;>
    simp [PictureFuzzyMultiset.posCount_def, witnessThm3_4, h]

private lemma witnessThm3_4_neuCount (g : Multiplicative ℤ) (k : ℕ) :
    witnessThm3_4.neuCount g k = 0 := by
  rcases k with _ | k <;> simp [PictureFuzzyMultiset.neuCount_def, witnessThm3_4]

private lemma witnessThm3_4_negCount (g : Multiplicative ℤ) (k : ℕ) :
    witnessThm3_4.negCount g k = if k = 0 ∧ Multiplicative.toAdd g < 0 then 1 else 0 := by
  rcases k with _ | k <;> by_cases h : 0 ≤ Multiplicative.toAdd g
  · have hnot : ¬ Multiplicative.toAdd g < 0 := not_lt.mpr h
    simp [PictureFuzzyMultiset.negCount_def, witnessThm3_4, h, hnot]
  · have hlt : Multiplicative.toAdd g < 0 := lt_of_not_ge h
    simp [PictureFuzzyMultiset.negCount_def, witnessThm3_4, h, hlt]
  · simp [PictureFuzzyMultiset.negCount_def, witnessThm3_4, h]
  · simp [PictureFuzzyMultiset.negCount_def, witnessThm3_4, h]

/-- **Counterexample to Theorem 3.4 as printed (`PFMG.tex:394–396`)**: on `C = Multiplicative ℤ`,
`witnessThm3_4` satisfies `IsUnitSumBounded` and all three printed `g₁ * g₂⁻¹` vs. `g₂⁻¹`
inequalities for every `g₁, g₂ : Multiplicative ℤ` and `k : ℕ`, yet fails the inversion axiom
`PCM_D(g⁻¹) ≥ PCM_D(g)` at `g = Multiplicative.ofAdd 1` and `k = 0`. -/
theorem counterexample_thm3_4_printed :
    witnessThm3_4.IsUnitSumBounded ∧
      (∀ g₁ g₂ : Multiplicative ℤ, ∀ k : ℕ,
        min (witnessThm3_4.posCount g₁ k) (witnessThm3_4.posCount g₂⁻¹ k) ≤
          witnessThm3_4.posCount (g₁ * g₂⁻¹) k ∧
        min (witnessThm3_4.neuCount g₁ k) (witnessThm3_4.neuCount g₂⁻¹ k) ≤
          witnessThm3_4.neuCount (g₁ * g₂⁻¹) k ∧
        witnessThm3_4.negCount (g₁ * g₂⁻¹) k ≤
          max (witnessThm3_4.negCount g₁ k) (witnessThm3_4.negCount g₂⁻¹ k)) ∧
      ¬ (witnessThm3_4.posCount (Multiplicative.ofAdd 1) 0 ≤
        witnessThm3_4.posCount (Multiplicative.ofAdd 1)⁻¹ 0) := by
  refine ⟨?_, fun g₁ g₂ k ↦ ?_, ?_⟩
  · rw [PictureFuzzyMultiset.isUnitSumBounded_iff]
    intro g k
    rw [witnessThm3_4_posCount, witnessThm3_4_neuCount, witnessThm3_4_negCount]
    split_ifs with h1 h2
    · exact absurd h2.2 (not_lt.mpr h1.2)
    · norm_num
    · norm_num
    · norm_num
  · rcases k with _ | k
    · refine ⟨?_, by simp [witnessThm3_4_neuCount], ?_⟩
      · by_cases h1 : 0 ≤ Multiplicative.toAdd g₁
        · by_cases h2 : 0 ≤ Multiplicative.toAdd g₂⁻¹
          · have h12 : 0 ≤ Multiplicative.toAdd (g₁ * g₂⁻¹) := by
              rw [toAdd_mul]
              exact add_nonneg h1 h2
            rw [witnessThm3_4_posCount, witnessThm3_4_posCount, witnessThm3_4_posCount]
            simp only [true_and, h1, h2, h12, ↓reduceIte, min_self, le_rfl]
          · rw [witnessThm3_4_posCount g₂⁻¹ 0]
            simp only [true_and, h2, ↓reduceIte]
            exact (min_le_right _ 0).trans (witnessThm3_4.posCount_nonneg (g₁ * g₂⁻¹) 0)
        · rw [witnessThm3_4_posCount g₁ 0]
          simp only [true_and, h1, ↓reduceIte]
          exact (min_le_left 0 _).trans (witnessThm3_4.posCount_nonneg (g₁ * g₂⁻¹) 0)
      · by_cases h1 : 0 ≤ Multiplicative.toAdd g₁
        · by_cases h2 : 0 ≤ Multiplicative.toAdd g₂⁻¹
          · have h12 : 0 ≤ Multiplicative.toAdd (g₁ * g₂⁻¹) := by
              rw [toAdd_mul]
              exact add_nonneg h1 h2
            have hnot1 : ¬ Multiplicative.toAdd g₁ < 0 := not_lt.mpr h1
            have hnot2 : ¬ Multiplicative.toAdd g₂⁻¹ < 0 := not_lt.mpr h2
            have hnot12 : ¬ Multiplicative.toAdd (g₁ * g₂⁻¹) < 0 := not_lt.mpr h12
            rw [witnessThm3_4_negCount, witnessThm3_4_negCount, witnessThm3_4_negCount]
            simp only [true_and, hnot1, hnot2, hnot12, ↓reduceIte, max_self, le_rfl]
          · have hlt2 : Multiplicative.toAdd g₂⁻¹ < 0 := lt_of_not_ge h2
            have hle := witnessThm3_4.negCount_le_one (g₁ * g₂⁻¹) 0
            rw [witnessThm3_4_negCount g₂⁻¹ 0]
            simp only [true_and, hlt2, ↓reduceIte]
            exact hle.trans (le_max_right _ _)
        · have hlt1 : Multiplicative.toAdd g₁ < 0 := lt_of_not_ge h1
          have hle := witnessThm3_4.negCount_le_one (g₁ * g₂⁻¹) 0
          rw [witnessThm3_4_negCount g₁ 0]
          simp only [true_and, hlt1, ↓reduceIte]
          exact hle.trans (le_max_left _ _)
    · simp [witnessThm3_4_posCount, witnessThm3_4_neuCount, witnessThm3_4_negCount]
  · simp only [witnessThm3_4_posCount, toAdd_inv, toAdd_ofAdd]
    norm_num

end Theorem34Counterexample

section Theorem35Counterexample

private def u08 : unitInterval := ⟨0.8, by norm_num, by norm_num⟩
private def u02 : unitInterval := ⟨0.2, by norm_num, by norm_num⟩
private def u01 : unitInterval := ⟨0.1, by norm_num, by norm_num⟩

/-- Variable-length picture fuzzy multigroup on `Multiplicative (ZMod 2)` with length-`2`
grades `[(0.8, 0.2, 0.0), (0.1, 0.0, 0.0)]` at `Multiplicative.ofAdd 0` and length-`1` grades
`[(0.8, 0.2, 0.0)]` at `Multiplicative.ofAdd 1`. -/
def witnessThm3_5 : PictureFuzzyMultiset (Multiplicative (ZMod 2)) where
  pos g := if g = Multiplicative.ofAdd (0 : ZMod 2) then [u08, u01] else [u08]
  neu g := if g = Multiplicative.ofAdd (0 : ZMod 2) then [u02, 0] else [u02]
  neg g := if g = Multiplicative.ofAdd (0 : ZMod 2) then [0, 0] else [0]
  pos_length_eq g := by split_ifs <;> rfl
  neg_length_eq g := by split_ifs <;> rfl
  bound := 2
  neu_length_le g := by split_ifs <;> simp

private lemma zmod2_mul_cases (g : Multiplicative (ZMod 2)) :
    g = Multiplicative.ofAdd (0 : ZMod 2) ∨ g = Multiplicative.ofAdd (1 : ZMod 2) := by
  generalize hx : Multiplicative.toAdd g = x
  have h01 : x = 0 ∨ x = 1 := by
    fin_cases x
    · left; rfl
    · right; rfl
  rcases h01 with rfl | rfl
  · left; exact Multiplicative.toAdd.injective hx
  · right; exact Multiplicative.toAdd.injective hx

private lemma zmod2_mul_inv_self (g : Multiplicative (ZMod 2)) : g⁻¹ = g := by
  rcases zmod2_mul_cases g with rfl | rfl <;> decide

private lemma witnessThm3_5_countLen_zero :
    witnessThm3_5.countLen (Multiplicative.ofAdd (0 : ZMod 2)) = 2 := by
  rw [PictureFuzzyMultiset.countLen_def]
  simp [witnessThm3_5]

private lemma witnessThm3_5_countLen_one :
    witnessThm3_5.countLen (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
  rw [PictureFuzzyMultiset.countLen_def]
  simp [witnessThm3_5]

private lemma witnessThm3_5_grades (g : Multiplicative (ZMod 2)) (k : ℕ) :
    (k = 0 ∧ witnessThm3_5.posCount g k = 0.8 ∧ witnessThm3_5.neuCount g k = 0.2 ∧
      witnessThm3_5.negCount g k = 0) ∨
    (k = 1 ∧ g = Multiplicative.ofAdd (0 : ZMod 2) ∧ witnessThm3_5.posCount g k = 0.1 ∧
      witnessThm3_5.neuCount g k = 0 ∧ witnessThm3_5.negCount g k = 0) ∨
    (k = 1 ∧ g ≠ Multiplicative.ofAdd (0 : ZMod 2) ∧ witnessThm3_5.posCount g k = 0 ∧
      witnessThm3_5.neuCount g k = 0 ∧ witnessThm3_5.negCount g k = 0) ∨
    (2 ≤ k ∧ witnessThm3_5.posCount g k = 0 ∧ witnessThm3_5.neuCount g k = 0 ∧
      witnessThm3_5.negCount g k = 0) := by
  rw [PictureFuzzyMultiset.posCount_def, PictureFuzzyMultiset.neuCount_def,
    PictureFuzzyMultiset.negCount_def]
  dsimp only [witnessThm3_5, u08, u02, u01]
  rcases zmod2_mul_cases g with rfl | rfl
  · rcases k with _ | _ | k
    · left; simp
    · right; left; simp
    · right; right; right; simp
  · rcases k with _ | _ | k
    · left; simp
    · right; right; left; simp
    · right; right; right; simp

/-- The universal-over-`k` `(d, r, s, t)`-cut set of `witnessThm3_5` at parameters
`(d, r, s, t) = (1, 0.5, 0.1, 0.2)` under the literal reading of Definition 3.4 (`PFMG.tex:451`). -/
def universalCutSetThm3_5 : Set (Multiplicative (ZMod 2)) :=
  {c | 1 ≤ witnessThm3_5.countLen c ∧
    ∀ k, 1 ≤ k + 1 → k < witnessThm3_5.countLen c →
      (0.5 : ℝ) ≤ witnessThm3_5.posCount c k ∧
        (0.1 : ℝ) ≤ witnessThm3_5.neuCount c k ∧
        witnessThm3_5.negCount c k ≤ 0.2}

/-- **Counterexample to Theorem 3.5 (`PFMG.tex:454–456`) under the universal-over-`k` reading of
Definition 3.4 (`PFMG.tex:451`)**: `witnessThm3_5` is a unit-sum-bounded variable-length
picture fuzzy multigroup on `Multiplicative (ZMod 2)` satisfying all six PFMG axioms, yet its
universal-over-`k` cut set `universalCutSetThm3_5` contains `Multiplicative.ofAdd 1` while
omitting `Multiplicative.ofAdd 1 * (Multiplicative.ofAdd 1)⁻¹ = Multiplicative.ofAdd 0`, and
therefore cannot be the underlying set of any subgroup. -/
theorem counterexample_thm3_5_universal_reading :
    witnessThm3_5.IsUnitSumBounded ∧
      (∀ g₁ g₂ : Multiplicative (ZMod 2), ∀ k : ℕ,
        min (witnessThm3_5.posCount g₁ k) (witnessThm3_5.posCount g₂ k) ≤
          witnessThm3_5.posCount (g₁ * g₂) k ∧
        witnessThm3_5.posCount g₁ k ≤ witnessThm3_5.posCount g₁⁻¹ k ∧
        min (witnessThm3_5.neuCount g₁ k) (witnessThm3_5.neuCount g₂ k) ≤
          witnessThm3_5.neuCount (g₁ * g₂) k ∧
        witnessThm3_5.neuCount g₁ k ≤ witnessThm3_5.neuCount g₁⁻¹ k ∧
        witnessThm3_5.negCount (g₁ * g₂) k ≤
          max (witnessThm3_5.negCount g₁ k) (witnessThm3_5.negCount g₂ k) ∧
        witnessThm3_5.negCount g₁⁻¹ k ≤ witnessThm3_5.negCount g₁ k) ∧
      Multiplicative.ofAdd (1 : ZMod 2) ∈ universalCutSetThm3_5 ∧
      Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ =
        Multiplicative.ofAdd (0 : ZMod 2) ∧
      Multiplicative.ofAdd (0 : ZMod 2) ∉ universalCutSetThm3_5 ∧
      ¬ ∃ H : Subgroup (Multiplicative (ZMod 2)),
        (H : Set (Multiplicative (ZMod 2))) = universalCutSetThm3_5 := by
  have hunit : witnessThm3_5.IsUnitSumBounded := by
    rw [PictureFuzzyMultiset.isUnitSumBounded_iff]
    intro g k
    rcases witnessThm3_5_grades g k with ⟨_, hp, hn, hg⟩ | ⟨_, _, hp, hn, hg⟩ |
      ⟨_, _, hp, hn, hg⟩ | ⟨_, hp, hn, hg⟩ <;> linarith
  have hpfmg : ∀ g₁ g₂ : Multiplicative (ZMod 2), ∀ k : ℕ,
      min (witnessThm3_5.posCount g₁ k) (witnessThm3_5.posCount g₂ k) ≤
        witnessThm3_5.posCount (g₁ * g₂) k ∧
      witnessThm3_5.posCount g₁ k ≤ witnessThm3_5.posCount g₁⁻¹ k ∧
      min (witnessThm3_5.neuCount g₁ k) (witnessThm3_5.neuCount g₂ k) ≤
        witnessThm3_5.neuCount (g₁ * g₂) k ∧
      witnessThm3_5.neuCount g₁ k ≤ witnessThm3_5.neuCount g₁⁻¹ k ∧
      witnessThm3_5.negCount (g₁ * g₂) k ≤
        max (witnessThm3_5.negCount g₁ k) (witnessThm3_5.negCount g₂ k) ∧
      witnessThm3_5.negCount g₁⁻¹ k ≤ witnessThm3_5.negCount g₁ k := by
    intro g₁ g₂ k
    have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) =
        Multiplicative.ofAdd (0 : ZMod 2) := by
      rw [← ofAdd_add]
      decide
    refine ⟨?_, by rw [zmod2_mul_inv_self], ?_, by rw [zmod2_mul_inv_self], ?_,
      by rw [zmod2_mul_inv_self]⟩
    · rcases zmod2_mul_cases g₁ with rfl | rfl <;>
        rcases zmod2_mul_cases g₂ with rfl | rfl <;>
        rcases k with _ | _ | k <;>
        simp [PictureFuzzyMultiset.posCount_def, witnessThm3_5, u08, u01, h11];
        norm_num
    · rcases zmod2_mul_cases g₁ with rfl | rfl <;>
        rcases zmod2_mul_cases g₂ with rfl | rfl <;>
        rcases k with _ | k <;>
        simp [PictureFuzzyMultiset.neuCount_def, witnessThm3_5, u02, h11]
    · rcases zmod2_mul_cases g₁ with rfl | rfl <;>
        rcases zmod2_mul_cases g₂ with rfl | rfl <;>
        rcases k with _ | k <;>
        simp [PictureFuzzyMultiset.negCount_def, witnessThm3_5, h11]
  have hmem1 : Multiplicative.ofAdd (1 : ZMod 2) ∈ universalCutSetThm3_5 := by
    refine ⟨by rw [witnessThm3_5_countLen_one], fun k _ hk ↦ ?_⟩
    rw [witnessThm3_5_countLen_one] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    rcases witnessThm3_5_grades (Multiplicative.ofAdd (1 : ZMod 2)) 0 with
      ⟨_, hp, hn, hg⟩ | h | h | h
    · refine ⟨by linarith, by linarith, by linarith⟩
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by omega)
  have hmul : Multiplicative.ofAdd (1 : ZMod 2) * (Multiplicative.ofAdd (1 : ZMod 2))⁻¹ =
      Multiplicative.ofAdd (0 : ZMod 2) := by
    rw [← ofAdd_neg, ← ofAdd_add]
    decide
  have hnotMem0 : Multiplicative.ofAdd (0 : ZMod 2) ∉ universalCutSetThm3_5 := by
    intro hmem
    have h1 := hmem.2 1 (by omega) (by rw [witnessThm3_5_countLen_zero]; omega)
    rcases witnessThm3_5_grades (Multiplicative.ofAdd (0 : ZMod 2)) 1 with
      h | ⟨_, _, hp, _, _⟩ | ⟨_, hne, _, _, _⟩ | h
    · exact absurd h.1 (by omega)
    · linarith [h1.1]
    · exact absurd rfl hne
    · exact absurd h.1 (by omega)
  refine ⟨hunit, hpfmg, hmem1, hmul, hnotMem0, ?_⟩
  rintro ⟨H, hH⟩
  have ha : Multiplicative.ofAdd (1 : ZMod 2) ∈ H := by
    change Multiplicative.ofAdd (1 : ZMod 2) ∈ (H : Set (Multiplicative (ZMod 2)))
    rw [hH]
    exact hmem1
  have ha0 : Multiplicative.ofAdd (0 : ZMod 2) ∈ (H : Set (Multiplicative (ZMod 2))) := by
    rw [← hmul]
    exact H.mul_mem ha (H.inv_mem ha)
  rw [hH] at ha0
  exact hnotMem0 ha0

end Theorem35Counterexample

end Papers.arxiv_2607_06580
