module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02267.CycleSmallCases
public import Papers.arxiv_2604_02267.CycleGapBounds
public import Papers.arxiv_2604_02267.PathColoring

/-!
# Characterization of $\chi_S$-Critical Cycles in $\mathcal{S}_{1,2,s_3,s_4}$ ($s_3, s_4 \in \{4, 5,
6\}$)

Formalization under standard Lean axioms of Theorem 4.1 (`\label{thm-4.1}`) and the supporting
Table 1 (`\label{tab:smallcases}`) cycle evaluations from Section 4 of
*S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`).

## Main declarations

* `thm_4_1_i`: characterization of $\chi_S$-critical cycles for `S ∈ InS4 1 2 4 4`
  (`n ∈ {3, 5, 6, 7, 9}`).
* `thm_4_1_ii`: characterization of $\chi_S$-critical cycles for `S ∈ InS4Bar3 1 2 4 5`
  (`n ∈ {3, 5, 6, 7, 9, 10, 11, 17}`).
* `thm_4_1_iii`: characterization of $\chi_S$-critical cycles for `S ∈ InS4Bar3 1 2 4 6`
  (`n ∈ {3, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 25, 26, 27, 33, 34, 41}`).
* `thm_4_1`: unified three-part statement combining `thm_4_1_i`, `thm_4_1_ii`, and `thm_4_1_iii`.

## Source correspondence

Corresponds to Theorem 4.1 (`\label{thm-4.1}`, lines 377–437) and Table 1
(`\label{tab:smallcases}`, lines 400–433) of `S-critical-A.tex`
(`arXiv:2604.02267`).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Block-Concatenation `4`-Colorings -/

section BlockConstructions

private def blkA : List (Fin 4) := [0, 1, 0, 2, 0, 1, 0, 3]
private def blkB : List (Fin 4) := [0, 1, 0, 2, 0, 1, 3]
private def blkC : List (Fin 4) := [0, 1, 0, 2, 0, 3]
private def blkD : List (Fin 4) := [0, 1, 0, 2, 3]

private def b4 : Fin 4 → ℕ := fun c ↦ if c = 0 then 1 else if c = 1 then 2 else 4
private def b5 : Fin 4 → ℕ := fun c ↦ if c = 0 then 1 else if c = 1 then 2 else 5
private def b6 : Fin 4 → ℕ := fun c ↦ if c = 0 then 1 else if c = 1 then 2 else 6

private lemma length_flatten_replicate {α : Type*} (k : ℕ) (X : List α) :
    (List.replicate k X).flatten.length = k * X.length := by
  simp [List.length_flatten, List.map_replicate]

private lemma isSPackingColorable_cycleGraph_four_of_block_list {S : PackingSequence}
    (b : Fin 4 → ℕ) (hb : ∀ c : Fin 4, S c.val ≤ b c)
    (bs : List (List (Fin 4))) (hbs : 2 ≤ bs.length)
    (hblen : ∀ B ∈ bs, ∀ c : Fin 4, b c < B.length)
    (hint : ∀ B ∈ bs, BlockInternalOK b B)
    (hpair : ∀ B₁ ∈ bs, ∀ B₂ ∈ bs, BlockPairOK b B₁ B₂) :
    (cycleGraph bs.flatten.length).IsSPackingColorable S 4 := by
  rw [isSPackingColorable_iff]
  refine ⟨wordColor bs.flatten, isSPackingColoring_cycleGraph_of_blocks b bs hbs
    (fun c ↦ Or.inl ⟨hb c, fun B hB ↦ hblen B hB c⟩) hint
    (fun r ↦ hpair _ (List.getElem_mem r.isLt) _ (List.getElem_mem (Nat.mod_lt _ (by omega))))⟩

private lemma isSPackingColorable_cycleGraph_eight_of_le {S : PackingSequence}
    (hS0 : S 0 ≤ 1) (hS1 : S 1 ≤ 2) (hS2 : S 2 ≤ 6) (hS3 : S 3 ≤ 6) :
    (cycleGraph 8).IsSPackingColorable S 4 := by
  rw [isSPackingColorable_iff]
  refine ⟨wordColor blkA, isSPackingColoring_cycleGraph_of_list_le b6 blkA
    (fun c ↦ Or.inl ?_) (by decide)⟩
  fin_cases c <;> simp [b6] <;> omega

private lemma isSPackingColorable_cycleGraph_blocks_b6 {S : PackingSequence}
    (hS0 : S 0 ≤ 1) (hS1 : S 1 ≤ 2) (hS2 : S 2 ≤ 6) (hS3 : S 3 ≤ 6)
    {a b : ℕ} (hab : 2 ≤ a + b) :
    (cycleGraph (7 * a + 8 * b)).IsSPackingColorable S 4 := by
  let bs := List.replicate a blkB ++ List.replicate b blkA
  have hlen : bs.flatten.length = 7 * a + 8 * b := by
    simp only [bs, List.flatten_append, List.length_append, length_flatten_replicate]
    change a * 7 + b * 8 = 7 * a + 8 * b
    omega
  rw [← hlen]
  have hmem : ∀ B ∈ bs, B = blkB ∨ B = blkA := by
    intro B hB
    simp only [bs, List.mem_append, List.mem_replicate] at hB
    rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  refine isSPackingColorable_cycleGraph_four_of_block_list b6 ?_ bs ?_ ?_ ?_ ?_
  · intro c; fin_cases c <;> simp [b6] <;> omega
  · simp only [bs, List.length_append, List.length_replicate]; omega
  · intro B hB c
    rcases hmem B hB with rfl | rfl <;> fin_cases c <;> decide
  · intro B hB
    rcases hmem B hB with rfl | rfl <;> decide
  · intro B₁ hB₁ B₂ hB₂
    rcases hmem B₁ hB₁ with rfl | rfl <;> rcases hmem B₂ hB₂ with rfl | rfl <;> decide

private lemma isSPackingColorable_cycleGraph_blocks_b5 {S : PackingSequence}
    (hS0 : S 0 ≤ 1) (hS1 : S 1 ≤ 2) (hS2 : S 2 ≤ 5) (hS3 : S 3 ≤ 5)
    {a b c : ℕ} (habc : 2 ≤ a + b + c) :
    (cycleGraph (6 * a + 7 * b + 8 * c)).IsSPackingColorable S 4 := by
  let bs := List.replicate a blkC ++ (List.replicate b blkB ++ List.replicate c blkA)
  have hlen : bs.flatten.length = 6 * a + 7 * b + 8 * c := by
    simp only [bs, List.flatten_append, List.length_append, length_flatten_replicate]
    change a * 6 + (b * 7 + c * 8) = 6 * a + 7 * b + 8 * c
    omega
  rw [← hlen]
  have hmem : ∀ B ∈ bs, B = blkC ∨ B = blkB ∨ B = blkA := by
    intro B hB
    simp only [bs, List.mem_append, List.mem_replicate] at hB
    rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  refine isSPackingColorable_cycleGraph_four_of_block_list b5 ?_ bs ?_ ?_ ?_ ?_
  · intro col; fin_cases col <;> simp [b5] <;> omega
  · simp only [bs, List.length_append, List.length_replicate]; omega
  · intro B hB col
    rcases hmem B hB with rfl | rfl | rfl <;> fin_cases col <;> decide
  · intro B hB
    rcases hmem B hB with rfl | rfl | rfl <;> decide
  · intro B₁ hB₁ B₂ hB₂
    rcases hmem B₁ hB₁ with rfl | rfl | rfl <;>
      rcases hmem B₂ hB₂ with rfl | rfl | rfl <;> decide

private lemma isSPackingColorable_cycleGraph_blocks_b4 {S : PackingSequence}
    (hS0 : S 0 ≤ 1) (hS1 : S 1 ≤ 2) (hS2 : S 2 ≤ 4) (hS3 : S 3 ≤ 4)
    {a b c d : ℕ} (habcd : 2 ≤ a + b + c + d) :
    (cycleGraph (5 * a + 6 * b + 7 * c + 8 * d)).IsSPackingColorable S 4 := by
  let bs := List.replicate a blkD ++
    (List.replicate b blkC ++ (List.replicate c blkB ++ List.replicate d blkA))
  have hlen : bs.flatten.length = 5 * a + 6 * b + 7 * c + 8 * d := by
    simp only [bs, List.flatten_append, List.length_append, length_flatten_replicate]
    change a * 5 + (b * 6 + (c * 7 + d * 8)) = 5 * a + 6 * b + 7 * c + 8 * d
    omega
  rw [← hlen]
  have hmem : ∀ B ∈ bs, B = blkD ∨ B = blkC ∨ B = blkB ∨ B = blkA := by
    intro B hB
    simp only [bs, List.mem_append, List.mem_replicate] at hB
    rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  refine isSPackingColorable_cycleGraph_four_of_block_list b4 ?_ bs ?_ ?_ ?_ ?_
  · intro col; fin_cases col <;> simp [b4] <;> omega
  · simp only [bs, List.length_append, List.length_replicate]; omega
  · intro B hB col
    rcases hmem B hB with rfl | rfl | rfl | rfl <;> fin_cases col <;> decide
  · intro B hB
    rcases hmem B hB with rfl | rfl | rfl | rfl <;> decide
  · intro B₁ hB₁ B₂ hB₂
    rcases hmem B₁ hB₁ with rfl | rfl | rfl | rfl <;>
      rcases hmem B₂ hB₂ with rfl | rfl | rfl | rfl <;> decide

end BlockConstructions

/-! ### 2. Arithmetic Decompositions and Gap Impossibility -/

section ArithmeticDecompositions

private lemma exists_five_six_seven_eight_of_ten_le {n : ℕ} (hn : 10 ≤ n) :
    ∃ a b c d : ℕ, 2 ≤ a + b + c + d ∧ n = 5 * a + 6 * b + 7 * c + 8 * d := by
  by_cases hn14 : n ≤ 14
  · rcases (by omega : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14) with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 0, 0, 0, by omega, by omega⟩
    · exact ⟨1, 1, 0, 0, by omega, by omega⟩
    · exact ⟨1, 0, 1, 0, by omega, by omega⟩
    · exact ⟨1, 0, 0, 1, by omega, by omega⟩
    · exact ⟨0, 0, 2, 0, by omega, by omega⟩
  · rcases (by omega :
        n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) with
      hr | hr | hr | hr | hr
    · exact ⟨n / 5, 0, 0, 0, by omega, by omega⟩
    · exact ⟨n / 5 - 1, 1, 0, 0, by omega, by omega⟩
    · exact ⟨n / 5 - 1, 0, 1, 0, by omega, by omega⟩
    · exact ⟨n / 5 - 1, 0, 0, 1, by omega, by omega⟩
    · exact ⟨n / 5 - 2, 0, 2, 0, by omega, by omega⟩

private lemma not_sum_gaps_5_to_8_nine {gs : List ℕ} (hlen : 2 ≤ gs.length)
    (hd : ∀ d ∈ gs, 5 ≤ d ∧ d ≤ 8) : gs.sum ≠ 9 := by
  match gs with
  | [] | [_] => simp at hlen
  | d₁ :: d₂ :: rest =>
    have h1 := hd d₁ (by simp)
    have h2 := hd d₂ (by simp)
    simp only [List.sum_cons]
    omega

private lemma exists_six_seven_eight_of_twelve_le {n : ℕ} (hn : 12 ≤ n) (hn17 : n ≠ 17) :
    ∃ a b c : ℕ, 2 ≤ a + b + c ∧ n = 6 * a + 7 * b + 8 * c := by
  by_cases hn16 : n ≤ 16
  · rcases (by omega : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16) with
      rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 0, 0, by omega, by omega⟩
    · exact ⟨1, 1, 0, by omega, by omega⟩
    · exact ⟨1, 0, 1, by omega, by omega⟩
    · exact ⟨0, 1, 1, by omega, by omega⟩
    · exact ⟨0, 0, 2, by omega, by omega⟩
  · rcases (by omega :
        n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5) with
      hr | hr | hr | hr | hr | hr
    · exact ⟨n / 6, 0, 0, by omega, by omega⟩
    · exact ⟨n / 6 - 1, 1, 0, by omega, by omega⟩
    · exact ⟨n / 6 - 1, 0, 1, by omega, by omega⟩
    · exact ⟨n / 6 - 2, 1, 1, by omega, by omega⟩
    · exact ⟨n / 6 - 2, 0, 2, by omega, by omega⟩
    · exact ⟨n / 6 - 3, 1, 2, by omega, by omega⟩

private lemma not_sum_gaps_6_to_8_exc {gs : List ℕ} (hlen : 2 ≤ gs.length)
    (hd : ∀ d ∈ gs, 6 ≤ d ∧ d ≤ 8) :
    gs.sum ≠ 9 ∧ gs.sum ≠ 10 ∧ gs.sum ≠ 11 ∧ gs.sum ≠ 17 := by
  match gs with
  | [] | [_] => simp at hlen
  | [d₁, d₂] =>
    have h1 := hd d₁ (by simp)
    have h2 := hd d₂ (by simp)
    simp only [List.sum_cons, List.sum_nil]
    omega
  | d₁ :: d₂ :: d₃ :: rest =>
    have h1 := hd d₁ (by simp)
    have h2 := hd d₂ (by simp)
    have h3 := hd d₃ (by simp)
    simp only [List.sum_cons]
    omega

private lemma exists_seven_eight_of_fourteen_le {n : ℕ} (hn : 14 ≤ n)
    (hne : n ≠ 17 ∧ n ≠ 18 ∧ n ≠ 19 ∧ n ≠ 20 ∧ n ≠ 25 ∧
      n ≠ 26 ∧ n ≠ 27 ∧ n ≠ 33 ∧ n ≠ 34 ∧ n ≠ 41) :
    ∃ a b : ℕ, 2 ≤ a + b ∧ n = 7 * a + 8 * b := by
  by_cases hn41 : n ≤ 41
  · rcases (by omega :
        n = 14 ∨ n = 15 ∨ n = 16 ∨
        n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨
        n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨
        n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 ∨ n = 40) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 0, by omega, by omega⟩
    · exact ⟨1, 1, by omega, by omega⟩
    · exact ⟨0, 2, by omega, by omega⟩
    · exact ⟨3, 0, by omega, by omega⟩
    · exact ⟨2, 1, by omega, by omega⟩
    · exact ⟨1, 2, by omega, by omega⟩
    · exact ⟨0, 3, by omega, by omega⟩
    · exact ⟨4, 0, by omega, by omega⟩
    · exact ⟨3, 1, by omega, by omega⟩
    · exact ⟨2, 2, by omega, by omega⟩
    · exact ⟨1, 3, by omega, by omega⟩
    · exact ⟨0, 4, by omega, by omega⟩
    · exact ⟨5, 0, by omega, by omega⟩
    · exact ⟨4, 1, by omega, by omega⟩
    · exact ⟨3, 2, by omega, by omega⟩
    · exact ⟨2, 3, by omega, by omega⟩
    · exact ⟨1, 4, by omega, by omega⟩
    · exact ⟨0, 5, by omega, by omega⟩
  · exact ⟨n / 7 - n % 7, n % 7, by omega, by omega⟩

private lemma not_sum_gaps_7_to_8_exc {gs : List ℕ} (hlen : 2 ≤ gs.length)
    (hd : ∀ d ∈ gs, 7 ≤ d ∧ d ≤ 8) :
    gs.sum ≠ 9 ∧ gs.sum ≠ 10 ∧ gs.sum ≠ 11 ∧ gs.sum ≠ 12 ∧ gs.sum ≠ 13 ∧
      gs.sum ≠ 17 ∧ gs.sum ≠ 18 ∧ gs.sum ≠ 19 ∧ gs.sum ≠ 20 ∧ gs.sum ≠ 25 ∧
      gs.sum ≠ 26 ∧ gs.sum ≠ 27 ∧ gs.sum ≠ 33 ∧ gs.sum ≠ 34 ∧ gs.sum ≠ 41 := by
  match gs with
  | [] | [_] => simp at hlen
  | [d₁, d₂] =>
    have h1 := hd d₁ (by simp); have h2 := hd d₂ (by simp)
    simp only [List.sum_cons, List.sum_nil]; omega
  | [d₁, d₂, d₃] =>
    have h1 := hd d₁ (by simp); have h2 := hd d₂ (by simp); have h3 := hd d₃ (by simp)
    simp only [List.sum_cons, List.sum_nil]; omega
  | [d₁, d₂, d₃, d₄] =>
    have h1 := hd d₁ (by simp); have h2 := hd d₂ (by simp)
    have h3 := hd d₃ (by simp); have h4 := hd d₄ (by simp)
    simp only [List.sum_cons, List.sum_nil]; omega
  | [d₁, d₂, d₃, d₄, d₅] =>
    have h1 := hd d₁ (by simp); have h2 := hd d₂ (by simp); have h3 := hd d₃ (by simp)
    have h4 := hd d₄ (by simp); have h5 := hd d₅ (by simp)
    simp only [List.sum_cons, List.sum_nil]; omega
  | d₁ :: d₂ :: d₃ :: d₄ :: d₅ :: d₆ :: rest =>
    have h1 := hd d₁ (by simp); have h2 := hd d₂ (by simp); have h3 := hd d₃ (by simp)
    have h4 := hd d₄ (by simp); have h5 := hd d₅ (by simp); have h6 := hd d₆ (by simp)
    simp only [List.sum_cons]; omega

end ArithmeticDecompositions

/-! ### 3. Common Small-Range and Large-Range Criticality Equivalences -/

section CriticalityHelpers

private lemma isSPackingCritical_cycleGraph_le_eight_iff {n : ℕ} (hn3 : 3 ≤ n) (hn8 : n ≤ 8)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : S 1 = 2)
    (hS2 : 4 ≤ S 2) (hS3 : S 3 ≤ 6) :
    (cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  have hS2' : S 2 ≤ 6 := le_trans (S.mono_apply (by decide)) hS3
  rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · simp [isSPackingCritical_cycleGraph_three_iff, hS0]
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_four_of_ge hS0 (by omega),
      spackingChromaticNumber_cycleGraph_four hS0 (by omega)]
    simp
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_five_of_ge hS0 (by omega),
      spackingChromaticNumber_cycleGraph_five hS0 (by omega)]
    decide
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_six_of_ge hS0 (by omega) (by omega),
      spackingChromaticNumber_cycleGraph_six hS0 (by omega) (by omega)]
    decide
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_seven_of_ge hS0 (by omega) (by omega),
      spackingChromaticNumber_cycleGraph_seven_of_two hS0 hS1 (by omega)]
    decide
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_of_eight_le le_rfl hS0 (by omega) (by omega)
        hS2 (by omega) (by omega)]
    have hle : (cycleGraph 8).spackingChromaticNumber S ≤ ((4 : ℕ) : ℕ∞) :=
      spackingChromaticNumber_le_of_isSPackingColorable
        (isSPackingColorable_cycleGraph_eight_of_le (by omega) (by omega) hS2' hS3)
    simp only [Nat.reduceEqDiff, or_self, iff_false, not_lt]
    exact hle

private lemma isSPackingCritical_cycleGraph_ge_nine_iff {n : ℕ} (hn9 : 9 ≤ n)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : S 1 = 2)
    (hS2 : 4 ≤ S 2) (hS3 : S 3 ≤ 6) :
    (cycleGraph n).IsSPackingCritical S ↔ ¬ (cycleGraph n).IsSPackingColorable S 4 := by
  have hS2' : S 2 ≤ 6 := le_trans (S.mono_apply (by decide)) hS3
  rw [isSPackingCritical_cycleGraph_iff (by omega) S,
    spackingChromaticNumber_pathGraph_of_eight_le (by omega) hS0 (by omega) (by omega)
      hS2 (by omega) (by omega)]
  constructor
  · intro hlt hcol
    exact absurd (spackingChromaticNumber_le_of_isSPackingColorable hcol) (not_le_of_gt hlt)
  · intro hncol
    by_contra! hle
    exact hncol (spackingChromaticNumber_le_iff.mp hle)

end CriticalityHelpers

/-! ### 4. Main Characterization Theorems (Theorem 4.1) -/

section Theorem41

/-- Theorem 4.1(i) (`\label{thm-4.1}`): for `S ∈ InS4 1 2 4 4`, `cycleGraph n` (`3 ≤ n`) is
$\chi_S$-critical if and only if `n ∈ {3, 5, 6, 7, 9}`. -/
theorem thm_4_1_i {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS4 1 2 4 4 S) :
    (cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 := by
  obtain ⟨hS0, hS1, hS2, hS3⟩ := (inS4_iff 1 2 4 4 S).mp hS
  by_cases hn8 : n ≤ 8
  · rw [isSPackingCritical_cycleGraph_le_eight_iff hn hn8 hS0 hS1 (by omega) (by omega)]
    omega
  · rw [isSPackingCritical_cycleGraph_ge_nine_iff (by omega) hS0 hS1 (by omega) (by omega)]
    constructor
    · intro hncol
      by_contra! hne9
      obtain ⟨a, b, c, d, hsum, rfl⟩ :=
        exists_five_six_seven_eight_of_ten_le (n := n) (by omega)
      exact hncol (isSPackingColorable_cycleGraph_blocks_b4
        (by omega) (by omega) (by omega) (by omega) hsum)
    · intro hn9 hcol
      have rfl_n : n = 9 := by omega
      subst rfl_n
      obtain ⟨gs, hlen, hsum, hbd⟩ := cycleGraph_colorable_four_sum_gaps le_rfl hS0
        (by omega) (by omega) (by omega) hcol
      exact not_sum_gaps_5_to_8_nine hlen (fun d hd ↦ by have := hbd d hd; omega) hsum

/-- Theorem 4.1(ii) (`\label{thm-4.1}`): for `S ∈ InS4Bar3 1 2 4 5`, `cycleGraph n` (`3 ≤ n`) is
$\chi_S$-critical if and only if `n ∈ {3, 5, 6, 7, 9, 10, 11, 17}`. -/
theorem thm_4_1_ii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS4Bar3 1 2 4 5 S) :
    (cycleGraph n).IsSPackingCritical S ↔
      n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 17 := by
  obtain ⟨hS0, hS1, hS2a, hS2b, hS3⟩ := (inS4Bar3_iff 1 2 4 5 S).mp hS
  by_cases hn8 : n ≤ 8
  · rw [isSPackingCritical_cycleGraph_le_eight_iff hn hn8 hS0 hS1 hS2a (by omega)]
    omega
  · rw [isSPackingCritical_cycleGraph_ge_nine_iff (by omega) hS0 hS1 hS2a (by omega)]
    constructor
    · intro hncol
      by_contra! hne
      obtain ⟨a, b, c, hsum, rfl⟩ :=
        exists_six_seven_eight_of_twelve_le (n := n) (by omega) (by omega)
      exact hncol (isSPackingColorable_cycleGraph_blocks_b5
        (by omega) (by omega) hS2b (by omega) hsum)
    · intro hmem hcol
      obtain ⟨gs, hlen, hsum, hbd⟩ := cycleGraph_colorable_four_sum_gaps (by omega) hS0
        (by omega) hS2a (by omega) hcol
      have hnot := not_sum_gaps_6_to_8_exc hlen (fun d hd ↦ by have := hbd d hd; omega)
      omega

/-- Theorem 4.1(iii) (`\label{thm-4.1}`): for `S ∈ InS4Bar3 1 2 4 6`, `cycleGraph n` (`3 ≤ n`) is
$\chi_S$-critical if and only if
`n ∈ {3, 5, 6, 7, 9, 10, 11, 12, 13, 17, 18, 19, 20, 25, 26, 27, 33, 34, 41}`. -/
theorem thm_4_1_iii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS4Bar3 1 2 4 6 S) :
    (cycleGraph n).IsSPackingCritical S ↔
      n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨
        n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 33 ∨ n = 34 ∨
          n = 41 := by
  obtain ⟨hS0, hS1, hS2a, hS2b, hS3⟩ := (inS4Bar3_iff 1 2 4 6 S).mp hS
  by_cases hn8 : n ≤ 8
  · rw [isSPackingCritical_cycleGraph_le_eight_iff hn hn8 hS0 hS1 hS2a (by omega)]
    omega
  · rw [isSPackingCritical_cycleGraph_ge_nine_iff (by omega) hS0 hS1 hS2a (by omega)]
    constructor
    · intro hncol
      by_contra! hne
      obtain ⟨a, b, hsum, rfl⟩ :=
        exists_seven_eight_of_fourteen_le (n := n) (by omega) (by omega)
      exact hncol (isSPackingColorable_cycleGraph_blocks_b6
        (by omega) (by omega) hS2b (by omega) hsum)
    · intro hmem hcol
      obtain ⟨gs, hlen, hsum, hbd⟩ := cycleGraph_colorable_four_sum_gaps (by omega) hS0
        (by omega) hS2a (by omega) hcol
      have hnot := not_sum_gaps_7_to_8_exc hlen (fun d hd ↦ by have := hbd d hd; omega)
      omega

/-- Theorem 4.1 (`\label{thm-4.1}`): complete characterization of $\chi_S$-critical cycles
`cycleGraph n` (`3 ≤ n`) across `InS4 1 2 4 4`, `InS4Bar3 1 2 4 5`, and `InS4Bar3 1 2 4 6`. -/
theorem thm_4_1 {n : ℕ} (hn : 3 ≤ n) (S : PackingSequence) :
    (InS4 1 2 4 4 S →
      ((cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9)) ∧
    (InS4Bar3 1 2 4 5 S →
      ((cycleGraph n).IsSPackingCritical S ↔
        n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 17)) ∧
    (InS4Bar3 1 2 4 6 S →
      ((cycleGraph n).IsSPackingCritical S ↔
        n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨
          n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 33 ∨ n = 34 ∨
            n = 41)) :=
  ⟨fun hS ↦ thm_4_1_i hn hS, fun hS ↦ thm_4_1_ii hn hS, fun hS ↦ thm_4_1_iii hn hS⟩

end Theorem41

end Papers.arxiv_2604_02267
