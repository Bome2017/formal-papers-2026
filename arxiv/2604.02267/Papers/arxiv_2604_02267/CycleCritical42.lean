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
# Characterization of $\chi_S$-Critical Cycles in Theorem 4.2

Formalization under standard Lean axioms of Theorem 4.2 (`\label{thm-4.2}`, lines 442–544) and
the small-case evaluations in Table 2 (`\label{tab:smallcases1}`, lines 471–500) of
*S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`):
1. For $S \in \mathcal{S}_{1,3,4,4}$, $C_n$ ($n \ge 3$) is $\chi_S$-critical iff
   $n \in \{3, 5, 6, 7, 9\}$.
2. For $S \in \mathcal{S}_{1,3,4,5}$, $C_n$ ($n \ge 3$) is $\chi_S$-critical iff
   $n \in \{3, 5, 6, 7, 9, 10, 11, 15, 17, 23\}$.
3. For $S \in \mathcal{S}_{1,3,5,5}$, $C_n$ ($n \ge 3$) is $\chi_S$-critical iff
   $n \in \{6, 10\}$ or $n$ is odd (proved via Claims 1–4).

## Main declarations

* `thm_4_2_i`: characterization for `InS4 1 3 4 4 S`.
* `thm_4_2_ii`: characterization for `InS4 1 3 4 5 S`.
* `thm_4_2_iii`: characterization for `InS4 1 3 5 5 S`.
* `thm_4_2`: combined characterization across all three families.

## Source correspondence

Corresponds to Theorem 4.2 (`\label{thm-4.2}`, Claims 1–4) and Table 2 (`\label{tab:smallcases1}`)
in Section 4 of `S-critical-A.tex` (`arXiv:2604.02267`,
lines 442–544).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Block-Concatenation 4-Colorability Constructions -/

section BlockColorings

private def blkE : List (Fin 4) := [0, 2, 1, 0, 3]
private def blkF : List (Fin 4) := [0, 2, 0, 1, 0, 3]
private def blkG : List (Fin 4) := [0, 1, 0, 2, 0, 1, 3]
private def blkA : List (Fin 4) := [0, 1, 0, 2, 0, 1, 0, 3]
private def blkH : List (Fin 4) := [0, 2, 0, 1, 0, 3, 0, 1]

private def b1344 : Fin 4 → ℕ := ![1, 3, 4, 4]
private def b1345 : Fin 4 → ℕ := ![1, 3, 4, 5]
private def b1355 : Fin 4 → ℕ := ![1, 3, 5, 5]

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx := x.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private lemma isSPackingColorable_cycleGraph_congr {m n k : ℕ} (h : m = n)
    {S : PackingSequence} (hcol : (cycleGraph m).IsSPackingColorable S k) :
    (cycleGraph n).IsSPackingColorable S k := by
  subst h
  exact hcol

private lemma blk1344_ok (B₁ B₂ : List (Fin 4))
    (h₁ : B₁ = blkE ∨ B₁ = blkF ∨ B₁ = blkA)
    (h₂ : B₂ = blkE ∨ B₂ = blkF ∨ B₂ = blkA) :
    BlockInternalOK b1344 B₁ ∧ BlockPairOK b1344 B₁ B₂ := by
  rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;> decide

private lemma blk1355_ok (B₁ B₂ : List (Fin 4))
    (h₁ : B₁ = blkF ∨ B₁ = blkA) (h₂ : B₂ = blkF ∨ B₂ = blkA) :
    BlockInternalOK b1355 B₁ ∧ BlockPairOK b1355 B₁ B₂ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> decide

private lemma isSPackingColorable_cycleGraph_four_of_blocks_1344
    (bs : List (List (Fin 4))) (hbs : 2 ≤ bs.length)
    (hmem : ∀ B ∈ bs, B = blkE ∨ B = blkF ∨ B = blkA)
    {S : PackingSequence} (hS : InS4 1 3 4 4 S) :
    (cycleGraph bs.flatten.length).IsSPackingColorable S 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 4 4 S).mp hS
  have hb : ∀ c : Fin 4, S c.val ≤ b1344 c := by
    intro c
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1344] <;> omega
  have hlen : ∀ B ∈ bs, 5 ≤ B.length := by
    intro B hB
    rcases hmem B hB with rfl | rfl | rfl <;> decide
  refine isSPackingColorable_iff.mpr ⟨wordColor bs.flatten,
    isSPackingColoring_cycleGraph_of_blocks b1344 bs hbs (fun c ↦ Or.inl ⟨hb c, fun B hB ↦ ?_⟩)
      (fun B hB ↦ (blk1344_ok B B (hmem B hB) (hmem B hB)).1)
      (fun r ↦ (blk1344_ok _ _ (hmem _ (List.getElem_mem r.isLt))
        (hmem _ (List.getElem_mem (Nat.mod_lt _ (by omega))))).2)⟩
  have h5 := hlen B hB
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1344] <;> omega

private lemma isSPackingColorable_cycleGraph_four_of_blocks_1355
    (bs : List (List (Fin 4))) (hbs : 2 ≤ bs.length)
    (hmem : ∀ B ∈ bs, B = blkF ∨ B = blkA)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 ≤ 3) (h2 : S 2 ≤ 5) (h3 : S 3 ≤ 5) :
    (cycleGraph bs.flatten.length).IsSPackingColorable S 4 := by
  have hb : ∀ c : Fin 4, S c.val ≤ b1355 c := by
    intro c
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1355] <;> omega
  have hlen : ∀ B ∈ bs, 6 ≤ B.length := by
    intro B hB
    rcases hmem B hB with rfl | rfl <;> decide
  refine isSPackingColorable_iff.mpr ⟨wordColor bs.flatten,
    isSPackingColoring_cycleGraph_of_blocks b1355 bs hbs (fun c ↦ Or.inl ⟨hb c, fun B hB ↦ ?_⟩)
      (fun B hB ↦ (blk1355_ok B B (hmem B hB) (hmem B hB)).1)
      (fun r ↦ (blk1355_ok _ _ (hmem _ (List.getElem_mem r.isLt))
        (hmem _ (List.getElem_mem (Nat.mod_lt _ (by omega))))).2)⟩
  have h6 := hlen B hB
  rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1355] <;> omega

private lemma exists_five_eight_decomp {n : ℕ} (hn : 10 ≤ n)
    (h11 : n ≠ 11) (h12 : n ≠ 12) (h14 : n ≠ 14) (h17 : n ≠ 17)
    (h19 : n ≠ 19) (h22 : n ≠ 22) (h27 : n ≠ 27) :
    ∃ k m : ℕ, 2 ≤ k + m ∧ 5 * k + 8 * m = n := by
  by_cases hlt28 : n < 28
  · rcases (by omega :
        n = 10 ∨ n = 13 ∨ n = 15 ∨ n = 16 ∨ n = 18 ∨ n = 20 ∨
        n = 21 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨2, 0, by decide, by decide⟩
    · exact ⟨1, 1, by decide, by decide⟩
    · exact ⟨3, 0, by decide, by decide⟩
    · exact ⟨0, 2, by decide, by decide⟩
    · exact ⟨2, 1, by decide, by decide⟩
    · exact ⟨4, 0, by decide, by decide⟩
    · exact ⟨1, 2, by decide, by decide⟩
    · exact ⟨3, 1, by decide, by decide⟩
    · exact ⟨0, 3, by decide, by decide⟩
    · exact ⟨5, 0, by decide, by decide⟩
    · exact ⟨2, 2, by decide, by decide⟩
  · rcases (by omega :
        n % 8 = 0 ∨ n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 ∨
        n % 8 = 4 ∨ n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) with
      hr | hr | hr | hr | hr | hr | hr | hr
    · exact ⟨0, n / 8, by omega, by omega⟩
    · exact ⟨5, (n - 25) / 8, by omega, by omega⟩
    · exact ⟨2, (n - 10) / 8, by omega, by omega⟩
    · exact ⟨7, (n - 35) / 8, by omega, by omega⟩
    · exact ⟨4, (n - 20) / 8, by omega, by omega⟩
    · exact ⟨1, (n - 5) / 8, by omega, by omega⟩
    · exact ⟨6, (n - 30) / 8, by omega, by omega⟩
    · exact ⟨3, (n - 15) / 8, by omega, by omega⟩

private lemma exists_six_eight_decomp {n : ℕ} (hn : 12 ≤ n) (heven : Even n) :
    ∃ k m : ℕ, 2 ≤ k + m ∧ 6 * k + 8 * m = n := by
  obtain ⟨t, rfl⟩ := heven
  rcases (by omega : t % 4 = 0 ∨ t % 4 = 1 ∨ t % 4 = 2 ∨ t % 4 = 3) with hr | hr | hr | hr
  · exact ⟨0, (t + t) / 8, by omega, by omega⟩
  · exact ⟨3, (t + t - 18) / 8, by omega, by omega⟩
  · exact ⟨2, (t + t - 12) / 8, by omega, by omega⟩
  · exact ⟨1, (t + t - 6) / 8, by omega, by omega⟩

private lemma isSPackingColorable_cycleGraph_four_1344 {n : ℕ} (hn : 8 ≤ n) (hne9 : n ≠ 9)
    {S : PackingSequence} (hS : InS4 1 3 4 4 S) :
    (cycleGraph n).IsSPackingColorable S 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 4 4 S).mp hS
  rcases Nat.eq_or_lt_of_le hn with rfl | hn9
  · refine isSPackingColorable_iff.mpr ⟨wordColor blkA,
      isSPackingColoring_cycleGraph_of_list_le b1344 blkA (fun c ↦ Or.inl ?_) (by decide)⟩
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1344] <;> omega
  have hn10 : 10 ≤ n := by omega
  by_cases hsp : n = 11 ∨ n = 12 ∨ n = 14 ∨ n = 17 ∨ n = 19 ∨ n = 22 ∨ n = 27
  · rcases hsp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkE, blkF] (by decide)
        (by simp) hS
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkF, blkF] (by decide)
        (by simp) hS
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkF, blkA] (by decide)
        (by simp) hS
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkE, blkF, blkF] (by decide)
        (by simp) hS
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkE, blkF, blkA] (by decide)
        (by simp) hS
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkF, blkA, blkA] (by decide)
        (by simp) hS
    · exact isSPackingColorable_cycleGraph_four_of_blocks_1344 [blkE, blkF, blkA, blkA]
        (by decide) (by simp) hS
  · push Not at hsp
    obtain ⟨k, m, hkm, heq⟩ :=
      exists_five_eight_decomp hn10 hsp.1 hsp.2.1 hsp.2.2.1 hsp.2.2.2.1
        hsp.2.2.2.2.1 hsp.2.2.2.2.2.1 hsp.2.2.2.2.2.2
    let bs : List (List (Fin 4)) := List.replicate k blkE ++ List.replicate m blkA
    have hlen : bs.flatten.length = n := by
      simp only [bs, List.flatten_append, List.length_append, List.length_flatten,
        List.map_replicate, List.sum_replicate, smul_eq_mul, blkE, blkA, List.length_cons,
        List.length_nil]
      omega
    refine isSPackingColorable_cycleGraph_congr hlen
      (isSPackingColorable_cycleGraph_four_of_blocks_1344 bs (by simp [bs]; omega) ?_ hS)
    intro B hB
    simp only [bs, List.mem_append, List.mem_replicate] at hB
    rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)

private lemma isSPackingColorable_cycleGraph_four_even_1355 {n : ℕ} (hn : 8 ≤ n) (hne10 : n ≠ 10)
    (heven : Even n) {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 ≤ 3)
    (h2 : S 2 ≤ 5) (h3 : S 3 ≤ 5) :
    (cycleGraph n).IsSPackingColorable S 4 := by
  rcases Nat.eq_or_lt_of_le hn with rfl | hn9
  · refine isSPackingColorable_iff.mpr ⟨wordColor blkA,
      isSPackingColoring_cycleGraph_of_list_le b1355 blkA (fun c ↦ Or.inl ?_) (by decide)⟩
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1355] <;> omega
  have hn12 : 12 ≤ n := by
    obtain ⟨t, rfl⟩ := heven
    omega
  obtain ⟨k, m, hkm, heq⟩ := exists_six_eight_decomp hn12 heven
  let bs : List (List (Fin 4)) := List.replicate k blkF ++ List.replicate m blkA
  have hlen : bs.flatten.length = n := by
    simp only [bs, List.flatten_append, List.length_append, List.length_flatten,
      List.map_replicate, List.sum_replicate, smul_eq_mul, blkF, blkA, List.length_cons,
      List.length_nil]
    omega
  refine isSPackingColorable_cycleGraph_congr hlen
    (isSPackingColorable_cycleGraph_four_of_blocks_1355 bs (by simp [bs]; omega) ?_ h0 h1 h2 h3)
  intro B hB
  simp only [bs, List.mem_append, List.mem_replicate] at hB
  rcases hB with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma isSPackingColorable_cycleGraph_four_odd_1345 {n : ℕ} (hn : 13 ≤ n) (hodd : Odd n)
    (h15 : n ≠ 15) (h17 : n ≠ 17) (h23 : n ≠ 23) {S : PackingSequence} (hS : InS4 1 3 4 5 S) :
    (cycleGraph n).IsSPackingColorable S 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 4 5 S).mp hS
  have hb : ∀ c : Fin 4, S c.val ≤ b1345 c := by
    intro c
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1345] <;> omega
  have hGH : BlockPairOK b1345 blkG blkH := by decide
  have hHH : BlockPairOK b1345 blkH blkH := by decide
  have hGF : BlockPairOK b1345 blkG blkF := by decide
  have hHF : BlockPairOK b1345 blkH blkF := by decide
  have hFG : BlockPairOK b1345 blkF blkG := by decide
  have hrun : ∀ (prefixBlocks : List (List (Fin 4))) (m : ℕ),
      1 ≤ prefixBlocks.length →
      1 ≤ m →
      (∀ B ∈ prefixBlocks, B = blkG ∨ B = blkH) →
      (∀ i : ℕ, (hi : i + 1 < prefixBlocks.length) →
        BlockPairOK b1345 prefixBlocks[i] prefixBlocks[i + 1]) →
      (∀ hne : prefixBlocks ≠ [], BlockPairOK b1345 (prefixBlocks.getLast hne) blkF) →
      (∀ hne : prefixBlocks ≠ [], BlockPairOK b1345 blkF (prefixBlocks.head hne)) →
      (cycleGraph (prefixBlocks ++ List.replicate m blkF).flatten.length).IsSPackingColorable
        S 4 := by
    intro prefixBlocks m hp1 hm1 hp_mem hp_adj hp_last hp_head
    let bs := prefixBlocks ++ List.replicate m blkF
    have hbs_len : bs.length = prefixBlocks.length + m := by
      simp [bs]
    have hbs2 : 2 ≤ bs.length := by omega
    have hmem_all : ∀ B ∈ bs, B = blkF ∨ B = blkG ∨ B = blkH := by
      intro B hB
      simp only [bs, List.mem_append, List.mem_replicate] at hB
      rcases hB with hB | ⟨_, rfl⟩
      · rcases hp_mem B hB with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
    refine isSPackingColorable_iff.mpr ⟨wordColor bs.flatten,
      isSPackingColoring_cycleGraph_of_blocks b1345 bs hbs2
        (fun c ↦ Or.inl ⟨hb c, fun B hB ↦ ?_⟩)
        (fun B hB ↦ ?_)
        (fun r ↦ ?_)⟩
    · have h6 : 6 ≤ B.length := by
        rcases hmem_all B hB with rfl | rfl | rfl <;> decide
      rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simp [b1345] <;> omega
    · rcases hmem_all B hB with rfl | rfl | rfl <;> decide
    · have hFF : BlockPairOK b1345 blkF blkF := by decide
      by_cases hlt_p : r.val + 1 < prefixBlocks.length
      · have hmod : (r.val + 1) % bs.length = r.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [bs, hmod, List.getElem_append_left (by omega : r.val < prefixBlocks.length),
          List.getElem_append_left hlt_p]
        exact hp_adj r.val hlt_p
      · by_cases heq_p : r.val + 1 = prefixBlocks.length
        · have hmod : (r.val + 1) % bs.length = prefixBlocks.length := by
            rw [heq_p]; exact Nat.mod_eq_of_lt (by omega)
          have hne : prefixBlocks ≠ [] := List.ne_nil_of_length_pos (by omega)
          have hlast_eq : prefixBlocks[r.val]'(by omega) = prefixBlocks.getLast hne := by
            rw [List.getLast_eq_getElem]; congr 1; omega
          simp only [bs, hmod, List.getElem_append_left (by omega : r.val < prefixBlocks.length),
            List.getElem_append_right (le_refl prefixBlocks.length), Nat.sub_self,
            List.getElem_replicate]
          rw [hlast_eq]
          exact hp_last hne
        · by_cases hlt_end : r.val + 1 < bs.length
          · have hmod : (r.val + 1) % bs.length = r.val + 1 := Nat.mod_eq_of_lt hlt_end
            simp only [bs, hmod, List.getElem_append_right (by omega : prefixBlocks.length ≤ r.val),
              List.getElem_append_right (by omega : prefixBlocks.length ≤ r.val + 1),
              List.getElem_replicate]
            exact hFF
          · have hlast_r : r.val + 1 = bs.length := by omega
            have hmod : (r.val + 1) % bs.length = 0 := by rw [hlast_r, Nat.mod_self]
            have hp_nil : prefixBlocks ≠ [] := List.ne_nil_of_length_pos (by omega)
            simp only [bs, hmod, List.getElem_append_right (by omega : prefixBlocks.length ≤ r.val),
              List.getElem_append_left hp1, List.getElem_replicate]
            have hhead_eq : prefixBlocks[0] = prefixBlocks.head hp_nil :=
              (List.head_eq_getElem hp_nil).symm
            rw [hhead_eq]
            exact hp_head hp_nil
  obtain ⟨t, rfl⟩ := hodd
  rcases (by omega : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2) with hr | hr | hr
  · let m := (2 * t + 1 - 7) / 6
    have hlen : ([blkG] ++ List.replicate m blkF).flatten.length = 2 * t + 1 := by
      simp [blkG, blkF, m, Nat.mul_comm]; omega
    refine isSPackingColorable_cycleGraph_congr hlen
      (hrun [blkG] m (by decide) (by omega) (by simp) (fun i hi ↦ by simp at hi)
        (fun _ ↦ hGF) (fun _ ↦ hFG))
  · let m := (2 * t + 1 - 15) / 6
    have hlen : ([blkG, blkH] ++ List.replicate m blkF).flatten.length = 2 * t + 1 := by
      simp [blkG, blkH, blkF, m, Nat.mul_comm]; omega
    refine isSPackingColorable_cycleGraph_congr hlen
      (hrun [blkG, blkH] m (by decide) (by omega) (by simp)
        (fun i hi ↦ by
          have : i = 0 := by simp at hi; omega
          subst this; exact hGH)
        (fun _ ↦ hHF) (fun _ ↦ hFG))
  · let m := (2 * t + 1 - 23) / 6
    have hlen : ([blkG, blkH, blkH] ++ List.replicate m blkF).flatten.length = 2 * t + 1 := by
      simp [blkG, blkH, blkF, m, Nat.mul_comm]; omega
    refine isSPackingColorable_cycleGraph_congr hlen
      (hrun [blkG, blkH, blkH] m (by decide) (by omega) (by simp)
        (fun i hi ↦ by
          have : i = 0 ∨ i = 1 := by simp at hi; omega
          rcases this with rfl | rfl
          · exact hGH
          · exact hHH)
        (fun _ ↦ hHF) (fun _ ↦ hFG))

end BlockColorings

/-! ### 2. Non-4-Colorability for Odd `n ≥ 9` under `InS4 1 3 5 5` (Claims 1–4) -/

section Odd1355

private def shift {n : ℕ} [NeZero n] (u : Fin n) (k : ℕ) : Fin n :=
  u + Fin.ofNat n k

private lemma shift_succ {n : ℕ} [NeZero n] (u : Fin n) (k : ℕ) :
    shift u (k + 1) = shift u k + 1 := by
  apply Fin.ext
  simp [shift, Fin.val_add, Nat.add_mod, add_assoc]

private lemma shift_add_two {n : ℕ} [NeZero n] (u : Fin n) (k : ℕ) :
    shift u (k + 2) = shift u k + 2 := by
  apply Fin.ext
  simp [shift, Fin.val_add, Nat.add_mod, add_assoc]

private lemma shift_add {n : ℕ} [NeZero n] (u : Fin n) (a b : ℕ) :
    shift u (a + b) = shift (shift u a) b := by
  apply Fin.ext
  simp [shift, Fin.val_add, Nat.add_mod, add_assoc]

private lemma cycleGraph_four_shift_ne {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (u : Fin n) (a b : ℕ) (hab : a < b) (h7 : b - a ≤ 7) (k : Fin 4)
    (hk : b - a ≤ S k.val) (hca : c (shift u a) = k) :
    c (shift u b) ≠ k := by
  intro hcb
  let d := b - a
  have heq : shift u b = shift (shift u a) d := by
    rw [← shift_add, Nat.add_sub_cancel' hab.le]
  have hd_val : (Fin.ofNat n d).val = d := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hne : shift u a ≠ shift (shift u a) d := by
    intro h
    have hd0 : Fin.ofNat n d = 0 := by
      calc Fin.ofNat n d = (shift u a + Fin.ofNat n d) - shift u a := (add_sub_cancel_left _ _).symm
        _ = shift (shift u a) d - shift u a := rfl
        _ = shift u a - shift u a := by rw [← h]
        _ = 0 := sub_self _
    have hv := congrArg Fin.val hd0
    rw [hd_val, Fin.val_zero] at hv
    omega
  have hdist := isSPackingColoring_cycleGraph_iff.mp hc (shift u a) (shift (shift u a) d) hne
    (hca.trans (heq ▸ hcb).symm)
  have hle : min (shift u a - shift (shift u a) d).val (shift (shift u a) d - shift u a).val ≤
    d := by
    calc min (shift u a - shift (shift u a) d).val (shift (shift u a) d - shift u a).val
        ≤ (shift (shift u a) d - shift u a).val := min_le_right _ _
      _ = (Fin.ofNat n d).val := by rw [shift, add_sub_cancel_left]
      _ = d := hd_val
  rw [hca] at hdist
  omega

private lemma cycleGraph_four_shift_ne_symm {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (u : Fin n) (a b : ℕ) (hba : b < a) (h7 : a - b ≤ 7) (k : Fin 4)
    (hk : a - b ≤ S k.val) (hca : c (shift u a) = k) :
    c (shift u b) ≠ k :=
  fun hcb ↦ cycleGraph_four_shift_ne hn hc u b a hba h7 k hk hcb hca

private def zeroCount {n : ℕ} (c : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ c v = 0).card

private def reflectAt {n : ℕ} (u : Fin n) (c : Fin n → Fin 4) : Fin n → Fin 4 :=
  fun x ↦ c (u - x)

private lemma reflectAt_shift {n : ℕ} [NeZero n] (u : Fin n) (c : Fin n → Fin 4)
    (a b : ℕ) (hba : b ≤ a) :
    reflectAt (shift u a) c (shift 0 b) = c (shift u (a - b)) := by
  change c (shift u a - shift 0 b) = c (shift u (a - b))
  congr 1
  simp only [shift, zero_add]
  have hof : Fin.ofNat n a = Fin.ofNat n (a - b) + Fin.ofNat n b := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_mod,
      Nat.mod_add_mod, Nat.sub_add_cancel hba]
  rw [hof, ← add_assoc, add_sub_cancel_right]

private lemma isSPackingColoring_cycleGraph_reflectAt {n : ℕ} [NeZero n] (u : Fin n)
    {S : PackingSequence} {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) :
    (cycleGraph n).IsSPackingColoring S (reflectAt u c) := by
  rw [isSPackingColoring_cycleGraph_iff]
  intro x y hne heq
  have hne' : u - x ≠ u - y := fun h ↦ hne (sub_right_injective h)
  have hdist := isSPackingColoring_cycleGraph_iff.mp hc (u - x) (u - y) hne' heq
  change min ((u - x) - (u - y)).val ((u - y) - (u - x)).val > _ at hdist
  rw [sub_sub_sub_cancel_left x y u, sub_sub_sub_cancel_left y x u, min_comm] at hdist
  exact hdist

/-- Claim 1 of Theorem 4.2(iii): in a `4`-coloring maximizing the count of color `0`, among any
three consecutive vertices at least one receives color `0`. -/
private lemma claim1_exists_zero_three_consecutive {n : ℕ} [NeZero n] (hn : 9 ≤ n)
    {S : PackingSequence} (h0 : S 0 = 1) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c)
    (hmax : ∀ c' : Fin n → Fin 4,
      (cycleGraph n).IsSPackingColoring S c' → zeroCount c' ≤ zeroCount c)
    (u : Fin n) :
    c u = 0 ∨ c (u + 1) = 0 ∨ c (u + 2) = 0 := by
  by_contra! hnz
  obtain ⟨hu0, hu1, hu2⟩ := hnz
  let c' : Fin n → Fin 4 := fun x ↦ if x = u + 1 then 0 else c x
  have h1val : ((1 : Fin n)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hstep1 : ∀ y : Fin n, y ≠ u + 1 → c y = 0 →
      1 < min ((u + 1) - y).val (y - (u + 1)).val := by
    intro y hy_ne hy0
    by_contra! hle
    have hne1 : (y - (u + 1)).val ≠ 0 :=
      fun h0v ↦ hy_ne (sub_eq_zero.mp (Fin.ext (by simpa using h0v)))
    have hne2 : ((u + 1) - y).val ≠ 0 :=
      fun h0v ↦ hy_ne (sub_eq_zero.mp (Fin.ext (by simpa using h0v))).symm
    rcases min_le_iff.mp hle with h1 | h1
    · have hfin : (u + 1) - y = 1 := Fin.ext ((by omega : ((u + 1) - y).val = 1).trans h1val.symm)
      have hyu : y = u := by
        calc y = (u + 1) - ((u + 1) - y) := (sub_sub_cancel (u + 1) y).symm
          _ = u := by rw [hfin, add_sub_cancel_right]
      exact hu0 (hyu ▸ hy0)
    · have hfin : y - (u + 1) = 1 := Fin.ext ((by omega : (y - (u + 1)).val = 1).trans h1val.symm)
      have h2eq : (2 : Fin n) = 1 + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)]
      have hyu2 : y = u + 2 := by
        calc y = (u + 1) + (y - (u + 1)) := (add_sub_cancel (u + 1) y).symm
          _ = u + 2 := by rw [hfin, add_assoc, ← h2eq]
      exact hu2 (hyu2 ▸ hy0)
  have hc' : (cycleGraph n).IsSPackingColoring S c' := by
    rw [isSPackingColoring_cycleGraph_iff]
    intro x y hne heq
    by_cases hx : x = u + 1
    · subst hx
      have hy_ne : y ≠ u + 1 := hne.symm
      have hcx' : c' (u + 1) = 0 := by simp [c']
      have hcy0 : c y = 0 := by simpa [c', hy_ne] using heq.symm
      rw [hcx', Fin.val_zero, h0]
      exact hstep1 y hy_ne hcy0
    · by_cases hy : y = u + 1
      · subst hy
        have hcy' : c' (u + 1) = 0 := by simp [c']
        have hcx0 : c x = 0 := by simpa [c', hx] using heq
        rw [show c' x = 0 by simp [c', hx, hcx0], Fin.val_zero, h0, min_comm]
        exact hstep1 x hx hcx0
      · simp only [c', hx, hy, ↓reduceIte] at heq ⊢
        exact isSPackingColoring_cycleGraph_iff.mp hc x y hne heq
  have hlt_cnt : zeroCount c < zeroCount c' := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u + 1, ?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hne : x ≠ u + 1 := fun h ↦ hu1 (h ▸ hx)
      simpa [c', hne] using hx
    · simp [c']
    · simp [hu1]
  have hle_cnt := hmax c' hc'
  omega

/-- Claims 2 and 3 of Theorem 4.2(iii): `c (shift w 2) = 1` cannot be followed by
`c (shift w 3) = k` for `k ∈ {2, 3}` when `c (shift w 1) = c (shift w 4) = 0`. -/
private lemma claims2_3_not_one_pair {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 3 ≤ S 1) (h2 : 5 ≤ S 2) (h3 : 5 ≤ S 3)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (w : Fin n) (hw1 : c (shift w 1) = 0) (hw2 : c (shift w 2) = 1)
    {k : Fin 4} (hk_val : k = 2 ∨ k = 3) (hw3 : c (shift w 3) = k)
    (hw4 : c (shift w 4) = 0) :
    False := by
  have hSk : 5 ≤ S k.val := by
    rcases hk_val with rfl | rfl <;> simpa
  let m : Fin 4 := if k = 2 then 3 else 2
  have hm_ne_k : m ≠ k := by rcases hk_val with rfl | rfl <;> decide
  have hSm : 5 ≤ S m.val := by rcases hk_val with rfl | rfl <;> simpa [m]
  have hw0_ne0 : c (shift w 0) ≠ 0 :=
    cycleGraph_four_shift_ne_symm hn hc w 1 0 (by decide) (by decide) 0 (by simp; omega) hw1
  have hw0_ne1 : c (shift w 0) ≠ 1 :=
    cycleGraph_four_shift_ne_symm hn hc w 2 0 (by decide) (by decide) 1 (by simp; omega) hw2
  have hw0_nek : c (shift w 0) ≠ k :=
    cycleGraph_four_shift_ne_symm hn hc w 3 0 (by decide) (by decide) k (by omega) hw3
  have hw0 : c (shift w 0) = m := by
    rcases fin4_cases (c (shift w 0)) with h | h | h | h
    · exact absurd h hw0_ne0
    · exact absurd h hw0_ne1
    · rcases hk_val with rfl | rfl
      · exact absurd h hw0_nek
      · simp [m, h]
    · rcases hk_val with rfl | rfl
      · simp [m, h]
      · exact absurd h hw0_nek
  have hw5_ne0 : c (shift w 5) ≠ 0 :=
    cycleGraph_four_shift_ne hn hc w 4 5 (by decide) (by decide) 0 (by simp; omega) hw4
  have hw5_ne1 : c (shift w 5) ≠ 1 :=
    cycleGraph_four_shift_ne hn hc w 2 5 (by decide) (by decide) 1 (by simp; omega) hw2
  have hw5_nek : c (shift w 5) ≠ k :=
    cycleGraph_four_shift_ne hn hc w 3 5 (by decide) (by decide) k (by omega) hw3
  have hw5_nem : c (shift w 5) ≠ m :=
    cycleGraph_four_shift_ne hn hc w 0 5 (by decide) (by decide) m (by omega) hw0
  rcases fin4_cases (c (shift w 5)) with h | h | h | h
  · exact hw5_ne0 h
  · exact hw5_ne1 h
  · rcases hk_val with rfl | rfl
    · exact hw5_nek h
    · exact hw5_nem h
  · rcases hk_val with rfl | rfl
    · exact hw5_nem h
    · exact hw5_nek h

/-- Claim 4 of Theorem 4.2(iii): `c (shift w 2) = 3` cannot be followed by `c (shift w 3) = 2`
when `c (shift w 4) = 0`. -/
private lemma claim4_not_three_two {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 3 ≤ S 1) (h2 : 5 ≤ S 2) (h3 : 5 ≤ S 3)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (w : Fin n) (hw2 : c (shift w 2) = 3) (hw3 : c (shift w 3) = 2)
    (hw4 : c (shift w 4) = 0) :
    False := by
  have hw5_ne0 : c (shift w 5) ≠ 0 :=
    cycleGraph_four_shift_ne hn hc w 4 5 (by decide) (by decide) 0 (by simp; omega) hw4
  have hw5_ne2 : c (shift w 5) ≠ 2 :=
    cycleGraph_four_shift_ne hn hc w 3 5 (by decide) (by decide) 2 (by simp; omega) hw3
  have hw5_ne3 : c (shift w 5) ≠ 3 :=
    cycleGraph_four_shift_ne hn hc w 2 5 (by decide) (by decide) 3 (by simp; omega) hw2
  have hw5 : c (shift w 5) = 1 := by
    rcases fin4_cases (c (shift w 5)) with h | h | h | h
    · exact absurd h hw5_ne0
    · exact h
    · exact absurd h hw5_ne2
    · exact absurd h hw5_ne3
  have hw6_ne1 : c (shift w 6) ≠ 1 :=
    cycleGraph_four_shift_ne hn hc w 5 6 (by decide) (by decide) 1 (by simp; omega) hw5
  have hw6_ne2 : c (shift w 6) ≠ 2 :=
    cycleGraph_four_shift_ne hn hc w 3 6 (by decide) (by decide) 2 (by simp; omega) hw3
  have hw6_ne3 : c (shift w 6) ≠ 3 :=
    cycleGraph_four_shift_ne hn hc w 2 6 (by decide) (by decide) 3 (by simp; omega) hw2
  have hw6 : c (shift w 6) = 0 := by
    rcases fin4_cases (c (shift w 6)) with h | h | h | h
    · exact h
    · exact absurd h hw6_ne1
    · exact absurd h hw6_ne2
    · exact absurd h hw6_ne3
  have hw7_ne0 : c (shift w 7) ≠ 0 :=
    cycleGraph_four_shift_ne hn hc w 6 7 (by decide) (by decide) 0 (by simp; omega) hw6
  have hw7_ne1 : c (shift w 7) ≠ 1 :=
    cycleGraph_four_shift_ne hn hc w 5 7 (by decide) (by decide) 1 (by simp; omega) hw5
  have hw7_ne2 : c (shift w 7) ≠ 2 :=
    cycleGraph_four_shift_ne hn hc w 3 7 (by decide) (by decide) 2 (by simp; omega) hw3
  have hw7_ne3 : c (shift w 7) ≠ 3 :=
    cycleGraph_four_shift_ne hn hc w 2 7 (by decide) (by decide) 3 (by simp; omega) hw2
  rcases fin4_cases (c (shift w 7)) with h | h | h | h <;> contradiction

private lemma exists_two_consecutive_ne_zero_of_odd {n : ℕ} [NeZero n] (hn : 9 ≤ n) (hodd : Odd n)
    {S : PackingSequence} (h0 : S 0 = 1) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c) :
    ∃ u : Fin n, c u ≠ 0 ∧ c (u + 1) ≠ 0 := by
  by_contra! halt
  have hadj : ∀ u : Fin n, c u = 0 → c (u + 1) ≠ 0 := by
    intro u hu0 hu1
    have hne : c (shift u 1) ≠ 0 :=
      cycleGraph_four_shift_ne hn hc u 0 1 (by decide) (by decide) 0 (by simp; omega)
        (by simpa [shift] using hu0)
    have hs1 : shift u 1 = u + 1 := rfl
    exact hne (hs1 ▸ hu1)
  have hiff : ∀ u : Fin n, c (u + 1) = 0 ↔ c u ≠ 0 :=
    fun u ↦ ⟨fun hu1 hu0 ↦ hadj u hu0 hu1, fun hnz ↦ halt u hnz⟩
  have hpar : ∀ k : ℕ, c (Fin.ofNat n k) = 0 ↔ (c 0 = 0 ↔ k % 2 = 0) := by
    intro k
    induction k with
    | zero =>
      have h0eq : Fin.ofNat n 0 = 0 := rfl
      rw [h0eq]
      simp
    | succ k ih =>
      have hsk : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.add_mod]
      rw [hsk, hiff (Fin.ofNat n k), ne_eq, ih]
      omega
  have hn_even : n % 2 = 0 := by
    have h := hpar n
    have hneq : Fin.ofNat n n = 0 := Fin.ext (Nat.mod_self n)
    rw [hneq] at h
    by_cases hc0 : c 0 = 0
    · exact (h.mp hc0).mp hc0
    · by_contra hev
      exact hc0 (h.mpr ⟨fun h0' ↦ absurd h0' hc0, fun hm ↦ absurd hm hev⟩)
  obtain ⟨t, rfl⟩ := hodd
  omega

private lemma not_isSPackingColorable_cycleGraph_four_of_odd_1355 {n : ℕ} (hn : 9 ≤ n)
    (hodd : Odd n) {S : PackingSequence} (hS : InS4 1 3 5 5 S) :
    ¬ (cycleGraph n).IsSPackingColorable S 4 := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 5 5 S).mp hS
  rw [isSPackingColorable_iff]
  rintro ⟨c₀, hc₀⟩
  let valid : Finset (Fin n → Fin 4) :=
    Finset.univ.filter fun c ↦ (cycleGraph n).IsSPackingColoring S c
  have hc₀_mem : c₀ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩
  obtain ⟨c, hc_mem, hmax_mem⟩ := Finset.exists_max_image valid zeroCount ⟨c₀, hc₀_mem⟩
  have hc : (cycleGraph n).IsSPackingColoring S c := (Finset.mem_filter.mp hc_mem).2
  have hmax : ∀ c' : Fin n → Fin 4,
      (cycleGraph n).IsSPackingColoring S c' → zeroCount c' ≤ zeroCount c :=
    fun c' hc' ↦ hmax_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩)
  obtain ⟨v, hv1, hv2⟩ := exists_two_consecutive_ne_zero_of_odd hn hodd h0 hc
  let w : Fin n := v - 2
  have hw2_eq : shift w 2 = v := by simp [shift, w]
  have hw3_eq : shift w 3 = v + 1 := by rw [shift_succ w 2, hw2_eq]
  have hw2_nz : c (shift w 2) ≠ 0 := hw2_eq ▸ hv1
  have hw3_nz : c (shift w 3) ≠ 0 := hw3_eq ▸ hv2
  have hw1 : c (shift w 1) = 0 := by
    rcases claim1_exists_zero_three_consecutive hn h0 hc hmax (shift w 1) with h | h | h
    · exact h
    · rw [← shift_succ w 1] at h; exact absurd h hw2_nz
    · rw [← shift_add_two w 1] at h; exact absurd h hw3_nz
  have hw4 : c (shift w 4) = 0 := by
    rcases claim1_exists_zero_three_consecutive hn h0 hc hmax (shift w 2) with h | h | h
    · exact absurd h hw2_nz
    · rw [← shift_succ w 2] at h; exact absurd h hw3_nz
    · rw [← shift_add_two w 2] at h; exact h
  let c' := reflectAt (shift w 5) c
  have hc' : (cycleGraph n).IsSPackingColoring S c' :=
    isSPackingColoring_cycleGraph_reflectAt (shift w 5) hc
  have h'1 : c' (shift 0 1) = 0 := (reflectAt_shift w c 5 1 (by decide)).trans hw4
  have h'2 : c' (shift 0 2) = c (shift w 3) := reflectAt_shift w c 5 2 (by decide)
  have h'3 : c' (shift 0 3) = c (shift w 2) := reflectAt_shift w c 5 3 (by decide)
  have h'4 : c' (shift 0 4) = 0 := (reflectAt_shift w c 5 4 (by decide)).trans hw1
  have hadj : c (shift w 2) ≠ c (shift w 3) := by
    intro heq
    have hpos := S.pos_apply (c (shift w 2)).val
    exact cycleGraph_four_shift_ne hn hc w 2 3 (by decide) (by decide) (c (shift w 2))
      (by omega) rfl heq.symm
  rcases fin4_cases (c (shift w 2)) with ha | ha | ha | ha <;>
    rcases fin4_cases (c (shift w 3)) with hb | hb | hb | hb
  · exact hw2_nz ha
  · exact hw2_nz ha
  · exact hw2_nz ha
  · exact hw2_nz ha
  · exact hw3_nz hb
  · exact hadj (ha.trans hb.symm)
  · exact claims2_3_not_one_pair hn (by omega) (by omega) (by omega) (by omega)
      hc w hw1 ha (Or.inl hb) rfl hw4
  · exact claims2_3_not_one_pair hn (by omega) (by omega) (by omega) (by omega)
      hc w hw1 ha (Or.inr hb) rfl hw4
  · exact hw3_nz hb
  · exact claims2_3_not_one_pair hn (by omega) (by omega) (by omega) (by omega)
      hc' 0 h'1 (h'2.trans hb) (Or.inl (h'3.trans ha)) rfl h'4
  · exact hadj (ha.trans hb.symm)
  · exact claim4_not_three_two hn (by omega) (by omega) (by omega) (by omega)
      hc' 0 (h'2.trans hb) (h'3.trans ha) h'4
  · exact hw3_nz hb
  · exact claims2_3_not_one_pair hn (by omega) (by omega) (by omega) (by omega)
      hc' 0 h'1 (h'2.trans hb) (Or.inr (h'3.trans ha)) rfl h'4
  · exact claim4_not_three_two hn (by omega) (by omega) (by omega) (by omega) hc w ha hb hw4
  · exact hadj (ha.trans hb.symm)

end Odd1355

/-! ### 3. Table 2 Small-Case Bridge and Main Theorem (`\label{thm-4.2}`) -/

section MainTheorem

private lemma isSPackingCritical_cycleGraph_le_seven_iff {n : ℕ} (hn3 : 3 ≤ n) (hn7 : n ≤ 7)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 = 3) (h2 : 4 ≤ S 2) (h3 : 4 ≤ S 3) :
    (cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by
  rcases Nat.eq_or_lt_of_le hn3 with rfl | hn4
  · rw [isSPackingCritical_cycleGraph_three_iff S]
    simp [h0]
  rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_four_of_ge h0 (by omega),
      spackingChromaticNumber_cycleGraph_four h0 (by omega)]
    decide
  rcases Nat.eq_or_lt_of_le hn5 with rfl | hn6
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_five_of_ge h0 (by omega),
      spackingChromaticNumber_cycleGraph_five h0 (by omega)]
    decide
  rcases Nat.eq_or_lt_of_le hn6 with rfl | hn7'
  · rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_six_of_ge h0 (by omega) (by omega),
      spackingChromaticNumber_cycleGraph_six h0 (by omega) (by omega)]
    decide
  · have hn_eq7 : n = 7 := by omega
    subst hn_eq7
    rw [isSPackingCritical_cycleGraph_iff (by decide) S,
      spackingChromaticNumber_pathGraph_seven_of_ge h0 (by omega) (by omega),
      spackingChromaticNumber_cycleGraph_seven_of_three h0 (by omega) h2 h3]
    decide

private lemma not_isSPackingColorable_cycleGraph_four_of_gap_six_eight {n : ℕ}
    (hn : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 17) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) (h3 : 5 ≤ S 3) :
    ¬ (cycleGraph n).IsSPackingColorable S 4 := by
  intro hcol
  obtain ⟨gs, hlen, hsum, hbd⟩ :=
    cycleGraph_colorable_four_sum_gaps (by omega) h0 h1 h2 (by omega) hcol
  rcases gs with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · have ha := hbd a (by simp)
    have hb := hbd b (by simp)
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    omega
  · have ha := hbd a (by simp)
    have hb := hbd b (by simp)
    have hc' := hbd c (by simp)
    simp only [List.sum_cons] at hsum
    omega

private lemma isSPackingCritical_cycleGraph_split_eight {n : ℕ} (hn : 3 ≤ n)
    {S : PackingSequence} (h0 : S 0 = 1) (h1 : S 1 = 3)
    (h2_lo : 4 ≤ S 2) (h2_hi : S 2 ≤ 7) (h3_lo : 4 ≤ S 3) (h3_hi : S 3 ≤ 7)
    {P : Prop}
    (hsmall : n ≤ 7 → ((n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7) ↔ P))
    (hlarge : 8 ≤ n → (((4 : ℕ∞) < (cycleGraph n).spackingChromaticNumber S) ↔ P)) :
    (cycleGraph n).IsSPackingCritical S ↔ P := by
  by_cases hn7 : n ≤ 7
  · rw [isSPackingCritical_cycleGraph_le_seven_iff hn hn7 h0 h1 h2_lo h3_lo]
    exact hsmall hn7
  · have hn8 : 8 ≤ n := by omega
    rw [isSPackingCritical_cycleGraph_iff (by omega) S,
      spackingChromaticNumber_pathGraph_of_eight_le hn8 h0 (by omega) (by omega)
        h2_lo h2_hi h3_hi]
    exact hlarge hn8

/-- Theorem 4.2(i): for `S ∈ InS4 1 3 4 4` and `3 ≤ n`, `cycleGraph n` is $\chi_S$-critical if
and only if `n ∈ {3, 5, 6, 7, 9}`. -/
theorem thm_4_2_i {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS4 1 3 4 4 S) :
    (cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 := by
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 4 4 S).mp hS
  refine isSPackingCritical_cycleGraph_split_eight hn h0 h1 (by omega) (by omega) (by omega)
    (by omega) (fun _ ↦ by omega) (fun hn8 ↦ ?_)
  constructor
  · intro hlt
    by_contra hne9
    have hcyc : (cycleGraph n).spackingChromaticNumber S ≤ 4 :=
      spackingChromaticNumber_le_of_isSPackingColorable
        (isSPackingColorable_cycleGraph_four_1344 hn8 (by omega) hS)
    exact absurd (lt_of_lt_of_le hlt hcyc) (lt_irrefl _)
  · intro hcase
    have hn9 : n = 9 := by omega
    subst hn9
    by_contra! hle
    obtain ⟨gs, hlen, hsum, hbd⟩ := cycleGraph_colorable_four_sum_gaps le_rfl h0 (by omega)
      (by omega) (by omega) (spackingChromaticNumber_le_iff.mp hle)
    rcases gs with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hlen
    · simp at hlen
    · have ha := hbd a (by simp)
      have hb := hbd b (by simp)
      simp only [List.sum_cons] at hsum
      omega

/-- Theorem 4.2(ii): for `S ∈ InS4 1 3 4 5` and `3 ≤ n`, `cycleGraph n` is $\chi_S$-critical if
and only if `n ∈ {3, 5, 6, 7, 9, 10, 11, 15, 17, 23}`. -/
theorem thm_4_2_ii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS4 1 3 4 5 S) :
    (cycleGraph n).IsSPackingCritical S ↔
      n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 15 ∨ n = 17 ∨ n = 23 := by
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 4 5 S).mp hS
  refine isSPackingCritical_cycleGraph_split_eight hn h0 h1 (by omega) (by omega) (by omega)
    (by omega) (fun _ ↦ by omega) (fun hn8 ↦ ?_)
  constructor
  · intro hlt
    by_contra hnot
    push Not at hnot
    have hcol : (cycleGraph n).IsSPackingColorable S 4 := by
      rcases Nat.even_or_odd n with heven | hodd
      · exact isSPackingColorable_cycleGraph_four_even_1355 hn8 hnot.2.2.2.2.2.1 heven h0
          (by omega) (by omega) (by omega)
      · have hn13 : 13 ≤ n := by
          obtain ⟨t, rfl⟩ := hodd
          omega
        exact isSPackingColorable_cycleGraph_four_odd_1345 hn13 hodd
          hnot.2.2.2.2.2.2.2.1 hnot.2.2.2.2.2.2.2.2.1 hnot.2.2.2.2.2.2.2.2.2 hS
    have hcyc : (cycleGraph n).spackingChromaticNumber S ≤ 4 :=
      spackingChromaticNumber_le_of_isSPackingColorable hcol
    exact absurd (lt_of_lt_of_le hlt hcyc) (lt_irrefl _)
  · intro hcase
    by_contra! hle
    have hcol := spackingChromaticNumber_le_iff.mp hle
    rcases (by omega :
        (n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 17) ∨ n = 15 ∨ n = 23) with hgap | rfl | rfl
    · exact not_isSPackingColorable_cycleGraph_four_of_gap_six_eight hgap h0 (by omega)
        (by omega) (by omega) hcol
    · exact not_isSPackingColorable_cycleGraph_15_four h0 (by omega) (by omega) (by omega) hcol
    · exact not_isSPackingColorable_cycleGraph_23_four h0 (by omega) (by omega) (by omega) hcol

/-- Theorem 4.2(iii): for `S ∈ InS4 1 3 5 5` and `3 ≤ n`, `cycleGraph n` is $\chi_S$-critical if
and only if `n = 6 ∨ n = 10 ∨ Odd n`. -/
theorem thm_4_2_iii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence} (hS : InS4 1 3 5 5 S) :
    (cycleGraph n).IsSPackingCritical S ↔ n = 6 ∨ n = 10 ∨ Odd n := by
  obtain ⟨h0, h1, h2, h3⟩ := (inS4_iff 1 3 5 5 S).mp hS
  refine isSPackingCritical_cycleGraph_split_eight hn h0 h1 (by omega) (by omega) (by omega)
    (by omega) ?_ (fun hn8 ↦ ?_)
  · intro _
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inr (Or.inr (by decide))
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by decide))
    · rintro (rfl | h10 | ⟨t, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · omega
      · omega
  · constructor
    · intro hlt
      by_contra hnot
      push Not at hnot
      have heven : Even n := hnot.2.2
      have hcyc : (cycleGraph n).spackingChromaticNumber S ≤ 4 :=
        spackingChromaticNumber_le_of_isSPackingColorable
          (isSPackingColorable_cycleGraph_four_even_1355 hn8 hnot.2.1 heven h0
            (by omega) (by omega) (by omega))
      exact absurd (lt_of_lt_of_le hlt hcyc) (lt_irrefl _)
    · intro hcase
      by_contra! hle
      have hcol := spackingChromaticNumber_le_iff.mp hle
      rcases hcase with rfl | rfl | hodd
      · omega
      · exact not_isSPackingColorable_cycleGraph_four_of_gap_six_eight (Or.inr (Or.inl rfl))
          h0 (by omega) (by omega) (by omega) hcol
      · have hn9 : 9 ≤ n := by
          obtain ⟨t, rfl⟩ := hodd
          omega
        exact not_isSPackingColorable_cycleGraph_four_of_odd_1355 hn9 hodd hS hcol

/-- Theorem 4.2: combined characterization of $\chi_S$-critical cycles `cycleGraph n` (`3 ≤ n`)
across the three sequence families `InS4 1 3 4 4`, `InS4 1 3 4 5`, and `InS4 1 3 5 5`. -/
theorem thm_4_2 {n : ℕ} (hn : 3 ≤ n) :
    (∀ {S : PackingSequence}, InS4 1 3 4 4 S →
      ((cycleGraph n).IsSPackingCritical S ↔ n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9)) ∧
    (∀ {S : PackingSequence}, InS4 1 3 4 5 S →
      ((cycleGraph n).IsSPackingCritical S ↔
        n = 3 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 15 ∨ n = 17 ∨ n = 23)) ∧
    (∀ {S : PackingSequence}, InS4 1 3 5 5 S →
      ((cycleGraph n).IsSPackingCritical S ↔ n = 6 ∨ n = 10 ∨ Odd n)) :=
  ⟨fun hS ↦ thm_4_2_i hn hS, fun hS ↦ thm_4_2_ii hn hS, fun hS ↦ thm_4_2_iii hn hS⟩

end MainTheorem

end Papers.arxiv_2604_02267
