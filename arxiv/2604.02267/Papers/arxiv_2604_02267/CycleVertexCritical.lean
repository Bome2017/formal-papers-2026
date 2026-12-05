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

public import Papers.arxiv_2604_02267.CycleCritical41
public import Papers.arxiv_2604_02267.CycleCritical42
public import Papers.arxiv_2604_02267.CycleCritical43

/-!
# Characterization of $\chi_S$-Vertex-Critical Cycles over $\mathcal{S}(4)$

Formalization under standard Lean axioms of Theorem 5.1 (`\label{thm:vertexcritical}`) from
Section 5 of *S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`).

## Main declarations

* `thm_vertexcritical_i`: characterization of $\chi_S$-vertex-critical cycles for
  $S \in \mathcal{S}_{1,2,4,4} \cup \mathcal{S}_{1,3,4,4}$ (`n ≤ 9`).
* `thm_vertexcritical_ii`: characterization of $\chi_S$-vertex-critical cycles for
  $S \in \mathcal{S}_{1,2,\overline{4},5}$ (`n ≤ 11 ∨ n = 17`).
* `thm_vertexcritical_iii`: characterization of $\chi_S$-vertex-critical cycles for
  $S \in \mathcal{S}_{1,2,\overline{4},6}$
  (`n ≤ 13 ∨ n ∈ {17, 18, 19, 20, 25, 26, 27, 33, 34, 41}`).
* `thm_vertexcritical_iv`: characterization of $\chi_S$-vertex-critical cycles for
  $S \in \mathcal{S}_{1,3,4,5}$ (`n ≤ 11 ∨ n ∈ {15, 17, 23}`).
* `thm_vertexcritical_v`: characterization of $\chi_S$-vertex-critical cycles for
  $S \in \mathcal{S}_{1,3,5,5}$ (`n ≤ 10 ∨ Odd n`).
* `thm_vertexcritical_vi`: characterization of $\chi_S$-vertex-critical cycles for
  $S \in \mathcal{S}_{1,2,\overline{4},7} \cup \mathcal{S}_{1,3,\overline{4},7} \cup
  \mathcal{S}_{1,3,\overline{5},6}$ (`¬(8 ∣ n) ∨ n = 8`).
* `thm_vertexcritical`: unified six-part theorem combining `(i)`–`(vi)`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:vertex-critical-cycles}`, Theorem 5.1
`\label{thm:vertexcritical}`, lines 618–655) of `S-critical-A.tex`
(`arXiv:2604.02267`).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Reduction from Vertex-Criticality to Edge-Criticality on Cycles -/

section Helpers

private lemma inSClass_four_of_inS4 {a₂ a₃ a₄ : ℕ} (ha₂ : a₂ = 2 ∨ a₂ = 3)
    (ha₃_lo : 4 ≤ a₃) (ha₃_hi : a₃ ≤ 7) (ha₄ : a₄ ≤ 7)
    {S : PackingSequence} (hS : InS4 1 a₂ a₃ a₄ S) :
    InSClass 4 S := by
  rw [inS4_iff] at hS
  rw [inSClass_four_iff]
  refine ⟨hS.1, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma inSClass_four_of_inS4Bar3 {a₂ a₃ a₄ : ℕ} (ha₂ : a₂ = 2 ∨ a₂ = 3)
    (ha₃ : 4 ≤ a₃) (ha₄ : a₄ ≤ 7)
    {S : PackingSequence} (hS : InS4Bar3 1 a₂ a₃ a₄ S) :
    InSClass 4 S := by
  rw [inS4Bar3_iff] at hS
  rw [inSClass_four_iff]
  refine ⟨hS.1, ?_, ?_, ?_, ?_⟩ <;> omega

private lemma log_two_eq_of_between {m k : ℕ} (hlo : 2 ^ k ≤ m) (hhi : m < 2 ^ (k + 1)) :
    Nat.log 2 m = k := by
  have hm : m ≠ 0 := by
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : 2 ^ (Nat.log 2 m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hlt
    have hlt_m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) m
    omega
  · have hpow : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 m := Nat.pow_le_pow_right (by decide) hgt
    have hle_m := Nat.pow_log_le_self 2 hm
    omega

private lemma pathGraph_pred_lt_self_iff_of_inSClass_four {n : ℕ} (hn : 3 ≤ n)
    {S : PackingSequence} (hS : InSClass 4 S) :
    (pathGraph (n - 1)).spackingChromaticNumber S < (pathGraph n).spackingChromaticNumber S ↔
      n = 4 ∨ n = 8 := by
  have h1 : (pathGraph (n - 1)).spackingChromaticNumber S =
      ((min 4 (Nat.log 2 (n - 1) + 1) : ℕ) : ℕ∞) :=
    thm_path (by decide) (by omega) hS
  have h2 : (pathGraph n).spackingChromaticNumber S =
      ((min 4 (Nat.log 2 n + 1) : ℕ) : ℕ∞) :=
    thm_path (by decide) (by omega) hS
  rw [h1, h2, Nat.cast_lt]
  by_cases hn4 : n = 4
  · subst hn4
    have hl3 : Nat.log 2 3 = 1 := log_two_eq_of_between (by decide) (by decide)
    have hl4 : Nat.log 2 4 = 2 := log_two_eq_of_between (by decide) (by decide)
    simp [hl3, hl4]
  · by_cases hn8 : n = 8
    · subst hn8
      have hl7 : Nat.log 2 7 = 2 := log_two_eq_of_between (by decide) (by decide)
      have hl8 : Nat.log 2 8 = 3 := log_two_eq_of_between (by decide) (by decide)
      simp [hl7, hl8]
    · simp only [hn4, hn8, or_self, iff_false, not_lt]
      by_cases hn3 : n = 3
      · subst hn3
        have hl2 : Nat.log 2 2 = 1 := log_two_eq_of_between (by decide) (by decide)
        have hl3 : Nat.log 2 3 = 1 := log_two_eq_of_between (by decide) (by decide)
        simp [hl2, hl3]
      · by_cases hn7 : n ≤ 7
        · have hl_pred : Nat.log 2 (n - 1) = 2 :=
            log_two_eq_of_between (by omega : 2 ^ 2 ≤ n - 1) (by omega : n - 1 < 2 ^ 3)
          have hl_self : Nat.log 2 n = 2 :=
            log_two_eq_of_between (by omega : 2 ^ 2 ≤ n) (by omega : n < 2 ^ 3)
          simp [hl_pred, hl_self]
        · have hm_pred : 3 ≤ Nat.log 2 (n - 1) :=
            Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ n - 1)
          have hm_self : 3 ≤ Nat.log 2 n :=
            Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ n)
          have hmin1 : min 4 (Nat.log 2 (n - 1) + 1) = 4 := min_eq_left (by omega)
          have hmin2 : min 4 (Nat.log 2 n + 1) = 4 := min_eq_left (by omega)
          omega

private lemma cycleGraph_isSPackingVertexCritical_iff_or {n : ℕ} (hn : 3 ≤ n)
    {S : PackingSequence} (hS : InSClass 4 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔
      (cycleGraph n).IsSPackingCritical S ∨ n = 4 ∨ n = 8 := by
  rw [isSPackingVertexCritical_cycleGraph_iff (by omega) S,
    isSPackingCritical_cycleGraph_iff hn S,
    ← pathGraph_pred_lt_self_iff_of_inSClass_four hn hS]
  have hle1 : (pathGraph (n - 1)).spackingChromaticNumber S ≤
      (pathGraph n).spackingChromaticNumber S :=
    spackingChromaticNumber_pathGraph_le_of_le (by omega) S
  have hle2 : (pathGraph n).spackingChromaticNumber S ≤
      (cycleGraph n).spackingChromaticNumber S :=
    spackingChromaticNumber_pathGraph_le_cycleGraph n S
  constructor
  · intro hlt
    rcases lt_or_eq_of_le hle1 with hlt1 | heq1
    · exact Or.inr hlt1
    · rw [heq1] at hlt
      exact Or.inl hlt
  · rintro (hlt2 | hlt1)
    · exact lt_of_le_of_lt hle1 hlt2
    · exact lt_of_lt_of_le hlt1 hle2

end Helpers

/-! ### 2. Main Vertex-Criticality Classification (Theorem 5.1) -/

section MainTheorem

/-- Theorem 5.1 (i): for `3 ≤ n` and $S \in \mathcal{S}_{1,2,4,4} \cup \mathcal{S}_{1,3,4,4}$,
`cycleGraph n` is $\chi_S$-vertex-critical if and only if `n ≤ 9`. -/
theorem thm_vertexcritical_i {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4 1 2 4 4 S ∨ InS4 1 3 4 4 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 9 := by
  rcases hS with hS | hS
  · have hS4 := inSClass_four_of_inS4 (Or.inl rfl) (by decide) (by decide) (by decide) hS
    rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_1_i hn hS]
    omega
  · have hS4 := inSClass_four_of_inS4 (Or.inr rfl) (by decide) (by decide) (by decide) hS
    rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_2_i hn hS]
    omega

/-- Theorem 5.1 (ii): for `3 ≤ n` and $S \in \mathcal{S}_{1,2,\overline{4},5}$,
`cycleGraph n` is $\chi_S$-vertex-critical if and only if `n ≤ 11 ∨ n = 17`. -/
theorem thm_vertexcritical_ii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4Bar3 1 2 4 5 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 11 ∨ n = 17 := by
  have hS4 := inSClass_four_of_inS4Bar3 (Or.inl rfl) (by decide) (by decide) hS
  rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_1_ii hn hS]
  omega

/-- Theorem 5.1 (iii): for `3 ≤ n` and $S \in \mathcal{S}_{1,2,\overline{4},6}$,
`cycleGraph n` is $\chi_S$-vertex-critical if and only if
`n ≤ 13 ∨ n ∈ {17, 18, 19, 20, 25, 26, 27, 33, 34, 41}`. -/
theorem thm_vertexcritical_iii {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4Bar3 1 2 4 6 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔
      n ≤ 13 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨
        n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 33 ∨ n = 34 ∨ n = 41 := by
  have hS4 := inSClass_four_of_inS4Bar3 (Or.inl rfl) (by decide) (by decide) hS
  rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_1_iii hn hS]
  omega

/-- Theorem 5.1 (iv): for `3 ≤ n` and $S \in \mathcal{S}_{1,3,4,5}$,
`cycleGraph n` is $\chi_S$-vertex-critical if and only if `n ≤ 11 ∨ n ∈ {15, 17, 23}`. -/
theorem thm_vertexcritical_iv {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4 1 3 4 5 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 11 ∨ n = 15 ∨ n = 17 ∨ n = 23 := by
  have hS4 := inSClass_four_of_inS4 (Or.inr rfl) (by decide) (by decide) (by decide) hS
  rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_2_ii hn hS]
  omega

/-- Theorem 5.1 (v): for `3 ≤ n` and $S \in \mathcal{S}_{1,3,5,5}$,
`cycleGraph n` is $\chi_S$-vertex-critical if and only if `n ≤ 10 ∨ Odd n`. -/
theorem thm_vertexcritical_v {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4 1 3 5 5 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 10 ∨ Odd n := by
  have hS4 := inSClass_four_of_inS4 (Or.inr rfl) (by decide) (by decide) (by decide) hS
  rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_2_iii hn hS]
  constructor
  · rintro ((rfl | rfl | hodd) | rfl | rfl)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr hodd
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · rintro (hle | hodd)
    · interval_cases n <;> first | exact Or.inl (Or.inr (Or.inr (by decide))) | omega
    · exact Or.inl (Or.inr (Or.inr hodd))

/-- Theorem 5.1 (vi): for `3 ≤ n` and
$S \in \mathcal{S}_{1,2,\overline{4},7} \cup \mathcal{S}_{1,3,\overline{4},7} \cup
\mathcal{S}_{1,3,\overline{5},6}$,
`cycleGraph n` is $\chi_S$-vertex-critical if and only if `¬ (8 ∣ n) ∨ n = 8`. -/
theorem thm_vertexcritical_vi {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4Bar3 1 2 4 7 S ∨ InS4Bar3 1 3 4 7 S ∨ InS4Bar3 1 3 5 6 S) :
    (cycleGraph n).IsSPackingVertexCritical S ↔ ¬ (8 ∣ n) ∨ n = 8 := by
  have hS4 : InSClass 4 S := by
    rcases hS with h | h | h
    · exact inSClass_four_of_inS4Bar3 (Or.inl rfl) (by decide) (by decide) h
    · exact inSClass_four_of_inS4Bar3 (Or.inr rfl) (by decide) (by decide) h
    · exact inSClass_four_of_inS4Bar3 (Or.inr rfl) (by decide) (by decide) h
  rw [cycleGraph_isSPackingVertexCritical_iff_or hn hS4, thm_4_3 hn hS]
  constructor
  · rintro (⟨hndvd, _⟩ | rfl | rfl)
    · exact Or.inl hndvd
    · exact Or.inl (by decide)
    · exact Or.inr rfl
  · rintro (hndvd | rfl)
    · by_cases hn4 : n = 4
      · exact Or.inr (Or.inl hn4)
      · exact Or.inl ⟨hndvd, hn4⟩
    · exact Or.inr (Or.inr rfl)

/-- Theorem 5.1 (`\label{thm:vertexcritical}`): complete characterization of
$\chi_S$-vertex-critical cycles `cycleGraph n` (`3 ≤ n`) for every packing sequence
$S \in \mathcal{S}(4)$. -/
theorem thm_vertexcritical {n : ℕ} (hn : 3 ≤ n) (S : PackingSequence) :
    ((InS4 1 2 4 4 S ∨ InS4 1 3 4 4 S) →
      ((cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 9)) ∧
    (InS4Bar3 1 2 4 5 S →
      ((cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 11 ∨ n = 17)) ∧
    (InS4Bar3 1 2 4 6 S →
      ((cycleGraph n).IsSPackingVertexCritical S ↔
        n ≤ 13 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨
          n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 33 ∨ n = 34 ∨ n = 41)) ∧
    (InS4 1 3 4 5 S →
      ((cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 11 ∨ n = 15 ∨ n = 17 ∨ n = 23)) ∧
    (InS4 1 3 5 5 S →
      ((cycleGraph n).IsSPackingVertexCritical S ↔ n ≤ 10 ∨ Odd n)) ∧
    ((InS4Bar3 1 2 4 7 S ∨ InS4Bar3 1 3 4 7 S ∨ InS4Bar3 1 3 5 6 S) →
      ((cycleGraph n).IsSPackingVertexCritical S ↔ ¬ (8 ∣ n) ∨ n = 8)) :=
  ⟨fun hS ↦ thm_vertexcritical_i hn hS,
   fun hS ↦ thm_vertexcritical_ii hn hS,
   fun hS ↦ thm_vertexcritical_iii hn hS,
   fun hS ↦ thm_vertexcritical_iv hn hS,
   fun hS ↦ thm_vertexcritical_v hn hS,
   fun hS ↦ thm_vertexcritical_vi hn hS⟩

end MainTheorem

end Papers.arxiv_2604_02267
