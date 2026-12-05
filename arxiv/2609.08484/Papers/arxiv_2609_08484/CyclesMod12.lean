module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Jakovac, Michael S. Lang, "Sequence
   b-colorings in graphs", arXiv:2609.08484, https://arxiv.org/abs/2609.08484. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_08484.Defs
public import Papers.arxiv_2609_08484.CyclesBasic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Sequence b-Colorings of Cycles: Complete Three-Term Characterization Modulo 12

Formalizes the complete classification of three-term sequences realized by cycle graphs `C_n`,
covering the degenerate cases `n = 3` and `n = 4`, the explicit modulo-12 tables of maximal
realized sequences and minimal non-realized sequences for `n ≥ 5`, their maximality, minimality,
and gaplessness, and the two extremal corollaries for `(t, 1, 1)` and `(t, t, t)`.

## Main declarations

- Small cycles: `cycleGraph_three_realizesFinSeq3_iff`, `cycleGraph_four_not_realizesFinSeq3`.
- Explicit modulo-12 tables: `cycleRealizedMaxList`, `cycleForbiddenMinList`.
- Maximality, minimality, and completeness (`n ≥ 5`): `mem_cycleRealizedMaxList_valid`,
  `mem_cycleRealizedMaxList_realizes`, `mem_cycleRealizedMaxList_isMaximalRealization`,
  `mem_cycleForbiddenMinList_valid`, `mem_cycleForbiddenMinList_not_realizes`,
  `mem_cycleForbiddenMinList_isMinimalNonRealization`,
  `cycleGraph_realizesFinSeq3_iff_mem_table1`, `cycleGraph_realizesFinSeq3_iff_not_mem_table2`.
- Extremal corollaries: `cycleGraph_realizes_t11_iff`, `cycleGraph_max_t11`,
  `cycleGraph_realizes_ttt_iff`, `cycleGraph_max_ttt`.

## Source correspondence

- `s-b-colorings-final.tex` (`arXiv:2609.08484`), Section 4
  (`\label{s:cycles}`, lines 366–449):
  - Proposition `\label{p:mod12}` (lines 366–439): `cycleGraph_three_realizesFinSeq3_iff`,
    `cycleGraph_four_not_realizesFinSeq3`, `cycleRealizedMaxList`, `cycleForbiddenMinList`,
    `mem_cycleRealizedMaxList_isMaximalRealization`,
    `mem_cycleForbiddenMinList_isMinimalNonRealization`,
    `cycleGraph_realizesFinSeq3_iff_mem_table1`,
    `cycleGraph_realizesFinSeq3_iff_not_mem_table2`.
  - Lines 443–445 (Corollary 1): `cycleGraph_realizes_t11_iff`, `cycleGraph_max_t11`.
  - Lines 447–449 (Corollary 2): `cycleGraph_realizes_ttt_iff`, `cycleGraph_max_ttt`.
-/

public section

open SimpleGraph

namespace Papers.arxiv_2609_08484

/-! ### 1. `finSeq3` Helpers and Small Cycles (`C_3` and `C_4`) -/

private lemma finSeq3_eq_self (s : Fin 3 → ℕ) : s = finSeq3 (s 0) (s 1) (s 2) := by
  ext i; fin_cases i <;> simp

private lemma finSeq3_congr {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (hc : c₁ = c₂) : finSeq3 a₁ b₁ c₁ = finSeq3 a₂ b₂ c₂ := by
  subst ha hb hc; rfl

private lemma le_finSeq3_iff {s : Fin 3 → ℕ} {a b c : ℕ} :
    s ≤ finSeq3 a b c ↔ s 0 ≤ a ∧ s 1 ≤ b ∧ s 2 ≤ c := by
  rw [Pi.le_def]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa⟩

private lemma finSeq3_le_self_iff {a b c : ℕ} {s : Fin 3 → ℕ} :
    finSeq3 a b c ≤ s ↔ a ≤ s 0 ∧ b ≤ s 1 ∧ c ≤ s 2 := by
  rw [Pi.le_def]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1, by simpa using h 2⟩,
    fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> simpa⟩

/-- Among valid three-term sequences, `C_3` only realizes `(1, 1, 1)`. -/
theorem cycleGraph_three_realizesFinSeq3_iff {s : Fin 3 → ℕ} (hs : IsValidFinSeq s) :
    RealizesFinSeq (cycleGraph 3) s ↔ s = finSeq3 1 1 1 := by
  constructor
  · intro hreal
    obtain ⟨_, hant, hpos⟩ := isValidFinSeq_iff.mp hs
    have h1 : 1 ≤ s 2 := hpos 2
    have h21 : s 2 ≤ s 1 := hant (by decide : (1 : Fin 3) ≤ 2)
    have h10 : s 1 ≤ s 0 := hant (by decide : (0 : Fin 3) ≤ 1)
    rw [finSeq3_eq_self s] at hreal
    have hle := realizesFinSeq3_cycleGraph_two_mul_add_le (by omega) (by omega) h1 hreal
    rw [finSeq3_eq_self s]
    exact finSeq3_congr (by omega) (by omega) (by omega)
  · rintro rfl
    exact realizes_cycleGraph_four_mul_add_three_mul (r := 0) (s := 1) le_rfl rfl

/-- The `4`-cycle realizes no three-term sequence (with positive entries). -/
theorem cycleGraph_four_not_realizesFinSeq3 {s : Fin 3 → ℕ} (hs : ∀ i : Fin 3, 1 ≤ s i) :
    ¬ RealizesFinSeq (cycleGraph 4) s := by
  intro hreal
  obtain ⟨c, hc⟩ := realizesFinSeq_iff.mp hreal
  have hle : 3 ≤ bChromaticNumber (cycleGraph 4) :=
    le_bChromaticNumber (by decide) c (hc.surjective hs) (hc.isBColoring hs)
  rw [bChromaticNumber_cycleGraph_four] at hle
  omega

/-! ### 2. Modulo-12 Tables of Maximal Realized and Minimal Forbidden Sequences -/

/-- Table 1 of Proposition `p:mod12`: maximal three-term sequences realized by `C_n` (`n ≥ 5`). -/
def cycleRealizedMaxList (n : ℕ) : List (Fin 3 → ℕ) :=
  let k := n / 12
  match n % 12 with
  | 0 => (List.range k).map fun m ↦ let i := m + 1; finSeq3 (6 * k - 2 * i) (4 * i) (4 * i)
  | 1 => (List.range k).map fun m ↦
      let i := m + 1; finSeq3 (6 * k - 2 * i + 1) (4 * i - 1) (4 * i - 1)
  | 2 => finSeq3 (4 * k) (4 * k) (4 * k) :: (List.range k).map fun m ↦
      let i := m + 1; finSeq3 (6 * k - 2 * i + 2) (4 * i - 2) (4 * i - 2)
  | 3 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 1) (4 * i + 1) (4 * i + 1)
  | 4 => (List.range k).map fun m ↦ let i := m + 1; finSeq3 (6 * k - 2 * i + 2) (4 * i) (4 * i)
  | 5 => finSeq3 (4 * k + 1) (4 * k + 1) (4 * k + 1) :: (List.range k).map fun m ↦
      let i := m + 1; finSeq3 (6 * k - 2 * i + 3) (4 * i - 1) (4 * i - 1)
  | 6 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 2) (4 * i + 2) (4 * i + 2)
  | 7 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (4 * i + 1) (4 * i + 1)
  | 8 => finSeq3 (4 * k + 2) (4 * k + 2) (4 * k + 2) :: (List.range k).map fun m ↦
      let i := m + 1; finSeq3 (6 * k - 2 * i + 4) (4 * i) (4 * i)
  | 9 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (4 * i + 3) (4 * i + 3)
  | 10 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 4) (4 * i + 2) (4 * i + 2)
  | 11 => finSeq3 (4 * k + 3) (4 * k + 3) (4 * k + 3) :: (List.range (k + 1)).map fun i ↦
      finSeq3 (6 * k - 2 * i + 5) (4 * i + 1) (4 * i + 1)
  | _ => []

lemma cycleRealizedMaxList_def (n : ℕ) :
    cycleRealizedMaxList n =
      let k := n / 12
      match n % 12 with
      | 0 => (List.range k).map fun m ↦ let i := m + 1; finSeq3 (6 * k - 2 * i) (4 * i) (4 * i)
      | 1 => (List.range k).map fun m ↦
          let i := m + 1; finSeq3 (6 * k - 2 * i + 1) (4 * i - 1) (4 * i - 1)
      | 2 => finSeq3 (4 * k) (4 * k) (4 * k) :: (List.range k).map fun m ↦
          let i := m + 1; finSeq3 (6 * k - 2 * i + 2) (4 * i - 2) (4 * i - 2)
      | 3 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 1) (4 * i + 1) (4 * i + 1)
      | 4 => (List.range k).map fun m ↦ let i := m + 1; finSeq3 (6 * k - 2 * i + 2) (4 * i) (4 * i)
      | 5 => finSeq3 (4 * k + 1) (4 * k + 1) (4 * k + 1) :: (List.range k).map fun m ↦
          let i := m + 1; finSeq3 (6 * k - 2 * i + 3) (4 * i - 1) (4 * i - 1)
      | 6 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 2) (4 * i + 2) (4 * i + 2)
      | 7 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (4 * i + 1) (4 * i + 1)
      | 8 => finSeq3 (4 * k + 2) (4 * k + 2) (4 * k + 2) :: (List.range k).map fun m ↦
          let i := m + 1; finSeq3 (6 * k - 2 * i + 4) (4 * i) (4 * i)
      | 9 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (4 * i + 3) (4 * i + 3)
      | 10 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 4) (4 * i + 2) (4 * i + 2)
      | 11 => finSeq3 (4 * k + 3) (4 * k + 3) (4 * k + 3) :: (List.range (k + 1)).map fun i ↦
          finSeq3 (6 * k - 2 * i + 5) (4 * i + 1) (4 * i + 1)
      | _ => [] := by rfl

/-- Table 2 of Proposition `p:mod12`: minimal three-term sequences not realized by `C_n`
(`n ≥ 5`). -/
def cycleForbiddenMinList (n : ℕ) : List (Fin 3 → ℕ) :=
  let k := n / 12
  match n % 12 with
  | 0 => (List.range k).map fun m ↦ let i := m + 1; finSeq3 (6 * k - 2 * i + 1) (4 * i - 3) 1
  | 1 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i) (max (4 * i) 1) 1
  | 2 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 1) (max (4 * i - 1) 1) 1
  | 3 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 2) (max (4 * i - 2) 1) 1
  | 4 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 1) (4 * i + 1) 1
  | 5 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 2) (max (4 * i) 1) 1
  | 6 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (max (4 * i - 1) 1) 1
  | 7 => finSeq3 (6 * k + 4) 1 1 :: (List.range (k + 1)).map fun i ↦
      finSeq3 (6 * k - 2 * i + 2) (4 * i + 2) 1
  | 8 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (4 * i + 1) 1
  | 9 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 4) (max (4 * i) 1) 1
  | 10 => finSeq3 (6 * k + 5) 1 1 :: (List.range (k + 1)).map fun i ↦
      finSeq3 (6 * k - 2 * i + 3) (4 * i + 3) 1
  | 11 => finSeq3 (6 * k + 6) 1 1 :: (List.range (k + 1)).map fun i ↦
      finSeq3 (6 * k - 2 * i + 4) (4 * i + 2) 1
  | _ => []

lemma cycleForbiddenMinList_def (n : ℕ) :
    cycleForbiddenMinList n =
      let k := n / 12
      match n % 12 with
      | 0 => (List.range k).map fun m ↦ let i := m + 1; finSeq3 (6 * k - 2 * i + 1) (4 * i - 3) 1
      | 1 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i) (max (4 * i) 1) 1
      | 2 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 1) (max (4 * i - 1) 1) 1
      | 3 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 2) (max (4 * i - 2) 1) 1
      | 4 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 1) (4 * i + 1) 1
      | 5 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 2) (max (4 * i) 1) 1
      | 6 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (max (4 * i - 1) 1) 1
      | 7 => finSeq3 (6 * k + 4) 1 1 :: (List.range (k + 1)).map fun i ↦
          finSeq3 (6 * k - 2 * i + 2) (4 * i + 2) 1
      | 8 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 3) (4 * i + 1) 1
      | 9 => (List.range (k + 1)).map fun i ↦ finSeq3 (6 * k - 2 * i + 4) (max (4 * i) 1) 1
      | 10 => finSeq3 (6 * k + 5) 1 1 :: (List.range (k + 1)).map fun i ↦
          finSeq3 (6 * k - 2 * i + 3) (4 * i + 3) 1
      | 11 => finSeq3 (6 * k + 6) 1 1 :: (List.range (k + 1)).map fun i ↦
          finSeq3 (6 * k - 2 * i + 4) (4 * i + 2) 1
      | _ => [] := by rfl

private lemma mod12_cases (n : ℕ) :
    n % 12 = 0 ∨ n % 12 = 1 ∨ n % 12 = 2 ∨ n % 12 = 3 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨
    n % 12 = 6 ∨ n % 12 = 7 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 12 = 10 ∨ n % 12 = 11 := by
  omega

private lemma t1_entry_core {n r s' a : ℕ} (ha : a = 2 * r + s') (hs : 1 ≤ s') (hss : s' ≤ a)
    (hn : n = 4 * r + 3 * s') {P : Prop} :
    IsValidFinSeq (finSeq3 a s' s') ∧ RealizesFinSeq (cycleGraph n) (finSeq3 a s' s') ∧
      ((2 * (finSeq3 a s' s') 0 + (finSeq3 a s' s') 1 = n ∧
        (finSeq3 a s' s') 1 = (finSeq3 a s' s') 2) ∨ P) := by
  subst ha
  exact ⟨isValidFinSeq_finSeq3_iff.mpr ⟨hs, le_rfl, hss⟩,
    realizes_cycleGraph_four_mul_add_three_mul hs hn, Or.inl ⟨by simp; omega, by simp⟩⟩

private lemma t1_kkk_ok {n s' : ℕ} (hs : 1 ≤ s') (hn : n = 3 * s' + 2) :
    IsValidFinSeq (finSeq3 s' s' s') ∧ RealizesFinSeq (cycleGraph n) (finSeq3 s' s' s') :=
  ⟨isValidFinSeq_finSeq3_iff.mpr ⟨hs, le_rfl, le_rfl⟩,
    realizes_cycleGraph_three_mul_add_two hs hn⟩

private lemma t1_spec_core {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ} (hs : s ∈ cycleRealizedMaxList n) :
    IsValidFinSeq s ∧ RealizesFinSeq (cycleGraph n) s ∧
      ((2 * s 0 + s 1 = n ∧ s 1 = s 2) ∨
        (3 * s 0 + 2 = n ∧ s 0 = s 1 ∧ s 1 = s 2 ∧
          ∀ t ∈ cycleRealizedMaxList n, 2 * t 0 + t 1 = n → t 1 < s 0)) := by
  rw [cycleRealizedMaxList_def] at hs
  set k := n / 12
  have hk_eq : n = 12 * k + n % 12 := (Nat.div_add_mod n 12).symm
  rcases mod12_cases n with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    rw [hj] at hs hk_eq <;> dsimp only at hs
  · rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
    exact t1_entry_core (r := 3 * k - 3 * (m + 1)) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
    exact t1_entry_core (r := 3 * k - 3 * (m + 1) + 1) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_cons.mp hs with rfl | hs'
    · have hok := t1_kkk_ok (n := n) (s' := 4 * k) (by omega) (by omega)
      refine ⟨hok.1, hok.2, Or.inr ⟨by simp; omega, by simp, by simp, fun t ht hsum ↦ ?_⟩⟩
      rw [cycleRealizedMaxList_def, hj] at ht; dsimp only at ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp at hsum; omega
      · rcases List.mem_map.mp ht' with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm; simp; omega
    · rcases List.mem_map.mp hs' with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
      exact t1_entry_core (r := 3 * k - 3 * (m + 1) + 2) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t1_entry_core (r := 3 * k - 3 * i) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
    exact t1_entry_core (r := 3 * k - 3 * (m + 1) + 1) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_cons.mp hs with rfl | hs'
    · have hok := t1_kkk_ok (n := n) (s' := 4 * k + 1) (by omega) (by omega)
      refine ⟨hok.1, hok.2, Or.inr ⟨by simp; omega, by simp, by simp, fun t ht hsum ↦ ?_⟩⟩
      rw [cycleRealizedMaxList_def, hj] at ht; dsimp only at ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp at hsum; omega
      · rcases List.mem_map.mp ht' with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm; simp; omega
    · rcases List.mem_map.mp hs' with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
      exact t1_entry_core (r := 3 * k - 3 * (m + 1) + 2) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t1_entry_core (r := 3 * k - 3 * i) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t1_entry_core (r := 3 * k - 3 * i + 1) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_cons.mp hs with rfl | hs'
    · have hok := t1_kkk_ok (n := n) (s' := 4 * k + 2) (by omega) (by omega)
      refine ⟨hok.1, hok.2, Or.inr ⟨by simp; omega, by simp, by simp, fun t ht hsum ↦ ?_⟩⟩
      rw [cycleRealizedMaxList_def, hj] at ht; dsimp only at ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp at hsum; omega
      · rcases List.mem_map.mp ht' with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm; simp; omega
    · rcases List.mem_map.mp hs' with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
      exact t1_entry_core (r := 3 * k - 3 * (m + 1) + 2) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t1_entry_core (r := 3 * k - 3 * i) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t1_entry_core (r := 3 * k - 3 * i + 1) (by omega) (by omega) (by omega) (by omega)
  · rcases List.mem_cons.mp hs with rfl | hs'
    · have hok := t1_kkk_ok (n := n) (s' := 4 * k + 3) (by omega) (by omega)
      refine ⟨hok.1, hok.2, Or.inr ⟨by simp; omega, by simp, by simp, fun t ht hsum ↦ ?_⟩⟩
      rw [cycleRealizedMaxList_def, hj] at ht; dsimp only at ht
      rcases List.mem_cons.mp ht with rfl | ht'
      · simp at hsum; omega
      · rcases List.mem_map.mp ht' with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi; simp; omega
    · rcases List.mem_map.mp hs' with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      exact t1_entry_core (r := 3 * k - 3 * i + 2) (by omega) (by omega) (by omega) (by omega)

private lemma t2_entry_ok {n a b : ℕ} (ha : b ≤ a) (hb : 1 ≤ b) (hodd : Odd (n - a))
    (hlt : n < 2 * a + b + 2) :
    IsValidFinSeq (finSeq3 a b 1) ∧ ¬ RealizesFinSeq (cycleGraph n) (finSeq3 a b 1) :=
  ⟨isValidFinSeq_finSeq3_iff.mpr ⟨le_rfl, hb, ha⟩, fun hreal ↦
    absurd (realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd (by omega) hb le_rfl hreal hodd)
      (by omega)⟩

private lemma t2_entry_inl {n a b : ℕ} (ha : b ≤ a) (hb : 1 ≤ b) (hodd : Odd (n - a))
    (hlt : n < 2 * a + b + 2) (hsum : 2 * a + b = n - 1) {P : Prop} :
    IsValidFinSeq (finSeq3 a b 1) ∧ ¬ RealizesFinSeq (cycleGraph n) (finSeq3 a b 1) ∧
      (finSeq3 a b 1) 2 = 1 ∧ (2 * (finSeq3 a b 1) 0 + (finSeq3 a b 1) 1 = n - 1 ∨ P) :=
  let hok := t2_entry_ok ha hb hodd hlt
  ⟨hok.1, hok.2, by simp, Or.inl (by simp; omega)⟩

private lemma t2_spec_core {n : ℕ} (hn : 5 ≤ n) {u : Fin 3 → ℕ}
    (hu : u ∈ cycleForbiddenMinList n) :
    IsValidFinSeq u ∧ ¬ RealizesFinSeq (cycleGraph n) u ∧ u 2 = 1 ∧
      (2 * u 0 + u 1 = n - 1 ∨
        (u 1 = 1 ∧ ∀ u' ∈ cycleForbiddenMinList n, u' = u ∨ (u' 0 < u 0 ∧ 2 ≤ u' 1))) := by
  rw [cycleForbiddenMinList_def] at hu
  set k := n / 12
  have hk_eq : n = 12 * k + n % 12 := (Nat.div_add_mod n 12).symm
  rcases mod12_cases n with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    rw [hj] at hu hk_eq <;> dsimp only at hu
  · rcases List.mem_map.mp hu with ⟨m, hm, rfl⟩; rw [List.mem_range] at hm
    exact t2_entry_inl (by omega) (by omega) ⟨3 * k + (m + 1) - 1, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hok := t2_entry_ok (n := n) (a := 6 * k) (b := 1)
        (by omega) (by omega) ⟨3 * k, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_map.mp hu' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
      by_cases hi'0 : i' = 0
      · subst hi'0; exact Or.inl rfl
      · exact Or.inr ⟨by simp; omega, by simp; omega⟩
    · exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hok := t2_entry_ok (n := n) (a := 6 * k + 1) (b := 1)
        (by omega) (by omega) ⟨3 * k, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_map.mp hu' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
      by_cases hi'0 : i' = 0
      · subst hi'0; exact Or.inl rfl
      · exact Or.inr ⟨by simp; omega, by simp; omega⟩
    · exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hok := t2_entry_ok (n := n) (a := 6 * k + 2) (b := 1)
        (by omega) (by omega) ⟨3 * k, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_map.mp hu' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
      by_cases hi'0 : i' = 0
      · subst hi'0; exact Or.inl rfl
      · exact Or.inr ⟨by simp; omega, by simp; omega⟩
    · exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 1, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hok := t2_entry_ok (n := n) (a := 6 * k + 2) (b := 1)
        (by omega) (by omega) ⟨3 * k + 1, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_map.mp hu' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
      by_cases hi'0 : i' = 0
      · subst hi'0; exact Or.inl rfl
      · exact Or.inr ⟨by simp; omega, by simp; omega⟩
    · exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 1, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hok := t2_entry_ok (n := n) (a := 6 * k + 3) (b := 1)
        (by omega) (by omega) ⟨3 * k + 1, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_map.mp hu' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
      by_cases hi'0 : i' = 0
      · subst hi'0; exact Or.inl rfl
      · exact Or.inr ⟨by simp; omega, by simp; omega⟩
    · exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 1, by omega⟩ (by omega) (by omega)
  · rcases List.mem_cons.mp hu with rfl | hu'
    · have hok := t2_entry_ok (n := n) (a := 6 * k + 4) (b := 1)
        (by omega) (by omega) ⟨3 * k + 1, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_cons.mp hu' with rfl | hu''
      · exact Or.inl rfl
      · rcases List.mem_map.mp hu'' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
        exact Or.inr ⟨by simp; omega, by simp only [finSeq3_one]; omega⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 2, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 2, by omega⟩ (by omega) (by omega)
  · rcases List.mem_map.mp hu with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
    by_cases hi0 : i = 0
    · subst hi0
      have hok := t2_entry_ok (n := n) (a := 6 * k + 4) (b := 1)
        (by omega) (by omega) ⟨3 * k + 2, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_map.mp hu' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
      by_cases hi'0 : i' = 0
      · subst hi'0; exact Or.inl rfl
      · exact Or.inr ⟨by simp; omega, by simp; omega⟩
    · exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 2, by omega⟩ (by omega) (by omega)
  · rcases List.mem_cons.mp hu with rfl | hu'
    · have hok := t2_entry_ok (n := n) (a := 6 * k + 5) (b := 1)
        (by omega) (by omega) ⟨3 * k + 2, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_cons.mp hu' with rfl | hu''
      · exact Or.inl rfl
      · rcases List.mem_map.mp hu'' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
        exact Or.inr ⟨by simp; omega, by simp only [finSeq3_one]; omega⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 3, by omega⟩ (by omega) (by omega)
  · rcases List.mem_cons.mp hu with rfl | hu'
    · have hok := t2_entry_ok (n := n) (a := 6 * k + 6) (b := 1)
        (by omega) (by omega) ⟨3 * k + 2, by omega⟩ (by omega)
      refine ⟨hok.1, hok.2, by simp, Or.inr ⟨by simp, fun u' hu' ↦ ?_⟩⟩
      rw [cycleForbiddenMinList_def, hj] at hu'; dsimp only at hu'
      rcases List.mem_cons.mp hu' with rfl | hu''
      · exact Or.inl rfl
      · rcases List.mem_map.mp hu'' with ⟨i', hi', rfl⟩; rw [List.mem_range] at hi'
        exact Or.inr ⟨by simp; omega, by simp only [finSeq3_one]; omega⟩
    · rcases List.mem_map.mp hu' with ⟨i, hi, rfl⟩; rw [List.mem_range] at hi
      exact t2_entry_inl (by omega) (by omega) ⟨3 * k + i + 3, by omega⟩ (by omega) (by omega)

private lemma t1_incomp {n : ℕ} (hn : 5 ≤ n) {s₁ s₂ : Fin 3 → ℕ}
    (hs₁ : s₁ ∈ cycleRealizedMaxList n) (hs₂ : s₂ ∈ cycleRealizedMaxList n) (hle : s₁ ≤ s₂) :
    s₁ = s₂ := by
  have hle0 : s₁ 0 ≤ s₂ 0 := hle 0
  have hle1 : s₁ 1 ≤ s₂ 1 := hle 1
  rcases (t1_spec_core hn hs₁).2.2 with ⟨hsum1, heq1⟩ | ⟨h31, h01, h12, hlt1⟩ <;>
    rcases (t1_spec_core hn hs₂).2.2 with ⟨hsum2, heq2⟩ | ⟨h32, h02, h12', hlt2⟩
  · rw [finSeq3_eq_self s₁, finSeq3_eq_self s₂]
    exact finSeq3_congr (by omega) (by omega) (by omega)
  · exfalso; omega
  · exfalso; have := hlt1 s₂ hs₂ hsum2; omega
  · rw [finSeq3_eq_self s₁, finSeq3_eq_self s₂]
    exact finSeq3_congr (by omega) (by omega) (by omega)

private lemma t2_incomp {n : ℕ} (hn : 5 ≤ n) {u₁ u₂ : Fin 3 → ℕ}
    (hu₁ : u₁ ∈ cycleForbiddenMinList n) (hu₂ : u₂ ∈ cycleForbiddenMinList n) (hle : u₁ ≤ u₂) :
    u₁ = u₂ := by
  have hle0 : u₁ 0 ≤ u₂ 0 := hle 0
  have hle1 : u₁ 1 ≤ u₂ 1 := hle 1
  rcases (t2_spec_core hn hu₁).2.2 with ⟨hz1, h1⟩
  rcases (t2_spec_core hn hu₂).2.2 with ⟨hz2, h2⟩
  rcases h1 with hsum1 | ⟨hu1_1, hall1⟩
  · rcases h2 with hsum2 | ⟨hu2_1, hall2⟩
    · rw [finSeq3_eq_self u₁, finSeq3_eq_self u₂]
      exact finSeq3_congr (by omega) (by omega) (by omega)
    · rcases hall2 u₁ hu₁ with rfl | ⟨_, hge⟩
      · rfl
      · exfalso; omega
  · rcases hall1 u₂ hu₂ with rfl | ⟨hlt, _⟩
    · rfl
    · exfalso; omega

private lemma cycle_no_gaps {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ} (hs : IsValidFinSeq s) :
    (∃ t ∈ cycleRealizedMaxList n, s ≤ t) ∨ (∃ u ∈ cycleForbiddenMinList n, u ≤ s) := by
  obtain ⟨_, hant, hpos⟩ := isValidFinSeq_iff.mp hs
  set a := s 0; set b := s 1; set c := s 2
  have hc1 : 1 ≤ c := hpos 2
  have hcb : c ≤ b := hant (by decide : (1 : Fin 3) ≤ 2)
  have hba : b ≤ a := hant (by decide : (0 : Fin 3) ≤ 1)
  set k := n / 12
  have hk_eq : n = 12 * k + n % 12 := (Nat.div_add_mod n 12).symm
  rw [cycleRealizedMaxList_def, cycleForbiddenMinList_def]
  rcases mod12_cases n with hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj | hj <;>
    rw [hj] at hk_eq ⊢ <;> dsimp only
  · by_cases ha_hi : 6 * k - 1 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k - a) / 2
        by_cases hb_le : b ≤ 4 * i
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k - 1
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 1 - a) / 2
        by_cases hb_le : b ≤ 4 * i - 1
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 1 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k
      · exact Or.inl ⟨_, List.mem_cons_self .., le_finSeq3_iff.mpr ⟨ha_lo, by omega, by omega⟩⟩
      · set i := (6 * k + 2 - a) / 2
        by_cases hb_le : b ≤ 4 * i - 2
        · refine Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩),
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 2 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 1
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 1 - a) / 2
        by_cases hb_le : b ≤ 4 * i + 1
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 1 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 2 - a) / 2
        by_cases hb_le : b ≤ 4 * i
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 2 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 1
      · exact Or.inl ⟨_, List.mem_cons_self .., le_finSeq3_iff.mpr ⟨ha_lo, by omega, by omega⟩⟩
      · set i := (6 * k + 3 - a) / 2
        by_cases hb_le : b ≤ 4 * i - 1
        · refine Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩),
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 3 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 2
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 2 - a) / 2
        by_cases hb_le : b ≤ 4 * i + 2
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 4 ≤ a
    · exact Or.inr ⟨_, List.mem_cons_self .., finSeq3_le_self_iff.mpr ⟨ha_hi, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 1
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 3 - a) / 2
        by_cases hb_le : b ≤ 4 * i + 1
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i, List.mem_range.mpr (by omega), rfl⟩),
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 3 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 2
      · exact Or.inl ⟨_, List.mem_cons_self .., le_finSeq3_iff.mpr ⟨ha_lo, by omega, by omega⟩⟩
      · set i := (6 * k + 4 - a) / 2
        by_cases hb_le : b ≤ 4 * i
        · refine Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i - 1, List.mem_range.mpr (by omega), rfl⟩),
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 4 ≤ a
    · refine Or.inr ⟨_, List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩,
        finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 3
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 3 - a) / 2
        by_cases hb_le : b ≤ 4 * i + 3
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega), rfl⟩,
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 5 ≤ a
    · exact Or.inr ⟨_, List.mem_cons_self .., finSeq3_le_self_iff.mpr ⟨ha_hi, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 2
      · refine Or.inl ⟨_, List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩,
          le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
      · set i := (6 * k + 4 - a) / 2
        by_cases hb_le : b ≤ 4 * i + 2
        · refine Or.inl ⟨_, List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩,
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i, List.mem_range.mpr (by omega), rfl⟩),
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩
  · by_cases ha_hi : 6 * k + 6 ≤ a
    · exact Or.inr ⟨_, List.mem_cons_self .., finSeq3_le_self_iff.mpr ⟨ha_hi, by omega, hc1⟩⟩
    · by_cases ha_lo : a ≤ 4 * k + 3
      · exact Or.inl ⟨_, List.mem_cons_self .., le_finSeq3_iff.mpr ⟨ha_lo, by omega, by omega⟩⟩
      · set i := (6 * k + 5 - a) / 2
        by_cases hb_le : b ≤ 4 * i + 1
        · refine Or.inl ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i, List.mem_range.mpr (by omega), rfl⟩),
            le_finSeq3_iff.mpr ⟨by omega, by omega, by omega⟩⟩
        · refine Or.inr ⟨_, List.mem_cons_of_mem _ (List.mem_map.mpr
            ⟨i, List.mem_range.mpr (by omega), rfl⟩),
            finSeq3_le_self_iff.mpr ⟨by omega, by omega, hc1⟩⟩

/-! ### 3. Maximality, Minimality, and Completeness (`n ≥ 5`) -/

/-- Every entry of `cycleRealizedMaxList n` (`n ≥ 5`) is valid. -/
theorem mem_cycleRealizedMaxList_valid {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ}
    (hs : s ∈ cycleRealizedMaxList n) : IsValidFinSeq s :=
  (t1_spec_core hn hs).1

/-- Every entry of `cycleRealizedMaxList n` (`n ≥ 5`) is realized by `C_n`. -/
theorem mem_cycleRealizedMaxList_realizes {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ}
    (hs : s ∈ cycleRealizedMaxList n) : RealizesFinSeq (cycleGraph n) s :=
  (t1_spec_core hn hs).2.1

/-- Every entry of `cycleForbiddenMinList n` (`n ≥ 5`) is valid. -/
theorem mem_cycleForbiddenMinList_valid {n : ℕ} (hn : 5 ≤ n) {u : Fin 3 → ℕ}
    (hu : u ∈ cycleForbiddenMinList n) : IsValidFinSeq u :=
  (t2_spec_core hn hu).1

/-- No entry of `cycleForbiddenMinList n` (`n ≥ 5`) is realized by `C_n`. -/
theorem mem_cycleForbiddenMinList_not_realizes {n : ℕ} (hn : 5 ≤ n) {u : Fin 3 → ℕ}
    (hu : u ∈ cycleForbiddenMinList n) : ¬ RealizesFinSeq (cycleGraph n) u :=
  (t2_spec_core hn hu).2.1

/-- Every entry of `cycleRealizedMaxList n` (`n ≥ 5`) is a maximal realization of `C_n`. -/
theorem mem_cycleRealizedMaxList_isMaximalRealization {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ}
    (hs : s ∈ cycleRealizedMaxList n) : IsMaximalRealization (cycleGraph n) s := by
  refine isMaximalRealization_iff.mpr
    ⟨mem_cycleRealizedMaxList_valid hn hs, mem_cycleRealizedMaxList_realizes hn hs, ?_⟩
  intro t ht hlt hreal
  rcases cycle_no_gaps hn ht with ⟨t', ht', htt'⟩ | ⟨u, hu, hut⟩
  · have heq := t1_incomp hn hs ht' (le_trans hlt.le htt')
    subst heq
    exact hlt.ne (le_antisymm hlt.le htt')
  · exact mem_cycleForbiddenMinList_not_realizes hn hu (hreal.mono hut)

/-- Every entry of `cycleForbiddenMinList n` (`n ≥ 5`) is a minimal non-realization of `C_n`. -/
theorem mem_cycleForbiddenMinList_isMinimalNonRealization {n : ℕ} (hn : 5 ≤ n) {u : Fin 3 → ℕ}
    (hu : u ∈ cycleForbiddenMinList n) : IsMinimalNonRealization (cycleGraph n) u := by
  refine isMinimalNonRealization_iff.mpr
    ⟨mem_cycleForbiddenMinList_valid hn hu, mem_cycleForbiddenMinList_not_realizes hn hu, ?_⟩
  intro t ht hlt
  rcases cycle_no_gaps hn ht with ⟨s, hs, hts⟩ | ⟨u', hu', hu't⟩
  · exact (mem_cycleRealizedMaxList_realizes hn hs).mono hts
  · have heq := t2_incomp hn hu' hu (le_trans hu't hlt.le)
    subst heq
    exact absurd (le_antisymm hlt.le hu't) hlt.ne

/-- For `n ≥ 5`, a valid three-term sequence `s` is realized by `C_n` iff it is dominated by an
entry of Table 1. -/
theorem cycleGraph_realizesFinSeq3_iff_mem_table1 {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ}
    (hs : IsValidFinSeq s) :
    RealizesFinSeq (cycleGraph n) s ↔ ∃ t ∈ cycleRealizedMaxList n, s ≤ t := by
  constructor
  · intro hreal
    rcases cycle_no_gaps hn hs with hex | ⟨u, hu, hus⟩
    · exact hex
    · exact absurd (hreal.mono hus) (mem_cycleForbiddenMinList_not_realizes hn hu)
  · rintro ⟨t, ht, hst⟩
    exact (mem_cycleRealizedMaxList_realizes hn ht).mono hst

/-- For `n ≥ 5`, a valid three-term sequence `s` is realized by `C_n` iff it dominates no entry
of Table 2. -/
theorem cycleGraph_realizesFinSeq3_iff_not_mem_table2 {n : ℕ} (hn : 5 ≤ n) {s : Fin 3 → ℕ}
    (hs : IsValidFinSeq s) :
    RealizesFinSeq (cycleGraph n) s ↔ ¬ ∃ u ∈ cycleForbiddenMinList n, u ≤ s := by
  rw [cycleGraph_realizesFinSeq3_iff_mem_table1 hn hs]
  constructor
  · rintro ⟨t, ht, hst⟩ ⟨u, hu, hus⟩
    exact mem_cycleForbiddenMinList_not_realizes hn hu
      ((mem_cycleRealizedMaxList_realizes hn ht).mono (le_trans hus hst))
  · intro hnot
    rcases cycle_no_gaps hn hs with hex | hex
    · exact hex
    · exact (hnot hex).elim

/-! ### 4. Extremal Corollaries (`(t, 1, 1)` and `(t, t, t)`) -/

/-- For `n ≥ 5` with `n - 2 = 4 * a + 2 * b + c` (`b, c ≤ 1`) and `1 ≤ t`, `C_n` realizes
`(t, 1, 1)` iff `t ≤ 2 * a + c`. -/
theorem cycleGraph_realizes_t11_iff {n a b c t : ℕ} (hn : 5 ≤ n) (hb : b ≤ 1) (hc : c ≤ 1)
    (hdiv : n - 2 = 4 * a + 2 * b + c) (ht : 1 ≤ t) :
    RealizesFinSeq (cycleGraph n) (finSeq3 t 1 1) ↔ t ≤ 2 * a + c := by
  constructor
  · intro hreal
    by_contra! hgt
    have hodd : Odd (n - (2 * a + c + 1)) := ⟨a + b, by omega⟩
    have hsub : RealizesFinSeq (cycleGraph n) (finSeq3 (2 * a + c + 1) 1 1) :=
      hreal.mono (finSeq3_le_self_iff.mpr ⟨by simp; omega, by simp, by simp⟩)
    have hle := realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd
      (by omega) le_rfl le_rfl hsub hodd
    omega
  · intro hle
    suffices hmax : RealizesFinSeq (cycleGraph n) (finSeq3 (2 * a + c) 1 1) from
      hmax.mono (finSeq3_le_self_iff.mpr ⟨by simp; omega, by simp, by simp⟩)
    rcases show b = 0 ∨ b = 1 by omega with rfl | rfl <;>
      rcases show c = 0 ∨ c = 1 by omega with rfl | rfl
    · exact (realizes_cycleGraph_four_mul_add_three_mul (r := a - 1) (s := 2) (by omega)
        (by omega)).mono (finSeq3_le_self_iff.mpr ⟨by simp; omega, by simp, by simp⟩)
    · exact realizes_cycleGraph_four_mul_add_three_mul (r := a) (s := 1) le_rfl (by omega)
    · by_cases ha1 : a = 1
      · subst ha1
        exact (realizes_cycleGraph_three_mul_add_two (s := 2) (by omega) (by omega)).mono
          (finSeq3_le_self_iff.mpr ⟨by simp, by simp, by simp⟩)
      · exact (realizes_cycleGraph_four_mul_add_three_mul (r := a - 2) (s := 4) (by omega)
          (by omega)).mono (finSeq3_le_self_iff.mpr ⟨by simp; omega, by simp, by simp⟩)
    · by_cases ha0 : a = 0
      · subst ha0
        exact realizes_cycleGraph_three_mul_add_two (s := 1) le_rfl (by omega)
      · exact (realizes_cycleGraph_four_mul_add_three_mul (r := a - 1) (s := 3) (by omega)
          (by omega)).mono (finSeq3_le_self_iff.mpr ⟨by simp; omega, by simp, by simp⟩)

/-- For `n ≥ 5` with `n - 2 = 4 * a + 2 * b + c` (`b, c ≤ 1`), the maximum `t` such that
`C_n` realizes `(t, 1, 1)` is `2 * a + c`. -/
theorem cycleGraph_max_t11 {n a b c : ℕ} (hn : 5 ≤ n) (hb : b ≤ 1) (hc : c ≤ 1)
    (hdiv : n - 2 = 4 * a + 2 * b + c) :
    IsGreatest {t : ℕ | 1 ≤ t ∧ RealizesFinSeq (cycleGraph n) (finSeq3 t 1 1)} (2 * a + c) := by
  have h1 : 1 ≤ 2 * a + c := by omega
  refine ⟨⟨h1, (cycleGraph_realizes_t11_iff hn hb hc hdiv h1).mpr le_rfl⟩, ?_⟩
  rintro t ⟨ht, hreal⟩
  exact (cycleGraph_realizes_t11_iff hn hb hc hdiv ht).mp hreal

/-- For `n ≥ 5` with `n - 1 = 3 * a + b` (`b ≤ 2`) and `1 ≤ t`, `C_n` realizes `(t, t, t)`
iff `t ≤ a + b - 1`. -/
theorem cycleGraph_realizes_ttt_iff {n a b t : ℕ} (hn : 5 ≤ n) (hb : b ≤ 2)
    (hdiv : n - 1 = 3 * a + b) (ht : 1 ≤ t) :
    RealizesFinSeq (cycleGraph n) (finSeq3 t t t) ↔ t ≤ a + b - 1 := by
  constructor
  · intro hreal
    have hle := realizesFinSeq3_cycleGraph_two_mul_add_le ht ht ht hreal
    rcases show b = 0 ∨ b = 1 ∨ b = 2 by omega with rfl | rfl | rfl
    · by_contra! hgt
      have hta : t = a := by omega
      subst hta
      have hodd : Odd (n - t) := ⟨t, by omega⟩
      have hle2 := realizesFinSeq3_cycleGraph_two_mul_add_two_le_of_odd ht ht ht hreal hodd
      omega
    · omega
    · omega
  · intro hle
    suffices hmax : RealizesFinSeq (cycleGraph n) (finSeq3 (a + b - 1) (a + b - 1) (a + b - 1))
      from hmax.mono (finSeq3_le_self_iff.mpr
        ⟨by simpa using hle, by simpa using hle, by simpa using hle⟩)
    rcases show b = 0 ∨ b = 1 ∨ b = 2 by omega with rfl | rfl | rfl
    · exact (realizes_cycleGraph_four_mul_add_three_mul (r := 1) (s := a - 1) (by omega)
        (by omega)).mono (finSeq3_le_self_iff.mpr ⟨by simp, by simp, by simp⟩)
    · exact (realizes_cycleGraph_three_mul_add_two (s := a) (by omega) (by omega)).mono
        (finSeq3_le_self_iff.mpr ⟨by simp, by simp, by simp⟩)
    · exact (realizes_cycleGraph_four_mul_add_three_mul (r := 0) (s := a + 1) (by omega)
        (by omega)).mono (finSeq3_le_self_iff.mpr ⟨by simp, by simp, by simp⟩)

/-- For `n ≥ 5` with `n - 1 = 3 * a + b` (`b ≤ 2`), the maximum `t` such that `C_n` realizes
`(t, t, t)` is `a + b - 1`. -/
theorem cycleGraph_max_ttt {n a b : ℕ} (hn : 5 ≤ n) (hb : b ≤ 2)
    (hdiv : n - 1 = 3 * a + b) :
    IsGreatest {t : ℕ | 1 ≤ t ∧ RealizesFinSeq (cycleGraph n) (finSeq3 t t t)}
      (a + b - 1) := by
  have h1 : 1 ≤ a + b - 1 := by omega
  refine ⟨⟨h1, (cycleGraph_realizes_ttt_iff hn hb hdiv h1).mpr le_rfl⟩, ?_⟩
  rintro t ⟨ht, hreal⟩
  exact (cycleGraph_realizes_ttt_iff hn hb hdiv ht).mp hreal

end Papers.arxiv_2609_08484
