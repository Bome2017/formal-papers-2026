module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi-Qiang Chen, Quan-Hui Yang, "On a
   problem of Erdős and Nathanson related to minimal asymptotic bases of order $h$",
   arXiv:2609.08706, https://arxiv.org/abs/2609.08706. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Defs

import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Base Modulus 39 Arithmetic for the Literal Lemma 1 Counterexample

Finite-modulus (`M₀ = 39`) residue predicates and additive lemmas supporting the
counterexample refuting literal Lemma 1 of `arXiv:2609.08706`, under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.isBaseRG`, `Papers.arxiv_2609_08706.isBaseRC`,
  `Papers.arxiv_2609_08706.isBaseBRes`, `Papers.arxiv_2609_08706.isBaseCRes`,
  `Papers.arxiv_2609_08706.isBaseARes`.
* `Papers.arxiv_2609_08706.baseA_sum_eq_29_atMostOneC`,
  `Papers.arxiv_2609_08706.base_r0_eq_29`, `Papers.arxiv_2609_08706.base_rb0_ne_29`,
  `Papers.arxiv_2609_08706.base_exists_RG_add_two_RC`,
  `Papers.arxiv_2609_08706.base_exists_two_RG_add_RC`,
  `Papers.arxiv_2609_08706.base_cond3`, `Papers.arxiv_2609_08706.base_cond4_b`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_08706

section BaseMod39

/-- Residue predicate for the dense-representation base set `RG₀` modulo `39`. -/
def isBaseRG (x : ℕ) : Prop :=
  let r := x % 39
  r = 0 ∨ r = 5 ∨ r = 10 ∨ r = 14 ∨ r = 19 ∨ r = 24 ∨ r = 30 ∨ r = 33 ∨ r = 34

/-- Residue predicate for the base `C`-set `RC₀ = {0, 1, 2}` modulo `39`. -/
def isBaseRC (x : ℕ) : Prop :=
  let r := x % 39
  r = 0 ∨ r = 1 ∨ r = 2

/-- Residue predicate for `B` modulo `39`. -/
def isBaseBRes (x : ℕ) : Prop :=
  isBaseRG x ∨ x % 39 = 7 ∨ x % 39 = 15 ∨ x % 39 = 6

/-- Residue predicate for `C` modulo `39`. -/
def isBaseCRes (x : ℕ) : Prop :=
  isBaseRC x ∨ x % 39 = 30

/-- Combined residue predicate for `A = B ∪ C` modulo `39`. -/
def isBaseARes (x : ℕ) : Prop :=
  isBaseBRes x ∨ isBaseCRes x

theorem isBaseRG_iff {x : ℕ} :
    isBaseRG x ↔ (let r := x % 39
      r = 0 ∨ r = 5 ∨ r = 10 ∨ r = 14 ∨ r = 19 ∨ r = 24 ∨ r = 30 ∨ r = 33 ∨ r = 34) :=
  Iff.rfl

theorem isBaseRC_iff {x : ℕ} :
    isBaseRC x ↔ (let r := x % 39; r = 0 ∨ r = 1 ∨ r = 2) :=
  Iff.rfl

theorem isBaseBRes_iff {x : ℕ} :
    isBaseBRes x ↔ isBaseRG x ∨ x % 39 = 7 ∨ x % 39 = 15 ∨ x % 39 = 6 :=
  Iff.rfl

theorem isBaseCRes_iff {x : ℕ} :
    isBaseCRes x ↔ isBaseRC x ∨ x % 39 = 30 :=
  Iff.rfl

theorem isBaseARes_iff {x : ℕ} :
    isBaseARes x ↔ isBaseBRes x ∨ isBaseCRes x :=
  Iff.rfl

private def bRGBool (x : ℕ) : Bool :=
  x = 0 ∨ x = 5 ∨ x = 10 ∨ x = 14 ∨ x = 19 ∨ x = 24 ∨ x = 30 ∨ x = 33 ∨ x = 34

private def bRCBool (x : ℕ) : Bool :=
  x = 0 ∨ x = 1 ∨ x = 2

private def bBBool (x : ℕ) : Bool :=
  bRGBool x ∨ x = 7 ∨ x = 15 ∨ x = 6

private def bCBool (x : ℕ) : Bool :=
  bRCBool x ∨ x = 30

private def bABool (x : ℕ) : Bool :=
  bBBool x ∨ bCBool x

private def bRGList : List ℕ := [0, 5, 10, 14, 19, 24, 30, 33, 34]
private def bCList : List ℕ := [0, 1, 2, 30]
private def bAList : List ℕ := [0, 1, 2, 5, 6, 7, 10, 14, 15, 19, 24, 30, 33, 34]

private lemma isBaseRG_iff_bool {x : ℕ} :
    isBaseRG x ↔ bRGBool (x % 39) = true := by
  simp [isBaseRG, bRGBool]

private lemma isBaseRC_iff_bool {x : ℕ} :
    isBaseRC x ↔ bRCBool (x % 39) = true := by
  simp [isBaseRC, bRCBool]

private lemma isBaseCRes_iff_mem {x : ℕ} :
    isBaseCRes x ↔ x % 39 ∈ bCList := by
  simp only [isBaseCRes, isBaseRC, bCList, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private lemma isBaseARes_iff_bool {x : ℕ} :
    isBaseARes x ↔ bABool (x % 39) = true := by
  simp [isBaseARes, isBaseBRes, isBaseCRes, isBaseRG, isBaseRC,
    bABool, bBBool, bCBool, bRGBool, bRCBool]

private lemma isBaseARes_iff_mem {x : ℕ} :
    isBaseARes x ↔ x % 39 ∈ bAList := by
  simp only [isBaseARes, isBaseBRes, isBaseCRes, isBaseRG, isBaseRC,
    bAList, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private lemma check_atMostOneC :
    (bCList.all fun x ↦ bCList.all fun y ↦ !bABool ((29 + 78 - x - y) % 39)) = true := by
  decide

private lemma check_r0_eq_29 :
    (bAList.all fun y ↦
      !bABool ((29 + 78 - 7 - y) % 39) ||
        (y == 7 && (29 + 78 - 7 - y) % 39 == 15) ||
        (y == 15 && (29 + 78 - 7 - y) % 39 == 7)) = true := by
  decide

private lemma check_rb0_ne_29 :
    (bAList.all fun y ↦ !bABool ((29 + 78 - 6 - y) % 39)) = true := by
  decide

private lemma check_cond3 :
    (bCList.all fun c ↦ bRGList.any fun g ↦ (2 * g + c) % 39 == 29) = true := by
  decide

private lemma check_cond4_b :
    ((15 :: bRGList).all fun b ↦
      (bRGList.any fun g ↦ (b + 2 * g) % 39 == 29) ||
      (bRGList.any fun g ↦ [0, 1, 2].any fun c ↦ (b + g + c) % 39 == 29)) = true := by
  decide

/-- Any triple in `A` summing to `29 (mod 39)` has at most one summand in `C` (`isBaseCRes`). -/
theorem baseA_sum_eq_29_atMostOneC {x y z : ℕ} (hz : isBaseARes z)
    (hsum : (x + y + z) % 39 = 29) : ¬ (isBaseCRes x ∧ isBaseCRes y) := by
  rintro ⟨hxC, hyC⟩
  rw [isBaseCRes_iff_mem] at hxC hyC
  rw [isBaseARes_iff_bool] at hz
  have h1 := List.all_eq_true.mp check_atMostOneC _ hxC
  have h2 := List.all_eq_true.mp h1 _ hyC
  have hz_eq : z % 39 = (29 + 78 - x % 39 - y % 39) % 39 := by
    have : x % 39 < 39 := Nat.mod_lt _ (by omega)
    have : y % 39 < 39 := Nat.mod_lt _ (by omega)
    omega
  rw [← hz_eq, hz] at h2
  contradiction

/-- Any triple `x + y + z ≡ 29 (mod 39)` with `x ≡ 7 (mod 39)` in `A` forces
`{y % 39, z % 39} = {7, 15}`. -/
theorem base_r0_eq_29 {x y z : ℕ} (hx : x % 39 = 7)
    (hy : isBaseARes y) (hz : isBaseARes z) (hsum : (x + y + z) % 39 = 29) :
    (y % 39 = 7 ∧ z % 39 = 15) ∨ (y % 39 = 15 ∧ z % 39 = 7) := by
  rw [isBaseARes_iff_mem] at hy
  rw [isBaseARes_iff_bool] at hz
  have h := List.all_eq_true.mp check_r0_eq_29 _ hy
  have hz_eq : z % 39 = (29 + 78 - 7 - y % 39) % 39 := by
    have : y % 39 < 39 := Nat.mod_lt _ (by omega)
    omega
  rw [← hz_eq, hz] at h
  simpa using h

/-- No triple `x + y + z ≡ 29 (mod 39)` in `A` can contain `x ≡ 6 (mod 39)`. -/
theorem base_rb0_ne_29 {x y z : ℕ} (hx : x % 39 = 6)
    (hy : isBaseARes y) (hz : isBaseARes z) : (x + y + z) % 39 ≠ 29 := by
  intro hsum
  rw [isBaseARes_iff_mem] at hy
  rw [isBaseARes_iff_bool] at hz
  have h := List.all_eq_true.mp check_rb0_ne_29 _ hy
  have hz_eq : z % 39 = (29 + 78 - 6 - y % 39) % 39 := by
    have : y % 39 < 39 := Nat.mod_lt _ (by omega)
    omega
  rw [← hz_eq, hz] at h
  contradiction

/-- Every `n ≢ 29 (mod 39)` is in `RG₀ + 2 * RC₀ (mod 39)`. -/
theorem base_exists_RG_add_two_RC {n : ℕ} (hn : n % 39 ≠ 29) :
    ∃ g c₁ c₂ : ℕ, g < 39 ∧ c₁ < 39 ∧ c₂ < 39 ∧
      isBaseRG g ∧ isBaseRC c₁ ∧ isBaseRC c₂ ∧ (g + c₁ + c₂) % 39 = n % 39 := by
  have hmk : ∀ g k : ℕ, g < 39 → isBaseRG g → k ≤ 4 → (g + k) % 39 = n % 39 →
      ∃ g' c₁ c₂ : ℕ, g' < 39 ∧ c₁ < 39 ∧ c₂ < 39 ∧
        isBaseRG g' ∧ isBaseRC c₁ ∧ isBaseRC c₂ ∧ (g' + c₁ + c₂) % 39 = n % 39 := by
    intro g k hgR hg hk hsum
    by_cases hk2 : k ≤ 2
    · exact ⟨g, k, 0, hgR, by omega, by omega, hg,
        by simp [isBaseRC, Nat.mod_eq_of_lt (by omega : k < 39)]; omega,
        by simp [isBaseRC], by omega⟩
    · exact ⟨g, 2, k - 2, hgR, by omega, by omega, hg,
        by simp [isBaseRC, Nat.mod_eq_of_lt (by omega : 2 < 39)],
        by simp [isBaseRC, Nat.mod_eq_of_lt (by omega : k - 2 < 39)]; omega, by omega⟩
  set r := n % 39
  have hr : r < 39 := Nat.mod_lt _ (by omega)
  by_cases h1 : r ≤ 4
  · exact hmk 0 r (by omega) (by simp [isBaseRG]) h1 (by omega)
  · by_cases h2 : r ≤ 9
    · exact hmk 5 (r - 5) (by omega) (by simp [isBaseRG]) (by omega) (by omega)
    · by_cases h3 : r ≤ 14
      · exact hmk 10 (r - 10) (by omega) (by simp [isBaseRG]) (by omega) (by omega)
      · by_cases h4 : r ≤ 18
        · exact hmk 14 (r - 14) (by omega) (by simp [isBaseRG]) (by omega) (by omega)
        · by_cases h5 : r ≤ 23
          · exact hmk 19 (r - 19) (by omega) (by simp [isBaseRG]) (by omega) (by omega)
          · by_cases h6 : r ≤ 28
            · exact hmk 24 (r - 24) (by omega) (by simp [isBaseRG]) (by omega) (by omega)
            · by_cases h7 : r ≤ 34
              · exact hmk 30 (r - 30) (by omega) (by simp [isBaseRG]) (by omega) (by omega)
              · exact hmk 34 (r - 34) (by omega) (by simp [isBaseRG]) (by omega) (by omega)

/-- Every `n` is in `2 * RG₀ + RC₀ (mod 39)`. -/
theorem base_exists_two_RG_add_RC (n : ℕ) :
    ∃ g₁ g₂ c : ℕ, g₁ < 39 ∧ g₂ < 39 ∧ c < 39 ∧
      isBaseRG g₁ ∧ isBaseRG g₂ ∧ isBaseRC c ∧ (g₁ + g₂ + c) % 39 = n % 39 := by
  have hmk : ∀ g₁ g₂ c : ℕ, g₁ < 39 → g₂ < 39 → c ≤ 2 →
      isBaseRG g₁ → isBaseRG g₂ → (g₁ + g₂ + c) % 39 = n % 39 →
      ∃ a b d : ℕ, a < 39 ∧ b < 39 ∧ d < 39 ∧
        isBaseRG a ∧ isBaseRG b ∧ isBaseRC d ∧ (a + b + d) % 39 = n % 39 :=
    fun g₁ g₂ c h1 h2 hc hg₁ hg₂ hsum ↦
      ⟨g₁, g₂, c, h1, h2, by omega, hg₁, hg₂,
        by simp [isBaseRC, Nat.mod_eq_of_lt (by omega : c < 39)]; omega, hsum⟩
  set r := n % 39
  have hr : r < 39 := Nat.mod_lt _ (by omega)
  by_cases h1 : r ≤ 2
  · exact hmk 0 0 r (by omega) (by omega) h1 (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
  · by_cases h2 : r = 3
    · exact hmk 10 30 2 (by omega) (by omega) (by omega)
        (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
    · by_cases h3 : r = 4
      · exact hmk 10 33 0 (by omega) (by omega) (by omega)
          (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
      · by_cases h4 : r ≤ 7
        · exact hmk 5 0 (r - 5) (by omega) (by omega) (by omega)
            (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
        · by_cases h5 : r ≤ 10
          · exact hmk 14 33 (r - 8) (by omega) (by omega) (by omega)
              (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
          · by_cases h6 : r ≤ 12
            · exact hmk 5 5 (r - 10) (by omega) (by omega) (by omega)
                (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
            · by_cases h7 : r ≤ 15
              · exact hmk 33 19 (r - 13) (by omega) (by omega) (by omega)
                  (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
              · by_cases h8 : r ≤ 17
                · exact hmk 24 30 (r - 15) (by omega) (by omega) (by omega)
                    (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                · by_cases h9 : r ≤ 20
                  · exact hmk 24 33 (r - 18) (by omega) (by omega) (by omega)
                      (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                  · by_cases h10 : r ≤ 23
                    · exact hmk 30 30 (r - 21) (by omega) (by omega) (by omega)
                        (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                    · by_cases h11 : r ≤ 26
                      · exact hmk 10 14 (r - 24) (by omega) (by omega) (by omega)
                          (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                      · by_cases h12 : r ≤ 29
                        · exact hmk 33 33 (r - 27) (by omega) (by omega) (by omega)
                            (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                        · by_cases h13 : r ≤ 32
                          · exact hmk 30 0 (r - 30) (by omega) (by omega) (by omega)
                              (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                          · by_cases h14 : r ≤ 35
                            · exact hmk 33 0 (r - 33) (by omega) (by omega) (by omega)
                                (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                            · by_cases h15 : r ≤ 37
                              · exact hmk 30 5 (r - 35) (by omega) (by omega) (by omega)
                                  (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)
                              · exact hmk 33 5 0 (by omega) (by omega) (by omega)
                                  (by simp [isBaseRG]) (by simp [isBaseRG]) (by omega)

/-- Every `c`-residue modulo `39` admits `g ∈ RG₀` with `2 * g + c ≡ 29 (mod 39)`. -/
theorem base_cond3 {c : ℕ} (hc : isBaseCRes c) :
    ∃ g < 39, isBaseRG g ∧ (2 * g + c) % 39 = 29 := by
  rw [isBaseCRes_iff_mem] at hc
  have h := List.any_eq_true.mp (List.all_eq_true.mp check_cond3 _ hc)
  obtain ⟨g, hg, hsum⟩ := h
  have hgm : g < 39 := by
    simp only [bRGList, List.mem_cons, List.not_mem_nil, or_false] at hg
    omega
  refine ⟨g, hgm, ?_, ?_⟩
  · simp only [isBaseRG, Nat.mod_eq_of_lt hgm]
    simpa only [bRGList, List.mem_cons, List.not_mem_nil, or_false] using hg
  · simp only [beq_iff_eq] at hsum
    omega

/-- Every `b`-residue in `RG₀ ∪ {15}` satisfies condition (4)(a) or (4)(b) modulo `39`. -/
theorem base_cond4_b {b : ℕ} (hb : isBaseRG b ∨ b % 39 = 15) :
    (∃ g < 39, isBaseRG g ∧ (b + 2 * g) % 39 = 29) ∨
    (∃ g < 39, ∃ c < 39, isBaseRG g ∧ isBaseRC c ∧ (b + g + c) % 39 = 29) := by
  have hb_mem : b % 39 ∈ 15 :: bRGList := by
    rcases hb with hb | hb
    · exact List.mem_cons_of_mem 15
        (by simpa only [isBaseRG, bRGList, List.mem_cons, List.not_mem_nil, or_false] using hb)
    · rw [hb]
      exact List.mem_cons_self
  have h := List.all_eq_true.mp check_cond4_b _ hb_mem
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · obtain ⟨g, hg, hsum⟩ := List.any_eq_true.mp h1
    have hgm : g < 39 := by
      simp only [bRGList, List.mem_cons, List.not_mem_nil, or_false] at hg
      omega
    refine Or.inl ⟨g, hgm, ?_, ?_⟩
    · simp only [isBaseRG, Nat.mod_eq_of_lt hgm]
      simpa only [bRGList, List.mem_cons, List.not_mem_nil, or_false] using hg
    · simp only [beq_iff_eq] at hsum
      omega
  · obtain ⟨g, hg, hcEx⟩ := List.any_eq_true.mp h2
    obtain ⟨c, hc, hsum⟩ := List.any_eq_true.mp hcEx
    have hgm : g < 39 := by
      simp only [bRGList, List.mem_cons, List.not_mem_nil, or_false] at hg
      omega
    have hcm : c < 39 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      omega
    refine Or.inr ⟨g, hgm, c, hcm, ?_, ?_, ?_⟩
    · simp only [isBaseRG, Nat.mod_eq_of_lt hgm]
      simpa only [bRGList, List.mem_cons, List.not_mem_nil, or_false] using hg
    · simp only [isBaseRC, Nat.mod_eq_of_lt hcm]
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hc
    · simp only [beq_iff_eq] at hsum
      omega

end BaseMod39

end Papers.arxiv_2609_08706

end
