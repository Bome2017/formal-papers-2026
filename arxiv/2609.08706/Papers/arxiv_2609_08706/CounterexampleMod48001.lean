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
# Fixed Modulus 48001 Arithmetic for the Literal Lemma 1 Counterexample

Fixed-modulus (`M₁ = 48001`, i.e., `S₀ = 1000`) residue predicates and additive lemmas
supporting the counterexample refuting literal Lemma 1 of
`arXiv:2609.08706`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.isFixRG`, `Papers.arxiv_2609_08706.isFixRC`,
  `Papers.arxiv_2609_08706.isFixRCTrans`, `Papers.arxiv_2609_08706.isFixBRes`,
  `Papers.arxiv_2609_08706.isFixCRes`, `Papers.arxiv_2609_08706.isFixARes`.
* `Papers.arxiv_2609_08706.fix_three_B_ne_16000`,
  `Papers.arxiv_2609_08706.fix_three_C_ne_16000`,
  `Papers.arxiv_2609_08706.fix_B_noGex_two_C_ne_16000`,
  `Papers.arxiv_2609_08706.fix_gex_rc_C_ne_16000`,
  `Papers.arxiv_2609_08706.fix_rb_BC_eq_16000`,
  `Papers.arxiv_2609_08706.fix_rb_rc_sub_not_RC`,
  `Papers.arxiv_2609_08706.fix_RG_add_two_RC`,
  `Papers.arxiv_2609_08706.fix_RG_add_two_RCTrans`,
  `Papers.arxiv_2609_08706.fix_two_RG_add_RCTrans`,
  `Papers.arxiv_2609_08706.fix_85_not_miss`,
  `Papers.arxiv_2609_08706.fix_rb_not_miss`,
  `Papers.arxiv_2609_08706.fix_gex_add_two_RC`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_08706

section FixMod48001

/-- Dense-representation `G`-residues modulo `48001`. -/
def isFixRG (x : ℕ) : Prop :=
  let r := x % 48001
  r = 0 ∨ r = 2000 ∨ r = 5999 ∨ r = 16001 ∨ r = 25900 ∨ r = 35800 ∨ r = 39900

/-- Normal `C`-residues `[0, 5000]` modulo `48001`. -/
def isFixRC (x : ℕ) : Prop :=
  x % 48001 ≤ 5000

/-- Transition-interval `C`-residues `[0, 4982]` modulo `48001` on `[T_r, U_r)`. -/
def isFixRCTrans (x : ℕ) : Prop :=
  x % 48001 ≤ 4982

/-- Residue predicate for `B` modulo `48001`. -/
def isFixBRes (x : ℕ) : Prop :=
  isFixRG x ∨ x % 48001 = 6017 ∨ x % 48001 = 32151 ∨ x % 48001 = 39719 ∨
    x % 48001 = 40000 ∨ x % 48001 = 19 ∨ x % 48001 = 85

/-- Residue predicate for `C` modulo `48001`. -/
def isFixCRes (x : ℕ) : Prop :=
  isFixRC x ∨ x % 48001 = 39851

/-- Combined residue predicate for `A = B ∪ C` modulo `48001`. -/
def isFixARes (x : ℕ) : Prop :=
  isFixBRes x ∨ isFixCRes x

theorem isFixRG_iff {x : ℕ} :
    isFixRG x ↔ (let r := x % 48001
      r = 0 ∨ r = 2000 ∨ r = 5999 ∨ r = 16001 ∨ r = 25900 ∨ r = 35800 ∨ r = 39900) :=
  Iff.rfl

theorem isFixRC_iff {x : ℕ} :
    isFixRC x ↔ x % 48001 ≤ 5000 :=
  Iff.rfl

theorem isFixRCTrans_iff {x : ℕ} :
    isFixRCTrans x ↔ x % 48001 ≤ 4982 :=
  Iff.rfl

theorem isFixBRes_iff {x : ℕ} :
    isFixBRes x ↔ isFixRG x ∨ x % 48001 = 6017 ∨ x % 48001 = 32151 ∨
      x % 48001 = 39719 ∨ x % 48001 = 40000 ∨ x % 48001 = 19 ∨ x % 48001 = 85 :=
  Iff.rfl

theorem isFixCRes_iff {x : ℕ} :
    isFixCRes x ↔ isFixRC x ∨ x % 48001 = 39851 :=
  Iff.rfl

theorem isFixARes_iff {x : ℕ} :
    isFixARes x ↔ isFixBRes x ∨ isFixCRes x :=
  Iff.rfl

/-- List of `isFixRG` residues modulo `48001`. -/
@[expose] def fixRGResidues : List ℕ :=
  [0, 2000, 5999, 16001, 25900, 35800, 39900]

theorem fixRGResidues_def :
    fixRGResidues = [0, 2000, 5999, 16001, 25900, 35800, 39900] := rfl

/-- `fixRGResidues` is nonempty. -/
theorem fixRGResidues_ne_nil : fixRGResidues ≠ [] := by
  simp [fixRGResidues_def]

/-- Every element in `fixRGResidues` satisfies `isFixRG`. -/
theorem fixRGResidues_spec {x : ℕ} : x ∈ fixRGResidues → isFixRG x := by
  intro hx
  rw [isFixRG_iff]
  simp only [fixRGResidues_def, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Every `x < 48001` satisfying `isFixRG` belongs to `fixRGResidues`. -/
theorem mem_fixRGResidues_of_isFixRG {x : ℕ} (hx : isFixRG x) (hx48 : x < 48001) :
    x ∈ fixRGResidues := by
  rw [isFixRG_iff, Nat.mod_eq_of_lt hx48] at hx
  simp only [fixRGResidues_def, List.mem_cons, List.not_mem_nil, or_false]
  exact hx

private def fixBList : List ℕ :=
  [0, 19, 85, 2000, 5999, 6017, 16001, 25900, 32151, 35800, 39719, 39900, 40000]

private lemma isFixBRes_iff_mem {x : ℕ} :
    isFixBRes x ↔ x % 48001 ∈ fixBList := by
  simp only [isFixBRes_iff, isFixRG_iff, fixBList, List.mem_cons, List.not_mem_nil, or_false]
  tauto

private lemma check_fix_three_B :
    (fixBList.all fun x ↦ fixBList.all fun y ↦ fixBList.all fun z ↦
      (x + y + z) % 48001 != 16000) = true := by
  decide

private lemma check_fix_B_noGex_two_C :
    (fixBList.all fun b ↦
      b == 6017 ||
      (let rem := (16000 + 2 * 48001 - b) % 48001
       !(rem ≤ 10000) && !(39851 ≤ rem && rem ≤ 44851) && rem != 31701)) = true := by
  decide

private lemma check_fix_rb_BC :
    (fixBList.all fun y ↦
      let rem := (16000 + 2 * 48001 - 32151 - y) % 48001
      !(rem ≤ 5000) && (rem != 39851 || y == 40000)) = true := by
  decide

private lemma check_fix_rb_rc_sub :
    (fixBList.all fun b ↦
      let rem := (24001 + 48001 - b) % 48001
      !(rem ≤ 5000)) = true := by
  decide

private lemma check_fix_85_BB :
    (fixBList.all fun x ↦ fixBList.all fun y ↦
      let s := (85 + x + y) % 48001
      s < 15964 || 16000 < s) = true := by
  decide

private lemma check_fix_85_BC :
    (fixBList.all fun x ↦
      let lo := (85 + x) % 48001
      (lo + 5000 < 15964 || (16000 < lo && lo + 5000 < 48001 + 15964)) &&
      ((85 + x + 39851) % 48001 < 15964 || 16000 < (85 + x + 39851) % 48001)) = true := by
  decide

private lemma check_fix_rb_BB :
    (fixBList.all fun x ↦ fixBList.all fun y ↦
      let s := (32151 + x + y) % 48001
      s < 15964 || 16000 < s) = true := by
  decide

private lemma check_fix_rb_BC_miss :
    (fixBList.all fun x ↦
      let lo := (32151 + x) % 48001
      let s := (32151 + x + 39851) % 48001
      (lo + 5000 < 15964 || (16000 < lo && lo + 5000 < 48001 + 15964)) &&
      (x == 40000 || s < 15964 || 16000 < s)) = true := by
  decide

private lemma mod_add3_mod_48001 {x y z : ℕ} :
    (x % 48001 + y % 48001 + z % 48001) % 48001 = (x + y + z) % 48001 := by
  simp only [Nat.add_mod, Nat.mod_mod]

/-- `3 * B ≠ 16000 (mod 48001)`. -/
theorem fix_three_B_ne_16000 {x y z : ℕ}
    (hx : isFixBRes x) (hy : isFixBRes y) (hz : isFixBRes z) :
    (x + y + z) % 48001 ≠ 16000 := by
  rw [isFixBRes_iff_mem] at hx hy hz
  have h1 := List.all_eq_true.mp check_fix_three_B _ hx
  have h2 := List.all_eq_true.mp h1 _ hy
  have h3 := List.all_eq_true.mp h2 _ hz
  rw [← mod_add3_mod_48001]
  simpa using h3

/-- `3 * C ≠ 16000 (mod 48001)`. -/
theorem fix_three_C_ne_16000 {x y z : ℕ}
    (hx : isFixCRes x) (hy : isFixCRes y) (hz : isFixCRes z) :
    (x + y + z) % 48001 ≠ 16000 := by
  intro heq
  rw [← mod_add3_mod_48001] at heq
  dsimp only [isFixCRes, isFixRC] at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

/-- `(B \ {6017}) + 2 * C ≠ 16000 (mod 48001)`. -/
theorem fix_B_noGex_two_C_ne_16000 {x y z : ℕ}
    (hx : isFixBRes x) (hxgex : x % 48001 ≠ 6017)
    (hy : isFixCRes y) (hz : isFixCRes z) :
    (x + y + z) % 48001 ≠ 16000 := by
  rw [isFixBRes_iff_mem] at hx
  have hchk := List.all_eq_true.mp check_fix_B_noGex_two_C _ hx
  have hxlt : x % 48001 < 48001 := Nat.mod_lt _ (by omega)
  have hne : (x % 48001 == 6017) = false := beq_false_of_ne hxgex
  simp only [hne, Bool.false_or, Bool.and_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hchk
  rcases hchk with ⟨⟨hnot1, hnot2⟩, hnot3⟩
  intro heq
  rw [← mod_add3_mod_48001] at heq
  have hrem : (y % 48001 + z % 48001) % 48001 = (16000 + 2 * 48001 - x % 48001) % 48001 := by
    omega
  rw [← hrem] at hnot1 hnot2 hnot3
  have hylt : y % 48001 < 48001 := Nat.mod_lt _ (by omega)
  have hzlt : z % 48001 < 48001 := Nat.mod_lt _ (by omega)
  clear hrem heq hxlt hne hxgex hx
  dsimp only [isFixCRes, isFixRC] at hy hz
  rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

/-- `6017 + 39851 + C ≠ 16000 (mod 48001)`. -/
theorem fix_gex_rc_C_ne_16000 {x y z : ℕ}
    (hx : x % 48001 = 6017) (hy : y % 48001 = 39851) (hz : isFixCRes z) :
    (x + y + z) % 48001 ≠ 16000 := by
  intro heq
  rw [← mod_add3_mod_48001, hx, hy] at heq
  dsimp only [isFixCRes, isFixRC] at hz
  rcases hz with hz | hz <;> omega

/-- `32151 + B + C ≡ 16000 (mod 48001)` forces `(y % 48001, z % 48001) = (40000, 39851)`. -/
theorem fix_rb_BC_eq_16000 {x y z : ℕ} (hx : x % 48001 = 32151)
    (hy : isFixBRes y) (hz : isFixCRes z) (hsum : (x + y + z) % 48001 = 16000) :
    y % 48001 = 40000 ∧ z % 48001 = 39851 := by
  rw [isFixBRes_iff_mem] at hy
  have hchk := List.all_eq_true.mp check_fix_rb_BC _ hy
  have hylt : y % 48001 < 48001 := Nat.mod_lt _ (by omega)
  rw [← mod_add3_mod_48001, hx] at hsum
  have hz_eq : z % 48001 = (16000 + 2 * 48001 - 32151 - y % 48001) % 48001 := by
    dsimp only [isFixCRes, isFixRC] at hz
    rcases hz with hz | hz <;> omega
  rw [← hz_eq] at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hchk
  dsimp only [isFixCRes, isFixRC] at hz
  rcases hz with hz | hz
  · exact absurd hz hchk.1
  · exact ⟨by simpa [hz] using hchk.2, hz⟩

/-- `(B + RC) % 48001 ≠ (32151 + 39851) % 48001`. -/
theorem fix_rb_rc_sub_not_RC {x c : ℕ} (hx : isFixBRes x) (hc : isFixRC c) :
    (x + c) % 48001 ≠ (32151 + 39851) % 48001 := by
  rw [isFixBRes_iff_mem] at hx
  have hchk := List.all_eq_true.mp check_fix_rb_rc_sub _ hx
  have hxlt : x % 48001 < 48001 := Nat.mod_lt _ (by omega)
  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hchk
  intro heq
  rw [← Nat.add_mod_mod, ← Nat.mod_add_mod] at heq
  dsimp only [isFixRC] at hc
  omega

private lemma fixRG_of_lt {x : ℕ} (hx : x < 48001)
    (h : x = 0 ∨ x = 2000 ∨ x = 5999 ∨ x = 16001 ∨ x = 25900 ∨ x = 35800 ∨ x = 39900) :
    isFixRG x := by
  rw [isFixRG, Nat.mod_eq_of_lt hx]
  exact h

private lemma fixRC_of_le {c : ℕ} (hc : c ≤ 5000) : isFixRC c := by
  rw [isFixRC, Nat.mod_eq_of_lt (by omega)]
  exact hc

private lemma fixRCTrans_of_le {c : ℕ} (hc : c ≤ 4982) : isFixRCTrans c := by
  rw [isFixRCTrans, Nat.mod_eq_of_lt (by omega)]
  exact hc

/-- Every `n ≢ 16000 (mod 48001)` is in `isFixRG + 2 * isFixRC`. -/
theorem fix_RG_add_two_RC {n : ℕ} (hn : n % 48001 ≠ 16000) :
    ∃ g c₁ c₂ : ℕ, g < 48001 ∧ c₁ < 48001 ∧ c₂ < 48001 ∧
      isFixRG g ∧ isFixRC c₁ ∧ isFixRC c₂ ∧ (g + c₁ + c₂) % 48001 = n % 48001 := by
  set r := n % 48001
  have hr : r < 48001 := Nat.mod_lt _ (by omega)
  have hsplit : ∀ g k : ℕ, g < 48001 → isFixRG g → k ≤ 10000 → (g + k) % 48001 = r →
      ∃ g' c₁ c₂ : ℕ, g' < 48001 ∧ c₁ < 48001 ∧ c₂ < 48001 ∧
        isFixRG g' ∧ isFixRC c₁ ∧ isFixRC c₂ ∧ (g' + c₁ + c₂) % 48001 = r := by
    intro g k hgR hg hk hsum
    by_cases hk5 : k ≤ 5000
    · exact ⟨g, k, 0, hgR, by omega, by omega, hg, fixRC_of_le hk5, fixRC_of_le (by omega),
        by simpa using hsum⟩
    · exact ⟨g, 5000, k - 5000, hgR, by omega, by omega, hg,
        fixRC_of_le (by omega), fixRC_of_le (by omega),
        by rw [show g + 5000 + (k - 5000) = g + k by omega]; exact hsum⟩
  by_cases h1 : r ≤ 10000
  · exact hsplit 0 r (by omega) (fixRG_of_lt (by omega) (by omega)) h1 (by omega)
  · by_cases h2 : r ≤ 12000
    · exact hsplit 2000 (r - 2000) (by omega)
        (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
    · by_cases h3 : r < 16000
      · exact hsplit 5999 (r - 5999) (by omega)
          (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
      · by_cases h4 : r ≤ 26001
        · exact hsplit 16001 (r - 16001) (by omega)
            (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
        · by_cases h5 : r ≤ 35900
          · exact hsplit 25900 (r - 25900) (by omega)
              (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
          · by_cases h6 : r ≤ 45800
            · exact hsplit 35800 (r - 35800) (by omega)
                (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
            · exact hsplit 39900 (r - 39900) (by omega)
                (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)

/-- Every `n` with `n % 48001 ∉ [15964, 16000]` is in `isFixRG + 2 * isFixRCTrans`. -/
theorem fix_RG_add_two_RCTrans {n : ℕ} (hn : n % 48001 < 15964 ∨ 16000 < n % 48001) :
    ∃ g c₁ c₂ : ℕ, g < 48001 ∧ c₁ < 48001 ∧ c₂ < 48001 ∧
      isFixRG g ∧ isFixRCTrans c₁ ∧ isFixRCTrans c₂ ∧ (g + c₁ + c₂) % 48001 = n % 48001 := by
  set r := n % 48001
  have hr : r < 48001 := Nat.mod_lt _ (by omega)
  have hsplit : ∀ g k : ℕ, g < 48001 → isFixRG g → k ≤ 9964 → (g + k) % 48001 = r →
      ∃ g' c₁ c₂ : ℕ, g' < 48001 ∧ c₁ < 48001 ∧ c₂ < 48001 ∧
        isFixRG g' ∧ isFixRCTrans c₁ ∧ isFixRCTrans c₂ ∧ (g' + c₁ + c₂) % 48001 = r := by
    intro g k hgR hg hk hsum
    by_cases hk5 : k ≤ 4982
    · exact ⟨g, k, 0, hgR, by omega, by omega, hg,
        fixRCTrans_of_le hk5, fixRCTrans_of_le (by omega), by simpa using hsum⟩
    · exact ⟨g, 4982, k - 4982, hgR, by omega, by omega, hg,
        fixRCTrans_of_le (by omega), fixRCTrans_of_le (by omega),
        by rw [show g + 4982 + (k - 4982) = g + k by omega]; exact hsum⟩
  by_cases h1 : r ≤ 9964
  · exact hsplit 0 r (by omega) (fixRG_of_lt (by omega) (by omega)) h1 (by omega)
  · by_cases h2 : r ≤ 11964
    · exact hsplit 2000 (r - 2000) (by omega)
        (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
    · by_cases h3 : r < 15964
      · exact hsplit 5999 (r - 5999) (by omega)
          (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
      · by_cases h4 : r ≤ 25965
        · exact hsplit 16001 (r - 16001) (by omega)
            (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
        · by_cases h5 : r ≤ 35864
          · exact hsplit 25900 (r - 25900) (by omega)
              (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
          · by_cases h6 : r ≤ 45764
            · exact hsplit 35800 (r - 35800) (by omega)
                (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)
            · exact hsplit 39900 (r - 39900) (by omega)
                (fixRG_of_lt (by omega) (by omega)) (by omega) (by omega)

/-- Every `n` is in `2 * isFixRG + isFixRCTrans` modulo `48001`. -/
theorem fix_two_RG_add_RCTrans (n : ℕ) :
    ∃ g₁ g₂ c : ℕ, g₁ < 48001 ∧ g₂ < 48001 ∧ c < 48001 ∧
      isFixRG g₁ ∧ isFixRG g₂ ∧ isFixRCTrans c ∧ (g₁ + g₂ + c) % 48001 = n % 48001 := by
  set r := n % 48001
  have hr : r < 48001 := Nat.mod_lt _ (by omega)
  have hmk : ∀ g₁ g₂ c : ℕ, g₁ < 48001 → g₂ < 48001 → isFixRG g₁ → isFixRG g₂ →
      c ≤ 4982 → (g₁ + g₂ + c) % 48001 = r →
      ∃ a b d : ℕ, a < 48001 ∧ b < 48001 ∧ d < 48001 ∧
        isFixRG a ∧ isFixRG b ∧ isFixRCTrans d ∧ (a + b + d) % 48001 = r :=
    fun g₁ g₂ c h1 h2 hg₁ hg₂ hc hsum ↦
      ⟨g₁, g₂, c, h1, h2, by omega, hg₁, hg₂, fixRCTrans_of_le hc, hsum⟩
  have h0 : isFixRG 0 := fixRG_of_lt (by omega) (by omega)
  have h2 : isFixRG 2000 := fixRG_of_lt (by omega) (by omega)
  have h5 : isFixRG 5999 := fixRG_of_lt (by omega) (by omega)
  have h16 : isFixRG 16001 := fixRG_of_lt (by omega) (by omega)
  have h25 : isFixRG 25900 := fixRG_of_lt (by omega) (by omega)
  have h35 : isFixRG 35800 := fixRG_of_lt (by omega) (by omega)
  have h39 : isFixRG 39900 := fixRG_of_lt (by omega) (by omega)
  by_cases c1 : r ≤ 4982
  · exact hmk 0 0 r (by omega) (by omega) h0 h0 c1 (by omega)
  · by_cases c2 : r ≤ 8982
    · exact hmk 2000 2000 (r - 4000) (by omega) (by omega) h2 h2 (by omega) (by omega)
    · by_cases c3 : r ≤ 12981
      · exact hmk 2000 5999 (r - 7999) (by omega) (by omega) h2 h5 (by omega) (by omega)
      · by_cases c4 : r ≤ 16980
        · exact hmk 5999 5999 (r - 11998) (by omega) (by omega) h5 h5 (by omega) (by omega)
        · by_cases c5 : r ≤ 20983
          · exact hmk 0 16001 (r - 16001) (by omega) (by omega) h0 h16 (by omega) (by omega)
          · by_cases c6 : r ≤ 22983
            · exact hmk 2000 16001 (r - 18001) (by omega) (by omega) h2 h16 (by omega) (by omega)
            · by_cases c7 : r ≤ 26982
              · exact hmk 5999 16001 (r - 22000) (by omega) (by omega) h5 h16 (by omega) (by omega)
              · by_cases c8 : r ≤ 30882
                · exact hmk 0 25900 (r - 25900) (by omega) (by omega) h0 h25 (by omega) (by omega)
                · by_cases c9 : r ≤ 32882
                  · exact hmk 2000 25900 (r - 27900) (by omega) (by omega) h2 h25 (by omega)
                      (by omega)
                  · by_cases c10 : r ≤ 36881
                    · exact hmk 5999 25900 (r - 31899) (by omega) (by omega) h5 h25 (by omega)
                        (by omega)
                    · by_cases c11 : r ≤ 40782
                      · exact hmk 0 35800 (r - 35800) (by omega) (by omega) h0 h35 (by omega)
                          (by omega)
                      · by_cases c12 : r ≤ 42782
                        · exact hmk 2000 35800 (r - 37800) (by omega) (by omega) h2 h35 (by omega)
                            (by omega)
                        · by_cases c13 : r ≤ 46781
                          · exact hmk 5999 35800 (r - 41799) (by omega) (by omega) h5 h35
                              (by omega) (by omega)
                          · exact hmk 5999 39900 (r - 45899) (by omega) (by omega) h5 h39
                              (by omega) (by omega)

/-- `(85 + x + y) % 48001` never lies in `[15964, 16000]` for `x, y ∈ isFixARes`. -/
theorem fix_85_not_miss {x y : ℕ} (hx : isFixARes x) (hy : isFixARes y) :
    (85 + x + y) % 48001 < 15964 ∨ 16000 < (85 + x + y) % 48001 := by
  have hmod : (85 + x + y) % 48001 = (85 + x % 48001 + y % 48001) % 48001 := by
    simp only [Nat.add_mod, Nat.mod_mod]
  have hbc : ∀ a c : ℕ, isFixBRes a → isFixCRes c →
      (85 + a + c) % 48001 < 15964 ∨ 16000 < (85 + a + c) % 48001 := by
    intro a c ha hc
    rw [isFixBRes_iff_mem] at ha
    have hchk := List.all_eq_true.mp check_fix_85_BC _ ha
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
    have hm : (85 + a + c) % 48001 = ((85 + a % 48001) % 48001 + c % 48001) % 48001 := by
      simp only [Nat.add_mod, Nat.mod_mod]
    dsimp only [isFixCRes, isFixRC] at hc
    rcases hc with hc | hc
    · have hlo : (85 + a % 48001) % 48001 + 5000 < 15964 ∨
          (16000 < (85 + a % 48001) % 48001 ∧
            (85 + a % 48001) % 48001 + 5000 < 48001 + 15964) := hchk.1
      rw [hm]
      rcases hlo with h1 | ⟨h1, h2⟩ <;> omega
    · have hrc := hchk.2
      rw [show (85 + a + c) % 48001 = (85 + a % 48001 + 39851) % 48001 by
        simp only [Nat.add_mod, Nat.mod_mod, hc]]
      exact hrc
  rcases hx with hxB | hxC <;> rcases hy with hyB | hyC
  · rw [isFixBRes_iff_mem] at hxB hyB
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp check_fix_85_BB _ hxB) _ hyB
    rw [hmod]
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using h1
  · exact hbc x y hxB hyC
  · rw [show 85 + x + y = 85 + y + x by omega]
    exact hbc y x hyB hxC
  · rw [hmod]
    dsimp only [isFixCRes, isFixRC] at hxC hyC
    rcases hxC with hxC | hxC <;> rcases hyC with hyC | hyC <;> omega

/-- `(32151 + x + y) % 48001 ∈ [15964, 16000]` for `x, y ∈ isFixARes` forces
`{x % 48001, y % 48001} = {40000, 39851}`. -/
theorem fix_rb_not_miss {x y : ℕ} (hx : isFixARes x) (hy : isFixARes y)
    (hlo : 15964 ≤ (32151 + x + y) % 48001) (hhi : (32151 + x + y) % 48001 ≤ 16000) :
    (x % 48001 = 40000 ∧ y % 48001 = 39851) ∨
      (x % 48001 = 39851 ∧ y % 48001 = 40000) := by
  have hmod : (32151 + x + y) % 48001 = (32151 + x % 48001 + y % 48001) % 48001 := by
    simp only [Nat.add_mod, Nat.mod_mod]
  have hbc : ∀ a c : ℕ, isFixBRes a → isFixCRes c →
      15964 ≤ (32151 + a + c) % 48001 → (32151 + a + c) % 48001 ≤ 16000 →
      a % 48001 = 40000 ∧ c % 48001 = 39851 := by
    intro a c ha hc hla hha
    rw [isFixBRes_iff_mem] at ha
    have hchk := List.all_eq_true.mp check_fix_rb_BC_miss _ ha
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
    have hm : (32151 + a + c) % 48001 = ((32151 + a % 48001) % 48001 + c % 48001) % 48001 := by
      simp only [Nat.add_mod, Nat.mod_mod]
    dsimp only [isFixCRes, isFixRC] at hc
    rcases hc with hc | hc
    · exfalso
      have h1 := hchk.1
      rw [hm] at hla hha
      rcases h1 with h1 | ⟨h1, h2⟩ <;> omega
    · refine ⟨?_, hc⟩
      have h2 := hchk.2
      rw [show (32151 + a + c) % 48001 = (32151 + a % 48001 + 39851) % 48001 by
        simp only [Nat.add_mod, Nat.mod_mod, hc]] at hla hha
      rcases h2 with (h2 | h2) | h2
      · exact h2
      · exact absurd hla (not_le_of_gt h2)
      · exact absurd hha (not_le_of_gt h2)
  rcases hx with hxB | hxC <;> rcases hy with hyB | hyC
  · exfalso
    rw [isFixBRes_iff_mem] at hxB hyB
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp check_fix_rb_BB _ hxB) _ hyB
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
    rw [hmod] at hlo hhi
    omega
  · exact Or.inl (hbc x y hxB hyC hlo hhi)
  · rw [show 32151 + x + y = 32151 + y + x by omega] at hlo hhi
    exact Or.inr ⟨(hbc y x hyB hxC hlo hhi).2, (hbc y x hyB hxC hlo hhi).1⟩
  · exfalso
    rw [hmod] at hlo hhi
    dsimp only [isFixCRes, isFixRC] at hxC hyC
    rcases hxC with hxC | hxC <;> rcases hyC with hyC | hyC <;> omega

/-- `6017 + 2 * isFixRC` hits `16000 (mod 48001)`. -/
theorem fix_gex_add_two_RC :
    ∃ c₁ c₂ : ℕ, c₁ < 48001 ∧ c₂ < 48001 ∧ isFixRC c₁ ∧ isFixRC c₂ ∧
      (6017 + c₁ + c₂) % 48001 = 16000 := by
  refine ⟨5000, 4983, by omega, by omega, fixRC_of_le (by omega), fixRC_of_le (by omega), ?_⟩
  decide

end FixMod48001

end Papers.arxiv_2609_08706

end
