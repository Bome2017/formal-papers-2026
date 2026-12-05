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
# Stage Modulus R = 48 S + 1 Arithmetic for the Literal Lemma 1 Counterexample

Parametric stage-modulus (`R = 48 S + 1`, `S ≥ 100`) residue predicates and additive lemmas
supporting the counterexample refuting literal Lemma 1 of
`arXiv:2609.08706`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_08706.isStageRG_R`, `Papers.arxiv_2609_08706.isStageRC_R`,
  `Papers.arxiv_2609_08706.isStageB_R`, `Papers.arxiv_2609_08706.isStageC_R`,
  `Papers.arxiv_2609_08706.isStageA_R`.
* `Papers.arxiv_2609_08706.stageR_RG_add_two_RC`,
  `Papers.arxiv_2609_08706.stageR_gex_add_two_RC`,
  `Papers.arxiv_2609_08706.stageR_two_RG_add_RC`,
  `Papers.arxiv_2609_08706.stageR_three_B_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_three_C_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_B_noGex_two_C_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_gex_rc_C_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_rb_BC_eq_bp`,
  `Papers.arxiv_2609_08706.stageR_small_add_A_sq_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_two_small_add_A_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_zero_add_B_add_C_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_zero_add_two_C_ne_bp`,
  `Papers.arxiv_2609_08706.stageR_rb_rc_sub_not_RC`.

## Source correspondence

Supports `Papers.arxiv_2609_08706.exists_counterexample_erdos_nathanson`
(`Chenyang20260908.tex:122–169`).

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2609_08706

section StageModR

/-- Residue predicate for `RG_R` modulo `R = 48 S + 1`. -/
def isStageRG_R (S x : ℕ) : Prop :=
  let r := x % (48 * S + 1)
  r = 0 ∨ r = 2 * S ∨ r = 6 * S - 1 ∨ r = 16 * S + 1 ∨
    r = 26 * S ∨ r = 36 * S ∨ r = 40 * S

/-- Residue predicate for `RC_R = [0, 5 S]` modulo `R = 48 S + 1`. -/
def isStageRC_R (S x : ℕ) : Prop :=
  x % (48 * S + 1) ≤ 5 * S

/-- Residue predicate for `B_R` modulo `R = 48 S + 1`. -/
def isStageB_R (S x : ℕ) : Prop :=
  isStageRG_R S x ∨ x % (48 * S + 1) = 6 * S + 17 ∨
    x % (48 * S + 1) = 32 * S + 1 ∨ x % (48 * S + 1) = 40 * S - 131

/-- Residue predicate for `C_R` modulo `R = 48 S + 1`. -/
def isStageC_R (S x : ℕ) : Prop :=
  isStageRC_R S x ∨ x % (48 * S + 1) = 40 * S + 1

/-- Combined residue predicate for `A_R = B_R ∪ C_R` modulo `R = 48 S + 1`. -/
def isStageA_R (S x : ℕ) : Prop :=
  isStageB_R S x ∨ isStageC_R S x


theorem isStageRG_R_iff {S x : ℕ} :
    isStageRG_R S x ↔ (let r := x % (48 * S + 1)
      r = 0 ∨ r = 2 * S ∨ r = 6 * S - 1 ∨ r = 16 * S + 1 ∨
        r = 26 * S ∨ r = 36 * S ∨ r = 40 * S) :=
  Iff.rfl

theorem isStageRC_R_iff {S x : ℕ} :
    isStageRC_R S x ↔ x % (48 * S + 1) ≤ 5 * S :=
  Iff.rfl

theorem isStageB_R_iff {S x : ℕ} :
    isStageB_R S x ↔ isStageRG_R S x ∨ x % (48 * S + 1) = 6 * S + 17 ∨
      x % (48 * S + 1) = 32 * S + 1 ∨ x % (48 * S + 1) = 40 * S - 131 :=
  Iff.rfl

theorem isStageC_R_iff {S x : ℕ} :
    isStageC_R S x ↔ isStageRC_R S x ∨ x % (48 * S + 1) = 40 * S + 1 :=
  Iff.rfl

theorem isStageA_R_iff {S x : ℕ} :
    isStageA_R S x ↔ isStageB_R S x ∨ isStageC_R S x :=
  Iff.rfl

private lemma mod_add3_mod_eq {m x y z : ℕ} :
    (x % m + y % m + z % m) % m = (x + y + z) % m := by
  simp only [Nat.add_mod, Nat.mod_mod]
private lemma stageRG_R_of_lt {S x : ℕ} (hx : x < 48 * S + 1)
    (h : x = 0 ∨ x = 2 * S ∨ x = 6 * S - 1 ∨ x = 16 * S + 1 ∨
      x = 26 * S ∨ x = 36 * S ∨ x = 40 * S) :
    isStageRG_R S x := by
  rw [isStageRG_R, Nat.mod_eq_of_lt hx]
  exact h

private lemma stageRC_R_of_le {S c : ℕ} (hc : c ≤ 5 * S) :
    isStageRC_R S c := by
  rw [isStageRC_R, Nat.mod_eq_of_lt (by omega)]
  exact hc

private lemma sum3_mod_eq_16S_nat {S a b c : ℕ} (ha : a < 48 * S + 1) (hb : b < 48 * S + 1)
    (hc : c < 48 * S + 1) (hsum : (a + b + c) % (48 * S + 1) = 16 * S) :
    a + b + c = 16 * S ∨ a + b + c = 64 * S + 1 ∨ a + b + c = 112 * S + 2 := by
  have hdiv := Nat.div_add_mod (a + b + c) (48 * S + 1)
  rw [hsum] at hdiv
  have hqlt : (a + b + c) / (48 * S + 1) < 3 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by omega)
  obtain ⟨q, hq⟩ : ∃ q, (a + b + c) / (48 * S + 1) = q := ⟨_, rfl⟩
  rw [hq] at hdiv hqlt
  rcases q with _ | q
  · simp at hdiv; left; omega
  · rcases q with _ | q
    · simp at hdiv; right; left; omega
    · rcases q with _ | k
      · simp at hdiv; right; right; omega
      · omega

private lemma sum3_mod_eq_16S_of_orig {S x y z : ℕ}
    (hsum : (x + y + z) % (48 * S + 1) = 16 * S) :
    x % (48 * S + 1) + y % (48 * S + 1) + z % (48 * S + 1) = 16 * S ∨
    x % (48 * S + 1) + y % (48 * S + 1) + z % (48 * S + 1) = 64 * S + 1 ∨
    x % (48 * S + 1) + y % (48 * S + 1) + z % (48 * S + 1) = 112 * S + 2 := by
  rw [← mod_add3_mod_eq] at hsum
  exact sum3_mod_eq_16S_nat (Nat.mod_lt x (Nat.succ_pos _))
    (Nat.mod_lt y (Nat.succ_pos _)) (Nat.mod_lt z (Nat.succ_pos _)) hsum

/-- Every `n ≢ 16 S (mod 48 S + 1)` is in `RG_R + 2 * RC_R`. -/
theorem stageR_RG_add_two_RC {S : ℕ} (hS : 100 ≤ S) (n : ℕ)
    (hn : n % (48 * S + 1) ≠ 16 * S) :
    ∃ g < 48 * S + 1, isStageRG_R S g ∧
      ∃ c₁ < 48 * S + 1, ∃ c₂ < 48 * S + 1,
        isStageRC_R S c₁ ∧ isStageRC_R S c₂ ∧
        (g + c₁ + c₂) % (48 * S + 1) = n % (48 * S + 1) := by
  set r := n % (48 * S + 1)
  have hr : r < 48 * S + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hsplit : ∀ (g k : ℕ), g < 48 * S + 1 → isStageRG_R S g → k ≤ 10 * S →
      g + k = r →
      ∃ g' < 48 * S + 1, isStageRG_R S g' ∧
        ∃ c₁ < 48 * S + 1, ∃ c₂ < 48 * S + 1,
          isStageRC_R S c₁ ∧ isStageRC_R S c₂ ∧ (g' + c₁ + c₂) % (48 * S + 1) = r := by
    intro g k hgR hg hk hsum
    by_cases hk5 : k ≤ 5 * S
    · exact ⟨g, hgR, hg, k, by omega, 0, by omega, stageRC_R_of_le hk5,
        stageRC_R_of_le (by omega), by rw [add_zero, hsum, Nat.mod_eq_of_lt hr]⟩
    · exact ⟨g, hgR, hg, 5 * S, by omega, k - 5 * S, by omega, stageRC_R_of_le (by omega),
        stageRC_R_of_le (by omega), by
          rw [show g + 5 * S + (k - 5 * S) = g + k by omega, hsum, Nat.mod_eq_of_lt hr]⟩
  by_cases h1 : r ≤ 10 * S
  · exact hsplit 0 r (by omega) (stageRG_R_of_lt (by omega) (by left; rfl)) h1 (by omega)
  · by_cases h2 : r ≤ 12 * S
    · exact hsplit (2 * S) (r - 2 * S) (by omega)
        (stageRG_R_of_lt (by omega) (by right; left; rfl)) (by omega) (by omega)
    · by_cases h3 : r < 16 * S
      · exact hsplit (6 * S - 1) (r - (6 * S - 1)) (by omega)
          (stageRG_R_of_lt (by omega) (by right; right; left; rfl)) (by omega) (by omega)
      · by_cases h4 : r ≤ 26 * S + 1
        · exact hsplit (16 * S + 1) (r - (16 * S + 1)) (by omega)
            (stageRG_R_of_lt (by omega) (by right; right; right; left; rfl)) (by omega) (by omega)
        · by_cases h5 : r ≤ 36 * S
          · exact hsplit (26 * S) (r - 26 * S) (by omega)
              (stageRG_R_of_lt (by omega) (by right; right; right; right; left; rfl))
              (by omega) (by omega)
          · by_cases h6 : r ≤ 46 * S
            · exact hsplit (36 * S) (r - 36 * S) (by omega)
                (stageRG_R_of_lt (by omega) (by right; right; right; right; right; left; rfl))
                (by omega) (by omega)
            · exact hsplit (40 * S) (r - 40 * S) (by omega)
                (stageRG_R_of_lt (by omega) (by right; right; right; right; right; right; rfl))
                (by omega) (by omega)

/-- `6 S + 17 + 2 * RC_R` hits `16 S (mod 48 S + 1)`. -/
theorem stageR_gex_add_two_RC {S : ℕ} (hS : 100 ≤ S) :
    ∃ c₁ < 48 * S + 1, ∃ c₂ < 48 * S + 1,
      isStageRC_R S c₁ ∧ isStageRC_R S c₂ ∧
      (6 * S + 17 + c₁ + c₂) % (48 * S + 1) = 16 * S := by
  refine ⟨5 * S, by omega, 5 * S - 17, by omega,
    stageRC_R_of_le (by omega), stageRC_R_of_le (by omega), ?_⟩
  rw [show 6 * S + 17 + 5 * S + (5 * S - 17) = 16 * S by omega,
    Nat.mod_eq_of_lt (by omega)]

/-- Every `n` is in `2 * RG_R + RC_R` modulo `48 S + 1`. -/
theorem stageR_two_RG_add_RC {S : ℕ} (hS : 100 ≤ S) (n : ℕ) :
    ∃ g₁ < 48 * S + 1, ∃ g₂ < 48 * S + 1, ∃ c < 48 * S + 1,
      isStageRG_R S g₁ ∧ isStageRG_R S g₂ ∧ isStageRC_R S c ∧
      (g₁ + g₂ + c) % (48 * S + 1) = n % (48 * S + 1) := by
  set r := n % (48 * S + 1)
  have hr : r < 48 * S + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hmk : ∀ g₁ g₂ : ℕ, g₁ < 48 * S + 1 → g₂ < 48 * S + 1 →
      isStageRG_R S g₁ → isStageRG_R S g₂ →
      ∀ c : ℕ, c ≤ 5 * S → g₁ + g₂ + c = r →
      ∃ a < 48 * S + 1, ∃ b < 48 * S + 1, ∃ d < 48 * S + 1,
        isStageRG_R S a ∧ isStageRG_R S b ∧ isStageRC_R S d ∧
        (a + b + d) % (48 * S + 1) = r :=
    fun g₁ g₂ h1 h2 hg₁ hg₂ c hc hsum ↦
      ⟨g₁, h1, g₂, h2, c, by omega, hg₁, hg₂, stageRC_R_of_le hc,
        by rw [hsum, Nat.mod_eq_of_lt hr]⟩
  have h0 : isStageRG_R S 0 := stageRG_R_of_lt (by omega) (by left; rfl)
  have h2 : isStageRG_R S (2 * S) := stageRG_R_of_lt (by omega) (by right; left; rfl)
  have h6 : isStageRG_R S (6 * S - 1) := stageRG_R_of_lt (by omega) (by right; right; left; rfl)
  have h16 : isStageRG_R S (16 * S + 1) :=
    stageRG_R_of_lt (by omega) (by right; right; right; left; rfl)
  have h26 : isStageRG_R S (26 * S) :=
    stageRG_R_of_lt (by omega) (by right; right; right; right; left; rfl)
  have h36 : isStageRG_R S (36 * S) :=
    stageRG_R_of_lt (by omega) (by right; right; right; right; right; left; rfl)
  have h40 : isStageRG_R S (40 * S) :=
    stageRG_R_of_lt (by omega) (by right; right; right; right; right; right; rfl)
  by_cases c1 : r ≤ 5 * S
  · exact hmk 0 0 (by omega) (by omega) h0 h0 r c1 (by omega)
  · by_cases c2 : r ≤ 9 * S
    · exact hmk (2 * S) (2 * S) (by omega) (by omega) h2 h2 (r - 4 * S) (by omega) (by omega)
    · by_cases c3 : r ≤ 13 * S - 1
      · exact hmk (2 * S) (6 * S - 1) (by omega) (by omega) h2 h6
          (r - (8 * S - 1)) (by omega) (by omega)
      · by_cases c4 : r ≤ 17 * S - 2
        · exact hmk (6 * S - 1) (6 * S - 1) (by omega) (by omega) h6 h6
            (r - (12 * S - 2)) (by omega) (by omega)
        · by_cases c5 : r ≤ 21 * S + 1
          · exact hmk 0 (16 * S + 1) (by omega) (by omega) h0 h16
              (r - (16 * S + 1)) (by omega) (by omega)
          · by_cases c6 : r ≤ 23 * S + 1
            · exact hmk (2 * S) (16 * S + 1) (by omega) (by omega) h2 h16
                (r - (18 * S + 1)) (by omega) (by omega)
            · by_cases c7 : r ≤ 27 * S
              · exact hmk (6 * S - 1) (16 * S + 1) (by omega) (by omega) h6 h16
                  (r - 22 * S) (by omega) (by omega)
              · by_cases c8 : r ≤ 31 * S
                · exact hmk 0 (26 * S) (by omega) (by omega) h0 h26
                    (r - 26 * S) (by omega) (by omega)
                · by_cases c9 : r ≤ 33 * S
                  · exact hmk (2 * S) (26 * S) (by omega) (by omega) h2 h26
                      (r - 28 * S) (by omega) (by omega)
                  · by_cases c10 : r ≤ 37 * S - 1
                    · exact hmk (6 * S - 1) (26 * S) (by omega) (by omega) h6 h26
                        (r - (32 * S - 1)) (by omega) (by omega)
                    · by_cases c11 : r ≤ 41 * S
                      · exact hmk 0 (36 * S) (by omega) (by omega) h0 h36
                          (r - 36 * S) (by omega) (by omega)
                      · by_cases c12 : r ≤ 43 * S
                        · exact hmk (2 * S) (36 * S) (by omega) (by omega) h2 h36
                            (r - 38 * S) (by omega) (by omega)
                        · by_cases c13 : r ≤ 47 * S - 1
                          · exact hmk (6 * S - 1) (36 * S) (by omega) (by omega) h6 h36
                              (r - (42 * S - 1)) (by omega) (by omega)
                          · exact hmk (6 * S - 1) (40 * S) (by omega) (by omega) h6 h40
                              (r - (46 * S - 1)) (by omega) (by omega)

private def stageBParams : List (ℤ × ℤ) :=
  [(0, 0), (2, 0), (6, -1), (16, 1), (26, 0), (36, 0), (40, 0), (6, 17), (32, 1), (40, -131)]

private def stageAPointParams : List (ℤ × ℤ) :=
  (40, 1) :: stageBParams

private lemma isStageB_R_params {S x : ℕ} (hS : 100 ≤ S) (hx : isStageB_R S x) :
    ∃ p ∈ stageBParams, ((x % (48 * S + 1) : ℕ) : ℤ) = p.1 * (S : ℤ) + p.2 := by
  rcases hx with (h | h | h | h | h | h | h) | h | h | h
  · exact ⟨(0, 0), by simp [stageBParams], by rw [h]; norm_num⟩
  · exact ⟨(2, 0), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(6, -1), by simp [stageBParams], by rw [h, Nat.cast_sub (by omega)]; push_cast; ring⟩
  · exact ⟨(16, 1), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(26, 0), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(36, 0), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(40, 0), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(6, 17), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(32, 1), by simp [stageBParams], by rw [h]; push_cast; ring⟩
  · exact ⟨(40, -131), by simp [stageBParams], by rw [h, Nat.cast_sub (by omega)]; push_cast; ring⟩

private lemma isStageA_R_params {S x : ℕ} (hS : 100 ≤ S) (hx : isStageA_R S x) :
    isStageRC_R S x ∨
      ∃ p ∈ stageAPointParams, ((x % (48 * S + 1) : ℕ) : ℤ) = p.1 * (S : ℤ) + p.2 := by
  rcases hx with hxB | (hxRC | hx40)
  · obtain ⟨p, hp, hpeq⟩ := isStageB_R_params hS hxB
    exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, hpeq⟩
  · exact Or.inl hxRC
  · exact Or.inr ⟨(40, 1), List.mem_cons_self, by rw [hx40]; push_cast; ring⟩

private lemma check_three_B_params :
    (stageBParams.all fun p ↦ stageBParams.all fun q ↦ stageBParams.all fun r ↦
      ([0, 1, 2] : List ℤ).all fun m ↦
        let A := p.1 + q.1 + r.1 - (16 + 48 * m)
        let B := p.2 + q.2 + r.2 - m
        if A == 0 then B != 0 else B.natAbs < 100 * A.natAbs) = true := by
  decide

private lemma check_small_A_rc_point :
    (stageAPointParams.all fun p ↦
      ([0, 1, 2] : List ℤ).all fun m ↦
        let target : ℤ := 16 + 48 * m
        let hi : ℤ := p.1 + 5
        (target ≤ p.1 && p.2 + 100 * (p.1 - target) > m) ||
        (hi < target && 10 * (target - hi) ≥ 1 &&
          (10 * (target - hi) - 1) * 100 + 10 * (m - p.2) > 0)) = true := by
  decide

private lemma check_small_A_two_points :
    (stageAPointParams.all fun p ↦ stageAPointParams.all fun q ↦
      ([0, 1, 2] : List ℤ).all fun m ↦
        let A : ℤ := 16 + 48 * m - (p.1 + q.1)
        let B : ℤ := m - (p.2 + q.2)
        if A < 0 then B < 100 * (-A)
        else if A == 0 then B < 0
        else 10 * B + 100 * (10 * A - 1) ≥ 0) = true := by
  decide

private lemma sum3_mod_eq_16S_int {S a b c : ℕ} (ha : a < 48 * S + 1) (hb : b < 48 * S + 1)
    (hc : c < 48 * S + 1) (hsum : (a + b + c) % (48 * S + 1) = 16 * S) :
    ∃ m ∈ ([0, 1, 2] : List ℤ),
      (a : ℤ) + (b : ℤ) + (c : ℤ) = 16 * (S : ℤ) + m * (48 * (S : ℤ) + 1) := by
  rcases sum3_mod_eq_16S_nat ha hb hc hsum with h0 | h1 | h2
  · refine ⟨0, by simp, ?_⟩; omega
  · refine ⟨1, by simp, ?_⟩; omega
  · refine ⟨2, by simp, ?_⟩; omega

/-- `3 * B_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_three_B_ne_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : isStageB_R S x) (hy : isStageB_R S y) (hz : isStageB_R S z) :
    (x + y + z) % (48 * S + 1) ≠ 16 * S := by
  intro heq
  rw [← mod_add3_mod_eq] at heq
  obtain ⟨p, hp, hpx⟩ := isStageB_R_params hS hx
  obtain ⟨q, hq, hqy⟩ := isStageB_R_params hS hy
  obtain ⟨r, hr, hrz⟩ := isStageB_R_params hS hz
  obtain ⟨m, hmL, hmeq⟩ := sum3_mod_eq_16S_int (Nat.mod_lt x (Nat.succ_pos _))
    (Nat.mod_lt y (Nat.succ_pos _)) (Nat.mod_lt z (Nat.succ_pos _)) heq
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp check_three_B_params p hp) q hq) r hr) m hmL
  dsimp only at hchk
  set A : ℤ := p.1 + q.1 + r.1 - (16 + 48 * m)
  set B : ℤ := p.2 + q.2 + r.2 - m
  have hlin : A * (S : ℤ) + B = 0 := by
    calc A * (S : ℤ) + B
        = (p.1 * (S : ℤ) + p.2) + (q.1 * (S : ℤ) + q.2) + (r.1 * (S : ℤ) + r.2) -
            (16 * (S : ℤ) + m * (48 * (S : ℤ) + 1)) := by dsimp [A, B]; ring
      _ = 0 := by rw [← hpx, ← hqy, ← hrz, hmeq]; ring
  by_cases hA : A = 0
  · rw [hA, zero_mul, zero_add] at hlin
    simp only [hA, beq_self_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hchk
    exact hchk hlin
  · have hAbe : (A == 0) = false := beq_false_of_ne hA
    simp only [hAbe, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    have hAbs : A.natAbs * S = B.natAbs := by
      have h1 : (A * (S : ℤ)).natAbs = (-B).natAbs := congrArg Int.natAbs (by omega : A * S = -B)
      rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_natCast] at h1
      exact h1
    have hmul : 100 * A.natAbs ≤ A.natAbs * S := by
      rw [Nat.mul_comm 100]
      exact Nat.mul_le_mul_left _ hS
    omega

/-- `3 * C_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_three_C_ne_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : isStageC_R S x) (hy : isStageC_R S y) (hz : isStageC_R S z) :
    (x + y + z) % (48 * S + 1) ≠ 16 * S := by
  intro heq
  have hsum := sum3_mod_eq_16S_of_orig heq
  dsimp only [isStageC_R, isStageRC_R] at hx hy hz
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

/-- `(B_R \ {gex}) + 2 * C_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_B_noGex_two_C_ne_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : isStageB_R S x) (hxgex : x % (48 * S + 1) ≠ 6 * S + 17)
    (hy : isStageC_R S y) (hz : isStageC_R S z) :
    (x + y + z) % (48 * S + 1) ≠ 16 * S := by
  have hx_rng : x % (48 * S + 1) < 6 * S ∨
      (16 * S < x % (48 * S + 1) ∧ x % (48 * S + 1) < 19 * S) ∨
      (24 * S < x % (48 * S + 1) ∧ x % (48 * S + 1) < 41 * S ∧
        x % (48 * S + 1) ≠ 32 * S) := by
    dsimp only [isStageB_R, isStageRG_R] at hx
    rcases hx with (h | h | h | h | h | h | h) | h | h | h
    · left; omega
    · left; omega
    · left; omega
    · right; left; omega
    · right; right; omega
    · right; right; omega
    · right; right; omega
    · exact absurd h hxgex
    · right; right; omega
    · right; right; omega
  intro heq
  have hsum := sum3_mod_eq_16S_of_orig heq
  clear heq hxgex hx
  dsimp only [isStageC_R, isStageRC_R] at hy hz
  rcases hx_rng with h1 | h2 | h3 <;> rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

/-- `gex_R + c^*_R + C_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_gex_rc_C_ne_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : x % (48 * S + 1) = 6 * S + 17) (hy : y % (48 * S + 1) = 40 * S + 1)
    (hz : isStageC_R S z) :
    (x + y + z) % (48 * S + 1) ≠ 16 * S := by
  intro heq
  have hsum := sum3_mod_eq_16S_of_orig heq
  dsimp only [isStageC_R, isStageRC_R] at hz
  rcases hz with hz | hz <;> omega

/-- `rb_R + B_R + C_R = 16 S (mod 48 S + 1)` forces `(gw_R, rc_R)`. -/
theorem stageR_rb_BC_eq_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : x % (48 * S + 1) = 32 * S + 1) (hy : isStageB_R S y) (hz : isStageC_R S z)
    (hsum : (x + y + z) % (48 * S + 1) = 16 * S) :
    y % (48 * S + 1) = 40 * S ∧ z % (48 * S + 1) = 40 * S + 1 := by
  have heq := sum3_mod_eq_16S_of_orig hsum
  dsimp only [isStageB_R, isStageRG_R] at hy
  dsimp only [isStageC_R, isStageRC_R] at hz
  rcases hz with hz | hz
  all_goals rcases hy with (h | h | h | h | h | h | h) | h | h | h <;> omega

private lemma stageR_small_rc_point_ne_bp {S s u v : ℕ} (hS : 100 ≤ S)
    (hs : s % (48 * S + 1) < S / 10) (hu : isStageRC_R S u)
    {p : ℤ × ℤ} (hp : p ∈ stageAPointParams)
    (hv : ((v % (48 * S + 1) : ℕ) : ℤ) = p.1 * (S : ℤ) + p.2) :
    (s + u + v) % (48 * S + 1) ≠ 16 * S := by
  intro heq
  rw [← mod_add3_mod_eq] at heq
  obtain ⟨m, hmL, hmeq⟩ := sum3_mod_eq_16S_int (Nat.mod_lt s (Nat.succ_pos _))
    (Nat.mod_lt u (Nat.succ_pos _)) (Nat.mod_lt v (Nat.succ_pos _)) heq
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp check_small_A_rc_point p hp) m hmL
  dsimp only at hchk
  have hs10 : 10 * (s % (48 * S + 1)) < S := by
    have := Nat.mul_div_le S 10
    omega
  have hs_bnd : (0 : ℤ) ≤ ((s % (48 * S + 1) : ℕ) : ℤ) ∧
      10 * ((s % (48 * S + 1) : ℕ) : ℤ) < (S : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast hs10⟩
  have hu_bnd : (0 : ℤ) ≤ ((u % (48 * S + 1) : ℕ) : ℤ) ∧
      ((u % (48 * S + 1) : ℕ) : ℤ) ≤ 5 * (S : ℤ) := by
    dsimp [isStageRC_R] at hu
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast hu⟩
  have hS_int : (100 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS
  set target : ℤ := 16 + 48 * m
  have hsum_eq : ((s % (48 * S + 1) : ℕ) : ℤ) + ((u % (48 * S + 1) : ℕ) : ℤ) +
      (p.1 * (S : ℤ) + p.2) = target * (S : ℤ) + m := by
    calc ((s % (48 * S + 1) : ℕ) : ℤ) + ((u % (48 * S + 1) : ℕ) : ℤ) +
          (p.1 * (S : ℤ) + p.2)
        = ((s % (48 * S + 1) : ℕ) : ℤ) + ((u % (48 * S + 1) : ℕ) : ℤ) +
            ((v % (48 * S + 1) : ℕ) : ℤ) := by rw [hv]
      _ = target * (S : ℤ) + m := by rw [hmeq]; dsimp [target]; ring
  rcases Bool.or_eq_true_iff.mp hchk with hlo | hhi
  · have hlt : target ≤ p.1 := by simpa using (Bool.and_eq_true_iff.mp hlo).1
    have hgap : m < p.2 + 100 * (p.1 - target) := by
      simpa using (Bool.and_eq_true_iff.mp hlo).2
    have hmul : 100 * (p.1 - target) ≤ (p.1 - target) * (S : ℤ) := by nlinarith
    nlinarith
  · have h1 := Bool.and_eq_true_iff.mp hhi
    have h2 := Bool.and_eq_true_iff.mp h1.1
    have hhi_lt : p.1 + 5 < target := by simpa using h2.1
    have hpos : 1 ≤ 10 * (target - (p.1 + 5)) := by simpa using h2.2
    have hbd : 0 < (10 * (target - (p.1 + 5)) - 1) * 100 + 10 * (m - p.2) := by
      simpa using h1.2
    have hmul : (10 * (target - (p.1 + 5)) - 1) * 100 ≤
        (10 * (target - (p.1 + 5)) - 1) * (S : ℤ) := by nlinarith
    nlinarith

/-- `Small_R + A_R^2 ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_small_add_A_sq_ne_bp {S : ℕ} (hS : 100 ≤ S) {s x y : ℕ}
    (hs : s % (48 * S + 1) < S / 10) (hx : isStageA_R S x) (hy : isStageA_R S y) :
    (s + x + y) % (48 * S + 1) ≠ 16 * S := by
  rcases isStageA_R_params hS hx with hxRC | ⟨p, hp, hpx⟩
  · rcases isStageA_R_params hS hy with hyRC | ⟨q, hq, hqy⟩
    · dsimp [isStageRC_R] at hxRC hyRC
      have hs10 : s % (48 * S + 1) < S := lt_of_lt_of_le hs (Nat.div_le_self _ _)
      intro heq
      rw [← mod_add3_mod_eq, Nat.mod_eq_of_lt (by omega)] at heq
      omega
    · exact stageR_small_rc_point_ne_bp hS hs hxRC hq hqy
  · rcases isStageA_R_params hS hy with hyRC | ⟨q, hq, hqy⟩
    · have hcomm : (s + x + y) % (48 * S + 1) = (s + y + x) % (48 * S + 1) := by ring_nf
      rw [hcomm]
      exact stageR_small_rc_point_ne_bp hS hs hyRC hp hpx
    · intro heq
      rw [← mod_add3_mod_eq] at heq
      obtain ⟨m, hmL, hmeq⟩ := sum3_mod_eq_16S_int (Nat.mod_lt s (Nat.succ_pos _))
        (Nat.mod_lt x (Nat.succ_pos _)) (Nat.mod_lt y (Nat.succ_pos _)) heq
      have hchk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
        check_small_A_two_points p hp) q hq) m hmL
      dsimp only at hchk
      set A : ℤ := 16 + 48 * m - (p.1 + q.1)
      set B : ℤ := m - (p.2 + q.2)
      have hs_eq : ((s % (48 * S + 1) : ℕ) : ℤ) = A * (S : ℤ) + B := by
        calc ((s % (48 * S + 1) : ℕ) : ℤ)
            = (16 * (S : ℤ) + m * (48 * (S : ℤ) + 1)) -
                ((p.1 * (S : ℤ) + p.2) + (q.1 * (S : ℤ) + q.2)) := by
                rw [← hpx, ← hqy, ← hmeq]; ring
          _ = A * (S : ℤ) + B := by dsimp [A, B]; ring
      have hs10 : 10 * (s % (48 * S + 1)) < S := by
        have := Nat.mul_div_le S 10
        omega
      have hs_nn : (0 : ℤ) ≤ ((s % (48 * S + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
      have hs_lt : 10 * ((s % (48 * S + 1) : ℕ) : ℤ) < (S : ℤ) := by exact_mod_cast hs10
      have hS_int : (100 : ℤ) ≤ (S : ℤ) := by exact_mod_cast hS
      by_cases hneg : A < 0
      · simp only [hneg, ↓reduceIte, decide_eq_true_eq] at hchk
        have : A * (S : ℤ) ≤ 100 * A := by nlinarith
        omega
      · by_cases hzero : A = 0
        · simp only [hzero, lt_irrefl, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq] at hchk
          rw [hzero, zero_mul, zero_add] at hs_eq
          omega
        · have hpos : 1 ≤ A := by omega
          have hAbe : (A == 0) = false := beq_false_of_ne hzero
          simp only [hneg, ↓reduceIte, hAbe, Bool.false_eq_true, decide_eq_true_eq] at hchk
          have hmul : 100 * (10 * A - 1) ≤ (10 * A - 1) * (S : ℤ) := by nlinarith
          nlinarith

/-- `2 * Small_R + A_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_two_small_add_A_ne_bp {S : ℕ} (hS : 100 ≤ S) {s₁ s₂ x : ℕ}
    (hs₁ : s₁ % (48 * S + 1) < S / 10) (hs₂ : s₂ % (48 * S + 1) < S / 10)
    (hx : isStageA_R S x) :
    (s₁ + s₂ + x) % (48 * S + 1) ≠ 16 * S := by
  have h1 : s₁ % (48 * S + 1) < S := lt_of_lt_of_le hs₁ (Nat.div_le_self _ _)
  have h2 : s₂ % (48 * S + 1) < S := lt_of_lt_of_le hs₂ (Nat.div_le_self _ _)
  intro heq
  have hsum := sum3_mod_eq_16S_of_orig heq
  dsimp only [isStageA_R, isStageB_R, isStageRG_R, isStageC_R, isStageRC_R] at hx
  rcases hx with ((h | h | h | h | h | h | h) | h | h | h) | h | h <;> omega

/-- `0 + B_R + C_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_zero_add_B_add_C_ne_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : x % (48 * S + 1) = 0) (hy : isStageB_R S y) (hz : isStageC_R S z) :
    (x + y + z) % (48 * S + 1) ≠ 16 * S := by
  intro heq
  have hsum := sum3_mod_eq_16S_of_orig heq
  dsimp only [isStageB_R, isStageRG_R] at hy
  dsimp only [isStageC_R, isStageRC_R] at hz
  rcases hz with hz | hz
  all_goals rcases hy with (h | h | h | h | h | h | h) | h | h | h <;> omega

/-- `0 + C_R + C_R ≠ 16 S (mod 48 S + 1)`. -/
theorem stageR_zero_add_two_C_ne_bp {S : ℕ} (hS : 100 ≤ S) {x y z : ℕ}
    (hx : x % (48 * S + 1) = 0) (hy : isStageC_R S y) (hz : isStageC_R S z) :
    (x + y + z) % (48 * S + 1) ≠ 16 * S := by
  intro heq
  have hsum := sum3_mod_eq_16S_of_orig heq
  dsimp only [isStageC_R, isStageRC_R] at hy hz
  rcases hy with hy | hy <;> rcases hz with hz | hz <;> omega

/-- `(32 S + 1) + (40 S + 1) - x ∉ RC_R` for any `x ∈ Small_R ∪ B_R`. -/
theorem stageR_rb_rc_sub_not_RC {S : ℕ} (hS : 100 ≤ S) {x : ℕ}
    (hx : x % (48 * S + 1) < S / 10 ∨ isStageB_R S x) {c : ℕ} (hc : isStageRC_R S c) :
    (x + c) % (48 * S + 1) ≠ ((32 * S + 1) + (40 * S + 1)) % (48 * S + 1) := by
  have hrhs : ((32 * S + 1) + (40 * S + 1)) % (48 * S + 1) = 24 * S + 1 := by
    rw [show 32 * S + 1 + (40 * S + 1) = (48 * S + 1) + (24 * S + 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  intro heq
  rw [hrhs, ← Nat.add_mod_mod, ← Nat.mod_add_mod] at heq
  dsimp [isStageRC_R] at hc
  have hx_lt : x % (48 * S + 1) < 48 * S + 1 := Nat.mod_lt _ (Nat.succ_pos _)
  have hdiv := Nat.div_add_mod (x % (48 * S + 1) + c % (48 * S + 1)) (48 * S + 1)
  rw [heq] at hdiv
  have hqlt : (x % (48 * S + 1) + c % (48 * S + 1)) / (48 * S + 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by omega)
  obtain ⟨q, hq⟩ : ∃ q, (x % (48 * S + 1) + c % (48 * S + 1)) / (48 * S + 1) = q := ⟨_, rfl⟩
  rw [hq] at hdiv hqlt
  have hsum : x % (48 * S + 1) + c % (48 * S + 1) = 24 * S + 1 ∨
      x % (48 * S + 1) + c % (48 * S + 1) = 72 * S + 2 := by
    rcases q with _ | q
    · simp at hdiv; left; omega
    · cases q
      · simp at hdiv; right; omega
      · omega
  dsimp only [isStageB_R, isStageRG_R] at hx
  rcases hx with hs | (h | h | h | h | h | h | h) | h | h | h
  · have hs1 : x % (48 * S + 1) < S := lt_of_lt_of_le hs (Nat.div_le_self _ _)
    omega
  all_goals omega

end StageModR

end Papers.arxiv_2609_08706

end
