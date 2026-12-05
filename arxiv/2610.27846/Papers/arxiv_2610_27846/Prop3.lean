module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter P. Pálfy, Alex D. Simonyi, "Finite
   groups with large sum of element orders compared to cyclic groups", arXiv:2610.27846,
   https://arxiv.org/abs/2610.27846. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_27846.IndexTwo

import PaperLib.GroupTheory.ElementOrderSum.SpecificGroups
import PaperLib.GroupTheory.PGroup.CyclicMaximal
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

/-!
# Proposition 3: Cyclic Subgroup of Index $2$ with $\psi'(G) \ge 1/3$ (`arXiv:2610.27846`)

Formalizes Proposition 3 (`\label{Prop3}`, `Largesum.tex:454-465`) and the passage from its
six Table 3 parameter regimes to `InTable1 G ∨ InTable2 G`.

## Main declarations

* `Papers.arxiv_2610_27846.dihedral_two_mul_odd_mulEquiv`: isomorphism
  $D_{4 m} \simeq^* C_2 \times D_{2 m}$ for odd $m \ge 1$
  (used for $D_{20} \simeq^* C_2 \times D_{10}$).
* `Papers.arxiv_2610_27846.prop3_index_two_classification`: Proposition 3, exact
  characterization of $\psi'(G) \ge 1/3$ when $G$ has a cyclic subgroup of index $2$ and
  `NoCyclicSylowInCenter G`.
* `Papers.arxiv_2610_27846.prop3_strict_of_le`: every group satisfying Proposition 3 satisfies the
  strict inequality $1/3 < \psi'(G)$.
* `Papers.arxiv_2610_27846.prop3_inTable1_or_inTable2`: every group in Proposition 3 lies in
  `InTable1 G ∨ InTable2 G`.

## Source correspondence

Citing `Largesum.tex` (`arXiv:2610.27846`):

* Lines 451--465: `prop3_index_two_classification`, `prop3_strict_of_le`,
  `prop3_inTable1_or_inTable2`.
* Line 195 (`D_{20}`): `dihedral_two_mul_odd_mulEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_27846

/-! ### Exact Odd Cyclic Ratios and Table 3 Arithmetic Equivalences -/

section Table3Arithmetic

private lemma cyclic_prime_one_rat {p : ℕ} (hp : p.Prime) :
    (Nat.cyclicElementOrderSum p : ℚ) = ((p : ℚ) ^ 3 + 1) / ((p : ℚ) + 1) := by
  simpa using hp.cast_cyclicElementOrderSum_pow 1

private lemma cyclic_odd_vals :
    (Nat.cyclicElementOrderSum 1 : ℚ) = 1 ∧
    (Nat.cyclicElementOrderSum 3 : ℚ) = 7 ∧
    (Nat.cyclicElementOrderSum 5 : ℚ) = 21 ∧
    (Nat.cyclicElementOrderSum 7 : ℚ) = 43 ∧
    (Nat.cyclicElementOrderSum 9 : ℚ) = 61 ∧
    (Nat.cyclicElementOrderSum 11 : ℚ) = 111 ∧
    (Nat.cyclicElementOrderSum 15 : ℚ) = 147 := by
  have h5 : (Nat.cyclicElementOrderSum 5 : ℚ) = 21 := by
    rw [cyclic_prime_one_rat (by decide : Nat.Prime 5)]; norm_num
  have h7 : (Nat.cyclicElementOrderSum 7 : ℚ) = 43 := by
    rw [cyclic_prime_one_rat (by decide : Nat.Prime 7)]; norm_num
  have h9 : (Nat.cyclicElementOrderSum 9 : ℚ) = 61 := by
    rw [show (9 : ℕ) = 3 ^ 2 from rfl, Nat.prime_three.cast_cyclicElementOrderSum_pow 2]
    norm_num
  have h11 : (Nat.cyclicElementOrderSum 11 : ℚ) = 111 := by
    rw [cyclic_prime_one_rat (by decide : Nat.Prime 11)]; norm_num
  have h15 : (Nat.cyclicElementOrderSum 15 : ℚ) = 147 := by
    rw [show (15 : ℕ) = 3 * 5 from rfl,
      (by decide : (3 : ℕ).Coprime 5).cyclicElementOrderSum_mul]
    push_cast
    rw [show (Nat.cyclicElementOrderSum 3 : ℚ) = 7 by norm_num, h5]
    norm_num
  refine ⟨by norm_num, by norm_num, h5, h7, h9, h11, h15⟩

private lemma ratio_m_pos_le_one {m : ℕ} (hm : 1 ≤ m) :
    0 < (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ∧
      (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ) ≤ 1 := by
  have hpos : 0 < Nat.cyclicElementOrderSum m := Nat.cyclicElementOrderSum_pos hm
  have hle : m ≤ Nat.cyclicElementOrderSum m := by
    rw [Nat.cyclicElementOrderSum_def]
    have : NeZero m := ⟨by omega⟩
    have h := Monoid.card_le_elementOrderSum (Multiplicative (ZMod m))
    rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (Nat.cast_pos.mpr hpos)]
  exact_mod_cast hle

private lemma two_pow_two_mul_add_one {a : ℕ} (ha : 1 ≤ a) :
    (2 : ℚ) ^ (2 * a + 1) = 4 * (2 : ℚ) ^ (2 * a - 1) := by
  rw [show 2 * a + 1 = (2 * a - 1) + 2 by omega, pow_add]; ring

private lemma two_pow_two_mul_sub_one_ge_thirtytwo {a : ℕ} (ha : 3 ≤ a) :
    (32 : ℚ) ≤ (2 : ℚ) ^ (2 * a - 1) := by
  exact_mod_cast (show 2 ^ 5 ≤ 2 ^ (2 * a - 1) from
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))

private lemma odd_ge_three_of_gt_one {m : ℕ} (hm : 1 < m) (hodd : Odd m) : 3 ≤ m := by
  obtain ⟨k, rfl⟩ := hodd; omega

private lemma cyclic_case_iff {a m : ℕ} (ha : 1 ≤ a) (hm : 1 < m) (hodd : Odd m) :
    let r : ℚ := (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)
    let lhs := ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      r * ((3 * (2 : ℚ) ^ (2 * a - 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1))
    (1 / 3 ≤ lhs ↔
      (a = 1 ∧ 3 ≤ m) ∨
        (a = 2 ∧ (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15)) ∨
        (3 ≤ a ∧ (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9))) ∧
      (1 / 3 ≤ lhs → 1 / 3 < lhs) := by
  intro r lhs
  have hm1 : 1 ≤ m := by omega
  have hm3 : 3 ≤ m := odd_ge_three_of_gt_one hm hodd
  have hrpos : 0 < r := (ratio_m_pos_le_one hm1).1
  set X : ℚ := (2 : ℚ) ^ (2 * a - 1)
  have hXpos : 0 < X := by positivity
  have hden : (0 : ℚ) < (2 : ℚ) ^ (2 * a + 1) + 1 := by positivity
  have hpow := two_pow_two_mul_add_one ha
  have hkey_le : 1 / 3 ≤ lhs ↔ X - 2 ≤ 9 * X * r := by
    dsimp only [lhs]
    rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hkey_lt : 1 / 3 < lhs ↔ X - 2 < 9 * X * r := by
    dsimp only [lhs]
    rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hvals := cyclic_odd_vals
  have hmem12 : (1 : ℚ) / 12 ≤ r ↔
      (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15) := by
    constructor
    · intro hge; by_contra hnot
      push Not at hnot
      have hlt := odd_div_cyclicElementOrderSum_lt_one_div_twelve hm1 hodd (by omega)
        hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.1 hnot.2.2.2.2.2
      linarith
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only [r] <;>
        [rw [hvals.2.1]; rw [hvals.2.2.1]; rw [hvals.2.2.2.1]; rw [hvals.2.2.2.2.1];
          rw [hvals.2.2.2.2.2.1]; rw [hvals.2.2.2.2.2.2]] <;> norm_num
  have hmem12_lt : (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15) → (1 : ℚ) / 12 < r := by
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> dsimp only [r] <;>
      [rw [hvals.2.1]; rw [hvals.2.2.1]; rw [hvals.2.2.2.1]; rw [hvals.2.2.2.2.1];
        rw [hvals.2.2.2.2.2.1]; rw [hvals.2.2.2.2.2.2]] <;> norm_num
  have hlt9 : (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9) → (1 : ℚ) / 9 < r := by
    rintro (rfl | rfl | rfl | rfl) <;> dsimp only [r] <;>
      [rw [hvals.2.1]; rw [hvals.2.2.1]; rw [hvals.2.2.2.1]; rw [hvals.2.2.2.2.1]] <;> norm_num
  rcases (by omega : a = 1 ∨ a = 2 ∨ 3 ≤ a) with rfl | rfl | ha3
  · have hX2 : X = 2 := by norm_num [X]
    refine ⟨⟨fun _ ↦ Or.inl ⟨rfl, hm3⟩, fun _ ↦ hkey_le.mpr (by rw [hX2]; nlinarith)⟩,
      fun _ ↦ hkey_lt.mpr (by rw [hX2]; nlinarith)⟩
  · have hX8 : X = 8 := by norm_num [X]
    have h6 : (6 : ℚ) ≤ 72 * r ↔ (1 : ℚ) / 12 ≤ r := by constructor <;> intro h <;> linarith
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX8, show (8 : ℚ) - 2 = 6 by norm_num, show 9 * (8 : ℚ) = 72 by norm_num, h6,
        hmem12]
      exact ⟨fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩),
        by rintro (⟨h1, _⟩ | ⟨_, h⟩ | ⟨h3, _⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX8, show (8 : ℚ) - 2 = 6 by norm_num, show 9 * (8 : ℚ) = 72 by norm_num, h6,
        hmem12] at h
      rw [hkey_lt, hX8]; linarith [hmem12_lt h]
  · have hX32 : 32 ≤ X := two_pow_two_mul_sub_one_ge_thirtytwo ha3
    have hge_iff : X - 2 ≤ 9 * X * r ↔ (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9) := by
      constructor
      · intro hge; by_contra hnot
        have hm11 : 11 ≤ m := by
          obtain ⟨k, rfl⟩ := hodd; push Not at hnot; omega
        have hr549 : r ≤ 5 / 49 := odd_div_cyclicElementOrderSum_le_five_div_fortynine hm11 hodd
        have hmul : 9 * X * r ≤ 9 * X * (5 / 49) := mul_le_mul_of_nonneg_left hr549 (by positivity)
        linarith
      · intro hmem; have := hlt9 hmem
        nlinarith [mul_lt_mul_of_pos_left (hlt9 hmem) hXpos]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hge_iff]
      exact ⟨fun h ↦ Or.inr (Or.inr ⟨ha3, h⟩),
        by rintro (⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, h⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hge_iff] at h
      rw [hkey_lt]; nlinarith [mul_lt_mul_of_pos_left (hlt9 h) hXpos]

private lemma abelian_or_modular_iff {a m : ℕ} (ha : 2 ≤ a) (hm : 1 ≤ m) (hodd : Odd m) :
    let r : ℚ := (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)
    let lhs := ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      r * (((2 : ℚ) ^ (2 * a - 1) + 4) / ((2 : ℚ) ^ (2 * a + 1) + 1))
    (1 / 3 ≤ lhs ↔ (a = 2 ∧ (m = 1 ∨ m = 3 ∨ m = 5)) ∨ (3 ≤ a ∧ (m = 1 ∨ m = 3))) ∧
      (1 / 3 ≤ lhs → 1 / 3 < lhs) := by
  intro r lhs
  have hm_odd_ge7 : ¬ (m = 1 ∨ m = 3 ∨ m = 5) → 7 ≤ m := fun h ↦ by
    obtain ⟨k, rfl⟩ := hodd; push Not at h; omega
  have hm_odd_ge5 : ¬ (m = 1 ∨ m = 3) → 5 ≤ m := fun h ↦ by
    obtain ⟨k, rfl⟩ := hodd; push Not at h; omega
  set X : ℚ := (2 : ℚ) ^ (2 * a - 1)
  have hXpos : 0 < X := by positivity
  have hpow := two_pow_two_mul_add_one (by omega : 1 ≤ a)
  have hkey_le : 1 / 3 ≤ lhs ↔ X - 2 ≤ 3 * (X + 4) * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hkey_lt : 1 / 3 < lhs ↔ X - 2 < 3 * (X + 4) * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hvals := cyclic_odd_vals
  have hlt6 : (m = 1 ∨ m = 3 ∨ m = 5) → (1 : ℚ) / 6 < r := by
    rintro (rfl | rfl | rfl) <;> dsimp only [r] <;>
      [rw [hvals.1]; rw [hvals.2.1]; rw [hvals.2.2.1]] <;> norm_num
  have hlt3 : (m = 1 ∨ m = 3) → (1 : ℚ) / 3 < r := by
    rintro (rfl | rfl) <;> dsimp only [r] <;> [rw [hvals.1]; rw [hvals.2.1]] <;> norm_num
  rcases (by omega : a = 2 ∨ 3 ≤ a) with rfl | ha3
  · have hX8 : X = 8 := by norm_num [X]
    have hmem : (6 : ℚ) ≤ 36 * r ↔ (m = 1 ∨ m = 3 ∨ m = 5) := by
      constructor
      · intro hge; by_contra hnot
        have hr7 := odd_div_cyclicElementOrderSum_le_seven_div_fortythree (hm_odd_ge7 hnot) hodd
        linarith
      · intro hmem; linarith [hlt6 hmem]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX8, show (8 : ℚ) - 2 = 6 by norm_num, show 3 * ((8 : ℚ) + 4) = 36 by norm_num,
        hmem]
      exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, by rintro (⟨_, h⟩ | ⟨h3, _⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX8, show (8 : ℚ) - 2 = 6 by norm_num, show 3 * ((8 : ℚ) + 4) = 36 by norm_num,
        hmem] at h
      rw [hkey_lt, hX8]; linarith [hlt6 h]
  · have hX32 : 32 ≤ X := two_pow_two_mul_sub_one_ge_thirtytwo ha3
    have hmem : X - 2 ≤ 3 * (X + 4) * r ↔ (m = 1 ∨ m = 3) := by
      constructor
      · intro hge; by_contra hnot
        have hr5 := odd_div_cyclicElementOrderSum_le_five_div_twentyone (hm_odd_ge5 hnot) hodd
        have hmul : 3 * (X + 4) * r ≤ 3 * (X + 4) * (5 / 21) :=
          mul_le_mul_of_nonneg_left hr5 (by positivity)
        linarith
      · intro hmem; nlinarith [mul_lt_mul_of_pos_left (hlt3 hmem) (by positivity : 0 < 3 * (X + 4))]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hmem]
      exact ⟨fun h ↦ Or.inr ⟨ha3, h⟩, by rintro (⟨h2, _⟩ | ⟨_, h⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hmem] at h
      rw [hkey_lt]; nlinarith [mul_lt_mul_of_pos_left (hlt3 h) (by positivity : 0 < 3 * (X + 4))]

private lemma quaternion_case_iff {a m : ℕ} (ha : 3 ≤ a) (hm : 1 ≤ m) (hodd : Odd m) :
    let r : ℚ := (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)
    let lhs := ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      r * ((3 * (2 : ℚ) ^ (a + 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1))
    (1 / 3 ≤ lhs ↔
      (a = 3 ∧ (m = 1 ∨ m = 3 ∨ m = 5)) ∨ (a = 4 ∧ m = 1) ∨ (a = 5 ∧ m = 1)) ∧
      (1 / 3 ≤ lhs → 1 / 3 < lhs) := by
  intro r lhs
  have hm_odd_ge7 : ¬ (m = 1 ∨ m = 3 ∨ m = 5) → 7 ≤ m := fun h ↦ by
    obtain ⟨k, rfl⟩ := hodd; push Not at h; omega
  have hm_odd_ge3 : m ≠ 1 → 3 ≤ m := fun h ↦ odd_ge_three_of_gt_one (by omega) hodd
  have hrle1 : r ≤ 1 := (ratio_m_pos_le_one hm).2
  set X : ℚ := (2 : ℚ) ^ (2 * a - 1)
  set Y : ℚ := (2 : ℚ) ^ (a + 1)
  have hpow := two_pow_two_mul_add_one (by omega : 1 ≤ a)
  have hkey_le : 1 / 3 ≤ lhs ↔ X - 2 ≤ 9 * Y * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl,
      show Y = (2 : ℚ) ^ (a + 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hkey_lt : 1 / 3 < lhs ↔ X - 2 < 9 * Y * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl,
      show Y = (2 : ℚ) ^ (a + 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hvals := cyclic_odd_vals
  rcases (by omega : a = 3 ∨ a = 4 ∨ a = 5 ∨ 6 ≤ a) with rfl | rfl | rfl | ha6
  · have hX : X = 32 := by norm_num [X]
    have hY : Y = 16 := by norm_num [Y]
    have hgt : (m = 1 ∨ m = 3 ∨ m = 5) → (5 : ℚ) / 24 < r := by
      rintro (rfl | rfl | rfl) <;> dsimp only [r] <;>
        [rw [hvals.1]; rw [hvals.2.1]; rw [hvals.2.2.1]] <;> norm_num
    have hmem : (30 : ℚ) ≤ 144 * r ↔ (m = 1 ∨ m = 3 ∨ m = 5) := by
      constructor
      · intro hge; by_contra hnot
        have hr7 := odd_div_cyclicElementOrderSum_le_seven_div_fortythree (hm_odd_ge7 hnot) hodd
        linarith
      · intro hmem; linarith [hgt hmem]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX, hY, show (32 : ℚ) - 2 = 30 by norm_num,
        show 9 * (16 : ℚ) = 144 by norm_num, hmem]
      exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩,
        by rintro (⟨_, h⟩ | ⟨h4, _⟩ | ⟨h5, _⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX, hY, show (32 : ℚ) - 2 = 30 by norm_num,
        show 9 * (16 : ℚ) = 144 by norm_num, hmem] at h
      rw [hkey_lt, hX, hY]; linarith [hgt h]
  · have hX : X = 128 := by norm_num [X]
    have hY : Y = 32 := by norm_num [Y]
    have hm1_iff : (126 : ℚ) ≤ 288 * r ↔ m = 1 := by
      constructor
      · intro hge; by_contra hne
        have hr3 := odd_div_cyclicElementOrderSum_le_three_div_seven (hm_odd_ge3 hne) hodd
        linarith
      · rintro rfl; dsimp only [r]; rw [hvals.1]; norm_num
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX, hY, show (128 : ℚ) - 2 = 126 by norm_num,
        show 9 * (32 : ℚ) = 288 by norm_num, hm1_iff]
      exact ⟨fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩),
        by rintro (⟨h3, _⟩ | ⟨_, h⟩ | ⟨h5, _⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX, hY, show (128 : ℚ) - 2 = 126 by norm_num,
        show 9 * (32 : ℚ) = 288 by norm_num, hm1_iff] at h
      subst h; rw [hkey_lt, hX, hY]; dsimp only [r]; rw [hvals.1]; norm_num
  · have hX : X = 512 := by norm_num [X]
    have hY : Y = 64 := by norm_num [Y]
    have hm1_iff : (510 : ℚ) ≤ 576 * r ↔ m = 1 := by
      constructor
      · intro hge; by_contra hne
        have hr3 := odd_div_cyclicElementOrderSum_le_three_div_seven (hm_odd_ge3 hne) hodd
        linarith
      · rintro rfl; dsimp only [r]; rw [hvals.1]; norm_num
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX, hY, show (512 : ℚ) - 2 = 510 by norm_num,
        show 9 * (64 : ℚ) = 576 by norm_num, hm1_iff]
      exact ⟨fun h ↦ Or.inr (Or.inr ⟨rfl, h⟩),
        by rintro (⟨h3, _⟩ | ⟨h4, _⟩ | ⟨_, h⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX, hY, show (512 : ℚ) - 2 = 510 by norm_num,
        show 9 * (64 : ℚ) = 576 by norm_num, hm1_iff] at h
      subst h; rw [hkey_lt, hX, hY]; dsimp only [r]; rw [hvals.1]; norm_num
  · have hX_eq : X = (2 : ℚ) ^ (a - 2) * Y := by
      dsimp only [X, Y]; rw [← pow_add]; congr 1; omega
    have h2ge : (16 : ℚ) ≤ (2 : ℚ) ^ (a - 2) := by
      exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (a - 2) from
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hYge : (128 : ℚ) ≤ Y := by
      dsimp only [Y]
      exact_mod_cast (show 2 ^ 7 ≤ 2 ^ (a + 1) from
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hYpos : 0 < Y := by positivity
    have hlt_lt : 9 * Y * r < X - 2 := by
      have h1 : 9 * Y * r ≤ 9 * Y := by nlinarith
      have h2 : 16 * Y ≤ X := by rw [hX_eq]; nlinarith
      linarith
    refine ⟨⟨fun h ↦ by linarith [hkey_le.mp h], ?_⟩, fun h ↦ by linarith [hkey_le.mp h]⟩
    rintro (⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩) <;> omega

private lemma semidihedral_case_iff {a m : ℕ} (ha : 4 ≤ a) (hm : 1 ≤ m) (hodd : Odd m) :
    let r : ℚ := (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)
    let lhs := ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      r * ((9 * (2 : ℚ) ^ (a - 1)) / ((2 : ℚ) ^ (2 * a + 1) + 1))
    (1 / 3 ≤ lhs ↔ a = 4 ∧ m = 1) ∧ (1 / 3 ≤ lhs → 1 / 3 < lhs) := by
  intro r lhs
  have hm_odd_ge3 : m ≠ 1 → 3 ≤ m := fun h ↦ odd_ge_three_of_gt_one (by omega) hodd
  have hrle1 : r ≤ 1 := (ratio_m_pos_le_one hm).2
  set X : ℚ := (2 : ℚ) ^ (2 * a - 1)
  set Y : ℚ := (2 : ℚ) ^ (a - 1)
  have hpow := two_pow_two_mul_add_one (by omega : 1 ≤ a)
  have hkey_le : 1 / 3 ≤ lhs ↔ X - 2 ≤ 27 * Y * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl,
      show Y = (2 : ℚ) ^ (a - 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hkey_lt : 1 / 3 < lhs ↔ X - 2 < 27 * Y * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl,
      show Y = (2 : ℚ) ^ (a - 1) from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hvals := cyclic_odd_vals
  rcases (by omega : a = 4 ∨ 5 ≤ a) with rfl | ha5
  · have hX : X = 128 := by norm_num [X]
    have hY : Y = 8 := by norm_num [Y]
    have hm1_iff : (126 : ℚ) ≤ 216 * r ↔ m = 1 := by
      constructor
      · intro hge; by_contra hne
        have hr3 := odd_div_cyclicElementOrderSum_le_three_div_seven (hm_odd_ge3 hne) hodd
        linarith
      · rintro rfl; dsimp only [r]; rw [hvals.1]; norm_num
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX, hY, show (128 : ℚ) - 2 = 126 by norm_num,
        show 27 * (8 : ℚ) = 216 by norm_num, hm1_iff]
      exact ⟨fun h ↦ ⟨rfl, h⟩, fun ⟨_, h⟩ ↦ h⟩
    · rw [hkey_le, hX, hY, show (128 : ℚ) - 2 = 126 by norm_num,
        show 27 * (8 : ℚ) = 216 by norm_num, hm1_iff] at h
      subst h; rw [hkey_lt, hX, hY]; dsimp only [r]; rw [hvals.1]; norm_num
  · have hX_eq : X = (2 : ℚ) ^ a * Y := by
      dsimp only [X, Y]; rw [← pow_add]; congr 1; omega
    have h2ge : (32 : ℚ) ≤ (2 : ℚ) ^ a := by
      exact_mod_cast (show 2 ^ 5 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha5)
    have hYge : (16 : ℚ) ≤ Y := by
      dsimp only [Y]
      exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (a - 1) from
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hYpos : 0 < Y := by positivity
    have hlt_lt : 27 * Y * r < X - 2 := by
      have h1 : 27 * Y * r ≤ 27 * Y := by nlinarith
      have h2 : 32 * Y ≤ X := by rw [hX_eq]; nlinarith
      linarith
    refine ⟨⟨fun h ↦ by linarith [hkey_le.mp h], fun ⟨h4, _⟩ ↦ by omega⟩,
      fun h ↦ by linarith [hkey_le.mp h]⟩

private lemma dihedral_case_iff {a m : ℕ} (ha : 3 ≤ a) (hm : 1 ≤ m) (hodd : Odd m) :
    let r : ℚ := (m : ℚ) / (Nat.cyclicElementOrderSum m : ℚ)
    let lhs := ((2 : ℚ) ^ (2 * a - 1) + 1) / ((2 : ℚ) ^ (2 * a + 1) + 1) +
      r * ((3 * (2 : ℚ) ^ a) / ((2 : ℚ) ^ (2 * a + 1) + 1))
    (1 / 3 ≤ lhs ↔ (a = 3 ∧ (m = 1 ∨ m = 3)) ∨ (a = 4 ∧ m = 1)) ∧
      (1 / 3 ≤ lhs → 1 / 3 < lhs) := by
  intro r lhs
  have hm_odd_ge5 : ¬ (m = 1 ∨ m = 3) → 5 ≤ m := fun h ↦ by
    obtain ⟨k, rfl⟩ := hodd; push Not at h; omega
  have hm_odd_ge3 : m ≠ 1 → 3 ≤ m := fun h ↦ odd_ge_three_of_gt_one (by omega) hodd
  have hrle1 : r ≤ 1 := (ratio_m_pos_le_one hm).2
  set X : ℚ := (2 : ℚ) ^ (2 * a - 1)
  set Y : ℚ := (2 : ℚ) ^ a
  have hpow := two_pow_two_mul_add_one (by omega : 1 ≤ a)
  have hkey_le : 1 / 3 ≤ lhs ↔ X - 2 ≤ 9 * Y * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl,
      show Y = (2 : ℚ) ^ a from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, le_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hkey_lt : 1 / 3 < lhs ↔ X - 2 < 9 * Y * r := by
    dsimp only [lhs]; rw [hpow, show X = (2 : ℚ) ^ (2 * a - 1) from rfl,
      show Y = (2 : ℚ) ^ a from rfl]
    have hd : (0 : ℚ) < 4 * X + 1 := by positivity
    rw [mul_div_assoc', ← add_div, lt_div_iff₀ hd]
    constructor <;> intro h <;> linarith
  have hvals := cyclic_odd_vals
  rcases (by omega : a = 3 ∨ a = 4 ∨ 5 ≤ a) with rfl | rfl | ha5
  · have hX : X = 32 := by norm_num [X]
    have hY : Y = 8 := by norm_num [Y]
    have hgt : (m = 1 ∨ m = 3) → (5 : ℚ) / 12 < r := by
      rintro (rfl | rfl) <;> dsimp only [r] <;> [rw [hvals.1]; rw [hvals.2.1]] <;> norm_num
    have hmem : (30 : ℚ) ≤ 72 * r ↔ (m = 1 ∨ m = 3) := by
      constructor
      · intro hge; by_contra hnot
        have hr5 := odd_div_cyclicElementOrderSum_le_five_div_twentyone (hm_odd_ge5 hnot) hodd
        linarith
      · intro hmem; linarith [hgt hmem]
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX, hY, show (32 : ℚ) - 2 = 30 by norm_num,
        show 9 * (8 : ℚ) = 72 by norm_num, hmem]
      exact ⟨fun h ↦ Or.inl ⟨rfl, h⟩, by rintro (⟨_, h⟩ | ⟨h4, _⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX, hY, show (32 : ℚ) - 2 = 30 by norm_num,
        show 9 * (8 : ℚ) = 72 by norm_num, hmem] at h
      rw [hkey_lt, hX, hY]; linarith [hgt h]
  · have hX : X = 128 := by norm_num [X]
    have hY : Y = 16 := by norm_num [Y]
    have hm1_iff : (126 : ℚ) ≤ 144 * r ↔ m = 1 := by
      constructor
      · intro hge; by_contra hne
        have hr3 := odd_div_cyclicElementOrderSum_le_three_div_seven (hm_odd_ge3 hne) hodd
        linarith
      · rintro rfl; dsimp only [r]; rw [hvals.1]; norm_num
    refine ⟨?_, fun h ↦ ?_⟩
    · rw [hkey_le, hX, hY, show (128 : ℚ) - 2 = 126 by norm_num,
        show 9 * (16 : ℚ) = 144 by norm_num, hm1_iff]
      exact ⟨fun h ↦ Or.inr ⟨rfl, h⟩, by rintro (⟨h3, _⟩ | ⟨_, h⟩) <;> first | exact h | omega⟩
    · rw [hkey_le, hX, hY, show (128 : ℚ) - 2 = 126 by norm_num,
        show 9 * (16 : ℚ) = 144 by norm_num, hm1_iff] at h
      subst h; rw [hkey_lt, hX, hY]; dsimp only [r]; rw [hvals.1]; norm_num
  · have hX_eq : X = (2 : ℚ) ^ (a - 1) * Y := by
      dsimp only [X, Y]; rw [← pow_add]; congr 1; omega
    have h2ge : (16 : ℚ) ≤ (2 : ℚ) ^ (a - 1) := by
      exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (a - 1) from
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega))
    have hYge : (32 : ℚ) ≤ Y := by
      dsimp only [Y]
      exact_mod_cast (show 2 ^ 5 ≤ 2 ^ a from Nat.pow_le_pow_right (by decide : 1 ≤ 2) ha5)
    have hYpos : 0 < Y := by positivity
    have hlt_lt : 9 * Y * r < X - 2 := by
      have h1 : 9 * Y * r ≤ 9 * Y := by nlinarith
      have h2 : 16 * Y ≤ X := by rw [hX_eq]; nlinarith
      linarith
    refine ⟨⟨fun h ↦ by linarith [hkey_le.mp h], by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩) <;> omega⟩,
      fun h ↦ by linarith [hkey_le.mp h]⟩

end Table3Arithmetic

/-! ### Dihedral Direct-Product Equivalence and Proposition 3 -/

section PropositionThree

/-- For every odd $m \ge 1$, $D_{4m} \simeq^* C_2 \times D_{2m}$ (used for $D_{20}$ in Table 2). -/
theorem dihedral_two_mul_odd_mulEquiv {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) :
    Nonempty (DihedralGroup (2 * m) ≃* Multiplicative (ZMod 2) × DihedralGroup m) := by
  have : NeZero m := ⟨by omega⟩
  let s : Multiplicative (ZMod 2) × DihedralGroup m := (1, DihedralGroup.sr 0)
  let t : Multiplicative (ZMod 2) × DihedralGroup m :=
    (Multiplicative.ofAdd 1, DihedralGroup.sr 1)
  have hs : s * s = 1 := Prod.ext (one_mul 1) (DihedralGroup.sr_mul_self 0)
  have ht : t * t = 1 :=
    Prod.ext (Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide))
      (DihedralGroup.sr_mul_self 1)
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Prod.snd h
    exact TauCeti.dihedralSr_ne_one (0 : ZMod m) this
  have ht1 : t ≠ 1 := fun h ↦ by
    have := congrArg Prod.fst h
    exact absurd (Multiplicative.ofAdd.injective this) (by decide)
  have hst : s * t = (Multiplicative.ofAdd (1 : ZMod 2), DihedralGroup.r (1 : ZMod m)) := by
    apply Prod.ext
    · exact one_mul _
    · change DihedralGroup.sr 0 * DihedralGroup.sr 1 = DihedralGroup.r 1
      rw [DihedralGroup.sr_mul_sr, sub_zero]
  have hord2 : orderOf (Multiplicative.ofAdd (1 : ZMod 2)) = 2 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact orderOf_eq_prime (Multiplicative.toAdd.injective (by decide))
      (fun h ↦ absurd (Multiplicative.ofAdd.injective h) (by decide))
  have hord : orderOf (s * t) = 2 * m := by
    rw [hst, Prod.orderOf_mk, hord2, DihedralGroup.orderOf_r_one]
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h))).lcm_eq_mul
  have hgen : Subgroup.closure ({s, t} : Set (Multiplicative (ZMod 2) × DihedralGroup m)) = ⊤ := by
    let K := Subgroup.closure ({s, t} : Set (Multiplicative (ZMod 2) × DihedralGroup m))
    have hsK : s ∈ K := Subgroup.subset_closure (by simp)
    have htK : t ∈ K := Subgroup.subset_closure (by simp)
    have hstK : s * t ∈ K := K.mul_mem hsK htK
    have h_z2 : (Multiplicative.ofAdd (1 : ZMod 2), (1 : DihedralGroup m)) ∈ K := by
      have hm_eq : (s * t) ^ m = (Multiplicative.ofAdd (1 : ZMod 2), (1 : DihedralGroup m)) := by
        rw [hst, Prod.pow_mk]
        refine Prod.ext (Multiplicative.toAdd.injective ?_) ?_
        · simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one]
          obtain ⟨k, rfl⟩ := hodd
          rw [Nat.cast_add, Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_mul,
            zero_add, Nat.cast_one]
        · dsimp only
          have hp := pow_orderOf_eq_one (DihedralGroup.r (1 : ZMod m))
          rwa [DihedralGroup.orderOf_r_one] at hp
      exact hm_eq ▸ K.pow_mem hstK m
    have hr1 : ((1 : Multiplicative (ZMod 2)), DihedralGroup.r (1 : ZMod m)) ∈ K := by
      have heq : (Multiplicative.ofAdd (1 : ZMod 2), (1 : DihedralGroup m)) * (s * t) =
          (1, DihedralGroup.r 1) := by
        rw [hst, Prod.mk_mul_mk, one_mul]
        exact Prod.ext
          (Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)) rfl
      exact heq ▸ K.mul_mem h_z2 hstK
    have hr_all : ∀ i : ZMod m, ((1 : Multiplicative (ZMod 2)), DihedralGroup.r i) ∈ K := fun i ↦ by
      have heq : ((1 : Multiplicative (ZMod 2)), DihedralGroup.r (1 : ZMod m)) ^ i.val =
          (1, DihedralGroup.r i) := by
        rw [Prod.pow_mk, one_pow, DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
      exact heq ▸ K.pow_mem hr1 i.val
    have hsr_all :
        ∀ i : ZMod m, ((1 : Multiplicative (ZMod 2)), DihedralGroup.sr i) ∈ K := fun i ↦ by
      have heq : s * (1, DihedralGroup.r i) = (1, DihedralGroup.sr i) := by
        dsimp only [s]; rw [Prod.mk_mul_mk, mul_one, DihedralGroup.sr_mul_r, zero_add]
      exact heq ▸ K.mul_mem hsK (hr_all i)
    refine eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ ?_
    have hyK : ((1 : Multiplicative (ZMod 2)), y) ∈ K := by
      rcases y with i | i; exacts [hr_all i, hsr_all i]
    have hx : x = 1 ∨ x = Multiplicative.ofAdd 1 := by
      have hx' : Multiplicative.toAdd x = 0 ∨ Multiplicative.toAdd x = 1 := by
        have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
        exact hz2 (Multiplicative.toAdd x)
      exact hx'.imp (fun h ↦ Multiplicative.toAdd.injective h)
        (fun h ↦ Multiplicative.toAdd.injective h)
    rcases hx with rfl | rfl
    · exact hyK
    · have heq : (Multiplicative.ofAdd (1 : ZMod 2), (1 : DihedralGroup m)) * (1, y) =
          (Multiplicative.ofAdd 1, y) := by simp
      exact heq ▸ K.mul_mem h_z2 hyK
  exact TauCeti.nonempty_dihedralGroup_mulEquiv hs ht hs1 ht1 hord hgen

/-- **Proposition 3** (`\label{Prop3}`, `Largesum.tex:454-465`): let $G$ be a finite group
containing a cyclic subgroup of index $2$, with `NoCyclicSylowInCenter G` and Sylow $2$-subgroup
$H$ of order $2^a$ ($m = |G|_{2'}$). Then $\psi'(G) \ge 1/3$ holds in exact equivalence with
the six Table 3 parameter families. -/
theorem prop3_index_two_classification {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) (hidx2 : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2)
    (H : Sylow 2 G) :
    let a := (Nat.card G).factorization 2
    let m := ordCompl[2] (Nat.card G)
    1 / 3 ≤ Group.normalizedElementOrderSum G ↔
      ((Nonempty (H ≃* Multiplicative (ZMod (2 ^ a))) ∧
          ((a = 1 ∧ 3 ≤ m) ∨
            (a = 2 ∧ (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9 ∨ m = 11 ∨ m = 15)) ∨
            (3 ≤ a ∧ (m = 3 ∨ m = 5 ∨ m = 7 ∨ m = 9)))) ∨
        (Nonempty (H ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 ^ (a - 1)))) ∧
          ((a = 2 ∧ (m = 1 ∨ m = 3 ∨ m = 5)) ∨ (3 ≤ a ∧ (m = 1 ∨ m = 3)))) ∨
        (Nonempty (H ≃* ModularMaximalCyclicGroup 2 (a - 3)) ∧
          (4 ≤ a ∧ (m = 1 ∨ m = 3))) ∨
        (Nonempty (H ≃* QuaternionGroup (2 ^ (a - 2))) ∧
          ((a = 3 ∧ (m = 1 ∨ m = 3 ∨ m = 5)) ∨ (a = 4 ∧ m = 1) ∨ (a = 5 ∧ m = 1))) ∨
        (Nonempty (H ≃* SemidihedralGroup (a - 4)) ∧ (a = 4 ∧ m = 1)) ∨
        (Nonempty (H ≃* DihedralGroup (2 ^ (a - 1))) ∧
          ((a = 3 ∧ (m = 1 ∨ m = 3)) ∨ (a = 4 ∧ m = 1)))) := by
  intro a m
  obtain ⟨C, _, hC⟩ := hidx2
  obtain ⟨ha, hodd, hm1, hcases⟩ := index_two_table3_cases hZ hC H
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic a
  rcases hcases with ⟨_, hmgt, heH, _, _, hψ⟩ | ⟨ha2, heH, _, _, hψ⟩ |
      ⟨ha4, heH, _, _, _, hψ⟩ | ⟨ha3, heH, _, _, hψ⟩ | ⟨ha4, heH, _, _, hψ⟩ |
      ⟨ha3, heH, _, _, hψ⟩
  · have hiff := (cyclic_case_iff ha hmgt hodd).1
    rw [← hψ] at hiff
    constructor
    · intro hle; exact Or.inl ⟨heH, hiff.mp hle⟩
    · rintro (⟨_, hp⟩ | ⟨⟨e2⟩, hp⟩ | ⟨⟨e3⟩, ha4, _⟩ | ⟨⟨e4⟩, hp⟩ | ⟨⟨e5⟩, ha4, _⟩ | ⟨⟨e6⟩, hp⟩)
      · exact hiff.mpr hp
      · obtain ⟨e1⟩ := heH
        have ha2 : 2 ≤ a := by rcases hp with ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega
        exact absurd ⟨e1.symm.trans e2⟩ (hnoniso.1 ha2)
      · obtain ⟨e1⟩ := heH; exact absurd ⟨e1.symm.trans e3⟩ (hnoniso.2.1 ha4)
      · obtain ⟨e1⟩ := heH
        have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;> omega
        exact absurd ⟨e1.symm.trans e4⟩ (hnoniso.2.2.1 ha3)
      · obtain ⟨e1⟩ := heH; exact absurd ⟨e1.symm.trans e5⟩ (hnoniso.2.2.2.1 (by omega))
      · obtain ⟨e1⟩ := heH
        have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega
        exact absurd ⟨e1.symm.trans e6⟩ (hnoniso.2.2.2.2.1 ha3)
  · have hiff := (abelian_or_modular_iff ha2 hm1 hodd).1
    rw [← hψ] at hiff
    constructor
    · intro hle; exact Or.inr (Or.inl ⟨heH, hiff.mp hle⟩)
    · rintro (⟨⟨e1⟩, _⟩ | ⟨_, hp⟩ | ⟨⟨e3⟩, ha4, _⟩ | ⟨⟨e4⟩, hp⟩ | ⟨⟨e5⟩, ha4, _⟩ | ⟨⟨e6⟩, hp⟩)
      · obtain ⟨e2⟩ := heH; exact absurd ⟨e1.symm.trans e2⟩ (hnoniso.1 ha2)
      · exact hiff.mpr hp
      · obtain ⟨e2⟩ := heH; exact absurd ⟨e2.symm.trans e3⟩ (hnoniso.2.2.2.2.2.1 ha4)
      · obtain ⟨e2⟩ := heH
        have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;> omega
        exact absurd ⟨e2.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.1 ha3)
      · obtain ⟨e2⟩ := heH; exact absurd ⟨e2.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.1 (by omega))
      · obtain ⟨e2⟩ := heH
        have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega
        exact absurd ⟨e2.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.1 ha3)
  · have hiff := (abelian_or_modular_iff (by omega : 2 ≤ a) hm1 hodd).1
    rw [← hψ] at hiff
    constructor
    · intro hle
      refine Or.inr (Or.inr (Or.inl ⟨heH, ha4, ?_⟩))
      rcases hiff.mp hle with ⟨h2, _⟩ | ⟨_, hm13⟩
      · omega
      · exact hm13
    · rintro (⟨⟨e1⟩, _⟩ | ⟨⟨e2⟩, _⟩ | ⟨_, _, hm13⟩ | ⟨⟨e4⟩, _⟩ | ⟨⟨e5⟩, _⟩ | ⟨⟨e6⟩, _⟩)
      · obtain ⟨e3⟩ := heH; exact absurd ⟨e1.symm.trans e3⟩ (hnoniso.2.1 ha4)
      · obtain ⟨e3⟩ := heH; exact absurd ⟨e2.symm.trans e3⟩ (hnoniso.2.2.2.2.2.1 ha4)
      · exact hiff.mpr (Or.inr ⟨by omega, hm13⟩)
      · obtain ⟨e3⟩ := heH; exact absurd ⟨e3.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.2.2.2.1 ha4)
      · obtain ⟨e3⟩ := heH
        exact absurd ⟨e3.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.1 ha4)
      · obtain ⟨e3⟩ := heH
        exact absurd ⟨e3.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.1 ha4)
  · have hiff := (quaternion_case_iff ha3 hm1 hodd).1
    rw [← hψ] at hiff
    constructor
    · intro hle; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨heH, hiff.mp hle⟩)))
    · rintro (⟨⟨e1⟩, _⟩ | ⟨⟨e2⟩, _⟩ | ⟨⟨e3⟩, ha4, _⟩ | ⟨_, hp⟩ | ⟨⟨e5⟩, ha4, _⟩ | ⟨⟨e6⟩, _⟩)
      · obtain ⟨e4⟩ := heH; exact absurd ⟨e1.symm.trans e4⟩ (hnoniso.2.2.1 ha3)
      · obtain ⟨e4⟩ := heH; exact absurd ⟨e2.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.1 ha3)
      · obtain ⟨e4⟩ := heH; exact absurd ⟨e3.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.2.2.2.1 ha4)
      · exact hiff.mpr hp
      · obtain ⟨e4⟩ := heH
        exact absurd ⟨e4.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))
      · obtain ⟨e4⟩ := heH
        exact absurd ⟨e4.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha3)
  · have hiff := (semidihedral_case_iff ha4 hm1 hodd).1
    rw [← hψ] at hiff
    constructor
    · intro hle; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨heH, hiff.mp hle⟩))))
    · rintro (⟨⟨e1⟩, _⟩ | ⟨⟨e2⟩, _⟩ | ⟨⟨e3⟩, _⟩ | ⟨⟨e4⟩, _⟩ | ⟨_, hp⟩ | ⟨⟨e6⟩, _⟩)
      · obtain ⟨e5⟩ := heH; exact absurd ⟨e1.symm.trans e5⟩ (hnoniso.2.2.2.1 ha4)
      · obtain ⟨e5⟩ := heH; exact absurd ⟨e2.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.1 ha4)
      · obtain ⟨e5⟩ := heH; exact absurd ⟨e3.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.1 ha4)
      · obtain ⟨e5⟩ := heH; exact absurd ⟨e4.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.1 ha4)
      · exact hiff.mpr hp
      · obtain ⟨e5⟩ := heH
        exact absurd ⟨e5.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ha4)
  · have hiff := (dihedral_case_iff ha3 hm1 hodd).1
    rw [← hψ] at hiff
    constructor
    · intro hle; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨heH, hiff.mp hle⟩))))
    · rintro (⟨⟨e1⟩, _⟩ | ⟨⟨e2⟩, _⟩ | ⟨⟨e3⟩, ha4, _⟩ | ⟨⟨e4⟩, _⟩ | ⟨⟨e5⟩, ha4, _⟩ | ⟨_, hp⟩)
      · obtain ⟨e6⟩ := heH; exact absurd ⟨e1.symm.trans e6⟩ (hnoniso.2.2.2.2.1 ha3)
      · obtain ⟨e6⟩ := heH; exact absurd ⟨e2.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.1 ha3)
      · obtain ⟨e6⟩ := heH
        exact absurd ⟨e3.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.1 ha4)
      · obtain ⟨e6⟩ := heH
        exact absurd ⟨e4.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha3)
      · obtain ⟨e6⟩ := heH
        exact absurd ⟨e5.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega))
      · exact hiff.mpr hp

/-- Every finite group satisfying the hypotheses of Proposition 3 actually satisfies the strict
inequality $1/3 < \psi'(G)$. -/
theorem prop3_strict_of_le {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) (hidx2 : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2)
    (hle : 1 / 3 ≤ Group.normalizedElementOrderSum G) :
    1 / 3 < Group.normalizedElementOrderSum G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨C, _, hC⟩ := hidx2
  obtain ⟨ha, hodd, hm1, hcases⟩ := index_two_table3_cases hZ hC (default : Sylow 2 G)
  rcases hcases with ⟨_, hmgt, _, _, _, hψ⟩ | ⟨ha2, _, _, _, hψ⟩ |
      ⟨ha4, _, _, _, _, hψ⟩ | ⟨ha3, _, _, _, hψ⟩ | ⟨ha4, _, _, _, hψ⟩ |
      ⟨ha3, _, _, _, hψ⟩
  · rw [hψ]; exact (cyclic_case_iff ha hmgt hodd).2 (hψ ▸ hle)
  · rw [hψ]; exact (abelian_or_modular_iff ha2 hm1 hodd).2 (hψ ▸ hle)
  · rw [hψ]; exact (abelian_or_modular_iff (by omega) hm1 hodd).2 (hψ ▸ hle)
  · rw [hψ]; exact (quaternion_case_iff ha3 hm1 hodd).2 (hψ ▸ hle)
  · rw [hψ]; exact (semidihedral_case_iff ha4 hm1 hodd).2 (hψ ▸ hle)
  · rw [hψ]; exact (dihedral_case_iff ha3 hm1 hodd).2 (hψ ▸ hle)

private lemma zmod_one_prod_mulEquiv {H : Type*} [Group H] :
    Nonempty (Multiplicative (ZMod 1) × H ≃* H) :=
  ⟨⟨⟨Prod.snd, fun x ↦ (1, x), fun p ↦ Prod.ext (Subsingleton.elim 1 p.1) rfl,
      fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩⟩

private lemma split_congr {m₁ m₂ d₁ d₂ : ℕ} (hm : m₁ = m₂) (hd : d₁ = d₂) h₁ h₂ :
    Nonempty (SplitMetacyclicGroup m₁ d₁ (invUnit m₁) h₁ ≃*
      SplitMetacyclicGroup m₂ d₂ (invUnit m₂) h₂) := by
  subst hm hd; exact ⟨MulEquiv.refl _⟩

private lemma table1_row1_of_b1 {G : Type*} [Group G] {a : ℕ} (ha : 1 ≤ a)
    (he : Nonempty (G ≃* SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3)
      (invUnit_pow_two_pow 3 ha))) : InTable1 G := by
  obtain ⟨e⟩ := he
  obtain ⟨e1⟩ := zmod_one_prod_mulEquiv
    (H := SplitMetacyclicGroup 3 (2 ^ a) (invUnit 3) (invUnit_pow_two_pow 3 ha))
  rw [inTable1_iff]
  exact Or.inl ⟨a, 1, ha, le_rfl, ⟨e.trans e1.symm⟩⟩

/-- Every finite group with `NoCyclicSylowInCenter G`, a cyclic subgroup of index $2$, and
$\psi'(G) \ge 1/3$ belongs to Table 1 or Table 2 (`Largesum.tex:454-465`, `585-586`). -/
theorem prop3_inTable1_or_inTable2 {G : Type*} [Group G] [Finite G]
    (hZ : NoCyclicSylowInCenter G) (hidx2 : ∃ C : Subgroup G, IsCyclic C ∧ C.index = 2)
    (hle : 1 / 3 ≤ Group.normalizedElementOrderSum G) : InTable1 G ∨ InTable2 G := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let H : Sylow 2 G := default
  let a := (Nat.card G).factorization 2
  let m := ordCompl[2] (Nat.card G)
  have hp3 := (prop3_index_two_classification hZ hidx2 H).mp hle
  obtain ⟨C, _, hC⟩ := hidx2
  obtain ⟨ha, hodd, _, hcases⟩ := index_two_table3_cases hZ hC H
  have hnoniso := index_two_sylow_types_pairwise_nonisomorphic a
  rcases hcases with ⟨_, hmgt, ⟨e1⟩, hiso, hdih, _⟩ | ⟨ha2, ⟨e2⟩, ⟨eG⟩, hm1, _⟩ |
      ⟨ha4, ⟨e3⟩, _, hm1, h3, _⟩ | ⟨ha3, ⟨e4⟩, ⟨eG⟩, hm1, _⟩ | ⟨ha4, ⟨e5⟩, _, hm1, _⟩ |
      ⟨ha3, ⟨e6⟩, ⟨eG⟩, hm1, _⟩
  · rcases hp3 with ⟨_, hpar⟩ | ⟨⟨e'⟩, hp⟩ | ⟨⟨e'⟩, ha4, _⟩ | ⟨⟨e'⟩, hp⟩ |
        ⟨⟨e'⟩, ha4, _⟩ | ⟨⟨e'⟩, hp⟩
    · rcases hpar with ⟨ha1, hm3⟩ | ⟨ha2, hm⟩ | ⟨ha3, hm⟩
      · by_cases hm3' : m = 3
        · obtain ⟨eG⟩ := hiso ha; obtain ⟨eS⟩ := split_congr hm3' rfl _ _
          exact Or.inl (table1_row1_of_b1 ha ⟨eG.trans eS⟩)
        · by_cases hm5 : m = 5
          · obtain ⟨eG⟩ := hiso ha; obtain ⟨eS⟩ := split_congr hm5 rfl _ _
            exact Or.inl (inTable1_iff _ |>.mpr
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩)))))
          · by_cases hm7 : m = 7
            · obtain ⟨eG⟩ := hiso ha; obtain ⟨eS⟩ := split_congr hm7 rfl _ _
              exact Or.inl (inTable1_iff _ |>.mpr
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩)))))))
            · by_cases hm9 : m = 9
              · obtain ⟨eG⟩ := hiso ha; obtain ⟨eS⟩ := split_congr hm9 rfl _ _
                exact Or.inl (inTable1_iff _ |>.mpr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨a, ha, ⟨eG.trans eS⟩⟩))))))))
              · have hm11 : 11 ≤ m := by obtain ⟨k, hk⟩ := hodd; omega
                exact Or.inl (inTable1_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, hm11, hodd, hdih ha1⟩))))))))))))
      · obtain ⟨eG⟩ := hiso ha
        rcases hm with hm3 | hm5 | hm7 | hm9 | hm11 | hm15
        · obtain ⟨eS⟩ := split_congr hm3 rfl _ _
          exact Or.inl (table1_row1_of_b1 ha ⟨eG.trans eS⟩)
        · obtain ⟨eS⟩ := split_congr hm5 rfl _ _
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩)))))
        · obtain ⟨eS⟩ := split_congr hm7 rfl _ _
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩)))))))
        · obtain ⟨eS⟩ := split_congr hm9 rfl _ _
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩))))))))
        · obtain ⟨eS⟩ := split_congr hm11 (show 2 ^ a = 4 by dsimp only [a]; rw [ha2]; norm_num) _ _
          exact Or.inr (inTable2_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨eG.trans eS⟩)))))))))))
        · obtain ⟨eS⟩ := split_congr hm15 (show 2 ^ a = 4 by dsimp only [a]; rw [ha2]; norm_num) _ _
          exact Or.inr (inTable2_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
              ⟨eG.trans eS⟩)))))))))
      · obtain ⟨eG⟩ := hiso ha
        rcases hm with hm3 | hm5 | hm7 | hm9
        · obtain ⟨eS⟩ := split_congr hm3 rfl _ _
          exact Or.inl (table1_row1_of_b1 ha ⟨eG.trans eS⟩)
        · obtain ⟨eS⟩ := split_congr hm5 rfl _ _
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩)))))
        · obtain ⟨eS⟩ := split_congr hm7 rfl _ _
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩)))))))
        · obtain ⟨eS⟩ := split_congr hm9 rfl _ _
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, ⟨eG.trans eS⟩⟩))))))))
    · exfalso
      have ha2 : 2 ≤ a := by rcases hp with ⟨h2, _⟩ | ⟨h3, _⟩ <;> omega
      exact hnoniso.1 ha2 ⟨e1.symm.trans e'⟩
    · exact absurd ⟨e1.symm.trans e'⟩ (hnoniso.2.1 ha4)
    · exfalso
      have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;> omega
      exact hnoniso.2.2.1 ha3 ⟨e1.symm.trans e'⟩
    · exact absurd ⟨e1.symm.trans e'⟩ (hnoniso.2.2.2.1 (by omega))
    · exfalso
      have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega
      exact hnoniso.2.2.2.2.1 ha3 ⟨e1.symm.trans e'⟩
  · rcases hp3 with ⟨⟨e'⟩, _⟩ | ⟨_, hpar⟩ | ⟨⟨e'⟩, ha4, _⟩ | ⟨⟨e'⟩, hp⟩ |
        ⟨⟨e'⟩, ha4, _⟩ | ⟨⟨e'⟩, hp⟩
    · exact absurd ⟨e'.symm.trans e2⟩ (hnoniso.1 ha2)
    · rcases hpar with ⟨ha2', hm⟩ | ⟨ha3, hm⟩
      · rcases hm with hm1' | hm3' | hm5'
        · exact Or.inl (inTable1_iff _ |>.mpr (Or.inr (Or.inl ⟨a, ha2, hm1 hm1'⟩)))
        · rw [hm3'] at eG
          exact Or.inl (inTable1_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨a, ha2, ⟨eG⟩⟩)))))))))
        · rw [hm5', ha2'] at eG
          obtain ⟨eD⟩ := dihedral_two_mul_odd_mulEquiv (m := 5) (by decide) (by decide)
          exact Or.inr (inTable2_iff _ |>.mpr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eG.trans eD.symm⟩)))))))
      · rcases hm with hm1' | hm3'
        · exact Or.inl (inTable1_iff _ |>.mpr (Or.inr (Or.inl ⟨a, ha2, hm1 hm1'⟩)))
        · rw [hm3'] at eG
          exact Or.inl (inTable1_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨a, ha2, ⟨eG⟩⟩)))))))))
    · exact absurd ⟨e2.symm.trans e'⟩ (hnoniso.2.2.2.2.2.1 ha4)
    · exfalso
      have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ | ⟨h5, _⟩ <;> omega
      exact hnoniso.2.2.2.2.2.2.1 ha3 ⟨e2.symm.trans e'⟩
    · exact absurd ⟨e2.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.1 (by omega))
    · exfalso
      have ha3 : 3 ≤ a := by rcases hp with ⟨h3, _⟩ | ⟨h4, _⟩ <;> omega
      exact hnoniso.2.2.2.2.2.2.2.2.1 ha3 ⟨e2.symm.trans e'⟩
  · rcases hp3 with ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨_, _, hm13⟩ | ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩
    · exact absurd ⟨e'.symm.trans e3⟩ (hnoniso.2.1 ha4)
    · exact absurd ⟨e'.symm.trans e3⟩ (hnoniso.2.2.2.2.2.1 ha4)
    · rcases hm13 with hm1' | hm3'
      · exact Or.inl (inTable1_iff _ |>.mpr (Or.inr (Or.inr (Or.inl ⟨a, ha4, hm1 hm1'⟩))))
      · exact Or.inl (inTable1_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨a, ha4, h3 hm3'⟩))))))))))
    · exact absurd ⟨e3.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.2.2.1 ha4)
    · exact absurd ⟨e3.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.1 ha4)
    · exact absurd ⟨e3.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.1 ha4)
  · rcases hp3 with ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, ha4, _⟩ | ⟨_, hpar⟩ |
        ⟨⟨e'⟩, ha4, _⟩ | ⟨⟨e'⟩, _⟩
    · exact absurd ⟨e'.symm.trans e4⟩ (hnoniso.2.2.1 ha3)
    · exact absurd ⟨e'.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.1 ha3)
    · exact absurd ⟨e'.symm.trans e4⟩ (hnoniso.2.2.2.2.2.2.2.2.2.1 ha4)
    · rcases hpar with ⟨ha3', hm⟩ | ⟨ha4', hm1'⟩ | ⟨ha5', hm1'⟩
      · rcases hm with hm1' | hm3' | hm5'
        · obtain ⟨eQ⟩ := hm1 hm1'
          rw [ha3'] at eQ
          exact Or.inr (inTable2_iff _ |>.mpr (Or.inl ⟨eQ⟩))
        · rw [hm3', ha3'] at eG
          exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eG⟩)))))
        · rw [hm5', ha3'] at eG
          exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eG⟩))))))))))))
      · obtain ⟨eQ⟩ := hm1 hm1'
        rw [ha4'] at eQ
        exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inl ⟨eQ⟩))))
      · obtain ⟨eQ⟩ := hm1 hm1'
        rw [ha5'] at eQ
        exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eQ⟩)))))))))))))
    · exact absurd ⟨e4.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega))
    · exact absurd ⟨e4.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha3)
  · rcases hp3 with ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨_, ha4', hm1'⟩ | ⟨⟨e'⟩, _⟩
    · exact absurd ⟨e'.symm.trans e5⟩ (hnoniso.2.2.2.1 ha4)
    · exact absurd ⟨e'.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.1 ha4)
    · exact absurd ⟨e'.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.1 ha4)
    · exact absurd ⟨e'.symm.trans e5⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.1 ha4)
    · obtain ⟨eS⟩ := hm1 hm1'
      rw [ha4'] at eS
      exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨eS⟩))))))
    · exact absurd ⟨e5.symm.trans e'⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.2 ha4)
  · rcases hp3 with ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, _⟩ | ⟨⟨e'⟩, ha4, _⟩ | ⟨⟨e'⟩, _⟩ |
        ⟨⟨e'⟩, ha4, _⟩ | ⟨_, hpar⟩
    · exact absurd ⟨e'.symm.trans e6⟩ (hnoniso.2.2.2.2.1 ha3)
    · exact absurd ⟨e'.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.1 ha3)
    · exact absurd ⟨e'.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.1 ha4)
    · exact absurd ⟨e'.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ha3)
    · exact absurd ⟨e'.symm.trans e6⟩ (hnoniso.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega))
    · rcases hpar with ⟨ha3', hm1' | hm3'⟩ | ⟨ha4', hm1'⟩
      · obtain ⟨eD⟩ := hm1 hm1'
        rw [ha3'] at eD
        exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inl ⟨eD⟩)))
      · rw [hm3', ha3'] at eG
        exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨eG⟩)))))))))))))
      · obtain ⟨eD⟩ := hm1 hm1'
        rw [ha4'] at eD
        exact Or.inr (inTable2_iff _ |>.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inl ⟨eD⟩))))))))))

end PropositionThree

end Papers.arxiv_2610_27846
