module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Podvigin, V. V. Ryzhikov, "The full
   diapason of convergence rates of Birkhoff averages for ergodic flows", arXiv:2601.21404,
   https://arxiv.org/abs/2601.21404. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dyadic Odometer on `[0, 1)`

This module formalizes the dyadic rationals, dyadic intervals, bit-reversal permutation on
`0 ≤ j < 2^n`, and the dyadic (2-)odometer `S : [0, 1) → [0, 1)` from Section 2 of Podvigin
and Ryzhikov (`arXiv:2601.21404`), including measurability, preservation of Lebesgue measure, and
the cyclic permutation of level-`n` dyadic intervals under `S^[j]`.

## Main declarations

- `Papers.arxiv_2601_21404.dyadicRationals`, `Papers.arxiv_2601_21404.odometerFullDomain`:
  dyadic rationals and their full-measure complement in `[0, 1)`.
- `Papers.arxiv_2601_21404.dyadicBlock`, `Papers.arxiv_2601_21404.bitRevNat`: level-`n` dyadic
  subintervals and `n`-bit binary reversal.
- `Papers.arxiv_2601_21404.dyadicOdometer`, `Papers.arxiv_2601_21404.dyadicOdometerInv`,
  `Papers.arxiv_2601_21404.dyadicOdometerPerm`: the binary addition machine on `[0, 1)`, its
  inverse, and the induced permutation of `ℝ`.
- `Papers.arxiv_2601_21404.dyadicOdometer_measurePreserving`,
  `Papers.arxiv_2601_21404.dyadicOdometer_iterate_dyadicInterval`,
  `Papers.arxiv_2601_21404.dyadicOdometer_iterate_two_pow_dyadicInterval`: preservation of
  Lebesgue measure and self-similar cyclic action on dyadic intervals.
-/

public section

namespace Papers.arxiv_2601_21404

open MeasureTheory Set

/-! ### Dyadic Rationals, Dyadic Intervals, and Bit-Reversal -/

/-- The countable set of dyadic rationals `k · 2^{-m}` in `ℝ`. -/
@[expose] noncomputable def dyadicRationals : Set ℝ :=
  {x : ℝ | ∃ (m : ℕ) (k : ℤ), x = (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ))}

/-- The full-measure subset `[0, 1) \ dyadicRationals` of `[0, 1)` on which binary expansions are
unique and the dyadic odometer acts as an exact binary addition machine. -/
@[expose] noncomputable def odometerFullDomain : Set ℝ := Set.Ico 0 1 \ dyadicRationals

theorem dyadicRationals_def :
    dyadicRationals = {x : ℝ | ∃ (m : ℕ) (k : ℤ), x = (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ))} := rfl

theorem odometerFullDomain_def : odometerFullDomain = Set.Ico 0 1 \ dyadicRationals := rfl

theorem countable_dyadicRationals : dyadicRationals.Countable := by
  have : dyadicRationals = Set.range fun p : ℕ × ℤ ↦ (p.2 : ℝ) * (2 : ℝ) ^ (-(p.1 : ℤ)) := by
    ext x; simp [dyadicRationals, eq_comm]
  exact this ▸ Set.countable_range _

theorem volume_dyadicRationals : volume dyadicRationals = 0 :=
  countable_dyadicRationals.measure_zero volume

theorem measurableSet_dyadicRationals : MeasurableSet dyadicRationals :=
  countable_dyadicRationals.measurableSet

theorem measurableSet_odometerFullDomain : MeasurableSet odometerFullDomain :=
  measurableSet_Ico.diff measurableSet_dyadicRationals

theorem volume_Ico_diff_odometerFullDomain : volume (Set.Ico 0 1 \ odometerFullDomain) = 0 :=
  measure_mono_null (fun _ hx ↦ by
    simp only [odometerFullDomain, Set.mem_sdiff, not_and, not_not] at hx
    exact hx.2 hx.1) volume_dyadicRationals

theorem volume_sdiff_inter_odometerFullDomain {S : Set ℝ} (hS : S ⊆ Set.Ico 0 1) :
    volume (S \ (odometerFullDomain ∩ S)) = 0 :=
  measure_mono_null (fun _ hx ↦ by by_contra h; exact hx.2 ⟨⟨hS hx.1, h⟩, hx.1⟩)
    volume_dyadicRationals

private lemma two_pow_nat_mul_neg_zpow (n : ℕ) :
    ((2 ^ n : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp

private lemma zpow_two_sub_eq (a b : ℕ) (hab : a ≤ b) :
    (2 : ℝ) ^ (-(a : ℤ)) = ((2 ^ (b - a) : ℕ) : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega

private lemma zpow_neg_le_zpow_neg {a b : ℕ} (hab : a ≤ b) :
    (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a : ℤ)) :=
  zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)

private lemma exists_two_pow_neg_lt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ε⁻¹ (by norm_num : (1 : ℝ) < 2)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0; simp at hk; linarith [(inv_lt_one₀ hε).mp hk]
  exact ⟨k, hk_pos, by rw [zpow_neg, zpow_natCast]; exact (inv_lt_comm₀
    (pow_pos (by norm_num) k) hε).mpr hk⟩

theorem int_mul_two_pow_mem_dyadicRationals (m : ℕ) (k : ℤ) :
    (k : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicRationals := ⟨m, k, rfl⟩

theorem dyadicRationals_add_int_mul_two_pow_iff (x : ℝ) (m : ℕ) (c : ℤ) :
    x + (c : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicRationals ↔ x ∈ dyadicRationals := by
  suffices h : ∀ (y : ℝ) (d : ℤ),
      y ∈ dyadicRationals → y + (d : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) ∈ dyadicRationals from
    ⟨fun hx ↦ by simpa [add_assoc] using h (x + (c : ℝ) * (2 : ℝ) ^ (-(m : ℤ))) (-c) hx, h x c⟩
  rintro y d ⟨m', k, rfl⟩
  refine ⟨max m m', k * (2 ^ (max m m' - m') : ℕ) + d * (2 ^ (max m m' - m) : ℕ), ?_⟩
  rw [zpow_two_sub_eq m' _ (le_max_right m m'), zpow_two_sub_eq m _ (le_max_left m m')]
  push_cast; ring

/-- The `r`-th level-`n` dyadic half-open interval `[r · 2^{-n}, (r + 1) · 2^{-n})`. -/
@[expose] noncomputable def dyadicBlock (n r : ℕ) : Set ℝ :=
  Set.Ico ((r : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)))

theorem dyadicBlock_def (n r : ℕ) :
    dyadicBlock n r =
      Set.Ico ((r : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ))) := rfl

@[simp] theorem dyadicBlock_zero (n : ℕ) :
    dyadicBlock n 0 = Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))) := by simp [dyadicBlock]

theorem dyadicBlock_two_pow_sub_one (n : ℕ) :
    dyadicBlock n (2 ^ n - 1) = Set.Ico (1 - (2 : ℝ) ^ (-(n : ℤ))) 1 := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  simp only [dyadicBlock, Nat.sub_add_cancel h1]
  rw [Nat.cast_sub h1, sub_mul, two_pow_nat_mul_neg_zpow]; simp

theorem mem_dyadicBlock_iff_floor {n r : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    x ∈ dyadicBlock n r ↔ ⌊(2 : ℝ) ^ n * x⌋₊ = r := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have hinv : ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ) ^ (-(n : ℤ)) := by rw [zpow_neg, zpow_natCast]
  rw [dyadicBlock, Set.mem_Ico, Nat.floor_eq_iff (mul_nonneg hpos.le hx), ← hinv,
    ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_iff₀ hpos, lt_div_iff₀ hpos]
  simp only [mul_comm x]; norm_cast

theorem pairwiseDisjoint_dyadicBlock (n : ℕ) :
    (Finset.range (2 ^ n) : Set ℕ).PairwiseDisjoint (dyadicBlock n) := fun a _ b _ hab ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxa hxb
  have hz : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · have : ((a + 1 : ℕ) : ℝ) ≤ b := by exact_mod_cast h
    nlinarith [hxa.2, hxb.1]
  · have : ((b + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast h
    nlinarith [hxb.2, hxa.1]

theorem iUnion_dyadicBlock (n : ℕ) :
    ⋃ r ∈ Finset.range (2 ^ n), dyadicBlock n r = Set.Ico 0 1 := by
  ext x; simp only [Set.mem_iUnion, Finset.mem_range, exists_prop]; constructor
  · rintro ⟨r, hr, hlo, hhi⟩
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hr
    have hz1 := two_pow_nat_mul_neg_zpow n
    exact ⟨le_trans (mul_nonneg (Nat.cast_nonneg r) hz_pos.le) hlo,
      lt_of_lt_of_le hhi (by nlinarith)⟩
  · intro hx; have hpos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    refine ⟨⌊(2 : ℝ) ^ n * x⌋₊, (Nat.floor_lt (mul_nonneg hpos.le hx.1)).mpr ?_,
      (mem_dyadicBlock_iff_floor hx.1).mpr rfl⟩
    exact_mod_cast (by nlinarith [hx.2] : (2 : ℝ) ^ n * x < (2 : ℝ) ^ n)

/-- Bit-reversal of `j` in `n` binary digits (`0 ≤ j < 2^n`). -/
@[expose] def bitRevNat : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, j => (j % 2) * 2 ^ n + bitRevNat n (j / 2)

@[simp] theorem bitRevNat_zero_left (j : ℕ) : bitRevNat 0 j = 0 := rfl

theorem bitRevNat_succ (n j : ℕ) :
    bitRevNat (n + 1) j = (j % 2) * 2 ^ n + bitRevNat n (j / 2) := rfl

@[simp] theorem bitRevNat_zero (n : ℕ) : bitRevNat n 0 = 0 := by
  induction n with | zero => rfl | succ n ih => simp [bitRevNat_succ, ih]

theorem bitRevNat_lt {n j : ℕ} (hj : j < 2 ^ n) : bitRevNat n j < 2 ^ n := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [bitRevNat_succ, pow_succ']; rw [pow_succ'] at hj
    have hmod : j % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt j (by omega))
    have hih := ih (by omega : j / 2 < 2 ^ n); nlinarith

private lemma bitRevNat_succ_right (n j : ℕ) :
    bitRevNat (n + 1) j = bitRevNat n (j % 2 ^ n) * 2 + (j / 2 ^ n) % 2 := by
  induction n generalizing j with
  | zero => simp [bitRevNat_succ]
  | succ n ih =>
    have h1 : j % (2 * 2 ^ n) = 2 * ((j / 2) % 2 ^ n) + j % 2 := by rw [Nat.mod_mul]; ring
    rw [bitRevNat_succ, ih (j / 2), bitRevNat_succ, pow_succ', h1, Nat.div_div_eq_div_mul]
    simp only [Nat.mul_add_mod_self_left, Nat.mod_mod, Nat.mul_add_div (by omega : 0 < 2),
      Nat.div_eq_of_lt (Nat.mod_lt j (by omega : 0 < 2)), add_zero]; ring

theorem bitRevNat_involutive {n j : ℕ} (hj : j < 2 ^ n) : bitRevNat n (bitRevNat n j) = j := by
  induction n generalizing j with
  | zero => simp at hj; simp [hj]
  | succ n ih =>
    rw [bitRevNat_succ_right, bitRevNat_succ]
    have hdiv : j / 2 < 2 ^ n := by rw [pow_succ'] at hj; omega
    have hlt := bitRevNat_lt hdiv
    rw [show ((j % 2) * 2 ^ n + bitRevNat n (j / 2)) % 2 ^ n = bitRevNat n (j / 2) by
        rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt],
      show (((j % 2) * 2 ^ n + bitRevNat n (j / 2)) / 2 ^ n) % 2 = j % 2 by
        rw [add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hlt,
          zero_add, Nat.mod_mod], ih hdiv]; linarith [Nat.mod_add_div j 2]

theorem bitRevNat_two_pow_sub_one (n : ℕ) : bitRevNat n (2 ^ n - 1) = 2 ^ n - 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [bitRevNat_succ, show (2 ^ (n + 1) - 1) % 2 = 1 by rw [pow_succ']; omega,
      show (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 by rw [pow_succ']; omega, ih, one_mul, pow_succ']
    omega

private lemma bitRevNat_carry_formula {n m q : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    bitRevNat n (2 ^ m * q + (2 ^ (m - 1) - 1)) =
      (2 ^ n - 2 ^ (n - m + 1)) + bitRevNat (n - m) q ∧
    bitRevNat n (2 ^ m * q + 2 ^ (m - 1)) = 2 ^ (n - m) + bitRevNat (n - m) q := by
  induction m generalizing n with
  | zero => omega
  | succ k ih =>
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rcases k with _ | k
    · simp only [Nat.add_sub_cancel, pow_one, pow_zero, Nat.sub_self, add_zero, bitRevNat_succ,
        Nat.mul_mod_right, zero_mul, zero_add, Nat.mul_div_right _ (by omega : 0 < 2),
        Nat.mul_add_mod, Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2)]
      simp
    · have hp : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have hp2 : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' _ k
      have hqa : 2 ^ (k + 2) * q = 2 * (2 ^ (k + 1) * q) := by rw [pow_succ' _ (k + 1)]; ring
      rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 + 1 = k + 2 by omega,
        show 2 ^ (k + 2) * q + (2 ^ (k + 1) - 1) = 2 * (2 ^ (k + 1) * q + (2 ^ k - 1)) + 1 by
          rw [hqa]; generalize 2 ^ k = A at hp hp2 ⊢; omega,
        show 2 ^ (k + 2) * q + 2 ^ (k + 1) = 2 * (2 ^ (k + 1) * q + 2 ^ k) by rw [hqa, hp2]; ring,
        bitRevNat_succ, bitRevNat_succ, show n' + 1 - (k + 2) = n' - (k + 1) by omega]
      simp only [Nat.mul_add_mod, zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2), one_mul,
        Nat.mul_add_div (by omega : 0 < 2), Nat.div_eq_of_lt (by omega : 1 < 2), add_zero,
        Nat.mul_mod_right, zero_mul, Nat.mul_div_right _ (by omega : 0 < 2)]
      obtain ⟨ih1, ih2⟩ := ih (n := n') (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at ih1 ih2
      have h1 : 2 ^ (n' - (k + 1) + 1) ≤ 2 ^ n' := Nat.pow_le_pow_right (by omega) (by omega)
      rw [ih1, ih2, pow_succ' _ n', pow_succ' _ (n' - (k + 1))]; omega

private lemma exists_carry_decomp {n j : ℕ} (hj : j + 1 < 2 ^ n) :
    ∃ (m q : ℕ), 1 ≤ m ∧ m ≤ n ∧ q < 2 ^ (n - m) ∧
      j = 2 ^ m * q + (2 ^ (m - 1) - 1) ∧ j + 1 = 2 ^ m * q + 2 ^ (m - 1) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases heven : j % 2 = 0
    · refine ⟨1, j / 2, le_rfl, by omega, ?_, by simp; omega, by simp; omega⟩
      simp only [Nat.add_sub_cancel]; rw [pow_succ'] at hj; omega
    · obtain ⟨m, q, hm, hmn, hq, hq1, hq2⟩ := ih (j := j / 2) (by rw [pow_succ'] at hj; omega)
      have hp : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
      have hp2 : 2 ^ m = 2 * 2 ^ (m - 1) := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
      have hqa : 2 ^ (m + 1) * q = 2 * (2 ^ m * q) := by rw [pow_succ' _ m]; ring
      refine ⟨m + 1, q, by omega, by omega, by simpa using hq, ?_, ?_⟩ <;>
        simp only [Nat.add_sub_cancel]
      · have : 2 * (2 ^ m * q + (2 ^ (m - 1) - 1)) + 1 = 2 ^ (m + 1) * q + (2 ^ m - 1) := by
          rw [hqa]; generalize 2 ^ (m - 1) = B at hp hp2 ⊢; omega
        omega
      · have : 2 * (2 ^ m * q + 2 ^ (m - 1)) = 2 ^ (m + 1) * q + 2 ^ m := by rw [hqa, hp2]; ring
        omega

/-! ### Dyadic Odometer on `[0, 1)` -/

private lemma binary_prefix_ones_iff {x : ℝ} (hx : x ∈ Set.Ico 0 1) (m : ℕ) :
    (∀ j : ℕ, 1 ≤ j → j ≤ m → ⌊(2 : ℝ) ^ j * x⌋ % 2 = 1) ↔ 1 - (2 : ℝ) ^ (-(m : ℤ)) ≤ x := by
  induction m with
  | zero => simpa [hx.1] using fun j hj1 hj0 ↦ by omega
  | succ m ih =>
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := pow_pos (by norm_num) _
    have hz2 : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-(m : ℤ)) = 2 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have hz1 : (2 : ℝ) ^ (m + 1) * 1 = 2 * (2 : ℝ) ^ m := by rw [pow_succ', mul_one]
    have hsplit : (2 : ℝ) ^ (m + 1) * x =
        ((2 * (2 ^ m - 1) : ℕ) : ℝ) + (2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ)))) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
        Nat.cast_ofNat]; linear_combination hz1 - hz2
    constructor
    · intro hall
      have hlo := ih.mp fun j hj1 hjm ↦ hall j hj1 (by omega)
      have hm1 := hall (m + 1) (by omega) le_rfl
      have hrem_nn : 0 ≤ (2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ)))) := by nlinarith
      rw [hsplit, Int.floor_natCast_add, Int.add_emod,
        show ((2 * (2 ^ m - 1) : ℕ) : ℤ) % 2 = 0 by simp, zero_add, Int.emod_emod] at hm1
      have hfl_nn := Int.floor_nonneg.mpr hrem_nn
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ)))) := by
        exact_mod_cast (Int.le_floor.mp (by omega :
          (1 : ℤ) ≤ ⌊(2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ))))⌋))
      have hz : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℤ)) - ((2 : ℝ) ^ (m + 1))⁻¹ := by
        rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, pow_succ']; field_simp; ring
      nlinarith [inv_mul_cancel₀ hpos.ne']
    · intro hlo j hj1 hjm
      have hz := zpow_neg_le_zpow_neg (by omega : m ≤ m + 1)
      rcases Nat.lt_or_eq_of_le hjm with hlt | rfl
      · exact ih.mpr (by linarith) j hj1 (by omega)
      · have hz1' : (2 : ℝ) ^ (m + 1) * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = 1 := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; simp
        have hfl_eq : ⌊(2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ))))⌋ = 1 :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast (by nlinarith :
              (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ))))),
            by exact_mod_cast (by nlinarith [hx.2] :
              (2 : ℝ) ^ (m + 1) * (x - (1 - (2 : ℝ) ^ (-(m : ℤ)))) < 2)⟩
        rw [hsplit, Int.floor_natCast_add, hfl_eq]; omega

private lemma floor_two_pow_emod_eq_zero {x : ℝ} (hx : 0 ≤ x) {k : ℕ}
    (hnot : ¬ ⌊(2 : ℝ) ^ k * x⌋ % 2 = 1) : ⌊(2 : ℝ) ^ k * x⌋ % 2 = 0 := by
  have := Int.floor_nonneg.mpr (mul_nonneg (pow_pos (by norm_num : (0 : ℝ) < 2) k).le hx); omega

private lemma exists_zero_bit {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    ∃ k : ℕ, 1 ≤ k ∧ ⌊(2 : ℝ) ^ k * x⌋ % 2 = 0 := by
  obtain ⟨k, _, hk⟩ := exists_two_pow_neg_lt (sub_pos.mpr hx.2) (by linarith [hx.1])
  have hnot := mt (binary_prefix_ones_iff hx k).mp (not_le_of_gt (by linarith))
  push Not at hnot; obtain ⟨j, hj1, _, hne⟩ := hnot
  exact ⟨j, hj1, floor_two_pow_emod_eq_zero hx.1 hne⟩

private noncomputable def odometerCarryLen {x : ℝ} (hx : x ∈ Set.Ico 0 1) : ℕ :=
  Nat.find (exists_zero_bit hx)

private lemma odometerCarryLen_spec {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    1 ≤ odometerCarryLen hx ∧ 1 - (2 : ℝ) ^ (-((odometerCarryLen hx - 1 : ℕ) : ℤ)) ≤ x ∧
      x < 1 - (2 : ℝ) ^ (-(odometerCarryLen hx : ℤ)) := by
  have hspec := Nat.find_spec (exists_zero_bit hx)
  refine ⟨hspec.1, (binary_prefix_ones_iff hx _).mp fun j hj1 hjm ↦ ?_, ?_⟩
  · have hmin := Nat.find_min (exists_zero_bit hx) (by omega : j < odometerCarryLen hx)
    by_contra hne; exact hmin ⟨hj1, floor_two_pow_emod_eq_zero hx.1 hne⟩
  · by_contra hge; push Not at hge
    have h1 := (binary_prefix_ones_iff hx (odometerCarryLen hx)).mpr hge _ hspec.1 le_rfl
    have h0 := hspec.2; rw [h1] at h0; norm_num at h0

private lemma odometerCarryLen_eq {x : ℝ} (hx : x ∈ Set.Ico 0 1) {m : ℕ} (hm : 1 ≤ m)
    (hlo : 1 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) ≤ x) (hhi : x < 1 - (2 : ℝ) ^ (-(m : ℤ))) :
    odometerCarryLen hx = m := by
  obtain ⟨_, hk_lo, hk_hi⟩ := odometerCarryLen_spec hx
  rcases lt_trichotomy (odometerCarryLen hx) m with hlt | rfl | hgt
  · have := zpow_neg_le_zpow_neg (by omega : odometerCarryLen hx ≤ m - 1); linarith
  · rfl
  · have := zpow_neg_le_zpow_neg (by omega : m ≤ odometerCarryLen hx - 1); linarith

private lemma exists_dyadic_lower {y : ℝ} (hy : y ∈ odometerFullDomain) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ (-(k : ℤ)) ≤ y := by
  have hy0 : y ≠ 0 := by rintro rfl; exact hy.2 ⟨0, 0, by simp⟩
  obtain ⟨k, hk, hlt⟩ := exists_two_pow_neg_lt (lt_of_le_of_ne hy.1.1 hy0.symm) hy.1.2.le
  exact ⟨k, hk, hlt.le⟩

private noncomputable def odometerInvLen {y : ℝ} (hy : y ∈ odometerFullDomain) : ℕ :=
  Nat.find (exists_dyadic_lower hy)

private lemma odometerInvLen_spec {y : ℝ} (hy : y ∈ odometerFullDomain) :
    1 ≤ odometerInvLen hy ∧ (2 : ℝ) ^ (-(odometerInvLen hy : ℤ)) ≤ y ∧
      y < (2 : ℝ) ^ (-((odometerInvLen hy - 1 : ℕ) : ℤ)) := by
  have hspec := Nat.find_spec (exists_dyadic_lower hy)
  refine ⟨hspec.1, hspec.2, ?_⟩
  by_cases h1 : odometerInvLen hy = 1
  · simp [h1, hy.1.2]
  · dsimp only [odometerInvLen] at h1 ⊢
    have hmin := Nat.find_min (exists_dyadic_lower hy) (by omega : Nat.find _ - 1 < _)
    push Not at hmin; exact hmin (by omega)

private lemma odometerInvLen_eq {y : ℝ} (hy : y ∈ odometerFullDomain) {m : ℕ} (hm : 1 ≤ m)
    (hlo : (2 : ℝ) ^ (-(m : ℤ)) ≤ y) (hhi : y < (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ))) :
    odometerInvLen hy = m := by
  obtain ⟨_, hk_lo, hk_hi⟩ := odometerInvLen_spec hy
  rcases lt_trichotomy (odometerInvLen hy) m with hlt | rfl | hgt
  · have := zpow_neg_le_zpow_neg (by omega : odometerInvLen hy ≤ m - 1); linarith
  · rfl
  · have := zpow_neg_le_zpow_neg (by omega : m ≤ odometerInvLen hy - 1); linarith

/-- The dyadic (2-)odometer on `[0, 1)`, acting on `odometerFullDomain` as the binary addition
machine `x ↦ x + 3 · 2^{-m} - 1` (where `m ≥ 1` is the index of the first zero bit of `x`) and
as the identity on dyadic rationals and outside `[0, 1)`. -/
noncomputable def dyadicOdometer (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ odometerFullDomain then
    x + 3 * (2 : ℝ) ^ (-(odometerCarryLen hx.1 : ℤ)) - 1
  else x

/-- The explicit inverse of `dyadicOdometer` on `ℝ`. -/
noncomputable def dyadicOdometerInv (y : ℝ) : ℝ := by
  classical
  exact if hy : y ∈ odometerFullDomain then
    y + 1 - 3 * (2 : ℝ) ^ (-(odometerInvLen hy : ℤ))
  else y

theorem dyadicOdometer_of_notMem {x : ℝ} (hx : x ∉ odometerFullDomain) :
    dyadicOdometer x = x := by
  classical
  rw [dyadicOdometer]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hx

theorem dyadicOdometer_of_mem {x : ℝ} (hx : x ∈ odometerFullDomain) {m : ℕ} (hm : 1 ≤ m)
    (hlo : 1 - (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) ≤ x) (hhi : x < 1 - (2 : ℝ) ^ (-(m : ℤ))) :
    dyadicOdometer x = x + 3 * (2 : ℝ) ^ (-(m : ℤ)) - 1 := by
  classical
  simp only [dyadicOdometer, hx, ↓reduceDIte, odometerCarryLen_eq hx.1 hm hlo hhi]

private lemma two_pow_pred_eq {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ^ (-((m - 1 : ℕ) : ℤ)) = 2 * (2 : ℝ) ^ (-(m : ℤ)) := by
  rw [show -((m - 1 : ℕ) : ℤ) = 1 + -(m : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]

theorem dyadicOdometer_mem_odometerFullDomain_iff {x : ℝ} :
    dyadicOdometer x ∈ odometerFullDomain ↔ x ∈ odometerFullDomain := by
  classical
  by_cases hx : x ∈ odometerFullDomain
  · simp only [hx, iff_true]
    obtain ⟨hm, hlo, hhi⟩ := odometerCarryLen_spec hx.1; set m := odometerCarryLen hx.1
    rw [dyadicOdometer_of_mem hx hm hlo hhi]; have hp := two_pow_pred_eq hm
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
    have hz_le1 := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : -((m - 1 : ℕ) : ℤ) ≤ 0)
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [show x + 3 * (2 : ℝ) ^ (-(m : ℤ)) - 1 =
        x + ((3 - (2 ^ m : ℕ) : ℤ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) by
      rw [Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, sub_mul, two_pow_nat_mul_neg_zpow]
      ring, dyadicRationals_add_int_mul_two_pow_iff]; exact hx.2
  · simp [dyadicOdometer_of_notMem hx, hx]

theorem dyadicOdometer_mapsTo : Set.MapsTo dyadicOdometer (Set.Ico 0 1) (Set.Ico 0 1) := by
  classical
  intro x hx; by_cases hx' : x ∈ odometerFullDomain
  · exact (dyadicOdometer_mem_odometerFullDomain_iff.mpr hx').1
  · rw [dyadicOdometer_of_notMem hx']; exact hx

theorem dyadicOdometerInv_dyadicOdometer (x : ℝ) : dyadicOdometerInv (dyadicOdometer x) = x := by
  classical
  by_cases hx : x ∈ odometerFullDomain
  · have hy := dyadicOdometer_mem_odometerFullDomain_iff.mpr hx
    obtain ⟨hm, hlo, hhi⟩ := odometerCarryLen_spec hx.1; set m := odometerCarryLen hx.1
    have hy_eq := dyadicOdometer_of_mem hx hm hlo hhi; have hp := two_pow_pred_eq hm
    simp only [dyadicOdometerInv, hy, ↓reduceDIte]
    rw [odometerInvLen_eq hy hm (by linarith) (by linarith), hy_eq]; ring
  · simp only [dyadicOdometer_of_notMem hx, dyadicOdometerInv, hx, ↓reduceDIte]

theorem dyadicOdometer_dyadicOdometerInv (y : ℝ) : dyadicOdometer (dyadicOdometerInv y) = y := by
  classical
  by_cases hy : y ∈ odometerFullDomain
  · obtain ⟨hm, hlo, hhi⟩ := odometerInvLen_spec hy; set m := odometerInvLen hy
    have hx_eq : dyadicOdometerInv y = y + 1 - 3 * (2 : ℝ) ^ (-(m : ℤ)) := by
      simp only [dyadicOdometerInv, hy, ↓reduceDIte]; dsimp [m]
    have hp := two_pow_pred_eq hm
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
    have hz_le1 := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2)
      (by omega : -((m - 1 : ℕ) : ℤ) ≤ 0)
    have hx : dyadicOdometerInv y ∈ odometerFullDomain := by
      rw [hx_eq]; refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      rw [show y + 1 - 3 * (2 : ℝ) ^ (-(m : ℤ)) =
          y + (((2 ^ m : ℕ) - 3 : ℤ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) by
        rw [Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, sub_mul, two_pow_nat_mul_neg_zpow]
        ring, dyadicRationals_add_int_mul_two_pow_iff]; exact hy.2
    rw [dyadicOdometer_of_mem hx hm (by linarith) (by linarith), hx_eq]; ring
  · simp only [dyadicOdometerInv, hy, ↓reduceDIte, dyadicOdometer_of_notMem hy]

theorem dyadicOdometer_bijective : Set.BijOn dyadicOdometer (Set.Ico 0 1) (Set.Ico 0 1) := by
  classical
  refine ⟨dyadicOdometer_mapsTo, fun x₁ _ x₂ _ h ↦ ?_, fun y hy ↦ ⟨dyadicOdometerInv y, ?_, ?_⟩⟩
  · have := congrArg dyadicOdometerInv h; simpa [dyadicOdometerInv_dyadicOdometer] using this
  · by_cases hy' : y ∈ odometerFullDomain
    · have : dyadicOdometer (dyadicOdometerInv y) ∈ odometerFullDomain := by
        rwa [dyadicOdometer_dyadicOdometerInv]
      exact (dyadicOdometer_mem_odometerFullDomain_iff.mp this).1
    · simp only [dyadicOdometerInv, hy', ↓reduceDIte]; exact hy
  · exact dyadicOdometer_dyadicOdometerInv y

/-- `dyadicOdometer` packaged as a permutation of `ℝ`. -/
@[expose] noncomputable def dyadicOdometerPerm : Equiv.Perm ℝ where
  toFun := dyadicOdometer; invFun := dyadicOdometerInv
  left_inv := dyadicOdometerInv_dyadicOdometer; right_inv := dyadicOdometer_dyadicOdometerInv

@[simp] theorem dyadicOdometerPerm_apply (x : ℝ) : dyadicOdometerPerm x = dyadicOdometer x := rfl

@[simp] theorem dyadicOdometerPerm_symm_apply (y : ℝ) :
    dyadicOdometerPerm.symm y = dyadicOdometerInv y := rfl

private noncomputable def odometerSlice (k : ℕ) : Set ℝ :=
  Set.Ico (1 - (2 : ℝ) ^ (-(k : ℤ))) (1 - (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))

private noncomputable def odometerImageSlice (k : ℕ) : Set ℝ :=
  Set.Ico ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ((2 : ℝ) ^ (-(k : ℤ)))

private lemma pairwiseDisjoint_odometerSlice :
    (Set.univ : Set ℕ).PairwiseDisjoint odometerSlice := fun a _ b _ hab ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxa hxb
  rcases Nat.lt_or_gt_of_ne hab with h | h <;>
    [have := zpow_neg_le_zpow_neg (by omega : a + 1 ≤ b);
     have := zpow_neg_le_zpow_neg (by omega : b + 1 ≤ a)] <;>
    linarith [hxa.1, hxa.2, hxb.1, hxb.2]

private lemma iUnion_odometerSlice : ⋃ k : ℕ, odometerSlice k = Set.Ico 0 1 := by
  ext x; simp only [Set.mem_iUnion, odometerSlice, Set.mem_Ico]; constructor
  · rintro ⟨k, hlo, hhi⟩
    have := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k : ℤ) ≤ 0)
    have : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
    exact ⟨by linarith, by linarith⟩
  · intro hx; obtain ⟨_, hlo, hhi⟩ := odometerCarryLen_spec hx
    refine ⟨odometerCarryLen hx - 1, hlo, ?_⟩
    rwa [show odometerCarryLen hx - 1 + 1 = odometerCarryLen hx by omega]

private lemma pairwiseDisjoint_odometerImageSlice :
    (Set.univ : Set ℕ).PairwiseDisjoint odometerImageSlice := fun a _ b _ hab ↦ by
  rw [Function.onFun, Set.disjoint_left]; intro x hxa hxb
  rcases Nat.lt_or_gt_of_ne hab with h | h <;>
    [have := zpow_neg_le_zpow_neg (by omega : a + 1 ≤ b);
     have := zpow_neg_le_zpow_neg (by omega : b + 1 ≤ a)] <;>
    linarith [hxa.1, hxa.2, hxb.1, hxb.2]

private lemma iUnion_odometerImageSlice : ⋃ k : ℕ, odometerImageSlice k = Set.Ioo 0 1 := by
  ext x; simp only [Set.mem_iUnion, odometerImageSlice, Set.mem_Ico, Set.mem_Ioo]; constructor
  · rintro ⟨k, hlo, hhi⟩
    have : (0 : ℝ) < (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := zpow_pos (by norm_num) _
    have := zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : -(k : ℤ) ≤ 0)
    exact ⟨by linarith, by linarith⟩
  · intro hx; obtain ⟨k, _, hlt⟩ := exists_two_pow_neg_lt hx.1 hx.2.le
    have hex : ∃ m : ℕ, (2 : ℝ) ^ (-(m : ℤ)) ≤ x := ⟨k, hlt.le⟩
    let m := Nat.find hex; have hm_le : (2 : ℝ) ^ (-(m : ℤ)) ≤ x := Nat.find_spec hex
    have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by
      rw [hm0] at hm_le; simp at hm_le; linarith [hx.2]
    refine ⟨m - 1, by rwa [show m - 1 + 1 = m by omega], ?_⟩
    have hmin := Nat.find_min hex (by omega : m - 1 < m); push Not at hmin; exact hmin

private noncomputable def partitionApprox (S : ℕ → Set ℝ) (g : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => id
  | k + 1 => by classical exact (S k).piecewise (g k) (partitionApprox S g k)

private lemma measurable_of_countable_partition {S : ℕ → Set ℝ}
    (hS_meas : ∀ k : ℕ, MeasurableSet (S k)) (hS_disj : (Set.univ : Set ℕ).PairwiseDisjoint S)
    {g : ℕ → ℝ → ℝ} (hg_meas : ∀ k : ℕ, Measurable (g k))
    {f : ℝ → ℝ} (hf_on : ∀ (k : ℕ) (x : ℝ), x ∈ S k → f x = g k x)
    (hf_off : ∀ x : ℝ, x ∉ ⋃ k : ℕ, S k → f x = x) : Measurable f := by
  classical
  have hmeas_app : ∀ n : ℕ, Measurable (partitionApprox S g n) := fun n ↦ by
    induction n with
    | zero => exact measurable_id
    | succ k ih => exact (hg_meas k).piecewise (hS_meas k) ih
  refine measurable_of_tendsto_metrizable hmeas_app
    (tendsto_pi_nhds.mpr fun x ↦ tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ?_))
  by_cases hx : x ∈ ⋃ k : ℕ, S k
  · obtain ⟨k, hkx⟩ := Set.mem_iUnion.mp hx; refine ⟨k + 1, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    induction m with
    | zero => exact (Set.piecewise_eq_of_mem _ _ _ hkx).trans (hf_on k x hkx).symm
    | succ m ih =>
      have hne : k ≠ k + 1 + m := Nat.ne_of_lt (by omega)
      exact (Set.piecewise_eq_of_notMem _ _ _ fun hmx ↦
        Set.disjoint_left.mp (hS_disj (mem_univ k) (mem_univ _) hne) hkx hmx).trans
        (ih (Nat.le_add_right _ _))
  · refine ⟨0, fun n _ ↦ ?_⟩
    induction n with
    | zero => exact (hf_off x hx).symm
    | succ k ih =>
      exact (Set.piecewise_eq_of_notMem _ _ _ (fun h ↦ hx (Set.mem_iUnion.mpr ⟨k, h⟩))).trans
        (ih (Nat.zero_le k))

theorem dyadicOdometer_measurable : Measurable dyadicOdometer := by
  refine measurable_of_countable_partition (S := fun k ↦ odometerFullDomain ∩ odometerSlice k)
    (fun _ ↦ measurableSet_odometerFullDomain.inter measurableSet_Ico)
    (fun a _ b _ hab ↦ (pairwiseDisjoint_odometerSlice (mem_univ a) (mem_univ b) hab).mono
      Set.inter_subset_right Set.inter_subset_right)
    (fun _ ↦ (measurable_id.add_const _).sub_const _)
    (fun k x hx ↦ dyadicOdometer_of_mem hx.1 (by omega) hx.2.1 hx.2.2)
    (fun x hx ↦ dyadicOdometer_of_notMem fun hfull ↦ ?_)
  obtain ⟨k, hkx⟩ := Set.mem_iUnion.mp (by rw [iUnion_odometerSlice]; exact hfull.1)
  exact hx (Set.mem_iUnion.mpr ⟨k, hfull, hkx⟩)

theorem dyadicOdometerInv_measurable : Measurable dyadicOdometerInv := by
  classical
  refine measurable_of_countable_partition
    (S := fun k ↦ odometerFullDomain ∩ odometerImageSlice k)
    (g := fun k y ↦ y + 1 - 3 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)))
    (fun _ ↦ measurableSet_odometerFullDomain.inter measurableSet_Ico)
    (fun a _ b _ hab ↦ (pairwiseDisjoint_odometerImageSlice (mem_univ a) (mem_univ b) hab).mono
      Set.inter_subset_right Set.inter_subset_right)
    (fun _ ↦ (measurable_id.add_const (1 : ℝ)).sub_const _)
    (fun k y hy ↦ by
      simp only [dyadicOdometerInv, hy.1, ↓reduceDIte,
        odometerInvLen_eq hy.1 (by omega) hy.2.1 (by simpa using hy.2.2)])
    (fun y hy ↦ ?_)
  rw [dyadicOdometerInv]; refine dite_eq_right_iff.mpr fun hfull ↦ absurd ?_ hy
  have hy0 : y ≠ 0 := fun h0 ↦ hfull.2 ⟨0, 0, by simp [h0]⟩
  obtain ⟨k, hky⟩ := Set.mem_iUnion.mp (by
    rw [iUnion_odometerImageSlice]; exact ⟨lt_of_le_of_ne hfull.1.1 hy0.symm, hfull.1.2⟩)
  exact Set.mem_iUnion.mpr ⟨k, hfull, hky⟩

private lemma measure_inter_eq_of_sdiff_null {A B U : Set ℝ} (hsub : U ⊆ B)
    (hnull : volume (B \ U) = 0) : volume (A ∩ B) = volume (A ∩ U) := by
  classical
  refine measure_congr (Filter.eventuallyEqSet_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hnull))
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff] at hx
  by_cases hxB : x ∈ B
  · exact ⟨hxB, fun hU ↦ hx ⟨fun h ↦ ⟨h.1, hU⟩, fun h ↦ ⟨h.1, hxB⟩⟩⟩
  · exfalso; exact hx ⟨fun h ↦ absurd h.2 hxB, fun h ↦ absurd (hsub h.2) hxB⟩

theorem dyadicOdometer_measurePreserving :
    MeasureTheory.MeasurePreserving dyadicOdometer
      (volume.restrict (Set.Ico 0 1)) (volume.restrict (Set.Ico 0 1)) := by
  classical
  refine ⟨dyadicOdometer_measurable, ?_⟩; ext E hE
  rw [Measure.map_apply dyadicOdometer_measurable hE,
    Measure.restrict_apply (dyadicOdometer_measurable hE), Measure.restrict_apply hE]
  conv_lhs => rw [← iUnion_odometerSlice]
  rw [Set.inter_iUnion, measure_iUnion]
  · have hterm (k : ℕ) :
        volume (dyadicOdometer ⁻¹' E ∩ odometerSlice k) = volume (E ∩ odometerImageSlice k) := by
      let c : ℝ := 3 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) - 1
      have hnull := volume_sdiff_inter_odometerFullDomain (S := odometerSlice k)
        (fun _ hx ↦ iUnion_odometerSlice ▸ Set.mem_iUnion.mpr ⟨k, hx⟩)
      have hcongr : volume (dyadicOdometer ⁻¹' E ∩ (odometerFullDomain ∩ odometerSlice k)) =
          volume ((fun x ↦ x + c) ⁻¹' E ∩ (odometerFullDomain ∩ odometerSlice k)) := by
        congr 1; ext x; simp only [Set.mem_inter_iff, Set.mem_preimage]
        exact and_congr_left fun hx ↦ by
          rw [show dyadicOdometer x = x + c by
            rw [dyadicOdometer_of_mem hx.1 (by omega) hx.2.1 hx.2.2]; dsimp [c]; ring]
      have hpre : (fun x ↦ x + c) ⁻¹' E ∩ odometerSlice k =
          (fun x ↦ x + c) ⁻¹' (E ∩ odometerImageSlice k) := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, odometerSlice, odometerImageSlice,
          Set.mem_Ico, c]
        have hp := two_pow_pred_eq (m := k + 1) (by omega); simp only [Nat.add_sub_cancel] at hp
        exact ⟨fun ⟨hE', hlo, hhi⟩ ↦ ⟨hE', by linarith, by linarith⟩,
          fun ⟨hE', hlo, hhi⟩ ↦ ⟨hE', by linarith, by linarith⟩⟩
      rw [measure_inter_eq_of_sdiff_null Set.inter_subset_right hnull, hcongr,
        ← measure_inter_eq_of_sdiff_null Set.inter_subset_right hnull, hpre]
      exact (measurePreserving_add_right volume c).measure_preimage
        (hE.inter measurableSet_Ico).nullMeasurableSet
    simp_rw [hterm]
    rw [← measure_iUnion, ← Set.inter_iUnion, iUnion_odometerImageSlice]
    · refine measure_congr (Filter.eventuallyEqSet_iff.mpr (measure_mono_null (fun x hx ↦ ?_)
        (measure_singleton (0 : ℝ))))
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ioo,
        Set.mem_Ico] at hx; by_contra hx0
      exact hx ⟨fun ⟨hE', h0, h1⟩ ↦ ⟨hE', h0.le, h1⟩,
        fun ⟨hE', h0, h1⟩ ↦ ⟨hE', lt_of_le_of_ne h0 (Ne.symm hx0), h1⟩⟩
    · exact fun a b hab ↦ (pairwiseDisjoint_odometerImageSlice (mem_univ a) (mem_univ b) hab).mono
        Set.inter_subset_right Set.inter_subset_right
    · exact fun _ ↦ hE.inter measurableSet_Ico
  · exact fun a b hab ↦ (pairwiseDisjoint_odometerSlice (mem_univ a) (mem_univ b) hab).mono
      Set.inter_subset_right Set.inter_subset_right
  · exact fun _ ↦ (dyadicOdometer_measurable hE).inter measurableSet_Ico

/-! ### Action of `dyadicOdometer` on Dyadic Intervals -/

private lemma two_pow_sub_mul_zpow {n k : ℕ} (hk : k ≤ n) :
    ((2 ^ (n - k) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega

private lemma nat_pow_sub_mul_zpow {n r : ℕ} (hr : r ≤ 2 ^ n) :
    ((2 ^ n - r : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) = 1 - (r : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [Nat.cast_sub hr, sub_mul, two_pow_nat_mul_neg_zpow]

private lemma dyadicOdometer_step_dyadicBlock {n j : ℕ} (hj : j + 1 < 2 ^ n) :
    Set.BijOn dyadicOdometer
      (odometerFullDomain ∩ dyadicBlock n (bitRevNat n j))
      (odometerFullDomain ∩ dyadicBlock n (bitRevNat n (j + 1))) := by
  obtain ⟨m, q, hm, hmn, hq, hq1, hq2⟩ := exists_carry_decomp hj
  obtain ⟨hr1, hr2⟩ := bitRevNat_carry_formula (n := n) hm hmn
  rw [← hq1] at hr1; rw [← hq2] at hr2
  have hpow_le1 : 2 ^ (n - m + 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have hrev_lt := bitRevNat_lt hq
  have h2p : 2 ^ (n - m + 1) = 2 ^ (n - m) + 2 ^ (n - m) := by rw [pow_succ']; omega
  have hnat : (2 ^ n - 2 ^ (n - m + 1) ≤ bitRevNat n j ∧
      bitRevNat n j + 1 ≤ 2 ^ n - 2 ^ (n - m + 1) + 2 ^ (n - m)) ∧
      (2 ^ n - 2 ^ (n - m + 1) + 2 ^ (n - m) = 2 ^ n - 2 ^ (n - m) ∧
      bitRevNat n (j + 1) + 2 ^ n = bitRevNat n j + 3 * 2 ^ (n - m)) := by
    generalize 2 ^ (n - m) = A at hr1 hr2 hrev_lt h2p ⊢
    generalize 2 ^ (n - m + 1) = B at hr1 hpow_le1 h2p ⊢
    generalize 2 ^ n = C at hr1 hpow_le1 ⊢; omega
  obtain ⟨⟨hle_left, hle_right⟩, ⟨hsub_eq, hnat_eq⟩⟩ := hnat
  have hstep_on : ∀ x ∈ odometerFullDomain ∩ dyadicBlock n (bitRevNat n j),
      dyadicOdometer x = x + 3 * (2 : ℝ) ^ (-(m : ℤ)) - 1 := fun x ⟨hx_full, hx_blk⟩ ↦ by
    refine dyadicOdometer_of_mem hx_full hm ?_ ?_
    · have h1 := nat_pow_sub_mul_zpow hpow_le1
      have h2 := two_pow_sub_mul_zpow (by omega : m - 1 ≤ n)
      rw [show n - (m - 1) = n - m + 1 by omega] at h2; rw [h2] at h1
      have h3 : ((2 ^ n - 2 ^ (n - m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
          (bitRevNat n j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by gcongr
      linarith [hx_blk.1]
    · have h1 : ((bitRevNat n j + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤
          ((2 ^ n - 2 ^ (n - m + 1) + 2 ^ (n - m) : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) := by gcongr
      have h2 := nat_pow_sub_mul_zpow (by omega : 2 ^ (n - m) ≤ 2 ^ n)
      rw [two_pow_sub_mul_zpow (by omega : m ≤ n), ← hsub_eq] at h2; linarith [hx_blk.2]
  have hshift_eq : (bitRevNat n (j + 1) : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) =
      (bitRevNat n j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) + 3 * (2 : ℝ) ^ (-(m : ℤ)) - 1 := by
    have hnat' : (bitRevNat n (j + 1) : ℝ) + ((2 ^ n : ℕ) : ℝ) =
        (bitRevNat n j : ℝ) + 3 * ((2 ^ (n - m) : ℕ) : ℝ) := by exact_mod_cast hnat_eq
    linear_combination (2 : ℝ) ^ (-(n : ℤ)) * hnat' - two_pow_nat_mul_neg_zpow n +
      3 * two_pow_sub_mul_zpow (by omega : m ≤ n)
  refine ⟨?_, fun x₁ _ x₂ _ h ↦ dyadicOdometerPerm.injective h, ?_⟩
  · intro x hx; refine ⟨dyadicOdometer_mem_odometerFullDomain_iff.mpr hx.1, ?_⟩
    rw [hstep_on x hx, dyadicBlock, Set.mem_Ico]
    have hlo := hx.2.1; have hhi := hx.2.2; simp only [Nat.cast_add, Nat.cast_one] at hhi ⊢
    exact ⟨by linarith, by linarith⟩
  · rintro y ⟨hy_full, hy_blk⟩; let x := y + 1 - 3 * (2 : ℝ) ^ (-(m : ℤ))
    have hx_blk : x ∈ dyadicBlock n (bitRevNat n j) := by
      rw [dyadicBlock, Set.mem_Ico] at hy_blk ⊢
      have hlo := hy_blk.1; have hhi := hy_blk.2; simp only [Nat.cast_add, Nat.cast_one] at hhi ⊢
      dsimp [x]; exact ⟨by linarith, by linarith⟩
    have hx_full : x ∈ odometerFullDomain := by
      have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℤ)) := zpow_pos (by norm_num) _
      have h1 : (0 : ℝ) ≤ (bitRevNat n j : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) :=
        mul_nonneg (Nat.cast_nonneg _) hz_pos.le
      have hle : ((bitRevNat n j + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) :=
        Nat.cast_le.mpr (bitRevNat_lt (by omega))
      have hz1 := two_pow_nat_mul_neg_zpow n
      refine ⟨⟨by linarith [hx_blk.1], by nlinarith [hx_blk.2]⟩, ?_⟩
      rw [show x = y + (((2 ^ m : ℕ) - 3 : ℤ) : ℝ) * (2 : ℝ) ^ (-(m : ℤ)) by
        dsimp [x]; push_cast
        rw [sub_mul, ← zpow_natCast, ← zpow_add₀ (by norm_num), add_neg_cancel, zpow_zero]; ring,
        dyadicRationals_add_int_mul_two_pow_iff]; exact hy_full.2
    exact ⟨x, ⟨hx_full, hx_blk⟩, by rw [hstep_on x ⟨hx_full, hx_blk⟩]; dsimp [x]; ring⟩

private lemma dyadicOdometer_wrap_dyadicBlock (n : ℕ) :
    Set.BijOn dyadicOdometer (odometerFullDomain ∩ dyadicBlock n (2 ^ n - 1))
      (odometerFullDomain ∩ dyadicBlock n 0) := by
  classical
  rw [dyadicBlock_two_pow_sub_one, dyadicBlock_zero]
  refine ⟨?_, fun x₁ _ x₂ _ h ↦ dyadicOdometerPerm.injective h, ?_⟩
  · rintro x ⟨hx_full, hx_ico⟩; refine ⟨dyadicOdometer_mem_odometerFullDomain_iff.mpr hx_full, ?_⟩
    obtain ⟨hm, hlo, hhi⟩ := odometerCarryLen_spec hx_full.1; set m := odometerCarryLen hx_full.1
    have hgt : n < m := by
      by_contra hle; have := zpow_neg_le_zpow_neg (by omega : m ≤ n); linarith [hx_ico.1]
    have hy : dyadicOdometer x = x + 3 * (2 : ℝ) ^ (-(m : ℤ)) - 1 := by
      simp only [dyadicOdometer, hx_full, ↓reduceDIte]; dsimp [m]
    have hp := two_pow_pred_eq hm
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
    have hz_le := zpow_neg_le_zpow_neg (by omega : n ≤ m - 1)
    rw [hy, Set.mem_Ico]; exact ⟨by linarith, by linarith⟩
  · rintro y ⟨hy_full, hy_ico⟩; let x := dyadicOdometerInv y
    have hx_full : x ∈ odometerFullDomain := dyadicOdometer_mem_odometerFullDomain_iff.mp
      (by simpa [x, dyadicOdometer_dyadicOdometerInv] using hy_full)
    obtain ⟨hm, hlo, hhi⟩ := odometerInvLen_spec hy_full; set m := odometerInvLen hy_full
    have hgt : n < m := by
      by_contra hle; have := zpow_neg_le_zpow_neg (by omega : m ≤ n); linarith [hy_ico.2]
    have hx_eq : x = y + 1 - 3 * (2 : ℝ) ^ (-(m : ℤ)) := by
      dsimp [x]; simp only [dyadicOdometerInv, hy_full, ↓reduceDIte]; dsimp [m]
    have hp := two_pow_pred_eq hm
    have hz_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℤ)) := zpow_pos (by norm_num) _
    have hz_le := zpow_neg_le_zpow_neg (by omega : n ≤ m - 1)
    exact ⟨x, ⟨hx_full, ⟨by linarith, by linarith⟩⟩, dyadicOdometer_dyadicOdometerInv y⟩

theorem dyadicOdometer_iterate_dyadicInterval {n j : ℕ} (hj : j < 2 ^ n) :
    Set.BijOn (dyadicOdometer^[j])
      (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
      (odometerFullDomain ∩ dyadicBlock n (bitRevNat n j)) := by
  induction j with
  | zero => simp [Set.bijOn_id]
  | succ j ih =>
    rw [Function.iterate_succ']
    exact (dyadicOdometer_step_dyadicBlock (n := n) (j := j) hj).comp (ih (by omega))

theorem dyadicOdometer_iterate_two_pow_dyadicInterval (n : ℕ) :
    Set.BijOn (dyadicOdometer^[2 ^ n])
      (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ))))
      (odometerFullDomain ∩ Set.Ico 0 ((2 : ℝ) ^ (-(n : ℤ)))) := by
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [show 2 ^ n = (2 ^ n - 1) + 1 by omega, Function.iterate_succ']
  have h1 := dyadicOdometer_iterate_dyadicInterval (n := n) (j := 2 ^ n - 1) (by omega)
  rw [bitRevNat_two_pow_sub_one] at h1
  have h2 := dyadicOdometer_wrap_dyadicBlock n; rw [dyadicBlock_zero] at h2; exact h2.comp h1

end Papers.arxiv_2601_21404
