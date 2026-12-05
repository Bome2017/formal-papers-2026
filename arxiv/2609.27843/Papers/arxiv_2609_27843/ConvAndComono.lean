module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Paata Ivanisvili and Shengtong Zhang, "A proof of the
Holmes--Holroyd--Ramirez cyclic-product conjecture", arXiv:2609.27843 (v1),
https://arxiv.org/abs/2609.27843v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2609_27843/README.md. -/

public import Papers.arxiv_2609_27843.Defs
import Mathlib.Algebra.Order.Rearrangement

/-!
# Coverage Bounds, Circular Symmetry, Comonotonicity, and Pairing (`arXiv:2609.27843`)

Formalization of Sections 3 and 4 of Paata Ivanisvili and Shengtong Zhang, "A proof of the
Holmes--Holroyd--Ramirez cyclic-product conjecture" (`arXiv:2609.27843`):
coverage bounds and Lipschitz-1, circular distance and preservation of
circular symmetry under convolution,
comonotonicity, the steep-trapezoid profile of `c_I`, and the
majorization-pairing and Ky Fan bounds.

## Main declarations

* `CyclicProduct.coverage_add_one_sub`, `CyclicProduct.coverage_lip`,
  `CyclicProduct.isCircularLipOne_coverage`, `CyclicProduct.coverage_le_min`,
  `CyclicProduct.max_sub_le_coverage`, `CyclicProduct.sum_coverage`,
  `CyclicProduct.circDist2`, `CyclicProduct.circDist`, `CyclicProduct.IsCircSymDec`,
  `CyclicProduct.IsCircSymDec.circConv`, `CyclicProduct.comonoArc`,
  `CyclicProduct.coverage_comonoArc_comono`, `CyclicProduct.sum_coverage_comonoArc_greedySeq`,
  `CyclicProduct.isSteepTrapezoid_coverage_of_isCircularArc`,
  `CyclicProduct.sum_coverage_of_isCircularArc`, `CyclicProduct.plateau_top_add_bot_add_ramp`,
  `CyclicProduct.mul_eq_plateau_sum`, `CyclicProduct.ZModMajorizes.sum_mul_decSort_le`,
  `CyclicProduct.sum_coverage_mul_le_decSort`, `CyclicProduct.kyFanSum_le_max_coverage_decSort`

## Source correspondence

* `max_cyclic.tex`, Section 3 (`\label{lem:lip}`, and `c_I`): `CyclicProduct.coverage_lip`,
  `CyclicProduct.coverage_le_min`,
  `CyclicProduct.max_sub_le_coverage`, `CyclicProduct.sum_coverage`,
  `CyclicProduct.isSteepTrapezoid_coverage_of_isCircularArc`,
  `CyclicProduct.ZModMajorizes.sum_mul_decSort_le`,
  `CyclicProduct.kyFanSum_le_max_coverage_decSort`.
* Section 4:
  `CyclicProduct.circDist2`, `CyclicProduct.circDist`, `CyclicProduct.IsCircSymDec`,
  `CyclicProduct.IsCircSymDec.circConv`, `CyclicProduct.comonoArc`,
  `CyclicProduct.coverage_comonoArc_comono`, `CyclicProduct.sum_coverage_comonoArc_greedySeq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function

namespace CyclicProduct

/-! ### 1. Coverage bounds and Lipschitz-1 -/

section CoverageBounds

private lemma windowSet_eq_univ_of_le {m r : ℕ} [NeZero m] (hmr : m ≤ r) (t : ZMod m) :
    windowSet r t = Finset.univ := by
  ext x; rw [mem_windowSet_iff]
  refine ⟨fun _ ↦ Finset.mem_univ x, fun _ ↦ ⟨(t - x).val, (ZMod.val_lt _).trans_le hmr, ?_⟩⟩
  rw [ZMod.natCast_zmod_val, sub_sub_cancel]

private lemma windowSet_insert_erase {m r : ℕ} (hr : 1 ≤ r) (hrm : r < m)
    (t : ZMod m) :
    insert (t + 1) (windowSet r t) = insert (t - (r : ZMod m) + 1) (windowSet r (t + 1)) ∧
      t + 1 ∉ windowSet r t ∧ t - (r : ZMod m) + 1 ∉ windowSet r (t + 1) := by
  have ht1 : t + 1 ∉ windowSet r t := by
    rw [mem_windowSet_iff]; rintro ⟨j, hj, heq⟩
    have hcast : ((j + 1 : ℕ) : ZMod m) = 0 := by push_cast; linear_combination heq
    rw [ZMod.natCast_eq_zero_iff] at hcast
    have := Nat.le_of_dvd (Nat.succ_pos j) hcast; omega
  have htr : t - (r : ZMod m) + 1 ∉ windowSet r (t + 1) := by
    rw [mem_windowSet_iff]; rintro ⟨j, hj, heq⟩
    have hcast : (r : ZMod m) = (j : ZMod m) := by linear_combination -heq
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hrm,
      Nat.mod_eq_of_lt (hj.trans hrm)] at hcast; omega
  refine ⟨?_, ht1, htr⟩; ext x; simp only [Finset.mem_insert, mem_windowSet_iff]; constructor
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inr ⟨0, hr, by simp⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hj) with heq | hlt
      · exact Or.inl (by rw [show j = r - 1 by omega, Nat.cast_pred hr]; ring)
      · exact Or.inr ⟨j + 1, hlt, by push_cast; ring⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact Or.inr ⟨r - 1, Nat.sub_lt hr one_pos, by rw [Nat.cast_pred hr]; ring⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact Or.inl (by simp)
      · exact Or.inr ⟨j - 1, by omega, by rw [Nat.cast_pred hjpos]; ring⟩

private lemma card_inter_insert_of_notMem {α : Type*} [DecidableEq α] (B W : Finset α) {a : α}
    (ha : a ∉ W) : ((B ∩ insert a W).card : ℤ) = ((B ∩ W).card : ℤ) + setInd B a := by
  by_cases haB : a ∈ B
  · rw [show B ∩ insert a W = insert a (B ∩ W) by ext; simp only [mem_inter, mem_insert]; aesop,
      Finset.card_insert_of_notMem (by simp [ha])]; simp [setInd_apply, haB]
  · rw [show B ∩ insert a W = B ∩ W by ext; simp only [mem_inter, mem_insert]; aesop]
    simp [setInd_apply, haB]

/-- Discrete derivative of coverage: for `r ≤ m`,
`c_B(t + 1) - c_B(t) = 1_B(t + 1) - 1_B(t - r + 1)`. -/
theorem coverage_add_one_sub {m : ℕ} [NeZero m] {r : ℕ} (hr : r ≤ m) (B : Finset (ZMod m))
    (t : ZMod m) :
    coverage r B (t + 1) - coverage r B t =
      setInd B (t + 1) - setInd B (t - (r : ZMod m) + 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simp [coverage_def, windowSet_def, setInd_apply]
  rcases eq_or_lt_of_le hr with rfl | hrm
  · rw [coverage_def, coverage_def, windowSet_eq_univ_of_le le_rfl (t + 1),
      windowSet_eq_univ_of_le le_rfl t, ZMod.natCast_self, sub_zero, sub_self, sub_self]
  obtain ⟨hset, ht1, htr⟩ := windowSet_insert_erase hrpos hrm t
  have h1 := card_inter_insert_of_notMem B (windowSet r t) ht1
  have h2 := card_inter_insert_of_notMem B (windowSet r (t + 1)) htr
  rw [hset] at h1; rw [coverage_def, coverage_def]; omega

/-- Coverage is circularly Lipschitz-1 for every `r : ℕ` and `B : Finset (ZMod m)`. -/
theorem coverage_lip {m : ℕ} [NeZero m] (r : ℕ) (B : Finset (ZMod m)) (t : ZMod m) :
    |coverage r B (t + 1) - coverage r B t| ≤ 1 := by
  rcases le_or_gt r m with hr | hr
  · rw [coverage_add_one_sub hr B t, setInd_apply, setInd_apply]; split_ifs <;> decide
  · rw [coverage_def, coverage_def, windowSet_eq_univ_of_le hr.le (t + 1),
      windowSet_eq_univ_of_le hr.le t]; simp

/-- `coverage r B` satisfies `IsCircularLipOne`. -/
theorem isCircularLipOne_coverage {m : ℕ} [NeZero m] (r : ℕ) (B : Finset (ZMod m)) :
    IsCircularLipOne (coverage r B) :=
  (isCircularLipOne_def (coverage r B)).mpr (coverage_lip r B)

/-- Upper bound `c_B(t) ≤ min |B| r` for `r ≤ m`. -/
theorem coverage_le_min {m r : ℕ} (hr : r ≤ m) (B : Finset (ZMod m))
    (t : ZMod m) : coverage r B t ≤ min (B.card : ℤ) r := by
  rw [coverage_def, le_min_iff]
  exact ⟨Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_left),
    (Int.ofNat_le.mpr (Finset.card_le_card Finset.inter_subset_right)).trans_eq
      (congrArg Nat.cast (card_windowSet_of_le hr t))⟩

/-- Lower bound `max 0 (|B| + r - m) ≤ c_B(t)` for `r ≤ m`. -/
theorem max_sub_le_coverage {m : ℕ} [NeZero m] {r : ℕ} (hr : r ≤ m) (B : Finset (ZMod m))
    (t : ZMod m) : max 0 ((B.card : ℤ) + (r : ℤ) - m) ≤ coverage r B t := by
  rw [coverage_def, max_le_iff]; refine ⟨Int.natCast_nonneg _, ?_⟩
  have hunion := (Finset.card_le_univ (B ∪ windowSet r t)).trans_eq (ZMod.card m)
  have hcard := Finset.card_inter_add_card_union B (windowSet r t)
  rw [card_windowSet_of_le hr t] at hcard; omega

/-- Total sum of circular convolution over `ZMod m` factors as the product of total sums. -/
theorem sum_circConv {m : ℕ} [NeZero m] {R : Type*} [CommSemiring R] (f h : ZMod m → R) :
    ∑ t : ZMod m, circConv f h t = (∑ u : ZMod m, f u) * ∑ v : ZMod m, h v := by
  simp_rw [circConv_apply]; rw [Finset.sum_comm]
  have hshift (u : ZMod m) : ∑ t : ZMod m, f u * h (t - u) = f u * ∑ v : ZMod m, h v := by
    rw [← Finset.mul_sum]; exact congrArg (f u * ·) (Equiv.sum_comp (Equiv.subRight u) h)
  simp_rw [hshift, ← Finset.sum_mul]

/-- Total sum of coverage: `∑ t, c_B(t) = |B| * r` for `r ≤ m`. -/
theorem sum_coverage {m : ℕ} [NeZero m] {r : ℕ} (hr : r ≤ m) (B : Finset (ZMod m)) :
    ∑ t : ZMod m, coverage r B t = (B.card : ℤ) * r := by
  simp_rw [coverage_eq_circConv]
  rw [sum_circConv, sum_setInd, sum_setInd, card_circularArc_of_le hr 0]

end CoverageBounds

/-! ### 2. Circular symmetry and convolution -/

section CircularSymmetry

/-- Canonical doubling homomorphism `ZMod m → ZMod (2 * m)` sending `t` to `2 * t.val`. -/
def twiceZMod {m : ℕ} (t : ZMod m) : ZMod (2 * m) := ((2 * t.val : ℕ) : ZMod (2 * m))

theorem twiceZMod_def {m : ℕ} (t : ZMod m) : twiceZMod t = ((2 * t.val : ℕ) : ZMod (2 * m)) := rfl

@[simp, grind =]
theorem twiceZMod_zero {m : ℕ} : twiceZMod (0 : ZMod m) = 0 := by simp [twiceZMod_def]

@[simp, grind =]
theorem twiceZMod_natCast {m : ℕ} (k : ℕ) :
    twiceZMod (k : ZMod m) = ((2 * k : ℕ) : ZMod (2 * m)) := by
  rw [twiceZMod_def, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

/-- `twiceZMod` is additive on `ZMod m` when `m ≠ 0`. -/
theorem twiceZMod_add {m : ℕ} [NeZero m] (a b : ZMod m) :
    twiceZMod (a + b) = twiceZMod a + twiceZMod b := by
  rw [twiceZMod_def, twiceZMod_def, twiceZMod_def, ZMod.val_add]; norm_cast
  rw [ZMod.natCast_eq_natCast_iff', ← Nat.mul_add 2 a.val b.val, Nat.mul_mod_mul_left,
    Nat.mul_mod_mul_left, Nat.mod_mod]

/-- `twiceZMod` preserves negation when `m ≠ 0`. -/
theorem twiceZMod_neg {m : ℕ} [NeZero m] (a : ZMod m) : twiceZMod (-a) = -twiceZMod a :=
  eq_neg_of_add_eq_zero_left (by rw [← twiceZMod_add, neg_add_cancel, twiceZMod_zero])

/-- `twiceZMod` preserves subtraction when `m ≠ 0`. -/
theorem twiceZMod_sub {m : ℕ} [NeZero m] (a b : ZMod m) :
    twiceZMod (a - b) = twiceZMod a - twiceZMod b := by
  rw [sub_eq_add_neg, twiceZMod_add, twiceZMod_neg, ← sub_eq_add_neg]

/-- Twice the circular distance from a half-integer center `c2 : ZMod (2 * m)` to `t : ZMod m`. -/
def circDist2 {m : ℕ} (c2 : ZMod (2 * m)) (t : ZMod m) : ℕ :=
  min (twiceZMod t - c2).val (c2 - twiceZMod t).val

theorem circDist2_def {m : ℕ} (c2 : ZMod (2 * m)) (t : ZMod m) :
    circDist2 c2 t = min (twiceZMod t - c2).val (c2 - twiceZMod t).val := rfl

/-- Circular distance `d_c(t) = min_{k ∈ ℤ} |t - c + k m|` for `c2 = 2c ∈ ZMod (2 * m)`. -/
noncomputable def circDist {m : ℕ} (c2 : ZMod (2 * m)) (t : ZMod m) : ℝ := (circDist2 c2 t : ℝ) / 2

theorem circDist_def {m : ℕ} (c2 : ZMod (2 * m)) (t : ZMod m) :
    circDist c2 t = (circDist2 c2 t : ℝ) / 2 := rfl

@[simp, grind =] theorem circDist2_neg {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (t : ZMod m) :
    circDist2 (-c2) (-t) = circDist2 c2 t := by
  rw [circDist2_def, circDist2_def, twiceZMod_neg, min_comm,
    show -twiceZMod t - -c2 = c2 - twiceZMod t by ring,
    show -c2 - -twiceZMod t = twiceZMod t - c2 by ring]

@[simp, grind =] theorem circDist2_add_right {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (t a : ZMod m) :
    circDist2 (c2 + twiceZMod a) (t + a) = circDist2 c2 t := by
  rw [circDist2_def, circDist2_def, twiceZMod_add,
    show twiceZMod t + twiceZMod a - (c2 + twiceZMod a) = twiceZMod t - c2 by ring,
    show c2 + twiceZMod a - (twiceZMod t + twiceZMod a) = c2 - twiceZMod t by ring]

@[simp, grind =] theorem circDist2_sub_right {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (t a : ZMod m) :
    circDist2 (c2 - twiceZMod a) (t - a) = circDist2 c2 t := by
  simpa [sub_eq_add_neg, twiceZMod_neg] using circDist2_add_right c2 t (-a)

/-- Twice the circular distance is always at most `m`. -/
theorem circDist2_le {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (t : ZMod m) :
    circDist2 c2 t ≤ m := by
  have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
  rw [circDist2_def]
  set x : ZMod (2 * m) := twiceZMod t - c2
  rw [show c2 - twiceZMod t = -x by ring, ZMod.neg_val]
  split_ifs with hx
  · simp [hx]
  · have hlt : x.val < 2 * m := ZMod.val_lt x; omega

/-- Twice the circular distance has the same parity as `c2.val`. -/
theorem circDist2_mod_two {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (t : ZMod m) :
    circDist2 c2 t % 2 = c2.val % 2 := by
  have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
  have hsub (a b : ZMod (2 * m)) : (a - b).val % 2 = (a.val + b.val) % 2 := by
    rw [sub_eq_add_neg, ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m), ZMod.neg_val]
    have hlt : b.val < 2 * m := ZMod.val_lt b
    by_cases hb : b = 0
    · simp [hb]
    · simp [hb]; omega
  have h2t : (twiceZMod t).val % 2 = 0 := by
    rw [twiceZMod_def, ZMod.val_natCast,
      Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) zero_lt_two)]
    omega
  rw [circDist2_def]
  rcases min_cases (twiceZMod t - c2).val (c2 - twiceZMod t).val with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;>
    · rw [hmin, hsub]; omega

/-- Circular distance is bounded by `m / 2`. -/
theorem circDist_le {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (t : ZMod m) :
    circDist c2 t ≤ (m : ℝ) / 2 := by
  rw [circDist_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (circDist2_le c2 t)) (by norm_num)

private lemma circDist2_eq_of_nat_sub_lt {m : ℕ} [NeZero m] {c2 : ZMod (2 * m)} {t : ZMod m}
    (d : ℕ) (hd : d < 2 * m)
    (h : twiceZMod t - c2 = (d : ZMod (2 * m)) ∨ c2 - twiceZMod t = (d : ZMod (2 * m))) :
    circDist2 c2 t = min d (2 * m - d) := by
  have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
  have hval : ∀ x : ZMod (2 * m), x = (d : ZMod (2 * m)) →
      min x.val (-x).val = min d (2 * m - d) := by
    intro x rfl
    have hxd : ((d : ZMod (2 * m))).val = d := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd]
    rw [ZMod.neg_val, hxd]
    by_cases hz : (d : ZMod (2 * m)) = 0
    · have hd0 : d = 0 := by rw [← hxd, hz, ZMod.val_zero]
      simp [hd0]
    · simp [hz]
  rw [circDist2_def]
  rcases h with h1 | h2
  · rw [show c2 - twiceZMod t = -(twiceZMod t - c2) by ring]; exact hval _ h1
  · rw [show twiceZMod t - c2 = -(c2 - twiceZMod t) by ring, min_comm]; exact hval _ h2

/-- `f : ZMod m → ℝ` is circularly symmetrically decreasing about `c2 : ZMod (2 * m)` if `f` is
nonincreasing in `circDist2 c2` (hence constant on circles of equal `circDist2 c2`). -/
def IsCircSymDec {m : ℕ} (c2 : ZMod (2 * m)) (f : ZMod m → ℝ) : Prop :=
  ∀ p q : ZMod m, circDist2 c2 p ≤ circDist2 c2 q → f q ≤ f p

theorem isCircSymDec_def {m : ℕ} (c2 : ZMod (2 * m)) (f : ZMod m → ℝ) :
    IsCircSymDec c2 f ↔ ∀ p q : ZMod m, circDist2 c2 p ≤ circDist2 c2 q → f q ≤ f p := Iff.rfl

@[simp, grind =]
theorem isCircSymDec_iff {m : ℕ} (c2 : ZMod (2 * m)) (f : ZMod m → ℝ) :
    IsCircSymDec c2 f ↔ ∀ p q : ZMod m, circDist2 c2 p ≤ circDist2 c2 q → f q ≤ f p := Iff.rfl

/-- Circularly symmetrically decreasing functions take equal values at equal circular distances. -/
theorem IsCircSymDec.eq_of_circDist2_eq {m : ℕ} {c2 : ZMod (2 * m)} {f : ZMod m → ℝ}
    (hf : IsCircSymDec c2 f) {p q : ZMod m} (h : circDist2 c2 p = circDist2 c2 q) : f p = f q :=
  le_antisymm (hf q p h.ge) (hf p q h.le)

/-- Circularly symmetrically decreasing functions are nonincreasing in `circDist2`. -/
theorem IsCircSymDec.antitone_circDist2 {m : ℕ} {c2 : ZMod (2 * m)} {f : ZMod m → ℝ}
    (hf : IsCircSymDec c2 f) {p q : ZMod m} (h : circDist2 c2 p ≤ circDist2 c2 q) : f q ≤ f p :=
  hf p q h

/-- Constant functions are circularly symmetrically decreasing about any center. -/
theorem isCircSymDec_const {m : ℕ} (c2 : ZMod (2 * m)) (a : ℝ) : IsCircSymDec c2 (fun _ ↦ a) :=
  fun _ _ _ ↦ le_rfl

/-- Pointwise addition preserves `IsCircSymDec` with the same center. -/
theorem IsCircSymDec.add {m : ℕ} {c2 : ZMod (2 * m)} {f g : ZMod m → ℝ}
    (hf : IsCircSymDec c2 f) (hg : IsCircSymDec c2 g) : IsCircSymDec c2 (f + g) :=
  fun p q hpq ↦ add_le_add (hf p q hpq) (hg p q hpq)

/-- Nonnegative scalar multiplication preserves `IsCircSymDec`. -/
theorem IsCircSymDec.smul {m : ℕ} {c2 : ZMod (2 * m)} {f : ZMod m → ℝ}
    (hf : IsCircSymDec c2 f) {a : ℝ} (ha : 0 ≤ a) : IsCircSymDec c2 (a • f) :=
  fun p q hpq ↦ mul_le_mul_of_nonneg_left (hf p q hpq) ha

/-- Finite sums preserve `IsCircSymDec` with the same center. -/
theorem isCircSymDec_sum {m : ℕ} {ι : Type*} (s : Finset ι) {c2 : ZMod (2 * m)}
    {F : ι → ZMod m → ℝ} (hF : ∀ i ∈ s, IsCircSymDec c2 (F i)) :
    IsCircSymDec c2 (∑ i ∈ s, F i) := fun p q hpq ↦ by
  simp only [Finset.sum_apply]; exact Finset.sum_le_sum fun i hi ↦ hF i hi p q hpq

/-- Postcomposing `circDist2 c2` with an antitone function yields `IsCircSymDec c2`. -/
theorem isCircSymDec_comp_antitone {m : ℕ} (c2 : ZMod (2 * m)) {g : ℕ → ℝ} (hg : Antitone g) :
    IsCircSymDec c2 (fun t ↦ g (circDist2 c2 t)) := fun _ _ hpq ↦ hg hpq

/-- Translating a function by `a` shifts its center of circular symmetry by `twiceZMod a`. -/
theorem IsCircSymDec.translate_sub {m : ℕ} [NeZero m] {c2 : ZMod (2 * m)} {f : ZMod m → ℝ}
    (hf : IsCircSymDec c2 f) (a : ZMod m) :
    IsCircSymDec (c2 + twiceZMod a) (fun t ↦ f (t - a)) := fun p q hpq ↦ by
  apply hf (p - a) (q - a)
  rwa [← circDist2_add_right c2 (p - a) a, ← circDist2_add_right c2 (q - a) a,
    sub_add_cancel, sub_add_cancel]

/-- Closed circular ball `{t : ZMod m | circDist2 c2 t ≤ d}`. -/
def distBall {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (d : ℕ) : Finset (ZMod m) :=
  Finset.univ.filter fun t : ZMod m ↦ circDist2 c2 t ≤ d

theorem distBall_def {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (d : ℕ) :
    distBall c2 d = Finset.univ.filter fun t : ZMod m ↦ circDist2 c2 t ≤ d := rfl

@[simp, grind =]
theorem mem_distBall_iff {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (d : ℕ) (t : ZMod m) :
    t ∈ distBall c2 d ↔ circDist2 c2 t ≤ d := by simp [distBall_def]

private lemma distBall_structure {m : ℕ} [NeZero m] (c2 : ZMod (2 * m)) (d : ℕ) :
    distBall c2 d = ∅ ∨ distBall c2 d = Finset.univ ∨
      ∃ (len : ℕ) (σ : ZMod m), 1 ≤ len ∧ len < m ∧
        distBall c2 d = circularArc len σ ∧
        twiceZMod σ + ((len - 1 : ℕ) : ZMod (2 * m)) = c2 := by
  have : NeZero (2 * m) := ⟨by simp [NeZero.ne m]⟩
  set p : ℕ := c2.val % 2; set mid : ℕ := c2.val / 2
  have hc2_lt : c2.val < 2 * m := ZMod.val_lt c2
  have hc2_cast : ((2 * mid + p : ℕ) : ZMod (2 * m)) = c2 := by
    rw [show 2 * mid + p = c2.val by omega, ZMod.natCast_zmod_val]
  by_cases hdp : d < p
  · left; ext t; simp only [mem_distBall_iff, Finset.notMem_empty, iff_false, not_le]
    have := circDist2_mod_two c2 t; omega
  right
  set k : ℕ := (d - p) / 2; set len : ℕ := 2 * k + 1 + p; set σ : ZMod m := (mid : ZMod m) - k
  have hcenter : twiceZMod σ + ((len - 1 : ℕ) : ZMod (2 * m)) = c2 := by
    rw [show len - 1 = 2 * k + p by omega, twiceZMod_sub, twiceZMod_natCast, twiceZMod_natCast,
      ← hc2_cast]; push_cast; ring
  rcases le_or_gt m len with hmlen | hlenm
  · left; ext t; simp only [mem_distBall_iff, Finset.mem_univ, iff_true]
    have := circDist2_le c2 t; have := circDist2_mod_two c2 t; omega
  right; refine ⟨len, σ, by omega, hlenm, ?_, hcenter⟩; ext t
  rw [mem_distBall_iff, mem_circularArc_iff]
  have hdiff (j : ℕ) : twiceZMod (σ + (j : ZMod m)) - c2 =
      ((2 * j : ℕ) : ZMod (2 * m)) - ((2 * k + p : ℕ) : ZMod (2 * m)) := by
    rw [twiceZMod_add, ← hcenter, show len - 1 = 2 * k + p by omega, twiceZMod_natCast]; ring
  constructor
  · intro hcd; set j : ℕ := (t - σ).val; have hj_lt : j < m := ZMod.val_lt (t - σ)
    have ht_eq : t = σ + (j : ZMod m) := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
    by_cases hjlen : j < len
    · exact ⟨j, hjlen, ht_eq⟩
    · exfalso; have hge : 2 * k + p ≤ 2 * j := by omega
      rw [circDist2_eq_of_nat_sub_lt (c2 := c2) (t := t) (2 * j - (2 * k + p)) (by omega)
        (Or.inl (by conv_lhs => rw [ht_eq, hdiff j, ← Nat.cast_sub hge]))] at hcd
      omega
  · rintro ⟨j, hj, rfl⟩
    by_cases hge : 2 * k + p ≤ 2 * j
    · rw [circDist2_eq_of_nat_sub_lt (c2 := c2) (t := σ + (j : ZMod m)) (2 * j - (2 * k + p))
        (by omega) (Or.inl (by rw [hdiff j, ← Nat.cast_sub hge]))]
      exact (min_le_left _ _).trans (by omega)
    · have hle : 2 * j ≤ 2 * k + p := Nat.le_of_not_ge hge
      rw [circDist2_eq_of_nat_sub_lt (c2 := c2) (t := σ + (j : ZMod m)) ((2 * k + p) - 2 * j)
        (by omega) (Or.inr (by rw [show c2 - twiceZMod (σ + (j : ZMod m)) =
          -(twiceZMod (σ + (j : ZMod m)) - c2) by ring, hdiff j, neg_sub, ← Nat.cast_sub hle]))]
      exact (min_le_left _ _).trans (by omega)

private lemma card_inter_circularArc_zero {m r s : ℕ} (hr : r ≤ m) (hs : s ≤ m)
    {k : ℕ} (hk : k < m) :
    (circularArc s (0 : ZMod m) ∩ circularArc r (k : ZMod m)).card =
      (min s (k + r) - min s k) + min s (k + r - m) := by
  let A : Finset ℕ := Finset.Ico k (min s (k + r))
  let B : Finset ℕ := Finset.range (min s (k + r - m))
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    rw [Finset.mem_Ico] at hxA; rw [Finset.mem_range] at hxB; omega
  have hbij : (A ∪ B).card = (circularArc s (0 : ZMod m) ∩ circularArc r (k : ZMod m)).card := by
    refine Finset.card_bij (fun x _ ↦ (x : ZMod m)) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx
      rw [Finset.mem_inter, mem_circularArc_iff, mem_circularArc_iff]
      rcases hx with ⟨hxk, _⟩ | hxb
      · exact ⟨⟨x, by omega, by simp⟩,
          ⟨x - k, by omega, by rw [← Nat.cast_add, Nat.add_sub_of_le hxk]⟩⟩
      · exact ⟨⟨x, by omega, by simp⟩, ⟨x + m - k, by omega, by rw [← Nat.cast_add,
          Nat.add_sub_of_le (by omega), Nat.cast_add, ZMod.natCast_self, add_zero]⟩⟩
    · intro x hx y hy hxy; rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_range] at hx hy
      rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at hxy
    · intro z hz; rw [Finset.mem_inter, mem_circularArc_iff, mem_circularArc_iff] at hz
      rcases hz with ⟨⟨x, hxs, rfl⟩, ⟨j, hjr, heq⟩⟩; simp only [zero_add] at heq
      have heq' : (x : ZMod m) = ((k + j : ℕ) : ZMod m) := by simpa using heq
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hxs.trans_le hs)] at heq'
      by_cases hkj : k + j < m
      · rw [Nat.mod_eq_of_lt hkj] at heq'
        exact ⟨x, Finset.mem_union_left B (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by simp⟩
      · have hmod : (k + j) % m = k + j - m := by
          conv_lhs => rw [show k + j = (k + j - m) + m by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at heq'
        exact ⟨x, Finset.mem_union_right A (Finset.mem_range.mpr (by omega)), by simp⟩
  rw [← hbij, Finset.card_union_of_disjoint hdisj, Nat.card_Ico, Finset.card_range]; congr 1; omega

private lemma coverage_circularArc_zero_eq_stdSteepTrapezoid {m : ℕ} [NeZero m] {r s : ℕ}
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s ≤ m) (u : ZMod m) :
    coverage r (circularArc s 0) (u + ((r - 1 : ℕ) : ZMod m)) =
      stdSteepTrapezoid m (max 0 ((s : ℤ) + r - m)) (min s r) (s - r + 1) u := by
  have hw : windowSet r (u + ((r - 1 : ℕ) : ZMod m)) = circularArc r u := by
    ext x; rw [mem_windowSet_iff, mem_circularArc_iff]
    constructor <;> rintro ⟨j, hj, rfl⟩ <;> exact ⟨r - 1 - j, by omega, by
      rw [Nat.cast_sub (by omega : j ≤ r - 1), Nat.cast_sub hr1]; ring⟩
  have hcov : coverage r (circularArc s 0) (u + ((r - 1 : ℕ) : ZMod m)) =
      (((min s (u.val + r) - min s u.val) + min s (u.val + r - m) : ℕ) : ℤ) := by
    rw [coverage_def, hw]; conv_lhs => rw [← ZMod.natCast_zmod_val u]
    rw [card_inter_circularArc_zero (hrs.trans hsm) hsm (ZMod.val_lt u)]
  rw [hcov, stdSteepTrapezoid_def]
  set k : ℕ := u.val; have hk : k < m := ZMod.val_lt u
  rw [show (min (s : ℤ) r - max 0 ((s : ℤ) + r - m)).toNat = min r (m - s) by omega]
  split_ifs <;> omega

private lemma stdSteepTrapezoid_eq_circDist2 {m : ℕ} [NeZero m] {μ M : ℤ} {H L : ℕ}
    (hH : 1 ≤ H) (hL : 1 ≤ L) (hμM : μ ≤ M)
    (hm : H + L + 2 * ((M - μ).toNat - 1) = m) (u : ZMod m) :
    stdSteepTrapezoid m μ M H u =
      max μ (M - ((circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u - (H - 1)) / 2 : ℕ)) := by
  set Δ : ℕ := (M - μ).toNat; set k : ℕ := u.val; have hk : k < m := ZMod.val_lt u
  have hdist_ge (hge : H - 1 ≤ 2 * k) : circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u =
      min (2 * k - (H - 1)) (2 * m - (2 * k - (H - 1))) :=
    circDist2_eq_of_nat_sub_lt (2 * k - (H - 1)) (by omega)
      (Or.inl (by rw [twiceZMod_def, ← Nat.cast_sub hge]))
  have hdist_lt (hlt : 2 * k ≤ H - 1) :
      circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u = H - 1 - 2 * k := by
    rw [circDist2_eq_of_nat_sub_lt (H - 1 - 2 * k) (by omega)
      (Or.inr (by rw [twiceZMod_def, ← Nat.cast_sub hlt]))]; exact min_eq_left (by omega)
  rw [stdSteepTrapezoid_def]
  change (if k < H then M else if k < H + (Δ - 1) then M - ((k - H + 1 : ℕ) : ℤ)
    else if k + (Δ - 1) < m then μ else M - ((m - k : ℕ) : ℤ)) =
      max μ (M - ((circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u - (H - 1)) / 2 : ℕ))
  split_ifs with h1 h2 h3
  · have hle : circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u ≤ H - 1 := by
      rcases le_or_gt (H - 1) (2 * k) with hge | hlt
      · exact (hdist_ge hge).symm ▸ (min_le_left _ _).trans (by omega)
      · exact (hdist_lt hlt.le).symm ▸ (by omega)
    rw [Nat.sub_eq_zero_of_le hle]; simp [hμM]
  · rw [show circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u = 2 * k - (H - 1) from
      (hdist_ge (by omega)).trans (min_eq_left (by omega)),
      show (2 * k - (H - 1) - (H - 1)) / 2 = k - H + 1 by omega]; omega
  · have hcd_ge : (H - 1) + 2 * Δ ≤ circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u := by
      rw [hdist_ge (by omega)]; exact le_min (by omega) (by omega)
    omega
  · rw [show circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u = 2 * m - (2 * k - (H - 1)) from
      (hdist_ge (by omega)).trans (min_eq_right (by omega)),
      show (2 * m - (2 * k - (H - 1)) - (H - 1)) / 2 = m - k by omega]; omega

private lemma isCircSymDec_coverage_circularArc_of_le {m : ℕ} [NeZero m] {r s : ℕ}
    (hr1 : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m) :
    IsCircSymDec ((r + s - 2 : ℕ) : ZMod (2 * m))
      (fun t ↦ (coverage r (circularArc s 0) t : ℝ)) := by
  let μ : ℤ := max 0 ((s : ℤ) + r - m); let M : ℤ := min s r
  let H : ℕ := s - r + 1; let L : ℕ := (m - (s : ℤ) - r).natAbs + 1
  have hm : H + L + 2 * ((M - μ).toNat - 1) = m := by dsimp [H, L, M, μ]; omega
  let g : ℕ → ℝ := fun d ↦ ((max μ (M - ((d - (H - 1)) / 2 : ℕ)) : ℤ) : ℝ)
  have hg : Antitone g := fun d₁ d₂ hd ↦ by
    dsimp [g]; norm_cast
    have hdiv := Nat.div_le_div_right (c := 2) (Nat.sub_le_sub_right hd (H - 1))
    omega
  have hstd : IsCircSymDec ((H - 1 : ℕ) : ZMod (2 * m))
      (fun u ↦ (stdSteepTrapezoid m μ M H u : ℝ)) := by
    have heq : (fun u : ZMod m ↦ (stdSteepTrapezoid m μ M H u : ℝ)) =
        fun u ↦ g (circDist2 ((H - 1 : ℕ) : ZMod (2 * m)) u) := by
      ext u; rw [stdSteepTrapezoid_eq_circDist2 (by omega) (by omega) (by omega) hm u]
    rw [heq]; exact isCircSymDec_comp_antitone ((H - 1 : ℕ) : ZMod (2 * m)) hg
  have hshift := hstd.translate_sub ((r - 1 : ℕ) : ZMod m)
  rw [twiceZMod_natCast, ← Nat.cast_add, show H - 1 + 2 * (r - 1) = r + s - 2 by omega] at hshift
  convert hshift using 1
  ext t
  conv_lhs => rw [show t = (t - ((r - 1 : ℕ) : ZMod m)) + ((r - 1 : ℕ) : ZMod m) by ring]
  rw [coverage_circularArc_zero_eq_stdSteepTrapezoid hr1 hrs hsm.le]

/-- Circular symmetry of `coverage r (circularArc s 0)` about `(r + s - 2) / 2`. -/
theorem isCircSymDec_coverage_circularArc_zero {m : ℕ} [NeZero m] {r s : ℕ}
    (hr1 : 1 ≤ r) (hrm : r < m) (hs1 : 1 ≤ s) (hsm : s < m) :
    IsCircSymDec ((r + s - 2 : ℕ) : ZMod (2 * m))
      (fun t ↦ (coverage r (circularArc s 0) t : ℝ)) := by
  rcases le_or_gt r s with hrs | hsr
  · exact isCircSymDec_coverage_circularArc_of_le hr1 hrs hsm
  · have hswap : (fun t : ZMod m ↦ (coverage r (circularArc s 0) t : ℝ)) =
        fun t : ZMod m ↦ (coverage s (circularArc r 0) t : ℝ) := by
      ext t; rw [coverage_eq_circConv, coverage_eq_circConv, circConv_comm]
    rw [hswap, add_comm r s]; exact isCircSymDec_coverage_circularArc_of_le hs1 hsr.le hrm

private lemma coverage_circularArc_shift {m : ℕ} [NeZero m] (r s : ℕ) (σ t : ZMod m) :
    coverage r (circularArc s σ) t = coverage r (circularArc s 0) (t - σ) := by
  rw [coverage_eq_circConv, coverage_eq_circConv, circConv_apply, circConv_apply]
  have hbij := (Equiv.sum_comp (Equiv.addLeft σ) (fun u ↦ (setInd (circularArc s σ) u : ℤ) *
    (setInd (circularArc r 0) (t - u) : ℤ))).symm
  rw [hbij]; refine Finset.sum_congr rfl fun u _ ↦ ?_
  have ha_mem : σ + u ∈ circularArc s σ ↔ u ∈ circularArc s 0 := by
    simp only [mem_circularArc_iff, zero_add]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, add_left_cancel h⟩, fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by rw [h]⟩⟩
  simp only [Equiv.coe_addLeft, setInd_apply, ha_mem, show t - (σ + u) = t - σ - u by ring]

private lemma circConv_setInd_circularArc_eq {m : ℕ} [NeZero m] (a b : ℕ) (σA σB t : ZMod m) :
    CyclicProduct.circConv (fun u ↦ (setInd (circularArc a σA) u : ℝ))
      (fun u ↦ (setInd (circularArc b σB) u : ℝ)) t =
      (coverage b (circularArc a 0) (t - (σA + σB)) : ℝ) := by
  rw [show t - (σA + σB) = t - σB - σA by ring, ← coverage_circularArc_shift b a σA (t - σB),
    coverage_eq_circConv, circConv_int_cast, circConv_apply, circConv_apply]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hb_mem : t - u ∈ circularArc b σB ↔ t - σB - u ∈ circularArc b 0 := by
    simp only [mem_circularArc_iff, zero_add]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linear_combination h⟩,
      fun ⟨j, hj, h⟩ ↦ ⟨j, hj, by linear_combination h⟩⟩
  simp only [setInd_apply, hb_mem]; split_ifs <;> norm_num

private lemma circConv_setInd_univ_left {m : ℕ} [NeZero m] (h : ZMod m → ℝ) (c : ZMod (2 * m)) :
    IsCircSymDec c (CyclicProduct.circConv (fun t ↦ (setInd Finset.univ t : ℝ)) h) := by
  rw [show CyclicProduct.circConv (fun t ↦ (setInd Finset.univ t : ℝ)) h =
      fun _ ↦ ∑ v : ZMod m, h v from funext fun t ↦ by
    rw [circConv_apply]; simp only [setInd_apply, Finset.mem_univ, ↓reduceIte, one_mul]
    exact Equiv.sum_comp (Equiv.subLeft t) h]
  exact isCircSymDec_const c _

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (L : ℕ → ℝ) :
    ∑ d ∈ Finset.Ico a b, (L d - L (d + 1)) = L a - L b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hle ih => rw [Finset.sum_Ico_succ_top hle, ih]; ring

private lemma isCircSymDec_decomp {m : ℕ} [NeZero m] {c : ZMod (2 * m)} {f : ZMod m → ℝ}
    (hf : IsCircSymDec c f) (hf0 : ∀ t, 0 ≤ f t) :
    ∃ (c₀ : ℝ) (Dmax : ℕ) (w : ℕ → ℝ),
      0 ≤ c₀ ∧ (∀ d ∈ Finset.range Dmax, 0 ≤ w d) ∧
      (∀ d ∈ Finset.range Dmax,
        distBall c d = ∅ ∨
          ∃ (len : ℕ) (σ : ZMod m), 1 ≤ len ∧ len < m ∧
            distBall c d = circularArc len σ ∧
            twiceZMod σ + ((len - 1 : ℕ) : ZMod (2 * m)) = c) ∧
      f = c₀ • (fun t ↦ (setInd (Finset.univ : Finset (ZMod m)) t : ℝ)) +
        ∑ d ∈ Finset.range Dmax, w d • (fun t ↦ (setInd (distBall c d) t : ℝ)) := by
  classical
  obtain ⟨tmax, _, htmax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (ZMod m)) (circDist2 c) Finset.univ_nonempty
  set Dmax : ℕ := circDist2 c tmax
  let U : ℕ → Finset (ZMod m) := fun d ↦ Finset.univ.filter fun u ↦ d ≤ circDist2 c u
  let L : ℕ → ℝ := fun d ↦ if h : (U d).Nonempty then (U d).sup' h f else 0
  have hUne (d : ℕ) (hd : d ≤ Dmax) : (U d).Nonempty :=
    ⟨tmax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd⟩⟩
  have hL_eval (t : ZMod m) : L (circDist2 c t) = f t := by
    have hne : (U (circDist2 c t)).Nonempty :=
      ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
    rw [show L (circDist2 c t) = (U (circDist2 c t)).sup' hne f by simp [L, hne]]
    refine le_antisymm ?_ (Finset.le_sup' (s := U (circDist2 c t)) f
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩))
    rw [Finset.sup'_le_iff]; exact fun u hu ↦ hf.antitone_circDist2 (Finset.mem_filter.mp hu).2
  have hL_anti (d : ℕ) (hd : d < Dmax) : L (d + 1) ≤ L d := by
    have hne1 := hUne (d + 1) hd; have hne0 := hUne d hd.le
    simp only [L, hne1, ↓reduceDIte, hne0, Finset.sup'_le_iff]
    exact fun u hu ↦ Finset.le_sup' (s := U d) f
      (by simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢; omega)
  refine ⟨f tmax, Dmax, fun d ↦ L d - L (d + 1), hf0 tmax,
    fun d hd ↦ sub_nonneg.mpr (hL_anti d (Finset.mem_range.mp hd)), ?_, ?_⟩
  · intro d hd; have hd_lt : d < Dmax := Finset.mem_range.mp hd
    rcases distBall_structure c d with hEmpty | hUniv | hArc
    · exact Or.inl hEmpty
    · exact absurd ((mem_distBall_iff c d tmax).mp (hUniv ▸ Finset.mem_univ tmax)) (by omega)
    · exact Or.inr hArc
  · ext t; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    have hset : (Finset.range Dmax).filter (fun d ↦ t ∈ distBall c d) =
        Finset.Ico (circDist2 c t) Dmax := by
      ext d; simp only [Finset.mem_filter, Finset.mem_range, mem_distBall_iff, Finset.mem_Ico]
      omega
    have hsum : (∑ d ∈ Finset.range Dmax, (L d - L (d + 1)) * (setInd (distBall c d) t : ℝ)) =
        L (circDist2 c t) - L Dmax := by
      simp_rw [show ∀ d, (L d - L (d + 1)) * (setInd (distBall c d) t : ℝ) =
          if t ∈ distBall c d then L d - L (d + 1) else 0 from fun d ↦ by
        rw [setInd_apply]; split_ifs <;> ring, ← Finset.sum_filter, hset]
      exact sum_Ico_sub_succ (htmax t (Finset.mem_univ t)) L
    have huniv : (setInd (Finset.univ : Finset (ZMod m)) t : ℝ) = 1 := by simp [setInd_apply]
    rw [huniv, mul_one, hsum, hL_eval t, show L Dmax = f tmax from hL_eval tmax]; ring

private lemma circConv_sum_left {m : ℕ} [NeZero m] (s : Finset ℕ) (F : ℕ → ZMod m → ℝ)
    (g : ZMod m → ℝ) :
    CyclicProduct.circConv (∑ i ∈ s, F i) g = ∑ i ∈ s, CyclicProduct.circConv (F i) g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, circConv_add_left, ih, Finset.sum_insert ha]

/-- **Convolution preserves circular symmetry**. -/
theorem IsCircSymDec.circConv {m : ℕ} [NeZero m] {c_f c_h : ZMod (2 * m)} {f h : ZMod m → ℝ}
    (hf0 : ∀ t, 0 ≤ f t) (hh0 : ∀ t, 0 ≤ h t)
    (hf : IsCircSymDec c_f f) (hh : IsCircSymDec c_h h) :
    IsCircSymDec (c_f + c_h) (CyclicProduct.circConv f h) := by
  obtain ⟨c₀, Df, wf, hc₀, hwf, hAf, hf_fun⟩ := isCircSymDec_decomp hf hf0
  obtain ⟨d₀, Dh, wh, hd₀, hwh, hCh, hh_fun⟩ := isCircSymDec_decomp hh hh0
  have hsum_right (s : Finset ℕ) (g : ZMod m → ℝ) (G : ℕ → ZMod m → ℝ) :
      CyclicProduct.circConv g (∑ j ∈ s, G j) = ∑ j ∈ s, CyclicProduct.circConv g (G j) := by
    rw [circConv_comm, circConv_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ circConv_comm _ _
  have hconv_eq : CyclicProduct.circConv f h =
      c₀ • CyclicProduct.circConv (fun t ↦ (setInd (Finset.univ : Finset (ZMod m)) t : ℝ)) h +
        ∑ i ∈ Finset.range Df, wf i • (d₀ •
          CyclicProduct.circConv (fun t ↦ (setInd (distBall c_f i) t : ℝ))
            (fun t ↦ (setInd (Finset.univ : Finset (ZMod m)) t : ℝ)) +
          ∑ j ∈ Finset.range Dh, wh j •
            CyclicProduct.circConv (fun t ↦ (setInd (distBall c_f i) t : ℝ))
              (fun t ↦ (setInd (distBall c_h j) t : ℝ))) := by
    conv_lhs => rw [hf_fun]
    rw [circConv_add_left, circConv_smul_left, circConv_sum_left]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [circConv_smul_left]; congr 1
    conv_lhs => rw [hh_fun]
    rw [circConv_add_right, circConv_smul_right, hsum_right]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ circConv_smul_right _ _ _
  have hR (g : ZMod m → ℝ) :
      IsCircSymDec (c_f + c_h) (CyclicProduct.circConv g fun t ↦ (setInd Finset.univ t : ℝ)) := by
    rw [circConv_comm]; exact circConv_setInd_univ_left g (c_f + c_h)
  rw [hconv_eq]
  refine IsCircSymDec.add ((circConv_setInd_univ_left h (c_f + c_h)).smul hc₀)
    (isCircSymDec_sum _ fun i hi ↦ (IsCircSymDec.smul (IsCircSymDec.add ((hR _).smul hd₀)
      (isCircSymDec_sum _ fun j hj ↦ (IsCircSymDec.smul ?_ (hwh j hj)))) (hwf i hi)))
  rcases hAf i hi with hA_empty | ⟨a, σA, ha1, ham, hA_arc, rfl⟩
  · rw [hA_empty, show (fun t ↦ (setInd (∅ : Finset (ZMod m)) t : ℝ)) = 0 by
      ext; simp [setInd_apply], circConv_zero_left]
    exact isCircSymDec_const _ 0
  · rcases hCh j hj with hC_empty | ⟨b, σB, hb1, hbm, hC_arc, rfl⟩
    · rw [hC_empty, show (fun t ↦ (setInd (∅ : Finset (ZMod m)) t : ℝ)) = 0 by
        ext; simp [setInd_apply], circConv_zero_right]
      exact isCircSymDec_const _ 0
    · rw [hA_arc, hC_arc, show CyclicProduct.circConv (fun t ↦ (setInd (circularArc a σA) t : ℝ))
          (fun t ↦ (setInd (circularArc b σB) t : ℝ)) =
          fun t ↦ (coverage b (circularArc a 0) (t - (σA + σB)) : ℝ) from
        funext (circConv_setInd_circularArc_eq a b σA σB)]
      have hshift :=
        (isCircSymDec_coverage_circularArc_zero hb1 hbm ha1 ham).translate_sub (σA + σB)
      have hcenter : ((b + a - 2 : ℕ) : ZMod (2 * m)) + twiceZMod (σA + σB) =
          (twiceZMod σA + ((a - 1 : ℕ) : ZMod (2 * m))) +
            (twiceZMod σB + ((b - 1 : ℕ) : ZMod (2 * m))) := by
        rw [twiceZMod_add, show b + a - 2 = (a - 1) + (b - 1) by omega]; push_cast; ring
      rwa [hcenter] at hshift

end CircularSymmetry

/-! ### 3. Comonotonicity -/

section Comonotonicity

/-- The comonotone `s`-arc `I = {σ, ..., σ + s - 1}` with `σ = -⌊(r + s - 1) / 2⌋ mod m`. -/
def comonoArc (m r s : ℕ) : Finset (ZMod m) := circularArc s (-(((r + s - 1) / 2 : ℕ) : ZMod m))

theorem comonoArc_def (m r s : ℕ) :
    comonoArc m r s = circularArc s (-(((r + s - 1) / 2 : ℕ) : ZMod m)) := rfl

private lemma greedyPerm_symm_finEquiv_val {m : ℕ} [NeZero m] (p : ZMod m) :
    (greedyPerm m ((ZMod.finEquiv m).symm p)).val =
      if 2 * p.val < m then 2 * p.val else 2 * (m - 1 - p.val) + 1 := by
  have hfin : (ZMod.finEquiv m).symm p = ⟨p.val, ZMod.val_lt p⟩ := by
    rcases m with _ | n; · exact (NeZero.ne 0 rfl).elim
    exact (ZMod.finEquiv (n + 1)).symm_apply_eq.mpr (by apply ZMod.val_injective; rfl)
  rw [hfin, greedyPerm_def]; split_ifs <;> simp

private lemma circDist2_zero_greedy {m : ℕ} [NeZero m] (p : ZMod m) :
    circDist2 (0 : ZMod (2 * m)) p =
      2 * (((greedyPerm m ((ZMod.finEquiv m).symm p)).val + 1) / 2) := by
  have hk : p.val < m := ZMod.val_lt p
  rw [circDist2_eq_of_nat_sub_lt (2 * p.val) (by omega) (Or.inl (by rw [sub_zero, twiceZMod_def])),
    greedyPerm_symm_finEquiv_val]; split_ifs <;> omega

private lemma circDist2_neg_one_greedy {m : ℕ} [NeZero m] (p : ZMod m) :
    circDist2 (-1 : ZMod (2 * m)) p =
      2 * ((greedyPerm m ((ZMod.finEquiv m).symm p)).val / 2) + 1 := by
  have hk : p.val < m := ZMod.val_lt p
  rw [circDist2_eq_of_nat_sub_lt (2 * p.val + 1) (by omega)
    (Or.inl (by rw [twiceZMod_def]; push_cast; ring)), greedyPerm_symm_finEquiv_val]
  split_ifs <;> omega

private lemma isCircSymDec_zero_or_neg_one_comono {m : ℕ} [NeZero m] {f : ZMod m → ℝ}
    (hf : IsCircSymDec (0 : ZMod (2 * m)) f ∨ IsCircSymDec (-1 : ZMod (2 * m)) f)
    {x : Fin m → ℝ} (hx : Antitone x) :
    (∀ p q : ZMod m, 0 ≤ (f p - f q) * (greedySeq x p - greedySeq x q)) ∧
      (∑ t : ZMod m, f t * greedySeq x t = ∑ i : Fin m, TauCeti.decSort (toFin f) i * x i) := by
  let σ : Fin m ≃ ZMod m := (greedyPerm m).symm.trans (ZMod.finEquiv m).toEquiv
  have hgreed (k : Fin m) : greedyPerm m ((ZMod.finEquiv m).symm (σ k)) = k := by simp [σ]
  have hσ_anti : Antitone (f ∘ σ) := fun i j hij ↦ by
    have hij' : i.val ≤ j.val := hij
    rcases hf with hf0 | hf1
    · exact hf0 (σ i) (σ j)
        (by rw [circDist2_zero_greedy, circDist2_zero_greedy, hgreed, hgreed]; omega)
    · exact hf1 (σ i) (σ j)
        (by rw [circDist2_neg_one_greedy, circDist2_neg_one_greedy, hgreed, hgreed]; omega)
  have hgx (k : Fin m) : greedySeq x (σ k) = x k := by rw [greedySeq_apply]; simp [σ]
  refine ⟨fun p q ↦ ?_, ?_⟩
  · set i : Fin m := σ.symm p; set j : Fin m := σ.symm q
    rw [← σ.apply_symm_apply p, ← σ.apply_symm_apply q, show σ.symm p = i from rfl,
      show σ.symm q = j from rfl, hgx i, hgx j]
    rcases le_total i j with hij | hji
    · exact mul_nonneg (sub_nonneg.mpr (hσ_anti hij)) (sub_nonneg.mpr (hx hij))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hσ_anti hji)) (sub_nonpos.mpr (hx hji))
  · rw [← Equiv.sum_comp σ (fun t ↦ f t * greedySeq x t)]
    have hcomp : f ∘ σ = toFin f ∘ (greedyPerm m).symm := by ext k; simp [σ, toFin_apply]
    rw [show TauCeti.decSort (toFin f) = f ∘ σ by
      rw [← TauCeti.decSort_comp_perm (toFin f) (greedyPerm m).symm, ← hcomp]
      exact TauCeti.decSort_eq_self_of_antitone hσ_anti]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Function.comp_apply, hgx i]

private lemma isCircSymDec_coverage_comonoArc {m r s : ℕ} [NeZero m]
    (hr1 : 1 ≤ r) (hrm : r ≤ m) (hs : s ≤ m) :
    IsCircSymDec (0 : ZMod (2 * m)) (fun t ↦ (coverage r (comonoArc m r s) t : ℝ)) ∨
      IsCircSymDec (-1 : ZMod (2 * m)) (fun t ↦ (coverage r (comonoArc m r s) t : ℝ)) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · left; rw [show (fun t : ZMod m ↦ (coverage r (comonoArc m r 0) t : ℝ)) = fun _ ↦ 0 by
      ext t; simp [comonoArc_def, coverage_def, circularArc_def]]; exact isCircSymDec_const 0 0
  rcases eq_or_lt_of_le hs with hs_eq | hsm
  · left
    have huniv : comonoArc m r s = Finset.univ := by
      ext t; rw [comonoArc_def, mem_circularArc_iff]
      exact ⟨fun _ ↦ Finset.mem_univ t, fun _ ↦ ⟨(t + (((r + s - 1) / 2 : ℕ) : ZMod m)).val,
        by rw [hs_eq]; exact ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩⟩
    rw [show (fun t : ZMod m ↦ (coverage r (comonoArc m r s) t : ℝ)) = fun _ ↦ (r : ℝ) by
      ext t; rw [huniv, coverage_def, Finset.univ_inter, card_windowSet_of_le hrm t]; simp]
    exact isCircSymDec_const 0 r
  rcases eq_or_lt_of_le hrm with hr_eq | hrlt
  · left
    rw [show (fun t : ZMod m ↦ (coverage r (comonoArc m r s) t : ℝ)) = fun _ ↦ (s : ℝ) by
      ext t; rw [coverage_def, hr_eq, windowSet_eq_univ_of_le le_rfl t, Finset.inter_univ,
        comonoArc_def, card_circularArc_of_le hs]; simp]
    exact isCircSymDec_const 0 s
  let σ : ZMod m := -(((r + s - 1) / 2 : ℕ) : ZMod m)
  have hsym := (isCircSymDec_coverage_circularArc_zero hr1 hrlt hs1 hsm).translate_sub σ
  rw [← show (fun t : ZMod m ↦ (coverage r (comonoArc m r s) t : ℝ)) =
      fun t ↦ (coverage r (circularArc s 0) (t - σ) : ℝ) from
    funext fun t ↦ by rw [comonoArc_def, coverage_circularArc_shift]] at hsym
  rcases Nat.mod_two_eq_zero_or_one (r + s) with heven | hodd
  · left; rwa [show ((r + s - 2 : ℕ) : ZMod (2 * m)) + twiceZMod σ = 0 by
      simp only [σ, twiceZMod_neg, twiceZMod_natCast]
      rw [show 2 * ((r + s - 1) / 2) = r + s - 2 by omega]; ring] at hsym
  · right; rwa [show ((r + s - 2 : ℕ) : ZMod (2 * m)) + twiceZMod σ = -1 by
      simp only [σ, twiceZMod_neg, twiceZMod_natCast]
      rw [show 2 * ((r + s - 1) / 2) = r + s - 1 by omega,
        show r + s - 1 = (r + s - 2) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring] at hsym

/-- **Comonotonicity**: `coverage r (comonoArc m r s)` and `greedySeq x`
are comonotone whenever `1 ≤ r ≤ m`, `s ≤ m`, and `Antitone x`. -/
theorem coverage_comonoArc_comono {m r s : ℕ} [NeZero m] (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hs : s ≤ m) {x : Fin m → ℝ} (hx : Antitone x) (p q : ZMod m) :
    0 ≤ ((coverage r (comonoArc m r s) p : ℝ) - (coverage r (comonoArc m r s) q : ℝ)) *
      (greedySeq x p - greedySeq x q) :=
  (isCircSymDec_zero_or_neg_one_comono (isCircSymDec_coverage_comonoArc hr1 hrm hs) hx).1 p q

/-- Inner product identity:
`∑ t, c_I(t) x^G_t = ∑ i, (c_I)_i^↓ x_i`. -/
theorem sum_coverage_comonoArc_greedySeq {m r s : ℕ} [NeZero m] (hr1 : 1 ≤ r) (hrm : r ≤ m)
    (hs : s ≤ m) {x : Fin m → ℝ} (hx : Antitone x) :
    ∑ t : ZMod m, (coverage r (comonoArc m r s) t : ℝ) * greedySeq x t =
      ∑ i : Fin m, TauCeti.decSort (toFin (fun t ↦ (coverage r (comonoArc m r s) t : ℝ))) i * x i :=
  (isCircSymDec_zero_or_neg_one_comono (isCircSymDec_coverage_comonoArc hr1 hrm hs) hx).2

/-- Decreasing-rearrangement form of `sum_coverage_comonoArc_greedySeq`:
`∑ t, c_I(t) x^G_t = ∑ i, (c_I)_i^↓ (x^↓)_i`. -/
theorem sum_coverage_comonoArc_greedySeq_decSort {m r s : ℕ} [NeZero m] (hr1 : 1 ≤ r)
    (hrm : r ≤ m) (hs : s ≤ m) {x : Fin m → ℝ} (hx : Antitone x) :
    ∑ t : ZMod m, (coverage r (comonoArc m r s) t : ℝ) * greedySeq x t =
      ∑ i : Fin m, TauCeti.decSort (toFin (fun t ↦ (coverage r (comonoArc m r s) t : ℝ))) i *
        TauCeti.decSort x i := by
  rw [sum_coverage_comonoArc_greedySeq hr1 hrm hs hx, TauCeti.decSort_eq_self_of_antitone hx]

end Comonotonicity

/-! ### 4. Arc coverage profile (`c_I` is a steep trapezoid) -/

section ArcProfile

private lemma toNat_sub_one {z : ℤ} (hz : 1 ≤ z) : ((z.toNat - 1 : ℕ) : ℤ) = z - 1 := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hz)
  simp only [Int.toNat_natCast]; omega

/-- Plateau-ramp sum identity `H + L + 2 * (Δ - 1) = m` for `0 < s < m` and `0 < r < m`. -/
theorem plateau_top_add_bot_add_ramp {m r s : ℕ} (hs0 : 0 < s) (hsm : s < m)
    (hr0 : 0 < r) (hrm : r < m) :
    (|(s : ℤ) - r|.toNat + 1) + (|(m : ℤ) - s - r|.toNat + 1) +
      2 * ((min (s : ℤ) r - max 0 ((s : ℤ) + r - m)).toNat - 1) = m := by
  zify; rw [Int.toNat_of_nonneg (abs_nonneg _), Int.toNat_of_nonneg (abs_nonneg _),
    toNat_sub_one (by omega)]
  rcases le_total s r with hsr | hrs <;> rcases le_or_gt (s + r) m with hsum | hsum
  · rw [abs_of_nonpos (by omega), abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonpos (by omega), abs_of_neg (by omega)]; omega
  · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
  · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega

/-- Coverage sum identity `s * r = m * μ + Δ * (H + Δ - 1)` for `0 < s < m` and `0 < r < m`. -/
theorem mul_eq_plateau_sum {m r s : ℕ} (hs0 : 0 < s) (hsm : s < m) (hr0 : 0 < r) (hrm : r < m) :
    (s : ℤ) * r =
      (m : ℤ) * max 0 ((s : ℤ) + r - m) +
        ((min (s : ℤ) r - max 0 ((s : ℤ) + r - m)).toNat : ℤ) *
          ((|(s : ℤ) - r|.toNat + 1 : ℤ) +
            ((min (s : ℤ) r - max 0 ((s : ℤ) + r - m)).toNat : ℤ) - 1) := by
  rw [Int.toNat_of_nonneg (abs_nonneg _), Int.toNat_of_nonneg (by omega)]
  rcases le_total s r with hsr | hrs <;> rcases le_or_gt (s + r) m with hsum | hsum
  · rw [abs_of_nonpos (by omega), max_eq_left (by omega), min_eq_left (by omega)]; ring
  · rw [abs_of_nonpos (by omega), max_eq_right (by omega), min_eq_left (by omega)]; ring
  · rw [abs_of_nonneg (by omega), max_eq_left (by omega), min_eq_right (by omega)]; ring
  · rw [abs_of_nonneg (by omega), max_eq_right (by omega), min_eq_right (by omega)]; ring

/-- The coverage of an `s`-arc is a steep circular `[max 0 (s + r - m), min s r]`-trapezoid. -/
theorem isSteepTrapezoid_coverage_of_isCircularArc {m r s : ℕ} (hs0 : 0 < s) (hsm : s < m)
    (hr1 : 1 < r) (hrm : r < m) {I : Finset (ZMod m)} (hI : IsCircularArc s I) :
    IsSteepTrapezoid (max 0 ((s : ℤ) + r - m)) (min s r) (coverage r I) := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨_, σ, rfl⟩ := (isCircularArc_def s I).mp hI
  have hr0 : 0 < r := by omega
  let μ : ℤ := max 0 ((s : ℤ) + r - m); let M : ℤ := min s r
  let H : ℕ := |(s : ℤ) - r|.toNat + 1; let L : ℕ := |(m : ℤ) - s - r|.toNat + 1
  rw [isSteepTrapezoid_def]
  refine ⟨by omega, H, L, by omega, by omega, plateau_top_add_bot_add_ramp hs0 hsm hr0 hrm, ?_⟩
  rcases le_or_gt r s with hrs | hsr
  · refine ⟨-σ - ((r - 1 : ℕ) : ZMod m), false, fun t ↦ ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hH : s - r + 1 = H := by
      dsimp [H]; zify [hrs]; rw [Int.toNat_of_nonneg (abs_nonneg _), abs_of_nonneg (by omega)]
    rw [coverage_circularArc_shift, show t - σ =
      (t + (-σ - ((r - 1 : ℕ) : ZMod m))) + ((r - 1 : ℕ) : ZMod m) by ring,
      coverage_circularArc_zero_eq_stdSteepTrapezoid hr0 hrs hsm.le, hH]
  · refine ⟨-σ - ((s - 1 : ℕ) : ZMod m), false, fun t ↦ ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hH : r - s + 1 = H := by
      dsimp [H]; zify [hsr.le]
      rw [Int.toNat_of_nonneg (abs_nonneg _), abs_of_nonpos (by omega)]; ring
    rw [coverage_circularArc_shift, coverage_eq_circConv, circConv_comm, ← coverage_eq_circConv,
      show t - σ = (t + (-σ - ((s - 1 : ℕ) : ZMod m))) + ((s - 1 : ℕ) : ZMod m) by ring,
      coverage_circularArc_zero_eq_stdSteepTrapezoid hs0 hsr.le hrm.le, hH,
      show max 0 ((r : ℤ) + s - m) = μ by dsimp [μ]; omega,
      show min (r : ℤ) s = M by dsimp [M]; omega]

/-- Total sum of the coverage of an `s`-arc is `s * r`. -/
theorem sum_coverage_of_isCircularArc {m r s : ℕ} [NeZero m] (hr : r ≤ m)
    {I : Finset (ZMod m)} (hI : IsCircularArc s I) :
    ∑ t : ZMod m, coverage r I t = (s : ℤ) * r := by
  rw [sum_coverage hr I, ((isCircularArc_def s I).mp hI).1]

end ArcProfile

/-! ### 5. Majorization-pairing lemma and `\label{eq:Phi}` -/

section PairingAndKyFan

private lemma sum_mul_eq_prefixSum {n : ℕ} (a y : Fin (n + 1) → ℝ) :
    ∑ k : Fin (n + 1), a k * y k =
      y (Fin.last n) * TauCeti.prefixSum (n + 1) a +
        ∑ j : Fin n, (y j.castSucc - y j.succ) * TauCeti.prefixSum (j.val + 1) a := by
  induction n with
  | zero => simp [Fin.last_zero, TauCeti.prefixSum_of_le (le_refl 1), mul_comm]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (a ∘ Fin.castSucc) (y ∘ Fin.castSucc)
    have hps_cast (k : ℕ) (hk : k ≤ n + 1) :
        TauCeti.prefixSum k (a ∘ Fin.castSucc) = TauCeti.prefixSum k a := by
      rw [← TauCeti.prefixSum_init hk a]; rfl
    have hcs (j : Fin n) : j.succ.castSucc = j.castSucc.succ := rfl
    simp only [Function.comp_apply, hcs] at ih'
    have hsum_cast : ∑ j : Fin n, (y j.castSucc.castSucc - y j.castSucc.succ) *
          TauCeti.prefixSum (j.val + 1) (a ∘ Fin.castSucc) =
        ∑ j : Fin n, (y j.castSucc.castSucc - y j.castSucc.succ) *
          TauCeti.prefixSum (j.val + 1) a :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hps_cast (j.val + 1) (by omega)]
    rw [hps_cast (n + 1) le_rfl, hsum_cast] at ih'
    rw [ih', Fin.sum_univ_castSucc, TauCeti.prefixSum_succ (k := n + 1) (Nat.lt_succ_self _) a]
    simp_rw [← hcs, Fin.val_castSucc]
    rw [show (⟨n + 1, Nat.lt_succ_self (n + 1)⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl,
      Fin.succ_last, show (Fin.last n).val + 1 = n + 1 by simp]; ring

/-- **Majorization-pairing lemma**: if `u ≻ v` and `y` is decreasing, then
`⟨v^↓, y⟩ ≤ ⟨u^↓, y⟩`. -/
theorem ZModMajorizes.sum_mul_decSort_le {m : ℕ} [NeZero m] {u v : ZMod m → ℝ}
    (h : ZModMajorizes u v) {y : Fin m → ℝ} (hy : Antitone y) :
    ∑ i : Fin m, TauCeti.decSort (toFin v) i * y i ≤
      ∑ i : Fin m, TauCeti.decSort (toFin u) i * y i := by
  obtain ⟨n, hm⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m); subst hm
  rw [sum_mul_eq_prefixSum, sum_mul_eq_prefixSum]
  have hmaj := (zmodMajorizes_decSort_iff u v).mp h
  rw [show TauCeti.prefixSum (n + 1) (TauCeti.decSort (toFin v)) =
      TauCeti.prefixSum (n + 1) (TauCeti.decSort (toFin u)) by
    rw [TauCeti.prefixSum_of_le le_rfl, TauCeti.prefixSum_of_le le_rfl,
      TauCeti.sum_decSort, TauCeti.sum_decSort, sum_toFin, sum_toFin, hmaj.2]]
  exact add_le_add_right (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hmaj.1 (j.val + 1)) (sub_nonneg.mpr (hy j.castSucc_le_succ))) _

/-- Rearrangement inequality on `ZMod m`: for any `f : ZMod m → ℝ`, circular arrangement `b` of
an antitone sequence `x`, `∑ t, f t * b t ≤ ∑ i, (f^↓)_i * x_i`. -/
theorem sum_mul_le_decSort_mul {m : ℕ} [NeZero m] (f : ZMod m → ℝ) {x : Fin m → ℝ}
    {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) (hx : Antitone x) :
    ∑ t : ZMod m, f t * b t ≤ ∑ i : Fin m, TauCeti.decSort (toFin f) i * x i := by
  obtain ⟨e, rfl⟩ := (isCircularArrangement_def x b).mp hb
  rw [← Equiv.sum_comp e.symm (fun t ↦ f t * (x ∘ e) t)]
  simp only [Function.comp_apply, Equiv.apply_symm_apply]
  let g : Fin m → ℝ := f ∘ e.symm; let σ : Equiv.Perm (Fin m) := Tuple.sortDesc g
  have hmono : Monovary (TauCeti.decSort g) x := fun i j hij ↦
    TauCeti.decSort_antitone g (by by_contra hle; exact (hx (not_lt.mp hle)).not_gt hij : j < i).le
  have hrearr := hmono.sum_comp_perm_mul_le_sum_mul (σ := σ.symm)
  have hLHS : ∑ i : Fin m, TauCeti.decSort g (σ.symm i) * x i = ∑ i : Fin m, f (e.symm i) * x i :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [TauCeti.decSort_eq_comp_sortDesc g, Function.comp_apply, σ.apply_symm_apply]; rfl
  rwa [hLHS, show TauCeti.decSort g = TauCeti.decSort (toFin f) by
    rw [show g = toFin f ∘ (e.symm.trans (ZMod.finEquiv m).symm.toEquiv) from
      funext fun i ↦ by simp [g, toFin_apply], TauCeti.decSort_comp_perm]] at hrearr

/-- Coverage rearrangement inequality: for any `B : Finset (ZMod m)` and
circular arrangement `b` of an antitone sequence `x`, `⟨c_B, b⟩ ≤ ⟨c_B^↓, x⟩`. -/
theorem sum_coverage_mul_le_decSort {m : ℕ} [NeZero m] (r : ℕ) (B : Finset (ZMod m))
    {x : Fin m → ℝ} {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) (hx : Antitone x) :
    ∑ t : ZMod m, (coverage r B t : ℝ) * b t ≤
      ∑ i : Fin m, TauCeti.decSort (toFin (fun t ↦ (coverage r B t : ℝ))) i * x i :=
  sum_mul_le_decSort_mul (fun t ↦ (coverage r B t : ℝ)) hb hx

/-- Ky Fan coverage bound: there exists an `s`-subset `B` such that
`Φ_{r,s}(b) ≤ ⟨c_B^↓, x⟩`. -/
theorem kyFanSum_le_max_coverage_decSort {m : ℕ} [NeZero m] {r s : ℕ} (hr : r ≤ m) (hs : s ≤ m)
    {x : Fin m → ℝ} {b : ZMod m → ℝ} (hb : IsCircularArrangement x b) (hx : Antitone x) :
    ∃ B : Finset (ZMod m), B.card = s ∧ kyFanSum r s b ≤
      ∑ i : Fin m, TauCeti.decSort (toFin (fun t ↦ (coverage r B t : ℝ))) i * x i := by
  obtain ⟨B, hBcard, hBsum⟩ := exists_finset_card_eq_sum_cyclicWindowSum_eq_kyFanSum r hs b
  exact ⟨B, hBcard, hBsum ▸ (sum_cyclicWindowSum_eq_sum_coverage hr B b).trans_le
    (sum_coverage_mul_le_decSort r B hb hx)⟩

end PairingAndKyFan
end CyclicProduct
