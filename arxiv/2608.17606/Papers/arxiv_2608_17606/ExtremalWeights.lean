module

public import Papers.arxiv_2608_17606.WeightSpectrum
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Data.Rat.Floor

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Generators and Extremal Weights of Binary Delannoy--Steinhaus Triangles

Formalizes Subsections 4.2 and 4.3 of Hacène Belbachir and Randa Ouchene,
*Delannoy--Steinhaus triangles over $\mathbb{Z}/2\mathbb{Z}$: weight spectrum, balanced
triangles, and extremal values* (`main.tex`):

1. **Canonical generators (`canonicalSeq`, `weight_canonicalSeq`, `weight_canonicalSeq_mk`)**:
   defines the canonical basis generator $e_k^{(n)}$ (`Pi.single k 1`), computes its prefix-parity
   sequence, and proves $|D(e_k^{(n)})| = (k + 1)(n - k)$.
2. **Extremal weights (`nonzeroWeightSpectrum`, `isLeast_nonzeroWeightSpectrum`,
   `isLeast_nonzeroWeightSpectrum_gt_self`, `isGreatest_weightSpectrum`, `extremal_weights`)**:
   proves that for $n \ge 3$ the smallest nonzero weight is $w_1 = n$, the second-smallest nonzero
   weight is $w_2 = 2(n - 1)$, and the maximum weight is $\lfloor (n + 1)^2 / 4 \rfloor$.
3. **Characterization of minimum-weight generators and maximum attainer (`adjacentOnesSeq`,
   `weight_eq_self_iff`, `filter_weight_eq_self`, `weight_canonicalSeq_mid`)**: proves that for
   $n \ge 1$ the weight $n$ is attained precisely by
   $\{e_0^{(n)}, e_{n-1}^{(n)}\} \cup \{(0^k, 1, 1, 0^{n-k-2}) : 0 \le k \le n - 2\}$ (of size
   $n + 1$ for $n \ge 2$) and that the maximum weight is attained by
   $e_{\lfloor (n - 1) / 2 \rfloor}^{(n)}$.
4. **Concrete witnesses**: checks `weightSpectrum 5 = {0, 5, 8, 9}` and the extremal values at
   $n = 5$ (including `exampleSeq` attaining the second-smallest nonzero weight $8$).

## Main declarations

- `Papers.arxiv_2608_17606.canonicalSeq`, `canonicalSeq_def`, `canonicalSeq_apply`,
  `canonicalSeq_injective`, `prefixParity_canonicalSeq`, `zeroCount_prefixParity_canonicalSeq`,
  `weight_canonicalSeq`, `weight_canonicalSeq_mk`.
- `Papers.arxiv_2608_17606.nonzeroWeightSpectrum`, `nonzeroWeightSpectrum_def`,
  `mem_nonzeroWeightSpectrum_iff`, `weight_eq_zero_iff_zeroCount`, `weight_eq_zero_iff`,
  `weight_le_max`, `weight_canonicalSeq_mid`, `isLeast_nonzeroWeightSpectrum`,
  `isLeast_nonzeroWeightSpectrum_gt_self`, `isGreatest_weightSpectrum`,
  `max_weight_eq_floor_rat`, `extremal_weights`.
- `Papers.arxiv_2608_17606.adjacentOnesSeq`, `adjacentOnesSeq_def`,
  `adjacentOnesSeq_apply`, `adjacentOnesSeq_injective`, `prefixParity_adjacentOnesSeq`,
  `zeroCount_prefixParity_adjacentOnesSeq`, `weight_adjacentOnesSeq`, `weight_eq_self_iff`,
  `filter_weight_eq_self`, `card_filter_weight_eq_self`.

## Source correspondence

- `main.tex`, Subsections 4.2 and 4.3:
  - Corollary 4.3: `canonicalSeq`, `weight_canonicalSeq`, `weight_canonicalSeq_mk`.
  - Theorem 4.4: `isLeast_nonzeroWeightSpectrum`,
    `isLeast_nonzeroWeightSpectrum_gt_self`, `isGreatest_weightSpectrum`, `extremal_weights`,
    `max_weight_eq_floor_rat`.
  - Corollary 4.5: `adjacentOnesSeq`, `weight_eq_self_iff`, `filter_weight_eq_self`,
    `card_filter_weight_eq_self`, `weight_canonicalSeq_mid`.
-/

@[expose] public section

namespace Papers.arxiv_2608_17606

private lemma zmod_two_cases_ext (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma prefixParity_add {n : ℕ} (X Y : Fin n → ZMod 2) (r : Fin (n + 1)) :
    prefixParity (X + Y) r = prefixParity X r + prefixParity Y r := by
  rw [prefixParity_def, prefixParity_def, prefixParity_def]
  simp only [Pi.add_apply, Finset.sum_add_distrib]

/-! ### Canonical basis generators -/

/-- Canonical basis generating sequence `e_k^{(n)} : Fin n → ZMod 2`, having `1` at position `k`
and `0` elsewhere. -/
def canonicalSeq {n : ℕ} (k : Fin n) : Fin n → ZMod 2 :=
  Pi.single k 1

/-- Definitional unfolding lemma for `canonicalSeq`. -/
theorem canonicalSeq_def {n : ℕ} (k : Fin n) : canonicalSeq k = Pi.single k 1 :=
  rfl

/-- Entrywise evaluation of `canonicalSeq k`. -/
@[simp, grind =]
theorem canonicalSeq_apply {n : ℕ} (k i : Fin n) :
    canonicalSeq k i = if i = k then 1 else 0 := by
  rw [canonicalSeq_def, Pi.single_apply]

/-- Distinct indices yield distinct canonical generators. -/
theorem canonicalSeq_injective (n : ℕ) : Function.Injective (canonicalSeq (n := n)) := by
  intro k₁ k₂ h
  have hk := congrFun h k₁
  simp only [canonicalSeq_apply, ↓reduceIte] at hk
  by_contra hne
  simp only [hne, ↓reduceIte] at hk
  exact absurd hk (by decide)

/-- Prefix-parity sequence of `canonicalSeq k`: `0` for `r ≤ k` and `1` for `k < r`. -/
theorem prefixParity_canonicalSeq {n : ℕ} (k : Fin n) (r : Fin (n + 1)) :
    prefixParity (canonicalSeq k) r = if r.1 ≤ k.1 then 0 else 1 := by
  rw [prefixParity_def]
  by_cases hr : r.1 ≤ k.1
  · simp only [hr, ↓reduceIte]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    have hne : (⟨h.1, by have hh := h.isLt; have hrlt := r.isLt; omega⟩ : Fin n) ≠ k := by
      intro heq
      have hval := congrArg Fin.val heq
      have hh := h.isLt
      dsimp at hval
      omega
    simp [hne]
  · simp only [hr, ↓reduceIte]
    have hkr : k.1 < r.1 := Nat.lt_of_not_le hr
    let hk_fin : Fin r.1 := ⟨k.1, hkr⟩
    rw [Finset.sum_eq_single_of_mem hk_fin (Finset.mem_univ hk_fin)]
    · have hid : (⟨hk_fin.1, by have hklt := k.isLt; omega⟩ : Fin n) = k := rfl
      simp [hid]
    · intro h _ hne
      have hne' : (⟨h.1, by have hh := h.isLt; have hrlt := r.isLt; omega⟩ : Fin n) ≠ k := by
        intro heq
        apply hne
        exact Fin.ext (congrArg (Fin.val (n := n)) heq)
      simp [hne']

/-- The prefix-parity sequence of `canonicalSeq k` contains `k + 1` zeros. -/
theorem zeroCount_prefixParity_canonicalSeq {n : ℕ} (k : Fin n) :
    zeroCount (prefixParity (canonicalSeq k)) = k.1 + 1 := by
  rw [zeroCount_def]
  have hfilt :
      (Finset.univ.filter fun r : Fin (n + 1) ↦ prefixParity (canonicalSeq k) r = 0) =
        Finset.univ.filter fun r : Fin (n + 1) ↦ r.1 ≤ k.1 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, prefixParity_canonicalSeq]
    split_ifs with hr
    · simp [hr]
    · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h hr⟩
  rw [hfilt]
  have hcard_fin : (Finset.univ : Finset (Fin (k.1 + 1))).card = k.1 + 1 := by simp
  rw [← hcard_fin]
  refine Finset.card_bij
    (fun r hr ↦ ⟨r.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa [Fin.ext_iff] using h))
    ?_
  intro j _
  refine ⟨⟨j.1, by have hj := j.isLt; have hk := k.isLt; omega⟩, ?_, Fin.ext rfl⟩
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp j.isLt⟩

/-- Canonical generator weight formula: `|D(e_k^{(n)})| = (k + 1) * (n - k)`. -/
theorem weight_canonicalSeq {n : ℕ} (k : Fin n) :
    weight (canonicalSeq k) = (k.1 + 1) * (n - k.1) := by
  rw [weight_eq_zeroCount_mul, zeroCount_prefixParity_canonicalSeq]
  have hk := k.isLt
  congr 1
  omega

/-- Index-bounded form of the canonical generator weight formula for `k < n`. -/
theorem weight_canonicalSeq_mk {n k : ℕ} (hk : k < n) :
    weight (canonicalSeq ⟨k, hk⟩) = (k + 1) * (n - k) :=
  weight_canonicalSeq ⟨k, hk⟩

/-! ### Nonzero weights and extremal bounds -/

/-- The finite set of positive attainable weights of binary Delannoy--Steinhaus triangles of
order `n`. -/
def nonzeroWeightSpectrum (n : ℕ) : Finset ℕ :=
  (weightSpectrum n).filter (0 < ·)

/-- Definitional unfolding lemma for `nonzeroWeightSpectrum`. -/
theorem nonzeroWeightSpectrum_def (n : ℕ) :
    nonzeroWeightSpectrum n = (weightSpectrum n).filter (0 < ·) :=
  rfl

/-- Membership characterization for `nonzeroWeightSpectrum`. -/
@[simp, grind =]
theorem mem_nonzeroWeightSpectrum_iff {n w : ℕ} :
    w ∈ nonzeroWeightSpectrum n ↔ w ∈ weightSpectrum n ∧ 0 < w := by
  simp [nonzeroWeightSpectrum_def]

/-- Membership in `nonzeroWeightSpectrum n` expressed via generating sequences. -/
theorem mem_nonzeroWeightSpectrum_iff_exists_seq {n w : ℕ} :
    w ∈ nonzeroWeightSpectrum n ↔ 0 < w ∧ ∃ X : Fin n → ZMod 2, weight X = w := by
  rw [mem_nonzeroWeightSpectrum_iff, mem_weightSpectrum_iff_exists_seq, and_comm]

/-- `weight X = 0` if and only if every term of `prefixParity X` is `0` (`zeroCount = n + 1`). -/
theorem weight_eq_zero_iff_zeroCount {n : ℕ} (X : Fin n → ZMod 2) :
    weight X = 0 ↔ zeroCount (prefixParity X) = n + 1 := by
  rw [weight_eq_zeroCount_mul]
  have hz1 : 1 ≤ zeroCount (prefixParity X) := one_le_zeroCount_prefixParity X
  have hzn : zeroCount (prefixParity X) ≤ n + 1 := zeroCount_le (prefixParity X)
  rw [Nat.mul_eq_zero]
  omega

/-- `weight X = 0` if and only if `X = 0`. -/
theorem weight_eq_zero_iff {n : ℕ} (X : Fin n → ZMod 2) : weight X = 0 ↔ X = 0 := by
  constructor
  · intro hw
    have hz : zeroCount (prefixParity X) = n + 1 := (weight_eq_zero_iff_zeroCount X).mp hw
    have hone : oneCount (prefixParity X) = 0 := by
      have hsum := zeroCount_add_oneCount (prefixParity X)
      omega
    rw [oneCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hone
    have hp0 : ∀ r : Fin (n + 1), prefixParity X r = 0 := by
      intro r
      rcases zmod_two_cases_ext (prefixParity X r) with hr0 | hr1
      · exact hr0
      · exact False.elim (hone r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1⟩))
    ext r
    rw [← prefixParity_castSucc_add_succ X r, hp0 r.castSucc, hp0 r.succ, zero_add]
    rfl
  · rintro rfl
    rw [weight_eq_zero_iff_zeroCount, zeroCount_def]
    have hzero : ∀ r : Fin (n + 1), prefixParity (0 : Fin n → ZMod 2) r = 0 := by
      intro r
      rw [prefixParity_def]
      exact Finset.sum_eq_zero fun _ _ ↦ rfl
    simp [hzero]

/-- `0 < weight X` if and only if `zeroCount (prefixParity X) ≤ n`. -/
theorem weight_pos_iff {n : ℕ} (X : Fin n → ZMod 2) :
    0 < weight X ↔ zeroCount (prefixParity X) ≤ n := by
  have hzn := zeroCount_le (prefixParity X)
  have h0 := weight_eq_zero_iff_zeroCount X
  omega

private lemma self_le_mul_compl {n z : ℕ} (hz1 : 1 ≤ z) (hzn : z ≤ n) :
    n ≤ z * (n + 1 - z) := by
  have hz_le : z ≤ n + 1 := by omega
  zify [hz1, hzn, hz_le]
  nlinarith

private lemma two_mul_pred_le_mul_compl {n z : ℕ} (hn : 1 ≤ n) (hz2 : 2 ≤ z) (hzn : z ≤ n - 1) :
    2 * (n - 1) ≤ z * (n + 1 - z) := by
  have hz_le : z ≤ n + 1 := by omega
  zify [hn, hz2, hzn, hz_le]
  have hprod : (0 : ℤ) ≤ ((z : ℤ) - 2) * ((n : ℤ) - 1 - (z : ℤ)) :=
    mul_nonneg (by omega) (by omega)
  linarith

private lemma four_mul_compl_le_sq (n z : ℕ) : 4 * (z * (n + 1 - z)) ≤ (n + 1) ^ 2 := by
  by_cases hz : z ≤ n + 1
  · zify [hz]
    have hsq : (0 : ℤ) ≤ (2 * (z : ℤ) - ((n : ℤ) + 1)) ^ 2 := sq_nonneg _
    linarith
  · have hzero : n + 1 - z = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hz)
    rw [hzero, mul_zero, mul_zero]
    exact Nat.zero_le _

/-- Every binary sequence `X : Fin n → ZMod 2` has weight at least `n` whenever its weight is
positive. -/
theorem le_weight_of_pos {n : ℕ} (X : Fin n → ZMod 2) (hpos : 0 < weight X) : n ≤ weight X := by
  rw [weight_eq_zeroCount_mul]
  exact self_le_mul_compl (one_le_zeroCount_prefixParity X) ((weight_pos_iff X).mp hpos)

/-- Upper bound for triangle weight: `weight X ≤ (n + 1) ^ 2 / 4` for every binary sequence
`X : Fin n → ZMod 2`. -/
theorem weight_le_max (n : ℕ) (X : Fin n → ZMod 2) : weight X ≤ (n + 1) ^ 2 / 4 := by
  rw [weight_eq_zeroCount_mul]
  have h4 := four_mul_compl_le_sq n (zeroCount (prefixParity X))
  omega

/-- For `1 ≤ n`, the canonical generator `e_{\lfloor (n - 1) / 2 \rfloor}^{(n)}` attains weight
`(n + 1) ^ 2 / 4`. -/
theorem weight_canonicalSeq_mid {n : ℕ} (hn : 1 ≤ n) :
    weight (canonicalSeq (n := n) ⟨(n - 1) / 2, by omega⟩) = (n + 1) ^ 2 / 4 := by
  rw [weight_canonicalSeq]
  dsimp only
  rcases Nat.even_or_odd (n - 1) with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hdiv : (n - 1) / 2 = m := by omega
    have hmul : (m + 1) * (n - m) = (m + 1) * (m + 1) := by
      congr 1
      omega
    have hsq : (n + 1) ^ 2 = 4 * ((m + 1) * (m + 1)) := by
      have hn_eq : n + 1 = 2 * (m + 1) := by omega
      rw [hn_eq]
      ring
    rw [hdiv, hmul, hsq, Nat.mul_div_right _ (by decide : 0 < 4)]
  · have hdiv : (n - 1) / 2 = m := by omega
    have hmul : (m + 1) * (n - m) = (m + 1) * (m + 2) := by
      congr 1
      omega
    have hsq : (n + 1) ^ 2 = 4 * ((m + 1) * (m + 2)) + 1 := by
      have hn_eq : n + 1 = 2 * m + 3 := by omega
      rw [hn_eq]
      ring
    rw [hdiv, hmul, hsq]
    omega

/-- Smallest nonzero weight for `1 ≤ n`: `n` is the least element of
`nonzeroWeightSpectrum n`. -/
theorem isLeast_nonzeroWeightSpectrum_of_pos {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (nonzeroWeightSpectrum n : Set ℕ) n := by
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_coe, mem_nonzeroWeightSpectrum_iff, mem_weightSpectrum_iff]
    refine ⟨⟨1, by omega, by omega, ?_⟩, hn⟩
    simp
  · intro w hw
    simp only [Finset.mem_coe, mem_nonzeroWeightSpectrum_iff, mem_weightSpectrum_iff] at hw
    rcases hw with ⟨⟨z, hz1, hzn, rfl⟩, hpos⟩
    have hzn' : z ≤ n := by
      by_contra hgt
      have heq : z = n + 1 := by omega
      subst heq
      simp at hpos
    exact self_le_mul_compl hz1 hzn'

/-- Smallest nonzero weight theorem (`3 ≤ n`): `n` is the least element of
`nonzeroWeightSpectrum n`. -/
theorem isLeast_nonzeroWeightSpectrum {n : ℕ} (hn : 3 ≤ n) :
    IsLeast (nonzeroWeightSpectrum n : Set ℕ) n :=
  isLeast_nonzeroWeightSpectrum_of_pos (by omega)

/-- `Finset.min'` form of the smallest nonzero weight for `3 ≤ n`. -/
theorem min'_nonzeroWeightSpectrum {n : ℕ} (hn : 3 ≤ n)
    (hne : (nonzeroWeightSpectrum n).Nonempty := ⟨n, (isLeast_nonzeroWeightSpectrum hn).1⟩) :
    (nonzeroWeightSpectrum n).min' hne = n :=
  (Finset.min'_eq_iff (nonzeroWeightSpectrum n) hne n).mpr (isLeast_nonzeroWeightSpectrum hn)

/-- Second-smallest nonzero weight theorem (`3 ≤ n`): `2 * (n - 1)` is the least nonzero weight
strictly greater than `n`. -/
theorem isLeast_nonzeroWeightSpectrum_gt_self {n : ℕ} (hn : 3 ≤ n) :
    IsLeast {w : ℕ | w ∈ nonzeroWeightSpectrum n ∧ n < w} (2 * (n - 1)) := by
  refine ⟨?_, ?_⟩
  · simp only [Set.mem_ofPred_eq, mem_nonzeroWeightSpectrum_iff, mem_weightSpectrum_iff]
    exact ⟨⟨⟨2, by omega, by omega, by rw [show n + 1 - 2 = n - 1 by omega]⟩, by omega⟩, by omega⟩
  · intro w hw
    simp only [Set.mem_ofPred_eq, mem_nonzeroWeightSpectrum_iff, mem_weightSpectrum_iff] at hw
    rcases hw with ⟨⟨⟨z, hz1, hzn, rfl⟩, hpos⟩, hgt⟩
    have hz_ne_1 : z ≠ 1 := by
      intro h1
      subst h1
      simp at hgt
    have hz_ne_n : z ≠ n := by
      intro hne
      subst hne
      simp at hgt
    have hz_ne_n1 : z ≠ n + 1 := by
      intro hne
      subst hne
      simp at hpos
    have hz2 : 2 ≤ z := by omega
    have hzn' : z ≤ n - 1 := by omega
    exact two_mul_pred_le_mul_compl (by omega) hz2 hzn'

/-- `Finset.min'` form of the second-smallest nonzero weight for `3 ≤ n`. -/
theorem min'_erase_nonzeroWeightSpectrum {n : ℕ} (hn : 3 ≤ n)
    (hne : ((nonzeroWeightSpectrum n).erase n).Nonempty :=
      ⟨2 * (n - 1), Finset.mem_erase.mpr
        ⟨by omega, (isLeast_nonzeroWeightSpectrum_gt_self hn).1.1⟩⟩) :
    ((nonzeroWeightSpectrum n).erase n).min' hne = 2 * (n - 1) := by
  refine (Finset.min'_eq_iff ((nonzeroWeightSpectrum n).erase n) hne (2 * (n - 1))).mpr ?_
  have hleast := isLeast_nonzeroWeightSpectrum_gt_self hn
  refine ⟨Finset.mem_erase.mpr ⟨by omega, hleast.1.1⟩, fun w hw ↦ ?_⟩
  rw [Finset.mem_erase] at hw
  have hle : n ≤ w := (isLeast_nonzeroWeightSpectrum hn).2 hw.2
  exact hleast.2 ⟨hw.2, lt_of_le_of_ne hle hw.1.symm⟩

/-- Maximum weight theorem: `(n + 1) ^ 2 / 4` is the greatest attainable weight in
`weightSpectrum n`. -/
theorem isGreatest_weightSpectrum (n : ℕ) :
    IsGreatest (weightSpectrum n : Set ℕ) ((n + 1) ^ 2 / 4) := by
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.mem_coe, mem_weightSpectrum_iff]
      exact ⟨1, le_rfl, le_rfl, rfl⟩
    · simp only [Finset.mem_coe, mem_weightSpectrum_iff_exists_seq]
      exact ⟨canonicalSeq ⟨(n - 1) / 2, by omega⟩, weight_canonicalSeq_mid hn⟩
  · intro w hw
    simp only [Finset.mem_coe, mem_weightSpectrum_iff_exists_seq] at hw
    rcases hw with ⟨X, rfl⟩
    exact weight_le_max n X

/-- `Finset.max'` form of the maximum weight. -/
theorem max'_weightSpectrum (n : ℕ)
    (hne : (weightSpectrum n).Nonempty := ⟨0, mem_weightSpectrum_iff_exists_seq.mpr
      ⟨0, (weight_eq_zero_iff (0 : Fin n → ZMod 2)).mpr rfl⟩⟩) :
    (weightSpectrum n).max' hne = (n + 1) ^ 2 / 4 :=
  (Finset.max'_eq_iff (weightSpectrum n) hne ((n + 1) ^ 2 / 4)).mpr (isGreatest_weightSpectrum n)

/-- Rational-floor identification for the maximum weight `\lfloor (n + 1)^2 / 4 \rfloor`. -/
theorem max_weight_eq_floor_rat (n : ℕ) :
    (n + 1) ^ 2 / 4 = Nat.floor (((n + 1 : ℚ) ^ 2) / 4) := by
  symm
  have h := Nat.floor_div_eq_div (K := ℚ) ((n + 1) ^ 2) 4
  push_cast at h ⊢
  exact h

/-- Combined extremal-weights theorem (`3 ≤ n`): smallest nonzero weight `n`, second-smallest
nonzero weight `2 * (n - 1)`, and maximum weight `(n + 1) ^ 2 / 4`. -/
theorem extremal_weights {n : ℕ} (hn : 3 ≤ n) :
    IsLeast (nonzeroWeightSpectrum n : Set ℕ) n ∧
      IsLeast {w : ℕ | w ∈ nonzeroWeightSpectrum n ∧ n < w} (2 * (n - 1)) ∧
      IsGreatest (weightSpectrum n : Set ℕ) ((n + 1) ^ 2 / 4) :=
  ⟨isLeast_nonzeroWeightSpectrum hn, isLeast_nonzeroWeightSpectrum_gt_self hn,
    isGreatest_weightSpectrum n⟩

/-! ### Classification of minimum-weight generators -/

/-- The binary sequence `(0^k, 1, 1, 0^{n - k - 2})` of length `n` with two adjacent `1`s at
positions `k` and `k + 1`, indexed by `k : Fin (n - 1)` (valid for `2 ≤ n`). -/
def adjacentOnesSeq {n : ℕ} (k : Fin (n - 1)) : Fin n → ZMod 2 :=
  fun i ↦ if i.1 = k.1 ∨ i.1 = k.1 + 1 then 1 else 0

/-- Definitional unfolding lemma for `adjacentOnesSeq`. -/
theorem adjacentOnesSeq_def {n : ℕ} (k : Fin (n - 1)) :
    adjacentOnesSeq k = fun i ↦ if i.1 = k.1 ∨ i.1 = k.1 + 1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `adjacentOnesSeq k`. -/
@[simp, grind =]
theorem adjacentOnesSeq_apply {n : ℕ} (k : Fin (n - 1)) (i : Fin n) :
    adjacentOnesSeq k i = if i.1 = k.1 ∨ i.1 = k.1 + 1 then 1 else 0 :=
  rfl

/-- Distinct indices yield distinct adjacent-ones sequences. -/
theorem adjacentOnesSeq_injective (n : ℕ) :
    Function.Injective (adjacentOnesSeq (n := n)) := by
  intro k₁ k₂ h
  have h1 := congrFun h ⟨k₁.1, by have hk := k₁.isLt; omega⟩
  have h2 := congrFun h ⟨k₁.1 + 1, by have hk := k₁.isLt; omega⟩
  simp only [adjacentOnesSeq_apply, true_or, or_true, ↓reduceIte] at h1 h2
  have hc1 : k₁.1 = k₂.1 ∨ k₁.1 = k₂.1 + 1 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h1
    exact absurd h1 (by decide)
  have hc2 : k₁.1 + 1 = k₂.1 ∨ k₁.1 + 1 = k₂.1 + 1 := by
    by_contra hne
    simp only [hne, ↓reduceIte] at h2
    exact absurd h2 (by decide)
  exact Fin.ext (by omega)

private lemma adjacentOnesSeq_eq_add {n : ℕ} (k : Fin (n - 1)) :
    adjacentOnesSeq k =
      canonicalSeq ⟨k.1, by have hk := k.isLt; omega⟩ +
        canonicalSeq ⟨k.1 + 1, by have hk := k.isLt; omega⟩ := by
  ext i
  simp only [adjacentOnesSeq_apply, Pi.add_apply, canonicalSeq_apply, Fin.ext_iff]
  by_cases hi1 : i.1 = k.1 <;> by_cases hi2 : i.1 = k.1 + 1
  · omega
  · simp [hi1]
  · simp [hi2]
  · simp [hi1, hi2]

/-- Prefix-parity sequence of `adjacentOnesSeq k`: equals `1` solely at position `k + 1`. -/
theorem prefixParity_adjacentOnesSeq {n : ℕ} (k : Fin (n - 1)) (r : Fin (n + 1)) :
    prefixParity (adjacentOnesSeq k) r = if r.1 = k.1 + 1 then 1 else 0 := by
  rw [adjacentOnesSeq_eq_add, prefixParity_add, prefixParity_canonicalSeq,
    prefixParity_canonicalSeq]
  dsimp only
  by_cases h1 : r.1 ≤ k.1
  · have h2 : r.1 ≤ k.1 + 1 := by omega
    have hne : r.1 ≠ k.1 + 1 := by omega
    simp [h1, h2, hne]
  · by_cases h2 : r.1 ≤ k.1 + 1
    · have heq : r.1 = k.1 + 1 := by omega
      simp [heq]
    · have hne : r.1 ≠ k.1 + 1 := by omega
      simp only [h1, h2, hne, ↓reduceIte]
      decide

/-- The prefix-parity sequence of `adjacentOnesSeq k` contains `n` zeros. -/
theorem zeroCount_prefixParity_adjacentOnesSeq {n : ℕ} (k : Fin (n - 1)) :
    zeroCount (prefixParity (adjacentOnesSeq k)) = n := by
  have hone : oneCount (prefixParity (adjacentOnesSeq k)) = 1 := by
    rw [oneCount_def]
    have hfilt :
        (Finset.univ.filter fun r : Fin (n + 1) ↦ prefixParity (adjacentOnesSeq k) r = 1) =
          {⟨k.1 + 1, by have hk := k.isLt; omega⟩} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        prefixParity_adjacentOnesSeq, Fin.ext_iff]
      by_cases hr : r.1 = k.1 + 1
      · simp [hr]
      · simp only [hr, ↓reduceIte]
        exact ⟨fun h ↦ absurd h (by decide), False.elim⟩
    rw [hfilt, Finset.card_singleton]
  have hsum := zeroCount_add_oneCount (prefixParity (adjacentOnesSeq k))
  omega

/-- Every adjacent-ones sequence `adjacentOnesSeq k` generates a triangle of weight `n`. -/
theorem weight_adjacentOnesSeq {n : ℕ} (k : Fin (n - 1)) :
    weight (adjacentOnesSeq k) = n := by
  rw [weight_eq_zeroCount_mul, zeroCount_prefixParity_adjacentOnesSeq]
  have h1 : 1 ≤ n := by
    have hk := k.isLt
    omega
  rw [Nat.add_sub_cancel_left, mul_one]

private lemma mul_compl_eq_self_iff {n z : ℕ} (hn : 1 ≤ n) (hz1 : 1 ≤ z) (hzn : z ≤ n + 1) :
    z * (n + 1 - z) = n ↔ z = 1 ∨ z = n := by
  constructor
  · intro h
    zify [hn, hz1, hzn] at h ⊢
    have hfac : ((z : ℤ) - 1) * ((n : ℤ) - (z : ℤ)) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz | hz <;> omega
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Classification of weight-`n` generators (`1 ≤ n`): `weight X = n` if and only if `X` is
`e_0^{(n)}`, `e_{n - 1}^{(n)}`, or `(0^k, 1, 1, 0^{n - k - 2})` for some `k : Fin (n - 1)`. -/
theorem weight_eq_self_iff {n : ℕ} (hn : 1 ≤ n) (X : Fin n → ZMod 2) :
    weight X = n ↔
      X = canonicalSeq ⟨0, hn⟩ ∨
        X = canonicalSeq ⟨n - 1, Nat.sub_lt hn one_pos⟩ ∨
        ∃ k : Fin (n - 1), X = adjacentOnesSeq k := by
  constructor
  · intro hw
    rw [weight_eq_zeroCount_mul] at hw
    have hz1 := one_le_zeroCount_prefixParity X
    have hzn := zeroCount_le (prefixParity X)
    rcases (mul_compl_eq_self_iff hn hz1 hzn).mp hw with h1 | hn_eq
    · left
      apply (prefixParityEquiv n).injective
      apply Subtype.ext
      ext r
      rw [prefixParityEquiv_apply, prefixParityEquiv_apply, prefixParity_canonicalSeq]
      dsimp only
      rcases Nat.eq_zero_or_pos r.1 with hr0 | hrpos
      · have hr_zero : r = 0 := Fin.ext hr0
        subst hr_zero
        simp [prefixParity_zero]
      · have hr_ne : r ≠ 0 := fun h ↦ by
          have hval : r.1 = (0 : Fin (n + 1)).1 := congrArg Fin.val h
          rw [Fin.val_zero] at hval
          omega
        have hr_nle : ¬ r.1 ≤ 0 := by omega
        simp only [hr_nle, ↓reduceIte]
        by_contra hne1
        have hr0 : prefixParity X r = 0 := by
          rcases zmod_two_cases_ext (prefixParity X r) with h | h
          · exact h
          · exact False.elim (hne1 h)
        have hsub : ({0, r} : Finset (Fin (n + 1))) ⊆
            Finset.univ.filter fun s ↦ prefixParity X s = 0 := by
          intro s hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs
          rcases hs with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, prefixParity_zero X⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr0⟩
        have hcard2 := Finset.card_le_card hsub
        rw [Finset.card_pair hr_ne.symm, ← zeroCount_def, h1] at hcard2
        omega
    · right
      have hone : (Finset.univ.filter fun r : Fin (n + 1) ↦ prefixParity X r = 1).card = 1 := by
        have hsum := zeroCount_add_oneCount (prefixParity X)
        rw [← oneCount_def]
        omega
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hone
      have hj_mem : j ∈ Finset.univ.filter fun r : Fin (n + 1) ↦ prefixParity X r = 1 := by
        rw [hj_eq]
        exact Finset.mem_singleton_self j
      have hj1 : prefixParity X j = 1 := (Finset.mem_filter.mp hj_mem).2
      have hj_pos : 1 ≤ j.1 := by
        rcases Nat.eq_zero_or_pos j.1 with hj0 | hpos
        · have hjz : j = 0 := Fin.ext hj0
          subst hjz
          rw [prefixParity_zero] at hj1
          exact absurd hj1 (by decide)
        · exact hpos
      have hj_le : j.1 ≤ n := Nat.lt_succ_iff.mp j.isLt
      have huniq : ∀ r : Fin (n + 1), prefixParity X r = if r = j then 1 else 0 := by
        intro r
        by_cases hrj : r = j
        · subst hrj
          simp [hj1]
        · simp only [hrj, ↓reduceIte]
          rcases zmod_two_cases_ext (prefixParity X r) with hr0 | hr1
          · exact hr0
          · have hmem : r ∈ Finset.univ.filter fun s : Fin (n + 1) ↦ prefixParity X s = 1 :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr1⟩
            rw [hj_eq, Finset.mem_singleton] at hmem
            exact False.elim (hrj hmem)
      rcases lt_or_eq_of_le hj_le with hj_lt | hj_eq_n
      · right
        let k : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
        refine ⟨k, (prefixParityEquiv n).injective <| Subtype.ext <| funext fun r ↦ ?_⟩
        rw [prefixParityEquiv_apply, prefixParityEquiv_apply, prefixParity_adjacentOnesSeq, huniq r]
        have hiff : r = j ↔ r.1 = k.1 + 1 := by
          rw [Fin.ext_iff]
          dsimp [k]
          omega
        simp [hiff]
      · left
        apply (prefixParityEquiv n).injective
        apply Subtype.ext
        ext r
        rw [prefixParityEquiv_apply, prefixParityEquiv_apply, prefixParity_canonicalSeq, huniq r]
        dsimp only
        have hiff : r = j ↔ ¬ r.1 ≤ n - 1 := by
          rw [Fin.ext_iff, hj_eq_n]
          have hr_le : r.1 ≤ n := Nat.lt_succ_iff.mp r.isLt
          omega
        by_cases hrn : r.1 ≤ n - 1
        · have hne : r ≠ j := fun h ↦ absurd hrn (hiff.mp h)
          simp [hrn, hne]
        · have heq : r = j := hiff.mpr hrn
          simp [heq]
          omega
  · rintro (rfl | rfl | ⟨k, rfl⟩)
    · rw [weight_canonicalSeq_mk hn]
      simp
    · rw [weight_canonicalSeq_mk (Nat.sub_lt hn one_pos)]
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
      have hrem : n - (n - 1) = 1 := by omega
      rw [hsub, hrem, mul_one]
    · exact weight_adjacentOnesSeq k

/-- Set characterization of weight-`n` generators (`1 ≤ n`). -/
theorem filter_weight_eq_self {n : ℕ} (hn : 1 ≤ n) :
    (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ weight X = n) =
      {canonicalSeq ⟨0, hn⟩, canonicalSeq ⟨n - 1, Nat.sub_lt hn one_pos⟩} ∪
        Finset.univ.image (adjacentOnesSeq (n := n)) := by
  ext X
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, weight_eq_self_iff hn]
  constructor
  · rintro (h | h | ⟨k, hk⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨k, hk.symm⟩
  · rintro ((h | h) | ⟨k, hk⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨k, hk.symm⟩)

/-- For `2 ≤ n`, the `n + 1` sequences in `filter_weight_eq_self` are pairwise distinct, giving
exact count `n + 1`. -/
theorem card_filter_weight_eq_self {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter fun X : Fin n → ZMod 2 ↦ weight X = n).card = n + 1 := by
  have hn1 : 1 ≤ n := by omega
  rw [filter_weight_eq_self hn1]
  have hne_can :
      canonicalSeq ⟨0, hn1⟩ ≠ canonicalSeq ⟨n - 1, Nat.sub_lt hn1 one_pos⟩ := by
    intro h
    have hinj := canonicalSeq_injective n h
    have hval := congrArg Fin.val hinj
    dsimp at hval
    omega
  have hdisj :
      Disjoint ({canonicalSeq ⟨0, hn1⟩, canonicalSeq ⟨n - 1, Nat.sub_lt hn1 one_pos⟩} :
          Finset (Fin n → ZMod 2))
        (Finset.univ.image (adjacentOnesSeq (n := n))) := by
    rw [Finset.disjoint_left]
    intro X hX hImg
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at hX hImg
    rcases hImg with ⟨k, rfl⟩
    rcases hX with h0 | hlast
    · have hz := congrArg (fun Y ↦ zeroCount (prefixParity Y)) h0
      rw [zeroCount_prefixParity_adjacentOnesSeq, zeroCount_prefixParity_canonicalSeq] at hz
      dsimp at hz
      omega
    · have hp := congrArg (fun Y ↦ prefixParity Y ⟨n, Nat.lt_succ_self n⟩) hlast
      rw [prefixParity_adjacentOnesSeq, prefixParity_canonicalSeq] at hp
      dsimp only at hp
      have hne1 : n ≠ k.1 + 1 := by have hk := k.isLt; omega
      have hne2 : ¬ n ≤ n - 1 := by omega
      simp only [hne1, hne2, ↓reduceIte] at hp
      exact absurd hp (by decide)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne_can,
    Finset.card_image_of_injective _ (adjacentOnesSeq_injective n), Finset.card_univ,
    Fintype.card_fin]
  omega

/-! ### Concrete extremal-weight witnesses -/

/-- For `n = 5`, the complete spectrum is `{0, 5, 8, 9}`. -/
theorem weightSpectrum_five : weightSpectrum 5 = {0, 5, 8, 9} := by
  rw [weightSpectrum_eq]
  decide

/-- For `n = 5`, `exampleSeq` attains the second-smallest nonzero weight `w_2 = 8`, the smallest
nonzero weight is `5`, and the maximum weight is `9`. -/
theorem extremal_weights_five :
    weight exampleSeq = 2 * (5 - 1) ∧
      IsLeast (nonzeroWeightSpectrum 5 : Set ℕ) 5 ∧
      IsLeast {w : ℕ | w ∈ nonzeroWeightSpectrum 5 ∧ 5 < w} 8 ∧
      IsGreatest (weightSpectrum 5 : Set ℕ) 9 := by
  refine ⟨by rw [weight_exampleSeq], isLeast_nonzeroWeightSpectrum (by decide), ?_, ?_⟩
  · simpa using isLeast_nonzeroWeightSpectrum_gt_self (n := 5) (by decide)
  · simpa using isGreatest_weightSpectrum 5

end Papers.arxiv_2608_17606

end
