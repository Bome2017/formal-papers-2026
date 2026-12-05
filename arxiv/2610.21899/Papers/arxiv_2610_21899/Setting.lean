module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralf Stephan, "Isaac's Condition (TU) is
   false", arXiv:2610.21899 (v1), https://arxiv.org/abs/2610.21899v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_21899/README.md.
-/

public import PaperLib.Analysis.Real.RadixExpansion
public import PaperLib.NumberTheory.NormalNumber.Basic
public import Papers.arxiv_2610_21899.Defs

/-!
# Dyadic Coordinates, Relative Frequencies, and Setting Lemmas (`arXiv:2610.21899v1`)

Section 2 of Ralf Stephan, *"Isaac's Condition (TU) is false"*
(`arXiv:2610.21899v1`), under standard Lean axioms: `Filter.limsup` bounds, doubling recursion,
bridges to `Int.fract`, `Real.digits`, `Real.digitCount`, and `Real.IsSimplyNormal 2`, terminating
dyadic expansions (`bdig_dyadic_eq_zero`), same-tail characterizations, and Lemmas 2.2–2.4.
-/

public section

namespace Papers.arxiv_2610_21899

/-! ### Frequency `limsup` bounds and dyadic coordinate identities -/

/-- Along any index sequence `n : ℕ → ℕ`, `freq z (n i)` is bounded above under `Filter.atTop`. -/
theorem isBoundedUnder_freq (z : ℝ) (n : ℕ → ℕ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun i ↦ freq z (n i)) :=
  ⟨1, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun i ↦ freq_le_one z (n i))⟩

/-- Along any index sequence `n : ℕ → ℕ`, `freq z (n i)` is cobounded above under `Filter.atTop`. -/
theorem isCoboundedUnder_freq (z : ℝ) (n : ℕ → ℕ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun i ↦ freq z (n i)) := by
  have h : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun i ↦ freq z (n i)) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun i ↦ freq_nonneg z (n i))⟩
  exact h.isCobounded_le

/-- The upper frequency `Filter.limsup (fun i ↦ freq z (n i)) Filter.atTop` is nonnegative. -/
theorem limsup_freq_nonneg (z : ℝ) (n : ℕ → ℕ) :
    0 ≤ Filter.limsup (fun i ↦ freq z (n i)) Filter.atTop :=
  Filter.le_limsup_of_frequently_le
    (Filter.Eventually.of_forall fun i ↦ freq_nonneg z (n i)).frequently (isBoundedUnder_freq z n)

/-- The upper frequency `Filter.limsup (fun i ↦ freq z (n i)) Filter.atTop` is at most `1`. -/
theorem limsup_freq_le_one (z : ℝ) (n : ℕ → ℕ) :
    Filter.limsup (fun i ↦ freq z (n i)) Filter.atTop ≤ 1 :=
  Filter.limsup_le_of_le (isCoboundedUnder_freq z n)
    (Filter.Eventually.of_forall fun i ↦ freq_le_one z (n i))

/-- Whenever `freq z` converges to `c` along `Filter.atTop`, its `Filter.limsup` equals `c`. -/
theorem limsup_freq_eq_of_tendsto {z c : ℝ}
    (h : Filter.Tendsto (freq z) Filter.atTop (nhds c)) :
    Filter.limsup (freq z) Filter.atTop = c := h.limsup_eq

/-- Doubling recursion relating consecutive scaled dyadic floors via `bdig z (k + 1)`. -/
theorem floor_two_pow_succ (z : ℝ) (k : ℕ) :
    ⌊(2 : ℝ) ^ (k + 1) * z⌋ = 2 * ⌊(2 : ℝ) ^ k * z⌋ + bdig z (k + 1) := by
  have hle : 2 * ⌊(2 : ℝ) ^ k * z⌋ ≤ ⌊(2 : ℝ) ^ (k + 1) * z⌋ :=
    Int.le_floor.mpr (by push_cast; rw [pow_succ']; linarith [Int.floor_le ((2 : ℝ) ^ k * z)])
  have hlt : ⌊(2 : ℝ) ^ (k + 1) * z⌋ < 2 * ⌊(2 : ℝ) ^ k * z⌋ + 2 :=
    Int.floor_lt.mpr (by
      push_cast; rw [pow_succ']; linarith [Int.lt_floor_add_one ((2 : ℝ) ^ k * z)])
  rw [bdig_def]; omega

/-- Post-radix dyadic coordinates (`1 ≤ k`) are invariant under integer translation. -/
theorem bdig_add_intCast (z : ℝ) (m : ℤ) {k : ℕ} (hk : 1 ≤ k) :
    bdig (z + (m : ℝ)) k = bdig z k := by
  have hk_eq : k = k - 1 + 1 := (Nat.sub_add_cancel hk).symm
  rw [bdig_def, bdig_def, hk_eq]
  have hmul : (2 : ℝ) ^ (k - 1 + 1) * (z + (m : ℝ)) =
      (2 : ℝ) ^ (k - 1 + 1) * z + ((2 * ((2 : ℤ) ^ (k - 1) * m) : ℤ) : ℝ) := by
    push_cast; rw [pow_succ']; ring
  rw [hmul, Int.floor_add_intCast]; omega

/-- Multiplying the argument by `2` shifts dyadic coordinates forward by one index. -/
theorem bdig_mul_two (z : ℝ) (k : ℕ) : bdig (2 * z) k = bdig z (k + 1) := by
  rw [bdig_def, bdig_def, pow_succ, mul_assoc]

/-- Dividing the argument by `2` shifts dyadic coordinates backward by one index. -/
theorem bdig_div_two (z : ℝ) (k : ℕ) : bdig (z / 2) (k + 1) = bdig z k := by
  rw [bdig_def, bdig_def, show (2 : ℝ) ^ (k + 1) * (z / 2) = (2 : ℝ) ^ k * z by rw [pow_succ]; ring]

/-! ### Bridges to `Int.fract`, `Real.digits`, `Real.digitCount`, and `Real.IsSimplyNormal` -/

/-- The `(i + 1)`-st dyadic coordinate `bdig z (i + 1)` equals `1` if and only if the fractional
part `Int.fract (2 ^ i * z)` lies in `[1 / 2, 1)`. -/
theorem bdig_succ_eq_one_iff_fract (z : ℝ) (i : ℕ) :
    bdig z (i + 1) = 1 ↔ 1 / 2 ≤ Int.fract ((2 : ℝ) ^ i * z) := by
  have hrec := floor_two_pow_succ z i
  have hfract : Int.fract ((2 : ℝ) ^ i * z) + (⌊(2 : ℝ) ^ i * z⌋ : ℝ) = (2 : ℝ) ^ i * z :=
    Int.fract_add_floor ((2 : ℝ) ^ i * z)
  have hpow : (2 : ℝ) ^ (i + 1) * z = 2 * ((2 : ℝ) ^ i * z) := by rw [pow_succ']; ring
  constructor
  · intro h1
    have hfl : (⌊(2 : ℝ) ^ (i + 1) * z⌋ : ℝ) = 2 * (⌊(2 : ℝ) ^ i * z⌋ : ℝ) + 1 := by
      exact_mod_cast (by omega : ⌊(2 : ℝ) ^ (i + 1) * z⌋ = 2 * ⌊(2 : ℝ) ^ i * z⌋ + 1)
    linarith [Int.floor_le ((2 : ℝ) ^ (i + 1) * z)]
  · intro hge
    have hge_fl : 2 * ⌊(2 : ℝ) ^ i * z⌋ + 1 ≤ ⌊(2 : ℝ) ^ (i + 1) * z⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    have hle1 := bdig_le_one z (i + 1)
    omega

/-- Representation of `cnt z N` as the cardinality of indices `k ∈ [1, N]` whose shifted fractional
part `Int.fract (2 ^ (k - 1) * z)` lies in `[1 / 2, 1]`. -/
theorem cnt_eq_card_fract_Icc (z : ℝ) (N : ℕ) :
    cnt z N = (((Finset.Icc 1 N).filter fun k ↦
      1 / 2 ≤ Int.fract ((2 : ℝ) ^ (k - 1) * z) ∧
        Int.fract ((2 : ℝ) ^ (k - 1) * z) ≤ 1).card : ℤ) := by
  rw [cnt_def]
  have hsum : ∑ k ∈ Finset.Icc 1 N, bdig z k = ∑ k ∈ Finset.Icc 1 N,
      if 1 / 2 ≤ Int.fract ((2 : ℝ) ^ (k - 1) * z) ∧
          Int.fract ((2 : ℝ) ^ (k - 1) * z) ≤ 1
      then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hiff : bdig z k = 1 ↔ 1 / 2 ≤ Int.fract ((2 : ℝ) ^ (k - 1) * z) ∧
        Int.fract ((2 : ℝ) ^ (k - 1) * z) ≤ 1 := by
      conv_lhs => rw [← Nat.sub_add_cancel hk1]
      rw [bdig_succ_eq_one_iff_fract]
      exact ⟨fun h ↦ ⟨h, (Int.fract_lt_one _).le⟩, fun h ↦ h.1⟩
    split_ifs with hcond
    · exact hiff.mpr hcond
    · rcases bdig_eq_zero_or_one z k with h0 | h1
      · exact h0
      · exact False.elim (hcond (hiff.mp h1))
  rw [hsum, Finset.sum_boole]

/-- Direct equality between `bdig z (i + 1)` and the greedy base-`2` digit
`Real.digits (Int.fract z) 2 i`. -/
theorem bdig_succ_eq_digits (z : ℝ) (i : ℕ) :
    bdig z (i + 1) = ((Real.digits (Int.fract z) 2 i : ℕ) : ℤ) := by
  have hz : z = Int.fract z + (⌊z⌋ : ℝ) := (Int.fract_add_floor z).symm
  have hbdig : bdig z (i + 1) = bdig (Int.fract z) (i + 1) := by
    conv_lhs => rw [hz]
    exact bdig_add_intCast (Int.fract z) ⌊z⌋ (by omega : 1 ≤ i + 1)
  have hnonneg : 0 ≤ Int.fract z * ((2 : ℕ) : ℝ) ^ (i + 1) :=
    mul_nonneg (Int.fract_nonneg z) (by positivity)
  have hfl : ⌊(2 : ℝ) ^ (i + 1) * Int.fract z⌋ =
      (⌊Int.fract z * ((2 : ℕ) : ℝ) ^ (i + 1)⌋₊ : ℤ) := by
    rw [show (2 : ℝ) ^ (i + 1) * Int.fract z = Int.fract z * ((2 : ℕ) : ℝ) ^ (i + 1) by
      norm_num; ring]
    exact le_antisymm
      (Int.floor_le_iff.mpr (by push_cast; exact Nat.lt_floor_add_one _))
      (Int.le_floor.mpr (Nat.floor_le hnonneg))
  rw [hbdig, bdig_def, hfl]
  simp [Real.digits]

/-- Exact agreement between `cnt z N` and the greedy base-`2` digit-`1` count
`Real.digitCount 2 z 1 N`. -/
theorem cnt_eq_digitCount (z : ℝ) (N : ℕ) :
    cnt z N = (Real.digitCount 2 z 1 N : ℤ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [cnt_succ, ih, Real.digitCount_eq_card_digits_val (r := 2) z 1 (N + 1),
      Finset.range_add_one, Finset.filter_insert]
    have hnot : N ∉ (Finset.range N).filter
        (fun i ↦ (Real.digits (Int.fract z) 2 i : ℕ) = 1) := by
      simp [Finset.mem_filter]
    have hdig := bdig_succ_eq_digits z N
    have hlt : (Real.digits (Int.fract z) 2 N : ℕ) < 2 := (Real.digits (Int.fract z) 2 N).isLt
    split_ifs with hcond
    · rw [Finset.card_insert_of_notMem hnot, ← Real.digitCount_eq_card_digits_val]; omega
    · rw [← Real.digitCount_eq_card_digits_val]; omega

/-- A real number `z` is simply normal in base `2` if and only if its dyadic `1`-frequency `freq z`
converges to `1 / 2`. -/
theorem isSimplyNormal_two_iff_tendsto_freq (z : ℝ) :
    Real.IsSimplyNormal 2 z ↔ Filter.Tendsto (freq z) Filter.atTop (nhds (1 / 2)) := by
  rw [Real.isSimplyNormal_iff]
  have hfreq_eq : freq z = fun N : ℕ ↦ (Real.digitCount 2 z 1 N : ℝ) / (N : ℝ) := by
    ext N; rw [freq_def, cnt_eq_digitCount, Int.cast_natCast]
  constructor
  · intro h
    have h1 := h.2 1 (by omega)
    rw [Nat.cast_ofNat] at h1
    rwa [hfreq_eq]
  · intro h1
    refine ⟨by omega, fun b hb ↦ ?_⟩
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · have hpart : ∀ N : ℕ, Real.digitCount 2 z 1 N + Real.digitCount 2 z 0 N = N := fun N ↦ by
        rw [Real.digitCount_eq_card_digits_val, Real.digitCount_eq_card_digits_val]
        have hneg :
            ((Finset.range N).filter fun i ↦ (Real.digits (Int.fract z) 2 i : ℕ) = 0) =
              (Finset.range N).filter fun i ↦
                ¬ ((Real.digits (Int.fract z) 2 i : ℕ) = 1) := by
          refine Finset.filter_congr fun i _ ↦ ?_
          have hlt := (Real.digits (Int.fract z) 2 i).isLt
          omega
        rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_range]
      have hsub : Filter.Tendsto (fun N : ℕ ↦ 1 - freq z N) Filter.atTop
          (nhds (1 / ((2 : ℕ) : ℝ))) := by
        have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
        have hval : (1 : ℝ) - 1 / 2 = 1 / ((2 : ℕ) : ℝ) := by norm_num
        rwa [hval] at ht
      refine hsub.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hsumR : (Real.digitCount 2 z 1 N : ℝ) + (Real.digitCount 2 z 0 N : ℝ) = (N : ℝ) := by
        exact_mod_cast hpart N
      have hfN : freq z N = (Real.digitCount 2 z 1 N : ℝ) / (N : ℝ) := congrFun hfreq_eq N
      rw [hfN]; field_simp [hN0]; linarith
    · rw [Nat.cast_ofNat]; rwa [← hfreq_eq]

/-! ### Terminating dyadic rationals and same-tail digit agreement -/

/-- For dyadic rationals `m / 2 ^ K`, `bdig` selects the terminating expansion (`0` for `k > K`). -/
theorem bdig_dyadic_eq_zero (m : ℤ) (K : ℕ) {k : ℕ} (hk : K < k) :
    bdig ((m : ℝ) / (2 : ℝ) ^ K) k = 0 := by
  have hk_eq : k = K + (k - K - 1 + 1) := by omega
  have hK : (2 : ℝ) ^ K ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ k * ((m : ℝ) / (2 : ℝ) ^ K) =
      (((2 : ℤ) * (m * (2 : ℤ) ^ (k - K - 1)) : ℤ) : ℝ) := by
    conv_lhs => rw [hk_eq, pow_add, pow_succ']
    push_cast; field_simp [hK]
  rw [bdig_def, hpow, Int.floor_intCast]; omega

/-- If `SameTail ν ν'`, then the dyadic coordinates `bdig ν' k` and `bdig ν k` agree for all
sufficiently large `k`. -/
theorem eventually_bdig_eq_of_sameTail {ν ν' : ℝ} (h : SameTail ν ν') :
    ∃ K : ℕ, ∀ k > K, bdig ν' k = bdig ν k := by
  obtain ⟨m, K, hm⟩ := mem_dyadicSubring_iff.mp (sameTail_iff.mp h)
  refine ⟨K, fun k hk ↦ ?_⟩
  have hk_eq : k = K + (k - K - 1 + 1) := by omega
  have hK : (2 : ℝ) ^ K ≠ 0 := by positivity
  have hmul : (2 : ℝ) ^ k * ν' =
      (2 : ℝ) ^ k * ν + (((2 : ℤ) * (m * (2 : ℤ) ^ (k - K - 1)) : ℤ) : ℝ) := by
    have hν' : ν' = ν + (m : ℝ) / (2 : ℝ) ^ K := by linarith
    rw [hν', mul_add]
    congr 1
    conv_lhs => rw [hk_eq, pow_add, pow_succ']
    push_cast; field_simp [hK]
  rw [bdig_def, bdig_def, hmul, Int.floor_add_intCast]; omega

/-- For `ν, ν' ∈ (0, 1)` with `ν` irrational, `SameTail ν ν'` holds if and only if the dyadic
expansions `bdig ν'` and `bdig ν` agree from some index onward. -/
theorem sameTail_iff_eventually_bdig_eq {ν ν' : ℝ}
    (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hν' : ν' ∈ Set.Ioo (0 : ℝ) 1) (hirr : Irrational ν) :
    SameTail ν ν' ↔ ∃ K : ℕ, ∀ k > K, bdig ν' k = bdig ν k := by
  refine ⟨eventually_bdig_eq_of_sameTail, fun ⟨K, hK⟩ ↦ ?_⟩
  have hnot_dyad : ¬ ∃ m N : ℕ, ν = (m : ℝ) / (2 : ℝ) ^ N := by
    rintro ⟨m, N, rfl⟩
    exact hirr ⟨(m : ℚ) / (2 : ℚ) ^ N, by push_cast; rfl⟩
  obtain ⟨a, ha_eq, ha_uniq⟩ :=
    (Real.existsUnique_ofDigits_eq_iff (by norm_num : 1 < 2) hν).mpr hnot_dyad
  have ha_dig : Real.digits ν 2 = a :=
    ha_uniq _ (Real.ofDigits_digits (by norm_num : 1 < 2) ⟨hν.1.le, hν.2⟩)
  let a' : ℕ → Fin 2 := Real.digits ν' 2
  have ha'_eq : Real.ofDigits a' = ν' :=
    Real.ofDigits_digits (by norm_num : 1 < 2) ⟨hν'.1.le, hν'.2⟩
  have htail_dig : (fun i : ℕ ↦ a' (i + K)) = fun i : ℕ ↦ a (i + K) := by
    ext i
    have hbd := hK (i + K + 1) (by omega)
    rw [bdig_succ_eq_digits, bdig_succ_eq_digits, Int.fract_eq_self.mpr ⟨hν'.1.le, hν'.2⟩,
      Int.fract_eq_self.mpr ⟨hν.1.le, hν.2⟩, ha_dig] at hbd
    exact_mod_cast hbd
  let num : ℤ := ∑ i ∈ Finset.range K, ((a' i : ℤ) - (a i : ℤ)) * (2 : ℤ) ^ (K - 1 - i)
  have hdiff : ν' - ν = (num : ℝ) / (2 : ℝ) ^ K := by
    have h1 := Real.mul_pow_ofDigits_eq a' K
    have h2 := Real.mul_pow_ofDigits_eq a K
    rw [ha'_eq, htail_dig, Nat.cast_ofNat] at h1
    rw [ha_eq, Nat.cast_ofNat] at h2
    have hK0 : (2 : ℝ) ^ K ≠ 0 := by positivity
    rw [eq_div_iff hK0, sub_mul]
    have hnum_cast : (num : ℝ) =
        (∑ i ∈ Finset.range K, (a' i : ℝ) * (2 : ℝ) ^ (K - 1 - i)) -
          ∑ i ∈ Finset.range K, (a i : ℝ) * (2 : ℝ) ^ (K - 1 - i) := by
      dsimp [num]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  rw [sameTail_iff, hdiff]
  exact div_two_pow_mem_dyadicSubring num K

/-! ### Digit-shift and complementation bounds -/

private lemma cnt_add (z : ℝ) (A B : ℕ) :
    cnt z (A + B) = cnt z A + ∑ j ∈ Finset.range B, bdig z (A + 1 + j) := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [← add_assoc, cnt_succ, ih, Finset.sum_range_succ, add_assoc,
      show A + B + 1 = A + 1 + B by omega]

private lemma sum_range_bdig_nonneg (z : ℝ) (A B : ℕ) :
    0 ≤ ∑ j ∈ Finset.range B, bdig z (A + j) :=
  Finset.sum_nonneg fun j _ ↦ bdig_nonneg z (A + j)

private lemma sum_range_bdig_le (z : ℝ) (A B : ℕ) :
    ∑ j ∈ Finset.range B, bdig z (A + j) ≤ (B : ℤ) :=
  (Finset.sum_le_sum fun j _ ↦ bdig_le_one z (A + j)).trans_eq (by simp)

/-- Uniform digit-sum difference bound when `bdig a (k + s) = bdig b k` for all `k ≥ K`. -/
theorem abs_cnt_sub_le {a b : ℝ} {s K : ℕ}
    (h : ∀ k ≥ K, bdig a (k + s) = bdig b k) (N : ℕ) :
    |cnt a N - cnt b N| ≤ (K : ℤ) + 2 * (s : ℤ) := by
  by_cases hN : K + s ≤ N
  · let R := N - (K + s)
    have ha : cnt a N = cnt a (K + s) + ∑ j ∈ Finset.range R, bdig a (K + s + 1 + j) := by
      conv_lhs => rw [show N = K + s + R by omega]
      exact cnt_add a (K + s) R
    have hb : cnt b N = cnt b K + ∑ j ∈ Finset.range R, bdig b (K + 1 + j) +
        ∑ j ∈ Finset.range s, bdig b (K + R + 1 + j) := by
      conv_lhs => rw [show N = K + R + s by omega]
      rw [cnt_add b (K + R) s, cnt_add b K R]
    have hmid :
        ∑ j ∈ Finset.range R, bdig a (K + s + 1 + j) =
          ∑ j ∈ Finset.range R, bdig b (K + 1 + j) :=
      Finset.sum_congr rfl fun j _ ↦ by
        simpa [show K + 1 + j + s = K + s + 1 + j by omega] using
          h (K + 1 + j) (by omega : K + 1 + j ≥ K)
    have hca0 := cnt_nonneg a (K + s); have hca1 := cnt_le a (K + s)
    have hcb0 := cnt_nonneg b K; have hcb1 := cnt_le b K
    have hs0 := sum_range_bdig_nonneg b (K + R + 1) s
    have hs1 := sum_range_bdig_le b (K + R + 1) s
    rw [abs_le, ha, hb, hmid]; push_cast at hca1; omega
  · have hca0 := cnt_nonneg a N; have hca1 := cnt_le a N
    have hcb0 := cnt_nonneg b N; have hcb1 := cnt_le b N
    rw [abs_le]; omega

/-- If `bdig a (k + s) = bdig b k` for all `k ≥ K`, then `freq a N - freq b N → 0` as `N → ∞`. -/
theorem tendsto_freq_sub {a b : ℝ} {s K : ℕ}
    (h : ∀ k ≥ K, bdig a (k + s) = bdig b k) :
    Filter.Tendsto (fun N ↦ freq a N - freq b N) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (K : ℝ) + 2 * (s : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  rw [Real.norm_eq_abs, freq_def, freq_def, ← sub_div, abs_div,
    abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
  have hle : |(cnt a N : ℝ) - (cnt b N : ℝ)| ≤ (K : ℝ) + 2 * (s : ℝ) := by
    exact_mod_cast abs_cnt_sub_le h N
  gcongr

/-- Uniform complementary digit-sum bound when `bdig a (k + s) = 1 - bdig b k` for all `k ≥ K`. -/
theorem abs_cnt_add_sub_le {a b : ℝ} {s K : ℕ}
    (h : ∀ k ≥ K, bdig a (k + s) = 1 - bdig b k) (N : ℕ) :
    |cnt a N + cnt b N - (N : ℤ)| ≤ (K : ℤ) + 2 * (s : ℤ) := by
  by_cases hN : K + s ≤ N
  · let R := N - (K + s)
    have ha : cnt a N = cnt a (K + s) + ∑ j ∈ Finset.range R, bdig a (K + s + 1 + j) := by
      conv_lhs => rw [show N = K + s + R by omega]
      exact cnt_add a (K + s) R
    have hb : cnt b N = cnt b K + ∑ j ∈ Finset.range R, bdig b (K + 1 + j) +
        ∑ j ∈ Finset.range s, bdig b (K + R + 1 + j) := by
      conv_lhs => rw [show N = K + R + s by omega]
      rw [cnt_add b (K + R) s, cnt_add b K R]
    have hmid :
        (∑ j ∈ Finset.range R, bdig a (K + s + 1 + j)) +
          (∑ j ∈ Finset.range R, bdig b (K + 1 + j)) = (R : ℤ) := by
      rw [← Finset.sum_add_distrib]
      calc
        ∑ j ∈ Finset.range R, (bdig a (K + s + 1 + j) + bdig b (K + 1 + j))
          = ∑ _j ∈ Finset.range R, (1 : ℤ) :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hj := h (K + 1 + j) (by omega : K + 1 + j ≥ K)
              rw [show K + s + 1 + j = K + 1 + j + s by omega, hj]; ring
        _ = (R : ℤ) := by simp
    have hca0 := cnt_nonneg a (K + s); have hca1 := cnt_le a (K + s)
    have hcb0 := cnt_nonneg b K; have hcb1 := cnt_le b K
    have hs0 := sum_range_bdig_nonneg b (K + R + 1) s
    have hs1 := sum_range_bdig_le b (K + R + 1) s
    have hN_cast : (N : ℤ) = (K : ℤ) + (s : ℤ) + (R : ℤ) := by omega
    rw [abs_le, ha, hb, hN_cast]; push_cast at hca1; omega
  · have hca0 := cnt_nonneg a N; have hca1 := cnt_le a N
    have hcb0 := cnt_nonneg b N; have hcb1 := cnt_le b N
    rw [abs_le]; omega

/-- If `bdig a (k + s) = 1 - bdig b k` for all `k ≥ K`, then `freq a N + freq b N → 1` as
`N → ∞`. -/
theorem tendsto_freq_add {a b : ℝ} {s K : ℕ}
    (h : ∀ k ≥ K, bdig a (k + s) = 1 - bdig b k) :
    Filter.Tendsto (fun N ↦ freq a N + freq b N) Filter.atTop (nhds 1) := by
  suffices h0 : Filter.Tendsto (fun N ↦ freq a N + freq b N - 1) Filter.atTop (nhds 0) by
    simpa using h0.add_const (1 : ℝ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (K : ℝ) + 2 * (s : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hrew : freq a N + freq b N - 1 = ((cnt a N : ℝ) + (cnt b N : ℝ) - (N : ℝ)) / (N : ℝ) := by
    rw [freq_def, freq_def]; field_simp [hN0]
  rw [Real.norm_eq_abs, hrew, abs_div, abs_of_nonneg (a := (N : ℝ)) (Nat.cast_nonneg N)]
  have hle : |(cnt a N : ℝ) + (cnt b N : ℝ) - (N : ℝ)| ≤ (K : ℝ) + 2 * (s : ℝ) := by
    exact_mod_cast abs_cnt_add_sub_le h N
  gcongr

/-! ### Carry-stop prefix agreement and single-bit addition -/

private lemma floor_eq_of_le {z w : ℝ} {k j : ℕ} (hkj : k ≤ j)
    (h : ⌊(2 : ℝ) ^ j * w⌋ = ⌊(2 : ℝ) ^ j * z⌋) :
    ⌊(2 : ℝ) ^ k * w⌋ = ⌊(2 : ℝ) ^ k * z⌋ := by
  induction j with
  | zero => simp only [Nat.le_zero.mp hkj]; exact h
  | succ j ih =>
    rcases eq_or_lt_of_le hkj with rfl | hlt
    · exact h
    · apply ih (Nat.lt_succ_iff.mp hlt)
      have hw := floor_two_pow_succ w j; have hz := floor_two_pow_succ z j
      have hw0 := bdig_nonneg w (j + 1); have hw1 := bdig_le_one w (j + 1)
      have hz0 := bdig_nonneg z (j + 1); have hz1 := bdig_le_one z (j + 1)
      omega

/-- If `bdig z m = 0` and `⌊2 ^ m * z⌋ ≤ ⌊2 ^ m * w⌋ ≤ ⌊2 ^ m * z⌋ + 1`, then `w` and `z` have
equal scaled floors `⌊2 ^ k * w⌋ = ⌊2 ^ k * z⌋` at every index `k < m`. -/
theorem floor_agree {z w : ℝ} {m : ℕ} (hz : bdig z m = 0)
    (h1 : ⌊(2 : ℝ) ^ m * z⌋ ≤ ⌊(2 : ℝ) ^ m * w⌋)
    (h2 : ⌊(2 : ℝ) ^ m * w⌋ ≤ ⌊(2 : ℝ) ^ m * z⌋ + 1) {k : ℕ} (hk : k < m) :
    ⌊(2 : ℝ) ^ k * w⌋ = ⌊(2 : ℝ) ^ k * z⌋ := by
  have hm_eq : m = m - 1 + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
  have hstep : ⌊(2 : ℝ) ^ (m - 1) * w⌋ = ⌊(2 : ℝ) ^ (m - 1) * z⌋ := by
    have hzw := floor_two_pow_succ w (m - 1); have hzz := floor_two_pow_succ z (m - 1)
    rw [← hm_eq] at hzw hzz
    have hw0 := bdig_nonneg w m; have hw1 := bdig_le_one w m
    omega
  exact floor_eq_of_le (by omega : k ≤ m - 1) hstep

/-- Under a `0`-digit carry barrier at position `m`, `w` and `z` agree in every dyadic coordinate
`bdig w k = bdig z k` for `k < m`. -/
theorem bdig_agree {z w : ℝ} {m : ℕ} (hz : bdig z m = 0)
    (h1 : ⌊(2 : ℝ) ^ m * z⌋ ≤ ⌊(2 : ℝ) ^ m * w⌋)
    (h2 : ⌊(2 : ℝ) ^ m * w⌋ ≤ ⌊(2 : ℝ) ^ m * z⌋ + 1) {k : ℕ} (hk : k < m) :
    bdig w k = bdig z k := by rw [bdig_def, bdig_def, floor_agree hz h1 h2 hk]

/-- Under a `0`-digit carry barrier at position `m`, `cnt w N = cnt z N` for every horizon
`N < m`. -/
theorem cnt_agree {z w : ℝ} {m N : ℕ} (hz : bdig z m = 0)
    (h1 : ⌊(2 : ℝ) ^ m * z⌋ ≤ ⌊(2 : ℝ) ^ m * w⌋)
    (h2 : ⌊(2 : ℝ) ^ m * w⌋ ≤ ⌊(2 : ℝ) ^ m * z⌋ + 1) (hN : N < m) :
    cnt w N = cnt z N := by
  rw [cnt_def, cnt_def]
  exact Finset.sum_congr rfl fun k hk ↦
    bdig_agree hz h1 h2 (lt_of_le_of_lt (Finset.mem_Icc.mp hk).2 hN)

/-- Adding `2 ^ (-n)` at a `0`-digit position `bdig z n = 0` increases the partial `1`-count
`cnt z N` by at most `1` at every horizon `N`. -/
theorem cnt_add_pow {z : ℝ} {n : ℕ} (hz : bdig z n = 0) (N : ℕ) :
    cnt (z + (2 : ℝ) ^ (-(n : ℤ))) N ≤ cnt z N + 1 := by
  let w : ℝ := z + (2 : ℝ) ^ (-(n : ℤ))
  have hpow_n : (2 : ℝ) ^ n * w = (2 : ℝ) ^ n * z + ((1 : ℤ) : ℝ) := by
    dsimp [w]
    rw [mul_add, ← zpow_natCast (2 : ℝ) n, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      add_neg_cancel, zpow_zero, zpow_natCast, Int.cast_one]
  have hfl_n : ⌊(2 : ℝ) ^ n * w⌋ = ⌊(2 : ℝ) ^ n * z⌋ + 1 := by
    rw [hpow_n, Int.floor_add_intCast]
  have hdig : ∀ k : ℕ, bdig w k = bdig z k + if k = n then 1 else 0 := by
    intro k
    rcases lt_trichotomy k n with hlt | rfl | hgt
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt.ne h), add_zero]
      exact bdig_agree hz (by omega) (by omega) hlt
    · simp only [↓reduceIte]
      have hwk : bdig w k = 1 := by
        rw [bdig_def, hfl_n]
        have hzmod : ⌊(2 : ℝ) ^ k * z⌋ % 2 = 0 := hz
        omega
      rw [hwk, hz]; norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.ne' h), add_zero]
      let d : ℕ := k - n
      have hk_eq : k = n + (d - 1 + 1) := by omega
      have hpow_k : (2 : ℝ) ^ k * w =
          (2 : ℝ) ^ k * z + ((2 * (2 : ℤ) ^ (d - 1) : ℤ) : ℝ) := by
        calc
          (2 : ℝ) ^ k * w = (2 : ℝ) ^ (d - 1 + 1) * ((2 : ℝ) ^ n * w) := by
            conv_lhs => rw [hk_eq, pow_add]
            ring
          _ = (2 : ℝ) ^ (d - 1 + 1) * ((2 : ℝ) ^ n * z + ((1 : ℤ) : ℝ)) := by rw [hpow_n]
          _ = (2 : ℝ) ^ k * z + ((2 * (2 : ℤ) ^ (d - 1) : ℤ) : ℝ) := by
            conv_rhs => rw [hk_eq, pow_add]
            push_cast
            rw [pow_succ']
            ring
      rw [bdig_def, bdig_def, hpow_k, Int.floor_add_intCast]; omega
  change cnt w N ≤ cnt z N + 1
  rw [cnt_def, cnt_def]
  have hsum : ∑ k ∈ Finset.Icc 1 N, bdig w k =
      (∑ k ∈ Finset.Icc 1 N, bdig z k) + ∑ k ∈ Finset.Icc 1 N, (if k = n then (1 : ℤ) else 0) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hdig k
  rw [hsum]
  have hcard : ∑ k ∈ Finset.Icc 1 N, (if k = n then (1 : ℤ) else 0) ≤ 1 := by
    rw [Finset.sum_boole]
    have hsub : ((Finset.Icc 1 N).filter fun k ↦ k = n) ⊆ {n} := fun k hk ↦
      Finset.mem_singleton.mpr (Finset.mem_filter.mp hk).2
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton n)
  linarith

/-! ### Infinitely many zero digits and frequency non-decrease -/

/-- Every real number `z` has a `0` dyadic coordinate strictly after any given index `M`. -/
theorem exists_zero_after (z : ℝ) (M : ℕ) : ∃ m > M, bdig z m = 0 := by
  by_contra hno
  push Not at hno
  have hall_one : ∀ m > M, bdig z m = 1 := fun m hm ↦ by
    rcases bdig_eq_zero_or_one z m with h0 | h1
    · exact False.elim (hno m hm h0)
    · exact h1
  have hfl : ∀ d : ℕ,
      ⌊(2 : ℝ) ^ (M + d) * z⌋ = (2 : ℤ) ^ d * ⌊(2 : ℝ) ^ M * z⌋ + ((2 : ℤ) ^ d - 1) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, floor_two_pow_succ, ih, hall_one (M + d + 1) (by omega), pow_succ']; ring
  let δ : ℝ := 1 - Int.fract ((2 : ℝ) ^ M * z)
  have hδ_pos : 0 < δ := sub_pos.mpr (Int.fract_lt_one ((2 : ℝ) ^ M * z))
  have hbound : ∀ d : ℕ, (2 : ℝ) ^ d * δ ≤ 1 := fun d ↦ by
    have hle := Int.floor_le ((2 : ℝ) ^ (M + d) * z)
    rw [hfl d, pow_add] at hle
    push_cast at hle
    have hfract_add := Int.fract_add_floor ((2 : ℝ) ^ M * z)
    have hδ_def : δ = 1 - Int.fract ((2 : ℝ) ^ M * z) := rfl
    nlinarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  have hpow_gt : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast K.lt_two_pow_self
  have h1 : 1 < (K : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hK
  nlinarith [mul_lt_mul_of_pos_right hpow_gt hδ_pos, hbound K]

/-- For every `z : ℝ` and `M ≥ 1`, there is an index `m > M` with `bdig z m = 0` and
`freq z M ≤ freq z (m - 1)`. -/
theorem exists_zero_freq (z : ℝ) {M : ℕ} (hM : 1 ≤ M) :
    ∃ m > M, bdig z m = 0 ∧ freq z M ≤ freq z (m - 1) := by
  classical
  have hex : ∃ m, m > M ∧ bdig z m = 0 := exists_zero_after z M
  let m : ℕ := Nat.find hex
  obtain ⟨hm_gt, hm_zero⟩ := Nat.find_spec hex
  refine ⟨m, hm_gt, hm_zero, ?_⟩
  let d : ℕ := m - 1 - M
  have hm1 : m - 1 = M + d := by omega
  have hcnt : cnt z (m - 1) = cnt z M + (d : ℤ) := by
    rw [hm1, cnt_add z M d]
    have hones : ∑ j ∈ Finset.range d, bdig z (M + 1 + j) = (d : ℤ) := by
      calc
        ∑ j ∈ Finset.range d, bdig z (M + 1 + j) = ∑ _j ∈ Finset.range d, (1 : ℤ) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hj_lt : j < d := Finset.mem_range.mp hj
            have hmin := Nat.find_min hex (by omega : M + 1 + j < m)
            rcases bdig_eq_zero_or_one z (M + 1 + j) with h0 | h1
            · exact False.elim (hmin ⟨by omega, h0⟩)
            · exact h1
        _ = (d : ℤ) := by simp
    rw [hones]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hMd_pos : (0 : ℝ) < ((M + d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le hM (Nat.le_add_right M d))
  rw [freq_def, freq_def, hcnt, hm1, div_le_div_iff₀ hM_pos hMd_pos]
  have hcnt_le : (cnt z M : ℝ) ≤ (M : ℝ) := by exact_mod_cast cnt_le z M
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hcnt_le (Nat.cast_nonneg d)]

end Papers.arxiv_2610_21899
