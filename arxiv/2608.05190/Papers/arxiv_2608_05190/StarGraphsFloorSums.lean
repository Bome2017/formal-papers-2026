module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, Gerard Sayson, "Some
   Generalizations of the Bridge and Torch Problem", arXiv:2608.05190 (v1),
   https://arxiv.org/abs/2608.05190v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_05190.CapacityTwo
public import Papers.arxiv_2608_05190.StarGraphs

/-!
# Star Graph Specializations and Partial Floor-Sum Identities

Formalization of the specializations and partial floor-sum identities at the end of Section 4 of
*"Some Generalizations of the Bridge and Torch Problem"* (`arXiv:2608.05190v1`) by Pang Ern Thang
and Gerard Sayson:

- Large-capacity / many-torch regime `m = min k t ≥ ⌈n / 2⌉` (`starMinTime_eq_self_of_ceil_le_min`,
  giving `T(n, k, t) = n`).
- Single-leaf star graph `k = 1` with `t ≥ ⌈n / 2⌉` (`starMinTime_one_eq_floor`, giving
  `T(n, 1, t) = ⌊(n + 1)^2 / 4⌋`, together with `starMinTime_one_le_floor` and the direct
  comparison `starMinTime_one_le_minCrossingTime_two` proving `T(n, 1, t) ≤ T(n)` for `n ≥ 2`).
- Recovery of partial floor-sum identities for `∑ j ≤ n + 2k - 1, ⌊j / (2k)⌋`
  (`sum_floor_div_two_mul`) and the `k = 2` identities (`OEIS A130519`) for
  `∑ j ≤ n + 3, ⌊j / 4⌋` (`sum_floor_div_four_add_three`) and `∑ j ≤ n, ⌊j / 4⌋`
  (`sum_floor_div_four` and `sum_floor_div_four_int`).

## Main declarations

- `Papers.arxiv_2608_05190.starMinTime_eq_self_of_ceil_le_min`
- `Papers.arxiv_2608_05190.starMinTime_one_eq_floor`
- `Papers.arxiv_2608_05190.starMinTime_one_le_floor`
- `Papers.arxiv_2608_05190.starMinTime_one_le_minCrossingTime_two`
- `Papers.arxiv_2608_05190.sum_floor_div_two_mul`
- `Papers.arxiv_2608_05190.sum_floor_div_four_add_three`
- `Papers.arxiv_2608_05190.sum_floor_div_four`
- `Papers.arxiv_2608_05190.sum_floor_div_four_int`
- `Papers.arxiv_2608_05190.fig7_star_table`

## Source correspondence

- Section 4 specializations, partial floor-sum identities, and Figure 7 table (`for_jis.tex`
  lines 660–695 of `arXiv:2608.05190v1`).

## Formalization Notes

None in Section 4 statements; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2608_05190

/-! ### Specializations of Theorem 13 -/

/-- When `m = min k t ≥ ⌈n / 2⌉` (`n ≥ 1`), all `n` people reach the leaves in a single outward
parallel step (`s = 1`) and `starMinTime n k t = n`. -/
theorem starMinTime_eq_self_of_ceil_le_min {n k t : ℕ} (hn : 1 ≤ n)
    (hm : Nat.ceil ((n : ℝ) / 2) ≤ min k t) :
    starMinTime n k t = n := by
  have hceil_half : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
    simpa using natCeil_div_eq n 2 (by omega)
  have hm_ge : (n + 1) / 2 ≤ min k t := hceil_half ▸ hm
  have hk : 1 ≤ k := by omega
  have ht1 : 1 ≤ t := by omega
  have ht : Nat.ceil ((n : ℝ) / 2) ≤ t := le_trans hm (min_le_right k t)
  rw [starMinTime_eq_of_ceil_le hk ht1 ht]
  have hs1 : Nat.ceil ((n : ℝ) / (2 * (min k t : ℝ))) = 1 := by
    rw [show (2 : ℝ) * (min k t : ℝ) = ((2 * min k t : ℕ) : ℝ) by push_cast; rfl]
    rw [natCeil_div_eq n (2 * min k t) (by omega)]
    apply le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    · exact Nat.div_pos (by omega) (by omega)
  simp [hs1]

/-- For a single-leaf star graph (`k = 1`) with `t ≥ ⌈n / 2⌉`,
`starMinTime n 1 t = (n + 1) ^ 2 / 4`. -/
theorem starMinTime_one_eq_floor {n t : ℕ} (ht : Nat.ceil ((n : ℝ) / 2) ≤ t) :
    starMinTime n 1 t = (n + 1) ^ 2 / 4 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have hzero : starMinTime 0 1 t ≤ 0 :=
      starMinTime_le (.nil (starInitialState 0 1 t)) (fun p ↦ p.elim0)
    omega
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hceil_half : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
      simpa using natCeil_div_eq n 2 (by omega)
    have ht1 : 1 ≤ t := by omega
    rw [starMinTime_eq_of_ceil_le le_rfl ht1 ht]
    have hm1 : min 1 t = 1 := min_eq_left ht1
    rw [hm1]
    have hs_eq : Nat.ceil ((n : ℝ) / (2 * ((1 : ℕ) : ℝ))) = (n + 1) / 2 := by
      simpa using natCeil_div_eq n 2 (by omega)
    rw [hs_eq]
    rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · have hdiv : (q + q + 1) / 2 = q := by omega
      rw [hdiv]
      rcases q with _ | q'
      · simp
      · simp only [Nat.add_sub_cancel]
        have hsub : 1 * (q' + 1) * q' ≤ (q' + 1) * (q' + 1 + (q' + 1)) := by nlinarith
        have hsq : ((q' + 1 + (q' + 1) + 1) ^ 2) / 4 = (q' + 1) * (q' + 1) + (q' + 1) := by
          have heq : (q' + 1 + (q' + 1) + 1) ^ 2 = 1 + ((q' + 1) * (q' + 1) + (q' + 1)) * 4 := by
            ring
          rw [heq, Nat.add_mul_div_right _ _ (by omega)]
          simp
        rw [hsq]
        zify [hsub]
        ring
    · have hdiv : (2 * q + 1 + 1) / 2 = q + 1 := by omega
      rw [hdiv]
      simp only [Nat.add_sub_cancel]
      have hsub : 1 * (q + 1) * q ≤ (q + 1) * (2 * q + 1) := by nlinarith
      have hsq : ((2 * q + 1 + 1) ^ 2) / 4 = (q + 1) * (q + 1) := by
        have heq : (2 * q + 1 + 1) ^ 2 = ((q + 1) * (q + 1)) * 4 := by ring
        rw [heq, Nat.mul_div_cancel _ (by omega)]
      rw [hsq]
      zify [hsub]
      ring

/-- Comparison of `T(n, 1, t)` with `(n^2 + 12n - 20) / 4` for `n ≥ 2` and `t ≥ ⌈n / 2⌉`. -/
theorem starMinTime_one_le_floor {n t : ℕ} (hn : 2 ≤ n)
    (ht : Nat.ceil ((n : ℝ) / 2) ≤ t) :
    starMinTime n 1 t ≤ (n ^ 2 + 12 * n - 20) / 4 := by
  rw [starMinTime_one_eq_floor ht]
  rcases eq_or_ne n 2 with rfl | hn2
  · norm_num
  · have hn3 : 3 ≤ n := by omega
    refine Nat.div_le_div_right ?_
    have hge20 : 20 ≤ n ^ 2 + 12 * n := by nlinarith
    zify [hge20]
    have hnz : (3 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn3
    nlinarith

/-- Direct comparison `T(n, 1, t) ≤ T(n)` between the single-edge multi-torch star graph (`k = 1`,
`t ≥ ⌈n / 2⌉`) and the single-torch capacity-two bridge problem (`minCrossingTime 2 n`) for all
`n ≥ 2`. -/
theorem starMinTime_one_le_minCrossingTime_two {n t : ℕ} (hn : 2 ≤ n)
    (ht : Nat.ceil ((n : ℝ) / 2) ≤ t) :
    starMinTime n 1 t ≤ minCrossingTime 2 n := by
  refine le_trans (starMinTime_one_le_floor hn ht) ?_
  have heq := minCrossingTime_two_eq hn
  have hge20 : 20 ≤ n ^ 2 + 12 * n := by nlinarith
  rcases Nat.even_or_odd n with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have hq1 : 1 ≤ q := by omega
    have hmod : (q + q) % 2 = 0 := by omega
    have hnum : (q + q) ^ 2 + 12 * (q + q) - 20 = (q ^ 2 + 6 * q - 5) * 4 := by
      have h5 : 5 ≤ q ^ 2 + 6 * q := by nlinarith
      zify [hge20, h5]
      ring
    rw [hnum, Nat.mul_div_cancel _ (by omega)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), add_zero] at heq
    push_cast at heq
    have h5 : 5 ≤ q ^ 2 + 6 * q := by nlinarith
    zify [h5]
    nlinarith
  · have hq1 : 1 ≤ q := by omega
    have hmod : (2 * q + 1) % 2 ≠ 0 := by omega
    have hnum : (2 * q + 1) ^ 2 + 12 * (2 * q + 1) - 20 = 1 + (q ^ 2 + 7 * q - 2) * 4 := by
      have h2 : 2 ≤ q ^ 2 + 7 * q := by nlinarith
      zify [hge20, h2]
      ring
    rw [hnum, Nat.add_mul_div_right _ _ (by omega)]
    have h14 : 1 / 4 = 0 := rfl
    rw [h14, Nat.zero_add]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod)] at heq
    push_cast at heq
    have h2 : 2 ≤ q ^ 2 + 7 * q := by nlinarith
    zify [h2]
    nlinarith

/-! ### Partial Floor-Sum Identities -/

private lemma sum_range_mul_div_two_mul (k M : ℕ) (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (2 * k * M), j / (2 * k) = k * M * (M - 1) := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hle : 2 * k * m ≤ 2 * k * (m + 1) := by nlinarith
    rw [← Finset.sum_range_add_sum_Ico _ hle, ih]
    have hconst : ∀ j ∈ Finset.Ico (2 * k * m) (2 * k * (m + 1)), j / (2 * k) = m := by
      intro j hj
      rw [Finset.mem_Ico] at hj
      have hmul_le : m * (2 * k) ≤ j := by rw [Nat.mul_comm]; exact hj.1
      have hj_lt : j < 2 * k + m * (2 * k) := by
        rw [Nat.mul_comm m (2 * k), Nat.add_comm]
        linarith [hj.2]
      have hsub : j = (j - m * (2 * k)) + m * (2 * k) := (Nat.sub_add_cancel hmul_le).symm
      have hlt_rem : j - m * (2 * k) < 2 * k := (Nat.sub_lt_iff_lt_add hmul_le).mpr hj_lt
      rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hlt_rem, Nat.zero_add]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    have hcard : 2 * k * (m + 1) - 2 * k * m = 2 * k := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]
    rw [hcard]
    rcases m with _ | m'
    · simp
    · simp only [Nat.add_sub_cancel]
      ring

/-- General floor-sum identity for `2k`: for all `k ≥ 1` and `n ≥ 0`,
`∑ j ∈ Finset.range (n + 2 * k), j / (2 * k) = T(n, k, ⌈n / 2⌉)`. -/
theorem sum_floor_div_two_mul {n k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.range (n + 2 * k), j / (2 * k) =
      starMinTime n k (Nat.ceil ((n : ℝ) / 2)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · have hzero : ∑ j ∈ Finset.range (0 + 2 * k), j / (2 * k) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact Nat.div_eq_of_lt (by omega)
    have hsm : starMinTime 0 k (Nat.ceil (((0 : ℕ) : ℝ) / 2)) ≤ 0 :=
      starMinTime_le (.nil (starInitialState 0 k _)) (fun p ↦ p.elim0)
    rw [hzero, Nat.eq_zero_of_le_zero hsm]
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hceil_half : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
      simpa using natCeil_div_eq n 2 (by omega)
    have ht1 : 1 ≤ Nat.ceil ((n : ℝ) / 2) := by omega
    rw [starMinTime_eq_of_ceil_le hk ht1 le_rfl]
    rcases le_or_gt n (2 * k) with hle | hgt
    · have hceil_le : Nat.ceil ((n : ℝ) / 2) ≤ k := by
        rw [hceil_half]
        omega
      have hm_eq : min k (Nat.ceil ((n : ℝ) / 2)) = Nat.ceil ((n : ℝ) / 2) :=
        min_eq_right hceil_le
      rw [hm_eq]
      set t := Nat.ceil ((n : ℝ) / 2)
      have ht_eq : t = (n + 1) / 2 := hceil_half
      have hs1 : Nat.ceil ((n : ℝ) / (2 * (t : ℝ))) = 1 := by
        rw [show (2 : ℝ) * (t : ℝ) = ((2 * t : ℕ) : ℝ) by push_cast; rfl]
        rw [natCeil_div_eq n (2 * t) (by omega)]
        apply le_antisymm
        · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
        · exact Nat.div_pos (by omega) (by omega)
      rw [hs1]
      have hsplit : 2 * k ≤ n + 2 * k := by omega
      rw [← Finset.sum_range_add_sum_Ico _ hsplit]
      have hlow : ∑ j ∈ Finset.range (2 * k), j / (2 * k) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ Nat.div_eq_of_lt (Finset.mem_range.mp hj)
      have hhigh : ∀ j ∈ Finset.Ico (2 * k) (n + 2 * k), j / (2 * k) = 1 := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hsub : j = (j - 2 * k) + 1 * (2 * k) := by omega
        rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
      rw [hlow, Finset.sum_congr rfl hhigh, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      omega
    · have hk_le : k ≤ Nat.ceil ((n : ℝ) / 2) := by
        rw [hceil_half]
        omega
      have hm_eq : min k (Nat.ceil ((n : ℝ) / 2)) = k := min_eq_left hk_le
      rw [hm_eq]
      have hs_eq : Nat.ceil ((n : ℝ) / (2 * (k : ℝ))) = (n + 2 * k - 1) / (2 * k) := by
        simpa [Nat.cast_mul] using natCeil_div_eq n (2 * k) (by omega)
      rw [hs_eq]
      set q := (n - 1) / (2 * k)
      set r := (n - 1) % (2 * k)
      have hr : r < 2 * k := Nat.mod_lt (n - 1) (by omega)
      have hdivmod : 2 * k * q + r = n - 1 := by
        simpa [q, r, Nat.mul_comm] using Nat.div_add_mod (n - 1) (2 * k)
      have hn_eq : n = 2 * k * q + r + 1 := by omega
      have hs_val : (n + 2 * k - 1) / (2 * k) = q + 1 := by
        have h1 : n + 2 * k - 1 = 2 * k * q + r + 2 * k := by omega
        have heq : n + 2 * k - 1 = r + (q + 1) * (2 * k) := by
          rw [h1]
          ring
        rw [heq, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]
      rw [hs_val]
      have hmul : 2 * k * (q + 1) = 2 * k * q + 2 * k := by ring
      have hsplit : 2 * k * (q + 1) ≤ n + 2 * k := by
        rw [hn_eq, hmul]
        omega
      rw [← Finset.sum_range_add_sum_Ico _ hsplit, sum_range_mul_div_two_mul k (q + 1) hk]
      have hhigh : ∀ j ∈ Finset.Ico (2 * k * (q + 1)) (n + 2 * k), j / (2 * k) = q + 1 := by
        intro j hj
        rw [Finset.mem_Ico] at hj
        have hmul_le : (q + 1) * (2 * k) ≤ j := by rw [Nat.mul_comm]; exact hj.1
        have hj_lt : j < 2 * k + (q + 1) * (2 * k) := by
          rw [Nat.mul_comm (q + 1) (2 * k)]
          linarith [hj.2, hn_eq, hmul, hr]
        have hsub : j = (j - (q + 1) * (2 * k)) + (q + 1) * (2 * k) :=
          (Nat.sub_add_cancel hmul_le).symm
        have hltM : j - (q + 1) * (2 * k) < 2 * k := (Nat.sub_lt_iff_lt_add hmul_le).mpr hj_lt
        rw [hsub, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hltM, Nat.zero_add]
      rw [Finset.sum_congr rfl hhigh, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      have hcard_eq : n + 2 * k - 2 * k * (q + 1) = r + 1 := by
        rw [hn_eq, hmul]
        omega
      have hbound : k * (q + 1) * (q + 1 - 1) ≤ (q + 1) * n := by
        simp only [Nat.add_sub_cancel]
        rw [hn_eq]
        nlinarith
      rw [hcard_eq]
      zify [hbound]
      have hnz : (n : ℤ) = 2 * (k : ℤ) * (q : ℤ) + (r : ℤ) + 1 := by exact_mod_cast hn_eq
      simp only [Nat.add_sub_cancel]
      rw [hnz]
      ring

/-- Partial floor-sum identity for `j / 4` up to `n + 3` (`OEIS A130519`):
`∑ j ∈ Finset.range (n + 4), j / 4 = ⌈n / 4⌉ * (n - 2 * (⌈n / 4⌉ - 1))`. -/
theorem sum_floor_div_four_add_three (n : ℕ) :
    ∑ j ∈ Finset.range (n + 4), j / 4 =
      Nat.ceil ((n : ℝ) / 4) * (n - 2 * (Nat.ceil ((n : ℝ) / 4) - 1)) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    have hceil_half : Nat.ceil ((n : ℝ) / 2) = (n + 1) / 2 := by
      simpa using natCeil_div_eq n 2 (by omega)
    have ht1 : 1 ≤ Nat.ceil ((n : ℝ) / 2) := by omega
    have h := sum_floor_div_two_mul (n := n) (k := 2) (by omega)
    have hdiv : (2 * 2 : ℕ) = 4 := rfl
    simp only [hdiv] at h
    rw [h, starMinTime_eq_of_ceil_le (n := n) (k := 2) (by omega) ht1 le_rfl]
    rcases eq_or_ne n 1 with rfl | hn1'
    · have h12 : Nat.ceil ((1 : ℝ) / 2) = 1 :=
        le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
      have h14 : Nat.ceil ((1 : ℝ) / 4) = 1 :=
        le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
      simp only [Nat.cast_one]
      rw [h12]
      norm_num
      rw [h12, h14]
    · rcases eq_or_ne n 2 with rfl | hn2
      · have h12 : Nat.ceil ((1 : ℝ) / 2) = 1 :=
          le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
        have h22 : Nat.ceil ((2 : ℝ) / 2) = 1 :=
          le_antisymm (Nat.ceil_le.mpr (by norm_num)) (Nat.ceil_pos.mpr (by norm_num))
        simp only [Nat.cast_ofNat]
        rw [h22]
        norm_num
        rw [h12]
      · have hn3 : 3 ≤ n := by omega
        have hge2 : 2 ≤ Nat.ceil ((n : ℝ) / 2) := by
          rw [hceil_half]
          exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hm2 : min 2 (Nat.ceil ((n : ℝ) / 2)) = 2 := min_eq_left hge2
        simp only [hm2, Nat.cast_ofNat]
        have h4 : (2 : ℝ) * 2 = 4 := by norm_num
        rw [h4]
        set s := Nat.ceil ((n : ℝ) / 4)
        have hs_eq : s = (n + 3) / 4 := by
          simpa [s] using natCeil_div_eq n 4 (by omega)
        have h2s : 2 * (s - 1) ≤ n := by
          rw [hs_eq]
          have hsub : (n + 3) / 4 - 1 = (n - 1) / 4 := by
            have heq : n + 3 = (n - 1) + 1 * 4 := by omega
            rw [heq, Nat.add_mul_div_right _ _ (by omega)]
            omega
          rw [hsub]
          have := Nat.div_mul_le_self (n - 1) 4
          omega
        have hbound : 2 * s * (s - 1) ≤ s * n := by nlinarith
        zify [hbound, h2s]
        ring

/-- Shifted partial floor-sum identity for `j / 4` up to `n` (`n ≥ 3`):
`∑ j ∈ Finset.range (n + 1), j / 4 = ⌈(n - 3) / 4⌉ * ((n - 3) - 2 * (⌈(n - 3) / 4⌉ - 1))`. -/
theorem sum_floor_div_four {n : ℕ} (hn : 3 ≤ n) :
    ∑ j ∈ Finset.range (n + 1), j / 4 =
      Nat.ceil (((n - 3 : ℕ) : ℝ) / 4) *
        ((n - 3) - 2 * (Nat.ceil (((n - 3 : ℕ) : ℝ) / 4) - 1)) := by
  have h := sum_floor_div_four_add_three (n - 3)
  have hadd : (n - 3) + 4 = n + 1 := by omega
  rwa [hadd] at h

private lemma natCast_natCeil_eq_intCeil {x : ℝ} (hx : 0 ≤ x) :
    (Nat.ceil x : ℤ) = Int.ceil x := by
  rw [eq_comm, Int.ceil_eq_iff]
  refine ⟨?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (Nat.ceil x) with h0 | hpos
    · have hx0 : x ≤ 0 := Nat.ceil_eq_zero.mp h0
      rw [h0]
      norm_num
      linarith
    · have hlt : Nat.ceil x - 1 < Nat.ceil x := Nat.sub_lt hpos Nat.one_pos
      have hlt' : ((Nat.ceil x - 1 : ℕ) : ℝ) < x := Nat.lt_ceil.mp hlt
      rw [Nat.cast_sub hpos, Nat.cast_one] at hlt'
      exact_mod_cast hlt'
  · exact_mod_cast Nat.le_ceil x

/-- Integer version of the shifted partial floor-sum identity for `j / 4` valid for all `n ≥ 0`. -/
theorem sum_floor_div_four_int (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), ((j / 4 : ℕ) : ℤ)) =
      Int.ceil (((n : ℝ) - 3) / 4) *
        ((n : ℤ) - 3 - 2 * (Int.ceil (((n : ℝ) - 3) / 4) - 1)) := by
  rcases n with _ | _ | _ | _ | n''
  · have hc : Int.ceil (((0 : ℝ) - 3) / 4) = 0 := Int.ceil_eq_iff.mpr (by norm_num)
    norm_num [hc]
  · have hc : Int.ceil (((1 : ℝ) - 3) / 4) = 0 := Int.ceil_eq_iff.mpr (by norm_num)
    norm_num [Finset.sum_range_succ, hc]
  · have hc : Int.ceil (((2 : ℝ) - 3) / 4) = 0 := Int.ceil_eq_iff.mpr (by norm_num)
    norm_num [Finset.sum_range_succ, hc]
  · have hc : Int.ceil (((3 : ℝ) - 3) / 4) = 0 := Int.ceil_eq_iff.mpr (by norm_num)
    norm_num [Finset.sum_range_succ, hc]
  · set n := n'' + 4
    have hge : 3 ≤ n := by omega
    have hnat := sum_floor_div_four hge
    have hcast : ((∑ j ∈ Finset.range (n + 1), j / 4 : ℕ) : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((j / 4 : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [← hcast, hnat]
    have h2s : 2 * (Nat.ceil (((n - 3 : ℕ) : ℝ) / 4) - 1) ≤ n - 3 := by
      have hs_eq : Nat.ceil (((n - 3 : ℕ) : ℝ) / 4) = (n - 3 + 3) / 4 := by
        simpa using natCeil_div_eq (n - 3) 4 (by omega)
      rw [hs_eq]
      have hsub : (n - 3 + 3) / 4 - 1 = (n - 3 - 1) / 4 := by
        have heq : n - 3 + 3 = (n - 3 - 1) + 1 * 4 := by omega
        rw [heq, Nat.add_mul_div_right _ _ (by omega)]
        omega
      rw [hsub]
      have := Nat.div_mul_le_self (n - 3 - 1) 4
      omega
    have hpos : 0 < Nat.ceil (((n - 3 : ℕ) : ℝ) / 4) := by
      refine Nat.ceil_pos.mpr ?_
      have hsub_pos : 0 < n - 3 := by omega
      positivity
    have hsub : (((n - 3 : ℕ) : ℝ)) = (n : ℝ) - 3 := by
      rw [Nat.cast_sub hge]
      norm_num
    have h2s' : 2 * (Nat.ceil (((n : ℝ) - 3) / 4) - 1) ≤ n - 3 := hsub ▸ h2s
    have h1le : 1 ≤ Nat.ceil (((n : ℝ) - 3) / 4) := hsub ▸ hpos
    push_cast [h2s', hge, h1le]
    have hnonneg : (0 : ℝ) ≤ ((n : ℝ) - 3) / 4 := by
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      linarith
    rw [natCast_natCeil_eq_intCeil hnonneg]

/-! ### Star-Graph Table (`k = 2, ..., 6` and `n = 1, ..., 20`) -/

private lemma starMinTime_half_eq_floor_sum {n k : ℕ} (hk : 1 ≤ k) :
    starMinTime n k (Nat.ceil ((n : ℝ) / 2)) =
      ∑ j ∈ Finset.range (n + 2 * k), j / (2 * k) :=
  (sum_floor_div_two_mul hk).symm

/-- Exact values of `T(n, k, ⌈n / 2⌉) = starMinTime n k (Nat.ceil ((n : ℝ) / 2))` for
`k = 2, ..., 6` and `n = 1, ..., 20` (`OEIS` sequences `A130519`, `A174709`, `A118729`,
`A117804`, `A221912`). -/
theorem fig7_star_table :
    ((List.range 20).map fun i ↦ starMinTime (i + 1) 2 (Nat.ceil (((i + 1 : ℕ) : ℝ) / 2))) =
      [1, 2, 3, 4, 6, 8, 10, 12, 15, 18, 21, 24, 28, 32, 36, 40, 45, 50, 55, 60] ∧
    ((List.range 20).map fun i ↦ starMinTime (i + 1) 3 (Nat.ceil (((i + 1 : ℕ) : ℝ) / 2))) =
      [1, 2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 18, 21, 24, 27, 30, 33, 36, 40, 44] ∧
    ((List.range 20).map fun i ↦ starMinTime (i + 1) 4 (Nat.ceil (((i + 1 : ℕ) : ℝ) / 2))) =
      [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 18, 20, 22, 24, 27, 30, 33, 36] ∧
    ((List.range 20).map fun i ↦ starMinTime (i + 1) 5 (Nat.ceil (((i + 1 : ℕ) : ℝ) / 2))) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] ∧
    ((List.range 20).map fun i ↦ starMinTime (i + 1) 6 (Nat.ceil (((i + 1 : ℕ) : ℝ) / 2))) =
      [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 16, 18, 20, 22, 24, 26, 28] := by
  simp only [starMinTime_half_eq_floor_sum (by omega : 1 ≤ 2),
    starMinTime_half_eq_floor_sum (by omega : 1 ≤ 3),
    starMinTime_half_eq_floor_sum (by omega : 1 ≤ 4),
    starMinTime_half_eq_floor_sum (by omega : 1 ≤ 5),
    starMinTime_half_eq_floor_sum (by omega : 1 ≤ 6)]
  decide

end Papers.arxiv_2608_05190
