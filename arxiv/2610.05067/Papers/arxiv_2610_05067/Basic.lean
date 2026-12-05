module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Tino Brethouwer, Anne Buijsrogge,
   Robbert Fokkink, "Finite Stick Breaking Sequences", arXiv:2610.05067,
   https://arxiv.org/abs/2610.05067. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2610_05067.CircleSticks
public import Papers.arxiv_2610_05067.StickObservables

import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Classical de Bruijn-Erdős Bounds for Stick-Breaking Sequences

This module formalizes under standard Lean axioms the harmonic difference estimates,
untouched/unglued stick inequalities, finite prefix harmonic bounds, and classical de Bruijn-Erdős
asymptotic bounds on stick lengths and stick ratios for sequences on `UnitAddCircle`.
It publicly re-exports `Papers.arxiv_2610_05067.CircleSticks` and
`Papers.arxiv_2610_05067.StickObservables`.

## Main declarations

* `Papers.arxiv_2610_05067.harmonicDiff`,
  `Papers.arxiv_2610_05067.one_div_harmonicDiff_le_windowScaledMax`,
  `Papers.arxiv_2610_05067.windowScaledMin_le_one_div_two_mul_harmonicDiff`,
  `Papers.arxiv_2610_05067.one_div_harmonicDiff_le_prefixScaledMax`,
  `Papers.arxiv_2610_05067.prefixScaledMin_le_one_div_two_mul_harmonicDiff`.
* `Papers.arxiv_2610_05067.limsup_mul_stickMax_ge`,
  `Papers.arxiv_2610_05067.liminf_mul_stickMin_le`,
  `Papers.arxiv_2610_05067.exists_stickRatio_gt`,
  `Papers.arxiv_2610_05067.limsup_stickRatio_ge_two`.

## Source correspondence

* Section 2 (`eq:1`, `eq:2`, `eq:3`): classical asymptotic bounds of de Bruijn and Erdős.
* Section 3 (`lem:1`, `ineq:M_n`, `ineq:m_n`, `lem:2`): harmonic window bounds, untouched/unglued
  stick inequalities, and ratio lower bound.
-/

public section

namespace Papers.arxiv_2610_05067

/-! ### Harmonic differences and classical de Bruijn-Erdős bounds -/

/-- The harmonic difference `H_m - H_n` as a real number. -/
noncomputable def harmonicDiff (m n : ℕ) : ℝ := (harmonic m : ℝ) - (harmonic n : ℝ)

/-- Unfolding identity for `harmonicDiff`. -/
theorem harmonicDiff_def (m n : ℕ) : harmonicDiff m n = (harmonic m : ℝ) - (harmonic n : ℝ) := by
  rfl

/-- Expansion of `harmonicDiff (n + d) n` as a sum of `d` consecutive reciprocals. -/
theorem harmonicDiff_add_right (n d : ℕ) :
    harmonicDiff (n + d) n = ∑ k ∈ Finset.range d, 1 / ((n + 1 + k : ℕ) : ℝ) := by
  induction d with
  | zero => simp [harmonicDiff]
  | succ d ih =>
    rw [← add_assoc, harmonicDiff, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast,
      add_sub_right_comm, ← harmonicDiff, ih, Finset.sum_range_succ, one_div]
    congr 2; exact_mod_cast (by omega : n + d + 1 = n + 1 + d)

/-- `harmonicDiff m n` is strictly positive whenever `n < m`. -/
theorem harmonicDiff_pos {m n : ℕ} (h : n < m) : 0 < harmonicDiff m n := by
  rw [← Nat.add_sub_of_le h.le, harmonicDiff_add_right]
  exact Finset.sum_pos (fun _ _ ↦ by positivity) ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- Reciprocal-sum formula for `harmonicDiff (2 * n - 1) (n - 1)` when `1 ≤ n`. -/
theorem harmonicDiff_odd_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    harmonicDiff (2 * n - 1) (n - 1) = ∑ k ∈ Finset.range n, 1 / ((n + k : ℕ) : ℝ) := by
  have hm : 2 * n - 1 = (n - 1) + n := by omega
  rw [hm, harmonicDiff_add_right]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  congr 2; exact_mod_cast (by omega : n - 1 + 1 + k = n + k)

/-- Reciprocal-sum formula for `harmonicDiff (2 * n) n`. -/
theorem harmonicDiff_even_eq_sum (n : ℕ) :
    harmonicDiff (2 * n) n = ∑ k ∈ Finset.range n, 1 / ((n + 1 + k : ℕ) : ℝ) := by
  simpa [two_mul] using harmonicDiff_add_right n n

/-- The odd harmonic difference `n ↦ H_{2n-1} - H_{n-1}` is strictly decreasing on `{n | 1 ≤ n}`. -/
theorem strictAntiOn_harmonicDiff_odd :
    StrictAntiOn (fun n ↦ harmonicDiff (2 * n - 1) (n - 1)) {n | 1 ≤ n} := by
  have hstep : ∀ m ≥ 1,
      harmonicDiff (2 * (m + 1) - 1) ((m + 1) - 1) < harmonicDiff (2 * m - 1) (m - 1) := by
    intro m hm
    have hlhs : harmonicDiff (2 * (m + 1) - 1) ((m + 1) - 1) =
        (harmonic (2 * m - 1) : ℝ) + ((2 * m : ℕ) : ℝ)⁻¹ + ((2 * m + 1 : ℕ) : ℝ)⁻¹ -
          ((harmonic (m - 1) : ℝ) + (m : ℝ)⁻¹) := by
      have h1 : 2 * (m + 1) - 1 = (2 * m - 1) + 1 + 1 := by omega
      have h2 : (m + 1) - 1 = (m - 1) + 1 := by omega
      have h3 : (2 * m - 1) + 1 = 2 * m := by omega
      have h4 : (m - 1) + 1 = m := by omega
      rw [harmonicDiff, h1, h2, harmonic_succ, harmonic_succ, harmonic_succ, h3, h4]
      push_cast; ring
    rw [hlhs, harmonicDiff]
    have hlt : ((2 * m + 1 : ℕ) : ℝ)⁻¹ < ((2 * m : ℕ) : ℝ)⁻¹ :=
      inv_strictAnti₀ (by positivity) (by exact_mod_cast (by omega : 2 * m < 2 * m + 1))
    have hhalf : (((2 * m : ℕ) : ℝ)⁻¹) + (((2 * m : ℕ) : ℝ)⁻¹) = (m : ℝ)⁻¹ := by
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp; ring
    linarith
  intro a ha b hb hab
  have ha1 : 1 ≤ a := ha
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hab
  induction d with
  | zero => exact hstep a ha1
  | succ d ih =>
    have hprev : a + d + 1 ∈ {n | 1 ≤ n} := by dsimp; omega
    exact (hstep (a + d + 1) hprev).trans (ih hprev (by omega))

/-- The even harmonic difference `n ↦ H_{2n} - H_n` is strictly increasing on `{n | 1 ≤ n}`. -/
theorem strictMonoOn_harmonicDiff_even :
    StrictMonoOn (fun n ↦ harmonicDiff (2 * n) n) {n | 1 ≤ n} := by
  refine (strictMono_nat_of_lt_succ (fun n ↦ ?_)).strictMonoOn _
  have hrhs : harmonicDiff (2 * (n + 1)) (n + 1) =
      (harmonic (2 * n) : ℝ) + ((2 * n + 1 : ℕ) : ℝ)⁻¹ + ((2 * n + 2 : ℕ) : ℝ)⁻¹ -
        ((harmonic n : ℝ) + ((n + 1 : ℕ) : ℝ)⁻¹) := by
    have h1 : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    have h2 : 2 * n + 1 + 1 = 2 * n + 2 := rfl
    rw [harmonicDiff, h1, harmonic_succ, harmonic_succ, harmonic_succ, h2]
    push_cast; ring
  rw [hrhs, harmonicDiff]
  have hlt : ((2 * n + 2 : ℕ) : ℝ)⁻¹ < ((2 * n + 1 : ℕ) : ℝ)⁻¹ :=
    inv_strictAnti₀ (by positivity) (by exact_mod_cast (by omega : 2 * n + 1 < 2 * n + 2))
  have hhalf : (((2 * n + 2 : ℕ) : ℝ)⁻¹) + (((2 * n + 2 : ℕ) : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    push_cast; field_simp; ring
  linarith

/-- `harmonicDiff (2 * n) n` converges to `Real.log 2` as `n → ∞`. -/
theorem tendsto_harmonicDiff_even :
    Filter.Tendsto (fun n ↦ harmonicDiff (2 * n) n) Filter.atTop (nhds (Real.log 2)) := by
  have h2n : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr (fun b ↦ ⟨b, fun n hn ↦ by omega⟩)
  have hsub := ((Real.tendsto_harmonic_sub_log.comp h2n).sub Real.tendsto_harmonic_sub_log).add
    (tendsto_const_nhds (x := Real.log 2))
  rw [sub_self, zero_add] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp_apply, harmonicDiff, Nat.cast_mul, Nat.cast_ofNat,
    Real.log_mul two_ne_zero hn0]
  ring

/-- `harmonicDiff (2 * n - 1) (n - 1)` converges to `Real.log 2` as `n → ∞`. -/
theorem tendsto_harmonicDiff_odd :
    Filter.Tendsto (fun n ↦ harmonicDiff (2 * n - 1) (n - 1)) Filter.atTop (nhds (Real.log 2)) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (((2 * m + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr (fun b ↦ ⟨b, fun m hm ↦ by omega⟩)))
  have hshift : Filter.Tendsto (fun m : ℕ ↦ harmonicDiff (2 * (m + 1) - 1) ((m + 1) - 1))
      Filter.atTop (nhds (Real.log 2)) := by
    have hsum : Filter.Tendsto (fun m : ℕ ↦ harmonicDiff (2 * m) m + (((2 * m + 1 : ℕ) : ℝ))⁻¹)
        Filter.atTop (nhds (Real.log 2)) := by
      simpa [add_zero] using tendsto_harmonicDiff_even.add hinv
    refine hsum.congr (fun m ↦ ?_)
    have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h2 : (m + 1) - 1 = m := by omega
    rw [h1, h2]
    simp only [harmonicDiff, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    ring
  exact (Filter.tendsto_add_atTop_iff_nat 1).mp hshift

private theorem finStickLengths_cast {N k₁ k₂ : ℕ} (a : Fin N → UnitAddCircle)
    (hk : k₁ = k₂) (h₁ : k₁ ≤ N) (h₂ : k₂ ≤ N) :
    finStickLengths a k₁ h₁ = finStickLengths a k₂ h₂ := by
  subst hk; rfl

private theorem exists_common_submultiset_finStickLengths {N : ℕ} (a : Fin N → UnitAddCircle)
    {m d : ℕ} (hm : 1 ≤ m) (hmd : m + d ≤ N) :
    ∃ U : Multiset ℝ, U ≤ finStickLengths a m (by omega) ∧
      U ≤ finStickLengths a (m + d) hmd ∧ m ≤ U.card + d := by
  induction d with
  | zero => exact ⟨finStickLengths a m hmd, le_rfl, le_rfl, by simp⟩
  | succ d ih =>
    obtain ⟨U, hU1, hU2, hcard⟩ := ih (Nat.le_of_succ_le hmd)
    obtain ⟨L, _, p₁, _, p₂, _, _, hsplit⟩ :=
      exists_split_tupleStickLengths_snoc_nonneg (by omega)
        (finPrefix a (m + d) (Nat.le_of_succ_le hmd)) (a ⟨m + d, hmd⟩)
    have hsucc : finStickLengths a (m + (d + 1)) hmd =
        (finStickLengths a (m + d) (Nat.le_of_succ_le hmd)).erase L + {p₁, p₂} := by
      rw [finStickLengths_cast a (by omega : m + (d + 1) = (m + d) + 1) hmd (by omega),
        finStickLengths_def, finPrefix_succ, hsplit, ← finStickLengths_def]
    refine ⟨U.erase L, (Multiset.erase_le L U).trans hU1, ?_, ?_⟩
    · rw [hsucc]; exact (Multiset.erase_le_erase L hU2).trans (Multiset.le_add_right _ _)
    · by_cases hLU : L ∈ U
      · obtain ⟨U', rfl⟩ := Multiset.exists_cons_of_mem hLU
        rw [Multiset.erase_cons_head]
        rw [Multiset.card_cons] at hcard
        omega
      · rw [Multiset.erase_of_notMem hLU]; omega

private theorem countP_ge_of_pairwise_le {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < l.length) :
    l.length - i ≤ Multiset.countP (fun y ↦ l.get ⟨i, hi⟩ ≤ y) (↑l : Multiset ℝ) := by
  set x := l.get ⟨i, hi⟩
  have hsplit : (↑l : Multiset ℝ) = ↑(l.take i) + ↑(l.drop i) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have hdrop : Multiset.countP (fun y ↦ x ≤ y) (↑(l.drop i) : Multiset ℝ) = (l.drop i).length := by
    have hcard : ((↑(l.drop i) : Multiset ℝ)).card = (l.drop i).length := Multiset.coe_card _
    rw [← hcard, Multiset.countP_eq_card]
    intro y hy
    rw [Multiset.mem_coe, List.mem_iff_get] at hy
    obtain ⟨k, rfl⟩ := hy
    have hk' : i + k.1 < l.length := by have := k.2; simp at this; omega
    have hget : (l.drop i).get k = l.get ⟨i + k.1, hk'⟩ := by simp
    rw [hget]
    exact hl.rel_get_of_le (a := ⟨i, hi⟩) (b := ⟨i + k.1, hk'⟩) (by simp)
  rw [hsplit, Multiset.countP_add, hdrop, List.length_drop]
  omega

private theorem countP_le_of_pairwise_le {l : List ℝ} (hl : l.Pairwise (· ≤ ·))
    {i : ℕ} (hi : i < l.length) :
    i + 1 ≤ Multiset.countP (fun y ↦ y ≤ l.get ⟨i, hi⟩) (↑l : Multiset ℝ) := by
  set x := l.get ⟨i, hi⟩
  have hsplit : (↑l : Multiset ℝ) = ↑(l.take (i + 1)) + ↑(l.drop (i + 1)) := by
    rw [Multiset.coe_add, List.take_append_drop]
  have htake : Multiset.countP (fun y ↦ y ≤ x) (↑(l.take (i + 1)) : Multiset ℝ) = i + 1 := by
    have hlen : (l.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    have hcard : ((↑(l.take (i + 1)) : Multiset ℝ)).card = i + 1 :=
      (Multiset.coe_card _).trans hlen
    nth_rw 2 [← hcard]
    refine (Multiset.countP_eq_card (p := fun y ↦ y ≤ x)
      (s := (↑(l.take (i + 1)) : Multiset ℝ))).mpr (fun y hy ↦ ?_)
    rw [Multiset.mem_coe, List.mem_iff_get] at hy
    obtain ⟨k, rfl⟩ := hy
    have hk_le : k.1 ≤ i := by have := k.2; simp at this; omega
    have hget : (l.take (i + 1)).get k = l.get ⟨k.1, lt_of_le_of_lt hk_le hi⟩ := by simp
    rw [hget]
    exact hl.rel_get_of_le (a := ⟨k.1, lt_of_le_of_lt hk_le hi⟩) (b := ⟨i, hi⟩) hk_le
  rw [hsplit, Multiset.countP_add, htake]
  omega

/-- Untouched-stick lower bound (`ineq:M_n`) for finite sequences: if the `n` stick lengths at
step `n` are sorted in ascending order, the `(n - 1 - k)`-th entry is at most `finStickMax` at
step `n + k`. -/
theorem sort_finStickLengths_get_le_finStickMax {N n k : ℕ} (a : Fin N → UnitAddCircle)
    (hn : n ≤ N) (hk : k < n) (hnk : n + k ≤ N)
    (hidx : n - 1 - k < ((finStickLengths a n hn).sort (· ≤ ·)).length := by
      simp; omega) :
    ((finStickLengths a n hn).sort (· ≤ ·)).get ⟨n - 1 - k, hidx⟩ ≤ finStickMax a (n + k) hnk := by
  obtain ⟨U, hU1, hU2, hcard⟩ := exists_common_submultiset_finStickLengths a (by omega) hnk
  let l := (finStickLengths a n hn).sort (· ≤ ·)
  let x := l.get ⟨n - 1 - k, hidx⟩
  have hlen : l.length = n := by simp [l]
  have hc_ge : k + 1 ≤ Multiset.countP (fun y ↦ x ≤ y) (finStickLengths a n hn) := by
    have hcp := countP_ge_of_pairwise_le (l := l) (Multiset.pairwise_sort _ _) hidx
    rw [Multiset.sort_eq] at hcp
    change l.length - (n - 1 - k) ≤ Multiset.countP (fun y ↦ x ≤ y) (finStickLengths a n hn) at hcp
    omega
  obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hU1
  have hD_card : D.card ≤ k := by
    have := congrArg Multiset.card hD
    rw [Multiset.card_add, card_finStickLengths] at this; omega
  have hU_pos : 0 < Multiset.countP (fun y ↦ x ≤ y) U := by
    rw [hD, Multiset.countP_add] at hc_ge
    have := Multiset.countP_le_card (fun y ↦ x ≤ y) D
    omega
  obtain ⟨y, hyU, hxy⟩ := Multiset.countP_pos.mp hU_pos
  exact hxy.trans (le_finStickMax_of_mem (Multiset.mem_of_le hU2 hyU))

/-- Untouched-stick lower bound (`ineq:M_n`) for infinite sequences. -/
theorem sort_stickLengths_get_le_stickMax (a : ℕ → UnitAddCircle) {n k : ℕ} (hk : k < n)
    (hidx : n - 1 - k < ((stickLengths a n).sort (· ≤ ·)).length := by
      simp; omega) :
    ((stickLengths a n).sort (· ≤ ·)).get ⟨n - 1 - k, hidx⟩ ≤ stickMax a (n + k) := by
  have hpref : finStickLengths (seqPrefix a (n + k)) n (Nat.le_add_right n k) =
      stickLengths a n := by
    rw [finStickLengths_def, stickLengths_def]
    congr 1; ext i; simp
  have hmax : finStickMax (seqPrefix a (n + k)) (n + k) le_rfl = stickMax a (n + k) := by
    rw [finStickMax_def, stickMax_def, finPrefix_self]
  rw [← hmax]
  have hidx' : n - 1 - k <
      ((finStickLengths (seqPrefix a (n + k)) n (Nat.le_add_right n k)).sort (· ≤ ·)).length := by
    simpa [hpref] using hidx
  have hbound := sort_finStickLengths_get_le_finStickMax (seqPrefix a (n + k))
    (Nat.le_add_right n k) hk le_rfl hidx'
  simpa [hpref] using hbound

/-- Unglued-stick upper bound (`ineq:m_n`) for finite sequences: if the `2n` stick lengths at step
`2n` are sorted in ascending order, `finStickMin` at step `2n - k` is at most the `2k`-th entry. -/
theorem finStickMin_le_sort_finStickLengths_get {N n k : ℕ} (a : Fin N → UnitAddCircle)
    (h2n : 2 * n ≤ N) (hk : k < n)
    (hidx : 2 * k < ((finStickLengths a (2 * n) h2n).sort (· ≤ ·)).length := by
      simp; omega) :
    finStickMin a (2 * n - k) (by omega) ≤
      ((finStickLengths a (2 * n) h2n).sort (· ≤ ·)).get ⟨2 * k, hidx⟩ := by
  obtain ⟨U, hU1, hU2, hcard⟩ :=
    exists_common_submultiset_finStickLengths a (m := 2 * n - k) (d := k) (by omega) (by omega)
  rw [finStickLengths_cast a (by omega : (2 * n - k) + k = 2 * n) _ h2n] at hU2
  let l := (finStickLengths a (2 * n) h2n).sort (· ≤ ·)
  let x := l.get ⟨2 * k, hidx⟩
  have hc_le : 2 * k + 1 ≤ Multiset.countP (fun y ↦ y ≤ x) (finStickLengths a (2 * n) h2n) := by
    have hcp := countP_le_of_pairwise_le (l := l) (Multiset.pairwise_sort _ _) hidx
    rwa [Multiset.sort_eq] at hcp
  obtain ⟨D, hD⟩ := Multiset.le_iff_exists_add.mp hU2
  have hD_card : D.card ≤ 2 * k := by
    have := congrArg Multiset.card hD
    rw [Multiset.card_add, card_finStickLengths] at this; omega
  have hU_pos : 0 < Multiset.countP (fun y ↦ y ≤ x) U := by
    rw [hD, Multiset.countP_add] at hc_le
    have := Multiset.countP_le_card (fun y ↦ y ≤ x) D
    omega
  obtain ⟨y, hyU, hyx⟩ := Multiset.countP_pos.mp hU_pos
  exact (finStickMin_le_of_mem (Multiset.mem_of_le hU1 hyU)).trans hyx

/-- Unglued-stick upper bound (`ineq:m_n`) for infinite sequences. -/
theorem stickMin_le_sort_stickLengths_get (a : ℕ → UnitAddCircle) {n k : ℕ} (hk : k < n)
    (hidx : 2 * k < ((stickLengths a (2 * n)).sort (· ≤ ·)).length := by
      simp; omega) :
    stickMin a (2 * n - k) ≤ ((stickLengths a (2 * n)).sort (· ≤ ·)).get ⟨2 * k, hidx⟩ := by
  have hpref : finStickLengths (seqPrefix a (2 * n)) (2 * n) le_rfl = stickLengths a (2 * n) := by
    rw [finStickLengths_def, stickLengths_def, finPrefix_self]
  have hmin : finStickMin (seqPrefix a (2 * n)) (2 * n - k) (by omega) =
      stickMin a (2 * n - k) := by
    rw [finStickMin_def, stickMin_def]
    congr 1; ext i; simp
  rw [← hmin]
  have hidx' : 2 * k <
      ((finStickLengths (seqPrefix a (2 * n)) (2 * n) le_rfl).sort (· ≤ ·)).length := by
    simpa [hpref] using hidx
  have hbound := finStickMin_le_sort_finStickLengths_get (seqPrefix a (2 * n)) le_rfl hk hidx'
  simpa [hpref] using hbound

private theorem list_sum_eq_sum_range_getD (n : ℕ) (l : List ℝ) (hlen : l.length = n) :
    ∑ k ∈ Finset.range n, l.getD k (0 : ℝ) = l.sum := by
  induction n generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp hlen]
  | succ m ih =>
    cases l with
    | nil => simp at hlen
    | cons x xs =>
      rw [Finset.sum_range_succ', List.sum_cons, add_comm]
      simpa using ih xs (by simpa using hlen)

private theorem two_mul_sum_even_getD_le_list_sum (n : ℕ) (l : List ℝ) (hl : l.Pairwise (· ≤ ·))
    (hlen : l.length = 2 * n) :
    2 * ∑ k ∈ Finset.range n, l.getD (2 * k) (0 : ℝ) ≤ l.sum := by
  induction n generalizing l with
  | zero => simp [List.length_eq_zero_iff.mp hlen]
  | succ m ih =>
    rcases l with _ | ⟨x, _ | ⟨y, ls⟩⟩
    · simp at hlen
    · simp at hlen; omega
    · rw [List.pairwise_cons] at hl
      have hxy : x ≤ y := hl.1 y List.mem_cons_self
      have hls_le : ls.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hl.2).2
      have hls_len : ls.length = 2 * m := by simp at hlen; omega
      have hsum_rec : ∑ k ∈ Finset.range (m + 1), (x :: y :: ls).getD (2 * k) (0 : ℝ) =
          x + ∑ k ∈ Finset.range m, ls.getD (2 * k) (0 : ℝ) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [mul_zero, List.getD_cons_zero]
        refine congrArg (x + ·) (Finset.sum_congr rfl (fun k _ ↦ ?_))
        have hk : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
        rw [hk, List.getD_cons_succ, List.getD_cons_succ]
      rw [hsum_rec, List.sum_cons, List.sum_cons]
      linarith [ih ls hls_le hls_len]

/-- Even-indexed ascending-stick sum bound (`glue` right half): for `1 ≤ n`, the `n` odd-rank
sticks `ℓ₁ + ℓ₃ + ... + ℓ_{2n-1}` at step `2n` sum to at most `1 / 2`. -/
theorem sum_even_sort_finStickLengths_le_one_half {N n : ℕ} (a : Fin N → UnitAddCircle)
    (hn : 1 ≤ n) (h2n : 2 * n ≤ N) :
    ∑ k ∈ (Finset.range n).attach,
      ((finStickLengths a (2 * n) h2n).sort (· ≤ ·)).get
        ⟨2 * k.1, by have := Finset.mem_range.mp k.2; simp; omega⟩ ≤ 1 / 2 := by
  let l := (finStickLengths a (2 * n) h2n).sort (· ≤ ·)
  have hl_sum : l.sum = 1 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, sum_finStickLengths a (by omega) h2n]
  have heq : ∑ k ∈ (Finset.range n).attach,
      l.get ⟨2 * k.1, by have := Finset.mem_range.mp k.2; simp [l]; omega⟩ =
      ∑ k ∈ Finset.range n, l.getD (2 * k) (0 : ℝ) := by
    rw [← Finset.sum_attach (Finset.range n) (fun k ↦ l.getD (2 * k) (0 : ℝ))]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    have hk_lt : 2 * k.1 < l.length := by
      have := Finset.mem_range.mp k.2; simp [l]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt]
  have h2 := two_mul_sum_even_getD_le_list_sum n l (Multiset.pairwise_sort _ _) (by simp [l])
  change ∑ k ∈ (Finset.range n).attach, l.get _ ≤ 1 / 2
  linarith

/-- Harmonic lower bound on `windowScaledMax a (2 * n - 1)` for `1 ≤ n`. -/
theorem one_div_harmonicDiff_le_windowScaledMax (a : ℕ → UnitAddCircle) {n : ℕ} (hn : 1 ≤ n) :
    1 / harmonicDiff (2 * n - 1) (n - 1) ≤ windowScaledMax a (2 * n - 1) := by
  let l := (stickLengths a n).sort (· ≤ ·)
  have hl_len : l.length = n := by simp [l]
  have hl_sum : l.sum = 1 := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, sum_stickLengths hn]
  have h1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, stickMax a (n + k) := by
    have hrefl : ∑ k ∈ (Finset.range n).attach,
        l.get ⟨n - 1 - k.1, by simp [l]; omega⟩ = l.sum := by
      calc ∑ k ∈ (Finset.range n).attach, l.get ⟨n - 1 - k.1, by simp [l]; omega⟩
          = ∑ k ∈ (Finset.range n).attach, l.getD (n - 1 - k.1) (0 : ℝ) := by
              refine Finset.sum_congr rfl (fun k _ ↦ ?_)
              have hk : n - 1 - k.1 < l.length := by simp [l]; omega
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
        _ = ∑ k ∈ Finset.range n, l.getD (n - 1 - k) (0 : ℝ) :=
              Finset.sum_attach (Finset.range n) (fun k ↦ l.getD (n - 1 - k) (0 : ℝ))
        _ = ∑ k ∈ Finset.range n, l.getD k (0 : ℝ) :=
              Finset.sum_range_reflect (fun k ↦ l.getD k (0 : ℝ)) n
        _ = l.sum := list_sum_eq_sum_range_getD n l hl_len
    rw [← hl_sum, ← hrefl, ← Finset.sum_attach (Finset.range n)]
    exact Finset.sum_le_sum (fun x _ ↦
      sort_stickLengths_get_le_stickMax a (Finset.mem_range.mp x.2) _)
  have h2 : ∑ k ∈ Finset.range n, stickMax a (n + k) ≤
      windowScaledMax a (2 * n - 1) * harmonicDiff (2 * n - 1) (n - 1) := by
    rw [harmonicDiff_odd_eq_sum hn, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    have hk_lt := Finset.mem_range.mp hk
    have hmem : n + k ∈ Finset.Ioc ((2 * n - 1) / 2) (2 * n - 1) :=
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hle := le_windowScaledMax (a := a) hmem
    have hpos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by positivity
    rw [mul_one_div, le_div_iff₀ hpos, mul_comm]
    exact hle
  exact (div_le_iff₀ (harmonicDiff_pos (by omega))).mpr (h1.trans h2)

/-- Harmonic upper bound on `windowScaledMin a (2 * n)` for `1 ≤ n`. -/
theorem windowScaledMin_le_one_div_two_mul_harmonicDiff (a : ℕ → UnitAddCircle) {n : ℕ}
    (hn : 1 ≤ n) :
    windowScaledMin a (2 * n) ≤ 1 / (2 * harmonicDiff (2 * n) n) := by
  have hhalf : ∑ k ∈ Finset.range n, stickMin a (2 * n - k) ≤ 1 / 2 := by
    rw [← Finset.sum_attach (Finset.range n)]
    refine le_trans ?_ (sum_even_sort_finStickLengths_le_one_half (seqPrefix a (2 * n)) hn le_rfl)
    refine Finset.sum_le_sum (fun x _ ↦ ?_)
    have hkx := Finset.mem_range.mp x.2
    have hmin_eq : finStickMin (seqPrefix a (2 * n)) (2 * n - x.1) (by omega) =
        stickMin a (2 * n - x.1) := by
      rw [finStickMin_def, stickMin_def]; congr 1; ext i; simp
    have hlen_eq : finStickLengths (seqPrefix a (2 * n)) (2 * n) le_rfl =
        stickLengths a (2 * n) := by
      rw [finStickLengths_def, stickLengths_def, finPrefix_self]
    have hbound := finStickMin_le_sort_finStickLengths_get (seqPrefix a (2 * n)) le_rfl hkx
    simpa [hmin_eq, hlen_eq] using hbound
  have h1 : windowScaledMin a (2 * n) * harmonicDiff (2 * n) n ≤
      ∑ k ∈ Finset.range n, stickMin a (2 * n - k) := by
    rw [harmonicDiff_even_eq_sum n]
    have hrefl : ∑ k ∈ Finset.range n, 1 / ((n + 1 + k : ℕ) : ℝ) =
        ∑ k ∈ Finset.range n, 1 / ((2 * n - k : ℕ) : ℝ) := by
      have hcongr : ∑ k ∈ Finset.range n, 1 / ((n + 1 + k : ℕ) : ℝ) =
          ∑ k ∈ Finset.range n, 1 / ((2 * n - (n - 1 - k) : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl (fun k hk ↦ ?_)
        have hk_lt := Finset.mem_range.mp hk
        congr 2; exact_mod_cast (by omega : n + 1 + k = 2 * n - (n - 1 - k))
      rw [hcongr]
      exact Finset.sum_range_reflect (fun k ↦ 1 / ((2 * n - k : ℕ) : ℝ)) n
    rw [hrefl, Finset.mul_sum]
    refine Finset.sum_le_sum (fun k hk ↦ ?_)
    have hk_lt := Finset.mem_range.mp hk
    have hmem : 2 * n - k ∈ Finset.Ioc ((2 * n) / 2) (2 * n) :=
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hle := windowScaledMin_le (a := a) hmem
    have hpos : (0 : ℝ) < ((2 * n - k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 2 * n - k)
    rw [mul_one_div, div_le_iff₀ hpos, mul_comm (stickMin a _)]
    exact hle
  have hH_pos : 0 < 2 * harmonicDiff (2 * n) n :=
    mul_pos zero_lt_two (harmonicDiff_pos (by omega))
  rw [le_div_iff₀ hH_pos]
  linarith [h1.trans hhalf]

/-- Finite-sequence harmonic lower bound: for `a : Fin (2 * n - 1) → UnitAddCircle` with `1 ≤ n`,
`1 / harmonicDiff (2 * n - 1) (n - 1) ≤ prefixScaledMax a`. -/
theorem one_div_harmonicDiff_le_prefixScaledMax {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n - 1) → UnitAddCircle) :
    1 / harmonicDiff (2 * n - 1) (n - 1) ≤ prefixScaledMax a := by
  let b : ℕ → UnitAddCircle := fun i ↦ if hi : i < 2 * n - 1 then a ⟨i, hi⟩ else 0
  have hb_pref : ∀ (i : ℕ) (hi : i ≤ 2 * n - 1), seqPrefix b i = finPrefix a i hi := by
    intro i hi; ext j
    have hj : j.1 < 2 * n - 1 := lt_of_lt_of_le j.2 hi
    simp [b, hj]
  have hb_max : ∀ (i : ℕ) (hi : i ≤ 2 * n - 1), stickMax b i = finStickMax a i hi := by
    intro i hi; rw [stickMax_def, finStickMax_def, hb_pref i hi]
  obtain ⟨i, hi_mem, hi_eq⟩ := exists_mem_Ioc_eq_windowScaledMax b (n := 2 * n - 1) (by omega)
  have hi_bounds := Finset.mem_Ioc.mp hi_mem
  refine (one_div_harmonicDiff_le_windowScaledMax b hn).trans ?_
  rw [← hi_eq, hb_max i hi_bounds.2]
  exact le_prefixScaledMax a (by omega) hi_bounds.2

/-- Finite-sequence harmonic upper bound: for `a : Fin (2 * n) → UnitAddCircle` with `1 ≤ n`,
`prefixScaledMin a ≤ 1 / (2 * harmonicDiff (2 * n) n)`. -/
theorem prefixScaledMin_le_one_div_two_mul_harmonicDiff {n : ℕ} (hn : 1 ≤ n)
    (a : Fin (2 * n) → UnitAddCircle) :
    prefixScaledMin a ≤ 1 / (2 * harmonicDiff (2 * n) n) := by
  let b : ℕ → UnitAddCircle := fun i ↦ if hi : i < 2 * n then a ⟨i, hi⟩ else 0
  have hb_pref : ∀ (i : ℕ) (hi : i ≤ 2 * n), seqPrefix b i = finPrefix a i hi := by
    intro i hi; ext j
    have hj : j.1 < 2 * n := lt_of_lt_of_le j.2 hi
    simp [b, hj]
  have hb_min : ∀ (i : ℕ) (hi : i ≤ 2 * n), stickMin b i = finStickMin a i hi := by
    intro i hi; rw [stickMin_def, finStickMin_def, hb_pref i hi]
  obtain ⟨i, hi_mem, hi_eq⟩ := exists_mem_Ioc_eq_windowScaledMin b (n := 2 * n) (by omega)
  have hi_bounds := Finset.mem_Ioc.mp hi_mem
  refine (prefixScaledMin_le a (by omega) hi_bounds.2).trans ?_
  rw [← hb_min i hi_bounds.2, hi_eq]
  exact windowScaledMin_le_one_div_two_mul_harmonicDiff b hn

/-- For every `c < 1 / log 2`, `(n : ℝ) * stickMax a n` exceeds `c` infinitely often. -/
theorem frequently_mul_stickMax_gt (a : ℕ → UnitAddCircle) {c : ℝ}
    (hc : c < 1 / Real.log 2) : ∃ᶠ n : ℕ in Filter.atTop, c < (n : ℝ) * stickMax a n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have htend : Filter.Tendsto (fun m : ℕ ↦ 1 / harmonicDiff (2 * m - 1) (m - 1)) Filter.atTop
      (nhds (1 / Real.log 2)) :=
    tendsto_const_nhds.div tendsto_harmonicDiff_odd hlog2.ne'
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_gt_nhds hc))
  rw [Filter.frequently_atTop]
  intro N
  let m : ℕ := max (N + 1) (max M₀ 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmM₀ : M₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmN : N + 1 ≤ m := le_max_left _ _
  obtain ⟨i, hi_mem, hi_eq⟩ :=
    exists_mem_Ioc_eq_windowScaledMax a (n := 2 * m - 1) (by omega)
  have hi_gt := (Finset.mem_Ioc.mp hi_mem).1
  refine ⟨i, by omega, ?_⟩
  rw [hi_eq]
  exact (hM₀ m hmM₀).trans_le (one_div_harmonicDiff_le_windowScaledMax a hm1)

/-- Classical de Bruijn-Erdős asymptotic upper-extremal bound (`eq:1`):
`limsup_{n → ∞} n M_n(a) ≥ 1 / log 2` in `ENNReal`. -/
theorem limsup_mul_stickMax_ge (a : ℕ → UnitAddCircle) :
    ENNReal.ofReal (1 / Real.log 2) ≤
      Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * stickMax a n)) Filter.atTop := by
  rw [Filter.le_limsup_iff]
  intro y hy
  have hlog_pos : 0 < 1 / Real.log 2 := div_pos zero_lt_one (Real.log_pos one_lt_two)
  have hy_top : y ≠ ⊤ := ne_top_of_lt hy
  have hy_lt : y.toReal < 1 / Real.log 2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hlog_pos, ENNReal.ofReal_toReal hy_top]
    exact hy
  refine (frequently_mul_stickMax_gt a hy_lt).mono (fun n hn ↦ ?_)
  rw [← ENNReal.ofReal_toReal hy_top]
  exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hn) |>.mpr hn

/-- For every `c > 1 / (2 * log 2)`, `(n : ℝ) * stickMin a n < c` holds infinitely often. -/
theorem frequently_mul_stickMin_lt (a : ℕ → UnitAddCircle) {c : ℝ}
    (hc : 1 / (2 * Real.log 2) < c) : ∃ᶠ n : ℕ in Filter.atTop, (n : ℝ) * stickMin a n < c := by
  have h2log2 : 0 < 2 * Real.log 2 := mul_pos zero_lt_two (Real.log_pos one_lt_two)
  have htend : Filter.Tendsto (fun m : ℕ ↦ 1 / (2 * harmonicDiff (2 * m) m)) Filter.atTop
      (nhds (1 / (2 * Real.log 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul tendsto_harmonicDiff_even) h2log2.ne'
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (htend.eventually (eventually_lt_nhds hc))
  rw [Filter.frequently_atTop]
  intro N
  let m : ℕ := max N (max M₀ 1)
  have hm1 : 1 ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hmM₀ : M₀ ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hmN : N ≤ m := le_max_left _ _
  obtain ⟨i, hi_mem, hi_eq⟩ := exists_mem_Ioc_eq_windowScaledMin a (n := 2 * m) (by omega)
  have hi_gt := (Finset.mem_Ioc.mp hi_mem).1
  refine ⟨i, by omega, ?_⟩
  rw [hi_eq]
  exact (windowScaledMin_le_one_div_two_mul_harmonicDiff a hm1).trans_lt (hM₀ m hmM₀)

/-- `(n : ℝ) * stickMin a n` is bounded below on `Filter.atTop`. -/
theorem isBoundedUnder_ge_mul_stickMin (a : ℕ → UnitAddCircle) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (n : ℝ) * stickMin a n) :=
  ⟨0, Filter.eventually_map.mpr <| Filter.Eventually.of_forall (fun n : ℕ ↦
    mul_nonneg (Nat.cast_nonneg n) (stickMin_nonneg a n))⟩

/-- `(n : ℝ) * stickMin a n` is cobounded below on `Filter.atTop` (since `n m_n(a) ≤ 1`). -/
theorem isCoboundedUnder_ge_mul_stickMin (a : ℕ → UnitAddCircle) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n : ℕ ↦ (n : ℝ) * stickMin a n) := by
  refine ⟨1, fun b hb ↦ ?_⟩
  rw [Filter.eventually_map] at hb
  obtain ⟨n, hn⟩ := (hb.and (Filter.eventually_ge_atTop 1)).exists
  have hle1 : (n : ℝ) * stickMin a n ≤ 1 := by
    have hmin := stickMin_le_one_div (a := a) hn.2
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.2
    rw [one_div] at hmin
    rw [mul_comm, ← le_div_iff₀ hn0, one_div]
    exact hmin
  exact hn.1.trans hle1

/-- Classical de Bruijn-Erdős asymptotic lower-extremal bound (`eq:2`) in `ℝ`:
`liminf_{n → ∞} n m_n(a) ≤ 1 / (2 * log 2)`. -/
theorem liminf_mul_stickMin_le (a : ℕ → UnitAddCircle) :
    Filter.liminf (fun n : ℕ ↦ (n : ℝ) * stickMin a n) Filter.atTop ≤ 1 / (2 * Real.log 2) := by
  refine Filter.liminf_le_of_le (isBoundedUnder_ge_mul_stickMin a) (fun b hb ↦ ?_)
  by_contra! hlt
  obtain ⟨n, hn⟩ := (hb.and_frequently (frequently_mul_stickMin_lt a hlt)).exists
  exact not_lt_of_ge hn.1 hn.2

/-- Classical de Bruijn-Erdős asymptotic lower-extremal bound (`eq:2`) in `ENNReal`. -/
theorem liminf_ennreal_mul_stickMin_le (a : ℕ → UnitAddCircle) :
    Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) * stickMin a n)) Filter.atTop ≤
      ENNReal.ofReal (1 / (2 * Real.log 2)) := by
  rw [Filter.liminf_le_iff]
  intro y hy
  rcases eq_or_ne y ⊤ with rfl | hy_top
  · exact Filter.Frequently.of_forall (fun _ ↦ ENNReal.ofReal_lt_top)
  · have hy_pos : 0 < y := bot_lt_iff_ne_bot.mpr (fun h0 ↦ by simp [h0] at hy)
    have hc : 1 / (2 * Real.log 2) < y.toReal := by
      rwa [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hy_pos.ne' hy_top),
        ENNReal.ofReal_toReal hy_top]
    refine (frequently_mul_stickMin_lt a hc).mono (fun n hn ↦ ?_)
    rw [← ENNReal.ofReal_toReal hy_top]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hy_pos.ne' hy_top)).mpr hn

/-- Stepwise halving bound for finite sequences: `2 * m_{k+1}(a) ≤ M_k(a)` for injective `a`. -/
theorem two_mul_finStickMin_succ_le_finStickMax {N : ℕ} {a : Fin N → UnitAddCircle}
    (ha : Function.Injective a) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ N) :
    2 * finStickMin a (k + 1) hk ≤ finStickMax a k (Nat.le_of_succ_le hk) := by
  have hinj : Function.Injective (Fin.snoc (finPrefix a k (Nat.le_of_succ_le hk)) (a ⟨k, hk⟩)) := by
    rw [← finPrefix_succ]
    intro i j h
    simp only [finPrefix_apply] at h
    exact Fin.ext (Fin.mk.inj (ha h))
  obtain ⟨L, hL, p₁, _, p₂, _, hsum, hsplit⟩ := exists_split_tupleStickLengths_snoc hk1 hinj
  have hL' : L ∈ finStickLengths a k (Nat.le_of_succ_le hk) := by
    rwa [finStickLengths_def]
  have hlen : finStickLengths a (k + 1) hk =
      (finStickLengths a k (Nat.le_of_succ_le hk)).erase L + {p₁, p₂} := by
    rw [finStickLengths_def, finPrefix_succ, hsplit, ← finStickLengths_def]
  have hp1 : finStickMin a (k + 1) hk ≤ p₁ :=
    finStickMin_le_of_mem (by rw [hlen]; simp)
  have hp2 : finStickMin a (k + 1) hk ≤ p₂ :=
    finStickMin_le_of_mem (by rw [hlen]; simp)
  have hLM : L ≤ finStickMax a k (Nat.le_of_succ_le hk) := le_finStickMax_of_mem hL'
  linarith

/-- Stepwise halving bound for infinite sequences: `2 * m_{n+1}(a) ≤ M_n(a)` for injective `a`. -/
theorem two_mul_stickMin_succ_le_stickMax {a : ℕ → UnitAddCircle} (ha : Function.Injective a)
    {n : ℕ} (hn : 1 ≤ n) : 2 * stickMin a (n + 1) ≤ stickMax a n := by
  have h := two_mul_finStickMin_succ_le_finStickMax (a := seqPrefix a (n + 1))
    (fun _ _ hij ↦ Fin.ext (ha (by simpa using hij))) hn le_rfl
  have hmin : finStickMin (seqPrefix a (n + 1)) (n + 1) le_rfl = stickMin a (n + 1) := by
    rw [finStickMin_def, stickMin_def, finPrefix_self]
  have hmax : finStickMax (seqPrefix a (n + 1)) n (Nat.le_succ n) = stickMax a n := by
    rw [finStickMax_def, stickMax_def]
    congr 1; ext i; rw [finPrefix_apply, seqPrefix_apply, seqPrefix_apply]
  linarith

private theorem quadratic_le_one_add_pow {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 ≤ (1 + δ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hkk : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        nlinarith
    calc 1 + ↑(k + 1) * δ + ↑(k + 1) * (↑(k + 1) - 1) / 2 * δ ^ 2
        = (1 + ↑k * δ + ↑k * (↑k - 1) / 2 * δ ^ 2) * (1 + δ) -
            ↑k * (↑k - 1) / 2 * δ ^ 3 := by push_cast; ring
      _ ≤ (1 + ↑k * δ + ↑k * (↑k - 1) / 2 * δ ^ 2) * (1 + δ) := by
            linarith [mul_nonneg (div_nonneg hkk zero_le_two) (pow_nonneg hδ 3)]
      _ ≤ (1 + δ) ^ k * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (1 + δ) ^ (k + 1) := (pow_succ _ _).symm

/-- Classical de Bruijn-Erdős ratio lemma (`lem:2`): for every injective sequence `a`, every
`c < 2`, and every `N`, there exists `n ≥ N` (`1 ≤ n`) with `c < stickRatio a n`. -/
theorem exists_stickRatio_gt {a : ℕ → UnitAddCircle} (ha : Function.Injective a) {c : ℝ}
    (hc : c < 2) (N : ℕ) : ∃ n ≥ N, 1 ≤ n ∧ c < stickRatio a n := by
  let N₁ := max N 1
  have hN₁ : 1 ≤ N₁ := le_max_right N 1
  rcases lt_or_ge c 1 with hc1 | hc1
  · exact ⟨N₁, le_max_left N 1, hN₁, hc1.trans_le (one_le_stickRatio ha hN₁)⟩
  · by_contra! hall
    have hc_pos : 0 < c := zero_lt_one.trans_le hc1
    have hstep : ∀ j ≥ N₁, (2 / c) * stickMin a (j + 1) ≤ stickMin a j := by
      intro j hj
      have hm_pos : 0 < stickMin a j := stickMin_pos ha (hN₁.trans hj)
      have hratio := hall j (le_trans (le_max_left N 1) hj) (hN₁.trans hj)
      rw [stickRatio_def] at hratio
      have hM_le : stickMax a j ≤ c * stickMin a j := (div_le_iff₀ hm_pos).mp hratio
      have h2 := two_mul_stickMin_succ_le_stickMax ha (hN₁.trans hj)
      rw [div_mul_eq_mul_div, div_le_iff₀ hc_pos]
      linarith
    have hiter : ∀ k : ℕ, (2 / c) ^ k * stickMin a (N₁ + k) ≤ stickMin a N₁ := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        have hadd : N₁ + (k + 1) = N₁ + k + 1 := by omega
        calc (2 / c) ^ (k + 1) * stickMin a (N₁ + (k + 1))
            = (2 / c) ^ k * ((2 / c) * stickMin a (N₁ + k + 1)) := by rw [hadd, pow_succ]; ring
          _ ≤ (2 / c) ^ k * stickMin a (N₁ + k) :=
                mul_le_mul_of_nonneg_left (hstep (N₁ + k) (Nat.le_add_right N₁ k)) (by positivity)
          _ ≤ stickMin a N₁ := ih
    have hmN₁_le : stickMin a N₁ ≤ 1 := stickMin_le_one hN₁
    have hpow_le : ∀ k : ℕ, (2 / c) ^ k ≤ c * ((N₁ + k : ℕ) : ℝ) := by
      intro k
      have hk1 : 1 ≤ N₁ + k := by omega
      have hm_pos : 0 < stickMin a (N₁ + k) := stickMin_pos ha hk1
      have hratio := hall (N₁ + k) (le_trans (le_max_left N 1) (Nat.le_add_right N₁ k)) hk1
      rw [stickRatio_def] at hratio
      have hM_ge : 1 / ((N₁ + k : ℕ) : ℝ) ≤ c * stickMin a (N₁ + k) :=
        (one_div_le_stickMax a hk1).trans ((div_le_iff₀ hm_pos).mp hratio)
      have hmul := mul_le_mul_of_nonneg_left hM_ge (by positivity : (0 : ℝ) ≤ (2 / c) ^ k)
      have hprod : (2 / c) ^ k * (c * stickMin a (N₁ + k)) ≤ c := by
        calc (2 / c) ^ k * (c * stickMin a (N₁ + k))
            = c * ((2 / c) ^ k * stickMin a (N₁ + k)) := by ring
          _ ≤ c * 1 := mul_le_mul_of_nonneg_left ((hiter k).trans hmN₁_le) hc_pos.le
          _ = c := mul_one c
      have hdiv := hmul.trans hprod
      rwa [mul_one_div, div_le_iff₀ (by positivity)] at hdiv
    set δ := 2 / c - 1
    have hδ : 0 < δ := by simp only [δ, sub_pos, one_lt_div hc_pos]; exact hc
    let A := c * (N₁ : ℝ) + c + 1
    have hA : 0 < A := by positivity
    let k := Nat.ceil (2 * A / δ ^ 2) + 1
    have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    have hk_ceil : 2 * A / δ ^ 2 ≤ (k : ℝ) - 1 := by
      have := Nat.le_ceil (2 * A / δ ^ 2)
      push_cast [k]; linarith
    have hA_le : A ≤ ((k : ℝ) - 1) / 2 * δ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hk_ceil (by positivity : 0 ≤ δ ^ 2 / 2)
      field_simp at this ⊢; linarith
    have hquad : (k : ℝ) * A ≤ c * ((N₁ + k : ℕ) : ℝ) := by
      calc (k : ℝ) * A
          ≤ (k : ℝ) * (((k : ℝ) - 1) / 2 * δ ^ 2) :=
              mul_le_mul_of_nonneg_left hA_le (by positivity)
        _ ≤ 1 + (k : ℝ) * δ + (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 := by
              have : 0 ≤ 1 + (k : ℝ) * δ := by positivity
              linarith [show (k : ℝ) * (((k : ℝ) - 1) / 2 * δ ^ 2) =
                (k : ℝ) * ((k : ℝ) - 1) / 2 * δ ^ 2 by ring]
        _ ≤ (1 + δ) ^ k := quadratic_le_one_add_pow hδ.le k
        _ = (2 / c) ^ k := by congr 1; simp [δ]
        _ ≤ c * ((N₁ + k : ℕ) : ℝ) := hpow_le k
    have hN₁_nonneg : 0 ≤ c * (N₁ : ℝ) := by positivity
    push_cast at hquad
    nlinarith [mul_le_mul_of_nonneg_right hk_ge1 hN₁_nonneg]

/-- Classical de Bruijn-Erdős asymptotic ratio bound (`eq:3`): for every injective sequence `a`,
`limsup_{n → ∞} ρ_n(a) ≥ 2` in `ENNReal`. -/
theorem limsup_stickRatio_ge_two {a : ℕ → UnitAddCircle} (ha : Function.Injective a) :
    (2 : ENNReal) ≤ Filter.limsup (fun n : ℕ ↦ ENNReal.ofReal (stickRatio a n)) Filter.atTop := by
  rw [Filter.le_limsup_iff]
  intro y hy
  have hy_top : y ≠ ⊤ := ne_top_of_lt hy
  have hy_lt : y.toReal < 2 := by
    rw [← ENNReal.ofReal_lt_ofReal_iff zero_lt_two, ENNReal.ofReal_toReal hy_top]
    simpa using hy
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hnN, _, hgt⟩ := exists_stickRatio_gt ha hy_lt N
  refine ⟨n, hnN, ?_⟩
  rw [← ENNReal.ofReal_toReal hy_top]
  exact ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hgt) |>.mpr hgt

end Papers.arxiv_2610_05067
