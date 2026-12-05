module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yi Lu, "Prescribed Beurling densities
   in spectral eigen-subspaces", arXiv:2610.26146, https://arxiv.org/abs/2610.26146. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.26146/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2610_26146.BeurlingDensity

import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic

/-!
# Word-Space Interval-Count Localization and Block Comparison

This module formalizes Lemmas 4.1, 4.2, and 4.3 and Remark 4.2 from Section 4.1 of Zheng-Yi Lu's
*Prescribed Beurling densities in spectral eigen-subspaces* (`arXiv:2610.26146`), in Lean with
standard axioms.

## Main declarations

- `maxBallCount_wordSpectrum_eq`: localization of `M_{\Lambda(J)}(h)` to
  `T_{n_h + 2}(J_{n_h + 2})` with a maximizing interval center in `[0, q^{n_h + 2})` (Lemma 4.1).
- `maxBallCount_fullDigitSet_eq`: specialization to the full digit set `\Gamma` (Remark 4.2).
- `exists_maxBallCount_fullDigitSet_le`, `one_le_upperBeurlingDensity_fullDigitSet`,
  `upperBeurlingDensity_fullDigitSet_lt_top`, and `eventually_maxBallCount_fullDigitSet_div_le`:
  polynomial interval-count bound and `1 \le D_{r_0}^+(\Gamma) < +\infty` (Lemma 4.2).
- `card_blockSum_inter_interval_sub_le`: two-sided interval-count and `M_F(h)` comparison
  for `F = S + q^\beta \Gamma_{\gamma - \beta}` (Lemma 4.3).

## Source correspondence

- Lines 1038–1220 (`thm4.1`, `re4.2`, `thm4.2`, `thm4.3`): all declarations in this module.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_26146

open scoped ENNReal Filter NNReal

/-! ### Helper Padding Operations -/

private def castWordPad {m n N : ℕ} [NeZero m] (w : DigitWord m n) : DigitWord m N :=
  fun i ↦ if hi : i.1 < n then w ⟨i.1, hi⟩ else 0

private theorem wordEval_castWordPad {q m n N : ℕ} [NeZero m] (l : Fin m → ℕ)
    (hl0 : l 0 = 0) (h : n ≤ N) (w : DigitWord m n) :
    wordEval q l (castWordPad w : DigitWord m N) = wordEval q l w := by
  let e : Fin (n + (N - n)) ≃ Fin N := (Fin.castOrderIso (by omega)).toEquiv
  have heq : (castWordPad w : DigitWord m N) = fun i ↦ padZeroWord (N - n) w (e.symm i) := by
    ext i
    simp [castWordPad, padZeroWord_apply, e]
  have hsum : wordEval q l (castWordPad w : DigitWord m N) =
      wordEval q l (padZeroWord (N - n) w) := by
    rw [heq, wordEval_def, wordEval_def]
    exact Equiv.sum_comp e.symm (fun i ↦ l (padZeroWord (N - n) w i) * q ^ i.1)
  rw [hsum, wordEval_padZeroWord q l hl0]

private theorem castWordPad_mem {m n N : ℕ} [NeZero m]
    {Jseq : ∀ k : ℕ, Set (DigitWord m k)} (hInc : IsIncreasingWordSeq m Jseq)
    (h : n ≤ N) {w : DigitWord m n} (hw : w ∈ Jseq n) :
    (castWordPad w : DigitWord m N) ∈ Jseq N := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  have hmem := hInc.padZeroWord_mem r n w hw
  have heq : (castWordPad w : DigitWord m (n + r)) = padZeroWord r w := by
    ext i
    simp [castWordPad, padZeroWord_apply]
  rwa [heq]

/-! ### Localization of Interval Counts (Lemma 4.1 and Remark 4.2) -/

private theorem maxBallCount_wordSpectrum_le_level {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l)
    {Jseq : ∀ n : ℕ, Set (DigitWord m n)}
    (hInc : let _ := hl.neZero_m; IsIncreasingWordSeq m Jseq)
    (hPref : IsPrefixClosedWordSeq m Jseq)
    {h : ℝ} (_hh : 1 ≤ h) {n_h : ℕ}
    (hn2 : 2 * h < (q : ℝ) ^ (n_h + 1)) :
    maxBallCount (wordSpectrum q l Jseq) h ≤
      maxBallCount (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) h := by
  classical
  let mNe := hl.neZero_m
  let _ := mNe
  have hl0 : l 0 = 0 := hl.l_zero
  have hq2 : 2 ≤ q := hl.two_le_q
  refine iSup_le fun x ↦ ?_
  rcases Set.eq_empty_or_nonempty (wordSpectrum q l Jseq ∩ openIntervalBall x h) with hempty | hne
  · simp [hempty]
  obtain ⟨_lam0_r, hlam0_mem⟩ := hne
  obtain ⟨lam0, hlam0_nat, hlam0_eq⟩ := hlam0_mem.1
  obtain ⟨n0, w0, hw0_J, rfl⟩ := Set.mem_iUnion.mp hlam0_nat
  have hsame_div : ∀ (n₁ : ℕ) (w₁ : DigitWord m n₁)
      (n₂ : ℕ) (w₂ : DigitWord m n₂),
      (wordEval q l w₁ : ℝ) ∈ openIntervalBall x h →
      (wordEval q l w₂ : ℝ) ∈ openIntervalBall x h →
      wordEval q l w₁ / q ^ (n_h + 2) = wordEval q l w₂ / q ^ (n_h + 2) := by
    intro n₁ w₁ n₂ w₂ h1 h2
    let N := max (max n₁ n₂) (n_h + 2)
    have hn1N : n₁ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
    have hn2N : n₂ ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    have hnhN : n_h + 2 ≤ N := le_max_right _ _
    let w₁' : DigitWord m N := castWordPad w₁
    let w₂' : DigitWord m N := castWordPad w₂
    have hev₁ : wordEval q l w₁' = wordEval q l w₁ := wordEval_castWordPad l hl0 hn1N w₁
    have hev₂ : wordEval q l w₂' = wordEval q l w₂ := wordEval_castWordPad l hl0 hn2N w₂
    have hsuff_eq : suffixWord hnhN w₁' = suffixWord hnhN w₂' := by
      by_contra hne_s
      have hex_diff : ∃ i : Fin N, w₁' i ≠ w₂' i ∧ n_h + 2 ≤ i.1 := by
        by_contra hall
        push Not at hall
        apply hne_s
        ext i
        by_contra hne_i
        have hlt := hall ⟨(n_h + 2) + i.1, by omega⟩
        have hne_at : w₁' ⟨(n_h + 2) + i.1, by omega⟩ ≠ w₂' ⟨(n_h + 2) + i.1, by omega⟩ :=
          fun h_eq ↦ hne_i (congrArg Fin.val h_eq)
        have hi_lt : n_h + 2 ≤ (⟨(n_h + 2) + i.1, by omega⟩ : Fin N).1 := by simp
        exact absurd hi_lt (hlt hne_at).not_ge
      let Sdiff : Finset (Fin N) := Finset.univ.filter (fun i ↦ w₁' i ≠ w₂' i)
      have hSne : Sdiff.Nonempty := by
        obtain ⟨i, hi_ne, _⟩ := hex_diff
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩⟩
      obtain ⟨j, hjS, hjmax⟩ := Sdiff.exists_max_image id hSne
      have hj_ge : n_h + 2 ≤ j.1 := by
        obtain ⟨i, hi_ne, hi_ge⟩ := hex_diff
        have hiS : i ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩
        exact hi_ge.trans (hjmax i hiS)
      have hjne : w₁' j ≠ w₂' j := (Finset.mem_filter.mp hjS).2
      have hagree : ∀ i : Fin N, j < i → w₁' i = w₂' i := by
        intro i hi
        by_contra hne_i
        have hiS : i ∈ Sdiff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩
        exact (hjmax i hiS).not_gt hi
      have hsep : (q : ℝ) ^ j.1 + (q : ℝ) - 2 ≤
          ((q - 1 : ℕ) : ℝ) * |(wordEval q l w₁' : ℝ) - (wordEval q l w₂' : ℝ)| := by
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have hb := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hlt
            (fun i hi ↦ (hagree i hi).symm)
          have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hdiff_nonneg : 0 ≤ (wordEval q l w₂' : ℝ) - (wordEval q l w₁' : ℝ) := by
            by_contra! hneg
            have hmul := mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
            linarith
          rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
          exact hb
        · have hb := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hgt hagree
          have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hdiff_nonneg : 0 ≤ (wordEval q l w₁' : ℝ) - (wordEval q l w₂' : ℝ) := by
            by_contra! hneg
            have hmul := mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
            linarith
          rw [abs_of_nonneg hdiff_nonneg]
          exact hb
      have hdist_lt : |(wordEval q l w₁' : ℝ) - (wordEval q l w₂' : ℝ)| < 2 * h := by
        rw [hev₁, hev₂]
        have h1' := mem_openIntervalBall_iff.mp h1
        have h2' := mem_openIntervalBall_iff.mp h2
        rw [abs_lt]
        constructor <;> linarith
      have hq1r : (0 : ℝ) < (q : ℝ) - 1 := by
        have : (2 : ℝ) ≤ q := Nat.cast_le.mpr hq2
        linarith
      have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hsep1 : (q : ℝ) ^ (n_h + 2) ≤ (q : ℝ) ^ j.1 + (q : ℝ) - 2 := by
        have hpow_le : (q : ℝ) ^ (n_h + 2) ≤ (q : ℝ) ^ j.1 :=
          pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q)) hj_ge
        have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
        linarith
      have hmul_lt : ((q : ℝ) - 1) * |(wordEval q l w₁' : ℝ) - (wordEval q l w₂' : ℝ)| <
          ((q : ℝ) - 1) * (2 * h) :=
        mul_lt_mul_of_pos_left hdist_lt hq1r
      have hmul_lt' : ((q - 1 : ℕ) : ℝ) * |(wordEval q l w₁' : ℝ) - (wordEval q l w₂' : ℝ)| <
          ((q : ℝ) - 1) * (2 * h) := by
        rwa [hq_cast]
      have hq_pow_lt : (q : ℝ) ^ (n_h + 2) < ((q : ℝ) - 1) * (2 * h) := by linarith
      have hpow_eq : (q : ℝ) ^ (n_h + 2) = (q : ℝ) * (q : ℝ) ^ (n_h + 1) := by rw [pow_succ']
      have hpow_pos : 0 < (q : ℝ) ^ (n_h + 1) :=
        pow_pos (by exact_mod_cast (by omega : 0 < q)) _
      have hmul_q : ((q : ℝ) - 1) * (q : ℝ) ^ (n_h + 1) < (q : ℝ) ^ (n_h + 2) := by
        rw [hpow_eq]
        exact mul_lt_mul_of_pos_right (by linarith) hpow_pos
      have hcontr : (q : ℝ) ^ (n_h + 1) < 2 * h :=
        lt_of_mul_lt_mul_left (hmul_q.trans hq_pow_lt) hq1r.le
      linarith [hn2]
    rw [← hev₁, ← hev₂, wordEval_div_pow hnhN hq2 hl.2.2.2.2 w₁',
      wordEval_div_pow hnhN hq2 hl.2.2.2.2 w₂', hsuff_eq]
  let v : ℕ := wordEval q l w0 / q ^ (n_h + 2) * q ^ (n_h + 2)
  have hshift : (fun y : ℝ ↦ y - (v : ℝ)) '' (wordSpectrum q l Jseq ∩ openIntervalBall x h) ⊆
      ((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2)) ∩ openIntervalBall (x - (v : ℝ)) h := by
    rintro _ ⟨_, ⟨⟨lam, hlam_nat, rfl⟩, hlam_ball⟩, rfl⟩
    obtain ⟨n, w, hw_J, rfl⟩ := Set.mem_iUnion.mp hlam_nat
    have hdiv_eq : wordEval q l w / q ^ (n_h + 2) = wordEval q l w0 / q ^ (n_h + 2) :=
      hsame_div n w n0 w0 hlam_ball (hlam0_eq ▸ hlam0_mem.2)
    have hdm := Nat.mod_add_div (wordEval q l w) (q ^ (n_h + 2))
    have hv_eq : v = q ^ (n_h + 2) * (wordEval q l w / q ^ (n_h + 2)) := by
      dsimp [v]
      rw [hdiv_eq, mul_comm]
    have hmod_le : wordEval q l w = wordEval q l w % q ^ (n_h + 2) + v := by
      rw [hv_eq]
      exact hdm.symm
    have hv_le : v ≤ wordEval q l w := by
      rw [hmod_le]
      exact Nat.le_add_left _ _
    have hsub_nat : wordEval q l w - v = wordEval q l w % q ^ (n_h + 2) := by omega
    have hsub_real : (wordEval q l w : ℝ) - (v : ℝ) =
        ((wordEval q l w % q ^ (n_h + 2) : ℕ) : ℝ) := by
      rw [← Nat.cast_sub hv_le, hsub_nat]
    have hpref_mem : wordEval q l w % q ^ (n_h + 2) ∈ wordEval q l '' Jseq (n_h + 2) := by
      rcases le_or_gt (n_h + 2) n with hle | hlt
      · refine ⟨prefixWord hle w, hPref.prefixWord_mem hle w hw_J, ?_⟩
        exact (wordEval_mod_pow hle hq2 hl.2.2.2.2 w).symm
      · let w' : DigitWord m (n_h + 2) := castWordPad w
        have hw'_J : w' ∈ Jseq (n_h + 2) := castWordPad_mem hInc hlt.le hw_J
        refine ⟨w', hw'_J, ?_⟩
        rw [wordEval_castWordPad l hl0 hlt.le w]
        exact (Nat.mod_eq_of_lt ((wordEval_lt_pow hq2 hl.2.2.2.2 w).trans
          (pow_lt_pow_right₀ (by omega : 1 < q) hlt))).symm
    refine ⟨⟨wordEval q l w % q ^ (n_h + 2), hpref_mem, hsub_real.symm⟩, ?_⟩
    rw [mem_openIntervalBall_iff] at hlam_ball ⊢
    constructor <;> linarith
  have hinj : Set.InjOn (fun y : ℝ ↦ y - (v : ℝ))
      (wordSpectrum q l Jseq ∩ openIntervalBall x h) :=
    fun _ _ _ _ hab ↦ sub_left_inj.mp hab
  have hcard_le : (wordSpectrum q l Jseq ∩ openIntervalBall x h).encard ≤
      ((((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) ∩
        openIntervalBall (x - (v : ℝ)) h).encard := by
    calc
      (wordSpectrum q l Jseq ∩ openIntervalBall x h).encard
        = ((fun y : ℝ ↦ y - (v : ℝ)) ''
            (wordSpectrum q l Jseq ∩ openIntervalBall x h)).encard :=
          (hinj.encard_image).symm
      _ ≤ ((((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) ∩
            openIntervalBall (x - (v : ℝ)) h).encard :=
          Set.encard_mono hshift
  calc
    ((wordSpectrum q l Jseq ∩ openIntervalBall x h).encard : ℝ≥0∞)
      ≤ (((((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) ∩
            openIntervalBall (x - (v : ℝ)) h).encard : ℝ≥0∞) := ENat.toENNReal_mono hcard_le
    _ ≤ maxBallCount (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) h :=
      encard_inter_openIntervalBall_le_maxBallCount _ (x - (v : ℝ)) h

/-- Localization of interval counts of `Λ(J)` to `T_{n_h + 2}(J_{n_h + 2})` (Lemma 4.1). -/
theorem maxBallCount_wordSpectrum_eq {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l)
    {Jseq : ∀ n : ℕ, Set (DigitWord m n)}
    (hInc : let _ := hl.neZero_m; IsIncreasingWordSeq m Jseq)
    (hPref : IsPrefixClosedWordSeq m Jseq)
    {h : ℝ} (hh : 1 ≤ h) {n_h : ℕ}
    (_hn1 : (q : ℝ) ^ n_h ≤ 2 * h) (hn2 : 2 * h < (q : ℝ) ^ (n_h + 1)) :
    maxBallCount (wordSpectrum q l Jseq) h =
      maxBallCount (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) h ∧
    ∃ x ∈ Set.Ico (0 : ℝ) ((q : ℝ) ^ (n_h + 2)),
      (((((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) ∩ openIntervalBall x h).encard :
        ℝ≥0∞) = maxBallCount (((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))) h := by
  let mNe := hl.neZero_m
  let _ := mNe
  have hl0 : l 0 = 0 := hl.l_zero
  have hq2 : 2 ≤ q := hl.two_le_q
  let Λₙ : Set ℝ := ((↑) : ℕ → ℝ) '' (wordEval q l '' Jseq (n_h + 2))
  have hsub_spec : Λₙ ⊆ wordSpectrum q l Jseq := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, Set.mem_iUnion.mpr ⟨n_h + 2, hy⟩, rfl⟩
  have hcount_eq : maxBallCount (wordSpectrum q l Jseq) h = maxBallCount Λₙ h :=
    le_antisymm (maxBallCount_wordSpectrum_le_level hl hInc hPref hh hn2)
      (maxBallCount_mono hsub_spec h)
  refine ⟨hcount_eq, ?_⟩
  have hfin : Λₙ.Finite := by
    refine Set.Finite.image _ (Set.Finite.image _ (Set.toFinite _))
  obtain ⟨x₀, hx₀⟩ := exists_maxBallCount_eq_ncard_of_finite hfin h
  let S : Set ℝ := Λₙ ∩ openIntervalBall x₀ h
  rcases Set.eq_empty_or_nonempty S with hempty | hne
  · have hS0 : S = ∅ := hempty
    have h0_mem : (0 : ℝ) ∈ Λₙ := by
      refine ⟨0, ⟨zeroWord m (n_h + 2), hInc.2.1 (n_h + 2), wordEval_zeroWord q m _ l hl0⟩, ?_⟩
      simp
    have h0_ball : (0 : ℝ) ∈ openIntervalBall 0 h := zero_mem_openIntervalBall_self (by linarith)
    have hle1 : (1 : ℝ≥0∞) ≤ maxBallCount Λₙ h := by
      have h1 : (1 : ℕ∞) ≤ (Λₙ ∩ openIntervalBall 0 h).encard :=
        Set.one_le_encard_iff_nonempty.mpr ⟨0, h0_mem, h0_ball⟩
      have h1' : (1 : ℝ≥0∞) ≤ ((Λₙ ∩ openIntervalBall 0 h).encard : ℝ≥0∞) := by
        exact_mod_cast ENat.toENNReal_mono h1
      exact h1'.trans (encard_inter_openIntervalBall_le_maxBallCount Λₙ 0 h)
    have hN0 : maxBallCount Λₙ h = 0 := by
      change maxBallCount Λₙ h = ((S.ncard : ℕ) : ℝ≥0∞) at hx₀
      rw [hS0, Set.ncard_empty, Nat.cast_zero] at hx₀
      exact hx₀
    rw [hN0] at hle1
    exact absurd hle1 (by simp)
  have hSfin : S.Finite := hfin.subset Set.inter_subset_left
  let FS := hSfin.toFinset
  have hFS_ne : FS.Nonempty := hSfin.toFinset_nonempty.mpr hne
  let a : ℝ := FS.min' hFS_ne
  let b : ℝ := FS.max' hFS_ne
  have ha_mem : a ∈ S := hSfin.mem_toFinset.mp (FS.min'_mem hFS_ne)
  have hb_mem : b ∈ S := hSfin.mem_toFinset.mp (FS.max'_mem hFS_ne)
  have ha_ge : 0 ≤ a := by
    rcases ha_mem.1 with ⟨_, ⟨w, _, hw_eq⟩, ha_eq⟩
    rw [← ha_eq, ← hw_eq]
    exact Nat.cast_nonneg _
  have hb_lt : b < (q : ℝ) ^ (n_h + 2) := by
    rcases hb_mem.1 with ⟨_, ⟨w, _, hw_eq⟩, hb_eq⟩
    rw [← hb_eq, ← hw_eq]
    exact_mod_cast wordEval_lt_pow hq2 hl.2.2.2.2 w
  let x₁ : ℝ := min (max x₀ a) b
  have hab : a ≤ b := FS.min'_le b (FS.max'_mem hFS_ne)
  have hx₁_ge : a ≤ x₁ := le_min (le_max_right _ _) hab
  have hx₁_le : x₁ ≤ b := min_le_right _ _
  refine ⟨x₁, ⟨ha_ge.trans hx₁_ge, hx₁_le.trans_lt hb_lt⟩, ?_⟩
  have hS_sub : S ⊆ Λₙ ∩ openIntervalBall x₁ h := by
    intro y hy
    refine ⟨hy.1, ?_⟩
    have hy_a : a ≤ y := FS.min'_le y (hSfin.mem_toFinset.mpr hy)
    have hy_b : y ≤ b := FS.le_max' y (hSfin.mem_toFinset.mpr hy)
    have hy_ball := mem_openIntervalBall_iff_abs.mp hy.2
    rw [mem_openIntervalBall_iff_abs]
    have hdist : |y - x₁| ≤ |y - x₀| := by
      rcases le_or_gt x₀ a with hlt_a | hge_a
      · have hx₁_eq : x₁ = a := by
          dsimp [x₁]
          rw [max_eq_right hlt_a, min_eq_left hab]
        rw [hx₁_eq, abs_of_nonneg (sub_nonneg.mpr hy_a)]
        have hy_ge_x₀ : 0 ≤ y - x₀ := by linarith
        rw [abs_of_nonneg hy_ge_x₀]
        linarith
      · rcases le_or_gt x₀ b with hle_b | hgt_b
        · have hx₁_eq : x₁ = x₀ := by
            dsimp [x₁]
            rw [max_eq_left hge_a.le, min_eq_left hle_b]
          rw [hx₁_eq]
        · have hx₁_eq : x₁ = b := by
            dsimp [x₁]
            rw [max_eq_left hge_a.le, min_eq_right hgt_b.le]
          rw [hx₁_eq, abs_of_nonpos (sub_nonpos.mpr hy_b)]
          have hy_le_x₀ : y - x₀ ≤ 0 := by linarith
          rw [abs_of_nonpos hy_le_x₀]
          linarith
    exact hdist.trans_lt hy_ball
  refine le_antisymm (encard_inter_openIntervalBall_le_maxBallCount Λₙ x₁ h) ?_
  have hS_enc : (S.encard : ℝ≥0∞) = maxBallCount Λₙ h := by
    rw [← hSfin.cast_ncard_eq, ENat.toENNReal_coe, ← hx₀]
  rw [← hS_enc]
  exact ENat.toENNReal_mono (Set.encard_mono hS_sub)

/-- Full-digit specialization of Lemma 4.1 (Remark 4.2). -/
theorem maxBallCount_fullDigitSet_eq {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l)
    {h : ℝ} (hh : 1 ≤ h) {n_h : ℕ}
    (hn1 : (q : ℝ) ^ n_h ≤ 2 * h) (hn2 : 2 * h < (q : ℝ) ^ (n_h + 1)) :
    maxBallCount (fullDigitSet q l) h =
      maxBallCount (((↑) : ℕ → ℝ) '' (fullDigitFinset q l (n_h + 2) : Set ℕ)) h := by
  let _ := hl.neZero_m
  have hl0 : l 0 = 0 := hl.l_zero
  have hInc : IsIncreasingWordSeq m (fun _ : ℕ ↦ (Set.univ : Set (DigitWord m _))) :=
    ⟨by ext w; simp [Subsingleton.elim w (emptyWord m)], fun _ ↦ trivial,
      fun _ _ _ ↦ trivial, fun _ _ hnot ↦ (hnot trivial).elim⟩
  have hPref : IsPrefixClosedWordSeq m (fun _ : ℕ ↦ (Set.univ : Set (DigitWord m _))) :=
    fun _ _ _ ↦ trivial
  have hmain := (maxBallCount_wordSpectrum_eq hl hInc hPref hh hn1 hn2).1
  rw [fullDigitSet_eq_wordSpectrum_univ q l hl0]
  have himg : wordEval q l '' (Set.univ : Set (DigitWord m (n_h + 2))) =
      (fullDigitFinset q l (n_h + 2) : Set ℕ) := by
    ext y
    simp [mem_fullDigitFinset_iff]
  rwa [himg] at hmain

/-! ### Full Digit Set Upper and Lower Density Bounds (Lemma 4.2) -/

private theorem exists_pow_bracket {q : ℕ} (hq : 2 ≤ q) {h : ℝ} (hh : 1 ≤ h) :
    ∃ n_h : ℕ, (q : ℝ) ^ n_h ≤ 2 * h ∧ 2 * h < (q : ℝ) ^ (n_h + 1) := by
  classical
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hex : ∃ n : ℕ, 2 * h < (q : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt hq1).eventually_gt_atTop (2 * h) |>.exists
  let k := Nat.find hex
  have hk_gt : 2 * h < (q : ℝ) ^ k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hk_gt
    linarith
  obtain ⟨n_h, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  refine ⟨n_h, ?_, ?_⟩
  · by_contra! hgt
    have hk_lt : n_h < k := by omega
    exact Nat.find_min hex hk_lt hgt
  · rw [hk_eq] at hk_gt
    exact hk_gt

/-- Polynomial upper bound for `M_Γ(h)` (Lemma 4.2). -/
theorem exists_maxBallCount_fullDigitSet_le {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 1 ≤ h →
      maxBallCount (fullDigitSet q l) h ≤ ENNReal.ofReal (C * h ^ similarityDim q m) := by
  have hm2 := hl.1
  have hmq := hl.2.1
  have hq2 := hl.two_le_q
  let r0 : ℝ := similarityDim q m
  have hr0_pos : 0 < r0 := similarityDim_pos hm2 hmq
  let C : ℝ := (2 : ℝ) ^ r0 * (m : ℝ) ^ 2
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun h hh ↦ ?_⟩
  obtain ⟨n_h, hn1, hn2⟩ := exists_pow_bracket hq2 hh
  rw [maxBallCount_fullDigitSet_eq hl hh hn1 hn2]
  have hfin : (((↑) : ℕ → ℝ) '' (fullDigitFinset q l (n_h + 2) : Set ℕ)).Finite :=
    Set.Finite.image _ (Finset.finite_toSet _)
  have hle_card : maxBallCount (((↑) : ℕ → ℝ) '' (fullDigitFinset q l (n_h + 2) : Set ℕ)) h ≤
      ((m ^ (n_h + 2) : ℕ) : ℝ≥0∞) := by
    refine (maxBallCount_le_coe_ncard hfin h).trans ?_
    rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
      card_fullDigitFinset q l (n_h + 2) hq2 hl.2.2.1 hl.2.2.2.2]
  have hreal_le : ((m ^ (n_h + 2) : ℕ) : ℝ) ≤ C * h ^ r0 := by
    have hm_eq : (m : ℝ) = (q : ℝ) ^ r0 := (rpow_similarityDim hm2 hmq).symm
    have hq_nonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hpow_m : ((m ^ (n_h + 2) : ℕ) : ℝ) = (m : ℝ) ^ 2 * (m : ℝ) ^ n_h := by
      push_cast
      rw [pow_add]
      ring
    have hpow_q : (m : ℝ) ^ n_h = ((q : ℝ) ^ n_h) ^ r0 := by
      rw [hm_eq, ← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg,
        ← Real.rpow_natCast, ← Real.rpow_mul hq_nonneg, mul_comm]
    have hrpow_le : ((q : ℝ) ^ n_h) ^ r0 ≤ (2 * h) ^ r0 :=
      Real.rpow_le_rpow (pow_nonneg hq_nonneg _) hn1 hr0_pos.le
    have h2h : (2 * h) ^ r0 = (2 : ℝ) ^ r0 * h ^ r0 :=
      Real.mul_rpow zero_le_two (by linarith)
    rw [hpow_m, hpow_q]
    calc
      (m : ℝ) ^ 2 * ((q : ℝ) ^ n_h) ^ r0
        ≤ (m : ℝ) ^ 2 * (2 * h) ^ r0 := mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = C * h ^ r0 := by
        rw [h2h]
        dsimp [C]
        ring
  refine hle_card.trans ?_
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal hreal_le

theorem one_le_upperBeurlingDensity_fullDigitSet {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) :
    (1 : ℝ≥0∞) ≤ upperBeurlingDensity (similarityDim q m) (fullDigitSet q l) := by
  let _ := hl.neZero_m
  have hm2 := hl.1
  have hmq := hl.2.1
  have hq2 := hl.two_le_q
  let r0 : ℝ := similarityDim q m
  have h_count_seq : ∀ n : ℕ, 1 ≤ n →
      ((m ^ n : ℕ) : ℝ≥0∞) ≤ maxBallCount (fullDigitSet q l) ((q : ℝ) ^ n) := by
    intro n hn
    let x₀ : ℝ := 0
    let h₀ : ℝ := (q : ℝ) ^ n
    have h_sub : ((↑) : ℕ → ℝ) '' (fullDigitFinset q l n : Set ℕ) ⊆
        fullDigitSet q l ∩ openIntervalBall x₀ h₀ := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn, ⟨y, hy, rfl⟩⟩⟩
      · obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hy
        rw [mem_openIntervalBall_iff]
        have hy_lt : (wordEval q l w : ℝ) < (q : ℝ) ^ n := by
          exact_mod_cast wordEval_lt_pow hq2 hl.2.2.2.2 w
        have hy_nonneg : (0 : ℝ) ≤ (wordEval q l w : ℝ) := Nat.cast_nonneg _
        have hq_pos : (0 : ℝ) < (q : ℝ) ^ n := pow_pos (by exact_mod_cast (by omega : 0 < q)) _
        exact ⟨by linarith, by linarith⟩
    have hcard : ((m ^ n : ℕ) : ℝ≥0∞) =
        ((((↑) : ℕ → ℝ) '' (fullDigitFinset q l n : Set ℕ)).encard : ℝ≥0∞) := by
      have hfin : (((↑) : ℕ → ℝ) '' (fullDigitFinset q l n : Set ℕ)).Finite :=
        Set.Finite.image _ (Finset.finite_toSet _)
      rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe,
        Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
        card_fullDigitFinset q l n hq2 hl.2.2.1 hl.2.2.2.2]
    rw [hcard]
    exact (ENat.toENNReal_mono (Set.encard_mono h_sub)).trans
      (encard_inter_openIntervalBall_le_maxBallCount (fullDigitSet q l) x₀ h₀)
  refine ENNReal.le_of_forall_pos_le_add fun ε _ _ ↦ ?_
  rw [upperBeurlingDensity_def]
  by_contra! hlt
  have hbound_lt : Filter.limsup (fun h : ℝ ↦ maxBallCount (fullDigitSet q l) h /
      ENNReal.ofReal (h ^ r0)) Filter.atTop < (1 : ℝ≥0∞) :=
    lt_of_le_of_lt le_self_add hlt
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hbound_lt)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (q : ℝ) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (by omega : 1 < q))
  obtain ⟨n, hnH⟩ := (htend.eventually_ge_atTop (max H (q : ℝ))).exists
  have hn1 : 1 ≤ n := by
    by_contra! hn0
    have hn_eq0 : n = 0 := by omega
    rw [hn_eq0, pow_zero] at hnH
    have hq1 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
    linarith [le_max_right H (q : ℝ)]
  have hH_le : H ≤ (q : ℝ) ^ n := (le_max_left H (q : ℝ)).trans hnH
  have h_eval := hH ((q : ℝ) ^ n) hH_le
  have h_ge1 : (1 : ℝ≥0∞) ≤
      maxBallCount (fullDigitSet q l) ((q : ℝ) ^ n) / ENNReal.ofReal (((q : ℝ) ^ n) ^ r0) := by
    have hpow_eq : ((q : ℝ) ^ n) ^ r0 = (m : ℝ) ^ n := by
      have hm_eq : (m : ℝ) = (q : ℝ) ^ r0 := (rpow_similarityDim hm2 hmq).symm
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg q), mul_comm,
        Real.rpow_mul (Nat.cast_nonneg q), Real.rpow_natCast, hm_eq]
    rw [hpow_eq]
    have h_denom : ENNReal.ofReal ((m : ℝ) ^ n) = ((m ^ n : ℕ) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_natCast, Nat.cast_pow]
    rw [h_denom]
    have h1 := h_count_seq n hn1
    have hne0 : ((m ^ n : ℕ) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast (pow_ne_zero n (by omega : m ≠ 0))
    have hneTop : ((m ^ n : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl hneTop)).mpr (by simpa using h1)
  exact h_ge1.not_gt h_eval

theorem upperBeurlingDensity_fullDigitSet_lt_top {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) :
    upperBeurlingDensity (similarityDim q m) (fullDigitSet q l) < ⊤ := by
  obtain ⟨C, _hC_pos, hC⟩ := exists_maxBallCount_fullDigitSet_le hl
  have hlim_le : upperBeurlingDensity (similarityDim q m) (fullDigitSet q l) ≤
      ENNReal.ofReal C := by
    refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with h hh
    have h1 := hC h hh
    have hpow_pos : 0 < h ^ similarityDim q m :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le hh) _
    calc
      maxBallCount (fullDigitSet q l) h / ENNReal.ofReal (h ^ similarityDim q m)
        ≤ ENNReal.ofReal (C * h ^ similarityDim q m) /
            ENNReal.ofReal (h ^ similarityDim q m) := by gcongr
      _ = ENNReal.ofReal (C * h ^ similarityDim q m / h ^ similarityDim q m) := by
          rw [ENNReal.ofReal_div_of_pos hpow_pos]
      _ = ENNReal.ofReal C := by
          rw [mul_div_cancel_right₀ _ hpow_pos.ne']
  exact hlim_le.trans_lt ENNReal.ofReal_lt_top

theorem eventually_maxBallCount_fullDigitSet_div_le {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℝ, ∀ h : ℝ, H ≤ h →
      maxBallCount (fullDigitSet q l) h / ENNReal.ofReal (h ^ similarityDim q m) ≤
        upperBeurlingDensity (similarityDim q m) (fullDigitSet q l) + ENNReal.ofReal ε := by
  have htop := upperBeurlingDensity_fullDigitSet_lt_top hl
  have hlt : upperBeurlingDensity (similarityDim q m) (fullDigitSet q l) <
      upperBeurlingDensity (similarityDim q m) (fullDigitSet q l) + ENNReal.ofReal ε :=
    ENNReal.lt_add_right htop.ne (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.mp (Filter.eventually_lt_of_limsup_lt hlt)
  exact ⟨H, fun h hh ↦ (hH h hh).le⟩

/-! ### Two-Sided Block Interval-Count Comparison (Lemma 4.3) -/

private theorem fullDigitFinset_decomp {q m β γ : ℕ} {l : Fin m → ℕ}
    (_hl : IsNormalizedDigitMap q m l) (hβγ : β ≤ γ) :
    fullDigitFinset q l γ =
      (fullDigitFinset q l β ×ˢ fullDigitFinset q l (γ - β)).image
        (fun p ↦ p.1 + q ^ β * p.2) := by
  ext x
  simp only [mem_fullDigitFinset_iff, Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨wordEval q l (prefixWord hβγ w), wordEval q l (suffixWord hβγ w),
      ⟨⟨prefixWord hβγ w, rfl⟩, ⟨suffixWord hβγ w, rfl⟩⟩, ?_⟩
    exact (wordEval_split q hβγ l w).symm
  · rintro ⟨a, b, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
    let e : Fin γ ≃ Fin (β + (γ - β)) := (Fin.castOrderIso (by omega)).toEquiv
    refine ⟨fun i ↦ appendWord u v (e i), ?_⟩
    have hsum : wordEval q l (fun i ↦ appendWord u v (e i)) = wordEval q l (appendWord u v) := by
      rw [wordEval_def, wordEval_def, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hidx : (e.symm i).1 = i.1 := rfl
      simp [hidx]
    rw [hsum, wordEval_appendWord]

private theorem add_mul_pow_injOn {q m β k : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) :
    Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + q ^ β * p.2)
      ((fullDigitFinset q l β : Set ℕ) ×ˢ (fullDigitFinset q l k : Set ℕ)) := by
  rintro ⟨a₁, b₁⟩ ⟨ha₁, _⟩ ⟨a₂, b₂⟩ ⟨ha₂, _⟩ heq
  obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp ha₁
  obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp ha₂
  have hlt₁ : wordEval q l u₁ < q ^ β := wordEval_lt_pow hl.two_le_q hl.2.2.2.2 u₁
  have hlt₂ : wordEval q l u₂ < q ^ β := wordEval_lt_pow hl.two_le_q hl.2.2.2.2 u₂
  have ha_eq : wordEval q l u₁ = wordEval q l u₂ := by
    have hm := congrArg (· % q ^ β) heq
    dsimp only at hm
    rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt₁,
      add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt₂] at hm
    exact hm
  have hqpos : 0 < q ^ β := pow_pos (by have := hl.two_le_q; omega) β
  have hb_eq : b₁ = b₂ := by
    have hd := congrArg (· / q ^ β) heq
    dsimp only at hd
    rw [add_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt hlt₁, add_zero,
      add_comm, Nat.mul_add_div hqpos, Nat.div_eq_of_lt hlt₂, add_zero] at hd
    exact hd
  exact Prod.ext ha_eq hb_eq

/-- Two-sided interval-count and `M_F(h)` comparison for `F = S + q^β Γ_{γ - β}` (Lemma 4.3). -/
theorem card_blockSum_inter_interval_sub_le {q m β γ : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) (hβγ : β < γ)
    {S : Finset ℕ} (hS : S ⊆ fullDigitFinset q l β) :
    let F : Finset ℕ :=
      (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2)
    let θ : ℝ := (S.card : ℝ) / (m : ℝ) ^ β
    F.card = S.card * m ^ (γ - β) ∧
    F ⊆ fullDigitFinset q l γ ∧
    (∀ U : Set ℝ, U.OrdConnected →
      |((let _ := Classical.decPred (fun x : ℕ ↦ (x : ℝ) ∈ U)
        (F.filter (fun x : ℕ ↦ (x : ℝ) ∈ U)).card : ℝ)) -
        θ * ((let _ := Classical.decPred (fun x : ℕ ↦ (x : ℝ) ∈ U)
          ((fullDigitFinset q l γ).filter (fun x : ℕ ↦ (x : ℝ) ∈ U)).card : ℝ))| ≤
        2 * (S.card : ℝ)) ∧
    (∀ h : ℝ, 0 < h →
      |maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h -
        θ * maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h| ≤
        2 * (S.card : ℝ)) := by
  classical
  dsimp only
  have hm2 := hl.1
  have hq2 := hl.two_le_q
  have hm_pos : (0 : ℝ) < (m : ℝ) ^ β := pow_pos (by exact_mod_cast (by omega : 0 < m)) β
  have hinj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + q ^ β * p.2)
      ↑(S ×ˢ fullDigitFinset q l (γ - β)) := by
    refine (add_mul_pow_injOn (k := γ - β) hl).mono ?_
    intro p hp
    rcases Finset.mem_coe.mp hp |> Finset.mem_product.mp with ⟨hp1, hp2⟩
    exact ⟨hS hp1, hp2⟩
  have hcard_F : ((S ×ˢ fullDigitFinset q l (γ - β)).image
      (fun p ↦ p.1 + q ^ β * p.2)).card = S.card * m ^ (γ - β) := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product,
      card_fullDigitFinset q l (γ - β) hq2 hl.2.2.1 hl.2.2.2.2]
  have hsub_F : ((S ×ˢ fullDigitFinset q l (γ - β)).image
      (fun p ↦ p.1 + q ^ β * p.2)) ⊆ fullDigitFinset q l γ := by
    rw [fullDigitFinset_decomp hl hβγ.le]
    exact Finset.image_subset_image (Finset.product_subset_product_left hS)
  have hU_bound : ∀ U : Set ℝ, U.OrdConnected →
      |(((S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2) |>.filter
          (fun x : ℕ ↦ (x : ℝ) ∈ U)).card : ℝ) -
        ((S.card : ℝ) / (m : ℝ) ^ β) *
          (((fullDigitFinset q l γ).filter (fun x : ℕ ↦ (x : ℝ) ∈ U)).card : ℝ)| ≤
        2 * (S.card : ℝ) := by
    intro U hU
    let F := (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2)
    let Γ₀ := fullDigitFinset q l (γ - β)
    let Γ_β := fullDigitFinset q l β
    let Γ_γ := fullDigitFinset q l γ
    let f : ℕ × ℕ → ℕ := fun p ↦ p.1 + q ^ β * p.2
    let P_U : ℕ → Prop := fun x ↦ (x : ℝ) ∈ U
    have hcard_fiber : ∀ (A : Finset ℕ), A ⊆ Γ_β →
        (((A ×ˢ Γ₀).image f |>.filter P_U).card : ℝ) =
        ∑ a ∈ A, ((Γ₀.filter (fun b ↦ P_U (a + q ^ β * b))).card : ℝ) := by
      intro A hA
      have hinjA : Set.InjOn f ↑(A ×ˢ Γ₀) := by
        refine (add_mul_pow_injOn (k := γ - β) hl).mono ?_
        intro p hp
        rcases Finset.mem_coe.mp hp |> Finset.mem_product.mp with ⟨hp1, hp2⟩
        exact ⟨hA hp1, hp2⟩
      have hfilter_eq : ((A ×ˢ Γ₀).image f |>.filter P_U) =
          ((A ×ˢ Γ₀).filter (fun p ↦ P_U (f p))).image f := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, hP⟩
          exact ⟨⟨a, b⟩, ⟨hab, hP⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨hab, hP⟩, rfl⟩
          exact ⟨⟨⟨a, b⟩, hab, rfl⟩, hP⟩
      rw [hfilter_eq, Finset.card_image_of_injOn (hinjA.mono (fun _ hx ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hx ⊢
        exact hx.1))]
      have hprod_eq : ((A ×ˢ Γ₀).filter (fun p ↦ P_U (f p))).card =
          ∑ a ∈ A, (Γ₀.filter (fun b ↦ P_U (f (a, b)))).card := by
        have hbi : ((A ×ˢ Γ₀).filter (fun p ↦ P_U (f p))) =
            A.biUnion (fun a ↦ (Γ₀.filter (fun b ↦ P_U (f (a, b)))).image (fun b ↦ (a, b))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨⟨ha, hb⟩, hP⟩
            exact ⟨a, ha, b, ⟨hb, hP⟩, rfl⟩
          · rintro ⟨a', ha', b', ⟨hb', hP⟩, heq⟩
            rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
            exact ⟨⟨ha', hb'⟩, hP⟩
        rw [hbi, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          exact Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2)
        · intro a₁ _ a₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          rintro ⟨x, y⟩ hx hy
          obtain ⟨b₁, _, hb₁⟩ := Finset.mem_image.mp hx
          obtain ⟨b₂, _, hb₂⟩ := Finset.mem_image.mp hy
          exact hne (Prod.ext_iff.mp (hb₁.trans hb₂.symm)).1
      rw [hprod_eq, Nat.cast_sum]
    have hdiff_fiber : ∀ a₁ ∈ Γ_β, ∀ a₂ ∈ Γ_β,
        |((Γ₀.filter (fun b ↦ P_U (a₁ + q ^ β * b))).card : ℝ) -
          ((Γ₀.filter (fun b ↦ P_U (a₂ + q ^ β * b))).card : ℝ)| ≤ 2 := by
      intro a₁ ha₁ a₂ ha₂
      obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨u₂, -, rfl⟩ := Finset.mem_image.mp ha₂
      have h_sub_2 : ∀ (v₁ v₂ : DigitWord m β),
          ((Γ₀.filter (fun b ↦ P_U (wordEval q l v₁ + q ^ β * b))).card : ℝ) ≤
          ((Γ₀.filter (fun b ↦ P_U (wordEval q l v₂ + q ^ β * b))).card : ℝ) + 2 := by
        intro v₁ v₂
        let A := Γ₀.filter (fun b ↦ P_U (wordEval q l v₁ + q ^ β * b))
        let B := Γ₀.filter (fun b ↦ P_U (wordEval q l v₂ + q ^ β * b))
        change (A.card : ℝ) ≤ (B.card : ℝ) + 2
        rcases le_or_gt A.card 2 with hle2 | hgt2
        · have : (A.card : ℝ) ≤ 2 := by exact_mod_cast hle2
          linarith [Nat.cast_nonneg (α := ℝ) B.card]
        have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
        let bmin := A.min' hAne
        let bmax := A.max' hAne
        let Amid := (A.erase bmin).erase bmax
        have hAmid_sub : Amid ⊆ B := by
          intro b hb
          have hbA : b ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).2
          have hb_ne_max : b ≠ bmax := (Finset.mem_erase.mp hb).1
          have hb_ne_min : b ≠ bmin := (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
          have h1 : bmin < b := lt_of_le_of_ne (A.min'_le b hbA) hb_ne_min.symm
          have h2 : b < bmax := lt_of_le_of_ne (A.le_max' b hbA) hb_ne_max
          have hb_G0 : b ∈ Γ₀ := (Finset.mem_filter.mp hbA).1
          have hbmin_P : P_U (wordEval q l v₁ + q ^ β * bmin) :=
            (Finset.mem_filter.mp (A.min'_mem hAne)).2
          have hbmax_P : P_U (wordEval q l v₁ + q ^ β * bmax) :=
            (Finset.mem_filter.mp (A.max'_mem hAne)).2
          have hlt1 : wordEval q l v₁ + q ^ β * bmin < wordEval q l v₂ + q ^ β * b := by
            have hb12 : bmin + 1 ≤ b := h1
            have hv1_lt : wordEval q l v₁ < q ^ β := wordEval_lt_pow hq2 hl.2.2.2.2 v₁
            nlinarith
          have hlt2 : wordEval q l v₂ + q ^ β * b < wordEval q l v₁ + q ^ β * bmax := by
            have hb23 : b + 1 ≤ bmax := h2
            have hv2_lt : wordEval q l v₂ < q ^ β := wordEval_lt_pow hq2 hl.2.2.2.2 v₂
            nlinarith
          have h_icc : ((wordEval q l v₂ + q ^ β * b : ℕ) : ℝ) ∈
              Set.Icc ((wordEval q l v₁ + q ^ β * bmin : ℕ) : ℝ)
                ((wordEval q l v₁ + q ^ β * bmax : ℕ) : ℝ) :=
            ⟨by exact_mod_cast hlt1.le, by exact_mod_cast hlt2.le⟩
          have hmem_mid : ((wordEval q l v₂ + q ^ β * b : ℕ) : ℝ) ∈ U :=
            hU.out hbmin_P hbmax_P h_icc
          exact Finset.mem_filter.mpr ⟨hb_G0, hmem_mid⟩
        have hcard1 : (A.erase bmin).card = A.card - 1 :=
          Finset.card_erase_of_mem (A.min'_mem hAne)
        have hcard2 : (A.erase bmin).card - 1 ≤ Amid.card := by
          have h_eq : (A.erase bmin).card - 1 ≤ ((A.erase bmin).erase bmax).card := by
            have hle := Finset.card_erase_le (a := bmax) (s := A.erase bmin)
            have hlt : (A.erase bmin).card - 1 ≤ ((A.erase bmin).erase bmax).card := by
              by_cases hmem : bmax ∈ A.erase bmin
              · rw [Finset.card_erase_of_mem hmem]
              · rw [Finset.erase_eq_of_notMem hmem]
                omega
            exact hlt
          exact h_eq
        have hcard_erase : A.card ≤ Amid.card + 2 := by omega
        have hcard_le : Amid.card ≤ B.card := Finset.card_le_card hAmid_sub
        exact_mod_cast hcard_erase.trans (by omega)
      rw [abs_sub_le_iff]
      constructor
      · linarith [h_sub_2 u₁ u₂]
      · linarith [h_sub_2 u₂ u₁]
    have hΓ_card : (Γ_β.card : ℝ) = (m : ℝ) ^ β := by
      rw [← Nat.cast_pow, card_fullDigitFinset q l β hq2 hl.2.2.1 hl.2.2.2.2]
    let g : ℕ → ℝ := fun a ↦
      ((Γ₀.filter (fun b ↦ P_U (a + q ^ β * b))).card : ℝ)
    have hLHS : ((F.filter P_U).card : ℝ) = ∑ a ∈ S, g a := hcard_fiber S hS
    have hRHS_sum : ((Γ_γ.filter P_U).card : ℝ) = ∑ a ∈ Γ_β, g a := by
      have hdecomp := fullDigitFinset_decomp hl hβγ.le
      change (((fullDigitFinset q l γ).filter P_U).card : ℝ) = ∑ a ∈ Γ_β, g a
      rw [hdecomp]
      exact hcard_fiber Γ_β Finset.Subset.rfl
    change |((F.filter P_U).card : ℝ) -
        ((S.card : ℝ) / (m : ℝ) ^ β) * ((Γ_γ.filter P_U).card : ℝ)| ≤ 2 * (S.card : ℝ)
    rw [hLHS, hRHS_sum, ← hΓ_card]
    have hmul_eq : (Γ_β.card : ℝ) * (∑ a ∈ S, g a - ((S.card : ℝ) / (Γ_β.card : ℝ)) *
        ∑ a ∈ Γ_β, g a) =
        ∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (g a₁ - g a₂) := by
      have hΓ_ne : (Γ_β.card : ℝ) ≠ 0 := by rw [hΓ_card]; exact hm_pos.ne'
      calc
        (Γ_β.card : ℝ) * (∑ a ∈ S, g a - ((S.card : ℝ) / (Γ_β.card : ℝ)) * ∑ a ∈ Γ_β, g a)
          = (Γ_β.card : ℝ) * (∑ a ∈ S, g a) - (S.card : ℝ) * ∑ a ∈ Γ_β, g a := by
              rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hΓ_ne]
        _ = (∑ a₁ ∈ S, ∑ _a₂ ∈ Γ_β, g a₁) - (∑ _a₁ ∈ S, ∑ a₂ ∈ Γ_β, g a₂) := by
              simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
        _ = ∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (g a₁ - g a₂) := by
              simp [Finset.sum_sub_distrib]
    have hΓ_pos : (0 : ℝ) < (Γ_β.card : ℝ) := by rw [hΓ_card]; exact hm_pos
    have h_abs_mul : (Γ_β.card : ℝ) * |∑ a ∈ S, g a - ((S.card : ℝ) / (Γ_β.card : ℝ)) *
        ∑ a ∈ Γ_β, g a| = |∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (g a₁ - g a₂)| := by
      calc
        (Γ_β.card : ℝ) * |∑ a ∈ S, g a - ((S.card : ℝ) / (Γ_β.card : ℝ)) * ∑ a ∈ Γ_β, g a|
          = |(Γ_β.card : ℝ)| * |∑ a ∈ S, g a - ((S.card : ℝ) / (Γ_β.card : ℝ)) *
              ∑ a ∈ Γ_β, g a| := by rw [abs_of_pos hΓ_pos]
        _ = |(Γ_β.card : ℝ) * (∑ a ∈ S, g a - ((S.card : ℝ) / (Γ_β.card : ℝ)) *
              ∑ a ∈ Γ_β, g a)| := (abs_mul _ _).symm
        _ = |∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (g a₁ - g a₂)| := by rw [hmul_eq]
    have h_sum_le : |∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (g a₁ - g a₂)| ≤
        ∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (2 : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun a₁ ha₁ ↦ ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun a₂ ha₂ ↦ hdiff_fiber a₁ (hS ha₁) a₂ ha₂
    have h_rhs_val : (∑ a₁ ∈ S, ∑ a₂ ∈ Γ_β, (2 : ℝ)) = (Γ_β.card : ℝ) * (2 * (S.card : ℝ)) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring
    nlinarith [h_abs_mul, h_sum_le, h_rhs_val, hΓ_pos]
  refine ⟨hcard_F, hsub_F, ?_, fun h _hh ↦ ?_⟩
  · intro U hU
    simpa only using hU_bound U hU
  · let F := (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2)
    let θ : ℝ := (S.card : ℝ) / (m : ℝ) ^ β
    let ΛF : Set ℝ := ((↑) : ℕ → ℝ) '' (F : Set ℕ)
    let ΛΓ : Set ℝ := ((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)
    have hfinF : ΛF.Finite := Set.Finite.image _ (Finset.finite_toSet _)
    have hfinΓ : ΛΓ.Finite := Set.Finite.image _ (Finset.finite_toSet _)
    have hcard_inter : ∀ (A : Finset ℕ) (x : ℝ),
        ((((↑) : ℕ → ℝ) '' (A : Set ℕ)) ∩ openIntervalBall x h).ncard =
          (A.filter (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall x h)).card := by
      intro A x
      have himg : ((((↑) : ℕ → ℝ) '' (A : Set ℕ)) ∩ openIntervalBall x h) =
          ((↑) : ℕ → ℝ) '' ((A.filter (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall x h) : Finset ℕ) :
            Set ℕ) := by
        ext r
        simp only [Set.mem_inter_iff, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
          openIntervalBall_def, Set.mem_Ioo]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, h1, h2⟩
          exact ⟨a, ⟨ha, h1, h2⟩, rfl⟩
        · rintro ⟨a, ⟨ha, h1, h2⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, h1, h2⟩
      rw [himg, Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset]
    have hord : ∀ x : ℝ, (openIntervalBall x h).OrdConnected := fun x ↦ Set.ordConnected_Ioo
    rw [abs_sub_le_iff]
    constructor
    · obtain ⟨xF, hxF⟩ := exists_maxBallCount_eq_ncard_of_finite hfinF h
      have hM_F : maxBallCountReal ΛF h =
          ((F.filter (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall xF h)).card : ℝ) := by
        rw [maxBallCountReal_def, hxF, ENNReal.toReal_natCast, hcard_inter]
      have hM_Γ_le : ((fullDigitFinset q l γ |>.filter
          (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall xF h)).card : ℝ) ≤ maxBallCountReal ΛΓ h := by
        rw [← hcard_inter]
        exact ncard_inter_openIntervalBall_le_maxBallCountReal hfinΓ xF h
      have hU := (abs_sub_le_iff.mp (hU_bound (openIntervalBall xF h) (hord xF))).1
      have hθ_nonneg : 0 ≤ θ := by positivity
      nlinarith [hM_F, hM_Γ_le, mul_le_mul_of_nonneg_left hM_Γ_le hθ_nonneg]
    · obtain ⟨xΓ, hxΓ⟩ := exists_maxBallCount_eq_ncard_of_finite hfinΓ h
      have hM_Γ : maxBallCountReal ΛΓ h =
          (((fullDigitFinset q l γ).filter
            (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall xΓ h)).card : ℝ) := by
        rw [maxBallCountReal_def, hxΓ, ENNReal.toReal_natCast, hcard_inter]
      have hM_F_le : ((F.filter (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall xΓ h)).card : ℝ) ≤
          maxBallCountReal ΛF h := by
        rw [← hcard_inter]
        exact ncard_inter_openIntervalBall_le_maxBallCountReal hfinF xΓ h
      have hU := (abs_sub_le_iff.mp (hU_bound (openIntervalBall xΓ h) (hord xΓ))).2
      have hθ_nonneg : 0 ≤ θ := by positivity
      have hsub_le : θ * maxBallCountReal ΛΓ h - maxBallCountReal ΛF h ≤
          θ * (((fullDigitFinset q l γ).filter
            (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall xΓ h)).card : ℝ) -
            ((F.filter (fun y : ℕ ↦ (y : ℝ) ∈ openIntervalBall xΓ h)).card : ℝ) := by
        rw [hM_Γ]
        linarith
      exact hsub_le.trans (by simpa [θ] using hU)

end Papers.arxiv_2610_26146
