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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.OrdConnected
public import Papers.arxiv_2610_26146.BeurlingDensity
public import Papers.arxiv_2610_26146.WordCounting

import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic

/-!
# Digit-Truncation Closure and Asymptotic Calibration Helpers

Helper lemmas for digit-truncation closure (`digitTruncClosure`), small-interval counting on
digit-truncation closed subsets (`maxBallCountReal_truncClosed_le`), and asymptotic calibration
filters used in the finite-stage calibration lemma.

## Main declarations

- `digitTruncClosure`, `isDigitTruncClosed_digitTruncClosure`,
  `digitTruncClosure_subset_of_isDigitTruncClosed`: digit-truncation closure `A^*`.
- `maxBallCountReal_truncClosed_le`: small-interval bound for digit-truncation closed subsets.
- `isDigitTruncClosed_succ`: upward padding invariance of digit-truncation closure.
- `smallestDigitFinset_truncClosed`: truncation closure of prefix selection `Q_A`.
- `tendsto_rpow_atTop_of_one_lt_real`, `tendsto_logb_div_id`, `tendsto_poly_mul_rpow_neg`:
  asymptotic filter helpers for finite-stage calibration.

## Source correspondence

- `Beurling-density-260921.tex` (`arXiv:2610.26146`), Section 4.2
  (Lemma 4.4 preliminaries).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_26146

open scoped ENNReal Filter NNReal

/-! ### Digit-Truncation Closure and Helpers -/

/-- Exact digit-truncation closure of `A ⊆ Γ_g`: `A^* = {a % q^k : a ∈ A, 0 ≤ k ≤ g}`. -/
def digitTruncClosure (q g : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ Finset.range (g + 1)).image (fun p ↦ p.1 % q ^ p.2)

theorem subset_digitTruncClosure (q g : ℕ) {A : Finset ℕ} {q_ge : 2 ≤ q}
    {m : ℕ} {l : Fin m → ℕ} (hl : ∀ i : Fin m, l i ≤ q - 2)
    (hA : A ⊆ fullDigitFinset q l g) :
    A ⊆ digitTruncClosure q g A := by
  intro a ha
  refine Finset.mem_image.mpr ⟨(a, g), Finset.mem_product.mpr
    ⟨ha, Finset.mem_range.mpr (Nat.lt_succ_self g)⟩, ?_⟩
  obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g a).mp (hA ha)
  exact Nat.mod_eq_of_lt (wordEval_lt_pow q_ge hl w)

theorem card_digitTruncClosure_le (q g : ℕ) (A : Finset ℕ) :
    (digitTruncClosure q g A).card ≤ (g + 1) * A.card := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_range, mul_comm]

theorem digitTruncClosure_subset_fullDigitFinset {q m g : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {A : Finset ℕ} (hA : A ⊆ fullDigitFinset q l g) :
    digitTruncClosure q g A ⊆ fullDigitFinset q l g := by
  let _ := hl.neZero_m
  have hl0 : l 0 = 0 := hl.l_zero
  intro x hx
  obtain ⟨⟨a, k⟩, hak, rfl⟩ := Finset.mem_image.mp hx
  have ha : a ∈ A := (Finset.mem_product.mp hak).1
  have hk : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hak).2)
  obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g a).mp (hA ha)
  rw [wordEval_mod_pow hk hl.two_le_q hl.2.2.2.2 w]
  let w' : DigitWord m g := fun i ↦ if hi : i.1 < k then prefixWord hk w ⟨i.1, hi⟩ else 0
  have hev : wordEval q l w' = wordEval q l (prefixWord hk w) := by
    let e : Fin g ≃ Fin (k + (g - k)) := (Fin.castOrderIso (by omega)).toEquiv
    have hsum : wordEval q l w' = wordEval q l (padZeroWord (g - k) (prefixWord hk w)) := by
      rw [wordEval_def, wordEval_def, ← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi_val : (e.symm i).1 = i.1 := rfl
      by_cases hi : i.1 < k
      · simp [w', padZeroWord_apply, hi, hi_val]
      · simp [w', padZeroWord_apply, hi, hi_val]
    rw [hsum, wordEval_padZeroWord q l hl0]
  exact (mem_fullDigitFinset_iff q l g _).mpr ⟨w', hev⟩

theorem isDigitTruncClosed_digitTruncClosure {q m g : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {A : Finset ℕ} (hA : A ⊆ fullDigitFinset q l g) :
    IsDigitTruncClosed q l g (digitTruncClosure q g A) := by
  rw [isDigitTruncClosed_iff_mod_pow hl]
  refine ⟨digitTruncClosure_subset_fullDigitFinset hl hA, fun x hx k' _hk' ↦ ?_⟩
  obtain ⟨⟨a, k⟩, hak, rfl⟩ := Finset.mem_image.mp hx
  have ha : a ∈ A := (Finset.mem_product.mp hak).1
  have hk : k ≤ g := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hak).2)
  refine Finset.mem_image.mpr ⟨(a, min k k'), Finset.mem_product.mpr
    ⟨ha, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr ((min_le_left _ _).trans hk))⟩, ?_⟩
  dsimp only
  rcases le_total k k' with hle | hge
  · rw [min_eq_left hle]
    have hlt : a % q ^ k < q ^ k := Nat.mod_lt a (pow_pos (by have := hl.two_le_q; omega) k)
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by have := hl.two_le_q; omega) hle))).symm
  · rw [min_eq_right hge]
    exact (Nat.mod_mod_of_dvd a (Nat.pow_dvd_pow q hge)).symm

theorem digitTruncClosure_subset_of_isDigitTruncClosed {q m g : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {A F : Finset ℕ} (hAF : A ⊆ F)
    (hF : IsDigitTruncClosed q l g F) :
    digitTruncClosure q g A ⊆ F := by
  rw [isDigitTruncClosed_iff_mod_pow hl] at hF
  intro x hx
  obtain ⟨⟨a, k⟩, hak, rfl⟩ := Finset.mem_image.mp hx
  exact hF.2 a (hAF (Finset.mem_product.mp hak).1) k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hak).2))

/-- Padding a digit-truncation closed set `F ⊆ Γ_g` into `Γ_{g+1}` preserves closure. -/
theorem isDigitTruncClosed_succ {q m g : ℕ} {l : Fin m → ℕ} (hl : IsNormalizedDigitMap q m l)
    {F : Finset ℕ} (hF : IsDigitTruncClosed q l g F) :
    IsDigitTruncClosed q l (g + 1) F := by
  let _ := hl.neZero_m
  have hl0 : l 0 = 0 := hl.l_zero
  rw [isDigitTruncClosed_iff_mod_pow hl] at hF ⊢
  refine ⟨fun x hx ↦ ?_, fun x hx k hk ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g x).mp (hF.1 hx)
    refine (mem_fullDigitFinset_iff q l (g + 1) _).mpr ⟨padZeroWord 1 w, ?_⟩
    exact wordEval_padZeroWord q l hl0 1 w
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g x).mp (hF.1 hx)
      have hlt_pow : wordEval q l w < q ^ (g + 1) :=
        (wordEval_lt_pow hl.two_le_q hl.2.2.2.2 w).trans
          (pow_lt_pow_right₀ (by have := hl.two_le_q; omega) (Nat.lt_succ_self g))
      rwa [Nat.mod_eq_of_lt hlt_pow]
    · exact hF.2 x hx k (Nat.lt_succ_iff.mp hlt)

/-- Small-interval counting lemma for digit-truncation closed `F ⊆ Γ_g`. -/
theorem maxBallCountReal_truncClosed_le {q m g : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {F : Finset ℕ} (hF : IsDigitTruncClosed q l g F)
    {h : ℝ} (hh : 1 ≤ h) :
    ∃ n_h : ℕ, (q : ℝ) ^ n_h ≤ 2 * h ∧ 2 * h < (q : ℝ) ^ (n_h + 1) ∧
      maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h ≤
        (F.filter (fun x : ℕ ↦ x < q ^ (n_h + 2))).card := by
  classical
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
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
  have hn1 : (q : ℝ) ^ n_h ≤ 2 * h := by
    by_contra! hgt
    have hk_lt : n_h < k := by omega
    exact Nat.find_min hex hk_lt hgt
  have hn2 : 2 * h < (q : ℝ) ^ (n_h + 1) := by
    rw [hk_eq] at hk_gt
    exact hk_gt
  refine ⟨n_h, hn1, hn2, ?_⟩
  let ΛF : Set ℝ := ((↑) : ℕ → ℝ) '' (F : Set ℕ)
  have hfin : ΛF.Finite := Set.Finite.image _ (Finset.finite_toSet _)
  refine maxBallCountReal_le_of_forall_ncard_le hfin fun x ↦ ?_
  have hclosed_mod := (isDigitTruncClosed_iff_mod_pow hl F).mp hF
  rcases Set.eq_empty_or_nonempty (ΛF ∩ openIntervalBall x h) with hempty | hne
  · simp [hempty]
  obtain ⟨y0r, hy0⟩ := hne
  obtain ⟨y0, hy0F, rfl⟩ := hy0.1
  let d : ℕ := y0 / q ^ (n_h + 2)
  have hsame_div : ∀ y ∈ F, (y : ℝ) ∈ openIntervalBall x h → y / q ^ (n_h + 2) = d := by
    intro y hyF hyball
    rcases le_or_gt (n_h + 2) g with hg | hg
    · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g y).mp (hclosed_mod.1 hyF)
      obtain ⟨w0, hw0_eq⟩ := (mem_fullDigitFinset_iff q l g y0).mp (hclosed_mod.1 hy0F)
      by_contra hne_div
      let Sdiff : Finset (Fin g) := Finset.univ.filter (fun i ↦ w i ≠ w0 i)
      have hne_s : suffixWord hg w ≠ suffixWord hg w0 := by
        intro hs
        apply hne_div
        dsimp [d]
        rw [← hw0_eq, wordEval_div_pow hg hq2 hl.2.2.2.2 w,
          wordEval_div_pow hg hq2 hl.2.2.2.2 w0, hs]
      have hex_diff : ∃ i : Fin g, w i ≠ w0 i ∧ n_h + 2 ≤ i.1 := by
        by_contra hall
        push Not at hall
        apply hne_s
        ext i
        by_contra hne_i
        have hlt := hall ⟨(n_h + 2) + i.1, by omega⟩
        have hne_at : w ⟨(n_h + 2) + i.1, by omega⟩ ≠ w0 ⟨(n_h + 2) + i.1, by omega⟩ :=
          fun h_eq ↦ hne_i (congrArg Fin.val h_eq)
        have hi_lt : n_h + 2 ≤ (⟨(n_h + 2) + i.1, by omega⟩ : Fin g).1 := by simp
        exact absurd hi_lt (hlt hne_at).not_ge
      have hSne : Sdiff.Nonempty := by
        obtain ⟨i, hi_ne, _⟩ := hex_diff
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩⟩
      obtain ⟨j, hjS, hjmax⟩ := Sdiff.exists_max_image id hSne
      have hj_ge : n_h + 2 ≤ j.1 := by
        obtain ⟨i, hi_ne, hi_ge⟩ := hex_diff
        exact hi_ge.trans (hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩))
      have hjne : w j ≠ w0 j := (Finset.mem_filter.mp hjS).2
      have hagree : ∀ i : Fin g, j < i → w i = w0 i := by
        intro i hi
        by_contra hne_i
        exact (hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne_i⟩)).not_gt hi
      have hsep : (q : ℝ) ^ j.1 + (q : ℝ) - 2 ≤
          ((q - 1 : ℕ) : ℝ) * |(wordEval q l w : ℝ) - (wordEval q l w0 : ℝ)| := by
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · have hb := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hlt
            (fun i hi ↦ (hagree i hi).symm)
          have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hdiff_nonneg : 0 ≤ (wordEval q l w0 : ℝ) - (wordEval q l w : ℝ) := by
            by_contra! hneg
            have hmul := mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
            linarith [hb, hmul, hp1, hq2r]
          rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
          exact hb
        · have hb := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hgt hagree
          have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hdiff_nonneg : 0 ≤ (wordEval q l w : ℝ) - (wordEval q l w0 : ℝ) := by
            by_contra! hneg
            have hmul := mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
            linarith [hb, hmul, hp1, hq2r]
          rw [abs_of_nonneg hdiff_nonneg]
          exact hb
      have h_dist_lt : |(wordEval q l w : ℝ) - (wordEval q l w0 : ℝ)| < 2 * h := by
        rw [hw0_eq]
        have h1 := mem_openIntervalBall_iff.mp hyball
        have h2 := mem_openIntervalBall_iff.mp hy0.2
        rw [abs_lt]
        constructor <;> linarith
      have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
      have h_pow_le : (q : ℝ) ^ (n_h + 2) ≤ (q : ℝ) ^ j.1 :=
        pow_le_pow_right₀ (by linarith) hj_ge
      have h_rhs_lt : ((q : ℝ) - 1) * |(wordEval q l w : ℝ) - (wordEval q l w0 : ℝ)| <
          ((q : ℝ) - 1) * (q : ℝ) ^ (n_h + 1) :=
        mul_lt_mul_of_pos_left (h_dist_lt.trans hn2) (by linarith)
      rw [hq_cast] at hsep
      have h_alg : ((q : ℝ) - 1) * (q : ℝ) ^ (n_h + 1) ≤ (q : ℝ) ^ (n_h + 2) := by
        have h_eq : ((q : ℝ) - 1) * (q : ℝ) ^ (n_h + 1) =
            (q : ℝ) ^ (n_h + 2) - (q : ℝ) ^ (n_h + 1) := by
          rw [pow_succ']
          ring
        have h_pos : (0 : ℝ) ≤ (q : ℝ) ^ (n_h + 1) := by positivity
        linarith
      linarith [h_pow_le, h_rhs_lt, h_alg, hsep]
    · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g y).mp (hclosed_mod.1 hyF)
      obtain ⟨w0, rfl⟩ := (mem_fullDigitFinset_iff q l g y0).mp (hclosed_mod.1 hy0F)
      have h1 : wordEval q l w < q ^ (n_h + 2) :=
        (wordEval_lt_pow hq2 hl.2.2.2.2 w).trans (pow_lt_pow_right₀ (by omega : 1 < q) hg)
      have h2 : wordEval q l w0 < q ^ (n_h + 2) :=
        (wordEval_lt_pow hq2 hl.2.2.2.2 w0).trans (pow_lt_pow_right₀ (by omega : 1 < q) hg)
      dsimp [d]
      rw [Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2]
  let f : ℝ → ℕ := fun r ↦ Nat.floor r - d * q ^ (n_h + 2)
  have hinj : Set.InjOn f (ΛF ∩ openIntervalBall x h) := by
    rintro _ ⟨⟨a, haF, rfl⟩, hab⟩ _ ⟨⟨b, hbF, rfl⟩, hbb⟩ heq
    have hda : a / q ^ (n_h + 2) = d := hsame_div a haF hab
    have hdb : b / q ^ (n_h + 2) = d := hsame_div b hbF hbb
    dsimp only [f] at heq
    rw [Nat.floor_natCast, Nat.floor_natCast] at heq
    have ha_ge : d * q ^ (n_h + 2) ≤ a := by
      rw [← hda, mul_comm]; exact Nat.mul_div_le a (q ^ (n_h + 2))
    have hb_ge : d * q ^ (n_h + 2) ≤ b := by
      rw [← hdb, mul_comm]; exact Nat.mul_div_le b (q ^ (n_h + 2))
    have ha_eq : a = (a - d * q ^ (n_h + 2)) + d * q ^ (n_h + 2) := (Nat.sub_add_cancel ha_ge).symm
    have hb_eq : b = (b - d * q ^ (n_h + 2)) + d * q ^ (n_h + 2) := (Nat.sub_add_cancel hb_ge).symm
    rw [ha_eq, hb_eq, heq]
  have himg_sub : f '' (ΛF ∩ openIntervalBall x h) ⊆
      ((F.filter (fun z : ℕ ↦ z < q ^ (n_h + 2)) : Finset ℕ) : Set ℕ) := by
    rintro _ ⟨_, ⟨⟨a, haF, rfl⟩, haball⟩, rfl⟩
    have hda : a / q ^ (n_h + 2) = d := hsame_div a haF haball
    have hdm := Nat.div_add_mod a (q ^ (n_h + 2))
    have hsub : a - d * q ^ (n_h + 2) = a % q ^ (n_h + 2) := by
      rw [← hda, mul_comm (a / q ^ (n_h + 2))]
      exact Nat.sub_eq_of_eq_add (by linarith [hdm])
    dsimp only [f]
    rw [Nat.floor_natCast, hsub]
    have hlt_q : a % q ^ (n_h + 2) < q ^ (n_h + 2) :=
      Nat.mod_lt a (pow_pos (by omega) _)
    have hmem_F : a % q ^ (n_h + 2) ∈ F := by
      rcases le_or_gt (n_h + 2) g with hg | hg
      · exact hclosed_mod.2 a haF (n_h + 2) hg
      · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g a).mp (hclosed_mod.1 haF)
        have hlt_g : wordEval q l w < q ^ (n_h + 2) :=
          (wordEval_lt_pow hq2 hl.2.2.2.2 w).trans (pow_lt_pow_right₀ (by omega : 1 < q) hg)
        rwa [Nat.mod_eq_of_lt hlt_g]
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hmem_F, hlt_q⟩)
  have hncard_le : (ΛF ∩ openIntervalBall x h).ncard ≤
      (F.filter (fun z : ℕ ↦ z < q ^ (n_h + 2))).card := by
    have hfin_inter : (ΛF ∩ openIntervalBall x h).Finite := hfin.subset Set.inter_subset_left
    have h_card_eq : (ΛF ∩ openIntervalBall x h).ncard =
        (f '' (ΛF ∩ openIntervalBall x h)).ncard := by
      have himg_coe : (f '' (ΛF ∩ openIntervalBall x h)) =
          ((hfin_inter.toFinset.image f : Finset ℕ) : Set ℕ) := by
        ext z
        simp only [Set.mem_image, Set.Finite.mem_toFinset, Finset.mem_coe, Finset.mem_image]
      conv_lhs => rw [← hfin_inter.coe_toFinset, Set.ncard_coe_finset]
      rw [himg_coe, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro u hu v hv heq
      exact hinj (hfin_inter.mem_toFinset.mp hu) (hfin_inter.mem_toFinset.mp hv) heq
    rw [h_card_eq]
    calc
      (f '' (ΛF ∩ openIntervalBall x h)).ncard
        ≤ ((F.filter (fun z : ℕ ↦ z < q ^ (n_h + 2)) : Finset ℕ) : Set ℕ).ncard :=
          Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)
      _ = (F.filter (fun z : ℕ ↦ z < q ^ (n_h + 2))).card := Set.ncard_coe_finset _
  exact_mod_cast hncard_le

/-- The `A` smallest elements of `fullDigitFinset q l d` (used for `Q_A` in Lemma 4.4). -/
def smallestDigitFinset (q m d A : ℕ) (l : Fin m → ℕ) : Finset ℕ :=
  let L := (fullDigitFinset q l d).sort (· ≤ ·)
  (fullDigitFinset q l d).filter (fun x ↦ x ∈ (L.take A))

theorem smallestDigitFinset_subset {q m d A : ℕ} {l : Fin m → ℕ} :
    smallestDigitFinset q m d A l ⊆ fullDigitFinset q l d :=
  Finset.filter_subset _ _

theorem card_smallestDigitFinset {q m d A : ℕ} {l : Fin m → ℕ}
    (hq2 : 2 ≤ q) (hmono : StrictMono l) (hl : ∀ i : Fin m, l i ≤ q - 2)
    (hA : A ≤ m ^ d) :
    (smallestDigitFinset q m d A l).card = A := by
  let L := (fullDigitFinset q l d).sort (· ≤ ·)
  have h_len : L.length = m ^ d := by
    rw [Finset.length_sort, card_fullDigitFinset q l d hq2 hmono hl]
  have h_nodup : L.Nodup := Finset.sort_nodup _ _
  have h_take_nodup : (L.take A).Nodup := h_nodup.take
  have h_eq : smallestDigitFinset q m d A l = (L.take A).toFinset := by
    ext x
    simp only [smallestDigitFinset, Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take h), h⟩⟩
  rw [h_eq, List.toFinset_card_of_nodup h_take_nodup, List.length_take, h_len, min_eq_left hA]

/-- `smallestDigitFinset q m d A l` is digit-truncation closed. -/
theorem smallestDigitFinset_truncClosed {q m d A : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) :
    IsDigitTruncClosed q l d (smallestDigitFinset q m d A l) := by
  classical
  let _ := hl.neZero_m
  have hl0 : l 0 = 0 := hl.l_zero
  have hq2 := hl.two_le_q
  rw [isDigitTruncClosed_iff_mod_pow hl]
  refine ⟨smallestDigitFinset_subset, fun x hx k hk ↦ ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hlt
  · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l k x).mp (smallestDigitFinset_subset hx)
    rwa [Nat.mod_eq_of_lt (wordEval_lt_pow hq2 hl.2.2.2.2 w)]
  · obtain ⟨w, hw_eq⟩ := (mem_fullDigitFinset_iff q l d x).mp (smallestDigitFinset_subset hx)
    let pfx := prefixWord hk w
    let w' : DigitWord m (k + (d - k)) := padZeroWord (d - k) pfx
    let e : Fin d ≃ Fin (k + (d - k)) := (Fin.castOrderIso (by omega)).toEquiv
    let w'' : DigitWord m d := fun i ↦ w' (e i)
    have h_ev_w'' : wordEval q l w'' = x % q ^ k := by
      rw [← hw_eq, wordEval_mod_pow hk hq2 hl.2.2.2.2 w]
      have h1 : wordEval q l w'' = wordEval q l w' := by
        rw [wordEval_def, wordEval_def, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (e.symm i).1 = i.1 := rfl
        simp [w'', hi]
      rw [h1, wordEval_padZeroWord q l hl0]
    let L := (fullDigitFinset q l d).sort (· ≤ ·)
    have h_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort (fullDigitFinset q l d) (· ≤ ·)
    have h_nodup : L.Nodup := Finset.sort_nodup (fullDigitFinset q l d) (· ≤ ·)
    have hmem_L : x % q ^ k ∈ L := by
      rw [Finset.mem_sort]
      exact (mem_fullDigitFinset_iff q l d _).mpr ⟨w'', h_ev_w''⟩
    obtain ⟨i, hi_len, hi_eq⟩ := List.mem_iff_getElem.mp hmem_L
    have hx_take : x ∈ L.take A := (Finset.mem_filter.mp hx).2
    obtain ⟨j, hj_len, hj_eq⟩ := List.mem_iff_getElem.mp hx_take
    have hi_le_j : i ≤ j := by
      by_contra! hgt
      have hj_lt_L : j < L.length := by
        have := List.length_take_le' (l := L) (i := A)
        omega
      have h_le_vals : L[j]'hj_lt_L ≤ L[i]'hi_len :=
        List.pairwise_iff_getElem.mp h_sorted j i hj_lt_L hi_len hgt
      have hj_get : L[j]'hj_lt_L = x := by
        simpa [L, List.getElem_take] using hj_eq
      have hne_vals : L[j]'hj_lt_L ≠ L[i]'hi_len := by
        intro heq
        have hij := h_nodup.getElem_inj_iff.mp heq
        omega
      have h_lt_vals : L[j]'hj_lt_L < L[i]'hi_len := lt_of_le_of_ne h_le_vals hne_vals
      rw [hj_get, hi_eq] at h_lt_vals
      exact (Nat.mod_le x (q ^ k)).not_gt h_lt_vals
    refine Finset.mem_filter.mpr ⟨(mem_fullDigitFinset_iff q l d _).mpr ⟨w'', h_ev_w''⟩, ?_⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, lt_of_le_of_lt hi_le_j hj_len, by simpa [L, List.getElem_take] using hi_eq⟩

/-! ### Asymptotic Helpers -/

lemma tendsto_rpow_atTop_of_one_lt_real {b : ℝ} (hb : 1 < b) :
    Filter.Tendsto (fun x : ℝ ↦ b ^ x) Filter.atTop Filter.atTop := by
  have h_exp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (Real.log b * x)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (Real.log_pos hb))
  exact h_exp.congr fun x ↦ by rw [← Real.rpow_def_of_pos (by linarith)]

lemma tendsto_logb_div_id {b : ℝ} :
    Filter.Tendsto (fun x : ℝ ↦ Real.logb b x / x) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    have := (isLittleO_log_rpow_atTop one_pos).tendsto_div_nhds_zero
    simpa [Real.rpow_one] using this
  have h_eq : (fun x : ℝ ↦ Real.logb b x / x) = fun x : ℝ ↦ (Real.log b)⁻¹ * (Real.log x / x) := by
    ext x; rw [Real.logb]; ring
  rw [h_eq]
  simpa using h1.const_mul (Real.log b)⁻¹

lemma tendsto_logb_succ_div_nat {b : ℝ} :
    Filter.Tendsto (fun γ : ℕ ↦ Real.logb b ((γ : ℝ) + 1) / γ) Filter.atTop (nhds 0) := by
  have h1 := (tendsto_logb_div_id (b := b)).comp
    (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have h_ev : ∀ᶠ γ : ℕ in Filter.atTop,
      Real.logb b ((γ : ℝ) + 1) / γ =
        (((γ : ℝ) + 1) / (γ : ℝ)) * (Real.logb b ((γ : ℝ) + 1) / ((γ : ℝ) + 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with γ hγ
    have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ
    field_simp [hγ_pos.ne']
  have h_ratio : Filter.Tendsto (fun γ : ℕ ↦ ((γ : ℝ) + 1) / (γ : ℝ)) Filter.atTop (nhds 1) := by
    have h_eq : ∀ᶠ γ : ℕ in Filter.atTop, ((γ : ℝ) + 1) / (γ : ℝ) = 1 + (γ : ℝ)⁻¹ := by
      filter_upwards [Filter.eventually_ge_atTop 1] with γ hγ
      have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ
      field_simp [hγ_pos.ne']
    refine Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_eq) ?_
    have h_add := (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa using h_add
  exact Filter.Tendsto.congr' (Filter.EventuallyEq.symm h_ev) (by simpa using h_ratio.mul h1)

lemma tendsto_poly_mul_rpow_neg {q : ℕ} (hq1 : (1 : ℝ) < q) (K α_rate : ℝ) (hα_pos : 0 < α_rate) :
    Filter.Tendsto (fun γ : ℕ ↦ ((γ : ℝ) + 1) * K * (q : ℝ) ^ (-α_rate * γ))
      Filter.atTop (nhds 0) := by
  have hq_pos : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hqs : 1 < (q : ℝ) ^ α_rate := Real.one_lt_rpow hq1 hα_pos
  have hk_pos : 0 < Real.log ((q : ℝ) ^ α_rate) := Real.log_pos hqs
  have hc := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hc' : Filter.Tendsto (fun y : ℝ ↦ y * Real.exp (-y)) Filter.atTop (nhds 0) := by
    simpa using hc
  have h_base : Filter.Tendsto (fun x : ℝ ↦ x / ((q : ℝ) ^ α_rate) ^ x) Filter.atTop (nhds 0) := by
    have h_comp := hc'.comp (Filter.tendsto_id.const_mul_atTop hk_pos)
    have h_eq : (fun x : ℝ ↦ x / ((q : ℝ) ^ α_rate) ^ x) =
        fun x : ℝ ↦ (Real.log ((q : ℝ) ^ α_rate))⁻¹ *
          ((Real.log ((q : ℝ) ^ α_rate) * x) *
            Real.exp (-(Real.log ((q : ℝ) ^ α_rate) * x))) := by
      ext x
      rw [div_eq_mul_inv, Real.rpow_def_of_pos (by positivity), ← Real.exp_neg]
      field_simp [hk_pos.ne']
    rw [h_eq]
    simpa using h_comp.const_mul (Real.log ((q : ℝ) ^ α_rate))⁻¹
  have h_one : Filter.Tendsto (fun x : ℝ ↦ 1 / ((q : ℝ) ^ α_rate) ^ x) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop_of_one_lt_real hqs)
  have h_sum := (h_base.add h_one).comp tendsto_natCast_atTop_atTop
  have h_eq : (fun γ : ℕ ↦ ((γ : ℝ) + 1) * K * (q : ℝ) ^ (-α_rate * γ)) =
      fun γ : ℕ ↦ K * ((γ : ℝ) / ((q : ℝ) ^ α_rate) ^ (γ : ℝ) +
        1 / ((q : ℝ) ^ α_rate) ^ (γ : ℝ)) := by
    ext γ
    rw [← add_div, div_eq_mul_inv, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hq_pos.le]
    ring_nf
  rw [h_eq]
  simpa using h_sum.const_mul K

/-- Block-sum `A + q^α B` of digit-truncation closed subsets is digit-truncation closed. -/
theorem isDigitTruncClosed_blockSum {q m α β : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) (hαβ : α ≤ β) {A B : Finset ℕ}
    (hA : IsDigitTruncClosed q l α A) (hB : IsDigitTruncClosed q l (β - α) B)
    (h0B : 0 ∈ B) :
    IsDigitTruncClosed q l β ((A ×ˢ B).image (fun p ↦ p.1 + q ^ α * p.2)) := by
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hA_mod := ((isDigitTruncClosed_iff_mod_pow hl A).mp hA).2
  have hB_mod := ((isDigitTruncClosed_iff_mod_pow hl B).mp hB).2
  have h_sub : (A ×ˢ B).image (fun p ↦ p.1 + q ^ α * p.2) ⊆ fullDigitFinset q l β := by
    intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, rfl⟩ := (mem_fullDigitFinset_iff q l α a).mp (hA.1 (Finset.mem_product.mp hab).1)
    obtain ⟨v, rfl⟩ := (mem_fullDigitFinset_iff q l (β - α) b).mp
      (hB.1 (Finset.mem_product.mp hab).2)
    have h_len : α + (β - α) = β := by omega
    let w_cat := appendWord u v
    let e_β : Fin β ≃ Fin (α + (β - α)) := (Fin.castOrderIso h_len.symm).toEquiv
    refine (mem_fullDigitFinset_iff q l β _).mpr ⟨fun i ↦ w_cat (e_β i), ?_⟩
    have hw_cat : wordEval q l (fun i ↦ w_cat (e_β i)) = wordEval q l w_cat := by
      rw [wordEval_def, wordEval_def, ← Equiv.sum_comp e_β.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (e_β.symm i).1 = i.1 := rfl
      simp [hi]
    rw [hw_cat, wordEval_appendWord]
  rw [isDigitTruncClosed_iff_mod_pow hl]
  refine ⟨h_sub, fun x hx k hk ↦ ?_⟩
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
  have haA : a ∈ A := (Finset.mem_product.mp hab).1
  have hbB : b ∈ B := (Finset.mem_product.mp hab).2
  obtain ⟨u, rfl⟩ := (mem_fullDigitFinset_iff q l α a).mp (hA.1 haA)
  obtain ⟨v, rfl⟩ := (mem_fullDigitFinset_iff q l (β - α) b).mp (hB.1 hbB)
  rcases le_or_gt k α with hkα | hkα
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hkα
    have hpow : q ^ α = q ^ k * q ^ t := by rw [ht, pow_add]
    have hmod : (wordEval q l u + q ^ α * wordEval q l v) % q ^ k = wordEval q l u % q ^ k := by
      rw [hpow, mul_assoc, Nat.add_mul_mod_self_left]
    rw [hmod]
    exact Finset.mem_image.mpr ⟨(wordEval q l u % q ^ k, 0),
      Finset.mem_product.mpr ⟨hA_mod _ haA k hkα, h0B⟩, by simp⟩
  · have hdiv_pow : q ^ k = q ^ α * q ^ (k - α) := by
      rw [← pow_add, Nat.add_sub_cancel' hkα.le]
    have hqk_pos : 0 < q ^ (k - α) := pow_pos (by omega) _
    have h_u_lt : wordEval q l u < q ^ α := wordEval_lt_pow hq2 hl.2.2.2.2 u
    have h_rhs_lt : wordEval q l u + q ^ α * (wordEval q l v % q ^ (k - α)) <
        q ^ α * q ^ (k - α) := by
      have hmod_lt : wordEval q l v % q ^ (k - α) ≤ q ^ (k - α) - 1 :=
        Nat.le_pred_of_lt (Nat.mod_lt _ hqk_pos)
      calc
        wordEval q l u + q ^ α * (wordEval q l v % q ^ (k - α))
          < q ^ α + q ^ α * (q ^ (k - α) - 1) :=
            add_lt_add_of_lt_of_le h_u_lt (Nat.mul_le_mul_left _ hmod_lt)
        _ = q ^ α * q ^ (k - α) := by
            calc
              q ^ α + q ^ α * (q ^ (k - α) - 1)
                = q ^ α * 1 + q ^ α * (q ^ (k - α) - 1) := by rw [mul_one]
              _ = q ^ α * (1 + (q ^ (k - α) - 1)) := by rw [Nat.mul_add]
              _ = q ^ α * q ^ (k - α) := by rw [Nat.add_sub_of_le hqk_pos]
    have h_eq : wordEval q l u + q ^ α * wordEval q l v =
        (wordEval q l u + q ^ α * (wordEval q l v % q ^ (k - α))) +
          (q ^ α * q ^ (k - α)) * (wordEval q l v / q ^ (k - α)) := by
      have hdm := Nat.div_add_mod (wordEval q l v) (q ^ (k - α))
      calc
        wordEval q l u + q ^ α * wordEval q l v
          = wordEval q l u + q ^ α * (q ^ (k - α) * (wordEval q l v / q ^ (k - α)) +
              wordEval q l v % q ^ (k - α)) := by rw [hdm]
        _ = (wordEval q l u + q ^ α * (wordEval q l v % q ^ (k - α))) +
              (q ^ α * q ^ (k - α)) * (wordEval q l v / q ^ (k - α)) := by ring
    have h_mod_eq : (wordEval q l u + q ^ α * wordEval q l v) % q ^ k =
        wordEval q l u + q ^ α * (wordEval q l v % q ^ (k - α)) := by
      rw [hdiv_pow, h_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h_rhs_lt]
    have hb_trunc : wordEval q l v % q ^ (k - α) ∈ B := hB_mod _ hbB (k - α) (by omega)
    rw [h_mod_eq]
    exact Finset.mem_image.mpr ⟨(wordEval q l u, wordEval q l v % q ^ (k - α)),
      Finset.mem_product.mpr ⟨haA, hb_trunc⟩, rfl⟩

/-- Two-sided polynomial bounds on the finite-stage full-block supremum quotient `z`. -/
theorem z_fn_bdd_and_bounds {q m : ℕ} {l : Fin m → ℕ} (hl : IsNormalizedDigitMap q m l)
    {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m) {g : ℕ} (hg1 : 1 ≤ g)
    (C : ℝ) (hC_pos : 0 < C)
    (hC : ∀ h : ℝ, 1 ≤ h →
      maxBallCount (fullDigitSet q l) h ≤ ENNReal.ofReal (C * h ^ similarityDim q m)) :
    let H : ℝ := (q : ℝ) ^ g
    let z_fn : ℕ → ℝ := fun γ ↦
      sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc H ((q : ℝ) ^ γ))
    (∀ γ : ℕ, g ≤ γ → BddAbove ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc H ((q : ℝ) ^ γ))) ∧
    (∀ γ : ℕ, g ≤ γ →
      (q : ℝ) ^ ((similarityDim q m - s) * γ) ≤ z_fn γ ∧
        z_fn γ ≤ C * (q : ℝ) ^ ((similarityDim q m - s) * γ)) := by
  classical
  let _ := hl.neZero_m
  have hm2 := hl.1
  have hmq := hl.2.1
  have hq2 := hl.two_le_q
  let r0 : ℝ := similarityDim q m
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hm_eq : (m : ℝ) = (q : ℝ) ^ r0 := (rpow_similarityDim hm2 hmq).symm
  let H : ℝ := (q : ℝ) ^ g
  have hH_ge1 : (1 : ℝ) ≤ H := one_le_pow₀ (by linarith)
  let z_fn : ℕ → ℝ := fun γ ↦
    sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc H ((q : ℝ) ^ γ))
  have hz_bdd : ∀ γ : ℕ, g ≤ γ → BddAbove ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc H ((q : ℝ) ^ γ)) := by
    intro γ _hγ
    refine ⟨(m ^ γ : ℕ) / H ^ s, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    have hfin : (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)).Finite :=
      Set.Finite.image _ (Finset.finite_toSet _)
    have hM_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
        (m ^ γ : ℕ) := by
      have h1 : maxBallCount (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
          ((m ^ γ : ℕ) : ℝ≥0∞) := by
        refine (maxBallCount_le_coe_ncard hfin h).trans ?_
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
          card_fullDigitFinset q l γ hq2 hl.2.2.1 hl.2.2.2.2]
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
      simpa [maxBallCountReal_def] using this
    have hH_pos : 0 < H := pow_pos hq_pos g
    have hr_le : H ^ s ≤ h ^ s := Real.rpow_le_rpow hH_pos.le hh.1 hs0.le
    have hh_pos : 0 < h := lt_of_lt_of_le hH_pos hh.1
    have hs_pos : 0 < h ^ s := Real.rpow_pos_of_pos hh_pos s
    have Hs_pos : 0 < H ^ s := Real.rpow_pos_of_pos hH_pos s
    calc
      maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s
        ≤ ((m ^ γ : ℕ) : ℝ) / h ^ s := div_le_div_of_nonneg_right hM_le hs_pos.le
      _ ≤ ((m ^ γ : ℕ) : ℝ) / H ^ s :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) Hs_pos hr_le
  refine ⟨hz_bdd, fun γ hγ ↦ ?_⟩
  have hH_le_qγ : H ≤ (q : ℝ) ^ γ := pow_le_pow_right₀ hq1.le hγ
  constructor
  · have hqγ_mem : (q : ℝ) ^ γ ∈ Set.Icc H ((q : ℝ) ^ γ) := ⟨hH_le_qγ, le_rfl⟩
    have h_le_sSup : maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ))
        ((q : ℝ) ^ γ) / ((q : ℝ) ^ γ) ^ s ≤ z_fn γ :=
      le_csSup (hz_bdd γ hγ) ⟨(q : ℝ) ^ γ, hqγ_mem, rfl⟩
    have h_card_in : ((m ^ γ : ℕ) : ℝ) ≤ maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) ((q : ℝ) ^ γ) := by
      have h_sub : ((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ) ⊆
          ((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ) ∩ openIntervalBall 0 ((q : ℝ) ^ γ) := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l γ y).mp hy
        rw [mem_openIntervalBall_iff]
        have h1 : (wordEval q l w : ℝ) < (q : ℝ) ^ γ := by
          exact_mod_cast wordEval_lt_pow hq2 hl.2.2.2.2 w
        have h0 : (0 : ℝ) ≤ (wordEval q l w : ℝ) := Nat.cast_nonneg _
        have hqγ_pos : (0 : ℝ) < (q : ℝ) ^ γ := by positivity
        exact ⟨by linarith, by linarith⟩
      have hfin : (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)).Finite :=
        Set.Finite.image _ (Finset.finite_toSet _)
      have hnc : (m ^ γ : ℕ) ≤ (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ) ∩
          openIntervalBall 0 ((q : ℝ) ^ γ)).ncard := by
        have := Set.ncard_le_ncard h_sub (hfin.subset Set.inter_subset_left)
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
          card_fullDigitFinset q l γ hq2 hl.2.2.1 hl.2.2.2.2] at this
        exact this
      exact (Nat.cast_le.mpr hnc).trans (ncard_inter_openIntervalBall_le_maxBallCountReal hfin 0 _)
    have h_id : ((m ^ γ : ℕ) : ℝ) / ((q : ℝ) ^ γ) ^ s = (q : ℝ) ^ ((r0 - s) * γ) := by
      have hm_pow : ((m ^ γ : ℕ) : ℝ) = (q : ℝ) ^ (r0 * γ) := by
        push_cast
        rw [hm_eq, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      have hq_pow : ((q : ℝ) ^ γ) ^ s = (q : ℝ) ^ (s * γ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm (γ : ℝ) s]
      rw [hm_pow, hq_pow, ← Real.rpow_sub hq_pos]
      congr 1
      ring
    have h1 := div_le_div_of_nonneg_right h_card_in (by positivity : (0 : ℝ) ≤ ((q : ℝ) ^ γ) ^ s)
    rw [h_id] at h1
    exact h1.trans h_le_sSup
  · refine csSup_le (Set.Nonempty.image _ ⟨H, le_rfl, hH_le_qγ⟩) ?_
    rintro _ ⟨h, hh, rfl⟩
    have hh1 : 1 ≤ h := hH_ge1.trans hh.1
    have h_sub : ((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ) ⊆ fullDigitSet q l := by
      rintro _ ⟨y, hy, rfl⟩
      exact Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr ⟨hg1.trans hγ, ⟨y, hy, rfl⟩⟩⟩
    have hM_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
        C * h ^ r0 := by
      have h1 : maxBallCount (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
          ENNReal.ofReal (C * h ^ r0) := (maxBallCount_mono h_sub h).trans (hC h hh1)
      have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rw [ENNReal.toReal_ofReal (by positivity)] at h2
      simpa [maxBallCountReal_def] using h2
    have hh_pos : 0 < h := zero_lt_one.trans_le hh1
    calc
      maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s
        ≤ (C * h ^ r0) / h ^ s := div_le_div_of_nonneg_right hM_le (by positivity)
      _ = C * h ^ (r0 - s) := by rw [mul_div_assoc, ← Real.rpow_sub hh_pos]
      _ ≤ C * ((q : ℝ) ^ γ) ^ (r0 - s) := by
          have := Real.rpow_le_rpow hh_pos.le hh.2 (sub_nonneg.mpr hs_lt.le)
          exact mul_le_mul_of_nonneg_left this hC_pos.le
      _ = C * (q : ℝ) ^ ((r0 - s) * γ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, mul_comm (γ : ℝ) (r0 - s)]

/-- Supremum of `M_{Γ_γ}(h) / h^s` over `[q^g, ∞)` equals the supremum over `[q^g, q^γ]`. -/
theorem sSup_Ici_eq_sSup_Icc_fullDigitFinset {q m g γ : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s) (hγ : g ≤ γ)
    (hbdd_Icc : BddAbove ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ))) :
    sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Ici ((q : ℝ) ^ g)) =
    sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) := by
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  let f : ℝ → ℝ := fun h ↦
    maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s
  have hH_le : (q : ℝ) ^ g ≤ (q : ℝ) ^ γ := pow_le_pow_right₀ hq1.le hγ
  have hqγ_mem : (q : ℝ) ^ γ ∈ Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ) := ⟨hH_le, le_rfl⟩
  have h_le_f_qγ : ∀ h : ℝ, (q : ℝ) ^ γ ≤ h → f h ≤ f ((q : ℝ) ^ γ) := by
    intro h hh
    have hfin : (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)).Finite :=
      Set.Finite.image _ (Finset.finite_toSet _)
    have hM_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
        (m ^ γ : ℕ) := by
      have h1 : maxBallCount (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
          ((m ^ γ : ℕ) : ℝ≥0∞) := by
        refine (maxBallCount_le_coe_ncard hfin h).trans ?_
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
          card_fullDigitFinset q l γ hq2 hl.2.2.1 hl.2.2.2.2]
      simpa [maxBallCountReal_def] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h1
    have hM_eq : ((m ^ γ : ℕ) : ℝ) ≤
        maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) ((q : ℝ) ^ γ) := by
      have h_sub : ((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ) ⊆
          ((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ) ∩ openIntervalBall 0 ((q : ℝ) ^ γ) := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨⟨y, hy, rfl⟩, ?_⟩
        obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l γ y).mp hy
        rw [mem_openIntervalBall_iff]
        have h1 : (wordEval q l w : ℝ) < (q : ℝ) ^ γ :=
          by exact_mod_cast wordEval_lt_pow hq2 hl.2.2.2.2 w
        have h0 : (0 : ℝ) ≤ (wordEval q l w : ℝ) := Nat.cast_nonneg _
        have hqγ_pos : (0 : ℝ) < (q : ℝ) ^ γ := pow_pos hq_pos γ
        exact ⟨by linarith, by linarith⟩
      have hnc := Set.ncard_le_ncard h_sub (hfin.subset Set.inter_subset_left)
      rw [Set.ncard_image_of_injective _ Nat.cast_injective, Set.ncard_coe_finset,
        card_fullDigitFinset q l γ hq2 hl.2.2.1 hl.2.2.2.2] at hnc
      exact (Nat.cast_le.mpr hnc).trans (ncard_inter_openIntervalBall_le_maxBallCountReal hfin 0 _)
    have hqγ_pos : 0 < (q : ℝ) ^ γ := pow_pos hq_pos γ
    have hh_pos : 0 < h := lt_of_lt_of_le hqγ_pos hh
    have h_pow : ((q : ℝ) ^ γ) ^ s ≤ h ^ s := Real.rpow_le_rpow hqγ_pos.le hh hs0.le
    calc
      f h ≤ ((m ^ γ : ℕ) : ℝ) / h ^ s :=
        div_le_div_of_nonneg_right hM_le (Real.rpow_pos_of_pos hh_pos s).le
      _ ≤ ((m ^ γ : ℕ) : ℝ) / ((q : ℝ) ^ γ) ^ s :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hqγ_pos s) h_pow
      _ ≤ f ((q : ℝ) ^ γ) :=
        div_le_div_of_nonneg_right hM_eq (Real.rpow_pos_of_pos hqγ_pos s).le
  obtain ⟨B, hB⟩ := hbdd_Icc
  have hbdd_Ici : BddAbove (f '' Set.Ici ((q : ℝ) ^ g)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨h, hh, rfl⟩
    rcases le_or_gt h ((q : ℝ) ^ γ) with hle | hgt
    · exact hB ⟨h, ⟨hh, hle⟩, rfl⟩
    · exact (h_le_f_qγ h hgt.le).trans (hB ⟨(q : ℝ) ^ γ, hqγ_mem, rfl⟩)
  refine le_antisymm ?_
    (csSup_le_csSup hbdd_Ici ((Set.nonempty_Icc.mpr hH_le).image f)
      (Set.image_mono Set.Icc_subset_Ici_self))
  refine csSup_le ((Set.nonempty_Ici).image f) ?_
  rintro _ ⟨h, hh, rfl⟩
  rcases le_or_gt h ((q : ℝ) ^ γ) with hle | hgt
  · exact le_csSup ⟨B, hB⟩ ⟨h, ⟨hh, hle⟩, rfl⟩
  · exact (h_le_f_qγ h hgt.le).trans (le_csSup ⟨B, hB⟩ ⟨(q : ℝ) ^ γ, hqγ_mem, rfl⟩)

end Papers.arxiv_2610_26146
