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
public import Papers.arxiv_2610_26146.DigitTruncClosure
public import Papers.arxiv_2610_26146.WordCounting

import Mathlib.Data.Finset.Card
import Mathlib.Order.Bounds.Basic

/-!
# Finite-Stage Density Calibration

Finite-stage calibration theorems (`eventually_finite_stage_calibration` and
`exists_finite_stage_calibration`) constructing a single-scale digit-truncation closed block-sum
family `(γ, α, β, A, S, F)` achieving prescribed target `s`-density `tau` within `e` over
`[q^g, q^γ]` for `0 < s < r_0`.

## Main declarations

- `eventually_finite_stage_calibration`: finite-stage calibration for all sufficiently large `γ`
  (Lemma 4.4).
- `exists_finite_stage_calibration`: existential specialization of finite-stage calibration.

## Source correspondence

- `Beurling-density-260921.tex` (`arXiv:2610.26146`), Section 4.2,
  Lemma 4.4 (`\label{thm4.4}`, lines 1226–1464).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_26146

open scoped ENNReal Filter NNReal

private lemma finite_stage_single_block_bound {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {α γ : ℕ} (hk : α ≤ γ)
    {F T : Finset ℕ} (hF_closed : IsDigitTruncClosed q l γ F)
    (h_mod : ∀ x ∈ F, x % q ^ α ∈ T)
    {h : ℝ} (_hh_pos : 0 < h) (hh_lt : h < (q : ℝ) ^ α / (4 * (q : ℝ))) :
    maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h ≤ (T.card : ℝ) := by
  classical
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  let ΛF : Set ℝ := ((↑) : ℕ → ℝ) '' (F : Set ℕ)
  have hfinF : ΛF.Finite := Set.Finite.image _ (Finset.finite_toSet _)
  refine maxBallCountReal_le_of_forall_ncard_le hfinF fun x ↦ ?_
  rcases Set.eq_empty_or_nonempty (ΛF ∩ openIntervalBall x h) with hempty | hne
  · simp [hempty]
  obtain ⟨y0r, hy0⟩ := hne
  obtain ⟨y0, hy0F, rfl⟩ := hy0.1
  have h_same_div : ∀ y ∈ F, (y : ℝ) ∈ openIntervalBall x h → y / q ^ α = y0 / q ^ α := by
    intro y hyF hyball
    by_contra hne_div
    obtain ⟨w, hw_eq⟩ := (mem_fullDigitFinset_iff q l γ y).mp (hF_closed.1 hyF)
    obtain ⟨w0, hw0_eq⟩ := (mem_fullDigitFinset_iff q l γ y0).mp (hF_closed.1 hy0F)
    have h_dist : (q : ℝ) ^ α / ((q : ℝ) - 1) ≤ |(y : ℝ) - (y0 : ℝ)| := by
      have hne_s : suffixWord hk w ≠ suffixWord hk w0 := by
        intro hs
        apply hne_div
        rw [← hw_eq, ← hw0_eq, wordEval_div_pow hk hq2 hl.2.2.2.2 w,
          wordEval_div_pow hk hq2 hl.2.2.2.2 w0, hs]
      let Sdiff : Finset (Fin γ) := Finset.univ.filter (fun i ↦ w i ≠ w0 i)
      have hex_diff : ∃ i : Fin γ, w i ≠ w0 i ∧ α ≤ i.1 := by
        by_contra hall
        push Not at hall
        apply hne_s
        ext i
        by_contra hne_i
        have hlt := hall ⟨α + i.1, by omega⟩
        have hne_at : w ⟨α + i.1, by omega⟩ ≠ w0 ⟨α + i.1, by omega⟩ :=
          fun h_eq ↦ hne_i (congrArg Fin.val h_eq)
        have hi_lt : α ≤ (⟨α + i.1, by omega⟩ : Fin γ).1 := by simp
        exact absurd hi_lt (hlt hne_at).not_ge
      have hSne : Sdiff.Nonempty := by
        obtain ⟨i, hi_ne, _⟩ := hex_diff
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩⟩
      obtain ⟨j, hjS, hjmax⟩ := Sdiff.exists_max_image id hSne
      have hj_ge : α ≤ j.1 := by
        obtain ⟨i, hi_ne, hi_ge⟩ := hex_diff
        exact hi_ge.trans (hjmax i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_ne⟩))
      have hjne : w j ≠ w0 j := (Finset.mem_filter.mp hjS).2
      have hagree : ∀ i : Fin γ, j < i → w i = w0 i := by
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
            linarith
          rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
          exact hb
        · have hb := wordEval_sub_ge_of_lt_aux hq2 hl.2.2.1 hl.2.2.2.2 hgt hagree
          have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
          have hp1 : (1 : ℝ) ≤ (q : ℝ) ^ j.1 := one_le_pow₀ (by linarith)
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < q - 1)
          have hdiff_nonneg : 0 ≤ (wordEval q l w : ℝ) - (wordEval q l w0 : ℝ) := by
            by_contra! hneg
            have hmul := mul_nonpos_of_nonneg_of_nonpos hq1_pos.le hneg.le
            linarith
          rw [abs_of_nonneg hdiff_nonneg]
          exact hb
      have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have hq2r : (2 : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hq2
      have h_pow_le : (q : ℝ) ^ α ≤ (q : ℝ) ^ j.1 := pow_le_pow_right₀ (by linarith) hj_ge
      rw [hw_eq, hw0_eq, hq_cast] at hsep
      rw [div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1), mul_comm]
      linarith
    have h_2R : 2 * ((q : ℝ) ^ α / (4 * (q : ℝ))) < (q : ℝ) ^ α / ((q : ℝ) - 1) := by
      have h_eq : 2 * ((q : ℝ) ^ α / (4 * (q : ℝ))) = (q : ℝ) ^ α / (2 * (q : ℝ)) := by ring
      rw [h_eq, div_lt_div_iff₀ (by positivity) (by linarith [hq1])]
      have : (q : ℝ) - 1 < 2 * (q : ℝ) := by linarith
      have hqα_pos : (0 : ℝ) < (q : ℝ) ^ α := by positivity
      exact mul_lt_mul_of_pos_left this hqα_pos
    have h_dist_lt : |(y : ℝ) - (y0 : ℝ)| < 2 * h := by
      have h1 := mem_openIntervalBall_iff.mp hyball
      have h2 := mem_openIntervalBall_iff.mp hy0.2
      rw [abs_lt]
      constructor <;> linarith
    linarith
  let φ : ℝ → ℕ := fun r ↦ Nat.floor r % q ^ α
  have hinj : Set.InjOn φ (ΛF ∩ openIntervalBall x h) := by
    rintro _ ⟨⟨a, haF, rfl⟩, hab⟩ _ ⟨⟨b', hbF, rfl⟩, hbb⟩ heq
    have hda := h_same_div a haF hab
    have hdb := h_same_div b' hbF hbb
    simp only [φ, Nat.floor_natCast] at heq
    have ha_eq := Nat.div_add_mod a (q ^ α)
    have hb_eq' := Nat.div_add_mod b' (q ^ α)
    rw [hda, heq] at ha_eq
    rw [hdb] at hb_eq'
    exact_mod_cast ha_eq.symm.trans hb_eq'
  have himg_sub : φ '' (ΛF ∩ openIntervalBall x h) ⊆ (T : Set ℕ) := by
    rintro _ ⟨_, ⟨⟨a, haF, rfl⟩, _⟩, rfl⟩
    simp only [φ, Nat.floor_natCast]
    exact Finset.mem_coe.mpr (h_mod a haF)
  have hnc : (ΛF ∩ openIntervalBall x h).ncard ≤ T.card := by
    have hfin_inter : (ΛF ∩ openIntervalBall x h).Finite := hfinF.subset Set.inter_subset_left
    have h_card_eq : (ΛF ∩ openIntervalBall x h).ncard =
        (φ '' (ΛF ∩ openIntervalBall x h)).ncard := by
      have himg_coe : (φ '' (ΛF ∩ openIntervalBall x h)) =
          ((hfin_inter.toFinset.image φ : Finset ℕ) : Set ℕ) := by
        ext z
        simp only [Set.mem_image, Set.Finite.mem_toFinset, Finset.mem_coe, Finset.mem_image]
      conv_lhs => rw [← hfin_inter.coe_toFinset, Set.ncard_coe_finset]
      rw [himg_coe, Set.ncard_coe_finset, Finset.card_image_of_injOn]
      intro u hu v hv heq
      exact hinj (hfin_inter.mem_toFinset.mp hu) (hfin_inter.mem_toFinset.mp hv) heq
    rw [h_card_eq]
    exact (Set.ncard_le_ncard himg_sub (Finset.finite_toSet _)).trans_eq
      (Set.ncard_coe_finset _)
  exact_mod_cast hnc

private lemma finite_stage_upper_bound {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s)
    {g α β γ : ℕ} (hα_lt_β : α < β) (hβ_lt_γ : β < γ)
    {F_minus S F : Finset ℕ} (hF_closed : IsDigitTruncClosed q l γ F)
    (hS_sub : S ⊆ fullDigitFinset q l β)
    (hF_def : F = (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2))
    (hF_mod_α : ∀ x ∈ F, x % q ^ α ∈ F_minus)
    {tau e z : ℝ} (htau : 0 < tau) (he : 0 < e)
    (h_bdd_γ : BddAbove ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)))
    (hz_def : z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)))
    (hθ_z : ((S.card : ℝ) / (m : ℝ) ^ β) * z ≤ tau)
    (h_2P_Rs : 2 * (S.card : ℝ) / ((q : ℝ) ^ α / (4 * (q : ℝ))) ^ s < e / 4) :
    ∀ h ∈ Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ),
      maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
        max ((F_minus.card : ℝ) / ((q : ℝ) ^ g) ^ s) tau + e := by
  classical
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  let H : ℝ := (q : ℝ) ^ g
  let R : ℝ := (q : ℝ) ^ α / (4 * (q : ℝ))
  let R' : ℝ := (q : ℝ) ^ β / (4 * (q : ℝ))
  have hR_pos : 0 < R := by positivity
  have hR_lt_R' : R < R' := by
    dsimp [R, R']
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ hq1 hα_lt_β) (by positivity)
  have hcmp := card_blockSum_inter_interval_sub_le hl hβ_lt_γ hS_sub
  rw [← hF_def] at hcmp
  let θ : ℝ := (S.card : ℝ) / (m : ℝ) ^ β
  intro h hh
  have hh_pos : 0 < h := lt_of_lt_of_le (by positivity) hh.1
  rcases lt_or_ge h R with hh_R | hh_ge_R
  · have h_single := finite_stage_single_block_bound hl (hα_lt_β.le.trans hβ_lt_γ.le)
      hF_closed hF_mod_α hh_pos hh_R
    have h_pow_le : H ^ s ≤ h ^ s := Real.rpow_le_rpow (by positivity) hh.1 hs0.le
    have h_div : maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
        (F_minus.card : ℝ) / H ^ s := by
      calc
        maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s
          ≤ (F_minus.card : ℝ) / h ^ s := div_le_div_of_nonneg_right h_single (by positivity)
        _ ≤ (F_minus.card : ℝ) / H ^ s :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) h_pow_le
    exact h_div.trans ((le_max_left _ _).trans (le_add_of_nonneg_right he.le))
  · rcases lt_or_ge h R' with hh_R' | hh_ge_R'
    · have hF_mod_β : ∀ x ∈ F, x % q ^ β ∈ S := by
        intro x hx
        rw [hF_def] at hx
        obtain ⟨⟨a0', _⟩, hab0, rfl⟩ := Finset.mem_image.mp hx
        have ha0'S : a0' ∈ S := (Finset.mem_product.mp hab0).1
        obtain ⟨w, hw⟩ := (mem_fullDigitFinset_iff q l β a0').mp (hS_sub ha0'S)
        have hlt : a0' < q ^ β := by rw [← hw]; exact wordEval_lt_pow hq2 hl.2.2.2.2 w
        rwa [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      have h_single_S := finite_stage_single_block_bound hl hβ_lt_γ.le
        hF_closed hF_mod_β hh_pos hh_R'
      have h_pow_R : R ^ s ≤ h ^ s := Real.rpow_le_rpow hR_pos.le hh_ge_R hs0.le
      have h_div : maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
          (S.card : ℝ) / R ^ s := by
        calc
          maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s
            ≤ (S.card : ℝ) / h ^ s := div_le_div_of_nonneg_right h_single_S (by positivity)
          _ ≤ (S.card : ℝ) / R ^ s :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) h_pow_R
      have h_le_e8 : (S.card : ℝ) / R ^ s < e / 4 := by
        have h_eq : (S.card : ℝ) / R ^ s ≤ 2 * (S.card : ℝ) / R ^ s := by
          have h_nonneg : 0 ≤ (S.card : ℝ) / R ^ s := by positivity
          calc
            (S.card : ℝ) / R ^ s = 1 * ((S.card : ℝ) / R ^ s) := (one_mul _).symm
            _ ≤ 2 * ((S.card : ℝ) / R ^ s) := mul_le_mul_of_nonneg_right one_le_two h_nonneg
            _ = 2 * (S.card : ℝ) / R ^ s := by ring
        exact h_eq.trans_lt h_2P_Rs
      have h_fin_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s < e / 4 :=
        h_div.trans_lt h_le_e8
      linarith [le_max_right ((F_minus.card : ℝ) / H ^ s) tau, htau]
    · have h_abs := hcmp.2.2.2 h hh_pos
      have h_MΓ_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s ≤
          z := by
        rw [hz_def]
        exact le_csSup h_bdd_γ ⟨h, hh, rfl⟩
      have h_pow_le : R ^ s ≤ h ^ s :=
        Real.rpow_le_rpow hR_pos.le (hR_lt_R'.le.trans hh_ge_R') hs0.le
      have h_err : 2 * (S.card : ℝ) / h ^ s ≤ 2 * (S.card : ℝ) / R ^ s :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h_pow_le
      have h_M_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h ≤
          θ * maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h +
            2 * (S.card : ℝ) := by
        linarith [(abs_sub_le_iff.mp h_abs).1]
      have h_div_le : maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
          θ * (maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) +
            2 * (S.card : ℝ) / h ^ s := by
        rw [← mul_div_assoc, ← add_div]
        exact div_le_div_of_nonneg_right h_M_le (by positivity)
      have h_θ_nonneg : 0 ≤ θ := by positivity
      calc
        maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s
          ≤ θ * (maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h /
              h ^ s) + 2 * (S.card : ℝ) / h ^ s := h_div_le
        _ ≤ θ * z + 2 * (S.card : ℝ) / R ^ s :=
            add_le_add (mul_le_mul_of_nonneg_left h_MΓ_le h_θ_nonneg) h_err
        _ ≤ tau + e / 4 := by linarith [hθ_z, h_2P_Rs]
        _ ≤ max ((F_minus.card : ℝ) / H ^ s) tau + e := by
            linarith [le_max_right ((F_minus.card : ℝ) / H ^ s) tau]

private lemma finite_stage_sup_tail_eq {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs_lt : s < similarityDim q m)
    {g γ : ℕ} (hγ_g : g ≤ γ) (hg1 : 1 ≤ g) (C : ℝ) (hC_pos : 0 < C)
    (hC : ∀ h : ℝ, 1 ≤ h →
      maxBallCount (fullDigitSet q l) h ≤ ENNReal.ofReal (C * h ^ similarityDim q m))
    (h_bdd : BddAbove ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)))
    {z R : ℝ}
    (hz_def : z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)))
    (hH_lt_R : (q : ℝ) ^ g < R) (hR_lt_qγ : R < (q : ℝ) ^ γ)
    (h_CR_lt_z : C * R ^ (similarityDim q m - s) < z) :
    z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc R ((q : ℝ) ^ γ)) := by
  let _ := hl.neZero_m
  have hq2 := hl.two_le_q
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hH_ge1 : (1 : ℝ) ≤ (q : ℝ) ^ g := one_le_pow₀ hq1.le
  let f : ℝ → ℝ := fun h ↦
    maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s
  have h_sub : f '' Set.Icc R ((q : ℝ) ^ γ) ⊆ f '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ) :=
    Set.image_mono (Set.Icc_subset_Icc_left hH_lt_R.le)
  have h_le : sSup (f '' Set.Icc R ((q : ℝ) ^ γ)) ≤ z := by
    rw [hz_def]
    exact csSup_le_csSup h_bdd (Set.Nonempty.image _ ⟨R, le_rfl, hR_lt_qγ.le⟩) h_sub
  refine le_antisymm ?_ h_le
  by_contra! h_lt
  let B : ℝ := max (C * R ^ (similarityDim q m - s)) (sSup (f '' Set.Icc R ((q : ℝ) ^ γ)))
  have hB_lt_z : B < z := max_lt h_CR_lt_z h_lt
  have hz_le_B : z ≤ B := by
    rw [hz_def]
    refine csSup_le (Set.Nonempty.image _ ⟨R, hH_lt_R.le, hR_lt_qγ.le⟩) ?_
    rintro _ ⟨h, hh, rfl⟩
    rcases le_or_gt R h with hRh | hhR
    · exact (le_csSup (h_bdd.mono h_sub) ⟨h, ⟨hRh, hh.2⟩, rfl⟩).trans (le_max_right _ _)
    · have hh1 : 1 ≤ h := hH_ge1.trans hh.1
      have hh0 : 0 < h := zero_lt_one.trans_le hh1
      have hsub_full : (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) ⊆ fullDigitSet q l := by
        rintro _ ⟨y, hy, rfl⟩
        exact Set.mem_iUnion.mpr ⟨γ, Set.mem_iUnion.mpr ⟨hg1.trans hγ_g, ⟨y, hy, rfl⟩⟩⟩
      have hm_le := (maxBallCount_mono hsub_full h).trans (hC h hh1)
      have hm_real : maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h ≤
          C * h ^ similarityDim q m := by
        rw [maxBallCountReal_def]
        have hfin : ENNReal.ofReal (C * h ^ similarityDim q m) ≠ ⊤ := ENNReal.ofReal_ne_top
        exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top hfin hm_le) hfin).mpr hm_le |>.trans_eq
          (ENNReal.toReal_ofReal (mul_nonneg hC_pos.le (Real.rpow_pos_of_pos hh0 _).le))
      have hf_le : f h ≤ C * R ^ (similarityDim q m - s) := by
        dsimp [f]
        calc
          maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h / h ^ s
            ≤ (C * h ^ similarityDim q m) / h ^ s :=
              div_le_div_of_nonneg_right hm_real (Real.rpow_pos_of_pos hh0 s).le
          _ = C * h ^ (similarityDim q m - s) := by
              rw [mul_div_assoc, ← Real.rpow_sub hh0]
          _ ≤ C * R ^ (similarityDim q m - s) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow hh0.le hhR.le (sub_pos.mpr hs_lt).le) hC_pos.le
      exact hf_le.trans (le_max_left _ _)
  exact hB_lt_z.not_ge hz_le_B

private lemma finite_stage_tau_diff {m N β A : ℕ} {b z tau e a0 γ : ℝ}
    (hm1 : (1 : ℝ) < m) (hN_pos : 0 < (N : ℝ)) (hz_pos : 0 < z) (htau : 0 < tau)
    (hb_pos : 0 < b + 1) (hβ_le : (β : ℝ) ≤ b) (hβ_gt : b - 1 < (β : ℝ))
    (hmb_eq : (m : ℝ) ^ b = (b + 1) * z * (N : ℝ) / tau)
    (h_err_b : (m : ℝ) * tau / (a0 * γ / 2 + 1) < e / 2)
    (ha0_nonneg : 0 ≤ a0 * γ) (hβ_ge_a0 : a0 * γ / 2 ≤ (β : ℝ))
    (hA_def : A = Nat.floor (tau * (m : ℝ) ^ β / (z * (N : ℝ)))) :
    0 ≤ tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β ∧
      tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β < e / 2 := by
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm1
  have hmβ_pos : (0 : ℝ) < (m : ℝ) ^ β := pow_pos hm_pos β
  let kappa : ℝ := tau * (m : ℝ) ^ β / (z * (N : ℝ))
  have hkappa_nonneg : 0 ≤ kappa :=
    div_nonneg (mul_nonneg htau.le (pow_nonneg hm_pos.le β)) (mul_nonneg hz_pos.le hN_pos.le)
  have hA_le : (A : ℝ) ≤ kappa := by rw [hA_def]; exact Nat.floor_le hkappa_nonneg
  have hA_gt : kappa - 1 < (A : ℝ) := by rw [hA_def]; exact Nat.sub_one_lt_floor kappa
  have h_eq : tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β =
      (kappa - (A : ℝ)) * ((N : ℝ) * z / (m : ℝ) ^ β) := by
    dsimp [kappa]
    field_simp [hmβ_pos.ne', hz_pos.ne', hN_pos.ne']
  rw [h_eq]
  have h_unit_pos : 0 < (N : ℝ) * z / (m : ℝ) ^ β :=
    div_pos (mul_pos hN_pos hz_pos) hmβ_pos
  refine ⟨mul_nonneg (sub_nonneg.mpr hA_le) h_unit_pos.le, ?_⟩
  have h_unit : (N : ℝ) * z / (m : ℝ) ^ β =
      tau * (m : ℝ) ^ (b - (β : ℝ)) / (b + 1) := by
    have h_sub : (m : ℝ) ^ (b - (β : ℝ)) = (m : ℝ) ^ b / (m : ℝ) ^ β := by
      rw [Real.rpow_sub hm_pos, Real.rpow_natCast]
    rw [h_sub, hmb_eq]
    field_simp [hmβ_pos.ne', htau.ne', hb_pos.ne']
  have h_pow_le_m : (m : ℝ) ^ (b - (β : ℝ)) ≤ (m : ℝ) := by
    have h1 : (m : ℝ) ^ (b - (β : ℝ)) ≤ (m : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith [hβ_gt] : b - (β : ℝ) ≤ 1)
    rwa [Real.rpow_one] at h1
  have h_rhs_le : (N : ℝ) * z / (m : ℝ) ^ β ≤ (m : ℝ) * tau / ((β : ℝ) + 1) := by
    rw [h_unit]
    have hβ1_pos : (0 : ℝ) < (β : ℝ) + 1 :=
      by linarith [(Nat.cast_nonneg β : (0 : ℝ) ≤ (β : ℝ))]
    calc
      tau * (m : ℝ) ^ (b - (β : ℝ)) / (b + 1)
        ≤ tau * (m : ℝ) / (b + 1) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h_pow_le_m htau.le) hb_pos.le
      _ ≤ (m : ℝ) * tau / ((β : ℝ) + 1) := by
          rw [mul_comm tau (m : ℝ)]
          exact div_le_div_of_nonneg_left (mul_nonneg hm_pos.le htau.le)
            hβ1_pos (by linarith [hβ_le])
  have h_err_β : (m : ℝ) * tau / ((β : ℝ) + 1) < e / 2 := by
    have h_pos_den : 0 < a0 * γ / 2 + 1 := by linarith
    have h_den_le : a0 * γ / 2 + 1 ≤ (β : ℝ) + 1 := by linarith [hβ_ge_a0]
    exact (div_le_div_of_nonneg_left (mul_nonneg hm_pos.le htau.le)
      h_pos_den h_den_le).trans_lt h_err_b
  have h_lt1 : kappa - (A : ℝ) < 1 := by linarith
  calc
    (kappa - (A : ℝ)) * ((N : ℝ) * z / (m : ℝ) ^ β)
      < 1 * ((N : ℝ) * z / (m : ℝ) ^ β) := mul_lt_mul_of_pos_right h_lt1 h_unit_pos
    _ = (N : ℝ) * z / (m : ℝ) ^ β := one_mul _
    _ ≤ (m : ℝ) * tau / ((β : ℝ) + 1) := h_rhs_le
    _ < e / 2 := h_err_β

private lemma finite_stage_d_bounds {m A β γ : ℕ} {b kappa c0 : ℝ}
    (hm1 : (1 : ℝ) < m) (hA_ge2 : 2 ≤ A) (hβ_lt_γ : β < γ)
    (hβ_le : (β : ℝ) ≤ b) (hb_lt : b < (γ : ℝ))
    (hA_le : (A : ℝ) ≤ kappa) (hA_gt : kappa - 1 < (A : ℝ))
    (hkappa_ge : (b + 1) / (m : ℝ) ≤ kappa) (hkappa_le : kappa ≤ b + 1)
    (h8e : (m : ℝ) ≤ c0 * (γ : ℝ) / 2)
    (h9a : Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ 2 * Real.logb (m : ℝ) (c0 * (γ : ℝ)))
    (h9b : Real.logb (m : ℝ) (c0 * (γ : ℝ)) / 2 ≤
      Real.logb (m : ℝ) (c0 * (γ : ℝ)) - Real.logb (m : ℝ) (2 * (m : ℝ)))
    (hβ_ge_c0 : c0 * (γ : ℝ) ≤ (β : ℝ)) (hc0_pos : 0 < c0) :
    let d : ℕ := Nat.ceil (Real.logb (m : ℝ) (A : ℝ))
    (d : ℝ) < Real.logb (m : ℝ) ((γ : ℝ) + 1) + 1 ∧
      1 ≤ d ∧
      (Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (d : ℝ) ∧
        (d : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ)) ∧
      A ≤ m ^ d := by
  have hm_pos : (0 : ℝ) < m := zero_lt_one.trans hm1
  let d : ℕ := Nat.ceil (Real.logb (m : ℝ) (A : ℝ))
  have hA_ge2_r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_ge2
  have hd_pos_r : 0 < Real.logb (m : ℝ) (A : ℝ) := Real.logb_pos hm1 (by linarith)
  have hd_le_logb : (d : ℝ) < Real.logb (m : ℝ) ((γ : ℝ) + 1) + 1 := by
    have hA_le_g1 : (A : ℝ) ≤ (γ : ℝ) + 1 := by linarith [hA_le, hkappa_le, hb_lt]
    have hA_pos : (0 : ℝ) < (A : ℝ) := by linarith
    have hg1_pos : (0 : ℝ) < (γ : ℝ) + 1 := by linarith [(Nat.cast_nonneg γ : (0 : ℝ) ≤ (γ : ℝ))]
    have h_log_le : Real.logb (m : ℝ) (A : ℝ) ≤ Real.logb (m : ℝ) ((γ : ℝ) + 1) :=
      (Real.logb_le_logb hm1 hA_pos hg1_pos).mpr hA_le_g1
    have h_ceil := Nat.ceil_lt_add_one hd_pos_r.le
    linarith [h_ceil, h_log_le]
  have hd_ge_1 : 1 ≤ d := by
    have : (0 : ℝ) < (d : ℝ) := hd_pos_r.trans_le (Nat.le_ceil _)
    exact_mod_cast this
  have hγ_pos_nat : 0 < γ := Nat.lt_of_le_of_lt (Nat.zero_le β) hβ_lt_γ
  have hβ_ge_c0_pos : 0 < c0 * (γ : ℝ) :=
    mul_pos hc0_pos (by exact_mod_cast hγ_pos_nat)
  have h_log_c0_le : Real.logb (m : ℝ) (c0 * (γ : ℝ)) ≤ Real.logb (m : ℝ) (β : ℝ) :=
    (Real.logb_le_logb hm1 hβ_ge_c0_pos (by linarith [hβ_ge_c0])).mpr hβ_ge_c0
  have h_log_β_le : Real.logb (m : ℝ) (β : ℝ) ≤ Real.logb (m : ℝ) ((γ : ℝ) + 1) := by
    have hg1_pos : (0 : ℝ) < (γ : ℝ) + 1 := by linarith [(Nat.cast_nonneg γ : (0 : ℝ) ≤ (γ : ℝ))]
    exact (Real.logb_le_logb hm1 (by linarith [hβ_ge_c0]) hg1_pos).mpr (by linarith [hβ_le, hb_lt])
  have h_A_ge_k : (b + 1) / (m : ℝ) - 1 < (A : ℝ) := by linarith [hA_gt, hkappa_ge]
  have h_A_ge_b_m : (β : ℝ) / (2 * (m : ℝ)) ≤ (A : ℝ) := by
    have : (m : ℝ) ≤ (β : ℝ) / 2 := by linarith [h8e, hβ_ge_c0]
    have h_b_le : (β : ℝ) ≤ b + 1 := by linarith [hβ_le]
    have h_m_pos_2 : 0 < 2 * (m : ℝ) := by positivity
    have h_1_le : 1 ≤ (β : ℝ) / (2 * (m : ℝ)) := (one_le_div h_m_pos_2).mpr (by linarith)
    have h_half : (β : ℝ) / (2 * (m : ℝ)) = (β : ℝ) / (m : ℝ) - (β : ℝ) / (2 * (m : ℝ)) := by
      ring
    have h_div_le : (β : ℝ) / (m : ℝ) ≤ (b + 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right h_b_le hm_pos.le
    linarith [h_1_le, h_half, h_div_le, h_A_ge_k]
  have h_log_A_low : Real.logb (m : ℝ) (β : ℝ) - Real.logb (m : ℝ) (2 * (m : ℝ)) ≤
      Real.logb (m : ℝ) (A : ℝ) := by
    have hβ_pos : 0 < (β : ℝ) := by linarith [hβ_ge_c0_pos]
    have h2m_pos : 0 < 2 * (m : ℝ) := by positivity
    have hA_pos : 0 < (A : ℝ) := by linarith
    have h1 : Real.logb (m : ℝ) ((β : ℝ) / (2 * (m : ℝ))) ≤ Real.logb (m : ℝ) (A : ℝ) :=
      (Real.logb_le_logb hm1 (div_pos hβ_pos h2m_pos) hA_pos).mpr h_A_ge_b_m
    rwa [Real.logb_div hβ_pos.ne' h2m_pos.ne'] at h1
  have h_d_low : Real.logb (m : ℝ) (A : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have h_up : (d : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) := by linarith
  have h_low : Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (d : ℝ) := by linarith
  have hA_le_md : A ≤ m ^ d := by
    have h_r : (A : ℝ) ≤ (m : ℝ) ^ (d : ℝ) := by
      calc
        (A : ℝ) = (m : ℝ) ^ Real.logb (m : ℝ) (A : ℝ) :=
          (Real.rpow_logb hm_pos hm1.ne' (by linarith)).symm
        _ ≤ (m : ℝ) ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1.le (Nat.le_ceil _)
    rw [Real.rpow_natCast] at h_r
    exact_mod_cast h_r
  exact ⟨hd_le_logb, hd_ge_1, ⟨h_low, h_up⟩, hA_le_md⟩

private lemma finite_stage_exists_gamma {q m N : ℕ} (g : ℕ) {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s tau e C : ℝ} (hs0 : 0 < s)
    (hs_lt : s < similarityDim q m) (hN_pos : 0 < N) (htau : 0 < tau) (he : 0 < e)
    (alphaMin : ℕ) (_hC_pos : 0 < C) :
    let r0 : ℝ := similarityDim q m
    let c0 : ℝ := (r0 - s) / (2 * r0)
    let a0 : ℝ := (r0 - s) / r0
    let c_const : ℝ := (|Real.logb (q : ℝ) ((N : ℝ) / tau)| + |Real.logb (q : ℝ) C|) / r0
    let log_err : ℕ → ℝ := fun γ ↦
      (Real.logb (q : ℝ) ((γ : ℝ) + 1) / r0 + c_const + 2) / (γ : ℝ)
    ∀ᶠ γ : ℕ in Filter.atTop, g + 4 ≤ γ ∧
      tau < ((g : ℝ) + 3) * (q : ℝ) ^ ((r0 - s) * γ) * (N : ℝ) / (m : ℝ) ^ (g + 2) ∧
      ((γ : ℝ) + 1) * C * (q : ℝ) ^ (-s * γ) * (N : ℝ) < tau ∧
      log_err γ < min ((1 - a0) / 4) (a0 / 4) ∧
      (m : ℝ) * tau / (a0 * γ / 2 + 1) < e / 2 ∧
      2 * ((γ : ℝ) + 1) * (N : ℝ) * (4 * (q : ℝ)) ^ s * (q : ℝ) ^ (-(s * a0 / 2) * γ) < e / 4 ∧
      C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) < 1 ∧
      ((g + 3 : ℝ) < a0 * γ / 2 ∧ (alphaMin : ℝ) < a0 * γ / 2 ∧
        (m : ℝ) ^ 2 + 4 ≤ c0 * γ ∧ Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ a0 * γ / 4 ∧
        (m : ℝ) ≤ (c0 * γ) / 2) ∧
      (Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ 2 * Real.logb (m : ℝ) (c0 * (γ : ℝ)) ∧
        Real.logb (m : ℝ) (c0 * (γ : ℝ)) / 2 ≤
          Real.logb (m : ℝ) (c0 * (γ : ℝ)) - Real.logb (m : ℝ) (2 * (m : ℝ))) := by
  have hm2 := hl.1
  have hmq := hl.2.1
  let r0 : ℝ := similarityDim q m
  have hr0_pos : 0 < r0 := similarityDim_pos hm2 hmq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  let c0 : ℝ := (r0 - s) / (2 * r0)
  have hc0_pos : 0 < c0 := div_pos (sub_pos.mpr hs_lt) (by linarith)
  let a0 : ℝ := (r0 - s) / r0
  have ha0_pos : 0 < a0 := div_pos (sub_pos.mpr hs_lt) hr0_pos
  have ha0_lt1 : a0 < 1 := (div_lt_one hr0_pos).mpr (by linarith)
  have h_pow_r0_s : Filter.Tendsto (fun γ : ℕ ↦ (q : ℝ) ^ ((r0 - s) * γ))
      Filter.atTop Filter.atTop := by
    have hqs : 1 < (q : ℝ) ^ (r0 - s) := Real.one_lt_rpow hq1 (sub_pos.mpr hs_lt)
    have h1 := (tendsto_rpow_atTop_of_one_lt_real hqs).comp tendsto_natCast_atTop_atTop
    exact h1.congr fun γ ↦ by dsimp; rw [← Real.rpow_mul hq_pos.le]
  let c_const : ℝ := (|Real.logb (q : ℝ) ((N : ℝ) / tau)| + |Real.logb (q : ℝ) C|) / r0
  let log_err : ℕ → ℝ := fun γ ↦
    (Real.logb (q : ℝ) ((γ : ℝ) + 1) / r0 + c_const + 2) / (γ : ℝ)
  have h_log_err_zero : Filter.Tendsto log_err Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun γ : ℕ ↦ Real.logb (q : ℝ) ((γ : ℝ) + 1) / (γ : ℝ) / r0)
        Filter.atTop (nhds 0) := by
      simpa [div_div, mul_comm] using (tendsto_logb_succ_div_nat (b := (q : ℝ))).div_const r0
    have h2 : Filter.Tendsto (fun γ : ℕ ↦ (c_const + 2) / (γ : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h_eq : log_err = fun γ : ℕ ↦ Real.logb (q : ℝ) ((γ : ℝ) + 1) / (γ : ℝ) / r0 +
        (c_const + 2) / (γ : ℝ) := by
      ext γ; dsimp [log_err]; ring
    rw [h_eq]
    simpa using h1.add h2
  have h_ev1 : ∀ᶠ γ : ℕ in Filter.atTop, g + 4 ≤ γ := Filter.eventually_ge_atTop (g + 4)
  have h_ev2 : ∀ᶠ γ : ℕ in Filter.atTop,
      tau < ((g : ℝ) + 3) * (q : ℝ) ^ ((r0 - s) * γ) * (N : ℝ) / (m : ℝ) ^ (g + 2) := by
    have h_coef_pos : 0 < ((g : ℝ) + 3) * (N : ℝ) / (m : ℝ) ^ (g + 2) := by positivity
    have ht : Filter.Tendsto (fun γ : ℕ ↦
        (((g : ℝ) + 3) * (N : ℝ) / (m : ℝ) ^ (g + 2)) * (q : ℝ) ^ ((r0 - s) * γ))
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop h_coef_pos h_pow_r0_s
    filter_upwards [ht.eventually_gt_atTop tau] with γ hγ
    linarith [hγ, show (((g : ℝ) + 3) * (N : ℝ) / (m : ℝ) ^ (g + 2)) *
        (q : ℝ) ^ ((r0 - s) * γ) =
      ((g : ℝ) + 3) * (q : ℝ) ^ ((r0 - s) * γ) * (N : ℝ) / (m : ℝ) ^ (g + 2) by ring]
  have h_ev3 : ∀ᶠ γ : ℕ in Filter.atTop,
      ((γ : ℝ) + 1) * C * (q : ℝ) ^ (-s * γ) * (N : ℝ) < tau := by
    have ht : Filter.Tendsto (fun γ : ℕ ↦
        (N : ℝ) * (((γ : ℝ) + 1) * C * (q : ℝ) ^ (-s * γ)))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_poly_mul_rpow_neg hq1 C s hs0).const_mul (N : ℝ)
    filter_upwards [ht.eventually (gt_mem_nhds htau)] with γ hγ
    linarith
  have h_ev4 : ∀ᶠ γ : ℕ in Filter.atTop, log_err γ < min ((1 - a0) / 4) (a0 / 4) :=
    h_log_err_zero.eventually (gt_mem_nhds (lt_min (by linarith) (by linarith)))
  have h_ev5 : ∀ᶠ γ : ℕ in Filter.atTop,
      (m : ℝ) * tau / (a0 * γ / 2 + 1) < e / 2 := by
    have ht : Filter.Tendsto (fun γ : ℕ ↦ (m : ℝ) * tau / (a0 * γ / 2 + 1))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < a0 / 2)).congr
          fun γ ↦ by ring).atTop_add tendsto_const_nhds)
    exact ht.eventually (gt_mem_nhds (by linarith))
  have h_ev6 : ∀ᶠ γ : ℕ in Filter.atTop,
      2 * ((γ : ℝ) + 1) * (N : ℝ) * (4 * (q : ℝ)) ^ s *
        (q : ℝ) ^ (-(s * a0 / 2) * γ) < e / 4 := by
    have ht := tendsto_poly_mul_rpow_neg hq1 (2 * (N : ℝ) * (4 * (q : ℝ)) ^ s)
      (s * a0 / 2) (by positivity)
    filter_upwards [ht.eventually (gt_mem_nhds (by linarith : 0 < e / 4))] with γ hγ
    have heq : 2 * ((γ : ℝ) + 1) * (N : ℝ) * (4 * (q : ℝ)) ^ s *
        (q : ℝ) ^ (-(s * a0 / 2) * γ) =
        ((γ : ℝ) + 1) * (2 * (N : ℝ) * (4 * (q : ℝ)) ^ s) *
          (q : ℝ) ^ (-(s * a0 / 2) * γ) := by ring
    linarith
  have h_ev7 : ∀ᶠ γ : ℕ in Filter.atTop,
      C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) < 1 := by
    have hqs : 1 < (q : ℝ) ^ ((r0 - s) * ((1 - a0) / 2)) :=
      Real.one_lt_rpow hq1 (by nlinarith [sub_pos.mpr hs_lt, ha0_lt1])
    have ht : Filter.Tendsto (fun γ : ℕ ↦
        C * (4 * (q : ℝ)) ^ (-(r0 - s)) * Real.exp (-(Real.log ((q : ℝ) ^ ((r0 - s) *
          ((1 - a0) / 2))) * γ))) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(Real.log ((q : ℝ) ^ ((r0 - s) *
          ((1 - a0) / 2))) * x))) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
          (Filter.tendsto_id.const_mul_atTop (Real.log_pos hqs)))
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul
        (C * (4 * (q : ℝ)) ^ (-(r0 - s)))
    filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with γ hγ
    have heq : C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) =
        C * (4 * (q : ℝ)) ^ (-(r0 - s)) * Real.exp (-(Real.log ((q : ℝ) ^ ((r0 - s) *
          ((1 - a0) / 2))) * γ)) := by
      rw [Real.exp_neg, ← Real.rpow_def_of_pos (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_mul hq_pos.le]
      ring_nf
    linarith
  have h_ev8 : ∀ᶠ γ : ℕ in Filter.atTop,
      (g + 3 : ℝ) < a0 * γ / 2 ∧ (alphaMin : ℝ) < a0 * γ / 2 ∧
      (m : ℝ) ^ 2 + 4 ≤ c0 * γ ∧
      Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ a0 * γ / 4 ∧
      (m : ℝ) ≤ (c0 * γ) / 2 := by
    have ht_lin : Filter.Tendsto (fun γ : ℕ ↦ (γ : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have h8a := (ht_lin.const_mul_atTop (by positivity : 0 < a0 / 2)).eventually_gt_atTop
      (g + 3 : ℝ)
    have h8b := (ht_lin.const_mul_atTop (by positivity : 0 < a0 / 2)).eventually_gt_atTop
      (alphaMin : ℝ)
    have h8c := (ht_lin.const_mul_atTop hc0_pos).eventually_ge_atTop ((m : ℝ) ^ 2 + 4)
    have h8d : ∀ᶠ γ : ℕ in Filter.atTop,
        Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ a0 * γ / 4 := by
      have h_eq : Filter.Tendsto (fun γ : ℕ ↦ (Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2) / (γ : ℝ))
          Filter.atTop (nhds 0) := by
        have h_two : Filter.Tendsto (fun γ : ℕ ↦ (2 : ℝ) / (γ : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have heq_sum : (fun γ : ℕ ↦ (Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2) / (γ : ℝ)) =
            fun γ : ℕ ↦ Real.logb (m : ℝ) ((γ : ℝ) + 1) / (γ : ℝ) + (2 : ℝ) / (γ : ℝ) := by
          ext γ; ring
        rw [heq_sum]
        simpa using (tendsto_logb_succ_div_nat (b := (m : ℝ))).add h_two
      filter_upwards [h_eq.eventually (gt_mem_nhds (by positivity : 0 < a0 / 4)),
        Filter.eventually_ge_atTop 1] with γ hγ hγ1
      have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ1
      have hlt := (div_lt_iff₀ hγ_pos).mp hγ
      linarith [hlt, show a0 / 4 * (γ : ℝ) = a0 * (γ : ℝ) / 4 by ring]
    have h8e := (ht_lin.const_mul_atTop (by positivity : 0 < c0 / 2)).eventually_ge_atTop (m : ℝ)
    filter_upwards [h8a, h8b, h8c, h8d, h8e] with γ h1 h2 h3 h4 h5
    refine ⟨by linarith [show a0 / 2 * (γ : ℝ) = a0 * γ / 2 by ring],
      by linarith [show a0 / 2 * (γ : ℝ) = a0 * γ / 2 by ring], h3, h4,
      by linarith [show c0 / 2 * (γ : ℝ) = c0 * γ / 2 by ring]⟩
  have h_ev_log_diff : ∀ᶠ γ : ℕ in Filter.atTop,
      Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ 2 * Real.logb (m : ℝ) (c0 * (γ : ℝ)) ∧
      Real.logb (m : ℝ) (c0 * (γ : ℝ)) / 2 ≤
        Real.logb (m : ℝ) (c0 * (γ : ℝ)) - Real.logb (m : ℝ) (2 * (m : ℝ)) := by
    have ht_logm : Filter.Tendsto (fun γ : ℕ ↦ Real.logb (m : ℝ) (c0 * (γ : ℝ)))
        Filter.atTop Filter.atTop := by
      have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.logb (m : ℝ) x) Filter.atTop Filter.atTop := by
        have h_eq : (fun x : ℝ ↦ Real.logb (m : ℝ) x) =
            fun x : ℝ ↦ (Real.log (m : ℝ))⁻¹ * Real.log x := by
          ext x; rw [Real.logb]; ring
        rw [h_eq]
        exact Filter.Tendsto.const_mul_atTop (inv_pos.mpr (Real.log_pos hm1)) Real.tendsto_log_atTop
      exact h1.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc0_pos)
    have h_ev_diff_const : ∀ᶠ γ : ℕ in Filter.atTop,
        Real.logb (m : ℝ) ((γ : ℝ) + 1) - Real.logb (m : ℝ) (c0 * (γ : ℝ)) ≤
          Real.logb (m : ℝ) (2 / c0) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with γ hγ
      have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast hγ
      rw [← Real.logb_div (by positivity) (by positivity)]
      refine (Real.logb_le_logb hm1 (by positivity) (by positivity)).mpr ?_
      rw [div_le_div_iff₀ (by positivity) hc0_pos]
      have hγ_1 : (γ : ℝ) + 1 ≤ 2 * (γ : ℝ) := by linarith [show (1 : ℝ) ≤ γ by exact_mod_cast hγ]
      nlinarith
    filter_upwards [h_ev_diff_const,
      ht_logm.eventually_ge_atTop (max (2 * Real.logb (m : ℝ) (2 * (m : ℝ)))
        (Real.logb (m : ℝ) (2 / c0) + 2))] with γ h_diff h_big
    have h_big1 : Real.logb (m : ℝ) (2 / c0) + 2 ≤ Real.logb (m : ℝ) (c0 * (γ : ℝ)) :=
      (le_max_right _ _).trans h_big
    have h_big2 : 2 * Real.logb (m : ℝ) (2 * (m : ℝ)) ≤ Real.logb (m : ℝ) (c0 * (γ : ℝ)) :=
      (le_max_left _ _).trans h_big
    exact ⟨by linarith, by linarith⟩
  exact h_ev1.and (h_ev2.and (h_ev3.and (h_ev4.and (h_ev5.and (h_ev6.and (h_ev7.and
    (h_ev8.and h_ev_log_diff)))))))

private lemma finite_stage_pick_scales {q m g N alphaMin : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m)
    (hN_pos : 1 ≤ N) {tau e C : ℝ} (htau : 0 < tau) (he : 0 < e) (hC_pos : 0 < C)
    (hz_bounds : ∀ γ : ℕ, g ≤ γ →
      (q : ℝ) ^ ((similarityDim q m - s) * γ) ≤
        sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
          (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) ∧
      sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
          (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) ≤
        C * (q : ℝ) ^ ((similarityDim q m - s) * γ)) :
    let r0 := similarityDim q m
    let c0 := (r0 - s) / (2 * r0)
    let a0 := (r0 - s) / r0
    ∀ᶠ γ : ℕ in Filter.atTop, ∃ α β A : ℕ, ∃ z b : ℝ,
      g + 3 < α ∧ alphaMin < α ∧ α < β ∧ β < γ ∧ 2 ≤ A ∧
      a0 * γ / 2 ≤ (α : ℝ) ∧ c0 * γ ≤ (β : ℝ) ∧ (β : ℝ) ≤ b ∧ b < (γ : ℝ) ∧
      b ≤ a0 * γ + (1 - a0) / 4 * γ - 2 ∧
      (q : ℝ) ^ ((r0 - s) * γ) ≤ z ∧
      0 ≤ tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β ∧
      tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β < e / 2 ∧
      (A : ℝ) ≤ (γ : ℝ) + 1 ∧
      2 * ((γ : ℝ) + 1) * (N : ℝ) * (4 * (q : ℝ)) ^ s * (q : ℝ) ^ (-(s * a0 / 2) * γ) < e / 4 ∧
      C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) < 1 ∧
      z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) ∧
      Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ) ∧
      (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) ∧
      1 ≤ β - α ∧ A ≤ m ^ (β - α) := by
  let _ := hl.neZero_m
  have hm2 := hl.1
  have hmq := hl.2.1
  obtain ⟨r0, hr0_def⟩ : ∃ r0 : ℝ, r0 = similarityDim q m := ⟨_, rfl⟩
  have hr0_pos : 0 < r0 := hr0_def ▸ similarityDim_pos hm2 hmq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm_eq : (m : ℝ) = (q : ℝ) ^ r0 := hr0_def ▸ (rpow_similarityDim hm2 hmq).symm
  have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
  obtain ⟨c0, hc0_def⟩ : ∃ c0 : ℝ, c0 = (r0 - s) / (2 * r0) := ⟨_, rfl⟩
  have hc0_pos : 0 < c0 := by
    rw [hc0_def]; exact div_pos (sub_pos.mpr (hr0_def ▸ hs_lt)) (by linarith)
  obtain ⟨a0, ha0_def⟩ : ∃ a0 : ℝ, a0 = (r0 - s) / r0 := ⟨_, rfl⟩
  have ha0_pos : 0 < a0 := by rw [ha0_def]; exact div_pos (sub_pos.mpr (hr0_def ▸ hs_lt)) hr0_pos
  obtain ⟨c_const, hc_const_def⟩ : ∃ c_const : ℝ,
      c_const = (|Real.logb (q : ℝ) ((N : ℝ) / tau)| + |Real.logb (q : ℝ) C|) / r0 :=
    ⟨_, rfl⟩
  let log_err : ℕ → ℝ := fun γ ↦
    (Real.logb (q : ℝ) ((γ : ℝ) + 1) / r0 + c_const + 2) / (γ : ℝ)
  have h_ev_gamma : ∀ᶠ γ : ℕ in Filter.atTop, g + 4 ≤ γ ∧
      tau < ((g : ℝ) + 3) * (q : ℝ) ^ ((r0 - s) * γ) * (N : ℝ) / (m : ℝ) ^ (g + 2) ∧
      ((γ : ℝ) + 1) * C * (q : ℝ) ^ (-s * γ) * (N : ℝ) < tau ∧
      log_err γ < min ((1 - a0) / 4) (a0 / 4) ∧
      (m : ℝ) * tau / (a0 * γ / 2 + 1) < e / 2 ∧
      2 * ((γ : ℝ) + 1) * (N : ℝ) * (4 * (q : ℝ)) ^ s * (q : ℝ) ^ (-(s * a0 / 2) * γ) < e / 4 ∧
      C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) < 1 ∧
      ((g + 3 : ℝ) < a0 * γ / 2 ∧ (alphaMin : ℝ) < a0 * γ / 2 ∧
        (m : ℝ) ^ 2 + 4 ≤ c0 * γ ∧
        Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ a0 * γ / 4 ∧
        (m : ℝ) ≤ (c0 * γ) / 2) ∧
      (Real.logb (m : ℝ) ((γ : ℝ) + 1) + 2 ≤ 2 * Real.logb (m : ℝ) (c0 * (γ : ℝ)) ∧
        Real.logb (m : ℝ) (c0 * (γ : ℝ)) / 2 ≤
          Real.logb (m : ℝ) (c0 * (γ : ℝ)) - Real.logb (m : ℝ) (2 * (m : ℝ))) := by
    have h_raw := finite_stage_exists_gamma g hl hs0 hs_lt hN_pos htau he alphaMin hC_pos
    simpa only [← hr0_def, ← hc0_def, ← ha0_def, ← hc_const_def] using h_raw
  filter_upwards [h_ev_gamma] with γ ⟨hγ_ge, hγ_low, hγ_high, hγ_logerr, hγ_err_b, hγ_err_R,
      hγ_sup_R, ⟨h8a, h8b, h8c, h8d, h8e⟩, ⟨h9a, h9b⟩⟩
  have hγ_g : g ≤ γ := by omega
  obtain ⟨hz_low, hz_high⟩ := hz_bounds γ hγ_g
  obtain ⟨z, hz_def⟩ : ∃ z : ℝ, z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) :=
    ⟨_, rfl⟩
  have hz_low' : (q : ℝ) ^ ((r0 - s) * γ) ≤ z := by rw [hz_def, hr0_def]; exact hz_low
  have hz_high' : z ≤ C * (q : ℝ) ^ ((r0 - s) * γ) := by rw [hz_def, hr0_def]; exact hz_high
  have hz_pos : 0 < z := lt_of_lt_of_le (Real.rpow_pos_of_pos hq_pos _) hz_low'
  let G : ℝ → ℝ := fun x ↦ (x + 1) * z * (N : ℝ) / (m : ℝ) ^ x
  have hG_cont : ContinuousOn G (Set.Icc ((g : ℝ) + 2) (γ : ℝ)) := by
    refine Continuous.continuousOn ?_
    refine Continuous.div (by fun_prop) ?_ fun x ↦ (Real.rpow_pos_of_pos hm_pos x).ne'
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).congr fun x ↦
      (Real.rpow_def_of_pos hm_pos x).symm
  have hG_left : tau < G ((g : ℝ) + 2) := by
    dsimp [G]
    have hm_pow : (m : ℝ) ^ ((g : ℝ) + 2) = (m : ℝ) ^ (g + 2 : ℕ) := by norm_cast
    rw [hm_pow]
    have h_mul : ((g : ℝ) + 2 + 1) * (q : ℝ) ^ ((r0 - s) * γ) * (N : ℝ) ≤
        ((g : ℝ) + 2 + 1) * z * (N : ℝ) := by gcongr
    have h_div := div_le_div_of_nonneg_right h_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ (g + 2 : ℕ))
    have h_low' : tau < ((g : ℝ) + 2 + 1) * (q : ℝ) ^ ((r0 - s) * γ) * (N : ℝ) /
        (m : ℝ) ^ (g + 2 : ℕ) := by convert hγ_low using 1; ring
    exact h_low'.trans_le h_div
  have hG_right : G (γ : ℝ) < tau := by
    dsimp [G]
    have hm_pow : (m : ℝ) ^ (γ : ℝ) = (q : ℝ) ^ (r0 * γ) := by
      rw [hm_eq, ← Real.rpow_mul hq_pos.le]
    rw [hm_pow]
    have h_le : ((γ : ℝ) + 1) * z * (N : ℝ) / (q : ℝ) ^ (r0 * γ) ≤
        ((γ : ℝ) + 1) * (C * (q : ℝ) ^ ((r0 - s) * γ)) * (N : ℝ) / (q : ℝ) ^ (r0 * γ) := by
      gcongr
    have h_eq : ((γ : ℝ) + 1) * (C * (q : ℝ) ^ ((r0 - s) * γ)) * (N : ℝ) / (q : ℝ) ^ (r0 * γ) =
        ((γ : ℝ) + 1) * C * (q : ℝ) ^ (-s * γ) * (N : ℝ) := by
      have h_exp : (q : ℝ) ^ ((r0 - s) * γ) * (q : ℝ) ^ (-(r0 * γ)) = (q : ℝ) ^ (-s * γ) := by
        rw [← Real.rpow_add hq_pos]; congr 1; ring
      rw [div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
      calc
        ((γ : ℝ) + 1) * (C * (q : ℝ) ^ ((r0 - s) * γ)) * (N : ℝ) * (q : ℝ) ^ (-(r0 * γ))
          = ((γ : ℝ) + 1) * C * ((q : ℝ) ^ ((r0 - s) * γ) * (q : ℝ) ^ (-(r0 * γ))) *
              (N : ℝ) := by ring
        _ = ((γ : ℝ) + 1) * C * (q : ℝ) ^ (-s * γ) * (N : ℝ) := by rw [h_exp]
    rw [h_eq] at h_le
    exact h_le.trans_lt hγ_high
  have h_le_Icc : (g : ℝ) + 2 ≤ (γ : ℝ) := by exact_mod_cast (by omega : g + 2 ≤ γ)
  obtain ⟨b, hb_mem, hb_eq⟩ := (intermediate_value_Icc' h_le_Icc hG_cont) ⟨hG_right.le, hG_left.le⟩
  have hb_gt : (g : ℝ) + 2 < b := lt_of_le_of_ne hb_mem.1 fun heq ↦ by
    rw [← heq] at hb_eq; linarith [hG_left]
  have hb_lt : b < (γ : ℝ) := lt_of_le_of_ne hb_mem.2 fun heq ↦ by
    rw [heq] at hb_eq; linarith [hG_right]
  have hmb_eq : (m : ℝ) ^ b = (b + 1) * z * (N : ℝ) / tau := by
    dsimp [G] at hb_eq
    have hmb_pos : 0 < (m : ℝ) ^ b := Real.rpow_pos_of_pos hm_pos b
    rw [div_eq_iff hmb_pos.ne'] at hb_eq
    rw [eq_div_iff htau.ne']
    linarith
  have hqb_eq : (q : ℝ) ^ (r0 * b) = (b + 1) * z * (N : ℝ) / tau := by
    rw [← hmb_eq, hm_eq, ← Real.rpow_mul hq_pos.le]
  have h_log_id : r0 * b = Real.logb (q : ℝ) ((b + 1) * z * (N : ℝ) / tau) := by
    rw [← hqb_eq, Real.logb_rpow hq_pos hq1.ne']
  have hz_log_low : (r0 - s) * γ ≤ Real.logb (q : ℝ) z := by
    have h1 : Real.logb (q : ℝ) ((q : ℝ) ^ ((r0 - s) * γ)) ≤ Real.logb (q : ℝ) z :=
      (Real.logb_le_logb hq1 (Real.rpow_pos_of_pos hq_pos _) hz_pos).mpr hz_low'
    rwa [Real.logb_rpow hq_pos hq1.ne'] at h1
  have hz_log_high : Real.logb (q : ℝ) z ≤ Real.logb (q : ℝ) C + (r0 - s) * γ := by
    have h1 : Real.logb (q : ℝ) z ≤ Real.logb (q : ℝ) (C * (q : ℝ) ^ ((r0 - s) * γ)) :=
      (Real.logb_le_logb hq1 hz_pos (by positivity)).mpr hz_high'
    rwa [Real.logb_mul hC_pos.ne' (Real.rpow_pos_of_pos hq_pos _).ne',
      Real.logb_rpow hq_pos hq1.ne'] at h1
  have hb_log_split : Real.logb (q : ℝ) ((b + 1) * z * (N : ℝ) / tau) =
      Real.logb (q : ℝ) z + Real.logb (q : ℝ) (b + 1) + Real.logb (q : ℝ) ((N : ℝ) / tau) := by
    have hb1_pos : (0 : ℝ) < b + 1 := by linarith [hb_gt]
    rw [show (b + 1) * z * (N : ℝ) / tau = (z * (b + 1)) * ((N : ℝ) / tau) by ring]
    rw [Real.logb_mul (mul_pos hz_pos hb1_pos).ne' (div_pos hN_rpos htau).ne',
      Real.logb_mul hz_pos.ne' hb1_pos.ne']
  have h_b_diff : |b - a0 * γ| ≤ (γ : ℝ) * log_err γ - 2 := by
    have h_mul_r0 : |r0 * (b - a0 * γ)| ≤
        Real.logb (q : ℝ) ((γ : ℝ) + 1) + |Real.logb (q : ℝ) ((N : ℝ) / tau)| +
          |Real.logb (q : ℝ) C| := by
      have h_eq_r0 : r0 * (b - a0 * γ) =
          (Real.logb (q : ℝ) z - (r0 - s) * γ) + Real.logb (q : ℝ) (b + 1) +
            Real.logb (q : ℝ) ((N : ℝ) / tau) := by
        have h_a0 : r0 * a0 = r0 - s := by rw [ha0_def]; exact mul_div_cancel₀ _ hr0_pos.ne'
        rw [mul_sub, ← mul_assoc, h_a0, h_log_id, hb_log_split]
        ring
      have h1 : |Real.logb (q : ℝ) z - (r0 - s) * γ| ≤ |Real.logb (q : ℝ) C| := by
        rw [abs_le]
        constructor <;>
          linarith [abs_nonneg (Real.logb (q : ℝ) C), le_abs_self (Real.logb (q : ℝ) C)]
      have h2 : |Real.logb (q : ℝ) (b + 1)| ≤ Real.logb (q : ℝ) ((γ : ℝ) + 1) := by
        have h2a : 0 ≤ Real.logb (q : ℝ) (b + 1) := Real.logb_nonneg hq1 (by linarith [hb_gt])
        rw [abs_of_nonneg h2a]
        exact (Real.logb_le_logb hq1 (by linarith [hb_gt]) (by linarith [hb_lt])).mpr (by linarith)
      rw [h_eq_r0]
      calc
        |(Real.logb (q : ℝ) z - (r0 - s) * γ) + Real.logb (q : ℝ) (b + 1) +
            Real.logb (q : ℝ) ((N : ℝ) / tau)|
          ≤ |(Real.logb (q : ℝ) z - (r0 - s) * γ) + Real.logb (q : ℝ) (b + 1)| +
              |Real.logb (q : ℝ) ((N : ℝ) / tau)| := abs_add_le _ _
        _ ≤ |Real.logb (q : ℝ) z - (r0 - s) * γ| + |Real.logb (q : ℝ) (b + 1)| +
              |Real.logb (q : ℝ) ((N : ℝ) / tau)| := by gcongr; exact abs_add_le _ _
        _ ≤ |Real.logb (q : ℝ) C| + Real.logb (q : ℝ) ((γ : ℝ) + 1) +
              |Real.logb (q : ℝ) ((N : ℝ) / tau)| := by gcongr
        _ = Real.logb (q : ℝ) ((γ : ℝ) + 1) + |Real.logb (q : ℝ) ((N : ℝ) / tau)| +
              |Real.logb (q : ℝ) C| := by ring
    rw [abs_mul, abs_of_pos hr0_pos] at h_mul_r0
    have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast (by omega : 0 < γ)
    have h_div := (le_div_iff₀' hr0_pos).mpr h_mul_r0
    have h_rhs : (Real.logb (q : ℝ) ((γ : ℝ) + 1) + |Real.logb (q : ℝ) ((N : ℝ) / tau)| +
        |Real.logb (q : ℝ) C|) / r0 = (γ : ℝ) * log_err γ - 2 := by
      dsimp [log_err]
      rw [hc_const_def]
      field_simp [hγ_pos.ne', hr0_pos.ne']
      ring
    linarith [h_div, h_rhs]
  have hb_low_a0 : a0 * γ - a0 * γ / 4 + 2 ≤ b := by
    have h1 := (abs_le.mp h_b_diff).1
    have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast (by omega : 0 < γ)
    have h2 : (γ : ℝ) * log_err γ < (γ : ℝ) * (a0 / 4) :=
      mul_lt_mul_of_pos_left (hγ_logerr.trans_le (min_le_right _ _)) hγ_pos
    linarith
  have hb_high_a0 : b ≤ a0 * γ + (1 - a0) / 4 * γ - 2 := by
    have h1 := (abs_le.mp h_b_diff).2
    have hγ_pos : (0 : ℝ) < γ := by exact_mod_cast (by omega : 0 < γ)
    have h2 : (γ : ℝ) * log_err γ < (γ : ℝ) * ((1 - a0) / 4) :=
      mul_lt_mul_of_pos_left (hγ_logerr.trans_le (min_le_left _ _)) hγ_pos
    linarith
  obtain ⟨β, hβ_def⟩ : ∃ β : ℕ, β = Nat.floor b := ⟨Nat.floor b, rfl⟩
  have hb_nonneg : 0 ≤ b := by linarith [hb_gt]
  have hβ_le : (β : ℝ) ≤ b := by rw [hβ_def]; exact Nat.floor_le hb_nonneg
  have hβ_gt : b - 1 < (β : ℝ) := by rw [hβ_def]; exact Nat.sub_one_lt_floor b
  have hβ_ge_c0 : c0 * γ ≤ (β : ℝ) := by
    have h_c0a0 : c0 * γ = a0 * γ / 2 := by rw [hc0_def, ha0_def]; ring
    have ha0_nonneg : 0 ≤ a0 * γ := mul_nonneg ha0_pos.le (Nat.cast_nonneg γ)
    linarith [hb_low_a0, hβ_gt, h_c0a0, ha0_nonneg]
  have hβ_lt_γ : β < γ := by
    have : (β : ℝ) < (γ : ℝ) := hβ_le.trans_lt hb_lt
    exact_mod_cast this
  obtain ⟨kappa, hkappa_def⟩ : ∃ kappa : ℝ, kappa = tau * (m : ℝ) ^ β / (z * (N : ℝ)) := ⟨_, rfl⟩
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ, A = Nat.floor kappa := ⟨_, rfl⟩
  have hkappa_eq : kappa = (b + 1) * (m : ℝ) ^ ((β : ℝ) - b) := by
    rw [hkappa_def]
    have h_sub_pow : (m : ℝ) ^ ((β : ℝ) - b) = (m : ℝ) ^ (β : ℝ) / (m : ℝ) ^ b :=
      Real.rpow_sub hm_pos β b
    rw [h_sub_pow, Real.rpow_natCast, hmb_eq]
    field_simp [hz_pos.ne', hN_rpos.ne', htau.ne', show b + 1 ≠ 0 by linarith [hb_gt]]
  have hkappa_ge : (b + 1) / (m : ℝ) ≤ kappa := by
    rw [hkappa_eq]
    have h_exp : (m : ℝ) ^ (-1 : ℝ) ≤ (m : ℝ) ^ ((β : ℝ) - b) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith [hβ_gt])
    rw [Real.rpow_neg_one] at h_exp
    have := mul_le_mul_of_nonneg_left h_exp (by linarith [hb_gt] : 0 ≤ b + 1)
    linarith [show (b + 1) * (m : ℝ)⁻¹ = (b + 1) / (m : ℝ) by ring]
  have hkappa_le : kappa ≤ b + 1 := by
    rw [hkappa_eq]
    have h_exp : (m : ℝ) ^ ((β : ℝ) - b) ≤ (m : ℝ) ^ (0 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hm1.le (by linarith [hβ_le])
    rw [Real.rpow_zero] at h_exp
    have := mul_le_mul_of_nonneg_left h_exp (by linarith [hb_gt] : 0 ≤ b + 1)
    linarith
  have hkappa_nn : 0 ≤ kappa := by
    rw [hkappa_def]
    exact div_nonneg (mul_nonneg htau.le (pow_nonneg hm_pos.le β))
      (mul_nonneg hz_pos.le hN_rpos.le)
  have hA_le_kappa : (A : ℝ) ≤ kappa := by rw [hA_def]; exact Nat.floor_le hkappa_nn
  have hA_gt_kappa : kappa - 1 < (A : ℝ) := by rw [hA_def]; exact Nat.sub_one_lt_floor kappa
  have hA_ge2 : 2 ≤ A := by
    have hb_ge_m2 : (m : ℝ) ^ 2 + 3 ≤ b := by linarith [h8c, hβ_le, hβ_ge_c0]
    have h_m_le : 3 * (m : ℝ) ≤ b + 1 := by
      have hm2r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have h_sq : 0 ≤ ((m : ℝ) - 2) * ((m : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      have hm_sq : 3 * (m : ℝ) ≤ (m : ℝ) ^ 2 + 4 := by linarith
      linarith
    have h_k3 : 3 ≤ kappa := by
      have : 3 ≤ (b + 1) / (m : ℝ) := (le_div_iff₀ hm_pos).mpr h_m_le
      exact this.trans hkappa_ge
    have hA_ge_r : (2 : ℝ) ≤ (A : ℝ) := by linarith [hA_gt_kappa, h_k3]
    exact_mod_cast hA_ge_r
  have h_tau_diff : 0 ≤ tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β ∧
      tau - (A : ℝ) * (N : ℝ) * z / (m : ℝ) ^ β < e / 2 := by
    have h_c0a0 : c0 * γ = a0 * γ / 2 := by rw [hc0_def, ha0_def]; ring
    exact finite_stage_tau_diff hm1 hN_rpos hz_pos htau (by linarith [hb_gt]) hβ_le hβ_gt hmb_eq
      hγ_err_b (mul_nonneg ha0_pos.le (Nat.cast_nonneg γ)) (by linarith [hβ_ge_c0, h_c0a0])
      (by rw [hA_def, hkappa_def])
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = Nat.ceil (Real.logb (m : ℝ) (A : ℝ)) := ⟨_, rfl⟩
  have hd_bounds := finite_stage_d_bounds hm1 hA_ge2 hβ_lt_γ hβ_le hb_lt
    hA_le_kappa hA_gt_kappa hkappa_ge hkappa_le h8e h9a h9b hβ_ge_c0 hc0_pos
  have hd_le_logb : (d : ℝ) < Real.logb (m : ℝ) ((γ : ℝ) + 1) + 1 := by
    rw [hd_def]; exact hd_bounds.1
  have hd_le_quarter : (d : ℝ) ≤ a0 * γ / 4 := by linarith [hd_le_logb, h8d]
  obtain ⟨α, hα_def⟩ : ∃ α : ℕ, α = β - d := ⟨_, rfl⟩
  have hα_low_r : a0 * γ / 2 ≤ (α : ℝ) := by
    have hd_le_β : (d : ℝ) ≤ (β : ℝ) := by
      have h_b_ge : a0 * γ / 2 + 1 < (β : ℝ) := by
        have ha0_nn : 0 ≤ a0 * γ := mul_nonneg ha0_pos.le (Nat.cast_nonneg γ)
        have h1 : a0 * γ / 2 + 2 ≤ b := by linarith [hb_low_a0]
        linarith [h1, hβ_gt]
      have ha0_div4 : 0 ≤ a0 * γ / 4 := by
        have ha0_nn : 0 ≤ a0 * γ := mul_nonneg ha0_pos.le (Nat.cast_nonneg γ)
        linarith
      linarith [hd_le_quarter, h_b_ge, ha0_div4]
    have hd_nat : d ≤ β := Nat.cast_le.mp hd_le_β
    have h_sub_cast : ((β - d : ℕ) : ℝ) = (β : ℝ) - (d : ℝ) := Nat.cast_sub hd_nat
    have h_α_eq : (α : ℝ) = (β : ℝ) - (d : ℝ) := by rw [hα_def, h_sub_cast]
    rw [h_α_eq]
    have h_step1 : a0 * γ - a0 * γ / 4 + 1 < (β : ℝ) := by linarith [hb_low_a0, hβ_gt]
    have h_step2 : a0 * γ / 2 ≤ a0 * γ - a0 * γ / 4 + 1 - a0 * γ / 4 := by ring_nf; linarith
    exact h_step2.trans (sub_le_sub h_step1.le hd_le_quarter)
  have hα_gt_g3 : g + 3 < α := by exact_mod_cast h8a.trans_le hα_low_r
  have hα_gt_min : alphaMin < α := by exact_mod_cast h8b.trans_le hα_low_r
  have hd_ge_1 : 1 ≤ d := by rw [hd_def]; exact hd_bounds.2.1
  have hα_lt_β : α < β := by omega
  have hd_eq_sub : β - α = d := by omega
  have h_log_β_bounds : Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ) ∧
      (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) := by
    have h_eq_d : (β : ℝ) - (α : ℝ) = (d : ℝ) := by
      rw [hα_def, Nat.cast_sub (by omega : d ≤ β)]; ring
    rw [h_eq_d, hd_def]
    exact hd_bounds.2.2.1
  have hA_le_md : A ≤ m ^ (β - α) := by rw [hd_eq_sub, hd_def]; exact hd_bounds.2.2.2
  have hA_le_g1 : (A : ℝ) ≤ (γ : ℝ) + 1 :=
    hA_le_kappa.trans (hkappa_le.trans (add_le_add hb_lt.le le_rfl))
  refine ⟨α, β, A, z, b, hα_gt_g3, hα_gt_min, hα_lt_β, hβ_lt_γ, hA_ge2, ?_, ?_,
    hβ_le, hb_lt, ?_, ?_, h_tau_diff.1, h_tau_diff.2, hA_le_g1, ?_, ?_, hz_def,
    h_log_β_bounds.1, h_log_β_bounds.2, ?_, hA_le_md⟩
  · rw [← hr0_def, ← ha0_def]; exact hα_low_r
  · rw [← hr0_def, ← hc0_def]; exact hβ_ge_c0
  · rw [← hr0_def, ← ha0_def]; exact hb_high_a0
  · rw [← hr0_def]; exact hz_low'
  · rw [← hr0_def, ← ha0_def]; exact hγ_err_R
  · rw [← hr0_def, ← ha0_def]; exact hγ_sup_R
  · omega

/-- For every `0 < s < r_0`, `2 ≤ g`, digit-truncation closed `F_minus ⊆ Γ_g` containing `0`,
and `tau, e > 0`, all sufficiently large integers `γ` admit scales `α < β < γ`, prefix count
`2 ≤ A`, and `S ⊆ Γ_β`, `F = S + q^β Γ_{γ - β}` calibrating the `s`-density over `[q^g, q^γ]`. -/
theorem eventually_finite_stage_calibration {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m)
    {g : ℕ} (hg : 2 ≤ g) {F_minus : Finset ℕ}
    (hF_closed : IsDigitTruncClosed q l g F_minus) (h0_mem : 0 ∈ F_minus)
    {tau e : ℝ} (htau : 0 < tau) (he : 0 < e) (alphaMin : ℕ) :
    ∀ᶠ γ : ℕ in Filter.atTop, ∃ α β A : ℕ, ∃ S F : Finset ℕ,
      g + 3 < α ∧ alphaMin < α ∧ α < β ∧ β < γ ∧ 2 ≤ A ∧
      S.card = A * F_minus.card ∧
      S ⊆ fullDigitFinset q l β ∧
      F = (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2) ∧
      F_minus ⊆ F ∧
      IsDigitTruncClosed q l γ F ∧
      (∀ x ∈ F, x % q ^ α ∈ F_minus) ∧
      (F.card : ℝ) ≤ tau * (q : ℝ) ^ (s * (γ : ℝ)) ∧
      tau - e ≤ sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s) ''
        Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) ∧
      (∀ h ∈ Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ),
        maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
          max ((F_minus.card : ℝ) / ((q : ℝ) ^ g) ^ s) tau + e) ∧
      ((similarityDim q m - s) / (2 * similarityDim q m)) * (γ : ℝ) ≤ (β : ℝ) ∧
      Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ) ∧
      (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) ∧
      tau - e / 2 ≤ ((S.card : ℝ) / (m : ℝ) ^ β) *
        sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
          (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Ici ((q : ℝ) ^ g)) ∧
      ((S.card : ℝ) / (m : ℝ) ^ β) *
        sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
          (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Ici ((q : ℝ) ^ g)) ≤ tau := by
  classical
  let _ := hl.neZero_m
  have hm2 := hl.1
  have hmq := hl.2.1
  have hq2 := hl.two_le_q
  obtain ⟨r0, hr0_def⟩ : ∃ r0 : ℝ, r0 = similarityDim q m := ⟨_, rfl⟩
  have hr0_pos : 0 < r0 := hr0_def ▸ similarityDim_pos hm2 hmq
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
  have hm_eq : (m : ℝ) = (q : ℝ) ^ r0 := hr0_def ▸ (rpow_similarityDim hm2 hmq).symm
  have hN_pos : 1 ≤ F_minus.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
  have hN_rpos : (0 : ℝ) < F_minus.card := by exact_mod_cast hN_pos
  obtain ⟨H, hH_def⟩ : ∃ H : ℝ, H = (q : ℝ) ^ g := ⟨_, rfl⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_maxBallCount_fullDigitSet_le hl
  obtain ⟨hz_bdd, hz_bounds⟩ := z_fn_bdd_and_bounds hl hs0 hs_lt (by omega : 1 ≤ g) C hC_pos hC
  obtain ⟨c0, hc0_def⟩ : ∃ c0 : ℝ, c0 = (r0 - s) / (2 * r0) := ⟨_, rfl⟩
  obtain ⟨a0, ha0_def⟩ : ∃ a0 : ℝ, a0 = (r0 - s) / r0 := ⟨_, rfl⟩
  have h_ev_scales : ∀ᶠ γ : ℕ in Filter.atTop, ∃ α β A : ℕ, ∃ z b : ℝ,
      g + 3 < α ∧ alphaMin < α ∧ α < β ∧ β < γ ∧ 2 ≤ A ∧
      a0 * γ / 2 ≤ (α : ℝ) ∧ c0 * γ ≤ (β : ℝ) ∧ (β : ℝ) ≤ b ∧ b < (γ : ℝ) ∧
      b ≤ a0 * γ + (1 - a0) / 4 * γ - 2 ∧
      (q : ℝ) ^ ((r0 - s) * γ) ≤ z ∧
      0 ≤ tau - (A : ℝ) * (F_minus.card : ℝ) * z / (m : ℝ) ^ β ∧
      tau - (A : ℝ) * (F_minus.card : ℝ) * z / (m : ℝ) ^ β < e / 2 ∧
      (A : ℝ) ≤ (γ : ℝ) + 1 ∧
      2 * ((γ : ℝ) + 1) * (F_minus.card : ℝ) * (4 * (q : ℝ)) ^ s *
        (q : ℝ) ^ (-(s * a0 / 2) * γ) < e / 4 ∧
      C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) < 1 ∧
      z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) ∧
      Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ) ∧
      (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) ∧
      1 ≤ β - α ∧ A ≤ m ^ (β - α) := by
    have h_raw := finite_stage_pick_scales (alphaMin := alphaMin) hl hs0 hs_lt hN_pos htau he
      hC_pos hz_bounds
    simpa only [← hr0_def, ← hc0_def, ← ha0_def] using h_raw
  filter_upwards [h_ev_scales] with γ ⟨α, β, A, z, b, hα_gt_g3, hα_gt_min, hα_lt_β, hβ_lt_γ,
      hA_ge2, hα_low_r, hβ_ge_c0, hβ_le, hb_lt, hb_high_a0, hz_low', h_tau_diff1, h_tau_diff2,
      hA_le_g1, hγ_err_R, hγ_sup_R, hz_def, h_log_β_low, h_log_β_high, hd_ge_1, hA_le_md⟩
  have h_tau_diff : 0 ≤ tau - (A : ℝ) * (F_minus.card : ℝ) * z / (m : ℝ) ^ β ∧
      tau - (A : ℝ) * (F_minus.card : ℝ) * z / (m : ℝ) ^ β < e / 2 := ⟨h_tau_diff1, h_tau_diff2⟩
  have hγ_g : g ≤ γ := by omega
  obtain ⟨d, hd_def⟩ : ∃ d : ℕ, d = β - α := ⟨_, rfl⟩
  rw [← hd_def] at hd_ge_1 hA_le_md
  have h_log_β_bounds : Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ) ∧
      (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) := ⟨h_log_β_low, h_log_β_high⟩
  obtain ⟨Q_A, hQ_def⟩ : ∃ Q_A : Finset ℕ, Q_A = smallestDigitFinset q m d A l := ⟨_, rfl⟩
  have hQ_sub : Q_A ⊆ fullDigitFinset q l d := by rw [hQ_def]; exact smallestDigitFinset_subset
  have hQ_card : Q_A.card = A := by
    rw [hQ_def]; exact card_smallestDigitFinset hq2 hl.2.2.1 hl.2.2.2.2 hA_le_md
  have hQ_closed : IsDigitTruncClosed q l d Q_A := by
    rw [hQ_def]; exact smallestDigitFinset_truncClosed hl
  have h0_mem_Q : 0 ∈ Q_A := by
    have hQ_ne : Q_A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x, hx⟩ := hQ_ne
    have h_mod := ((isDigitTruncClosed_iff_mod_pow hl Q_A).mp hQ_closed).2 x hx 0 (Nat.zero_le d)
    simpa [pow_zero, Nat.mod_one] using h_mod
  obtain ⟨S, hS_def⟩ : ∃ S : Finset ℕ, S = (F_minus ×ˢ Q_A).image (fun p ↦ p.1 + q ^ α * p.2) :=
    ⟨_, rfl⟩
  obtain ⟨F, hF_def⟩ :
      ∃ F : Finset ℕ, F = (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2) :=
    ⟨_, rfl⟩
  have hS_inj : Set.InjOn (fun p : ℕ × ℕ ↦ p.1 + q ^ α * p.2) ↑(F_minus ×ˢ Q_A) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    have ha₁ := (mem_fullDigitFinset_iff q l g a₁).mp (hF_closed.1 (Finset.mem_product.mp h1).1)
    have ha₂ := (mem_fullDigitFinset_iff q l g a₂).mp (hF_closed.1 (Finset.mem_product.mp h2).1)
    obtain ⟨w₁, rfl⟩ := ha₁
    obtain ⟨w₂, rfl⟩ := ha₂
    have hlt1 : wordEval q l w₁ < q ^ α :=
      (wordEval_lt_pow hq2 hl.2.2.2.2 w₁).trans (pow_lt_pow_right₀ (by omega) (by omega))
    have hlt2 : wordEval q l w₂ < q ^ α :=
      (wordEval_lt_pow hq2 hl.2.2.2.2 w₂).trans (pow_lt_pow_right₀ (by omega) (by omega))
    have hqα_pos : 0 < q ^ α := pow_pos (by omega) α
    have hm := congrArg (· % q ^ α) heq
    have hd := congrArg (· / q ^ α) heq
    dsimp only at hm hd
    rw [add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt1,
      add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2] at hm
    rw [add_comm, Nat.mul_add_div hqα_pos, Nat.div_eq_of_lt hlt1, add_zero,
      add_comm, Nat.mul_add_div hqα_pos, Nat.div_eq_of_lt hlt2, add_zero] at hd
    exact Prod.ext hm hd
  have hS_card : S.card = A * F_minus.card := by
    rw [hS_def, Finset.card_image_of_injOn hS_inj, Finset.card_product, hQ_card, mul_comm]
  have hF_closed_α : IsDigitTruncClosed q l α F_minus := by
    have hF_mod := ((isDigitTruncClosed_iff_mod_pow hl F_minus).mp hF_closed).2
    rw [isDigitTruncClosed_iff_mod_pow hl]
    refine ⟨?_, fun x hx k hk ↦ ?_⟩
    · intro x hx
      obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g x).mp (hF_closed.1 hx)
      have hgα : g + (α - g) = α := by omega
      let w_pad : DigitWord m (g + (α - g)) := padZeroWord (α - g) w
      let e_α : Fin α ≃ Fin (g + (α - g)) := (Fin.castOrderIso hgα.symm).toEquiv
      refine (mem_fullDigitFinset_iff q l α _).mpr ⟨fun i ↦ w_pad (e_α i), ?_⟩
      have h1 : wordEval q l (fun i ↦ w_pad (e_α i)) = wordEval q l w_pad := by
        rw [wordEval_def, wordEval_def, ← Equiv.sum_comp e_α.symm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (e_α.symm i).1 = i.1 := rfl
        simp [hi]
      rw [h1]
      exact wordEval_padZeroWord q l hl.l_zero (α - g) w
    · rcases le_or_gt k g with hkg | hkg
      · exact hF_mod x hx k hkg
      · obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g x).mp (hF_closed.1 hx)
        have hlt : wordEval q l w < q ^ k :=
          (wordEval_lt_pow hq2 hl.2.2.2.2 w).trans (pow_lt_pow_right₀ (by omega) hkg)
        rwa [Nat.mod_eq_of_lt hlt]
  have hQ_closed' : IsDigitTruncClosed q l (β - α) Q_A := by
    have h_eq : β - α = d := by omega
    rw [h_eq]; exact hQ_closed
  have hS_closed : IsDigitTruncClosed q l β S := by
    rw [hS_def]; exact isDigitTruncClosed_blockSum hl hα_lt_β.le hF_closed_α hQ_closed' h0_mem_Q
  have hS_sub : S ⊆ fullDigitFinset q l β := hS_closed.1
  have hF_minus_sub_S : F_minus ⊆ S := fun a ha ↦ by
    rw [hS_def]
    exact Finset.mem_image.mpr ⟨(a, 0), Finset.mem_product.mpr ⟨ha, h0_mem_Q⟩, by simp⟩
  have h0_mem_γβ : 0 ∈ fullDigitFinset q l (γ - β) :=
    zero_mem_fullDigitFinset q l hl.l_zero (γ - β)
  have hF_minus_sub_F : F_minus ⊆ F := fun a ha ↦ by
    rw [hF_def]
    exact Finset.mem_image.mpr ⟨(a, 0), Finset.mem_product.mpr ⟨hF_minus_sub_S ha, h0_mem_γβ⟩,
      by simp⟩
  have h_full_closed : IsDigitTruncClosed q l (γ - β) (fullDigitFinset q l (γ - β)) := by
    rw [isDigitTruncClosed_iff_mod_pow hl]
    refine ⟨Finset.Subset.rfl, fun x hx k hk ↦ ?_⟩
    obtain ⟨v, rfl⟩ := (mem_fullDigitFinset_iff q l (γ - β) x).mp hx
    rw [wordEval_mod_pow hk hq2 hl.2.2.2.2 v]
    let pfx := prefixWord hk v
    have h_len : k + ((γ - β) - k) = γ - β := by omega
    let v' : DigitWord m (k + ((γ - β) - k)) := padZeroWord ((γ - β) - k) pfx
    let e_v : Fin (γ - β) ≃ Fin (k + ((γ - β) - k)) :=
      (Fin.castOrderIso h_len.symm).toEquiv
    refine (mem_fullDigitFinset_iff q l (γ - β) _).mpr ⟨fun i ↦ v' (e_v i), ?_⟩
    have hsum : wordEval q l (fun i ↦ v' (e_v i)) = wordEval q l v' := by
      rw [wordEval_def, wordEval_def, ← Equiv.sum_comp e_v.symm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : (e_v.symm i).1 = i.1 := rfl
      simp [hi]
    rw [hsum]
    exact wordEval_padZeroWord q l hl.l_zero ((γ - β) - k) pfx
  have hF_gamma_closed : IsDigitTruncClosed q l γ F := by
    rw [hF_def]; exact isDigitTruncClosed_blockSum hl hβ_lt_γ.le hS_closed h_full_closed h0_mem_γβ
  have hF_mod_α : ∀ x ∈ F, x % q ^ α ∈ F_minus := by
    intro x hx
    rw [hF_def] at hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hx
    have haS := (Finset.mem_product.mp hab).1
    rw [hS_def] at haS
    obtain ⟨⟨a0', b0'⟩, hab0, rfl⟩ := Finset.mem_image.mp haS
    obtain ⟨w, rfl⟩ := (mem_fullDigitFinset_iff q l g a0').mp
      (hF_closed.1 (Finset.mem_product.mp hab0).1)
    have hlt : wordEval q l w < q ^ α :=
      (wordEval_lt_pow hq2 hl.2.2.2.2 w).trans (pow_lt_pow_right₀ (by omega) (by omega))
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hα_lt_β.le
    have hpow : q ^ β = q ^ α * q ^ t := by rw [ht, pow_add]
    have hmod_eq : (wordEval q l w + q ^ α * b0' + q ^ β * b) % q ^ α = wordEval q l w := by
      rw [hpow, add_assoc, mul_assoc, ← mul_add, add_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hlt]
    rw [hmod_eq]
    exact (Finset.mem_product.mp hab0).1
  have hcmp := card_blockSum_inter_interval_sub_le hl hβ_lt_γ hS_sub
  have hF_card : F.card = S.card * m ^ (γ - β) := by rw [hF_def]; exact hcmp.1
  obtain ⟨θ, hθ_def⟩ : ∃ θ : ℝ, θ = (S.card : ℝ) / (m : ℝ) ^ β := ⟨_, rfl⟩
  have hθ_z : θ * z ≤ tau ∧ tau - e / 2 ≤ θ * z := by
    have hθ_eq : θ = (A : ℝ) * (F_minus.card : ℝ) / (m : ℝ) ^ β := by
      rw [hθ_def, hS_card, Nat.cast_mul, mul_comm (A : ℝ)]
    have h_eq2 : θ * z = (A : ℝ) * (F_minus.card : ℝ) * z / (m : ℝ) ^ β := by
      rw [hθ_eq]; ring
    rw [h_eq2]
    have h1 := h_tau_diff.1
    have h2 := h_tau_diff.2
    exact ⟨sub_nonneg.mp h1, by linarith [h2]⟩
  have hF_card_bound : (F.card : ℝ) ≤ tau * (q : ℝ) ^ (s * (γ : ℝ)) := by
    have h_card_id : (F.card : ℝ) = θ * (q : ℝ) ^ (r0 * γ) := by
      rw [hF_card, Nat.cast_mul]
      have hpow_m : (m : ℝ) ^ γ = (q : ℝ) ^ (r0 * γ) := by
        rw [hm_eq, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      have h_eq : (S.card : ℝ) * ((m ^ (γ - β) : ℕ) : ℝ) =
          ((S.card : ℝ) / (m : ℝ) ^ β) * (m : ℝ) ^ γ := by
        have hmβ_pos : 0 < (m : ℝ) ^ β := pow_pos hm_pos β
        rw [Nat.cast_pow, div_mul_eq_mul_div, eq_div_iff hmβ_pos.ne']
        have h_pow_nat : m ^ (γ - β) * m ^ β = m ^ γ := by
          rw [← pow_add, Nat.sub_add_cancel hβ_lt_γ.le]
        have h_pow_r : (m : ℝ) ^ (γ - β) * (m : ℝ) ^ β = (m : ℝ) ^ γ := by
          exact_mod_cast h_pow_nat
        calc
          (S.card : ℝ) * (m : ℝ) ^ (γ - β) * (m : ℝ) ^ β
            = (S.card : ℝ) * ((m : ℝ) ^ (γ - β) * (m : ℝ) ^ β) := by ring
          _ = (S.card : ℝ) * (m : ℝ) ^ γ := by rw [h_pow_r]
      rw [h_eq, ← hθ_def, hpow_m]
    rw [h_card_id]
    have h_rpow : (q : ℝ) ^ (r0 * γ) = (q : ℝ) ^ ((r0 - s) * γ) * (q : ℝ) ^ (s * γ) := by
      rw [← Real.rpow_add hq_pos]
      congr 1
      ring
    rw [h_rpow]
    have h_θ_nn : 0 ≤ θ := by
      rw [hθ_def]; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg hm_pos.le β)
    have h_qs_nn : 0 ≤ (q : ℝ) ^ (s * γ) := (Real.rpow_pos_of_pos hq_pos _).le
    have h_step1 : θ * ((q : ℝ) ^ ((r0 - s) * γ) * (q : ℝ) ^ (s * γ)) ≤
        (θ * z) * (q : ℝ) ^ (s * γ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_low' h_θ_nn) h_qs_nn
    exact h_step1.trans (mul_le_mul_of_nonneg_right hθ_z.1 h_qs_nn)
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = (q : ℝ) ^ α / (4 * (q : ℝ)) := ⟨_, rfl⟩
  obtain ⟨R', hR'_def⟩ : ∃ R' : ℝ, R' = (q : ℝ) ^ β / (4 * (q : ℝ)) := ⟨_, rfl⟩
  have hP_le : (S.card : ℝ) ≤ ((γ : ℝ) + 1) * (F_minus.card : ℝ) := by
    rw [hS_card, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hA_le_g1 (Nat.cast_nonneg _)
  have hR_pos : 0 < R := by
    rw [hR_def]; exact div_pos (pow_pos hq_pos α) (mul_pos zero_lt_four hq_pos)
  have hH_lt_R : H < R := by
    rw [hH_def, hR_def, lt_div_iff₀ (mul_pos zero_lt_four hq_pos)]
    have hpow_le : (q : ℝ) ^ (g + 4) ≤ (q : ℝ) ^ α := pow_le_pow_right₀ hq1.le hα_gt_g3
    have h_4q_nat : 4 * q < q ^ 4 := by
      have : 4 ≤ q * q := Nat.mul_le_mul hq2 hq2
      calc
        4 * q ≤ (q * q) * q := Nat.mul_le_mul_right q this
        _ = q ^ 3 := by ring
        _ < q ^ 4 := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : 3 < 4)
    have h_4q : 4 * (q : ℝ) < (q : ℝ) ^ 4 := by exact_mod_cast h_4q_nat
    rw [pow_add] at hpow_le
    have hqg_pos : (0 : ℝ) < (q : ℝ) ^ g := pow_pos hq_pos g
    exact (mul_lt_mul_of_pos_left h_4q hqg_pos).trans_le hpow_le
  have hR_lt_R' : R < R' := by
    rw [hR_def, hR'_def]
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ hq1 hα_lt_β) (mul_pos zero_lt_four hq_pos)
  have hR'_lt_qγ : R' < (q : ℝ) ^ γ := by
    rw [hR'_def]
    have h1 : (q : ℝ) ^ β < (q : ℝ) ^ γ := pow_lt_pow_right₀ hq1 hβ_lt_γ
    have h2 : (q : ℝ) ^ β / (4 * (q : ℝ)) < (q : ℝ) ^ β :=
      div_lt_self (pow_pos hq_pos β) (by linarith [hq1])
    exact h2.trans h1
  have h_2P_Rs : 2 * (S.card : ℝ) / R ^ s < e / 4 := by
    have h1 : (q : ℝ) ^ (a0 * γ / 2) ≤ (q : ℝ) ^ (α : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hq1.le hα_low_r
    have h4q_pos : 0 < 4 * (q : ℝ) := mul_pos zero_lt_four hq_pos
    have h_num_pos : 0 < (q : ℝ) ^ (a0 * γ / 2) := Real.rpow_pos_of_pos hq_pos _
    have h2 : ((q : ℝ) ^ (a0 * γ / 2) / (4 * (q : ℝ))) ^ s ≤ R ^ s := by
      refine Real.rpow_le_rpow (div_pos h_num_pos h4q_pos).le ?_ hs0.le
      rw [hR_def, ← Real.rpow_natCast]
      exact div_le_div_of_nonneg_right h1 h4q_pos.le
    have h_den_pos : 0 < ((q : ℝ) ^ (a0 * γ / 2) / (4 * (q : ℝ))) ^ s :=
      Real.rpow_pos_of_pos (div_pos h_num_pos h4q_pos) s
    have h_num_le : 2 * (S.card : ℝ) ≤ 2 * ((γ : ℝ) + 1) * (F_minus.card : ℝ) := by
      linarith [hP_le]
    have h_rhs_nn : 0 ≤ 2 * ((γ : ℝ) + 1) * (F_minus.card : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two (add_nonneg (Nat.cast_nonneg γ) zero_le_one))
        (Nat.cast_nonneg _)
    have h3 : 2 * (S.card : ℝ) / R ^ s ≤
        2 * ((γ : ℝ) + 1) * (F_minus.card : ℝ) /
          ((q : ℝ) ^ (a0 * γ / 2) / (4 * (q : ℝ))) ^ s :=
      div_le_div₀ h_rhs_nn h_num_le h_den_pos h2
    have h_eq_pow :
        2 * ((γ : ℝ) + 1) * (F_minus.card : ℝ) / ((q : ℝ) ^ (a0 * γ / 2) / (4 * (q : ℝ))) ^ s =
        2 * ((γ : ℝ) + 1) * (F_minus.card : ℝ) * (4 * (q : ℝ)) ^ s *
          (q : ℝ) ^ (-(s * a0 / 2) * γ) := by
      rw [Real.div_rpow h_num_pos.le h4q_pos.le, div_div_eq_mul_div, div_eq_mul_inv,
        ← Real.rpow_neg h_num_pos.le, ← Real.rpow_mul hq_pos.le]
      congr 1
      congr 1
      ring
    rw [h_eq_pow] at h3
    exact h3.trans_lt hγ_err_R
  have h_ub_Icc : ∀ h ∈ Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ),
      maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
        max ((F_minus.card : ℝ) / ((q : ℝ) ^ g) ^ s) tau + e :=
    finite_stage_upper_bound hl hs0 hα_lt_β hβ_lt_γ hF_gamma_closed hS_sub hF_def hF_mod_α
      htau he (hz_bdd γ hγ_g) hz_def (hθ_def ▸ hθ_z.1) (hR_def ▸ h_2P_Rs)
  have h_CR_lt_z : C * R ^ (r0 - s) < z := by
    have h_ga : (1 - a0) / 2 * γ ≤ (γ - α : ℝ) := by
      have hα_le_b : (α : ℝ) ≤ b := (Nat.cast_le.mpr hα_lt_β.le).trans hβ_le
      linarith [hb_high_a0, hα_le_b]
    have h4q_pos : 0 < 4 * (q : ℝ) := mul_pos zero_lt_four hq_pos
    have h_pow_R_bound : R ^ (r0 - s) ≤
        (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ ((r0 - s) * α) := by
      rw [hR_def, Real.div_rpow (pow_pos hq_pos α).le h4q_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg h4q_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]
      ring_nf
      exact le_rfl
    have h_mul_bound : C * R ^ (r0 - s) / (q : ℝ) ^ ((r0 - s) * γ) ≤
        C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * (γ - α : ℝ)) := by
      have h_exp : (q : ℝ) ^ ((r0 - s) * α) / (q : ℝ) ^ ((r0 - s) * γ) =
          (q : ℝ) ^ (-(r0 - s) * (γ - α : ℝ)) := by
        rw [← Real.rpow_sub hq_pos]
        congr 1
        ring
      have h_num_nonneg : 0 ≤ (q : ℝ) ^ ((r0 - s) * γ) := (Real.rpow_pos_of_pos hq_pos _).le
      calc
        C * R ^ (r0 - s) / (q : ℝ) ^ ((r0 - s) * γ)
          ≤ C * ((4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ ((r0 - s) * α)) /
              (q : ℝ) ^ ((r0 - s) * γ) := by
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left h_pow_R_bound hC_pos.le) h_num_nonneg
        _ = C * (4 * (q : ℝ)) ^ (-(r0 - s)) *
              ((q : ℝ) ^ ((r0 - s) * α) / (q : ℝ) ^ ((r0 - s) * γ)) := by ring
        _ = C * (4 * (q : ℝ)) ^ (-(r0 - s)) * (q : ℝ) ^ (-(r0 - s) * (γ - α : ℝ)) := by
            rw [h_exp]
    have h_exp_lt : (q : ℝ) ^ (-(r0 - s) * (γ - α : ℝ)) ≤
        (q : ℝ) ^ (-(r0 - s) * ((1 - a0) / 2 * γ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
      have hs_r : 0 < r0 - s := sub_pos.mpr (hr0_def ▸ hs_lt)
      exact mul_le_mul_of_nonpos_left h_ga (neg_nonpos.mpr hs_r.le)
    have h_lt1 : C * R ^ (r0 - s) / (q : ℝ) ^ ((r0 - s) * γ) < 1 := by
      have h_c4q_nn : 0 ≤ C * (4 * (q : ℝ)) ^ (-(r0 - s)) :=
        mul_nonneg hC_pos.le (Real.rpow_pos_of_pos h4q_pos _).le
      exact (h_mul_bound.trans (mul_le_mul_of_nonneg_left h_exp_lt h_c4q_nn)).trans_lt hγ_sup_R
    have h_qγ_pos : 0 < (q : ℝ) ^ ((r0 - s) * γ) := Real.rpow_pos_of_pos hq_pos _
    exact ((div_lt_one h_qγ_pos).mp h_lt1).trans_le hz_low'
  have h_sup_R : z = sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Icc R ((q : ℝ) ^ γ)) :=
    finite_stage_sup_tail_eq hl hs_lt hγ_g (by omega : 1 ≤ g) C hC_pos hC
      (hz_bdd γ hγ_g) hz_def
      (by rw [← hH_def]; exact hH_lt_R) (hR_lt_R'.trans hR'_lt_qγ) (hr0_def ▸ h_CR_lt_z)
  have hθ_pos : 0 < θ := by
    rw [hθ_def]
    have hS_pos : 0 < S.card := by rw [hS_card]; exact Nat.mul_pos (by omega) hN_pos
    exact div_pos (Nat.cast_pos.mpr hS_pos) (pow_pos hm_pos β)
  have h_exists_h_star : ∃ h_star ∈ Set.Icc R ((q : ℝ) ^ γ),
      θ * z - e / 4 < θ * (maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) h_star / h_star ^ s) := by
    have h_z_lt : z - e / (4 * θ) < z :=
      sub_lt_self z (div_pos he (mul_pos zero_lt_four hθ_pos))
    conv_rhs at h_z_lt => rw [h_sup_R]
    obtain ⟨y, ⟨h_star, hh_star, rfl⟩, hy⟩ := exists_lt_of_lt_csSup
      ((Set.nonempty_Icc.mpr (hR_lt_R'.trans hR'_lt_qγ).le).image _) h_z_lt
    refine ⟨h_star, hh_star, ?_⟩
    have := mul_lt_mul_of_pos_left hy hθ_pos
    have h_eq : θ * (z - e / (4 * θ)) = θ * z - e / 4 := by
      field_simp [hθ_pos.ne']
    linarith
  obtain ⟨h_star, hh_star, hh_star_lb⟩ := h_exists_h_star
  have h_star_F_lb : tau - e ≤ maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h_star /
      h_star ^ s := by
    have h_star_pos : 0 < h_star := lt_of_lt_of_le hR_pos hh_star.1
    have h_abs := hcmp.2.2.2 h_star h_star_pos
    rw [← hF_def, ← hθ_def] at h_abs
    have h_M_ge : θ * maxBallCountReal (((↑) : ℕ → ℝ) '' (fullDigitFinset q l γ : Set ℕ)) h_star -
        2 * (S.card : ℝ) ≤ maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h_star := by
      linarith [(abs_sub_le_iff.mp h_abs).2]
    have hs_pos : 0 < h_star ^ s := Real.rpow_pos_of_pos h_star_pos s
    have h_div_ge : θ * (maxBallCountReal (((↑) : ℕ → ℝ) ''
        (fullDigitFinset q l γ : Set ℕ)) h_star / h_star ^ s) - 2 * (S.card : ℝ) / h_star ^ s ≤
        maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h_star / h_star ^ s := by
      rw [← mul_div_assoc, ← sub_div]
      exact div_le_div_of_nonneg_right h_M_ge hs_pos.le
    have h_pow_le : R ^ s ≤ h_star ^ s := Real.rpow_le_rpow hR_pos.le hh_star.1 hs0.le
    have h_err : 2 * (S.card : ℝ) / h_star ^ s ≤ 2 * (S.card : ℝ) / R ^ s :=
      div_le_div_of_nonneg_left (mul_nonneg zero_le_two (Nat.cast_nonneg _))
        (Real.rpow_pos_of_pos hR_pos s) h_pow_le
    linarith [h_div_ge, hh_star_lb, hθ_z.2, h_2P_Rs, h_err]
  have h_sup_lb : tau - e ≤ sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (F : Set ℕ)) h / h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) := by
    have h_bdd_F : BddAbove ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h /
        h ^ s) '' Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) := by
      refine ⟨max ((F_minus.card : ℝ) / ((q : ℝ) ^ g) ^ s) tau + e, ?_⟩
      rintro _ ⟨h, hh, rfl⟩
      exact h_ub_Icc h hh
    refine h_star_F_lb.trans (le_csSup h_bdd_F ?_)
    exact ⟨h_star, ⟨(hH_def ▸ hH_lt_R).le.trans hh_star.1, hh_star.2⟩, rfl⟩
  have h_β_ge_c0' : ((similarityDim q m - s) / (2 * similarityDim q m)) * (γ : ℝ) ≤ (β : ℝ) := by
    rw [← hr0_def, ← hc0_def]
    exact hβ_ge_c0
  have hz_Ici : sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
      (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Ici ((q : ℝ) ^ g)) = z := by
    rw [sSup_Ici_eq_sSup_Icc_fullDigitFinset hl hs0 hγ_g (hz_bdd γ hγ_g), ← hz_def]
  exact ⟨α, β, A, S, F, hα_gt_g3, hα_gt_min, hα_lt_β, hβ_lt_γ, hA_ge2, hS_card, hS_sub, hF_def,
    hF_minus_sub_F, hF_gamma_closed, hF_mod_α, hF_card_bound, h_sup_lb, h_ub_Icc, h_β_ge_c0',
    h_log_β_bounds.1, h_log_β_bounds.2,
    by rw [hz_Ici, ← hθ_def]; exact hθ_z.2, by rw [hz_Ici, ← hθ_def]; exact hθ_z.1⟩

/-- Existential finite-stage density calibration for `0 < s < r_0`. -/
theorem exists_finite_stage_calibration {q m : ℕ} {l : Fin m → ℕ}
    (hl : IsNormalizedDigitMap q m l) {s : ℝ} (hs0 : 0 < s) (hs_lt : s < similarityDim q m)
    {g : ℕ} (hg : 2 ≤ g) {F_minus : Finset ℕ}
    (hF_closed : IsDigitTruncClosed q l g F_minus) (h0_mem : 0 ∈ F_minus)
    {tau e : ℝ} (htau : 0 < tau) (he : 0 < e) (alphaMin : ℕ) :
    ∃ γ α β A : ℕ, ∃ S F : Finset ℕ,
      g + 3 < α ∧ alphaMin < α ∧ α < β ∧ β < γ ∧ 2 ≤ A ∧
      S.card = A * F_minus.card ∧
      S ⊆ fullDigitFinset q l β ∧
      F = (S ×ˢ fullDigitFinset q l (γ - β)).image (fun p ↦ p.1 + q ^ β * p.2) ∧
      F_minus ⊆ F ∧
      IsDigitTruncClosed q l γ F ∧
      (∀ x ∈ F, x % q ^ α ∈ F_minus) ∧
      (F.card : ℝ) ≤ tau * (q : ℝ) ^ (s * (γ : ℝ)) ∧
      tau - e ≤ sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s) ''
        Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ)) ∧
      (∀ h ∈ Set.Icc ((q : ℝ) ^ g) ((q : ℝ) ^ γ),
        maxBallCountReal (((↑) : ℕ → ℝ) '' (F : Set ℕ)) h / h ^ s ≤
          max ((F_minus.card : ℝ) / ((q : ℝ) ^ g) ^ s) tau + e) ∧
      ((similarityDim q m - s) / (2 * similarityDim q m)) * (γ : ℝ) ≤ (β : ℝ) ∧
      Real.logb (m : ℝ) (β : ℝ) / 2 ≤ (β - α : ℝ) ∧
      (β - α : ℝ) ≤ 2 * Real.logb (m : ℝ) (β : ℝ) ∧
      tau - e / 2 ≤ ((S.card : ℝ) / (m : ℝ) ^ β) *
        sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
          (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Ici ((q : ℝ) ^ g)) ∧
      ((S.card : ℝ) / (m : ℝ) ^ β) *
        sSup ((fun h : ℝ ↦ maxBallCountReal (((↑) : ℕ → ℝ) ''
          (fullDigitFinset q l γ : Set ℕ)) h / h ^ s) '' Set.Ici ((q : ℝ) ^ g)) ≤ tau :=
  (eventually_finite_stage_calibration hl hs0 hs_lt hg hF_closed h0_mem htau he alphaMin).exists

end Papers.arxiv_2610_26146
