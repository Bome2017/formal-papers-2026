module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Durán, Mario Pérez, Juan L.
   Varona, "Zeros of GKP sequences of polynomials", arXiv:2607.06578 (v1),
   https://arxiv.org/abs/2607.06578. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_06578.LinearCombinationsOperators
public import Mathlib.Algebra.Polynomial.RuleOfSigns

import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.List.SignVariations

/-!
# Coefficient Sign Changes and Log-Concavity for GKP Linear Combinations

Establishes the two coefficient-level prerequisites for Theorem 6.2 (`\label{onl3}`) in Section
6.1 of Durán, Pérez, and Varona:
1. Eventual equality between the Descartes sign-variation count
   `(gkpLinComb v u γ K n).signVariations` and `posFlipCount v u (charPoly γ K)` (`\eqref{h+}`).
2. Eventual log-concavity `|F(j - 1) F(j + 1)| ≤ F(j)^2` of the asymptotic coefficient weight
   `linCombF v u γ K`.

## Main declarations

* `eventually_signVariations_gkpLinComb_eq`: eventual equality of `Polynomial.signVariations` and
  `posFlipCount v u (charPoly γ K)`.
* `eventually_abs_logConcave_linCombF`: eventual absolute log-concavity of `linCombF v u γ K` for
  `K ≥ 1`.

## Source correspondence

* `GKP-pol-para-arxiv.tex`, Section 6.1 (lines 1165–1194).
-/

@[expose] public section

noncomputable section

open Polynomial Finset

namespace Papers.arxiv_2607_06578

section DescartesAndCoefficientBounds

private lemma shiftedGkpSeq_signed_coeff_step_le {v u : ℝ} (hu : u < 0) (hvu : v + u < 0)
    (m j : ℕ) :
    linCombG v u j * ((-1 : ℝ) ^ m * (shiftedGkpSeq v u m).coeff j) ≤
      (-1 : ℝ) ^ (m + 1) * (shiftedGkpSeq v u (m + 1)).coeff j := by
  have hnonneg : ∀ a b : ℕ, 0 ≤ (-1 : ℝ) ^ a * (shiftedGkpSeq v u a).coeff b := fun a b ↦ by
    by_cases hba : b ≤ a
    · exact (coeff_shiftedGkpSeq_signed_pos (v := v) (u := u) hu hvu hba).le
    · rw [coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_shiftedGkpSeq_le v u a) (Nat.not_le.mp hba)), mul_zero]
  rcases j with _ | j
  · rw [coeff_shiftedGkpSeq_succ_zero, pow_succ', linCombG_def]; push_cast; nlinarith
  · rw [coeff_shiftedGkpSeq_succ, pow_succ']
    have := hnonneg m j; have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [linCombG_def]
    push_cast; nlinarith

private lemma shiftedGkpSeq_signed_coeff_pow_le {v u : ℝ} (hu : u < 0) (hvu : v + u < 0)
    {n r : ℕ} (hrn : r ≤ n) (j : ℕ) :
    linCombG v u j ^ r * ((-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j) ≤
      (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep := shiftedGkpSeq_signed_coeff_step_le (v := v) (u := u) hu hvu (n - (r + 1)) j
    rw [show n - (r + 1) + 1 = n - r by omega] at hstep
    have hG : 0 ≤ linCombG v u j := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; rw [linCombG_def]; linarith
    calc linCombG v u j ^ (r + 1) * ((-1 : ℝ) ^ (n - (r + 1)) * (shiftedGkpSeq v u (n - (r +
      1))).coeff j)
        = linCombG v u j ^ r * (linCombG v u j *
            ((-1 : ℝ) ^ (n - (r + 1)) * (shiftedGkpSeq v u (n - (r + 1))).coeff j)) := by
              rw [pow_succ']; ring
      _ ≤ linCombG v u j ^ r * ((-1 : ℝ) ^ (n - r) * (shiftedGkpSeq v u (n - r)).coeff j) :=
            mul_le_mul_of_nonneg_left hstep (pow_nonneg hG r)
      _ ≤ _ := ih (by omega)

/-- For `|v| + u < 0`, `γ 0 = 1`, and `P(u + v - 2l) ≠ 0` for all `l`, eventually
`(gkpLinComb v u γ K n).signVariations = posFlipCount v u (charPoly γ K)`. -/
theorem eventually_signVariations_gkpLinComb_eq {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {K : ℕ}
    (hP : ∀ l : ℕ, (charPoly γ K).eval (u + v - 2 * (l : ℝ)) ≠ 0) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (gkpLinComb v u γ K n).signVariations = posFlipCount v u (charPoly γ K) := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  have hvu : v + u < 0 := by have := le_abs_self v; linarith
  let P := charPoly γ K; let Mγ : ℝ := ∑ r ∈ range K, |γ (r + 1)|
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge
    (max (((posFlipFinset v u P).sup id + 1 : ℕ) : ℝ) (2 * Mγ + 2 + u + v))
  have hJ₀_flips : ∀ l ∈ posFlipFinset v u P, l < J₀ := fun l hl ↦ by
    have hsup1' : (l : ℝ) ≤ ((posFlipFinset v u P).sup id : ℕ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := id) hl)
    have hsup2 : (((posFlipFinset v u P).sup id + 1 : ℕ) : ℝ) ≤ (J₀ : ℝ) :=
      le_trans (le_max_left _ _) hJ₀
    push_cast at hsup2
    exact_mod_cast (by linarith [hsup1', hsup2] : (l : ℝ) < (J₀ : ℝ))
  have hJ₀_G : ∀ j ≥ J₀, 2 * Mγ + 2 ≤ linCombG v u j := fun j hj ↦ by
    have := le_trans (le_max_right _ _) hJ₀; have : (J₀ : ℝ) ≤ j := Nat.cast_le.mpr hj
    rw [linCombG_def]; linarith
  have htail_pos : ∀ n ≥ K, ∀ j, J₀ ≤ j → j ≤ n →
      0 < (-1 : ℝ) ^ n * (gkpLinComb v u γ K n).coeff j := fun n hn j hj0 hjn ↦ by
    have ha0 := coeff_shiftedGkpSeq_signed_pos (v := v) (u := u) hu hvu hjn
    have hGM := hJ₀_G j hj0
    have hG2 : 2 ≤ linCombG v u j := by linarith [show 0 ≤ Mγ by positivity]
    rw [signed_coeff_gkpLinComb_eq_sum v u γ hn j, Finset.sum_range_succ']
    simp only [pow_zero, hγ0, one_mul, Nat.sub_zero, add_comm]
    have hsum_le : |∑ r ∈ range K, (-1 : ℝ) ^ (r + 1) * γ (r + 1) *
        ((-1 : ℝ) ^ (n - (r + 1)) * (shiftedGkpSeq v u (n - (r + 1))).coeff j)| ≤
        Mγ * (((-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j) / linCombG v u j) := by
      calc _ ≤ ∑ r ∈ range K, |(-1 : ℝ) ^ (r + 1) * γ (r + 1) *
            ((-1 : ℝ) ^ (n - (r + 1)) * (shiftedGkpSeq v u (n - (r + 1))).coeff j)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ range K, |γ (r + 1)| *
              (((-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j) / linCombG v u j) :=
                Finset.sum_le_sum fun r hr ↦ by
            have hrK : r < K := Finset.mem_range.mp hr
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have hnonneg_r : 0 ≤ (-1 : ℝ) ^ (n - (r + 1)) * (shiftedGkpSeq v u (n - (r +
              1))).coeff j := by
              by_cases hjnr : j ≤ n - (r + 1)
              · exact (coeff_shiftedGkpSeq_signed_pos (v := v) (u := u) hu hvu hjnr).le
              · rw [coeff_eq_zero_of_natDegree_lt
                  (lt_of_le_of_lt (natDegree_shiftedGkpSeq_le v u (n - (r +
                    1))) (Nat.not_le.mp hjnr)), mul_zero]
            rw [abs_of_nonneg hnonneg_r, le_div_iff₀ (linCombG_pos h j)]
            calc _ ≤ ((-1 : ℝ) ^ (n - (r + 1)) * (shiftedGkpSeq v u (n - (r + 1))).coeff j) *
                    linCombG v u j ^ (r + 1) :=
                  mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith) (by omega)) hnonneg_r
              _ ≤ (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j := by
                  rw [mul_comm]; exact shiftedGkpSeq_signed_coeff_pow_le hu hvu (by omega) j
        _ = _ := by rw [← Finset.sum_mul]
    have habs := abs_le.mp hsum_le
    have hmul_lt : Mγ * (((-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j) / linCombG v u j) <
        (-1 : ℝ) ^ n * (shiftedGkpSeq v u n).coeff j := by
      rw [mul_div_assoc', div_lt_iff₀ (linCombG_pos h j)]; nlinarith
    linarith [habs.1]
  have htau_ev : ∀ᶠ n : ℕ in Filter.atTop, ∀ j ∈ range (J₀ + 1), 0 < linCombTau v u γ K j n := by
    rw [Finset.eventually_all]; intro j _
    exact (tendsto_linCombTau h hP j).eventually (Ioi_mem_nhds zero_lt_one)
  refine ((Filter.eventually_ge_atTop (max K J₀)).and htau_ev).mono fun n ⟨hn_ge, htau_n⟩ ↦ ?_
  have hnK : K ≤ n := le_trans (le_max_left _ _) hn_ge
  have hnJ : J₀ ≤ n := le_trans (le_max_right _ _) hn_ge
  let q := gkpLinComb v u γ K n
  have hq_ne : q ≠ 0 := gkpLinComb_ne_zero_of_abs_add_lt (γ := γ) h (by rw [hγ0]; exact one_ne_zero)
    hnK
  let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ n * q.coeff j
  have hc_sign_small : ∀ j ≤ J₀, 0 < c j * linCombF v u γ K j := fun j hj ↦ by
    have htau := htau_n j (Finset.mem_range.mpr (by omega))
    have hF2 := sq_pos_of_ne_zero (linCombF_ne_zero h hP j)
    have hGpow := pow_pos (linCombG_pos h j) (n - K)
    have hprod : c j * linCombF v u γ K j =
        linCombTau v u γ K j n * (linCombF v u γ K j ^ 2 * linCombG v u j ^ (n - K)) := by
      dsimp only [c, q]; rw [linCombTau_def]
      field_simp [linCombF_ne_zero h hP j, hGpow.ne']
    rw [hprod]; exact mul_pos htau (mul_pos hF2 hGpow)
  have hc_ne : ∀ j ≤ n, c j ≠ 0 := fun j hjn ↦
    if hle : j ≤ J₀ then left_ne_zero_of_mul (hc_sign_small j hle).ne'
    else (htail_pos n hnK j (by omega) hjn).ne'
  have hdeg_n : q.natDegree = n :=
    natDegree_gkpLinComb_of_abs_add_lt (γ := γ) h (by rw [hγ0]; exact one_ne_zero) hnK
  have hsv_c : q.signVariations = ((List.range (n + 1)).map c).signVariations := by
    rw [Polynomial.signVariations_eq_signVariations_map_coeff hq_ne, hdeg_n]
    have hmap : ((List.range (n + 1)).map q.coeff).map ((-1 : ℝ) ^ n * ·) =
        (List.range (n + 1)).map c := by rw [List.map_map]; rfl
    rw [← hmap, List.signVariations_map_mul_left _ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0))]
  have hsign_mul_iff : ∀ a b : ℝ, SignType.sign a * SignType.sign b = -1 ↔ a * b < 0 := fun a b ↦ by
    rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
    · exact ⟨fun h ↦ by rw [sign_neg ha, sign_neg hb] at h; exact absurd h (by decide),
        fun h ↦ absurd h (mul_pos_of_neg_of_neg ha hb).not_gt⟩
    · simp
    · simp [sign_neg ha, sign_pos hb, mul_neg_of_neg_of_pos ha hb]
    · simp
    · simp
    · simp
    · simp [sign_pos ha, sign_neg hb, mul_neg_of_pos_of_neg ha hb]
    · simp
    · exact ⟨fun h ↦ by rw [sign_pos ha, sign_pos hb] at h; exact absurd h (by decide),
        fun h ↦ absurd h (mul_pos ha hb).not_gt⟩
  have hsc_tail : ∀ (d m : ℕ), J₀ ≤ m → m + d ≤ n →
      List.signVariations ((List.range' m (d + 1)).map c) = 0 := by
    intro d; induction d with
    | zero => intro m _ _; simp
    | succ d ih =>
      intro m hm hmd
      rw [List.range'_succ, List.map_cons, List.signVariations_cons, List.range'_succ,
        List.map_cons,
        List.firstSign_cons_of_ne_zero _ (htail_pos n hnK (m + 1) (by omega) (by omega)).ne',
        sign_pos (htail_pos n hnK m hm (by omega)),
        sign_pos (htail_pos n hnK (m + 1) (by omega) (by omega)), mul_one]
      simpa [List.range'_succ, List.map_cons] using ih (m + 1) (by omega) (by omega)
  classical
  have hsc_init : ∀ m : ℕ, m ≤ J₀ →
      List.signVariations ((List.range (m + 1)).map c) =
        ((range m).filter (posFlipPred v u P)).card := by
    intro m hm; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.signVariations_append,
        List.signVariations_singleton, add_zero, ih (by omega), List.firstSign_singleton,
        List.range_succ, List.map_append, List.map_singleton, List.lastSign_append,
        List.lastSign_singleton,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (sign_ne_zero.mpr (hc_ne m (by omega))))]
      rw [Finset.range_add_one, Finset.filter_insert]
      have hiff : c m * c (m + 1) < 0 ↔ posFlipPred v u P m := by
        have h1 := hc_sign_small m (by omega); have h2 := hc_sign_small (m + 1) hm
        have hF_iff : linCombF v u γ K m * linCombF v u γ K (m + 1) < 0 ↔ posFlipPred v u P m := by
          dsimp only [P]; rw [linCombF_def, linCombF_def, posFlipPred_def]
          have hpos_ch := mul_pos (ringChoose_neg_sub_one_pos hu m)
            (ringChoose_neg_sub_one_pos hu (m + 1))
          have hpow : (-1 : ℝ) ^ K * (-1 : ℝ) ^ K = 1 := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
          rw [show u + v - 2 * ((m + 1 : ℕ) : ℝ) = u + v - 2 * (m : ℝ) - 2 by push_cast; ring]
          have hprod : ((-1 : ℝ) ^ K * Ring.choose (-u + (m : ℝ) - 1) m *
                (charPoly γ K).eval (u + v - 2 * (m : ℝ))) *
              ((-1 : ℝ) ^ K * Ring.choose (-u + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) *
                (charPoly γ K).eval (u + v - 2 * (m : ℝ) - 2)) =
              (Ring.choose (-u + (m : ℝ) - 1) m * Ring.choose (-u + ((m + 1 : ℕ) : ℝ) - 1) (m +
                1)) *
              ((charPoly γ K).eval (u + v - 2 * (m : ℝ)) *
                (charPoly γ K).eval (u + v - 2 * (m : ℝ) - 2)) := by
            linear_combination
              (Ring.choose (-u + (m : ℝ) - 1) m * Ring.choose (-u + ((m + 1 : ℕ) : ℝ) - 1) (m + 1) *
                (charPoly γ K).eval (u + v - 2 * (m : ℝ)) *
                (charPoly γ K).eval (u + v - 2 * (m : ℝ) - 2)) * hpow
          rw [hprod]; exact ⟨fun hlt ↦ neg_of_mul_neg_right hlt hpos_ch.le, fun hlt ↦
            mul_neg_of_pos_of_neg hpos_ch hlt⟩
        rw [← hF_iff]
        have hF1 := sq_pos_of_ne_zero (linCombF_ne_zero h hP m)
        have hF2 := sq_pos_of_ne_zero (linCombF_ne_zero h hP (m + 1))
        have hid : (c m * linCombF v u γ K m) * (c (m + 1) * linCombF v u γ K (m + 1)) =
            (c m * c (m + 1)) * (linCombF v u γ K m * linCombF v u γ K (m + 1)) := by ring
        exact ⟨fun hlt ↦ by nlinarith, fun hlt ↦ by nlinarith⟩
      have hiff_s : SignType.sign (c m) * SignType.sign (c (m + 1)) = -1 ↔ posFlipPred v u P m :=
        (hsign_mul_iff _ _).trans hiff
      by_cases hcm : SignType.sign (c m) * SignType.sign (c (m + 1)) = -1
      · have hpm : posFlipPred v u P m := hiff_s.mp hcm
        simp [hcm, hpm, add_comm]
      · have hpm : ¬ posFlipPred v u P m := fun hp ↦ hcm (hiff_s.mpr hp)
        simp [hcm, hpm]
  have hrange_split :
      List.range (n + 1) = List.range (J₀ + 1) ++ List.range' (J₀ + 1) (n - J₀) := by
    rw [show n + 1 = J₀ + 1 + (n - J₀) by omega,
      List.range_eq_range', List.range_eq_range', ← List.range'_append]
    simp only [zero_add, one_mul]
  rw [hsv_c, hrange_split, List.map_append, List.signVariations_append]
  have hjoin : (if List.lastSign ((List.range (J₀ + 1)).map c) *
        List.firstSign ((List.range' (J₀ + 1) (n - J₀)).map c) = -1 then 1 else 0) = 0 ∧
      List.signVariations ((List.range' (J₀ + 1) (n - J₀)).map c) = 0 := by
    rcases eq_or_lt_of_le hnJ with rfl | hltJ
    · simp
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show J₀ + 1 ≤ n by omega)
      have hnd : n - J₀ = d + 1 := by omega
      rw [hnd]
      refine ⟨?_, hsc_tail d (J₀ + 1) (by omega) (by omega)⟩
      rw [List.range_succ, List.map_append, List.map_singleton, List.lastSign_append,
        List.lastSign_singleton,
        ite_eq_right_iff.mpr
          (fun h ↦ absurd h (sign_ne_zero.mpr (htail_pos n hnK J₀ le_rfl hnJ).ne')),
        List.range'_succ, List.map_cons,
        List.firstSign_cons_of_ne_zero _ (htail_pos n hnK (J₀ + 1) (by omega) (by omega)).ne',
        sign_pos (htail_pos n hnK J₀ le_rfl hnJ),
        sign_pos (htail_pos n hnK (J₀ + 1) (by omega) (by omega)), mul_one]
      simp
  rw [hjoin.1, hjoin.2, add_zero, add_zero, hsc_init J₀ le_rfl]
  congr 1; refine Finset.ext fun l ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_range, mem_posFlipFinset_iff]
  exact ⟨fun ⟨_, hl⟩ ↦ hl, fun hl ↦ ⟨hJ₀_flips l (mem_posFlipFinset_iff.mpr hl), hl⟩⟩

private lemma complex_sub_ofReal_norm_sq (v u : ℝ) (r : ℂ) (j : ℕ) (d : ℝ) :
    ‖((u + v - 2 * ((j : ℝ) + d) : ℝ) : ℂ) - r‖ ^ 2 =
      (u + v - 2 * (j : ℝ) - r.re - 2 * d) ^ 2 + r.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_sub]; ring

private lemma eventually_complex_dist_logConcave (v u : ℝ) (r : ℂ) :
    ∀ᶠ j : ℕ in Filter.atTop,
      ‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖ *
        ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖ ≤
      ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r‖ ^ 2 := by
  obtain ⟨B, hB⟩ := exists_nat_ge (|u + v - r.re| + |r.im| + 4)
  refine (Filter.eventually_ge_atTop (max B 1)).mono fun j hj ↦ ?_
  have hjB : (B : ℝ) ≤ j := Nat.cast_le.mpr (le_trans (le_max_left _ _) hj)
  have hj1 : 1 ≤ j := le_trans (le_max_right _ _) hj
  set t : ℝ := u + v - 2 * (j : ℝ) - r.re
  have ht_big : |r.im| + 4 ≤ |t| := by
    have htri := abs_sub_abs_le_abs_sub (2 * (j : ℝ)) (u + v - r.re)
    rw [abs_of_pos (by positivity : 0 < 2 * (j : ℝ))] at htri
    rw [show |t| = |2 * (j : ℝ) - (u + v - r.re)| by
      rw [← abs_neg]; congr 1; dsimp only [t]; ring]
    linarith
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Nat.cast_sub hj1]
  have hns1 : ‖((u + v - 2 * ((j : ℝ) - 1) : ℝ) : ℂ) - r‖ ^ 2 =
      (u + v - 2 * (j : ℝ) - r.re - 2 * (-1)) ^ 2 + r.im ^ 2 := by
    simpa [sub_eq_add_neg] using complex_sub_ofReal_norm_sq v u r j (-1)
  have hns2 : ‖((u + v - 2 * ((j : ℝ) + 1) : ℝ) : ℂ) - r‖ ^ 2 =
      (u + v - 2 * (j : ℝ) - r.re - 2 * 1) ^ 2 + r.im ^ 2 := by
    simpa using complex_sub_ofReal_norm_sq v u r j 1
  have hns0 : ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r‖ ^ 2 =
      (u + v - 2 * (j : ℝ) - r.re - 2 * 0) ^ 2 + r.im ^ 2 := by
    simpa using complex_sub_ofReal_norm_sq v u r j 0
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_one, Nat.cast_add, Nat.cast_one] at hns1 hns2 hns0 ⊢
  rw [hns1, hns2, hns0]
  have : r.im ^ 2 + 2 ≤ t ^ 2 := by
    have := sq_abs r.im; have := sq_abs t
    nlinarith [abs_nonneg r.im]
  dsimp only [t] at this ⊢; nlinarith

private lemma eventually_choose_complex_dist_logConcave {v u : ℝ} (hu : u < 0) (r₀ : ℂ) :
    ∀ᶠ j : ℕ in Filter.atTop,
      Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
        Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
        (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
          ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) ≤
      Ring.choose (-u + (j : ℝ) - 1) j ^ 2 *
        ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ ^ 2 := by
  have hstep : ∀ᶠ j : ℕ in Filter.atTop,
      ((j : ℝ) * (-u + (j : ℝ))) *
        (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
          ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) ≤
      ((-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)) *
        ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ ^ 2 := by
    by_cases hu1 : 0 ≤ -1 - u
    · refine ((Filter.eventually_ge_atTop 2).and
        (eventually_complex_dist_logConcave v u r₀)).mono fun j ⟨hj2, hR0⟩ ↦ ?_
      have hj1 : 1 ≤ j := by omega
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h1j : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
      have hAB_le : (j : ℝ) * (-u + (j : ℝ)) ≤
          (-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1) := by
        rw [Nat.cast_sub hj1]; push_cast
        have hdiff : (-u + ((j : ℝ) - 1)) * ((j : ℝ) + 1) -
            (j : ℝ) * (-u + (j : ℝ)) = -1 - u := by ring
        linarith [hdiff, hu1]
      have hnonneg_B : 0 ≤ (-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1) := by
        rw [Nat.cast_sub hj1]; push_cast; nlinarith
      exact mul_le_mul hAB_le hR0 (by positivity) hnonneg_B
    · push Not at hu1
      let δ : ℝ := min (1 / 10) (-u / 10)
      have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ1 : δ ≤ 1 / 10 := min_le_left _ _
      have hδ2 : δ ≤ -u / 10 := min_le_right _ _
      obtain ⟨B, hB⟩ := exists_nat_ge
        ((|u + v - r₀.re| + 3 * (-u) + |r₀.im| + 80) / δ + 10)
      refine (Filter.eventually_ge_atTop (max B 2)).mono fun j hj ↦ ?_
      have hjB : (B : ℝ) ≤ j := Nat.cast_le.mpr (le_trans (le_max_left _ _) hj)
      have hj2 : 2 ≤ j := le_trans (le_max_right _ _) hj
      have hj1 : 1 ≤ j := by omega
      have hj_pos : (0 : ℝ) < j := by positivity
      have h1j : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
      have hδj : |u + v - r₀.re| + 3 * (-u) + |r₀.im| + 80 ≤ δ * (j : ℝ) := by
        have hb1 : (|u + v - r₀.re| + 3 * (-u) + |r₀.im| + 80) / δ ≤ (j : ℝ) := by linarith
        rw [div_le_iff₀ hδ0] at hb1; linarith [mul_comm δ (j : ℝ)]
      set t : ℝ := u + v - 2 * (j : ℝ) - r₀.re
      set y : ℝ := r₀.im
      have ht_hi : |t| ≤ (2 + δ) * (j : ℝ) := by
        have habs_t : |t| ≤ 2 * (j : ℝ) + |u + v - r₀.re| := by
          have heq : t = -(2 * (j : ℝ)) + (u + v - r₀.re) := by dsimp only [t]; ring
          rw [heq]
          exact (abs_add_le _ _).trans (by rw [abs_neg, abs_of_pos (by positivity)])
        linarith [habs_t, hδj, abs_nonneg y]
      have ht_lo : (2 - δ) * (j : ℝ) ≤ |t| := by
        have htri := abs_sub_abs_le_abs_sub (2 * (j : ℝ)) (u + v - r₀.re)
        rw [abs_of_pos (by positivity : 0 < 2 * (j : ℝ))] at htri
        have heq : |t| = |2 * (j : ℝ) - (u + v - r₀.re)| := by
          rw [← abs_neg]; congr 1; dsimp only [t]; ring
        rw [heq]; linarith [htri, hδj, abs_nonneg y]
      have ht2_lo : (4 - 4 * δ) * (j : ℝ) ^ 2 ≤ t ^ 2 := by
        have hsq : ((2 - δ) * (j : ℝ)) ^ 2 ≤ |t| ^ 2 :=
          pow_le_pow_left₀ (by nlinarith) ht_lo 2
        rw [sq_abs] at hsq; nlinarith [sq_nonneg (δ * (j : ℝ))]
      have hty2_hi : t ^ 2 + y ^ 2 ≤ (4 + 5 * δ) * (j : ℝ) ^ 2 := by
        have hsq : |t| ^ 2 ≤ ((2 + δ) * (j : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) ht_hi 2
        rw [sq_abs] at hsq
        have hy_le : |y| ≤ δ * (j : ℝ) := by dsimp only [y]; linarith [abs_nonneg (u + v - r₀.re)]
        have hy2 : y ^ 2 ≤ (δ * (j : ℝ)) ^ 2 := by
          rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
        nlinarith [sq_nonneg (δ * (j : ℝ))]
      have hty4_hi : (t ^ 2 + y ^ 2) ^ 2 ≤ (16 + 50 * δ) * (j : ℝ) ^ 4 := by
        have h0 : 0 ≤ t ^ 2 + y ^ 2 := by positivity
        have hδsq : 25 * δ ^ 2 ≤ 10 * δ := by nlinarith
        have hj4 : 0 ≤ (j : ℝ) ^ 4 := by positivity
        calc (t ^ 2 + y ^ 2) ^ 2 ≤ ((4 + 5 * δ) * (j : ℝ) ^ 2) ^ 2 :=
              pow_le_pow_left₀ h0 hty2_hi 2
          _ = (16 + 40 * δ + 25 * δ ^ 2) * (j : ℝ) ^ 4 := by ring
          _ ≤ (16 + 50 * δ) * (j : ℝ) ^ 4 := by linarith [mul_le_mul_of_nonneg_right hδsq hj4]
      have hnonneg_L : 0 ≤ ((j : ℝ) * (-u + (j : ℝ))) *
          (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) := by
        have : 0 ≤ (j : ℝ) * (-u + (j : ℝ)) := by nlinarith
        positivity
      have hnonneg_R : 0 ≤ ((-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)) *
          ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ ^ 2 := by
        have : 0 ≤ -u + ((j - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hj1]; push_cast; linarith
        positivity
      rw [← sq_le_sq₀ hnonneg_L hnonneg_R, mul_pow, mul_pow, Nat.cast_sub hj1]
      have hns1 : ‖((u + v - 2 * ((j : ℝ) - 1) : ℝ) : ℂ) - r₀‖ ^ 2 =
          (t + 2) ^ 2 + y ^ 2 := by
        have := complex_sub_ofReal_norm_sq v u r₀ j (-1)
        simp only [sub_eq_add_neg] at this ⊢; convert this using 2; dsimp only [t, y]; ring
      have hns2 : ‖((u + v - 2 * ((j : ℝ) + 1) : ℝ) : ℂ) - r₀‖ ^ 2 =
          (t - 2) ^ 2 + y ^ 2 := by
        have := complex_sub_ofReal_norm_sq v u r₀ j 1
        convert this using 2; dsimp only [t, y]; ring
      have hns0 : ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ ^ 2 = t ^ 2 + y ^ 2 := by
        have := complex_sub_ofReal_norm_sq v u r₀ j 0; dsimp only [t, y]; simpa using this
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_one, Nat.cast_add, Nat.cast_one] at hns1 hns2 hns0 ⊢
      rw [mul_pow, hns1, hns2, hns0]
      set A : ℝ := (j : ℝ) * (-u + (j : ℝ))
      set B_val : ℝ := (-u + ((j : ℝ) - 1)) * ((j : ℝ) + 1)
      have hB_diff : B_val ^ 2 - A ^ 2 =
          (-1 - u) * (2 * (j : ℝ) ^ 2 - 2 * u * (j : ℝ) - u - 1) := by
        dsimp only [A, B_val]; ring
      have hR_diff : ((t + 2) ^ 2 + y ^ 2) * ((t - 2) ^ 2 + y ^ 2) - (t ^ 2 + y ^ 2) ^ 2 =
          -(8 * t ^ 2 - 8 * y ^ 2 - 16) := by ring
      have hA_nonneg : 0 ≤ A := by dsimp only [A]; nlinarith only [hj_pos, hu]
      have hA2_lo : (j : ℝ) ^ 4 ≤ A ^ 2 := by
        have : (j : ℝ) ^ 2 ≤ A := by dsimp only [A]; nlinarith only [hj_pos, hu]
        calc (j : ℝ) ^ 4 = ((j : ℝ) ^ 2) ^ 2 := by ring
          _ ≤ A ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      have h80_le_δj : 80 ≤ δ * (j : ℝ) := by
        have h0_1 := abs_nonneg (u + v - r₀.re)
        have h0_2 := abs_nonneg y
        linarith only [hδj, h0_1, h0_2, hu]
      have hy2_small : 8 * y ^ 2 + 16 ≤ δ * (j : ℝ) ^ 2 := by
        have hy_le : |y| ≤ δ * (j : ℝ) := by
          have h0_1 := abs_nonneg (u + v - r₀.re)
          dsimp only [y]; linarith only [hδj, h0_1, hu]
        have hy2 : y ^ 2 ≤ (δ * (j : ℝ)) ^ 2 := by
          rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy_le 2
        have h8δ : 8 * δ ^ 2 ≤ (4 / 5 : ℝ) * δ := by nlinarith only [hδ0, hδ1]
        have h16 : (16 : ℝ) ≤ (1 / 5 : ℝ) * δ * (j : ℝ) ^ 2 := by
          have h16a : (16 : ℝ) ≤ (1 / 5 : ℝ) * (δ * (j : ℝ)) := by linarith only [h80_le_δj]
          have h16b : (1 / 5 : ℝ) * (δ * (j : ℝ)) ≤ (1 / 5 : ℝ) * (δ * (j : ℝ)) * (j : ℝ) :=
            le_mul_of_one_le_right (by positivity) h1j
          linarith only [h16a, h16b]
        calc 8 * y ^ 2 + 16 ≤ 8 * (δ * (j : ℝ)) ^ 2 + (1 / 5 : ℝ) * δ * (j : ℝ) ^ 2 := by
              linarith only [hy2, h16]
          _ = (8 * δ ^ 2 + (1 / 5 : ℝ) * δ) * (j : ℝ) ^ 2 := by ring
          _ ≤ δ * (j : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith only [h8δ]) (sq_nonneg _)
      have hpoly_hi : 2 * (j : ℝ) ^ 2 - 2 * u * (j : ℝ) - u - 1 ≤ (2 + δ) * (j : ℝ) ^ 2 := by
        have h0_1 := abs_nonneg (u + v - r₀.re)
        have h0_2 := abs_nonneg y
        have hu_le : 3 * (-u) + 80 ≤ δ * (j : ℝ) := by linarith only [hδj, h0_1, h0_2]
        have hmul_j : 3 * (-u) * (j : ℝ) + 80 * (j : ℝ) ≤ δ * (j : ℝ) ^ 2 := by
          calc 3 * (-u) * (j : ℝ) + 80 * (j : ℝ) = (3 * (-u) + 80) * (j : ℝ) := by ring
            _ ≤ (δ * (j : ℝ)) * (j : ℝ) := mul_le_mul_of_nonneg_right hu_le hj_pos.le
            _ = δ * (j : ℝ) ^ 2 := by ring
        have h80j : 80 ≤ 80 * (j : ℝ) := by linarith only [h1j]
        have h_id2 : (2 + δ) * (j : ℝ) ^ 2 - (2 * (j : ℝ) ^ 2 - 2 * u * (j : ℝ) - u - 1) =
            (δ * (j : ℝ) ^ 2 - 3 * (-u) * (j : ℝ) - 80 * (j : ℝ)) +
              (80 * (j : ℝ) - 80) + (-u) * ((j : ℝ) - 1) + 81 := by ring
        have hu_j1 : 0 ≤ (-u) * ((j : ℝ) - 1) :=
          mul_nonneg (by linarith only [hu]) (by linarith only [h1j])
        linarith only [h_id2, hmul_j, h80j, hu_j1]
      have h8t_lo : (32 - 33 * δ) * (j : ℝ) ^ 2 ≤ 8 * t ^ 2 - 8 * y ^ 2 - 16 := by
        linarith only [ht2_lo, hy2_small]
      have hmain_id : B_val ^ 2 * (t ^ 2 + y ^ 2) ^ 2 -
          A ^ 2 * (((t + 2) ^ 2 + y ^ 2) * ((t - 2) ^ 2 + y ^ 2)) =
          (B_val ^ 2 - A ^ 2) * (t ^ 2 + y ^ 2) ^ 2 +
            A ^ 2 * (8 * t ^ 2 - 8 * y ^ 2 - 16) := by
        linear_combination (t ^ 2 + y ^ 2) ^ 2 * hB_diff - A ^ 2 * hR_diff
      have ht1 : (-1 - u) * ((2 + δ) * (j : ℝ) ^ 2) * ((16 + 50 * δ) * (j : ℝ) ^ 4) ≤
          (B_val ^ 2 - A ^ 2) * (t ^ 2 + y ^ 2) ^ 2 := by
        rw [hB_diff]
        have h1a : (2 * (j : ℝ) ^ 2 - 2 * u * (j : ℝ) - u - 1) * (t ^ 2 + y ^ 2) ^ 2 ≤
            ((2 + δ) * (j : ℝ) ^ 2) * (t ^ 2 + y ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_right hpoly_hi (sq_nonneg _)
        have h1b : ((2 + δ) * (j : ℝ) ^ 2) * (t ^ 2 + y ^ 2) ^ 2 ≤
            ((2 + δ) * (j : ℝ) ^ 2) * ((16 + 50 * δ) * (j : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hty4_hi (mul_nonneg (by linarith only [hδ0]) (sq_nonneg _))
        have h1 := h1a.trans h1b
        have h2 := mul_le_mul_of_nonpos_left h1 hu1.le
        linarith only [h2]
      have ht2 : ((32 - 33 * δ) * (j : ℝ) ^ 2) * (j : ℝ) ^ 4 ≤
          A ^ 2 * (8 * t ^ 2 - 8 * y ^ 2 - 16) := by
        rw [mul_comm (A ^ 2)]
        have h32_nonneg : 0 ≤ (32 - 33 * δ) * (j : ℝ) ^ 2 :=
          mul_nonneg (by linarith only [hδ0, hδ1]) (sq_nonneg _)
        have h8t_nonneg : 0 ≤ 8 * t ^ 2 - 8 * y ^ 2 - 16 := by linarith only [h8t_lo, h32_nonneg]
        have hj4_nonneg : 0 ≤ (j : ℝ) ^ 4 := by positivity
        exact mul_le_mul h8t_lo hA2_lo hj4_nonneg h8t_nonneg
      have hcoeff_pos : 0 ≤ (-1 - u) * (2 + δ) * (16 + 50 * δ) + (32 - 33 * δ) := by
        have hid_c : (-1 - u) * (2 + δ) * (16 + 50 * δ) + (32 - 33 * δ) =
            ((-u) - 10 * δ) * (2 + δ) * (16 + 50 * δ) +
              (171 * δ + 1110 * δ ^ 2 + 500 * δ ^ 3) := by ring
        have h_u10 : 0 ≤ (-u) - 10 * δ := by linarith only [hδ2]
        have h_rem : 0 ≤ ((-u) - 10 * δ) * (2 + δ) * (16 + 50 * δ) +
            (171 * δ + 1110 * δ ^ 2 + 500 * δ ^ 3) := by positivity
        linarith only [hid_c, h_rem]
      have hj6 : 0 ≤ (j : ℝ) ^ 6 := by positivity
      have hsum_nonneg : 0 ≤ B_val ^ 2 * (t ^ 2 + y ^ 2) ^ 2 -
          A ^ 2 * (((t + 2) ^ 2 + y ^ 2) * ((t - 2) ^ 2 + y ^ 2)) := by
        have hcomb : ((-1 - u) * (2 + δ) * (16 + 50 * δ) + (32 - 33 * δ)) * (j : ℝ) ^ 6 =
            (-1 - u) * ((2 + δ) * (j : ℝ) ^ 2) * ((16 + 50 * δ) * (j : ℝ) ^ 4) +
            ((32 - 33 * δ) * (j : ℝ) ^ 2) * (j : ℝ) ^ 4 := by ring
        linarith only [hmain_id, ht1, ht2, hcomb, mul_nonneg hcoeff_pos hj6]
      linarith only [hsum_nonneg]
  refine ((Filter.eventually_ge_atTop 2).and hstep).mono fun j ⟨hj2, hst⟩ ↦ ?_
  have hj1 : 1 ≤ j := by omega
  have h1j : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hj1
  have hch1 : (j : ℝ) * Ring.choose (-u + (j : ℝ) - 1) j =
      (-u + ((j - 1 : ℕ) : ℝ)) * Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) := by
    have h := Ring.choose_add_smul_choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) 1
    simp only [Nat.choose_one_right, Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at h
    have hj_sub : j - 1 + 1 = j := by omega
    have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1]; simp
    rw [hj_sub] at h; rw [hj_cast] at h ⊢
    have harg : -u + ((j : ℝ) - 1) - 1 + 1 = -u + (j : ℝ) - 1 := by ring
    rw [harg] at h; linarith
  have hch2 : ((j : ℝ) + 1) * Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) =
      (-u + (j : ℝ)) * Ring.choose (-u + (j : ℝ) - 1) j := by
    have h := Ring.choose_add_smul_choose (-u + (j : ℝ) - 1) j 1
    simp only [Nat.choose_one_right, Nat.cast_one, nsmul_eq_mul, Ring.choose_one_right] at h
    push_cast at h
    have harg1 : -u + ((j + 1 : ℕ) : ℝ) - 1 = -u + (j : ℝ) := by push_cast; ring
    have harg2 : -u + (j : ℝ) - 1 + 1 = -u + (j : ℝ) := by ring
    rw [harg1]; rw [harg2] at h; exact h
  have hc_prod : Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
      Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
      ((-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)) =
      Ring.choose (-u + (j : ℝ) - 1) j ^ 2 * ((j : ℝ) * (-u + (j : ℝ))) := by
    linear_combination
      Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) * ((j : ℝ) + 1) * hch1.symm +
      Ring.choose (-u + (j : ℝ) - 1) j * (j : ℝ) * hch2
  have hden_pos : 0 < (-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1) := by
    rw [Nat.cast_sub hj1]; push_cast
    exact mul_pos (by linarith) (by linarith)
  refine le_of_mul_le_mul_right ?_ hden_pos
  have hlhs_eq : Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
      Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
      (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
        ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) *
      ((-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1)) =
      Ring.choose (-u + (j : ℝ) - 1) j ^ 2 *
        (((j : ℝ) * (-u + (j : ℝ))) *
          (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖)) := by
    calc Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
          Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
          (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) *
          ((-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1))
        = (Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
            Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
            ((-u + ((j - 1 : ℕ) : ℝ)) * ((j : ℝ) + 1))) *
          (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) := by ring
      _ = (Ring.choose (-u + (j : ℝ) - 1) j ^ 2 * ((j : ℝ) * (-u + (j : ℝ)))) *
          (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖) := by rw [hc_prod]
      _ = Ring.choose (-u + (j : ℝ) - 1) j ^ 2 *
            (((j : ℝ) * (-u + (j : ℝ))) *
              (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
                ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖)) := by ring
  rw [hlhs_eq]
  refine (mul_le_mul_of_nonneg_left hst (sq_nonneg _)).trans_eq ?_
  rw [mul_comm _ (‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ ^ 2), ← mul_assoc]

/-- For `K ≥ 1`, `|v| + u < 0`, and `γ 0 = 1`, the asymptotic weight `linCombF v u γ K` is
eventually log-concave in absolute value: `|F(j - 1) F(j + 1)| ≤ F(j)^2`. -/
theorem eventually_abs_logConcave_linCombF {v u : ℝ} (h : |v| + u < 0) {γ : ℕ → ℝ}
    (hγ0 : γ 0 = 1) {K : ℕ} (hK : 1 ≤ K) :
    ∀ᶠ j : ℕ in Filter.atTop,
      |linCombF v u γ K (j - 1) * linCombF v u γ K (j + 1)| ≤ linCombF v u γ K j ^ 2 := by
  have hu : u < 0 := by have := abs_nonneg v; linarith
  let P := charPoly γ K; let PC : ℂ[X] := P.map (algebraMap ℝ ℂ)
  have hγ0_ne : γ 0 ≠ 0 := by rw [hγ0]; exact one_ne_zero
  have hP_deg := natDegree_charPoly_of_ne_zero hγ0_ne K
  have hP_monic : P.Monic := by
    rw [Monic, leadingCoeff, hP_deg]; dsimp only [P]
    rw [charPoly_def, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single 0]
    · simp [hγ0]
    · intro r _ hr0; rw [ite_eq_right_iff.mpr (by omega)]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ K)) h0
  have hPC_monic := hP_monic.map (algebraMap ℝ ℂ); have hPC_splits := IsAlgClosed.splits PC
  have hPC_card : PC.roots.card = K := by
    rw [← hPC_splits.natDegree_eq_card_roots]; dsimp only [PC]
    rw [hP_monic.natDegree_map, hP_deg]
  have habs_P : ∀ x : ℝ, |P.eval x| = (PC.roots.map fun r ↦ ‖(x : ℂ) - r‖).prod := fun x ↦ by
    have hev : ((P.eval x : ℝ) : ℂ) = PC.eval (x : ℂ) := by
      dsimp only [PC]; rw [eval_map]
      induction P using Polynomial.induction_on' with
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial m a => simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, hev, hPC_splits.eq_prod_roots_of_monic hPC_monic,
      ← coe_evalRingHom, map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, coe_evalRingHom, eval_sub, eval_X, eval_C]
    induction PC.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have hs_ne : (s.map fun x ↦ X - C x).prod ≠ 0 :=
        Multiset.prod_ne_zero (by simp [X_sub_C_ne_zero])
      conv_rhs =>
        rw [Multiset.map_cons, Multiset.prod_cons,
          Polynomial.roots_mul (mul_ne_zero (X_sub_C_ne_zero a) hs_ne),
          Polynomial.roots_X_sub_C, Multiset.singleton_add, Multiset.map_cons,
          Multiset.prod_cons]
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih]
  obtain ⟨r₀, hr₀⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < PC.roots.card)
  classical
  refine ((eventually_choose_complex_dist_logConcave (v := v) hu r₀).and
    ((Finset.eventually_all (PC.roots.erase r₀).toFinset).mpr
      fun r _ ↦ eventually_complex_dist_logConcave v u r)).mono
    fun j ⟨hch_j, hR_j⟩ ↦ ?_
  rw [linCombF_def, linCombF_def, linCombF_def]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, ← sq_abs, abs_mul, abs_mul,
    abs_pow, abs_neg, abs_one, one_pow, one_mul, one_mul, one_mul,
    abs_of_pos (ringChoose_neg_sub_one_pos hu (j - 1)),
    abs_of_pos (ringChoose_neg_sub_one_pos hu (j + 1)),
    abs_of_pos (ringChoose_neg_sub_one_pos hu j), habs_P, habs_P, habs_P,
    ← Multiset.cons_erase hr₀, Multiset.map_cons, Multiset.prod_cons,
    Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons]
  have hprod_R : ((PC.roots.erase r₀).map fun r ↦
        ‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod *
      ((PC.roots.erase r₀).map fun r ↦
        ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod ≤
      (((PC.roots.erase r₀).map fun r ↦
        ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r‖).prod) ^ 2 := by
    rw [← Multiset.prod_map_mul, sq, ← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _
      (fun r _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun r hr ↦ by
        simpa [sq] using hR_j r (Multiset.mem_toFinset.mpr hr)
  have hnonneg_prod : 0 ≤ ((PC.roots.erase r₀).map fun r ↦
        ‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod *
      ((PC.roots.erase r₀).map fun r ↦
        ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod :=
    mul_nonneg
      (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
      (Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx; exact norm_nonneg _)
  calc Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
        (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
          ((PC.roots.erase r₀).map fun r ↦
            ‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod) *
        (Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
          (‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ((PC.roots.erase r₀).map fun r ↦
              ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod))
      = (Ring.choose (-u + ((j - 1 : ℕ) : ℝ) - 1) (j - 1) *
          Ring.choose (-u + ((j + 1 : ℕ) : ℝ) - 1) (j + 1) *
          (‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖ *
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r₀‖)) *
        (((PC.roots.erase r₀).map fun r ↦
            ‖((u + v - 2 * ((j - 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod *
          ((PC.roots.erase r₀).map fun r ↦
            ‖((u + v - 2 * ((j + 1 : ℕ) : ℝ) : ℝ) : ℂ) - r‖).prod) := by ring
    _ ≤ (Ring.choose (-u + (j : ℝ) - 1) j ^ 2 *
          ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ ^ 2) *
        (((PC.roots.erase r₀).map fun r ↦
          ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r‖).prod) ^ 2 :=
        mul_le_mul hch_j hprod_R hnonneg_prod (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    _ = (Ring.choose (-u + (j : ℝ) - 1) j *
          (‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r₀‖ *
            ((PC.roots.erase r₀).map fun r ↦
              ‖((u + v - 2 * (j : ℝ) : ℝ) : ℂ) - r‖).prod)) ^ 2 := by ring

end DescartesAndCoefficientBounds

end Papers.arxiv_2607_06578
