/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Dittrich, Oliver Potocki, Philipp
   Grohs, "The Information-Theoretic Benefit of Shared Representations under Orthogonality
   Constraints", arXiv:2606.16028 (v1), https://arxiv.org/abs/2606.16028v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16028.MinimaxGap

import all Papers.arxiv_2606_16028.Defs
import all Papers.arxiv_2606_16028.Basis
import all Papers.arxiv_2606_16028.MinimaxGap
import Mathlib.Tactic.Positivity

/-!
# Pointwise Multitask Approximation Gap (`thm:approximation_gap`)

Formalizes the pointwise distortion gaps on the power-of-two branch `N / M = 2 ^ K - 2 ^ L` (both
cleared-denominator multiplicative and nonzero-denominator quotient forms) and the universal
existential pointwise gap (`thm:approximation_gap`). Positivity of minimax joint distortion, the
zero-pointwise-error witness (`M = 2`, `n = ![2, 2]`, `N = 4`), and the minimax ratio theorems
live in `MinimaxGap.lean`.

## Main results

* `Papers.arxiv_2606_16028.thm_approximation_gap_pointwise_mul`,
  `Papers.arxiv_2606_16028.thm_approximation_gap_pointwise_guarded`: power-of-two branch
  pointwise gaps.
* `Papers.arxiv_2606_16028.thm_approximation_gap_exists`: universal existential pointwise gap.

## References

* `main.tex` (`thm:approximation_gap`, lines 455–484, 1182–1233).
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set

/-! ### 1. Pointwise Gaps (`thm:approximation_gap` Pointwise Forms) -/

private lemma bddAbove_marginal_codec {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (j : Fin M) {B : ℕ}
    (c : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet (orthTargetClass M W hW) j) B) :
    BddAbove (Set.range fun g : marginalSet (orthTargetClass M W hW) j ↦
      ‖(g : Lp ℝ ⊤ unitMeasure) - c.apply g‖) := by
  have hfin := finite_range_decode c
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image hfin.toFinset (fun y ↦ ‖y‖)
    (by simpa [Set.Finite.toFinset_nonempty] using nonempty_range_decode c)
  refine ⟨Real.sqrt 3 + ‖y₀‖, ?_⟩; rintro _ ⟨⟨g, h, hh, rfl⟩, rfl⟩
  rcases mem_orthTargetClass_iff.mp hh with ⟨b, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_coordLp_le (orthTargetElem M W hW b) j).trans (norm_orthTargetElem_le W hW b))
    (hy₀ _ (hfin.mem_toFinset.mpr (c.apply_mem_range_decode _))))

private lemma pos_unitMeasure_of_lt_essSup {K k : ℕ} (hk : k < 2 ^ K) (f : ℝ → ℝ)
    (hb : ∀ x, |f x| ≤ (2 : ℝ) ^ (-(K : ℤ)))
    (hess : essSup f (dyadicMeasure K k) = (2 : ℝ) ^ (-(K : ℤ)))
    {a : ℝ} (ha : a < (2 : ℝ) ^ (-(K : ℤ))) :
    0 < unitMeasure ({y | a ≤ f y} ∩ dyadicU K k) := by
  have hT_pos : 0 < dyadicMeasure K k {y | a ≤ f y} := by
    by_contra h0
    have h0' : dyadicMeasure K k {y | a ≤ f y} = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hae_le : ∀ᵐ y ∂dyadicMeasure K k, f y ≤ a :=
      (ae_iff.mpr (by simpa using h0') : ∀ᵐ y ∂dyadicMeasure K k, ¬ (a ≤ f y)).mono
        fun _ hy ↦ (not_le.mp hy).le
    have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) (ae (dyadicMeasure K k)) f :=
      ⟨-((2 : ℝ) ^ (-(K : ℤ))), fun c hc ↦ by
        have hlo : ∀ᵐ y ∂dyadicMeasure K k, -((2 : ℝ) ^ (-(K : ℤ))) ≤ f y :=
          Filter.Eventually.of_forall fun y ↦ (abs_le.mp (hb y)).1
        rcases (hlo.and (Filter.eventually_map.mp hc)).exists with ⟨y, hy1, hy2⟩
        exact hy1.trans hy2⟩
    linarith [essSup_le_of_ae_le a hae_le hcobdd]
  have hsub := dyadicMeasure_le_unitMeasure hk ({y | a ≤ f y} ∩ dyadicU K k)
  rw [dyadicMeasure_def, Measure.restrict_apply' (measurableSet_dyadicU K k),
    Set.inter_assoc, Set.inter_self,
    ← Measure.restrict_apply' (measurableSet_dyadicU K k), ← dyadicMeasure_def] at hsub
  exact hT_pos.trans_le hsub

private abbrev GapMidPrefix (L K : ℕ) : Type := (r : Fin (K - L)) → Fin (2 ^ (L + r.val)) → Bool

private lemma gapMidPrefix_eq_of_val {L K : ℕ} (p : GapMidPrefix L K)
    {r₁ r₂ : Fin (K - L)} (hr : r₁.val = r₂.val)
    {m₁ : Fin (2 ^ (L + r₁.val))} {m₂ : Fin (2 ^ (L + r₂.val))} (hm : m₁.val = m₂.val) :
    p r₁ m₁ = p r₂ m₂ := by
  have : r₁ = r₂ := Fin.ext hr; subst this; exact congrArg (p r₁) (Fin.ext hm)

private def gapSeqOf {L K : ℕ} (hLK : L < K) (b : SignSeq) (p : GapMidPrefix L K) : SignSeq :=
  fun l m ↦ if hl : l < L then b l m
    else if hlK : l < K then
      p ⟨l - L, by omega⟩ (Fin.cast (by rw [Nat.add_sub_cancel' (not_lt.mp hl)]) m)
    else
      let mP := m.val / 2 ^ (l - (K - 1))
      let hmP : mP < 2 ^ (K - 1) := div_two_pow_sub_lt (by omega) m.isLt
      if (p ⟨K - 1 - L, by omega⟩
            ⟨mP, by rw [Nat.add_sub_cancel' (by omega : L ≤ K - 1)]; exact hmP⟩ ==
          b (K - 1) ⟨mP, hmP⟩) || ((m.val / 2 ^ (l - K)) % 2 == 0) then !(b l m) else b l m

private lemma gapSeqOf_lt {L K : ℕ} (hLK : L < K) (b : SignSeq) (p : GapMidPrefix L K)
    {l : ℕ} (hl : l < L) (m : Fin (2 ^ l)) : gapSeqOf hLK b p l m = b l m := by
  simp [gapSeqOf, hl]

private lemma gapSeqOf_mid {L K : ℕ} (hLK : L < K) (b : SignSeq) (p : GapMidPrefix L K)
    {l : ℕ} (hlL : L ≤ l) (hlK : l < K) (m : Fin (2 ^ l)) :
    gapSeqOf hLK b p l m =
      p ⟨l - L, by omega⟩ (Fin.cast (by rw [Nat.add_sub_cancel' hlL]) m) := by
  simp [gapSeqOf, not_lt.mpr hlL, hlK]

private lemma gapSeqOf_ge_flip {L K : ℕ} (hLK : L < K) (b : SignSeq) (p : GapMidPrefix L K)
    {l : ℕ} (hlK : K ≤ l) (m : Fin (2 ^ l))
    (hmP' : m.val / 2 ^ (l - (K - 1)) < 2 ^ (L + (K - 1 - L)))
    (hmP : m.val / 2 ^ (l - (K - 1)) < 2 ^ (K - 1))
    (hmatch : p ⟨K - 1 - L, by omega⟩ ⟨m.val / 2 ^ (l - (K - 1)), hmP'⟩ =
      b (K - 1) ⟨m.val / 2 ^ (l - (K - 1)), hmP⟩) :
    gapSeqOf hLK b p l m = !(b l m) := by
  have hnl : ¬ l < L := by omega
  have hnlK : ¬ l < K := by omega
  simp only [gapSeqOf, hnl, ↓reduceDIte, hnlK]
  have hbeq : (p ⟨K - 1 - L, by omega⟩ ⟨m.val / 2 ^ (l - (K - 1)),
      by rw [Nat.add_sub_cancel' (by omega : L ≤ K - 1)]; exact hmP⟩ ==
      b (K - 1) ⟨m.val / 2 ^ (l - (K - 1)), hmP⟩) = true := beq_iff_eq.mpr hmatch
  simp only [hbeq, Bool.true_or, ↓reduceIte]

private lemma gapSeqOf_ge_keep {L K : ℕ} (hLK : L < K) (b : SignSeq) (p : GapMidPrefix L K)
    {l : ℕ} (hlK : K ≤ l) (m : Fin (2 ^ l))
    (hmP' : m.val / 2 ^ (l - (K - 1)) < 2 ^ (L + (K - 1 - L)))
    (hmP : m.val / 2 ^ (l - (K - 1)) < 2 ^ (K - 1))
    (hne : p ⟨K - 1 - L, by omega⟩ ⟨m.val / 2 ^ (l - (K - 1)), hmP'⟩ ≠
      b (K - 1) ⟨m.val / 2 ^ (l - (K - 1)), hmP⟩)
    (hodd : (m.val / 2 ^ (l - K)) % 2 ≠ 0) :
    gapSeqOf hLK b p l m = b l m := by
  have hnl : ¬ l < L := by omega
  have hnlK : ¬ l < K := by omega
  simp only [gapSeqOf, hnl, ↓reduceDIte, hnlK]
  have hbeq : (p ⟨K - 1 - L, by omega⟩ ⟨m.val / 2 ^ (l - (K - 1)),
      by rw [Nat.add_sub_cancel' (by omega : L ≤ K - 1)]; exact hmP⟩ ==
      b (K - 1) ⟨m.val / 2 ^ (l - (K - 1)), hmP⟩) = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hne (beq_iff_eq.mp hc)
  have hmod : ((m.val / 2 ^ (l - K)) % 2 == 0) = false :=
    Bool.eq_false_iff.mpr fun hc ↦ hodd (beq_iff_eq.mp hc)
  simp only [hbeq, hmod, Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private def gapPStar (L K : ℕ) (b : SignSeq) : GapMidPrefix L K := fun r m ↦ b (L + r.val) m

private lemma gapSeqOf_dist_pStar {L K : ℕ} (hLK : L < K) (b : SignSeq) (p : GapMidPrefix L K) :
    2 * (2 : ℝ) ^ (-(K : ℤ)) ≤ ‖radHaarLp (gapSeqOf hLK b p) - radHaarLp b‖ := by
  classical
  by_cases hp : p = gapPStar L K b
  · subst hp
    have hdiff_eq : radHaarLp (gapSeqOf hLK b (gapPStar L K b)) - radHaarLp b =
        (-2 : ℝ) • (radHaarLp b - radHaarPartialLp K b) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (radHaarLp (gapSeqOf hLK b (gapPStar L K b))) (radHaarLp b),
        Lp.coeFn_smul (-2 : ℝ) (radHaarLp b - radHaarPartialLp K b),
        Lp.coeFn_sub (radHaarLp b) (radHaarPartialLp K b),
        radHaarLp_ae_eq (gapSeqOf hLK b (gapPStar L K b)), radHaarLp_ae_eq b,
        radHaarPartialLp_ae_eq K b] with y h1 h2 h3 hrb1 hrb2 hrp
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, hrb1, hrb2, hrp]
      have hpartK : waveletPartial K (gapSeqOf hLK b (gapPStar L K b)) y = waveletPartial K b y :=
        waveletPartial_congr (fun l hl m ↦ by
          by_cases hlL : l < L
          · exact gapSeqOf_lt hLK b _ hlL m
          · rw [gapSeqOf_mid hLK b _ (not_lt.mp hlL) hl m]
            exact signSeq_eq_of_val b (Nat.add_sub_cancel' (not_lt.mp hlL)) rfl) y
      have htail : waveletSeries (gapSeqOf hLK b (gapPStar L K b)) y -
            waveletPartial K (gapSeqOf hLK b (gapPStar L K b)) y =
          -(waveletSeries b y - waveletPartial K b y) := by
        rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_neg]
        refine tsum_congr fun r ↦ ?_
        rw [waveletLevel_def, waveletLevel_def, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hmP : m.val / 2 ^ (K + r - (K - 1)) < 2 ^ (K - 1) :=
          div_two_pow_sub_lt (by omega) m.isLt
        have hmP' : m.val / 2 ^ (K + r - (K - 1)) < 2 ^ (L + (K - 1 - L)) := by
          rw [Nat.add_sub_cancel' (by omega)]; exact hmP
        rw [gapSeqOf_ge_flip hLK b (gapPStar L K b) (by omega : K ≤ K + r) m hmP' hmP
          (signSeq_eq_of_val b (Nat.add_sub_cancel' (by omega : L ≤ K - 1)) rfl)]
        cases b (K + r) m <;> simp
      linarith
    have h0 : (0 : ℕ) < 2 ^ K := by positivity
    have hsub := norm_restrictDyadic_le h0 (radHaarLp b - radHaarPartialLp K b)
    rw [restrictDyadic_sub, norm_restrictDyadic_radHaar_sub_partial h0] at hsub
    rw [hdiff_eq, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]; linarith
  · have hex : ∃ r : ℕ, ∃ hr : r < K - L, p ⟨r, hr⟩ ≠ gapPStar L K b ⟨r, hr⟩ := by
      by_contra hall; push Not at hall; exact hp (funext fun ⟨r, hr⟩ ↦ hall r hr)
    set r₀ := Nat.find hex; rcases Nat.find_spec hex with ⟨hr₀, hp_ne⟩
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hp_ne; let l₀ := L + r₀
    have hpref : ∀ l < l₀, ∀ m, gapSeqOf hLK b p l m = b l m := fun l hl m ↦ by
      by_cases hlL : l < L
      · exact gapSeqOf_lt hLK b p hlL m
      · have heq_p :=
          not_not.mp fun hneq ↦ Nat.find_min hex (by omega : l - L < r₀) ⟨by omega, hneq⟩
        rw [gapSeqOf_mid hLK b p (not_lt.mp hlL) (by omega) m, heq_p]
        exact signSeq_eq_of_val b (Nat.add_sub_cancel' (not_lt.mp hlL)) rfl
    have hdiff_m : gapSeqOf hLK b p l₀ m₀ ≠ b l₀ m₀ := by
      rw [gapSeqOf_mid hLK b p (by omega : L ≤ l₀) (by omega : l₀ < K) m₀]
      intro hbeq
      have hm1 : p ⟨l₀ - L, by omega⟩
          (Fin.cast (by rw [Nat.add_sub_cancel' (by omega : L ≤ l₀)]) m₀) = p ⟨r₀, hr₀⟩ m₀ :=
        gapMidPrefix_eq_of_val p (by dsimp only [l₀]; exact Nat.add_sub_cancel_left L r₀) rfl
      exact hm₀ (hm1.symm.trans hbeq)
    have hpow_le : 2 * (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (-(l₀ : ℤ)) := by
      rw [show (2 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-((K - 1 : ℕ) : ℤ)) by
        rw [show -((K - 1 : ℕ) : ℤ) = 1 + -(K : ℤ) by omega, zpow_add₀ (by norm_num), zpow_one]]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact hpow_le.trans (radHaar_dist_ge_of_diff hpref hdiff_m)

private lemma gapSeqOf_dist_last_oriented {L K : ℕ} (hLK : L < K) (b : SignSeq)
    {p₁ p₂ : GapMidPrefix L K} (hpref : ∀ r : Fin (K - L), r.val < K - 1 - L → p₁ r = p₂ r)
    (m₀ : Fin (2 ^ (K - 1))) (hm₀' : m₀.val < 2 ^ (L + (K - 1 - L)))
    (hmatch : p₁ ⟨K - 1 - L, by omega⟩ ⟨m₀.val, hm₀'⟩ = b (K - 1) m₀)
    (hmiss : p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀.val, hm₀'⟩ = !(b (K - 1) m₀)) :
    4 * (2 : ℝ) ^ (-(K : ℤ)) ≤ ‖radHaarLp (gapSeqOf hLK b p₁) - radHaarLp (gapSeqOf hLK b p₂)‖ := by
  let s₀ := b (K - 1) m₀; let k := 2 * m₀.val + 1
  have hk_lt : k < 2 ^ K := by
    have hm₀_lt : m₀.val < 2 ^ (K - 1) := m₀.isLt
    rw [show K = (K - 1) + 1 by omega, pow_succ']; omega
  have hae : ((radHaarLp (gapSeqOf hLK b p₁) - radHaarLp (gapSeqOf hLK b p₂) :
      Lp ℝ ⊤ unitMeasure) : ℝ → ℝ) =ᵐ[unitMeasure]
      fun y ↦ waveletSeries (gapSeqOf hLK b p₁) y - waveletSeries (gapSeqOf hLK b p₂) y := by
    filter_upwards [Lp.coeFn_sub (radHaarLp (gapSeqOf hLK b p₁)) (radHaarLp (gapSeqOf hLK b p₂)),
      radHaarLp_ae_eq (gapSeqOf hLK b p₁), radHaarLp_ae_eq (gapSeqOf hLK b p₂)] with y h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  refine le_norm_lp_top_of_pos_ae_unit _ hae fun r hr ↦ ?_
  let T : Set ℝ := if s₀ then
    {y | r / 2 - (2 : ℝ) ^ (-(K : ℤ)) ≤ waveletSeries b y - waveletPartial K b y}
    else {y | r / 2 - (2 : ℝ) ^ (-(K : ℤ)) ≤ waveletPartial K b y - waveletSeries b y}
  have hT_unit : 0 < unitMeasure (T ∩ dyadicU K k) := by
    cases hs0 : s₀
    · simpa [T, hs0] using pos_unitMeasure_of_lt_essSup hk_lt
        (fun y ↦ waveletPartial K b y - waveletSeries b y)
        (fun y ↦ by rw [abs_sub_comm]; exact abs_waveletSeries_sub_waveletPartial_le K b y)
        (essSup_waveletPartial_sub_waveletSeries hk_lt b) (a := r / 2 - (2 : ℝ) ^ (-(K : ℤ)))
        (by linarith)
    · simpa [T, hs0] using pos_unitMeasure_of_lt_essSup hk_lt
        (fun y ↦ waveletSeries b y - waveletPartial K b y)
        (fun y ↦ abs_waveletSeries_sub_waveletPartial_le K b y)
        (essSup_waveletSeries_sub_waveletPartial hk_lt b) (a := r / 2 - (2 : ℝ) ^ (-(K : ℤ)))
        (by linarith)
  refine hT_unit.trans_le (measure_mono ?_); intro y ⟨hyT, hyU⟩
  change r ≤ |waveletSeries (gapSeqOf hLK b p₁) y - waveletSeries (gapSeqOf hLK b p₂) y|
  have hyKm1 : y ∈ dyadicU (K - 1) m₀.val := by
    have hsub := dyadicU_mul_add_subset (l₁ := K - 1) (l₂ := K) (i₁ := m₀.val) (t := 1)
      (by omega) (by rw [show K - (K - 1) = 1 by omega]; norm_num)
    have hk_eq : m₀.val * 2 ^ (K - (K - 1)) + 1 = k := by
      rw [show K - (K - 1) = 1 by omega, pow_one]; dsimp [k]; omega
    exact (hk_eq ▸ hsub) hyU
  have hpref_part : waveletPartial (K - 1) (gapSeqOf hLK b p₁) y =
      waveletPartial (K - 1) (gapSeqOf hLK b p₂) y := waveletPartial_congr (fun l hl m ↦ by
    by_cases hlL : l < L
    · rw [gapSeqOf_lt hLK b p₁ hlL, gapSeqOf_lt hLK b p₂ hlL]
    · have hLl := not_lt.mp hlL
      have hlK : l < K := lt_trans hl (Nat.sub_lt (by omega) zero_lt_one)
      have hrl : l - L < K - L := Nat.sub_lt_sub_right hLl hlK
      rw [gapSeqOf_mid hLK b p₁ hLl hlK, gapSeqOf_mid hLK b p₂ hLl hlK,
        hpref ⟨l - L, hrl⟩ (Nat.sub_lt_sub_right hLl hl)]) y
  have hlevK1 : waveletLevel (K - 1) (gapSeqOf hLK b p₁) y -
      waveletLevel (K - 1) (gapSeqOf hLK b p₂) y = -2 * signVal s₀ * (2 : ℝ) ^ (-(K : ℤ)) := by
    rw [waveletLevel_eq_single_on_dyadicU hyKm1, waveletLevel_eq_single_on_dyadicU hyKm1]
    have hy_r : y ∈ dyadicU ((K - 1) + 1) (2 * m₀.val + 1) := by
      rw [show (K - 1) + 1 = K by omega]; exact hyU
    have hp1 : p₁ ⟨(K - 1) - L, by omega⟩
        (Fin.cast (by rw [Nat.add_sub_cancel' (by omega : L ≤ K - 1)]) m₀) = b (K - 1) m₀ :=
      (gapMidPrefix_eq_of_val p₁ rfl rfl).trans hmatch
    have hp2 : p₂ ⟨(K - 1) - L, by omega⟩
        (Fin.cast (by rw [Nat.add_sub_cancel' (by omega : L ≤ K - 1)]) m₀) = !(b (K - 1) m₀) :=
      (gapMidPrefix_eq_of_val p₂ rfl rfl).trans hmiss
    rw [haarChild_on_right hy_r, show -(((K - 1 : ℕ) : ℤ) + 1) = -(K : ℤ) by omega,
      gapSeqOf_mid hLK b p₁ (by omega) (by omega), gapSeqOf_mid hLK b p₂ (by omega) (by omega),
      hp1, hp2]
    dsimp only [s₀]; cases b (K - 1) m₀ <;> simp <;> ring
  have htail : (waveletSeries (gapSeqOf hLK b p₁) y - waveletPartial K (gapSeqOf hLK b p₁) y) -
      (waveletSeries (gapSeqOf hLK b p₂) y - waveletPartial K (gapSeqOf hLK b p₂) y) =
      -2 * (waveletSeries b y - waveletPartial K b y) := by
    rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial,
      waveletSeries_sub_waveletPartial]
    have hs1 : Summable (fun r ↦ waveletLevel (K + r) (gapSeqOf hLK b p₁) y) :=
      (summable_waveletLevel _ y).comp_injective fun _ _ h ↦ Nat.add_left_cancel h
    have hs2 : Summable (fun r ↦ waveletLevel (K + r) (gapSeqOf hLK b p₂) y) :=
      (summable_waveletLevel _ y).comp_injective fun _ _ h ↦ Nat.add_left_cancel h
    rw [← hs1.tsum_sub hs2, ← tsum_mul_left]; refine tsum_congr fun j ↦ ?_
    by_cases hexm : ∃ m : Fin (2 ^ (K + j)), y ∈ dyadicU (K + j) m.val
    · rcases hexm with ⟨m, hym⟩
      rw [waveletLevel_eq_single_on_dyadicU hym, waveletLevel_eq_single_on_dyadicU hym,
        waveletLevel_eq_single_on_dyadicU hym]
      have hjK : m.val / 2 ^ (K + j - K) = k := by
        by_contra hne_k
        exact Set.disjoint_left.mp (dyadicU_disjoint hne_k)
          (mem_dyadicU_div_of_le (by omega) hym).2 hyU
      have hmP : m.val / 2 ^ (K + j - (K - 1)) = m₀.val := by
        by_contra hne_m
        exact Set.disjoint_left.mp (dyadicU_disjoint hne_m)
          (mem_dyadicU_div_of_le (by omega) hym).2 hyKm1
      have hmP_lt := div_two_pow_sub_lt (by omega : K - 1 ≤ K + j) m.isLt
      have hmP'_lt : m.val / 2 ^ (K + j - (K - 1)) < 2 ^ (L + (K - 1 - L)) := by
        rw [Nat.add_sub_cancel' (by omega)]; exact hmP_lt
      have hb_eq : b (K - 1) m₀ = b (K - 1) ⟨m.val / 2 ^ (K + j - (K - 1)), hmP_lt⟩ :=
        congrArg (b (K - 1)) (Fin.ext hmP.symm)
      have hp1_eq : p₁ ⟨K - 1 - L, by omega⟩
          ⟨m.val / 2 ^ (K + j - (K - 1)), hmP'_lt⟩ =
          b (K - 1) ⟨m.val / 2 ^ (K + j - (K - 1)), hmP_lt⟩ := by
        rw [gapMidPrefix_eq_of_val p₁ rfl hmP (m₂ := ⟨m₀.val, hm₀'⟩), hmatch, hb_eq]
      have hp2_ne : p₂ ⟨K - 1 - L, by omega⟩ ⟨m.val / 2 ^ (K + j - (K - 1)), hmP'_lt⟩ ≠
          b (K - 1) ⟨m.val / 2 ^ (K + j - (K - 1)), hmP_lt⟩ := by
        rw [gapMidPrefix_eq_of_val p₂ rfl hmP (m₂ := ⟨m₀.val, hm₀'⟩), hmiss, ← hb_eq]
        cases b (K - 1) m₀ <;> simp
      have hodd : (m.val / 2 ^ (K + j - K)) % 2 ≠ 0 := by rw [hjK]; dsimp [k]; omega
      rw [gapSeqOf_ge_flip hLK b p₁ (by omega) m hmP'_lt hmP_lt hp1_eq,
        gapSeqOf_ge_keep hLK b p₂ (by omega) m hmP'_lt hmP_lt hp2_ne hodd]
      cases b (K + j) m <;> simp <;> ring
    · push Not at hexm
      have h0b : ∀ b' : SignSeq, waveletLevel (K + j) b' y = 0 := fun b' ↦ by
        rw [waveletLevel_def]; exact Finset.sum_eq_zero fun m _ ↦ by
          rw [haarChild_eq_zero_of_notMem (hexm m), mul_zero]
      rw [h0b, h0b, h0b]; ring
  have hsucc (b' : SignSeq) : waveletPartial K b' y =
      waveletPartial (K - 1) b' y + waveletLevel (K - 1) b' y := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    rw [waveletPartial_succ]
  have hser_eq : waveletSeries (gapSeqOf hLK b p₁) y - waveletSeries (gapSeqOf hLK b p₂) y =
      -2 * (signVal s₀ * (2 : ℝ) ^ (-(K : ℤ)) + (waveletSeries b y - waveletPartial K b y)) := by
    have hpartK : waveletPartial K (gapSeqOf hLK b p₁) y -
        waveletPartial K (gapSeqOf hLK b p₂) y = -2 * signVal s₀ * (2 : ℝ) ^ (-(K : ℤ)) := by
      rw [hsucc, hsucc]; linarith [hpref_part, hlevK1]
    linarith [hpartK, htail]
  rw [hser_eq]; cases hs0 : s₀
  · simp only [T, hs0, ↓reduceIte, Bool.false_eq_true, mem_ofPred_eq] at hyT; rw [signVal_false]
    exact (by linarith : r ≤ -2 * (-1 * (2 : ℝ) ^ (-(K : ℤ)) +
      (waveletSeries b y - waveletPartial K b y))).trans (le_abs_self _)
  · simp only [T, hs0, ↓reduceIte, mem_ofPred_eq] at hyT; rw [signVal_true]
    exact (by linarith : r ≤ -(-2 * (1 * (2 : ℝ) ^ (-(K : ℤ)) +
      (waveletSeries b y - waveletPartial K b y)))).trans (neg_le_abs _)

private lemma gapSeqOf_dist_pair {L K : ℕ} (hLK : L < K) (b : SignSeq)
    {p₁ p₂ : GapMidPrefix L K} (hne : p₁ ≠ p₂) :
    2 * (2 : ℝ) ^ (-(K : ℤ)) < ‖radHaarLp (gapSeqOf hLK b p₁) - radHaarLp (gapSeqOf hLK b p₂)‖ := by
  classical
  have hex : ∃ r : ℕ, ∃ hr : r < K - L, p₁ ⟨r, hr⟩ ≠ p₂ ⟨r, hr⟩ := by
    by_contra hall; push Not at hall; exact hne (funext fun ⟨r, hr⟩ ↦ hall r hr)
  set r₀ := Nat.find hex; rcases Nat.find_spec hex with ⟨hr₀, hp_ne⟩
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hp_ne
  have hposK : (0 : ℝ) < (2 : ℝ) ^ (-(K : ℤ)) := by positivity
  by_cases hr₀_lt : r₀ < K - L - 1
  · let l₀ := L + r₀
    have hpref : ∀ l < l₀, ∀ m, gapSeqOf hLK b p₁ l m = gapSeqOf hLK b p₂ l m := fun l hl m ↦ by
      by_cases hlL : l < L
      · rw [gapSeqOf_lt hLK b p₁ hlL, gapSeqOf_lt hLK b p₂ hlL]
      · have heq_p :=
          not_not.mp fun hneq ↦ Nat.find_min hex (by omega : l - L < r₀) ⟨by omega, hneq⟩
        rw [gapSeqOf_mid hLK b p₁ (not_lt.mp hlL) (by omega),
          gapSeqOf_mid hLK b p₂ (not_lt.mp hlL) (by omega), heq_p]
    have hdiff_m : gapSeqOf hLK b p₁ l₀ m₀ ≠ gapSeqOf hLK b p₂ l₀ m₀ := by
      rw [gapSeqOf_mid hLK b p₁ (by omega : L ≤ l₀) (by omega : l₀ < K) m₀,
        gapSeqOf_mid hLK b p₂ (by omega : L ≤ l₀) (by omega : l₀ < K) m₀]
      intro hbeq
      have hm1 : p₁ ⟨l₀ - L, by omega⟩
          (Fin.cast (by rw [Nat.add_sub_cancel' (by omega : L ≤ l₀)]) m₀) = p₁ ⟨r₀, hr₀⟩ m₀ :=
        gapMidPrefix_eq_of_val p₁ (by dsimp only [l₀]; exact Nat.add_sub_cancel_left L r₀) rfl
      have hm2 : p₂ ⟨l₀ - L, by omega⟩
          (Fin.cast (by rw [Nat.add_sub_cancel' (by omega : L ≤ l₀)]) m₀) = p₂ ⟨r₀, hr₀⟩ m₀ :=
        gapMidPrefix_eq_of_val p₂ (by dsimp only [l₀]; exact Nat.add_sub_cancel_left L r₀) rfl
      exact hm₀ (hm1.symm.trans (hbeq.trans hm2))
    have hpow_le : 4 * (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (-(l₀ : ℤ)) := by
      rw [show (4 : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) = (2 : ℝ) ^ (-((K - 2 : ℕ) : ℤ)) by
        rw [show -((K - 2 : ℕ) : ℤ) = 2 + -(K : ℤ) by omega, zpow_add₀ (by norm_num),
          zpow_two]; norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith [hpow_le.trans (radHaar_dist_ge_of_diff hpref hdiff_m)]
  · have hr₀_eq : r₀ = K - 1 - L := by omega
    have hpref : ∀ r : Fin (K - L), r.val < K - 1 - L → p₁ r = p₂ r := fun r hr ↦
      not_not.mp fun hneq ↦ Nat.find_min hex (by omega) ⟨r.isLt, hneq⟩
    have hm₀_val : m₀.val < 2 ^ (K - 1) := by
      have h1 := m₀.isLt; change m₀.val < 2 ^ (L + r₀) at h1
      rw [hr₀_eq, Nat.add_sub_cancel' (by omega)] at h1; exact h1
    let m₀' : Fin (2 ^ (K - 1)) := ⟨m₀.val, hm₀_val⟩
    have hm₀'_lt : m₀'.val < 2 ^ (L + (K - 1 - L)) := by
      rw [Nat.add_sub_cancel' (by omega)]; exact m₀'.isLt
    have hm₀_last : p₁ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ ≠
        p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ := by
      intro hbeq
      have hm1 : p₁ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ = p₁ ⟨r₀, hr₀⟩ m₀ :=
        gapMidPrefix_eq_of_val p₁ (by change K - 1 - L = r₀; exact hr₀_eq.symm) rfl
      have hm2 : p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ = p₂ ⟨r₀, hr₀⟩ m₀ :=
        gapMidPrefix_eq_of_val p₂ (by change K - 1 - L = r₀; exact hr₀_eq.symm) rfl
      exact hm₀ (hm1.symm.trans (hbeq.trans hm2))
    have h4K : 4 * (2 : ℝ) ^ (-(K : ℤ)) ≤
        ‖radHaarLp (gapSeqOf hLK b p₁) - radHaarLp (gapSeqOf hLK b p₂)‖ := by
      by_cases h1 : p₁ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ = b (K - 1) m₀'
      · have h2 : p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ = !(b (K - 1) m₀') := by
          cases hb : b (K - 1) m₀' <;>
            cases hp2 : p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ <;> simp_all
        exact gapSeqOf_dist_last_oriented hLK b hpref m₀' hm₀'_lt h1 h2
      · have h1' : p₁ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ = !(b (K - 1) m₀') := by
          cases hb : b (K - 1) m₀' <;>
            cases hp1 : p₁ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ <;> simp_all
        have h2 : p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ = b (K - 1) m₀' := by
          cases hb : b (K - 1) m₀' <;>
            cases hp2 : p₂ ⟨K - 1 - L, by omega⟩ ⟨m₀'.val, hm₀'_lt⟩ <;> simp_all
        rw [norm_sub_rev]
        exact gapSeqOf_dist_last_oriented hLK b (fun r hr ↦ (hpref r hr).symm) m₀' hm₀'_lt h2 h1'
    linarith

private lemma sep_optimal_pointwise_lower_of_eq_two_pow_sub {M K : ℕ} (hM : 0 < M)
    (n : Fin M → ℕ) (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (hLK : targetLevel M < K)
    (hpow : (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n) / M =
      2 ^ K - 2 ^ targetLevel M)
    (cS : SeparateCodec M (orthTargetClass M W hW) n)
    (hcS : SeparateCodec.worstDistortion cS = sepMinimaxDistortion M (orthTargetClass M W hW) n)
    (h : orthTargetClass M W hW) :
    Real.sqrt 3 * (2 : ℝ) ^ ((targetLevel M : ℤ) - (K : ℤ)) ≤ ‖h.1 - cS.apply h‖ := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  let L := targetLevel M; let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hnMin_eq : nMin = 2 ^ K - 2 ^ L := by simpa [Nat.mul_div_cancel_left _ hM] using hpow
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hcS_eq : SeparateCodec.worstDistortion cS = Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (K : ℤ)) :=
    hcS.trans (sepMinimaxDistortion_eq_of_eq_two_pow_sub hM n W hW hLK hpow)
  have hneF := orthTargetClass_nonempty M W hW
  let idx₀ : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) i₀
  let C₀ : Set (Lp ℝ ⊤ unitMeasure) := Set.range (cS i₀).decode
  let s : ℝ := ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹
  let C : Set (Lp ℝ ⊤ unitMeasure) := (fun y ↦ s • y) '' C₀
  have hs_pos : 0 < s := by positivity
  have hC₀fin := finite_range_decode (cS i₀); have hC₀ne := nonempty_range_decode (cS i₀)
  have hC₀card : C₀.ncard ≤ 2 ^ nMin := by
    dsimp only [nMin]; rw [hi₀]; exact ncard_range_decode_le (cS i₀)
  have hCfin : C.Finite := hC₀fin.image _; have hCne : C.Nonempty := hC₀ne.image _
  have hs_scale : s * (Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (K : ℤ))) = (2 : ℝ) ^ (-(K : ℤ)) := by
    dsimp only [s]; rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]
    have hne1 : (2 : ℝ) ^ L ≠ 0 := by positivity
    have hne2 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  by_contra hlt; push Not at hlt
  let yStar := (cS i₀).apply ⟨coordLp h.1 i₀, mem_marginalSet h.2 i₀⟩
  let w₀ : Lp ℝ ⊤ unitMeasure := s • yStar
  have hw₀_C : w₀ ∈ C := ⟨yStar, Codec.apply_mem_range_decode _ _, rfl⟩
  rcases mem_orthTargetClass_iff.mp h.2 with ⟨bStar, hbStar⟩
  let b_tw := twistSign L W idx₀ bStar; let gStar : Lp ℝ ⊤ unitMeasure := s • coordLp h.1 i₀
  have hgStar_eq : gStar = radHaarLp b_tw - radHaarPartialLp L b_tw := by
    change s • coordLp h.1 i₀ = _; rw [← hbStar, coordLp_orthTargetElem]
    have htw := twistSign_involutive (targetLevel M) W idx₀ bStar
    have hs := scale_sawtoothWalshCompLp_twistSign W hW idx₀ b_tw; dsimp only at hs
    change s • sawtoothWalshCompLp (targetLevel M) W idx₀
      (twistSign (targetLevel M) W idx₀ b_tw) = radHaarLp b_tw - radHaarPartialLp L b_tw at hs
    rwa [htw] at hs
  have hgStar_w0 : ‖gStar - w₀‖ < (2 : ℝ) ^ (-(K : ℤ)) := by
    have hcoord_le : ‖coordLp h.1 i₀ - yStar‖ ≤ ‖h.1 - cS.apply h‖ := by
      have h1 := norm_coordLp_le (h.1 - cS.apply h) i₀
      rwa [coordLp_sub, SeparateCodec.coord_apply] at h1
    rw [show gStar - w₀ = s • (coordLp h.1 i₀ - yStar) by simp [gStar, w₀, smul_sub],
      norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact (mul_lt_mul_of_pos_left (hcoord_le.trans_lt hlt) hs_pos).trans_eq hs_scale
  have hcardP : Fintype.card (GapMidPrefix L K) = 2 ^ nMin := by
    rw [card_midPrefix L (K - L), show L + (K - L) = K by omega, hnMin_eq]
  let gOf : GapMidPrefix L K → Lp ℝ ⊤ unitMeasure :=
    fun p ↦ radHaarLp (gapSeqOf hLK b_tw p) - radHaarPartialLp L b_tw
  have hgOf_proj : ∀ p : GapMidPrefix L K,
      ‖gOf p - projDiscretization C (gOf p)‖ ≤ (2 : ℝ) ^ (-(K : ℤ)) := fun p ↦ by
    let b_p := twistSign L W idx₀ (gapSeqOf hLK b_tw p)
    let h_p := orthTargetElem M W hW b_p
    have hh_p : h_p ∈ orthTargetClass M W hW := mem_orthTargetClass_iff.mpr ⟨b_p, rfl⟩
    have hpart_eq : radHaarPartialLp L (gapSeqOf hLK b_tw p) = radHaarPartialLp L b_tw := by
      apply Lp.ext; filter_upwards [radHaarPartialLp_ae_eq L (gapSeqOf hLK b_tw p),
        radHaarPartialLp_ae_eq L b_tw] with x hx1 hx2
      rw [hx1, hx2]; exact waveletPartial_congr (fun l hl _ ↦ gapSeqOf_lt hLK b_tw p hl _) x
    have hg_scale : s • coordLp h_p i₀ = gOf p := by
      change s • coordLp (orthTargetElem M W hW b_p) i₀ = _; rw [coordLp_orthTargetElem]
      have hs := scale_sawtoothWalshCompLp_twistSign W hW idx₀ (gapSeqOf hLK b_tw p)
      dsimp only at hs
      change s • sawtoothWalshCompLp (targetLevel M) W idx₀ b_p =
        radHaarLp (gapSeqOf hLK b_tw p) - radHaarPartialLp L (gapSeqOf hLK b_tw p) at hs
      rw [hs, hpart_eq]
    let y_p := (cS i₀).apply ⟨coordLp h_p i₀, mem_marginalSet hh_p i₀⟩
    have hle_cS : ‖coordLp h_p i₀ - y_p‖ ≤ SeparateCodec.worstDistortion cS := by
      have h1 := (cS i₀).norm_sub_apply_le_worstDistortion (bddAbove_marginal_codec W hW i₀ (cS i₀))
        ⟨coordLp h_p i₀, mem_marginalSet hh_p i₀⟩
      rw [SeparateCodec.worstDistortion_eq_iSup hneF (bddAbove_norm_orthTargetClass M W hW)]
      exact h1.trans (le_ciSup (f := fun j : Fin M ↦ (cS j).worstDistortion)
        (Finite.bddAbove_range _) i₀)
    have hproj := norm_sub_projDiscretization_le hCfin hCne (gOf p)
      (⟨y_p, Codec.apply_mem_range_decode _ _, rfl⟩ : s • y_p ∈ C)
    have hdist_eq : ‖gOf p - s • y_p‖ = s * ‖coordLp h_p i₀ - y_p‖ := by
      rw [← hg_scale, ← smul_sub, norm_smul, Real.norm_of_nonneg hs_pos.le]
    exact hproj.trans (hdist_eq.le.trans
      ((mul_le_mul_of_nonneg_left (hle_cS.trans_eq hcS_eq) hs_pos.le).trans_eq hs_scale))
  have hgOf_pStar : ∀ p : GapMidPrefix L K, 2 * (2 : ℝ) ^ (-(K : ℤ)) ≤ ‖gOf p - gStar‖ :=
    fun p ↦ by
      rw [show gOf p - gStar = radHaarLp (gapSeqOf hLK b_tw p) - radHaarLp b_tw by
        rw [hgStar_eq]; dsimp only [gOf]; abel]
      exact gapSeqOf_dist_pStar hLK b_tw p
  have hne_w0 : ∀ p : GapMidPrefix L K, projDiscretization C (gOf p) ≠ w₀ := fun p hpeq ↦ by
    have hid : gOf p - gStar = (gOf p - projDiscretization C (gOf p)) - (gStar - w₀) := by
      rw [hpeq]; abel
    have htri : ‖gOf p - gStar‖ ≤ ‖gOf p - projDiscretization C (gOf p)‖ + ‖gStar - w₀‖ :=
      hid ▸ norm_sub_le _ _
    linarith [hgOf_pStar p, hgOf_proj p, hgStar_w0]
  have hinj_proj : Function.Injective (fun p : GapMidPrefix L K ↦
      projDiscretization C (gOf p)) := fun p₁ p₂ hpeq ↦ by
    by_contra hne; dsimp only at hpeq
    have hdist_gt : 2 * (2 : ℝ) ^ (-(K : ℤ)) < ‖gOf p₁ - gOf p₂‖ := by
      rw [show gOf p₁ - gOf p₂ = radHaarLp (gapSeqOf hLK b_tw p₁) -
        radHaarLp (gapSeqOf hLK b_tw p₂) by dsimp only [gOf]; abel]
      exact gapSeqOf_dist_pair hLK b_tw hne
    have hid : gOf p₁ - gOf p₂ =
        (gOf p₁ - projDiscretization C (gOf p₁)) - (gOf p₂ - projDiscretization C (gOf p₂)) := by
      rw [hpeq]; abel
    have htri : ‖gOf p₁ - gOf p₂‖ ≤
        ‖gOf p₁ - projDiscretization C (gOf p₁)‖ + ‖gOf p₂ - projDiscretization C (gOf p₂)‖ :=
      hid ▸ norm_sub_le _ _
    linarith [hgOf_proj p₁, hgOf_proj p₂, hdist_gt]
  let C' := hCfin.toFinset.erase w₀
  have hw0_mem : w₀ ∈ hCfin.toFinset := hCfin.mem_toFinset.mpr hw₀_C
  let ψ : GapMidPrefix L K → C' := fun p ↦ ⟨projDiscretization C (gOf p), Finset.mem_erase.mpr
    ⟨hne_w0 p, hCfin.mem_toFinset.mpr (projDiscretization_mem hCfin hCne _)⟩⟩
  have hle_card := Fintype.card_le_of_injective ψ fun _ _ h ↦ hinj_proj (congrArg Subtype.val h)
  rw [Fintype.card_coe, hcardP, Finset.card_erase_of_mem hw0_mem] at hle_card
  have hle_C : hCfin.toFinset.card ≤ 2 ^ nMin := by
    rw [← Set.ncard_eq_toFinset_card C hCfin]; exact (Set.ncard_image_le hC₀fin).trans hC₀card
  have hpos_C : 1 ≤ hCfin.toFinset.card := Finset.card_pos.mpr ⟨w₀, hw0_mem⟩
  omega

/-- **Pointwise Gap (multiplicative form on the power-of-two branch)**:
when `N / M = 2 ^ K - 2 ^ L` (`L < K`), every optimal separate codec `cS` and any joint codec
`cJ` satisfying the joint truncation upper bound satisfy the multiplicative pointwise gap for
all `h ∈ orthTargetClass M W hW`. -/
theorem thm_approximation_gap_pointwise_mul {M K : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (hn : ∀ i, 2 ≤ n i)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (hLK : targetLevel M < K)
    (hpow : (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n) / M =
      2 ^ K - 2 ^ targetLevel M)
    (cS : SeparateCodec M (orthTargetClass M W hW) n)
    (hcS : cS.worstDistortion = sepMinimaxDistortion M (orthTargetClass M W hW) n)
    (cJ : JointCodec M (orthTargetClass M W hW)
      (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n))
    (hcJ : cJ.worstDistortion ≤
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) /
        (((M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n : ℕ) : ℝ) + 1)) :
    let N := M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    ∀ h : orthTargetClass M W hW,
      ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ))) *
          ‖h.1 - cJ.apply h‖ ≤ ‖h.1 - cS.apply h‖ := by
  intro N h; by_cases hzero : cJ.apply h = h.1
  · rw [hzero, sub_self, norm_zero, mul_zero]; exact norm_nonneg _
  · have hj_pos : 0 < ‖h.1 - cJ.apply h‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzero))
    have hj_ub := (cJ.norm_sub_apply_le_worstDistortion (bddAbove_codec_dist_orth W hW cJ) h).trans
      hcJ
    let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    have hnMin : 2 ≤ nMin := Finset.le_inf' _ _ fun i _ ↦ hn i
    have hnMin_eq : nMin = 2 ^ K - 2 ^ targetLevel M := by
      simpa [Nat.mul_div_cancel_left _ hM] using hpow
    have hclog : Nat.clog 2 (nMin + 2 ^ targetLevel M) = K := by
      rw [hnMin_eq, Nat.sub_add_cancel (Nat.pow_le_pow_right (by norm_num) hLK.le),
        Nat.clog_pow 2 K (by norm_num)]
    have hsep_pt : ((2 : ℝ) ^ ((targetLevel M : ℤ) - 1) * Real.sqrt 3) /
        ((nMin : ℝ) + (2 : ℝ) ^ targetLevel M) ≤ ‖h.1 - cS.apply h‖ := by
      have h1 := (wavelet_separated hM n W hW).2; rw [hclog] at h1
      exact h1.trans (sep_optimal_pointwise_lower_of_eq_two_pow_sub hM n W hW hLK hpow cS hcS h)
    exact (le_div_iff₀ hj_pos).mp (gap_factor_le_ratio hM hnMin rfl hj_pos hsep_pt hj_ub)

/-- **Pointwise Gap (nonzero-denominator quotient form on the power-of-two branch)**:
when `N / M = 2 ^ K - 2 ^ L` (`L < K`), for every optimal separate codec `cS`, every joint codec
`cJ` satisfying the joint truncation upper bound, and every `h ∈ orthTargetClass M W hW` with
`cJ.apply h ≠ h.1`, the pointwise distortion ratio satisfies the `(M / 4)` lower bound. -/
theorem thm_approximation_gap_pointwise_guarded {M K : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (hn : ∀ i, 2 ≤ n i)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (hLK : targetLevel M < K)
    (hpow : (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n) / M =
      2 ^ K - 2 ^ targetLevel M)
    (cS : SeparateCodec M (orthTargetClass M W hW) n)
    (hcS : cS.worstDistortion = sepMinimaxDistortion M (orthTargetClass M W hW) n)
    (cJ : JointCodec M (orthTargetClass M W hW)
      (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n))
    (hcJ : cJ.worstDistortion ≤
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) /
        (((M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n : ℕ) : ℝ) + 1)) :
    let N := M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    ∀ h : orthTargetClass M W hW, cJ.apply h ≠ h.1 →
      ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ))) ≤
        ‖h.1 - cS.apply h‖ / ‖h.1 - cJ.apply h‖ := fun h hne ↦
  (le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne)))).mpr
    (thm_approximation_gap_pointwise_mul hM n hn W hW hLK hpow cS hcS cJ hcJ h)

/-- **Existential Pointwise Gap (`thm:approximation_gap`, universal branch)**:
for every `M > 0`, `n : Fin M → ℕ` with `∀ i, 2 ≤ n i`, `N = M * min_i n_i`, any separate codec
`cS`, and any joint codec `cJ` satisfying the joint truncation upper bound, there exists
`h ∈ orthTargetClass M W hW` with `cJ.apply h ≠ h.1` achieving the pointwise `(M / 4)` gap. -/
theorem thm_approximation_gap_exists {M : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (hn : ∀ i, 2 ≤ n i)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (cS : SeparateCodec M (orthTargetClass M W hW) n)
    (cJ : JointCodec M (orthTargetClass M W hW)
      (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n))
    (hcJ : cJ.worstDistortion ≤
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) /
        (((M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n : ℕ) : ℝ) + 1)) :
    let N := M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    ∃ h : orthTargetClass M W hW, cJ.apply h ≠ h.1 ∧
      ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ))) ≤
        ‖h.1 - cS.apply h‖ / ‖h.1 - cJ.apply h‖ := by
  classical
  have : NeZero M := ⟨hM.ne'⟩
  intro N; let L := targetLevel M; let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hnMin : 2 ≤ nMin := Finset.le_inf' _ _ fun i _ ↦ hn i
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hneF := orthTargetClass_nonempty M W hW
  let C₀ : Set (Lp ℝ ⊤ unitMeasure) := Set.range (cS i₀).decode
  have hC₀fin := finite_range_decode (cS i₀); have hC₀ne := nonempty_range_decode (cS i₀)
  have hC₀card : C₀.ncard ≤ 2 ^ nMin := by
    dsimp only [nMin]; rw [hi₀]; exact ncard_range_decode_le (cS i₀)
  let clog := Nat.clog 2 (nMin + 2 ^ L); let K' := clog + 1; have hLK' : L < K' := by
    have := (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mpr (by omega : 2 ^ L < nMin + 2 ^ L)
    omega
  let n' : Fin M → ℕ := fun i ↦ if i = i₀ then nMin else 2 ^ K' - 2 ^ L
  have hn'_inf : Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n' = nMin := by
    refine le_antisymm ((Finset.inf'_le n' (Finset.mem_univ i₀)).trans_eq
        (ite_eq_left_iff.mpr fun h ↦ absurd rfl h))
      (Finset.le_inf' _ _ fun i _ ↦ ?_)
    dsimp only [n']; split_ifs
    · exact le_rfl
    · have h1 : nMin + 2 ^ L ≤ 2 ^ clog :=
        Nat.le_pow_clog (by norm_num : 1 < 2) (nMin + 2 ^ L)
      have h2 : 2 ^ clog ≤ 2 ^ K' :=
        Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.le_succ clog)
      omega
  have hproj_lb : Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (clog : ℤ)) ≤
      projError (marginalSet (orthTargetClass M W hW) i₀) C₀ := by
    have hn'i₀ : n' i₀ = nMin := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hex_c : ∀ i : Fin M,
        ∃ ci : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet (orthTargetClass M W hW) i) (n' i),
          if i = i₀ then ci.worstDistortion = projError (marginalSet (orthTargetClass M W hW) i₀) C₀
          else ci.worstDistortion ≤ Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (K' : ℤ)) := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        have hc₀ : ∃ ci : Codec (Lp ℝ ⊤ unitMeasure)
            (marginalSet (orthTargetClass M W hW) i) (n' i),
            ci.worstDistortion = projError (marginalSet (orthTargetClass M W hW) i) C₀ := by
          rw [hn'i₀]
          exact ⟨projCodec _ hC₀fin hC₀ne hC₀card, projCodec_worstDistortion _ hC₀fin hC₀ne hC₀card⟩
        rcases hc₀ with ⟨ci, hci⟩; exact ⟨ci, by rwa [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]⟩
      · obtain ⟨ci, hci⟩ := exists_margin_trunc_codec W hW hLK' i (n' i)
          (by dsimp [n', L]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi])
        exact ⟨ci, by rwa [ite_eq_right_iff.mpr fun h ↦ absurd h hi]⟩
    choose cS' hcS' using hex_c
    have hsep_n' := (wavelet_separated hM n' W hW).1; rw [hn'_inf] at hsep_n'
    have hle_sup : sepMinimaxDistortion M (orthTargetClass M W hW) n' ≤
        SeparateCodec.worstDistortion cS' := by
      rw [sepMinimaxDistortion_eq]; exact ciInf_le (bddBelow_sepWorstDistortion hM n' W hW hneF) cS'
    rw [SeparateCodec.worstDistortion_eq_iSup hneF
      (bddAbove_norm_orthTargetClass M W hW)] at hle_sup
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin M ↦ (cS' j).worstDistortion) Finset.univ_nonempty
    have hsup_eq : (⨆ j : Fin M, (cS' j).worstDistortion) = (cS' j₀).worstDistortion :=
      le_antisymm (ciSup_le fun j ↦ hj₀ j (Finset.mem_univ j))
        (le_ciSup (f := fun j : Fin M ↦ (cS' j).worstDistortion) (Finite.bddAbove_range _) j₀)
    have hj₀_eq : j₀ = i₀ := by
      by_contra hne_j
      have h1 := hcS' j₀; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_j] at h1
      have h2 : Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (K' : ℤ)) <
          Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (clog : ℤ)) :=
        mul_lt_mul_of_pos_left (zpow_lt_zpow_right₀ (by norm_num) (by omega)) (by positivity)
      linarith [hsep_n'.trans (hle_sup.trans_eq hsup_eq)]
    subst hj₀_eq
    have hproj_eq := hcS' j₀; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hproj_eq
    exact (hsep_n'.trans (hle_sup.trans_eq hsup_eq)).trans_eq hproj_eq
  let α : ℝ := ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((nMin : ℝ) + (2 : ℝ) ^ L)
  have hα_lt : α < projError (marginalSet (orthTargetClass M W hW) i₀) C₀ := by
    have hk_lt : (2 ^ clog : ℝ) < 2 * ((nMin : ℝ) + (2 : ℝ) ^ L) := by
      exact_mod_cast two_pow_targetLevel_lt_two_mul (by positivity : 0 < nMin + 2 ^ L)
    have hmul := mul_lt_mul_of_pos_left ((inv_lt_inv₀ (by positivity) (by positivity)).mpr hk_lt)
      (by positivity : (0 : ℝ) < (2 : ℝ) ^ (L : ℤ) * Real.sqrt 3)
    have hlhs : α = ((2 : ℝ) ^ (L : ℤ) * Real.sqrt 3) * (2 * ((nMin : ℝ) + (2 : ℝ) ^ L))⁻¹ := by
      dsimp only [α]; rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg_one]; field_simp
    have hrhs : Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (clog : ℤ)) =
        ((2 : ℝ) ^ (L : ℤ) * Real.sqrt 3) * (2 ^ clog : ℝ)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast]; norm_cast; field_simp
    linarith [hproj_lb]
  have : Nonempty (marginalSet (orthTargetClass M W hW) i₀) :=
    let ⟨h, hh⟩ := hneF; ⟨⟨coordLp h i₀, mem_marginalSet hh i₀⟩⟩
  rw [projError_eq] at hα_lt
  obtain ⟨g₀, hg₀⟩ := exists_lt_of_lt_ciSup hα_lt
  let δ := ‖g₀.1 - projDiscretization C₀ g₀.1‖ - α
  have hcL : (0 : ℝ) < (2 : ℝ) ^ L * Real.sqrt 3 := by positivity
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr hg₀) hcL)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let K_tail := max L N + 1 + r; have hLK_tail : L < K_tail := by omega
  have hNK_tail : N < 2 ^ K_tail := Nat.lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
  have htail_lt : (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(K_tail : ℤ)) < δ := by
    have hpow_le : (2 : ℝ) ^ (-(K_tail : ℤ)) ≤ (1 / 2 : ℝ) ^ r := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    calc (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(K_tail : ℤ))
        ≤ (2 : ℝ) ^ L * Real.sqrt 3 * (1 / 2 : ℝ) ^ r := mul_le_mul_of_nonneg_left hpow_le hcL.le
      _ < (2 : ℝ) ^ L * Real.sqrt 3 * (δ / ((2 : ℝ) ^ L * Real.sqrt 3)) :=
          mul_lt_mul_of_pos_left hr hcL
      _ = δ := by field_simp
  obtain ⟨h₀, hh₀, hg₀_eq⟩ := mem_marginalSet_iff.mp g₀.2
  rcases mem_orthTargetClass_iff.mp hh₀ with ⟨b₀, rfl⟩
  let hOf : (Fin (2 ^ K_tail) → Bool) → Lp (Fin M → ℝ) ⊤ unitMeasure :=
    fun p ↦ orthTargetElem M W hW (singleBumpSeq b₀ K_tail p)
  have hhOf : ∀ p, hOf p ∈ orthTargetClass M W hW := fun p ↦ mem_orthTargetClass_iff.mpr ⟨_, rfl⟩
  have hsep_p : ∀ p : Fin (2 ^ K_tail) → Bool, α < ‖hOf p - cS.apply ⟨hOf p, hhOf p⟩‖ := fun p ↦ by
    let g_p := coordLp (hOf p) i₀
    have hlip : ‖g₀.1 - g_p‖ ≤ (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(K_tail : ℤ)) := by
      rw [← hg₀_eq, norm_sub_rev]
      exact norm_coordLp_orthTargetElem_singleBump_sub_le W hW b₀ hLK_tail i₀ p
    have hproj_p : α < ‖g_p - projDiscretization C₀ g_p‖ := by
      have h1 := norm_sub_projDiscretization_le hC₀fin hC₀ne g₀.1
        (projDiscretization_mem hC₀fin hC₀ne g_p)
      have hid : g₀.1 - projDiscretization C₀ g_p =
          (g₀.1 - g_p) + (g_p - projDiscretization C₀ g_p) := by abel
      have h2 := norm_add_le (g₀.1 - g_p) (g_p - projDiscretization C₀ g_p); rw [← hid] at h2
      dsimp only [δ] at htail_lt; linarith
    have hcS_p : ‖g_p - projDiscretization C₀ g_p‖ ≤ ‖hOf p - cS.apply ⟨hOf p, hhOf p⟩‖ := by
      have h1 := norm_sub_projDiscretization_le hC₀fin hC₀ne g_p
        (Codec.apply_mem_range_decode (cS i₀) ⟨g_p, mem_marginalSet (hhOf p) i₀⟩)
      have h2 := norm_coordLp_le (hOf p - cS.apply ⟨hOf p, hhOf p⟩) i₀
      rw [coordLp_sub, SeparateCodec.coord_apply] at h2; exact h1.trans h2
    exact hproj_p.trans_le hcS_p
  have hex_p : ∃ p : Fin (2 ^ K_tail) → Bool, cJ.apply ⟨hOf p, hhOf p⟩ ≠ hOf p := by
    by_contra hall; push Not at hall
    have hinj : Function.Injective (fun p ↦ cJ.encode ⟨hOf p, hhOf p⟩) := fun p₁ p₂ henc ↦ by
      by_contra hne
      have heq_a : cJ.apply ⟨hOf p₁, hhOf p₁⟩ = cJ.apply ⟨hOf p₂, hhOf p₂⟩ := by
        rw [Codec.apply_def, Codec.apply_def]; exact congrArg cJ.decode henc
      have hzero : hOf p₁ - hOf p₂ = 0 := by rw [← hall p₁, ← hall p₂, heq_a, sub_self]
      have hdist := norm_orthTargetElem_singleBump_sub_ge hM W hW b₀ hLK_tail hne
      change (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(K_tail : ℤ)) ≤ ‖hOf p₁ - hOf p₂‖ at hdist
      rw [hzero, norm_zero] at hdist
      linarith [(by positivity : (0 : ℝ) < (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(K_tail : ℤ)))]
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact absurd hle (not_le_of_gt (Nat.pow_lt_pow_right (by norm_num) hNK_tail))
  rcases hex_p with ⟨p, hp⟩
  refine ⟨⟨hOf p, hhOf p⟩, hp, ?_⟩
  have hj_pos : 0 < ‖hOf p - cJ.apply ⟨hOf p, hhOf p⟩‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hp))
  have hj_ub := (cJ.norm_sub_apply_le_worstDistortion (bddAbove_codec_dist_orth W hW cJ)
    ⟨hOf p, hhOf p⟩).trans hcJ
  exact gap_factor_le_ratio hM hnMin rfl hj_pos (hsep_p p).le hj_ub

end Papers.arxiv_2606_16028
