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

public import Papers.arxiv_2606_16028.CodingGap

import all Papers.arxiv_2606_16028.Defs
import all Papers.arxiv_2606_16028.Basis
import Mathlib.Basic.Real.Star
import Mathlib.Tactic.Positivity

/-!
# Minimax Multitask Gap and Zero-Denominator Witness (`thm:approximation_gap`)

Formalizes the positive minimax joint distortion, the zero-pointwise-error witness for an optimal
joint codec at `M = 2`, `n = ![2, 2]`, `N = 4`, the exact separate minimax value on
`N / M = 2 ^ K - 2 ^ L`, and the minimax gap theorems (`thm:approximation_gap` minimax forms). The
pointwise multiplicative, nonzero-denominator quotient, and existential gap theorems live in
`ApproximationGap.lean`.

## Main results

* `Papers.arxiv_2606_16028.jointMinimaxDistortion_pos`: positivity of joint minimax distortion.
* `Papers.arxiv_2606_16028.sepMinimaxDistortion_eq_of_eq_two_pow_sub`: exact separate minimax
  distortion when `N / M = 2 ^ K - 2 ^ L`.
* `Papers.arxiv_2606_16028.exists_optimal_joint_codec_zero_pointwise_error`: witnesses an optimal
  joint codec at `M = 2`, `n = ![2, 2]`, `N = 4` attaining zero pointwise error at an explicit
  target `h₀`, showing why the real-valued pointwise quotient requires the nonzero-denominator
  guard `cJ.apply h ≠ h.1` or cleared-denominator form.
* `Papers.arxiv_2606_16028.thm_approximation_gap_minimax`,
  `Papers.arxiv_2606_16028.thm_approximation_gap_minimax_ratio`: minimax ratio gap theorems.

## References

* `main.tex` (`thm:approximation_gap`, lines 455–484, 1182–1233).
-/

public section

namespace Papers.arxiv_2606_16028

open MeasureTheory Set

/-! ### 1. Local Bridges, Wavelet Helpers, and `twistSign` API -/

private lemma jointMinimaxDistortion_eq (M : ℕ)
    (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)) (N : ℕ) :
    jointMinimaxDistortion M H N = minimaxDistortion (Lp (Fin M → ℝ) ⊤ unitMeasure) H N := rfl

private lemma sepMinimaxDistortion_eq (M : ℕ)
    (H : Set (Lp (Fin M → ℝ) ⊤ unitMeasure)) (n : Fin M → ℕ) :
    sepMinimaxDistortion M H n = ⨅ c : SeparateCodec M H n, SeparateCodec.worstDistortion c := rfl

private lemma orthTargetClass_eq (M : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard) :
    orthTargetClass M W hW = Set.range (orthTargetElem M W hW) := rfl

private lemma mem_orthTargetClass_iff {M : ℕ}
    {W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ}
    {hW : W.IsHadamard} {h : Lp (Fin M → ℝ) ⊤ unitMeasure} :
    h ∈ orthTargetClass M W hW ↔ ∃ b : SignSeq, orthTargetElem M W hW b = h := by
  rw [orthTargetClass_eq, Set.mem_range]

private lemma projError_eq {X : Type*} [NormedAddCommGroup X] (S C : Set X) :
    projError S C = ⨆ x : S, ‖(x : X) - projDiscretization C x‖ := rfl

private lemma targetLevel_eq (M : ℕ) : targetLevel M = Nat.clog 2 M := rfl

private lemma signSeq_eq_of_val (b : SignSeq) {l₁ l₂ : ℕ} (hl : l₁ = l₂)
    {m₁ : Fin (2 ^ l₁)} {m₂ : Fin (2 ^ l₂)} (hm : m₁.val = m₂.val) :
    b l₁ m₁ = b l₂ m₂ := by
  subst hl; exact congrArg (b l₁) (Fin.ext hm)

private lemma coordLp_sub {M : ℕ} (f g : Lp (Fin M → ℝ) ⊤ unitMeasure) (j : Fin M) :
    coordLp (f - g) j = coordLp f j - coordLp g j := by
  ext1
  filter_upwards [coordLp_ae_eq (f - g) j, coordLp_ae_eq f j, coordLp_ae_eq g j,
    Lp.coeFn_sub f g, Lp.coeFn_sub (coordLp f j) (coordLp g j)] with x hx1 hx2 hx3 h1 h2
  simp only [hx1, h1, h2, Pi.sub_apply, hx2, hx3]

private lemma waveletPartial_eq_sum (N : ℕ) (b : SignSeq) (x : ℝ) :
    waveletPartial N b x = ∑ l ∈ Finset.range N, waveletLevel l b x := by
  induction N with | zero => simp | succ N ih => rw [waveletPartial_succ, ih, Finset.sum_range_succ]

private lemma waveletPartial_congr {N : ℕ} {b₁ b₂ : SignSeq}
    (hb : ∀ l < N, ∀ m, b₁ l m = b₂ l m) (x : ℝ) :
    waveletPartial N b₁ x = waveletPartial N b₂ x := by
  rw [waveletPartial_eq_sum, waveletPartial_eq_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [waveletLevel_def, waveletLevel_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [hb l (Finset.mem_range.mp hl) m]

private lemma waveletLevel_eq_single_on_dyadicU {l : ℕ} {b : SignSeq} {m : Fin (2 ^ l)} {x : ℝ}
    (hx : x ∈ dyadicU l m.val) :
    waveletLevel l b x = signVal (b l m) * haarChild l m.val x := by
  rw [waveletLevel_def]
  exact Finset.sum_eq_single m (fun m' _ hm' ↦ by rw [haarChild_eq_zero_of_notMem fun hxm' ↦
    Set.disjoint_left.mp (dyadicU_disjoint (Fin.val_ne_of_ne hm')) hxm' hx, mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)

private lemma waveletLevel_eq_zero_of_notMem {l : ℕ} (b : SignSeq) {x : ℝ}
    (hx : ∀ m : Fin (2 ^ l), x ∉ dyadicU l m.val) : waveletLevel l b x = 0 := by
  rw [waveletLevel_def]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [haarChild_eq_zero_of_notMem (hx m), mul_zero]

private lemma mem_dyadicU_div_of_le {L l : ℕ} (hLl : L ≤ l) {m : Fin (2 ^ l)} {x : ℝ}
    (hx : x ∈ dyadicU l m.val) :
    m.val / 2 ^ (l - L) < 2 ^ L ∧ x ∈ dyadicU L (m.val / 2 ^ (l - L)) := by
  set d := l - L
  have hpow : 2 ^ l = 2 ^ L * 2 ^ d := by rw [← pow_add, Nat.add_sub_of_le hLl]
  refine ⟨(Nat.div_lt_iff_lt_mul (by positivity)).mpr (hpow ▸ m.isLt), ?_⟩
  rw [mem_dyadicU] at hx ⊢
  have hdiv1 : ((m.val / 2 ^ d : ℕ) : ℝ) * (2 : ℝ) ^ d ≤ (m.val : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self m.val (2 ^ d)
  have hdiv2 : (m.val : ℝ) + 1 ≤ (((m.val / 2 ^ d : ℕ) : ℝ) + 1) * (2 : ℝ) ^ d := by
    have hdm := Nat.div_add_mod m.val (2 ^ d)
    have hml := Nat.mod_lt m.val (by positivity : 0 < 2 ^ d)
    exact_mod_cast (by nlinarith : m.val < (m.val / 2 ^ d + 1) * 2 ^ d)
  have hpowR : (2 : ℝ) ^ (-(L : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(l : ℤ)) := by
    rw [show -(L : ℤ) = (d : ℤ) + -(l : ℤ) by omega, zpow_add₀ (by norm_num), zpow_natCast]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
  rw [hpowR]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hdiv1 hpos2.le, hx.1],
    by linarith [mul_le_mul_of_nonneg_right hdiv2 hpos2.le, hx.2]⟩

private lemma exists_dyadicU_of_mem_Ico (L : ℕ) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    ∃ q : Fin (2 ^ L), x ∈ dyadicU L q.val := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hfl0 : (0 : ℤ) ≤ ⌊(2 : ℝ) ^ L * x⌋ := Int.floor_nonneg.mpr (mul_nonneg hpos.le hx.1)
  have hlt : ⌊(2 : ℝ) ^ L * x⌋.toNat < 2 ^ L := by
    have hfl : (⌊(2 : ℝ) ^ L * x⌋ : ℝ) < (2 : ℝ) ^ L :=
      (Int.floor_le _).trans_lt (by simpa using mul_lt_mul_of_pos_left hx.2 hpos)
    exact_mod_cast (show (⌊(2 : ℝ) ^ L * x⌋.toNat : ℝ) < ((2 ^ L : ℕ) : ℝ) by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast, Int.toNat_of_nonneg hfl0]; exact hfl)
  refine ⟨⟨⌊(2 : ℝ) ^ L * x⌋.toNat, hlt⟩, ?_⟩
  rw [mem_dyadicU, zpow_neg, zpow_natCast,
    show ((⌊(2 : ℝ) ^ L * x⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ L * x⌋ : ℝ) by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfl0]]
  exact ⟨by rw [← div_eq_mul_inv, div_le_iff₀ hpos, mul_comm]; exact Int.floor_le _,
    by rw [← div_eq_mul_inv, lt_div_iff₀ hpos, mul_comm]; exact Int.lt_floor_add_one _⟩

private lemma walshStretched_waveletPartial_sq_ae_one {L : ℕ}
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard) (idx : Fin (2 ^ L))
    (b : SignSeq) :
    ∀ᵐ x ∂unitMeasure, (walshStretched L W idx (waveletPartial L b x)) ^ 2 = 1 := by
  have hIco : ∀ᵐ x ∂unitMeasure, x ∈ Set.Ico (0 : ℝ) 1 := by
    rw [unitMeasure_eq_restrict_Ico]; exact ae_restrict_mem measurableSet_Ico
  filter_upwards [hIco] with x hx
  rcases exists_dyadicU_of_mem_Ico L hx with ⟨q, hxq⟩
  rw [walshStretched_waveletPartial_on_dyadicU L W b idx q hxq]
  exact hadamard_entry_sq hW (permDyadic L b q) idx

private lemma norm_sawtoothWalshCompLp_sub_eq {L : ℕ}
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard) (idx : Fin (2 ^ L))
    {b₁ b₂ : SignSeq} (hb : ∀ l < L, ∀ m, b₁ l m = b₂ l m) :
    ‖sawtoothWalshCompLp L W idx b₁ - sawtoothWalshCompLp L W idx b₂‖ =
      (2 : ℝ) ^ L * Real.sqrt 3 * ‖radHaarLp b₁ - radHaarLp b₂‖ := by
  rw [sawtoothWalshCompLp_eq_mul, sawtoothWalshCompLp_eq_mul]
  have hscale : ∀ᵐ x ∂unitMeasure,
      ‖(sawtoothWalshMulLp L W idx b₁ - sawtoothWalshMulLp L W idx b₂) x‖ =
        ((2 : ℝ) ^ L * Real.sqrt 3) * ‖(radHaarLp b₁ - radHaarLp b₂) x‖ := by
    filter_upwards [Lp.coeFn_sub (sawtoothWalshMulLp L W idx b₁) (sawtoothWalshMulLp L W idx b₂),
      Lp.coeFn_sub (radHaarLp b₁) (radHaarLp b₂),
      sawtoothWalshMulLp_ae_eq L W idx b₁, sawtoothWalshMulLp_ae_eq L W idx b₂,
      radHaarLp_ae_eq b₁, radHaarLp_ae_eq b₂,
      walshStretched_waveletPartial_sq_ae_one hW idx b₁] with
      x hx1 hx2 hm1 hm2 hr1 hr2 hw2
    rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply, hm1, hm2, hr1, hr2, Real.norm_eq_abs,
      Real.norm_eq_abs, (waveletPartial_congr hb x).symm]
    have hid : (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b₁ x - waveletPartial L b₁ x) *
          walshStretched L W idx (waveletPartial L b₁ x) -
        (2 : ℝ) ^ L * Real.sqrt 3 * (waveletSeries b₂ x - waveletPartial L b₁ x) *
          walshStretched L W idx (waveletPartial L b₁ x) =
        ((2 : ℝ) ^ L * Real.sqrt 3) * (waveletSeries b₁ x - waveletSeries b₂ x) *
          walshStretched L W idx (waveletPartial L b₁ x) := by ring
    have hwabs : |walshStretched L W idx (waveletPartial L b₁ x)| = 1 := by
      have hsq : |walshStretched L W idx (waveletPartial L b₁ x)| ^ 2 = 1 := by
        simpa [sq_abs] using hw2
      nlinarith [abs_nonneg (walshStretched L W idx (waveletPartial L b₁ x))]
    rw [hid, abs_mul, abs_mul, hwabs, mul_one,
      abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ L * Real.sqrt 3)]
  have hcpos : 0 < (2 : ℝ) ^ L * Real.sqrt 3 := by positivity
  refine le_antisymm (norm_lp_top_le_of_ae_bound _ (by positivity) ?_) ?_
  · filter_upwards [hscale, ae_norm_le_lp_top (radHaarLp b₁ - radHaarLp b₂)] with x hxs hbd
    exact hxs ▸ mul_le_mul_of_nonneg_left hbd hcpos.le
  · rw [← le_div_iff₀' hcpos, div_eq_inv_mul]
    refine norm_lp_top_le_of_ae_bound _ (by positivity) ?_
    filter_upwards [hscale,
      ae_norm_le_lp_top (sawtoothWalshMulLp L W idx b₁ - sawtoothWalshMulLp L W idx b₂)]
      with x hxs hbd
    rw [← inv_mul_cancel_left₀ hcpos.ne' ‖(radHaarLp b₁ - radHaarLp b₂) x‖, ← hxs]
    exact mul_le_mul_of_nonneg_left hbd (by positivity)

private noncomputable def twistSign (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (idx : Fin (2 ^ L)) (b : SignSeq) : SignSeq :=
  fun l m ↦ if l < L then b l m
    else if walshStretched L W idx
        (waveletPartial L b ((m.val : ℝ) * (2 : ℝ) ^ (-(l : ℤ)))) < 0 then
      !(b l m) else b l m

private lemma waveletPartial_twistSign_eq (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (idx : Fin (2 ^ L)) (b : SignSeq) {k : ℕ} (hk : k ≤ L) (x : ℝ) :
    waveletPartial k (twistSign L W idx b) x = waveletPartial k b x :=
  waveletPartial_congr (fun l hl _ ↦ by simp [twistSign, hl.trans_le hk]) x

private lemma twistSign_involutive (L : ℕ) (W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ)
    (idx : Fin (2 ^ L)) (b : SignSeq) :
    twistSign L W idx (twistSign L W idx b) = b := by
  ext l m; by_cases hl : l < L
  · simp [twistSign, hl]
  · simp only [twistSign, hl, ↓reduceIte, waveletPartial_twistSign_eq L W idx b le_rfl]
    split_ifs <;> simp

private lemma waveletLevel_twistSign_eq {L l : ℕ} (hLl : L ≤ l)
    {W : Matrix (Fin (2 ^ L)) (Fin (2 ^ L)) ℝ} (hW : W.IsHadamard) (idx : Fin (2 ^ L))
    (b : SignSeq) (x : ℝ) :
    waveletLevel l (twistSign L W idx b) x =
      waveletLevel l b x * walshStretched L W idx (waveletPartial L b x) := by
  by_cases hex : ∃ m : Fin (2 ^ l), x ∈ dyadicU l m.val
  · rcases hex with ⟨m, hxm⟩
    let x₀ : ℝ := (m.val : ℝ) * (2 : ℝ) ^ (-(l : ℤ))
    have hx₀ : x₀ ∈ dyadicU l m.val := by
      rw [mem_dyadicU]; have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l : ℤ)) := by positivity
      exact ⟨le_rfl, by linarith⟩
    have hconst := waveletPartial_const_on_dyadicU hLl b m.isLt hxm hx₀
    obtain ⟨hq_lt, hx₀L⟩ := mem_dyadicU_div_of_le hLl hx₀
    have hw_pm : walshStretched L W idx (waveletPartial L b x₀) = 1 ∨
        walshStretched L W idx (waveletPartial L b x₀) = -1 := by
      rw [walshStretched_waveletPartial_on_dyadicU L W b idx ⟨m.val / 2 ^ (l - L), hq_lt⟩ hx₀L]
      exact hadamard_entry_eq_one_or_neg_one hW _ idx
    rw [waveletLevel_eq_single_on_dyadicU hxm, waveletLevel_eq_single_on_dyadicU hxm, hconst]
    have hnl : ¬ l < L := not_lt.mpr hLl
    have hsign : signVal (twistSign L W idx b l m) =
        signVal (b l m) * walshStretched L W idx (waveletPartial L b x₀) := by
      dsimp only [twistSign]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnl]
      change signVal (if walshStretched L W idx (waveletPartial L b x₀) < 0 then
        !(b l m) else b l m) = _
      rcases hw_pm with hw1 | hw1
      · rw [hw1, ite_eq_right_iff.mpr fun h ↦ by linarith]; ring
      · rw [hw1, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (-1 : ℝ) < 0) h]
        cases b l m <;> norm_num
    rw [hsign]; ring
  · push Not at hex
    rw [waveletLevel_eq_zero_of_notMem _ hex, waveletLevel_eq_zero_of_notMem _ hex, zero_mul]

private lemma scale_sawtoothWalshCompLp_twistSign {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (idx : Fin (2 ^ targetLevel M)) (b : SignSeq) :
    let L := targetLevel M
    (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ : ℝ) •
        sawtoothWalshCompLp L W idx (twistSign L W idx b) =
      radHaarLp b - radHaarPartialLp L b := by
  intro L; rw [sawtoothWalshCompLp_eq_mul]; apply Lp.ext
  filter_upwards [
    Lp.coeFn_smul (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ : ℝ)
      (sawtoothWalshMulLp L W idx (twistSign L W idx b)),
    sawtoothWalshMulLp_ae_eq L W idx (twistSign L W idx b),
    Lp.coeFn_sub (radHaarLp b) (radHaarPartialLp L b),
    radHaarLp_ae_eq b, radHaarPartialLp_ae_eq L b,
    walshStretched_waveletPartial_sq_ae_one hW idx b] with x hx1 hx2 hx3 hx4 hx5 hw2
  rw [hx1, Pi.smul_apply, smul_eq_mul, hx2, hx3, Pi.sub_apply, hx4, hx5]
  have htail : waveletSeries (twistSign L W idx b) x -
      waveletPartial L (twistSign L W idx b) x = (waveletSeries b x - waveletPartial L b x) *
        walshStretched L W idx (waveletPartial L b x) := by
    rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_mul_right]
    exact tsum_congr fun r ↦ waveletLevel_twistSign_eq (Nat.le_add_right L r) hW idx b x
  rw [htail, waveletPartial_twistSign_eq L W idx b le_rfl]
  have hne0 : (2 : ℝ) ^ L * Real.sqrt 3 ≠ 0 := by positivity
  calc ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ * ((2 : ℝ) ^ L * Real.sqrt 3 *
        ((waveletSeries b x - waveletPartial L b x) *
          walshStretched L W idx (waveletPartial L b x)) *
        walshStretched L W idx (waveletPartial L b x))
      = (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ * ((2 : ℝ) ^ L * Real.sqrt 3)) *
        ((waveletSeries b x - waveletPartial L b x) *
          (walshStretched L W idx (waveletPartial L b x)) ^ 2) := by ring
    _ = waveletSeries b x - waveletPartial L b x := by rw [inv_mul_cancel₀ hne0, hw2]; ring

/-! ### 2. Shared Bump Helpers and Strict Positivity of Joint Minimax Distortion -/

private lemma bddAbove_codec_dist_orth {M B : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (c : JointCodec M (orthTargetClass M W hW) B) :
    BddAbove (Set.range fun h : orthTargetClass M W hW ↦ ‖h.1 - c.apply h‖) := by
  rcases bddAbove_norm_orthTargetClass M W hW with ⟨R, hR⟩
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_max_image (finite_range_decode c).toFinset
    (fun y : Lp (Fin M → ℝ) ⊤ unitMeasure ↦ ‖y‖)
    (by simpa [Set.Finite.toFinset_nonempty] using nonempty_range_decode c)
  refine ⟨R + ‖y₀‖, ?_⟩; rintro _ ⟨h, rfl⟩
  exact (norm_sub_le _ _).trans (add_le_add (hR ⟨h, rfl⟩)
    (hy₀ _ ((finite_range_decode c).mem_toFinset.mpr (c.apply_mem_range_decode h))))

private lemma dist_le_two_worst_of_pigeonhole {M B : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    {α : Type*} [Fintype α] (hcard : 2 ^ B < Fintype.card α)
    (hOf : α → orthTargetClass M W hW) (c : JointCodec M (orthTargetClass M W hW) B) :
    ∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ ‖(hOf x₁).1 - (hOf x₂).1‖ ≤ 2 * c.worstDistortion := by
  have hnot_inj : ¬ Function.Injective (fun x ↦ c.encode (hOf x)) := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
    exact absurd hle (not_le_of_gt hcard)
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  rcases hnot_inj with ⟨x₁, x₂, henc, hne⟩
  have happly : c.apply (hOf x₁) = c.apply (hOf x₂) := by
    rw [Codec.apply_def, Codec.apply_def]; exact congrArg c.decode henc
  have hbdd := bddAbove_codec_dist_orth W hW c
  have h1 := c.norm_sub_apply_le_worstDistortion hbdd (hOf x₁)
  have h2 := c.norm_sub_apply_le_worstDistortion hbdd (hOf x₂)
  have hid : (hOf x₁).1 - (hOf x₂).1 =
      ((hOf x₁).1 - c.apply (hOf x₁)) - ((hOf x₂).1 - c.apply (hOf x₂)) := by rw [happly]; abel
  exact ⟨x₁, x₂, hne, hid ▸ (norm_sub_le _ _).trans (by linarith)⟩

private def singleBumpSeq (b₀ : SignSeq) (L₁ : ℕ) (p : Fin (2 ^ L₁) → Bool) : SignSeq :=
  fun l m ↦ if h : l = L₁ then p (Fin.cast (by rw [h]) m) else b₀ l m

private lemma radHaar_dist_ge_of_diff {b₁ b₂ : SignSeq} {l₀ : ℕ} {m₀ : Fin (2 ^ l₀)}
    (hpref : ∀ l < l₀, ∀ m, b₁ l m = b₂ l m) (hdiff_m : b₁ l₀ m₀ ≠ b₂ l₀ m₀) :
    (2 : ℝ) ^ (-(l₀ : ℤ)) ≤ ‖radHaarLp b₁ - radHaarLp b₂‖ := by
  have hmin : ∀ l < l₀, ∀ x ∈ dyadicU 0 0,
      waveletPartial (l + 1) b₁ x = waveletPartial (l + 1) b₂ x := fun l hl x _ ↦
    waveletPartial_congr (fun k hk _ ↦ hpref k (by omega) _) x
  let x₀ : ℝ := (m₀.val : ℝ) * (2 : ℝ) ^ (-(l₀ : ℤ))
  have hx₀_m : x₀ ∈ dyadicU l₀ m₀.val := by
    rw [mem_dyadicU]; have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(l₀ : ℤ)) := by positivity
    exact ⟨le_rfl, by linarith⟩
  have hdiff : ∃ x ∈ dyadicU 0 0, waveletPartial (l₀ + 1) b₁ x ≠ waveletPartial (l₀ + 1) b₂ x := by
    refine ⟨x₀, dyadicU_zero_zero ▸ dyadicU_subset_Ico m₀.isLt hx₀_m, ?_⟩
    rw [waveletPartial_succ, waveletPartial_succ,
      waveletPartial_congr (fun k hk _ ↦ hpref k hk _) x₀]
    intro heq; have hlev := add_left_cancel heq
    rw [waveletLevel_eq_single_on_dyadicU hx₀_m, waveletLevel_eq_single_on_dyadicU hx₀_m] at hlev
    have hx₀_l : x₀ ∈ dyadicU (l₀ + 1) (2 * m₀.val) := by
      rw [mem_dyadicU, show (2 : ℝ) ^ (-((l₀ + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(l₀ : ℤ)) / 2 by
        push_cast; rw [neg_add, zpow_add₀ (by norm_num), zpow_neg_one, div_eq_mul_inv]]
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(l₀ : ℤ)) := by positivity
      push_cast; constructor <;> dsimp [x₀] <;> linarith
    have hhaar_ne : haarChild l₀ m₀.val x₀ ≠ 0 := by rw [haarChild_on_left hx₀_l]; positivity
    have hsign := mul_right_cancel₀ hhaar_ne hlev
    cases h1 : b₁ l₀ m₀ <;> cases h2 : b₂ l₀ m₀
    · exact absurd (h1.trans h2.symm) hdiff_m
    · rw [h1, h2] at hsign; norm_num at hsign
    · rw [h1, h2] at hsign; norm_num at hsign
    · exact absurd (h1.trans h2.symm) hdiff_m
  have hlow := wavelet_distance_lower_of_level (L₀ := 0) (j := 0) (by norm_num) b₁ b₂ hmin hdiff
  rw [← restrictDyadic_sub, restrictDyadic_zero_zero] at hlow
  rwa [show max (l₀ : ℤ) (((0 : ℕ) : ℤ) - 1) = (l₀ : ℤ) by omega] at hlow

private lemma norm_orthTargetElem_singleBump_sub_ge {M : ℕ} (hM : 0 < M)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (b₀ : SignSeq) {L₁ : ℕ} (hLL₁ : targetLevel M < L₁) {p₁ p₂ : Fin (2 ^ L₁) → Bool}
    (hne : p₁ ≠ p₂) :
    (2 : ℝ) ^ targetLevel M * Real.sqrt 3 * (2 : ℝ) ^ (-(L₁ : ℤ)) ≤
      ‖orthTargetElem M W hW (singleBumpSeq b₀ L₁ p₁) -
        orthTargetElem M W hW (singleBumpSeq b₀ L₁ p₂)‖ := by
  let j₀ : Fin M := ⟨0, hM⟩
  let idx₀ : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) j₀
  have hcoord_le := norm_coordLp_le (orthTargetElem M W hW (singleBumpSeq b₀ L₁ p₁) -
    orthTargetElem M W hW (singleBumpSeq b₀ L₁ p₂)) j₀
  rw [coordLp_sub, coordLp_orthTargetElem, coordLp_orthTargetElem,
    norm_sawtoothWalshCompLp_sub_eq hW idx₀
      (fun l hl _ ↦ by simp [singleBumpSeq, (hl.trans hLL₁).ne])] at hcoord_le
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hne
  have hlow := radHaar_dist_ge_of_diff (b₁ := singleBumpSeq b₀ L₁ p₁)
    (b₂ := singleBumpSeq b₀ L₁ p₂) (l₀ := L₁) (m₀ := m₀)
    (fun l hl _ ↦ by simp [singleBumpSeq, hl.ne]) (by simpa [singleBumpSeq] using hm₀)
  exact (mul_le_mul_of_nonneg_left hlow (by positivity)).trans hcoord_le

private lemma norm_coordLp_orthTargetElem_singleBump_sub_le {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (b₀ : SignSeq) {L₁ : ℕ} (hLL₁ : targetLevel M < L₁) (j : Fin M)
    (p : Fin (2 ^ L₁) → Bool) :
    ‖coordLp (orthTargetElem M W hW (singleBumpSeq b₀ L₁ p)) j -
        coordLp (orthTargetElem M W hW b₀) j‖ ≤
      (2 : ℝ) ^ targetLevel M * Real.sqrt 3 * (2 : ℝ) ^ (-(L₁ : ℤ)) := by
  let idx : Fin (2 ^ targetLevel M) := Fin.castLE (le_two_pow_targetLevel M) j
  rw [coordLp_orthTargetElem, coordLp_orthTargetElem, norm_sawtoothWalshCompLp_sub_eq hW idx
    (fun l hl _ ↦ by simp [singleBumpSeq, (hl.trans hLL₁).ne])]
  refine mul_le_mul_of_nonneg_left (norm_lp_top_le_of_ae_bound _ (by positivity) ?_) (by positivity)
  filter_upwards [Lp.coeFn_sub (radHaarLp (singleBumpSeq b₀ L₁ p)) (radHaarLp b₀),
    radHaarLp_ae_eq (singleBumpSeq b₀ L₁ p), radHaarLp_ae_eq b₀] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs]
  have h0_1 : waveletSeries (singleBumpSeq b₀ L₁ p) x =
      ∑' l, waveletLevel l (singleBumpSeq b₀ L₁ p) x := by
    simpa [waveletPartial_zero] using
      waveletSeries_sub_waveletPartial 0 (singleBumpSeq b₀ L₁ p) x
  have h0_2 : waveletSeries b₀ x = ∑' l, waveletLevel l b₀ x := by
    simpa [waveletPartial_zero] using waveletSeries_sub_waveletPartial 0 b₀ x
  have hdiff : waveletSeries (singleBumpSeq b₀ L₁ p) x - waveletSeries b₀ x =
      waveletLevel L₁ (singleBumpSeq b₀ L₁ p) x - waveletLevel L₁ b₀ x := by
    rw [h0_1, h0_2, ← (summable_waveletLevel _ x).tsum_sub (summable_waveletLevel _ x)]
    refine tsum_eq_single L₁ fun l hl ↦ ?_
    rw [waveletLevel_def, waveletLevel_def, sub_eq_zero]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [singleBumpSeq, hl]
  have hpow : (2 : ℝ) ^ (-((L₁ : ℤ) + 1)) + (2 : ℝ) ^ (-((L₁ : ℤ) + 1)) =
      (2 : ℝ) ^ (-(L₁ : ℤ)) := by
    rw [show -((L₁ : ℤ) + 1) = -1 + -(L₁ : ℤ) by ring, zpow_add₀ (by norm_num), zpow_neg_one]
    ring
  rw [hdiff]; linarith [abs_sub (waveletLevel L₁ (singleBumpSeq b₀ L₁ p) x) (waveletLevel L₁ b₀ x),
    abs_waveletLevel_le L₁ (singleBumpSeq b₀ L₁ p) x, abs_waveletLevel_le L₁ b₀ x]

/-- For every `M > 0`, Hadamard matrix `W`, and bit budget `N`, the joint minimax distortion over
`orthTargetClass M W hW` is strictly positive. -/
theorem jointMinimaxDistortion_pos {M : ℕ} (hM : 0 < M) (N : ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    0 < jointMinimaxDistortion M (orthTargetClass M W hW) N := by
  classical
  let L : ℕ := targetLevel M; let L₁ : ℕ := max L N + 1; have hLL₁ : L < L₁ := by omega
  have hcard : 2 ^ N < Fintype.card (Fin (2 ^ L₁) → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le)
  let b₀ : SignSeq := fun _ _ ↦ true
  let hOf : (Fin (2 ^ L₁) → Bool) → orthTargetClass M W hW := fun p ↦
    ⟨orthTargetElem M W hW (singleBumpSeq b₀ L₁ p),
      mem_orthTargetClass_iff.mpr ⟨singleBumpSeq b₀ L₁ p, rfl⟩⟩
  have : Nonempty (orthTargetClass M W hW) := (orthTargetClass_nonempty M W hW).to_subtype
  have : Nonempty (JointCodec M (orthTargetClass M W hW) N) := ⟨⟨fun _ _ ↦ false, fun _ ↦ 0⟩⟩
  let δ : ℝ := (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-((L₁ : ℤ) + 1))
  have hcodec_lb :
      ∀ c : JointCodec M (orthTargetClass M W hW) N, δ ≤ c.worstDistortion := fun c ↦ by
    obtain ⟨p₁, p₂, hne, htri⟩ := dist_le_two_worst_of_pigeonhole W hW hcard hOf c
    have h2pow : (2 : ℝ) ^ (-(L₁ : ℤ)) = 2 * (2 : ℝ) ^ (-((L₁ : ℤ) + 1)) := by
      rw [show -(L₁ : ℤ) = 1 + -((L₁ : ℤ) + 1) by ring, zpow_add₀ (by norm_num), zpow_one]
    have hdp := norm_orthTargetElem_singleBump_sub_ge hM W hW b₀ hLL₁ hne
    change (2 : ℝ) ^ L * Real.sqrt 3 * (2 : ℝ) ^ (-(L₁ : ℤ)) ≤ ‖(hOf p₁).1 - (hOf p₂).1‖ at hdp
    rw [h2pow] at hdp; linarith
  rw [jointMinimaxDistortion_eq, minimaxDistortion_def]
  exact (by positivity : 0 < δ).trans_le (le_ciInf hcodec_lb)

/-! ### 3. Zero-Pointwise-Error Witness (`M = 2`, `n = ![2, 2]`, `N = 4`) -/

private lemma dyadicU_mul_add_subset {l₁ l₂ i₁ t : ℕ} (hle : l₁ ≤ l₂)
    (ht : t < 2 ^ (l₂ - l₁)) : dyadicU l₂ (i₁ * 2 ^ (l₂ - l₁) + t) ⊆ dyadicU l₁ i₁ := by
  intro x hx; rw [mem_dyadicU] at hx ⊢; set d := l₂ - l₁
  have hdiv1 : (i₁ : ℝ) * (2 : ℝ) ^ d ≤ ((i₁ * 2 ^ d + t : ℕ) : ℝ) := by push_cast; nlinarith
  have hdiv2 : ((i₁ * 2 ^ d + t : ℕ) : ℝ) + 1 ≤ ((i₁ : ℝ) + 1) * (2 : ℝ) ^ d := by
    have ht' : (t : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast ht
    push_cast; linarith
  have hld : l₂ = l₁ + d := (Nat.add_sub_of_le hle).symm
  have hpow : (2 : ℝ) ^ (-(l₁ : ℤ)) = (2 : ℝ) ^ d * (2 : ℝ) ^ (-(l₂ : ℤ)) := by
    rw [show -(l₁ : ℤ) = (d : ℤ) + -(l₂ : ℤ) by omega, zpow_add₀ (by norm_num), zpow_natCast]
  have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (-(l₂ : ℤ)) := by positivity
  rw [hpow]
  exact ⟨by linarith [mul_le_mul_of_nonneg_right hdiv1 hpos2.le, hx.1],
    by linarith [mul_le_mul_of_nonneg_right hdiv2 hpos2.le, hx.2]⟩

private lemma le_norm_lp_top_of_pos_ae_unit (f : Lp ℝ ⊤ unitMeasure) {fn : ℝ → ℝ}
    (hae : (f : ℝ → ℝ) =ᵐ[unitMeasure] fn) {c : ℝ}
    (hpos : ∀ r < c, 0 < unitMeasure {x | r ≤ |fn x|}) : c ≤ ‖f‖ := by
  refine le_norm_lp_top_of_pos_measure f fun r hr ↦ ?_
  have hae_null : unitMeasure {x | fn x ≠ f x} = 0 := by rw [← ae_iff]; exact hae.symm
  by_contra hle
  have hzero : unitMeasure {x | r ≤ ‖f x‖} = 0 := le_antisymm (not_lt.mp hle) zero_le
  have hsub : {x | r ≤ |fn x|} ⊆ {x | r ≤ ‖f x‖} ∪ {x | fn x ≠ f x} := fun x hx ↦
    if heq : fn x = f x then Or.inl (by change r ≤ ‖f x‖; rwa [← heq, Real.norm_eq_abs])
    else Or.inr heq
  exact (hpos r hr).ne' (measure_mono_null hsub (measure_union_null hzero hae_null))

private lemma div_two_pow_sub_lt {l k : ℕ} (hl : k ≤ l) {v : ℕ} (hv : v < 2 ^ l) :
    v / 2 ^ (l - k) < 2 ^ k := by
  have hpow : 2 ^ l = 2 ^ (l - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel hl]
  exact Nat.div_lt_of_lt_mul (hpow ▸ hv)

private def seq32 (x : Bool × (Fin 4 → Bool)) : SignSeq := fun l m ↦
  if hl : 2 ≤ l then x.2 ⟨m.val / 2 ^ (l - 2), div_two_pow_sub_lt hl m.isLt⟩
  else if l = 1 then if m.val = 0 then x.1 else true
  else true

private lemma seq32_ge_two {x : Bool × (Fin 4 → Bool)} {l : ℕ} (hl : 2 ≤ l) (m : Fin (2 ^ l)) :
    seq32 x l m = x.2 ⟨m.val / 2 ^ (l - 2), div_two_pow_sub_lt hl m.isLt⟩ := by
  simp [seq32, hl]

private lemma radHaar_dist_seq32 {x₁ x₂ : Bool × (Fin 4 → Bool)} (hne : x₁ ≠ x₂) :
    (1 / 2 : ℝ) ≤ ‖radHaarLp (seq32 x₁) - radHaarLp (seq32 x₂)‖ := by
  let b₁ := seq32 x₁; let b₂ := seq32 x₂
  by_cases ha : x₁.1 = x₂.1
  · have hm_ex : ∃ m₀ : Fin 4, x₁.2 m₀ ≠ x₂.2 m₀ := by
      by_contra hall; push Not at hall; exact hne (Prod.ext ha (funext hall))
    rcases hm_ex with ⟨m₀, hm₀⟩
    have hm₀_lt : m₀.val < 2 ^ 2 := by simp
    have hm_opp : signVal (x₂.2 m₀) = -signVal (x₁.2 m₀) := by
      cases h1 : x₁.2 m₀ <;> cases h2 : x₂.2 m₀ <;> simp_all
    have hdiff_eq : restrictDyadic hm₀_lt (radHaarLp b₁) - restrictDyadic hm₀_lt (radHaarLp b₂) =
        (2 : ℝ) • (restrictDyadic hm₀_lt (radHaarLp b₁) -
          restrictDyadic hm₀_lt (radHaarPartialLp 2 b₁)) := by
      apply Lp.ext
      have hmem : ∀ᵐ y ∂dyadicMeasure 2 m₀.val, y ∈ dyadicU 2 m₀.val := by
        rw [dyadicMeasure_def]; exact ae_restrict_mem (measurableSet_dyadicU 2 m₀.val)
      filter_upwards [hmem,
        Lp.coeFn_sub (restrictDyadic hm₀_lt (radHaarLp b₁)) (restrictDyadic hm₀_lt (radHaarLp b₂)),
        Lp.coeFn_smul (2 : ℝ)
          (restrictDyadic hm₀_lt (radHaarLp b₁) - restrictDyadic hm₀_lt (radHaarPartialLp 2 b₁)),
        Lp.coeFn_sub (restrictDyadic hm₀_lt (radHaarLp b₁))
          (restrictDyadic hm₀_lt (radHaarPartialLp 2 b₁)),
        restrictDyadic_ae_eq hm₀_lt (radHaarLp b₁), restrictDyadic_ae_eq hm₀_lt (radHaarLp b₂),
        restrictDyadic_ae_eq hm₀_lt (radHaarPartialLp 2 b₁),
        ae_mono (dyadicMeasure_le_unitMeasure hm₀_lt) (radHaarLp_ae_eq b₁),
        ae_mono (dyadicMeasure_le_unitMeasure hm₀_lt) (radHaarLp_ae_eq b₂),
        ae_mono (dyadicMeasure_le_unitMeasure hm₀_lt) (radHaarPartialLp_ae_eq 2 b₁)] with
        y hyU h1 h2 h3 hrb1 hrb2 hrp hwb1 hwb2 hwp
      rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, hrb1, hrb2, hrp,
        hwb1, hwb2, hwp]
      have hp2 : waveletPartial 2 b₁ y = waveletPartial 2 b₂ y := waveletPartial_congr
        (fun l hl m ↦ by rcases (by omega : l = 0 ∨ l = 1) with rfl | rfl <;>
          simp [b₁, b₂, seq32, ha]) y
      have htail : waveletSeries b₂ y - waveletPartial 2 b₂ y =
          -(waveletSeries b₁ y - waveletPartial 2 b₁ y) := by
        rw [waveletSeries_sub_waveletPartial, waveletSeries_sub_waveletPartial, ← tsum_neg]
        refine tsum_congr fun r ↦ ?_; have hhl : 2 ≤ 2 + r := by omega
        by_cases hex : ∃ m : Fin (2 ^ (2 + r)), y ∈ dyadicU (2 + r) m.val
        · rcases hex with ⟨m, hym⟩
          have hdiv : (⟨m.val / 2 ^ (2 + r - 2), div_two_pow_sub_lt hhl m.isLt⟩ : Fin 4) =
              m₀ := Fin.ext (by
            by_contra hne0
            exact Set.disjoint_left.mp (dyadicU_disjoint hne0)
              (mem_dyadicU_div_of_le hhl hym).2 hyU)
          rw [waveletLevel_eq_single_on_dyadicU hym, waveletLevel_eq_single_on_dyadicU hym]
          dsimp only [b₁, b₂]; rw [seq32_ge_two hhl m, seq32_ge_two hhl m, hdiv, hm_opp]; ring
        · push Not at hex
          rw [waveletLevel_def, waveletLevel_def, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [haarChild_eq_zero_of_notMem (hex m), mul_zero, mul_zero, neg_zero]
      linarith
    have hsub := norm_restrictDyadic_le (L₀ := 2) (j := m₀.val) hm₀_lt (radHaarLp b₁ - radHaarLp b₂)
    rw [restrictDyadic_sub, hdiff_eq, norm_smul, Real.norm_ofNat,
      norm_restrictDyadic_radHaar_sub_partial hm₀_lt] at hsub
    norm_num at hsub; exact hsub
  · have h0 : (0 : ℕ) < 2 ^ 2 := by norm_num
    have hmin : ∀ l < 1, ∀ x ∈ dyadicU 2 0,
        waveletPartial (l + 1) b₁ x = waveletPartial (l + 1) b₂ x := fun l hl x _ ↦
      waveletPartial_congr (fun k hk _ ↦ by
        simp [b₁, b₂, seq32, show ¬ 2 ≤ k by omega, show k ≠ 1 by omega]) x
    have hdiff : ∃ x ∈ dyadicU 2 0, waveletPartial 2 b₁ x ≠ waveletPartial 2 b₂ x := by
      refine ⟨0, by rw [mem_dyadicU]; constructor <;> norm_num, ?_⟩
      have h0u : (0 : ℝ) ∈ dyadicU 1 0 := by rw [mem_dyadicU]; constructor <;> norm_num
      have h02 : (0 : ℝ) ∈ dyadicU 2 0 := by rw [mem_dyadicU]; constructor <;> norm_num
      rw [waveletPartial_succ 1, waveletPartial_succ 1, hmin 0 (by omega) 0 h02]
      intro heq; have hlev := add_left_cancel heq
      rw [waveletLevel_eq_single_on_dyadicU (m := (0 : Fin (2 ^ 1))) h0u,
        waveletLevel_eq_single_on_dyadicU (m := (0 : Fin (2 ^ 1))) h0u,
        Fin.val_zero, haarChild_on_left h02] at hlev
      have hs := mul_right_cancel₀ (by positivity : (2 : ℝ) ^ (-((1 : ℤ) + 1)) ≠ 0) hlev
      change signVal x₁.1 = signVal x₂.1 at hs
      cases h1 : x₁.1 <;> cases h2 : x₂.1
      · exact ha (h1.trans h2.symm)
      · rw [h1, h2] at hs; norm_num at hs
      · rw [h1, h2] at hs; norm_num at hs
      · exact ha (h1.trans h2.symm)
    have hlow := wavelet_distance_lower_of_level (L₀ := 2) (L := 1) (j := 0) h0 b₁ b₂ hmin hdiff
    have hsub := norm_restrictDyadic_le h0 (radHaarLp b₁ - radHaarLp b₂)
    rw [restrictDyadic_sub] at hsub
    rw [show (-max ((1 : ℕ) : ℤ) (((2 : ℕ) : ℤ) - 1)) = (-1 : ℤ) by norm_num,
      zpow_neg_one] at hlow
    exact (by norm_num : (1 / 2 : ℝ) ≤ 2⁻¹).trans (hlow.trans hsub)

private lemma bddBelow_jointWorstDistortion {M N : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (hneF : (orthTargetClass M W hW).Nonempty) :
    BddBelow (Set.range fun c : JointCodec M (orthTargetClass M W hW) N ↦ c.worstDistortion) := by
  have : Nonempty (orthTargetClass M W hW) := hneF.to_subtype
  refine ⟨0, ?_⟩; rintro _ ⟨c, rfl⟩
  dsimp only; rw [Codec.worstDistortion_def]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma bddBelow_sepWorstDistortion {M : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (hneF : (orthTargetClass M W hW).Nonempty) :
    BddBelow (Set.range fun c : SeparateCodec M (orthTargetClass M W hW) n ↦
      SeparateCodec.worstDistortion c) := by
  have : NeZero M := ⟨hM.ne'⟩; refine ⟨0, ?_⟩; rintro _ ⟨c, rfl⟩; dsimp only
  rw [SeparateCodec.worstDistortion_eq_iSup hneF (bddAbove_norm_orthTargetClass M W hW)]
  refine Real.iSup_nonneg fun j ↦ ?_
  have : Nonempty (marginalSet (orthTargetClass M W hW) j) :=
    let ⟨h, hh⟩ := hneF; ⟨⟨coordLp h j, mem_marginalSet hh j⟩⟩
  rw [Codec.worstDistortion_def]; exact Real.iSup_nonneg fun _ ↦ norm_nonneg _

private lemma card_midPrefix (L m : ℕ) :
    Fintype.card ((r : Fin m) → Fin (2 ^ (L + r.val)) → Bool) = 2 ^ (2 ^ (L + m) - 2 ^ L) := by
  have hsum_pow : ∀ k : ℕ, ∑ r ∈ Finset.range k, 2 ^ (L + r) = 2 ^ (L + k) - 2 ^ L := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show L + (k + 1) = L + k + 1 by omega, pow_succ']
      have hle : 2 ^ L ≤ 2 ^ (L + k) := Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right L k)
      omega
  calc Fintype.card ((r : Fin m) → Fin (2 ^ (L + r.val)) → Bool)
      = ∏ r : Fin m, 2 ^ (2 ^ (L + r.val)) := by
          rw [Fintype.card_pi]; exact Finset.prod_congr rfl fun r _ ↦ by simp
    _ = 2 ^ (∑ r ∈ Finset.range m, 2 ^ (L + r)) := by
          rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun r ↦ 2 ^ (L + r)) m]
    _ = 2 ^ (2 ^ (L + m) - 2 ^ L) := by rw [hsum_pow]

private lemma exists_zero_error_joint_codec
    (W : Matrix (Fin (2 ^ targetLevel 2)) (Fin (2 ^ targetLevel 2)) ℝ) (hW : W.IsHadamard) :
    let h₀ := orthTargetElem 2 W hW (fun _ _ ↦ true)
    have hh₀ : h₀ ∈ orthTargetClass 2 W hW := mem_orthTargetClass_iff.mpr ⟨fun _ _ ↦ true, rfl⟩
    ∃ cJ : JointCodec 2 (orthTargetClass 2 W hW) 4,
      cJ.worstDistortion ≤ Real.sqrt 3 / 2 ∧ cJ.apply ⟨h₀, hh₀⟩ = h₀ := by
  classical
  intro h₀ hh₀
  have hL : targetLevel 2 = 1 := by rw [targetLevel_eq]; decide
  have : Nonempty (orthTargetClass 2 W hW) := ⟨⟨h₀, hh₀⟩⟩
  let P2 := (l : Fin 2) → Fin (2 ^ l.val) → Bool
  have hcardP2 : Fintype.card P2 = 8 := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fin.prod_univ_two]
    norm_num
  let e2 : P2 ≃ Fin 8 := Fintype.equivFinOfCardEq hcardP2
  let e4 : (Fin 4 → Bool) ≃ Fin 16 := Fintype.equivFinOfCardEq (by simp)
  let cJ : JointCodec 2 (orthTargetClass 2 W hW) 4 :=
    { encode := fun h ↦ if h.1 = h₀ then e4.symm ⟨8, by norm_num⟩ else
        let b := Classical.choose (mem_orthTargetClass_iff.mp h.2)
        e4.symm (Fin.castLE (by norm_num) (e2 (fun l m ↦ b l.val m)))
      decode := fun bits ↦
        if hk : (e4 bits).val < 8 then jointTruncElem 2 W hW 2 (e2.symm ⟨(e4 bits).val, hk⟩)
        else h₀ }
  have happly_h0 : cJ.apply ⟨h₀, hh₀⟩ = h₀ := by
    rw [Codec.apply_def]; dsimp only [cJ]
    simp only [↓reduceIte, Equiv.apply_symm_apply, Fin.val_mk,
      Nat.not_lt.mpr (by norm_num : 8 ≤ 8), ↓reduceDIte]
  refine ⟨cJ, ?_, happly_h0⟩
  rw [Codec.worstDistortion_def]; refine ciSup_le fun h ↦ ?_
  by_cases hh : h.1 = h₀
  · have hsub : h = ⟨h₀, hh₀⟩ := Subtype.ext hh
    rw [hh, hsub, happly_h0, sub_self, norm_zero]; positivity
  · let b := Classical.choose (mem_orthTargetClass_iff.mp h.2)
    have hb : orthTargetElem 2 W hW b = h.1 :=
      Classical.choose_spec (mem_orthTargetClass_iff.mp h.2)
    have happly : cJ.apply h = jointTruncElem 2 W hW 2 (fun l m ↦ b l.val m) := by
      rw [Codec.apply_def]; dsimp only [cJ]
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hh]
      simp only [Equiv.apply_symm_apply, Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta,
        Equiv.symm_apply_apply]; rfl
    have hle := norm_orthTargetElem_sub_jointTruncElem_le (by norm_num : 0 < 2) W hW 2
      (by rw [hL]; norm_num) b
    rw [happly, ← hb]; rw [hL] at hle; norm_num at hle; linarith

private lemma jointMinimaxDistortion_two_four_eq
    (W : Matrix (Fin (2 ^ targetLevel 2)) (Fin (2 ^ targetLevel 2)) ℝ) (hW : W.IsHadamard) :
    jointMinimaxDistortion 2 (orthTargetClass 2 W hW) 4 = Real.sqrt 3 / 2 := by
  classical
  have hL : targetLevel 2 = 1 := by rw [targetLevel_eq]; decide
  have hneF := orthTargetClass_nonempty 2 W hW
  have : Nonempty (orthTargetClass 2 W hW) := hneF.to_subtype
  have : Nonempty (JointCodec 2 (orthTargetClass 2 W hW) 4) := ⟨⟨fun _ _ ↦ false, fun _ ↦ 0⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨c3, hc3_bd, _⟩ := exists_zero_error_joint_codec W hW
    rw [jointMinimaxDistortion_eq, minimaxDistortion_def]
    exact (ciInf_le (bddBelow_jointWorstDistortion W hW hneF) c3).trans hc3_bd
  · rw [jointMinimaxDistortion_eq, minimaxDistortion_def]; refine le_ciInf fun c ↦ ?_
    let hOf : (Bool × (Fin 4 → Bool)) → orthTargetClass 2 W hW := fun x ↦
      ⟨orthTargetElem 2 W hW (seq32 x), mem_orthTargetClass_iff.mpr ⟨seq32 x, rfl⟩⟩
    obtain ⟨x₁, x₂, hne, htri⟩ := dist_le_two_worst_of_pigeonhole W hW (by simp) hOf c
    have hcoord := norm_coordLp_le ((hOf x₁).1 - (hOf x₂).1) 0
    change ‖coordLp (orthTargetElem 2 W hW (seq32 x₁) - orthTargetElem 2 W hW (seq32 x₂)) 0‖ ≤
      ‖(hOf x₁).1 - (hOf x₂).1‖ at hcoord
    rw [coordLp_sub, coordLp_orthTargetElem, coordLp_orthTargetElem,
      norm_sawtoothWalshCompLp_sub_eq hW (Fin.castLE (le_two_pow_targetLevel 2) 0)
        (fun l hl _ ↦ by
          rw [hL] at hl; simp [seq32, show ¬ 2 ≤ l by omega, show l ≠ 1 by omega]), hL] at hcoord
    have hm : (2 : ℝ) ^ 1 * Real.sqrt 3 * (1 / 2) ≤
        (2 : ℝ) ^ 1 * Real.sqrt 3 * ‖radHaarLp (seq32 x₁) - radHaarLp (seq32 x₂)‖ :=
      mul_le_mul_of_nonneg_left (radHaar_dist_seq32 hne) (by positivity)
    linarith

private lemma exists_margin_trunc_codec {M : ℕ}
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    {K : ℕ} (hLK : targetLevel M < K) (j : Fin M) (n_j : ℕ)
    (hnj : 2 ^ K - 2 ^ targetLevel M ≤ n_j) :
    ∃ c : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet (orthTargetClass M W hW) j) n_j,
      c.worstDistortion ≤ Real.sqrt 3 * (2 : ℝ) ^ ((targetLevel M : ℤ) - (K : ℤ)) := by
  classical
  let L : ℕ := targetLevel M; let idx : Fin (2 ^ L) := Fin.castLE (le_two_pow_targetLevel M) j
  let P := (r : Fin (K - L)) → Fin (2 ^ (L + r.val)) → Bool
  have hcardP : Fintype.card P = 2 ^ (2 ^ K - 2 ^ L) := by
    rw [card_midPrefix L (K - L), show L + (K - L) = K by omega]
  have hle_card : Fintype.card P ≤ 2 ^ n_j := hcardP ▸ Nat.pow_le_pow_right (by norm_num) hnj
  let eP : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let eN : (Fin n_j → Bool) ≃ Fin (2 ^ n_j) := Fintype.equivFinOfCardEq (by simp)
  let seqOfP : P → SignSeq := fun p l m ↦ if h1 : L ≤ l then if h2 : l < K then
    p ⟨l - L, by omega⟩ (Fin.cast (by rw [Nat.add_sub_cancel' h1]) m) else true else true
  let decVal : P → Lp ℝ ⊤ unitMeasure := fun p ↦ ((2 : ℝ) ^ L * Real.sqrt 3) •
    (radHaarPartialLp K (seqOfP p) - radHaarPartialLp L (fun _ _ ↦ true))
  have : Nonempty (marginalSet (orthTargetClass M W hW) j) :=
    let ⟨h, hh⟩ := orthTargetClass_nonempty M W hW; ⟨⟨coordLp h j, mem_marginalSet hh j⟩⟩
  let c : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet (orthTargetClass M W hW) j) n_j :=
    { encode := fun g ↦
        let b₀ := Classical.choose (mem_orthTargetClass_iff.mp
          (Classical.choose_spec (mem_marginalSet_iff.mp g.2)).1)
        eN.symm (Fin.castLE hle_card (eP (fun r m ↦ twistSign L W idx b₀ (L + r.val) m)))
      decode := fun bits ↦ if hk : (eN bits).val < Fintype.card P then
        decVal (eP.symm ⟨(eN bits).val, hk⟩) else 0 }
  refine ⟨c, ?_⟩; rw [Codec.worstDistortion_def]; refine ciSup_le fun g ↦ ?_
  let b' := Classical.choose (mem_marginalSet_iff.mp g.2)
  have hb'_spec := Classical.choose_spec (mem_marginalSet_iff.mp g.2)
  let b₀ := Classical.choose (mem_orthTargetClass_iff.mp hb'_spec.1)
  have hb₀ : orthTargetElem M W hW b₀ = b' :=
    Classical.choose_spec (mem_orthTargetClass_iff.mp hb'_spec.1)
  let b := twistSign L W idx b₀; let p : P := fun r m ↦ b (L + r.val) m
  have happly : c.apply g = decVal p := by
    rw [Codec.apply_def]; dsimp only [c]
    simp only [Equiv.apply_symm_apply, Fin.val_castLE, Fin.isLt, ↓reduceDIte, Fin.eta,
      Equiv.symm_apply_apply]; rfl
  have hbg : coordLp b' j = g.1 := hb'_spec.2
  have hg_eq : g.1 = sawtoothWalshCompLp L W idx b₀ := by rw [← hbg, ← hb₀, coordLp_orthTargetElem]
  have hscale_g : (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ : ℝ) • g.1 =
      radHaarLp b - radHaarPartialLp L b := by
    rw [hg_eq]; have htw := twistSign_involutive L W idx b₀
    have hs := scale_sawtoothWalshCompLp_twistSign W hW idx b; dsimp only at hs; rwa [htw] at hs
  have hc_pos : (0 : ℝ) < (2 : ℝ) ^ L * Real.sqrt 3 := by positivity
  have hdiff_eq : (((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ : ℝ) • (g.1 - c.apply g) =
      radHaarLp b - radHaarPartialLp K b := by
    rw [smul_sub, hscale_g, happly]; dsimp only [decVal]
    rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]; apply Lp.ext
    filter_upwards [Lp.coeFn_sub (radHaarLp b - radHaarPartialLp L b)
        (radHaarPartialLp K (seqOfP p) - radHaarPartialLp L (fun _ _ ↦ true)),
      Lp.coeFn_sub (radHaarLp b) (radHaarPartialLp L b),
      Lp.coeFn_sub (radHaarPartialLp K (seqOfP p)) (radHaarPartialLp L (fun _ _ ↦ true)),
      Lp.coeFn_sub (radHaarLp b) (radHaarPartialLp K b),
      radHaarLp_ae_eq b, radHaarPartialLp_ae_eq L b, radHaarPartialLp_ae_eq K b,
      radHaarPartialLp_ae_eq K (seqOfP p), radHaarPartialLp_ae_eq L (fun _ _ ↦ true)] with
      x hx1 hx2 hx3 hx4 hrb hplb hpkb hpkp hpltr
    rw [hx1, Pi.sub_apply, hx2, Pi.sub_apply, hx3, Pi.sub_apply, hx4, Pi.sub_apply, hrb, hplb,
      hpkb, hpkp, hpltr]
    have htr : waveletPartial L (fun _ _ ↦ true) x = waveletPartial L (seqOfP p) x :=
      waveletPartial_congr (fun l hl _ ↦ by simp [seqOfP, not_le.mpr hl]) x
    have hsub_b : waveletPartial K b x - waveletPartial L b x =
        ∑ l ∈ Finset.Ico L K, waveletLevel l b x := by
      rw [waveletPartial_eq_sum, waveletPartial_eq_sum, ← Finset.sum_Ico_eq_sub _ hLK.le]
    have hsub_p : waveletPartial K (seqOfP p) x - waveletPartial L (fun _ _ ↦ true) x =
        ∑ l ∈ Finset.Ico L K, waveletLevel l (seqOfP p) x := by
      rw [htr, waveletPartial_eq_sum, waveletPartial_eq_sum, ← Finset.sum_Ico_eq_sub _ hLK.le]
    have heq_sum : ∑ l ∈ Finset.Ico L K, waveletLevel l (seqOfP p) x =
        ∑ l ∈ Finset.Ico L K, waveletLevel l b x := by
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [Finset.mem_Ico] at hl; rw [waveletLevel_def, waveletLevel_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [seqOfP, hl.1, ↓reduceDIte, hl.2]; dsimp only [p]
      rw [signSeq_eq_of_val b (Nat.add_sub_cancel' hl.1) rfl]
    linarith
  have htail_norm : ‖radHaarLp b - radHaarPartialLp K b‖ ≤ (2 : ℝ) ^ (-(K : ℤ)) := by
    refine norm_lp_top_le_of_ae_bound _ (by positivity) ?_
    filter_upwards [Lp.coeFn_sub (radHaarLp b) (radHaarPartialLp K b),
      radHaarLp_ae_eq b, radHaarPartialLp_ae_eq K b] with x hx1 hx2 hx3
    rw [hx1, Pi.sub_apply, hx2, hx3, Real.norm_eq_abs]
    exact abs_waveletSeries_sub_waveletPartial_le K b x
  have hnorm_sc : ‖(((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ : ℝ) • (g.1 - c.apply g)‖ =
      ((2 : ℝ) ^ L * Real.sqrt 3)⁻¹ * ‖g.1 - c.apply g‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  rw [← hdiff_eq, hnorm_sc, ← div_eq_inv_mul, div_le_iff₀ hc_pos] at htail_norm
  calc ‖g.1 - c.apply g‖ ≤ (2 : ℝ) ^ (-(K : ℤ)) * ((2 : ℝ) ^ L * Real.sqrt 3) := htail_norm
    _ = Real.sqrt 3 * (2 : ℝ) ^ ((L : ℤ) - (K : ℤ)) := by
        rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast]; ring

/-- Exact separate minimax distortion when `N / M = 2 ^ K - 2 ^ L` (`L < K`). -/
theorem sepMinimaxDistortion_eq_of_eq_two_pow_sub {M K : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ) (hW : W.IsHadamard)
    (hLK : targetLevel M < K)
    (hpow : (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n) / M =
      2 ^ K - 2 ^ targetLevel M) :
    sepMinimaxDistortion M (orthTargetClass M W hW) n =
      Real.sqrt 3 * (2 : ℝ) ^ ((targetLevel M : ℤ) - (K : ℤ)) := by
  have : NeZero M := ⟨hM.ne'⟩
  let L := targetLevel M; let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hnMin_eq : nMin = 2 ^ K - 2 ^ L := by simpa [Nat.mul_div_cancel_left _ hM] using hpow
  have hclog : Nat.clog 2 (nMin + 2 ^ L) = K := by
    rw [hnMin_eq, Nat.sub_add_cancel (Nat.pow_le_pow_right (by norm_num) hLK.le),
      Nat.clog_pow 2 K (by norm_num)]
  refine le_antisymm ?_ ?_
  · rw [sepMinimaxDistortion_eq_iSup (orthTargetClass_nonempty M W hW)
      (bddAbove_norm_orthTargetClass M W hW)]
    refine ciSup_le fun j ↦ ?_
    obtain ⟨c, hc⟩ := exists_margin_trunc_codec W hW hLK j (n j)
      (hnMin_eq ▸ Finset.inf'_le _ (Finset.mem_univ j))
    have : Nonempty (marginalSet (orthTargetClass M W hW) j) :=
      let ⟨h, hh⟩ := orthTargetClass_nonempty M W hW; ⟨⟨coordLp h j, mem_marginalSet hh j⟩⟩
    have hbdd : BddBelow (Set.range fun c' :
        Codec (Lp ℝ ⊤ unitMeasure) (marginalSet (orthTargetClass M W hW) j) (n j) ↦
        c'.worstDistortion) := ⟨0, by
      rintro _ ⟨c', rfl⟩; dsimp only; rw [Codec.worstDistortion_def]
      exact Real.iSup_nonneg fun _ ↦ norm_nonneg _⟩
    rw [minimaxDistortion_def]; exact (ciInf_le hbdd c).trans hc
  · have hsep := (wavelet_separated hM n W hW).1; rwa [hclog] at hsep

/-- **Zero-Pointwise-Error Witness** (`thm:approximation_gap` at `M = 2`, `n = ![2, 2]`, `N = 4`):
there exist a Hadamard matrix `W`, minimax-optimal joint and separate codecs `cJ`, `cS`, and an
explicit target `h₀ ∈ orthTargetClass 2 W hW` such that `cJ.apply ⟨h₀, hh₀⟩ = h₀` (`0` pointwise
error). This shows why the real-valued pointwise quotient in `thm:approximation_gap` carries the
benign nonzero-denominator guard `cJ.apply h ≠ h.1` (`thm_approximation_gap_pointwise_guarded`) or
cleared-denominator form (`thm_approximation_gap_pointwise_mul`). -/
theorem exists_optimal_joint_codec_zero_pointwise_error :
    ∃ (W : Matrix (Fin (2 ^ targetLevel 2)) (Fin (2 ^ targetLevel 2)) ℝ) (hW : W.IsHadamard)
      (cJ : JointCodec 2 (orthTargetClass 2 W hW) 4)
      (cS : SeparateCodec 2 (orthTargetClass 2 W hW) ![2, 2])
      (h₀ : Lp (Fin 2 → ℝ) ⊤ unitMeasure) (hh₀ : h₀ ∈ orthTargetClass 2 W hW),
      jointMinimaxDistortion 2 (orthTargetClass 2 W hW) 4 = Real.sqrt 3 / 2 ∧
      sepMinimaxDistortion 2 (orthTargetClass 2 W hW) ![2, 2] = Real.sqrt 3 / 2 ∧
      cJ.worstDistortion = jointMinimaxDistortion 2 (orthTargetClass 2 W hW) 4 ∧
      cS.worstDistortion = sepMinimaxDistortion 2 (orthTargetClass 2 W hW) ![2, 2] ∧
      cJ.apply ⟨h₀, hh₀⟩ = h₀ ∧ ‖h₀ - cJ.apply ⟨h₀, hh₀⟩‖ = 0 := by
  classical
  have hL : targetLevel 2 = 1 := by rw [targetLevel_eq]; decide
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, -1]
  have hW₀ : W₀.IsHadamard := by
    refine ⟨fun i j ↦ ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [W₀, Unitary.mem_iff_eq_one_or_eq_neg_one]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W₀, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [W₀, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
          Fin.sum_univ_two] <;> norm_num
  let e : Fin (2 ^ targetLevel 2) ≃ Fin 2 := Fin.castOrderIso (by rw [hL]; norm_num) |>.toEquiv
  let W : Matrix (Fin (2 ^ targetLevel 2)) (Fin (2 ^ targetLevel 2)) ℝ := W₀.submatrix e e
  have hW : W.IsHadamard := (Matrix.isHadamard_submatrix_equiv_iff e e).mpr hW₀
  let F := orthTargetClass 2 W hW
  let h₀ : Lp (Fin 2 → ℝ) ⊤ unitMeasure := orthTargetElem 2 W hW (fun _ _ ↦ true)
  have hh₀ : h₀ ∈ F := mem_orthTargetClass_iff.mpr ⟨fun _ _ ↦ true, rfl⟩
  have hneF : F.Nonempty := ⟨h₀, hh₀⟩; have : Nonempty F := hneF.to_subtype
  obtain ⟨cJ, hcJ_le, hcJ_apply_h0⟩ := exists_zero_error_joint_codec W hW
  have hcJ_err_h0 : ‖h₀ - cJ.apply ⟨h₀, hh₀⟩‖ = 0 := by rw [hcJ_apply_h0, sub_self, norm_zero]
  have hjoint_eq := jointMinimaxDistortion_two_four_eq W hW
  have hcJ_eq : cJ.worstDistortion = jointMinimaxDistortion 2 F 4 := by
    have hge : jointMinimaxDistortion 2 F 4 ≤ cJ.worstDistortion := by
      rw [jointMinimaxDistortion_eq, minimaxDistortion_def]
      exact ciInf_le (bddBelow_jointWorstDistortion W hW hneF) cJ
    linarith
  have hsep_eq : sepMinimaxDistortion 2 F ![2, 2] = Real.sqrt 3 / 2 := by
    have hinf : Finset.univ.inf' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩ (![2, 2] : Fin 2 → ℕ) = 2 :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2)))
        (Finset.le_inf' _ _ fun j _ ↦ by fin_cases j <;> norm_num)
    have hpow : (2 * Finset.univ.inf' ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
        (![2, 2] : Fin 2 → ℕ)) / 2 = 2 ^ 2 - 2 ^ targetLevel 2 := by rw [hinf, hL]; norm_num
    have heq := sepMinimaxDistortion_eq_of_eq_two_pow_sub (by norm_num : 0 < 2) ![2, 2] W hW
      (by rw [hL]; norm_num) hpow
    rw [hL] at heq; norm_num at heq
    change sepMinimaxDistortion 2 F ![2, 2] = Real.sqrt 3 / 2; linarith
  have hex_cS : ∀ j : Fin 2, ∃ cj : Codec (Lp ℝ ⊤ unitMeasure) (marginalSet F j)
      ((![2, 2] : Fin 2 → ℕ) j), cj.worstDistortion ≤ Real.sqrt 3 / 2 := fun j ↦ by
    obtain ⟨cj, hcj⟩ := exists_margin_trunc_codec W hW (K := 2) (by rw [hL]; norm_num) j
      ((![2, 2] : Fin 2 → ℕ) j) (by rw [hL]; fin_cases j <;> norm_num)
    rw [hL] at hcj; norm_num at hcj; exact ⟨cj, by linarith⟩
  choose cS hcS using hex_cS
  have hcS_le : SeparateCodec.worstDistortion cS ≤ Real.sqrt 3 / 2 := by
    rw [SeparateCodec.worstDistortion_eq_iSup hneF (bddAbove_norm_orthTargetClass 2 W hW)]
    exact ciSup_le hcS
  have hcS_eq : SeparateCodec.worstDistortion cS = sepMinimaxDistortion 2 F ![2, 2] := by
    have hge : sepMinimaxDistortion 2 F ![2, 2] ≤ SeparateCodec.worstDistortion cS := by
      rw [sepMinimaxDistortion_eq]
      exact ciInf_le (bddBelow_sepWorstDistortion (by norm_num : 0 < 2) ![2, 2] W hW hneF) cS
    linarith
  exact ⟨W, hW, cJ, cS, h₀, hh₀, hjoint_eq, hsep_eq, hcJ_eq, hcS_eq, hcJ_apply_h0, hcJ_err_h0⟩

/-! ### 4. Minimax Gap (`thm:approximation_gap` Minimax Form) -/

private lemma gap_factor_le_ratio {M N nMin : ℕ} (hM : 0 < M) (hn : 2 ≤ nMin) (hN : N = M * nMin)
    {sep joint : ℝ} (hjoint_pos : 0 < joint)
    (hsep : ((2 : ℝ) ^ ((targetLevel M : ℤ) - 1) * Real.sqrt 3) /
      ((nMin : ℝ) + (2 : ℝ) ^ targetLevel M) ≤ sep)
    (hjoint : joint ≤ ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) / ((N : ℝ) + 1)) :
    ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ))) ≤ sep / joint := by
  let L : ℕ := targetLevel M
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < nMin := by positivity
  have hN_pos : (0 : ℝ) < N := by rw [hN]; positivity
  have hN_real : (N : ℝ) = (M : ℝ) * (nMin : ℝ) := by exact_mod_cast hN
  have h2L_lt : (2 : ℝ) ^ L < 2 * (M : ℝ) := by exact_mod_cast two_pow_targetLevel_lt_two_mul hM
  have hden1 : (0 : ℝ) < (nMin : ℝ) + (2 : ℝ) ^ L := by positivity
  have hden2 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hdiv_sep : (((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((nMin : ℝ) + (2 : ℝ) ^ L)) /
      (((2 : ℝ) ^ ((L : ℤ) + 1) * Real.sqrt 3) / ((N : ℝ) + 1)) ≤ sep / joint :=
    (div_le_div_of_nonneg_right hsep (by positivity)).trans
      (div_le_div_of_nonneg_left (le_trans (by positivity) hsep) hjoint_pos hjoint)
  have hpow_ratio : ((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) /
      ((2 : ℝ) ^ ((L : ℤ) + 1) * Real.sqrt 3) = 1 / 4 := by
    rw [show (2 : ℝ) ^ ((L : ℤ) + 1) = 4 * (2 : ℝ) ^ ((L : ℤ) - 1) by
      rw [show (L : ℤ) + 1 = 2 + ((L : ℤ) - 1) by ring, zpow_add₀ (by norm_num)]; norm_num]
    have hne1 : (2 : ℝ) ^ ((L : ℤ) - 1) ≠ 0 := by positivity
    have hne3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp
  have hrearr : ∀ a b c d : ℝ, (a / b) / (c / d) = (a / c) * (d / b) := fun a b c d ↦ by
    simp only [div_eq_mul_inv, inv_inv, mul_inv]; ring
  have hsimp : (((2 : ℝ) ^ ((L : ℤ) - 1) * Real.sqrt 3) / ((nMin : ℝ) + (2 : ℝ) ^ L)) /
      (((2 : ℝ) ^ ((L : ℤ) + 1) * Real.sqrt 3) / ((N : ℝ) + 1)) =
      ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + (2 : ℝ) ^ L * (M : ℝ) / (N : ℝ))) := by
    rw [hrearr, hpow_ratio, hN_real]; field_simp
  have hden_le : 1 + (2 : ℝ) ^ L * (M : ℝ) / (N : ℝ) ≤ 1 + 2 * (M : ℝ) ^ 2 / (N : ℝ) := by
    have hmul : (2 : ℝ) ^ L * (M : ℝ) ≤ 2 * (M : ℝ) * (M : ℝ) :=
      mul_le_mul_of_nonneg_right h2L_lt.le hM_pos.le
    have hdiv : (2 : ℝ) ^ L * (M : ℝ) / (N : ℝ) ≤ (2 * (M : ℝ) ^ 2) / (N : ℝ) := by
      rw [show 2 * (M : ℝ) ^ 2 = 2 * (M : ℝ) * (M : ℝ) by ring]
      exact div_le_div_of_nonneg_right hmul hN_pos.le
    linarith
  have hmul_le := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 1 + 1 / (N : ℝ))
      (by positivity : (0 : ℝ) < 1 + (2 : ℝ) ^ L * (M : ℝ) / (N : ℝ)) hden_le)
    (by positivity : 0 ≤ (M : ℝ) / 4)
  linarith

/-- **Minimax Gap** (`thm:approximation_gap`, codec worst-case distortion ratio):
for every `M > 0`, `n : Fin M → ℕ` with `∀ i, 2 ≤ n i`, `N = M * min_i n_i`, any separate codec
`cS`, and any joint codec `cJ` satisfying the joint truncation upper bound, the worst-case
distortion ratio `cS.worstDistortion / cJ.worstDistortion` exhibits the `(M / 4)` gap. -/
theorem thm_approximation_gap_minimax {M : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (hn : ∀ i, 2 ≤ n i)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) (cS : SeparateCodec M (orthTargetClass M W hW) n)
    (cJ : JointCodec M (orthTargetClass M W hW)
      (M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n))
    (hcJ : cJ.worstDistortion ≤
      ((2 : ℝ) ^ ((targetLevel M : ℤ) + 1) * Real.sqrt 3) /
        (((M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n : ℕ) : ℝ) + 1)) :
    let N := M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ))) ≤
      cS.worstDistortion / cJ.worstDistortion := by
  intro N
  let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hnMin : 2 ≤ nMin := Finset.le_inf' _ _ fun i _ ↦ hn i
  have hneF := orthTargetClass_nonempty M W hW
  have : Nonempty (orthTargetClass M W hW) := hneF.to_subtype
  have hjoint_pos : 0 < cJ.worstDistortion := by
    have hpos := jointMinimaxDistortion_pos hM N W hW
    rw [jointMinimaxDistortion_eq, minimaxDistortion_def] at hpos
    exact hpos.trans_le (ciInf_le (bddBelow_jointWorstDistortion W hW hneF) cJ)
  have hsep_lb : ((2 : ℝ) ^ ((targetLevel M : ℤ) - 1) * Real.sqrt 3) /
      ((nMin : ℝ) + (2 : ℝ) ^ targetLevel M) ≤ cS.worstDistortion := by
    have hws := wavelet_separated hM n W hW
    have hci : sepMinimaxDistortion M (orthTargetClass M W hW) n ≤ cS.worstDistortion := by
      rw [sepMinimaxDistortion_eq]; exact ciInf_le (bddBelow_sepWorstDistortion hM n W hW hneF) cS
    exact (hws.2.trans hws.1).trans hci
  exact gap_factor_le_ratio hM hnMin rfl hjoint_pos hsep_lb hcJ

/-- **Minimax Ratio** (`thm:approximation_gap`, minimax distortion ratio):
the exact minimax ratio `sepMinimaxDistortion / jointMinimaxDistortion` satisfies the `(M / 4)`
lower bound unconditionally for all `M > 0`, `n` with `∀ i, 2 ≤ n i`, and `N = M * min_i n_i`. -/
theorem thm_approximation_gap_minimax_ratio {M : ℕ} (hM : 0 < M) (n : Fin M → ℕ)
    (hn : ∀ i, 2 ≤ n i)
    (W : Matrix (Fin (2 ^ targetLevel M)) (Fin (2 ^ targetLevel M)) ℝ)
    (hW : W.IsHadamard) :
    let N := M * Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
    ((M : ℝ) / 4) * ((1 + 1 / (N : ℝ)) / (1 + 2 * (M : ℝ) ^ 2 / (N : ℝ))) ≤
      sepMinimaxDistortion M (orthTargetClass M W hW) n /
        jointMinimaxDistortion M (orthTargetClass M W hW) N := by
  intro N
  let nMin := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ n
  have hnMin : 2 ≤ nMin := Finset.le_inf' _ _ fun i _ ↦ hn i
  have hN_ge : 2 ^ targetLevel M ≤ N := by
    have hlt := two_pow_targetLevel_lt_two_mul hM
    have hmul : 2 * M ≤ M * nMin := by nlinarith
    have hN_eq : N = M * nMin := rfl
    omega
  have hws := wavelet_separated hM n W hW
  exact gap_factor_le_ratio hM hnMin rfl (jointMinimaxDistortion_pos hM N W hW)
    (hws.2.trans hws.1) (wavelet_joint hM hN_ge W hW)


end Papers.arxiv_2606_16028
