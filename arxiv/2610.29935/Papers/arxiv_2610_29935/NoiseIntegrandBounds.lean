module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damiano Greco, Tadahiro Oh, Philippe Sosoe,
   Yuzhao Wang, "Normal form approach to unconditional well-posedness of the periodic stochastic
   Korteweg-de Vries equation with an additive noise", arXiv:2610.29935,
   https://arxiv.org/abs/2610.29935. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2610_29935.QuadrilinearAndDriftBounds

/-!
# Multiplicative Noise-Integrand Bounds, Tail Decay, and Galerkin Cutoff Agreement

This module establishes the Fourier-mode $\ell^2_s$ bounds for the multiplicative stochastic
integrands $\Gamma^{(2)}$, $\Gamma^{(3), 1}$, $\Gamma^{(3), 2}$ (supporting Lemmas 4.8
and 4.9), the $(N + 1)^{-1/4}$ high-frequency tail estimate supporting eq. (5.6) (`JJ2`), and
low-frequency Galerkin cutoff agreement (`M = some N` vs. `M = none` when `4 * L ≤ N`).

## Main declarations

* `Papers.arxiv_2610_29935.opGamma2Coeff_l2s_bound`,
  `Papers.arxiv_2610_29935.opGamma2Coeff_tail_l2_bound`,
  `Papers.arxiv_2610_29935.opGamma31Coeff_l2s_bound`,
  `Papers.arxiv_2610_29935.opGamma32Coeff_l2s_bound`.
* `Papers.arxiv_2610_29935.opB2Coeff_some_eq_none_of_supp` and sibling `4 * L ≤ N` Galerkin
  agreement lemmas for all normal-form operators.

## Source correspondence

* Section 4.2 and Section 5.1 of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2610_29935

/-! ### Multiplicative Noise Integrands $\Gamma^{(2)}$, $\Gamma^{(3), 1}$, $\Gamma^{(3), 2}$ and
Tail Bound (eq. (5.6)) -/

/-- Quantitative $\ell^2_s$ bound for $\Gamma^{(2)}$ (supporting Lemma 4.8). -/
theorem opGamma2Coeff_l2s_bound {s : ℝ} (hs : 0 ≤ s) (K : ℝ) (M : Option ℕ) (t : ℝ)
    {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opGamma2Coeff K M t a b n‖ ^ 2) ∧
      l2sNorm s (opGamma2Coeff K M t a b) ≤ constGamma2 * l2sNorm s a * l2sNorm s b := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA1c_bilinear_majorant hs
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s b) K M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha' hb' ha_le hb_le
  have hterm : ∀ n n₁ : ℤ,
      ‖if memA1c K M n n₁ (n - n₁) then
          oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0‖ ≤
        if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ else 0 := by
    intro n n₁
    by_cases h : memA1c K M n n₁ (n - n₁)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast
      exact le_rfl
    · simp [h]
  have hmode_c : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
        ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0) :=
    fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opGamma2Coeff K M t a b n‖ ≤
      (2 / 3 : ℝ) * ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ else 0 := by
    intro n
    rw [opGamma2Coeff_def, norm_mul, norm_neg, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  set D : ℝ := 2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    l2sNorm s a * l2sNorm s b
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (by positivity) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 3) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constGamma2]; ring

/-- High-frequency truncated coefficient $\Gamma^{(2)}_N$ restricting $|n_1| \le N$ and
$|n - n_1| \le N$ (eq. (5.6) `JJ2`). -/
def opGamma2TruncCoeff (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) : ℂ :=
  -(2 / 3 : ℂ) *
    ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
      oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
        ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0

theorem opGamma2TruncCoeff_def (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ) (a b : ℤ → ℂ) (n : ℤ) :
    opGamma2TruncCoeff N K M t a b n = -(2 / 3 : ℂ) *
      ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
        oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0 := by rfl

theorem opGamma2TruncCoeff_zero_mode {K : ℝ} (hK : 0 ≤ K) (N : ℕ) (M : Option ℕ) (t : ℝ)
    (a b : ℤ → ℂ) : opGamma2TruncCoeff N K M t a b 0 = 0 := by
  rw [opGamma2TruncCoeff_def]
  have h0 : ∀ n₁ : ℤ, ¬ memA1c K M 0 n₁ (-n₁) :=
    fun n₁ ↦ by simpa using not_memA1c_zero hK M n₁ (0 - n₁)
  simp [h0]

theorem opGamma2TruncCoeff_neg (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, a (-k) = star (a k)) (hb : ∀ k, b (-k) = star (b k)) (n : ℤ) :
    opGamma2TruncCoeff N K M t a b (-n) = star (opGamma2TruncCoeff N K M t a b n) := by
  rw [opGamma2TruncCoeff_def, opGamma2TruncCoeff_def]
  have heq_sum : (∑' n₁ : ℤ,
      if memA1c K M (-n) n₁ (-n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |-n - n₁| ≤ (N : ℤ) then
        oscPhase t (modulation (-n) n₁ (-n - n₁) - (-n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((-n - n₁ : ℤ) : ℂ)) * a n₁ * b (-n - n₁) else 0) =
      star (∑' n₁ : ℤ,
        if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
          oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0) := by
    let F : ℤ → ℂ := fun n₁ ↦
      if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
        oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0
    have hF_fin : Summable F := by
      refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n₁ hn₁ ↦ ?_
      have hnot : ¬ |n₁| ≤ (N : ℤ) := fun h ↦ hn₁ (Finset.mem_Icc.2 (abs_le.1 h))
      simp [F, hnot]
    change _ = (Complex.conjCLE : ℂ →L[ℝ] ℂ) (∑' n₁ : ℤ, F n₁)
    rw [ContinuousLinearMap.map_tsum _ hF_fin, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun n₁ ↦ ?_
    simp only [Equiv.neg_apply, F]
    have hsub : -n - -n₁ = -(n - n₁) := by ring
    have habs1 : |-n₁| = |n₁| := abs_neg n₁
    have habs2 : |-(n - n₁)| = |n - n₁| := abs_neg _
    rw [hsub, habs1, habs2]
    have hiff : (memA1c K M (-n) (-n₁) (-(n - n₁)) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ)) ↔
        (memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ)) :=
      and_congr_left' memA1c_neg
    simp only [hiff]
    split_ifs with hc
    · have hph : modulation (-n) (-n₁) (-(n - n₁)) - (-(n - n₁)) ^ 3 =
          -(modulation n n₁ (n - n₁) - (n - n₁) ^ 3) := by rw [modulation_neg]; ring
      rw [hph, oscPhase_neg_freq, ha n₁, hb (n - n₁)]
      change _ = star (_ * _ * _)
      simp only [Complex.star_def, map_mul, map_div₀, map_intCast, Int.cast_neg, neg_mul,
        mul_neg, neg_neg]
    · simp
  rw [heq_sum, star_mul', show star (-(2 / 3 : ℂ)) = -(2 / 3 : ℂ) by simp, mul_comm]

/-- Quantitative $(N + 1)^{-1/4}$ decay in $\ell^2(\mathbb{Z})$ for the high-frequency tail
$\Gamma^{(2)} - \Gamma^{(2)}_N$ (supporting eq. (5.6) `JJ2` in Lemma 5.1). -/
theorem opGamma2Coeff_tail_l2_bound (N : ℕ) (K : ℝ) (M : Option ℕ) (t : ℝ)
    {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * 0) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * 0) n * ‖b n‖ ^ 2)) :
    Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * 0) n *
        ‖opGamma2Coeff K M t a b n - opGamma2TruncCoeff N K M t a b n‖ ^ 2) ∧
      l2sNorm 0 (fun n ↦ opGamma2Coeff K M t a b n - opGamma2TruncCoeff N K M t a b n) ≤
        constGamma2Tail * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) * l2sNorm 0 a * l2sNorm 0 b := by
  have ha0 : Summable (fun k : ℤ ↦ ‖a k‖ ^ 2) :=
    ha.congr fun k ↦ by simp [TauCeti.CircleSobolev.weight_zero_left]
  have hb0 : Summable (fun k : ℤ ↦ ‖b k‖ ^ 2) :=
    hb.congr fun k ↦ by simp [TauCeti.CircleSobolev.weight_zero_left]
  obtain ⟨hb1_mode, hb1_sum, hb1_le⟩ := bilinear_weight_kernel_l2
    (by norm_num : -(3 / 4 : ℝ) < -1 / 2)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha0 hb0
  obtain ⟨hb2_mode, hb2_sum, hb2_le⟩ := bilinear_weight_kernel_l2
    (by norm_num : -(3 / 4 : ℝ) < -1 / 2)
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hb0 ha0
  have hfull_mode := (opGamma2Coeff_l2s_bound le_rfl K M t ha hb).1
  have htrunc_mode : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦
      if memA1c K M n n₁ (n - n₁) ∧ |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) then
        oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
          ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0) := by
    intro n
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(N : ℤ)) (N : ℤ)) fun n₁ hn₁ ↦ ?_
    have hnot : ¬ |n₁| ≤ (N : ℤ) := fun h ↦ hn₁ (Finset.mem_Icc.2 (abs_le.1 h))
    simp [hnot]
  set δN : ℝ := (2 : ℝ) ^ (3 / 4 : ℝ) * ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ))
  have hδN : 0 ≤ δN := by dsimp only [δN]; positivity
  have htail_ker : ∀ {k : ℤ}, k ≠ 0 → ¬ |k| ≤ (N : ℤ) →
      |(k : ℝ)|⁻¹ ≤ δN * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) k := by
    intro k hk0 hnot
    have hk_ge : (N : ℤ) + 1 ≤ |k| := by omega
    have hk_real : (N : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast hk_ge
    have hk_pos : 0 < |(k : ℝ)| := by linarith
    have hN1_pos : 0 < (N : ℝ) + 1 := by positivity
    have hpow1 : |(k : ℝ)| ^ (-(1 / 4 : ℝ)) ≤ ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hk_pos.le, Real.rpow_neg hN1_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hN1_pos _)
        (Real.rpow_le_rpow hN1_pos.le hk_real (by norm_num))
    have hpow2 : |(k : ℝ)| ^ (-(3 / 4 : ℝ)) ≤
        (2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) k := by
      have h1k : (1 : ℝ) ≤ |(k : ℝ)| := one_le_abs_z hk0
      rw [TauCeti.CircleSobolev.weight_def, Real.rpow_neg hk_pos.le,
        Real.rpow_neg (by positivity), ← Real.inv_rpow hk_pos.le,
        ← Real.inv_rpow (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      rw [inv_le_iff_one_le_mul₀ hk_pos, mul_right_comm, ← div_eq_mul_inv,
        one_le_div (by positivity)]
      linarith
    have hsplit : |(k : ℝ)|⁻¹ = |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (-(3 / 4 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hk_pos]
      congr 1; norm_num
    rw [hsplit]
    calc |(k : ℝ)| ^ (-(1 / 4 : ℝ)) * |(k : ℝ)| ^ (-(3 / 4 : ℝ))
        ≤ ((N : ℝ) + 1) ^ (-(1 / 4 : ℝ)) *
            ((2 : ℝ) ^ (3 / 4 : ℝ) * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) k) :=
          mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
      _ = δN * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) k := by dsimp only [δN]; ring
  let G₁ : ℤ → ℝ := fun n ↦ ∑' n₁ : ℤ,
    TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ * ‖a n₁‖ * ‖b (n - n₁)‖
  let G₂ : ℤ → ℝ := fun n ↦ ∑' n₂ : ℤ,
    TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₂ * ‖b n₂‖ * ‖a (n - n₂)‖
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight 0 n *
        ‖opGamma2Coeff K M t a b n - opGamma2TruncCoeff N K M t a b n‖ ≤
        ((2 / 3 : ℝ) * δN) * (G₁ n + G₂ n) := by
    intro n
    rw [TauCeti.CircleSobolev.weight_zero_left, one_mul]
    have hdiff_eq : opGamma2Coeff K M t a b n - opGamma2TruncCoeff N K M t a b n =
        -(2 / 3 : ℂ) * ∑' n₁ : ℤ,
          if memA1c K M n n₁ (n - n₁) ∧ ¬ (|n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ)) then
            oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
              ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0 := by
      rw [opGamma2Coeff_def, opGamma2TruncCoeff_def, ← mul_sub,
        ← (hfull_mode n).tsum_sub (htrunc_mode n)]
      congr 1; refine tsum_congr fun n₁ ↦ ?_
      by_cases h1 : memA1c K M n n₁ (n - n₁)
      · by_cases h2 : |n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ) <;> simp [h1, h2]
      · simp [h1]
    rw [hdiff_eq, norm_mul, norm_neg, show ‖(2 / 3 : ℂ)‖ = (2 / 3 : ℝ) by norm_num]
    have hb2_shift : Summable (fun n₁ : ℤ ↦
        TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - n₁) * ‖b (n - n₁)‖ * ‖a n₁‖) :=
      ((Equiv.subLeft n).summable_iff.2 (hb2_mode n)).congr fun n₁ ↦ by
        simp only [Function.comp_apply, Equiv.subLeft_apply, sub_sub_cancel]
    have hterm : ∀ n₁ : ℤ,
        ‖if memA1c K M n n₁ (n - n₁) ∧ ¬ (|n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ)) then
            oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
              ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0‖ ≤
          δN * (TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ * ‖a n₁‖ * ‖b (n - n₁)‖ +
            TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - n₁) * ‖b (n - n₁)‖ * ‖a n₁‖) := by
      intro n₁
      by_cases hc : memA1c K M n n₁ (n - n₁) ∧ ¬ (|n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ))
      · obtain ⟨hmem, hnot⟩ := hc
        obtain ⟨hn1, hn2, _, _, _⟩ := (memA1c_iff _ _ _ _ _).1 hmem
        simp only [hmem, hnot, and_self, not_false_eq_true, ↓reduceIte, norm_mul, norm_div,
          norm_oscPhase, one_div, Complex.norm_intCast]
        have hx1 : (1 : ℝ) ≤ |(n₁ : ℝ)| := one_le_abs_z hn1
        have hx2 : (1 : ℝ) ≤ |((n - n₁ : ℤ) : ℝ)| := one_le_abs_z hn2
        by_cases hle1 : |n₁| ≤ (N : ℤ)
        · have hnot2 : ¬ |n - n₁| ≤ (N : ℤ) := fun h ↦ hnot ⟨hle1, h⟩
          have hd : (|(n₁ : ℝ)| * |((n - n₁ : ℤ) : ℝ)|)⁻¹ ≤ |((n - n₁ : ℤ) : ℝ)|⁻¹ := by
            rw [inv_le_inv₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
            exact le_mul_of_one_le_left (by linarith) hx1
          have hker := hd.trans (htail_ker hn2 hnot2)
          have hnn1 : 0 ≤ TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ * ‖a n₁‖ *
              ‖b (n - n₁)‖ :=
            mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
              (norm_nonneg _)
          have hm := mul_le_mul_of_nonneg_right hker
            (mul_nonneg (norm_nonneg (a n₁)) (norm_nonneg (b (n - n₁))))
          linarith [show (|(n₁ : ℝ)| * |((n - n₁ : ℤ) : ℝ)|)⁻¹ * (‖a n₁‖ * ‖b (n - n₁)‖) =
              (|(n₁ : ℝ)| * |((n - n₁ : ℤ) : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ by ring,
            show δN * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - n₁) *
                (‖a n₁‖ * ‖b (n - n₁)‖) =
              δN * (TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - n₁) *
                ‖b (n - n₁)‖ * ‖a n₁‖) by ring,
            mul_nonneg hδN hnn1]
        · have hd : (|(n₁ : ℝ)| * |((n - n₁ : ℤ) : ℝ)|)⁻¹ ≤ |(n₁ : ℝ)|⁻¹ := by
            rw [inv_le_inv₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
            exact le_mul_of_one_le_right (by linarith) hx2
          have hker := hd.trans (htail_ker hn1 hle1)
          have hnn2 : 0 ≤ TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - n₁) *
              ‖b (n - n₁)‖ * ‖a n₁‖ :=
            mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
              (norm_nonneg _)
          have hm := mul_le_mul_of_nonneg_right hker
            (mul_nonneg (norm_nonneg (a n₁)) (norm_nonneg (b (n - n₁))))
          linarith [show (|(n₁ : ℝ)| * |((n - n₁ : ℤ) : ℝ)|)⁻¹ * (‖a n₁‖ * ‖b (n - n₁)‖) =
              (|(n₁ : ℝ)| * |((n - n₁ : ℤ) : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ by ring,
            show δN * TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ *
                (‖a n₁‖ * ‖b (n - n₁)‖) =
              δN * (TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₁ *
                ‖a n₁‖ * ‖b (n - n₁)‖) by ring,
            mul_nonneg hδN hnn2]
      · simp only [hc, ↓reduceIte, norm_zero]
        exact mul_nonneg hδN (add_nonneg
          (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
            (norm_nonneg _))
          (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
            (norm_nonneg _)))
    have hdom := ((hb1_mode n).add hb2_shift).mul_left δN
    have hsum_c := Summable.of_norm_bounded hdom hterm
    have hG2_eq : (∑' n₁ : ℤ,
        TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) (n - n₁) * ‖b (n - n₁)‖ * ‖a n₁‖) = G₂ n := by
      dsimp only [G₂]
      rw [← (Equiv.subLeft n).tsum_eq (fun n₂ ↦
        TauCeti.CircleSobolev.weight (-(3 / 4 : ℝ)) n₂ * ‖b n₂‖ * ‖a (n - n₂)‖)]
      refine tsum_congr fun n₁ ↦ ?_
      simp only [Equiv.subLeft_apply, sub_sub_cancel]
    have hle_sum : ‖∑' n₁ : ℤ,
        if memA1c K M n n₁ (n - n₁) ∧ ¬ (|n₁| ≤ (N : ℤ) ∧ |n - n₁| ≤ (N : ℤ)) then
          oscPhase t (modulation n n₁ (n - n₁) - (n - n₁) ^ 3) /
            ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) * a n₁ * b (n - n₁) else 0‖ ≤
        δN * (G₁ n + G₂ n) := by
      refine (norm_tsum_le_tsum_norm hsum_c.norm).trans
        ((hsum_c.norm.tsum_le_tsum hterm hdom).trans_eq ?_)
      rw [tsum_mul_left, (hb1_mode n).tsum_add hb2_shift, hG2_eq]
    calc (2 / 3 : ℝ) * _ ≤ (2 / 3 : ℝ) * (δN * (G₁ n + G₂ n)) :=
          mul_le_mul_of_nonneg_left hle_sum (by norm_num)
      _ = ((2 / 3 : ℝ) * δN) * (G₁ n + G₂ n) := by ring
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set A : ℝ := Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k) *
    l2sNorm 0 a * l2sNorm 0 b
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)
  have ha0_eq : (∑' k : ℤ, ‖a k‖ ^ 2) = l2sNorm 0 a ^ 2 := by
    rw [l2sNorm_sq]; simp [TauCeti.CircleSobolev.weight_zero_left]
  have hb0_eq : (∑' k : ℤ, ‖b k‖ ^ 2) = l2sNorm 0 b ^ 2 := by
    rw [l2sNorm_sq]; simp [TauCeti.CircleSobolev.weight_zero_left]
  have hG1_le : (∑' n : ℤ, G₁ n ^ 2) ≤ A ^ 2 := by
    refine hb1_le.trans_eq ?_
    rw [show (2 : ℝ) * (-(3 / 4 : ℝ)) = -(3 / 2 : ℝ) by norm_num, ha0_eq, hb0_eq]
    dsimp only [A]; rw [mul_pow, mul_pow, Real.sq_sqrt hW_nn]
  have hG2_le : (∑' n : ℤ, G₂ n ^ 2) ≤ A ^ 2 := by
    refine hb2_le.trans_eq ?_
    rw [show (2 : ℝ) * (-(3 / 4 : ℝ)) = -(3 / 2 : ℝ) by norm_num, ha0_eq, hb0_eq]
    dsimp only [A]; rw [mul_pow, mul_pow, Real.sq_sqrt hW_nn]; ring
  obtain ⟨hG_sum, hG_le⟩ := l2_add_le hA_nn hA_nn
    (fun n ↦ tsum_nonneg fun _ ↦ mul_nonneg
      (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) (norm_nonneg _))
    (fun n ↦ tsum_nonneg fun _ ↦ mul_nonneg
      (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) (norm_nonneg _))
    hb1_sum hb2_sum hG1_le hG2_le
  obtain ⟨hl2, hnorm⟩ := l2s_of_pointwise_sq_bound (by positivity : 0 ≤ (2 / 3 : ℝ) * δN)
    (add_nonneg hA_nn hA_nn) hpt hG_sum hG_le
  refine ⟨hl2, hnorm.trans_eq ?_⟩
  dsimp only [A, δN, constGamma2Tail]; ring

/-- Quantitative $\ell^2_s$ bound for $\Gamma^{(3), 1}$ ($K \ge 0$, supporting Lemma 4.9). -/
theorem opGamma31Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a c b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hc : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖c n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * c (n - p.1 - p.2) * b p.2 else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opGamma31Coeff K M t a c b n‖ ^ 2) ∧
      l2sNorm s (opGamma31Coeff K M t a c b) ≤
        constGamma31 * l2sNorm s a * l2sNorm s c * l2sNorm s b := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hc', hc_le⟩ := summable_weighted_norm_sq s hc
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant hs hK
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s b) (l2sNorm_nonneg s c) M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha' hb' hc' ha_le hb_le hc_le
  have hterm : ∀ (n : ℤ) (p : ℤ × ℤ),
      ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.2 ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            a p.1 * c (n - p.1 - p.2) * b p.2 else 0‖ ≤
        if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) else 0 := by
    intro n p
    by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast
      exact le_of_eq (by ring)
    · simp [h]
  have hmode_c := fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opGamma31Coeff K M t a c b n‖ ≤
      (4 / 9 : ℝ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) else 0 := by
    intro n
    rw [opGamma31Coeff_def, norm_mul, show ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set D : ℝ := 4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    l2sNorm s a * l2sNorm s b * l2sNorm s c
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_four hW_nn) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 4 / 9) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constGamma31]; ring

/-- Quantitative $\ell^2_s$ bound for $\Gamma^{(3), 2}$ ($K \ge 0$, supporting Lemma 4.9). -/
theorem opGamma32Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a c b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hc : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖c n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * c p.2 * b (n - p.1 - p.2) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opGamma32Coeff K M t a c b n‖ ^ 2) ∧
      l2sNorm s (opGamma32Coeff K M t a c b) ≤
        constGamma32 * l2sNorm s a * l2sNorm s c * l2sNorm s b := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hc', hc_le⟩ := summable_weighted_norm_sq s hc
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant hs hK
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s c) (l2sNorm_nonneg s b) M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha' hc' hb' ha_le hc_le hb_le
  have hterm : ∀ (n : ℤ) (p : ℤ × ℤ),
      ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + (n - p.1 - p.2) ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            a p.1 * c p.2 * b (n - p.1 - p.2) else 0‖ ≤
        if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (‖a p.1‖ * ‖c p.2‖ * ‖b (n - p.1 - p.2)‖) else 0 := by
    intro n p
    by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast
      exact le_of_eq (by ring)
    · simp [h]
  have hmode_c := fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opGamma32Coeff K M t a c b n‖ ≤
      (2 / 9 : ℝ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (‖a p.1‖ * ‖c p.2‖ * ‖b (n - p.1 - p.2)‖) else 0 := by
    intro n
    rw [opGamma32Coeff_def, norm_mul, show ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set D : ℝ := 4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    l2sNorm s a * l2sNorm s c * l2sNorm s b
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_four hW_nn) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 9) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constGamma32]; ring

/-! ### Low-Frequency Galerkin Cutoff Agreement (`M = some N` vs. `M = none` for `4 * L ≤ N`) -/

private theorem inMode_some_of_sum2 {L N : ℕ} (hLN : 4 * L ≤ N) {n₁ n₂ : ℤ}
    (h1 : |n₁| ≤ (L : ℤ)) (h2 : |n₂| ≤ (L : ℤ)) :
    inMode (some N) (n₁ + n₂) := by
  rw [inMode_some]
  have habs : |n₁ + n₂| ≤ (N : ℤ) := by
    have htri := abs_add_le n₁ n₂
    omega
  have hnat : ((n₁ + n₂).natAbs : ℤ) ≤ (N : ℤ) := by simpa [Int.natCast_natAbs] using habs
  exact Int.ofNat_le.1 hnat

private theorem inMode_some_of_sum3 {L N : ℕ} (hLN : 4 * L ≤ N) {n₁ n₂ n₃ : ℤ}
    (h1 : |n₁| ≤ (L : ℤ)) (h2 : |n₂| ≤ (L : ℤ)) (h3 : |n₃| ≤ (L : ℤ)) :
    inMode (some N) (n₁ + n₂ + n₃) := by
  rw [inMode_some]
  have habs : |n₁ + n₂ + n₃| ≤ (N : ℤ) := by
    have h12 := abs_add_le n₁ n₂
    have h123 := abs_add_le (n₁ + n₂) n₃
    omega
  have hnat : ((n₁ + n₂ + n₃).natAbs : ℤ) ≤ (N : ℤ) := by simpa [Int.natCast_natAbs] using habs
  exact Int.ofNat_le.1 hnat

private theorem inMode_some_of_sum4 {L N : ℕ} (hLN : 4 * L ≤ N) {n₁ n₂ n₃ n₄ : ℤ}
    (h1 : |n₁| ≤ (L : ℤ)) (h2 : |n₂| ≤ (L : ℤ))
    (h3 : |n₃| ≤ (L : ℤ)) (h4 : |n₄| ≤ (L : ℤ)) :
    inMode (some N) (n₁ + n₂ + n₃ + n₄) := by
  rw [inMode_some]
  have habs : |n₁ + n₂ + n₃ + n₄| ≤ (N : ℤ) := by
    have h12 := abs_add_le n₁ n₂
    have h123 := abs_add_le (n₁ + n₂) n₃
    have h1234 := abs_add_le (n₁ + n₂ + n₃) n₄
    omega
  have hnat : ((n₁ + n₂ + n₃ + n₄).natAbs : ℤ) ≤ (N : ℤ) := by
    simpa [Int.natCast_natAbs] using habs
  exact Int.ofNat_le.1 hnat

theorem opB2Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0) (n : ℤ) :
    opB2Coeff K (some N) t a b n = opB2Coeff K none t a b n := by
  rw [opB2Coeff_def, opB2Coeff_def]
  refine tsum_congr fun n₁ ↦ ?_
  by_cases h1 : |n₁| ≤ (L : ℤ)
  · by_cases h2 : |n - n₁| ≤ (L : ℤ)
    · have hin : inMode (some N) n := by
        simpa [show n₁ + (n - n₁) = n by ring] using inMode_some_of_sum2 hLN h1 h2
      have hiff : memA1c K (some N) n n₁ (n - n₁) ↔ memA1c K none n n₁ (n - n₁) := by
        simp [memA1c_iff, hin]
      by_cases hm : memA1c K none n n₁ (n - n₁)
      · simp [hm, hiff.2 hm]
      · simp [hm, show ¬ memA1c K (some N) n n₁ (n - n₁) from fun h ↦ hm (hiff.1 h)]
    · simp [hb (n - n₁) h2]
  · simp [ha n₁ h1]

theorem opN11Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0) (n : ℤ) :
    opN11Coeff K (some N) t a b n = opN11Coeff K none t a b n := by
  rw [opN11Coeff_def, opN11Coeff_def]
  congr 1; refine tsum_congr fun n₁ ↦ ?_
  by_cases h1 : |n₁| ≤ (L : ℤ)
  · by_cases h2 : |n - n₁| ≤ (L : ℤ)
    · have hin : inMode (some N) n := by
        simpa [show n₁ + (n - n₁) = n by ring] using inMode_some_of_sum2 hLN h1 h2
      have hiff : memA1 K (some N) n n₁ (n - n₁) ↔ memA1 K none n n₁ (n - n₁) := by
        simp [memA1_iff, hin]
      by_cases hm : memA1 K none n n₁ (n - n₁)
      · simp [hm, hiff.2 hm]
      · simp [hm, show ¬ memA1 K (some N) n n₁ (n - n₁) from fun h ↦ hm (hiff.1 h)]
    · simp [hb (n - n₁) h2]
  · simp [ha n₁ h1]

theorem opGamma2Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a b : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0) (n : ℤ) :
    opGamma2Coeff K (some N) t a b n = opGamma2Coeff K none t a b n := by
  rw [opGamma2Coeff_def, opGamma2Coeff_def]
  congr 1; refine tsum_congr fun n₁ ↦ ?_
  by_cases h1 : |n₁| ≤ (L : ℤ)
  · by_cases h2 : |n - n₁| ≤ (L : ℤ)
    · have hin : inMode (some N) n := by
        simpa [show n₁ + (n - n₁) = n by ring] using inMode_some_of_sum2 hLN h1 h2
      have hiff : memA1c K (some N) n n₁ (n - n₁) ↔ memA1c K none n n₁ (n - n₁) := by
        simp [memA1c_iff, hin]
      by_cases hm : memA1c K none n n₁ (n - n₁)
      · simp [hm, hiff.2 hm]
      · simp [hm, show ¬ memA1c K (some N) n n₁ (n - n₁) from fun h ↦ hm (hiff.1 h)]
    · simp [hb (n - n₁) h2]
  · simp [ha n₁ h1]

theorem opB3Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a b c : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0)
    (hc : ∀ k, ¬ |k| ≤ (L : ℤ) → c k = 0) (n : ℤ) :
    opB3Coeff K (some N) t a b c n = opB3Coeff K none t a b c n := by
  rw [opB3Coeff_def, opB3Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · by_cases h3 : |n - p.1 - p.2| ≤ (L : ℤ)
      · have hin_n : inMode (some N) n := by
          simpa [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] using
            inMode_some_of_sum3 hLN h1 h2 h3
        have hin_12 : inMode (some N) (p.1 + p.2) := inMode_some_of_sum2 hLN h1 h2
        have hiff : memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) ↔
            memA2c K none n p.1 p.2 (n - p.1 - p.2) := by
          simp [memA2c_iff, hin_n, hin_12]
        by_cases hm : memA2c K none n p.1 p.2 (n - p.1 - p.2)
        · simp [hm, hiff.2 hm]
        · simp [hm, show ¬ memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) from fun h ↦ hm (hiff.1 h)]
      · simp [hc (n - p.1 - p.2) h3]
    · simp [hb p.2 h2]
  · simp [ha p.1 h1]

theorem opN21Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a b c : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0)
    (hc : ∀ k, ¬ |k| ≤ (L : ℤ) → c k = 0) (n : ℤ) :
    opN21Coeff K (some N) t a b c n = opN21Coeff K none t a b c n := by
  rw [opN21Coeff_def, opN21Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · by_cases h3 : |n - p.1 - p.2| ≤ (L : ℤ)
      · have hin_n : inMode (some N) n := by
          simpa [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] using
            inMode_some_of_sum3 hLN h1 h2 h3
        have hin_12 : inMode (some N) (p.1 + p.2) := inMode_some_of_sum2 hLN h1 h2
        have hiff : memA2 K (some N) n p.1 p.2 (n - p.1 - p.2) ↔
            memA2 K none n p.1 p.2 (n - p.1 - p.2) := by
          simp [memA2_iff, hin_n, hin_12]
        by_cases hm : memA2 K none n p.1 p.2 (n - p.1 - p.2)
        · simp [hm, hiff.2 hm]
        · simp [hm, show ¬ memA2 K (some N) n p.1 p.2 (n - p.1 - p.2) from fun h ↦ hm (hiff.1 h)]
      · simp [hc (n - p.1 - p.2) h3]
    · simp [hb p.2 h2]
  · simp [ha p.1 h1]

theorem opGamma31Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a c b : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hc : ∀ k, ¬ |k| ≤ (L : ℤ) → c k = 0)
    (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0) (n : ℤ) :
    opGamma31Coeff K (some N) t a c b n = opGamma31Coeff K none t a c b n := by
  rw [opGamma31Coeff_def, opGamma31Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · by_cases h3 : |n - p.1 - p.2| ≤ (L : ℤ)
      · have hin_n : inMode (some N) n := by
          simpa [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] using
            inMode_some_of_sum3 hLN h1 h2 h3
        have hin_12 : inMode (some N) (p.1 + p.2) := inMode_some_of_sum2 hLN h1 h2
        have hiff : memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) ↔
            memA2c K none n p.1 p.2 (n - p.1 - p.2) := by
          simp [memA2c_iff, hin_n, hin_12]
        by_cases hm : memA2c K none n p.1 p.2 (n - p.1 - p.2)
        · simp [hm, hiff.2 hm]
        · simp [hm, show ¬ memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) from fun h ↦ hm (hiff.1 h)]
      · simp [hc (n - p.1 - p.2) h3]
    · simp [hb p.2 h2]
  · simp [ha p.1 h1]

theorem opGamma32Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a c b : ℤ → ℂ}
    (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0) (hc : ∀ k, ¬ |k| ≤ (L : ℤ) → c k = 0)
    (hb : ∀ k, ¬ |k| ≤ (L : ℤ) → b k = 0) (n : ℤ) :
    opGamma32Coeff K (some N) t a c b n = opGamma32Coeff K none t a c b n := by
  rw [opGamma32Coeff_def, opGamma32Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · by_cases h3 : |n - p.1 - p.2| ≤ (L : ℤ)
      · have hin_n : inMode (some N) n := by
          simpa [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] using
            inMode_some_of_sum3 hLN h1 h2 h3
        have hin_12 : inMode (some N) (p.1 + p.2) := inMode_some_of_sum2 hLN h1 h2
        have hiff : memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) ↔
            memA2c K none n p.1 p.2 (n - p.1 - p.2) := by
          simp [memA2c_iff, hin_n, hin_12]
        by_cases hm : memA2c K none n p.1 p.2 (n - p.1 - p.2)
        · simp [hm, hiff.2 hm]
        · simp [hm, show ¬ memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) from fun h ↦ hm (hiff.1 h)]
      · simp [hb (n - p.1 - p.2) h3]
    · simp [hc p.2 h2]
  · simp [ha p.1 h1]

theorem opN31Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a₁ a₂ a₃ a₄ : ℤ → ℂ}
    (h1s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₁ k = 0) (h2s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₂ k = 0)
    (h3s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₃ k = 0) (h4s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₄ k = 0) (n : ℤ) :
    opN31Coeff K (some N) t a₁ a₂ a₃ a₄ n = opN31Coeff K none t a₁ a₂ a₃ a₄ n := by
  rw [opN31Coeff_def, opN31Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2.1| ≤ (L : ℤ)
    · by_cases h3 : |p.2.2| ≤ (L : ℤ)
      · by_cases h4 : |n - p.1 - p.2.1 - p.2.2| ≤ (L : ℤ)
        · have hin_n : inMode (some N) n := by
            simpa [show p.1 + p.2.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n by ring] using
              inMode_some_of_sum4 hLN h1 h2 h3 h4
          have hin_123 : inMode (some N) (p.1 + p.2.1 + p.2.2) :=
            inMode_some_of_sum3 hLN h1 h2 h3
          have hin_12 : inMode (some N) (p.1 + p.2.1) := inMode_some_of_sum2 hLN h1 h2
          have hiff : memA31 K (some N) n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) ↔
              memA31 K none n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) := by
            simp [memA31_iff, hin_n, hin_123, hin_12]
          by_cases hm : memA31 K none n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
          · simp [hm, hiff.2 hm]
          · simp [hm, show ¬ memA31 K (some N) n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
              from fun h ↦ hm (hiff.1 h)]
        · simp [h4s (n - p.1 - p.2.1 - p.2.2) h4]
      · simp [h3s p.2.2 h3]
    · simp [h2s p.2.1 h2]
  · simp [h1s p.1 h1]

theorem opN32Coeff_some_eq_none_of_supp {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a₁ a₂ a₃ a₄ : ℤ → ℂ}
    (h1s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₁ k = 0) (h2s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₂ k = 0)
    (h3s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₃ k = 0) (h4s : ∀ k, ¬ |k| ≤ (L : ℤ) → a₄ k = 0) (n : ℤ) :
    opN32Coeff K (some N) t a₁ a₂ a₃ a₄ n = opN32Coeff K none t a₁ a₂ a₃ a₄ n := by
  rw [opN32Coeff_def, opN32Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2.1| ≤ (L : ℤ)
    · by_cases h3 : |p.2.2| ≤ (L : ℤ)
      · by_cases h4 : |n - p.1 - p.2.1 - p.2.2| ≤ (L : ℤ)
        · have hin_n : inMode (some N) n := by
            simpa [show p.1 + p.2.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n by ring] using
              inMode_some_of_sum4 hLN h1 h2 h3 h4
          have hin_12 : inMode (some N) (p.1 + p.2.1) := inMode_some_of_sum2 hLN h1 h2
          have hin_34 : inMode (some N) (n - p.1 - p.2.1) := by
            simpa [show p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n - p.1 - p.2.1 by ring] using
              inMode_some_of_sum2 hLN h3 h4
          have hiff : memA32 K (some N) n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) ↔
              memA32 K none n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) := by
            rw [memA32_iff, memA32_iff]
            have h34_eq : p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n - p.1 - p.2.1 := by ring
            rw [h34_eq]
            simp [hin_n, hin_12, hin_34]
          by_cases hm : memA32 K none n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
          · simp [hm, hiff.2 hm]
          · simp [hm, show ¬ memA32 K (some N) n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
              from fun h ↦ hm (hiff.1 h)]
        · simp [h4s (n - p.1 - p.2.1 - p.2.2) h4]
      · simp [h3s p.2.2 h3]
    · simp [h2s p.2.1 h2]
  · simp [h1s p.1 h1]

theorem phiPhiStar_hsTrunc_eq_zero_of_gt {s : ℝ} (L : ℕ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) {n₁ n₂ : ℤ}
    (h : ¬ |n₁| ≤ (L : ℤ) ∨ ¬ |n₂| ≤ (L : ℤ)) :
    phiPhiStar (hsTrunc s L Φ) n₁ n₂ = 0 := by
  rw [phiPhiStar_def]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  rw [hsTrunc_realFourierBasis]
  by_cases hk : |k| ≤ (L : ℤ)
  · simp only [hk, ↓reduceIte, coeff_dirichletProjReal]
    rcases h with h1 | h2
    · simp [h1]
    · simp [h2]
  · simp [hk]

theorem opQ2Coeff_some_eq_none_of_hsTrunc {s : ℝ} {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ2Coeff K (some N) t (hsTrunc s L Φ) n = opQ2Coeff K none t (hsTrunc s L Φ) n := by
  rw [opQ2Coeff_def, opQ2Coeff_def]
  congr 1; refine tsum_congr fun n₁ ↦ ?_
  by_cases h1 : |n₁| ≤ (L : ℤ)
  · by_cases h2 : |n - n₁| ≤ (L : ℤ)
    · have hin : inMode (some N) n := by
        simpa [show n₁ + (n - n₁) = n by ring] using inMode_some_of_sum2 hLN h1 h2
      have hiff : memA1c K (some N) n n₁ (n - n₁) ↔ memA1c K none n n₁ (n - n₁) := by
        simp [memA1c_iff, hin]
      by_cases hm : memA1c K none n n₁ (n - n₁)
      · simp [hm, hiff.2 hm]
      · simp [hm, show ¬ memA1c K (some N) n n₁ (n - n₁) from fun h ↦ hm (hiff.1 h)]
    · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inr h2)]; simp
  · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl h1)]; simp

theorem opQ31Coeff_some_eq_none_of_hsTrunc {s : ℝ} {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a : ℤ → ℂ} (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ31Coeff K (some N) t a (hsTrunc s L Φ) n =
      opQ31Coeff K none t a (hsTrunc s L Φ) n := by
  rw [opQ31Coeff_def, opQ31Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · by_cases h3 : |n - p.1 - p.2| ≤ (L : ℤ)
      · have hin_n : inMode (some N) n := by
          simpa [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] using
            inMode_some_of_sum3 hLN h1 h2 h3
        have hin_12 : inMode (some N) (p.1 + p.2) := inMode_some_of_sum2 hLN h1 h2
        have hiff : memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) ↔
            memA2c K none n p.1 p.2 (n - p.1 - p.2) := by
          simp [memA2c_iff, hin_n, hin_12]
        by_cases hm : memA2c K none n p.1 p.2 (n - p.1 - p.2)
        · simp [hm, hiff.2 hm]
        · simp [hm, show ¬ memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) from fun h ↦ hm (hiff.1 h)]
      · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inr h3)]; simp
    · simp [ha p.2 h2]
  · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl h1)]; simp

theorem opQ32Coeff_some_eq_none_of_hsTrunc {s : ℝ} {L N : ℕ} (hLN : 4 * L ≤ N)
    (K t : ℝ) {a : ℤ → ℂ} (ha : ∀ k, ¬ |k| ≤ (L : ℤ) → a k = 0)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (n : ℤ) :
    opQ32Coeff K (some N) t a (hsTrunc s L Φ) n =
      opQ32Coeff K none t a (hsTrunc s L Φ) n := by
  rw [opQ32Coeff_def, opQ32Coeff_def]
  congr 1; refine tsum_congr fun p ↦ ?_
  by_cases h1 : |p.1| ≤ (L : ℤ)
  · by_cases h2 : |p.2| ≤ (L : ℤ)
    · by_cases h3 : |n - p.1 - p.2| ≤ (L : ℤ)
      · have hin_n : inMode (some N) n := by
          simpa [show p.1 + p.2 + (n - p.1 - p.2) = n by ring] using
            inMode_some_of_sum3 hLN h1 h2 h3
        have hin_12 : inMode (some N) (p.1 + p.2) := inMode_some_of_sum2 hLN h1 h2
        have hiff : memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) ↔
            memA2c K none n p.1 p.2 (n - p.1 - p.2) := by
          simp [memA2c_iff, hin_n, hin_12]
        by_cases hm : memA2c K none n p.1 p.2 (n - p.1 - p.2)
        · simp [hm, hiff.2 hm]
        · simp [hm, show ¬ memA2c K (some N) n p.1 p.2 (n - p.1 - p.2) from fun h ↦ hm (hiff.1 h)]
      · simp [ha (n - p.1 - p.2) h3]
    · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inr h2)]; simp
  · rw [phiPhiStar_hsTrunc_eq_zero_of_gt L Φ (Or.inl h1)]; simp


end Papers.arxiv_2610_29935
