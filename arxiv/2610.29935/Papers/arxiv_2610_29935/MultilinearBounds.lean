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


public import Papers.arxiv_2610_29935.DeterministicBounds

/-!
# Section 4.1 Bilinear and Trilinear Multilinear Bounds (Lemmas 4.1–4.4)

This module defines explicit universal constants and proves the bilinear and trilinear Sobolev
estimates of Section 4.1 (`LEM:N01`, `LEM:N02`, `LEM:N11K`, `LEM:NR2`) for the boundary operators
$\mathcal{B}^{(2)}$, $\mathcal{B}^{(3)}$ and resonant/nearly-resonant drift operators
$\mathcal{N}^{(1)}_1$, $\mathcal{N}^{(2)}_1$ in `arXiv:2610.29935`.

## Main declarations

* `Papers.arxiv_2610_29935.lemma_N01_B2` (Lemma 4.1),
  `Papers.arxiv_2610_29935.lemma_N02_B3` (Lemma 4.2),
  `Papers.arxiv_2610_29935.lemma_N11K` (Lemma 4.3),
  `Papers.arxiv_2610_29935.lemma_NR2_N21` (Lemma 4.4).

## Source correspondence

* Section 4.1 (`\label{LEM:N01}`–`\label{LEM:NR2}`) of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2610_29935

/-! ### Explicit Positive Universal Constants -/

/-- Universal constant for $\mathcal{B}^{(2)}$ with $K^{-1/8}$ decay (Lemma 4.1). -/
@[expose] def constB2 : ℝ :=
  (1 / 3 : ℝ) * ((6 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) *
    Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k))

/-- Universal $K$-independent constant for $\mathcal{B}^{(2)}$. -/
@[expose] def constB2Unif : ℝ :=
  (2 / 3 : ℝ) * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k)

/-- Universal constant for $\mathcal{B}^{(3)}$ with $K^{-1/4}$ decay (Lemma 4.2). -/
@[expose] def constB3 : ℝ :=
  (2 / 9 : ℝ) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) *
    ∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k)

/-- Universal $K$-independent constant for $\mathcal{B}^{(3)}$. -/
@[expose] def constB3Unif : ℝ :=
  (8 / 9 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k

/-- Universal constant for $\mathcal{N}^{(1)}_1$ (Lemma 4.3). -/
@[expose] def constN11 : ℝ :=
  (2 / 3 : ℝ) * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k)

/-- Universal constant for $\mathcal{N}^{(2)}_1$ (Lemma 4.4). -/
@[expose] def constN21 : ℝ :=
  (2 / 3 : ℝ) * (2 + (4 / 3 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k)

/-- Universal constant for $\mathcal{N}^{(3), 1}$ (Lemma 4.5, $k = 1$). -/
@[expose] def constN31 : ℝ :=
  (64 / 9 : ℝ) * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ)

/-- Universal constant for $\mathcal{N}^{(3), 2}$ (Lemma 4.5, $k = 2$). -/
@[expose] def constN32 : ℝ :=
  (16 / 9 : ℝ) * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ)

/-- Universal constant for $\mathcal{Q}^{(2)}$ (Lemma 4.6). -/
@[expose] def constQ2 : ℝ :=
  (2 / 3 : ℝ) * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k)

/-- Universal constant for $\mathcal{Q}^{(3), 1}$ (Lemma 4.7, $k = 1$). -/
@[expose] def constQ31 : ℝ :=
  (16 / 9 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k

/-- Universal constant for $\mathcal{Q}^{(3), 2}$ (Lemma 4.7, $k = 2$). -/
@[expose] def constQ32 : ℝ :=
  (8 / 9 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k

/-- Universal constant for $\Gamma^{(2)}$ (Lemma 4.8). -/
@[expose] def constGamma2 : ℝ :=
  (4 / 3 : ℝ) * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k)

/-- Universal constant for the high-frequency tail of $\Gamma^{(2)}$ (eq. (5.6)). -/
@[expose] def constGamma2Tail : ℝ :=
  (4 / 3 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) *
    Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k)

/-- Universal constant for $\Gamma^{(3), 1}$ (Lemma 4.9, $k = 1$). -/
@[expose] def constGamma31 : ℝ :=
  (16 / 9 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k

/-- Universal constant for $\Gamma^{(3), 2}$ (Lemma 4.9, $k = 2$). -/
@[expose] def constGamma32 : ℝ :=
  (8 / 9 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k

theorem constB2_pos : 0 < constB2 := by
  have hw := weight_tsum_pos (by norm_num : -(3 / 2 : ℝ) < -1)
  unfold constB2; positivity

theorem constB2Unif_pos : 0 < constB2Unif := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constB2Unif; positivity

theorem constB3_pos : 0 < constB3 := by
  have hw := weight_tsum_pos (by norm_num : -(3 / 2 : ℝ) < -1)
  unfold constB3; positivity

theorem constB3Unif_pos : 0 < constB3Unif := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constB3Unif; positivity

theorem constN11_pos : 0 < constN11 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constN11; positivity

theorem constN21_pos : 0 < constN21 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constN21; positivity

theorem constN31_pos : 0 < constN31 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constN31; positivity

theorem constN32_pos : 0 < constN32 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constN32; positivity

theorem constQ2_pos : 0 < constQ2 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constQ2; positivity

theorem constQ31_pos : 0 < constQ31 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constQ31; positivity

theorem constQ32_pos : 0 < constQ32 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constQ32; positivity

theorem constGamma2_pos : 0 < constGamma2 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constGamma2; positivity

theorem constGamma2Tail_pos : 0 < constGamma2Tail := by
  have hw := weight_tsum_pos (by norm_num : -(3 / 2 : ℝ) < -1)
  unfold constGamma2Tail; positivity

theorem constGamma31_pos : 0 < constGamma31 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constGamma31; positivity

theorem constGamma32_pos : 0 < constGamma32 := by
  have hw := weight_tsum_pos (by norm_num : (-2 : ℝ) < -1)
  unfold constGamma32; positivity

/-! ### Auxiliary Norm and Weight Helpers -/

theorem one_le_abs_z {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |n| := Int.one_le_abs hn
  exact_mod_cast h1

theorem inv_abs_le_two_inv_one_add {n : ℤ} (hn : n ≠ 0) :
    |(n : ℝ)|⁻¹ ≤ 2 * (1 + |(n : ℝ)|)⁻¹ := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_z hn
  have hp : 0 < |(n : ℝ)| := by linarith
  have hden : 0 < 1 + |(n : ℝ)| := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hden, inv_mul_eq_div, div_le_iff₀ hp]
  linarith

theorem summable_weighted_norm_sq (s : ℝ) {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2)) :
    Summable (fun n : ℤ ↦ (TauCeti.CircleSobolev.weight s n * ‖a n‖) ^ 2) ∧
      (∑' n : ℤ, (TauCeti.CircleSobolev.weight s n * ‖a n‖) ^ 2) ≤ l2sNorm s a ^ 2 := by
  have heq : ∀ n : ℤ, (TauCeti.CircleSobolev.weight s n * ‖a n‖) ^ 2 =
      TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2 := fun n ↦ by
    rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
      ← two_mul]
  refine ⟨ha.congr fun n ↦ (heq n).symm, ?_⟩
  rw [l2sNorm_sq]
  exact le_of_eq (tsum_congr heq)

theorem l2s_zero_le {s : ℝ} (hs : 0 ≤ s) {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2)) :
    Summable (fun n : ℤ ↦ ‖a n‖ ^ 2) ∧ l2sNorm 0 a ≤ l2sNorm s a := by
  have hsum : Summable (fun n : ℤ ↦ ‖a n‖ ^ 2) := by
    refine ha.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
    exact le_mul_of_one_le_left (sq_nonneg _)
      (TauCeti.CircleSobolev.one_le_weight (by linarith) n)
  refine ⟨hsum, l2sNorm_le_of_tsum_sq_le (l2sNorm_nonneg s a) ?_⟩
  rw [l2sNorm_sq]
  have h0 : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * 0) n * ‖a n‖ ^ 2) :=
    hsum.congr fun n ↦ by simp [TauCeti.CircleSobolev.weight_zero_left]
  refine h0.tsum_le_tsum (fun n ↦ ?_) ha
  exact mul_le_mul_of_nonneg_right
    (TauCeti.CircleSobolev.weight_le_weight (by linarith) n) (sq_nonneg _)

/-! ### Boundary Operators $\mathcal{B}^{(2)}$ and $\mathcal{B}^{(3)}$ (Lemmas 4.1–4.2) -/

/-- Quantitative $\ell^2_s$ bound for $\mathcal{B}^{(2)}$ with $K^{-1/8}$ decay (Lemma 4.1). -/
theorem opB2Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
          a n₁ * b (n - n₁) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opB2Coeff K M t a b n‖ ^ 2) ∧
      l2sNorm s (opB2Coeff K M t a b) ≤
        constB2 * K ^ (-(1 / 8 : ℝ)) * l2sNorm s a * l2sNorm s b := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA1c_bilinear_majorant_K hs hK
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s b) M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha' hb' ha_le hb_le
  have hterm : ∀ n n₁ : ℤ,
      ‖if memA1c K M n n₁ (n - n₁) then
          oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            a n₁ * b (n - n₁) else 0‖ ≤
        (1 / 3 : ℝ) * (if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ else 0) := by
    intro n n₁
    by_cases h : memA1c K M n n₁ (n - n₁)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, Complex.norm_ofNat,
        Complex.norm_intCast]
      push_cast
      exact le_of_eq (by ring)
    · simp [h]
  have hmode_c : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
        a n₁ * b (n - n₁) else 0) :=
    fun n ↦ Summable.of_norm_bounded ((hmode n).mul_left (1 / 3 : ℝ)) (hterm n)
  have hpt : ∀ n : ℤ, ‖opB2Coeff K M t a b n‖ ≤
      (1 / 3 : ℝ) * ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ else 0 := by
    intro n
    rw [opB2Coeff_def, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (hmode_c n).norm).trans
      ((hmode_c n).norm.tsum_le_tsum (hterm n) ((hmode n).mul_left (1 / 3 : ℝ)))
  set D : ℝ := (6 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (3 / 4 : ℝ) * K ^ (-(1 / 8 : ℝ)) *
    Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k) *
    l2sNorm s a * l2sNorm s b
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (by positivity) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 3) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constB2]; ring

/-- Uniform $K$-independent $\ell^2_s$ bound for $\mathcal{B}^{(2)}$. -/
theorem opB2Coeff_l2s_bound_unif {s : ℝ} (hs : 0 ≤ s) (K : ℝ) (M : Option ℕ) (t : ℝ)
    {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2)) :
    Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opB2Coeff K M t a b n‖ ^ 2) ∧
      l2sNorm s (opB2Coeff K M t a b) ≤ constB2Unif * l2sNorm s a * l2sNorm s b := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA1c_bilinear_majorant hs
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s b) K M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha' hb' ha_le hb_le
  have hterm : ∀ n n₁ : ℤ,
      ‖if memA1c K M n n₁ (n - n₁) then
          oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            a n₁ * b (n - n₁) else 0‖ ≤
        (1 / 3 : ℝ) * (if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ else 0) := by
    intro n n₁
    by_cases h : memA1c K M n n₁ (n - n₁)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, Complex.norm_ofNat,
        Complex.norm_intCast]
      push_cast
      exact le_of_eq (by ring)
    · simp [h]
  have hmode_c : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁)) / (3 * (n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
        a n₁ * b (n - n₁) else 0) :=
    fun n ↦ Summable.of_norm_bounded ((hmode n).mul_left (1 / 3 : ℝ)) (hterm n)
  have hpt : ∀ n : ℤ, ‖opB2Coeff K M t a b n‖ ≤
      (1 / 3 : ℝ) * ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * ‖a n₁‖ * ‖b (n - n₁)‖ else 0 := by
    intro n
    rw [opB2Coeff_def, ← tsum_mul_left]
    exact (norm_tsum_le_tsum_norm (hmode_c n).norm).trans
      ((hmode_c n).norm.tsum_le_tsum (hterm n) ((hmode n).mul_left (1 / 3 : ℝ)))
  set D : ℝ := 2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    l2sNorm s a * l2sNorm s b
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (by positivity) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 3) hD_nn
    hpt hG_sum hG_le
  refine ⟨hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constB2Unif]; ring

/-- **Lemma 4.1 (`LEM:N01`)**: Bilinear boundary estimate for $\mathcal{B}^{(2)}(t)(f, g)$ on
mean-zero functions in $H^s(\mathbb{T})$, uniform in $t \in \mathbb{R}$, $K \ge 1$, and $M$. -/
theorem lemma_N01_B2 {s : ℝ} (hs : 0 ≤ s) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ)
      (f g : RealHSpaceZero s),
      l2sNorm s (opB2Coeff K M t f.coeff g.coeff) ≤ C * K ^ (-θ) * ‖f‖ * ‖g‖ := by
  refine ⟨1 / 8, by norm_num, constB2, constB2_pos, fun {K} hK M t f g ↦ ?_⟩
  have hbound := (opB2Coeff_l2s_bound hs (by linarith : 0 < K) M t (a := f.coeff) (b := g.coeff)
    (RealHSpace.hasSum_norm_sq f.1).summable (RealHSpace.hasSum_norm_sq g.1).summable).2.2
  simpa only [l2sNorm_coeff_realHSpaceZero] using hbound

/-- Quantitative $\ell^2_s$ bound for $\mathcal{B}^{(3)}$ with $K^{-1/4}$ decay (Lemma 4.2). -/
theorem opB3Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 < K) (M : Option ℕ) (t : ℝ)
    {a b c : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2))
    (hc : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖c n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opB3Coeff K M t a b c n‖ ^ 2) ∧
      l2sNorm s (opB3Coeff K M t a b c) ≤
        constB3 * K ^ (-(1 / 4 : ℝ)) * l2sNorm s a * l2sNorm s b * l2sNorm s c := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hc', hc_le⟩ := summable_weighted_norm_sq s hc
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant_K hs hK
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s b) (l2sNorm_nonneg s c) M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha' hb' hc' ha_le hb_le hc_le
  have hterm : ∀ (n : ℤ) (p : ℤ × ℤ),
      ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            a p.1 * b p.2 * c (n - p.1 - p.2) else 0‖ ≤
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
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦
      if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0) :=
    fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opB3Coeff K M t a b c n‖ ≤
      (2 / 9 : ℝ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) else 0 := by
    intro n
    rw [opB3Coeff_def, norm_mul, norm_neg,
      show ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  set D : ℝ := (3 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (3 / 2 : ℝ) * K ^ (-(1 / 4 : ℝ)) *
    (∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k) *
    l2sNorm s a * l2sNorm s b * l2sNorm s c
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-(3 / 2 : ℝ)) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (by positivity) hW_nn) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 9) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constB3]; ring

/-- Uniform $K$-independent $\ell^2_s$ bound for $\mathcal{B}^{(3)}$ ($K \ge 0$). -/
theorem opB3Coeff_l2s_bound_unif {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a b c : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2))
    (hc : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖c n‖ ^ 2)) :
    Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opB3Coeff K M t a b c n‖ ^ 2) ∧
      l2sNorm s (opB3Coeff K M t a b c) ≤
        constB3Unif * l2sNorm s a * l2sNorm s b * l2sNorm s c := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hc', hc_le⟩ := summable_weighted_norm_sq s hc
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant hs hK
    (l2sNorm_nonneg s a) (l2sNorm_nonneg s b) (l2sNorm_nonneg s c) M
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    ha' hb' hc' ha_le hb_le hc_le
  have hterm : ∀ (n : ℤ) (p : ℤ × ℤ),
      ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            a p.1 * b p.2 * c (n - p.1 - p.2) else 0‖ ≤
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
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦
      if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          a p.1 * b p.2 * c (n - p.1 - p.2) else 0) :=
    fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opB3Coeff K M t a b c n‖ ≤
      (2 / 9 : ℝ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) else 0 := by
    intro n
    rw [opB3Coeff_def, norm_mul, norm_neg,
      show ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  set D : ℝ := 4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    l2sNorm s a * l2sNorm s b * l2sNorm s c
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_four hW_nn) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 9) hD_nn
    hpt hG_sum hG_le
  refine ⟨hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constB3Unif]; ring

/-- **Lemma 4.2 (`LEM:N02`)**: Trilinear boundary estimate for $\mathcal{B}^{(3)}(t)(f, g, h)$ on
mean-zero functions in $H^s(\mathbb{T})$, uniform in $t \in \mathbb{R}$, $K \ge 1$, and $M$. -/
theorem lemma_N02_B3 {s : ℝ} (hs : 0 ≤ s) :
    ∃ θ : ℝ, 0 < θ ∧ ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ)
      (f g h : RealHSpaceZero s),
      l2sNorm s (opB3Coeff K M t f.coeff g.coeff h.coeff) ≤
        C * K ^ (-θ) * ‖f‖ * ‖g‖ * ‖h‖ := by
  refine ⟨1 / 4, by norm_num, constB3, constB3_pos, fun {K} hK M t f g h ↦ ?_⟩
  have hbound := (opB3Coeff_l2s_bound hs (by linarith : 0 < K) M t
    (a := f.coeff) (b := g.coeff) (c := h.coeff)
    (RealHSpace.hasSum_norm_sq f.1).summable
    (RealHSpace.hasSum_norm_sq g.1).summable
    (RealHSpace.hasSum_norm_sq h.1).summable).2.2
  simpa only [l2sNorm_coeff_realHSpaceZero] using hbound

/-! ### Nearly Resonant Nonlinear Operators $\mathcal{N}^{(1)}_1$ and $\mathcal{N}^{(2)}_1$
(Lemmas 4.3–4.4) -/

/-- Quantitative $\ell^2_s$ bound for $\mathcal{N}^{(1)}_1$ ($K \ge 0$, Lemma 4.3). -/
theorem opN11Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a b : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2)) :
    Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opN11Coeff K M t a b n‖ ^ 2) ∧
      l2sNorm s (opN11Coeff K M t a b) ≤ constN11 * K * l2sNorm s a * l2sNorm s b := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  let u' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a k‖
  let v' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖b k‖
  obtain ⟨hb_mode, hb_sum, hker_le⟩ := bilinear_weight_kernel_l2
    (by norm_num : (-1 : ℝ) < -1 / 2)
    (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)) ha' hb'
  have hha0 := (l2s_zero_le hs ha).1
  have hhb0 := (l2s_zero_le hs hb).1
  have hmode_c : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1 K M n n₁ (n - n₁) then
      oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0) := by
    intro n
    refine Summable.of_norm_bounded (summable_opN1Coeff_terms t hha0 hhb0 n).norm fun n₁ ↦ ?_
    split_ifs
    · exact le_rfl
    · simp only [norm_zero]; exact norm_nonneg _
  have hpt : ∀ n : ℤ, TauCeti.CircleSobolev.weight s n * ‖opN11Coeff K M t a b n‖ ≤
      ((2 / 3 : ℝ) * K) * ∑' n₁ : ℤ, TauCeti.CircleSobolev.weight (-1) n₁ * u' n₁ *
        v' (n - n₁) := by
    intro n
    rw [opN11Coeff_def, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_intCast]
    have h1 : ‖∑' n₁ : ℤ, if memA1 K M n n₁ (n - n₁) then
        oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0‖ ≤
        ∑' n₁ : ℤ, ‖if memA1 K M n n₁ (n - n₁) then
          oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0‖ :=
      norm_tsum_le_tsum_norm (hmode_c n).norm
    have h2 : TauCeti.CircleSobolev.weight s n * (|(n : ℝ)| *
        ‖∑' n₁ : ℤ, if memA1 K M n n₁ (n - n₁) then
          oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0‖) ≤
        ∑' n₁ : ℤ, TauCeti.CircleSobolev.weight s n * (|(n : ℝ)| *
          ‖if memA1 K M n n₁ (n - n₁) then
            oscPhase t (modulation n n₁ (n - n₁)) * a n₁ * b (n - n₁) else 0‖) := by
      rw [tsum_mul_left, tsum_mul_left]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
        (TauCeti.CircleSobolev.weight_nonneg _ _)
    refine h2.trans ?_
    rw [← tsum_mul_left]
    refine (((hmode_c n).norm.mul_left |(n : ℝ)|).mul_left
      (TauCeti.CircleSobolev.weight s n)).tsum_le_tsum (fun n₁ ↦ ?_)
      ((hb_mode n).mul_left ((2 / 3 : ℝ) * K))
    by_cases hmem : memA1 K M n n₁ (n - n₁)
    · obtain ⟨hn1, hn2, hsum, hmod, _⟩ := (memA1_iff _ _ _ _ _).1 hmem
      simp only [hmem, ↓reduceIte, norm_mul, norm_oscPhase, one_mul]
      rw [modulation_eq_neg_three_mul hsum] at hmod
      have hmod' : 3 * |(n : ℝ)| * |(n₁ : ℝ)| * |(n - n₁ : ℝ)| ≤ K := by
        have heq : |((-3 * n * n₁ * (n - n₁) : ℤ) : ℝ)| =
            3 * |(n : ℝ)| * |(n₁ : ℝ)| * |(n - n₁ : ℝ)| := by
          push_cast; simp only [abs_mul, abs_neg]; norm_num
        linarith
      have hx : (1 : ℝ) ≤ |(n₁ : ℝ)| := one_le_abs_z hn1
      have hy : (1 : ℝ) ≤ |(n - n₁ : ℝ)| := by rw [← Int.cast_sub]; exact one_le_abs_z hn2
      have hxy_pos : 0 < |(n₁ : ℝ)| * |(n - n₁ : ℝ)| := mul_pos (by linarith) (by linarith)
      have hn_le : |(n : ℝ)| ≤ (2 / 3 : ℝ) * K * TauCeti.CircleSobolev.weight (-1) n₁ := by
        have hstep1 : |(n : ℝ)| ≤ (K / 3) * |(n₁ : ℝ)|⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]
          nlinarith
        have hstep2 : |(n₁ : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) n₁ := by
          simpa only [TauCeti.CircleSobolev.weight_def, Real.rpow_neg_one] using
            inv_abs_le_two_inv_one_add hn1
        calc |(n : ℝ)| ≤ (K / 3) * |(n₁ : ℝ)|⁻¹ := hstep1
          _ ≤ (K / 3) * (2 * TauCeti.CircleSobolev.weight (-1) n₁) :=
              mul_le_mul_of_nonneg_left hstep2 (by positivity)
          _ = (2 / 3 : ℝ) * K * TauCeti.CircleSobolev.weight (-1) n₁ := by ring
      have hws : TauCeti.CircleSobolev.weight s n ≤
          TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s (n - n₁) := by
        conv_lhs => rw [hsum]
        exact weight_add_mul_le hs n₁ (n - n₁)
      calc TauCeti.CircleSobolev.weight s n * (|(n : ℝ)| * (‖a n₁‖ * ‖b (n - n₁)‖))
          ≤ (TauCeti.CircleSobolev.weight s n₁ * TauCeti.CircleSobolev.weight s (n - n₁)) *
              (((2 / 3 : ℝ) * K * TauCeti.CircleSobolev.weight (-1) n₁) *
                (‖a n₁‖ * ‖b (n - n₁)‖)) :=
            mul_le_mul hws
              (mul_le_mul_of_nonneg_right hn_le (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (mul_nonneg (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
                (TauCeti.CircleSobolev.weight_nonneg _ _))
        _ = (2 / 3 : ℝ) * K * (TauCeti.CircleSobolev.weight (-1) n₁ * u' n₁ * v' (n - n₁)) := by
            dsimp only [u', v']; ring
    · simp only [hmem, ↓reduceIte, norm_zero, mul_zero]
      exact mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set D : ℝ := Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    l2sNorm s a * l2sNorm s b
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)
  have hB_le : (∑' n : ℤ, (∑' n₁ : ℤ,
      TauCeti.CircleSobolev.weight (-1) n₁ * u' n₁ * v' (n - n₁)) ^ 2) ≤ D ^ 2 := by
    have hb_le' : (∑' n : ℤ, (∑' n₁ : ℤ,
        TauCeti.CircleSobolev.weight (-1) n₁ * u' n₁ * v' (n - n₁)) ^ 2) ≤
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
          (∑' n : ℤ, u' n ^ 2) * (∑' n : ℤ, v' n ^ 2) := by
      simpa only [show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num] using hker_le
    refine hb_le'.trans ?_
    dsimp only [D]
    rw [mul_pow, mul_pow, Real.sq_sqrt hW_nn]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha_le hW_nn) hb_le
      (tsum_nonneg fun _ ↦ sq_nonneg _) (mul_nonneg hW_nn (sq_nonneg _))
  obtain ⟨hl2, hnorm⟩ := l2s_of_pointwise_sq_bound (by positivity : 0 ≤ (2 / 3 : ℝ) * K) hD_nn
    hpt hb_sum hB_le
  refine ⟨hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constN11]; ring

/-- **Lemma 4.3 (`LEM:N11K`)**: Nearly resonant bilinear estimate for $\mathcal{N}^{(1)}_1(t)(f, g)$
on mean-zero functions in $H^s(\mathbb{T})$, uniform in $t \in \mathbb{R}$, $K \ge 1$, and $M$. -/
theorem lemma_N11K {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ) (f g : RealHSpaceZero s),
      l2sNorm s (opN11Coeff K M t f.coeff g.coeff) ≤ C * K * ‖f‖ * ‖g‖ := by
  refine ⟨constN11, constN11_pos, fun {K} hK M t f g ↦ ?_⟩
  have hbound := (opN11Coeff_l2s_bound hs (by linarith : 0 ≤ K) M t (a := f.coeff) (b := g.coeff)
    (RealHSpace.hasSum_norm_sq f.1).summable (RealHSpace.hasSum_norm_sq g.1).summable).2
  simpa only [l2sNorm_coeff_realHSpaceZero] using hbound

/-- Quantitative $\ell^2_s$ bound for $\mathcal{N}^{(2)}_1$ ($K \ge 1$, Lemma 4.4). -/
theorem opN21Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 1 ≤ K) (M : Option ℕ) (t : ℝ)
    {a b c : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (hb : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖b n‖ ^ 2))
    (hc : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖c n‖ ^ 2)) :
    Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opN21Coeff K M t a b c n‖ ^ 2) ∧
      l2sNorm s (opN21Coeff K M t a b c) ≤
        constN21 * K * l2sNorm s a * l2sNorm s b * l2sNorm s c := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hb', hb_le⟩ := summable_weighted_norm_sq s hb
  obtain ⟨hc', hc_le⟩ := summable_weighted_norm_sq s hc
  obtain ⟨ha0, ha0_le⟩ := l2s_zero_le hs ha
  obtain ⟨hb0, hb0_le⟩ := l2s_zero_le hs hb
  obtain ⟨hc0, hc0_le⟩ := l2s_zero_le hs hc
  let u' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a k‖
  let v' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖b k‖
  let w' : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖c k‖
  obtain ⟨ht_mode, ht_sum, ht_le⟩ := trilinear_decoupled_kernel_l2
    (by norm_num : (-1 : ℝ) < -1 / 2)
    (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun k ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    ha' hb' hc'
  have hc_neg : Summable (fun k : ℤ ↦ ‖c (-k)‖ ^ 2) := (Equiv.neg ℤ).summable_iff.2 hc0
  have hc_neg_eq : (∑' k : ℤ, ‖c (-k)‖ ^ 2) = l2sNorm 0 c ^ 2 := by
    have heq : (∑' k : ℤ, ‖c (-k)‖ ^ 2) = ∑' k : ℤ, ‖c k‖ ^ 2 :=
      (Equiv.neg ℤ).tsum_eq (fun k ↦ ‖c k‖ ^ 2)
    rw [heq, l2sNorm_sq]
    simp [TauCeti.CircleSobolev.weight_zero_left]
  obtain ⟨hbc_sum, hbc_sq⟩ := cauchy_schwarz_tsum_sq
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hb0 hc_neg
  have hbc_le : (∑' k : ℤ, ‖b k‖ * ‖c (-k)‖) ≤ l2sNorm s b * l2sNorm s c := by
    refine (pow_le_pow_iff_left₀
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _)) two_ne_zero).1
      (hbc_sq.trans ?_)
    have hb_eq : (∑' i : ℤ, ‖b i‖ ^ 2) = l2sNorm 0 b ^ 2 := by
      rw [l2sNorm_sq]; simp [TauCeti.CircleSobolev.weight_zero_left]
    rw [hb_eq, hc_neg_eq, mul_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (l2sNorm_nonneg _ _) hb0_le 2)
      (pow_le_pow_left₀ (l2sNorm_nonneg _ _) hc0_le 2)
      (sq_nonneg _) (sq_nonneg _)
  obtain ⟨hac_sum, hac_sq⟩ := cauchy_schwarz_tsum_sq
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) ha0 hc_neg
  have hac_le : (∑' k : ℤ, ‖a k‖ * ‖c (-k)‖) ≤ l2sNorm s a * l2sNorm s c := by
    refine (pow_le_pow_iff_left₀
      (tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _)) two_ne_zero).1
      (hac_sq.trans ?_)
    have ha_eq : (∑' i : ℤ, ‖a i‖ ^ 2) = l2sNorm 0 a ^ 2 := by
      rw [l2sNorm_sq]; simp [TauCeti.CircleSobolev.weight_zero_left]
    rw [ha_eq, hc_neg_eq, mul_pow]
    exact mul_le_mul
      (pow_le_pow_left₀ (l2sNorm_nonneg _ _) ha0_le 2)
      (pow_le_pow_left₀ (l2sNorm_nonneg _ _) hc0_le 2)
      (sq_nonneg _) (sq_nonneg _)
  let R₁ : ℤ → ℝ := fun n ↦ K * (u' n * (l2sNorm s b * l2sNorm s c)) +
    K * (v' n * (l2sNorm s a * l2sNorm s c))
  let R₂ : ℤ → ℝ := fun n ↦ ((4 / 3 : ℝ) * K) * ∑' p : ℤ × ℤ,
    TauCeti.CircleSobolev.weight (-1) (n - p.1) * TauCeti.CircleSobolev.weight (-1) (n - p.2) *
      (u' p.1 * v' p.2 * w' (n - p.1 - p.2))
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
      oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
        a p.1 * b p.2 * c (n - p.1 - p.2) else 0) := by
    intro n
    refine Summable.of_norm_bounded (summable_opN2Coeff_terms K M t ha0 hb0 hc0 n).norm fun p ↦ ?_
    by_cases hA2 : memA2 K M n p.1 p.2 (n - p.1 - p.2)
    · obtain ⟨h1, h2, h3, h4, h5, _, h7, h8⟩ := (memA2_iff _ _ _ _ _ _).1 hA2
      have hN2 : memN2 K M n p.1 p.2 (n - p.1 - p.2) :=
        (memN2_iff _ _ _ _ _ _).2 ⟨h1, h2, h3, h4, h5, h7, h8⟩
      simp [hA2, hN2]
    · simp only [hA2, ↓reduceIte, norm_zero]; exact norm_nonneg _
  have hpt : ∀ n : ℤ, TauCeti.CircleSobolev.weight s n * ‖opN21Coeff K M t a b c n‖ ≤
      (2 / 3 : ℝ) * (R₁ n + R₂ n) := by
    intro n
    rw [opN21Coeff_def, norm_mul,
      show ‖(2 * Complex.I / 3 : ℂ)‖ = (2 / 3 : ℝ) by
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_ofNat],
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    let term : ℤ × ℤ → ℝ := fun p ↦
      TauCeti.CircleSobolev.weight s n *
        ‖if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
            a p.1 * b p.2 * c (n - p.1 - p.2) else 0‖
    have hterm_sum : Summable term := (hmode_c n).norm.mul_left _
    have h1 : TauCeti.CircleSobolev.weight s n *
        ‖∑' p : ℤ × ℤ, if memA2 K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-3 * (p.1 + p.2) * (n - p.1) * (n - p.2)) / ((n - p.1 - p.2 : ℤ) : ℂ) *
            a p.1 * b p.2 * c (n - p.1 - p.2) else 0‖ ≤ ∑' p : ℤ × ℤ, term p := by
      dsimp only [term]; rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hmode_c n).norm)
        (TauCeti.CircleSobolev.weight_nonneg _ _)
    refine h1.trans ?_
    let m1 : ℤ × ℤ → ℝ := fun p ↦ if p.1 = n then K * u' n * (‖b p.2‖ * ‖c (-p.2)‖) else 0
    let m2 : ℤ × ℤ → ℝ := fun p ↦ if p.2 = n then K * v' n * (‖a p.1‖ * ‖c (-p.1)‖) else 0
    let m3 : ℤ × ℤ → ℝ := fun p ↦ ((4 / 3 : ℝ) * K) *
      (TauCeti.CircleSobolev.weight (-1) (n - p.1) *
        TauCeti.CircleSobolev.weight (-1) (n - p.2) * (u' p.1 * v' p.2 * w' (n - p.1 - p.2)))
    have hm1_nn_all : 0 ≤ m1 := fun p ↦ by
      dsimp only [m1]; split_ifs
      · exact mul_nonneg (mul_nonneg (by linarith)
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · exact le_rfl
    have hm2_nn_all : 0 ≤ m2 := fun p ↦ by
      dsimp only [m2]; split_ifs
      · exact mul_nonneg (mul_nonneg (by linarith)
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · exact le_rfl
    have hm1_row : ∀ p₁ : ℤ, Summable (fun p₂ : ℤ ↦ m1 (p₁, p₂)) := fun p₁ ↦ by
      by_cases hp₁ : p₁ = n
      · exact (hbc_sum.mul_left (K * u' n)).congr fun p₂ ↦ by simp [m1, hp₁]
      · exact summable_zero.congr fun p₂ ↦ by simp [m1, hp₁]
    have hm1_sum : Summable m1 := by
      rw [summable_prod_of_nonneg hm1_nn_all]
      refine ⟨hm1_row, summable_of_ne_finset_zero (s := {n}) fun p₁ hp₁ ↦ ?_⟩
      have hne : p₁ ≠ n := Finset.notMem_singleton.1 hp₁
      simp [m1, hne]
    have hm1_tsum : ∑' p : ℤ × ℤ, m1 p ≤ K * (u' n * (l2sNorm s b * l2sNorm s c)) := by
      rw [hm1_sum.tsum_prod' hm1_row]
      have hrow_eq : (fun p₁ : ℤ ↦ ∑' p₂ : ℤ, m1 (p₁, p₂)) =
          fun p₁ : ℤ ↦ if p₁ = n then K * u' n * ∑' k : ℤ, ‖b k‖ * ‖c (-k)‖ else 0 := by
        funext p₁
        by_cases hp₁ : p₁ = n
        · simp [m1, hp₁, tsum_mul_left]
        · simp [m1, hp₁]
      rw [hrow_eq, tsum_ite_eq]
      have hu_nn : 0 ≤ K * u' n :=
        mul_nonneg (by linarith)
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hbc_le hu_nn
      dsimp only [u'] at hmul ⊢
      linarith
    have hm2_swap_nn : 0 ≤ (fun q : ℤ × ℤ ↦ m2 (q.2, q.1)) := fun q ↦ hm2_nn_all (q.2, q.1)
    have hm2_row : ∀ p₂ : ℤ, Summable (fun p₁ : ℤ ↦ m2 (p₁, p₂)) := fun p₂ ↦ by
      by_cases hp₂ : p₂ = n
      · exact (hac_sum.mul_left (K * v' n)).congr fun p₁ ↦ by simp [m2, hp₂]
      · exact summable_zero.congr fun p₁ ↦ by simp [m2, hp₂]
    have hm2_swap_sum : Summable (fun q : ℤ × ℤ ↦ m2 (q.2, q.1)) := by
      rw [summable_prod_of_nonneg hm2_swap_nn]
      refine ⟨hm2_row, summable_of_ne_finset_zero (s := {n}) fun p₂ hp₂ ↦ ?_⟩
      have hne : p₂ ≠ n := Finset.notMem_singleton.1 hp₂
      simp [m2, hne]
    have hm2_sum : Summable m2 := (Equiv.prodComm ℤ ℤ).summable_iff.1 hm2_swap_sum
    have hm2_tsum : ∑' p : ℤ × ℤ, m2 p ≤ K * (v' n * (l2sNorm s a * l2sNorm s c)) := by
      have heq_swap : (∑' p : ℤ × ℤ, m2 p) = ∑' q : ℤ × ℤ, m2 (q.2, q.1) :=
        ((Equiv.prodComm ℤ ℤ).tsum_eq m2).symm.trans (tsum_congr fun _ ↦ rfl)
      rw [heq_swap, hm2_swap_sum.tsum_prod' hm2_row]
      have hrow_eq : (fun p₂ : ℤ ↦ ∑' p₁ : ℤ, m2 (p₁, p₂)) =
          fun p₂ : ℤ ↦ if p₂ = n then K * v' n * ∑' k : ℤ, ‖a k‖ * ‖c (-k)‖ else 0 := by
        funext p₂
        by_cases hp₂ : p₂ = n
        · simp [m2, hp₂, tsum_mul_left]
        · simp [m2, hp₂]
      rw [hrow_eq, tsum_ite_eq]
      have hv_nn : 0 ≤ K * v' n :=
        mul_nonneg (by linarith)
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
      have hmul := mul_le_mul_of_nonneg_left hac_le hv_nn
      dsimp only [v'] at hmul ⊢
      linarith
    have hm3_sum : Summable m3 := (ht_mode n).mul_left ((4 / 3 : ℝ) * K)
    have hdom_pt : ∀ p : ℤ × ℤ, term p ≤ m1 p + m2 p + m3 p := by
      intro p
      have hm1_nn : 0 ≤ m1 p := by
        dsimp only [m1]; split_ifs
        · exact mul_nonneg (mul_nonneg (by linarith)
            (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact le_rfl
      have hm2_nn : 0 ≤ m2 p := by
        dsimp only [m2]; split_ifs
        · exact mul_nonneg (mul_nonneg (by linarith)
            (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        · exact le_rfl
      have hm3_nn : 0 ≤ m3 p := mul_nonneg (by linarith)
        (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
          (TauCeti.CircleSobolev.weight_nonneg _ _))
          (mul_nonneg (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
            (norm_nonneg _)) (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
            (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))))
      dsimp only [term]
      by_cases hmem : memA2 K M n p.1 p.2 (n - p.1 - p.2)
      · obtain ⟨hp1, hp2, hp3, hsum, hmod1, hmod2, _, _⟩ := (memA2_iff _ _ _ _ _ _).1 hmem
        simp only [hmem, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
          Complex.norm_intCast]
        have hd3 : |(n - p.1 - p.2 : ℝ)|⁻¹ ≤ 1 := by
          rw [← Int.cast_sub, ← Int.cast_sub]
          exact inv_le_one_of_one_le₀ (one_le_abs_z hp3)
        by_cases hprod0 : ((p.1 + p.2) * (n - p.1) * (n - p.2) : ℤ) = 0
        · have h12_ne : p.1 + p.2 ≠ 0 := fun h0 ↦ by
            rw [modulation_eq_neg_three_mul hsum, h0] at hmod1
            simp only [mul_zero, zero_mul, Int.cast_zero, abs_zero] at hmod1; linarith
          rcases mul_eq_zero.1 hprod0 with h12_23 | h13
          · have h23 : n - p.1 = 0 := (mul_eq_zero.1 h12_23).resolve_left h12_ne
            have hp1_eq : p.1 = n := by omega
            have hp3_eq : n - p.1 - p.2 = -p.2 := by omega
            have hle1 : TauCeti.CircleSobolev.weight s n *
                ((|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) ≤
                m1 p := by
              dsimp only [m1, u']
              rw [hp3_eq]; simp only [hp1_eq, ↓reduceIte]
              have hd : (|((-p.2 : ℤ) : ℝ)|)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (one_le_abs_z (neg_ne_zero.2 hp2))
              have hprod_le : (|((-p.2 : ℤ) : ℝ)|)⁻¹ * ‖a n‖ * ‖b p.2‖ * ‖c (-p.2)‖ ≤
                  K * (‖a n‖ * (‖b p.2‖ * ‖c (-p.2)‖)) := by
                have h1K : (|((-p.2 : ℤ) : ℝ)|)⁻¹ ≤ K := hd.trans hK
                calc (|((-p.2 : ℤ) : ℝ)|)⁻¹ * ‖a n‖ * ‖b p.2‖ * ‖c (-p.2)‖
                    = (|((-p.2 : ℤ) : ℝ)|)⁻¹ * (‖a n‖ * (‖b p.2‖ * ‖c (-p.2)‖)) := by ring
                  _ ≤ K * (‖a n‖ * (‖b p.2‖ * ‖c (-p.2)‖)) :=
                      mul_le_mul_of_nonneg_right h1K
                        (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              calc TauCeti.CircleSobolev.weight s n *
                    ((|((-p.2 : ℤ) : ℝ)|)⁻¹ * ‖a n‖ * ‖b p.2‖ * ‖c (-p.2)‖)
                  ≤ TauCeti.CircleSobolev.weight s n *
                      (K * (‖a n‖ * (‖b p.2‖ * (‖c (-p.2)‖)))) :=
                    mul_le_mul_of_nonneg_left hprod_le
                      (TauCeti.CircleSobolev.weight_nonneg _ _)
                _ = K * (TauCeti.CircleSobolev.weight s n * ‖a n‖) *
                      (‖b p.2‖ * ‖c (-p.2)‖) := by ring
            linarith
          · have hp2_eq : p.2 = n := by omega
            have hp3_eq : n - p.1 - p.2 = -p.1 := by omega
            have hle2 : TauCeti.CircleSobolev.weight s n *
                ((|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) ≤
                m2 p := by
              dsimp only [m2, v']
              rw [hp3_eq]; simp only [hp2_eq, ↓reduceIte]
              have hd : (|((-p.1 : ℤ) : ℝ)|)⁻¹ ≤ 1 :=
                inv_le_one_of_one_le₀ (one_le_abs_z (neg_ne_zero.2 hp1))
              have h1K : (|((-p.1 : ℤ) : ℝ)|)⁻¹ ≤ K := hd.trans hK
              have hprod_le : (|((-p.1 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b n‖ * ‖c (-p.1)‖ ≤
                  K * (‖b n‖ * (‖a p.1‖ * ‖c (-p.1)‖)) := by
                calc (|((-p.1 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b n‖ * ‖c (-p.1)‖
                    = (|((-p.1 : ℤ) : ℝ)|)⁻¹ * (‖b n‖ * (‖a p.1‖ * ‖c (-p.1)‖)) := by ring
                  _ ≤ K * (‖b n‖ * (‖a p.1‖ * ‖c (-p.1)‖)) :=
                      mul_le_mul_of_nonneg_right h1K
                        (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              calc TauCeti.CircleSobolev.weight s n *
                    ((|((-p.1 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b n‖ * ‖c (-p.1)‖)
                  ≤ TauCeti.CircleSobolev.weight s n *
                      (K * (‖b n‖ * (‖a p.1‖ * ‖c (-p.1)‖))) :=
                    mul_le_mul_of_nonneg_left hprod_le
                      (TauCeti.CircleSobolev.weight_nonneg _ _)
                _ = K * (TauCeti.CircleSobolev.weight s n * ‖b n‖) *
                      (‖a p.1‖ * ‖c (-p.1)‖) := by ring
            linarith
        · have hn1_ne : n - p.1 ≠ 0 := fun h0 ↦ hprod0 (by simp [h0])
          have hn2_ne : n - p.2 ≠ 0 := fun h0 ↦ hprod0 (by simp [h0])
          have h12_ne : p.1 + p.2 ≠ 0 := fun h0 ↦ hprod0 (by simp [h0])
          have hmod2' : 3 * (|(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|) ≤ K := by
            have heq : |(((p.1 + p.2) * (p.2 + (n - p.1 - p.2)) *
                (p.1 + (n - p.1 - p.2)) : ℤ) : ℝ)| =
                |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)| := by
              rw [show p.2 + (n - p.1 - p.2) = n - p.1 by ring,
                show p.1 + (n - p.1 - p.2) = n - p.2 by ring]
              push_cast; simp only [abs_mul]
            linarith
          have h12_ge : (1 : ℝ) ≤ |(p.1 + p.2 : ℝ)| := by
            rw [← Int.cast_add]; exact one_le_abs_z h12_ne
          have hn1_pos : 0 < |(n - p.1 : ℝ)| := by
            rw [← Int.cast_sub]; linarith [one_le_abs_z hn1_ne]
          have hn2_pos : 0 < |(n - p.2 : ℝ)| := by
            rw [← Int.cast_sub]; linarith [one_le_abs_z hn2_ne]
          have hinv12 : 1 ≤ (K / 3) * (|(n - p.1 : ℝ)|⁻¹ * |(n - p.2 : ℝ)|⁻¹) := by
            rw [← mul_inv, ← div_eq_mul_inv, one_le_div (mul_pos hn1_pos hn2_pos)]
            nlinarith
          have hw1 : |(n - p.1 : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) (n - p.1) := by
            rw [← Int.cast_sub, TauCeti.CircleSobolev.weight_def, Real.rpow_neg_one]
            exact inv_abs_le_two_inv_one_add hn1_ne
          have hw2 : |(n - p.2 : ℝ)|⁻¹ ≤ 2 * TauCeti.CircleSobolev.weight (-1) (n - p.2) := by
            rw [← Int.cast_sub, TauCeti.CircleSobolev.weight_def, Real.rpow_neg_one]
            exact inv_abs_le_two_inv_one_add hn2_ne
          have hker_le : (|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ ≤
              (4 / 3 : ℝ) * K * (TauCeti.CircleSobolev.weight (-1) (n - p.1) *
                TauCeti.CircleSobolev.weight (-1) (n - p.2)) := by
            have hd3' : (|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ ≤ 1 :=
              inv_le_one_of_one_le₀ (one_le_abs_z hp3)
            calc (|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ ≤ 1 := hd3'
              _ ≤ (K / 3) * (|(n - p.1 : ℝ)|⁻¹ * |(n - p.2 : ℝ)|⁻¹) := hinv12
              _ ≤ (K / 3) * ((2 * TauCeti.CircleSobolev.weight (-1) (n - p.1)) *
                    (2 * TauCeti.CircleSobolev.weight (-1) (n - p.2))) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul hw1 hw2 (by positivity)
                      (mul_nonneg zero_le_two (TauCeti.CircleSobolev.weight_nonneg _ _)))
                    (by linarith)
              _ = (4 / 3 : ℝ) * K * (TauCeti.CircleSobolev.weight (-1) (n - p.1) *
                    TauCeti.CircleSobolev.weight (-1) (n - p.2)) := by ring
          have hws : TauCeti.CircleSobolev.weight s n ≤
              TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2 *
                TauCeti.CircleSobolev.weight s (n - p.1 - p.2) := by
            conv_lhs => rw [hsum]
            exact weight_add3_mul_le hs p.1 p.2 (n - p.1 - p.2)
          have hle3 : TauCeti.CircleSobolev.weight s n *
              ((|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖) ≤
              m3 p := by
            have habc_nn : 0 ≤ ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖ :=
              mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
            calc TauCeti.CircleSobolev.weight s n *
                  ((|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ * ‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖)
                = TauCeti.CircleSobolev.weight s n *
                    ((|((n - p.1 - p.2 : ℤ) : ℝ)|)⁻¹ *
                      (‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖)) := by ring
              _ ≤ (TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2 *
                    TauCeti.CircleSobolev.weight s (n - p.1 - p.2)) *
                    (((4 / 3 : ℝ) * K * (TauCeti.CircleSobolev.weight (-1) (n - p.1) *
                      TauCeti.CircleSobolev.weight (-1) (n - p.2))) *
                      (‖a p.1‖ * ‖b p.2‖ * ‖c (n - p.1 - p.2)‖)) :=
                  mul_le_mul hws (mul_le_mul_of_nonneg_right hker_le habc_nn)
                    (mul_nonneg (by positivity) habc_nn)
                    (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
                      (TauCeti.CircleSobolev.weight_nonneg _ _))
                      (TauCeti.CircleSobolev.weight_nonneg _ _))
              _ = m3 p := by dsimp only [m3, u', v', w']; ring
          linarith
      · simp only [hmem, ↓reduceIte, norm_zero, mul_zero]; linarith
    calc ∑' p : ℤ × ℤ, term p
        ≤ ∑' p : ℤ × ℤ, (m1 p + m2 p + m3 p) :=
          hterm_sum.tsum_le_tsum hdom_pt ((hm1_sum.add hm2_sum).add hm3_sum)
      _ = (∑' p : ℤ × ℤ, m1 p) + (∑' p : ℤ × ℤ, m2 p) + (∑' p : ℤ × ℤ, m3 p) := by
          rw [(hm1_sum.add hm2_sum).tsum_add hm3_sum, hm1_sum.tsum_add hm2_sum]
      _ ≤ R₁ n + R₂ n := by
          dsimp only [R₁, R₂, m3]
          rw [tsum_mul_left]
          linarith [hm1_tsum, hm2_tsum]
  set P_abc : ℝ := l2sNorm s a * l2sNorm s b * l2sNorm s c
  have hP_nn : 0 ≤ P_abc :=
    mul_nonneg (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  have hR1a_sum : Summable (fun n : ℤ ↦ (K * (u' n * (l2sNorm s b * l2sNorm s c))) ^ 2) := by
    refine (ha'.mul_left ((K * (l2sNorm s b * l2sNorm s c)) ^ 2)).congr fun n ↦ by ring
  have hR1a_le : (∑' n : ℤ, (K * (u' n * (l2sNorm s b * l2sNorm s c))) ^ 2) ≤
      (K * P_abc) ^ 2 := by
    have heq : (∑' n : ℤ, (K * (u' n * (l2sNorm s b * l2sNorm s c))) ^ 2) =
        (K * l2sNorm s b * l2sNorm s c) ^ 2 * ∑' n : ℤ, u' n ^ 2 := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ by ring
    rw [heq]
    calc (K * l2sNorm s b * l2sNorm s c) ^ 2 * ∑' n : ℤ, u' n ^ 2
        ≤ (K * l2sNorm s b * l2sNorm s c) ^ 2 * l2sNorm s a ^ 2 :=
          mul_le_mul_of_nonneg_left ha_le (sq_nonneg _)
      _ = (K * P_abc) ^ 2 := by dsimp only [P_abc]; ring
  have hR1b_sum : Summable (fun n : ℤ ↦ (K * (v' n * (l2sNorm s a * l2sNorm s c))) ^ 2) := by
    refine (hb'.mul_left ((K * (l2sNorm s a * l2sNorm s c)) ^ 2)).congr fun n ↦ by ring
  have hR1b_le : (∑' n : ℤ, (K * (v' n * (l2sNorm s a * l2sNorm s c))) ^ 2) ≤
      (K * P_abc) ^ 2 := by
    have heq : (∑' n : ℤ, (K * (v' n * (l2sNorm s a * l2sNorm s c))) ^ 2) =
        (K * l2sNorm s a * l2sNorm s c) ^ 2 * ∑' n : ℤ, v' n ^ 2 := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ by ring
    rw [heq]
    calc (K * l2sNorm s a * l2sNorm s c) ^ 2 * ∑' n : ℤ, v' n ^ 2
        ≤ (K * l2sNorm s a * l2sNorm s c) ^ 2 * l2sNorm s b ^ 2 :=
          mul_le_mul_of_nonneg_left hb_le (sq_nonneg _)
      _ = (K * P_abc) ^ 2 := by dsimp only [P_abc]; ring
  obtain ⟨hR1_sum, hR1_le⟩ := l2_add_le
    (mul_nonneg (by linarith) hP_nn) (mul_nonneg (by linarith) hP_nn)
    (fun n ↦ mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _))))
    (fun n ↦ mul_nonneg (by linarith)
      (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _))))
    hR1a_sum hR1b_sum hR1a_le hR1b_le
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  have hR2_sum : Summable (fun n : ℤ ↦ R₂ n ^ 2) :=
    (ht_sum.mul_left (((4 / 3 : ℝ) * K) ^ 2)).congr fun n ↦ by dsimp only [R₂]; ring
  have hR2_le : (∑' n : ℤ, R₂ n ^ 2) ≤
      (((4 / 3 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * K * P_abc) ^ 2 := by
    have heq : (∑' n : ℤ, R₂ n ^ 2) =
        ((4 / 3 : ℝ) * K) ^ 2 * ∑' n : ℤ, (∑' p : ℤ × ℤ,
          TauCeti.CircleSobolev.weight (-1) (n - p.1) *
            TauCeti.CircleSobolev.weight (-1) (n - p.2) *
            (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) ^ 2 := by
      rw [← tsum_mul_left]; refine tsum_congr fun n ↦ by dsimp only [R₂]; ring
    rw [heq]
    have ht_le' : (∑' n : ℤ, (∑' p : ℤ × ℤ,
        TauCeti.CircleSobolev.weight (-1) (n - p.1) *
          TauCeti.CircleSobolev.weight (-1) (n - p.2) *
          (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) ^ 2) ≤
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 2 * P_abc ^ 2 := by
      have h0 : (∑' n : ℤ, (∑' p : ℤ × ℤ,
          TauCeti.CircleSobolev.weight (-1) (n - p.1) *
            TauCeti.CircleSobolev.weight (-1) (n - p.2) *
            (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) ^ 2) ≤
          (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 2 *
            (∑' n : ℤ, u' n ^ 2) * (∑' n : ℤ, v' n ^ 2) * (∑' n : ℤ, w' n ^ 2) := by
        simpa only [show (2 : ℝ) * (-1 : ℝ) = -2 by norm_num] using ht_le
      refine h0.trans ?_
      dsimp only [P_abc]
      rw [mul_pow, mul_pow]
      have h1 := mul_le_mul_of_nonneg_left ha_le
        (sq_nonneg (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k))
      have h2 := mul_le_mul h1 hb_le (tsum_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have h3 := mul_le_mul h2 hc_le (tsum_nonneg fun _ ↦ sq_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
      linarith
    calc ((4 / 3 : ℝ) * K) ^ 2 * ∑' n : ℤ, (∑' p : ℤ × ℤ,
          TauCeti.CircleSobolev.weight (-1) (n - p.1) *
            TauCeti.CircleSobolev.weight (-1) (n - p.2) *
            (u' p.1 * v' p.2 * w' (n - p.1 - p.2))) ^ 2
        ≤ ((4 / 3 : ℝ) * K) ^ 2 *
            ((∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 2 * P_abc ^ 2) :=
          mul_le_mul_of_nonneg_left ht_le' (sq_nonneg _)
      _ = (((4 / 3 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * K * P_abc) ^ 2 := by
          ring
  obtain ⟨hR_sum, hR_le⟩ := l2_add_le
    (add_nonneg (mul_nonneg (by linarith) hP_nn) (mul_nonneg (by linarith) hP_nn))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW_nn) (by linarith)) hP_nn)
    (fun n ↦ add_nonneg
      (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg
        (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _))))
      (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg
        (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (l2sNorm_nonneg _ _) (l2sNorm_nonneg _ _)))))
    (fun n ↦ mul_nonneg (by linarith) (tsum_nonneg fun p ↦
      mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
        (TauCeti.CircleSobolev.weight_nonneg _ _))
        (mul_nonneg (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
          (norm_nonneg _)) (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
          (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))))
    hR1_sum hR2_sum hR1_le hR2_le
  set D : ℝ := (K * P_abc + K * P_abc) +
    ((4 / 3 : ℝ) * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) * K * P_abc
  have hD_nn : 0 ≤ D := add_nonneg
    (add_nonneg (mul_nonneg (by linarith) hP_nn) (mul_nonneg (by linarith) hP_nn))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW_nn) (by linarith)) hP_nn)
  obtain ⟨hl2, hnorm⟩ := l2s_of_pointwise_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 3) hD_nn
    hpt hR_sum hR_le
  refine ⟨hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, P_abc, constN21]; ring

/-- **Lemma 4.4 (`LEM:NR2`)**: Nearly resonant trilinear estimate for
$\mathcal{N}^{(2)}_1(t)(f, g, h)$ on mean-zero functions in $H^s(\mathbb{T})$, uniform in
$t \in \mathbb{R}$, $K \ge 1$, and $M$. -/
theorem lemma_NR2_N21 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ) (f g h : RealHSpaceZero s),
      l2sNorm s (opN21Coeff K M t f.coeff g.coeff h.coeff) ≤
        C * K * ‖f‖ * ‖g‖ * ‖h‖ := by
  refine ⟨constN21, constN21_pos, fun {K} hK M t f g h ↦ ?_⟩
  have hbound := (opN21Coeff_l2s_bound hs hK M t (a := f.coeff) (b := g.coeff) (c := h.coeff)
    (RealHSpace.hasSum_norm_sq f.1).summable
    (RealHSpace.hasSum_norm_sq g.1).summable
    (RealHSpace.hasSum_norm_sq h.1).summable).2
  simpa only [l2sNorm_coeff_realHSpaceZero] using hbound


end Papers.arxiv_2610_29935
