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


public import Papers.arxiv_2610_29935.MultilinearBounds

/-!
# Section 4.1 Quadrilinear and Covariation Drift Bounds (Lemmas 4.5–4.7)

This module proves the quadrilinear Sobolev estimates (`LEM:N31`) for $\mathcal{N}^{(3), 1}$
and $\mathcal{N}^{(3), 2}$ and the Hilbert–Schmidt covariation drift bounds (`LEM:Q1`,
`LEM:Qj`) and perturbation estimates for $\mathcal{Q}^{(2)}$, $\mathcal{Q}^{(3), 1}$,
$\mathcal{Q}^{(3), 2}$ in `arXiv:2610.29935`.

## Main declarations

* `Papers.arxiv_2610_29935.lemma_N31_quad` (Lemma 4.5),
  `Papers.arxiv_2610_29935.lemma_Q1_Q2` (Lemma 4.6),
  `Papers.arxiv_2610_29935.lemma_Qj_Q3` (Lemma 4.7).
* `Papers.arxiv_2610_29935.opQ2Coeff_sub_l2s_bound`,
  `Papers.arxiv_2610_29935.opQ31Coeff_sub_phi_l2s_bound`,
  `Papers.arxiv_2610_29935.opQ32Coeff_sub_phi_l2s_bound`.

## Source correspondence

* Section 4.1 (`\label{LEM:N31}`–`\label{LEM:Qj}`) of
  `SKdVNF_arXiv.tex` (`arXiv:2610.29935`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Real Set Topology

namespace Papers.arxiv_2610_29935

/-! ### Quadrilinear Operators $\mathcal{N}^{(3), 1}$ and $\mathcal{N}^{(3), 2}$ (Lemma 4.5) -/

private def quadKer1 (q : ℤ × ℤ × ℤ) : ℝ :=
  (1 + |(q.2.2 : ℝ)|)⁻¹ * (1 + |(q.1 + q.2.1 : ℝ)|)⁻¹ * (1 + |(q.2.1 + q.2.2 : ℝ)|)⁻¹

private def quadKer2 (q : ℤ × ℤ × ℤ) : ℝ :=
  (1 + |(q.1 + q.2.1 : ℝ)|)⁻¹ * (1 + |(q.2.1 + q.2.2 : ℝ)|)⁻¹ * (1 + |(q.1 + q.2.2 : ℝ)|)⁻¹

private theorem quadKer1_nonneg (q : ℤ × ℤ × ℤ) : 0 ≤ quadKer1 q := by
  unfold quadKer1; positivity

private theorem quadKer2_nonneg (q : ℤ × ℤ × ℤ) : 0 ≤ quadKer2 q := by
  unfold quadKer2; positivity

private theorem quadKer1_sq :
    Summable (fun q : ℤ × ℤ × ℤ ↦ quadKer1 q ^ 2) ∧
      (∑' q : ℤ × ℤ × ℤ, quadKer1 q ^ 2) ≤
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) ^ 3 := by
  have heq : (fun q : ℤ × ℤ × ℤ ↦ quadKer1 q ^ 2) =
      fun p : ℤ × ℤ × ℤ ↦ (1 + |(p.2.2 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 := by
    funext q; unfold quadKer1; ring
  rw [heq]; exact tsum_quad_kernel_1

private theorem quadKer2_sq :
    Summable (fun q : ℤ × ℤ × ℤ ↦ quadKer2 q ^ 2) ∧
      (∑' q : ℤ × ℤ × ℤ, quadKer2 q ^ 2) ≤
        (∑' n : ℤ, TauCeti.CircleSobolev.weight (-2) n) ^ 3 := by
  have heq : (fun q : ℤ × ℤ × ℤ ↦ quadKer2 q ^ 2) =
      fun p : ℤ × ℤ × ℤ ↦ (1 + |(p.1 + p.2.1 : ℝ)|)⁻¹ ^ 2 * (1 + |(p.2.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 *
        (1 + |(p.1 + p.2.2 : ℝ)|)⁻¹ ^ 2 := by
    funext q; unfold quadKer2; ring
  rw [heq]; exact tsum_quad_kernel_2

/-- Quantitative $\ell^2_s$ bound for $\mathcal{N}^{(3), 1}$ ($K \ge 0$, Lemma 4.5). -/
theorem opN31Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a₁ a₂ a₃ a₄ : ℤ → ℂ}
    (ha₁ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₁ n‖ ^ 2))
    (ha₂ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₂ n‖ ^ 2))
    (ha₃ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₃ n‖ ^ 2))
    (ha₄ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₄ n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
        if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
          (((p.1 + p.2.1 : ℤ) : ℂ) *
            oscPhase t (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
              (p.1 + p.2.1) * p.1 * p.2.1))) /
              (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
            a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opN31Coeff K M t a₁ a₂ a₃ a₄ n‖ ^ 2) ∧
      l2sNorm s (opN31Coeff K M t a₁ a₂ a₃ a₄) ≤
        constN31 * l2sNorm s a₁ * l2sNorm s a₂ * l2sNorm s a₃ * l2sNorm s a₄ := by
  obtain ⟨h1', h1_le⟩ := summable_weighted_norm_sq s ha₁
  obtain ⟨h2', h2_le⟩ := summable_weighted_norm_sq s ha₂
  obtain ⟨h3', h3_le⟩ := summable_weighted_norm_sq s ha₃
  obtain ⟨h4', h4_le⟩ := summable_weighted_norm_sq s ha₄
  let u₁ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₁ k‖
  let u₂ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₂ k‖
  let u₃ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₃ k‖
  let u₄ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₄ k‖
  obtain ⟨hk1_mode, hk1_sum, hk1_le⟩ := quadrilinear_kernel_l2 quadKer1_nonneg quadKer1_sq.1
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    h1' h2' h3' h4'
  obtain ⟨hk2_mode, hk2_sum, hk2_le⟩ := quadrilinear_kernel_l2 quadKer2_nonneg quadKer2_sq.1
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    h1' h2' h3' h4'
  have hpt_term : ∀ (n : ℤ) (p : ℤ × ℤ × ℤ),
      TauCeti.CircleSobolev.weight s n *
        ‖if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
            (((p.1 + p.2.1 : ℤ) : ℂ) *
              oscPhase t (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                (p.1 + p.2.1) * p.1 * p.2.1))) /
                (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                  ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
              a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0‖ ≤
      8 * (quadKer1 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2)) +
        quadKer2 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) := by
    intro n p
    set m : ℤ := p.1 + p.2.1
    set n₃ : ℤ := p.2.2
    set n₄ : ℤ := n - p.1 - p.2.1 - p.2.2
    have hu_nn : 0 ≤ u₁ p.1 * u₂ p.2.1 * u₃ n₃ * u₄ n₄ :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    by_cases hmem : memA31 K M n p.1 p.2.1 n₃ n₄
    · obtain ⟨_, hd4, hd123, hd34, hd124⟩ := memA31_denoms_ne_zero hK hmem
      have hsum : n = p.1 + p.2.1 + n₃ + n₄ := by dsimp only [n₃, n₄]; ring
      simp only [hmem, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, mul_one,
        Complex.norm_intCast]
      have h34_eq : n - p.1 - p.2.1 = n₃ + n₄ := by dsimp only [n₃, n₄]; ring
      have h124_eq : n - n₃ = m + n₄ := by dsimp only [m, n₃, n₄]; ring
      have h123_eq : p.1 + p.2.1 + n₃ = m + n₃ := rfl
      rw [h34_eq, h124_eq, h123_eq]
      have hm_tri : |((m : ℤ) : ℝ)| ≤ |((m + n₄ : ℤ) : ℝ)| + |((n₄ : ℤ) : ℝ)| := by
        push_cast
        conv_lhs => rw [show (m : ℝ) = ((m : ℝ) + (n₄ : ℝ)) + (-(n₄ : ℝ)) by ring]
        simpa only [abs_neg] using abs_add_le ((m : ℝ) + (n₄ : ℝ)) (-(n₄ : ℝ))
      have hd4_pos : 0 < |((n₄ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd4]
      have hd123_pos : 0 < |((m + n₃ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd123]
      have hd34_pos : 0 < |((n₃ + n₄ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd34]
      have hd124_pos : 0 < |((m + n₄ : ℤ) : ℝ)| := by linarith [one_le_abs_z hd124]
      have hfrac : |((m : ℤ) : ℝ)| /
          (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| * |((n₃ + n₄ : ℤ) : ℝ)| *
            |((m + n₄ : ℤ) : ℝ)|) ≤
          (|((n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹) +
          (|((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₄ : ℤ) : ℝ)|⁻¹) := by
        calc |((m : ℤ) : ℝ)| /
              (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| * |((n₃ + n₄ : ℤ) : ℝ)| *
                |((m + n₄ : ℤ) : ℝ)|)
            ≤ (|((m + n₄ : ℤ) : ℝ)| + |((n₄ : ℤ) : ℝ)|) /
                (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| * |((n₃ + n₄ : ℤ) : ℝ)| *
                  |((m + n₄ : ℤ) : ℝ)|) :=
              div_le_div_of_nonneg_right hm_tri (by positivity)
          _ = (|((n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹) +
              (|((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ *
                |((m + n₄ : ℤ) : ℝ)|⁻¹) := by
              field_simp [hd4_pos.ne', hd123_pos.ne', hd34_pos.ne', hd124_pos.ne']
      have hb4 := inv_abs_le_two_inv_one_add hd4
      have hb123 := inv_abs_le_two_inv_one_add (show m + n₃ ≠ 0 from hd123)
      have hb34 := inv_abs_le_two_inv_one_add hd34
      have hb124 := inv_abs_le_two_inv_one_add (show m + n₄ ≠ 0 from hd124)
      have hk1_bd : |((n₄ : ℤ) : ℝ)|⁻¹ * |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ ≤
          8 * quadKer1 (m, n₃, n₄) := by
        unfold quadKer1; dsimp only; push_cast at hb4 hb123 hb34 ⊢
        have h12 := mul_le_mul hb4 hb123 (by positivity) (by positivity)
        have h123' := mul_le_mul h12 hb34 (by positivity) (by positivity)
        linarith [show (2 * (1 + |(n₄ : ℝ)|)⁻¹) * (2 * (1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹) *
          (2 * (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹) =
          8 * ((1 + |(n₄ : ℝ)|)⁻¹ * (1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹ *
            (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹) by ring]
      have hk2_bd : |((m + n₃ : ℤ) : ℝ)|⁻¹ * |((n₃ + n₄ : ℤ) : ℝ)|⁻¹ *
          |((m + n₄ : ℤ) : ℝ)|⁻¹ ≤ 8 * quadKer2 (m, n₃, n₄) := by
        unfold quadKer2; dsimp only; push_cast at hb123 hb34 hb124 ⊢
        have h12 := mul_le_mul hb123 hb34 (by positivity) (by positivity)
        have h123' := mul_le_mul h12 hb124 (by positivity) (by positivity)
        linarith [show (2 * (1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹) *
          (2 * (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹) * (2 * (1 + |(m : ℝ) + (n₄ : ℝ)|)⁻¹) =
          8 * ((1 + |(m : ℝ) + (n₃ : ℝ)|)⁻¹ * (1 + |(n₃ : ℝ) + (n₄ : ℝ)|)⁻¹ *
            (1 + |(m : ℝ) + (n₄ : ℝ)|)⁻¹) by ring]
      have hws : TauCeti.CircleSobolev.weight s n ≤
          TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2.1 *
            TauCeti.CircleSobolev.weight s n₃ * TauCeti.CircleSobolev.weight s n₄ := by
        conv_lhs => rw [hsum]
        exact weight_add4_mul_le hs p.1 p.2.1 n₃ n₄
      have ha_nn : 0 ≤ ‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ n₃‖ * ‖a₄ n₄‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
      calc TauCeti.CircleSobolev.weight s n *
            (|((m : ℤ) : ℝ)| / (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| *
              |((n₃ + n₄ : ℤ) : ℝ)| * |((m + n₄ : ℤ) : ℝ)|) *
              ‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ n₃‖ * ‖a₄ n₄‖)
          = TauCeti.CircleSobolev.weight s n *
              ((|((m : ℤ) : ℝ)| / (|((n₄ : ℤ) : ℝ)| * |((m + n₃ : ℤ) : ℝ)| *
                |((n₃ + n₄ : ℤ) : ℝ)| * |((m + n₄ : ℤ) : ℝ)|)) *
                (‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ n₃‖ * ‖a₄ n₄‖)) := by ring
        _ ≤ (TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2.1 *
              TauCeti.CircleSobolev.weight s n₃ * TauCeti.CircleSobolev.weight s n₄) *
              ((8 * quadKer1 (m, n₃, n₄) + 8 * quadKer2 (m, n₃, n₄)) *
                (‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ n₃‖ * ‖a₄ n₄‖)) :=
            mul_le_mul hws
              (mul_le_mul_of_nonneg_right (hfrac.trans (add_le_add hk1_bd hk2_bd)) ha_nn)
              (mul_nonneg (by positivity) ha_nn)
              (mul_nonneg (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
                (TauCeti.CircleSobolev.weight_nonneg _ _))
                (TauCeti.CircleSobolev.weight_nonneg _ _))
                (TauCeti.CircleSobolev.weight_nonneg _ _))
        _ = 8 * (quadKer1 (m, n₃, n₄) * (u₁ p.1 * u₂ p.2.1 * u₃ n₃ * u₄ n₄) +
              quadKer2 (m, n₃, n₄) * (u₁ p.1 * u₂ p.2.1 * u₃ n₃ * u₄ n₄)) := by
            dsimp only [u₁, u₂, u₃, u₄]; ring
    · simp only [hmem, ↓reduceIte, norm_zero, mul_zero]
      exact mul_nonneg (by norm_num)
        (add_nonneg (mul_nonneg (quadKer1_nonneg _) hu_nn)
          (mul_nonneg (quadKer2_nonneg _) hu_nn))
  have hdom_mode : ∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
      8 * (quadKer1 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2)) +
        quadKer2 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
          (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2)))) :=
    fun n ↦ ((hk1_mode n).add (hk2_mode n)).mul_left 8
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
      if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        (((p.1 + p.2.1 : ℤ) : ℂ) *
          oscPhase t (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
            (p.1 + p.2.1) * p.1 * p.2.1))) /
            (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
              ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
          a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0) := by
    intro n
    have hwpos : 0 < TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_pos s n
    refine Summable.of_norm_bounded ((hdom_mode n).mul_left (TauCeti.CircleSobolev.weight s n)⁻¹)
      fun p ↦ ?_
    rw [inv_mul_eq_div, le_div_iff₀ hwpos, mul_comm]
    exact hpt_term n p
  let G₁ : ℤ → ℝ := fun n ↦ ∑' p : ℤ × ℤ × ℤ,
    quadKer1 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
      (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))
  let G₂ : ℤ → ℝ := fun n ↦ ∑' p : ℤ × ℤ × ℤ,
    quadKer2 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
      (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight s n * ‖opN31Coeff K M t a₁ a₂ a₃ a₄ n‖ ≤
        (32 / 9 : ℝ) * (G₁ n + G₂ n) := by
    intro n
    rw [opN31Coeff_def, norm_mul, norm_neg,
      show ‖(4 * Complex.I / 9 : ℂ)‖ = (4 / 9 : ℝ) by
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_ofNat]]
    have h1 : TauCeti.CircleSobolev.weight s n *
        ‖∑' p : ℤ × ℤ × ℤ, if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
            (((p.1 + p.2.1 : ℤ) : ℂ) *
              oscPhase t (-3 * ((p.1 + p.2.1 + p.2.2) * (n - p.1 - p.2.1) * (n - p.2.2) +
                (p.1 + p.2.1) * p.1 * p.2.1))) /
                (((n - p.1 - p.2.1 - p.2.2 : ℤ) : ℂ) * ((p.1 + p.2.1 + p.2.2 : ℤ) : ℂ) *
                  ((n - p.1 - p.2.1 : ℤ) : ℂ) * ((n - p.2.2 : ℤ) : ℂ)) *
              a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0‖ ≤
        8 * (G₁ n + G₂ n) := by
      calc TauCeti.CircleSobolev.weight s n * _
          ≤ TauCeti.CircleSobolev.weight s n * ∑' p : ℤ × ℤ × ℤ,
              ‖if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then _ else 0‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hmode_c n).norm)
              (TauCeti.CircleSobolev.weight_nonneg _ _)
        _ = ∑' p : ℤ × ℤ × ℤ, TauCeti.CircleSobolev.weight s n *
              ‖if memA31 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then _ else 0‖ :=
            tsum_mul_left.symm
        _ ≤ ∑' p : ℤ × ℤ × ℤ, 8 *
              (quadKer1 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
                  (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2)) +
                quadKer2 (p.1 + p.2.1, p.2.2, n - p.1 - p.2.1 - p.2.2) *
                  (u₁ p.1 * u₂ p.2.1 * u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2))) :=
            ((hmode_c n).norm.mul_left _).tsum_le_tsum (hpt_term n) (hdom_mode n)
        _ = 8 * (G₁ n + G₂ n) := by
            rw [tsum_mul_left, (hk1_mode n).tsum_add (hk2_mode n)]
    calc TauCeti.CircleSobolev.weight s n * ((4 / 9 : ℝ) * _)
        = (4 / 9 : ℝ) * (TauCeti.CircleSobolev.weight s n * _) := by ring
      _ ≤ (4 / 9 : ℝ) * (8 * (G₁ n + G₂ n)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (32 / 9 : ℝ) * (G₁ n + G₂ n) := by ring
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set A : ℝ := (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ) *
    l2sNorm s a₁ * l2sNorm s a₂ * l2sNorm s a₃ * l2sNorm s a₄
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hW_nn _) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  have hA_sq : A ^ 2 = (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 3 *
      l2sNorm s a₁ ^ 2 * l2sNorm s a₂ ^ 2 * l2sNorm s a₃ ^ 2 * l2sNorm s a₄ ^ 2 := by
    dsimp only [A]
    have hrpow : ((∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ)) ^ 2 =
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 3 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hW_nn]
      norm_num
    calc (((∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ) *
          l2sNorm s a₁ * l2sNorm s a₂ * l2sNorm s a₃ * l2sNorm s a₄)) ^ 2
        = ((∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ)) ^ 2 *
            l2sNorm s a₁ ^ 2 * l2sNorm s a₂ ^ 2 * l2sNorm s a₃ ^ 2 * l2sNorm s a₄ ^ 2 := by ring
      _ = _ := by rw [hrpow]
  have hprod_le : ∀ {K_val : ℝ}, K_val ≤ (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 3 →
      K_val * (∑' n : ℤ, u₁ n ^ 2) * (∑' n : ℤ, u₂ n ^ 2) *
        (∑' n : ℤ, u₃ n ^ 2) * (∑' n : ℤ, u₄ n ^ 2) ≤ A ^ 2 := by
    intro K_val hK_val
    rw [hA_sq]
    have h01 := mul_le_mul hK_val h1_le (tsum_nonneg fun _ ↦ sq_nonneg _) (pow_nonneg hW_nn 3)
    have h02 := mul_le_mul h01 h2_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (pow_nonneg hW_nn 3) (sq_nonneg _))
    have h03 := mul_le_mul h02 h3_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hW_nn 3) (sq_nonneg _)) (sq_nonneg _))
    exact mul_le_mul h03 h4_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hW_nn 3) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _))
  have hG1_le : (∑' n : ℤ, G₁ n ^ 2) ≤ A ^ 2 := hk1_le.trans (hprod_le quadKer1_sq.2)
  have hG2_le : (∑' n : ℤ, G₂ n ^ 2) ≤ A ^ 2 := hk2_le.trans (hprod_le quadKer2_sq.2)
  obtain ⟨hG_sum, hG_le⟩ := l2_add_le hA_nn hA_nn
    (fun n ↦ tsum_nonneg fun _ ↦ mul_nonneg (quadKer1_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))))
    (fun n ↦ tsum_nonneg fun _ ↦ mul_nonneg (quadKer2_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))))
    hk1_sum hk2_sum hG1_le hG2_le
  obtain ⟨hl2, hnorm⟩ := l2s_of_pointwise_sq_bound (by norm_num : (0 : ℝ) ≤ 32 / 9)
    (add_nonneg hA_nn hA_nn) hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [A, constN31]; ring

/-- Quantitative $\ell^2_s$ bound for $\mathcal{N}^{(3), 2}$ ($K \ge 0$, Lemma 4.5). -/
theorem opN32Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a₁ a₂ a₃ a₄ : ℤ → ℂ}
    (ha₁ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₁ n‖ ^ 2))
    (ha₂ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₂ n‖ ^ 2))
    (ha₃ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₃ n‖ ^ 2))
    (ha₄ : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a₄ n‖ ^ 2)) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
        if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
          oscPhase t (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
              (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
              (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
            a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opN32Coeff K M t a₁ a₂ a₃ a₄ n‖ ^ 2) ∧
      l2sNorm s (opN32Coeff K M t a₁ a₂ a₃ a₄) ≤
        constN32 * l2sNorm s a₁ * l2sNorm s a₂ * l2sNorm s a₃ * l2sNorm s a₄ := by
  obtain ⟨h1', h1_le⟩ := summable_weighted_norm_sq s ha₁
  obtain ⟨h2', h2_le⟩ := summable_weighted_norm_sq s ha₂
  obtain ⟨h3', h3_le⟩ := summable_weighted_norm_sq s ha₃
  obtain ⟨h4', h4_le⟩ := summable_weighted_norm_sq s ha₄
  let u₁ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₁ k‖
  let u₂ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₂ k‖
  let u₃ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₃ k‖
  let u₄ : ℤ → ℝ := fun k ↦ TauCeti.CircleSobolev.weight s k * ‖a₄ k‖
  -- Relabel (p₁, p₂) ↔ (p₃, n₄) so u₃, u₄ sit in the first two slots of `quadrilinear_kernel_l2`
  obtain ⟨hk2_mode, hk2_sum, hk2_le⟩ := quadrilinear_kernel_l2 quadKer2_nonneg quadKer2_sq.1
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    (fun _ ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    h3' h4' h1' h2'
  let swapEq (n : ℤ) : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ :=
    { toFun := fun p ↦ (p.2.2, n - p.1 - p.2.1 - p.2.2, p.1)
      invFun := fun q ↦ (q.2.2, n - q.1 - q.2.1 - q.2.2, q.1)
      left_inv := fun ⟨p₁, p₂, p₃⟩ ↦ Prod.ext rfl (Prod.ext (by ring) rfl)
      right_inv := fun ⟨q₁, q₂, q₃⟩ ↦ Prod.ext rfl (Prod.ext (by ring) rfl) }
  have hpt_term : ∀ (n : ℤ) (p : ℤ × ℤ × ℤ),
      TauCeti.CircleSobolev.weight s n *
        ‖if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
            oscPhase t (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
              a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0‖ ≤
      8 * (let q := swapEq n p
        quadKer2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
          (u₃ q.1 * u₄ q.2.1 * u₁ q.2.2 * u₂ (n - q.1 - q.2.1 - q.2.2))) := by
    intro n p
    dsimp only [swapEq, Equiv.coe_fn_mk]
    have hq22 : n - (p.2.2 + (n - p.1 - p.2.1 - p.2.2)) - p.1 = p.2.1 := by ring
    have hq_sub : n - p.2.2 - (n - p.1 - p.2.1 - p.2.2) - p.1 = p.2.1 := by ring
    rw [hq_sub]
    have hu_nn : 0 ≤ u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2) * u₁ p.1 * u₂ p.2.1 :=
      mul_nonneg (mul_nonneg (mul_nonneg
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _)))
        (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _) (norm_nonneg _))
    by_cases hmem : memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
    · obtain ⟨_, hd12, _, hd234, hd134⟩ := memA32_denoms_ne_zero hK hmem
      have h234_eq : p.2.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n - p.1 := by ring
      have h134_eq : p.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) = n - p.2.1 := by ring
      rw [h234_eq] at hd234
      rw [h134_eq] at hd134
      simp only [hmem, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      have hb12 := inv_abs_le_two_inv_one_add hd12
      have hb234 := inv_abs_le_two_inv_one_add hd234
      have hb134 := inv_abs_le_two_inv_one_add hd134
      have hker_bd : (|((p.1 + p.2.1 : ℤ) : ℝ)| * |((n - p.1 : ℤ) : ℝ)| *
          |((n - p.2.1 : ℤ) : ℝ)|)⁻¹ ≤
          8 * quadKer2 (p.2.2 + (n - p.1 - p.2.1 - p.2.2), p.1, p.2.1) := by
        rw [mul_inv, mul_inv]
        unfold quadKer2; dsimp only
        push_cast at hb12 hb234 hb134 ⊢
        rw [show (p.2.2 : ℝ) + ((n : ℝ) - p.1 - p.2.1 - p.2.2) + p.1 = (n : ℝ) - p.2.1 by ring,
          show (p.2.2 : ℝ) + ((n : ℝ) - p.1 - p.2.1 - p.2.2) + p.2.1 = (n : ℝ) - p.1 by ring]
        have hm12 := mul_le_mul hb12 hb234 (by positivity) (by positivity)
        have hm123 := mul_le_mul hm12 hb134 (by positivity) (by positivity)
        linarith [show (2 * (1 + |(p.1 : ℝ) + (p.2.1 : ℝ)|)⁻¹) *
          (2 * (1 + |(n : ℝ) - (p.1 : ℝ)|)⁻¹) * (2 * (1 + |(n : ℝ) - (p.2.1 : ℝ)|)⁻¹) =
          8 * ((1 + |(n : ℝ) - (p.2.1 : ℝ)|)⁻¹ * (1 + |(p.1 : ℝ) + (p.2.1 : ℝ)|)⁻¹ *
            (1 + |(n : ℝ) - (p.1 : ℝ)|)⁻¹) by ring]
      have hsum : n = p.1 + p.2.1 + p.2.2 + (n - p.1 - p.2.1 - p.2.2) := by ring
      have hws : TauCeti.CircleSobolev.weight s n ≤
          TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2.1 *
            TauCeti.CircleSobolev.weight s p.2.2 *
            TauCeti.CircleSobolev.weight s (n - p.1 - p.2.1 - p.2.2) := by
        conv_lhs => rw [hsum]
        exact weight_add4_mul_le hs p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2)
      have ha_nn : 0 ≤ ‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ p.2.2‖ * ‖a₄ (n - p.1 - p.2.1 - p.2.2)‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
          (norm_nonneg _)
      calc TauCeti.CircleSobolev.weight s n *
            ((|((p.1 + p.2.1 : ℤ) : ℝ)| * |((n - p.1 : ℤ) : ℝ)| *
              |((n - p.2.1 : ℤ) : ℝ)|)⁻¹ *
              ‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ p.2.2‖ * ‖a₄ (n - p.1 - p.2.1 - p.2.2)‖)
          = TauCeti.CircleSobolev.weight s n *
              ((|((p.1 + p.2.1 : ℤ) : ℝ)| * |((n - p.1 : ℤ) : ℝ)| *
                |((n - p.2.1 : ℤ) : ℝ)|)⁻¹ *
                (‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ p.2.2‖ * ‖a₄ (n - p.1 - p.2.1 - p.2.2)‖)) := by ring
        _ ≤ (TauCeti.CircleSobolev.weight s p.1 * TauCeti.CircleSobolev.weight s p.2.1 *
              TauCeti.CircleSobolev.weight s p.2.2 *
              TauCeti.CircleSobolev.weight s (n - p.1 - p.2.1 - p.2.2)) *
              ((8 * quadKer2 (p.2.2 + (n - p.1 - p.2.1 - p.2.2), p.1, p.2.1)) *
                (‖a₁ p.1‖ * ‖a₂ p.2.1‖ * ‖a₃ p.2.2‖ * ‖a₄ (n - p.1 - p.2.1 - p.2.2)‖)) :=
            mul_le_mul hws (mul_le_mul_of_nonneg_right hker_bd ha_nn)
              (mul_nonneg (by positivity) ha_nn)
              (mul_nonneg (mul_nonneg (mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
                (TauCeti.CircleSobolev.weight_nonneg _ _))
                (TauCeti.CircleSobolev.weight_nonneg _ _))
                (TauCeti.CircleSobolev.weight_nonneg _ _))
        _ = 8 * (quadKer2 (p.2.2 + (n - p.1 - p.2.1 - p.2.2), p.1, p.2.1) *
              (u₃ p.2.2 * u₄ (n - p.1 - p.2.1 - p.2.2) * u₁ p.1 * u₂ p.2.1)) := by
            dsimp only [u₁, u₂, u₃, u₄]; ring
    · simp only [hmem, ↓reduceIte, norm_zero, mul_zero]
      exact mul_nonneg (by norm_num) (mul_nonneg (quadKer2_nonneg _) hu_nn)
  have hdom_mode : ∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
      8 * (let q := swapEq n p
        quadKer2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
          (u₃ q.1 * u₄ q.2.1 * u₁ q.2.2 * u₂ (n - q.1 - q.2.1 - q.2.2)))) :=
    fun n ↦ ((swapEq n).summable_iff.2 (hk2_mode n)).mul_left 8
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ × ℤ ↦
      if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
        oscPhase t (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
            (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
            (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
          a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0) := by
    intro n
    have hwpos : 0 < TauCeti.CircleSobolev.weight s n := TauCeti.CircleSobolev.weight_pos s n
    refine Summable.of_norm_bounded ((hdom_mode n).mul_left (TauCeti.CircleSobolev.weight s n)⁻¹)
      fun p ↦ ?_
    rw [inv_mul_eq_div, le_div_iff₀ hwpos, mul_comm]
    exact hpt_term n p
  let G₂ : ℤ → ℝ := fun n ↦ ∑' q : ℤ × ℤ × ℤ,
    quadKer2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
      (u₃ q.1 * u₄ q.2.1 * u₁ q.2.2 * u₂ (n - q.1 - q.2.1 - q.2.2))
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight s n * ‖opN32Coeff K M t a₁ a₂ a₃ a₄ n‖ ≤
        (16 / 9 : ℝ) * G₂ n := by
    intro n
    rw [opN32Coeff_def, norm_mul, norm_neg,
      show ‖(2 * Complex.I / 9 : ℂ)‖ = (2 / 9 : ℝ) by
        rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_ofNat]]
    have h1 : TauCeti.CircleSobolev.weight s n *
        ‖∑' p : ℤ × ℤ × ℤ, if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then
            oscPhase t (-3 * ((p.1 + p.2.1) * (n - p.1) * (n - p.2.1) +
                (n - p.1 - p.2.1) * p.2.2 * (n - p.1 - p.2.1 - p.2.2))) /
                (((p.1 + p.2.1 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) * ((n - p.2.1 : ℤ) : ℂ)) *
              a₁ p.1 * a₂ p.2.1 * a₃ p.2.2 * a₄ (n - p.1 - p.2.1 - p.2.2) else 0‖ ≤
        8 * G₂ n := by
      calc TauCeti.CircleSobolev.weight s n * _
          ≤ TauCeti.CircleSobolev.weight s n * ∑' p : ℤ × ℤ × ℤ,
              ‖if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then _ else 0‖ :=
            mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hmode_c n).norm)
              (TauCeti.CircleSobolev.weight_nonneg _ _)
        _ = ∑' p : ℤ × ℤ × ℤ, TauCeti.CircleSobolev.weight s n *
              ‖if memA32 K M n p.1 p.2.1 p.2.2 (n - p.1 - p.2.1 - p.2.2) then _ else 0‖ :=
            tsum_mul_left.symm
        _ ≤ ∑' p : ℤ × ℤ × ℤ, 8 * (let q := swapEq n p
              quadKer2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
                (u₃ q.1 * u₄ q.2.1 * u₁ q.2.2 * u₂ (n - q.1 - q.2.1 - q.2.2))) :=
            ((hmode_c n).norm.mul_left _).tsum_le_tsum (hpt_term n) (hdom_mode n)
        _ = 8 * G₂ n := by
            rw [tsum_mul_left]
            congr 1
            exact (swapEq n).tsum_eq (fun q : ℤ × ℤ × ℤ ↦
              quadKer2 (q.1 + q.2.1, q.2.2, n - q.1 - q.2.1 - q.2.2) *
                (u₃ q.1 * u₄ q.2.1 * u₁ q.2.2 * u₂ (n - q.1 - q.2.1 - q.2.2)))
    calc TauCeti.CircleSobolev.weight s n * ((2 / 9 : ℝ) * _)
        = (2 / 9 : ℝ) * (TauCeti.CircleSobolev.weight s n * _) := by ring
      _ ≤ (2 / 9 : ℝ) * (8 * G₂ n) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (16 / 9 : ℝ) * G₂ n := by ring
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set A : ℝ := (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ) *
    l2sNorm s a₁ * l2sNorm s a₂ * l2sNorm s a₃ * l2sNorm s a₄
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hW_nn _) (l2sNorm_nonneg _ _))
    (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)) (l2sNorm_nonneg _ _)
  have hG2_le : (∑' n : ℤ, G₂ n ^ 2) ≤ A ^ 2 := by
    refine hk2_le.trans ?_
    have hrpow : ((∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ)) ^ 2 =
        (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 3 := by
      rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hW_nn]; norm_num
    have h01 := mul_le_mul quadKer2_sq.2 h3_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (pow_nonneg hW_nn 3)
    have h02 := mul_le_mul h01 h4_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (pow_nonneg hW_nn 3) (sq_nonneg _))
    have h03 := mul_le_mul h02 h1_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (pow_nonneg hW_nn 3) (sq_nonneg _)) (sq_nonneg _))
    have h04 := mul_le_mul h03 h2_le (tsum_nonneg fun _ ↦ sq_nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hW_nn 3) (sq_nonneg _)) (sq_nonneg _))
        (sq_nonneg _))
    refine h04.trans_eq ?_
    dsimp only [A]
    calc (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ 3 *
          l2sNorm s a₃ ^ 2 * l2sNorm s a₄ ^ 2 * l2sNorm s a₁ ^ 2 * l2sNorm s a₂ ^ 2
        = ((∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) ^ (3 / 2 : ℝ)) ^ 2 *
            l2sNorm s a₁ ^ 2 * l2sNorm s a₂ ^ 2 * l2sNorm s a₃ ^ 2 * l2sNorm s a₄ ^ 2 := by
          rw [hrpow]; ring
      _ = _ := by ring
  obtain ⟨hl2, hnorm⟩ := l2s_of_pointwise_sq_bound (by norm_num : (0 : ℝ) ≤ 16 / 9) hA_nn
    hpt hk2_sum hG2_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [A, constN32]; ring

/-- **Lemma 4.5 (`LEM:N31`)**: Quadrilinear $\ell^2_s$ bounds for $\mathcal{N}^{(3), 1}$ and
$\mathcal{N}^{(3), 2}$ on mean-zero functions in $H^s(\mathbb{T})$, uniform in $t \in \mathbb{R}$,
$K \ge 1$, and $M$. -/
theorem lemma_N31_quad {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 1 ≤ K) (M : Option ℕ) (t : ℝ)
      (f₁ f₂ f₃ f₄ : RealHSpaceZero s),
      l2sNorm s (opN31Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff) ≤
        C * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) ∧
      l2sNorm s (opN32Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff) ≤
        C * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) := by
  refine ⟨max constN31 constN32, lt_of_lt_of_le constN31_pos (le_max_left _ _),
    fun {K} hK M t f₁ f₂ f₃ f₄ ↦ ?_⟩
  have h1 := (opN31Coeff_l2s_bound hs (by linarith : 0 ≤ K) M t
    (a₁ := f₁.coeff) (a₂ := f₂.coeff) (a₃ := f₃.coeff) (a₄ := f₄.coeff)
    (RealHSpace.hasSum_norm_sq f₁.1).summable
    (RealHSpace.hasSum_norm_sq f₂.1).summable
    (RealHSpace.hasSum_norm_sq f₃.1).summable
    (RealHSpace.hasSum_norm_sq f₄.1).summable).2.2
  have h2 := (opN32Coeff_l2s_bound hs (by linarith : 0 ≤ K) M t
    (a₁ := f₁.coeff) (a₂ := f₂.coeff) (a₃ := f₃.coeff) (a₄ := f₄.coeff)
    (RealHSpace.hasSum_norm_sq f₁.1).summable
    (RealHSpace.hasSum_norm_sq f₂.1).summable
    (RealHSpace.hasSum_norm_sq f₃.1).summable
    (RealHSpace.hasSum_norm_sq f₄.1).summable).2.2
  simp only [l2sNorm_coeff_realHSpaceZero] at h1 h2
  have hprod_nn : 0 ≤ ‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖ := by positivity
  constructor
  · calc l2sNorm s (opN31Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff)
        ≤ constN31 * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) := by linarith
      _ ≤ max constN31 constN32 * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hprod_nn
  · calc l2sNorm s (opN32Coeff K M t f₁.coeff f₂.coeff f₃.coeff f₄.coeff)
        ≤ constN32 * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) := by linarith
      _ ≤ max constN31 constN32 * (‖f₁‖ * ‖f₂‖ * ‖f₃‖ * ‖f₄‖) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hprod_nn

/-! ### Covariation Drift Operators $\mathcal{Q}^{(2)}$, $\mathcal{Q}^{(3), 1}$,
$\mathcal{Q}^{(3), 2}$ and Perturbation Bounds (Lemmas 4.6–4.7) -/

/-- Difference bound for `phiPhiStar` in terms of Hilbert–Schmidt row norms. -/
theorem norm_phiPhiStar_sub_le {s : ℝ}
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) (n₁ n₂ : ℤ) :
    ‖phiPhiStar Φ₁ n₁ n₂ - phiPhiStar Φ₂ n₁ n₂‖ ≤
      hsRowNorm (Φ₁ - Φ₂) n₁ * hsRowNorm Φ₁ n₂ +
        hsRowNorm Φ₂ n₁ * hsRowNorm (Φ₁ - Φ₂) n₂ := by
  have hdiff : (Φ₁ - Φ₂).IsHilbertSchmidt := hΦ₁.sub hΦ₂
  have hs1 : Summable (fun k : ℤ ↦
      (Φ₁ (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂) := by
    refine Summable.of_norm ?_
    exact (cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (summable_sq_realBasis_row Φ₁ hΦ₁ n₁) (summable_sq_realBasis_row Φ₁ hΦ₁ n₂)).1.congr
      fun _ ↦ (norm_mul _ _).symm
  have hs2 : Summable (fun k : ℤ ↦
      (Φ₂ (realFourierBasis k)).coeff n₁ * (Φ₂ (realFourierBasis k)).coeff n₂) := by
    refine Summable.of_norm ?_
    exact (cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
      (summable_sq_realBasis_row Φ₂ hΦ₂ n₁) (summable_sq_realBasis_row Φ₂ hΦ₂ n₂)).1.congr
      fun _ ↦ (norm_mul _ _).symm
  have hd1 := cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (summable_sq_realBasis_row (Φ₁ - Φ₂) hdiff n₁) (summable_sq_realBasis_row Φ₁ hΦ₁ n₂)
  have hd2 := cauchy_schwarz_tsum_sq (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    (summable_sq_realBasis_row Φ₂ hΦ₂ n₁) (summable_sq_realBasis_row (Φ₁ - Φ₂) hdiff n₂)
  rw [phiPhiStar_def, phiPhiStar_def, ← hs1.tsum_sub hs2]
  have hpt : ∀ k : ℤ,
      ‖(Φ₁ (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂ -
        (Φ₂ (realFourierBasis k)).coeff n₁ * (Φ₂ (realFourierBasis k)).coeff n₂‖ ≤
      ‖((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₁‖ * ‖(Φ₁ (realFourierBasis k)).coeff n₂‖ +
        ‖(Φ₂ (realFourierBasis k)).coeff n₁‖ * ‖((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₂‖ := by
    intro k
    have hid : (Φ₁ (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂ -
        (Φ₂ (realFourierBasis k)).coeff n₁ * (Φ₂ (realFourierBasis k)).coeff n₂ =
        ((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂ +
          (Φ₂ (realFourierBasis k)).coeff n₁ * ((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₂ := by
      simp only [FunLike.coe_sub, Pi.sub_apply, RealHSpace.coeff_sub]; ring
    rw [hid]
    simpa only [norm_mul] using norm_add_le
      (((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂)
      ((Φ₂ (realFourierBasis k)).coeff n₁ * ((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₂)
  have h1_le : (∑' k : ℤ, ‖((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₁‖ *
      ‖(Φ₁ (realFourierBasis k)).coeff n₂‖) ≤ hsRowNorm (Φ₁ - Φ₂) n₁ * hsRowNorm Φ₁ n₂ := by
    rw [hsRowNorm, hsRowNorm, ← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hd1.2
  have h2_le : (∑' k : ℤ, ‖(Φ₂ (realFourierBasis k)).coeff n₁‖ *
      ‖((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₂‖) ≤
      hsRowNorm Φ₂ n₁ * hsRowNorm (Φ₁ - Φ₂) n₂ := by
    rw [hsRowNorm, hsRowNorm, ← Real.sqrt_mul (tsum_nonneg fun _ ↦ sq_nonneg _)]
    exact Real.le_sqrt_of_sq_le hd2.2
  calc ‖∑' k : ℤ, ((Φ₁ (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂ -
          (Φ₂ (realFourierBasis k)).coeff n₁ * (Φ₂ (realFourierBasis k)).coeff n₂)‖
      ≤ ∑' k : ℤ, ‖(Φ₁ (realFourierBasis k)).coeff n₁ * (Φ₁ (realFourierBasis k)).coeff n₂ -
          (Φ₂ (realFourierBasis k)).coeff n₁ * (Φ₂ (realFourierBasis k)).coeff n₂‖ :=
        norm_tsum_le_tsum_norm (hs1.sub hs2).norm
    _ ≤ ∑' k : ℤ,
          (‖((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₁‖ * ‖(Φ₁ (realFourierBasis k)).coeff n₂‖ +
            ‖(Φ₂ (realFourierBasis k)).coeff n₁‖ *
              ‖((Φ₁ - Φ₂) (realFourierBasis k)).coeff n₂‖) :=
        (hs1.sub hs2).norm.tsum_le_tsum hpt (hd1.1.add hd2.1)
    _ = _ := hd1.1.tsum_add hd2.1
    _ ≤ _ := add_le_add h1_le h2_le

/-- Quantitative $\ell^2_s$ bound for $\mathcal{Q}^{(2)}(\Phi)$ (Lemma 4.6). -/
theorem opQ2Coeff_l2s_bound {s : ℝ} (hs : 0 ≤ s) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    (∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
          phiPhiStar Φ n₁ (n - n₁) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opQ2Coeff K M t Φ n‖ ^ 2) ∧
      l2sNorm s (opQ2Coeff K M t Φ) ≤ constQ2 * Φ.hilbertSchmidtNorm ^ 2 := by
  obtain ⟨hrow, hrow_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ hΦ
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA1c_bilinear_majorant hs
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ) K M
    (hsRowNorm_nonneg Φ) (hsRowNorm_nonneg Φ) hrow hrow hrow_eq.le hrow_eq.le
  have hterm : ∀ n n₁ : ℤ,
      ‖if memA1c K M n n₁ (n - n₁) then
          oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            phiPhiStar Φ n₁ (n - n₁) else 0‖ ≤
        if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm Φ n₁ * hsRowNorm Φ (n - n₁) else 0 := by
    intro n n₁
    by_cases h : memA1c K M n n₁ (n - n₁)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast, mul_assoc]
      push_cast
      exact mul_le_mul_of_nonneg_left (norm_phiPhiStar_le_hsRowNorm Φ hΦ n₁ (n - n₁))
        (by positivity)
    · simp [h]
  have hmode_c : ∀ n : ℤ, Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
      oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
        phiPhiStar Φ n₁ (n - n₁) else 0) :=
    fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opQ2Coeff K M t Φ n‖ ≤
      (1 / 3 : ℝ) * ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm Φ n₁ * hsRowNorm Φ (n - n₁) else 0 := by
    intro n
    rw [opQ2Coeff_def, norm_mul, norm_neg, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  set D : ℝ := 2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    Φ.hilbertSchmidtNorm * Φ.hilbertSchmidtNorm
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (by positivity)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 3) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constQ2]; ring

/-- Perturbation bound in $\Phi$ for $\mathcal{Q}^{(2)}(\Phi_1) - \mathcal{Q}^{(2)}(\Phi_2)$. -/
theorem opQ2Coeff_sub_l2s_bound {s : ℝ} (hs : 0 ≤ s) (K : ℝ) (M : Option ℕ) (t : ℝ)
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    l2sNorm s (fun n ↦ opQ2Coeff K M t Φ₁ n - opQ2Coeff K M t Φ₂ n) ≤
      constQ2 * (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm := by
  have hd : (Φ₁ - Φ₂).IsHilbertSchmidt := hΦ₁.sub hΦ₂
  obtain ⟨hr1, hr1_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ₁ hΦ₁
  obtain ⟨hr2, hr2_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ₂ hΦ₂
  obtain ⟨hrd, hrd_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm (Φ₁ - Φ₂) hd
  obtain ⟨hm1, hG1_sum, hG1_le⟩ := memA1c_bilinear_majorant hs
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ₁ - Φ₂))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ₁) K M
    (hsRowNorm_nonneg (Φ₁ - Φ₂)) (hsRowNorm_nonneg Φ₁) hrd hr1 hrd_eq.le hr1_eq.le
  obtain ⟨hm2, hG2_sum, hG2_le⟩ := memA1c_bilinear_majorant hs
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ₂)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ₁ - Φ₂)) K M
    (hsRowNorm_nonneg Φ₂) (hsRowNorm_nonneg (Φ₁ - Φ₂)) hr2 hrd hr2_eq.le hrd_eq.le
  have hs1 := (opQ2Coeff_l2s_bound hs K M t Φ₁ hΦ₁).1
  have hs2 := (opQ2Coeff_l2s_bound hs K M t Φ₂ hΦ₂).1
  let M₁ : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight s n *
    ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
      (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm (Φ₁ - Φ₂) n₁ * hsRowNorm Φ₁ (n - n₁) else 0
  let M₂ : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight s n *
    ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
      (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm Φ₂ n₁ * hsRowNorm (Φ₁ - Φ₂) (n - n₁) else 0
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight s n * ‖opQ2Coeff K M t Φ₁ n - opQ2Coeff K M t Φ₂ n‖ ≤
        (1 / 3 : ℝ) * (M₁ n + M₂ n) := by
    intro n
    have hdiff_eq : opQ2Coeff K M t Φ₁ n - opQ2Coeff K M t Φ₂ n =
        -(1 / 3 : ℂ) * ∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
            (phiPhiStar Φ₁ n₁ (n - n₁) - phiPhiStar Φ₂ n₁ (n - n₁)) else 0 := by
      rw [opQ2Coeff_def, opQ2Coeff_def, ← mul_sub, ← (hs1 n).tsum_sub (hs2 n)]
      congr 1; refine tsum_congr fun n₁ ↦ ?_
      split_ifs <;> ring
    rw [hdiff_eq, norm_mul, norm_neg, show ‖(1 / 3 : ℂ)‖ = (1 / 3 : ℝ) by norm_num]
    have hsub_sum := (hs1 n).sub (hs2 n)
    have hterm : ∀ n₁ : ℤ,
        ‖if memA1c K M n n₁ (n - n₁) then
            oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
              (phiPhiStar Φ₁ n₁ (n - n₁) - phiPhiStar Φ₂ n₁ (n - n₁)) else 0‖ ≤
          (if memA1c K M n n₁ (n - n₁) then
            (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm (Φ₁ - Φ₂) n₁ * hsRowNorm Φ₁ (n - n₁)
          else 0) +
          (if memA1c K M n n₁ (n - n₁) then
            (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm Φ₂ n₁ * hsRowNorm (Φ₁ - Φ₂) (n - n₁)
          else 0) := by
      intro n₁
      by_cases h : memA1c K M n n₁ (n - n₁)
      · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
          Complex.norm_intCast]
        push_cast
        have hcs := norm_phiPhiStar_sub_le Φ₁ Φ₂ hΦ₁ hΦ₂ n₁ (n - n₁)
        have hmul := mul_le_mul_of_nonneg_left hcs
          (by positivity : 0 ≤ (|(n₁ : ℝ)| * |(n : ℝ) - (n₁ : ℝ)|)⁻¹)
        linarith
      · simp [h]
    have hsum_c : Summable (fun n₁ : ℤ ↦ if memA1c K M n n₁ (n - n₁) then
        oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
          (phiPhiStar Φ₁ n₁ (n - n₁) - phiPhiStar Φ₂ n₁ (n - n₁)) else 0) :=
      Summable.of_norm_bounded ((hm1 n).add (hm2 n)) hterm
    have hle_sum : ‖∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        oscPhase t (-(n ^ 3)) / ((n₁ : ℂ) * ((n - n₁ : ℤ) : ℂ)) *
          (phiPhiStar Φ₁ n₁ (n - n₁) - phiPhiStar Φ₂ n₁ (n - n₁)) else 0‖ ≤
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm (Φ₁ - Φ₂) n₁ * hsRowNorm Φ₁ (n - n₁)
        else 0) +
        (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
          (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm Φ₂ n₁ * hsRowNorm (Φ₁ - Φ₂) (n - n₁)
        else 0) :=
      (norm_tsum_le_tsum_norm hsum_c.norm).trans
        ((hsum_c.norm.tsum_le_tsum hterm ((hm1 n).add (hm2 n))).trans_eq
          ((hm1 n).tsum_add (hm2 n)))
    dsimp only [M₁, M₂]
    calc TauCeti.CircleSobolev.weight s n * ((1 / 3 : ℝ) * _)
        = (1 / 3 : ℝ) * (TauCeti.CircleSobolev.weight s n * _) := by ring
      _ ≤ (1 / 3 : ℝ) * (TauCeti.CircleSobolev.weight s n * (_ + _)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle_sum (TauCeti.CircleSobolev.weight_nonneg _ _))
            (by norm_num)
      _ = _ := by ring
  have hM1_eq : ∀ n : ℤ, M₁ n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n *
      (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm (Φ₁ - Φ₂) n₁ * hsRowNorm Φ₁ (n - n₁)
      else 0) ^ 2 := fun n ↦ by
    dsimp only [M₁]
    rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
      ← two_mul]
  have hM2_eq : ∀ n : ℤ, M₂ n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n *
      (∑' n₁ : ℤ, if memA1c K M n n₁ (n - n₁) then
        (|(n₁ : ℝ)| * |(n - n₁ : ℝ)|)⁻¹ * hsRowNorm Φ₂ n₁ * hsRowNorm (Φ₁ - Φ₂) (n - n₁)
      else 0) ^ 2 := fun n ↦ by
    dsimp only [M₂]
    rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
      ← two_mul]
  set Cw : ℝ := 2 * Real.sqrt (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k)
  have hCw : 0 ≤ Cw := by dsimp only [Cw]; positivity
  set A₁ : ℝ := Cw * (Φ₁ - Φ₂).hilbertSchmidtNorm * Φ₁.hilbertSchmidtNorm
  set A₂ : ℝ := Cw * Φ₂.hilbertSchmidtNorm * (Φ₁ - Φ₂).hilbertSchmidtNorm
  have hA₁ : 0 ≤ A₁ := mul_nonneg (mul_nonneg hCw
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
  have hA₂ : 0 ≤ A₂ := mul_nonneg (mul_nonneg hCw
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
  obtain ⟨hM_sum, hM_le⟩ := l2_add_le hA₁ hA₂
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (tsum_nonneg fun _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (hsRowNorm_nonneg _ _))
            (hsRowNorm_nonneg _ _)
        · exact le_rfl))
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (tsum_nonneg fun _ ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (by positivity) (hsRowNorm_nonneg _ _))
            (hsRowNorm_nonneg _ _)
        · exact le_rfl))
    (hG1_sum.congr fun n ↦ (hM1_eq n).symm)
    (hG2_sum.congr fun n ↦ (hM2_eq n).symm)
    (by rw [tsum_congr hM1_eq]; exact hG1_le)
    (by rw [tsum_congr hM2_eq]; exact hG2_le)
  exact (l2s_of_pointwise_sq_bound (by norm_num : (0 : ℝ) ≤ 1 / 3) (add_nonneg hA₁ hA₂)
    hpt hM_sum hM_le).2.trans_eq (by dsimp only [A₁, A₂, Cw, constQ2]; ring)

/-- **Lemma 4.6 (`LEM:Q1`)**: Covariation drift bound $\|\mathcal{Q}^{(2)}(\Phi)(t)\|_{\ell^2_s}
\lesssim \|\Phi\|_{\mathrm{HS}(L^2; H^s)}^2$, uniform in $t \in \mathbb{R}$, $K$, and $M$. -/
theorem lemma_Q1_Q2 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C > 0, ∀ (K : ℝ) (M : Option ℕ) (t : ℝ) (Φ : RealHSpace 0 →L[ℝ] RealHSpace s),
      Φ.IsHilbertSchmidt →
      l2sNorm s (opQ2Coeff K M t Φ) ≤ C * Φ.hilbertSchmidtNorm ^ 2 :=
  ⟨constQ2, constQ2_pos, fun K M t Φ hΦ ↦ (opQ2Coeff_l2s_bound hs K M t Φ hΦ).2.2⟩

/-- Quantitative $\ell^2_s$ bound for $\mathcal{Q}^{(3), 1}$ ($K \ge 0$, Lemma 4.7). -/
theorem opQ31Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ p.1 (n - p.1 - p.2) * a p.2 else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opQ31Coeff K M t a Φ n‖ ^ 2) ∧
      l2sNorm s (opQ31Coeff K M t a Φ) ≤ constQ31 * Φ.hilbertSchmidtNorm ^ 2 * l2sNorm s a := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hrow, hrow_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ hΦ
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant hs hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
    (l2sNorm_nonneg s a)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ) M
    (hsRowNorm_nonneg Φ) (fun _ ↦ norm_nonneg _) (hsRowNorm_nonneg Φ)
    hrow ha' hrow hrow_eq.le ha_le hrow_eq.le
  have hterm : ∀ (n : ℤ) (p : ℤ × ℤ),
      ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
              (n - p.1 - p.2) ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            phiPhiStar Φ p.1 (n - p.1 - p.2) * a p.2 else 0‖ ≤
        if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (hsRowNorm Φ p.1 * ‖a p.2‖ * hsRowNorm Φ (n - p.1 - p.2)) else 0 := by
    intro n p
    by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast
      have hcs := norm_phiPhiStar_le_hsRowNorm Φ hΦ p.1 (n - p.1 - p.2)
      calc _ = (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
              |(n : ℝ) - p.2|)⁻¹ * (‖phiPhiStar Φ p.1 (n - p.1 - p.2)‖ * ‖a p.2‖) := by ring
        _ ≤ (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
              |(n : ℝ) - p.2|)⁻¹ * ((hsRowNorm Φ p.1 * hsRowNorm Φ (n - p.1 - p.2)) * ‖a p.2‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
              (by positivity)
        _ = _ := by ring
    · simp [h]
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦
      if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
            (n - p.1 - p.2) ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ p.1 (n - p.1 - p.2) * a p.2 else 0) :=
    fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opQ31Coeff K M t a Φ n‖ ≤
      (4 / 9 : ℝ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (hsRowNorm Φ p.1 * ‖a p.2‖ * hsRowNorm Φ (n - p.1 - p.2)) else 0 := by
    intro n
    rw [opQ31Coeff_def, norm_mul, show ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set D : ℝ := 4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    Φ.hilbertSchmidtNorm * l2sNorm s a * Φ.hilbertSchmidtNorm
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_four hW_nn) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ))
    (l2sNorm_nonneg _ _)) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 4 / 9) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constQ31]; ring

/-- Perturbation bound in $\Phi$ for $\mathcal{Q}^{(3), 1}(t)(a, \Phi_1) -
\mathcal{Q}^{(3), 1}(t)(a, \Phi_2)$. -/
theorem opQ31Coeff_sub_phi_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    l2sNorm s (fun n ↦ opQ31Coeff K M t a Φ₁ n - opQ31Coeff K M t a Φ₂ n) ≤
      constQ31 * (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm * l2sNorm s a := by
  have hd : (Φ₁ - Φ₂).IsHilbertSchmidt := hΦ₁.sub hΦ₂
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hr1, hr1_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ₁ hΦ₁
  obtain ⟨hr2, hr2_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ₂ hΦ₂
  obtain ⟨hrd, hrd_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm (Φ₁ - Φ₂) hd
  obtain ⟨hm1, hG1_sum, hG1_le⟩ := memA2c_trilinear_majorant hs hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ₁ - Φ₂)) (l2sNorm_nonneg s a)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ₁) M
    (hsRowNorm_nonneg (Φ₁ - Φ₂)) (fun _ ↦ norm_nonneg _) (hsRowNorm_nonneg Φ₁)
    hrd ha' hr1 hrd_eq.le ha_le hr1_eq.le
  obtain ⟨hm2, hG2_sum, hG2_le⟩ := memA2c_trilinear_majorant hs hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ₂) (l2sNorm_nonneg s a)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ₁ - Φ₂)) M
    (hsRowNorm_nonneg Φ₂) (fun _ ↦ norm_nonneg _) (hsRowNorm_nonneg (Φ₁ - Φ₂))
    hr2 ha' hrd hr2_eq.le ha_le hrd_eq.le
  have hs1 := (opQ31Coeff_l2s_bound hs hK M t ha Φ₁ hΦ₁).1
  have hs2 := (opQ31Coeff_l2s_bound hs hK M t ha Φ₂ hΦ₂).1
  let M₁ : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight s n *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
        (hsRowNorm (Φ₁ - Φ₂) p.1 * ‖a p.2‖ * hsRowNorm Φ₁ (n - p.1 - p.2)) else 0
  let M₂ : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight s n *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
        (hsRowNorm Φ₂ p.1 * ‖a p.2‖ * hsRowNorm (Φ₁ - Φ₂) (n - p.1 - p.2)) else 0
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight s n *
        ‖opQ31Coeff K M t a Φ₁ n - opQ31Coeff K M t a Φ₂ n‖ ≤
        (4 / 9 : ℝ) * (M₁ n + M₂ n) := by
    intro n
    have hdiff_eq : opQ31Coeff K M t a Φ₁ n - opQ31Coeff K M t a Φ₂ n =
        (4 / 9 : ℂ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
              (n - p.1 - p.2) ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            (phiPhiStar Φ₁ p.1 (n - p.1 - p.2) - phiPhiStar Φ₂ p.1 (n - p.1 - p.2)) *
            a p.2 else 0 := by
      rw [opQ31Coeff_def, opQ31Coeff_def, ← mul_sub, ← (hs1 n).tsum_sub (hs2 n)]
      congr 1; refine tsum_congr fun p ↦ ?_
      split_ifs <;> ring
    rw [hdiff_eq, norm_mul, show ‖(4 / 9 : ℂ)‖ = (4 / 9 : ℝ) by norm_num]
    have hterm : ∀ p : ℤ × ℤ,
        ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 +
                (n - p.1 - p.2) ^ 3)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              (phiPhiStar Φ₁ p.1 (n - p.1 - p.2) - phiPhiStar Φ₂ p.1 (n - p.1 - p.2)) *
              a p.2 else 0‖ ≤
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
              (hsRowNorm (Φ₁ - Φ₂) p.1 * ‖a p.2‖ * hsRowNorm Φ₁ (n - p.1 - p.2)) else 0) +
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
              (hsRowNorm Φ₂ p.1 * ‖a p.2‖ * hsRowNorm (Φ₁ - Φ₂) (n - p.1 - p.2)) else 0) := by
      intro p
      by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
      · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
          Complex.norm_intCast]
        push_cast
        have hcs := norm_phiPhiStar_sub_le Φ₁ Φ₂ hΦ₁ hΦ₂ p.1 (n - p.1 - p.2)
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcs (norm_nonneg (a p.2)))
          (by positivity : 0 ≤ (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| *
            |(n : ℝ) - p.1| * |(n : ℝ) - p.2|)⁻¹)
        linarith
      · simp [h]
    have hsum_c := Summable.of_norm_bounded ((hm1 n).add (hm2 n)) hterm
    have hle_sum := (norm_tsum_le_tsum_norm hsum_c.norm).trans
      ((hsum_c.norm.tsum_le_tsum hterm ((hm1 n).add (hm2 n))).trans_eq
        ((hm1 n).tsum_add (hm2 n)))
    dsimp only [M₁, M₂]
    calc TauCeti.CircleSobolev.weight s n * ((4 / 9 : ℝ) * _)
        = (4 / 9 : ℝ) * (TauCeti.CircleSobolev.weight s n * _) := by ring
      _ ≤ (4 / 9 : ℝ) * (TauCeti.CircleSobolev.weight s n * (_ + _)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle_sum (TauCeti.CircleSobolev.weight_nonneg _ _))
            (by norm_num)
      _ = _ := by ring
  have hM1_eq : ∀ n : ℤ, M₁ n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n *
      (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (hsRowNorm (Φ₁ - Φ₂) p.1 * ‖a p.2‖ * hsRowNorm Φ₁ (n - p.1 - p.2)) else 0) ^ 2 :=
    fun n ↦ by
      dsimp only [M₁]
      rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
        ← two_mul]
  have hM2_eq : ∀ n : ℤ, M₂ n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n *
      (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (hsRowNorm Φ₂ p.1 * ‖a p.2‖ * hsRowNorm (Φ₁ - Φ₂) (n - p.1 - p.2)) else 0) ^ 2 :=
    fun n ↦ by
      dsimp only [M₂]
      rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
        ← two_mul]
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set Cw : ℝ := 4 * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k
  have hCw : 0 ≤ Cw := mul_nonneg zero_le_four hW_nn
  set A₁ : ℝ := Cw * (Φ₁ - Φ₂).hilbertSchmidtNorm * l2sNorm s a * Φ₁.hilbertSchmidtNorm
  set A₂ : ℝ := Cw * Φ₂.hilbertSchmidtNorm * l2sNorm s a * (Φ₁ - Φ₂).hilbertSchmidtNorm
  have hA₁ : 0 ≤ A₁ := mul_nonneg (mul_nonneg (mul_nonneg hCw
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (l2sNorm_nonneg _ _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
  have hA₂ : 0 ≤ A₂ := mul_nonneg (mul_nonneg (mul_nonneg hCw
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (l2sNorm_nonneg _ _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
  obtain ⟨hM_sum, hM_le⟩ := l2_add_le hA₁ hA₂
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (tsum_nonneg fun _ ↦ by
        split_ifs
        · exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (hsRowNorm_nonneg _ _) (norm_nonneg _)) (hsRowNorm_nonneg _ _))
        · exact le_rfl))
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (tsum_nonneg fun _ ↦ by
        split_ifs
        · exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (hsRowNorm_nonneg _ _) (norm_nonneg _)) (hsRowNorm_nonneg _ _))
        · exact le_rfl))
    (hG1_sum.congr fun n ↦ (hM1_eq n).symm)
    (hG2_sum.congr fun n ↦ (hM2_eq n).symm)
    (by rw [tsum_congr hM1_eq]; exact hG1_le)
    (by rw [tsum_congr hM2_eq]; exact hG2_le)
  exact (l2s_of_pointwise_sq_bound (by norm_num : (0 : ℝ) ≤ 4 / 9) (add_nonneg hA₁ hA₂)
    hpt hM_sum hM_le).2.trans_eq (by dsimp only [A₁, A₂, Cw, constQ31]; ring)

/-- Quantitative $\ell^2_s$ bound for $\mathcal{Q}^{(3), 2}$ ($K \ge 0$, Lemma 4.7). -/
theorem opQ32Coeff_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (Φ : RealHSpace 0 →L[ℝ] RealHSpace s) (hΦ : Φ.IsHilbertSchmidt) :
    (∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦ if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ p.1 p.2 * a (n - p.1 - p.2) else 0)) ∧
      Summable (fun n : ℤ ↦
        TauCeti.CircleSobolev.weight (2 * s) n * ‖opQ32Coeff K M t a Φ n‖ ^ 2) ∧
      l2sNorm s (opQ32Coeff K M t a Φ) ≤ constQ32 * Φ.hilbertSchmidtNorm ^ 2 * l2sNorm s a := by
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hrow, hrow_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ hΦ
  obtain ⟨hmode, hG_sum, hG_le⟩ := memA2c_trilinear_majorant hs hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)
    (l2sNorm_nonneg s a) M
    (hsRowNorm_nonneg Φ) (hsRowNorm_nonneg Φ) (fun _ ↦ norm_nonneg _)
    hrow hrow ha' hrow_eq.le hrow_eq.le ha_le
  have hterm : ∀ (n : ℤ) (p : ℤ × ℤ),
      ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            phiPhiStar Φ p.1 p.2 * a (n - p.1 - p.2) else 0‖ ≤
        if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
            (hsRowNorm Φ p.1 * hsRowNorm Φ p.2 * ‖a (n - p.1 - p.2)‖) else 0 := by
    intro n p
    by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
    · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
        Complex.norm_intCast]
      push_cast
      have hcs := norm_phiPhiStar_le_hsRowNorm Φ hΦ p.1 p.2
      calc _ = (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
              |(n : ℝ) - p.2|)⁻¹ * (‖phiPhiStar Φ p.1 p.2‖ * ‖a (n - p.1 - p.2)‖) := by ring
        _ ≤ (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| * |(n : ℝ) - p.1| *
              |(n : ℝ) - p.2|)⁻¹ *
              ((hsRowNorm Φ p.1 * hsRowNorm Φ p.2) * ‖a (n - p.1 - p.2)‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcs (norm_nonneg _))
              (by positivity)
        _ = _ := by ring
    · simp [h]
  have hmode_c : ∀ n : ℤ, Summable (fun p : ℤ × ℤ ↦
      if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
          (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
            ((n - p.2 : ℤ) : ℂ)) *
          phiPhiStar Φ p.1 p.2 * a (n - p.1 - p.2) else 0) :=
    fun n ↦ Summable.of_norm_bounded (hmode n) (hterm n)
  have hpt : ∀ n : ℤ, ‖opQ32Coeff K M t a Φ n‖ ≤
      (2 / 9 : ℝ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (hsRowNorm Φ p.1 * hsRowNorm Φ p.2 * ‖a (n - p.1 - p.2)‖) else 0 := by
    intro n
    rw [opQ32Coeff_def, norm_mul, show ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left
      ((norm_tsum_le_tsum_norm (hmode_c n).norm).trans
        ((hmode_c n).norm.tsum_le_tsum (hterm n) (hmode n)))
      (by norm_num)
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set D : ℝ := 4 * (∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k) *
    Φ.hilbertSchmidtNorm * Φ.hilbertSchmidtNorm * l2sNorm s a
  have hD_nn : 0 ≤ D := mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg zero_le_four hW_nn) (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ)) (l2sNorm_nonneg _ _)
  obtain ⟨hl2, hnorm⟩ := l2s_of_majorant_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 9) hD_nn
    hpt hG_sum hG_le
  refine ⟨hmode_c, hl2, hnorm.trans_eq ?_⟩
  dsimp only [D, constQ32]; ring

/-- Perturbation bound in $\Phi$ for $\mathcal{Q}^{(3), 2}(t)(a, \Phi_1) -
\mathcal{Q}^{(3), 2}(t)(a, \Phi_2)$. -/
theorem opQ32Coeff_sub_phi_l2s_bound {s K : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K) (M : Option ℕ) (t : ℝ)
    {a : ℤ → ℂ}
    (ha : Summable (fun n : ℤ ↦ TauCeti.CircleSobolev.weight (2 * s) n * ‖a n‖ ^ 2))
    (Φ₁ Φ₂ : RealHSpace 0 →L[ℝ] RealHSpace s)
    (hΦ₁ : Φ₁.IsHilbertSchmidt) (hΦ₂ : Φ₂.IsHilbertSchmidt) :
    l2sNorm s (fun n ↦ opQ32Coeff K M t a Φ₁ n - opQ32Coeff K M t a Φ₂ n) ≤
      constQ32 * (Φ₁.hilbertSchmidtNorm + Φ₂.hilbertSchmidtNorm) *
        (Φ₁ - Φ₂).hilbertSchmidtNorm * l2sNorm s a := by
  have hd : (Φ₁ - Φ₂).IsHilbertSchmidt := hΦ₁.sub hΦ₂
  obtain ⟨ha', ha_le⟩ := summable_weighted_norm_sq s ha
  obtain ⟨hr1, hr1_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ₁ hΦ₁
  obtain ⟨hr2, hr2_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm Φ₂ hΦ₂
  obtain ⟨hrd, hrd_eq⟩ := summable_and_tsum_sq_weight_mul_hsRowNorm (Φ₁ - Φ₂) hd
  obtain ⟨hm1, hG1_sum, hG1_le⟩ := memA2c_trilinear_majorant hs hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ₁ - Φ₂))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ₁) (l2sNorm_nonneg s a) M
    (hsRowNorm_nonneg (Φ₁ - Φ₂)) (hsRowNorm_nonneg Φ₁) (fun _ ↦ norm_nonneg _)
    hrd hr1 ha' hrd_eq.le hr1_eq.le ha_le
  obtain ⟨hm2, hG2_sum, hG2_le⟩ := memA2c_trilinear_majorant hs hK
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg Φ₂)
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg (Φ₁ - Φ₂)) (l2sNorm_nonneg s a) M
    (hsRowNorm_nonneg Φ₂) (hsRowNorm_nonneg (Φ₁ - Φ₂)) (fun _ ↦ norm_nonneg _)
    hr2 hrd ha' hr2_eq.le hrd_eq.le ha_le
  have hs1 := (opQ32Coeff_l2s_bound hs hK M t ha Φ₁ hΦ₁).1
  have hs2 := (opQ32Coeff_l2s_bound hs hK M t ha Φ₂ hΦ₂).1
  let M₁ : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight s n *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
        (hsRowNorm (Φ₁ - Φ₂) p.1 * hsRowNorm Φ₁ p.2 * ‖a (n - p.1 - p.2)‖) else 0
  let M₂ : ℤ → ℝ := fun n ↦ TauCeti.CircleSobolev.weight s n *
    ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
      (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
        (hsRowNorm Φ₂ p.1 * hsRowNorm (Φ₁ - Φ₂) p.2 * ‖a (n - p.1 - p.2)‖) else 0
  have hpt : ∀ n : ℤ,
      TauCeti.CircleSobolev.weight s n *
        ‖opQ32Coeff K M t a Φ₁ n - opQ32Coeff K M t a Φ₂ n‖ ≤
        (2 / 9 : ℝ) * (M₁ n + M₂ n) := by
    intro n
    have hdiff_eq : opQ32Coeff K M t a Φ₁ n - opQ32Coeff K M t a Φ₂ n =
        (2 / 9 : ℂ) * ∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
          oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
            (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
              ((n - p.2 : ℤ) : ℂ)) *
            (phiPhiStar Φ₁ p.1 p.2 - phiPhiStar Φ₂ p.1 p.2) * a (n - p.1 - p.2) else 0 := by
      rw [opQ32Coeff_def, opQ32Coeff_def, ← mul_sub, ← (hs1 n).tsum_sub (hs2 n)]
      congr 1; refine tsum_congr fun p ↦ ?_
      split_ifs <;> ring
    rw [hdiff_eq, norm_mul, show ‖(2 / 9 : ℂ)‖ = (2 / 9 : ℝ) by norm_num]
    have hterm : ∀ p : ℤ × ℤ,
        ‖if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            oscPhase t (-(3 * (p.1 + p.2) * (n - p.1) * (n - p.2) + p.1 ^ 3 + p.2 ^ 3)) /
              (((n - p.1 - p.2 : ℤ) : ℂ) * ((p.1 + p.2 : ℤ) : ℂ) * ((n - p.1 : ℤ) : ℂ) *
                ((n - p.2 : ℤ) : ℂ)) *
              (phiPhiStar Φ₁ p.1 p.2 - phiPhiStar Φ₂ p.1 p.2) * a (n - p.1 - p.2) else 0‖ ≤
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
              (hsRowNorm (Φ₁ - Φ₂) p.1 * hsRowNorm Φ₁ p.2 * ‖a (n - p.1 - p.2)‖) else 0) +
          (if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
            (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
              (hsRowNorm Φ₂ p.1 * hsRowNorm (Φ₁ - Φ₂) p.2 * ‖a (n - p.1 - p.2)‖) else 0) := by
      intro p
      by_cases h : memA2c K M n p.1 p.2 (n - p.1 - p.2)
      · simp only [h, ↓reduceIte, norm_mul, norm_div, norm_oscPhase, one_div,
          Complex.norm_intCast]
        push_cast
        have hcs := norm_phiPhiStar_sub_le Φ₁ Φ₂ hΦ₁ hΦ₂ p.1 p.2
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hcs (norm_nonneg (a (n - p.1 - p.2))))
          (by positivity : 0 ≤ (|(n : ℝ) - p.1 - p.2| * |(p.1 : ℝ) + p.2| *
            |(n : ℝ) - p.1| * |(n : ℝ) - p.2|)⁻¹)
        linarith
      · simp [h]
    have hsum_c := Summable.of_norm_bounded ((hm1 n).add (hm2 n)) hterm
    have hle_sum := (norm_tsum_le_tsum_norm hsum_c.norm).trans
      ((hsum_c.norm.tsum_le_tsum hterm ((hm1 n).add (hm2 n))).trans_eq
        ((hm1 n).tsum_add (hm2 n)))
    dsimp only [M₁, M₂]
    calc TauCeti.CircleSobolev.weight s n * ((2 / 9 : ℝ) * _)
        = (2 / 9 : ℝ) * (TauCeti.CircleSobolev.weight s n * _) := by ring
      _ ≤ (2 / 9 : ℝ) * (TauCeti.CircleSobolev.weight s n * (_ + _)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hle_sum (TauCeti.CircleSobolev.weight_nonneg _ _))
            (by norm_num)
      _ = _ := by ring
  have hM1_eq : ∀ n : ℤ, M₁ n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n *
      (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (hsRowNorm (Φ₁ - Φ₂) p.1 * hsRowNorm Φ₁ p.2 * ‖a (n - p.1 - p.2)‖) else 0) ^ 2 :=
    fun n ↦ by
      dsimp only [M₁]
      rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
        ← two_mul]
  have hM2_eq : ∀ n : ℤ, M₂ n ^ 2 = TauCeti.CircleSobolev.weight (2 * s) n *
      (∑' p : ℤ × ℤ, if memA2c K M n p.1 p.2 (n - p.1 - p.2) then
        (|(n - p.1 - p.2 : ℝ)| * |(p.1 + p.2 : ℝ)| * |(n - p.1 : ℝ)| * |(n - p.2 : ℝ)|)⁻¹ *
          (hsRowNorm Φ₂ p.1 * hsRowNorm (Φ₁ - Φ₂) p.2 * ‖a (n - p.1 - p.2)‖) else 0) ^ 2 :=
    fun n ↦ by
      dsimp only [M₂]
      rw [mul_pow, sq (TauCeti.CircleSobolev.weight s n), ← TauCeti.CircleSobolev.weight_add,
        ← two_mul]
  have hW_nn : 0 ≤ ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k :=
    tsum_nonneg fun _ ↦ TauCeti.CircleSobolev.weight_nonneg _ _
  set Cw : ℝ := 4 * ∑' k : ℤ, TauCeti.CircleSobolev.weight (-2) k
  have hCw : 0 ≤ Cw := mul_nonneg zero_le_four hW_nn
  set A₁ : ℝ := Cw * (Φ₁ - Φ₂).hilbertSchmidtNorm * Φ₁.hilbertSchmidtNorm * l2sNorm s a
  set A₂ : ℝ := Cw * Φ₂.hilbertSchmidtNorm * (Φ₁ - Φ₂).hilbertSchmidtNorm * l2sNorm s a
  have hA₁ : 0 ≤ A₁ := mul_nonneg (mul_nonneg (mul_nonneg hCw
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (l2sNorm_nonneg _ _)
  have hA₂ : 0 ≤ A₂ := mul_nonneg (mul_nonneg (mul_nonneg hCw
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))
    (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)) (l2sNorm_nonneg _ _)
  obtain ⟨hM_sum, hM_le⟩ := l2_add_le hA₁ hA₂
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (tsum_nonneg fun _ ↦ by
        split_ifs
        · exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (hsRowNorm_nonneg _ _) (hsRowNorm_nonneg _ _))
              (norm_nonneg _))
        · exact le_rfl))
    (fun n ↦ mul_nonneg (TauCeti.CircleSobolev.weight_nonneg _ _)
      (tsum_nonneg fun _ ↦ by
        split_ifs
        · exact mul_nonneg (by positivity)
            (mul_nonneg (mul_nonneg (hsRowNorm_nonneg _ _) (hsRowNorm_nonneg _ _))
              (norm_nonneg _))
        · exact le_rfl))
    (hG1_sum.congr fun n ↦ (hM1_eq n).symm)
    (hG2_sum.congr fun n ↦ (hM2_eq n).symm)
    (by rw [tsum_congr hM1_eq]; exact hG1_le)
    (by rw [tsum_congr hM2_eq]; exact hG2_le)
  exact (l2s_of_pointwise_sq_bound (by norm_num : (0 : ℝ) ≤ 2 / 9) (add_nonneg hA₁ hA₂)
    hpt hM_sum hM_le).2.trans_eq (by dsimp only [A₁, A₂, Cw, constQ32]; ring)

/-- **Lemma 4.7 (`LEM:Qj`)**: State-dependent drift bounds for $\mathcal{Q}^{(3), 1}$ and
$\mathcal{Q}^{(3), 2}$, uniform in $t \in \mathbb{R}$, $K \ge 0$, and $M$. -/
theorem lemma_Qj_Q3 {s : ℝ} (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K : ℝ} (_ : 0 ≤ K) (M : Option ℕ) (t : ℝ) (f : RealHSpaceZero s)
      (Φ : RealHSpace 0 →L[ℝ] RealHSpace s),
      Φ.IsHilbertSchmidt →
      l2sNorm s (opQ31Coeff K M t f.coeff Φ) ≤ C * Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ ∧
      l2sNorm s (opQ32Coeff K M t f.coeff Φ) ≤ C * Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ := by
  refine ⟨max constQ31 constQ32, lt_of_lt_of_le constQ31_pos (le_max_left _ _),
    fun {K} hK M t f Φ hΦ ↦ ?_⟩
  have h1 := (opQ31Coeff_l2s_bound hs hK M t (a := f.coeff)
    (RealHSpace.hasSum_norm_sq f.1).summable Φ hΦ).2.2
  have h2 := (opQ32Coeff_l2s_bound hs hK M t (a := f.coeff)
    (RealHSpace.hasSum_norm_sq f.1).summable Φ hΦ).2.2
  simp only [l2sNorm_coeff_realHSpaceZero] at h1 h2
  have hnn : 0 ≤ Φ.hilbertSchmidtNorm ^ 2 * ‖f‖ := by positivity
  exact ⟨h1.trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hnn),
    h2.trans (by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) hnn)⟩


end Papers.arxiv_2610_29935
