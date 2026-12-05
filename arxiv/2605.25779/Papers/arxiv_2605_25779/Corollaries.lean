module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Nasyrov, "Distortion of the triangular
   ratio metric under Moebius transformations", arXiv:2605.25779,
   https://arxiv.org/abs/2605.25779. Original paper copyright (c) 2026 S. Nasyrov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2605_25779.BallMoebius
public import Papers.arxiv_2605_25779.Defs
public import Papers.arxiv_2605_25779.MainTheorem

/-!
# Corollaries of the Main Distortion Theorem

Complete formalization of Section 3 of
S. Nasyrov, *Distortion of the triangular ratio metric under Moebius transformations*
(`arXiv:2605.25779`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_25779.corollary_cor1_bounds`,
  `Papers.arxiv_2605_25779.corollary_cor1_sharp_lower`,
  `Papers.arxiv_2605_25779.corollary_cor1`:
  two-sided distortion inequality
  $(1 + a)^{-1} s_{\mathbb{U}}(z_1, z_2) \le s_{\mathbb{U}}(f(z_1), f(z_2)) \le
  (1 + a) s_{\mathbb{U}}(z_1, z_2)$ and sharpness of both constants.
- `Papers.arxiv_2605_25779.ballReflectionFn_triangularRatio_le`,
  `Papers.arxiv_2605_25779.ballMoebius_triangularRatio_bounds`,
  `Papers.arxiv_2605_25779.corollary_cor2`:
  higher-dimensional distortion bounds
  $(1 + \|a\|)^{-1} s_{\mathbb{B}^n}(z_1, z_2) \le s_{\mathbb{B}^n}(F(z_1), F(z_2)) \le
  (1 + \|a\|) s_{\mathbb{B}^n}(z_1, z_2)$ for every ball Möbius automorphism $F$ of the
  closed unit ball with $a = F(0)$, proved first in any real inner product space and
  specialized to `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2605_25779.cor2_proof_plane_not_invariant_counterexample`:
  concrete 3D counterexample demonstrating that a canonical sphere reflection orthogonal to
  $\partial\mathbb{B}^3$ does not in general preserve the two-dimensional plane spanned by
  $u, v, 0$.
- `Papers.arxiv_2605_25779.corollary_cor3`:
  refined contact-point distortion bound depending on the contact angle $\phi$.
- `Papers.arxiv_2605_25779.witness_th1_cor1_cor3`,
  `Papers.arxiv_2605_25779.witness_cor2_three_dim`:
  concrete non-degenerate joint-satisfiability witnesses for the planar and three-dimensional
  theorems.

## Source correspondence

Corresponds to Section 3 (`s-metric_under_moebius_transform_arx1.tex`, lines 274–331,
`arXiv:2605.25779`):
- `\label{cor1}`: `corollary_cor1_bounds`, `corollary_cor1_sharp_lower`, `corollary_cor1`.
- `\label{cor2}`: `ballReflectionFn_triangularRatio_le`, `ballMoebius_triangularRatio_bounds`,
  `corollary_cor2`, `cor2_proof_plane_not_invariant_counterexample`.
- `\label{cor3}`: `corollary_cor3`.

## Formalization Notes

In the proof of `\label{cor2}` (`s-metric_under_moebius_transform_arx1.tex`, line 291,
`arXiv:2605.25779`), the intermediate claim that any sphere reflection orthogonal to
$\partial\mathbb{B}^n$ preserves the two-dimensional plane $L$ containing $u, v, 0$ is false
for $n \ge 3$ when $a = F(0) \notin L$ (disproved by
`cor2_proof_plane_not_invariant_counterexample`). The statement of Corollary 2 itself holds
unconditionally and is proved here directly via Beardon decomposition and exact
higher-dimensional half-space inversion identities.
-/

public section

namespace Papers.arxiv_2605_25779

open Metric Set
open scoped ComplexConjugate RealInnerProductSpace

/-! ### Two-Sided Unit-Disk Distortion Bounds and Sharpness -/

section Cor1

private lemma triangularRatio_ball_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : E) :
    Metric.triangularRatio (ball (0 : E) 1) (-u) (-v) =
      Metric.triangularRatio (ball (0 : E) 1) u v := by
  let Φ : E ≃ᵢ E := (LinearIsometryEquiv.neg ℝ (E := E)).toIsometryEquiv
  have himg : Φ '' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [Φ, mem_ball_zero_iff] using hy
    · intro hx
      refine ⟨-x, by simpa [mem_ball_zero_iff] using hx, ?_⟩
      change -(-x) = x
      exact neg_neg x
  have h := Metric.triangularRatio_isometryEquiv_image Φ (ball (0 : E) 1) u v
  rw [himg] at h
  exact h

private lemma moebiusDisk_neg_moebiusDisk {a : ℝ} (ha : |a| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    moebiusDisk a (-moebiusDisk a z) = -z := by
  have hneg : moebiusDisk a (-moebiusDisk a z) = -moebiusDisk (-a) (moebiusDisk a z) := by
    have h := moebiusDisk_neg_arg a (moebiusDisk a z)
    rw [h, neg_neg]
  rw [hneg, moebiusDisk_neg_comp ha hz]

/-- Two-sided distortion inequality for unit-disk Möbius automorphisms $f(z) = (z + a)/(1 + a z)$
with $0 \le a < 1$:
$(1 + a)^{-1} s_{\mathbb{U}}(z_1, z_2) \le s_{\mathbb{U}}(f(z_1), f(z_2)) \le
(1 + a) s_{\mathbb{U}}(z_1, z_2)$. -/
theorem corollary_cor1_bounds {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) :
    (1 + a)⁻¹ * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ ≤
        Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ∧
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
        (1 + a) * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
  have h1a_pos : 0 < 1 + a := by linarith
  refine ⟨?_, theorem_th1_upper ha0 ha1 hz₁ hz₂⟩
  have hw₁ : -moebiusDisk a z₁ ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using moebiusDisk_mem_ball ha_abs hz₁
  have hw₂ : -moebiusDisk a z₂ ∈ ball (0 : ℂ) 1 := by
    simpa [mem_ball_zero_iff] using moebiusDisk_mem_ball ha_abs hz₂
  have hup := theorem_th1_upper ha0 ha1 hw₁ hw₂
  rw [moebiusDisk_neg_moebiusDisk ha_abs (mem_ball_zero_iff.mp hz₁).le,
    moebiusDisk_neg_moebiusDisk ha_abs (mem_ball_zero_iff.mp hz₂).le,
    triangularRatio_ball_neg z₁ z₂,
    triangularRatio_ball_neg (moebiusDisk a z₁) (moebiusDisk a z₂)] at hup
  calc (1 + a)⁻¹ * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂
      ≤ (1 + a)⁻¹ * ((1 + a) *
          Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)) :=
        mul_le_mul_of_nonneg_left hup (inv_nonneg.mpr h1a_pos.le)
    _ = Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1a_pos.ne', one_mul]

/-- Sharpness of the lower constant $(1 + a)^{-1}$: for every $0 \le a < 1$ and every
$C > (1 + a)^{-1}$, there exist $z_1, z_2 \in \mathbb{U}$ such that
$s_{\mathbb{U}}(f(z_1), f(z_2)) < C\, s_{\mathbb{U}}(z_1, z_2)$. -/
theorem corollary_cor1_sharp_lower {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {C : ℝ}
    (hC : (1 + a)⁻¹ < C) :
    ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1,
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) <
        C * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by
  have ha_abs : |a| < 1 := by rwa [abs_of_nonneg ha0]
  have h1a_pos : 0 < 1 + a := by linarith
  have hC_pos : 0 < C := (inv_pos.mpr h1a_pos).trans hC
  have hCinv_lt : C⁻¹ < 1 + a := by
    rw [inv_lt_comm₀ hC_pos h1a_pos]
    exact hC
  obtain ⟨w₁, hw₁, w₂, hw₂, hlt⟩ := theorem_th1_sharp ha0 ha1 hCinv_lt
  set z₁ : ℂ := -moebiusDisk a w₁
  set z₂ : ℂ := -moebiusDisk a w₂
  have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := by
    simpa [z₁, mem_ball_zero_iff] using moebiusDisk_mem_ball ha_abs hw₁
  have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := by
    simpa [z₂, mem_ball_zero_iff] using moebiusDisk_mem_ball ha_abs hw₂
  refine ⟨z₁, hz₁, z₂, hz₂, ?_⟩
  have hfz₁ : moebiusDisk a z₁ = -w₁ :=
    moebiusDisk_neg_moebiusDisk ha_abs (mem_ball_zero_iff.mp hw₁).le
  have hfz₂ : moebiusDisk a z₂ = -w₂ :=
    moebiusDisk_neg_moebiusDisk ha_abs (mem_ball_zero_iff.mp hw₂).le
  rw [hfz₁, hfz₂, triangularRatio_ball_neg w₁ w₂,
    triangularRatio_ball_neg (moebiusDisk a w₁) (moebiusDisk a w₂)]
  have hmul := mul_lt_mul_of_pos_left hlt hC_pos
  rwa [← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul] at hmul

/-- Two-sided distortion inequality for unit-disk Möbius automorphisms together with sharpness of
both constants $(1 + a)^{-1}$ and $1 + a$. -/
theorem corollary_cor1 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    (∀ z₁ ∈ ball (0 : ℂ) 1, ∀ z₂ ∈ ball (0 : ℂ) 1,
      (1 + a)⁻¹ * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ ≤
          Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ∧
        Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
          (1 + a) * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) ∧
    (∀ C : ℝ, (1 + a)⁻¹ < C →
      ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1,
        Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) <
          C * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) ∧
    (∀ C : ℝ, C < 1 + a →
      ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1,
        C * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ <
          Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)) :=
  ⟨fun _ hz₁ _ hz₂ ↦ corollary_cor1_bounds ha0 ha1 hz₁ hz₂,
    fun _ hC ↦ corollary_cor1_sharp_lower ha0 ha1 hC,
    fun _ hC ↦ theorem_th1_sharp ha0 ha1 hC⟩

end Cor1

/-! ### Higher-Dimensional Unit Ball Distortion Bounds -/

section Cor2

section GeneralInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma ball_subset_halfSpace_unit {e : E} (he : ‖e‖ = 1) :
    ball (0 : E) 1 ⊆ {x : E | ⟪x, e⟫ < 1} := by
  intro x hx
  rw [mem_ball_zero_iff] at hx
  calc ⟪x, e⟫ ≤ |⟪x, e⟫| := le_abs_self _
    _ ≤ ‖x‖ * ‖e‖ := abs_real_inner_le_norm x e
    _ = ‖x‖ := by rw [he, mul_one]
    _ < 1 := hx

private lemma triangularRatio_halfSpace_le_ball_unit {e : E} (he : ‖e‖ = 1)
    {u v : E} (hu : u ∈ ball (0 : E) 1) :
    Metric.triangularRatio {x : E | ⟪x, e⟫ < 1} u v ≤
      Metric.triangularRatio (ball (0 : E) 1) u v := by
  have hopenH : IsOpen {x : E | ⟪x, e⟫ < 1} :=
    isOpen_lt (continuous_id.inner continuous_const) continuous_const
  have hbdH : (frontier {x : E | ⟪x, e⟫ < 1}).Nonempty := by
    rw [Metric.frontier_halfSpace_inner_lt he 1]
    exact ⟨e, by change ⟪e, e⟫ = 1; rw [real_inner_self_eq_norm_sq, he, one_pow]⟩
  exact Metric.triangularRatio_anti_of_subset isOpen_ball hopenH (ball_subset_halfSpace_unit he)
    hbdH hu

private lemma sInf_ball_pos {u v : E} (huv : u ≠ v) :
    0 < sInf ((fun w ↦ dist u w + dist w v) '' frontier (ball (0 : E) 1)) := by
  have : Nontrivial E := ⟨u, v, huv⟩
  have hfr : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hbd : (frontier (ball (0 : E) 1)).Nonempty := by
    rw [hfr]; exact NormedSpace.sphere_nonempty.mpr zero_le_one
  have hdist : 0 < dist u v := dist_pos.mpr huv
  refine hdist.trans_le (le_csInf (hbd.image _) ?_)
  rintro _ ⟨w, -, rfl⟩
  exact dist_triangle u w v

private lemma exists_complex_slice_data {u v e' : E} (huv : u ≠ v)
    (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) (he' : ‖e'‖ = 1) :
    ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, ∃ x ∈ closedBall (0 : ℂ) 1,
      ‖z₁‖ = ‖u‖ ∧ ‖z₂‖ = ‖v‖ ∧ ‖z₁ - z₂‖ = ‖u - v‖ ∧
      (z₁ * conj x).re = ⟪u, e'⟫ ∧ (z₂ * conj x).re = ⟪v, e'⟫ ∧
      Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ ≤
        Metric.triangularRatio (ball (0 : E) 1) u v := by
  have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hv_lt : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  have hfrE : frontier (ball (0 : E) 1) = sphere (0 : E) 1 := frontier_ball 0 one_ne_zero
  have hinfE_pos : 0 < sInf ((fun w ↦ dist u w + dist w v) '' frontier (ball (0 : E) 1)) :=
    sInf_ball_pos huv
  -- Pick unit vector b₁ along u (if u ≠ 0) or v (if u = 0, so v ≠ 0).
  obtain ⟨b₁, hb₁_norm, hu_span⟩ : ∃ b₁ : E, ‖b₁‖ = 1 ∧ u = ⟪u, b₁⟫ • b₁ := by
    by_cases hu0 : u = 0
    · have hv0 : v ≠ 0 := by intro h; exact huv (hu0.trans h.symm)
      refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
      · simp [hu0]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      refine ⟨‖u‖⁻¹ • u, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le),
          inv_mul_cancel₀ hu_pos.ne']
      · rw [real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul]
        have h1 : (‖u‖⁻¹ * ‖u‖ ^ 2) * ‖u‖⁻¹ = 1 := by field_simp [hu_pos.ne']
        rw [h1, one_smul]
  have hb₁_inner : ⟪b₁, b₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb₁_norm, one_pow]
  set v_perp : E := v - ⟪v, b₁⟫ • b₁
  have hv_perp_orth : ⟪v_perp, b₁⟫ = 0 := by
    simp only [v_perp, inner_sub_left, real_inner_smul_left, hb₁_inner, mul_one, sub_self]
  by_cases hvp : v_perp = 0
  · -- Collinear case: u and v both lie in ℝ • b₁.
    have hv_span : v = ⟪v, b₁⟫ • b₁ := sub_eq_zero.mp hvp
    set s₁ : ℝ := ⟪u, b₁⟫
    set s₂ : ℝ := ⟪v, b₁⟫
    set t : ℝ := ⟪e', b₁⟫
    have hs₁_norm : ‖(s₁ : ℂ)‖ = ‖u‖ := by
      conv_rhs => rw [hu_span]
      rw [norm_smul, hb₁_norm, mul_one, Complex.norm_real]
    have hs₂_norm : ‖(s₂ : ℂ)‖ = ‖v‖ := by
      conv_rhs => rw [hv_span]
      rw [norm_smul, hb₁_norm, mul_one, Complex.norm_real]
    have hdiff_norm : ‖(s₁ : ℂ) - (s₂ : ℂ)‖ = ‖u - v‖ := by
      have hsub : u - v = (s₁ - s₂) • b₁ := by
        conv_lhs => rw [hu_span, hv_span]
        rw [sub_smul]
      rw [hsub, norm_smul, hb₁_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real]
    have ht_le : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc |⟪e', b₁⟫| ≤ ‖e'‖ * ‖b₁‖ := abs_real_inner_le_norm e' b₁
        _ = 1 := by rw [he', hb₁_norm, mul_one]
    have hz₁_mem : (s₁ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hs₁_norm]; exact hu_lt
    have hz₂_mem : (s₂ : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hs₂_norm]; exact hv_lt
    have hx_mem : (t : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr ht_le
    refine ⟨(s₁ : ℂ), hz₁_mem, (s₂ : ℂ), hz₂_mem, (t : ℂ), hx_mem,
      hs₁_norm, hs₂_norm, hdiff_norm, ?_, ?_, ?_⟩
    · conv_rhs => rw [hu_span]
      rw [real_inner_smul_left, real_inner_comm e' b₁]
      simp [t, s₁]
    · conv_rhs => rw [hv_span]
      rw [real_inner_smul_left, real_inner_comm e' b₁]
      simp [t, s₂]
    · have hs₁_abs : |s₁| < 1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hs₁_norm]; exact hu_lt
      have hs₂_abs : |s₂| < 1 := by
        rw [← Real.norm_eq_abs, ← Complex.norm_real, hs₂_norm]; exact hv_lt
      rw [Metric.triangularRatio_ball_complex_ofReal hs₁_abs hs₂_abs]
      have hdist_uv : dist u v = |s₁ - s₂| := by
        rw [dist_eq_norm, ← hdiff_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rcases le_total 0 (s₁ + s₂) with hsum | hsum
      · have hw_fr : b₁ ∈ frontier (ball (0 : E) 1) := by
          rw [hfrE, mem_sphere_zero_iff_norm]; exact hb₁_norm
        have hd : dist u b₁ + dist b₁ v = 2 - |s₁ + s₂| := by
          rw [abs_of_nonneg hsum, dist_eq_norm, dist_eq_norm]
          have h1 : u - b₁ = (s₁ - 1) • b₁ := by
            conv_lhs => rw [hu_span]
            rw [sub_smul, one_smul]
          have h2 : b₁ - v = (1 - s₂) • b₁ := by
            conv_lhs => rw [hv_span]
            rw [sub_smul, one_smul]
          rw [h1, h2, norm_smul, norm_smul, hb₁_norm, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith [(abs_lt.mp hs₁_abs).2]),
            abs_of_nonneg (by linarith [(abs_lt.mp hs₂_abs).2])]
          ring
        rw [← hdist_uv, ← hd]
        exact Metric.triangularRatio_ge_of_mem_frontier hw_fr hinfE_pos
      · have hw_fr : -b₁ ∈ frontier (ball (0 : E) 1) := by
          rw [hfrE, mem_sphere_zero_iff_norm, norm_neg]; exact hb₁_norm
        have hd : dist u (-b₁) + dist (-b₁) v = 2 - |s₁ + s₂| := by
          rw [abs_of_nonpos hsum, dist_eq_norm, dist_eq_norm]
          have h1 : u - -b₁ = (s₁ + 1) • b₁ := by
            conv_lhs => rw [hu_span]
            rw [sub_neg_eq_add, add_smul, one_smul]
          have h2 : -b₁ - v = (-(1 + s₂)) • b₁ := by
            conv_lhs => rw [hv_span]
            rw [neg_smul, add_smul, one_smul]
            abel
          rw [h1, h2, norm_smul, norm_smul, hb₁_norm, mul_one, mul_one,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [(abs_lt.mp hs₁_abs).1]),
            abs_neg, abs_of_nonneg (by linarith [(abs_lt.mp hs₂_abs).1])]
          ring
        rw [← hdist_uv, ← hd]
        exact Metric.triangularRatio_ge_of_mem_frontier hw_fr hinfE_pos
  · -- Two-dimensional plane case: orthonormal basis {b₁, b₂}.
    have hvp_pos : 0 < ‖v_perp‖ := norm_pos_iff.mpr hvp
    set b₂ : E := ‖v_perp‖⁻¹ • v_perp
    have hb₂_norm : ‖b₂‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvp_pos.le), inv_mul_cancel₀ hvp_pos.ne']
    have hb₂_inner : ⟪b₂, b₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hb₂_norm, one_pow]
    have hb_orth : ⟪b₁, b₂⟫ = 0 := by
      rw [real_inner_comm, real_inner_smul_left, hv_perp_orth, mul_zero]
    have hvec_norm : ∀ p q : ℝ, ‖p • b₁ + q • b₂‖ = ‖(⟨p, q⟩ : ℂ)‖ := fun p q ↦ by
      have hsq : ‖p • b₁ + q • b₂‖ ^ 2 = ‖(⟨p, q⟩ : ℂ)‖ ^ 2 := by
        rw [norm_add_sq_real, norm_smul, norm_smul, hb₁_norm, hb₂_norm, mul_one, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
          real_inner_smul_right, hb_orth, Complex.sq_norm, Complex.normSq_apply]
        ring
      nlinarith [norm_nonneg (p • b₁ + q • b₂), norm_nonneg (⟨p, q⟩ : ℂ)]
    have hu_decomp : u = ⟪u, b₁⟫ • b₁ + ⟪u, b₂⟫ • b₂ := by
      have hu2 : ⟪u, b₂⟫ = 0 := by
        conv_lhs => rw [hu_span]
        rw [real_inner_smul_left, hb_orth, mul_zero]
      rw [hu2, zero_smul, add_zero]
      exact hu_span
    have hv_decomp : v = ⟪v, b₁⟫ • b₁ + ⟪v, b₂⟫ • b₂ := by
      have hv2 : ⟪v, b₂⟫ = ‖v_perp‖ := by
        have hv_eq : v = ⟪v, b₁⟫ • b₁ + v_perp := by dsimp only [v_perp]; abel
        conv_lhs => rw [hv_eq]
        rw [inner_add_left, real_inner_smul_left, hb_orth, mul_zero, zero_add]
        dsimp only [b₂]
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hvp_pos.ne']
      rw [hv2]
      dsimp only [b₂, v_perp]
      rw [smul_smul, mul_inv_cancel₀ hvp_pos.ne', one_smul]
      abel
    set z₁ : ℂ := ⟨⟪u, b₁⟫, ⟪u, b₂⟫⟩
    set z₂ : ℂ := ⟨⟪v, b₁⟫, ⟪v, b₂⟫⟩
    set x : ℂ := ⟨⟪e', b₁⟫, ⟪e', b₂⟫⟩
    have hz₁_norm : ‖z₁‖ = ‖u‖ := by rw [← hvec_norm, ← hu_decomp]
    have hz₂_norm : ‖z₂‖ = ‖v‖ := by rw [← hvec_norm, ← hv_decomp]
    have hdiff_norm : ‖z₁ - z₂‖ = ‖u - v‖ := by
      have hsub : u - v = (z₁ - z₂).re • b₁ + (z₁ - z₂).im • b₂ := by
        conv_lhs => rw [hu_decomp, hv_decomp]
        simp only [z₁, z₂, Complex.sub_re, Complex.sub_im, sub_smul]
        abel
      have hz_eta : (⟨(z₁ - z₂).re, (z₁ - z₂).im⟩ : ℂ) = z₁ - z₂ := rfl
      rw [hsub, hvec_norm, hz_eta]
    have hx_le : ‖x‖ ≤ 1 := by
      have hbes : 0 ≤ ‖e' - (⟪e', b₁⟫ • b₁ + ⟪e', b₂⟫ • b₂)‖ ^ 2 := sq_nonneg _
      have hexp : ‖e' - (⟪e', b₁⟫ • b₁ + ⟪e', b₂⟫ • b₂)‖ ^ 2 = 1 - ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, he', one_pow, hvec_norm, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, Complex.sq_norm, Complex.normSq_apply]
        dsimp only [x]
        ring
      rw [hexp] at hbes
      nlinarith [norm_nonneg x]
    have hz₁_mem : z₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₁_norm]; exact hu_lt
    have hz₂_mem : z₂ ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hz₂_norm]; exact hv_lt
    have hx_mem : x ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.mpr hx_le
    refine ⟨z₁, hz₁_mem, z₂, hz₂_mem, x, hx_mem, hz₁_norm, hz₂_norm, hdiff_norm, ?_, ?_, ?_⟩
    · conv_rhs => rw [hu_decomp]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e' b₁, real_inner_comm e' b₂]
      simp [z₁, x]
    · conv_rhs => rw [hv_decomp]
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_comm e' b₁, real_inner_comm e' b₂]
      simp [z₂, x]
    · have hbdC : (frontier (ball (0 : ℂ) 1)).Nonempty :=
        ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
      obtain ⟨wC, hwC⟩ := exists_isFocalEllipseContact isOpen_ball (convex_ball (0 : ℂ) 1) hbdC
        hz₁_mem hz₂_mem
      obtain ⟨hwC_fr, hwC_rad⟩ := (isFocalEllipseContact_iff isOpen_ball (convex_ball (0 : ℂ) 1)
        hbdC hz₁_mem hz₂_mem).mp hwC
      have hwC_norm : ‖wC‖ = 1 := by
        rw [frontier_ball 0 one_ne_zero, mem_sphere_zero_iff_norm] at hwC_fr
        exact hwC_fr
      set wE : E := wC.re • b₁ + wC.im • b₂
      have hwE_fr : wE ∈ frontier (ball (0 : E) 1) := by
        rw [hfrE, mem_sphere_zero_iff_norm]
        have heta : (⟨wC.re, wC.im⟩ : ℂ) = wC := rfl
        rw [show wE = wC.re • b₁ + wC.im • b₂ from rfl, hvec_norm, heta, hwC_norm]
      have hdu : dist u wE = ‖z₁ - wC‖ := by
        rw [dist_eq_norm]
        have hsub : u - wE = (z₁ - wC).re • b₁ + (z₁ - wC).im • b₂ := by
          conv_lhs => rw [hu_decomp]
          simp only [wE, z₁, Complex.sub_re, Complex.sub_im, sub_smul]
          abel
        have heta : (⟨(z₁ - wC).re, (z₁ - wC).im⟩ : ℂ) = z₁ - wC := rfl
        rw [hsub, hvec_norm, heta]
      have hdv : dist wE v = ‖wC - z₂‖ := by
        rw [dist_eq_norm]
        have hsub : wE - v = (wC - z₂).re • b₁ + (wC - z₂).im • b₂ := by
          conv_lhs => rw [hv_decomp]
          simp only [wE, z₂, Complex.sub_re, Complex.sub_im, sub_smul]
          abel
        have heta : (⟨(wC - z₂).re, (wC - z₂).im⟩ : ℂ) = wC - z₂ := rfl
        rw [hsub, hvec_norm, heta]
      have htriC : Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ =
          dist u v / (dist u wE + dist wE v) := by
        rw [hdu, hdv, dist_eq_norm, Metric.triangularRatio_def, dist_eq_norm, hdiff_norm]
        simp only [dist_eq_norm]
        rw [← focalRadius_def, hwC_rad]
      rw [htriC]
      exact Metric.triangularRatio_ge_of_mem_frontier hwE_fr hinfE_pos

/-- Upper distortion bound for the canonical sphere reflection `ballReflectionFn a` in any real
inner product space:
$s_{B(0, 1)}(\sigma_a(u), \sigma_a(v)) \le (1 + \|a\|)\, s_{B(0, 1)}(u, v)$ for all
$a, u, v \in B(0, 1)$. -/
theorem ballReflectionFn_triangularRatio_le {a u v : E}
    (ha : a ∈ ball (0 : E) 1) (hu : u ∈ ball (0 : E) 1) (hv : v ∈ ball (0 : E) 1) :
    Metric.triangularRatio (ball (0 : E) 1) (ballReflectionFn a u) (ballReflectionFn a v) ≤
      (1 + ‖a‖) * Metric.triangularRatio (ball (0 : E) 1) u v := by
  by_cases huv : u = v
  · subst huv; simp
  by_cases ha0 : a = 0
  · subst ha0; simp
  have : Nontrivial E := ⟨u, v, huv⟩
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hu' : ballReflectionFn a u ∈ ball (0 : E) 1 :=
    (ballReflectionFn_mem_ball_iff ha1 (ball_subset_closedBall hu)).mpr hu
  have hv' : ballReflectionFn a v ∈ ball (0 : E) 1 :=
    (ballReflectionFn_mem_ball_iff ha1 (ball_subset_closedBall hv)).mpr hv
  rw [Metric.triangularRatio_ball_zero_one_eq_iSup_halfSpace hu' hv']
  have : Nonempty (sphere (0 : E) 1) :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).to_subtype
  refine ciSup_le fun e ↦ ?_
  have he : ‖(e : E)‖ = 1 := mem_sphere_zero_iff_norm.mp e.2
  set e' : E := ballReflectionFn a e.1
  have he' : ‖e'‖ = 1 :=
    (norm_ballReflectionFn_eq_one_iff ha1 (mem_closedBall_zero_iff.mpr he.le)).mpr he
  rcases le_or_gt ⟪a, (e : E)⟫ (‖a‖ ^ 2) with hα | hα
  · calc Metric.triangularRatio {x : E | ⟪x, (e : E)⟫ < 1}
            (ballReflectionFn a u) (ballReflectionFn a v)
        ≤ Metric.triangularRatio {x : E | ⟪x, e'⟫ < 1} u v :=
          triangularRatio_halfSpace_ballReflectionFn_le_of_nonneg ha0 ha1 he hα hu hv
      _ ≤ Metric.triangularRatio (ball (0 : E) 1) u v :=
          triangularRatio_halfSpace_le_ball_unit he' hu
      _ ≤ (1 + ‖a‖) * Metric.triangularRatio (ball (0 : E) 1) u v :=
          le_mul_of_one_le_left (Metric.triangularRatio_nonneg _ _ _) (by linarith [norm_nonneg a])
  · set R : ℝ := (1 - ‖a‖ ^ 2) / (2 * (⟪a, (e : E)⟫ - ‖a‖ ^ 2))
    have hR_gt : 1 < R := one_lt_ballReflectionRadius ha1 he hα
    have hR_pos : 0 < R := zero_lt_one.trans hR_gt
    have h2R1_pos : 0 < 2 * R - 1 := by linarith
    have hfac_le : 2 * R / (2 * R - 1) ≤ 1 + ‖a‖ :=
      two_mul_div_two_mul_sub_one_ballReflectionRadius_le ha1 he hα
    rw [triangularRatio_halfSpace_ballReflectionFn_eq_of_neg ha0 ha1 he hα hu hv]
    obtain ⟨z₁, hz₁, z₂, hz₂, x, hx, hz₁_n, hz₂_n, hdiff_n, hre₁, hre₂, htri_le⟩ :=
      exists_complex_slice_data huv hu hv he'
    have hrad_eq :
        R ^ 2 * ‖u - v‖ ^ 2 +
            ((1 - ‖u‖ ^ 2) + 2 * (R - 1) * (1 - ⟪u, e'⟫)) *
              ((1 - ‖v‖ ^ 2) + 2 * (R - 1) * (1 - ⟪v, e'⟫)) =
          ‖(2 * R - 1 : ℂ) - (R - 1 : ℂ) * (conj x * z₁ + x * conj z₂) - z₁ * conj z₂‖ ^ 2 +
            (R - 1) ^ 2 * (1 - ‖x‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
      rw [← hz₁_n, ← hz₂_n, ← hdiff_n, ← hre₁, ← hre₂]
      exact ballReflection_denom_sq_identity z₁ z₂ x R
    have hx_le1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    have h1mx : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have hextra_nn : 0 ≤ (R - 1) ^ 2 * (1 - ‖x‖ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by positivity
    have halg := main_algebraic_bound hz₁ hz₂ hx hR_gt.le
    have hbdC : (frontier (ball (0 : ℂ) 1)).Nonempty :=
      ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
    have hm_pos : 0 < focalRadius (ball (0 : ℂ) 1) z₁ z₂ :=
      lt_of_le_of_lt (norm_nonneg _)
        (norm_sub_lt_focalRadius isOpen_ball (convex_ball (0 : ℂ) 1) hbdC hz₁ hz₂)
    have hsqrt_ge : ((2 * R - 1) / 2) * focalRadius (ball (0 : ℂ) 1) z₁ z₂ ≤
        Real.sqrt (R ^ 2 * ‖u - v‖ ^ 2 +
          ((1 - ‖u‖ ^ 2) + 2 * (R - 1) * (1 - ⟪u, e'⟫)) *
            ((1 - ‖v‖ ^ 2) + 2 * (R - 1) * (1 - ⟪v, e'⟫))) := by
      rw [hrad_eq]
      calc ((2 * R - 1) / 2) * focalRadius (ball (0 : ℂ) 1) z₁ z₂
          ≤ ‖(2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj x * z₁ + x * conj z₂) - z₁ * conj z₂‖ :=
            halg
        _ = Real.sqrt (‖(2 * (R : ℂ) - 1) - ((R : ℂ) - 1) * (conj x * z₁ + x * conj z₂) -
              z₁ * conj z₂‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (‖(2 * R - 1 : ℂ) - (R - 1 : ℂ) * (conj x * z₁ + x * conj z₂) -
              z₁ * conj z₂‖ ^ 2 + (R - 1) ^ 2 * (1 - ‖x‖ ^ 2) * ‖z₁ - z₂‖ ^ 2) :=
            Real.sqrt_le_sqrt (by linarith)
    have htriC : Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ =
        ‖z₁ - z₂‖ / focalRadius (ball (0 : ℂ) 1) z₁ z₂ := by
      rw [Metric.triangularRatio_def, dist_eq_norm, focalRadius_def]
      simp only [dist_eq_norm]
    calc R * ‖u - v‖ /
          Real.sqrt (R ^ 2 * ‖u - v‖ ^ 2 +
            ((1 - ‖u‖ ^ 2) + 2 * (R - 1) * (1 - ⟪u, e'⟫)) *
              ((1 - ‖v‖ ^ 2) + 2 * (R - 1) * (1 - ⟪v, e'⟫)))
        ≤ R * ‖u - v‖ / (((2 * R - 1) / 2) * focalRadius (ball (0 : ℂ) 1) z₁ z₂) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_ge
      _ = (2 * R / (2 * R - 1)) * (‖z₁ - z₂‖ / focalRadius (ball (0 : ℂ) 1) z₁ z₂) := by
          rw [hdiff_n]; field_simp [h2R1_pos.ne', hm_pos.ne']
      _ = (2 * R / (2 * R - 1)) * Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ := by rw [htriC]
      _ ≤ (1 + ‖a‖) * Metric.triangularRatio (ball (0 : E) 1) u v :=
          mul_le_mul hfac_le htri_le (Metric.triangularRatio_nonneg _ _ _)
            (by linarith [norm_nonneg a])

private lemma ballMoebius_triangularRatio_upper {F : Equiv.Perm (closedBall (0 : E) 1)}
    (hF : TauCeti.IsBallMoebius F) {z₁ z₂ : closedBall (0 : E) 1}
    (hz₁ : z₁.1 ∈ ball (0 : E) 1) (hz₂ : z₂.1 ∈ ball (0 : E) 1) :
    Metric.triangularRatio (ball (0 : E) 1) (F z₁).1 (F z₂).1 ≤
      (1 + ‖(F ⟨0, mem_closedBall_self zero_le_one⟩).1‖) *
        Metric.triangularRatio (ball (0 : E) 1) z₁.1 z₂.1 := by
  obtain ⟨ha, U, hU⟩ := exists_linearIsometryEquiv_comp_ballReflection hF
  set a : E := (F ⟨0, mem_closedBall_self zero_le_one⟩).1
  have hz₁_lt : ‖z₁.1‖ < 1 := mem_ball_zero_iff.mp hz₁
  have hz₂_lt : ‖z₂.1‖ < 1 := mem_ball_zero_iff.mp hz₂
  rw [hU z₁ hz₁_lt, hU z₂ hz₂_lt]
  have hU_img : U.toIsometryEquiv '' ball (0 : E) 1 = ball (0 : E) 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa [mem_ball_zero_iff] using hy
    · intro hx
      refine ⟨U.symm x, ?_, U.apply_symm_apply x⟩
      simpa [mem_ball_zero_iff] using hx
  have hU_tri : Metric.triangularRatio (ball (0 : E) 1) (U z₁.1) (U z₂.1) =
      Metric.triangularRatio (ball (0 : E) 1) z₁.1 z₂.1 := by
    have h :=
      Metric.triangularRatio_isometryEquiv_image U.toIsometryEquiv (ball (0 : E) 1) z₁.1 z₂.1
    rwa [hU_img] at h
  have hUz₁ : U z₁.1 ∈ ball (0 : E) 1 := by simpa [mem_ball_zero_iff] using hz₁_lt
  have hUz₂ : U z₂.1 ∈ ball (0 : E) 1 := by simpa [mem_ball_zero_iff] using hz₂_lt
  calc Metric.triangularRatio (ball (0 : E) 1) (ballReflectionFn a (U z₁.1))
          (ballReflectionFn a (U z₂.1))
      ≤ (1 + ‖a‖) * Metric.triangularRatio (ball (0 : E) 1) (U z₁.1) (U z₂.1) :=
        ballReflectionFn_triangularRatio_le (mem_ball_zero_iff.mpr ha) hUz₁ hUz₂
    _ = (1 + ‖a‖) * Metric.triangularRatio (ball (0 : E) 1) z₁.1 z₂.1 := by rw [hU_tri]

/-- Two-sided distortion bounds for any ball Möbius transformation `F` on a real inner product
space `E` with $a = F(0)$:
$(1 + \|a\|)^{-1} s_{B(0, 1)}(z_1, z_2) \le s_{B(0, 1)}(F(z_1), F(z_2)) \le
(1 + \|a\|) s_{B(0, 1)}(z_1, z_2)$. -/
theorem ballMoebius_triangularRatio_bounds {F : Equiv.Perm (closedBall (0 : E) 1)}
    (hF : TauCeti.IsBallMoebius F) {z₁ z₂ : closedBall (0 : E) 1}
    (hz₁ : z₁.1 ∈ ball (0 : E) 1) (hz₂ : z₂.1 ∈ ball (0 : E) 1) :
    let a : E := (F ⟨0, mem_closedBall_self zero_le_one⟩).1
    (1 + ‖a‖)⁻¹ * Metric.triangularRatio (ball (0 : E) 1) z₁.1 z₂.1 ≤
        Metric.triangularRatio (ball (0 : E) 1) (F z₁).1 (F z₂).1 ∧
      Metric.triangularRatio (ball (0 : E) 1) (F z₁).1 (F z₂).1 ≤
        (1 + ‖a‖) * Metric.triangularRatio (ball (0 : E) 1) z₁.1 z₂.1 := by
  intro a
  refine ⟨?_, ballMoebius_triangularRatio_upper hF hz₁ hz₂⟩
  have hF_def := hF
  rw [TauCeti.isBallMoebius_def] at hF_def
  have hFz₁ : (F z₁).1 ∈ ball (0 : E) 1 :=
    mem_ball_zero_iff.mpr ((hF_def.2.2.1 z₁).mp (mem_ball_zero_iff.mp hz₁))
  have hFz₂ : (F z₂).1 ∈ ball (0 : E) 1 :=
    mem_ball_zero_iff.mpr ((hF_def.2.2.1 z₂).mp (mem_ball_zero_iff.mp hz₂))
  have hinv_up := ballMoebius_triangularRatio_upper hF.inv hFz₁ hFz₂
  have hsymm₁ : F⁻¹ (F z₁) = z₁ := F.symm_apply_apply z₁
  have hsymm₂ : F⁻¹ (F z₂) = z₂ := F.symm_apply_apply z₂
  rw [hsymm₁, hsymm₂, norm_symm_zero_eq hF] at hinv_up
  have h1a_pos : 0 < 1 + ‖a‖ := by linarith [norm_nonneg a]
  calc (1 + ‖a‖)⁻¹ * Metric.triangularRatio (ball (0 : E) 1) z₁.1 z₂.1
      ≤ (1 + ‖a‖)⁻¹ * ((1 + ‖a‖) *
          Metric.triangularRatio (ball (0 : E) 1) (F z₁).1 (F z₂).1) :=
        mul_le_mul_of_nonneg_left hinv_up (inv_nonneg.mpr h1a_pos.le)
    _ = Metric.triangularRatio (ball (0 : E) 1) (F z₁).1 (F z₂).1 := by
        rw [← mul_assoc, inv_mul_cancel₀ h1a_pos.ne', one_mul]

end GeneralInnerProduct

/-- Distortion bounds for Möbius automorphisms of the $n$-dimensional Euclidean unit ball
$\mathbb{B}^n \subset \mathbb{R}^n$: if $F$ is a ball Möbius transformation with $a = F(0)$, then
$(1 + \|a\|)^{-1} s_{\mathbb{B}^n}(z_1, z_2) \le s_{\mathbb{B}^n}(F(z_1), F(z_2)) \le
(1 + \|a\|) s_{\mathbb{B}^n}(z_1, z_2)$ for all $z_1, z_2 \in \mathbb{B}^n$. -/
theorem corollary_cor2 (n : ℕ)
    {F : Equiv.Perm (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)}
    (hF : TauCeti.IsBallMoebius F)
    {z₁ z₂ : closedBall (0 : EuclideanSpace ℝ (Fin n)) 1}
    (hz₁ : z₁.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1)
    (hz₂ : z₂.1 ∈ ball (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let a : EuclideanSpace ℝ (Fin n) := (F ⟨0, mem_closedBall_self zero_le_one⟩).1
    (1 + ‖a‖)⁻¹ * Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin n)) 1) z₁.1 z₂.1 ≤
        Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin n)) 1) (F z₁).1 (F z₂).1 ∧
      Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin n)) 1) (F z₁).1 (F z₂).1 ≤
        (1 + ‖a‖) * Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin n)) 1) z₁.1 z₂.1 :=
  ballMoebius_triangularRatio_bounds hF hz₁ hz₂

/-- Counterexample in $\mathbb{R}^3$ to the intermediate plane-invariance claim in the proof of
Corollary 2: taking $a = (0, 0, \tfrac{1}{2})$, $u = (\tfrac{1}{2}, 0, 0)$, and
$v = (0, \tfrac{1}{2}, 0)$ in $\mathbb{B}^3$, the two-dimensional subspace
$L = \mathrm{span}_{\mathbb{R}}\{u, v\}$ contains $u$, $v$, and $0$, yet the sphere reflection
$\sigma_a$ orthogonal to $\partial\mathbb{B}^3$ maps $0 \in L$ to $\sigma_a(0) = a \notin L$. -/
theorem cor2_proof_plane_not_invariant_counterexample :
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)]
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0]
    let L : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ ({u, v} : Set _)
    a ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      (0 : EuclideanSpace ℝ (Fin 3)) ∈ L ∧
      u ∈ L ∧ v ∈ L ∧
      ballReflectionFn a 0 ∉ L := by
  intro a u v L
  have hnorm_a : ‖a‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [a, Fin.sum_univ_three]
  have hnorm_u : ‖u‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [u, Fin.sum_univ_three]
  have hnorm_v : ‖v‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp [v, Fin.sum_univ_three]
  have hL_coord2 : ∀ w ∈ L, w.ofLp 2 = 0 := by
    intro w hw
    refine Submodule.span_induction (p := fun w _ ↦ w.ofLp 2 = 0) ?_ ?_ ?_ ?_ hw
    · intro x hx
      rcases hx with rfl | rfl <;> simp [u, v]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro r x _ hx
      simp [hx]
  refine ⟨by rw [mem_ball_zero_iff, hnorm_a]; norm_num,
    by rw [mem_ball_zero_iff, hnorm_u]; norm_num,
    by rw [mem_ball_zero_iff, hnorm_v]; norm_num,
    L.zero_mem,
    Submodule.subset_span (by simp),
    Submodule.subset_span (by simp), ?_⟩
  rw [ballReflectionFn_zero]
  intro haL
  have h2 := hL_coord2 a haL
  simp [a] at h2

end Cor2

/-! ### Refined Contact-Point Distortion Bound -/

section Cor3

/-- Contact-point distortion bound: under $0 \le a < 1$ and $z_1, z_2 \in \mathbb{U}$, if
$e^{i\phi}$ is a contact point of $\partial\mathbb{U}$ and the maximal inscribed focal ellipse
with foci $f(z_1), f(z_2)$, then
$s_{\mathbb{U}}(f(z_1), f(z_2)) \le \left(1 + a \frac{\cos\phi - a}{1 - a\cos\phi}\right)
s_{\mathbb{U}}(z_1, z_2)$ when $\cos\phi \ge a$, and
$s_{\mathbb{U}}(f(z_1), f(z_2)) \le s_{\mathbb{U}}(z_1, z_2)$ when $\cos\phi < a$. -/
theorem corollary_cor3 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) 1) (hz₂ : z₂ ∈ ball (0 : ℂ) 1) {φ : ℝ}
    (hφ : IsFocalEllipseContact (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)
      (Complex.exp (Complex.I * φ))) :
    (a ≤ Real.cos φ →
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
        (1 + a * (Real.cos φ - a) / (1 - a * Real.cos φ)) *
          Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) ∧
    (Real.cos φ < a →
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) ≤
        Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂) :=
  contact_angle_distortion_bound ha0 ha1 hz₁ hz₂ hφ

end Cor3

/-! ### Concrete Non-Degenerate Joint-Satisfiability Witnesses -/

section Witnesses

/-- Concrete non-degenerate joint-satisfiability witness for the planar distortion theorems
($a = \tfrac{1}{2}$, $z_1 = 0$, $z_2 = \tfrac{1}{2}$, $\phi = 0$): all hypotheses hold jointly,
$s_{\mathbb{U}}(0, \tfrac{1}{2}) = \tfrac{1}{3}$, and
$s_{\mathbb{U}}(f(0), f(\tfrac{1}{2})) = \tfrac{3}{7}$. -/
theorem witness_th1_cor1_cor3 :
    let a : ℝ := 1 / 2
    let z₁ : ℂ := 0
    let z₂ : ℂ := (1 / 2 : ℂ)
    let φ : ℝ := 0
    0 ≤ a ∧ a < 1 ∧ z₁ ∈ ball (0 : ℂ) 1 ∧ z₂ ∈ ball (0 : ℂ) 1 ∧
      IsFocalEllipseContact (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)
        (Complex.exp (Complex.I * φ)) ∧
      Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ = 1 / 3 ∧
      Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) = 3 / 7 := by
  intro a z₁ z₂ φ
  have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    norm_num [z₂]
  have hf₁ : moebiusDisk a z₁ = ((1 / 2 : ℝ) : ℂ) := by
    rw [moebiusDisk_zero]
  have hf₂ : moebiusDisk a z₂ = ((4 / 5 : ℝ) : ℂ) := by
    rw [moebiusDisk_def]
    simp only [a, z₂]
    norm_num
  have hs_z : Metric.triangularRatio (ball (0 : ℂ) 1) z₁ z₂ = 1 / 3 := by
    rw [Metric.triangularRatio_comm]
    exact Metric.triangularRatio_ball_complex_half_zero
  have hs_w : Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) =
      3 / 7 := by
    rw [hf₁, hf₂,
      Metric.triangularRatio_ball_complex_ofReal (x := (1 / 2 : ℝ)) (y := (4 / 5 : ℝ))
        (by norm_num) (by norm_num)]
    norm_num
  have hbd : (frontier (ball (0 : ℂ) 1)).Nonempty :=
    ⟨1, by rw [frontier_ball 0 one_ne_zero]; simp⟩
  have hcontact : IsFocalEllipseContact (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂)
      (Complex.exp (Complex.I * φ)) := by
    have hw₁ : moebiusDisk a z₁ ∈ ball (0 : ℂ) 1 := by
      rw [hf₁, mem_ball_zero_iff]; norm_num
    have hw₂ : moebiusDisk a z₂ ∈ ball (0 : ℂ) 1 := by
      rw [hf₂, mem_ball_zero_iff]; norm_num
    rw [isFocalEllipseContact_iff isOpen_ball (convex_ball (0 : ℂ) 1) hbd hw₁ hw₂]
    have hexp : Complex.exp (Complex.I * (φ : ℂ)) = 1 := by simp [φ]
    rw [hexp]
    refine ⟨by rw [frontier_ball 0 one_ne_zero]; simp, ?_⟩
    have htri_def : Metric.triangularRatio (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) =
        ‖moebiusDisk a z₁ - moebiusDisk a z₂‖ /
          focalRadius (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) := by
      rw [Metric.triangularRatio_def, dist_eq_norm, focalRadius_def]
      simp only [dist_eq_norm]
    have hdist_w : ‖moebiusDisk a z₁ - moebiusDisk a z₂‖ = 3 / 10 := by
      rw [hf₁, hf₂, ← Complex.ofReal_sub, Complex.norm_real]
      norm_num
    have hm_pos : 0 < focalRadius (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) :=
      lt_of_le_of_lt (norm_nonneg _)
        (norm_sub_lt_focalRadius isOpen_ball (convex_ball (0 : ℂ) 1) hbd hw₁ hw₂)
    have hrad : focalRadius (ball (0 : ℂ) 1) (moebiusDisk a z₁) (moebiusDisk a z₂) = 7 / 10 := by
      rw [hs_w, hdist_w] at htri_def
      field_simp [hm_pos.ne'] at htri_def
      linarith
    rw [hrad, hf₁, hf₂]
    have h1 : ‖((1 / 2 : ℝ) : ℂ) - 1‖ = 1 / 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; norm_num
    have h2 : ‖(1 : ℂ) - ((4 / 5 : ℝ) : ℂ)‖ = 1 / 5 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]; norm_num
    rw [h1, h2]
    norm_num
  exact ⟨by norm_num [a], by norm_num [a], hz₁, hz₂, hcontact, hs_z, hs_w⟩

/-- Concrete non-coplanar three-dimensional witness for `corollary_cor2` on
`EuclideanSpace ℝ (Fin 3)` with $a = (0, 0, \tfrac{1}{2})$, $F = \sigma_a$,
$u = (\tfrac{1}{2}, 0, 0)$, and $v = (0, \tfrac{1}{2}, 0)$. -/
theorem witness_cor2_three_dim :
    let a : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, (1 / 2 : ℝ)]
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0, 0]
    let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, (1 / 2 : ℝ), 0]
    ∃ (ha : ‖a‖ < 1) (hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
      (hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
      TauCeti.IsBallMoebius (ballReflection a ha) ∧
      (ballReflection a ha ⟨0, mem_closedBall_self zero_le_one⟩).1 = a ∧
      (1 + ‖a‖)⁻¹ * Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) u v ≤
        Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (ballReflection a ha ⟨u, ball_subset_closedBall hu⟩).1
          (ballReflection a ha ⟨v, ball_subset_closedBall hv⟩).1 ∧
      Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)
          (ballReflection a ha ⟨u, ball_subset_closedBall hu⟩).1
          (ballReflection a ha ⟨v, ball_subset_closedBall hv⟩).1 ≤
        (1 + ‖a‖) * Metric.triangularRatio (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) u v := by
  intro a u v
  have hce := cor2_proof_plane_not_invariant_counterexample
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp hce.1
  have hu : u ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := hce.2.1
  have hv : v ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := hce.2.2.1
  have hF : TauCeti.IsBallMoebius (ballReflection a ha) := isBallMoebius_ballReflection a ha
  have hF0 : (ballReflection a ha ⟨0, mem_closedBall_self zero_le_one⟩).1 = a := by
    rw [ballReflection_coe, ballReflectionFn_zero]
  have hbounds := corollary_cor2 3 hF (z₁ := ⟨u, ball_subset_closedBall hu⟩)
    (z₂ := ⟨v, ball_subset_closedBall hv⟩) hu hv
  rw [hF0] at hbounds
  exact ⟨ha, hu, hv, hF, hF0, hbounds.1, hbounds.2⟩

end Witnesses

end Papers.arxiv_2605_25779
