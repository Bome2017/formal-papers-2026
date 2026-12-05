module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simran Sain, Siddharth Dwivedi,
   "Large-party limit of topological entanglement entropy in Chern-Simons theory",
   arXiv:2601.00406 (v1), https://arxiv.org/abs/2601.00406, DOI:
   https://doi.org/10.1007/JHEP05(2026)295. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_00406.QuadStationaryPhase

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# General `C³` Nondegenerate Stationary Phase Asymptotics (Appendix B)

This module formalizes the leading-order `K^{-1/2}` stationary-phase theorem for general
`C³` nondegenerate phase functions `φ : ℝ → ℝ` and `C¹` amplitudes `f : ℝ → ℂ` on `[a, b]` from
Appendix B of Sain–Dwivedi (arXiv:2601.00406) under standard Lean axioms:

* `tendsto_integral_stationaryPhase_left`: Case 1 (`x₀ = a < b`)
* `tendsto_integral_stationaryPhase_right`: Case 3 (`x₀ = b > a`)
* `tendsto_integral_stationaryPhase_interior`: Case 2 (`a < x₀ < b`)
-/

public section

noncomputable section

open Complex Filter intervalIntegral MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2601_00406

/-! ### General `C³` Nondegenerate Stationary Phase -/

private lemma stationaryPhase_ftc_w {a b x₀ b₀ : ℝ} (hax₀ : a ≤ x₀) (hb₀ : b₀ ≤ b)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc a b))
    (hφ'c : ContinuousOn (derivWithin φ (Icc a b)) (Icc a b)) {s : ℝ} (hs : s ∈ Icc x₀ b₀) :
    (∫ u in x₀..s, I * ((derivWithin φ (Icc a b) u : ℝ) : ℂ)) = I * ((φ s - φ x₀ : ℝ) : ℂ) := by
  rcases eq_or_lt_of_le hs.1 with rfl | hxs; · simp
  have hsub : Icc x₀ s ⊆ Icc a b := Icc_subset_Icc hax₀ (hs.2.trans hb₀)
  have hreal : ∫ u in x₀..s, derivWithin φ (Icc a b) u = φ s - φ x₀ :=
    integral_eq_sub_of_hasDerivAt_of_le hxs.le
      (fun t ht ↦ (hφ.continuousOn t (hsub ht)).mono hsub)
      (fun t ht ↦ (hφ.differentiableOn one_ne_zero t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt
        |>.hasDerivAt (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2, hs.2])))
      (intervalIntegrable_Icc hxs.le (hφ'c.mono hsub))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, hreal,
    Complex.ofReal_sub]

private lemma stationaryPhase_rew {a b d b₀ K : ℝ} (had : a ≤ d) (hb₀ : b₀ ≤ b) (hd : d ≤ b₀)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc a b))
    (hφ'c : ContinuousOn (derivWithin φ (Icc a b)) (Icc a b)) (f : ℝ → ℂ) :
    (∫ s in d..b₀, cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ *
        ∫ u in d..s, I * ((derivWithin φ (Icc a b) u : ℝ) : ℂ)) • f s) =
      cexp (-I * (K : ℂ) * (φ d : ℂ)) * ∫ s in d..b₀, f s * cexp (I * (K : ℂ) * (φ s : ℂ)) := by
  rw [← intervalIntegral.integral_const_mul]; refine integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hd] at hs
  rw [stationaryPhase_ftc_w had hb₀ hφ hφ'c hs, smul_eq_mul, Complex.ofReal_inv, inv_inv,
    Complex.ofReal_sub, mul_left_comm (cexp (-I * (K : ℂ) * _)) (f s), ← Complex.exp_add,
    mul_comm _ (f s)]
  congr 2; ring

private lemma stationaryPhase_left_far {a b r₀ M₀ M₁ M₂φ c₀ K : ℝ} (hab : a < b) (_ : 0 < r₀)
    (hlt : a + r₀ < b) (hc₀ : 0 < c₀) (hK : 0 < K) {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc a b))
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Icc a b)) (hM₀ : ∀ x ∈ Icc a b, ‖f x‖ ≤ M₀)
    (hM₁ : ∀ x ∈ Icc a b, ‖derivWithin f (Icc a b) x‖ ≤ M₁)
    (hM₂φ : ∀ x ∈ Icc a b, ‖derivWithin (derivWithin φ (Icc a b)) (Icc a b) x‖ ≤ M₂φ)
    (hc₀_lb : ∀ x ∈ Icc (a + r₀) b, c₀ ≤ |derivWithin φ (Icc a b) x|) :
    ‖∫ x in (a + r₀)..b, f x * cexp (I * (K : ℂ) * (φ x : ℂ))‖ ≤
      (2 * M₀ / c₀ + (b - (a + r₀)) * M₁ / c₀ + (b - (a + r₀)) * M₂φ * M₀ / c₀ ^ 2) / K := by
  let φ' := derivWithin φ (Icc a b); let φ'' := derivWithin φ' (Icc a b)
  have hφ'_c2 := contDiffOn_derivWithin_Icc hab hφ
  have hsub : Icc (a + r₀) b ⊆ Icc a b := Icc_subset_Icc_left (by linarith)
  let w : ℝ → ℂ := fun x ↦ I * (φ' x : ℂ)
  have hw_c1 : ContDiffOn ℝ 1 w (Icc a b) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ'_c2.of_le (by norm_num)))
  have hbd := norm_integral_nonstationary_phase_le hlt le_rfl hlt.le le_rfl (inv_pos.mpr hK) hc₀
    (hw_c1.mono hsub) (hf.mono hsub) (fun s _ ↦ by simp [w])
    (fun s hs ↦ by
      simpa [w, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] using hc₀_lb s hs)
    (fun s hs ↦ hM₀ s (hsub hs))
    (fun s hs ↦ by
      rw [derivWithin_mono_Icc hlt hsub (hf.differentiableOn one_ne_zero) hs]
      exact hM₁ s (hsub hs))
    (fun s hs ↦ by
      have hdw : HasDerivWithinAt w (I * (φ'' s : ℂ)) (Icc (a + r₀) b) s :=
        ((((hφ'_c2.differentiableOn (by norm_num)) s (hsub hs)).hasDerivWithinAt.mono hsub)
          |>.ofReal_comp).const_mul I
      rw [hdw.derivWithin (uniqueDiffOn_Icc hlt s hs), norm_mul, Complex.norm_I, one_mul,
        Complex.norm_real]; exact hM₂φ s (hsub hs))
  dsimp only at hbd
  rw [stationaryPhase_rew (by linarith) le_rfl hlt.le (hφ.of_le (by norm_num))
    hφ'_c2.continuousOn f, norm_mul, norm_cexp_neg_I_mul_mul, one_mul] at hbd
  exact hbd.trans_eq (by ring)

private lemma stationaryPhase_left_mid {a b δ r₀ ω M₀ M₁ K : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hδr : δ < r₀) (hlt : a + r₀ < b) (hω : 0 < ω) (hK : 0 < K)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc a b)) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Icc a b))
    (hM₀ : ∀ x ∈ Icc a b, ‖f x‖ ≤ M₀) (hM₁ : ∀ x ∈ Icc a b, ‖derivWithin f (Icc a b) x‖ ≤ M₁)
    (hφ''_lb : ∀ x ∈ Icc a (a + r₀), ω / 2 ≤ derivWithin (derivWithin φ (Icc a b)) (Icc a b) x)
    (hφ'_lb : ∀ x ∈ Icc a (a + r₀), (ω / 2) * (x - a) ≤ derivWithin φ (Icc a b) x) :
    ‖∫ x in (a + δ)..(a + r₀), f x * cexp (I * (K : ℂ) * (φ x : ℂ))‖ ≤
      (4 * M₀ / ω + 2 * r₀ * M₁ / ω + 2 * M₀ / ω) / (K * δ) := by
  let φ' := derivWithin φ (Icc a b); let φ'' := derivWithin φ' (Icc a b)
  have hφ'_c2 := contDiffOn_derivWithin_Icc hab hφ
  have hφ'_diff := hφ'_c2.differentiableOn (by norm_num)
  have had_r₀ : a + δ < a + r₀ := by linarith
  have hsub : Icc (a + δ) (a + r₀) ⊆ Icc a b := Icc_subset_Icc (by linarith) hlt.le
  have hφ'_mid (s : ℝ) (hs : s ∈ Icc (a + δ) (a + r₀)) : (ω / 2) * δ ≤ φ' s :=
    (mul_le_mul_of_nonneg_left (by linarith [hs.1]) (by positivity)).trans
      (hφ'_lb s ⟨by linarith [hs.1], hs.2⟩)
  have hφ'_pos (s : ℝ) (hs : s ∈ Icc (a + δ) (a + r₀)) : 0 < φ' s :=
    lt_of_lt_of_le (by positivity) (hφ'_mid s hs)
  let w : ℝ → ℂ := fun x ↦ I * (φ' x : ℂ)
  have hw_c1 : ContDiffOn ℝ 1 w (Icc a b) :=
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (hφ'_c2.of_le (by norm_num)))
  have hibp := integral_nonstationary_phase_eq had_r₀ (left_mem_Icc.mpr had_r₀.le)
    (right_mem_Icc.mpr had_r₀.le) (inv_ne_zero hK.ne') (hw_c1.mono hsub) (hf.mono hsub)
    fun s hs ↦ mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hφ'_pos s hs).ne')
  dsimp only at hibp
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ a (left_mem_Icc.mpr hab.le))
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ a (left_mem_Icc.mpr hab.le))
  have hnorm_w (s : ℝ) (hs : s ∈ Icc (a + δ) (a + r₀)) : ‖w s‖ = φ' s := by
    rw [show w s = I * (φ' s : ℂ) from rfl, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (hφ'_pos s hs).le]
  have hnorm_exp (s : ℝ) (hs : s ∈ Icc (a + δ) (a + r₀)) :
      ‖cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ * ∫ u in (a + δ)..s, w u)‖ = 1 := by
    rw [stationaryPhase_ftc_w (by linarith) hlt.le (hφ.of_le (by norm_num))
        hφ'_c2.continuousOn hs,
      Complex.ofReal_inv, inv_inv, show (K : ℂ) * (I * ((φ s - φ (a + δ) : ℝ) : ℂ)) =
        I * (K : ℂ) * ((φ s - φ (a + δ) : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul_mul]
  have hbdy (s : ℝ) (hs : s ∈ Icc (a + δ) (a + r₀)) :
      ‖(cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ * ∫ u in (a + δ)..s, w u) / w s) • f s‖ ≤ 2 * M₀ / (ω * δ) := by
    rw [smul_eq_mul, norm_mul, norm_div, hnorm_exp s hs, hnorm_w s hs, one_div]
    exact (mul_le_mul (inv_anti₀ (by positivity) (hφ'_mid s hs)) (hM₀ s (hsub hs))
      (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hint_maj : IntervalIntegrable (fun s : ℝ ↦ 2 * M₁ / (ω * δ) + M₀ * (φ'' s / φ' s ^ 2))
      volume (a + δ) (a + r₀) :=
    intervalIntegrable_Icc had_r₀.le ((continuousOn_const (c := 2 * M₁ / (ω * δ))).add
      ((continuousOn_const (c := M₀)).mul
        (((hφ'_c2.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)).mono hsub).div
          ((hφ'_c2.continuousOn.mono hsub).pow 2) fun s hs ↦ pow_ne_zero 2 (hφ'_pos s hs).ne')))
  have hint_bd : ‖∫ s in (a + δ)..(a + r₀),
      cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ * ∫ u in (a + δ)..s, w u) •
        ((w s)⁻¹ • derivWithin f (Icc (a + δ) (a + r₀)) s -
          (derivWithin w (Icc (a + δ) (a + r₀)) s / w s ^ 2) • f s)‖ ≤
      2 * r₀ * M₁ / (ω * δ) + 2 * M₀ / (ω * δ) := by
    have hpt_bd : ∀ s ∈ Ioc (a + δ) (a + r₀),
        ‖cexp (((K⁻¹ : ℝ) : ℂ)⁻¹ * ∫ u in (a + δ)..s, w u) •
          ((w s)⁻¹ • derivWithin f (Icc (a + δ) (a + r₀)) s -
            (derivWithin w (Icc (a + δ) (a + r₀)) s / w s ^ 2) • f s)‖ ≤
          2 * M₁ / (ω * δ) + M₀ * (φ'' s / φ' s ^ 2) := fun s hs ↦ by
      have hm : s ∈ Icc (a + δ) (a + r₀) := ⟨hs.1.le, hs.2⟩
      rw [norm_smul, hnorm_exp s hm, one_mul]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [smul_eq_mul, norm_mul, norm_inv, hnorm_w s hm,
          derivWithin_mono_Icc had_r₀ hsub (hf.differentiableOn one_ne_zero) hm]
        exact (mul_le_mul (inv_anti₀ (by positivity) (hφ'_mid s hm)) (hM₁ s (hsub hm))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      · have hdw : HasDerivWithinAt w (I * (φ'' s : ℂ)) (Icc (a + δ) (a + r₀)) s :=
          (((hφ'_diff s (hsub hm)).hasDerivWithinAt.mono hsub).ofReal_comp).const_mul I
        have hφ''s : 0 ≤ φ'' s := by linarith [hφ''_lb s ⟨by linarith [hm.1], hm.2⟩]
        rw [hdw.derivWithin (uniqueDiffOn_Icc had_r₀ s hm), smul_eq_mul, norm_mul, norm_div,
          norm_pow, hnorm_w s hm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hφ''s, mul_comm (φ'' s / φ' s ^ 2)]
        exact mul_le_mul_of_nonneg_right (hM₀ s (hsub hm)) (div_nonneg hφ''s (sq_nonneg _))
    have hftc : ∫ s in (a + δ)..(a + r₀), (2 * M₁ / (ω * δ) + M₀ * (φ'' s / φ' s ^ 2)) =
        2 * M₁ / (ω * δ) * (r₀ - δ) + M₀ * ((φ' (a + δ))⁻¹ - (φ' (a + r₀))⁻¹) := by
      let F : ℝ → ℝ := fun s ↦ 2 * M₁ / (ω * δ) * s - M₀ * (φ' s)⁻¹
      have hF : ContinuousOn F (Icc (a + δ) (a + r₀)) :=
        (continuousOn_const.mul continuousOn_id).sub (continuousOn_const.mul
          ((hφ'_c2.continuousOn.mono hsub).inv₀ fun s hs ↦ (hφ'_pos s hs).ne'))
      have heq := integral_eq_sub_of_hasDerivAt_of_le had_r₀.le hF (fun s hs ↦ by
        have hm : s ∈ Icc (a + δ) (a + r₀) := ⟨hs.1.le, hs.2.le⟩
        have hdφ' : HasDerivAt φ' (φ'' s) s := (hφ'_diff s (hsub hm)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2]))
        exact (((hasDerivAt_id s).const_mul (2 * M₁ / (ω * δ))).sub
          ((hdφ'.inv (hφ'_pos s hm).ne').const_mul M₀)).congr_deriv
          (by simp only [mul_one]; ring)) hint_maj
      dsimp only [F] at heq; rw [heq]; ring
    have hpos_r₀ : 0 < φ' (a + r₀) := hφ'_pos (a + r₀) (right_mem_Icc.mpr had_r₀.le)
    have hinv_le : (φ' (a + δ))⁻¹ ≤ 2 / (ω * δ) :=
      (inv_anti₀ (by positivity) (hφ'_mid _ (left_mem_Icc.mpr had_r₀.le))).trans_eq (by ring)
    exact (norm_integral_le_of_norm_le had_r₀.le (Filter.Eventually.of_forall hpt_bd)
      hint_maj).trans (hftc ▸ add_le_add
        ((mul_le_mul_of_nonneg_left (by linarith : r₀ - δ ≤ r₀) (by positivity)).trans_eq
          (by ring))
        ((mul_le_mul_of_nonneg_left (by linarith [inv_pos.mpr hpos_r₀] :
          (φ' (a + δ))⁻¹ - (φ' (a + r₀))⁻¹ ≤ 2 / (ω * δ)) hM₀_nn).trans_eq (by ring)))
  rw [← one_mul ‖∫ x in (a + δ)..(a + r₀), f x * cexp (I * (K : ℂ) * (φ x : ℂ))‖,
    ← norm_cexp_neg_I_mul_mul K (φ (a + δ)), ← norm_mul, ← stationaryPhase_rew (by linarith)
      hlt.le had_r₀.le (hφ.of_le (by norm_num)) hφ'_c2.continuousOn f, hibp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hK.le)]
  have hbd_diff := (norm_sub_le _ _).trans (add_le_add
    (hbdy (a + r₀) (right_mem_Icc.mpr had_r₀.le)) (hbdy (a + δ) (left_mem_Icc.mpr had_r₀.le)))
  calc K⁻¹ * ‖_ - _‖ + K⁻¹ * ‖∫ s in (a + δ)..(a + r₀), _‖
      ≤ K⁻¹ * (2 * M₀ / (ω * δ) + 2 * M₀ / (ω * δ)) +
          K⁻¹ * (2 * r₀ * M₁ / (ω * δ) + 2 * M₀ / (ω * δ)) := add_le_add
        (mul_le_mul_of_nonneg_left hbd_diff (by positivity))
        (mul_le_mul_of_nonneg_left hint_bd (by positivity))
    _ = (4 * M₀ / ω + 2 * r₀ * M₁ / ω + 2 * M₀ / ω) / (K * δ) := by ring

/-- **General `C³` stationary phase, Case 1 (`x₀ = a < b`)**:
if `φ ∈ C³([a, b])` has a nondegenerate stationary point at `x₀ = a` (`φ'(a) = 0`, `φ''(a) > 0`,
`φ'(x) ≠ 0` on `(a, b]`) and `f ∈ C¹([a, b])`, then the leading-order `K^{-1/2}` asymptotic
holds. -/
theorem tendsto_integral_stationaryPhase_left {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc a b)) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Icc a b))
    (hφ'a : derivWithin φ (Icc a b) a = 0)
    (hω : 0 < derivWithin (derivWithin φ (Icc a b)) (Icc a b) a)
    (hφ'_ne : ∀ x ∈ Icc a b, x ≠ a → derivWithin φ (Icc a b) x ≠ 0) :
    let ω : ℝ := derivWithin (derivWithin φ (Icc a b)) (Icc a b) a
    Tendsto
      (fun K : ℝ ↦ Real.sqrt K * Complex.exp (-Complex.I * (K : ℂ) * (φ a : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) * (φ x : ℂ)))
      atTop
      (𝓝 ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) *
        Complex.exp (Complex.I * Real.pi / 4) * f a)) := by
  intro ω
  let φ' := derivWithin φ (Icc a b); let φ'' := derivWithin φ' (Icc a b)
  have hf_diff := hf.differentiableOn one_ne_zero
  have hφ_diff := hφ.differentiableOn (by norm_num)
  have hφ'_c2 := contDiffOn_derivWithin_Icc hab hφ
  have hφ'_diff := hφ'_c2.differentiableOn (by norm_num)
  have hφ''_c1 := contDiffOn_derivWithin_Icc hab hφ'_c2
  have hφ''_diff := hφ''_c1.differentiableOn one_ne_zero
  obtain ⟨M₀, _, hM₀⟩ := exists_norm_bound_Icc hab.le hf.continuousOn
  obtain ⟨M₁, _, hM₁⟩ := exists_norm_bound_Icc hab.le
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  obtain ⟨M₂φ, _, hM₂φ⟩ := exists_norm_bound_Icc hab.le hφ''_c1.continuousOn
  obtain ⟨M₃, hM₃_nn, hM₃⟩ := exists_norm_bound_Icc hab.le
    (hφ''_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)
  have hf_lip (x : ℝ) (hx : x ∈ Icc a b) : ‖f x - f a‖ ≤ M₁ * (x - a) :=
    norm_sub_le_of_deriv_le (fun t ht ↦ (hf_diff t ht).hasDerivWithinAt) hM₁ hx
  have hφ''_bd (x : ℝ) (hx : x ∈ Icc a b) : |φ'' x - ω| ≤ M₃ * (x - a) := by
    simpa [Real.norm_eq_abs, ω] using norm_sub_le_of_deriv_le
      (fun t ht ↦ (hφ''_diff t ht).hasDerivWithinAt)
      (fun t ht ↦ by simpa [φ', φ''] using hM₃ t ht) hx
  have hφ'_bd (x : ℝ) (hx : x ∈ Icc a b) : |φ' x - ω * (x - a)| ≤ (M₃ / 2) * (x - a) ^ 2 := by
    have hg_d : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ φ' s - ω * (s - a)) (φ'' t - ω) (Icc a b) t := fun t ht ↦
      ((hφ'_diff t ht).hasDerivWithinAt.sub
        (((hasDerivWithinAt_id t (Icc a b)).sub_const a).const_mul ω)).congr_deriv
        (by change φ'' t - ω * 1 = φ'' t - ω; ring)
    simpa [show φ' a = 0 from hφ'a] using (norm_sub_le_of_deriv_le_mul_pow (k := 1) (C := M₃)
      hM₃_nn hg_d (hφ''_c1.continuousOn.sub continuousOn_const)
      (fun t ht ↦ by simpa [Real.norm_eq_abs, pow_one] using hφ''_bd t ht) hx).trans_eq
      (by norm_num)
  have hφ_bd (x : ℝ) (hx : x ∈ Icc a b) :
      |φ x - (φ a + ω / 2 * (x - a) ^ 2)| ≤ (M₃ / 6) * (x - a) ^ 3 := by
    have hg_d : ∀ t ∈ Icc a b,
        HasDerivWithinAt (fun s ↦ φ s - (φ a + ω / 2 * (s - a) ^ 2)) (φ' t - ω * (t - a))
          (Icc a b) t := fun t ht ↦ ((hφ_diff t ht).hasDerivWithinAt.sub
      (((((hasDerivWithinAt_id t (Icc a b)).sub_const a).pow 2).const_mul (ω / 2)).const_add
        (φ a))).congr_deriv (by simp [φ']; ring)
    simpa [Real.norm_eq_abs] using (norm_sub_le_of_deriv_le_mul_pow (k := 2) (C := M₃ / 2)
      (by positivity) hg_d (hφ'_c2.continuousOn.sub
        (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn))
      (fun t ht ↦ by simpa [Real.norm_eq_abs] using hφ'_bd t ht) hx).trans_eq (by ring)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousWithinAt_iff.mp
    (hφ''_c1.continuousOn a (left_mem_Icc.mpr hab.le)) (ω / 2) (by positivity)
  let r₀ : ℝ := min (r₁ / 2) ((b - a) / 2)
  have hr₀_pos : 0 < r₀ := lt_min (by linarith) (by linarith)
  have hr₀_lt : a + r₀ < b := by linarith [min_le_right (r₁ / 2) ((b - a) / 2)]
  have hφ''_lb (x : ℝ) (hx : x ∈ Icc a (a + r₀)) : ω / 2 ≤ φ'' x := by
    have hlt' := hr₁ ⟨hx.1, hx.2.trans hr₀_lt.le⟩ (by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      linarith [hx.2, min_le_left (r₁ / 2) ((b - a) / 2)])
    rw [Real.dist_eq] at hlt'; linarith [(abs_lt.mp hlt').1]
  have hφ'_pos (x : ℝ) (hx : x ∈ Icc a (a + r₀)) : (ω / 2) * (x - a) ≤ φ' x := by
    rcases eq_or_lt_of_le hx.1 with rfl | hxa; · simp [show φ' a = 0 from hφ'a]
    have hsub : Icc a x ⊆ Icc a b := Icc_subset_Icc_right (hx.2.trans hr₀_lt.le)
    have hint := intervalIntegrable_Icc hx.1 (hφ''_c1.continuousOn.mono hsub)
    have hftc : ∫ t in a..x, φ'' t = φ' x := by
      have hraw := integral_eq_sub_of_hasDerivAt_of_le hx.1
        (fun t ht ↦ (hφ'_c2.continuousOn t (hsub ht)).mono hsub)
        (fun t ht ↦ (hφ'_diff t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivWithinAt.hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le (hx.2.trans hr₀_lt.le)))) hint
      dsimp only [φ', φ'']; rw [hraw, hφ'a, sub_zero]
    rw [← hftc, ← show ∫ t in a..x, (ω / 2 : ℝ) = (ω / 2) * (x - a) by simp; ring]
    exact integral_mono_on hx.1 intervalIntegrable_const hint fun t ht ↦
      hφ''_lb t ⟨ht.1, ht.2.trans hx.2⟩
  obtain ⟨xc0, hxc0_mem, hxc0⟩ := isCompact_Icc.exists_isMinOn
    ⟨a + r₀, left_mem_Icc.mpr hr₀_lt.le⟩
    ((hφ'_c2.continuousOn.mono (Icc_subset_Icc_left (by linarith))).abs)
  set c₀ := |φ' xc0|
  have hc₀_pos : 0 < c₀ :=
    abs_pos.mpr (hφ'_ne xc0 ⟨by linarith [hxc0_mem.1], hxc0_mem.2⟩ (by linarith [hxc0_mem.1]))
  let C_mid : ℝ := 4 * M₀ / ω + 2 * r₀ * M₁ / ω + 2 * M₀ / ω
  let C_far : ℝ := 2 * M₀ / c₀ + (b - (a + r₀)) * M₁ / c₀ + (b - (a + r₀)) * M₂φ * M₀ / c₀ ^ 2
  let C_tot : ℝ := M₁ / 2 + ‖f a‖ * M₃ / 24 + ‖f a‖ / ω + ‖f a‖ * 2 / ω ^ 2 + C_mid + C_far
  let L : ℂ := (1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) * cexp (I * Real.pi / 4) * f a
  rw [← tendsto_sub_nhds_zero_iff]
  have hlim0 : Tendsto (fun K : ℝ ↦ C_tot * K ^ (-1 / 10 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using (tendsto_const_nhds (x := C_tot)).mul
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 10))
  refine squeeze_zero_norm' ?_ hlim0
  have hδ0 : Tendsto (fun K : ℝ ↦ K ^ (-2 / 5 : ℝ)) atTop (𝓝 0) := by
    simpa [neg_div] using tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 5)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hδ0.eventually (eventually_lt_nhds hr₀_pos)] with
    K hK1 hδ_lt
  have hK : 0 < K := by linarith
  let δ : ℝ := K ^ (-2 / 5 : ℝ)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hK _
  have had_r₀ : a + δ ≤ a + r₀ := by dsimp only [δ]; linarith
  have ha_d : a < a + δ := by linarith
  let E : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * (φ x : ℂ))
  let Eq : ℝ → ℂ := fun x ↦ cexp (I * (K : ℂ) * ((φ a + ω / 2 * (x - a) ^ 2 : ℝ) : ℂ))
  have hint_ab : IntervalIntegrable (fun x ↦ f x * E x) volume a b :=
    intervalIntegrable_Icc_mul hab.le hf.continuousOn (Complex.continuous_exp.comp_continuousOn
      ((continuousOn_const (c := I * (K : ℂ))).mul
        (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn)))
  have hint_ar := hint_ab.mono_set (by
    rw [uIcc_of_le (by linarith : a ≤ a + r₀), uIcc_of_le hab.le]
    exact Icc_subset_Icc_right hr₀_lt.le)
  have hnear : ‖(∫ x in a..(a + δ), f x * E x) - ∫ x in a..(a + δ), f a * Eq x‖ ≤
      (M₁ / 2) * δ ^ 2 + (‖f a‖ * M₃ / 24) * K * δ ^ 4 := by
    have hint_e := hint_ar.mono_set (by
      rw [uIcc_of_le ha_d.le, uIcc_of_le (by linarith : a ≤ a + r₀)]
      exact Icc_subset_Icc_right had_r₀)
    have hint_maj : IntervalIntegrable
        (fun x : ℝ ↦ M₁ * (x - a) + ‖f a‖ * K * (M₃ / 6) * (x - a) ^ 3) volume a (a + δ) :=
      (by fun_prop : Continuous _).intervalIntegrable a (a + δ)
    rw [← integral_sub hint_e (((by fun_prop : Continuous Eq).intervalIntegrable a
      (a + δ)).const_mul (f a))]
    refine (norm_integral_le_of_norm_le ha_d.le (Filter.Eventually.of_forall fun x hx ↦ ?_)
        hint_maj).trans_eq ?_
    · have hm : x ∈ Icc a b := ⟨hx.1.le, hx.2.trans (by linarith)⟩
      rw [show f x * E x - f a * Eq x = (f x - f a) * E x + f a * (E x - Eq x) by ring]
      refine (norm_add_le _ _).trans (add_le_add
        (by rw [norm_mul, norm_cexp_I_mul_mul, mul_one]; exact hf_lip x hm) ?_)
      rw [norm_mul,
        show E x = cexp (I * ((K * φ x : ℝ) : ℂ)) by dsimp [E]; congr 1; push_cast; ring,
        show Eq x = cexp (I * ((K * (φ a + ω / 2 * (x - a) ^ 2) : ℝ) : ℂ)) by
          dsimp [Eq]; congr 1; push_cast; ring]
      have hphase : ‖cexp (I * ((K * φ x : ℝ) : ℂ)) -
            cexp (I * ((K * (φ a + ω / 2 * (x - a) ^ 2) : ℝ) : ℂ))‖ ≤
          K * (M₃ / 6 * (x - a) ^ 3) :=
        (norm_exp_I_sub_exp_I_le _ _).trans (by
          rw [← mul_sub, abs_mul, abs_of_pos hK]
          exact mul_le_mul_of_nonneg_left (hφ_bd x hm) hK.le)
      exact (mul_le_mul_of_nonneg_left hphase (norm_nonneg _)).trans_eq (by ring)
    · rw [integral_add ((by fun_prop : Continuous _).intervalIntegrable a (a + δ))
          ((by fun_prop : Continuous _).intervalIntegrable a (a + δ)),
        show (fun x : ℝ ↦ M₁ * (x - a)) = fun x ↦ M₁ * (x - a) ^ 1 by ext x; ring,
        integral_const_mul_sub_pow, integral_const_mul_sub_pow]
      simp only [add_sub_cancel_left]; ring
  have hquad_raw :=
    norm_integral_exp_I_quad_left_sub_le (a := a) (b := a + δ) (φ₀ := φ a) ha_d hω hK
  rw [add_sub_cancel_left] at hquad_raw
  have hquad : ‖(∫ x in a..(a + δ), f a * Eq x) - cexp (I * (K : ℂ) * (φ a : ℂ)) *
        ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4) * f a)‖ ≤
      ‖f a‖ * (1 / (K * ω * δ) + 2 / (K ^ 2 * ω ^ 2 * δ ^ 3)) := by
    rw [show (∫ x in a..(a + δ), f a * Eq x) - _ = f a * ((∫ x in a..(a + δ), Eq x) -
        cexp (I * (K : ℂ) * (φ a : ℂ)) * ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) *
          cexp (I * Real.pi / 4))) by rw [intervalIntegral.integral_const_mul]; ring, norm_mul]
    exact mul_le_mul_of_nonneg_left hquad_raw (norm_nonneg _)
  have hmid :=
    stationaryPhase_left_mid hab hδ_pos hδ_lt hr₀_lt hω hK hf hφ hM₀ hM₁ hφ''_lb hφ'_pos
  have hfar := stationaryPhase_left_far hab hr₀_pos hr₀_lt hc₀_pos hK hf hφ hM₀ hM₁ hM₂φ
    (fun x hx ↦ isMinOn_iff.mp hxc0 x hx)
  obtain ⟨hsqrt, hexp_inv⟩ := sqrt_mul_exp_quad_cancel (φ₀ := φ a) hω hK
  have hdiff_id : (Real.sqrt K : ℂ) * cexp (-I * (K : ℂ) * (φ a : ℂ)) *
        (∫ x in a..b, f x * E x) - L =
      (Real.sqrt K : ℂ) * cexp (-I * (K : ℂ) * (φ a : ℂ)) *
        (((∫ x in a..(a + δ), f x * E x) - ∫ x in a..(a + δ), f a * Eq x) +
          ((∫ x in a..(a + δ), f a * Eq x) - cexp (I * (K : ℂ) * (φ a : ℂ)) *
            ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4) * f a)) +
          (∫ x in (a + δ)..(a + r₀), f x * E x) + (∫ x in (a + r₀)..b, f x * E x)) := by
    have hsplit1 := integral_split_of_mem_Icc (by linarith : a ≤ a + r₀) hr₀_lt.le hint_ab
    have hsplit2 := integral_split_of_mem_Icc ha_d.le had_r₀ hint_ar
    have hL_rew : (Real.sqrt K : ℂ) * cexp (-I * (K : ℂ) * (φ a : ℂ)) * (cexp (I * (K : ℂ) *
        (φ a : ℂ)) * ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / (K * ω)) * cexp (I * Real.pi / 4) *
          f a)) = L := by
      calc _ = (1 / 2 : ℂ) * ((Real.sqrt K : ℂ) * Real.sqrt (2 * Real.pi / (K * ω))) *
              (cexp (-I * (K : ℂ) * (φ a : ℂ)) * cexp (I * (K : ℂ) * (φ a : ℂ))) *
              cexp (I * Real.pi / 4) * f a := by ring
        _ = L := by rw [hsqrt, hexp_inv, mul_one]
    rw [← hsplit1, ← hsplit2]; nth_rw 1 [← hL_rew]; ring
  rw [hdiff_id, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg K),
    norm_cexp_neg_I_mul_mul, mul_one]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hnear hquad)) hmid)) hfar)
  have hpow_le (p q : ℤ) (hq : 1 / 2 + ((p : ℝ) + (-2 / 5) * (q : ℝ)) ≤ -1 / 10) :
      Real.sqrt K * (K ^ p * δ ^ q) ≤ K ^ (-1 / 10 : ℝ) := by
    have hke : K ^ p * δ ^ q = K ^ ((p : ℝ) + (-2 / 5) * (q : ℝ)) := by
      dsimp [δ]; rw [← Real.rpow_intCast K p, ← Real.rpow_intCast (K ^ (-2 / 5 : ℝ)) q,
        ← Real.rpow_mul hK.le, ← Real.rpow_add hK]
    rw [hke, Real.sqrt_eq_rpow, ← Real.rpow_add hK]
    exact Real.rpow_le_rpow_of_exponent_le hK1.le hq
  have hp1 : Real.sqrt K * δ ^ 2 ≤ K ^ (-1 / 10 : ℝ) := by simpa using hpow_le 0 2 (by norm_num)
  have hp2 : Real.sqrt K * (K * δ ^ 4) ≤ K ^ (-1 / 10 : ℝ) := by
    simpa using hpow_le 1 4 (by norm_num)
  have hp3 : Real.sqrt K / (K * δ) ≤ K ^ (-1 / 10 : ℝ) := by
    simpa [div_eq_mul_inv, mul_inv, mul_comm] using hpow_le (-1) (-1) (by norm_num)
  have hp4 : Real.sqrt K / (K ^ 2 * δ ^ 3) ≤ K ^ (-1 / 10 : ℝ) := by
    simpa [div_eq_mul_inv, mul_inv, mul_comm] using hpow_le (-2) (-3) (by norm_num)
  have hp5 : Real.sqrt K / K ≤ K ^ (-1 / 10 : ℝ) := by
    simpa [div_eq_mul_inv] using hpow_le (-1) 0 (by norm_num)
  have hCmid : 0 ≤ C_mid := by dsimp [C_mid]; positivity
  have hCfar : 0 ≤ C_far := by
    have hba : 0 ≤ b - (a + r₀) := by linarith
    dsimp [C_far]; positivity
  calc Real.sqrt K * ‖_‖
      ≤ Real.sqrt K * (((M₁ / 2) * δ ^ 2 + (‖f a‖ * M₃ / 24) * K * δ ^ 4) +
          (‖f a‖ * (1 / (K * ω * δ) + 2 / (K ^ 2 * ω ^ 2 * δ ^ 3))) +
          C_mid / (K * δ) + C_far / K) := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg K)
    _ = (M₁ / 2) * (Real.sqrt K * δ ^ 2) + (‖f a‖ * M₃ / 24) * (Real.sqrt K * (K * δ ^ 4)) +
          (‖f a‖ / ω) * (Real.sqrt K / (K * δ)) +
          (‖f a‖ * 2 / ω ^ 2) * (Real.sqrt K / (K ^ 2 * δ ^ 3)) +
          C_mid * (Real.sqrt K / (K * δ)) + C_far * (Real.sqrt K / K) := by ring
    _ ≤ (M₁ / 2) * K ^ (-1 / 10 : ℝ) + (‖f a‖ * M₃ / 24) * K ^ (-1 / 10 : ℝ) +
          (‖f a‖ / ω) * K ^ (-1 / 10 : ℝ) + (‖f a‖ * 2 / ω ^ 2) * K ^ (-1 / 10 : ℝ) +
          C_mid * K ^ (-1 / 10 : ℝ) + C_far * K ^ (-1 / 10 : ℝ) := by gcongr
    _ = C_tot * K ^ (-1 / 10 : ℝ) := by dsimp [C_tot]; ring

/-- **General `C³` stationary phase, Case 3 (`x₀ = b > a`)**. -/
theorem tendsto_integral_stationaryPhase_right {a b : ℝ} (hab : a < b)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc a b)) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Icc a b))
    (hφ'b : derivWithin φ (Icc a b) b = 0)
    (hω : 0 < derivWithin (derivWithin φ (Icc a b)) (Icc a b) b)
    (hφ'_ne : ∀ x ∈ Icc a b, x ≠ b → derivWithin φ (Icc a b) x ≠ 0) :
    let ω : ℝ := derivWithin (derivWithin φ (Icc a b)) (Icc a b) b
    Tendsto
      (fun K : ℝ ↦ Real.sqrt K * Complex.exp (-Complex.I * (K : ℂ) * (φ b : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) * (φ x : ℂ)))
      atTop
      (𝓝 ((1 / 2 : ℂ) * Real.sqrt (2 * Real.pi / ω) *
        Complex.exp (Complex.I * Real.pi / 4) * f b)) := by
  have ⟨hd1, hd2⟩ := derivWithin_reflect hab (hφ.of_le (by norm_num))
  have hne : ∀ x ∈ Icc a b, x ≠ a → derivWithin (fun t ↦ φ (a + b - t)) (Icc a b) x ≠ 0 := by
    intro x hx hxa
    have hmap : MapsTo (fun t : ℝ ↦ a + b - t) (Icc a b) (Icc a b) := fun _ ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hlin : HasDerivWithinAt (fun t : ℝ ↦ a + b - t) (-1) (Icc a b) x :=
      ((hasDerivWithinAt_id x (Icc a b)).const_sub (a + b)).congr_deriv (by simp)
    have hcomp := (((hφ.differentiableOn (by norm_num)) (a + b - x) (hmap hx)).hasDerivWithinAt
      |>.comp x hlin hmap).derivWithin (uniqueDiffOn_Icc hab x hx)
    change derivWithin (fun t ↦ φ (a + b - t)) (Icc a b) x = _ at hcomp
    rw [hcomp, mul_neg_one, neg_ne_zero]
    exact hφ'_ne (a + b - x) (hmap hx) fun heq ↦ hxa (by linarith)
  have h := tendsto_integral_stationaryPhase_left hab (contDiffOn_reflect hf)
    (contDiffOn_reflect hφ) (by simp [hd1, hφ'b]) (by simpa [hd2] using hω) hne
  have href (K : ℝ) : (∫ x in a..b, f x * cexp (I * (K : ℂ) * (φ x : ℂ))) =
      ∫ x in a..b, f (a + b - x) * cexp (I * (K : ℂ) * (φ (a + b - x) : ℂ)) := by
    simpa [add_sub_cancel_right, add_sub_cancel_left] using (integral_comp_sub_left
      (fun t : ℝ ↦ f t * cexp (I * (K : ℂ) * (φ t : ℂ))) (a + b) (a := a) (b := b)).symm
  simp_rw [href]; simpa [hd2, add_sub_cancel_left] using h

/-- **General `C³` stationary phase, Case 2 (`a < x₀ < b`, interior stationary point)**. -/
theorem tendsto_integral_stationaryPhase_interior {a b x₀ : ℝ} (hax : a < x₀) (hxb : x₀ < b)
    {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Icc a b)) {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 3 φ (Icc a b))
    (hφ'0 : derivWithin φ (Icc a b) x₀ = 0)
    (hω : 0 < derivWithin (derivWithin φ (Icc a b)) (Icc a b) x₀)
    (hφ'_ne : ∀ x ∈ Icc a b, x ≠ x₀ → derivWithin φ (Icc a b) x ≠ 0) :
    let ω : ℝ := derivWithin (derivWithin φ (Icc a b)) (Icc a b) x₀
    Tendsto
      (fun K : ℝ ↦ Real.sqrt K * Complex.exp (-Complex.I * (K : ℂ) * (φ x₀ : ℂ)) *
        ∫ x in a..b, f x * Complex.exp (Complex.I * (K : ℂ) * (φ x : ℂ)))
      atTop
      (𝓝 (Real.sqrt (2 * Real.pi / ω) * Complex.exp (Complex.I * Real.pi / 4) * f x₀)) := by
  intro ω
  have hsubL : Icc a x₀ ⊆ Icc a b := Icc_subset_Icc_right hxb.le
  have hsubR : Icc x₀ b ⊆ Icc a b := Icc_subset_Icc_left hax.le
  have hφ_diff := hφ.differentiableOn (by norm_num)
  have hφ'_diff := (contDiffOn_derivWithin_Icc (hax.trans hxb) hφ).differentiableOn (by norm_num)
  have hd1L (x : ℝ) (hx : x ∈ Icc a x₀) := derivWithin_mono_Icc hax hsubL hφ_diff hx
  have hd1R (x : ℝ) (hx : x ∈ Icc x₀ b) := derivWithin_mono_Icc hxb hsubR hφ_diff hx
  have hd2L : derivWithin (derivWithin φ (Icc a x₀)) (Icc a x₀) x₀ = ω :=
    (((hφ'_diff x₀ (hsubL (right_mem_Icc.mpr hax.le))).hasDerivWithinAt.mono hsubL).congr
      (fun t ht ↦ hd1L t ht) (hd1L x₀ (right_mem_Icc.mpr hax.le))).derivWithin
      (uniqueDiffOn_Icc hax x₀ (right_mem_Icc.mpr hax.le))
  have hd2R : derivWithin (derivWithin φ (Icc x₀ b)) (Icc x₀ b) x₀ = ω :=
    (((hφ'_diff x₀ (hsubR (left_mem_Icc.mpr hxb.le))).hasDerivWithinAt.mono hsubR).congr
      (fun t ht ↦ hd1R t ht) (hd1R x₀ (left_mem_Icc.mpr hxb.le))).derivWithin
      (uniqueDiffOn_Icc hxb x₀ (left_mem_Icc.mpr hxb.le))
  have hL := tendsto_integral_stationaryPhase_right hax (hf.mono hsubL) (hφ.mono hsubL)
    (by rw [hd1L _ (right_mem_Icc.mpr hax.le), hφ'0]) (by rwa [hd2L])
    (fun x hx hne ↦ by rw [hd1L x hx]; exact hφ'_ne x (hsubL hx) hne)
  have hR := tendsto_integral_stationaryPhase_left hxb (hf.mono hsubR) (hφ.mono hsubR)
    (by rw [hd1R _ (left_mem_Icc.mpr hxb.le), hφ'0]) (by rwa [hd2R])
    (fun x hx hne ↦ by rw [hd1R x hx]; exact hφ'_ne x (hsubR hx) hne)
  rw [hd2L] at hL; rw [hd2R] at hR
  have heq : (fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ x₀ : ℂ)) *
        ∫ x in a..b, f x * cexp (I * (K : ℂ) * (φ x : ℂ))) =
      fun K : ℝ ↦ Real.sqrt K * cexp (-I * (K : ℂ) * (φ x₀ : ℂ)) *
          (∫ x in a..x₀, f x * cexp (I * (K : ℂ) * (φ x : ℂ))) +
        Real.sqrt K * cexp (-I * (K : ℂ) * (φ x₀ : ℂ)) *
          (∫ x in x₀..b, f x * cexp (I * (K : ℂ) * (φ x : ℂ))) := by
    ext K
    have hint : IntervalIntegrable (fun x ↦ f x * cexp (I * (K : ℂ) * (φ x : ℂ))) volume a b :=
      intervalIntegrable_Icc_mul (hax.trans hxb).le hf.continuousOn
        (Complex.continuous_exp.comp_continuousOn ((continuousOn_const (c := I * (K : ℂ))).mul
          (Complex.continuous_ofReal.comp_continuousOn hφ.continuousOn)))
    rw [← integral_split_of_mem_Icc hax.le hxb.le hint]; ring
  rw [heq]; convert hL.add hR using 2; ring

end Papers.arxiv_2601_00406
