/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongrong Chen, Guokuan Shao, Jujie Wu, Wei
   Xia, "Energy asymptotics of holomorphic functions with application to Calderón-Zygmund theory in
   $\mathbb{C}$", arXiv:2609.02601, https://arxiv.org/abs/2609.02601. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_02601.Basic
public import Papers.arxiv_2609_02601.DifferentialIdentities
public import TauCeti.Analysis.Complex.Wirtinger.Weak
public import TauCeti.Analysis.Sobolev.Local.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2609_02601.AnnulusGreen
import Papers.arxiv_2609_02601.Removability
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Sobolev.Local.Locality

/-!
# Local `Lᵖ` and `W^{1,2}_{loc}` Sobolev regularity of `log(-log|f|²)` (Lemma 3.2)

Formalizes shrunk holomorphic local normal-form neighborhoods, `Lᵖ_{loc}` integrability of
`logLogU f` for all finite `p`, `L²_{loc}` integrability of `logLogUDeriv f`, the distributional
first-order derivatives `hasWeakConjWirtingerDerivOn_logLogU` and `hasWeakFDerivOn_logLogU`, and
**Lemma 3.2** (`\label{le:pacificidea1}`, `lemma_logLogU_memWkpLoc_two`).

## Main declarations

* `Papers.arxiv_2609_02601.exists_local_normalForm_ball`: shrunk holomorphic local coordinate
  onto `Metric.ball 0 r₀` with `r₀ < exp (-exp 1)` and `f z = e z ^ m`.
* `Papers.arxiv_2609_02601.logLogU_comp_symm_eq`: exact normal-form expression
  `log(2m) + log(-log ‖w‖)` on `ball 0 r₀ \ {0}`.
* `Papers.arxiv_2609_02601.logLogUDeriv_comp_symm_eq` and `norm_logLogUDeriv_comp_symm`:
  exact normal-form formula for `∂_z u`.
* `Papers.arxiv_2609_02601.logLogU_memLpLoc`: `logLogU f ∈ Lᵖ_{loc}(Ω)` for every `p ≠ ⊤`.
* `Papers.arxiv_2609_02601.logLogUDeriv_memLpLoc_two`: `logLogUDeriv f ∈ L²_{loc}(Ω)`.
* `Papers.arxiv_2609_02601.hasWeakConjWirtingerDerivOn_logLogU` and
  `Papers.arxiv_2609_02601.hasWeakFDerivOn_logLogU`: distributional `∂_z̄ u` and `∇u`.
* `Papers.arxiv_2609_02601.lemma_logLogU_memWkpLoc_two`: **Lemma 3.2** (`u ∈ W^{1,2}_{loc}(Ω)`).
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Topology

namespace Papers.arxiv_2609_02601

section LocalNormalFormCoordinates

/-- Shrunk local normal form neighborhood around a zero `a` of `f` of finite multiplicity `m ≥ 1`,
mapping biholomorphically onto `Metric.ball 0 r₀` with `r₀ < exp (-exp 1)` and `f z = e z ^ m`. -/
theorem exists_local_normalForm_ball {f : ℂ → ℂ} {Ω W : Set ℂ} {a : ℂ}
    (hΩo : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (ha : a ∈ Ω) (hfa : f a = 0)
    (hm_pos : 0 < analyticOrderNatAt f a) (hntop : analyticOrderAt f a ≠ ⊤)
    (hW : W ∈ 𝓝 a) :
    ∃ (r₀ : ℝ) (e : OpenPartialHomeomorph ℂ ℂ),
      0 < r₀ ∧ r₀ < Real.exp (-Real.exp 1) ∧ a ∈ e.source ∧ e a = 0 ∧
      e.source ⊆ W ∧ e.target = Metric.ball 0 r₀ ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀) ∧
      (∀ z ∈ e.source, f z = e z ^ analyticOrderNatAt f a) ∧
      (∀ z ∈ e.source, f z = 0 ↔ z = a) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r₀, deriv e.symm w ≠ 0) ∧
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
        (∀ z ∈ e.source, c₁ ≤ ‖deriv e z‖ ∧ ‖deriv e z‖ ≤ c₂) ∧
        (∀ w ∈ Metric.ball (0 : ℂ) r₀, c₁ ≤ ‖deriv e.symm w‖ ∧ ‖deriv e.symm w‖ ≤ c₂)) ∧
      IsCompact (e.symm '' Metric.closedBall 0 (r₀ / 2)) ∧
      e.symm '' Metric.closedBall 0 (r₀ / 2) ⊆ e.source := by
  have hfan := hf.analyticOnNhd hΩo
  have hord : analyticOrderAt f a = (analyticOrderNatAt f a : ℕ∞) :=
    (Nat.cast_analyticOrderNatAt hntop).symm
  obtain ⟨r₁, e₀, hr₁, ha₀, he₀0, he₀W, he₀_tgt, he₀a, he₀sa, he₀pow, _, hds_ne,
      c₁, c₂, hc₁, hc₁c₂, hde_bd, hds_bd⟩ :=
    exists_openPartialHomeomorph_ball_pow (hfan a ha) hm_pos hord hfa hW
  let r₀ : ℝ := min (r₁ / 2) (Real.exp (-Real.exp 1) / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hr₁) (half_pos (Real.exp_pos _))
  have hr₀_lt_r₁ : r₀ < r₁ := (min_le_left _ _).trans_lt (half_lt_self hr₁)
  have hr₀_lt_exp : r₀ < Real.exp (-Real.exp 1) :=
    (min_le_right _ _).trans_lt (half_lt_self (Real.exp_pos _))
  have hball_sub : Metric.ball (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) r₁ :=
    Metric.ball_subset_ball hr₀_lt_r₁.le
  have hball_tgt : Metric.ball (0 : ℂ) r₀ ⊆ e₀.target := he₀_tgt ▸ hball_sub
  have himg : e₀.symm '' Metric.ball (0 : ℂ) r₀ =
      e₀.source ∩ e₀ ⁻¹' Metric.ball (0 : ℂ) r₀ := by
    ext z; simp only [mem_image, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwt : w ∈ e₀.target := hball_tgt hw
      exact ⟨e₀.map_target hwt, by simpa [e₀.right_inv hwt] using hw⟩
    · rintro ⟨hz, hez⟩
      exact ⟨e₀ z, hez, e₀.left_inv hz⟩
  let e : OpenPartialHomeomorph ℂ ℂ :=
    e₀.restrOpen (e₀.symm '' Metric.ball (0 : ℂ) r₀) (by
      rw [himg]
      exact e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball)
  have he_src : e.source = e₀.source ∩ (e₀.symm '' Metric.ball (0 : ℂ) r₀) := by simp [e]
  have he_src_eq : e.source = e₀.symm '' Metric.ball (0 : ℂ) r₀ := by
    rw [he_src, inter_eq_right]
    rintro z ⟨w, hw, rfl⟩
    exact e₀.map_target (hball_tgt hw)
  have he_tgt : e.target = Metric.ball (0 : ℂ) r₀ := by
    have ht : e.target = e₀.target ∩ e₀.symm ⁻¹' (e₀.symm '' Metric.ball (0 : ℂ) r₀) := by
      simp [e]
    rw [ht]; ext w; simp only [mem_inter_iff, mem_preimage, mem_image]
    constructor
    · rintro ⟨hw, y, hy, hyw⟩
      rwa [e₀.symm.injOn (hball_tgt hy) hw hyw] at hy
    · intro hw
      exact ⟨hball_tgt hw, w, hw, rfl⟩
  have he_a_src : a ∈ e.source := by
    rw [he_src_eq]
    exact ⟨0, Metric.mem_ball_self hr₀_pos, by simpa [he₀0] using e₀.left_inv ha₀⟩
  have he_a_zero : e a = 0 := by simp [e, he₀0]
  have he_sub_e₀ : e.source ⊆ e₀.source := fun z hz ↦ by
    rw [he_src] at hz; exact hz.1
  have hpow : ∀ z ∈ e.source, f z = e z ^ analyticOrderNatAt f a := fun z hz ↦ by
    simpa [e] using he₀pow z (he_sub_e₀ hz)
  have he_cont_symm : ContinuousOn e.symm (Metric.ball (0 : ℂ) r₀) := fun w hw ↦
    ((he₀sa w (hball_sub hw)).continuousAt).continuousWithinAt
  have hcb_sub_ball : Metric.closedBall (0 : ℂ) (r₀ / 2) ⊆ Metric.ball (0 : ℂ) r₀ :=
    Metric.closedBall_subset_ball (half_lt_self hr₀_pos)
  refine ⟨r₀, e, hr₀_pos, hr₀_lt_exp, he_a_src, he_a_zero, he_sub_e₀.trans he₀W, he_tgt,
    fun z hz ↦ he₀a z (he_sub_e₀ hz), fun w hw ↦ he₀sa w (hball_sub hw), hpow, fun z hz ↦ ?_,
    fun w hw ↦ ?_, ⟨c₁, c₂, hc₁, hc₁c₂, fun z hz ↦ ?_, fun w hw ↦ ?_⟩, ?_, ?_⟩
  · constructor
    · intro hfz
      have hpow0 : e z ^ analyticOrderNatAt f a = 0 := (hpow z hz).symm.trans hfz
      have hez0 : e z = 0 := by
        by_contra h
        exact pow_ne_zero (analyticOrderNatAt f a) h hpow0
      exact e.injOn hz he_a_src (hez0.trans he_a_zero.symm)
    · rintro rfl; exact hfa
  · have hds : deriv e.symm w = deriv e₀.symm w :=
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun _ _ ↦ rfl).deriv_eq
    rw [hds]; exact hds_ne w (hball_sub hw)
  · have hdz : deriv e z = deriv e₀ z :=
      (Filter.eventuallyEq_of_mem (e.open_source.mem_nhds hz) fun _ _ ↦ rfl).deriv_eq
    rw [hdz]; exact hde_bd z (he_sub_e₀ hz)
  · have hds : deriv e.symm w = deriv e₀.symm w :=
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun _ _ ↦ rfl).deriv_eq
    rw [hds]; exact hds_bd w (hball_sub hw)
  · exact (isCompact_closedBall (0 : ℂ) (r₀ / 2)).image_of_continuousOn
      (he_cont_symm.mono hcb_sub_ball)
  · exact (Set.image_mono hcb_sub_ball).trans
      (by rw [← he_tgt]; exact e.symm_image_target_eq_source.subset)

private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp (one_ne_zero)]

private lemma exp_neg_exp_one_lt_exp_neg_one : Real.exp (-Real.exp 1) < Real.exp (-1) :=
  Real.exp_lt_exp.mpr (by linarith [one_lt_exp_one])

private lemma exp_neg_one_lt_one : Real.exp (-1) < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num)

/-- Exact formula for `logLogU f (e.symm w)` in local normal-form coordinates `f (e.symm w) = w^m`
on `Metric.ball 0 r₀ \ {0}` with `r₀ ≤ exp (-exp 1)`. -/
theorem logLogU_comp_symm_eq {f : ℂ → ℂ} {e : OpenPartialHomeomorph ℂ ℂ} {r₀ : ℝ} {m : ℕ}
    (hm : 0 < m) (hr₀ : r₀ ≤ Real.exp (-Real.exp 1)) (htgt : e.target = Metric.ball 0 r₀)
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀ \ {0}) :
    logLogU f (e.symm w) = Real.log (2 * (m : ℝ)) + Real.log (-Real.log ‖w‖) ∧
      1 < -Real.log ‖w‖ ∧ 0 < Real.log (-Real.log ‖w‖) ∧ 0 ≤ Real.log (2 * (m : ℝ)) ∧
      0 < logLogU f (e.symm w) := by
  have hw0 : w ≠ 0 := hw.2
  have hwn_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwn_lt : ‖w‖ < Real.exp (-Real.exp 1) :=
    (dist_zero_right w ▸ Metric.mem_ball.mp hw.1).trans_le hr₀
  have hlog_lt : Real.log ‖w‖ < -Real.exp 1 := (Real.log_lt_iff_lt_exp hwn_pos).mpr hwn_lt
  have h1_neg : 1 < -Real.log ‖w‖ := by linarith [one_lt_exp_one]
  have hll_pos : 0 < Real.log (-Real.log ‖w‖) := Real.log_pos h1_neg
  have hm_ge : (1 : ℝ) ≤ 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
    linarith
  have hlog2m_nn : 0 ≤ Real.log (2 * (m : ℝ)) := Real.log_nonneg hm_ge
  have hwt : w ∈ e.target := htgt ▸ hw.1
  have hfw : f (e.symm w) = w ^ m := by
    rw [hpow (e.symm w) (e.map_target hwt), e.right_inv hwt]
  have hnorm_sq : ‖f (e.symm w)‖ ^ 2 = ‖w‖ ^ (2 * m) := by
    rw [hfw, norm_pow, ← pow_mul, mul_comm m 2]
  have hlog_sq : Real.log (‖f (e.symm w)‖ ^ 2) = (2 * (m : ℝ)) * Real.log ‖w‖ := by
    rw [hnorm_sq, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hu_eq : logLogU f (e.symm w) = Real.log (2 * (m : ℝ)) + Real.log (-Real.log ‖w‖) := by
    rw [logLogU_def, hlog_sq,
      show -(2 * (m : ℝ) * Real.log ‖w‖) = (2 * (m : ℝ)) * (-Real.log ‖w‖) by ring,
      Real.log_mul (by positivity) (by linarith)]
  exact ⟨hu_eq, h1_neg, hll_pos, hlog2m_nn, by linarith⟩

/-- Exact normal-form expression for `logLogUDeriv f (e.symm w)` away from `0` when
`f (e.symm w) = w^m`. -/
theorem logLogUDeriv_comp_symm_eq {f : ℂ → ℂ} {Ω : Set ℂ} {e : OpenPartialHomeomorph ℂ ℂ}
    {r₀ : ℝ} {m : ℕ} (hΩo : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hm : 0 < m)
    (heΩ : e.source ⊆ Ω) (htgt : e.target = Metric.ball 0 r₀)
    (hesa : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀ \ {0}) :
    logLogUDeriv f (e.symm w) = (2 * w * (Real.log ‖w‖ : ℂ) * deriv e.symm w)⁻¹ := by
  have hw0 : w ≠ 0 := hw.2
  have hwt : w ∈ e.target := htgt ▸ hw.1
  have hz_src : e.symm w ∈ e.source := e.map_target hwt
  have hfz : f (e.symm w) = w ^ m := by rw [hpow _ hz_src, e.right_inv hwt]
  have hfz_ne : f (e.symm w) ≠ 0 := by rw [hfz]; exact pow_ne_zero m hw0
  have hev : (f ∘ e.symm) =ᶠ[𝓝 w] fun y : ℂ ↦ y ^ m := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw.1] with y hy
    have hyt : y ∈ e.target := htgt ▸ hy
    simp only [Function.comp_apply, hpow _ (e.map_target hyt), e.right_inv hyt]
  have hcomp_deriv : deriv (f ∘ e.symm) w = (m : ℂ) * w ^ (m - 1) := by
    rw [hev.deriv_eq]
    simp
  have hd_prod : deriv f (e.symm w) * deriv e.symm w = (m : ℂ) * w ^ (m - 1) := by
    have h1 := ((hf.differentiableAt (hΩo.mem_nhds (heΩ hz_src))).hasDerivAt.comp w
      (hesa w hw.1).differentiableAt.hasDerivAt).deriv
    change deriv (f ∘ e.symm) w = _ at h1
    exact h1.symm.trans hcomp_deriv
  have hlog_sq : Real.log (‖f (e.symm w)‖ ^ 2) = 2 * (m : ℝ) * Real.log ‖w‖ := by
    rw [hfz, norm_pow, ← pow_mul, mul_comm m 2, Real.log_pow, Nat.cast_mul, Nat.cast_ofNat]
  have hpow_split : w ^ m = w * w ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ']
  rw [logLogUDeriv_of_ne_zero hfz_ne, hlog_sq, hfz, hpow_split]
  have hds_ne : deriv e.symm w ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hd_prod
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (pow_ne_zero _ hw0)) hd_prod.symm
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hw_pow_ne : w ^ (m - 1) ≠ 0 := pow_ne_zero _ hw0
  have hnum : deriv f (e.symm w) = (m : ℂ) * w ^ (m - 1) / deriv e.symm w :=
    eq_div_of_mul_eq hds_ne hd_prod
  rw [hnum]
  push_cast
  field_simp [hds_ne, hm_ne, hw0, hw_pow_ne]

/-- Norm of `logLogUDeriv f (e.symm w)` in local normal-form coordinates. -/
theorem norm_logLogUDeriv_comp_symm {f : ℂ → ℂ} {Ω : Set ℂ} {e : OpenPartialHomeomorph ℂ ℂ}
    {r₀ : ℝ} {m : ℕ} (hΩo : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) (hm : 0 < m)
    (heΩ : e.source ⊆ Ω) (htgt : e.target = Metric.ball 0 r₀)
    (hesa : AnalyticOnNhd ℂ e.symm (Metric.ball 0 r₀))
    (hpow : ∀ z ∈ e.source, f z = e z ^ m) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) r₀ \ {0}) :
    ‖logLogUDeriv f (e.symm w)‖ = (2 * ‖w‖ * |Real.log ‖w‖| * ‖deriv e.symm w‖)⁻¹ := by
  rw [logLogUDeriv_comp_symm_eq hΩo hf hm heΩ htgt hesa hpow hw, norm_inv]
  congr 1
  simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

end LocalNormalFormCoordinates

section LocalIntegrability

/-- Local `Lᵖ` membership of `logLogU f` for every `p ≠ ⊤`. -/
theorem logLogU_memLpLoc {f : ℂ → ℂ} {Ω : Set ℂ} {p : ℝ≥0∞} (hp : p ≠ ⊤)
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ Ω, f z ≠ 0) (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc p Ω (logLogU f) := by
  rw [TauCeti.memLpLoc_iff_locally]
  intro x hxΩ
  by_cases hfx : f x ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩo.mem_nhds hxΩ)
      ((hf.continuousOn.continuousAt (hΩo.mem_nhds hxΩ)).eventually_ne hfx))
    refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    exact (logLogU_contDiffOn_of_ne_zero (n := 1) Metric.isOpen_ball
      (hf.mono fun _ hw ↦ (hbr hw).1) (fun _ hw ↦ (hbr hw).2)
      (fun w hw ↦ hbd w (hbr hw).1)).continuousOn.memLpLoc
  · push Not at hfx
    obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hxΩ)
    have hcb_sub : Metric.closedBall x (r_cmp / 2) ⊆ Ω := fun z hz ↦
      hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
    obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
      (isCompact_closedBall x (r_cmp / 2)) hcb_sub
    obtain ⟨hm_pos, hntop⟩ := hord x hxΩ hfx
    obtain ⟨r₀, e, hr₀_pos, hr₀_exp, hx_src, _, he_sub, he_tgt, _, hesa, hpow, huniq, _,
        ⟨c₁, c₂, hc₁, _, _, hds_bd⟩, _, _⟩ :=
      exists_local_normalForm_ball hΩo hf hxΩ hfx hm_pos hntop (hΩo.mem_nhds hxΩ)
    refine ⟨e.source, nhdsWithin_le_nhds (e.open_source.mem_nhds hx_src), ?_⟩
    have hu_cont_punc : ContinuousOn (logLogU f) (e.source \ {x}) :=
      (logLogU_contDiffOn_of_ne_zero (n := 1) (e.open_source.sdiff isClosed_singleton)
        (hf.mono (sdiff_subset.trans he_sub)) (fun z hz h0 ↦ hz.2 ((huniq z hz.1).mp h0))
        (fun z hz ↦ hbd z (he_sub hz.1))).continuousOn
    have hvol_eq : volume.restrict e.source = volume.restrict (e.source \ {x}) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hz
      by_cases hzs : z ∈ e.source <;> simp [hzs, show z ≠ x from hz]
    have haes : AEStronglyMeasurable (logLogU f) (volume.restrict e.source) := by
      rw [hvol_eq]
      exact hu_cont_punc.aestronglyMeasurable
        (e.open_source.sdiff isClosed_singleton).measurableSet
    have hmem_src : MemLp (logLogU f) p (volume.restrict e.source) := by
      by_cases hp0 : p = 0
      · subst hp0; exact memLp_zero_iff_aestronglyMeasurable.mpr haes
      · rw [← integrable_norm_rpow_iff haes hp0 hp]
        let q : ℝ := p.toReal
        have hq_pos : 0 < q := ENNReal.toReal_pos hp0 hp
        let m : ℕ := analyticOrderNatAt f x
        have he_img : e.symm '' Metric.ball 0 r₀ = e.source := by
          rw [← he_tgt]; exact e.symm_image_target_eq_source
        rw [← IntegrableOn, ← he_img, TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
          (fun w hw ↦ (hesa w hw).differentiableAt) Metric.isOpen_ball.measurableSet
          (e.symm.injOn.mono (he_tgt ▸ Subset.rfl))]
        have hrad : IntegrableOn (fun w : ℂ ↦ |Real.log (-Real.log ‖w‖)| ^ q)
            (Metric.ball (0 : ℂ) r₀) := by
          rw [integrableOn_ball_radial_iff (g := fun r : ℝ ↦ |Real.log (-Real.log r)| ^ q)
            ((continuous_abs.measurable.comp
              (Real.measurable_log.comp (measurable_neg.comp Real.measurable_log))).pow_const q)]
          exact integrableOn_Ioo_mul_rpow_abs_log_log hr₀_pos
            (hr₀_exp.trans exp_neg_exp_one_lt_exp_neg_one) hq_pos.le
        have hfin_ball : volume (Metric.ball (0 : ℂ) r₀) < ⊤ := by
          rw [Complex.volume_ball]; finiteness
        have hmaj : IntegrableOn (fun w : ℂ ↦
            c₂ ^ 2 * 2 ^ q * (|Real.log (2 * (m : ℝ))| ^ q + |Real.log (-Real.log ‖w‖)| ^ q))
            (Metric.ball (0 : ℂ) r₀) :=
          ((integrableOn_const (hs := hfin_ball.ne)).add hrad).const_mul _
        have haes_w : AEStronglyMeasurable
            (fun w ↦ ‖deriv e.symm w‖ ^ 2 • ‖logLogU f (e.symm w)‖ ^ q)
            (volume.restrict (Metric.ball 0 r₀)) := by
          have hvol_w : volume.restrict (Metric.ball (0 : ℂ) r₀) =
              volume.restrict (Metric.ball (0 : ℂ) r₀ \ {0}) := by
            refine Measure.restrict_congr_set ?_
            filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
            by_cases hwb : w ∈ Metric.ball (0 : ℂ) r₀ <;> simp [hwb, show w ≠ 0 from hw]
          rw [hvol_w]
          have hcont_d : ContinuousOn (fun w ↦ ‖deriv e.symm w‖ ^ 2)
              (Metric.ball (0 : ℂ) r₀ \ {0}) :=
            ((hesa.deriv.continuousOn.mono sdiff_subset).norm).pow 2
          have hcont_u : ContinuousOn (fun w ↦ ‖logLogU f (e.symm w)‖ ^ q)
              (Metric.ball (0 : ℂ) r₀ \ {0}) := by
            intro w hw
            have hw_src : e.symm w ∈ e.source \ {x} := by
              have hwt : w ∈ e.target := he_tgt ▸ hw.1
              refine ⟨e.map_target hwt, fun heq ↦ hw.2 ?_⟩
              have h1 := congrArg e heq
              simpa [e.right_inv hwt, ‹e x = 0›] using h1
            have hc1 : ContinuousAt (fun y ↦ ‖logLogU f y‖) (e.symm w) :=
              (hu_cont_punc.continuousAt
                ((e.open_source.sdiff isClosed_singleton).mem_nhds hw_src)).norm
            have hc2 : ContinuousAt (fun y ↦ ‖logLogU f y‖ ^ q) (e.symm w) :=
              hc1.rpow_const (Or.inr hq_pos.le)
            exact (hc2.comp ((hesa w hw.1).continuousAt)).continuousWithinAt
          exact (hcont_d.smul hcont_u).aestronglyMeasurable
            (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
        refine hmaj.mono' haes_w ?_
        rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
        have hw_punc : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hwb, hw0⟩
        obtain ⟨hu_eq, _, hll_pos, hlog2m_nn, hu_pos⟩ :=
          logLogU_comp_symm_eq hm_pos hr₀_exp.le he_tgt hpow hw_punc
        have hsum_bd : ‖logLogU f (e.symm w)‖ ^ q ≤
            2 ^ q * (|Real.log (2 * (m : ℝ))| ^ q + |Real.log (-Real.log ‖w‖)| ^ q) := by
          rw [Real.norm_of_nonneg hu_pos.le, hu_eq]
          let A : ℝ := Real.log (2 * (m : ℝ))
          let B : ℝ := Real.log (-Real.log ‖w‖)
          have hle_max : A + B ≤ 2 * max A B := by linarith [le_max_left A B, le_max_right A B]
          have hpow1 : (A + B) ^ q ≤ (2 * max A B) ^ q :=
            Real.rpow_le_rpow (add_nonneg hlog2m_nn hll_pos.le) hle_max hq_pos.le
          have hpow2 : (max A B) ^ q ≤ |A| ^ q + |B| ^ q := by
            rcases le_total A B with hab | hba
            · rw [max_eq_right hab, abs_of_nonneg hll_pos.le]
              linarith [Real.rpow_nonneg (abs_nonneg A) q]
            · rw [max_eq_left hba, abs_of_nonneg hlog2m_nn]
              linarith [Real.rpow_nonneg (abs_nonneg B) q]
          calc (A + B) ^ q ≤ (2 * max A B) ^ q := hpow1
            _ = 2 ^ q * (max A B) ^ q := Real.mul_rpow (by norm_num) (le_max_of_le_left hlog2m_nn)
            _ ≤ 2 ^ q * (|A| ^ q + |B| ^ q) := mul_le_mul_of_nonneg_left hpow2 (by positivity)
        have hder_le : ‖deriv e.symm w‖ ^ 2 ≤ c₂ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hds_bd w hwb).2 2
        rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
        calc ‖deriv e.symm w‖ ^ 2 * ‖logLogU f (e.symm w)‖ ^ q
            ≤ c₂ ^ 2 * (2 ^ q * (|Real.log (2 * (m : ℝ))| ^ q + |Real.log (-Real.log ‖w‖)| ^ q)) :=
              mul_le_mul hder_le hsum_bd (by positivity) (by positivity)
          _ = c₂ ^ 2 * 2 ^ q * (|Real.log (2 * (m : ℝ))| ^ q + |Real.log (-Real.log ‖w‖)| ^ q) :=
              by ring
    exact TauCeti.memLpLoc_iff.2 fun K hK _ ↦
      hmem_src.mono_measure (Measure.restrict_mono hK le_rfl)

/-- Local `L²` integrability of `logLogUDeriv f = f' / (f log|f|²)` (extended by `0` on `Z(f)`). -/
theorem logLogUDeriv_memLpLoc_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemLpLoc 2 Ω (logLogUDeriv f) := by
  rw [TauCeti.memLpLoc_iff_locally]
  intro x hxΩ
  have hcont_on : ∀ V : Set ℂ, IsOpen V → V ⊆ Ω → (∀ z ∈ V, f z ≠ 0) →
      ContinuousOn (logLogUDeriv f) V := fun V hVo hVΩ hnz ↦ by
    have hfa := hf.analyticOnNhd hΩo
    have hcont_f : ContinuousOn f V := hf.continuousOn.mono hVΩ
    have hcont_df : ContinuousOn (deriv f) V := (hfa.deriv.continuousOn).mono hVΩ
    have hcont_log : ContinuousOn (fun z ↦ (Real.log (‖f z‖ ^ 2) : ℂ)) V :=
      Complex.continuous_ofReal.comp_continuousOn
        (((hcont_f.norm.pow 2).log fun z hz ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz z hz))))
    refine (hcont_df.div (hcont_f.mul hcont_log) fun z hz ↦ mul_ne_zero (hnz z hz)
      (Complex.ofReal_ne_zero.mpr (log_norm_sq_ne_zero (hnz z hz) (hbd z (hVΩ hz))))).congr
        fun z hz ↦ ?_
    simp only [Pi.div_apply, Pi.mul_apply]
    exact logLogUDeriv_of_ne_zero (hnz z hz)
  by_cases hfx : f x ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (hΩo.mem_nhds hxΩ)
      ((hf.continuousOn.continuousAt (hΩo.mem_nhds hxΩ)).eventually_ne hfx))
    refine ⟨Metric.ball x r, nhdsWithin_le_nhds (Metric.ball_mem_nhds x hr), ?_⟩
    exact (hcont_on _ Metric.isOpen_ball (fun _ hw ↦ (hbr hw).1)
      (fun _ hw ↦ (hbr hw).2)).memLpLoc
  · push Not at hfx
    obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (hΩo.mem_nhds hxΩ)
    have hcb_sub : Metric.closedBall x (r_cmp / 2) ⊆ Ω := fun z hz ↦
      hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hr_cmp)))
    obtain ⟨_, hord⟩ := finite_zeros_of_isCompact hΩo hΩc hf hf_nz
      (isCompact_closedBall x (r_cmp / 2)) hcb_sub
    obtain ⟨hm_pos, hntop⟩ := hord x hxΩ hfx
    obtain ⟨r₀, e, hr₀_pos, hr₀_exp, hx_src, _, he_sub, he_tgt, _, hesa, hpow, huniq,
        _, _, _, _⟩ :=
      exists_local_normalForm_ball hΩo hf hxΩ hfx hm_pos hntop (hΩo.mem_nhds hxΩ)
    refine ⟨e.source, nhdsWithin_le_nhds (e.open_source.mem_nhds hx_src), ?_⟩
    have hcont_punc : ContinuousOn (logLogUDeriv f) (e.source \ {x}) :=
      hcont_on _ (e.open_source.sdiff isClosed_singleton) (sdiff_subset.trans he_sub)
        fun z hz h0 ↦ hz.2 ((huniq z hz.1).mp h0)
    have hvol_eq : volume.restrict e.source = volume.restrict (e.source \ {x}) := by
      refine Measure.restrict_congr_set ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x)] with z hz
      by_cases hzs : z ∈ e.source <;> simp [hzs, show z ≠ x from hz]
    have haes : AEStronglyMeasurable (logLogUDeriv f) (volume.restrict e.source) := by
      rw [hvol_eq]
      exact hcont_punc.aestronglyMeasurable
        (e.open_source.sdiff isClosed_singleton).measurableSet
    have hmem_src : MemLp (logLogUDeriv f) 2 (volume.restrict e.source) := by
      rw [memLp_two_iff_integrable_sq_norm haes]
      have he_img : e.symm '' Metric.ball 0 r₀ = e.source := by
        rw [← he_tgt]; exact e.symm_image_target_eq_source
      rw [← IntegrableOn, ← he_img,
        TauCeti.integrableOn_image_iff_integrableOn_norm_deriv_sq_smul
          (fun w hw ↦ (hesa w hw).differentiableAt) Metric.isOpen_ball.measurableSet
          (e.symm.injOn.mono (he_tgt ▸ Subset.rfl))]
      have hr_int : IntegrableOn (fun w : ℂ ↦ (4 * ‖w‖ ^ 2 * (Real.log ‖w‖) ^ 2)⁻¹)
          (Metric.ball (0 : ℂ) r₀) := by
        have hmeas : Measurable (fun r : ℝ ↦ (4 * r ^ 2 * (Real.log r) ^ 2)⁻¹) :=
          (((measurable_const.mul (measurable_id.pow_const 2)).mul
            (Real.measurable_log.pow_const 2))).inv
        rw [integrableOn_ball_radial_iff hmeas]
        have heq_r : EqOn (fun r : ℝ ↦ r * (4 * r ^ 2 * (Real.log r) ^ 2)⁻¹)
            (fun r : ℝ ↦ (4 : ℝ)⁻¹ * (r * (Real.log r) ^ 2)⁻¹) (Ioo 0 r₀) := fun r hr ↦ by
          have hr_ne : r ≠ 0 := hr.1.ne'; field_simp [hr_ne]
        refine IntegrableOn.congr_fun ((integrableOn_Ioo_inv_mul_log_sq hr₀_pos
          (hr₀_exp.trans (exp_neg_exp_one_lt_exp_neg_one.trans exp_neg_one_lt_one))).const_mul
            (4 : ℝ)⁻¹) (fun r hr ↦ (heq_r hr).symm) measurableSet_Ioo
      have hvol_w : volume.restrict (Metric.ball (0 : ℂ) r₀) =
          volume.restrict (Metric.ball (0 : ℂ) r₀ \ {0}) := by
        refine Measure.restrict_congr_set ?_
        filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw
        by_cases hwb : w ∈ Metric.ball (0 : ℂ) r₀ <;> simp [hwb, show w ≠ 0 from hw]
      have haes_w : AEStronglyMeasurable
          (fun w ↦ ‖deriv e.symm w‖ ^ 2 • ‖logLogUDeriv f (e.symm w)‖ ^ 2)
          (volume.restrict (Metric.ball 0 r₀)) := by
        rw [hvol_w]
        have hcont_d : ContinuousOn (fun w ↦ ‖deriv e.symm w‖ ^ 2)
            (Metric.ball (0 : ℂ) r₀ \ {0}) :=
          ((hesa.deriv.continuousOn.mono sdiff_subset).norm).pow 2
        have hcont_u : ContinuousOn (fun w ↦ ‖logLogUDeriv f (e.symm w)‖ ^ 2)
            (Metric.ball (0 : ℂ) r₀ \ {0}) := by
          intro w hw
          have hw_src : e.symm w ∈ e.source \ {x} := by
            have hwt : w ∈ e.target := he_tgt ▸ hw.1
            refine ⟨e.map_target hwt, fun heq ↦ hw.2 ?_⟩
            simpa [e.right_inv hwt, ‹e x = 0›] using congrArg e heq
          have hc : ContinuousAt (fun y ↦ ‖logLogUDeriv f y‖ ^ 2) (e.symm w) :=
            ((hcont_punc.continuousAt
              ((e.open_source.sdiff isClosed_singleton).mem_nhds hw_src)).norm).pow 2
          exact (hc.comp (hesa w hw.1).continuousAt).continuousWithinAt
        exact (hcont_d.smul hcont_u).aestronglyMeasurable
          (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
      refine hr_int.mono' haes_w ?_
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with w hw0 hwb
      have hw_punc : w ∈ Metric.ball (0 : ℂ) r₀ \ {0} := ⟨hwb, hw0⟩
      rw [norm_logLogUDeriv_comp_symm hΩo hf hm_pos he_sub he_tgt hesa hpow hw_punc,
        smul_eq_mul, Real.norm_of_nonneg (by positivity)]
      have hds_ne : deriv e.symm w ≠ 0 := by
        have hwt : w ∈ e.target := he_tgt ▸ hwb
        have hfd : deriv f (e.symm w) * deriv e.symm w =
            (analyticOrderNatAt f x : ℂ) * w ^ (analyticOrderNatAt f x - 1) := by
          have hev : (f ∘ e.symm) =ᶠ[𝓝 w] fun y : ℂ ↦ y ^ analyticOrderNatAt f x := by
            filter_upwards [Metric.isOpen_ball.mem_nhds hwb] with y hy
            have hyt : y ∈ e.target := he_tgt ▸ hy
            simp only [Function.comp_apply, hpow _ (e.map_target hyt), e.right_inv hyt]
          have h1 := ((hf.differentiableAt
            (hΩo.mem_nhds (he_sub (e.map_target hwt)))).hasDerivAt.comp
              w (hesa w hwb).differentiableAt.hasDerivAt).deriv
          change deriv (f ∘ e.symm) w = _ at h1
          rw [hev.deriv_eq] at h1
          simpa using h1.symm
        intro h0; rw [h0, mul_zero] at hfd
        exact (mul_ne_zero (Nat.cast_ne_zero.mpr hm_pos.ne') (pow_ne_zero _ hw0)) hfd.symm
      have hnds_ne : ‖deriv e.symm w‖ ≠ 0 := norm_ne_zero_iff.mpr hds_ne
      rw [inv_pow, mul_pow, mul_pow, mul_pow, sq_abs]
      field_simp [hnds_ne]
      norm_num
    exact TauCeti.memLpLoc_iff.2 fun K hK _ ↦
      hmem_src.mono_measure (Measure.restrict_mono hK le_rfl)

end LocalIntegrability

section WeakDerivativeAndLemma32

/-- Continuous `ℝ`-linear map `w ↦ 2 • (w.re • reCLM - w.im • imCLM)` mapping `∂_z u` to the real
Fréchet derivative `fderiv ℝ u` for real-valued `u`. -/
def realFDerivOfWirtingerCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℝ) :=
  (2 : ℝ) • ((Complex.reCLM.smulRight Complex.reCLM) - (Complex.imCLM.smulRight Complex.imCLM))

theorem realFDerivOfWirtingerCLM_def :
    realFDerivOfWirtingerCLM =
      (2 : ℝ) • ((Complex.reCLM.smulRight Complex.reCLM) -
        (Complex.imCLM.smulRight Complex.imCLM)) := by rfl

@[simp]
theorem realFDerivOfWirtingerCLM_apply (w : ℂ) :
    realFDerivOfWirtingerCLM w =
      2 • ((star w).re • Complex.reCLM + (star w).im • Complex.imCLM) := by
  ext v
  simp [realFDerivOfWirtingerCLM, two_smul, sub_eq_add_neg]

/-- Distributional `∂_z̄ u = star (∂_z u)` on `Ω` for `u = log(-log|f|²)` (using Lemma 3.1 across
each isolated zero). -/
theorem hasWeakConjWirtingerDerivOn_logLogU {f : ℂ → ℂ} {Ω : Opens ℂ}
    (hΩc : IsPreconnected (Ω : Set ℂ)) (hf : DifferentiableOn ℂ f Ω)
    (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0) (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    TauCeti.HasWeakConjWirtingerDerivOn volume Ω
      (fun z ↦ (logLogU f z : ℂ)) (fun z ↦ star (logLogUDeriv f z)) := by
  rw [hasWeakConjWirtingerDerivOn_iff_locally]
  intro z hzΩ
  have hfan := hf.analyticOnNhd Ω.isOpen
  by_cases hfz : f z ≠ 0
  · obtain ⟨r, hr, hbr⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (Ω.isOpen.mem_nhds hzΩ)
      ((hf.continuousOn.continuousAt (Ω.isOpen.mem_nhds hzΩ)).eventually_ne hfz))
    let V : Opens ℂ := ⟨Metric.ball z r, Metric.isOpen_ball⟩
    refine ⟨V, Metric.mem_ball_self hr, ?_⟩
    have hu_cd : ContDiffOn ℝ 1 (fun w ↦ (logLogU f w : ℂ)) V :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (logLogU_contDiffOn_of_ne_zero (n := 1) V.isOpen (hf.mono fun _ hw ↦ (hbr hw).1)
          (fun _ hw ↦ (hbr hw).2) (fun _ hw ↦ hbd _ (hbr hw).1))
    refine (TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn hu_cd).congr_ae_deriv ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' V.isOpen.measurableSet]
    exact Eventually.of_forall fun w hw ↦
      conjWirtingerDeriv_logLogU_of_ne_zero (hfan w (hbr hw).1) (hbr hw).2 (hbd w (hbr hw).1)
  · push Not at hfz
    obtain ⟨r_cmp, hr_cmp, hcb_Ω⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hzΩ)
    let r₁ := r_cmp / 2
    have hr₁ : 0 < r₁ := half_pos hr_cmp
    have hcb₁ : Metric.closedBall z r₁ ⊆ Ω := fun w hw ↦
      hcb_Ω (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hw).trans_lt (half_lt_self hr_cmp)))
    obtain ⟨hfin, _⟩ := finite_zeros_of_isCompact Ω.isOpen hΩc hf hf_nz
      (isCompact_closedBall z r₁) hcb₁
    let S : Finset ℂ := hfin.toFinset.erase z
    let R : ℝ := if hS : S.Nonempty then min r₁ ((S.inf' hS fun w ↦ dist w z) / 2) else r₁
    have hR_pos : 0 < R := by
      dsimp only [R]; split_ifs with hS
      · refine lt_min hr₁ (half_pos ?_)
        rw [Finset.lt_inf'_iff]; intro w hw
        exact dist_pos.mpr (Finset.mem_erase.mp hw).1
      · exact hr₁
    have hR_le : R ≤ r₁ := by
      dsimp only [R]; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    have hcb_R : Metric.closedBall z R ⊆ Ω :=
      (Metric.closedBall_subset_closedBall hR_le).trans hcb₁
    have huniq : ∀ w ∈ Metric.ball z R, f w = 0 → w = z := fun w hw hfw ↦ by
      by_contra hne
      have hw1 : w ∈ Metric.closedBall z r₁ :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball hR_le hw)
      have hwS : w ∈ S := Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨hw1, hfw⟩⟩
      have hS_ne : S.Nonempty := ⟨w, hwS⟩
      have hdist : dist w z < R := Metric.mem_ball.mp hw
      have hR_le_half : R ≤ (S.inf' hS_ne fun y ↦ dist y z) / 2 := by
        dsimp only [R]; simp only [hS_ne, ↓reduceDIte]; exact min_le_right _ _
      have hinf_le : S.inf' hS_ne (fun y ↦ dist y z) ≤ dist w z :=
        Finset.inf'_le (fun y ↦ dist y z) hwS
      linarith [dist_pos.mpr hne]
    let B : Opens ℂ := ⟨Metric.ball z R, Metric.isOpen_ball⟩
    let B₀ : Opens ℂ := ⟨Metric.ball z R \ {z}, Metric.isOpen_ball.sdiff isClosed_singleton⟩
    have hw_punc : TauCeti.HasWeakConjWirtingerDerivOn volume B₀
        (fun w ↦ (logLogU f w : ℂ)) (fun w ↦ star (logLogUDeriv f w)) := by
      rw [hasWeakConjWirtingerDerivOn_iff_locally]
      intro y hy
      have hfy : f y ≠ 0 := fun h0 ↦ hy.2 (huniq y hy.1 h0)
      obtain ⟨r', hr', hbr'⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (B₀.isOpen.mem_nhds hy)
        ((hf.continuousOn.continuousAt
          (Ω.isOpen.mem_nhds (hcb_R (ball_subset_closedBall hy.1)))).eventually_ne hfy))
      let W : Opens ℂ := ⟨Metric.ball y r', Metric.isOpen_ball⟩
      refine ⟨W, Metric.mem_ball_self hr', ?_⟩
      have hW_Ω : (W : Set ℂ) ⊆ Ω := fun w hw ↦
        hcb_R (ball_subset_closedBall ((hbr' hw).1.1))
      have hu_cd : ContDiffOn ℝ 1 (fun w ↦ (logLogU f w : ℂ)) W :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn
          (logLogU_contDiffOn_of_ne_zero (n := 1) W.isOpen (hf.mono hW_Ω)
            (fun _ hw ↦ (hbr' hw).2) (fun _ hw ↦ hbd _ (hW_Ω hw)))
      refine (TauCeti.hasWeakConjWirtingerDerivOn_of_contDiffOn hu_cd).congr_ae_deriv ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' W.isOpen.measurableSet]
      exact Eventually.of_forall fun w hw ↦
        conjWirtingerDeriv_logLogU_of_ne_zero (hfan w (hW_Ω hw)) (hbr' hw).2 (hbd w (hW_Ω hw))
    have hu_mem : MemLp (fun w ↦ (logLogU f w : ℂ)) 2 (volume.restrict (Metric.ball z R)) := by
      have h_u := ((logLogU_memLpLoc (p := 2) ENNReal.ofNat_ne_top
        Ω.isOpen hΩc hf hf_nz hbd).clm_comp Complex.ofRealCLM)
      exact (TauCeti.memLpLoc_iff.1 h_u (Metric.closedBall z R) hcb_R
        (isCompact_closedBall z R)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
    have hdu_int : IntegrableOn (fun w ↦ star (logLogUDeriv f w)) (Metric.ball z R) := by
      have h_du := ((logLogUDeriv_memLpLoc_two Ω.isOpen hΩc hf hf_nz hbd).mono_exponent
        one_le_two).clm_comp Complex.conjCLE.toContinuousLinearMap
      exact memLp_one_iff_integrable.mp ((TauCeti.memLpLoc_iff.1 h_du (Metric.closedBall z R)
        hcb_R (isCompact_closedBall z R)).mono_measure
        (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl))
    exact ⟨B, Metric.mem_ball_self hR_pos,
      hasWeakConjWirtingerDerivOn_ball_of_punctured_of_memLp hR_pos hu_mem hdu_int hw_punc⟩

/-- Explicit distributional Fréchet derivative `realFDerivOfWirtingerCLM ∘ logLogUDeriv f` of
`u = log(-log|f|²)` on `Ω`. -/
theorem hasWeakFDerivOn_logLogU {f : ℂ → ℂ} {Ω : Opens ℂ} (hΩc : IsPreconnected (Ω : Set ℂ))
    (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ (Ω : Set ℂ), f z ≠ 0)
    (hbd : ∀ z ∈ (Ω : Set ℂ), ‖f z‖ < 1 / 10) :
    TauCeti.HasWeakFDerivOn volume Ω (logLogU f)
      (fun z ↦ realFDerivOfWirtingerCLM (logLogUDeriv f z)) := by
  have hw := hasWeakFDerivOn_of_hasWeakConjWirtingerDerivOn_ofReal
    (hasWeakConjWirtingerDerivOn_logLogU hΩc hf hf_nz hbd)
  refine hw.congr_ae_deriv (Eventually.of_forall fun z ↦ ?_)
  exact (realFDerivOfWirtingerCLM_apply (logLogUDeriv f z)).symm

/-- **Lemma 3.2**: for a nonconstant holomorphic function `f` on a
domain `Ω ⊂ ℂ` with `‖f‖ < 1 / 10`, `u = log(-log|f|²) ∈ W^{1,2}_{loc}(Ω)`. -/
theorem lemma_logLogU_memWkpLoc_two {f : ℂ → ℂ} {Ω : Set ℂ} (hΩo : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (hf : DifferentiableOn ℂ f Ω) (hf_nz : ∃ z ∈ Ω, f z ≠ 0)
    (hbd : ∀ z ∈ Ω, ‖f z‖ < 1 / 10) :
    TauCeti.MemWkpLoc 2 Ω 1 (logLogU f) := by
  let Ω₀ : Opens ℂ := ⟨Ω, hΩo⟩
  change TauCeti.MemWkpLoc 2 (Ω₀ : Set ℂ) 1 (logLogU f)
  rw [TauCeti.memWkpLoc_succ_iff_of_isOpen]
  refine ⟨logLogU_memLpLoc ENNReal.ofNat_ne_top hΩo hΩc hf hf_nz hbd,
    fun z ↦ realFDerivOfWirtingerCLM (logLogUDeriv f z),
    hasWeakFDerivOn_logLogU hΩc hf hf_nz hbd, TauCeti.memWkpLoc_zero_iff.mpr ?_⟩
  exact (logLogUDeriv_memLpLoc_two hΩo hΩc hf hf_nz hbd).clm_comp realFDerivOfWirtingerCLM

end WeakDerivativeAndLemma32

end Papers.arxiv_2609_02601
