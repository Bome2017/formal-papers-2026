module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Kammerer, "Depth profile of
   depth-weighted trees with bounded weights", arXiv:2607.05366,
   https://arxiv.org/abs/2607.05366. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05366.HarmonicMoments

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Off-Axis Martingale Concentration and Characteristic Function Tail Bounds

This module completes Section 3.3 ("Concentration") of Emmanuel Kammerer (`arXiv:2607.05366v1`),
proving under standard Lean axioms:

1. **Lemma 3.12 (label `lemme controle uniforme martingale queue`)**: for every closed segment
   $[b_1, b_2] \subset (-\infty, 1)$ and every $a \in (0, \pi)$, there exists $\varepsilon > 0$
   such that almost surely
   $$\sup_{\beta \in [b_1, b_2],\, u \in [a, \pi]}
     e^{-(1 - \cos u) e^\beta \mathrm{h}_n} \|M_n(\beta + i u) - M_{n_0}(\beta + i u)\|
     = O(n^{-\varepsilon}).$$
2. **Lemma 3.8 (label `lemme controle queue integrale`)**: for every compact subset
   $K \subset (-\infty, 1)$ and $a \in (0, \pi)$ (as well as arbitrary $a > 0$ over $[a, \pi]$),
   there exists $\varepsilon > 0$ such that almost surely
   $$\sup_{\beta \in K} e^{-e^\beta \mathrm{h}_n}
     \int_a^\pi \|\mathcal{L}_n(\beta + i u)\| \, du = O(n^{-\varepsilon}).$$

## Main declarations

* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_martingale_tail_sub_baseStep_bigO`:
  Lemma 3.12.
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_profileLaplace_tail_sup_bigO`:
  pointwise off-axis tail decay of $e^{-e^\beta \mathrm{h}_n} \|\mathcal{L}_n(\beta + i u)\|$.
* `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_profileLaplace_tail_integral_bigO`,
  `Papers.arxiv_2607_05366.IsDepthWeightedTreeProcess.ae_profileLaplace_tail_setIntegral_bigO`:
  Lemma 3.8 (interval-integral form for $a \in (0, \pi)$ and set-integral form for all $a > 0$).

## Source correspondence

* Section 3.3, Lemma 3.12 (`depth_weighted_trees.tex`,
  label `lemme controle uniforme martingale queue`, lines 774–834):
  `ae_martingale_tail_sub_baseStep_bigO`.
* Section 3.3, Lemma 3.8 (`depth_weighted_trees.tex`, label `lemme controle queue integrale`,
  lines 688–695 and 836–866): `ae_profileLaplace_tail_integral_bigO`,
  `ae_profileLaplace_tail_setIntegral_bigO`.
-/

public section

namespace Papers.arxiv_2607_05366

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Trigonometric, Young-inequality, and exponent-gap helper lemmas -/

private lemma cexp_re_eq_exp_re_mul_cos_im (z : ℂ) :
    (Complex.exp z).re = Real.exp z.re * Real.cos z.im := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

private lemma cos_le_cos_half_and_lt_one {a u : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hu : u ∈ Set.Icc (a / 2) (3 * Real.pi / 2)) :
    Real.cos u ≤ Real.cos (a / 2) ∧ Real.cos (a / 2) < 1 := by
  have hlt1 : Real.cos (a / 2) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩ (half_pos ha.1)
  refine ⟨?_, hlt1⟩
  rcases le_or_gt u Real.pi with hle_pi | hgt_pi
  · exact Real.strictAntiOn_cos.antitoneOn ⟨by linarith [ha.1], by linarith [ha.1, ha.2]⟩
      ⟨by linarith [ha.1, hu.1], hle_pi⟩ hu.1
  · have hcos_nn : 0 ≤ Real.cos (u - Real.pi) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hu.2]⟩
    have hcos_pos : 0 < Real.cos (a / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ha.1, Real.pi_pos], by linarith [ha.1, ha.2]⟩
    have hcos_u : Real.cos u = -Real.cos (u - Real.pi) := by
      conv_lhs => rw [show u = (u - Real.pi) + Real.pi by ring]
      exact Real.cos_add_pi (u - Real.pi)
    linarith

private lemma young_ineq_conjugate {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hq : 1 < q) :
    a * b ≤ (1 / q) * a ^ q + (1 - 1 / q) * b ^ (1 / (1 - 1 / q)) := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let w₁ : ℝ := 1 / q
  let w₂ : ℝ := 1 - 1 / q
  have hw₁ : 0 < w₁ := one_div_pos.mpr hq_pos
  have hw₂ : 0 < w₂ := sub_pos.mpr ((div_lt_one hq_pos).mpr hq)
  rcases ha.eq_or_lt with rfl | ha_pos
  · rw [zero_mul, Real.zero_rpow hq_pos.ne', mul_zero, zero_add]; positivity
  · let u : ℝ := a ^ q
    let v : ℝ := b ^ (1 / w₂)
    have hu : 0 < u := Real.rpow_pos_of_pos ha_pos q
    have hv : 0 < v := Real.rpow_pos_of_pos hb (1 / w₂)
    let S : ℝ := w₁ * u + w₂ * v
    have hS : 0 < S := by positivity
    have hlog_le : ∀ {x : ℝ}, 0 < x → Real.log x ≤ x - 1 := fun {x} hx ↦ by
      have h := Real.add_one_le_exp (Real.log x)
      rw [Real.exp_log hx] at h; linarith
    have hlu := hlog_le (div_pos hu hS)
    have hlv := hlog_le (div_pos hv hS)
    have hsum_le : w₁ * Real.log (u / S) + w₂ * Real.log (v / S) ≤ 0 := by
      have hlin : w₁ * (u / S - 1) + w₂ * (v / S - 1) = 0 := by
        have hw12 : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
        calc w₁ * (u / S - 1) + w₂ * (v / S - 1)
            = (w₁ * u + w₂ * v) / S - (w₁ + w₂) := by ring
          _ = S / S - 1 := by rw [hw12]
          _ = 0 := by rw [div_self hS.ne', sub_self]
      nlinarith
    rw [Real.log_div hu.ne' hS.ne', Real.log_div hv.ne' hS.ne'] at hsum_le
    have hlog_ab : Real.log (a * b) ≤ Real.log S := by
      rw [Real.log_mul ha_pos.ne' hb.ne']
      have h1 : w₁ * Real.log u = Real.log a := by
        dsimp only [u, w₁]; rw [Real.log_rpow ha_pos]; field_simp [hq_pos.ne']
      have h2 : w₂ * Real.log v = Real.log b := by
        dsimp only [v]; rw [Real.log_rpow hb]; field_simp [hw₂.ne']
      have hw12 : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
      linarith
    exact (Real.log_le_log_iff (mul_pos ha_pos hb) hS).mp hlog_ab

private lemma gap_martingaleDelta_on_strip {b_lo b_hi p ε : ℝ}
    (hb_hi_ge : 1 / 2 ≤ b_hi) (hb_hi_lt1 : b_hi < 1)
    (hε_le : ε ≤ (1 - b_hi) / 2)
    (hp_gt1 : 1 < p) (hp_sub : p - 1 ≤ (1 - (1 + b_hi) / 2) / 4)
    {z : ℂ} (hz_re : z.re ∈ Set.Icc b_lo b_hi) :
    let θ_max : ℝ := (1 + b_hi) / 2
    (p - 1) * ((1 - θ_max) / 2) * Real.exp b_lo ≤
      p * (1 - Real.cos z.im) * Real.exp z.re - martingaleDelta p ε z := by
  intro θ_max
  have hθ_max_ge : 3 / 4 ≤ θ_max := by dsimp only [θ_max]; linarith
  have hθ_max_lt1 : θ_max < 1 := by dsimp only [θ_max]; linarith
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp_gt1
  have hp1_le_half : p - 1 ≤ 1 / 2 := by linarith
  have hid : p * (1 - Real.cos z.im) * Real.exp z.re - martingaleDelta p ε z =
      (p - Real.exp ((p - 1) * (z.re + ε))) * Real.exp z.re := by
    rw [martingaleDelta_def, cexp_re_eq_exp_re_mul_cos_im,
      show p * z.re + (p - 1) * ε = z.re + (p - 1) * (z.re + ε) by ring,
      Real.exp_add]
    ring
  rw [hid]
  let θ : ℝ := z.re + ε
  have hθ_le : θ ≤ θ_max := by dsimp only [θ, θ_max]; linarith [hz_re.2, hε_le]
  have hfac_ge : (p - 1) * ((1 - θ_max) / 2) ≤ p - Real.exp ((p - 1) * θ) := by
    rcases le_or_gt θ 0 with hθ_np | hθ_pos
    · have hexp_le1 : Real.exp ((p - 1) * θ) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hp1_pos.le hθ_np)
      have hhalf_le1 : (1 - θ_max) / 2 ≤ 1 := by linarith
      nlinarith
    · let x : ℝ := (p - 1) * θ
      have hx_pos : 0 < x := mul_pos hp1_pos hθ_pos
      have hx_lt1 : x ≤ 1 / 2 := by
        have hθ_lt1 : θ < 1 := hθ_le.trans_lt hθ_max_lt1
        nlinarith
      have hexp_x : Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
        have h1 : Real.exp x ≤ 1 / (1 - x) := by
          have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
          exact (le_div_iff₀' (by linarith)).mpr (by linarith)
        have h2 : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith [sq_nonneg x]
        exact h1.trans h2
      have hx_le : x ≤ (p - 1) * θ_max := mul_le_mul_of_nonneg_left hθ_le hp1_pos.le
      have hx2_le : x ^ 2 ≤ (p - 1) ^ 2 := by
        have hx_le_p1 : x ≤ p - 1 := by
          have hθ_lt1 : θ ≤ 1 := hθ_le.trans hθ_max_lt1.le
          nlinarith
        exact pow_le_pow_left₀ hx_pos.le hx_le_p1 2
      have hsq_term : 2 * x ^ 2 ≤ (p - 1) * ((1 - θ_max) / 2) := by
        calc 2 * x ^ 2 ≤ 2 * (p - 1) ^ 2 := by linarith
          _ = (p - 1) * (2 * (p - 1)) := by ring
          _ ≤ (p - 1) * ((1 - θ_max) / 2) :=
              mul_le_mul_of_nonneg_left (by dsimp only [θ_max] at hp_sub ⊢; linarith) hp1_pos.le
      change (p - 1) * ((1 - θ_max) / 2) ≤ p - Real.exp x
      linarith
  exact (mul_le_mul_of_nonneg_right hfac_ge (Real.exp_pos b_lo).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hz_re.1)
      ((mul_nonneg hp1_pos.le (div_nonneg (sub_nonneg.mpr hθ_max_lt1.le) zero_le_two)).trans
        hfac_ge))

/-! ### Section 3.3: Lemma 3.12 and Lemma 3.8 -/

namespace IsDepthWeightedTreeProcess

section TailConcentration

variable {f : ℕ → ℝ} {c : ℝ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {T : (k : ℕ) → Ω → RecursiveTree k}

/-- Lemma 3.12 (label `lemme controle uniforme martingale queue`): for every closed segment
$[b_1, b_2] \subset (-\infty, 1)$ and $a \in (0, \pi)$, there exists $\varepsilon > 0$ such that
almost surely,
$$\sup_{\beta \in [b_1, b_2],\, u \in [a, \pi]}
  e^{-(1 - \cos u) e^\beta \mathrm{h}_n} \|M_n(\beta + i u) - M_{n_0}(\beta + i u)\|
  = O(n^{-\varepsilon}).$$ -/
theorem ae_martingale_tail_sub_baseStep_bigO (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {b₁ b₂ a : ℝ} (hb₁₂ : b₁ ≤ b₂) (hb₂ : b₂ < 1) (ha : a ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c,
      ∀ β ∈ Set.Icc b₁ b₂, ∀ u ∈ Set.Icc a Real.pi,
        Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
          ‖profileMartingale f c T n ω ((β : ℂ) + Complex.I * (u : ℂ)) -
            profileMartingale f c T (baseStep c) ω ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤
          C * (n : ℝ) ^ (-ε) := by
  let b_lo : ℝ := min b₁ 0 - 1
  let b_hi : ℝ := (1 + max b₂ 0) / 2
  have hb_lo_lt : b_lo < b₁ := by dsimp only [b_lo]; linarith [min_le_left b₁ 0]
  have hb_hi_gt : b₂ < b_hi := by
    dsimp only [b_hi]; linarith [le_max_left b₂ 0, max_lt hb₂ zero_lt_one]
  have hb_hi_ge : 1 / 2 ≤ b_hi := by dsimp only [b_hi]; linarith [le_max_right b₂ 0]
  have hb_hi_lt1 : b_hi < 1 := by dsimp only [b_hi]; linarith [max_lt hb₂ zero_lt_one]
  have hb_lo_hi : b_lo ≤ b_hi := ((hb_lo_lt.trans_le hb₁₂).trans hb_hi_gt).le
  let K_big : Set ℂ := Set.Icc b_lo b_hi ×ℂ Set.Icc (a / 2) (3 * Real.pi / 2)
  have hKbig_c : IsCompact K_big := isCompact_Icc.reProdIm isCompact_Icc
  have hKbig_E : K_big ⊆ halfPlaneE := fun z hz ↦ by
    rw [mem_halfPlaneE]
    exact (Complex.mem_reProdIm.mp hz).1.2.trans_lt hb_hi_lt1
  let 𝒪 : Set ℂ :=
    {z : ℂ | (b_lo < z.re ∧ z.re < b_hi) ∧ (a / 2 < z.im ∧ z.im < 3 * Real.pi / 2)}
  have h𝒪_open : IsOpen 𝒪 :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
  have h𝒪_sub_big : 𝒪 ⊆ K_big := fun z ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦
    Complex.mem_reProdIm.mpr ⟨⟨h1.le, h2.le⟩, ⟨h3.le, h4.le⟩⟩
  obtain ⟨p₀, hp₀, ε₀, hε₀, hZ_bdd⟩ :=
    hT.bdd_dyadicScaledCondIncrement hf h_erg hKbig_c hKbig_E
  let θ_max : ℝ := (1 + b_hi) / 2
  have hθ_lt1 : θ_max < 1 := by dsimp only [θ_max]; linarith
  have hcos_a2_lt1 : Real.cos (a / 2) < 1 :=
    (cos_le_cos_half_and_lt_one ha ⟨le_rfl, by linarith [ha.2, Real.pi_pos]⟩).2
  let c_min : ℝ := (1 - Real.cos (a / 2)) * Real.exp b_lo
  have hc_min_pos : 0 < c_min := by dsimp only [c_min]; positivity
  let dp : ℝ := min (min ((p₀ - 1) / 2) ((1 - θ_max) / 8))
    ((1 - Real.cos (a / 2)) / (2 * (|b_lo| + 1)))
  have hdp_pos : 0 < dp :=
    lt_min (lt_min (by linarith [hp₀.1]) (by linarith)) (by positivity)
  let p : ℝ := 1 + dp
  have hp_mem : p ∈ Set.Ioo (1 : ℝ) p₀ := by
    have h1 : dp ≤ (p₀ - 1) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    exact ⟨by dsimp only [p]; linarith, by dsimp only [p]; linarith⟩
  have hp_pos : 0 < p := zero_lt_one.trans hp_mem.1
  have hp_lt2 : p < 2 := hp_mem.2.trans hp₀.2
  let ε_p : ℝ := min ((2 - p) / 2) (min (ε₀ / 2) ((1 - b_hi) / 2))
  have hεp_pos : 0 < ε_p :=
    lt_min (by linarith) (lt_min (half_pos hε₀.1) (by linarith))
  have hεp_mem : ε_p ∈ Set.Ioo (0 : ℝ) (2 - p) ∩ Set.Ioo (0 : ℝ) ε₀ := by
    have h1 : ε_p ≤ (2 - p) / 2 := min_le_left _ _
    have h2 : ε_p ≤ ε₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨⟨hεp_pos, by linarith⟩, ⟨hεp_pos, by linarith [hε₀.1]⟩⟩
  obtain ⟨_, q₀, hq₀_gt1, hZq_bdd⟩ := hZ_bdd p hp_mem ε_p hεp_mem
  let q : ℝ := (1 + q₀) / 2
  have hq_mem : q ∈ Set.Ioc (1 : ℝ) q₀ :=
    ⟨by dsimp only [q]; linarith, by dsimp only [q]; linarith⟩
  have hq_gt1 : 1 < q := hq_mem.1
  have hq_pos : 0 < q := zero_lt_one.trans hq_gt1
  obtain ⟨B_Z, hBZ_nn, hBZ⟩ := hZq_bdd q hq_mem
  let w₁ : ℝ := 1 / q
  let w₂ : ℝ := 1 - 1 / q
  have hw₁_pos : 0 < w₁ := one_div_pos.mpr hq_pos
  have hw₂_pos : 0 < w₂ := sub_pos.mpr ((div_lt_one hq_pos).mpr hq_gt1)
  let q' : ℝ := 1 / w₂
  have hq'_pos : 0 < q' := one_div_pos.mpr hw₂_pos
  let gap_min : ℝ := (p - 1) * ((1 - θ_max) / 2) * Real.exp b_lo
  have hgap_pos : 0 < gap_min := mul_pos
    (mul_pos (sub_pos.mpr hp_mem.1) (div_pos (sub_pos.mpr hθ_lt1) zero_lt_two))
    (Real.exp_pos b_lo)
  let η₀ : ℝ := min (c_min / 2) (gap_min / (4 * p))
  have hη₀_pos : 0 < η₀ := lt_min (half_pos hc_min_pos) (by positivity)
  let ε' : ℝ := q' * (gap_min / 4)
  have hε'_pos : 0 < ε' := by dsimp only [ε']; positivity
  obtain ⟨Δ_raw, hΔ_raw⟩ := hKbig_c.exists_bound_of_continuousOn
    (continuous_martingaleDelta p ε_p).continuousOn
  let Δ_max : ℝ := max Δ_raw 1
  have hΔ_max_pos : 0 < Δ_max := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨B_h, hBh_nn, hBh⟩ := hT.bdd_integral_exp_mul_invWeightSum hf h_erg hε'_pos
    (mul_pos hq'_pos hΔ_max_pos)
  let α_fn : ℂ → ℝ := fun z ↦ (1 - Real.cos z.im) * Real.exp z.re - η₀
  let δ_fn : ℂ → ℝ := fun z ↦ α_fn z * p - (martingaleDelta p ε_p z + ε' / q')
  have hα_cont : ContinuousOn α_fn 𝒪 := by
    have hc_fn : Continuous α_fn := by dsimp only [α_fn]; fun_prop
    exact hc_fn.continuousOn
  have hδ_cont : ContinuousOn δ_fn 𝒪 := by
    have hc_fn : Continuous δ_fn :=
      (((continuous_const.sub (Real.continuous_cos.comp Complex.continuous_im)).mul
        (Real.continuous_exp.comp Complex.continuous_re)).sub continuous_const).mul continuous_const
        |>.sub ((continuous_martingaleDelta p ε_p).add continuous_const)
    exact hc_fn.continuousOn
  have hα_pos : ∀ z ∈ 𝒪, 0 < α_fn z := fun z hz ↦ by
    have hzK := Complex.mem_reProdIm.mp (h𝒪_sub_big hz)
    have hcos := (cos_le_cos_half_and_lt_one ha hzK.2).1
    have hge : c_min ≤ (1 - Real.cos z.im) * Real.exp z.re := by
      dsimp only [c_min]
      exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hzK.1.1)
        (Real.exp_pos _).le (by linarith)
    have hη_le : η₀ ≤ c_min / 2 := min_le_left _ _
    dsimp only [α_fn]; linarith
  have hδ_pos : ∀ z ∈ 𝒪, 0 < δ_fn z := fun z hz ↦ by
    have hzK := Complex.mem_reProdIm.mp (h𝒪_sub_big hz)
    have hεp_le : ε_p ≤ (1 - b_hi) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have hp_sub : p - 1 ≤ (1 - (1 + b_hi) / 2) / 4 := by
      have h2 : dp ≤ (1 - θ_max) / 8 := (min_le_left _ _).trans (min_le_right _ _)
      dsimp only [p, θ_max] at h2 ⊢; linarith
    have hgap := gap_martingaleDelta_on_strip hb_hi_ge hb_hi_lt1 hεp_le hp_mem.1 hp_sub hzK.1
    have hη_p : η₀ * p ≤ gap_min / 4 := by
      have hle : η₀ ≤ gap_min / (4 * p) := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right hle hp_pos.le).trans_eq (by field_simp [hp_pos.ne'])
    have hε'_q : ε' / q' = gap_min / 4 := by dsimp only [ε']; field_simp [hq'_pos.ne']
    have hexp_δ : δ_fn z =
        (p * (1 - Real.cos z.im) * Real.exp z.re - martingaleDelta p ε_p z) -
          η₀ * p - ε' / q' := by dsimp only [δ_fn, α_fn]; ring
    rw [hexp_δ, hε'_q]
    dsimp only [gap_min, θ_max] at hgap hη_p hgap_pos ⊢
    linarith
  have hΔ_bounds : ∀ z ∈ K_big, martingaleDelta p ε_p z ∈ Set.Icc (0 : ℝ) Δ_max := fun z hz ↦ by
    obtain ⟨hz_re, hz_im⟩ := Complex.mem_reProdIm.mp hz
    refine ⟨?_, (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hΔ_raw z hz).trans (le_max_left _ _))⟩
    have hid : martingaleDelta p ε_p z =
        (Real.exp ((p - 1) * (z.re + ε_p)) - p * Real.cos z.im) * Real.exp z.re := by
      rw [martingaleDelta_def, cexp_re_eq_exp_re_mul_cos_im,
        show p * z.re + (p - 1) * ε_p = z.re + (p - 1) * (z.re + ε_p) by ring,
        Real.exp_add]
      ring
    rw [hid]
    refine mul_nonneg ?_ (Real.exp_pos _).le
    have hdp_ca : dp ≤ (1 - Real.cos (a / 2)) / (2 * (|b_lo| + 1)) := min_le_right _ _
    have hp1_mul : (p - 1) * (|b_lo| + 1) ≤ (1 - Real.cos (a / 2)) / 2 := by
      have hb_pos : 0 < |b_lo| + 1 := by positivity
      have hm := mul_le_mul_of_nonneg_right hdp_ca hb_pos.le
      have hs : ((1 - Real.cos (a / 2)) / (2 * (|b_lo| + 1))) * (|b_lo| + 1) =
          (1 - Real.cos (a / 2)) / 2 := by field_simp [hb_pos.ne']
      rw [hs] at hm
      simpa [p] using hm
    have hexp_lb : 1 - (p - 1) * |b_lo| ≤ Real.exp ((p - 1) * (z.re + ε_p)) := by
      have h1 : -|b_lo| ≤ z.re + ε_p := by linarith [neg_abs_le b_lo, hz_re.1, hεp_pos]
      have h2 : -(p - 1) * |b_lo| ≤ (p - 1) * (z.re + ε_p) := by nlinarith [hdp_pos]
      linarith [Real.add_one_le_exp ((p - 1) * (z.re + ε_p))]
    have hcos_u := (cos_le_cos_half_and_lt_one ha hz_im).1
    have hp_cos : p * Real.cos z.im ≤ Real.cos (a / 2) + (p - 1) := by
      calc p * Real.cos z.im
          ≤ p * Real.cos (a / 2) := mul_le_mul_of_nonneg_left hcos_u hp_pos.le
        _ = Real.cos (a / 2) + (p - 1) * Real.cos (a / 2) := by ring
        _ ≤ Real.cos (a / 2) + (p - 1) * 1 :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left hcos_a2_lt1.le (by linarith [hp_mem.1]))
        _ = Real.cos (a / 2) + (p - 1) := by ring
    linarith
  have hn0_ge1 : 1 ≤ baseStep c := by linarith [hf.eight_le_baseStep]
  have hDyadic : ∀ L ⊆ 𝒪, IsCompact L → ∃ C ≥ 0, ∀ n ≥ baseStep c, ∀ z ∈ L,
      ∫ ω, ‖profileMartingale f c T (2 * n) ω z - profileMartingale f c T n ω z‖ ^ p ∂P ≤
        C * (n : ℝ) ^ (α_fn z * p - δ_fn z) := fun L hL_sub _ ↦ by
    refine ⟨w₁ * B_Z + w₂ * B_h, by positivity, fun n hn z hzL ↦ ?_⟩
    have hzK : z ∈ K_big := h𝒪_sub_big (hL_sub hzL)
    have hzE' : z ∈ halfPlaneEPrime := halfPlaneE_subset_halfPlaneEPrime (hKbig_E hzK)
    obtain ⟨hΔ_nn, hΔ_ub⟩ := hΔ_bounds z hzK
    obtain ⟨hZ_int, hZ_le⟩ := hBZ n hn z hzK
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hn0_ge1.trans hn))
    let Δ : ℝ := martingaleDelta p ε_p z
    have hexp_eq : α_fn z * p - δ_fn z = Δ + ε' / q' := by dsimp only [δ_fn, Δ]; ring
    rw [hexp_eq]
    have hint_diff : Integrable
        (fun ω ↦ ‖profileMartingale f c T (2 * n) ω z -
          profileMartingale f c T n ω z‖ ^ p) P := by
      have hlp := (hT.memLp_profileMartingale hf (2 * n) hzE' (ENNReal.ofReal p)).sub
        (hT.memLp_profileMartingale hf n hzE' (ENNReal.ofReal p))
      refine ⟨(hlp.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (ENNReal.ofReal_pos.mpr hp_pos).ne' ENNReal.ofReal_ne_top hlp.aestronglyMeasurable).mp
        hlp.eLpNorm_lt_top
      rw [ENNReal.toReal_ofReal hp_pos.le] at hlt
      refine hlt.trans_eq' (lintegral_congr fun ω ↦ ?_)
      simp only [Pi.sub_apply]
      rw [Real.eNorm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le, ofReal_norm]
    have hint_exp_q' : Integrable
        (fun ω ↦ (1 / (n : ℝ) ^ (q' * Δ + ε')) *
          Real.exp ((q' * Δ) * invWeightSum f c T n ω)) P := by
      obtain ⟨B_inv, _, hB_inv⟩ := hf.invWeightSum_log_bounds
      let E_sup : ℝ := Real.exp ((q' * Δ_max) * ((1 / c) * Real.log (n : ℝ) + B_inv))
      have hm_e := ((Real.continuous_exp.measurable.comp
        ((measurable_const (a := q' * Δ)).mul (hT.measurable_invWeightSum_filtration c n))).mono
          ((treeFiltration T).le n) le_rfl).stronglyMeasurable
      refine ((MemLp.of_bound hm_e.aestronglyMeasurable E_sup
        (Filter.Eventually.of_forall fun ω ↦ ?_)).integrable le_rfl).const_mul _
      simp only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hΔ_ub hq'_pos.le)
        (invWeightSum_nonneg hf.pos c T n ω)).trans
        (mul_le_mul_of_nonneg_left (hB_inv T hn ω).2 (by positivity)))
    have hpt_young : ∀ ω : Ω,
        (1 / (n : ℝ) ^ (Δ + ε' / q')) *
          P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
              profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω ≤
        w₁ * |dyadicScaledCondIncrement f c P T p ε_p n ω z| ^ q +
          w₂ * ((1 / (n : ℝ) ^ (q' * Δ + ε')) *
            Real.exp ((q' * Δ) * invWeightSum f c T n ω)) := fun ω ↦ by
      have hce_eq : P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
            profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω =
          dyadicScaledCondIncrement f c P T p ε_p n ω z *
            Real.exp (Δ * invWeightSum f c T n ω) := by
        rw [dyadicScaledCondIncrement_def, mul_assoc, ← Real.exp_add]
        simp [Δ]
      let a_ω : ℝ := |dyadicScaledCondIncrement f c P T p ε_p n ω z|
      let b_ω : ℝ := (1 / (n : ℝ) ^ (Δ + ε' / q')) * Real.exp (Δ * invWeightSum f c T n ω)
      have hb_pos : 0 < b_ω := by dsimp only [b_ω]; positivity
      have hab_le : (1 / (n : ℝ) ^ (Δ + ε' / q')) *
          P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
              profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω ≤ a_ω * b_ω := by
        rw [hce_eq]
        calc (1 / (n : ℝ) ^ (Δ + ε' / q')) *
                (dyadicScaledCondIncrement f c P T p ε_p n ω z *
                  Real.exp (Δ * invWeightSum f c T n ω))
            = dyadicScaledCondIncrement f c P T p ε_p n ω z * b_ω := by dsimp only [b_ω]; ring
          _ ≤ a_ω * b_ω := mul_le_mul_of_nonneg_right (le_abs_self _) hb_pos.le
      have hy := young_ineq_conjugate (a := a_ω) (b := b_ω) (q := q)
        (abs_nonneg _) hb_pos hq_gt1
      have hb_pow : b_ω ^ (1 / (1 - 1 / q)) =
          (1 / (n : ℝ) ^ (q' * Δ + ε')) * Real.exp ((q' * Δ) * invWeightSum f c T n ω) := by
        change b_ω ^ q' = _
        dsimp only [b_ω]
        rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
          one_div, Real.inv_rpow (Real.rpow_pos_of_pos hn_pos _).le,
          ← Real.rpow_mul hn_pos.le, ← one_div,
          show (Δ + ε' / q') * q' = q' * Δ + ε' by field_simp [hq'_pos.ne'],
          Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
        congr 2; ring
      exact hab_le.trans (hy.trans_eq (by rw [hb_pow]))
    have hscaled : (1 / (n : ℝ) ^ (Δ + ε' / q')) *
        (∫ ω, ‖profileMartingale f c T (2 * n) ω z -
          profileMartingale f c T n ω z‖ ^ p ∂P) ≤ w₁ * B_Z + w₂ * B_h := by
      rw [← integral_condExp ((treeFiltration T).le n), ← integral_const_mul]
      calc ∫ ω, (1 / (n : ℝ) ^ (Δ + ε' / q')) *
              P[fun ω' ↦ ‖profileMartingale f c T (2 * n) ω' z -
                  profileMartingale f c T n ω' z‖ ^ p | treeFiltration T n] ω ∂P
          ≤ ∫ ω, (w₁ * |dyadicScaledCondIncrement f c P T p ε_p n ω z| ^ q +
              w₂ * ((1 / (n : ℝ) ^ (q' * Δ + ε')) *
                Real.exp ((q' * Δ) * invWeightSum f c T n ω))) ∂P :=
            integral_mono (integrable_condExp.const_mul _)
              ((hZ_int.const_mul _).add (hint_exp_q'.const_mul _)) hpt_young
        _ = w₁ * (∫ ω, |dyadicScaledCondIncrement f c P T p ε_p n ω z| ^ q ∂P) +
              w₂ * (1 / (n : ℝ) ^ (q' * Δ + ε') *
                ∫ ω, Real.exp ((q' * Δ) * invWeightSum f c T n ω) ∂P) := by
            rw [integral_add (hZ_int.const_mul _) (hint_exp_q'.const_mul _),
              integral_const_mul, integral_const_mul, integral_const_mul]
        _ ≤ w₁ * B_Z + w₂ * B_h :=
            add_le_add (mul_le_mul_of_nonneg_left hZ_le hw₁_pos.le)
              (mul_le_mul_of_nonneg_left
                (hBh n hn (q' * Δ) ⟨by positivity,
                  mul_le_mul_of_nonneg_left hΔ_ub hq'_pos.le⟩) hw₂_pos.le)
    rw [one_div] at hscaled
    exact ((inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp hscaled).trans_eq (mul_comm _ _)
  let K_target : Set ℂ := Set.Icc b₁ b₂ ×ℂ Set.Icc a Real.pi
  have hKt_c : IsCompact K_target := isCompact_Icc.reProdIm isCompact_Icc
  have hKt_sub : K_target ⊆ 𝒪 := fun z hz ↦ by
    obtain ⟨hz1, hz2⟩ := Complex.mem_reProdIm.mp hz
    exact ⟨⟨hb_lo_lt.trans_le hz1.1, hz1.2.trans_lt hb_hi_gt⟩,
      ⟨by linarith [ha.1, hz2.1], by linarith [ha.2, hz2.2, Real.pi_pos]⟩⟩
  have h𝒪_E' : 𝒪 ⊆ halfPlaneEPrime :=
    h𝒪_sub_big.trans (hKbig_E.trans halfPlaneE_subset_halfPlaneEPrime)
  obtain ⟨ε_gr, hε_gr_pos, hae_gr, _⟩ :=
    holomorphic_martingale_growth_of_pos_of_dyadic_ge (𝒢 := treeFiltration T)
      (M := profileMartingale f c T) hn0_ge1 h𝒪_open
      (fun n _ ω ↦ (differentiableOn_profileMartingale hf T n ω).mono h𝒪_E')
      (fun z _ n _ ↦ hT.stronglyMeasurable_profileMartingale_filtration c n z)
      (fun z hz n _ ↦ hT.memLp_profileMartingale hf n (h𝒪_E' hz) (ENNReal.ofReal p))
      (fun z hz n hn ↦ hT.condExp_profileMartingale_succ hf (h𝒪_E' hz) hn)
      hp_mem.1 hα_cont hδ_cont hδ_pos hDyadic hα_pos hKt_sub hKt_c
  let ε_fin : ℝ := η₀ / 2 + ε_gr
  have hε_fin_pos : 0 < ε_fin := by dsimp only [ε_fin]; positivity
  refine ⟨ε_fin, hε_fin_pos, ?_⟩
  let S_max : ℝ := 2 * Real.exp b₂
  have hS_max_pos : 0 < S_max := by dsimp only [S_max]; positivity
  let δ_h : ℝ := η₀ / (2 * S_max)
  have hδ_h_pos : 0 < δ_h := by dsimp only [δ_h]; positivity
  filter_upwards [hae_gr, hT.ae_tendsto_invWeightSum_div_log hf h_erg] with
    ω ⟨C_gr, hC_gr_nn, hC_gr⟩ hh_lim
  obtain ⟨N_h, hN_h⟩ := Metric.tendsto_atTop.mp hh_lim δ_h hδ_h_pos
  let N₀ : ℕ := max N_h (max (baseStep c) 2)
  have hKt_ne : K_target.Nonempty :=
    ⟨(b₁ : ℂ) + Complex.I * (a : ℂ), Complex.mem_reProdIm.mpr
      ⟨⟨by simp, by simp [hb₁₂]⟩, ⟨by simp, by simp [ha.2.le]⟩⟩⟩
  have hKt_E' : K_target ⊆ halfPlaneEPrime := hKt_sub.trans h𝒪_E'
  have hpref_bdd : ∀ m : ℕ, ∃ B_m ≥ (0 : ℝ), ∀ z ∈ K_target,
      ‖profileMartingale f c T m ω z - profileMartingale f c T (baseStep c) ω z‖ ≤ B_m :=
    fun m ↦ by
      obtain ⟨B_m, hBm⟩ := hKt_c.exists_bound_of_continuousOn
        (((continuousOn_profileMartingale hf T m ω).sub
          (continuousOn_profileMartingale hf T (baseStep c) ω)).mono hKt_E')
      exact ⟨max B_m 0, le_max_right _ _, fun z hz ↦ (hBm z hz).trans (le_max_left _ _)⟩
  choose B_m hBm_nn hBm using hpref_bdd
  have hN0_pos : 0 < N₀ :=
    lt_of_lt_of_le (by omega : 0 < 2) (le_max_of_le_right (le_max_right _ _))
  let C_pref : ℝ := (Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr hN0_pos⟩
    fun m ↦ ((m + 1 : ℕ) : ℝ) ^ ε_fin * B_m m
  have hC_pref_nn : 0 ≤ C_pref := le_trans
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (hBm_nn 0))
    (Finset.le_sup' (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ ε_fin * B_m m)
      (Finset.mem_range.mpr hN0_pos))
  refine ⟨max C_pref C_gr, le_max_of_le_left hC_pref_nn, fun n hn β hβ u hu ↦ ?_⟩
  let z : ℂ := (β : ℂ) + Complex.I * (u : ℂ)
  have hz_re : z.re = β := by simp [z]
  have hz_im : z.im = u := by simp [z]
  have hzK : z ∈ K_target := Complex.mem_reProdIm.mpr ⟨hz_re ▸ hβ, hz_im ▸ hu⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hn0_ge1.trans hn))
  by_cases hn_N0 : n < N₀
  · have hexp_le1 :
        Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) ≤ 1 := by
      refine Real.exp_le_one_iff.mpr ?_
      have hprod_nn : 0 ≤ (1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (Real.exp_pos β).le)
          (invWeightSum_nonneg hf.pos c T n ω)
      linarith
    have hm_le : ((n : ℝ) ^ ε_fin) *
        (Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
          ‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖) ≤
        max C_pref C_gr := by
      have hn_le_n1 : (n : ℝ) ^ ε_fin ≤ ((n + 1 : ℕ) : ℝ) ^ ε_fin :=
        Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) hε_fin_pos.le
      calc ((n : ℝ) ^ ε_fin) *
              (Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
                ‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖)
          ≤ ((n + 1 : ℕ) : ℝ) ^ ε_fin * (1 * B_m n) :=
            mul_le_mul hn_le_n1
              (mul_le_mul hexp_le1 (hBm n z hzK) (norm_nonneg _) zero_le_one)
              (by positivity) (by positivity)
        _ = ((n + 1 : ℕ) : ℝ) ^ ε_fin * B_m n := by ring
        _ ≤ C_pref := Finset.le_sup' (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ ε_fin * B_m m)
            (Finset.mem_range.mpr hn_N0)
        _ ≤ max C_pref C_gr := le_max_left _ _
    have hrp_inv : (n : ℝ) ^ (-ε_fin) = ((n : ℝ) ^ ε_fin)⁻¹ := Real.rpow_neg hn_pos.le ε_fin
    rw [hrp_inv]
    exact (le_mul_inv_iff₀' (Real.rpow_pos_of_pos hn_pos ε_fin)).mpr hm_le
  · push Not at hn_N0
    have hn_Nh : N_h ≤ n := (le_max_left _ _).trans hn_N0
    have hn_ge2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_N0
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hd_h := hN_h n hn_Nh
    rw [Real.dist_eq] at hd_h
    have hh_lb : (1 - δ_h) * Real.log (n : ℝ) ≤ invWeightSum f c T n ω := by
      have h1 : 1 - δ_h < invWeightSum f c T n ω / Real.log (n : ℝ) := by
        linarith [(abs_lt.mp hd_h).1]
      exact ((lt_div_iff₀ hlog_pos).mp h1).le
    let A_z : ℝ := (1 - Real.cos u) * Real.exp β
    have hAz_nn : 0 ≤ A_z := mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (Real.exp_pos β).le
    have hAz_ub : A_z ≤ S_max := by
      dsimp only [A_z, S_max]
      exact mul_le_mul (by linarith [Real.neg_one_le_cos u])
        (Real.exp_le_exp.mpr hβ.2) (Real.exp_pos β).le zero_le_two
    have hexp_h_ub : Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) ≤
        (n : ℝ) ^ (-A_z + η₀ / 2) := by
      rw [Real.rpow_def_of_pos hn_pos]
      refine Real.exp_le_exp.mpr ?_
      have hAz_δ : A_z * δ_h ≤ η₀ / 2 := by
        have hm := mul_le_mul_of_nonneg_right hAz_ub hδ_h_pos.le
        have hs : S_max * δ_h = η₀ / 2 := by dsimp only [δ_h]; field_simp [hS_max_pos.ne']
        rwa [hs] at hm
      have hmul_h : -A_z * invWeightSum f c T n ω ≤ -A_z * ((1 - δ_h) * Real.log (n : ℝ)) := by
        simpa [neg_mul] using neg_le_neg (mul_le_mul_of_nonneg_left hh_lb hAz_nn)
      have hlin_log : -A_z * ((1 - δ_h) * Real.log (n : ℝ)) ≤
          Real.log (n : ℝ) * (-A_z + η₀ / 2) := by
        have h1 : A_z * δ_h * Real.log (n : ℝ) ≤ (η₀ / 2) * Real.log (n : ℝ) :=
          mul_le_mul_of_nonneg_right hAz_δ hlog_pos.le
        have hid : -A_z * ((1 - δ_h) * Real.log (n : ℝ)) =
            -A_z * Real.log (n : ℝ) + A_z * δ_h * Real.log (n : ℝ) := by ring
        have hid2 : Real.log (n : ℝ) * (-A_z + η₀ / 2) =
            -A_z * Real.log (n : ℝ) + (η₀ / 2) * Real.log (n : ℝ) := by ring
        linarith
      calc -(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω
          = -A_z * invWeightSum f c T n ω := by dsimp only [A_z]; ring
        _ ≤ Real.log (n : ℝ) * (-A_z + η₀ / 2) := hmul_h.trans hlin_log
    have hM_diff_ub :
        ‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖ ≤
          C_gr * (n : ℝ) ^ (A_z - η₀ - ε_gr) := by
      have h1 := hC_gr n hn z hzK
      have hα_eq : ε_gr - α_fn z = -(A_z - η₀ - ε_gr) := by
        dsimp only [α_fn, A_z]; rw [hz_re, hz_im]; ring
      rw [hα_eq, Real.rpow_neg hn_pos.le] at h1
      exact ((inv_mul_le_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mp h1).trans_eq (mul_comm _ _)
    calc Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
            ‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖
        ≤ (n : ℝ) ^ (-A_z + η₀ / 2) * (C_gr * (n : ℝ) ^ (A_z - η₀ - ε_gr)) :=
          mul_le_mul hexp_h_ub hM_diff_ub (norm_nonneg _) (by positivity)
      _ = C_gr * ((n : ℝ) ^ (-A_z + η₀ / 2) * (n : ℝ) ^ (A_z - η₀ - ε_gr)) := by ring
      _ = C_gr * (n : ℝ) ^ (-ε_fin) := by
          rw [← Real.rpow_add hn_pos]
          congr 2; dsimp only [ε_fin]; ring
      _ ≤ max C_pref C_gr * (n : ℝ) ^ (-ε_fin) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Pointwise off-axis decay of $e^{-e^\beta \mathrm{h}_n} \|\mathcal{L}_n(\beta + i u)\|$
uniformly on compact $K \subset (-\infty, 1)$ and $u \in [a, \pi]$ for $a \in (0, \pi)$. -/
theorem ae_profileLaplace_tail_sup_bigO (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Iio 1)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c,
      ∀ β ∈ K, ∀ u ∈ Set.Icc a Real.pi,
        Real.exp (-Real.exp β * invWeightSum f c T n ω) *
          ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖ ≤
          C * (n : ℝ) ^ (-ε) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, one_pos, Filter.Eventually.of_forall fun _ ↦
      ⟨0, le_rfl, fun _ _ β hβ ↦ (Set.notMem_empty β hβ).elim⟩⟩
  obtain ⟨β_min, hβ_min, hmin⟩ := hK.exists_isMinOn hKne continuousOn_id
  obtain ⟨β_max, hβ_max, hmax⟩ := hK.exists_isMaxOn hKne continuousOn_id
  let b₁ : ℝ := β_min
  let b₂ : ℝ := β_max
  have hb₁₂ : b₁ ≤ b₂ := hmin hβ_max
  have hb₂ : b₂ < 1 := Set.mem_Iio.mp (hK_sub hβ_max)
  have hK_Icc : K ⊆ Set.Icc b₁ b₂ := fun β hβ ↦ ⟨hmin hβ, hmax hβ⟩
  let K_rect : Set ℂ := Set.Icc b₁ b₂ ×ℂ Set.Icc a Real.pi
  have hKr_c : IsCompact K_rect := isCompact_Icc.reProdIm isCompact_Icc
  have hKr_E' : K_rect ⊆ halfPlaneEPrime := fun z hz ↦ by
    rw [mem_halfPlaneEPrime]
    exact ((Complex.mem_reProdIm.mp hz).1.2.trans_lt hb₂).trans one_lt_two
  obtain ⟨B_C, hBC_nn, hBC⟩ := normProd_asymptotic_O1 hf hKr_c hKr_E'
  obtain ⟨ε₁, hε₁_pos, hae_M⟩ :=
    hT.ae_martingale_tail_sub_baseStep_bigO hf h_erg hb₁₂ hb₂ ha
  have hcos_a_lt1 : Real.cos a < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le)
      ⟨ha.1.le, ha.2.le⟩ ha.1
  let γ₀ : ℝ := (1 - Real.cos a) * Real.exp b₁
  have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
  let ε : ℝ := min ε₁ (γ₀ / 2)
  have hε_pos : 0 < ε := lt_min hε₁_pos (half_pos hγ₀_pos)
  refine ⟨ε, hε_pos, ?_⟩
  filter_upwards [hae_M, hT.ae_tendsto_invWeightSum_div_log hf h_erg] with
    ω ⟨C_M, hCM_nn, hCM⟩ hh_lim
  obtain ⟨N_h, hN_h⟩ := Metric.tendsto_atTop.mp hh_lim (1 / 2) (by norm_num)
  let N₀ : ℕ := max N_h (max (baseStep c) 2)
  obtain ⟨B_M0_raw, hBM0_raw⟩ := hKr_c.exists_bound_of_continuousOn
    ((continuousOn_profileMartingale hf T (baseStep c) ω).mono hKr_E')
  let B_M0 : ℝ := max B_M0_raw 0
  have hBM0_nn : 0 ≤ B_M0 := le_max_right _ _
  let C_base : ℝ := Real.exp B_C * (C_M + B_M0 * ((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2))
  refine ⟨C_base, by positivity, fun n hn β hβK u hu ↦ ?_⟩
  have hβ : β ∈ Set.Icc b₁ b₂ := hK_Icc hβK
  let z : ℂ := (β : ℂ) + Complex.I * (u : ℂ)
  have hz_re : z.re = β := by simp [z]
  have hz_im : z.im = u := by simp [z]
  have hzKr : z ∈ K_rect := Complex.mem_reProdIm.mpr ⟨hz_re ▸ hβ, hz_im ▸ hu⟩
  have hzE' : z ∈ halfPlaneEPrime := hKr_E' hzKr
  have hn1 : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ baseStep c by linarith [hf.eight_le_baseStep]).trans hn
  have hn_pos : (0 : ℝ) < n := zero_lt_one.trans_le hn1
  obtain ⟨r, hr_norm, hC_eq⟩ := hBC T ω hn z hzKr
  have hC_norm : Real.exp (-Real.exp β * invWeightSum f c T n ω) *
      ‖normProd f c T n ω z‖ ≤
      Real.exp B_C * Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) := by
    rw [hC_eq, Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    rw [cexp_re_eq_exp_re_mul_cos_im, hz_re, hz_im]
    have hr_re : r.re ≤ B_C := (Complex.re_le_norm r).trans hr_norm
    linarith
  have hL_decomp : ‖(T n ω).profileLaplace f z‖ ≤
      ‖normProd f c T n ω z‖ *
        (‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖ +
          ‖profileMartingale f c T (baseStep c) ω z‖) := by
    rw [profileLaplace_eq_normProd_mul_profileMartingale hf T n ω hzE', norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simpa [sub_add_cancel] using
      norm_add_le (profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z)
        (profileMartingale f c T (baseStep c) ω z)
  have hM0_le : ‖profileMartingale f c T (baseStep c) ω z‖ ≤ B_M0 :=
    (hBM0_raw z hzKr).trans (le_max_left _ _)
  have hcos_u_le : Real.cos u ≤ Real.cos a :=
    Real.strictAntiOn_cos.antitoneOn ⟨ha.1.le, ha.2.le⟩ ⟨ha.1.le.trans hu.1, hu.2⟩ hu.1
  have hγ_le : γ₀ ≤ (1 - Real.cos u) * Real.exp β := by
    dsimp only [γ₀]
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hβ.1)
      (Real.exp_pos _).le (by linarith)
  have hterm2 :
      Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
        ‖profileMartingale f c T (baseStep c) ω z‖ ≤ B_M0 * ((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2) *
          (n : ℝ) ^ (-(γ₀ / 2)) := by
    by_cases hn_N0 : n < N₀
    · have hexp_le1 :
          Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) ≤ 1 := by
        refine Real.exp_le_one_iff.mpr ?_
        have hprod_nn : 0 ≤ (1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω :=
          mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (Real.exp_pos β).le)
            (invWeightSum_nonneg hf.pos c T n ω)
        linarith
      have hprod_ge1 : (1 : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2) * (n : ℝ) ^ (-(γ₀ / 2)) := by
        have hle_N0 : (n : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ N₀ + 1)
        have hrp := Real.rpow_le_rpow hn_pos.le hle_N0 (half_pos hγ₀_pos).le
        have hm := mul_le_mul_of_nonneg_right hrp (Real.rpow_nonneg hn_pos.le (-(γ₀ / 2)))
        rwa [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero] at hm
      calc Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
              ‖profileMartingale f c T (baseStep c) ω z‖
          ≤ 1 * B_M0 := mul_le_mul hexp_le1 hM0_le (norm_nonneg _) zero_le_one
        _ = B_M0 * 1 := by ring
        _ ≤ B_M0 * (((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2) * (n : ℝ) ^ (-(γ₀ / 2))) :=
            mul_le_mul_of_nonneg_left hprod_ge1 hBM0_nn
        _ = _ := by ring
    · push Not at hn_N0
      have hn_Nh : N_h ≤ n := (le_max_left _ _).trans hn_N0
      have hn_ge2 : 2 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn_N0
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hd_h := hN_h n hn_Nh
      rw [Real.dist_eq] at hd_h
      have hh_lb : (1 / 2) * Real.log (n : ℝ) ≤ invWeightSum f c T n ω := by
        have h1 : 1 / 2 < invWeightSum f c T n ω / Real.log (n : ℝ) := by
          linarith [(abs_lt.mp hd_h).1]
        exact ((lt_div_iff₀ hlog_pos).mp h1).le
      have hexp_n : Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) ≤
          (n : ℝ) ^ (-(γ₀ / 2)) := by
        rw [Real.rpow_def_of_pos hn_pos]
        refine Real.exp_le_exp.mpr ?_
        have h1 : γ₀ * ((1 / 2) * Real.log (n : ℝ)) ≤
            (1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω :=
          mul_le_mul hγ_le hh_lb (by positivity)
            (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one u)) (Real.exp_pos β).le)
        have h2 : Real.log (n : ℝ) * (-(γ₀ / 2)) = -(γ₀ * ((1 / 2) * Real.log (n : ℝ))) := by
          ring
        linarith
      have hN0_ge1 : (1 : ℝ) ≤ ((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2) :=
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N₀ + 1)) (half_pos hγ₀_pos).le
      calc Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
              ‖profileMartingale f c T (baseStep c) ω z‖
          ≤ (n : ℝ) ^ (-(γ₀ / 2)) * B_M0 :=
            mul_le_mul hexp_n hM0_le (norm_nonneg _) (by positivity)
        _ = B_M0 * 1 * (n : ℝ) ^ (-(γ₀ / 2)) := by ring
        _ ≤ B_M0 * ((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2) * (n : ℝ) ^ (-(γ₀ / 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN0_ge1 hBM0_nn) (by positivity)
  have hrp1 : (n : ℝ) ^ (-ε₁) ≤ (n : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_left _ _))
  have hrp2 : (n : ℝ) ^ (-(γ₀ / 2)) ≤ (n : ℝ) ^ (-ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (neg_le_neg (min_le_right _ _))
  have hterm1 := (hCM n hn β hβ u hu).trans
    (mul_le_mul_of_nonneg_left hrp1 hCM_nn)
  have hterm2' := hterm2.trans
    (mul_le_mul_of_nonneg_left hrp2 (by positivity))
  calc Real.exp (-Real.exp β * invWeightSum f c T n ω) * ‖(T n ω).profileLaplace f z‖
      ≤ Real.exp (-Real.exp β * invWeightSum f c T n ω) *
          (‖normProd f c T n ω z‖ *
            (‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖ +
              ‖profileMartingale f c T (baseStep c) ω z‖)) :=
        mul_le_mul_of_nonneg_left hL_decomp (Real.exp_pos _).le
    _ = (Real.exp (-Real.exp β * invWeightSum f c T n ω) * ‖normProd f c T n ω z‖) *
          (‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖ +
            ‖profileMartingale f c T (baseStep c) ω z‖) := by ring
    _ ≤ (Real.exp B_C * Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω)) *
          (‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖ +
            ‖profileMartingale f c T (baseStep c) ω z‖) :=
        mul_le_mul_of_nonneg_right hC_norm (by positivity)
    _ = Real.exp B_C *
          (Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
            ‖profileMartingale f c T n ω z - profileMartingale f c T (baseStep c) ω z‖ +
            Real.exp (-(1 - Real.cos u) * Real.exp β * invWeightSum f c T n ω) *
              ‖profileMartingale f c T (baseStep c) ω z‖) := by ring
    _ ≤ Real.exp B_C *
          (C_M * (n : ℝ) ^ (-ε) +
            B_M0 * ((N₀ + 1 : ℕ) : ℝ) ^ (γ₀ / 2) * (n : ℝ) ^ (-ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2') (Real.exp_pos _).le
    _ = C_base * (n : ℝ) ^ (-ε) := by dsimp only [C_base]; ring

/-- Lemma 3.8 (label `lemme controle queue integrale`), interval-integral form: for every
compact $K \subset (-\infty, 1)$ and $a \in (0, \pi)$, there exists $\varepsilon > 0$ such that
almost surely,
$$\sup_{\beta \in K} e^{-e^\beta \mathrm{h}_n}
  \int_a^\pi \|\mathcal{L}_n(\beta + i u)\| \, du = O(n^{-\varepsilon}).$$ -/
theorem ae_profileLaplace_tail_integral_bigO (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Iio 1)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) Real.pi) :
    ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ β ∈ K,
      Real.exp (-Real.exp β * invWeightSum f c T n ω) *
        (∫ u in a..Real.pi, ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤
        C * (n : ℝ) ^ (-ε) := by
  obtain ⟨ε, hε_pos, hae⟩ := hT.ae_profileLaplace_tail_sup_bigO hf h_erg hK hK_sub ha
  refine ⟨ε, hε_pos, ?_⟩
  filter_upwards [hae] with ω ⟨C, hC_nn, hC⟩
  have hpi_a : 0 ≤ Real.pi - a := sub_nonneg.mpr ha.2.le
  refine ⟨(Real.pi - a) * C, mul_nonneg hpi_a hC_nn, fun n hn β hβ ↦ ?_⟩
  have hcont : Continuous (fun u : ℝ ↦
      Real.exp (-Real.exp β * invWeightSum f c T n ω) *
        ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) :=
    continuous_const.mul
      (((T n ω).differentiable_profileLaplace f).continuous.comp
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))).norm
  have hmono := intervalIntegral.integral_mono_on ha.2.le
    (hcont.intervalIntegrable (μ := volume) a Real.pi)
    (intervalIntegrable_const (μ := volume))
    fun u hu ↦ hC n hn β hβ u hu
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hmono
  exact hmono.trans_eq (by ring)

/-- Lemma 3.8 (label `lemme controle queue integrale`), set-integral form for all $a > 0$: for
every compact $K \subset (-\infty, 1)$ and every $a > 0$, there exists $\varepsilon > 0$ such that
almost surely,
$$\sup_{\beta \in K} e^{-e^\beta \mathrm{h}_n}
  \int_{u \in [a, \pi]} \|\mathcal{L}_n(\beta + i u)\| \, du = O(n^{-\varepsilon}).$$ -/
theorem ae_profileLaplace_tail_setIntegral_bigO (hT : IsDepthWeightedTreeProcess f P T)
    (hf : IsBoundedWeight f c) (h_erg : HasErgodicLogWeight f 0)
    {K : Set ℝ} (hK : IsCompact K) (hK_sub : K ⊆ Set.Iio 1)
    {a : ℝ} (ha : 0 < a) :
    ∃ ε > (0 : ℝ), ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n ≥ baseStep c, ∀ β ∈ K,
      Real.exp (-Real.exp β * invWeightSum f c T n ω) *
        (∫ u in Set.Icc a Real.pi,
          ‖(T n ω).profileLaplace f ((β : ℂ) + Complex.I * (u : ℂ))‖) ≤
        C * (n : ℝ) ^ (-ε) := by
  rcases lt_or_ge a Real.pi with ha_lt | ha_ge
  · obtain ⟨ε, hε_pos, hae⟩ :=
      hT.ae_profileLaplace_tail_integral_bigO hf h_erg hK hK_sub ⟨ha, ha_lt⟩
    refine ⟨ε, hε_pos, ?_⟩
    filter_upwards [hae] with ω ⟨C, hC_nn, hC⟩
    refine ⟨C, hC_nn, fun n hn β hβ ↦ ?_⟩
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le ha_lt.le]
    exact hC n hn β hβ
  · refine ⟨1, one_pos, Filter.Eventually.of_forall fun ω ↦ ⟨0, le_rfl, fun n _ β _ ↦ ?_⟩⟩
    rw [zero_mul]
    rcases le_iff_eq_or_lt.mp ha_ge with rfl | hgt
    · rw [Set.Icc_self, MeasureTheory.integral_singleton, measureReal_def, Real.volume_singleton]
      simp
    · rw [Set.Icc_eq_empty_of_lt hgt, MeasureTheory.setIntegral_empty, mul_zero]

end TailConcentration

end IsDepthWeightedTreeProcess

end Papers.arxiv_2607_05366
