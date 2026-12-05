module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2607_02779.PhasePlane

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Existence, Uniqueness, and Quantitative Bounds for Travelling Waves

Formalizes the global existence and uniqueness of normalized invading (`0 < c < 2`) and receding
(`c < 0`) mass-conserving travelling-wave profiles, defines the canonical front-density curve
`frontDensity` (`U*(c)`), and proves its exact algebraic and Hamiltonian bounds from Section 2.2
(Figs. 2–3) of Georgia R. Weatherley, Adrianne L. Jenner, and Michael C. Dallaston, *Invading and
receding travelling waves of the Fisher-KPP equation with a mass-conserving, moving boundary*
(`arXiv:2607.02779`).

## Main declarations

* `invBranch_hits_one`, `exists_invBranch_of_profile`, `exists_unique_profile_of_pos`
* `recBranch_rising_univ_and_unbounded`, `recBranch_unique_truncation`,
  `exists_recBranch_of_profile`, `exists_unique_profile_of_neg`
* `exists_unique_profile_of_lt_two`, `frontDensity`, `frontDensity_eq_of_profile`,
  `frontDensity_eq_of_isMassConservingTW`, `exists_isMassConservingTW_iff`
* `frontDensity_zero`, `frontDensity_mem_Ioo_of_pos`, `frontDensity_lt_one_sub_sq_div_four`,
  `one_lt_frontDensity_of_neg`, `sqrt_two_mul_sq_add_one_lt_frontDensity`,
  `frontDensity_lt_one_add_sqrt_two_mul_neg`, `frontDensity_lt_sqrt_two_mul_two_sub`,
  `hamiltonian_bound_of_pos`, `hamiltonian_bound_of_neg`

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2607_02779

private lemma tw_at {c : ℝ} {U : ℝ → ℝ} (hode : IsTravellingWaveODE c U) {z : ℝ} (hz : z ≤ 0) :
    HasDerivAt U (deriv U z) z ∧
      HasDerivAt (deriv U) (-c * deriv U z - U z * (1 - U z)) z :=
  (isTravellingWaveODE_iff c U).mp hode z hz

private lemma continuousOn_of_tw {c : ℝ} {U : ℝ → ℝ} (hode : IsTravellingWaveODE c U) :
    ContinuousOn U (Iic 0) ∧ ContinuousOn (deriv U) (Iic 0) :=
  ⟨fun _ hz ↦ (tw_at hode hz).1.continuousAt.continuousWithinAt,
   fun _ hz ↦ (tw_at hode hz).2.continuousAt.continuousWithinAt⟩

/-! ### 1. Invading Wave Existence and Uniqueness (`0 < c < 2`) -/

/-- Any unstable saddle branch of `invCutoff` at `0 < c < 2` crosses `v = 1` at some finite
`s₁` with `v'(s₁) > 0` and stays strictly rising on `(-∞, s₁]`. -/
lemma invBranch_hits_one {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) {v : ℝ → ℝ}
    (hv : ODE.IsUnstableSaddleBranch invCutoff c v) :
    ∃ s₁ : ℝ, v s₁ = 1 ∧ s₁ ∈ ODE.saddleRisingDomain v := by
  have hex_ge1 : ∃ s ∈ ODE.saddleRisingDomain v, 1 ≤ v s := by
    by_contra hnot
    have hlt1_dom : ∀ s ∈ ODE.saddleRisingDomain v, v s < 1 := fun s hs ↦
      lt_of_not_ge fun hge ↦ hnot ⟨s, hs, hge⟩
    have huniv : ODE.saddleRisingDomain v = univ :=
      (saddleRisingDomain_eq_univ_or_exists_zero hv).resolve_right
        fun ⟨sMax, hIio, hpos, hdv, hf⟩ ↦ by
        have hle : v sMax ≤ 1 := le_of_tendsto
          (hv.sol.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio sMax)))
          (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ (hlt1_dom t (hIio ht)).le)
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hveq := ODE.eq_of_isDampedSecondOrderSolution lipschitzWith_invCutoff hv.sol
            (ODE.isDampedSecondOrderSolution_const c invCutoff_one) heq (by simp [hdv])
          linarith [tendsto_nhds_unique hv.tendsto_atBot
            (by rw [hveq]; exact tendsto_const_nhds : Tendsto v atBot (𝓝 1))]
        · rw [invCutoff_of_mem_Icc ⟨hpos.le, hlt.le⟩] at hf; nlinarith
    have hv_mem : ∀ s, 0 < v s ∧ v s < 1 ∧ 0 < deriv v s := fun s ↦ by
      have hs : s ∈ ODE.saddleRisingDomain v := by rw [huniv]; trivial
      have hss := (ODE.mem_saddleRisingDomain_iff.mp hs) s le_rfl
      exact ⟨hss.1, hlt1_dom s hs, hss.2⟩
    have hmono : StrictMono v := strictMono_of_deriv_pos fun s ↦ (hv_mem s).2.2
    let L : ℝ := ⨆ s, v s
    have hL_lim : Tendsto v atTop (𝓝 L) :=
      tendsto_atTop_ciSup hmono.monotone ⟨1, by rintro _ ⟨s, rfl⟩; exact (hv_mem s).2.1.le⟩
    have hL_pos : 0 < L := (hv_mem 0).1.trans_le
      (le_ciSup ⟨1, by rintro _ ⟨s, rfl⟩; exact (hv_mem s).2.1.le⟩ 0)
    have hL_le1 : L ≤ 1 := le_of_tendsto hL_lim (.of_forall fun s ↦ (hv_mem s).2.1.le)
    rcases lt_or_eq_of_le hL_le1 with hL_lt1 | hL_eq1
    · let m : ℝ := L * (1 - L) / 2; have hm : 0 < m := by positivity
      obtain ⟨S, hS⟩ := eventually_atTop.mp
        ((hL_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hL_lim)).eventually
          (Ioi_mem_nhds (show m < L * (1 - L) by dsimp [m]; nlinarith)))
      have hmono_g : MonotoneOn (fun t ↦ deriv v t + c * v t - m * t) (Ici S) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici S)
          ((hv.sol.continuous_deriv.add (continuous_const.mul hv.sol.continuous)).sub
            (continuous_const.mul continuous_id)).continuousOn
          (f' := fun s ↦ -invCutoff (v s) - m)
          (fun s _ ↦ (((hv.sol.hasDerivAt_deriv s).add ((hv.sol.hasDerivAt s).const_mul c)).sub
            ((hasDerivAt_id s).const_mul m)).congr_deriv (by ring) |>.hasDerivWithinAt)
          (fun s hs ↦ by
            rw [invCutoff_of_mem_Icc ⟨(hv_mem s).1.le, (hv_mem s).2.1.le⟩]
            linarith [hS s (interior_subset hs)])
      have hseq : ∀ n : ℕ, ∃ ξ ∈ Ioo (S + n) (S + n + 1),
          deriv v ξ = v (S + n + 1) - v (S + n) := fun n ↦ by
        obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope v (by linarith : S + n < S + n + 1)
          hv.sol.continuous.continuousOn hv.sol.differentiable.differentiableOn
        exact ⟨ξ, hξ, by simpa [show S + n + 1 - (S + n) = 1 by ring] using hsl⟩
      choose ξ hξ_mem hξ_d using hseq
      have hξ_top : Tendsto ξ atTop atTop := tendsto_atTop_mono (fun n ↦ (hξ_mem n).1.le)
        (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
      have hd_lim : Tendsto (fun n ↦ deriv v (ξ n)) atTop (𝓝 0) := by
        have h1 := hL_lim.comp ((tendsto_const_nhds (x := S).add_atTop
          tendsto_natCast_atTop_atTop).atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
        have h2 :=
          hL_lim.comp (tendsto_const_nhds (x := S).add_atTop tendsto_natCast_atTop_atTop)
        simpa using (h1.sub h2).congr fun n ↦ (hξ_d n).symm
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((hd_lim.add ((tendsto_const_nhds (x := c)).mul
        (hL_lim.comp hξ_top))).eventually
          (Iio_mem_nhds (show 0 + c * L < 1 + c * L by linarith)))
      obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop_add_const_left _
        (deriv v S + c * v S - m * S) (hξ_top.const_mul_atTop hm)).eventually
        (Ioi_mem_atTop (1 + c * L)))
      let k := max N M
      have hSk : S ≤ ξ k :=
        le_trans (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hξ_mem k).1.le
      have hineq := hmono_g self_mem_Ici hSk hSk
      have hNk := hN k (le_max_left N M); dsimp only [Function.comp_apply] at hNk
      linarith [hNk, hM k (le_max_right N M)]
    · -- Sturm comparison rules out `L = 1` for `0 < c < 2`.
      let δ : ℝ := (4 - c ^ 2) / 8; have hδ : 0 < δ := by dsimp [δ]; nlinarith
      let ω : ℝ := Real.sqrt δ; have hω : 0 < ω := Real.sqrt_pos.mpr hδ
      have hωsq : ω ^ 2 = δ := Real.sq_sqrt hδ.le
      obtain ⟨S, hS⟩ := eventually_atTop.mp
        (hL_lim.eventually (Ioi_mem_nhds (show 1 - δ < L by rw [hL_eq1]; linarith)))
      let q : ℝ → ℝ := fun s ↦ Real.exp (c * s / 2) * (1 - v s)
      let q' : ℝ → ℝ := fun s ↦ Real.exp (c * s / 2) * (c / 2 * (1 - v s) - deriv v s)
      let h : ℝ → ℝ := fun s ↦ Real.sin (ω * (s - S))
      let h' : ℝ → ℝ := fun s ↦ ω * Real.cos (ω * (s - S))
      have hq_pos : ∀ s, 0 < q s := fun s ↦
        mul_pos (Real.exp_pos _) (sub_pos.mpr (hv_mem s).2.1)
      have he_d : ∀ s, HasDerivAt (fun t : ℝ ↦ Real.exp (c * t / 2))
          (Real.exp (c * s / 2) * (c / 2)) s := fun s ↦ by
        simpa [Function.comp_def] using
          ((((hasDerivAt_id s).const_mul c).div_const 2).congr_deriv (by ring)).exp
      have hq_d : ∀ s, HasDerivAt q (q' s) s := fun s ↦
        ((he_d s).mul ((hv.sol.hasDerivAt s).const_sub 1)).congr_deriv (by dsimp [q']; ring)
      have hq'_d : ∀ s, HasDerivAt q'
          (Real.exp (c * s / 2) * (1 - v s) * (c ^ 2 / 4 - v s)) s := fun s ↦ by
        refine ((he_d s).mul ((((hv.sol.hasDerivAt s).const_sub 1).const_mul (c / 2)).sub
          (hv.sol.hasDerivAt_deriv s))).congr_deriv ?_
        simp only [Pi.sub_apply, invCutoff_of_mem_Icc ⟨(hv_mem s).1.le, (hv_mem s).2.1.le⟩]
        ring
      have hlin : ∀ s, HasDerivAt (fun t : ℝ ↦ ω * (t - S)) ω s := fun s ↦
        (((hasDerivAt_id s).sub_const S).const_mul ω).congr_deriv (by ring)
      have hW_d : ∀ s, HasDerivAt (fun t ↦ q' t * h t - q t * h' t)
          (Real.exp (c * s / 2) * (1 - v s) * (c ^ 2 / 4 - v s + ω ^ 2) * h s) s := fun s ↦
        (((hq'_d s).mul (hlin s).sin).sub
          ((hq_d s).mul ((hlin s).cos.const_mul ω))).congr_deriv
          (by dsimp [q, h, h']; ring)
      let B : ℝ := S + Real.pi / ω
      have hSB : S < B := lt_add_of_pos_right S (div_pos Real.pi_pos hω)
      have hW_anti : AntitoneOn (fun t ↦ q' t * h t - q t * h' t) (Icc S B) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc S B)
          (fun s _ ↦ (hW_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hW_d s).hasDerivWithinAt) fun s hs ↦ by
            have hs' : s ∈ Icc S B := interior_subset hs
            have hsin_nn : 0 ≤ h s := Real.sin_nonneg_of_nonneg_of_le_pi
              (mul_nonneg hω.le (sub_nonneg.mpr hs'.1))
              (by calc ω * (s - S) ≤ ω * (Real.pi / ω) :=
                    mul_le_mul_of_nonneg_left (by dsimp [B] at hs'; linarith [hs'.2]) hω.le
                _ = Real.pi := mul_div_cancel₀ _ hω.ne')
            have hcoeff : c ^ 2 / 4 - v s + ω ^ 2 < 0 := by
              have := hS s hs'.1; rw [hωsq]; dsimp [δ] at this ⊢; linarith
            exact mul_nonpos_of_nonpos_of_nonneg
              (mul_neg_of_pos_of_neg (hq_pos s) hcoeff).le hsin_nn
      have hle := hW_anti (left_mem_Icc.mpr hSB.le) (right_mem_Icc.mpr hSB.le) hSB.le
      dsimp only at hle
      have hWB : q' B * h B - q B * h' B = ω * q B := by
        dsimp [h, h', B]
        rw [show ω * (S + Real.pi / ω - S) = Real.pi by field_simp [hω.ne']; ring,
          Real.sin_pi, Real.cos_pi]; ring
      have hWS : q' S * h S - q S * h' S = -ω * q S := by dsimp [h, h']; simp; ring
      rw [hWB, hWS] at hle; nlinarith [hq_pos S, hq_pos B]
  obtain ⟨s₂, hs₂_dom, hs₂_ge⟩ := hex_ge1
  obtain ⟨sL, hsL_le, hsL_lt⟩ := ((eventually_le_atBot s₂).and
    (hv.tendsto_atBot.eventually (Iio_mem_nhds zero_lt_one))).exists
  obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc hsL_le hv.sol.continuous.continuousOn
    ⟨hsL_lt.le, hs₂_ge⟩
  exact ⟨s₁, hs₁_eq, ODE.saddleRisingDomain_lower hs₂_dom hs₁_mem.2⟩

/-- Convert any positive-speed normalized profile `U` (`0 < c`) into a global unstable saddle
branch `w` of `invCutoff` agreeing with `1 - U` on `(-∞, 0]`. -/
lemma exists_invBranch_of_profile {c : ℝ} (hc0 : 0 < c) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) :
    ∃ w : ℝ → ℝ, ODE.IsUnstableSaddleBranch invCutoff c w ∧
      (∀ z ≤ 0, w z = 1 - U z) ∧ (∀ z ≤ 0, deriv w z = -deriv U z) ∧
      (0 : ℝ) ∈ ODE.saddleRisingDomain w := by
  have hprop := profile_range_and_deriv_of_pos hc0 hU
  obtain ⟨hode, hlim, _, _⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
  let γ := ODE.dampedGlobalFlow invCutoff lipschitzWith_invCutoff c (1 - U 0, -deriv U 0)
  let w : ℝ → ℝ := fun s ↦ (γ s).1
  have hw_sol := ODE.isDampedSecondOrderSolution_dampedGlobalFlow_fst
    invCutoff lipschitzWith_invCutoff c (1 - U 0, -deriv U 0)
  have hdw : ∀ s, deriv w s = (γ s).2 := ODE.deriv_dampedGlobalFlow_fst
    invCutoff lipschitzWith_invCutoff c (1 - U 0, -deriv U 0)
  have hy_eq : ∀ s ≤ 0, (1 - U s, -deriv U s) = γ s :=
    eqOn_Iic_dampedGlobalFlow lipschitzWith_invCutoff c fun s hs ↦ by
      obtain ⟨h1, h2⟩ := tw_at hode hs
      rw [ODE.dampedPlanarField_apply]
      refine (h1.const_sub 1).prodMk (h2.neg.congr_deriv ?_)
      rw [invCutoff_of_mem_Icc ⟨by linarith [(hprop s hs).2.1], by linarith [(hprop s hs).1]⟩]
      ring
  have hw_eq : ∀ z ≤ 0, w z = 1 - U z := fun z hz ↦ (congrArg Prod.fst (hy_eq z hz)).symm
  have hdw_eq : ∀ z ≤ 0, deriv w z = -deriv U z := fun z hz ↦ by
    rw [hdw z]; exact (congrArg Prod.snd (hy_eq z hz)).symm
  have hdw_lim : Tendsto (deriv w) atBot (𝓝 0) := by
    have hH_anti : AntitoneOn (fun s ↦ hamiltonianZero (U s) (deriv U s)) (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
        (fun _ hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode hs).continuousAt.continuousWithinAt)
        (fun _ hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode (interior_subset hs)).hasDerivWithinAt)
        (fun s _ ↦ by nlinarith [sq_nonneg (deriv U s)])
    obtain ⟨ξ, hξ_le, hξ_bot, _, hH_seq⟩ := exists_seq_deriv_hamiltonian_tendsto hode hlim
    have hH_le : ∀ z ≤ 0, hamiltonianZero (U z) (deriv U z) ≤ 1 / 6 := fun z hz ↦
      ge_of_tendsto hH_seq ((hξ_bot.eventually (eventually_le_atBot z)).mono fun n hn ↦
        hH_anti (hξ_le n) hz hn)
    have hupper : Tendsto (fun z ↦ 1 / 3 - U z ^ 2 + 2 * U z ^ 3 / 3) atBot (𝓝 0) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ) / 3).sub (hlim.pow 2)).add
        (((tendsto_const_nhds (x := (2 : ℝ))).mul (hlim.pow 3)).div_const 3))
      rwa [show (1 : ℝ) / 3 - 1 ^ 2 + 2 * 1 ^ 3 / 3 = 0 by norm_num] at h1
    have hsq_lim : Tendsto (fun z ↦ deriv U z ^ 2) atBot (𝓝 0) :=
      squeeze_zero' (.of_forall fun _ ↦ sq_nonneg _)
        ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by
          have := hH_le z hz; rw [hamiltonianZero_def] at this; linarith) hupper
    have habs : Tendsto (fun z ↦ |deriv U z|) atBot (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs] using hsq_lim.sqrt
    exact habs.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ by
      rw [hdw_eq z hz, abs_of_neg (hprop z hz).2.2])
  have hw_dom : (0 : ℝ) ∈ ODE.saddleRisingDomain w :=
    ODE.mem_saddleRisingDomain_iff.mpr fun z hz ↦ by
      rw [hw_eq z hz, hdw_eq z hz]
      exact ⟨sub_pos.mpr (hprop z hz).2.1, neg_pos.mpr (hprop z hz).2.2⟩
  refine ⟨w, ODE.isUnstableSaddleBranch_iff.mpr ⟨hw_sol, ?_, hdw_lim, 0,
    ODE.mem_saddleRisingDomain_iff.mp hw_dom⟩, hw_eq, hdw_eq, hw_dom⟩
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim; rw [sub_self] at h1
  exact h1.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hw_eq z hz).symm)

/-- Existence and uniqueness on `(-∞, 0]` of the normalized mass-conserving profile for
`0 < c < 2`. -/
lemma exists_unique_profile_of_pos {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    ∃ U, IsNormalizedMassConservingProfile c U ∧
      ∀ V, IsNormalizedMassConservingProfile c V → ∀ z ≤ 0, V z = U z := by
  have hd0 : deriv invCutoff 0 < 0 := by rw [(hasDerivAt_invCutoff 0).deriv]; norm_num
  obtain ⟨v, hv⟩ := ODE.exists_isUnstableSaddleBranch_of_deriv_neg
    contDiff_invCutoff lipschitzWith_invCutoff invCutoff_zero hd0 c
  obtain ⟨s₁, hs₁_eq, hs₁_dom⟩ := invBranch_hits_one hc0 hc2 hv
  have hv_Icc : ∀ s ≤ s₁, v s ∈ Icc (0 : ℝ) 1 := fun s hs ↦
    ⟨((ODE.mem_saddleRisingDomain_iff.mp hs₁_dom) s hs).1.le,
     ((ODE.strictMonoOn_saddleRisingDomain hv.sol.differentiable).monotoneOn
       (ODE.saddleRisingDomain_lower hs₁_dom hs) hs₁_dom hs).trans_eq hs₁_eq⟩
  let F : ℝ → ℝ := fun s ↦ deriv v s - c * (1 - v s)
  have hF_deriv : ∀ s ≤ s₁, HasDerivAt F (v s * (1 - v s)) s := fun s hs ↦ by
    refine ((hv.sol.hasDerivAt_deriv s).sub
      (((hv.sol.hasDerivAt s).const_sub 1).const_mul c)).congr_deriv ?_
    rw [invCutoff_of_mem_Icc (hv_Icc s hs)]; ring
  have hF_cont : Continuous F :=
    hv.sol.continuous_deriv.sub (continuous_const.mul (continuous_const.sub hv.sol.continuous))
  have hF_mono : StrictMonoOn F (Iic s₁) := strictMonoOn_of_deriv_pos (convex_Iic s₁)
    hF_cont.continuousOn fun s hs ↦ by
      have hslt : s < s₁ := by simpa [interior_Iic] using hs
      rw [(hF_deriv s hslt.le).deriv]
      exact mul_pos ((ODE.mem_saddleRisingDomain_iff.mp hs₁_dom) s hslt.le).1 (sub_pos.mpr
        (hs₁_eq ▸ ODE.strictMonoOn_saddleRisingDomain hv.sol.differentiable
          (ODE.saddleRisingDomain_lower hs₁_dom hslt.le) hs₁_dom hslt))
  have hF_lim : Tendsto F atBot (𝓝 (-c)) := by
    simpa [F] using hv.tendsto_deriv_atBot.sub ((tendsto_const_nhds (x := c)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hv.tendsto_atBot))
  have hFs₁ : 0 < F s₁ := by
    dsimp [F]; rw [hs₁_eq]; simpa using ((ODE.mem_saddleRisingDomain_iff.mp hs₁_dom) s₁ le_rfl).2
  obtain ⟨sL, hsL_le, hsL_neg⟩ := ((eventually_le_atBot s₁).and
    (hF_lim.eventually (Iio_mem_nhds (neg_lt_zero.mpr hc0)))).exists
  obtain ⟨sStar, hsStar_mem, hsStar_eq⟩ := intermediate_value_Icc hsL_le hF_cont.continuousOn
    ⟨hsL_neg.le, hFs₁.le⟩
  have hsStar_lt : sStar < s₁ :=
    lt_of_le_of_ne hsStar_mem.2 fun h ↦ by rw [h] at hsStar_eq; linarith
  let U : ℝ → ℝ := fun z ↦ 1 - v (z + sStar)
  have hU_deriv : ∀ z, HasDerivAt U (-deriv v (z + sStar)) z := fun z ↦ by
    simpa [U, Function.comp_def] using
      ((hv.sol.hasDerivAt (z + sStar)).comp z ((hasDerivAt_id z).add_const sStar)).const_sub 1
  have hdU_eq : deriv U = fun z ↦ -deriv v (z + sStar) := funext fun z ↦ (hU_deriv z).deriv
  have hU_norm : IsNormalizedMassConservingProfile c U := by
    rw [isNormalizedMassConservingProfile_iff]
    refine ⟨(isTravellingWaveODE_iff c U).mpr fun z hz ↦ ⟨by rw [hdU_eq]; exact hU_deriv z, ?_⟩,
      ?_, ?_, fun z hz ↦ ?_⟩
    · rw [hdU_eq]
      refine (((hv.sol.hasDerivAt_deriv (z + sStar)).comp z
        ((hasDerivAt_id z).add_const sStar)).neg).congr_deriv ?_
      rw [invCutoff_of_mem_Icc (hv_Icc (z + sStar) (by linarith))]; dsimp [U]; ring
    · simpa [U] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (hv.tendsto_atBot.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := sStar))))
    · rw [hdU_eq]; dsimp [F, U] at hsStar_eq ⊢; simp only [zero_add]; linarith
    · have hzs : z + sStar < s₁ := by linarith
      have hlt : v (z + sStar) < 1 := hs₁_eq ▸
        ODE.strictMonoOn_saddleRisingDomain hv.sol.differentiable
          (ODE.saddleRisingDomain_lower hs₁_dom hzs.le) hs₁_dom hzs
      dsimp [U]; linarith
  refine ⟨U, hU_norm, fun V hV z hz ↦ ?_⟩
  obtain ⟨w, hw, hw_eq, hdw_eq, _⟩ := exists_invBranch_of_profile hc0 hV
  obtain ⟨h, hh, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch_of_deriv_neg
    contDiff_invCutoff lipschitzWith_invCutoff invCutoff_zero hd0 hv hw
  have hdw_shift : deriv w 0 = deriv v h := by
    have hcomp := (hv.sol.hasDerivAt (0 + h)).comp 0 ((hasDerivAt_id 0).add_const h)
    have hcomp' := (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq (.of_forall hh)
    simpa only [zero_add] using hcomp'.deriv
  have hh_lt : h < s₁ := by
    by_contra hge
    have hw_s₁ : w (s₁ - h) = 1 := by rw [hh (s₁ - h), sub_add_cancel, hs₁_eq]
    rw [hw_eq (s₁ - h) (by linarith)] at hw_s₁
    linarith [(profile_range_and_deriv_of_pos hc0 hV (s₁ - h) (by linarith)).1]
  have hFh : F h = 0 := by
    have h0 := hh 0; simp only [zero_add] at h0
    have hVflux := ((isNormalizedMassConservingProfile_iff c V).mp hV).2.2.1
    dsimp [F]; rw [← h0, ← hdw_shift, hw_eq 0 le_rfl, hdw_eq 0 le_rfl, hVflux]; ring
  have hh_eq : h = sStar := hF_mono.injOn hh_lt.le hsStar_lt.le (hFh.trans hsStar_eq.symm)
  have h1 := hw_eq z hz; rw [hh z, hh_eq] at h1; dsimp [U]; linarith

/-! ### 2. Receding Wave Existence, Uniqueness, and Bounds (`c < 0`) -/

/-- Any unstable saddle branch of `recCutoff M` (`M > 0`) at `c < 0` rises forever on all of `ℝ`
and satisfies `w(s) → +∞` as `s → +∞`. -/
lemma recBranch_rising_univ_and_unbounded {c M : ℝ} (hc : c < 0) (hM : 0 < M)
    {w : ℝ → ℝ} (hw : ODE.IsUnstableSaddleBranch (recCutoff M) c w) :
    ODE.saddleRisingDomain w = univ ∧ Tendsto w atTop atTop := by
  have huniv : ODE.saddleRisingDomain w = univ :=
    (saddleRisingDomain_eq_univ_or_exists_zero hw).resolve_right
      fun ⟨_, _, hpos, _, hf⟩ ↦ (recCutoff_neg_of_pos hM hpos).not_ge hf
  have hw_pos : ∀ s, 0 < w s ∧ 0 < deriv w s := fun s ↦ by
    have hs : s ∈ ODE.saddleRisingDomain w := by rw [huniv]; trivial
    exact (ODE.mem_saddleRisingDomain_iff.mp hs) s le_rfl
  have hdw_mono : Monotone (deriv w) := monotone_of_deriv_nonneg hw.sol.differentiable_deriv
    fun s ↦ by
      rw [(hw.sol.hasDerivAt_deriv s).deriv]
      nlinarith [recCutoff_neg_of_pos hM (hw_pos s).1, (hw_pos s).2]
  have hlin : ∀ s ≥ (0 : ℝ), w 0 + deriv w 0 * s ≤ w s := fun s hs ↦ by
    have hmono : MonotoneOn (fun t ↦ w t - deriv w 0 * t) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (hw.sol.continuous.sub (continuous_const.mul continuous_id)).continuousOn
        (f' := fun t ↦ deriv w t - deriv w 0)
        (fun t _ ↦ ((hw.sol.hasDerivAt t).sub
          ((hasDerivAt_id t).const_mul (deriv w 0))).congr_deriv (by ring) |>.hasDerivWithinAt)
        (fun t ht ↦ sub_nonneg.mpr (hdw_mono (interior_subset ht)))
    have hineq := hmono self_mem_Ici hs hs
    simp only [mul_zero, sub_zero] at hineq; linarith
  exact ⟨huniv, tendsto_atTop_mono' atTop ((eventually_ge_atTop (0 : ℝ)).mono hlin)
    (tendsto_atTop_add_const_left _ (w 0) (tendsto_id.const_mul_atTop (hw_pos 0).2))⟩

/-- Quantitative phase-velocity analysis for any receding unstable saddle branch `w` of
`recCutoff M` (`c < 0`, `M > √2 * (-c)`). -/
lemma recBranch_unique_truncation {c M : ℝ} (hc : c < 0)
    (hM_gt : Real.sqrt 2 * (-c) < M) {w : ℝ → ℝ}
    (hw : ODE.IsUnstableSaddleBranch (recCutoff M) c w) :
    (∀ x > 0, x ∈ w '' ODE.saddleRisingDomain w) ∧
    (∃! xStar : ℝ, 0 < xStar ∧ xStar ≤ M ∧
      ODE.phaseVelocityProfile w xStar = (-c) * (1 + xStar)) ∧
    (∀ xStar, 0 < xStar → xStar ≤ M →
      ODE.phaseVelocityProfile w xStar = (-c) * (1 + xStar) →
      Real.sqrt (2 * c ^ 2 + 1) < 1 + xStar ∧ 1 + xStar < 1 + Real.sqrt 2 * (-c)) := by
  have hM : 0 < M := lt_trans (mul_pos (Real.sqrt_pos.mpr two_pos) (neg_pos.mpr hc)) hM_gt
  obtain ⟨huniv, htop⟩ := recBranch_rising_univ_and_unbounded hc hM hw
  have himg : ∀ x > 0, x ∈ w '' ODE.saddleRisingDomain w := fun x hx ↦ by
    obtain ⟨sL, hsL⟩ := (hw.tendsto_atBot.eventually (Iio_mem_nhds hx)).exists
    obtain ⟨sR, hsR_ge, hsR_gt⟩ := ((eventually_ge_atTop sL).and
      (htop.eventually (Ioi_mem_atTop x))).exists
    obtain ⟨s, _, hsw⟩ := intermediate_value_Icc hsR_ge hw.sol.continuous.continuousOn
      ⟨hsL.le, hsR_gt.le⟩
    exact ⟨s, by rw [huniv]; trivial, hsw⟩
  let V : ℝ → ℝ := ODE.phaseVelocityProfile w
  have hV_pos : ∀ x > 0, 0 < V x := fun x hx ↦
    ODE.phaseVelocityProfile_pos hw.sol.differentiable (himg x hx)
  have hV_deriv : ∀ x > 0, HasDerivAt V (-c - recCutoff M x / V x) x := fun x hx ↦
    ODE.hasDerivAt_phaseVelocityProfile hw.sol (himg x hx)
  have hV_lim : Tendsto V (𝓝[>] 0) (𝓝 0) := ODE.tendsto_phaseVelocityProfile_zero hw
  have hid0 : Tendsto (id : ℝ → ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hV_gt_lin : ∀ x > 0, (-c) * x < V x := fun x hx ↦ by
    have hmono : StrictMonoOn (fun t ↦ V t - (-c) * t) (Ioi 0) :=
      strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun t ht ↦ ((hV_deriv t ht).continuousAt.sub
          (continuousAt_const.mul continuousAt_id)).continuousWithinAt)
        fun t ht ↦ by
          have ht' : 0 < t := by simpa [interior_Ioi] using ht
          have hd : HasDerivAt (fun s ↦ V s - (-c) * s) (-recCutoff M t / V t) t :=
            ((hV_deriv t ht').sub ((hasDerivAt_id t).const_mul (-c))).congr_deriv (by ring)
          rw [hd.deriv]
          exact div_pos (neg_pos.mpr (recCutoff_neg_of_pos hM ht')) (hV_pos t ht')
    have hlim0 : Tendsto (fun t ↦ V t - (-c) * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using hV_lim.sub ((tendsto_const_nhds (x := -c)).mul hid0)
    have hle : 0 ≤ V (x / 2) - (-c) * (x / 2) :=
      le_of_tendsto_of_tendsto hlim0 tendsto_const_nhds
        (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hx)) fun t ht ↦
          (hmono ht.1 (half_pos hx) ht.2).le)
    linarith [hmono (half_pos hx) hx (half_lt_self hx)]
  let G : ℝ → ℝ := fun x ↦ V x + c * (1 + x)
  have hG_deriv : ∀ x ∈ Ioc 0 M, HasDerivAt G (x * (1 + x) / V x) x := fun x hx ↦ by
    refine ((hV_deriv x hx.1).add
      (((hasDerivAt_id x).const_add 1).const_mul c)).congr_deriv ?_
    rw [recCutoff_of_mem_Icc ⟨hx.1.le, hx.2⟩]; ring
  have hG_mono : StrictMonoOn G (Ioc 0 M) := strictMonoOn_of_deriv_pos (convex_Ioc 0 M)
    (fun t ht ↦ (hG_deriv t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ by
      have ht' : t ∈ Ioo 0 M := by simpa [interior_Ioc] using ht
      rw [(hG_deriv t ⟨ht'.1, ht'.2.le⟩).deriv]
      exact div_pos (mul_pos ht'.1 (by linarith [ht'.1])) (hV_pos t ht'.1)
  have hG_lim : Tendsto G (𝓝[>] 0) (𝓝 c) := by
    simpa [G] using
      hV_lim.add ((tendsto_const_nhds (x := c)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hid0))
  let xB : ℝ := Real.sqrt 2 * (-c)
  have hxB_pos : 0 < xB := mul_pos (Real.sqrt_pos.mpr two_pos) (neg_pos.mpr hc)
  have hGxB_pos : 0 < G xB := by
    by_contra hnot; push Not at hnot
    have hmono_D : StrictMonoOn (fun x ↦ G x - x ^ 2 / (2 * (-c))) (Ioc 0 xB) :=
      strictMonoOn_of_deriv_pos (convex_Ioc 0 xB)
        (fun t ht ↦ ((hG_deriv t ⟨ht.1, ht.2.trans hM_gt.le⟩).continuousAt.sub
          ((continuousAt_id.pow 2).div_const _)).continuousWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Ioo 0 xB := by simpa [interior_Ioc] using ht
          have hGt_lt : G t < 0 := (hG_mono ⟨ht'.1, ht'.2.le.trans hM_gt.le⟩
            ⟨hxB_pos, hM_gt.le⟩ ht'.2).trans_le hnot
          have hVt_lt : V t < (-c) * (1 + t) := by dsimp [G] at hGt_lt; linarith
          have hd : HasDerivAt (fun x ↦ G x - x ^ 2 / (2 * (-c)))
              (t * (1 + t) / V t - t / (-c)) t :=
            ((hG_deriv t ⟨ht'.1, ht'.2.le.trans hM_gt.le⟩).sub
              (((hasDerivAt_pow 2 t).div_const (2 * (-c))).congr_deriv
                (by field_simp [hc.ne]; ring))).congr_deriv rfl
          rw [hd.deriv, sub_pos, div_lt_div_iff₀ (neg_pos.mpr hc) (hV_pos t ht'.1)]
          nlinarith [ht'.1]
    have hlimD : Tendsto (fun x ↦ G x - x ^ 2 / (2 * (-c))) (𝓝[>] 0) (𝓝 c) := by
      simpa using hG_lim.sub ((hid0.pow 2).div_const (2 * (-c)))
    have hle_half : c ≤ G (xB / 2) - (xB / 2) ^ 2 / (2 * (-c)) :=
      le_of_tendsto_of_tendsto hlimD tendsto_const_nhds
        (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hxB_pos)) fun t ht ↦
          (hmono_D ⟨ht.1, ht.2.le.trans (half_lt_self hxB_pos).le⟩
            ⟨half_pos hxB_pos, (half_lt_self hxB_pos).le⟩ ht.2).le)
    have hlt_B := hmono_D ⟨half_pos hxB_pos, (half_lt_self hxB_pos).le⟩
      ⟨hxB_pos, le_rfl⟩ (half_lt_self hxB_pos)
    have hxB_sq : xB ^ 2 / (2 * (-c)) = -c := by
      dsimp [xB]; rw [mul_pow, Real.sq_sqrt two_pos.le]; field_simp [hc.ne]
    linarith
  obtain ⟨xA, hxA_mem, hGxA_neg⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hxB_pos)).and
    (hG_lim.eventually (Iio_mem_nhds (show c < 0 from hc)))).exists
  obtain ⟨xStar, hxStar_mem, hGxStar⟩ := intermediate_value_Icc hxA_mem.2.le
    (fun t ht ↦
      (hG_deriv t ⟨hxA_mem.1.trans_le ht.1, ht.2.trans hM_gt.le⟩).continuousAt.continuousWithinAt)
    ⟨hGxA_neg.le, hGxB_pos.le⟩
  have hxStar_pos : 0 < xStar := hxA_mem.1.trans_le hxStar_mem.1
  have hxStar_ltB : xStar < xB :=
    lt_of_le_of_ne hxStar_mem.2 fun h ↦ by rw [h] at hGxStar; linarith
  have hGxStar_eq : V xStar = (-c) * (1 + xStar) := by dsimp [G] at hGxStar; linarith
  have hbounds : ∀ x, 0 < x → x ≤ M → V x = (-c) * (1 + x) →
      Real.sqrt (2 * c ^ 2 + 1) < 1 + x ∧ 1 + x < 1 + xB := fun x hx0 hxM hVx ↦ by
    have hGx : G x = 0 := by dsimp [G]; linarith
    have hx_eq : x = xStar := hG_mono.injOn ⟨hx0, hxM⟩
      ⟨hxStar_pos, hxStar_ltB.le.trans hM_gt.le⟩ (hGx.trans hGxStar.symm)
    have hx_ltB : x < xB := hx_eq ▸ hxStar_ltB
    have hanti_E : StrictAntiOn (fun t ↦ G t - (t + t ^ 2 / 2) / (-c)) (Ioc 0 x) :=
      strictAntiOn_of_deriv_neg (convex_Ioc 0 x)
        (fun t ht ↦ ((hG_deriv t ⟨ht.1, ht.2.trans hxM⟩).continuousAt.sub
          ((continuousAt_id.add
            ((continuousAt_id.pow 2).div_const 2)).div_const _)).continuousWithinAt)
        fun t ht ↦ by
          have ht' : t ∈ Ioo 0 x := by simpa [interior_Ioc] using ht
          have hd : HasDerivAt (fun s ↦ G s - (s + s ^ 2 / 2) / (-c))
              (t * (1 + t) / V t - (1 + t) / (-c)) t :=
            ((hG_deriv t ⟨ht'.1, ht'.2.le.trans hxM⟩).sub
              ((((hasDerivAt_id t).add ((hasDerivAt_pow 2 t).div_const 2)).div_const
                (-c)).congr_deriv (by ring))).congr_deriv rfl
          rw [hd.deriv, sub_neg, div_lt_div_iff₀ (hV_pos t ht'.1) (neg_pos.mpr hc)]
          nlinarith [hV_gt_lin t ht'.1, ht'.1]
    have hlimE : Tendsto (fun t ↦ G t - (t + t ^ 2 / 2) / (-c)) (𝓝[>] 0) (𝓝 c) := by
      simpa using hG_lim.sub ((hid0.add ((hid0.pow 2).div_const 2)).div_const (-c))
    have hge_half : G (x / 2) - (x / 2 + (x / 2) ^ 2 / 2) / (-c) ≤ c :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlimE
        (eventually_of_mem (Ioo_mem_nhdsGT (half_pos hx0)) fun t ht ↦
          (hanti_E ⟨ht.1, ht.2.le.trans (half_lt_self hx0).le⟩
            ⟨half_pos hx0, (half_lt_self hx0).le⟩ ht.2).le)
    have hlt_c : G x - (x + x ^ 2 / 2) / (-c) < c :=
      (hanti_E ⟨half_pos hx0, (half_lt_self hx0).le⟩ ⟨hx0, le_rfl⟩
        (half_lt_self hx0)).trans_le hge_half
    rw [hGx, zero_sub] at hlt_c
    have hsq : 2 * c ^ 2 + 1 < (1 + x) ^ 2 := by
      have hmul := mul_lt_mul_of_pos_right hlt_c (neg_pos.mpr hc)
      rw [neg_mul, div_mul_cancel₀ _ (neg_pos.mpr hc).ne'] at hmul; nlinarith
    exact ⟨(Real.sqrt_lt' (by linarith)).mpr hsq, by linarith⟩
  exact ⟨himg, ⟨xStar, ⟨hxStar_pos, hxStar_ltB.le.trans hM_gt.le, hGxStar_eq⟩,
    fun x ⟨hx0, hxM, hVx⟩ ↦ hG_mono.injOn ⟨hx0, hxM⟩
      ⟨hxStar_pos, hxStar_ltB.le.trans hM_gt.le⟩ (by dsimp [G]; linarith)⟩, hbounds⟩

/-- Convert any negative-speed normalized profile `U` (`c < 0`) with `U 0 - 1 ≤ M` into a global
unstable saddle branch `w` of `recCutoff M` agreeing with `U - 1` on `(-∞, 0]`. -/
lemma exists_recBranch_of_profile {c M : ℝ} (hc : c < 0) (hM : 0 < M) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) (hU0_le : U 0 - 1 ≤ M) :
    ∃ w : ℝ → ℝ, ODE.IsUnstableSaddleBranch (recCutoff M) c w ∧
      (∀ z ≤ 0, w z = U z - 1) ∧ (∀ z ≤ 0, deriv w z = deriv U z) ∧
      (0 : ℝ) ∈ ODE.saddleRisingDomain w := by
  have hprop := profile_range_and_deriv_of_neg hc hU
  obtain ⟨hode, hlim, _, _⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
  have hmono : MonotoneOn U (Iic 0) :=
    (strictMonoOn_of_deriv_pos (convex_Iic 0) (continuousOn_of_tw hode).1
      fun s hs ↦ (hprop s (interior_subset hs)).2).monotoneOn
  let γ := ODE.dampedGlobalFlow (recCutoff M) (lipschitzWith_recCutoff hM) c (U 0 - 1, deriv U 0)
  let w : ℝ → ℝ := fun s ↦ (γ s).1
  have hw_sol := ODE.isDampedSecondOrderSolution_dampedGlobalFlow_fst
    (recCutoff M) (lipschitzWith_recCutoff hM) c (U 0 - 1, deriv U 0)
  have hdw : ∀ s, deriv w s = (γ s).2 := ODE.deriv_dampedGlobalFlow_fst
    (recCutoff M) (lipschitzWith_recCutoff hM) c (U 0 - 1, deriv U 0)
  let y : ℝ → ℝ × ℝ := fun s ↦ (U s - 1, deriv U s)
  have hy_ode : ∀ s ≤ 0, HasDerivAt y (ODE.dampedPlanarField (recCutoff M) c (y s)) s :=
    fun s hs ↦ by
      obtain ⟨h1, h2⟩ := tw_at hode hs
      have hmem : U s - 1 ∈ Icc (0 : ℝ) M :=
        ⟨by linarith [(hprop s hs).1], by linarith [hmono hs le_rfl hs]⟩
      rw [ODE.dampedPlanarField_apply]
      refine (h1.sub_const 1).prodMk (h2.congr_deriv ?_)
      dsimp [y]; rw [recCutoff_of_mem_Icc hmem]; ring
  have hy_eq : ∀ s ≤ 0, y s = γ s :=
    eqOn_Iic_dampedGlobalFlow (lipschitzWith_recCutoff hM) c hy_ode
  have hw_eq : ∀ z ≤ 0, w z = U z - 1 := fun z hz ↦ (congrArg Prod.fst (hy_eq z hz)).symm
  have hdw_eq : ∀ z ≤ 0, deriv w z = deriv U z := fun z hz ↦ by
    rw [hdw z]; exact (congrArg Prod.snd (hy_eq z hz)).symm
  have hdw_lim : Tendsto (deriv w) atBot (𝓝 0) := by
    have hdU_mono : MonotoneOn (deriv U) (Iic 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic 0) (continuousOn_of_tw hode).2
        (fun s hs ↦ (tw_at hode (interior_subset hs)).2.hasDerivWithinAt)
        (fun s hs ↦ by
          have hs' := interior_subset hs
          nlinarith [(hprop s hs').1, (hprop s hs').2])
    obtain ⟨ξ, hξ_le, _, hξ_dlim, _⟩ := exists_seq_deriv_hamiltonian_tendsto hode hlim
    have hdU0 : Tendsto (deriv U) atBot (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨n, hn⟩ := (hξ_dlim.eventually (Iio_mem_nhds hε)).exists
      filter_upwards [eventually_le_atBot (ξ n)] with z hz
      rw [Real.dist_eq, sub_zero, abs_of_pos (hprop z (hz.trans (hξ_le n))).2]
      exact (hdU_mono (hz.trans (hξ_le n)) (hξ_le n) hz).trans_lt hn
    exact hdU0.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hdw_eq z hz).symm)
  have hw_dom : (0 : ℝ) ∈ ODE.saddleRisingDomain w :=
    ODE.mem_saddleRisingDomain_iff.mpr fun z hz ↦ by
      rw [hw_eq z hz, hdw_eq z hz]
      exact ⟨sub_pos.mpr (hprop z hz).1, (hprop z hz).2⟩
  refine ⟨w, ODE.isUnstableSaddleBranch_iff.mpr ⟨hw_sol, ?_, hdw_lim, 0,
    ODE.mem_saddleRisingDomain_iff.mp hw_dom⟩, hw_eq, hdw_eq, hw_dom⟩
  have h1 := hlim.sub (tendsto_const_nhds (x := (1 : ℝ)))
  rw [sub_self] at h1
  exact h1.congr' ((eventually_le_atBot (0 : ℝ)).mono fun z hz ↦ (hw_eq z hz).symm)

/-- Existence, uniqueness on `(-∞, 0]`, and explicit sharp bounds for the normalized receding
profile when `c < 0`. -/
lemma exists_unique_profile_of_neg {c : ℝ} (hc : c < 0) :
    ∃ U, IsNormalizedMassConservingProfile c U ∧
      Real.sqrt (2 * c ^ 2 + 1) < U 0 ∧ U 0 < 1 + Real.sqrt 2 * (-c) ∧
      ∀ V, IsNormalizedMassConservingProfile c V → ∀ z ≤ 0, V z = U z := by
  let M₀ : ℝ := 2 + 2 * (-c)
  have hM₀_gt : Real.sqrt 2 * (-c) < M₀ := by
    have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
    dsimp [M₀]; nlinarith
  have hM₀ : 0 < M₀ := by dsimp [M₀]; linarith
  have hd0 : deriv (recCutoff M₀) 0 < 0 := by
    rw [(hasDerivAt_recCutoff hM₀ 0).deriv, show (projIcc (0 : ℝ) M₀ hM₀.le 0 : ℝ) = 0 from
      congrArg Subtype.val (projIcc_left hM₀.le)]; norm_num
  obtain ⟨w, hw⟩ := ODE.exists_isUnstableSaddleBranch_of_deriv_neg
    (contDiff_recCutoff hM₀) (lipschitzWith_recCutoff hM₀) (recCutoff_zero hM₀.le) hd0 c
  obtain ⟨himg, ⟨xStar, ⟨hxStar_pos, hxStar_le, hVxStar⟩, _⟩, hbounds⟩ :=
    recBranch_unique_truncation hc hM₀_gt hw
  obtain ⟨sStar, hsStar_dom, hsStar_eq⟩ := himg xStar hxStar_pos
  have hdw_sStar : deriv w sStar = (-c) * (1 + xStar) := by
    rw [← ODE.phaseVelocityProfile_eq_deriv hw.sol.differentiable hsStar_dom, hsStar_eq, hVxStar]
  let U : ℝ → ℝ := fun z ↦ 1 + w (z + sStar)
  have hU_d : ∀ z, HasDerivAt U (deriv w (z + sStar)) z := fun z ↦ by
    simpa [U, Function.comp_def] using
      ((hw.sol.hasDerivAt (z + sStar)).comp z ((hasDerivAt_id z).add_const sStar)).const_add 1
  have hdU : deriv U = fun z ↦ deriv w (z + sStar) := funext fun z ↦ (hU_d z).deriv
  have hU_norm : IsNormalizedMassConservingProfile c U := by
    rw [isNormalizedMassConservingProfile_iff]
    refine ⟨(isTravellingWaveODE_iff c U).mpr fun z hz ↦ ?_, ?_, ?_, fun z hz ↦ ?_⟩
    · refine ⟨by rw [hdU]; exact hU_d z, ?_⟩
      rw [hdU]
      refine ((hw.sol.hasDerivAt_deriv (z + sStar)).comp z
        ((hasDerivAt_id z).add_const sStar)).congr_deriv ?_
      have hzs_le : z + sStar ≤ sStar := by linarith
      have hw_mem : w (z + sStar) ∈ Icc (0 : ℝ) M₀ :=
        ⟨((ODE.mem_saddleRisingDomain_iff.mp hsStar_dom) (z + sStar) hzs_le).1.le,
         ((ODE.strictMonoOn_saddleRisingDomain hw.sol.differentiable).monotoneOn
           (ODE.saddleRisingDomain_lower hsStar_dom hzs_le) hsStar_dom hzs_le).trans
             (hsStar_eq.le.trans hxStar_le)⟩
      rw [recCutoff_of_mem_Icc hw_mem]; dsimp [U]; ring
    · simpa [U] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (hw.tendsto_atBot.comp (tendsto_id.atBot_add (tendsto_const_nhds (x := sStar))))
    · rw [hdU]; dsimp [U]; simp only [zero_add, hsStar_eq, hdw_sStar]; ring
    · have := ((ODE.mem_saddleRisingDomain_iff.mp hsStar_dom) (z + sStar) (by linarith)).1
      dsimp [U]; linarith
  have hU0 : U 0 = 1 + xStar := by dsimp [U]; simp [hsStar_eq]
  have hbds := hbounds xStar hxStar_pos hxStar_le hVxStar
  refine ⟨U, hU_norm, hU0 ▸ hbds.1, hU0 ▸ hbds.2, fun V hV z hz ↦ ?_⟩
  let M : ℝ := max M₀ (V 0)
  have hM_gt : Real.sqrt 2 * (-c) < M := hM₀_gt.trans_le (le_max_left _ _)
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  have hU0_leM : U 0 - 1 ≤ M := by rw [hU0]; linarith [hxStar_le, le_max_left M₀ (V 0)]
  have hV0_leM : V 0 - 1 ≤ M := by linarith [le_max_right M₀ (V 0)]
  obtain ⟨wU, hwU, hwU_eq, hdwU_eq, hwU_dom⟩ := exists_recBranch_of_profile hc hM hU_norm hU0_leM
  obtain ⟨wV, hwV, hwV_eq, hdwV_eq, hwV_dom⟩ := exists_recBranch_of_profile hc hM hV hV0_leM
  have hd0M : deriv (recCutoff M) 0 < 0 := by
    rw [(hasDerivAt_recCutoff hM 0).deriv, show (projIcc (0 : ℝ) M hM.le 0 : ℝ) = 0 from
      congrArg Subtype.val (projIcc_left hM.le)]; norm_num
  obtain ⟨h, hh, _⟩ := ODE.exists_unique_shift_of_isUnstableSaddleBranch_of_deriv_neg
    (contDiff_recCutoff hM) (lipschitzWith_recCutoff hM) (recCutoff_zero hM.le) hd0M hwU hwV
  have htr : ∀ x, ODE.phaseVelocityProfile wV x = ODE.phaseVelocityProfile wU x := fun x ↦ by
    rw [show wV = fun s ↦ wU (s + h) from funext hh,
      ODE.phaseVelocityProfile_translate hwU.sol.differentiable h x]
  have hU_parts := (isNormalizedMassConservingProfile_iff c U).mp hU_norm
  have hV_parts := (isNormalizedMassConservingProfile_iff c V).mp hV
  have hVU : ODE.phaseVelocityProfile wU (U 0 - 1) = (-c) * (1 + (U 0 - 1)) := by
    calc ODE.phaseVelocityProfile wU (U 0 - 1)
        = ODE.phaseVelocityProfile wU (wU 0) := by rw [hwU_eq 0 le_rfl]
      _ = deriv wU 0 := ODE.phaseVelocityProfile_eq_deriv hwU.sol.differentiable hwU_dom
      _ = (-c) * (1 + (U 0 - 1)) := by rw [hdwU_eq 0 le_rfl, hU_parts.2.2.1]; ring
  have hVV : ODE.phaseVelocityProfile wU (V 0 - 1) = (-c) * (1 + (V 0 - 1)) := by
    calc ODE.phaseVelocityProfile wU (V 0 - 1)
        = ODE.phaseVelocityProfile wV (wV 0) := by rw [← htr, hwV_eq 0 le_rfl]
      _ = deriv wV 0 := ODE.phaseVelocityProfile_eq_deriv hwV.sol.differentiable hwV_dom
      _ = (-c) * (1 + (V 0 - 1)) := by rw [hdwV_eq 0 le_rfl, hV_parts.2.2.1]; ring
  obtain ⟨_, ⟨_, _, huniqM⟩, _⟩ := recBranch_unique_truncation hc hM_gt hwU
  have h0eq : V 0 - 1 = U 0 - 1 :=
    (huniqM (V 0 - 1) ⟨sub_pos.mpr (profile_range_and_deriv_of_neg hc hV 0 le_rfl).1,
      hV0_leM, hVV⟩).trans
      (huniqM (U 0 - 1) ⟨sub_pos.mpr (profile_range_and_deriv_of_neg hc hU_norm 0 le_rfl).1,
        hU0_leM, hVU⟩).symm
  have hV0_eq : V 0 = U 0 := by linarith
  exact eqOn_Iic_of_tw_eq hV_parts.1 hU_parts.1 le_rfl hV0_eq
    (by rw [hV_parts.2.2.1, hU_parts.2.2.1, hV0_eq]) z hz

/-! ### 3. Canonical Front-Density Curve `frontDensity` and Quantitative Bounds -/

/-- **Global existence and uniqueness of mass-conserving travelling-wave profiles** for every
wave speed `c < 2`. -/
theorem exists_unique_profile_of_lt_two {c : ℝ} (hc : c < 2) :
    ∃ U, IsNormalizedMassConservingProfile c U ∧
      ∀ V, IsNormalizedMassConservingProfile c V → ∀ z ≤ 0, V z = U z := by
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · obtain ⟨U, hU, _, _, huniq⟩ := exists_unique_profile_of_neg hneg; exact ⟨U, hU, huniq⟩
  · refine ⟨fun _ ↦ 1, isNormalized_of_isMassConservingTW
      (isMassConservingTW_const_one (f := fun _ ↦ 0) rfl), fun V hV ↦ eq_one_of_profile_zero hV⟩
  · exact exists_unique_profile_of_pos hpos hc

/-- The canonical front-density curve `c ↦ U*(c)` (Section 2.2, Fig. 3c): equal to `U(0)` for
the unique normalized mass-conserving travelling-wave profile when `c < 2`, and totalized to `0`
for `c ≥ 2`. -/
noncomputable def frontDensity (c : ℝ) : ℝ :=
  if h : c < 2 then (exists_unique_profile_of_lt_two h).choose 0 else 0

lemma frontDensity_def (c : ℝ) :
    frontDensity c = if h : c < 2 then (exists_unique_profile_of_lt_two h).choose 0 else 0 := by
  rfl

/-- For any normalized profile `U` of speed `c < 2`, `frontDensity c = U 0`. -/
lemma frontDensity_eq_of_profile {c : ℝ} (hc : c < 2) {U : ℝ → ℝ}
    (hU : IsNormalizedMassConservingProfile c U) : frontDensity c = U 0 := by
  rw [frontDensity_def, dite_eq_left hc]
  exact ((exists_unique_profile_of_lt_two hc).choose_spec.2 U hU 0 le_rfl).symm

/-- Every strictly positive mass-conserving travelling wave `U` of speed `c` has front density
`U(0) = frontDensity c`. -/
theorem frontDensity_eq_of_isMassConservingTW {c : ℝ} {f : ℝ → ℝ} {U : ℝ → ℝ}
    (hU : IsMassConservingTW c f U) : frontDensity c = U 0 :=
  frontDensity_eq_of_profile
    (lt_of_not_ge fun hge ↦ not_exists_isMassConservingTW_of_two_le hge f ⟨U, hU⟩)
    (isNormalized_of_isMassConservingTW hU)

/-- **Complete existence characterization** (Section 2.2 & Section 3): for any wave speed `c`
and boundary velocity law `f`, a strictly positive mass-conserving travelling wave of speed `c`
exists if and only if `c < 2` and `c = f (frontDensity c)`. -/
theorem exists_isMassConservingTW_iff (c : ℝ) (f : ℝ → ℝ) :
    (∃ U, IsMassConservingTW c f U) ↔ c < 2 ∧ c = f (frontDensity c) := by
  constructor
  · rintro ⟨U, hU⟩
    have hc : c < 2 :=
      lt_of_not_ge fun hge ↦ not_exists_isMassConservingTW_of_two_le hge f ⟨U, hU⟩
    rw [frontDensity_eq_of_isMassConservingTW hU]
    exact ⟨hc, ((isMassConservingTW_iff c f U).mp hU).2.2.2.1⟩
  · rintro ⟨hc, hfc⟩
    obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc
    have hU0 : frontDensity c = U 0 := frontDensity_eq_of_profile hc hU
    obtain ⟨hode, hlim, hflux, hpos⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
    exact ⟨U, (isMassConservingTW_iff c f U).mpr ⟨hode, hlim, hflux, hU0 ▸ hfc, hpos⟩⟩

/-- At zero wave speed, the front density equals the carrying capacity: `U*(0) = 1`. -/
@[simp]
theorem frontDensity_zero : frontDensity 0 = 1 :=
  frontDensity_eq_of_isMassConservingTW (isMassConservingTW_const_one (f := fun _ ↦ 0) rfl)

/-- For invading waves (`0 < c < 2`), the front density lies strictly in `(0, 1)`. -/
theorem frontDensity_mem_Ioo_of_pos {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    0 < frontDensity c ∧ frontDensity c < 1 := by
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
  rw [frontDensity_eq_of_profile hc2 hU]
  exact ⟨(profile_range_and_deriv_of_pos hc0 hU 0 le_rfl).1,
    (profile_range_and_deriv_of_pos hc0 hU 0 le_rfl).2.1⟩

/-- Explicit upper bound for invading front densities (`0 < c < 2`): `U*(c) < 1 - c² / 4`. -/
theorem frontDensity_lt_one_sub_sq_div_four {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    frontDensity c < 1 - c ^ 2 / 4 := by
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
  rw [frontDensity_eq_of_profile hc2 hU]; exact front_lt_one_sub_sq_div_four_of_profile hc0 hU

/-- For receding waves (`c < 0`), the front density exceeds the carrying capacity: `1 < U*(c)`. -/
theorem one_lt_frontDensity_of_neg {c : ℝ} (hc : c < 0) : 1 < frontDensity c := by
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two (hc.trans two_pos)
  rw [frontDensity_eq_of_profile (hc.trans two_pos) hU]
  exact (profile_range_and_deriv_of_neg hc hU 0 le_rfl).1

/-- Explicit lower bound for receding front densities (`c < 0`): `√(2 c² + 1) < U*(c)`. -/
theorem sqrt_two_mul_sq_add_one_lt_frontDensity {c : ℝ} (hc : c < 0) :
    Real.sqrt (2 * c ^ 2 + 1) < frontDensity c := by
  obtain ⟨U, hU, hlo, _, _⟩ := exists_unique_profile_of_neg hc
  rwa [frontDensity_eq_of_profile (hc.trans two_pos) hU]

/-- Explicit upper bound for receding front densities (`c < 0`): `U*(c) < 1 + √2 (-c)`. -/
theorem frontDensity_lt_one_add_sqrt_two_mul_neg {c : ℝ} (hc : c < 0) :
    frontDensity c < 1 + Real.sqrt 2 * (-c) := by
  obtain ⟨U, hU, _, hhi, _⟩ := exists_unique_profile_of_neg hc
  rwa [frontDensity_eq_of_profile (hc.trans two_pos) hU]

/-- Global upper envelope for all `c < 2`: `U*(c) < √2 * (2 - c)`. -/
theorem frontDensity_lt_sqrt_two_mul_two_sub {c : ℝ} (hc : c < 2) :
    frontDensity c < Real.sqrt 2 * (2 - c) := by
  have hsq2_gt1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
  rcases lt_trichotomy c 0 with hneg | rfl | hpos
  · linarith [frontDensity_lt_one_add_sqrt_two_mul_neg hneg]
  · rw [frontDensity_zero]; nlinarith
  · have h1 := frontDensity_lt_one_sub_sq_div_four hpos hc
    have h2 : 1 - c ^ 2 / 4 = (2 - c) * ((2 + c) / 4) := by ring
    nlinarith

/-- **Hamiltonian bound for invading waves (`0 < c < 2`)**: with `δ = 1 - U*(c)`,
`c² (1 - δ)² < δ² (1 - 2 δ / 3)`. -/
theorem hamiltonian_bound_of_pos {c : ℝ} (hc0 : 0 < c) (hc2 : c < 2) :
    let δ := 1 - frontDensity c
    c ^ 2 * (1 - δ) ^ 2 < δ ^ 2 * (1 - 2 * δ / 3) := by
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two hc2
  rw [frontDensity_eq_of_profile hc2 hU]
  have hprop := profile_range_and_deriv_of_pos hc0 hU
  obtain ⟨hode, hlim, hflux, _⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
  have hH_strictAnti : StrictAntiOn (fun s ↦ hamiltonianZero (U s) (deriv U s)) (Iic 0) :=
    strictAntiOn_of_deriv_neg (convex_Iic 0)
      (fun s hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode hs).continuousAt.continuousWithinAt)
      fun s hs ↦ by
        rw [(hasDerivAt_hamiltonianZero_of_tw hode (interior_subset hs)).deriv]
        nlinarith [sq_pos_of_ne_zero (hprop s (interior_subset hs)).2.2.ne]
  obtain ⟨ξ, hξ_le, hξ_bot, _, hH_seq⟩ := exists_seq_deriv_hamiltonian_tendsto hode hlim
  have hle_m1 : hamiltonianZero (U (-1)) (deriv U (-1)) ≤ 1 / 6 :=
    ge_of_tendsto hH_seq ((hξ_bot.eventually (eventually_le_atBot (-1 : ℝ))).mono fun n hn ↦
      hH_strictAnti.antitoneOn (hξ_le n) (by norm_num) hn)
  have hlt0 : hamiltonianZero (U 0) (deriv U 0) < 1 / 6 :=
    (hH_strictAnti (by norm_num : (-1 : ℝ) ≤ 0) le_rfl (by norm_num)).trans_le hle_m1
  rw [hamiltonianZero_def, hflux] at hlt0; dsimp only; nlinarith

/-- **Hamiltonian bound for receding waves (`c < 0`)**: with `w = U*(c) - 1`,
`w² (1 + 2 w / 3) < c² (1 + w)²`. -/
theorem hamiltonian_bound_of_neg {c : ℝ} (hc : c < 0) :
    let w := frontDensity c - 1
    w ^ 2 * (1 + 2 * w / 3) < c ^ 2 * (1 + w) ^ 2 := by
  obtain ⟨U, hU, _⟩ := exists_unique_profile_of_lt_two (hc.trans two_pos)
  rw [frontDensity_eq_of_profile (hc.trans two_pos) hU]
  have hprop := profile_range_and_deriv_of_neg hc hU
  obtain ⟨hode, hlim, hflux, _⟩ := (isNormalizedMassConservingProfile_iff c U).mp hU
  have hH_strictMono : StrictMonoOn (fun s ↦ hamiltonianZero (U s) (deriv U s)) (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0)
      (fun s hs ↦ (hasDerivAt_hamiltonianZero_of_tw hode hs).continuousAt.continuousWithinAt)
      fun s hs ↦ by
        rw [(hasDerivAt_hamiltonianZero_of_tw hode (interior_subset hs)).deriv]
        nlinarith [sq_pos_of_ne_zero (hprop s (interior_subset hs)).2.ne']
  obtain ⟨ξ, hξ_le, hξ_bot, _, hH_seq⟩ := exists_seq_deriv_hamiltonian_tendsto hode hlim
  have hge_m1 : 1 / 6 ≤ hamiltonianZero (U (-1)) (deriv U (-1)) :=
    le_of_tendsto hH_seq ((hξ_bot.eventually (eventually_le_atBot (-1 : ℝ))).mono fun n hn ↦
      hH_strictMono.monotoneOn (hξ_le n) (by norm_num) hn)
  have hgt0 : 1 / 6 < hamiltonianZero (U 0) (deriv U 0) :=
    hge_m1.trans_lt (hH_strictMono (by norm_num : (-1 : ℝ) ≤ 0) le_rfl (by norm_num))
  rw [hamiltonianZero_def, hflux] at hgt0; dsimp only; nlinarith

end Papers.arxiv_2607_02779
