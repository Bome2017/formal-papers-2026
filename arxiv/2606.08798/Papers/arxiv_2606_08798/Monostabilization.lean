module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Ismail Belgacem, "State-Feedback Control of Logistic-Based
Gene Regulatory Networks: Closed-Form Lyapunov Certificates, Monostabilization,
and Delay-Uniform Stability", arXiv:2606.08798 (2026-06-07),
https://arxiv.org/abs/2606.08798. Original paper copyright (c) 2026 Ismail
Belgacem, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2606_08798.CuspBistability

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Feedback Monostabilization of Scalar Bistable Logistic Switches

Formalization of proportional-feedback monostabilization for scalar logistic self-activation
switches and its Hill-function slope comparison from Ismail Belgacem,
*State-Feedback Control of Logistic-Based Gene Regulatory Networks: Closed-Form
Lyapunov Certificates, Monostabilization, and Delay-Uniform Stability* (`arXiv:2606.08798`),
covering:

1. **Feedback monostabilization threshold and global stability**:
   `LogisticGRN.monostabGainStar`, closed-loop amplification bound `κ * lam / (γ + K) ≤ 4`,
   unique equilibrium `xK ∈ (K * xd / (γ + K), (K * xd + κ) / (γ + K)) ⊆ (0, ∞)`, global
   Lyapunov stability and global attractivity on `[0, ∞)` for `K ≥ K*` (including at the
   critical gain `K = K*`), and global exponential convergence at rate
   `γ + K - κ * lam / 4 > 0` for `K > K*` (`LogisticGRN.feedback_monostabilization`).
2. **Subcritical bistability persistence and minimality of `K*`**:
   exact iff characterization of closed-loop bistability for `K < K*` via the shifted
   dimensionless threshold `lam * (θ - K * xd / (γ + K))`
   (`LogisticGRN.isScalarBistable_selfActClosedLoopField_iff`,
   `LogisticGRN.selfActClosedLoop_hasThreeEquilibria_iff`), explicit midpoint bistable
   witness, and exact minimality iff
   (`LogisticGRN.forall_unique_closedLoop_equilibrium_iff_monostabGainStar_le`).
3. **Engineering interpretation and Hill maximum slope**:
   excess-amplification formula `K* = γ * (η - 4) / 4`, vanishing at the cusp `η = 4`,
   closed-form maximum slope of `LogisticGRN.hillAct` at `LogisticGRN.hillMaxSlopePoint`,
   and strict global maximality on `[0, ∞)` (`LogisticGRN.deriv_hillAct_le_at_hillMaxSlopePoint`,
   `LogisticGRN.deriv_hillAct_eq_max_iff`).

## Main declarations

* `LogisticGRN.monostabGainStar`, `LogisticGRN.monostabGainStar_def`,
  `LogisticGRN.monostabGainStar_eq`, `LogisticGRN.monostabGainStar_at_cusp`,
  `LogisticGRN.monostabGainStar_pos_iff`.
* `LogisticGRN.closedLoopAmp_le_four_of_monostabGainStar_le`,
  `LogisticGRN.strictAnti_selfActClosedLoopField_of_monostabGainStar_le`,
  `LogisticGRN.existsUnique_selfActClosedLoopField_equilibrium`,
  `LogisticGRN.selfActClosedLoop_lyapunov_stable`,
  `LogisticGRN.selfActClosedLoop_tendsto_equilibrium`,
  `LogisticGRN.selfActClosedLoop_exp_decay_of_gt_monostabGainStar`,
  `LogisticGRN.feedback_monostabilization`.
* `LogisticGRN.four_lt_closedLoopAmp_of_lt_monostabGainStar`,
  `LogisticGRN.isScalarBistable_selfActClosedLoopField_iff`,
  `LogisticGRN.selfActClosedLoop_hasThreeEquilibria_iff`,
  `LogisticGRN.isScalarBistable_closedLoop_midpoint_of_lt_monostabGainStar`,
  `LogisticGRN.exists_bistable_closedLoop_of_lt_monostabGainStar`,
  `LogisticGRN.forall_unique_closedLoop_equilibrium_iff_monostabGainStar_le`.
* `LogisticGRN.hillMaxSlopePoint`, `LogisticGRN.hillMaxSlopePoint_def`,
  `LogisticGRN.hillMaxSlopePoint_pos`, `LogisticGRN.deriv_hillAct_zero`,
  `LogisticGRN.deriv_hillAct_hillMaxSlopePoint`,
  `LogisticGRN.deriv_hillAct_le_at_hillMaxSlopePoint`,
  `LogisticGRN.deriv_hillAct_eq_max_iff`.

## Source correspondence

- Source: `Paper_StateFeedback_arxiv.tex`.
- `\label{thm:monostab}`:
  `LogisticGRN.monostabGainStar`, `LogisticGRN.feedback_monostabilization`,
  `LogisticGRN.selfActClosedLoop_lyapunov_stable`,
  `LogisticGRN.selfActClosedLoop_tendsto_equilibrium`,
  `LogisticGRN.selfActClosedLoop_exp_decay_of_gt_monostabGainStar`,
  `LogisticGRN.isScalarBistable_selfActClosedLoopField_iff`,
  `LogisticGRN.selfActClosedLoop_hasThreeEquilibria_iff`,
  `LogisticGRN.isScalarBistable_closedLoop_midpoint_of_lt_monostabGainStar`,
  `LogisticGRN.exists_bistable_closedLoop_of_lt_monostabGainStar`,
  `LogisticGRN.forall_unique_closedLoop_equilibrium_iff_monostabGainStar_le`.
- `\label{rem:monostab}`, `\label{eq:Kstar_compact}`:
  `LogisticGRN.monostabGainStar_eq`, `LogisticGRN.monostabGainStar_at_cusp`,
  `LogisticGRN.hillMaxSlopePoint`, `LogisticGRN.deriv_hillAct_hillMaxSlopePoint`,
  `LogisticGRN.deriv_hillAct_le_at_hillMaxSlopePoint`, `LogisticGRN.deriv_hillAct_eq_max_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_08798

namespace LogisticGRN

open Filter Set
open scoped Topology

/-! ### Feedback monostabilization -/

section FeedbackMonostabilization

/-- Critical parameter-uniform monostabilization gain threshold
`K* = κ * lam / 4 - γ`. -/
noncomputable def monostabGainStar (κ γ lam : ℝ) : ℝ :=
  κ * lam / 4 - γ

/-- Unfolding identity for `LogisticGRN.monostabGainStar`. -/
theorem monostabGainStar_def (κ γ lam : ℝ) :
    monostabGainStar κ γ lam = κ * lam / 4 - γ :=
  rfl

/-- Dimensionless excess-amplification form `K* = γ * (κ * lam / γ - 4) / 4` for `0 < γ`. -/
theorem monostabGainStar_eq {γ : ℝ} (hγ : 0 < γ) (κ lam : ℝ) :
    monostabGainStar κ γ lam = γ * (κ * lam / γ - 4) / 4 := by
  rw [monostabGainStar_def]
  field_simp [hγ.ne']

/-- Vanishing of `LogisticGRN.monostabGainStar` at the cusp `κ * lam / γ = 4` (`0 < γ`). -/
theorem monostabGainStar_at_cusp {κ γ lam : ℝ} (hγ : 0 < γ) (hcusp : κ * lam / γ = 4) :
    monostabGainStar κ γ lam = 0 := by
  rw [monostabGainStar_eq hγ, hcusp]
  ring

/-- `0 < monostabGainStar κ γ lam` if and only if the open-loop amplification exceeds the cusp
value `4` (`0 < γ`). -/
theorem monostabGainStar_pos_iff {κ γ lam : ℝ} (hγ : 0 < γ) :
    0 < monostabGainStar κ γ lam ↔ 4 < κ * lam / γ := by
  rw [monostabGainStar_eq hγ]
  constructor
  · intro h
    have hmul : 0 < γ * (κ * lam / γ - 4) := by linarith
    have hsub : 0 < κ * lam / γ - 4 := pos_of_mul_pos_right hmul hγ.le
    linarith
  · intro h
    have hsub : 0 < κ * lam / γ - 4 := sub_pos.mpr h
    positivity

/-- Closed-loop dimensionless amplification satisfies `κ * lam / (γ + K) ≤ 4` whenever
`monostabGainStar κ γ lam ≤ K` (`0 < γ`, `0 ≤ K`). -/
theorem closedLoopAmp_le_four_of_monostabGainStar_le {κ γ lam K : ℝ}
    (hγ : 0 < γ) (hK0 : 0 ≤ K) (hK : monostabGainStar κ γ lam ≤ K) :
    κ * lam / (γ + K) ≤ 4 := by
  have hγK : 0 < γ + K := by linarith
  rw [div_le_iff₀ hγK]
  rw [monostabGainStar_def] at hK
  linarith

/-- For `monostabGainStar κ γ lam ≤ K` (`0 < κ`, `0 < lam`),
`selfActClosedLoopField κ γ θ lam K xd` is strictly decreasing on all of `ℝ` (including at the
critical threshold `K = K*`). -/
theorem strictAnti_selfActClosedLoopField_of_monostabGainStar_le {κ γ lam K : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (θ xd : ℝ)
    (hK : monostabGainStar κ γ lam ≤ K) :
    StrictAnti (selfActClosedLoopField κ γ θ lam K xd) := by
  have hneg_ne : ∀ x : ℝ, x ≠ θ →
      κ * lam * logisticAct θ lam x * (1 - logisticAct θ lam x) - (γ + K) < 0 := by
    intro x hx
    have hp_ne : logisticAct θ lam x ≠ 1 / 2 := by
      intro hp
      apply hx
      refine (logisticAct_strictMono θ hlam).injective ?_
      rw [hp, logisticAct_self]
      norm_num
    have hq_lt : logisticAct θ lam x * (1 - logisticAct θ lam x) < 1 / 4 :=
      lt_of_le_of_ne (mul_one_sub_le_quarter _) fun heq ↦
        hp_ne ((mul_one_sub_eq_quarter_iff _).mp heq)
    have hslope_lt : κ * lam * (logisticAct θ lam x * (1 - logisticAct θ lam x)) <
        κ * lam * (1 / 4) :=
      mul_lt_mul_of_pos_left hq_lt (mul_pos hκ hlam)
    rw [monostabGainStar_def] at hK
    linarith
  have hleft : StrictAntiOn (selfActClosedLoopField κ γ θ lam K xd) (Iic θ) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic θ)
    · exact fun x _ ↦
        (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd x).continuousAt.continuousWithinAt
    · exact fun x _ ↦
        (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd x).hasDerivWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      exact hneg_ne x hx.ne
  have hright : StrictAntiOn (selfActClosedLoopField κ γ θ lam K xd) (Ici θ) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici θ)
    · exact fun x _ ↦
        (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd x).continuousAt.continuousWithinAt
    · exact fun x _ ↦
        (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd x).hasDerivWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact hneg_ne x hx.ne'
  intro x y hxy
  rcases le_total y θ with hyθ | hyθ
  · exact hleft (hxy.le.trans hyθ) hyθ hxy
  · rcases le_total θ x with hxθ | hxθ
    · exact hright hxθ (hxθ.trans hxy.le) hxy
    · rcases hxθ.eq_or_lt with rfl | hx_lt
      · exact hright le_rfl hyθ hxy
      · rcases hyθ.eq_or_lt with rfl | hy_gt
        · exact hleft hx_lt.le le_rfl hxy
        · exact (hright le_rfl hyθ hy_gt).trans (hleft hx_lt.le le_rfl hx_lt)

/-- Existence and uniqueness of the closed-loop equilibrium for `monostabGainStar κ γ lam ≤ K`
(`0 < κ`, `0 < γ`, `0 < lam`, `0 ≤ K`). -/
theorem existsUnique_selfActClosedLoopField_equilibrium {κ γ lam K : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K) (θ xd : ℝ)
    (hK : monostabGainStar κ γ lam ≤ K) :
    ∃! xK : ℝ, selfActClosedLoopField κ γ θ lam K xd xK = 0 := by
  have hγK : 0 < γ + K := by linarith
  set a := K * xd / (γ + K)
  set b := (K * xd + κ) / (γ + K)
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hγK
  have hga : 0 < selfActClosedLoopField κ γ θ lam K xd a := by
    rw [selfActClosedLoopField_def]
    have hcancel : (γ + K) * a = K * xd := by dsimp [a]; field_simp [hγK.ne']
    have ha_pos : 0 < κ * logisticAct θ lam a := mul_pos hκ (logisticAct_pos θ lam a)
    linarith
  have hgb : selfActClosedLoopField κ γ θ lam K xd b < 0 := by
    rw [selfActClosedLoopField_def]
    have hcancel : (γ + K) * b = K * xd + κ := by dsimp [b]; field_simp [hγK.ne']
    have hlt1 : κ * logisticAct θ lam b < κ :=
      mul_lt_of_lt_one_right hκ (logisticAct_lt_one θ lam b)
    linarith
  have hcont : ContinuousOn (selfActClosedLoopField κ γ θ lam K xd) (Icc a b) :=
    fun x _ ↦ (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd x).continuousAt.continuousWithinAt
  obtain ⟨xK, _, hxK⟩ := intermediate_value_Icc' hab.le hcont ⟨hgb.le, hga.le⟩
  refine ⟨xK, hxK, fun y hy ↦ ?_⟩
  exact (strictAnti_selfActClosedLoopField_of_monostabGainStar_le hκ hlam θ xd hK).injective
    (hy.trans hxK.symm)

private lemma hasDerivWithinAt_abs_sub_of_strictAnti {g x : ℝ → ℝ} {xK t : ℝ}
    (hg_anti : StrictAnti g) (hxK : g xK = 0)
    (hx_deriv : HasDerivWithinAt x (g (x t)) (Ici t) t) :
    HasDerivWithinAt (fun u ↦ |x u - xK|) (-|g (x t)|) (Ici t) t := by
  have he : HasDerivWithinAt (fun u ↦ x u - xK) (g (x t)) (Ici t) t :=
    hx_deriv.sub_const xK
  have hnorm := ODE.hasDerivWithinAt_norm he
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.congr_deriv ?_
  rcases lt_trichotomy (x t) xK with hlt | heq | hgt
  · have hne : x t - xK ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hg_pos : 0 < g (x t) := hxK ▸ hg_anti hlt
    rw [ODE.normTangentPos_eq_inner_div_norm hne]
    simp only [Real.norm_eq_abs, inner, RCLike.re_to_real]
    rw [star_trivial, abs_of_neg (sub_neg.mpr hlt), abs_of_pos hg_pos]
    field_simp [hne]
  · rw [heq, sub_self, hxK, NormedSpace.normTangentPos_zero_left, Real.norm_eq_abs,
      abs_zero, neg_zero]
  · have hne : x t - xK ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hg_neg : g (x t) < 0 := hxK ▸ hg_anti hgt
    rw [ODE.normTangentPos_eq_inner_div_norm hne]
    simp only [Real.norm_eq_abs, inner, RCLike.re_to_real]
    rw [star_trivial, abs_of_pos (sub_pos.mpr hgt), abs_of_neg hg_neg]
    field_simp [hne]

private lemma antitoneOn_abs_sub_of_strictAnti {g x : ℝ → ℝ} {xK : ℝ}
    (hg_anti : StrictAnti g) (hxK : g xK = 0)
    (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0, HasDerivWithinAt x (g (x t)) (Ici t) t) :
    AntitoneOn (fun t ↦ |x t - xK|) (Ici 0) := by
  have hV_cont : ContinuousOn (fun t ↦ |x t - xK|) (Ici 0) :=
    (hx_cont.sub continuousOn_const).abs
  intro a ha b _ hab
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (V := fun t ↦ |x t - xK|) (V' := fun t ↦ -|g (x t)|) (lam := 0)
    (hV_cont.mono fun _ hs ↦ ha.trans hs)
    (fun s hs ↦ hasDerivWithinAt_abs_sub_of_strictAnti hg_anti hxK (hx_deriv s (ha.trans hs)))
    (fun s _ ↦ by simp) hab
  simpa using hle

/-- Global Lyapunov stability of the unique equilibrium `xK` of
`selfActClosedLoopField κ γ θ lam K xd` whenever `monostabGainStar κ γ lam ≤ K`. -/
theorem selfActClosedLoop_lyapunov_stable {κ γ lam K xd xK : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (θ : ℝ)
    (hK : monostabGainStar κ γ lam ≤ K)
    (hxK : selfActClosedLoopField κ γ θ lam K xd xK = 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ,
      ContinuousOn x (Ici 0) →
      (∀ t ≥ 0, HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
      |x 0 - xK| < δ → ∀ t ≥ 0, |x t - xK| < ε := by
  have hg_anti := strictAnti_selfActClosedLoopField_of_monostabGainStar_le hκ hlam θ xd hK
  intro ε hε
  refine ⟨ε, hε, fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
  have hanti := antitoneOn_abs_sub_of_strictAnti hg_anti hxK hx_cont
    (fun s hs ↦ (hx_deriv s hs).mono (Ici_subset_Ici.mpr hs))
  exact (hanti le_rfl ht ht).trans_lt hx0

/-- Global attractivity of the equilibrium `xK` of `selfActClosedLoopField κ γ θ lam K xd`
whenever `monostabGainStar κ γ lam ≤ K` (including at the critical threshold `K = K*`). -/
theorem selfActClosedLoop_tendsto_equilibrium {κ γ lam K xd xK : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (θ : ℝ)
    (hK : monostabGainStar κ γ lam ≤ K)
    (hxK : selfActClosedLoopField κ γ θ lam K xd xK = 0)
    {x : ℝ → ℝ} (hx_cont : ContinuousOn x (Ici 0))
    (hx_deriv : ∀ t ≥ 0,
      HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) :
    Tendsto x atTop (𝓝 xK) := by
  set g := selfActClosedLoopField κ γ θ lam K xd
  have hg_anti := strictAnti_selfActClosedLoopField_of_monostabGainStar_le hκ hlam θ xd hK
  have hx_right : ∀ t ≥ 0, HasDerivWithinAt x (g (x t)) (Ici t) t :=
    fun t ht ↦ (hx_deriv t ht).mono (Ici_subset_Ici.mpr ht)
  let V : ℝ → ℝ := fun t ↦ |x t - xK|
  have hV_cont : ContinuousOn V (Ici 0) := (hx_cont.sub continuousOn_const).abs
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_abs_sub_of_strictAnti hg_anti hxK hx_cont hx_right
  have hbdd : BddBelow (V '' Ici 0) := ⟨0, fun _ ⟨t, _, ht⟩ ↦ ht ▸ abs_nonneg _⟩
  let L : ℝ := sInf (V '' Ici 0)
  have hL_nonneg : 0 ≤ L := le_csInf ⟨V 0, 0, le_rfl, rfl⟩ fun _ ⟨_, _, ht⟩ ↦ ht ▸ abs_nonneg _
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hc1 : 0 < g (xK - L) := hxK ▸ hg_anti (by linarith)
    have hc2 : 0 < -g (xK + L) := neg_pos.mpr (hxK ▸ hg_anti (by linarith))
    let c : ℝ := min (g (xK - L)) (-g (xK + L))
    have hc_pos : 0 < c := lt_min hc1 hc2
    have hW_cont : ContinuousOn (fun t ↦ V t + c * t) (Ici 0) :=
      hV_cont.add (continuousOn_const.mul continuousOn_id)
    have hW_deriv : ∀ t ≥ 0,
        HasDerivWithinAt (fun u ↦ V u + c * u) (-|g (x t)| + c) (Ici t) t := fun t ht ↦
      (hasDerivWithinAt_abs_sub_of_strictAnti hg_anti hxK (hx_right t ht)).add
        (by simpa using ((hasDerivAt_id' t).const_mul c).hasDerivWithinAt)
    have hW_le : ∀ t ≥ 0, -|g (x t)| + c ≤ -0 * (V t + c * t) := by
      intro t ht
      have hVt : L ≤ V t := csInf_le hbdd ⟨t, ht, rfl⟩
      have hg_ge : c ≤ |g (x t)| := by
        rcases le_or_gt (x t) xK with hle | hgt
        · have hxt_le : x t ≤ xK - L := by
            dsimp [V] at hVt
            rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hVt
            linarith
          have hg_xt : g (xK - L) ≤ g (x t) := hg_anti.antitone hxt_le
          rw [abs_of_pos (hc1.trans_le hg_xt)]
          exact (min_le_left _ _).trans hg_xt
        · have hxt_ge : xK + L ≤ x t := by
            dsimp [V] at hVt
            rw [abs_of_pos (sub_pos.mpr hgt)] at hVt
            linarith
          have hg_xt : g (x t) ≤ g (xK + L) := hg_anti.antitone hxt_ge
          rw [abs_of_neg (by linarith)]
          exact (min_le_right _ _).trans (by linarith)
      linarith
    let T : ℝ := (V 0 + 1) / c
    have hT : 0 ≤ T := div_nonneg (by positivity) hc_pos.le
    have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hW_cont hW_deriv hW_le hT
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hbound
    have hcT : c * T = V 0 + 1 := by dsimp [T]; field_simp [hc_pos.ne']
    have hVT_nn : 0 ≤ V T := abs_nonneg _
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne_set : (V '' Ici (0 : ℝ)).Nonempty := ⟨V 0, 0, le_rfl, rfl⟩
  obtain ⟨_, ⟨T, hT0, rfl⟩, hVT⟩ := exists_lt_of_csInf_lt hne_set (by linarith [hL_zero])
  refine ⟨T, fun t ht ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hanti hT0 (hT0.trans ht) ht).trans_lt hVT

/-- For strict gain margin `monostabGainStar κ γ lam < K`, every trajectory on `[0, ∞)` converges
exponentially to the unique equilibrium `xK` at rate `γ + K - κ * lam / 4 > 0`. -/
theorem selfActClosedLoop_exp_decay_of_gt_monostabGainStar {κ γ lam K xd xK : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (θ : ℝ)
    (hK : monostabGainStar κ γ lam < K)
    (hxK : selfActClosedLoopField κ γ θ lam K xd xK = 0) :
    0 < γ + K - κ * lam / 4 ∧
      ∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
        (∀ t ≥ 0, HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
        ∀ t ≥ 0, |x t - xK| ≤ |x 0 - xK| * Real.exp (-(γ + K - κ * lam / 4) * t) := by
  set μ := γ + K - κ * lam / 4
  have hμ : 0 < μ := by
    rw [monostabGainStar_def] at hK
    dsimp [μ]
    linarith
  refine ⟨hμ, fun x hx_cont hx_deriv t ht ↦ ?_⟩
  set g := selfActClosedLoopField κ γ θ lam K xd
  have hg_anti := strictAnti_selfActClosedLoopField_of_monostabGainStar_le hκ hlam θ xd hK.le
  let h : ℝ → ℝ := g + fun y ↦ μ * y
  have hh_deriv : ∀ y : ℝ, HasDerivAt h
      (κ * lam * logisticAct θ lam y * (1 - logisticAct θ lam y) - (γ + K) + μ) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ μ * z) μ y := by
      simpa using (hasDerivAt_id' y).const_mul μ
    exact (hasDerivAt_selfActClosedLoopField κ γ θ lam K xd y).add hlin
  have hh_anti : Antitone h := by
    refine antitone_of_deriv_nonpos (fun y ↦ (hh_deriv y).differentiableAt) fun y ↦ ?_
    rw [(hh_deriv y).deriv]
    have hslope := mul_le_mul_of_nonneg_left (logisticAct_deriv_le_quarter θ hlam.le y) hκ.le
    dsimp [μ]
    linarith
  have hsec : ∀ y : ℝ, -|g y| ≤ -μ * |y - xK| := by
    intro y
    rcases le_or_gt y xK with hle | hgt
    · have hcmp : g xK + μ * xK ≤ g y + μ * y := hh_anti hle
      rw [hxK, zero_add] at hcmp
      have hgy_nn : 0 ≤ g y := by linarith [mul_le_mul_of_nonneg_left hle hμ.le]
      rw [abs_of_nonneg hgy_nn, abs_of_nonpos (sub_nonpos.mpr hle)]
      linarith
    · have hcmp : g y + μ * y ≤ g xK + μ * xK := hh_anti hgt.le
      rw [hxK, zero_add] at hcmp
      have hgy_np : g y ≤ 0 := by linarith [mul_le_mul_of_nonneg_left hgt.le hμ.le]
      rw [abs_of_nonpos hgy_np, abs_of_pos (sub_pos.mpr hgt)]
      linarith
  have hV_cont : ContinuousOn (fun s ↦ |x s - xK|) (Ici 0) :=
    (hx_cont.sub continuousOn_const).abs
  have hV_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ |x u - xK|) (-|g (x s)|) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_abs_sub_of_strictAnti hg_anti hxK
      ((hx_deriv s hs).mono (Ici_subset_Ici.mpr hs))
  simpa using ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul hV_cont hV_deriv
    (fun s _ ↦ hsec (x s)) ht

/-- **Feedback monostabilization above threshold**: for `0 < κ`, `0 < γ`, `0 < lam`, `0 ≤ K`,
`0 ≤ xd`, and any `θ : ℝ`, if `monostabGainStar κ γ lam ≤ K`, then `κ * lam / (γ + K) ≤ 4` and the
closed-loop scalar ODE has a unique equilibrium `xK`, which lies in
`Set.Ioo (K * xd / (γ + K)) ((K * xd + κ) / (γ + K)) ⊆ Set.Ioi 0`, is globally asymptotically
stable on `[0, ∞)` (both Lyapunov stable and globally attractive), and is globally exponentially
stable with rate `γ + K - κ * lam / 4 > 0` whenever `monostabGainStar κ γ lam < K`. -/
theorem feedback_monostabilization {κ γ lam K xd : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K) (hxd : 0 ≤ xd) (θ : ℝ)
    (hK : monostabGainStar κ γ lam ≤ K) :
    κ * lam / (γ + K) ≤ 4 ∧
      ∃! xK : ℝ, selfActClosedLoopField κ γ θ lam K xd xK = 0 ∧
        xK ∈ Ioo (K * xd / (γ + K)) ((K * xd + κ) / (γ + K)) ∧
        0 < xK ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
          (∀ t ≥ 0, HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
          0 ≤ x 0 → |x 0 - xK| < δ → ∀ t ≥ 0, 0 ≤ x t ∧ |x t - xK| < ε) ∧
        (∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
          (∀ t ≥ 0, HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
          0 ≤ x 0 → (∀ t ≥ 0, 0 ≤ x t) ∧ Tendsto x atTop (𝓝 xK)) ∧
        (monostabGainStar κ γ lam < K →
          0 < γ + K - κ * lam / 4 ∧
            ∀ x : ℝ → ℝ, ContinuousOn x (Ici 0) →
              (∀ t ≥ 0,
                HasDerivWithinAt x (selfActClosedLoopField κ γ θ lam K xd (x t)) (Ici 0) t) →
              ∀ t ≥ 0, |x t - xK| ≤ |x 0 - xK| * Real.exp (-(γ + K - κ * lam / 4) * t)) := by
  refine ⟨closedLoopAmp_le_four_of_monostabGainStar_le hγ hK0 hK, ?_⟩
  obtain ⟨xK, hxK, hxK_uniq⟩ :=
    existsUnique_selfActClosedLoopField_equilibrium hκ hγ hlam hK0 θ xd hK
  have hγK : 0 < γ + K := by linarith
  have hmem := selfActClosedLoopField_eq_zero_mem_Ioo hκ hγK θ lam hxK
  have hc_nn : 0 ≤ K * xd / (γ + K) := div_nonneg (mul_nonneg hK0 hxd) hγK.le
  have hxK_pos : 0 < xK := hc_nn.trans_lt hmem.1
  refine ⟨xK, ⟨hxK, hmem, hxK_pos,
    (fun ε hε ↦ by
      obtain ⟨δ, hδ, hstab⟩ := selfActClosedLoop_lyapunov_stable hκ hlam θ hK hxK ε hε
      exact ⟨δ, hδ, fun x hxc hxd' hx0 hxδ t ht ↦
        ⟨selfActClosedLoop_nonneg_of_nonneg hκ hγ hK0 hxd θ lam hxc
           (fun s hs ↦ (hxd' s hs).mono (Ici_subset_Ici.mpr hs)) hx0 ht,
         hstab x hxc hxd' hxδ t ht⟩⟩),
    (fun x hxc hxd' hx0 ↦
      ⟨fun t ht ↦ selfActClosedLoop_nonneg_of_nonneg hκ hγ hK0 hxd θ lam hxc
         (fun s hs ↦ (hxd' s hs).mono (Ici_subset_Ici.mpr hs)) hx0 ht,
       selfActClosedLoop_tendsto_equilibrium hκ hlam θ hK hxK hxc hxd'⟩),
    fun hK_gt ↦ selfActClosedLoop_exp_decay_of_gt_monostabGainStar hκ hlam θ hK_gt hxK⟩,
    fun y hy ↦ hxK_uniq y hy.1⟩

/-- Subcritical gain `K < monostabGainStar κ γ lam` (`0 < γ`, `0 ≤ K`) implies that the
closed-loop amplification exceeds `4`: `4 < κ * lam / (γ + K)`. -/
theorem four_lt_closedLoopAmp_of_lt_monostabGainStar {κ γ lam K : ℝ}
    (hγ : 0 < γ) (hK0 : 0 ≤ K) (hK : K < monostabGainStar κ γ lam) :
    4 < κ * lam / (γ + K) := by
  have hγK : 0 < γ + K := by linarith
  rw [lt_div_iff₀ hγK]
  rw [monostabGainStar_def] at hK
  linarith

/-- **Closed-loop bistability persistence (`IsScalarBistable` form)**: for `0 < κ`, `0 < γ`,
`0 < lam`, `0 ≤ K`, `0 ≤ xd`, and `K < monostabGainStar κ γ lam`, the closed-loop field
`selfActClosedLoopField κ γ θ lam K xd` is bistable if and only if the shifted dimensionless
threshold `lam * (θ - K * xd / (γ + K))` lies strictly inside
`(cuspPhiMinus (κ * lam / (γ + K)), cuspPhiPlus (κ * lam / (γ + K)))`. -/
theorem isScalarBistable_selfActClosedLoopField_iff {κ γ lam K xd : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K) (hxd : 0 ≤ xd) (θ : ℝ)
    (hK : K < monostabGainStar κ γ lam) :
    IsScalarBistable (selfActClosedLoopField κ γ θ lam K xd) ↔
      cuspPhiMinus (κ * lam / (γ + K)) < lam * (θ - K * xd / (γ + K)) ∧
        lam * (θ - K * xd / (γ + K)) < cuspPhiPlus (κ * lam / (γ + K)) := by
  have hγK : 0 < γ + K := by linarith
  have hηK : 4 < κ * lam / (γ + K) := four_lt_closedLoopAmp_of_lt_monostabGainStar hγ hK0 hK
  set c := K * xd / (γ + K)
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg hK0 hxd) hγK.le
  have hderiv_shift : ∀ y : ℝ,
      deriv (selfActClosedLoopField κ γ θ lam K xd) (y + c) =
        deriv (selfActOpenLoopField κ (γ + K) (θ - c) lam) y := by
    intro y
    rw [deriv_selfActClosedLoopField, deriv_selfActOpenLoopField, logisticAct_shift]
  have hiff_open := isScalarBistable_selfActOpenLoopField_iff hκ hγK hlam (θ - c)
  refine ⟨fun hbi ↦ ?_, fun hwin ↦ ?_⟩
  · rw [isScalarBistable_def] at hbi
    obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hzeros, _, _, _⟩ := hbi
    have hr : ∀ {x : ℝ}, selfActClosedLoopField κ γ θ lam K xd x = 0 →
        selfActOpenLoopField κ (γ + K) (θ - c) lam (x - c) = 0 := by
      intro x hx
      rw [← selfActClosedLoopField_shift hγK.ne', sub_add_cancel]
      exact hx
    have hcusp := (selfActOpenLoop_exists_three_roots_iff hκ hγK hlam (θ - c)).mp
      ⟨x₁ - c, x₂ - c, x₃ - c, by linarith, by linarith,
        hr ((hzeros x₁).mpr (Or.inl rfl)),
        hr ((hzeros x₂).mpr (Or.inr (Or.inl rfl))),
        hr ((hzeros x₃).mpr (Or.inr (Or.inr rfl)))⟩
    exact ⟨hcusp.2.1, hcusp.2.2⟩
  · have hopen_bi := hiff_open.mpr ⟨hηK, hwin.1, hwin.2⟩
    rw [isScalarBistable_def] at hopen_bi ⊢
    obtain ⟨y₁, y₂, y₃, hy₁, hy₁₂, hy₂₃, hy_zeros, hd₁, hd₂, hd₃⟩ := hopen_bi
    refine ⟨y₁ + c, y₂ + c, y₃ + c, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · intro x
      have hx_eq : x = (x - c) + c := by ring
      rw [hx_eq, selfActClosedLoopField_shift hγK.ne', hy_zeros (x - c)]
      constructor
      · rintro (h | h | h)
        · left; linarith
        · right; left; linarith
        · right; right; linarith
      · rintro (h | h | h)
        · left; linarith
        · right; left; linarith
        · right; right; linarith
    · rwa [hderiv_shift y₁]
    · rwa [hderiv_shift y₂]
    · rwa [hderiv_shift y₃]

/-- **Closed-loop bistability persistence (explicit three-equilibrium form)**: for `0 < κ`,
`0 < γ`, `0 < lam`, `0 ≤ K`, `0 ≤ xd`, and `K < monostabGainStar κ γ lam`, the closed loop admits
three distinct equilibria `0 ≤ x₁ < x₂ < x₃` (two locally stable, one unstable) if and only if
`cuspPhiMinus ηK < phiTildeK < cuspPhiPlus ηK`. -/
theorem selfActClosedLoop_hasThreeEquilibria_iff {κ γ lam K xd : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K) (hxd : 0 ≤ xd) (θ : ℝ)
    (hK : K < monostabGainStar κ γ lam) :
    (∃ x₁ x₂ x₃ : ℝ, 0 ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧
      selfActClosedLoopField κ γ θ lam K xd x₁ = 0 ∧
      selfActClosedLoopField κ γ θ lam K xd x₂ = 0 ∧
      selfActClosedLoopField κ γ θ lam K xd x₃ = 0 ∧
      deriv (selfActClosedLoopField κ γ θ lam K xd) x₁ < 0 ∧
      0 < deriv (selfActClosedLoopField κ γ θ lam K xd) x₂ ∧
      deriv (selfActClosedLoopField κ γ θ lam K xd) x₃ < 0) ↔
      cuspPhiMinus (κ * lam / (γ + K)) < lam * (θ - K * xd / (γ + K)) ∧
        lam * (θ - K * xd / (γ + K)) < cuspPhiPlus (κ * lam / (γ + K)) := by
  have hγK : 0 < γ + K := by linarith
  set c := K * xd / (γ + K)
  refine ⟨fun h ↦ ?_, fun hwin ↦ ?_⟩
  · obtain ⟨x₁, x₂, x₃, _, hx₁₂, hx₂₃, hr₁, hr₂, hr₃, _, _, _⟩ := h
    have hr : ∀ {x : ℝ}, selfActClosedLoopField κ γ θ lam K xd x = 0 →
        selfActOpenLoopField κ (γ + K) (θ - c) lam (x - c) = 0 := by
      intro x hx
      rw [← selfActClosedLoopField_shift hγK.ne', sub_add_cancel]
      exact hx
    have hcusp := (selfActOpenLoop_exists_three_roots_iff hκ hγK hlam (θ - c)).mp
      ⟨x₁ - c, x₂ - c, x₃ - c, by linarith, by linarith, hr hr₁, hr hr₂, hr hr₃⟩
    exact ⟨hcusp.2.1, hcusp.2.2⟩
  · have hbi := (isScalarBistable_selfActClosedLoopField_iff hκ hγ hlam hK0 hxd θ hK).mpr hwin
    rw [isScalarBistable_def] at hbi
    obtain ⟨x₁, x₂, x₃, hx₁, hx₁₂, hx₂₃, hzeros, hd₁, hd₂, hd₃⟩ := hbi
    exact ⟨x₁, x₂, x₃, hx₁.le, hx₁₂, hx₂₃,
      (hzeros x₁).mpr (Or.inl rfl), (hzeros x₂).mpr (Or.inr (Or.inl rfl)),
      (hzeros x₃).mpr (Or.inr (Or.inr rfl)), hd₁, hd₂, hd₃⟩

/-- **Subcritical bistability witness at the cusp midpoint**: for any `0 < κ`, `0 < γ`, `0 < lam`,
and `0 ≤ K < monostabGainStar κ γ lam`, choosing `xd = 0` and
`θ = (cuspPhiMinus (κ * lam / (γ + K)) + cuspPhiPlus (κ * lam / (γ + K))) / (2 * lam)` gives `0 < θ`
and a bistable closed-loop system. -/
theorem isScalarBistable_closedLoop_midpoint_of_lt_monostabGainStar {κ γ lam K : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K)
    (hK : K < monostabGainStar κ γ lam) :
    0 < (cuspPhiMinus (κ * lam / (γ + K)) + cuspPhiPlus (κ * lam / (γ + K))) / (2 * lam) ∧
      IsScalarBistable (selfActClosedLoopField κ γ
        ((cuspPhiMinus (κ * lam / (γ + K)) + cuspPhiPlus (κ * lam / (γ + K))) / (2 * lam))
        lam K 0) := by
  set ηK := κ * lam / (γ + K)
  have hηK : 4 < ηK := four_lt_closedLoopAmp_of_lt_monostabGainStar hγ hK0 hK
  have hpos : 0 < cuspPhiMinus ηK := cuspPhiMinus_pos hηK
  have hlt : cuspPhiMinus ηK < cuspPhiPlus ηK := cuspPhiMinus_lt_cuspPhiPlus hηK
  set θ := (cuspPhiMinus ηK + cuspPhiPlus ηK) / (2 * lam)
  have hθ : 0 < θ := div_pos (by linarith) (by positivity)
  refine ⟨hθ, (isScalarBistable_selfActClosedLoopField_iff hκ hγ hlam hK0 le_rfl θ hK).mpr ?_⟩
  have hphi : lam * (θ - K * 0 / (γ + K)) = (cuspPhiMinus ηK + cuspPhiPlus ηK) / 2 := by
    dsimp [θ]
    field_simp [hlam.ne']
    ring
  rw [hphi]
  exact ⟨by linarith, by linarith⟩

/-- **Minimality of `K*` (existential necessity)**: for any `0 < κ`, `0 < γ`, `0 < lam`, and
`0 ≤ K < monostabGainStar κ γ lam`, there exist `θ > 0` and `xd ≥ 0` for which the closed loop
remains bistable. -/
theorem exists_bistable_closedLoop_of_lt_monostabGainStar {κ γ lam K : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K)
    (hK : K < monostabGainStar κ γ lam) :
    ∃ θ > 0, ∃ xd ≥ 0, IsScalarBistable (selfActClosedLoopField κ γ θ lam K xd) := by
  obtain ⟨hθ, hbi⟩ := isScalarBistable_closedLoop_midpoint_of_lt_monostabGainStar hκ hγ hlam hK0 hK
  exact ⟨_, hθ, 0, le_rfl, hbi⟩

/-- **Minimality of `K*` (exact `iff`)**: for `0 < κ`, `0 < γ`, `0 < lam`, and `0 ≤ K`, the closed
loop has a unique nonnegative equilibrium for every `θ > 0` and `xd ≥ 0` if and only if
`monostabGainStar κ γ lam ≤ K`. -/
theorem forall_unique_closedLoop_equilibrium_iff_monostabGainStar_le {κ γ lam K : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hK0 : 0 ≤ K) :
    (∀ θ > 0, ∀ xd ≥ 0, ∃! x : ℝ, 0 ≤ x ∧ selfActClosedLoopField κ γ θ lam K xd x = 0) ↔
      monostabGainStar κ γ lam ≤ K := by
  refine ⟨fun hall ↦ ?_, fun hK θ _ xd hxd ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨θ, hθ, xd, hxd, hbi⟩ :=
      exists_bistable_closedLoop_of_lt_monostabGainStar hκ hγ hlam hK0 hlt
    rw [isScalarBistable_def] at hbi
    obtain ⟨x₁, x₂, _, hx₁, hx₁₂, _, hzeros, _, _, _⟩ := hbi
    obtain ⟨xstar, _, huniq⟩ := hall θ hθ xd hxd
    have heq1 := huniq x₁ ⟨hx₁.le, (hzeros x₁).mpr (Or.inl rfl)⟩
    have heq2 := huniq x₂ ⟨(hx₁.trans hx₁₂).le, (hzeros x₂).mpr (Or.inr (Or.inl rfl))⟩
    exact hx₁₂.ne (heq1.trans heq2.symm)
  · obtain ⟨xK, hxK, huniq⟩ :=
      existsUnique_selfActClosedLoopField_equilibrium hκ hγ hlam hK0 θ xd hK
    have hγK : 0 < γ + K := by linarith
    have hmem := selfActClosedLoopField_eq_zero_mem_Ioo hκ hγK θ lam hxK
    have hc_nn : 0 ≤ K * xd / (γ + K) := div_nonneg (mul_nonneg hK0 hxd) hγK.le
    exact ⟨xK, ⟨(hc_nn.trans_lt hmem.1).le, hxK⟩, fun y hy ↦ huniq y hy.2⟩

end FeedbackMonostabilization

/-! ### Engineering interpretation and Hill maximum slope -/

section HillMaxSlope

/-- Inflection / maximum-slope point `x* = θ * ((n - 1) / (n + 1)) ^ (1 / n)` of the activating
Hill function `hillAct θ n` for `1 < n`. -/
noncomputable def hillMaxSlopePoint (θ n : ℝ) : ℝ :=
  θ * ((n - 1) / (n + 1)) ^ (1 / n)

/-- Unfolding identity for `LogisticGRN.hillMaxSlopePoint`. -/
theorem hillMaxSlopePoint_def (θ n : ℝ) :
    hillMaxSlopePoint θ n = θ * ((n - 1) / (n + 1)) ^ (1 / n) :=
  rfl

/-- Strict positivity of `LogisticGRN.hillMaxSlopePoint θ n` for `0 < θ` and `1 < n`. -/
theorem hillMaxSlopePoint_pos {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n) :
    0 < hillMaxSlopePoint θ n := by
  rw [hillMaxSlopePoint_def]
  have hq : 0 < (n - 1) / (n + 1) := div_pos (by linarith) (by linarith)
  exact mul_pos hθ (Real.rpow_pos_of_pos hq (1 / n))

/-- Vanishing of `deriv (hillAct θ n) 0` for `0 < θ` and `1 < n`. -/
@[simp, grind =]
theorem deriv_hillAct_zero {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n) :
    deriv (hillAct θ n) 0 = 0 := by
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ n) 0 0 := by
    have h := Real.hasDerivAt_rpow_const (x := (0 : ℝ)) (p := n) (Or.inr hn.le)
    rwa [Real.zero_rpow (by linarith : n - 1 ≠ 0), mul_zero] at h
  have hden : HasDerivAt (fun y : ℝ ↦ y ^ n + θ ^ n) 0 0 := by
    simpa using hnum.add_const (θ ^ n)
  have hpos : (0 : ℝ) ^ n + θ ^ n ≠ 0 := by
    rw [Real.zero_rpow (by linarith : n ≠ 0), zero_add]
    exact (Real.rpow_pos_of_pos hθ n).ne'
  have hd : HasDerivAt (hillAct θ n) 0 0 := by
    rw [show hillAct θ n = fun y ↦ y ^ n / (y ^ n + θ ^ n) from funext (hillAct_def θ n)]
    convert hnum.div hden hpos using 1
    norm_num
  exact hd.deriv

/-- Exact closed-form maximum slope of `LogisticGRN.hillAct θ n` at `hillMaxSlopePoint θ n`
for `0 < θ` and `1 < n`, equal to
`((n + 1) ^ ((n + 1) / n) * (n - 1) ^ ((n - 1) / n)) / (4 * n * θ)`. -/
theorem deriv_hillAct_hillMaxSlopePoint {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n) :
    deriv (hillAct θ n) (hillMaxSlopePoint θ n) =
      ((n + 1) ^ ((n + 1) / n) * (n - 1) ^ ((n - 1) / n)) / (4 * n * θ) := by
  have hn0 : 0 < n := by linarith
  have hnm1 : 0 < n - 1 := by linarith
  have hnp1 : 0 < n + 1 := by linarith
  set q := (n - 1) / (n + 1)
  have hq : 0 < q := div_pos hnm1 hnp1
  set xStar := hillMaxSlopePoint θ n
  have hxStar : 0 < xStar := hillMaxSlopePoint_pos hθ hn
  rw [(hasDerivAt_hillAct hθ n hxStar).deriv]
  have hxStar_n : xStar ^ n = θ ^ n * q := by
    rw [show xStar = θ * q ^ (1 / n) from hillMaxSlopePoint_def θ n,
      Real.mul_rpow hθ.le (Real.rpow_nonneg hq.le _), ← Real.rpow_mul hq.le,
      one_div_mul_cancel hn0.ne', Real.rpow_one]
  have hxStar_nm1 : xStar ^ (n - 1) =
      (θ ^ n / θ) * ((n - 1) ^ ((n - 1) / n) / (n + 1) ^ ((n - 1) / n)) := by
    have hθ_pow : θ ^ (n - 1) = θ ^ n / θ := by
      rw [eq_div_iff hθ.ne', ← Real.rpow_add_one hθ.ne', sub_add_cancel]
    have hq_pow : (q ^ (1 / n)) ^ (n - 1) =
        (n - 1) ^ ((n - 1) / n) / (n + 1) ^ ((n - 1) / n) := by
      rw [← Real.rpow_mul hq.le, one_div_mul_eq_div,
        Real.div_rpow hnm1.le hnp1.le]
    rw [show xStar = θ * q ^ (1 / n) from hillMaxSlopePoint_def θ n,
      Real.mul_rpow hθ.le (Real.rpow_nonneg hq.le _), hθ_pow, hq_pow]
  have hden_eq : xStar ^ n + θ ^ n = θ ^ n * (2 * n / (n + 1)) := by
    rw [hxStar_n]
    dsimp [q]
    field_simp [hnp1.ne']
    ring
  have hnp1_sq : (n + 1) ^ (2 : ℕ) =
      (n + 1) ^ ((n + 1) / n) * (n + 1) ^ ((n - 1) / n) := by
    rw [← Real.rpow_add hnp1]
    have hexp : (n + 1) / n + (n - 1) / n = (2 : ℝ) := by
      field_simp [hn0.ne']
      ring
    rw [hexp, Real.rpow_two]
  have hθn_pos : 0 < θ ^ n := Real.rpow_pos_of_pos hθ n
  have hnp1_pow_pos : 0 < (n + 1) ^ ((n - 1) / n) := Real.rpow_pos_of_pos hnp1 _
  rw [hxStar_nm1, hden_eq]
  field_simp [hθ.ne', hn0.ne', hnp1.ne', hθn_pos.ne', hnp1_pow_pos.ne']
  rw [hnp1_sq]
  ring

private lemma hasDerivAt_hillSlopeKernel {θ n x : ℝ} (hθ : 0 < θ) (hx : 0 < x) :
    HasDerivAt (fun y ↦ y ^ (n - 1) / (y ^ n + θ ^ n) ^ 2)
      (x ^ (n - 2) * ((n - 1) * θ ^ n - (n + 1) * x ^ n) / (x ^ n + θ ^ n) ^ 3) x := by
  have hnum : HasDerivAt (fun y : ℝ ↦ y ^ (n - 1)) ((n - 1) * x ^ (n - 2)) x := by
    refine (Real.hasDerivAt_rpow_const (x := x) (p := n - 1) (Or.inl hx.ne')).congr_deriv ?_
    congr 2
    ring
  have hxn : HasDerivAt (fun y : ℝ ↦ y ^ n + θ ^ n) (n * x ^ (n - 1)) x := by
    simpa using (Real.hasDerivAt_rpow_const (x := x) (p := n) (Or.inl hx.ne')).add_const (θ ^ n)
  have hden : HasDerivAt (fun y : ℝ ↦ (y ^ n + θ ^ n) ^ 2)
      (2 * (x ^ n + θ ^ n) * (n * x ^ (n - 1))) x := by
    convert hxn.mul hxn using 1
    · ext y; simp only [Pi.mul_apply]; ring
    · ring
  have hsum_pos : 0 < x ^ n + θ ^ n :=
    add_pos (Real.rpow_pos_of_pos hx n) (Real.rpow_pos_of_pos hθ n)
  refine (hnum.div hden (pow_ne_zero 2 hsum_pos.ne')).congr_deriv ?_
  have hrpow : (x ^ (n - 1)) ^ 2 = x ^ (n - 2) * x ^ n := by
    rw [sq, ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  field_simp [hsum_pos.ne']
  rw [hrpow]
  ring

private lemma strictMonoOn_hillSlopeKernel {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n) :
    StrictMonoOn (fun y ↦ y ^ (n - 1) / (y ^ n + θ ^ n) ^ 2)
      (Ioc 0 (hillMaxSlopePoint θ n)) := by
  have hn0 : 0 < n := by linarith
  have hnp1 : 0 < n + 1 := by linarith
  have hq : 0 < (n - 1) / (n + 1) := div_pos (by linarith) hnp1
  have hxStar_n : (hillMaxSlopePoint θ n) ^ n = θ ^ n * ((n - 1) / (n + 1)) := by
    rw [hillMaxSlopePoint_def, Real.mul_rpow hθ.le (Real.rpow_nonneg hq.le _),
      ← Real.rpow_mul hq.le, one_div_mul_cancel hn0.ne', Real.rpow_one]
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 (hillMaxSlopePoint θ n))
  · intro x hx
    exact (hasDerivAt_hillSlopeKernel hθ hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (hasDerivAt_hillSlopeKernel hθ hx.1).hasDerivWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    have hxn_lt : x ^ n < (hillMaxSlopePoint θ n) ^ n :=
      Real.rpow_lt_rpow hx.1.le hx.2 hn0
    have hdiff_pos : 0 < (n - 1) * θ ^ n - (n + 1) * x ^ n := by
      have hmul : (n + 1) * x ^ n < (n - 1) * θ ^ n := by
        calc
          (n + 1) * x ^ n < (n + 1) * (hillMaxSlopePoint θ n) ^ n :=
            mul_lt_mul_of_pos_left hxn_lt hnp1
          _ = (n - 1) * θ ^ n := by
            rw [hxStar_n]
            field_simp [hnp1.ne']
      linarith
    have hxpow_pos : 0 < x ^ (n - 2) := Real.rpow_pos_of_pos hx.1 (n - 2)
    have hden_pos : 0 < (x ^ n + θ ^ n) ^ 3 :=
      pow_pos (add_pos (Real.rpow_pos_of_pos hx.1 n) (Real.rpow_pos_of_pos hθ n)) 3
    exact div_pos (mul_pos hxpow_pos hdiff_pos) hden_pos

private lemma strictAntiOn_hillSlopeKernel {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n) :
    StrictAntiOn (fun y ↦ y ^ (n - 1) / (y ^ n + θ ^ n) ^ 2)
      (Ici (hillMaxSlopePoint θ n)) := by
  have hn0 : 0 < n := by linarith
  have hnp1 : 0 < n + 1 := by linarith
  have hq : 0 < (n - 1) / (n + 1) := div_pos (by linarith) hnp1
  have hxStar_pos := hillMaxSlopePoint_pos hθ hn
  have hxStar_n : (hillMaxSlopePoint θ n) ^ n = θ ^ n * ((n - 1) / (n + 1)) := by
    rw [hillMaxSlopePoint_def, Real.mul_rpow hθ.le (Real.rpow_nonneg hq.le _),
      ← Real.rpow_mul hq.le, one_div_mul_cancel hn0.ne', Real.rpow_one]
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici (hillMaxSlopePoint θ n))
  · intro x hx
    exact (hasDerivAt_hillSlopeKernel hθ (hxStar_pos.trans_le hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact (hasDerivAt_hillSlopeKernel hθ (hxStar_pos.trans hx)).hasDerivWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := hxStar_pos.trans hx
    have hxn_gt : (hillMaxSlopePoint θ n) ^ n < x ^ n :=
      Real.rpow_lt_rpow hxStar_pos.le hx hn0
    have hdiff_neg : (n - 1) * θ ^ n - (n + 1) * x ^ n < 0 := by
      have hmul : (n - 1) * θ ^ n < (n + 1) * x ^ n := by
        calc
          (n - 1) * θ ^ n = (n + 1) * (hillMaxSlopePoint θ n) ^ n := by
            rw [hxStar_n]
            field_simp [hnp1.ne']
          _ < (n + 1) * x ^ n := mul_lt_mul_of_pos_left hxn_gt hnp1
      linarith
    have hxpow_pos : 0 < x ^ (n - 2) := Real.rpow_pos_of_pos hx_pos (n - 2)
    have hden_pos : 0 < (x ^ n + θ ^ n) ^ 3 :=
      pow_pos (add_pos (Real.rpow_pos_of_pos hx_pos n) (Real.rpow_pos_of_pos hθ n)) 3
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hxpow_pos hdiff_neg) hden_pos

/-- Global maximum-slope inequality on `[0, ∞)` for the activating Hill function (`0 < θ`,
`1 < n`): `deriv (hillAct θ n) x ≤ deriv (hillAct θ n) (hillMaxSlopePoint θ n)` for all `x ≥ 0`. -/
theorem deriv_hillAct_le_at_hillMaxSlopePoint {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n)
    {x : ℝ} (hx : 0 ≤ x) :
    deriv (hillAct θ n) x ≤ deriv (hillAct θ n) (hillMaxSlopePoint θ n) := by
  have hxStar_pos := hillMaxSlopePoint_pos hθ hn
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [deriv_hillAct_zero hθ hn, deriv_hillAct_hillMaxSlopePoint hθ hn]
    have h1 : 0 < (n + 1) ^ ((n + 1) / n) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < (n - 1) ^ ((n - 1) / n) := Real.rpow_pos_of_pos (by linarith) _
    have h3 : 0 < 4 * n * θ := by positivity
    positivity
  · rw [(hasDerivAt_hillAct hθ n hx_pos).deriv, (hasDerivAt_hillAct hθ n hxStar_pos).deriv]
    have hc : 0 ≤ n * θ ^ n := mul_nonneg (by linarith) (Real.rpow_pos_of_pos hθ n).le
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hc
    rcases le_or_gt x (hillMaxSlopePoint θ n) with hle | hgt
    · exact (strictMonoOn_hillSlopeKernel hθ hn).monotoneOn
        ⟨hx_pos, hle⟩ ⟨hxStar_pos, le_rfl⟩ hle
    · exact (strictAntiOn_hillSlopeKernel hθ hn).antitoneOn
        le_rfl hgt.le hgt.le

/-- Equality in `LogisticGRN.deriv_hillAct_le_at_hillMaxSlopePoint` on `[0, ∞)` holds if and only
if `x = hillMaxSlopePoint θ n` (`0 < θ`, `1 < n`). -/
theorem deriv_hillAct_eq_max_iff {θ n : ℝ} (hθ : 0 < θ) (hn : 1 < n)
    {x : ℝ} (hx : 0 ≤ x) :
    deriv (hillAct θ n) x = deriv (hillAct θ n) (hillMaxSlopePoint θ n) ↔
      x = hillMaxSlopePoint θ n := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hxStar_pos := hillMaxSlopePoint_pos hθ hn
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [deriv_hillAct_zero hθ hn, deriv_hillAct_hillMaxSlopePoint hθ hn] at heq
    have h1 : 0 < (n + 1) ^ ((n + 1) / n) := Real.rpow_pos_of_pos (by linarith) _
    have h2 : 0 < (n - 1) ^ ((n - 1) / n) := Real.rpow_pos_of_pos (by linarith) _
    have h3 : 0 < 4 * n * θ := by positivity
    have hmax_pos : 0 < ((n + 1) ^ ((n + 1) / n) * (n - 1) ^ ((n - 1) / n)) / (4 * n * θ) :=
      div_pos (mul_pos h1 h2) h3
    linarith
  · rw [(hasDerivAt_hillAct hθ n hx_pos).deriv, (hasDerivAt_hillAct hθ n hxStar_pos).deriv,
      mul_div_assoc, mul_div_assoc] at heq
    have hc : n * θ ^ n ≠ 0 :=
      (mul_pos (by linarith) (Real.rpow_pos_of_pos hθ n)).ne'
    have hker := mul_left_cancel₀ hc heq
    rcases lt_trichotomy x (hillMaxSlopePoint θ n) with hlt | rfl | hgt
    · have hlt_k := strictMonoOn_hillSlopeKernel hθ hn ⟨hx_pos, hlt.le⟩ ⟨hxStar_pos, le_rfl⟩ hlt
      dsimp at hlt_k
      linarith
    · rfl
    · have hgt_k := strictAntiOn_hillSlopeKernel hθ hn le_rfl hgt.le hgt
      dsimp at hgt_k
      linarith

end HillMaxSlope

end LogisticGRN

end Papers.arxiv_2606_08798

end
