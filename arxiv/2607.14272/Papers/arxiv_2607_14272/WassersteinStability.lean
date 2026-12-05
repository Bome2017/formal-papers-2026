module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingdong Zhang, Xinze Li, Yize Jiang, Luan
   Yang, Minkai Xu, Junhong Liu, "Lyapunov Guidance: A Unified Framework for Stabilizing
   Generative Flows", arXiv:2607.14272 (v1), https://arxiv.org/abs/2607.14272. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2607_14272.Contraction
public import Papers.arxiv_2607_14272.FlowMatching
public import Papers.arxiv_2607_14272.Stability
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

import TauCeti.Analysis.Calculus.Gradient

/-!
# Wasserstein Initial-Distribution Robustness for Guided Flows (`arXiv:2607.14272v1`)

Formalization of sublevel forward invariance, trajectory contraction, and Wasserstein $W_p$ and
$W_2$ initial-distribution robustness for guided probability flows, together with a concrete
non-degenerate 2D anisotropic witness, in Appendix B-D of Jingdong Zhang, Xinze Li, Yize Jiang,
Luan Yang, Minkai Xu, and Junhong Liu, *Lyapunov Guidance: A Unified Framework for Stabilizing
Generative Flows* (`arXiv:2607.14272v1`).

## Main declarations

- **Sublevel forward invariance and trajectory contraction**:
  - `mem_sublevelSet_of_lyapunov_nonpos`, `mem_sublevelSet_of_lyapunov_nonpos_nhds`,
    `mem_sublevelSet_flowMap_of_lyapunov_nonpos`: forward invariance of `sublevelSet V ρ` along
    trajectories and `flowMap` orbits.
  - `norm_sub_le_exp_mul_of_contraction`, `norm_flowMap_sub_le_exp_mul`: exponential trajectory
    contraction `‖x t - y t‖ ≤ exp (-δ * (t - t₀)) * ‖x t₀ - y t₀‖` via Grönwall comparison.
- **Wasserstein $W_p$ and $W_2$ initial-distribution robustness**:
  - `wassersteinEDist_pushforward_le_of_contraction`,
    `wassersteinDist_pushforward_le_of_contraction`,
    `wassersteinDist_pushforward_le_of_hasFiniteMoment`: pushforward contraction for
    `TauCeti.wassersteinEDist` and its real-valued `.toReal` counterpart on measurable domains.
  - `wassersteinTwo_robustness_of_nonautonomousFlow`,
    `wassersteinTwo_robustness_of_nonautonomousFlow_on_Icc`,
    `wassersteinTwo_robustness_of_lyapunov_gain`,
    `wassersteinTwo_robustness_of_lyapunov_gain_Icc`: end-to-end $W_2$ exponential stability for
    `flowMap` and Lyapunov-guided vector fields on `E` and on convex forward-invariant sublevel
    sets `sublevelSet V ρ`.
- **Concrete non-degenerate 2D anisotropic witness**:
  - `witnessAnisoV`, `witnessAnisoV_def`, `witnessAnisoDrift`, `witnessAnisoDrift_def`,
    `witnessAnisoGain`, `witnessAnisoGain_apply`, `witnessAnisoField`, `witnessAnisoField_def`,
    `gradient_witnessAnisoV`, `witnessAnisoField_apply`, `contraction_witnessAnisoField`,
    `continuous_witnessAnisoField`, `lipschitzWith_witnessAnisoField`, `bound_witnessAnisoField`,
    `mem_sublevelSet_flowMap_witnessAnisoField`, `witnessInitDist₀`, `witnessInitDist₁`,
    `one_le_wassersteinEDist_witness_and_ne_top`, `wassersteinTwo_robustness_witness`.

## Source correspondence

- `main.tex` (`arXiv:2607.14272v1`), Appendix B-D, Theorem
  *Robustness to the Initial Distribution* and Eq. `\eqref{eq:contract}` (lines 1154–1160 and
  1220–1279).

## Formalization Notes

A pointwise scalar Lyapunov decrease condition along individual orbits does not by itself imply
pairwise $W_2$ contraction (`erratum_thm_robust_scalar_lyapunov_insufficient` in
`Papers.arxiv_2607_14272.Errata`); `wassersteinTwo_robustness_of_nonautonomousFlow_on_Icc` and
`wassersteinTwo_robustness_of_lyapunov_gain` establish $W_2$ exponential contraction under
pairwise vector-field contraction on a forward-invariant domain containing the initial supports
(matching the second theorem in Appendix B-D, lines 1220–1279).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14272

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Gradient InnerProductSpace NNReal

/-! ### 1. Sublevel Forward Invariance and Trajectory Contraction -/

section PairwiseContraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Exponential trajectory contraction**: if trajectories `x, y : ℝ → E` stay in a domain
`D : Set E` on `Icc t₀ t` (`t₀ ≤ t`) and `f` satisfies
`⟪a - b, f s a - f s b⟫_ℝ ≤ -δ * ‖a - b‖ ^ 2` for all `s ∈ Ico t₀ t` and `a, b ∈ D`, then
`‖x t - y t‖ ≤ Real.exp (-δ * (t - t₀)) * ‖x t₀ - y t₀‖`. -/
theorem norm_sub_le_exp_mul_of_contraction {D : Set E} {f : ℝ → E → E} {δ t₀ t : ℝ}
    {x y : ℝ → E} (ht : t₀ ≤ t)
    (hxD : ∀ s ∈ Icc t₀ t, x s ∈ D) (hyD : ∀ s ∈ Icc t₀ t, y s ∈ D)
    (hx_cont : ContinuousOn x (Icc t₀ t)) (hy_cont : ContinuousOn y (Icc t₀ t))
    (hx_deriv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt x (f s (x s)) (Ici s) s)
    (hy_deriv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt y (f s (y s)) (Ici s) s)
    (hcontract : ∀ s ∈ Ico t₀ t, ∀ a ∈ D, ∀ b ∈ D,
      ⟪a - b, f s a - f s b⟫_ℝ ≤ -δ * ‖a - b‖ ^ 2) :
    ‖x t - y t‖ ≤ Real.exp (-δ * (t - t₀)) * ‖x t₀ - y t₀‖ := by
  let W : ℝ → ℝ := fun s ↦ ‖x s - y s‖ ^ 2
  let W' : ℝ → ℝ := fun s ↦ 2 * ⟪x s - y s, f s (x s) - f s (y s)⟫_ℝ
  have hW_cont : ContinuousOn W (Icc t₀ t) := (hx_cont.sub hy_cont).norm.pow 2
  have hW_deriv : ∀ s ∈ Ico t₀ t, HasDerivWithinAt W (W' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq ((hx_deriv s hs).sub (hy_deriv s hs))
  have hW_le : ∀ s ∈ Ico t₀ t, W' s ≤ -(2 * δ) * W s := fun s hs ↦ by
    have hc := hcontract s hs (x s) (hxD s (Ico_subset_Icc_self hs))
      (y s) (hyD s (Ico_subset_Icc_self hs))
    dsimp only [W, W']
    linarith
  have hbound := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hW_cont hW_deriv hW_le
    ⟨ht, le_rfl⟩
  have hsq : ‖x t - y t‖ ^ 2 ≤ (Real.exp (-δ * (t - t₀)) * ‖x t₀ - y t₀‖) ^ 2 := by
    have hexp : Real.exp (-(2 * δ * (t - t₀))) = Real.exp (-δ * (t - t₀)) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp only [W] at hbound
    rw [hexp] at hbound
    linarith [show ‖x t₀ - y t₀‖ ^ 2 * Real.exp (-δ * (t - t₀)) ^ 2 =
      (Real.exp (-δ * (t - t₀)) * ‖x t₀ - y t₀‖) ^ 2 by ring]
  exact le_of_sq_le_sq hsq (by positivity)

end PairwiseContraction

section TrajectoryStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Pointwise sublevel forward invariance**: if a trajectory `x : ℝ → E` is continuous on
`Ici t₀` and satisfies `HasDerivWithinAt x (f s (x s)) (Ici s) s`, `V` is differentiable at
`x s`, and `⟪∇ V (x s), f s (x s)⟫_ℝ ≤ 0` for all `s ≥ t₀`, then `x t₀ ∈ sublevelSet V ρ`
implies `x t ∈ sublevelSet V ρ` for all `t ≥ t₀`. -/
theorem mem_sublevelSet_of_lyapunov_nonpos {x : ℝ → E} {V : E → ℝ} {f : ℝ → E → E} {ρ t₀ : ℝ}
    (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ s ≥ t₀, HasDerivWithinAt x (f s (x s)) (Ici s) s)
    (hV_diff : ∀ s ≥ t₀, DifferentiableAt ℝ V (x s))
    (hlyap : ∀ s ≥ t₀, ⟪∇ V (x s), f s (x s)⟫_ℝ ≤ 0)
    (hx₀ : x t₀ ∈ sublevelSet V ρ) {t : ℝ} (ht : t₀ ≤ t) :
    x t ∈ sublevelSet V ρ := by
  rw [mem_sublevelSet_iff] at hx₀ ⊢
  have hVx_cont : ContinuousOn (fun s ↦ V (x s)) (Ici t₀) := fun s hs ↦
    (hV_diff s hs).continuousAt.comp_continuousWithinAt (hx_cont s hs)
  have hVx_deriv : ∀ s ∈ Ici t₀,
      HasDerivWithinAt (fun r ↦ V (x r)) ⟪∇ V (x s), f s (x s)⟫_ℝ (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_comp_of_differentiableAt (hV_diff s hs) (hx_deriv s hs)
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0) hVx_cont hVx_deriv
    (fun s hs ↦ by simpa using hlyap s hs) ht
  simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
  exact hle.trans hx₀

/-- **Sublevel forward invariance on an enlarged sublevel neighborhood**: if `V` is continuous on
`E`, differentiable on `sublevelSet V (ρ + ε)` for some `ε > 0`, and
`⟪∇ V y, f s y⟫_ℝ ≤ 0` for all `s ≥ t₀` and `y ∈ sublevelSet V (ρ + ε)`, then any trajectory
`x : ℝ → E` starting in `sublevelSet V ρ` stays in `sublevelSet V ρ` for all `t ≥ t₀`. -/
theorem mem_sublevelSet_of_lyapunov_nonpos_nhds {x : ℝ → E} {V : E → ℝ} {f : ℝ → E → E}
    {ρ ε t₀ : ℝ} (hε : 0 < ε) (hV_cont : Continuous V)
    (hV_diff : ∀ y ∈ sublevelSet V (ρ + ε), DifferentiableAt ℝ V y)
    (hlyap : ∀ s ≥ t₀, ∀ y ∈ sublevelSet V (ρ + ε), ⟪∇ V y, f s y⟫_ℝ ≤ 0)
    (hx_cont : ContinuousOn x (Ici t₀))
    (hx_deriv : ∀ s ≥ t₀, HasDerivWithinAt x (f s (x s)) (Ici s) s)
    (hx₀ : x t₀ ∈ sublevelSet V ρ) {t : ℝ} (ht : t₀ ≤ t) :
    x t ∈ sublevelSet V ρ := by
  by_contra hnot
  rw [mem_sublevelSet_iff, not_le] at hnot
  rw [mem_sublevelSet_iff] at hx₀
  let ε' : ℝ := min (ε / 2) ((V (x t) - ρ) / 2)
  have hε'_pos : 0 < ε' := lt_min (half_pos hε) (half_pos (sub_pos.2 hnot))
  have hε'_lt : ε' < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hε'_lt_Vt : ρ + ε' < V (x t) := by
    have : ε' ≤ (V (x t) - ρ) / 2 := min_le_right _ _
    linarith
  let S : Set ℝ := {s ∈ Icc t₀ t | ρ + ε' ≤ V (x s)}
  have hVx_cont : ContinuousOn (fun s ↦ V (x s)) (Icc t₀ t) :=
    hV_cont.continuousOn.comp (hx_cont.mono Icc_subset_Ici_self) (fun _ _ ↦ mem_univ _)
  have hS_closed : IsClosed S := hVx_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let τ : ℝ := sInf S
  have hτ_mem : τ ∈ S :=
    hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hε'_lt_Vt.le⟩ ⟨t₀, fun _ hs ↦ hs.1.1⟩
  have ht₀_lt_τ : t₀ < τ := lt_of_le_of_ne hτ_mem.1.1 (fun h ↦ by linarith [h ▸ hτ_mem.2])
  have hx_lt : ∀ s ∈ Ico t₀ τ, V (x s) < ρ + ε' := fun s hs ↦ by
    by_contra hge
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨t₀, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩, not_lt.1 hge⟩)
  have hVτ_le : V (x τ) ≤ ρ + ε' := by
    have hcont_at : ContinuousWithinAt (fun s ↦ V (x s)) (Ico t₀ τ) τ :=
      (hVx_cont τ hτ_mem.1).mono (fun _ hs ↦ ⟨hs.1, hs.2.le.trans hτ_mem.1.2⟩)
    have hne : (𝓝[Ico t₀ τ] τ).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT ht₀_lt_τ]
      infer_instance
    exact le_of_tendsto hcont_at (eventually_nhdsWithin_of_forall fun s hs ↦ (hx_lt s hs).le)
  have hx_sub : ∀ s ∈ Ico t₀ τ, x s ∈ sublevelSet V (ρ + ε) := fun s hs ↦
    mem_sublevelSet_iff.2 ((hx_lt s hs).le.trans (by linarith))
  have hVx_deriv : ∀ s ∈ Ico t₀ τ,
      HasDerivWithinAt (fun r ↦ V (x r)) ⟪∇ V (x s), f s (x s)⟫_ℝ (Ici s) s :=
    fun s hs ↦ hasDerivWithinAt_comp_of_differentiableAt
      (hV_diff (x s) (hx_sub s hs)) (hx_deriv s hs.1)
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hVx_cont.mono (Icc_subset_Icc_right hτ_mem.1.2)) hVx_deriv
    (fun s hs ↦ by simpa using hlyap s hs.1 (x s) (hx_sub s hs)) ⟨ht₀_lt_τ.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle
  linarith [hτ_mem.2]

/-- **Sublevel forward invariance for `flowMap`**: if `V` is continuous on `E`, differentiable on
`sublevelSet V (ρ + ε)` for some `ε > 0`, and `⟪∇ V y, f s y⟫_ℝ ≤ 0` for all `s ≥ 0` and
`y ∈ sublevelSet V (ρ + ε)`, then `sublevelSet V ρ` is forward invariant under `flowMap f` for all
`t ≥ 0`. -/
theorem mem_sublevelSet_flowMap_of_lyapunov_nonpos
    (f : ℝ → E → E) {L : ℝ≥0} (hf_cont : Continuous (uncurry f))
    (hf_lip : ∀ t, LipschitzWith L (f t)) (hf_bound : ∃ M, ∀ t, ‖f t 0‖ ≤ M)
    {V : E → ℝ} {ρ ε : ℝ} (hε : 0 < ε) (hV_cont : Continuous V)
    (hV_diff : ∀ y ∈ sublevelSet V (ρ + ε), DifferentiableAt ℝ V y)
    (hlyap : ∀ s ≥ 0, ∀ y ∈ sublevelSet V (ρ + ε), ⟪∇ V y, f s y⟫_ℝ ≤ 0)
    {x₀ : E} (hx₀ : x₀ ∈ sublevelSet V ρ) {t : ℝ} (ht : 0 ≤ t) :
    flowMap f hf_cont hf_lip hf_bound t x₀ ∈ sublevelSet V ρ := by
  let x : ℝ → E := fun s ↦ flowMap f hf_cont hf_lip hf_bound s x₀
  have hx_cont : ContinuousOn x (Ici 0) :=
    (continuous_flowMap f hf_cont hf_lip hf_bound).comp
      (continuous_id.prodMk continuous_const) |>.continuousOn
  have hx_deriv : ∀ s ≥ 0, HasDerivWithinAt x (f s (x s)) (Ici s) s := fun s _ ↦
    (hasDerivAt_flowMap f hf_cont hf_lip hf_bound s x₀).hasDerivWithinAt
  have hx₀' : x 0 ∈ sublevelSet V ρ := by
    simpa [x, flowMap_zero] using hx₀
  exact mem_sublevelSet_of_lyapunov_nonpos_nhds hε hV_cont hV_diff hlyap hx_cont hx_deriv hx₀' ht

/-- **Flow-map contraction on a forward-invariant domain**: if `D : Set E` is forward invariant
under `flowMap f` on `[0, t]` (`0 ≤ t`) and `f` satisfies the pairwise contraction inequality with
rate `δ` on `D`, then `flowMap f ... t` is `Real.exp (-δ * t)`-Lipschitz on `D`. -/
theorem norm_flowMap_sub_le_exp_mul {D : Set E}
    (f : ℝ → E → E) {L : ℝ≥0} (hf_cont : Continuous (uncurry f))
    (hf_lip : ∀ t, LipschitzWith L (f t)) (hf_bound : ∃ M, ∀ t, ‖f t 0‖ ≤ M)
    {t : ℝ} (ht : 0 ≤ t)
    (hD_inv : ∀ x₀ ∈ D, ∀ s ∈ Icc (0 : ℝ) t, flowMap f hf_cont hf_lip hf_bound s x₀ ∈ D)
    {δ : ℝ} (hcontract : ∀ s ∈ Ico (0 : ℝ) t, ∀ a ∈ D, ∀ b ∈ D,
      ⟪a - b, f s a - f s b⟫_ℝ ≤ -δ * ‖a - b‖ ^ 2)
    {x₀ y₀ : E} (hx₀ : x₀ ∈ D) (hy₀ : y₀ ∈ D) :
    ‖flowMap f hf_cont hf_lip hf_bound t x₀ - flowMap f hf_cont hf_lip hf_bound t y₀‖ ≤
      Real.exp (-δ * t) * ‖x₀ - y₀‖ := by
  have hcont (z₀ : E) : ContinuousOn (fun s ↦ flowMap f hf_cont hf_lip hf_bound s z₀) (Icc 0 t) :=
    (continuous_flowMap f hf_cont hf_lip hf_bound).comp
      (continuous_id.prodMk continuous_const) |>.continuousOn
  have hderiv (z₀ : E) : ∀ s ∈ Ico (0 : ℝ) t,
      HasDerivWithinAt (fun r ↦ flowMap f hf_cont hf_lip hf_bound r z₀)
        (f s (flowMap f hf_cont hf_lip hf_bound s z₀)) (Ici s) s :=
    fun s _ ↦ (hasDerivAt_flowMap f hf_cont hf_lip hf_bound s z₀).hasDerivWithinAt
  have h := norm_sub_le_exp_mul_of_contraction ht (hD_inv x₀ hx₀) (hD_inv y₀ hy₀)
    (hcont x₀) (hcont y₀) (hderiv x₀) (hderiv y₀) hcontract
  simpa only [flowMap_zero, sub_zero] using h

end TrajectoryStability

/-! ### 2. Wasserstein $W_p$ and $W_2$ Initial-Distribution Robustness -/

private lemma ae_mem_of_compl_eq_zero {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {μ : Measure Y} {π : Measure (Y × X)} {S : Set Y}
    (hS : MeasurableSet S) (hfst : π.fst = μ) (hnull : μ Sᶜ = 0) :
    ∀ᵐ z : Y × X ∂π, z.1 ∈ S := by
  rw [ae_iff, show {z : Y × X | z.1 ∉ S} = Prod.fst ⁻¹' Sᶜ from rfl,
    ← Measure.map_apply measurable_fst hS.compl, ← Measure.fst, hfst, hnull]

private lemma ae_mem_snd_of_compl_eq_zero {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    {ν : Measure X} {π : Measure (Y × X)} {S : Set X}
    (hS : MeasurableSet S) (hsnd : π.snd = ν) (hnull : ν Sᶜ = 0) :
    ∀ᵐ z : Y × X ∂π, z.2 ∈ S := by
  rw [ae_iff, show {z : Y × X | z.2 ∉ S} = Prod.snd ⁻¹' Sᶜ from rfl,
    ← Measure.map_apply measurable_snd hS.compl, ← Measure.snd, hsnd, hnull]

section WassersteinRobustness

variable {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E]

/-- **Extended Wasserstein pushforward contraction on a measurable domain**: if a measurable map
`Φ : E → E` satisfies `‖Φ x - Φ y‖ ≤ r * ‖x - y‖` (`0 ≤ r`) for all `x, y ∈ D`, and two
probability measures `p₀, p₀Star : Measure E` are supported in `D` (`p₀ Dᶜ = 0` and
`p₀Star Dᶜ = 0`), then for every exponent `p : ℝ≥0∞`, `TauCeti.wassersteinEDist` satisfies
`W_p(Φ_* p₀, Φ_* p₀^\star) ≤ ENNReal.ofReal r * W_p(p₀, p₀^\star)`. -/
theorem wassersteinEDist_pushforward_le_of_contraction
    {D : Set E} (hD : MeasurableSet D) {Φ : E → E} (hΦ_meas : Measurable Φ)
    {r : ℝ} (hr : 0 ≤ r) (hΦ_lip : ∀ x ∈ D, ∀ y ∈ D, ‖Φ x - Φ y‖ ≤ r * ‖x - y‖)
    (p : ℝ≥0∞) (p₀ p₀Star : Measure E)
    [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    (hp₀ : p₀ Dᶜ = 0) (hp₀Star : p₀Star Dᶜ = 0) :
    TauCeti.wassersteinEDist p (p₀.map Φ) (p₀Star.map Φ) ≤
      ENNReal.ofReal r * TauCeti.wassersteinEDist p p₀ p₀Star := by
  have hcoupling : ∀ π : Measure (E × E), TauCeti.IsCoupling π p₀ p₀Star →
      TauCeti.wassersteinEDist p (p₀.map Φ) (p₀Star.map Φ) ≤
        ENNReal.ofReal r * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π := by
    intro π hπ
    have hmap := TauCeti.wassersteinEDist_map_le_eLpNorm (p := p) hπ
      hΦ_meas.aestronglyMeasurable hΦ_meas.aestronglyMeasurable
    have hae_edist : ∀ᵐ z : E × E ∂π,
        ‖edist (Φ z.1) (Φ z.2)‖ₑ ≤ ‖ENNReal.ofReal r * edist z.1 z.2‖ₑ := by
      filter_upwards [ae_mem_of_compl_eq_zero hD hπ.fst_eq hp₀,
        ae_mem_snd_of_compl_eq_zero hD hπ.snd_eq hp₀Star] with z hz₁ hz₂
      simp only [eNorm_eq_self, edist_dist, dist_eq_norm]
      rw [← ENNReal.ofReal_mul hr]
      exact ENNReal.ofReal_le_ofReal (hΦ_lip z.1 hz₁ z.2 hz₂)
    have hmono : eLpNorm (fun z : E × E ↦ edist (Φ z.1) (Φ z.2)) p π ≤
        eLpNorm (fun z : E × E ↦ ENNReal.ofReal r * edist z.1 z.2) p π :=
      eLpNorm_mono_eNorm_ae
        (measurable_edist.comp (hΦ_meas.prodMap hΦ_meas)).aestronglyMeasurable hae_edist
    rw [eLpNorm_const_mul_ennreal measurable_edist.aestronglyMeasurable] at hmono
    exact hmap.trans hmono
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hprod := hcoupling (p₀.prod p₀Star) (TauCeti.isCoupling_prod p₀ p₀Star)
    simpa only [ENNReal.ofReal_zero, zero_mul] using hprod
  · have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
    by_contra hlt
    replace hlt := lt_of_not_ge hlt
    have hdiv : TauCeti.wassersteinEDist p p₀ p₀Star <
        TauCeti.wassersteinEDist p (p₀.map Φ) (p₀Star.map Φ) / ENNReal.ofReal r := by
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hr0) (Or.inl ENNReal.ofReal_ne_top)]
      simpa only [mul_comm] using hlt
    obtain ⟨π, hπ, hπlt⟩ := TauCeti.wassersteinEDist_lt_iff.1 hdiv
    have hmul : ENNReal.ofReal r * eLpNorm (fun z : E × E ↦ edist z.1 z.2) p π <
        TauCeti.wassersteinEDist p (p₀.map Φ) (p₀Star.map Φ) := by
      simpa only [mul_comm] using ENNReal.mul_lt_of_lt_div hπlt
    exact hmul.not_ge (hcoupling π hπ)

/-- **Real-valued Wasserstein pushforward contraction**: real-valued `.toReal` version of
`wassersteinEDist_pushforward_le_of_contraction` when `TauCeti.wassersteinEDist p p₀ p₀Star ≠ ⊤`. -/
theorem wassersteinDist_pushforward_le_of_contraction
    {D : Set E} (hD : MeasurableSet D) {Φ : E → E} (hΦ_meas : Measurable Φ)
    {r : ℝ} (hr : 0 ≤ r) (hΦ_lip : ∀ x ∈ D, ∀ y ∈ D, ‖Φ x - Φ y‖ ≤ r * ‖x - y‖)
    (p : ℝ≥0∞) (p₀ p₀Star : Measure E)
    [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    (hp₀ : p₀ Dᶜ = 0) (hp₀Star : p₀Star Dᶜ = 0)
    (hfin : TauCeti.wassersteinEDist p p₀ p₀Star ≠ ⊤) :
    (TauCeti.wassersteinEDist p (p₀.map Φ) (p₀Star.map Φ)).toReal ≤
      r * (TauCeti.wassersteinEDist p p₀ p₀Star).toReal := by
  have hed := wassersteinEDist_pushforward_le_of_contraction hD hΦ_meas hr hΦ_lip p p₀ p₀Star
    hp₀ hp₀Star
  have hprod_ne_top : ENNReal.ofReal r * TauCeti.wassersteinEDist p p₀ p₀Star ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htoReal := ENNReal.toReal_mono hprod_ne_top hed
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hr] at htoReal

/-- **Real-valued Wasserstein pushforward contraction under finite `p`-moments**: when `p₀` and
`p₀Star` have finite `p`-moments (`TauCeti.HasFiniteMoment`), `TauCeti.wassersteinEDist p p₀ p₀Star`
is automatically finite and contracts by factor `r`. -/
theorem wassersteinDist_pushforward_le_of_hasFiniteMoment
    {D : Set E} (hD : MeasurableSet D) {Φ : E → E} (hΦ_meas : Measurable Φ)
    {r : ℝ} (hr : 0 ≤ r) (hΦ_lip : ∀ x ∈ D, ∀ y ∈ D, ‖Φ x - Φ y‖ ≤ r * ‖x - y‖)
    (p : ℝ≥0∞) (p₀ p₀Star : Measure E)
    [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    (hp₀_mom : TauCeti.HasFiniteMoment p p₀)
    (hp₀Star_mom : TauCeti.HasFiniteMoment p p₀Star)
    (hp₀ : p₀ Dᶜ = 0) (hp₀Star : p₀Star Dᶜ = 0) :
    (TauCeti.wassersteinEDist p (p₀.map Φ) (p₀Star.map Φ)).toReal ≤
      r * (TauCeti.wassersteinEDist p p₀ p₀Star).toReal :=
  wassersteinDist_pushforward_le_of_contraction hD hΦ_meas hr hΦ_lip p p₀ p₀Star hp₀ hp₀Star
    ((TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hp₀_mom).1 hp₀Star_mom)

section FlowWasserstein

variable [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Global $W_2$ initial-distribution robustness for nonautonomous flows**: if `f : ℝ → E → E`
satisfies `⟪x - y, f s x - f s y⟫_ℝ ≤ -δ * ‖x - y‖ ^ 2` for all `s ≥ 0` and `x, y : E`, then
for every `t ≥ 0` and any probability measures `p₀, p₀Star : Measure E`,
`W_2(p_t, p_t^\star) ≤ exp (-δ * t) * W_2(p₀, p₀^\star)`. -/
theorem wassersteinTwo_robustness_of_nonautonomousFlow
    (f : ℝ → E → E) {L : ℝ≥0} (hf_cont : Continuous (uncurry f))
    (hf_lip : ∀ t, LipschitzWith L (f t)) (hf_bound : ∃ M, ∀ t, ‖f t 0‖ ≤ M)
    {δ : ℝ} (hcontract : ∀ t ≥ 0, ∀ x y : E, ⟪x - y, f t x - f t y⟫_ℝ ≤ -δ * ‖x - y‖ ^ 2)
    (p₀ p₀Star : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2
        (pushforwardPath p₀ f hf_cont hf_lip hf_bound t)
        (pushforwardPath p₀Star f hf_cont hf_lip hf_bound t) ≤
      ENNReal.ofReal (Real.exp (-δ * t)) * TauCeti.wassersteinEDist 2 p₀ p₀Star := by
  rw [pushforwardPath_def, pushforwardPath_def]
  have hΦ_meas : Measurable (flowMap f hf_cont hf_lip hf_bound t) :=
    (continuous_flowMap f hf_cont hf_lip hf_bound).comp
      (continuous_const.prodMk continuous_id) |>.measurable
  have hΦ_lip : ∀ x ∈ (univ : Set E), ∀ y ∈ (univ : Set E),
      ‖flowMap f hf_cont hf_lip hf_bound t x - flowMap f hf_cont hf_lip hf_bound t y‖ ≤
        Real.exp (-δ * t) * ‖x - y‖ :=
    fun x hx y hy ↦ norm_flowMap_sub_le_exp_mul f hf_cont hf_lip hf_bound ht
      (fun _ _ _ _ ↦ trivial) (fun s hs a _ b _ ↦ hcontract s hs.1 a b) hx hy
  exact wassersteinEDist_pushforward_le_of_contraction MeasurableSet.univ hΦ_meas
    (Real.exp_pos _).le hΦ_lip 2 p₀ p₀Star (by simp) (by simp)

/-- **Regional $W_2$ initial-distribution robustness on `[0, 1]`**: on a measurable domain
`D : Set E` that is forward invariant under `flowMap f` on `[0, 1]`, if `f` satisfies
`⟪x - y, f s x - f s y⟫_ℝ ≤ -δ * ‖x - y‖ ^ 2` on `D` for `s ∈ [0, 1)` and `p₀, p₀Star` are
probability measures supported in `D`, then for all `t ∈ [0, 1]`,
`W_2(p_t, p_t^\star) ≤ exp (-δ * t) * W_2(p₀, p₀^\star)`. -/
theorem wassersteinTwo_robustness_of_nonautonomousFlow_on_Icc
    {D : Set E} (hD : MeasurableSet D)
    (f : ℝ → E → E) {L : ℝ≥0} (hf_cont : Continuous (uncurry f))
    (hf_lip : ∀ t, LipschitzWith L (f t)) (hf_bound : ∃ M, ∀ t, ‖f t 0‖ ≤ M)
    (hD_inv : ∀ x₀ ∈ D, ∀ s ∈ Icc (0 : ℝ) 1, flowMap f hf_cont hf_lip hf_bound s x₀ ∈ D)
    {δ : ℝ} (hcontract : ∀ s ∈ Ico (0 : ℝ) 1, ∀ x ∈ D, ∀ y ∈ D,
      ⟪x - y, f s x - f s y⟫_ℝ ≤ -δ * ‖x - y‖ ^ 2)
    (p₀ p₀Star : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    (hp₀ : p₀ Dᶜ = 0) (hp₀Star : p₀Star Dᶜ = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 2
        (pushforwardPath p₀ f hf_cont hf_lip hf_bound t)
        (pushforwardPath p₀Star f hf_cont hf_lip hf_bound t) ≤
      ENNReal.ofReal (Real.exp (-δ * t)) * TauCeti.wassersteinEDist 2 p₀ p₀Star := by
  rw [pushforwardPath_def, pushforwardPath_def]
  have hΦ_meas : Measurable (flowMap f hf_cont hf_lip hf_bound t) :=
    (continuous_flowMap f hf_cont hf_lip hf_bound).comp
      (continuous_const.prodMk continuous_id) |>.measurable
  have hΦ_lip : ∀ x ∈ D, ∀ y ∈ D,
      ‖flowMap f hf_cont hf_lip hf_bound t x - flowMap f hf_cont hf_lip hf_bound t y‖ ≤
        Real.exp (-δ * t) * ‖x - y‖ :=
    fun x hx y hy ↦ norm_flowMap_sub_le_exp_mul f hf_cont hf_lip hf_bound ht.1
      (fun x₀ hx₀ s hs ↦ hD_inv x₀ hx₀ s ⟨hs.1, hs.2.trans ht.2⟩)
      (fun s hs ↦ hcontract s ⟨hs.1, hs.2.trans_le ht.2⟩) hx hy
  exact wassersteinEDist_pushforward_le_of_contraction hD hΦ_meas
    (Real.exp_pos _).le hΦ_lip 2 p₀ p₀Star hp₀ hp₀Star

/-- **End-to-end $W_2$ initial-distribution robustness for Lyapunov-guided flows on convex
forward-invariant sublevel sets**: for `f t x = u t x - K t x (∇ V x)` on a convex forward-invariant
sublevel set `S := sublevelSet V ρ`, under the commuting SPD gain-Hessian hypotheses of
`contraction_of_commuting_gain_hessian`, any probability measures `p₀, p₀Star` supported in `S`
satisfy `W_2(p_t, p_t^\star) ≤ exp (-(κ * m - L - B * G) * t) * W_2(p₀, p₀^\star)` for all
`t ≥ 0`. -/
theorem wassersteinTwo_robustness_of_lyapunov_gain
    {V : E → ℝ} (hV_cont : Continuous V) {ρ : ℝ} (hS_conv : Convex ℝ (sublevelSet V ρ))
    (u : ℝ → E → E) (K : ℝ → E → (E →L[ℝ] E)) {Lf : ℝ≥0}
    (hf_cont : Continuous (uncurry fun t x ↦ u t x - K t x (∇ V x)))
    (hf_lip : ∀ t, LipschitzWith Lf (fun x ↦ u t x - K t x (∇ V x)))
    (hf_bound : ∃ M, ∀ t, ‖u t 0 - K t 0 (∇ V 0)‖ ≤ M)
    (hS_inv : ∀ x₀ ∈ sublevelSet V ρ, ∀ s ≥ 0,
      flowMap (fun t x ↦ u t x - K t x (∇ V x)) hf_cont hf_lip hf_bound s x₀ ∈
        sublevelSet V ρ)
    {L κ m B G : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    (hu : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, DifferentiableAt ℝ (u s) z)
    (hu_bound : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, ∀ v, ⟪v, fderiv ℝ (u s) z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ sublevelSet V ρ, DifferentiableAt ℝ (∇ V) z)
    (hK_sa : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, IsSelfAdjoint (K s z))
    (hcomm : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, Commute (K s z) (fderiv ℝ (∇ V) z))
    (hK_low : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, K s z v⟫_ℝ)
    (hH_low : ∀ z ∈ sublevelSet V ρ, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) z v⟫_ℝ)
    (hK : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, DifferentiableAt ℝ (K s) z)
    (hK_bound : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, ‖fderiv ℝ (K s) z‖ ≤ B)
    (hgV_bound : ∀ z ∈ sublevelSet V ρ, ‖∇ V z‖ ≤ G)
    (p₀ p₀Star : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    (hp₀ : p₀ (sublevelSet V ρ)ᶜ = 0) (hp₀Star : p₀Star (sublevelSet V ρ)ᶜ = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2
        (pushforwardPath p₀ (fun s x ↦ u s x - K s x (∇ V x)) hf_cont hf_lip hf_bound t)
        (pushforwardPath p₀Star (fun s x ↦ u s x - K s x (∇ V x)) hf_cont hf_lip hf_bound t) ≤
      ENNReal.ofReal (Real.exp (-(κ * m - L - B * G) * t)) *
        TauCeti.wassersteinEDist 2 p₀ p₀Star := by
  let f : ℝ → E → E := fun s x ↦ u s x - K s x (∇ V x)
  rw [pushforwardPath_def, pushforwardPath_def]
  have hΦ_meas : Measurable (flowMap f hf_cont hf_lip hf_bound t) :=
    (continuous_flowMap f hf_cont hf_lip hf_bound).comp
      (continuous_const.prodMk continuous_id) |>.measurable
  have hcontract : ∀ s ≥ 0, ∀ x ∈ sublevelSet V ρ, ∀ y ∈ sublevelSet V ρ,
      ⟪x - y, f s x - f s y⟫_ℝ ≤ -(κ * m - L - B * G) * ‖x - y‖ ^ 2 :=
    fun s hs ↦ contraction_of_commuting_gain_hessian hS_conv hκ hm (hu s hs) (hu_bound s hs)
      hgV (hK_sa s hs) (hcomm s hs) (hK_low s hs) hH_low (hK s hs) (hK_bound s hs)
      hgV_bound
  have hΦ_lip : ∀ x ∈ sublevelSet V ρ, ∀ y ∈ sublevelSet V ρ,
      ‖flowMap f hf_cont hf_lip hf_bound t x - flowMap f hf_cont hf_lip hf_bound t y‖ ≤
        Real.exp (-(κ * m - L - B * G) * t) * ‖x - y‖ :=
    fun x hx y hy ↦ norm_flowMap_sub_le_exp_mul f hf_cont hf_lip hf_bound ht
      (fun x₀ hx₀ s hs ↦ hS_inv x₀ hx₀ s hs.1) (fun s hs ↦ hcontract s hs.1) hx hy
  exact wassersteinEDist_pushforward_le_of_contraction (measurableSet_sublevelSet hV_cont ρ)
    hΦ_meas (Real.exp_pos _).le hΦ_lip 2 p₀ p₀Star hp₀ hp₀Star

/-- **Unit-interval `[0, 1]` $W_2$ initial-distribution robustness for Lyapunov-guided flows**:
specialization of `wassersteinTwo_robustness_of_lyapunov_gain` to `t ∈ Icc 0 1`, together with the
real-valued `.toReal` bound when `TauCeti.wassersteinEDist 2 p₀ p₀Star ≠ ⊤`. -/
theorem wassersteinTwo_robustness_of_lyapunov_gain_Icc
    {V : E → ℝ} (hV_cont : Continuous V) {ρ : ℝ} (hS_conv : Convex ℝ (sublevelSet V ρ))
    (u : ℝ → E → E) (K : ℝ → E → (E →L[ℝ] E)) {Lf : ℝ≥0}
    (hf_cont : Continuous (uncurry fun t x ↦ u t x - K t x (∇ V x)))
    (hf_lip : ∀ t, LipschitzWith Lf (fun x ↦ u t x - K t x (∇ V x)))
    (hf_bound : ∃ M, ∀ t, ‖u t 0 - K t 0 (∇ V 0)‖ ≤ M)
    (hS_inv : ∀ x₀ ∈ sublevelSet V ρ, ∀ s ≥ 0,
      flowMap (fun t x ↦ u t x - K t x (∇ V x)) hf_cont hf_lip hf_bound s x₀ ∈
        sublevelSet V ρ)
    {L κ m B G : ℝ} (hκ : 0 ≤ κ) (hm : 0 ≤ m)
    (hu : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, DifferentiableAt ℝ (u s) z)
    (hu_bound : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, ∀ v, ⟪v, fderiv ℝ (u s) z v⟫_ℝ ≤ L * ‖v‖ ^ 2)
    (hgV : ∀ z ∈ sublevelSet V ρ, DifferentiableAt ℝ (∇ V) z)
    (hK_sa : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, IsSelfAdjoint (K s z))
    (hcomm : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, Commute (K s z) (fderiv ℝ (∇ V) z))
    (hK_low : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, K s z v⟫_ℝ)
    (hH_low : ∀ z ∈ sublevelSet V ρ, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (∇ V) z v⟫_ℝ)
    (hK : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, DifferentiableAt ℝ (K s) z)
    (hK_bound : ∀ s ≥ 0, ∀ z ∈ sublevelSet V ρ, ‖fderiv ℝ (K s) z‖ ≤ B)
    (hgV_bound : ∀ z ∈ sublevelSet V ρ, ‖∇ V z‖ ≤ G)
    (p₀ p₀Star : Measure E) [IsProbabilityMeasure p₀] [IsProbabilityMeasure p₀Star]
    (hp₀ : p₀ (sublevelSet V ρ)ᶜ = 0) (hp₀Star : p₀Star (sublevelSet V ρ)ᶜ = 0)
    (hfin : TauCeti.wassersteinEDist 2 p₀ p₀Star ≠ ⊤)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 2
        (pushforwardPath p₀ (fun s x ↦ u s x - K s x (∇ V x)) hf_cont hf_lip hf_bound t)
        (pushforwardPath p₀Star (fun s x ↦ u s x - K s x (∇ V x)) hf_cont hf_lip hf_bound t) ≤
      ENNReal.ofReal (Real.exp (-(κ * m - L - B * G) * t)) *
        TauCeti.wassersteinEDist 2 p₀ p₀Star ∧
      (TauCeti.wassersteinEDist 2
        (pushforwardPath p₀ (fun s x ↦ u s x - K s x (∇ V x)) hf_cont hf_lip hf_bound t)
        (pushforwardPath p₀Star
          (fun s x ↦ u s x - K s x (∇ V x)) hf_cont hf_lip hf_bound t)).toReal ≤
        Real.exp (-(κ * m - L - B * G) * t) * (TauCeti.wassersteinEDist 2 p₀ p₀Star).toReal := by
  have hed := wassersteinTwo_robustness_of_lyapunov_gain hV_cont hS_conv u K hf_cont hf_lip hf_bound
    hS_inv hκ hm hu hu_bound hgV hK_sa hcomm hK_low hH_low hK hK_bound hgV_bound
    p₀ p₀Star hp₀ hp₀Star ht.1
  refine ⟨hed, ?_⟩
  have hne : ENNReal.ofReal (Real.exp (-(κ * m - L - B * G) * t)) *
      TauCeti.wassersteinEDist 2 p₀ p₀Star ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have htoReal := ENNReal.toReal_mono hne hed
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htoReal

end FlowWasserstein

end WassersteinRobustness

/-! ### 3. Concrete Non-Degenerate 2D Anisotropic Witness -/

section Witness2D

/-- Anisotropic quadratic Lyapunov potential `V(x) = x₀ ^ 2 + 2 * x₁ ^ 2` on `ℝ²`. -/
def witnessAnisoV (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 ^ 2 + 2 * x 1 ^ 2

/-- Definitional equation for `witnessAnisoV`. -/
lemma witnessAnisoV_def (x : EuclideanSpace ℝ (Fin 2)) :
    witnessAnisoV x = x 0 ^ 2 + 2 * x 1 ^ 2 := by
  rfl

/-- Expanding drift vector field `u_t(x) = \frac{1}{2} x` on `ℝ²` (with `L = 1 / 2 > 0`). -/
def witnessAnisoDrift (_ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • x

/-- Definitional equation for `witnessAnisoDrift`. -/
lemma witnessAnisoDrift_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessAnisoDrift t x = (1 / 2 : ℝ) • x := by
  rfl

/-- Non-scalar diagonal gain matrix `K = \mathrm{diag}(2, 1)` on `ℝ²`. -/
def witnessAnisoGain : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ !₂[2 * x 0, x 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp }

@[simp, grind =]
theorem witnessAnisoGain_apply (x : EuclideanSpace ℝ (Fin 2)) :
    witnessAnisoGain x = !₂[2 * x 0, x 1] := by
  rfl

/-- Guided vector field `f_t(x) = u_t(x) - K \nabla V(x)` on `ℝ²`. -/
def witnessAnisoField (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  witnessAnisoDrift t x - witnessAnisoGain (∇ witnessAnisoV x)

/-- Definitional equation for `witnessAnisoField`. -/
lemma witnessAnisoField_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessAnisoField t x = witnessAnisoDrift t x - witnessAnisoGain (∇ witnessAnisoV x) := by
  rfl

private def witnessAnisoHessian :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ !₂[2 * v 0, 4 * v 1]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp; ring }

private lemma witnessAnisoHessian_apply (v : EuclideanSpace ℝ (Fin 2)) :
    witnessAnisoHessian v = !₂[2 * v 0, 4 * v 1] := rfl

private lemma hasGradientAt_witnessAnisoV (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt witnessAnisoV !₂[2 * x 0, 4 * x 1] x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hf := ((p0.hasFDerivAt (x := x)).pow 2).add
    (((p1.hasFDerivAt (x := x)).pow 2).const_mul 2)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, p0, p1, PiLp.proj_apply, nsmul_eq_mul, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Explicit gradient `\nabla V(x) = (2 x₀, 4 x₁)` of `witnessAnisoV`. -/
@[simp, grind =]
theorem gradient_witnessAnisoV (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ witnessAnisoV x = !₂[2 * x 0, 4 * x 1] :=
  (hasGradientAt_witnessAnisoV x).gradient

/-- Explicit simplified formula `witnessAnisoField t x = -(7 / 2 : ℝ) • x`. -/
@[simp, grind =]
theorem witnessAnisoField_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessAnisoField t x = -(7 / 2 : ℝ) • x := by
  rw [witnessAnisoField_def, witnessAnisoDrift_def, gradient_witnessAnisoV, witnessAnisoGain_apply]
  ext i
  fin_cases i <;> simp <;> ring

private lemma continuous_witnessAnisoV : Continuous witnessAnisoV := by
  have heq : witnessAnisoV = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 ^ 2 + 2 * x 1 ^ 2 := rfl
  rw [heq]
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).pow 2).add
    (continuous_const.mul ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).pow 2))

private lemma convex_sublevelSet_witnessAnisoV (ρ : ℝ) :
    Convex ℝ (sublevelSet witnessAnisoV ρ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_sublevelSet_iff, witnessAnisoV_def] at hx hy ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1), mul_nonneg ha hb]

private lemma gradient_witnessAnisoV_eq : ∇ witnessAnisoV = witnessAnisoHessian := by
  ext y i
  rw [gradient_witnessAnisoV, witnessAnisoHessian_apply]

private lemma fderiv_gradient_witnessAnisoV (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (∇ witnessAnisoV) x = witnessAnisoHessian := by
  rw [gradient_witnessAnisoV_eq, witnessAnisoHessian.fderiv]

private lemma isSelfAdjoint_witnessAnisoGain : IsSelfAdjoint witnessAnisoGain := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪witnessAnisoGain x, y⟫_ℝ = ⟪x, witnessAnisoGain y⟫_ℝ
  simp only [witnessAnisoGain_apply, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
    conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma commute_witnessAnisoGain_hessian :
    Commute witnessAnisoGain witnessAnisoHessian := by
  ext x i
  simp only [mul_apply_eq_comp, witnessAnisoGain_apply, witnessAnisoHessian_apply]
  fin_cases i <;> simp

private lemma witnessAnisoGain_lower (v : EuclideanSpace ℝ (Fin 2)) :
    (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, witnessAnisoGain v⟫_ℝ := by
  simp only [EuclideanSpace.norm_sq_eq, witnessAnisoGain_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (v 0)]

private lemma witnessAnisoHessian_lower (v : EuclideanSpace ℝ (Fin 2)) :
    (2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, witnessAnisoHessian v⟫_ℝ := by
  simp only [EuclideanSpace.norm_sq_eq, witnessAnisoHessian_apply, PiLp.inner_apply,
    Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [sq_nonneg (v 1)]

/-- Pairwise contraction of `witnessAnisoField` on `sublevelSet witnessAnisoV ρ` with rate
`δ = 3 / 2 > 0`, verified via `contraction_of_const_gain_hessian` and
`mul_norm_sq_le_inner_comp_of_commute` (`κ = 1`, `m = 2`, `L = 1 / 2`). -/
theorem contraction_witnessAnisoField (ρ t : ℝ) :
    ∀ x ∈ sublevelSet witnessAnisoV ρ, ∀ y ∈ sublevelSet witnessAnisoV ρ,
      ⟪x - y, witnessAnisoField t x - witnessAnisoField t y⟫_ℝ ≤
        -(3 / 2 : ℝ) * ‖x - y‖ ^ 2 := by
  have hrate : (2 : ℝ) - 1 / 2 = 3 / 2 := by norm_num
  rw [← hrate]
  refine contraction_of_const_gain_hessian (convex_sublevelSet_witnessAnisoV ρ)
    (K := witnessAnisoGain) (L := 1 / 2) (μ := 2)
    (fun z _ ↦ ((differentiableAt_id).const_smul (1 / 2 : ℝ)))
    (fun z _ v ↦ by
      have hfd : HasFDerivAt (witnessAnisoDrift t) ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ
          (EuclideanSpace ℝ (Fin 2))) z :=
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.const_smul (1 / 2 : ℝ)
      rw [hfd.fderiv]
      simp [real_inner_smul_right])
    (fun z _ ↦ by
      rw [gradient_witnessAnisoV_eq]
      exact witnessAnisoHessian.differentiableAt (x := z))
    (fun z _ v ↦ by
      rw [fderiv_gradient_witnessAnisoV]
      simpa using mul_norm_sq_le_inner_comp_of_commute zero_le_one zero_le_two
        isSelfAdjoint_witnessAnisoGain commute_witnessAnisoGain_hessian
        witnessAnisoGain_lower witnessAnisoHessian_lower v)

/-- Joint continuity of `witnessAnisoField`. -/
theorem continuous_witnessAnisoField : Continuous (uncurry witnessAnisoField) := by
  have heq : uncurry witnessAnisoField =
      fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -(7 / 2 : ℝ) • p.2 := by
    ext ⟨t, x⟩ i
    simp
  rw [heq]
  exact (continuous_const : Continuous fun _ : ℝ × EuclideanSpace ℝ (Fin 2) ↦ -(7 / 2 : ℝ)).smul
    continuous_snd

/-- Uniform Lipschitz continuity of `witnessAnisoField` in space. -/
theorem lipschitzWith_witnessAnisoField (t : ℝ) : LipschitzWith 4 (witnessAnisoField t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, witnessAnisoField_apply, witnessAnisoField_apply,
    ← smul_sub, norm_smul, Real.norm_eq_abs]
  norm_num
  exact mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _)

/-- Uniform bound at `0` for `witnessAnisoField`. -/
theorem bound_witnessAnisoField : ∃ M, ∀ t, ‖witnessAnisoField t 0‖ ≤ M :=
  ⟨0, fun t ↦ by simp⟩

/-- Forward invariance of `sublevelSet witnessAnisoV ρ` along `flowMap` of `witnessAnisoField`. -/
theorem mem_sublevelSet_flowMap_witnessAnisoField {ρ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ∈ sublevelSet witnessAnisoV ρ)
    {t : ℝ} (ht : 0 ≤ t) :
    flowMap witnessAnisoField continuous_witnessAnisoField lipschitzWith_witnessAnisoField
      bound_witnessAnisoField t x₀ ∈ sublevelSet witnessAnisoV ρ := by
  have hV_diff : ∀ y ∈ sublevelSet witnessAnisoV (ρ + 1), DifferentiableAt ℝ witnessAnisoV y :=
    fun y _ ↦ (hasGradientAt_witnessAnisoV y).differentiableAt
  have hlyap : ∀ s ≥ 0, ∀ y ∈ sublevelSet witnessAnisoV (ρ + 1),
      ⟪∇ witnessAnisoV y, witnessAnisoField s y⟫_ℝ ≤ 0 := by
    intro s _ y _
    rw [gradient_witnessAnisoV, witnessAnisoField_apply, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]
  exact mem_sublevelSet_flowMap_of_lyapunov_nonpos witnessAnisoField
    continuous_witnessAnisoField lipschitzWith_witnessAnisoField bound_witnessAnisoField
    zero_lt_one continuous_witnessAnisoV hV_diff hlyap hx₀ ht

/-- First initial probability distribution
`p₀ = \frac{1}{2}\delta_{(1, 0)} + \frac{1}{2}\delta_{(0, 1)}` on `ℝ²`, supported in
`sublevelSet witnessAnisoV 4`. -/
def witnessInitDist₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))

/-- Second initial probability distribution
`p₀^\star = \frac{1}{2}\delta_{(-1, 0)} + \frac{1}{2}\delta_{(0, -1)}` on `ℝ²`, supported in
`sublevelSet witnessAnisoV 4`. -/
def witnessInitDist₁ : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[-1, 0] : EuclideanSpace ℝ (Fin 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[0, -1] : EuclideanSpace ℝ (Fin 2))

private lemma isProbabilityMeasure_witnessInitDist₀ : IsProbabilityMeasure witnessInitDist₀ :=
  ⟨by simp [witnessInitDist₀, ENNReal.inv_two_add_inv_two]⟩

private lemma isProbabilityMeasure_witnessInitDist₁ : IsProbabilityMeasure witnessInitDist₁ :=
  ⟨by simp [witnessInitDist₁, ENNReal.inv_two_add_inv_two]⟩

private lemma witnessInitDist₀_compl_sublevel :
    witnessInitDist₀ (sublevelSet witnessAnisoV 4)ᶜ = 0 := by
  have hm : MeasurableSet (sublevelSet witnessAnisoV 4)ᶜ :=
    (measurableSet_sublevelSet continuous_witnessAnisoV 4).compl
  simp [witnessInitDist₀, hm, witnessAnisoV_def]; norm_num

private lemma witnessInitDist₁_compl_sublevel :
    witnessInitDist₁ (sublevelSet witnessAnisoV 4)ᶜ = 0 := by
  have hm : MeasurableSet (sublevelSet witnessAnisoV 4)ᶜ :=
    (measurableSet_sublevelSet continuous_witnessAnisoV 4).compl
  simp [witnessInitDist₁, hm, witnessAnisoV_def]; norm_num

/-- Non-degeneracy of the 2D witness: `witnessInitDist₀` and `witnessInitDist₁` lie at strictly
positive, finite `2`-Wasserstein distance (`1 ≤ W_2(p₀, p₀^\star) < ∞`). -/
theorem one_le_wassersteinEDist_witness_and_ne_top :
    1 ≤ TauCeti.wassersteinEDist 2 witnessInitDist₀ witnessInitDist₁ ∧
      TauCeti.wassersteinEDist 2 witnessInitDist₀ witnessInitDist₁ ≠ ⊤ := by
  have : IsProbabilityMeasure witnessInitDist₀ := isProbabilityMeasure_witnessInitDist₀
  have : IsProbabilityMeasure witnessInitDist₁ := isProbabilityMeasure_witnessInitDist₁
  let S₀ : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[1, 0], !₂[0, 1]}
  let S₁ : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[-1, 0], !₂[0, -1]}
  have hS₀_meas : MeasurableSet S₀ := by measurability
  have hS₁_meas : MeasurableSet S₁ := by measurability
  have hS₀_null : witnessInitDist₀ S₀ᶜ = 0 := by simp [witnessInitDist₀, S₀, hS₀_meas.compl]
  have hS₁_null : witnessInitDist₁ S₁ᶜ = 0 := by simp [witnessInitDist₁, S₁, hS₁_meas.compl]
  have hpair_ge : ∀ x ∈ S₀, ∀ y ∈ S₁, (1 : ℝ≥0∞) ≤ edist x y := by
    intro x hx y hy
    rw [edist_dist, ENNReal.one_le_ofReal]
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      · simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  have hpair_le : ∀ x ∈ S₀, ∀ y ∈ S₁, edist x y ≤ 2 := by
    intro x hx y hy
    calc edist x y = ENNReal.ofReal (dist x y) := edist_dist x y
      _ ≤ ENNReal.ofReal 2 := by
          refine ENNReal.ofReal_le_ofReal ?_
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
            · simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
              norm_num [Real.sqrt_le_iff]
      _ ≤ 2 := by norm_num
  refine ⟨TauCeti.le_wassersteinEDist fun π hπ ↦ ?_, ?_⟩
  · have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂π,
        ‖(1 : ℝ≥0∞)‖ₑ ≤ ‖edist z.1 z.2‖ₑ := by
      filter_upwards [ae_mem_of_compl_eq_zero hS₀_meas hπ.fst_eq hS₀_null,
        ae_mem_snd_of_compl_eq_zero hS₁_meas hπ.snd_eq hS₁_null] with z hz₁ hz₂
      simpa only [eNorm_eq_self] using hpair_ge z.1 hz₁ z.2 hz₂
    have hconst : eLpNorm (fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 : ℝ≥0∞)) 2 π = 1 := by
      rw [eLpNorm_const (1 : ℝ≥0∞) two_ne_zero (IsProbabilityMeasure.ne_zero π)]
      simp
    exact hconst ▸ eLpNorm_mono_eNorm_ae
      (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ≥0∞)) π) hae
  · let π₀ := witnessInitDist₀.prod witnessInitDist₁
    have hπ₀ : TauCeti.IsCoupling π₀ witnessInitDist₀ witnessInitDist₁ :=
      TauCeti.isCoupling_prod witnessInitDist₀ witnessInitDist₁
    have hae : ∀ᵐ z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ∂π₀,
        ‖edist z.1 z.2‖ₑ ≤ ‖(2 : ℝ≥0∞)‖ₑ := by
      filter_upwards [ae_mem_of_compl_eq_zero hS₀_meas hπ₀.fst_eq hS₀_null,
        ae_mem_snd_of_compl_eq_zero hS₁_meas hπ₀.snd_eq hS₁_null] with z hz₁ hz₂
      simpa only [eNorm_eq_self] using hpair_le z.1 hz₁ z.2 hz₂
    have hle : TauCeti.wassersteinEDist 2 witnessInitDist₀ witnessInitDist₁ ≤ 2 := by
      refine (TauCeti.wassersteinEDist_le hπ₀ 2).trans ?_
      refine (eLpNorm_mono_eNorm_ae measurable_edist.aestronglyMeasurable hae).trans ?_
      rw [eLpNorm_const' (2 : ℝ≥0∞) two_ne_zero ENNReal.ofNat_ne_top]
      simp [measure_univ]
    exact ne_top_of_le_ne_top ENNReal.ofNat_ne_top hle

/-- **Exponential $W_2$ contraction on the 2D anisotropic witness**: pushing forward
`witnessInitDist₀` and `witnessInitDist₁` along `witnessAnisoField` contracts their `2`-Wasserstein
distance exponentially with rate `δ = 3 / 2 > 0` for all `t ≥ 0` (and in particular on
`t ∈ Icc 0 1`). -/
theorem wassersteinTwo_robustness_witness {t : ℝ} (ht : 0 ≤ t) :
    TauCeti.wassersteinEDist 2
        (pushforwardPath witnessInitDist₀ witnessAnisoField continuous_witnessAnisoField
          lipschitzWith_witnessAnisoField bound_witnessAnisoField t)
        (pushforwardPath witnessInitDist₁ witnessAnisoField continuous_witnessAnisoField
          lipschitzWith_witnessAnisoField bound_witnessAnisoField t) ≤
      ENNReal.ofReal (Real.exp (-(3 / 2 : ℝ) * t)) *
        TauCeti.wassersteinEDist 2 witnessInitDist₀ witnessInitDist₁ ∧
      (TauCeti.wassersteinEDist 2
        (pushforwardPath witnessInitDist₀ witnessAnisoField continuous_witnessAnisoField
          lipschitzWith_witnessAnisoField bound_witnessAnisoField t)
        (pushforwardPath witnessInitDist₁ witnessAnisoField continuous_witnessAnisoField
          lipschitzWith_witnessAnisoField bound_witnessAnisoField t)).toReal ≤
        Real.exp (-(3 / 2 : ℝ) * t) *
          (TauCeti.wassersteinEDist 2 witnessInitDist₀ witnessInitDist₁).toReal := by
  have : IsProbabilityMeasure witnessInitDist₀ := isProbabilityMeasure_witnessInitDist₀
  have : IsProbabilityMeasure witnessInitDist₁ := isProbabilityMeasure_witnessInitDist₁
  rw [pushforwardPath_def, pushforwardPath_def]
  have hΦ_meas : Measurable (flowMap witnessAnisoField continuous_witnessAnisoField
      lipschitzWith_witnessAnisoField bound_witnessAnisoField t) :=
    (continuous_flowMap witnessAnisoField continuous_witnessAnisoField
      lipschitzWith_witnessAnisoField bound_witnessAnisoField).comp
      (continuous_const.prodMk continuous_id) |>.measurable
  have hΦ_lip : ∀ x ∈ sublevelSet witnessAnisoV 4, ∀ y ∈ sublevelSet witnessAnisoV 4,
      ‖flowMap witnessAnisoField continuous_witnessAnisoField lipschitzWith_witnessAnisoField
          bound_witnessAnisoField t x -
        flowMap witnessAnisoField continuous_witnessAnisoField lipschitzWith_witnessAnisoField
          bound_witnessAnisoField t y‖ ≤
        Real.exp (-(3 / 2 : ℝ) * t) * ‖x - y‖ :=
    fun x₀ hx₀ y₀ hy₀ ↦ norm_flowMap_sub_le_exp_mul witnessAnisoField continuous_witnessAnisoField
      lipschitzWith_witnessAnisoField bound_witnessAnisoField ht
      (fun z₀ hz₀ s hs ↦ mem_sublevelSet_flowMap_witnessAnisoField hz₀ hs.1)
      (fun s _ ↦ contraction_witnessAnisoField 4 s) hx₀ hy₀
  exact ⟨wassersteinEDist_pushforward_le_of_contraction
    (measurableSet_sublevelSet continuous_witnessAnisoV 4) hΦ_meas (Real.exp_pos _).le hΦ_lip
    2 witnessInitDist₀ witnessInitDist₁ witnessInitDist₀_compl_sublevel
    witnessInitDist₁_compl_sublevel,
    wassersteinDist_pushforward_le_of_contraction
    (measurableSet_sublevelSet continuous_witnessAnisoV 4) hΦ_meas (Real.exp_pos _).le hΦ_lip
    2 witnessInitDist₀ witnessInitDist₁ witnessInitDist₀_compl_sublevel
    witnessInitDist₁_compl_sublevel one_le_wassersteinEDist_witness_and_ne_top.2⟩

end Witness2D

end Papers.arxiv_2607_14272

end
