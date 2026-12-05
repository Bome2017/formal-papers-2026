module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Brantner, Tomasz Tyranowski,
   "Learning Deterministic and Stochastic Forced Hamiltonian Systems", arXiv:2608.19688 (v1),
   https://arxiv.org/abs/2608.19688. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2608_19688.FaadiBrunoComp
public import Papers.arxiv_2608_19688.LagrangeDAlembertFlow

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Multi-Step Integrator Iteration, Discrete Grönwall, and Short-Time Euler Bounds

Multi-step composition of non-autonomous one-step integrators, discrete Grönwall stability bounds,
and short-time spatial derivative and explicit Euler consistency bounds for non-autonomous ODE
flows in the $C^r(K)$ compact-set seminorm.

## Main declarations

- **Multi-step iteration and discrete Grönwall**: `oneStepIter`, `oneStepIter_zero`,
  `oneStepIter_succ`, `oneStepIter_one`, `discrete_gronwall_le`, `discrete_gronwall_zero_le`.
- **Short-time flow and Euler consistency bounds**:
  `exists_shortTime_iteratedFDeriv_odeTimeFlow_le`, `exists_crNormOn_odeTimeFlow_sub_euler_le`.

## Source correspondence

From `main.tex` (`arXiv:2608.19688v1`), proven under standard
Lean axioms:
- `\label{thm:Convergence of first-order one-step methods}` (`main.tex` lines 397–566,
  multi-step iteration, discrete Grönwall recursion, short-time flow derivative bounds, and
  explicit Euler $O(\Delta t^2)$ remainder): `oneStepIter`, `discrete_gronwall_le`,
  `discrete_gronwall_zero_le`, `exists_shortTime_iteratedFDeriv_odeTimeFlow_le`,
  `exists_crNormOn_odeTimeFlow_sub_euler_le`.

## Formalization Notes

None.
-/

public section
noncomputable section

open scoped ContDiff InnerProductSpace Topology Pointwise

namespace Papers.arxiv_2608_19688

/-! ### 1. Multi-Step One-Step Composition and Discrete Grönwall Inequality -/

section OneStepIterAndGronwall

/-- Iterated composition `Φ_{Δt}^k` of a non-autonomous one-step method `F_hat` with step size
`Δt`, starting at the identity for `k = 0` and advancing from `k * Δt` to `(k + 1) * Δt` at step
`k + 1`. -/
@[expose] def oneStepIter {α : Type*} (F_hat : ℝ → ℝ → α → α) (Δt : ℝ) : ℕ → α → α
  | 0, x => x
  | k + 1, x => F_hat (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt) (oneStepIter F_hat Δt k x)

theorem oneStepIter_def {α : Type*} (F_hat : ℝ → ℝ → α → α) (Δt : ℝ) :
    ∀ k x, oneStepIter F_hat Δt k x =
      match k with
      | 0 => x
      | j + 1 => F_hat (((j + 1 : ℕ) : ℝ) * Δt) ((j : ℝ) * Δt) (oneStepIter F_hat Δt j x)
  | 0, _ => rfl
  | _ + 1, _ => rfl

@[simp, grind =] theorem oneStepIter_zero {α : Type*} (F_hat : ℝ → ℝ → α → α) (Δt : ℝ) (x : α) :
    oneStepIter F_hat Δt 0 x = x := rfl

@[simp, grind =] theorem oneStepIter_succ {α : Type*} (F_hat : ℝ → ℝ → α → α) (Δt : ℝ)
    (k : ℕ) (x : α) :
    oneStepIter F_hat Δt (k + 1) x =
      F_hat (((k + 1 : ℕ) : ℝ) * Δt) ((k : ℝ) * Δt) (oneStepIter F_hat Δt k x) := rfl

/-- Single-step specialization `oneStepIter F_hat Δt 1 x = F_hat Δt 0 x`. -/
theorem oneStepIter_one {α : Type*} (F_hat : ℝ → ℝ → α → α) (Δt : ℝ) (x : α) :
    oneStepIter F_hat Δt 1 x = F_hat Δt 0 x := by
  simp

private lemma discrete_gronwall_pow_le {L h δ : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    {u : ℕ → ℝ} {k : ℕ} (hstep : ∀ j < k, u (j + 1) ≤ (1 + L * h) * u j + δ * h) :
    u k ≤ (1 + L * h) ^ k * u 0 + (((1 + L * h) ^ k - 1) / L) * δ := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hj : u j ≤ (1 + L * h) ^ j * u 0 + (((1 + L * h) ^ j - 1) / L) * δ :=
      ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    have h1Lh : 0 ≤ 1 + L * h := by positivity
    have hL0 : L ≠ 0 := hL.ne'
    calc u (j + 1)
      _ ≤ (1 + L * h) * u j + δ * h := hstep j (Nat.lt_succ_self j)
      _ ≤ (1 + L * h) * ((1 + L * h) ^ j * u 0 + (((1 + L * h) ^ j - 1) / L) * δ) + δ * h := by
          gcongr
      _ = (1 + L * h) ^ (j + 1) * u 0 + (((1 + L * h) ^ (j + 1) - 1) / L) * δ := by
          rw [pow_succ]
          field_simp [hL0]
          ring

/-- Discrete Grönwall inequality: if `0 < L`, `0 ≤ h`, `0 ≤ δ`, `0 ≤ u 0`, and
`u (j + 1) ≤ (1 + L * h) * u j + δ * h` for all `j < k`, then
`u k ≤ exp (k * L * h) * u 0 + ((exp (k * L * h) - 1) / L) * δ`. -/
theorem discrete_gronwall_le {L h δ : ℝ} (hL : 0 < L) (hh : 0 ≤ h) (hδ : 0 ≤ δ)
    {u : ℕ → ℝ} (hu0 : 0 ≤ u 0) {k : ℕ}
    (hstep : ∀ j < k, u (j + 1) ≤ (1 + L * h) * u j + δ * h) :
    u k ≤ Real.exp ((k : ℝ) * L * h) * u 0 +
      ((Real.exp ((k : ℝ) * L * h) - 1) / L) * δ := by
  have hpow : (1 + L * h) ^ k ≤ Real.exp ((k : ℝ) * L * h) := by
    have h1 : 1 + L * h ≤ Real.exp (L * h) := by
      simpa [add_comm] using Real.add_one_le_exp (L * h)
    calc (1 + L * h) ^ k
      _ ≤ (Real.exp (L * h)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = Real.exp ((k : ℝ) * L * h) := by
          rw [← Real.exp_nat_mul]
          ring_nf
  refine (discrete_gronwall_pow_le hL hh hstep).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right hpow hu0
  · exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hL.le) hδ

/-- Zero-initial-error discrete Grönwall bound over horizon `(k : ℝ) * h ≤ T`:
`u k ≤ ((exp (L * T) - 1) / L) * δ`. -/
theorem discrete_gronwall_zero_le {L T h δ : ℝ} (hL : 0 < L) (hh : 0 ≤ h)
    (hδ : 0 ≤ δ) {u : ℕ → ℝ} (hu0 : u 0 = 0) {k : ℕ} (hkT : (k : ℝ) * h ≤ T)
    (hstep : ∀ j < k, u (j + 1) ≤ (1 + L * h) * u j + δ * h) :
    u k ≤ ((Real.exp (L * T) - 1) / L) * δ := by
  have hgr := discrete_gronwall_le hL hh hδ (le_of_eq hu0.symm) hstep
  rw [hu0, mul_zero, zero_add] at hgr
  have hexp : Real.exp ((k : ℝ) * L * h) ≤ Real.exp (L * T) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hgr.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub_right hexp 1) hL.le) hδ)

end OneStepIterAndGronwall

/-! ### 2. Short-Time Spatial Derivative and Explicit Euler Remainder Bounds for `odeTimeFlow` -/

section ShortTimeAndEulerBounds

private lemma contOn_norm_iteratedFDeriv_open {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {l r : ℕ} {K U : Set E}
    {h : E → F} (hU : IsOpen U) (hKU : K ⊆ U) (hh : ContDiffOn ℝ (r : ℕ∞) h U) (hl : l ≤ r) :
    ContinuousOn (fun x ↦ ‖iteratedFDeriv ℝ l h x‖) K :=
  (continuous_norm.comp_continuousOn
    ((hh.continuousOn_iteratedFDerivWithin (by exact_mod_cast hl) hU.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedFDerivWithin_of_isOpen l hU hx).symm)).mono hKU

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) (l : ℕ) : iteratedFDeriv ℝ l f₁ x = iteratedFDeriv ℝ l f₂ x := by
  rw [← iteratedFDerivWithin_univ,
    (hev.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hev.self_of_nhds l,
    iteratedFDerivWithin_univ]

private lemma fderiv_eq_of_eventuallyEq {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f₁ f₂ : E → F} {x : E}
    (hev : f₁ =ᶠ[𝓝 x] f₂) : fderiv ℝ f₁ x = fderiv ℝ f₂ x :=
  Filter.EventuallyEq.fderiv_eq hev

private noncomputable def nemytskiiMap {K : Type*} [TopologicalSpace K]
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (G : K → E → F) (hG : Continuous (Function.uncurry G))
    (γ : C(K, E)) : C(K, F) :=
  ⟨fun t ↦ G t (γ t), hG.comp (continuous_id.prodMk γ.continuous)⟩

private lemma continuous_nemytskiiMap {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (G : K → E → F) (hG : Continuous (Function.uncurry G)) :
    Continuous (nemytskiiMap G hG) := by
  rw [continuous_iff_continuousAt]
  intro γ
  rw [Metric.continuousAt_iff']
  intro ε hε
  have hcomp : IsCompact (Set.range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt (Function.uncurry G)
      (fun _ _ ↦ hG.continuousAt) (Metric.dist_mem_uniformity (half_pos hε))
  filter_upwards [Metric.ball_mem_nhds γ hδ] with h hh
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).2 fun t ↦ ?_) (half_lt_self hε)
  have hpair : dist (t, γ t) (t, h t) < δ := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
    exact (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hlt : dist (G t (γ t)) (G t (h t)) < ε / 2 := hd hpair (Set.mem_range_self t)
  rw [dist_comm, dist_eq_norm] at hlt
  exact hlt.le

private lemma hasFDerivAt_nemytskiiMap {K : Type*} [MetricSpace K] [CompactSpace K]
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (Function.uncurry G))
    (hG_diff : ∀ t, Differentiable ℝ (G t))
    (hG_fderiv : Continuous (fun p : K × E ↦ fderiv ℝ (G p.1) p.2)) (γ : C(K, E)) :
    HasFDerivAt (nemytskiiMap G hG_cont)
      (ContinuousMap.applyContinuousLinearMap
        ⟨fun t ↦ fderiv ℝ (G t) (γ t),
          hG_fderiv.comp (continuous_id.prodMk γ.continuous)⟩) γ := by
  let Df : K × E → E →L[ℝ] F := fun p ↦ fderiv ℝ (G p.1) p.2
  have hcomp : IsCompact (Set.range fun t : K ↦ (t, γ t)) :=
    isCompact_range (continuous_id.prodMk γ.continuous)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_uniformity_dist.mp <|
    hcomp.uniformContinuousAt_of_continuousAt Df
      (fun _ _ ↦ hG_fderiv.continuousAt) (Metric.dist_mem_uniformity hc)
  filter_upwards [Metric.ball_mem_nhds γ hδ] with h hh
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_
  have hpoint : dist (h t) (γ t) < δ := (ContinuousMap.dist_apply_le_dist t).trans_lt hh
  have hbound : ∀ z ∈ segment ℝ (γ t) (h t), ‖fderiv ℝ (G t) z - fderiv ℝ (G t) (γ t)‖ ≤ c := by
    intro z hz
    have hseg : dist z (γ t) < δ := by
      simpa only [dist_eq_norm] using (norm_sub_le_of_mem_segment hz).trans_lt
        (by simpa only [dist_eq_norm] using hpoint)
    have hpair : dist (t, γ t) (t, z) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_comm]
      exact hseg
    have hlt : dist (Df (t, γ t)) (Df (t, z)) < c := hd hpair (Set.mem_range_self t)
    rw [dist_comm, dist_eq_norm] at hlt
    exact hlt.le
  simp only [ContinuousMap.sub_apply, nemytskiiMap, ContinuousMap.coe_mk,
    ContinuousMap.applyContinuousLinearMap_apply]
  exact ((convex_segment (𝕜 := ℝ) (γ t) (h t)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ ↦ hG_diff t z) hbound (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)).trans
    (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (h - γ) t) hc.le)

private lemma continuous_fderiv_of_iteratedFDeriv_one {K E F : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : K → E → F} (h1 : Continuous fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) :
    Continuous fun p : K × E ↦ fderiv ℝ (G p.1) p.2 := by
  have hfun : (fun p : K × E ↦ fderiv ℝ (G p.1) p.2) =
      (continuousMultilinearCurryFin1 ℝ E F) ∘
        (fun p : K × E ↦ iteratedFDeriv ℝ 1 (G p.1) p.2) := by
    ext p v; simp [continuousMultilinearCurryFin1_apply]
  rw [hfun]; exact (continuousMultilinearCurryFin1 ℝ E F).continuous.comp h1

private lemma contDiff_nemytskiiMap_nat.{u} {K : Type*} [MetricSpace K] [CompactSpace K]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : K → E → F) (hG_cont : Continuous (Function.uncurry G))
    (hG_smooth : ∀ t, ContDiff ℝ m (G t))
    (hG_iter : ∀ k ≤ m, Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (G p.1) p.2)) :
    ContDiff ℝ m (nemytskiiMap G hG_cont) := by
  induction m generalizing F with
  | zero => exact contDiff_zero.mpr (continuous_nemytskiiMap G hG_cont)
  | succ m ih =>
    have hG_fderiv_cont :=
      continuous_fderiv_of_iteratedFDeriv_one (hG_iter 1 (Nat.succ_le_succ (Nat.zero_le m)))
    have hG'_iter : ∀ k ≤ m,
        Continuous (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) := by
      intro k hk
      have hfun : (fun p : K × E ↦ iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ (G p.1) x) p.2) =
          (continuousMultilinearCurryRightEquiv' ℝ k E F) ∘
            (fun p : K × E ↦ iteratedFDeriv ℝ (k + 1) (G p.1) p.2) := by
        ext p; simp [iteratedFDeriv_succ_eq_comp_right]
      rw [hfun]
      exact (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.comp
        (hG_iter (k + 1) (Nat.succ_le_succ hk))
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun γ ↦ ContinuousMap.applyContinuousLinearMap
        (nemytskiiMap (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont γ),
      (ContinuousLinearMap.contDiff _).comp (ih (fun t x ↦ fderiv ℝ (G t) x) hG_fderiv_cont
        (fun t ↦ (hG_smooth t).fderiv_right (m := m) (by exact_mod_cast le_rfl)) hG'_iter),
      fun γ ↦ hasFDerivAt_nemytskiiMap G hG_cont
        (fun t ↦ (hG_smooth t).differentiable (by simp)) hG_fderiv_cont γ⟩

private noncomputable def pathIntCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT0 : 0 ≤ T) (a b : ℝ) : C(Set.Icc 0 T, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ τ in a..b, u (Set.projIcc 0 T hT0 τ)
      map_add' := fun u₁ u₂ ↦ by
        simp only [ContinuousMap.add_apply]
        exact intervalIntegral.integral_add
          ((u₁.continuous.comp (continuous_projIcc (h := hT0))).intervalIntegrable a b)
          ((u₂.continuous.comp (continuous_projIcc (h := hT0))).intervalIntegrable a b)
      map_smul' := fun c u ↦ by
        simp only [ContinuousMap.smul_apply, RingHom.id_apply, intervalIntegral.integral_smul] }
    |b - a| fun u ↦ by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖u‖) fun τ _ ↦
        ContinuousMap.norm_coe_le_norm u _).trans_eq (mul_comm _ _)

private lemma pathIntCLM_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (hT0 : 0 ≤ T) (a b : ℝ) (u : C(Set.Icc 0 T, E)) :
    pathIntCLM T hT0 a b u = ∫ τ in a..b, u (Set.projIcc 0 T hT0 τ) := rfl

private lemma norm_iteratedFDeriv_pathIntCLM_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT0 : 0 ≤ T) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T) (hab : a ≤ b)
    {m : ℕ} {Ψ : E → C(Set.Icc 0 T, E)} (hΨ : ContDiff ℝ (m : ℕ∞) Ψ)
    {x : E} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ τ : Set.Icc 0 T, (τ : ℝ) ∈ Set.Icc a b →
      ‖iteratedFDeriv ℝ m (fun z ↦ Ψ z τ) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m (fun z ↦ ∫ τ in a..b, Ψ z (Set.projIcc 0 T hT0 τ)) x‖ ≤ (b - a) * B := by
  let L : C(Set.Icc 0 T, E) →L[ℝ] E := pathIntCLM T hT0 a b
  change ‖iteratedFDeriv ℝ m (⇑L ∘ Ψ) x‖ ≤ (b - a) * B
  rw [L.iteratedFDeriv_comp_left (n := (m : ℕ∞)) hΨ.contDiffAt le_rfl]
  refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg (sub_nonneg.mpr hab) hB0) fun v ↦ ?_
  change ‖∫ τ in a..b, (iteratedFDeriv ℝ m Ψ x v) (Set.projIcc 0 T hT0 τ)‖ ≤ _
  have hconst : ∀ τ ∈ Set.uIoc a b,
      ‖(iteratedFDeriv ℝ m Ψ x v) (Set.projIcc 0 T hT0 τ)‖ ≤ B * ∏ i, ‖v i‖ := by
    intro τ hτ
    have hτ_ab : τ ∈ Set.Icc a b := by
      rw [Set.uIoc_of_le hab] at hτ
      exact ⟨hτ.1.le, hτ.2⟩
    have hτ_T : τ ∈ Set.Icc 0 T := ⟨ha.1.trans hτ_ab.1, hτ_ab.2.trans hb.2⟩
    let τ' : Set.Icc 0 T := Set.projIcc 0 T hT0 τ
    have hτ'_val : (τ' : ℝ) ∈ Set.Icc a b := by
      simpa [τ', Set.projIcc_of_mem hT0 hτ_T] using hτ_ab
    have heval := congrArg (fun M ↦ M v)
      ((ContinuousMap.evalCLM ℝ τ').iteratedFDeriv_comp_left (n := (m : ℕ∞)) (f := Ψ) (x := x)
        hΨ.contDiffAt le_rfl)
    change ‖(iteratedFDeriv ℝ m Ψ x v) τ'‖ ≤ _
    rw [show (iteratedFDeriv ℝ m Ψ x v) τ' = iteratedFDeriv ℝ m (fun z ↦ Ψ z τ') x v from
      heval.symm]
    exact (ContinuousMultilinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (hB τ' hτ'_val) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hconst).trans_eq ?_
  rw [abs_of_nonneg (sub_nonneg.mpr hab)]
  ring

private lemma iteratedFDeriv_id_of_two_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (hm : 2 ≤ m) (x : E) :
    iteratedFDeriv ℝ m (id : E → E) x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
    show (fun y : E ↦ fderiv ℝ (id : E → E) y) = fun _ ↦ ContinuousLinearMap.id ℝ E from
      funext fun y ↦ fderiv_fun_id,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero]

private lemma shortTime_nonautFlow_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {r : ℕ} {T K_lip : ℝ} (hT : 0 < T) (hK_nn : 0 ≤ K_lip)
    {F_bump : ℝ → E → E}
    (hF_univ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hF_slice : ∀ τ ∈ Set.Icc 0 T, ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (F_bump τ))
    (hF_iter : ∀ j ≤ r + 1, ContinuousOn (fun p : ℝ × E ↦ iteratedFDeriv ℝ j (F_bump p.1) p.2)
      (Set.Icc 0 T ×ˢ Set.univ))
    (hLip : ∀ τ ∈ Set.Icc 0 T, ∀ y z, ‖F_bump τ y - F_bump τ z‖ ≤ K_lip * ‖y - z‖)
    {M_der : ℕ → ℝ} (hM : ∀ j ≤ r + 1, 0 ≤ M_der j ∧
      ∀ τ ∈ Set.Icc 0 T, ∀ y, ‖iteratedFDeriv ℝ j (F_bump τ) y‖ ≤ M_der j)
    {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 ≤ h → h ≤ T → ∀ t ∈ Set.Icc 0 (T - h), ∀ x ∈ S,
      ‖ODE.nonautFlow F_bump 0 T t x (t + h) - x‖ ≤ C * h ∧
      ‖fderiv ℝ (fun z ↦ ODE.nonautFlow F_bump 0 T t z (t + h)) x -
        ContinuousLinearMap.id ℝ E‖ ≤ C * h ∧
      (∀ m, 2 ≤ m → m ≤ r + 1 →
        ‖iteratedFDeriv ℝ m (fun z ↦ ODE.nonautFlow F_bump 0 T t z (t + h)) x‖ ≤ C * h) := by
  obtain ⟨B_der, hB_pos, hB_der⟩ := exists_nonautFlow_deriv_bounds_on_compact hT hK_nn
    hF_univ hF_slice hF_iter hLip (hM 0 (Nat.zero_le _)).1 (fun τ hτ y ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := E)]
      exact (hM 0 (Nat.zero_le _)).2 τ hτ y) hS
  let M_max : ℝ := (Finset.range (r + 2)).sup' ⟨0, by simp⟩ M_der
  have hM_max_nn : 0 ≤ M_max := (hM 0 (Nat.zero_le _)).1.trans
    (Finset.le_sup' M_der (Finset.mem_range.mpr (by omega)))
  have hM_le : ∀ j ≤ r + 1, M_der j ≤ M_max := fun j hj ↦
    Finset.le_sup' M_der (Finset.mem_range.mpr (by omega))
  let C : ℝ := ((r + 1).factorial : ℝ) * M_max * (max B_der 1) ^ (r + 1) + 1
  have hC_pos : 0 < C := by
    have : 0 ≤ ((r + 1).factorial : ℝ) * M_max * (max B_der 1) ^ (r + 1) := by
      have : 0 ≤ max B_der 1 := le_trans zero_le_one (le_max_right _ _)
      positivity
    dsimp only [C]; linarith
  let G : Set.Icc 0 T → E → E := fun τ y ↦ F_bump τ y
  have hG_cont : Continuous (Function.uncurry G) :=
    hF_univ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, trivial⟩
  have hN_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (nemytskiiMap G hG_cont) :=
    contDiff_nemytskiiMap_nat (r + 1) G hG_cont (fun τ ↦ hF_slice τ τ.2)
      (fun k hk ↦ (hF_iter k hk).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.2, trivial⟩)
  refine ⟨C, hC_pos, fun h hh0 hhT t ht_sub x hx ↦ ?_⟩
  have hT0 : 0 ≤ T := hT.le
  have ht : t ∈ Set.Icc 0 T := ⟨ht_sub.1, by linarith [ht_sub.2]⟩
  have hth : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht_sub.1], by linarith [ht_sub.2]⟩
  let Φ_path : E → C(Set.Icc 0 T, E) := fun z ↦
    ⟨fun τ : Set.Icc 0 T ↦ ODE.nonautFlow F_bump 0 T t z τ,
      (ODE.continuousOn_nonautFlow ht hF_univ.continuousOn hLip z).comp_continuous
        continuous_subtype_val fun τ ↦ τ.2⟩
  have hΦ_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Φ_path := by
    simpa [Nat.cast_add, Nat.cast_one] using ODE.contDiff_nonautFlow_path (n := (r : ℕ∞)) ht
      hF_univ.continuousOn (by exact_mod_cast hF_slice)
      (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
  let Ψ_path : E → C(Set.Icc 0 T, E) := nemytskiiMap G hG_cont ∘ Φ_path
  have hΨ_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Ψ_path := hN_smooth.comp hΦ_smooth
  let intMap : E → E := fun z ↦ ∫ τ in t..(t + h), Ψ_path z (Set.projIcc 0 T hT0 τ)
  have hint_eq : ∀ z : E, ODE.nonautFlow F_bump 0 T t z (t + h) = z + intMap z := fun z ↦ by
    rw [ODE.nonautFlow_eq_integral ht hF_univ.continuousOn hLip z hth]
    refine congrArg (z + ·) (intervalIntegral.integral_congr fun τ hτ ↦ ?_)
    have hτ_mem : τ ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ht hth hτ
    simp [Ψ_path, nemytskiiMap, G, Φ_path, Set.projIcc_of_mem hT0 hτ_mem]
  have hint_bound : ∀ m ≤ r + 1, ‖iteratedFDeriv ℝ m intMap x‖ ≤ C * h := fun m hm ↦ by
    have hslice_bound : ∀ τ : Set.Icc 0 T, (τ : ℝ) ∈ Set.Icc t (t + h) →
        ‖iteratedFDeriv ℝ m (fun z ↦ Ψ_path z τ) x‖ ≤ C := by
      intro τ _
      change ‖iteratedFDeriv ℝ m ((F_bump τ) ∘ fun z ↦ ODE.nonautFlow F_bump 0 T t z τ) x‖ ≤ C
      have hcb := norm_iteratedFDeriv_comp_le (hF_slice τ τ.2)
        (ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht τ.2 (by exact_mod_cast hF_slice)
          (fun j hj ↦ hF_iter j (by exact_mod_cast hj)) hLip)
        (by exact_mod_cast hm) x
        (fun i hi ↦ ((hM i (hi.trans hm)).2 τ τ.2 _).trans (hM_le i (hi.trans hm)))
        (fun i hi1 hil ↦ ((hB_der i (hil.trans hm) t ht τ τ.2 x hx).trans
          (le_max_left B_der 1)).trans
          (le_self_pow₀ (le_max_right B_der 1) (Nat.one_le_iff_ne_zero.mp hi1)))
      have hfac : (m.factorial : ℝ) ≤ ((r + 1).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le hm)
      have hpow : (max B_der 1) ^ m ≤ (max B_der 1) ^ (r + 1) :=
        pow_le_pow_right₀ (le_max_right B_der 1) hm
      have hmax0 : 0 ≤ (max B_der 1) ^ m :=
        pow_nonneg (le_trans zero_le_one (le_max_right B_der 1)) m
      refine hcb.trans ?_
      calc (m.factorial : ℝ) * M_max * (max B_der 1) ^ m
        _ ≤ ((r + 1).factorial : ℝ) * M_max * (max B_der 1) ^ (r + 1) := by gcongr
        _ ≤ C := by dsimp only [C]; linarith
    have hp := norm_iteratedFDeriv_pathIntCLM_le hT0 ht hth (by linarith)
      (hΨ_smooth.of_le (by exact_mod_cast hm)) hC_pos.le hslice_bound
    simpa [intMap, mul_comm] using hp
  have hint_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) intMap :=
    (pathIntCLM (E := E) T hT0 t (t + h)).contDiff.comp hΨ_smooth
  refine ⟨?_, ?_, fun m hm2 hmr ↦ ?_⟩
  · have h0 := hint_bound 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    simpa [hint_eq x] using h0
  · have hfun : (fun z ↦ ODE.nonautFlow F_bump 0 T t z (t + h)) = id + intMap :=
      funext hint_eq
    have hd_int : DifferentiableAt ℝ intMap x :=
      (hint_smooth.differentiable (by simp)) x
    rw [hfun, fderiv_add differentiableAt_id hd_int, fderiv_id, add_sub_cancel_left,
      ← norm_iteratedFDeriv_one]
    exact hint_bound 1 (Nat.le_add_left 1 r)
  · have hfun : (fun z ↦ ODE.nonautFlow F_bump 0 T t z (t + h)) = id + intMap :=
      funext hint_eq
    rw [hfun, iteratedFDeriv_add_apply (contDiff_id.contDiffAt)
      ((hint_smooth.of_le (by exact_mod_cast hmr)).contDiffAt),
      iteratedFDeriv_id_of_two_le hm2 x, zero_add]
    exact hint_bound m hmr

/-- Short-time spatial derivative bounds for `odeTimeFlow`: on any compact set `S`, the state
displacement, Jacobian deviation from the identity, and higher spatial derivatives up to order
`r + 1` over step `h ∈ [0, T]` are all bounded by `C * h` uniformly for `t ∈ [0, T - h]`. -/
theorem exists_shortTime_iteratedFDeriv_odeTimeFlow_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E}
    (hg : IsRegularGlobalOde r T g) {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 ≤ h → h ≤ T → ∀ t ∈ Set.Icc 0 (T - h), ∀ x ∈ S,
      ‖odeTimeFlow T g (t + h) t x - x‖ ≤ C * h ∧
      ‖fderiv ℝ (odeTimeFlow T g (t + h) t) x - ContinuousLinearMap.id ℝ E‖ ≤ C * h ∧
      (∀ m, 2 ≤ m → m ≤ r + 1 →
        ‖iteratedFDeriv ℝ m (odeTimeFlow T g (t + h) t) x‖ ≤ C * h) := by
  obtain ⟨W, F_bump, K_lip, M_der, hW, hSW, hF_univ, hF_slice, hF_iter,
      hK_nn, hLip, hM, _, hagree⟩ := exists_bumped_odeTimeFlow_on_compact hg hS
  obtain ⟨C, hC_pos, hC⟩ := shortTime_nonautFlow_bounds hg.1 hK_nn hF_univ hF_slice hF_iter
    hLip hM hS
  refine ⟨C, hC_pos, fun h hh0 hhT t ht_sub x hx ↦ ?_⟩
  have ht : t ∈ Set.Icc 0 T := ⟨ht_sub.1, by linarith [ht_sub.2]⟩
  have hth : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht_sub.1], by linarith [ht_sub.2]⟩
  have hev : odeTimeFlow T g (t + h) t =ᶠ[𝓝 x] fun z ↦ ODE.nonautFlow F_bump 0 T t z (t + h) := by
    filter_upwards [hW.mem_nhds (hSW hx)] with z hz
    exact hagree z hz t ht (t + h) hth
  obtain ⟨h0, h1, hm⟩ := hC h hh0 hhT t ht_sub x hx
  refine ⟨?_, ?_, fun m hm2 hmr ↦ ?_⟩
  · rwa [hagree x (hSW hx) t ht (t + h) hth]
  · rwa [fderiv_eq_of_eventuallyEq hev]
  · rw [iteratedFDeriv_eq_of_eventuallyEq hev m]
    exact hm m hm2 hmr

private lemma slice_iteratedFDeriv_eq_pull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {T : ℝ} (hT : 0 < T) {F_bump : ℝ → E → E}
    (hF_univ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump)
      (Set.Icc 0 T ×ˢ Set.univ))
    {l : ℕ} (hl : l ≤ r + 1) {s : ℝ} (hs : s ∈ Set.Icc 0 T) (x : E) :
    let ι₂ : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
    let pull : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ ℝ × E) E →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E :=
      ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₂
    iteratedFDeriv ℝ l (F_bump s) x =
      pull (iteratedFDerivWithin ℝ l (Function.uncurry F_bump)
        (Set.Icc 0 T ×ˢ Set.univ) (s, x)) := by
  intro ι₂ pull
  let S_box : Set (ℝ × E) := Set.Icc 0 T ×ˢ Set.univ
  let a : ℝ × E := (s, 0)
  have hpre_univ : (⇑ι₂) ⁻¹' ((-a) +ᵥ S_box) = Set.univ := by
    ext y; simp [ι₂, a, S_box, Set.mem_vadd_set_iff_neg_vadd_mem, hs]
  have hvadd_eq : (-a) +ᵥ S_box = Set.Icc (-s) (T - s) ×ˢ Set.univ := by
    ext q; simp only [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, S_box, a,
      Prod.fst_add, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hap : a + ι₂ x = (s, x) := by ext <;> simp [a, ι₂]
  have hshift_cont : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞)
      (fun q : ℝ × E ↦ Function.uncurry F_bump (a + q)) ((-a) +ᵥ S_box) :=
    hF_univ.comp (contDiff_const.add contDiff_id).contDiffOn fun q hq ↦ by
      rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add] at hq; exact hq
  have hclm := ContinuousLinearMap.iteratedFDerivWithin_comp_right ι₂ hshift_cont
    (hvadd_eq ▸ (uniqueDiffOn_Icc (by linarith : -s < T - s)).prod uniqueDiffOn_univ)
    (by rw [hpre_univ]; exact uniqueDiffOn_univ)
    (x := x) (by rw [Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, hap]
                 exact ⟨hs, trivial⟩)
    (i := l) (by exact_mod_cast hl)
  have hcomp_eq : ((fun q : ℝ × E ↦ Function.uncurry F_bump (a + q)) ∘ ⇑ι₂) = F_bump s := by
    ext y; simp [ι₂, a, Function.uncurry]
  have hshift_eq : iteratedFDerivWithin ℝ l (fun q : ℝ × E ↦ Function.uncurry F_bump (a + q))
      ((-a) +ᵥ S_box) (ι₂ x) =
      iteratedFDerivWithin ℝ l (Function.uncurry F_bump) S_box (s, x) := by
    rw [iteratedFDerivWithin_comp_add_left l a (ι₂ x), vadd_neg_vadd, hap]
  ext v
  conv_lhs => rw [← iteratedFDerivWithin_univ, ← hpre_univ, ← hcomp_eq, hclm, hshift_eq]
  simp [S_box, pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply]

private lemma exists_time_lip_iteratedFDeriv_bump {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : ℕ} {T : ℝ} (hT : 0 < T) {F_bump : ℝ → E → E}
    (hF_univ : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump)
      (Set.Icc 0 T ×ˢ Set.univ))
    {S : Set E} (hS : IsCompact S) :
    ∃ C_time : ℝ, 0 ≤ C_time ∧ ∀ l ≤ r, ∀ t ∈ Set.Icc 0 T, ∀ τ ∈ Set.Icc 0 T, ∀ x ∈ S,
      ‖iteratedFDeriv ℝ l (F_bump τ) x - iteratedFDeriv ℝ l (F_bump t) x‖ ≤
        C_time * |τ - t| := by
  obtain ⟨R₀, hR₀⟩ := hS.exists_bound_of_continuousOn continuous_norm.continuousOn
  let R : ℝ := max R₀ 0 + 1
  have hS_ball : S ⊆ Metric.ball 0 R := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have hx0 : ‖x‖ ≤ R₀ := by simpa using hR₀ x hx
    have : R₀ ≤ max R₀ 0 := le_max_left R₀ 0
    dsimp only [R]; linarith
  let S_box : Set (ℝ × E) := Set.Icc 0 T ×ˢ Set.univ
  let D_box : Set (ℝ × E) := Set.Icc 0 T ×ˢ Metric.ball 0 R
  let K_box : Set (ℝ × E) := Set.Icc 0 T ×ˢ Metric.closedBall 0 R
  have hD_conv : Convex ℝ D_box := (convex_Icc 0 T).prod (convex_ball 0 R)
  have hball_open : IsOpen (Metric.ball (0 : E) R) := Metric.isOpen_ball
  have hD_ud : UniqueDiffOn ℝ D_box :=
    UniqueDiffOn.prod (uniqueDiffOn_Icc hT) hball_open.uniqueDiffOn
  have hS_ud : UniqueDiffOn ℝ S_box := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hK_comp : IsCompact K_box := isCompact_Icc.prod (isCompact_closedBall 0 R)
  have hF_D : ContDiffOn ℝ ((r + 1 : ℕ) : ℕ∞) (Function.uncurry F_bump) D_box :=
    hF_univ.mono (Set.prod_mono_right (Set.subset_univ _))
  have hbound_l : ∀ l ≤ r, ∃ B_l : ℝ, 0 ≤ B_l ∧
      ∀ p ∈ D_box, ‖iteratedFDerivWithin ℝ (l + 1) (Function.uncurry F_bump) D_box p‖ ≤ B_l := by
    intro l hl
    have hcont : ContinuousOn
        (fun p ↦ ‖iteratedFDerivWithin ℝ (l + 1) (Function.uncurry F_bump) S_box p‖) K_box :=
      (continuous_norm.comp_continuousOn
        (hF_univ.continuousOn_iteratedFDerivWithin (by exact_mod_cast Nat.succ_le_succ hl)
          hS_ud)).mono (Set.prod_mono_right (Set.subset_univ _))
    obtain ⟨B_l, hBl⟩ := hK_comp.exists_bound_of_continuousOn hcont
    refine ⟨max B_l 0, le_max_right B_l 0, fun p hp ↦ ?_⟩
    have h_eq : iteratedFDerivWithin ℝ (l + 1) (Function.uncurry F_bump) D_box p =
        iteratedFDerivWithin ℝ (l + 1) (Function.uncurry F_bump) S_box p := by
      have hopen : IsOpen (Set.univ ×ˢ Metric.ball (0 : E) R : Set (ℝ × E)) :=
        isOpen_univ.prod Metric.isOpen_ball
      have hinter : D_box = S_box ∩ (Set.univ ×ˢ Metric.ball 0 R) := by
        ext q; simp [D_box, S_box]
      rw [hinter]
      exact iteratedFDerivWithin_inter_open hopen ⟨trivial, hp.2⟩
    rw [h_eq]
    exact (by simpa using hBl p ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩ :
      ‖iteratedFDerivWithin ℝ (l + 1) (Function.uncurry F_bump) S_box p‖ ≤ B_l).trans
      (le_max_left B_l 0)
  choose B_seq hB_seq using hbound_l
  let B_tot : ℕ → ℝ := fun l ↦ if hl : l ≤ r then B_seq l hl else 0
  let C_time : ℝ := (Finset.range (r + 1)).sup' ⟨0, by simp⟩ B_tot
  have hC_nn : 0 ≤ C_time :=
    (by simpa [B_tot] using (hB_seq 0 (Nat.zero_le r)).1 : 0 ≤ B_tot 0).trans
      (Finset.le_sup' B_tot (Finset.mem_range.mpr (Nat.succ_pos r)))
  refine ⟨C_time, hC_nn, fun l hl t ht τ hτ x hx ↦ ?_⟩
  let ι₂ : E →L[ℝ] ℝ × E := ContinuousLinearMap.inr ℝ ℝ E
  let pull : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ ℝ × E) E →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E :=
    ContinuousMultilinearMap.compContinuousLinearMapL fun _ ↦ ι₂
  have hpull_norm : ‖pull‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun M ↦ by
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
    simp only [pull, ContinuousMultilinearMap.compContinuousLinearMapL_apply,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, one_mul]
    have hnorm_eq : (∏ i, ‖ι₂ (v i)‖) = ∏ i, ‖v i‖ :=
      Finset.prod_congr rfl fun i _ ↦ by simp [ι₂, Prod.norm_def]
    simpa only [hnorm_eq] using M.le_opNorm fun i ↦ ι₂ (v i)
  have hinter : D_box = S_box ∩ (Set.univ ×ˢ Metric.ball 0 R) := by ext q; simp [D_box, S_box]
  have hopen : IsOpen (Set.univ ×ˢ Metric.ball (0 : E) R : Set (ℝ × E)) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hx_ball : x ∈ Metric.ball 0 R := hS_ball hx
  have hpull_s : ∀ s ∈ Set.Icc 0 T,
      iteratedFDeriv ℝ l (F_bump s) x =
        pull (iteratedFDerivWithin ℝ l (Function.uncurry F_bump) D_box (s, x)) := by
    intro s hs
    rw [slice_iteratedFDeriv_eq_pull hT hF_univ (Nat.le_succ_of_le hl) hs x, hinter,
      iteratedFDerivWithin_inter_open hopen ⟨trivial, hx_ball⟩]
  rw [hpull_s τ hτ, hpull_s t ht, ← map_sub]
  have hdiff_D : DifferentiableOn ℝ
      (iteratedFDerivWithin ℝ l (Function.uncurry F_bump) D_box) D_box :=
    hF_D.differentiableOn_iteratedFDerivWithin (by exact_mod_cast Nat.lt_succ_of_le hl) hD_ud
  have hmvt := hD_conv.norm_image_sub_le_of_norm_fderivWithin_le (x := (t, x)) (y := (τ, x))
    hdiff_D
    (fun p hp ↦ by
      rw [norm_fderivWithin_iteratedFDerivWithin]
      exact ((hB_seq l hl).2 p hp).trans
        ((by simp [B_tot, hl] : B_seq l hl ≤ B_tot l).trans
          (Finset.le_sup' B_tot (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))))
    ⟨ht, hx_ball⟩ ⟨hτ, hx_ball⟩
  have hprod_norm : ‖((τ, x) : ℝ × E) - (t, x)‖ = |τ - t| := by
    simp [Prod.norm_def, Real.norm_eq_abs]
  rw [hprod_norm] at hmvt
  exact (pull.le_opNorm _).trans
    ((mul_le_mul hpull_norm hmvt (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Local second-order $C^r(S)$ consistency bound for the explicit Euler step
`x ↦ x + h • g (x, t)` relative to `odeTimeFlow T g (t + h) t` on any compact set `S`. -/
theorem exists_crNormOn_odeTimeFlow_sub_euler_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {r : ℕ} {T : ℝ} {g : E × ℝ → E}
    (hg : IsRegularGlobalOde r T g) {S : Set E} (hS : IsCompact S) :
    ∃ C : ℝ, 0 < C ∧ ∀ h, 0 ≤ h → h ≤ T → ∀ t ∈ Set.Icc 0 (T - h),
      crNormOn r S (fun x ↦ odeTimeFlow T g (t + h) t x - (x + h • g (x, t))) ≤ C * h ^ 2 := by
  obtain ⟨W, F_bump, K_lip, M_der, hW, hSW, hF_univ, hF_slice, hF_iter,
      hK_nn, hLip, hM, hagree_vec, hagree_flow⟩ := exists_bumped_odeTimeFlow_on_compact hg hS
  obtain ⟨B_der, hB_pos, hB_der⟩ := exists_nonautFlow_deriv_bounds_on_compact hg.1 hK_nn
    hF_univ hF_slice hF_iter hLip (hM 0 (Nat.zero_le _)).1 (fun τ hτ y ↦ by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := E)]
      exact (hM 0 (Nat.zero_le _)).2 τ hτ y) hS
  obtain ⟨C_short, hC_short_pos, hC_short⟩ := shortTime_nonautFlow_bounds hg.1 hK_nn
    hF_univ hF_slice hF_iter hLip hM hS
  obtain ⟨C_time, hC_time_nn, hC_time⟩ := exists_time_lip_iteratedFDeriv_bump hg.1 hF_univ hS
  let M_max : ℝ := (Finset.range (r + 2)).sup' ⟨0, by simp⟩ M_der
  have hM_max_nn : 0 ≤ M_max := (hM 0 (Nat.zero_le _)).1.trans
    (Finset.le_sup' M_der (Finset.mem_range.mpr (by omega)))
  have hM_le : ∀ j ≤ r + 1, M_der j ≤ M_max := fun j hj ↦
    Finset.le_sup' M_der (Finset.mem_range.mpr (by omega))
  let K_reach : Set E := Metric.cthickening (M_der 0 * T) S
  have hK_reach : IsCompact K_reach := hS.cthickening
  let B_id : ℝ := crNormOn r S (id : E → E)
  have hB_id_nn : 0 ≤ B_id := crNormOn_nonneg r S id
  let C_int : ℝ := crCompDiffConst r M_max B_der B_id * C_short + C_time + 1
  have hC_int_pos : 0 < C_int := by
    have := crCompDiffConst_nonneg r hM_max_nn hB_pos.le hB_id_nn
    dsimp only [C_int]; positivity
  let G : Set.Icc 0 T → E → E := fun τ y ↦ F_bump τ y
  have hG_cont : Continuous (Function.uncurry G) :=
    hF_univ.continuousOn.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, trivial⟩
  have hN_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (nemytskiiMap G hG_cont) :=
    contDiff_nemytskiiMap_nat (r + 1) G hG_cont (fun τ ↦ hF_slice τ τ.2)
      (fun k hk ↦ (hF_iter k hk).comp_continuous
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
        fun p ↦ ⟨p.1.2, trivial⟩)
  refine ⟨C_int, hC_int_pos, fun h hh0 hhT t ht_sub ↦ ?_⟩
  have hT0 : 0 ≤ T := hg.1.le
  have ht : t ∈ Set.Icc 0 T := ⟨ht_sub.1, by linarith [ht_sub.2]⟩
  have hth : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht_sub.1], by linarith [ht_sub.2]⟩
  have hg_slice : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) (fun x : E ↦ g (x, t)) := by
    rw [← contDiffOn_univ]
    exact hg.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦ ⟨trivial, ht⟩
  have hrem_smooth : ContDiff ℝ (r : ℕ∞)
      (fun x : E ↦ odeTimeFlow T g (t + h) t x - (x + h • g (x, t))) :=
    ((contDiff_odeTimeFlow hg ht hth).of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub
      (contDiff_id.add (contDiff_const.smul (hg_slice.of_le (Nat.cast_le.mpr (Nat.le_succ r)))))
  rw [crNormOn_le_iff hS (fun l hl ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
    (Set.subset_univ S) hrem_smooth.contDiffOn hl) (by positivity)]
  intro l hl x hx
  let Φ_path : E → C(Set.Icc 0 T, E) := fun z ↦
    ⟨fun τ : Set.Icc 0 T ↦ ODE.nonautFlow F_bump 0 T t z τ,
      (ODE.continuousOn_nonautFlow ht hF_univ.continuousOn hLip z).comp_continuous
        continuous_subtype_val fun τ ↦ τ.2⟩
  have hΦ_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Φ_path := by
    simpa [Nat.cast_add, Nat.cast_one] using ODE.contDiff_nonautFlow_path (n := (r : ℕ∞)) ht
      hF_univ.continuousOn (by exact_mod_cast hF_slice)
      (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
  let cMap : E →L[ℝ] C(Set.Icc 0 T, E) := ContinuousLinearMap.const ℝ (Set.Icc 0 T)
  let Θ_path : E → C(Set.Icc 0 T, E) := fun z ↦
    nemytskiiMap G hG_cont (Φ_path z) - cMap (F_bump t z)
  have hΘ_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) Θ_path :=
    (hN_smooth.comp hΦ_smooth).sub (cMap.contDiff.comp (hF_slice t ht))
  have hev : (fun z : E ↦ odeTimeFlow T g (t + h) t z - (z + h • g (z, t))) =ᶠ[𝓝 x]
      fun z ↦ ∫ τ in t..(t + h), Θ_path z (Set.projIcc 0 T hT0 τ) := by
    filter_upwards [hW.mem_nhds (hSW hx)] with z hz
    rw [hagree_flow z hz t ht (t + h) hth,
      ODE.nonautFlow_eq_integral ht hF_univ.continuousOn hLip z hth, ← hagree_vec t ht z hz]
    have hconst_int : ∫ _ in t..(t + h), F_bump t z = h • F_bump t z := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left]
    have hint_f : IntervalIntegrable (fun τ ↦ F_bump τ (ODE.nonautFlow F_bump 0 T t z τ))
        MeasureTheory.volume t (t + h) :=
      ((hF_univ.continuousOn.comp
        (continuousOn_id.prodMk (ODE.continuousOn_nonautFlow ht hF_univ.continuousOn hLip z))
        fun _ hτ ↦ ⟨hτ, trivial⟩).mono (Set.uIcc_subset_Icc ht hth)).intervalIntegrable
    have hsub_int : (∫ τ in t..(t + h), F_bump τ (ODE.nonautFlow F_bump 0 T t z τ)) -
        h • F_bump t z =
        ∫ τ in t..(t + h), (F_bump τ (ODE.nonautFlow F_bump 0 T t z τ) - F_bump t z) := by
      rw [← hconst_int, ← intervalIntegral.integral_sub hint_f intervalIntegrable_const]
    have hcongr : ∫ τ in t..(t + h), (F_bump τ (ODE.nonautFlow F_bump 0 T t z τ) - F_bump t z) =
        ∫ τ in t..(t + h), Θ_path z (Set.projIcc 0 T hT0 τ) :=
      intervalIntegral.integral_congr fun τ hτ ↦ by
        have hτ_mem : τ ∈ Set.Icc 0 T := Set.uIcc_subset_Icc ht hth hτ
        simp [Θ_path, cMap, nemytskiiMap, G, Φ_path, Set.projIcc_of_mem hT0 hτ_mem]
    calc z + (∫ τ in t..(t + h), F_bump τ (ODE.nonautFlow F_bump 0 T t z τ)) -
          (z + h • F_bump t z)
      _ = (∫ τ in t..(t + h), F_bump τ (ODE.nonautFlow F_bump 0 T t z τ)) - h • F_bump t z := by
          abel
      _ = ∫ τ in t..(t + h), Θ_path z (Set.projIcc 0 T hT0 τ) := hsub_int.trans hcongr
  rw [iteratedFDeriv_eq_of_eventuallyEq hev l]
  have hslice_le : ∀ τ' : Set.Icc 0 T, (τ' : ℝ) ∈ Set.Icc t (t + h) →
      ‖iteratedFDeriv ℝ l (fun z ↦ Θ_path z τ') x‖ ≤ C_int * h := by
    intro τ' hτ'_ab
    let τ : ℝ := τ'
    have hτ : τ ∈ Set.Icc 0 T := τ'.2
    let δs : ℝ := τ - t
    have hδs0 : 0 ≤ δs := sub_nonneg.mpr hτ'_ab.1
    have hδsh : δs ≤ h := by dsimp only [δs, τ]; linarith [hτ'_ab.2]
    have hδsT : δs ≤ T := hδsh.trans hhT
    have ht_δs : t ∈ Set.Icc 0 (T - δs) := ⟨ht.1, by dsimp only [δs, τ]; linarith [hτ.2]⟩
    obtain ⟨f_τ, hf_τ_def⟩ : ∃ f_τ : E → E, f_τ = fun z ↦ ODE.nonautFlow F_bump 0 T t z τ :=
      ⟨_, rfl⟩
    have hf_τ_eq : f_τ = fun z ↦ ODE.nonautFlow F_bump 0 T t z (t + δs) := by
      ext z; rw [congrFun hf_τ_def z]; dsimp only [δs]; ring_nf
    have hf_τ_smooth : ContDiff ℝ ((r + 1 : ℕ) : ℕ∞) f_τ := by
      rw [hf_τ_def]
      exact ODE.contDiff_nonautFlow (n := (r : ℕ∞)) ht hτ (by exact_mod_cast hF_slice)
        (fun k hk ↦ hF_iter k (by exact_mod_cast hk)) hLip
    have hseg : ∀ y ∈ S, ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • id y + θ • f_τ y ∈ K_reach := by
      intro y hy θ hθ
      have hdisp : ‖f_τ y - y‖ ≤ M_der 0 * T := by
        rw [congrFun hf_τ_def y, ODE.nonautFlow_eq_integral ht hF_univ.continuousOn hLip y hτ,
          add_sub_cancel_left]
        have hint := intervalIntegral.norm_integral_le_of_norm_le_const
          (C := M_der 0) (f := fun s ↦ F_bump s (ODE.nonautFlow F_bump 0 T t y s)) fun s hs ↦ by
            rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (E := E) (F := E)]
            exact (hM 0 (Nat.zero_le _)).2 s (Set.uIcc_subset_Icc ht hτ (Set.uIoc_subset_uIcc hs)) _
        have habs : |τ - t| ≤ T := by rw [abs_of_nonneg hδs0]; exact hδsT
        exact hint.trans (mul_le_mul_of_nonneg_left habs (hM 0 (Nat.zero_le _)).1)
      have hdist : dist ((1 - θ) • id y + θ • f_τ y) y ≤ M_der 0 * T := by
        rw [id_eq, dist_eq_norm, show (1 - θ) • y + θ • f_τ y - y = θ • (f_τ y - y) by module,
          norm_smul, Real.norm_of_nonneg hθ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hdisp
      refine Metric.mem_cthickening_iff.mpr
        ((Metric.infEDist_le_edist_of_mem hy).trans ?_)
      simpa [edist_dist] using ENNReal.ofReal_le_ofReal hdist
    have hBg : crNormOn (r + 1) K_reach (F_bump τ) ≤ M_max := by
      rw [crNormOn_le_iff hK_reach (fun k hk ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
        (Set.subset_univ _) (hF_slice τ hτ).contDiffOn hk) hM_max_nn]
      intro k hk y _
      exact ((hM k hk).2 τ hτ y).trans (hM_le k hk)
    have hBf₁ : crNormOn r S f_τ ≤ B_der := by
      rw [crNormOn_le_iff hS (fun k hk ↦ contOn_norm_iteratedFDeriv_open isOpen_univ
        (Set.subset_univ _) (hf_τ_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn hk)
        hB_pos.le]
      intro k hk y hy
      rw [hf_τ_def]
      exact hB_der k (Nat.le_succ_of_le hk) t ht τ hτ y hy
    have hf_sub_id : crNormOn r S (fun x ↦ f_τ x - id x) ≤ C_short * h := by
      rw [crNormOn_le_iff hS (fun k hk ↦
        contOn_norm_iteratedFDeriv_open isOpen_univ (Set.subset_univ _)
          (((hf_τ_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ r))).sub contDiff_id).contDiffOn) hk)
        (mul_nonneg hC_short_pos.le hh0)]
      intro k hk y hy
      obtain ⟨hs0, hs1, hsm⟩ := hC_short δs hδs0 hδsT t ht_δs y hy
      have hle_h : C_short * δs ≤ C_short * h := mul_le_mul_of_nonneg_left hδsh hC_short_pos.le
      cases k with
      | zero =>
        rw [norm_iteratedFDeriv_zero, id_eq, congrFun hf_τ_eq y]
        exact hs0.trans hle_h
      | succ j =>
        cases j with
        | zero =>
          rw [norm_iteratedFDeriv_one, show (fun x ↦ f_τ x - id x) = f_τ - id from rfl,
            fderiv_sub (hf_τ_smooth.differentiable (by simp) y) differentiableAt_id,
            fderiv_id, hf_τ_eq]
          exact hs1.trans hle_h
        | succ q =>
          rw [show (fun x ↦ f_τ x - id x) = f_τ - id from rfl,
            iteratedFDeriv_sub_apply
              ((hf_τ_smooth.of_le (Nat.cast_le.mpr (by omega))).contDiffAt) contDiff_id.contDiffAt,
            iteratedFDeriv_id_of_two_le (by omega) y, sub_zero, hf_τ_eq]
          exact (hsm (q + 2) (by omega) (by omega)).trans hle_h
    have hcomp_diff := crNormOn_comp_sub_le hS isOpen_univ (Set.subset_univ S)
      hK_reach isOpen_univ (Set.subset_univ K_reach) hseg
      (hf_τ_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ r))).contDiffOn contDiff_id.contDiffOn
      (hF_slice τ hτ).contDiffOn hM_max_nn hBg hB_pos.le hBf₁ hB_id_nn le_rfl
    let A : E → E := fun z ↦ F_bump τ (f_τ z) - F_bump τ z
    let B_fn : E → E := fun z ↦ F_bump τ z - F_bump t z
    have hA_smooth : ContDiff ℝ (r : ℕ∞) A :=
      (((hF_slice τ hτ).comp hf_τ_smooth).sub (hF_slice τ hτ)).of_le
        (Nat.cast_le.mpr (Nat.le_succ r))
    have hB_smooth : ContDiff ℝ (r : ℕ∞) B_fn :=
      ((hF_slice τ hτ).sub (hF_slice t ht)).of_le (Nat.cast_le.mpr (Nat.le_succ r))
    have hA_pt : ‖iteratedFDeriv ℝ l A x‖ ≤
        crCompDiffConst r M_max B_der B_id * (C_short * h) :=
      (norm_iteratedFDeriv_le_crNormOn_of_contDiff hS hA_smooth hl hx).trans
        (hcomp_diff.trans (mul_le_mul_of_nonneg_left hf_sub_id
          (crCompDiffConst_nonneg r hM_max_nn hB_pos.le hB_id_nn)))
    have hB_pt : ‖iteratedFDeriv ℝ l B_fn x‖ ≤ C_time * h := by
      change ‖iteratedFDeriv ℝ l (F_bump τ - F_bump t) x‖ ≤ _
      rw [iteratedFDeriv_sub_apply
        ((hF_slice τ hτ).of_le (Nat.cast_le.mpr (by omega))).contDiffAt
        ((hF_slice t ht).of_le (Nat.cast_le.mpr (by omega))).contDiffAt]
      exact (hC_time l hl t ht τ hτ x hx).trans
        (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hδs0]; exact hδsh) hC_time_nn)
    have hΘ_split : (fun z ↦ Θ_path z τ') = A + B_fn := by
      ext z; simp [Θ_path, cMap, nemytskiiMap, G, Φ_path, A, B_fn, hf_τ_def, τ]
    rw [hΘ_split, iteratedFDeriv_add_apply
      (hA_smooth.of_le (Nat.cast_le.mpr hl)).contDiffAt
      (hB_smooth.of_le (Nat.cast_le.mpr hl)).contDiffAt]
    refine (norm_add_le _ _).trans ((add_le_add hA_pt hB_pt).trans ?_)
    dsimp only [C_int]
    nlinarith
  have hp := norm_iteratedFDeriv_pathIntCLM_le hT0 ht hth (by linarith)
    (hΘ_smooth.of_le (Nat.cast_le.mpr (Nat.le_succ_of_le hl)))
    (mul_nonneg hC_int_pos.le hh0) hslice_le
  refine hp.trans_eq ?_
  ring

end ShortTimeAndEulerBounds

end Papers.arxiv_2608_19688
end
end
