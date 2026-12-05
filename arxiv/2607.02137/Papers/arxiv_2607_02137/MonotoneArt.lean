/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yilie Huang, Wenpin Tang, Xun Yu Zhou,
   "Adaptive Reparametrized Time for Score-Based Diffusion Sampling", arXiv:2607.02137 (v5),
   https://arxiv.org/abs/2607.02137. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_02137.ArtControl

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Monotone Time Reparameterization for ART and ART-RL

Formalization of Remark 1 (`rem:monotone-art`, `main.tex:508-510`) and Appendix A
(`app:monotone-art`, `main.tex:1320-1396`) of `arXiv:2607.02137v5`: nonnegative controls
`IsNonnegFeedback`, clock monotonicity, constrained ART/ART-RL value functions, direct value-shift
and two-way optimality correspondence, positive-part HJB equations, Theorem 4
(`thm_monotone_equivalence_artRl_optimal`, `thm_monotone_equivalence_art_optimal`), and a 2D
constraint-separation witness (`exists_monotone_equivalence_witness`).
-/

public section
open Filter MeasureTheory Set
namespace Papers.arxiv_2607_02137

/-! ### 1. Nonnegative Feedback Controls and Constrained Value Functions -/

section NonnegControls

/-- A feedback clock-speed policy is **nonnegative** when `0 ≤ θ t x ψ` for all `(t, x, ψ)`. -/
@[expose] def IsNonnegFeedback {H : Type*} (θ : ℝ → H → ℝ → ℝ) : Prop :=
  ∀ (t : ℝ) (x : H) (ψ : ℝ), 0 ≤ θ t x ψ
lemma isNonnegFeedback_def {H : Type*} (θ : ℝ → H → ℝ → ℝ) :
    IsNonnegFeedback θ = (∀ (t : ℝ) (x : H) (ψ : ℝ), 0 ≤ θ t x ψ) := rfl
@[simp, grind =] lemma isNonnegFeedback_iff {H : Type*} {θ : ℝ → H → ℝ → ℝ} :
    IsNonnegFeedback θ ↔ ∀ (t : ℝ) (x : H) (ψ : ℝ), 0 ≤ θ t x ψ := Iff.rfl

/-- Any continuous clock `ψ` with nonnegative derivative `θ t` on `(s, T)` is monotone on
`[s, T]`. -/
theorem monotoneOn_psi_of_nonneg {s T : ℝ} {ψ θ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Icc s T)) (hderiv : ∀ t ∈ Ioo s T, HasDerivAt ψ (θ t) t)
    (hnonneg : ∀ t ∈ Ioo s T, 0 ≤ θ t) : MonotoneOn ψ (Icc s T) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc s T) hcont ?_ ?_
  · intro t ht; rw [interior_Icc] at ht; exact (hderiv t ht).differentiableAt.differentiableWithinAt
  · intro t ht; rw [interior_Icc] at ht; rw [(hderiv t ht).deriv]; exact hnonneg t ht

/-- Along any ART trajectory driven by a nonnegative feedback policy, the clock `ψ` is monotone
nondecreasing on `[s, T]`. -/
theorem monotoneOn_psi_of_isNonnegFeedback {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {s : ℝ} {θ : ℝ → H → ℝ → ℝ} {x : ℝ → H}
    {ψ : ℝ → ℝ} (hθ : IsNonnegFeedback θ)
    (htraj : IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ) :
    MonotoneOn ψ (Icc s T) := by
  rw [isArtTrajectory_iff] at htraj
  exact monotoneOn_psi_of_nonneg htraj.2.1 (fun t ht ↦ (htraj.2.2.2.2 t ht).2)
    (fun t _ ↦ hθ t (x t) (ψ t))

end NonnegControls

section ValueFunctions
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Unconstrained **feedback ART value function** over feedback controls `θ : ℝ → H → ℝ → ℝ`. -/
@[expose] noncomputable def artFeedbackValueFunction (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (s : ℝ) (y : H) (φ : ℝ) : ℝ := sSup { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H)
  (ψ : ℝ → ℝ), x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧
  IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 -
    γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t))
    x ψ s }
lemma artFeedbackValueFunction_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) :
    artFeedbackValueFunction T f g Shat γ = fun s y φ ↦ sSup { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ)
      (x : ℝ → H) (ψ : ℝ → ℝ), x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t
      (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective T f g Shat γ
      (fun t ↦ θ t (x t) (ψ t)) x ψ s } := rfl
lemma artFeedbackValueFunction_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (s : ℝ) (y : H) (φ : ℝ) : artFeedbackValueFunction T f g Shat γ s y φ = sSup { v : ℝ |
      ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g
      Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g
      Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective
      T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s } := rfl

/-- **Monotone feedback ART value function** over nonnegative feedback controls `θ`. -/
@[expose] noncomputable def monotoneArtValueFunction (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (s : ℝ) (y : H) (φ : ℝ) : ℝ := sSup { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H)
  (ψ : ℝ → ℝ), IsNonnegFeedback θ ∧ x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦
  θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
  θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective T f g Shat γ
  (fun t ↦ θ t (x t) (ψ t)) x ψ s }
lemma monotoneArtValueFunction_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) :
    monotoneArtValueFunction T f g Shat γ = fun s y φ ↦ sSup { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ)
      (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback θ ∧ x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g
      Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g
      Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective
      T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s } := rfl
lemma monotoneArtValueFunction_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (s : ℝ) (y : H) (φ : ℝ) : monotoneArtValueFunction T f g Shat γ s y φ = sSup { v : ℝ |
      ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback θ ∧ x s = y ∧ ψ s = φ ∧
      IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
      -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
      volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s } := rfl

/-- **Monotone open-loop ART value function** over open-loop controls nonnegative on `[s, T]`. -/
@[expose] noncomputable def monotoneArtOpenLoopValueFunction (T : ℝ) (f g : ℝ → ℝ)
    (Shat : ℝ → H → H) (γ : ℝ) (s : ℝ) (y : H) (φ : ℝ) : ℝ := sSup { v : ℝ | ∃ (θ : ℝ → ℝ)
  (x : ℝ → H) (ψ : ℝ → ℝ), (∀ t ∈ Icc s T, 0 ≤ θ t) ∧ x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g
  Shat s θ x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
  θ t ^ 2 - γ * θ t) volume s T ∧ v = artObjective T f g Shat γ θ x ψ s }
lemma monotoneArtOpenLoopValueFunction_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) :
    monotoneArtOpenLoopValueFunction T f g Shat γ = fun s y φ ↦ sSup { v : ℝ | ∃ (θ : ℝ → ℝ)
      (x : ℝ → H) (ψ : ℝ → ℝ), (∀ t ∈ Icc s T, 0 ≤ θ t) ∧ x s = y ∧ ψ s = φ ∧ IsArtTrajectory T
      f g Shat s θ x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      θ t ^ 2 - γ * θ t) volume s T ∧ v = artObjective T f g Shat γ θ x ψ s } := rfl
lemma monotoneArtOpenLoopValueFunction_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (s : ℝ) (y : H) (φ : ℝ) : monotoneArtOpenLoopValueFunction T f g Shat γ s y φ = sSup
      { v : ℝ | ∃ (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), (∀ t ∈ Icc s T, 0 ≤ θ t) ∧ x s = y ∧
      ψ s = φ ∧ IsArtTrajectory T f g Shat s θ x ψ ∧ IntervalIntegrable (fun t ↦
      -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) volume s T ∧ v = artObjective
      T f g Shat γ θ x ψ s } := rfl

/-- **Constrained ART-RL value function** over Gaussian policies with nonnegative means `μ`. -/
@[expose] noncomputable def monotoneArtRlValueFunction (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam : ℝ) (s : ℝ) (y : H) (φ : ℝ) : ℝ := sSup { v : ℝ | ∃ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H)
  (ψ : ℝ → ℝ), IsNonnegFeedback μ ∧ x s = y ∧ ψ s = φ ∧ IsExploratoryTrajectory T f g Shat μ s x
  ψ ∧ IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 -
  γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧ v = artRlObjective T f g
  Shat γ lam μ x ψ s }
lemma monotoneArtRlValueFunction_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ lam : ℝ) :
    monotoneArtRlValueFunction T f g Shat γ lam = fun s y φ ↦ sSup { v : ℝ | ∃ (μ : ℝ → H → ℝ →
      ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback μ ∧ x s = y ∧ ψ s = φ ∧
      IsExploratoryTrajectory T f g Shat μ s x ψ ∧ IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
      (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ) ∂(gaussianPolicy T f g Shat μ
      lam t (x t) (ψ t))) volume s T ∧ v = artRlObjective T f g Shat γ lam μ x ψ s } := rfl
lemma monotoneArtRlValueFunction_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ lam : ℝ)
    (s : ℝ) (y : H) (φ : ℝ) : monotoneArtRlValueFunction T f g Shat γ lam s y φ = sSup
      { v : ℝ | ∃ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback μ ∧ x s = y ∧
      ψ s = φ ∧ IsExploratoryTrajectory T f g Shat μ s x ψ ∧ IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
      (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ) ∂(gaussianPolicy T f g Shat μ
      lam t (x t) (ψ t))) volume s T ∧ v = artRlObjective T f g Shat γ lam μ x ψ s } := rfl

end ValueFunctions

/-! ### 2. Direct Value-Shift and Two-Way Optimality Correspondence -/

section DirectCorrespondence
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- **Direct objective shift identity**: under `0 ≤ λ`, `s ≤ T`, `Q ≠ 0` along `(x, ψ)`, and
integrability of the deterministic running cost, `artRlObjective = artObjective + λ * s`. -/
theorem artRlObjective_eq_artObjective_add_lam_mul (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ)
    {s : ℝ} (hsT : s ≤ T) (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hint : IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t)) volume s T) :
    artRlObjective T f g Shat γ lam μ x ψ s =
      artObjective T f g Shat γ (fun t ↦ μ t (x t) (ψ t)) x ψ s + lam * s := by
  rw [artRlObjective_eq_mean_form T f g Shat γ hlam μ x ψ hsT hQ, intervalIntegral.integral_sub
    hint intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul,
    artObjective_apply]; ring

/-- Interval integrability of the ART-RL expected running cost holds iff the deterministic mean
running cost is interval integrable. -/
lemma intervalIntegrable_artRl_iff_art (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ)
    {s : ℝ} (hsT : s ≤ T) (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0) :
    IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 -
      γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ↔
    IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t)) volume s T := by
  have hcongr : ∀ t ∈ uIoc s T, ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 -
      γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t)) = -‖eulerErrorCoeff T f g Shat
      (x t) (ψ t)‖ * μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t) - lam := fun t ht ↦
    gaussianPolicy_cost_integral T f g Shat γ μ hlam t (x t) (ψ t)
      (hQ t (Ioc_subset_Icc_self (uIoc_of_le hsT ▸ ht)))
  refine ⟨fun h ↦ ?_, fun h ↦ (h.sub (intervalIntegrable_const (c := lam))).congr fun t ht ↦
    (hcongr t ht).symm⟩
  have h1 : IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t) - lam) volume s T := h.congr hcongr
  simpa only [sub_add_cancel] using h1.add (intervalIntegrable_const (c := lam))

private lemma csSup_add_const {S : Set ℝ} (hS_ne : S.Nonempty) (hS_bdd : BddAbove S) (c : ℝ) :
    sSup ((fun v ↦ v + c) '' S) = sSup S + c := by
  obtain ⟨M, hM⟩ := hS_bdd
  have hbdd_img : BddAbove ((fun v ↦ v + c) '' S) :=
    ⟨M + c, by rintro _ ⟨v, hv, rfl⟩; linarith [hM hv]⟩
  refine le_antisymm (csSup_le (hS_ne.image _) ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩; linarith [le_csSup ⟨M, hM⟩ hv]
  · have hle : sSup S ≤ sSup ((fun v ↦ v + c) '' S) - c :=
      csSup_le hS_ne fun v hv ↦ by linarith [le_csSup hbdd_img ⟨v, hv, rfl⟩]
    linarith

private lemma sSup_artRl_shift_eq (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) {s : ℝ} (hsT : s ≤ T) (y : H) (φ : ℝ) (P : (ℝ → H → ℝ → ℝ) → Prop)
    (hQ_all : ∀ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P μ → x s = y → ψ s = φ →
      IsExploratoryTrajectory T f g Shat μ s x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hne : { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧ ψ s = φ ∧
      IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
        -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
        volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }.Nonempty)
    (hbdd : BddAbove { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧
      ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 -
        γ * θ t (x t) (ψ t)) volume s T ∧
      v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }) :
    sSup { v : ℝ | ∃ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P μ ∧ x s = y ∧ ψ s = φ ∧
      IsExploratoryTrajectory T f g Shat μ s x ψ ∧ IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
        (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
          ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
      v = artRlObjective T f g Shat γ lam μ x ψ s } =
    sSup { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧ ψ s = φ ∧
      IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
        -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
        volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s } + lam * s := by
  have himg : { v : ℝ | ∃ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P μ ∧ x s = y ∧ ψ s = φ ∧
      IsExploratoryTrajectory T f g Shat μ s x ψ ∧ IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
        (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
          ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
      v = artRlObjective T f g Shat γ lam μ x ψ s } = (fun v ↦ v + lam * s) ''
      { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧ ψ s = φ ∧
        IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
          -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
          volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s } := by
    ext v; constructor
    · rintro ⟨μ, x, ψ, hP, hx, hψ, htraj, hint_rl, rfl⟩
      have hQ := hQ_all μ x ψ hP hx hψ htraj
      have hint := (intervalIntegrable_artRl_iff_art T f g Shat γ hlam μ x ψ hsT hQ).mp hint_rl
      exact ⟨_, ⟨μ, x, ψ, hP, hx, hψ, isExploratoryTrajectory_iff.mp htraj, hint, rfl⟩,
        (artRlObjective_eq_artObjective_add_lam_mul T f g Shat γ hlam μ x ψ hsT hQ hint).symm⟩
    · rintro ⟨w, ⟨μ, x, ψ, hP, hx, hψ, htraj, hint, rfl⟩, rfl⟩
      have hQ := hQ_all μ x ψ hP hx hψ (isExploratoryTrajectory_iff.mpr htraj)
      exact ⟨μ, x, ψ, hP, hx, hψ, isExploratoryTrajectory_iff.mpr htraj,
        (intervalIntegrable_artRl_iff_art T f g Shat γ hlam μ x ψ hsT hQ).mpr hint,
        (artRlObjective_eq_artObjective_add_lam_mul T f g Shat γ hlam μ x ψ hsT hQ hint).symm⟩
  rw [himg]; exact csSup_add_const hne hbdd (lam * s)

private lemma optimal_iff_artRl_aux (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hsT : s ≤ T) (y : H) (φ : ℝ)
    (P : (ℝ → H → ℝ → ℝ) → Prop) {μ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ}
    (hP : P μ) (hx : x s = y) (hψ : ψ s = φ) (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (hQ_all : ∀ (μ' : ℝ → H → ℝ → ℝ) (x' : ℝ → H) (ψ' : ℝ → ℝ), P μ' → x' s = y → ψ' s = φ →
      IsExploratoryTrajectory T f g Shat μ' s x' ψ' →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x' t) (ψ' t) ≠ 0)
    (hne : { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧ ψ s = φ ∧
      IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
        -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
        volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }.Nonempty)
    (hbdd : BddAbove { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧
      ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 -
        γ * θ t (x t) (ψ t)) volume s T ∧
      v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }) :
    (IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t)) volume s T ∧
      artObjective T f g Shat γ (fun t ↦ μ t (x t) (ψ t)) x ψ s =
        sSup { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P θ ∧ x s = y ∧ ψ s = φ ∧
          IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable
          (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 -
            γ * θ t (x t) (ψ t)) volume s T ∧
          v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }) ↔
    (IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 -
      γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
      artRlObjective T f g Shat γ lam μ x ψ s =
        sSup { v : ℝ | ∃ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), P μ ∧ x s = y ∧ ψ s = φ ∧
          IsExploratoryTrajectory T f g Shat μ s x ψ ∧ IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
            (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
              ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
          v = artRlObjective T f g Shat γ lam μ x ψ s }) := by
  have hQ := hQ_all μ x ψ hP hx hψ htraj
  have hint_iff := intervalIntegrable_artRl_iff_art T f g Shat γ hlam μ x ψ hsT hQ
  have hval := sSup_artRl_shift_eq T f g Shat γ hlam hsT y φ P hQ_all hne hbdd
  refine ⟨fun ⟨hint, heq⟩ ↦ ⟨hint_iff.mpr hint, by
    rw [artRlObjective_eq_artObjective_add_lam_mul T f g Shat γ hlam μ x ψ hsT hQ hint, heq, hval]⟩,
    fun ⟨hint_rl, heq⟩ ↦ ?_⟩
  have hint := hint_iff.mp hint_rl
  have hobj := artRlObjective_eq_artObjective_add_lam_mul T f g Shat γ hlam μ x ψ hsT hQ hint
  exact ⟨hint, by linarith⟩

/-- **Direct constrained value-shift identity**: `V₊^{(λ)}(s, y, φ) = V₊(s, y, φ) + λ * s`. -/
theorem monotoneArtRlValueFunction_eq_add_lam_mul (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hsT : s ≤ T) (y : H) (φ : ℝ)
    (hQ_all : ∀ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback μ → x s = y →
      ψ s = φ → IsExploratoryTrajectory T f g Shat μ s x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hne : { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback θ ∧
      x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧
      IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
        θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧
      v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }.Nonempty)
    (hbdd : BddAbove { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ),
      IsNonnegFeedback θ ∧ x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t)
      (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective T f g Shat γ
      (fun t ↦ θ t (x t) (ψ t)) x ψ s }) :
    monotoneArtRlValueFunction T f g Shat γ lam s y φ =
      monotoneArtValueFunction T f g Shat γ s y φ + lam * s := by
  rw [monotoneArtRlValueFunction_apply, monotoneArtValueFunction_apply]
  exact sSup_artRl_shift_eq T f g Shat γ hlam hsT y φ IsNonnegFeedback hQ_all hne hbdd

/-- **Direct unconstrained feedback value-shift identity**:
`V^{(λ)}(s, y, φ) = V_fb(s, y, φ) + λ * s`. -/
theorem artRlValueFunction_eq_artFeedbackValue_add_lam_mul (T : ℝ) (f g : ℝ → ℝ)
    (Shat : ℝ → H → H) (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hsT : s ≤ T) (y : H) (φ : ℝ)
    (hQ_all : ∀ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), x s = y → ψ s = φ →
      IsExploratoryTrajectory T f g Shat μ s x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hne : { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), x s = y ∧ ψ s = φ ∧
      IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
        -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
        volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }.Nonempty)
    (hbdd : BddAbove { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), x s = y ∧
      ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 -
        γ * θ t (x t) (ψ t)) volume s T ∧
      v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }) :
    artRlValueFunction T f g Shat γ lam s y φ =
      artFeedbackValueFunction T f g Shat γ s y φ + lam * s := by
  rw [artRlValueFunction_apply, artFeedbackValueFunction_apply]
  simpa only [true_and] using sSup_artRl_shift_eq T f g Shat γ hlam hsT y φ (fun _ ↦ True)
    (fun μ x ψ _ hx hψ ht ↦ hQ_all μ x ψ hx hψ ht) (by simpa only [true_and] using hne)
    (by simpa only [true_and] using hbdd)

/-- **Two-way optimality correspondence for monotone ART and ART-RL**: an admissible nonnegative
policy achieves `monotoneArtValueFunction` iff it achieves `monotoneArtRlValueFunction`. -/
theorem monotoneArt_optimal_iff_artRl_optimal (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hsT : s ≤ T) (y : H) (φ : ℝ)
    {μ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} (hμ : IsNonnegFeedback μ) (hx : x s = y)
    (hψ : ψ s = φ) (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (hQ_all : ∀ (μ' : ℝ → H → ℝ → ℝ) (x' : ℝ → H) (ψ' : ℝ → ℝ), IsNonnegFeedback μ' →
      x' s = y → ψ' s = φ → IsExploratoryTrajectory T f g Shat μ' s x' ψ' →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x' t) (ψ' t) ≠ 0)
    (hne : { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback θ ∧
      x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧
      IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
        θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧
      v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }.Nonempty)
    (hbdd : BddAbove { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ),
      IsNonnegFeedback θ ∧ x s = y ∧ ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t)
      (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t)) volume s T ∧ v = artObjective T f g Shat γ
      (fun t ↦ θ t (x t) (ψ t)) x ψ s }) :
    (IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t)) volume s T ∧
      artObjective T f g Shat γ (fun t ↦ μ t (x t) (ψ t)) x ψ s =
        monotoneArtValueFunction T f g Shat γ s y φ) ↔
    (IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 -
      γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
      artRlObjective T f g Shat γ lam μ x ψ s =
        monotoneArtRlValueFunction T f g Shat γ lam s y φ) := by
  rw [monotoneArtValueFunction_apply, monotoneArtRlValueFunction_apply]
  exact optimal_iff_artRl_aux T f g Shat γ hlam hsT y φ IsNonnegFeedback hμ hx hψ htraj hQ_all hne
    hbdd

/-- **Two-way optimality correspondence for unconstrained feedback ART and ART-RL**: an
admissible policy achieves `artFeedbackValueFunction` iff it achieves `artRlValueFunction`. -/
theorem artFeedback_optimal_iff_artRl_optimal (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℝ} (hsT : s ≤ T) (y : H) (φ : ℝ)
    {μ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} (hx : x s = y) (hψ : ψ s = φ)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (hQ_all : ∀ (μ' : ℝ → H → ℝ → ℝ) (x' : ℝ → H) (ψ' : ℝ → ℝ), x' s = y → ψ' s = φ →
      IsExploratoryTrajectory T f g Shat μ' s x' ψ' →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x' t) (ψ' t) ≠ 0)
    (hne : { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), x s = y ∧ ψ s = φ ∧
      IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable (fun t ↦
        -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 - γ * θ t (x t) (ψ t))
        volume s T ∧ v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }.Nonempty)
    (hbdd : BddAbove { v : ℝ | ∃ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), x s = y ∧
      ψ s = φ ∧ IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ ∧ IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t (x t) (ψ t) ^ 2 -
        γ * θ t (x t) (ψ t)) volume s T ∧
      v = artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s }) :
    (IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t)) volume s T ∧
      artObjective T f g Shat γ (fun t ↦ μ t (x t) (ψ t)) x ψ s =
        artFeedbackValueFunction T f g Shat γ s y φ) ↔
    (IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 -
      γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T ∧
      artRlObjective T f g Shat γ lam μ x ψ s =
        artRlValueFunction T f g Shat γ lam s y φ) := by
  rw [artFeedbackValueFunction_apply, artRlValueFunction_apply]
  simpa only [true_and] using optimal_iff_artRl_aux T f g Shat γ hlam hsT y φ (fun _ ↦ True)
    trivial hx hψ htraj (fun μ' x' ψ' _ hx' hψ' ht' ↦ hQ_all μ' x' ψ' hx' hψ' ht')
    (by simpa only [true_and] using hne) (by simpa only [true_and] using hbdd)

end DirectCorrespondence

/-! ### 3. Constrained HJB Equations and Nonnegative Quadratic Maximization -/

section MonotoneHJB
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Constrained HJB optimal policy mean
`max (⟨∇ₓ V, F(x, ψ)⟩ + ∂_ψ V - γ) 0 / (2 ‖Q(x, ψ)‖)`. -/
@[expose] noncomputable def monotoneHjbOptimalMean (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (V : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) : ℝ :=
  max (inner ℝ (gradient (fun y ↦ V t y ψ) x) (probFlowField T f g Shat x ψ) +
    deriv (fun ψ' ↦ V t x ψ') ψ - γ) 0 / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖)
lemma monotoneHjbOptimalMean_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (V : ℝ → H → ℝ → ℝ) : monotoneHjbOptimalMean T f g Shat γ V = fun t x ψ ↦
    max (inner ℝ (gradient (fun y ↦ V t y ψ) x) (probFlowField T f g Shat x ψ) +
      deriv (fun ψ' ↦ V t x ψ') ψ - γ) 0 / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl
lemma monotoneHjbOptimalMean_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (V : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) : monotoneHjbOptimalMean T f g Shat γ V t x ψ =
    max (inner ℝ (gradient (fun y ↦ V t y ψ) x) (probFlowField T f g Shat x ψ) +
      deriv (fun ψ' ↦ V t x ψ') ψ - γ) 0 / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl

/-- `monotoneHjbOptimalMean` is always a nonnegative feedback control. -/
lemma isNonnegFeedback_monotoneHjbOptimalMean (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (V : ℝ → H → ℝ → ℝ) :
    IsNonnegFeedback (monotoneHjbOptimalMean T f g Shat γ V) := fun t x ψ ↦ by
  rw [monotoneHjbOptimalMean_apply]
  exact div_nonneg (le_max_right _ 0) (mul_nonneg zero_le_two (norm_nonneg _))

/-- Classical `C¹` solution to the constrained nonnegative ART HJB equation on `[s₀, T] × H × ℝ`
with terminal condition `V(T, x, ψ) = γ * T`. -/
@[expose] def IsMonotoneOriginalHJBSolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ s₀ : ℝ) (V : ℝ → H → ℝ → ℝ) : Prop :=
  IsHJBStateTimeC1 s₀ T V ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ V τ x ψ) t +
    sSup ((originalHamiltonian T f g Shat γ x ψ (gradient (fun y ↦ V t y ψ) x)
      (deriv (fun ψ' ↦ V t x ψ') ψ)) '' Set.Ici (0 : ℝ)) = 0) ∧ (∀ x ψ, V T x ψ = γ * T)
@[simp, grind =] lemma isMonotoneOriginalHJBSolution_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ s₀ : ℝ} {V : ℝ → H → ℝ → ℝ} : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V ↔
    IsHJBStateTimeC1 s₀ T V ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ V τ x ψ) t +
      sSup ((originalHamiltonian T f g Shat γ x ψ (gradient (fun y ↦ V t y ψ) x)
        (deriv (fun ψ' ↦ V t x ψ') ψ)) '' Set.Ici (0 : ℝ)) = 0) ∧ (∀ x ψ, V T x ψ = γ * T) :=
  Iff.rfl

/-- Classical `C¹` solution to the constrained nonnegative ART-RL HJB equation on
`[s₀, T] × H × ℝ` with terminal condition `Vlam(T, x, ψ) = (γ + lam) * T`. -/
@[expose] def IsMonotoneAuxiliaryHJBSolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam s₀ : ℝ) (Vlam : ℝ → H → ℝ → ℝ) : Prop :=
  IsHJBStateTimeC1 s₀ T Vlam ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ Vlam τ x ψ) t +
    sSup ((auxiliaryHamiltonian T f g Shat γ lam x ψ (gradient (fun y ↦ Vlam t y ψ) x)
      (deriv (fun ψ' ↦ Vlam t x ψ') ψ)) '' Set.Ici (0 : ℝ)) = 0) ∧
    (∀ x ψ, Vlam T x ψ = (γ + lam) * T)
@[simp, grind =] lemma isMonotoneAuxiliaryHJBSolution_iff {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {γ lam s₀ : ℝ} {Vlam : ℝ → H → ℝ → ℝ} :
    IsMonotoneAuxiliaryHJBSolution T f g Shat γ lam s₀ Vlam ↔ IsHJBStateTimeC1 s₀ T Vlam ∧
      (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ Vlam τ x ψ) t + sSup ((auxiliaryHamiltonian T f g Shat
        γ lam x ψ (gradient (fun y ↦ Vlam t y ψ) x) (deriv (fun ψ' ↦ Vlam t x ψ') ψ)) ''
        Set.Ici (0 : ℝ)) = 0) ∧ (∀ x ψ, Vlam T x ψ = (γ + lam) * T) := Iff.rfl

end MonotoneHJB

section ConstrainedSupremum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)

/-- **Constrained quadratic optimality** on `[0, ∞)` when `Q(x, ψ) ≠ 0`. -/
theorem originalHamiltonian_le_monotoneOptimal (x : H) (ψ : ℝ) (px : H) (pψ u : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) (hu : 0 ≤ u) :
    let μPlus := max (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) 0 /
      (2 * ‖eulerErrorCoeff T f g Shat x ψ‖)
    ‖eulerErrorCoeff T f g Shat x ψ‖ * (u - μPlus) ^ 2 ≤
        originalHamiltonian T f g Shat γ x ψ px pψ μPlus -
          originalHamiltonian T f g Shat γ x ψ px pψ u ∧
      originalHamiltonian T f g Shat γ x ψ px pψ u ≤
        originalHamiltonian T f g Shat γ x ψ px pψ μPlus ∧
      (originalHamiltonian T f g Shat γ x ψ px pψ u =
        originalHamiltonian T f g Shat γ x ψ px pψ μPlus ↔ u = μPlus) := by
  intro μPlus; have hQp := norm_pos_iff.mpr hQ
  have hgap : ‖eulerErrorCoeff T f g Shat x ψ‖ * (u - μPlus) ^ 2 ≤
      originalHamiltonian T f g Shat γ x ψ px pψ μPlus -
        originalHamiltonian T f g Shat γ x ψ px pψ u := by
    dsimp only [μPlus]; rw [originalHamiltonian_apply, originalHamiltonian_apply]
    rcases le_total (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) 0 with hA | hA
    · rw [max_eq_right hA]; simp only [zero_div, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sub_self]
      linarith [mul_nonneg (neg_nonneg.mpr hA) hu]
    · rw [max_eq_left hA]; refine le_of_eq ?_; field_simp [hQp.ne']; ring
  refine ⟨hgap, by linarith [mul_nonneg hQp.le (sq_nonneg (u - μPlus))], ⟨fun heq ↦
    sub_eq_zero.mp <| sq_eq_zero_iff.mp <| (mul_eq_zero.mp (le_antisymm (by linarith)
      (mul_nonneg hQp.le (sq_nonneg (u - μPlus))))).resolve_left hQp.ne', fun heq ↦ heq ▸ rfl⟩⟩

private lemma originalHamiltonian_monotoneIsGreatest (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    IsGreatest ((originalHamiltonian T f g Shat γ x ψ px pψ) '' Set.Ici (0 : ℝ))
      (originalHamiltonian T f g Shat γ x ψ px pψ (max (inner ℝ px (probFlowField T f g Shat x ψ)
        + pψ - γ) 0 / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖))) :=
  ⟨⟨_, div_nonneg (le_max_right _ 0) (mul_nonneg zero_le_two (norm_nonneg _)), rfl⟩,
    fun _ ⟨u, hu,
      h⟩ ↦ h ▸ (originalHamiltonian_le_monotoneOptimal T f g Shat γ x ψ px pψ u hQ hu).2.1⟩

private lemma originalHamiltonian_monotoneBddAbove (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    BddAbove ((originalHamiltonian T f g Shat γ x ψ px pψ) '' Set.Ici (0 : ℝ)) :=
  (originalHamiltonian_monotoneIsGreatest T f g Shat γ x ψ px pψ hQ).bddAbove

private lemma originalHamiltonian_monotoneSup_nonneg (x : H) (ψ : ℝ) (px : H) (pψ : ℝ) :
    0 ≤ sSup ((originalHamiltonian T f g Shat γ x ψ px pψ) '' Set.Ici (0 : ℝ)) := by
  by_cases hbdd : BddAbove ((originalHamiltonian T f g Shat γ x ψ px pψ) '' Set.Ici (0 : ℝ))
  · exact le_trans (by simp [originalHamiltonian_apply]) (le_csSup hbdd ⟨0, mem_Ici.mpr le_rfl,
    rfl⟩)
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- **Explicit positive-part supremum** of `originalHamiltonian` over `u ∈ [0, ∞)` when
`Q(x, ψ) ≠ 0`. -/
theorem originalHamiltonian_monotoneSup_eq (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    sSup ((originalHamiltonian T f g Shat γ x ψ px pψ) '' Set.Ici (0 : ℝ)) =
      (max (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) 0) ^ 2 /
        (4 * ‖eulerErrorCoeff T f g Shat x ψ‖) := by
  rw [(originalHamiltonian_monotoneIsGreatest T f g Shat γ x ψ px pψ hQ).csSup_eq,
    originalHamiltonian_apply]
  rcases le_total (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) 0 with hA | hA
  · rw [max_eq_right hA]; simp
  · rw [max_eq_left hA]; field_simp [norm_ne_zero_iff.mpr hQ]; ring

/-- **Constrained auxiliary Hamiltonian supremum**: `sSup (aux '' [0, ∞)) = sSup (orig '' [0, ∞))
- lam` when `Q(x, ψ) ≠ 0`. -/
theorem auxiliaryHamiltonian_monotoneSup_eq (lam : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    sSup ((auxiliaryHamiltonian T f g Shat γ lam x ψ px pψ) '' Set.Ici (0 : ℝ)) =
      sSup ((originalHamiltonian T f g Shat γ x ψ px pψ) '' Set.Ici (0 : ℝ)) - lam := by
  have hgr_o := originalHamiltonian_monotoneIsGreatest T f g Shat γ x ψ px pψ hQ
  have heq := auxiliaryHamiltonian_eq_original_sub_lam T f g Shat γ lam x ψ px pψ
  refine IsGreatest.csSup_eq ⟨⟨_, div_nonneg (le_max_right _ 0)
    (mul_nonneg zero_le_two (norm_nonneg _)),
    (heq _ hQ).trans (congrArg (· - lam) hgr_o.csSup_eq.symm)⟩, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (heq μ hQ).symm ▸ sub_le_sub_right (le_csSup hgr_o.bddAbove ⟨μ, hμ, rfl⟩) lam

end ConstrainedSupremum

/-! ### 4. Constrained HJB Verification Bridge and Equivalence Theorem -/

section Lp2Helpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def toLp2L : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ) :=
  ⟨⟨⟨WithLp.toLp 2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WithLp.prod_continuous_toLp 2 H ℝ⟩
private noncomputable def ofLp2L : WithLp 2 (H × ℝ) →L[ℝ] H × ℝ :=
  ⟨⟨⟨fun p ↦ (p.fst, p.snd), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WithLp.prod_continuous_ofLp 2 H ℝ⟩

private lemma hasDerivAt_toLp2 {x : ℝ → H} {ψ : ℝ → ℝ} {vx : H} {vψ t : ℝ}
    (hx : HasDerivAt x vx t) (hψ : HasDerivAt ψ vψ t) :
    HasDerivAt (fun τ ↦ WithLp.toLp 2 (x τ, ψ τ)) (WithLp.toLp 2 (vx, vψ)) t := by
  have h := (toLp2L (H := H)).hasFDerivAt.comp_hasDerivAt t (hx.prodMk hψ)
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢; exact h

private lemma stateTime_differentiableAt_fst {V : ℝ → H → ℝ → ℝ} {t : ℝ} {x : H} {ψ : ℝ}
    (h : DifferentiableAt ℝ (fun q : ℝ × H × ℝ ↦ V q.1 q.2.1 q.2.2) (t, x, ψ)) :
    DifferentiableAt ℝ (fun τ ↦ V τ x ψ) t := by
  simpa only [Function.comp_def, id_eq] using (h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t
    ).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t ψ)))).differentiableAt

private lemma artRunningCost_toLp2 {T γ : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} (x : ℝ → H)
    (ψ θ : ℝ → ℝ) : (fun t ↦ artRunningCost T f g Shat γ t (WithLp.toLp 2 (x t, ψ t)) (θ t)) =
    fun t ↦ -(-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) := by
  funext t; simp only [artRunningCost_apply, WithLp.toLp_fst, WithLp.toLp_snd]; ring

private lemma isArtTrajectory_nonneg_piecewise {T s : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {θ : ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ} {L : ℝ → WithLp 2 (H × ℝ) → ℝ → ℝ}
    (hθ : ∀ t ∈ Icc s T, 0 ≤ θ t) (htraj : IsArtTrajectory T f g Shat s θ x ψ)
    (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hL_int : IntervalIntegrable (fun t ↦ L t (WithLp.toLp 2 (x t, ψ t)) (θ t)) volume s T) :
    Dynamics.IsPiecewiseAdmissibleProcess (artAugmentedField T f g Shat) L (Set.Ici 0) s T
      (WithLp.toLp 2 (y, φ)) (fun t ↦ WithLp.toLp 2 (x t, ψ t)) θ := by
  rw [isArtTrajectory_iff] at htraj
  have hF_int : IntervalIntegrable
      (fun t ↦ artAugmentedField T f g Shat t (WithLp.toLp 2 (x t, ψ t)) (θ t)) volume s T := by
    convert (intervalIntegrable_iff.2 (((toLp2L (H := H)).comp
      (ContinuousLinearMap.inl ℝ H ℝ)).integrable_comp htraj.2.2.1.def')).add
      (intervalIntegrable_iff.2 (((toLp2L (H := H)).comp
      (ContinuousLinearMap.inr ℝ H ℝ)).integrable_comp htraj.2.2.2.1.def')) using 1
    funext t; simp only [artAugmentedField_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, WithLp.toLp_fst,
      WithLp.toLp_snd]; rw [← map_add]; simp [toLp2L]; rfl
  exact ⟨by dsimp only; rw [hx0, hψ0], (toLp2L (H := H)).continuous.comp_continuousOn
    (htraj.1.prodMk htraj.2.1), fun t ht ↦ mem_Ici.mpr (hθ t ht), hF_int, hL_int, ∅, fun t ht ↦ by
    simpa only [artAugmentedField_apply, WithLp.toLp_fst, WithLp.toLp_snd] using
      hasDerivAt_toLp2 (htraj.2.2.2.2 t ht.1).1 (htraj.2.2.2.2 t ht.1).2⟩

end Lp2Helpers

section MonotoneVerification
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma neg_stateTime_hasGradientAt {V : ℝ → H → ℝ → ℝ} {s₀ T t : ℝ} (ht : t ∈ Icc s₀ T)
    (hdiff : ∀ τ ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ),
      DifferentiableAt ℝ (fun q : ℝ × H × ℝ ↦ V q.1 q.2.1 q.2.2) (τ, x, ψ))
    (p : WithLp 2 (H × ℝ)) : HasGradientAt (fun q : WithLp 2 (H × ℝ) ↦ -V t q.fst q.snd)
    (WithLp.toLp 2 (-gradient (fun y ↦ V t y p.snd) p.fst,
      -deriv (fun ψ' ↦ V t p.fst ψ') p.snd)) p := by
  let M := fderiv ℝ (fun q : ℝ × H × ℝ ↦ V q.1 q.2.1 q.2.2) (t, p.fst, p.snd)
  have hM := (hdiff t ht p.fst p.snd).hasFDerivAt
  have hx : fderiv ℝ (fun y ↦ V t y p.snd) p.fst = M.comp ((0 : H →L[ℝ] ℝ).prod
      ((ContinuousLinearMap.id ℝ H).prod (0 : H →L[ℝ] ℝ))) := by simpa only [Function.comp_def,
    id_eq] using (hM.comp p.fst ((hasFDerivAt_const t p.fst).prodMk ((hasFDerivAt_id (𝕜 := ℝ)
    p.fst).prodMk (hasFDerivAt_const p.snd p.fst)))).fderiv
  have hψ : deriv (fun ψ' ↦ V t p.fst ψ') p.snd = M (0, 0, 1) := by simpa only [Function.comp_def,
    id_eq] using (hM.comp_hasDerivAt p.snd ((hasDerivAt_const p.snd t).prodMk
    ((hasDerivAt_const p.snd p.fst).prodMk (hasDerivAt_id p.snd)))).deriv
  have hdual : -(M.comp ((0 : WithLp 2 (H × ℝ) →L[ℝ] ℝ).prod ofLp2L)) =
      InnerProductSpace.toDual ℝ (WithLp 2 (H × ℝ)) (WithLp.toLp 2 (-gradient (fun y ↦ V t y
        p.snd) p.fst, -deriv (fun ψ' ↦ V t p.fst ψ') p.snd)) := by
    ext v
    have hsp : ((0 : ℝ), v.fst, v.snd) = (0, v.fst, 0) + v.snd • (0, (0 : H), (1 : ℝ)) := by
      ext <;> simp
    have hfx : M (0, v.fst, 0) = inner ℝ (gradient (fun y ↦ V t y p.snd) p.fst) v.fst := by
      rw [inner_gradient_left, hx]; rfl
    change -(M (0, v.fst, v.snd)) = _
    rw [hsp, M.map_add, M.map_smul, smul_eq_mul, mul_comm, ← hψ, hfx,
      InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, inner_neg_left, Real.inner_apply]; ring
  rw [hasGradientAt_iff_hasFDerivAt, ← hdual]
  exact (hM.comp p ((hasFDerivAt_const t p).prodMk (ofLp2L (H := H)).hasFDerivAt)).neg

private lemma neg_inner_artAugmented_sub_artRunningCost {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ s₀ t : ℝ} {V : ℝ → H → ℝ → ℝ} (ht : t ∈ Icc s₀ T)
    (hdiff : ∀ τ ∈ Icc s₀ T, ∀ x ψ,
      DifferentiableAt ℝ (fun q : ℝ × H × ℝ ↦ V q.1 q.2.1 q.2.2) (τ, x, ψ)) (x : H) (ψ v : ℝ) :
    -inner ℝ (gradient (fun q : WithLp 2 (H × ℝ) ↦ -V t q.fst q.snd) (WithLp.toLp 2 (x, ψ)))
        (artAugmentedField T f g Shat t (WithLp.toLp 2 (x, ψ)) v) -
      artRunningCost T f g Shat γ t (WithLp.toLp 2 (x, ψ)) v = originalHamiltonian T f g Shat γ
        x ψ (gradient (fun z ↦ V t z ψ) x) (deriv (fun φ' ↦ V t x φ') ψ) v := by
  rw [(neg_stateTime_hasGradientAt ht hdiff (WithLp.toLp 2 (x, ψ))).gradient,
    artAugmentedField_apply, artRunningCost_apply, originalHamiltonian_apply,
    WithLp.prod_inner_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_neg_left, inner_smul_right, Real.inner_apply]
  ring

/-- **Shifted constrained HJB solution**: if `V` solves the constrained ART HJB equation and
`Q ≠ 0` everywhere, then `V(t, x, ψ) + lam * t` solves the constrained ART-RL HJB equation. -/
theorem monotoneArtRlValue_isMonotoneAuxiliaryHJBSolution {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {γ lam s₀ : ℝ} {V : ℝ → H → ℝ → ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V)
    (hQ : ∀ (x : H) (ψ : ℝ), eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    IsMonotoneAuxiliaryHJBSolution T f g Shat γ lam s₀ (fun t x ψ ↦ V t x ψ + lam * t) := by
  have hdt_eq : ∀ t ∈ Icc s₀ T, ∀ (x : H) (ψ : ℝ), deriv (fun τ ↦ V τ x ψ + lam * τ) t =
      deriv (fun τ ↦ V τ x ψ) t + lam := fun t ht x ψ ↦ ((stateTime_differentiableAt_fst
    (hV.1.2.2.2.2 t ht x ψ)).hasDerivAt.add (by simpa using (hasDerivAt_id t).const_mul lam)).deriv
  refine ⟨⟨hV.1.1.add (continuousOn_const.mul continuousOn_fst), (hV.1.2.1.add
    continuousOn_const).congr fun p hp ↦ hdt_eq p.1 hp.1 p.2.1 p.2.2, hV.1.2.2.1.congr fun p _ ↦ by
    simp only [gradient, fderiv_add_const], hV.1.2.2.2.1.congr fun p _ ↦ by
    simp only [deriv_add_const], fun t ht x ψ ↦ (hV.1.2.2.2.2 t ht x ψ).add
    (differentiableAt_fst.const_mul lam)⟩, fun t ht x ψ ↦ ?_,
    fun x ψ ↦ by dsimp only; rw [hV.2.2 x ψ]; ring⟩
  rw [hdt_eq t (Ioo_subset_Icc_self ht) x ψ, show gradient (fun y ↦ V t y ψ + lam * t) x =
    gradient (fun y ↦ V t y ψ) x by simp only [gradient, fderiv_add_const], deriv_add_const,
    auxiliaryHamiltonian_monotoneSup_eq T f g Shat γ lam x ψ _ _ (hQ x ψ)]
  linarith [hV.2.1 t ht x ψ]

/-- **Bridge to `HJBVerification`**: `-V` solves `Dynamics.IsClassicalHJBSolution` with control
constraint set `Set.Ici (0 : ℝ)`. -/
theorem IsMonotoneOriginalHJBSolution.to_isClassicalHJBSolution {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {γ s₀ : ℝ} {V : ℝ → H → ℝ → ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) :
    Dynamics.IsClassicalHJBSolution (Dynamics.hjbHamiltonian (artAugmentedField T f g Shat)
      (artRunningCost T f g Shat γ) (Set.Ici (0 : ℝ))) (fun _ ↦ -(γ * T)) s₀ T
      (fun t p ↦ -V t p.fst p.snd) := by
  let m3 : ℝ × WithLp 2 (H × ℝ) → ℝ × H × ℝ := fun q ↦ (q.1, q.2.fst, q.2.snd)
  have hm3 : ContinuousOn m3 (Icc s₀ T ×ˢ univ) :=
    (continuous_fst.prodMk ((ofLp2L (H := H)).continuous.comp continuous_snd)).continuousOn
  have hm3s : MapsTo m3 (Icc s₀ T ×ˢ univ) (Icc s₀ T ×ˢ univ ×ˢ univ) := fun _ hq ↦ ⟨hq.1, ⟨⟩, ⟨⟩⟩
  have hg_eq : ∀ q ∈ Icc s₀ T ×ˢ (univ : Set (WithLp 2 (H × ℝ))), gradient (fun p : WithLp 2
      (H × ℝ) ↦ -V q.1 p.fst p.snd) q.2 = WithLp.toLp 2 (-gradient (fun y ↦ V q.1 y q.2.snd)
      q.2.fst, -deriv (fun ψ' ↦ V q.1 q.2.fst ψ') q.2.snd) :=
    fun q hq ↦ (neg_stateTime_hasGradientAt hq.1 hV.1.2.2.2.2 q.2).gradient
  refine ⟨(hV.1.1.comp hm3 hm3s).neg, ((hV.1.2.1.comp hm3 hm3s).neg).congr (fun _ _ ↦ deriv.neg),
    ((toLp2L (H := H)).continuous.comp_continuousOn ((hV.1.2.2.1.comp hm3 hm3s).neg.prodMk
      (hV.1.2.2.2.1.comp hm3 hm3s).neg)).congr hg_eq, fun t ht p ↦ ((hV.1.2.2.2.2 t
    (Ioo_subset_Icc_self ht) p.fst p.snd).comp (t, p) (differentiableAt_fst.prodMk ((ofLp2L
      (H := H)).hasFDerivAt.differentiableAt.comp (t, p) differentiableAt_snd))).neg,
    fun t ht p ↦ ?_, fun p ↦ by dsimp only; rw [hV.2.2]⟩
  rw [Dynamics.hjbResidual_apply, Dynamics.hjbHamiltonian_apply,
    show deriv (fun τ ↦ -V τ p.fst p.snd) t = -deriv (fun τ ↦ V τ p.fst p.snd) t from deriv.neg,
    neg_neg, hg_eq (t, p) ⟨Ioo_subset_Icc_self ht, ⟨⟩⟩]
  have hham : (fun u ↦ -inner ℝ (WithLp.toLp 2 (-gradient (fun y ↦ V t y p.snd) p.fst,
      -deriv (fun ψ' ↦ V t p.fst ψ') p.snd)) (artAugmentedField T f g Shat t p u) -
      artRunningCost T f g Shat γ t p u) =
      originalHamiltonian T f g Shat γ p.fst p.snd (gradient (fun y ↦ V t y p.snd) p.fst)
        (deriv (fun ψ' ↦ V t p.fst ψ') p.snd) := by
    funext θ; rw [artAugmentedField_apply, artRunningCost_apply, originalHamiltonian_apply,
      WithLp.prod_inner_apply]; simp only [inner_neg_left, inner_smul_right, Real.inner_apply]; ring
  rw [hham]; exact hV.2.1 t ht p.fst p.snd

variable {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}

/-- **Constrained deterministic HJB verification upper bound** for nonnegative open-loop
controls. -/
theorem artObjective_le_of_isMonotoneOriginalHJBSolution {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {θ : ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hs : s ∈ Icc s₀ T)
    (hθ : ∀ t ∈ Icc s T, 0 ≤ θ t) (htraj : IsArtTrajectory T f g Shat s θ x ψ)
    (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0) :
    artObjective T f g Shat γ θ x ψ s ≤ V s y φ := by
  by_cases hint : IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) volume s T
  · have hle := Dynamics.hjb_verification_le_bolzaCost hs.2
      (hV.to_isClassicalHJBSolution.mono_left hs.1)
      (isArtTrajectory_nonneg_piecewise hθ htraj hx0 hψ0 (artRunningCost_toLp2 x ψ θ ▸ hint.neg))
      fun t ht ↦ by
        simp_rw [neg_inner_artAugmented_sub_artRunningCost
          (Icc_subset_Icc_left hs.1 (Ioo_subset_Icc_self ht)) hV.1.2.2.2.2 (x t) (ψ t)]
        exact originalHamiltonian_monotoneBddAbove T f g Shat γ (x t) (ψ t) _ _
          (hQ t (Ioo_subset_Icc_self ht))
    rw [bolzaCost_artAugmented_eq_neg_artObjective] at hle
    simpa only [WithLp.toLp_fst, WithLp.toLp_snd, neg_le_neg_iff] using hle
  · rw [artObjective_apply, intervalIntegral.integral_undef hint, zero_add]
    have hm : MapsTo (fun t ↦ (t, y, φ)) (Icc s T) (Icc s₀ T ×ˢ univ ×ˢ univ) :=
      fun _ ht ↦ ⟨Icc_subset_Icc_left hs.1 ht, ⟨⟩, ⟨⟩⟩
    have hdt_i := (hV.1.2.1.comp (continuousOn_id.prodMk continuousOn_const)
      hm).intervalIntegrable_of_Icc (μ := volume) hs.2
    dsimp only [Function.comp_def, id_eq] at hdt_i
    have hnp := intervalIntegral.integral_mono_on_of_le_Ioo hs.2 hdt_i
      (intervalIntegrable_const (c := (0 : ℝ))) fun t ht ↦ by
        linarith [hV.2.1 t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩ y φ,
          originalHamiltonian_monotoneSup_nonneg T f g Shat γ y φ
            (gradient (fun z ↦ V t z φ) y) (deriv (fun φ' ↦ V t y φ') φ)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      (hV.1.1.comp (continuousOn_id.prodMk continuousOn_const) hm) (fun t ht ↦
        (stateTime_differentiableAt_fst (hV.1.2.2.2.2 t (Icc_subset_Icc_left hs.1
          (Ioo_subset_Icc_self ht)) y φ)).hasDerivAt) hdt_i
    dsimp only [Function.comp_def, id_eq] at hftc
    rw [intervalIntegral.integral_zero, hftc, hV.2.2] at hnp; linarith

/-- **Constrained ART-RL HJB verification upper bound** from `IsMonotoneOriginalHJBSolution`. -/
theorem artRlObjective_le_of_isMonotoneOriginalHJBSolution {γ lam s₀ s : ℝ}
    {V : ℝ → H → ℝ → ℝ} {μ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (hμ : IsNonnegFeedback μ) (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ)
    (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hint : IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      θ ^ 2 - γ * θ) ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T) :
    artRlObjective T f g Shat γ lam μ x ψ s ≤ V s y φ + lam * s := by
  have hm := (intervalIntegrable_artRl_iff_art T f g Shat γ hlam μ x ψ hs.2 hQ).mp hint
  rw [artRlObjective_eq_artObjective_add_lam_mul T f g Shat γ hlam μ x ψ hs.2 hQ hm]
  linarith [artObjective_le_of_isMonotoneOriginalHJBSolution hV hs
    (fun t _ ↦ hμ t (x t) (ψ t)) (isExploratoryTrajectory_iff.mp htraj) hx0 hψ0 hQ]

/-- Automatic interval integrability of the running cost along an optimal monotone path. -/
theorem intervalIntegrable_monotoneArtCost_optimal {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat
      (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
        monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t) ^ 2 -
      γ * monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) volume s T := by
  let μStar := monotoneHjbOptimalMean T f g Shat γ V
  rw [isExploratoryTrajectory_iff, isArtTrajectory_iff] at htraj
  have hp : ContinuousOn (fun t ↦ (t, xStar t, ψStar t)) (Icc s T) :=
    continuousOn_id.prodMk (htraj.1.prodMk htraj.2.1)
  have hm : MapsTo (fun t ↦ (t, xStar t, ψStar t)) (Icc s T) (Icc s₀ T ×ˢ univ ×ˢ univ) :=
    fun t ht ↦ ⟨Icc_subset_Icc_left hs.1 ht, ⟨⟩, ⟨⟩⟩
  have h2 := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn hs.2
    (x := fun _ ↦ (0 : H)) (p := fun t ↦ gradient (fun y ↦ V t y (ψStar t)) (xStar t))
    (v := fun t ↦ μStar t (xStar t) (ψStar t) • probFlowField T f g Shat (xStar t) (ψStar t))
    (w := fun _ ↦ (0 : H)) continuousOn_const (hV.1.2.2.1.comp hp hm) htraj.2.2.1
    intervalIntegrable_const
  refine ((((hV.1.2.1.comp hp hm).intervalIntegrable_of_Icc (μ := volume) hs.2).add
    (by simpa only [inner_zero_right, add_zero] using h2)).add (htraj.2.2.2.1.continuousOn_mul
      ((uIcc_of_le hs.2).symm ▸ hV.1.2.2.2.1.comp hp hm))).neg.congr_ae ?_
  have hnotT : ∀ᵐ t ∂volume, t ≠ T := by
    rw [ae_iff]; simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton T
  rw [uIoc_of_le hs.2]; refine (ae_restrict_iff' measurableSet_Ioc).mpr ?_
  filter_upwards [hnotT] with t htT ht_Ioc
  have hQt := hQ t ⟨ht_Ioc.1.le, ht_Ioc.2⟩
  have hpe := hV.2.1 t ⟨lt_of_le_of_lt hs.1 ht_Ioc.1, ht_Ioc.2.lt_of_ne htT⟩ (xStar t) (ψStar t)
  rw [originalHamiltonian_monotoneSup_eq _ _ _ _ _ _ _ _ _ hQt] at hpe
  dsimp only [μStar, Function.comp_def, id_eq]
  rw [Pi.neg_apply, inner_smul_right, eq_neg_of_add_eq_zero_left hpe, monotoneHjbOptimalMean_apply]
  rcases le_total (inner ℝ (gradient (fun y ↦ V t y (ψStar t)) (xStar t))
      (probFlowField T f g Shat (xStar t) (ψStar t)) +
      deriv (fun ψ' ↦ V t (xStar t) ψ') (ψStar t) - γ) 0 with hA | hA
  · rw [max_eq_right hA]; simp
  · rw [max_eq_left hA]; field_simp [norm_ne_zero_iff.mpr hQt]; ring

/-- Automatic interval integrability of the ART-RL expected running cost along an optimal monotone
trajectory. -/
theorem intervalIntegrable_monotoneArtRlCost_optimal {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat
      (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
      θ ^ 2 - γ * θ) ∂(gaussianPolicy T f g Shat (monotoneHjbOptimalMean T f g Shat γ V) lam t
        (xStar t) (ψStar t))) volume s T :=
  (intervalIntegrable_artRl_iff_art T f g Shat γ hlam _ xStar ψStar hs.2 hQ).mpr
    (intervalIntegrable_monotoneArtCost_optimal hV hs htraj hQ)

/-- **Exact value attainment for constrained deterministic ART** at `monotoneHjbOptimalMean`. -/
theorem artObjective_eq_monotoneOptimal {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ} {xStar : ℝ → H}
    {ψStar : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat
      (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    artObjective T f g Shat γ (fun t ↦ monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t))
        xStar ψStar s = V s y φ := by
  have hadm := isArtTrajectory_nonneg_piecewise (L := artRunningCost T f g Shat γ)
    (fun t _ ↦ isNonnegFeedback_monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t))
    (isExploratoryTrajectory_iff.mp htraj) hx0 hψ0
    (artRunningCost_toLp2 xStar ψStar _ ▸
      (intervalIntegrable_monotoneArtCost_optimal hV hs htraj hQ).neg)
  have heq := Dynamics.hjb_verification_eq_bolzaCost hs.2
    (hV.to_isClassicalHJBSolution.mono_left hs.1) hadm (F_m := ∅) fun t ht ↦ by
      refine ⟨mem_Ici.mpr (isNonnegFeedback_monotoneHjbOptimalMean
        T f g Shat γ V t (xStar t) (ψStar t)), fun θ hθ ↦ ?_⟩
      change -inner ℝ _ _ - _ ≤ -inner ℝ _ _ - _
      simp_rw [neg_inner_artAugmented_sub_artRunningCost
        (Icc_subset_Icc_left hs.1 (Ioo_subset_Icc_self ht.1)) hV.1.2.2.2.2 (xStar t) (ψStar t)]
      rw [monotoneHjbOptimalMean_apply]
      exact (originalHamiltonian_le_monotoneOptimal T f g Shat γ (xStar t) (ψStar t) _ _ θ
        (hQ t (Ioo_subset_Icc_self ht.1)) (mem_Ici.mp hθ)).2.1
  rw [bolzaCost_artAugmented_eq_neg_artObjective] at heq
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd, neg_inj] using heq

/-- **Exact value attainment for constrained ART-RL** at `monotoneHjbOptimalMean`. -/
theorem hjb_verification_monotoneArtRl_eq_optimal {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat
      (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    artRlObjective T f g Shat γ lam (monotoneHjbOptimalMean T f g Shat γ V) xStar ψStar s =
      V s y φ + lam * s := by
  rw [artRlObjective_eq_artObjective_add_lam_mul T f g Shat γ hlam _ xStar ψStar hs.2 hQ
      (intervalIntegrable_monotoneArtCost_optimal hV hs htraj hQ),
    artObjective_eq_monotoneOptimal hV hs htraj hx0 hψ0 hQ]

/-- **Constrained ART-RL value equivalence and policy attainment**: `V(s, y, φ) + λ * s` equals
`monotoneArtRlValueFunction`, and `monotoneHjbOptimalMean` (with `IsNonnegFeedback`) attains it. -/
theorem thm_monotone_equivalence_artRl_optimal {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {y : H} {φ : ℝ} (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam)
    (hs : s ∈ Icc s₀ T)
    (hQ_all : ∀ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ),
      IsNonnegFeedback μ → x s = y → ψ s = φ → IsExploratoryTrajectory T f g Shat μ s x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hex : ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
      IsExploratoryTrajectory T f g Shat (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar) :
    V s y φ + lam * s = monotoneArtRlValueFunction T f g Shat γ lam s y φ ∧
      IsNonnegFeedback (monotoneHjbOptimalMean T f g Shat γ V) ∧
      ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
        IsExploratoryTrajectory T f g Shat (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar ∧
        IntervalIntegrable (fun t ↦ ∫ θ : ℝ, (-‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
          θ ^ 2 - γ * θ) ∂(gaussianPolicy T f g Shat (monotoneHjbOptimalMean T f g Shat γ V) lam
            t (xStar t) (ψStar t))) volume s T ∧
        artRlObjective T f g Shat γ lam (monotoneHjbOptimalMean T f g Shat γ V) xStar ψStar s =
          monotoneArtRlValueFunction T f g Shat γ lam s y φ := by
  obtain ⟨xStar, ψStar, hx0, hψ0, htraj⟩ := hex
  have hnn := isNonnegFeedback_monotoneHjbOptimalMean T f g Shat γ V
  have hQ_s := hQ_all _ xStar ψStar hnn hx0 hψ0 htraj
  have hi := intervalIntegrable_monotoneArtRlCost_optimal hV hlam hs htraj hQ_s
  have he := hjb_verification_monotoneArtRl_eq_optimal hV hlam hs htraj hx0 hψ0 hQ_s
  have hv : monotoneArtRlValueFunction T f g Shat γ lam s y φ = V s y φ + lam * s := by
    rw [monotoneArtRlValueFunction_apply]
    exact IsGreatest.csSup_eq ⟨⟨_, xStar, ψStar, hnn, hx0, hψ0, htraj, hi, he.symm⟩,
      fun _ ⟨μ, x, ψ, hμ, hx, hψ, ht, hint, h⟩ ↦ h ▸
        artRlObjective_le_of_isMonotoneOriginalHJBSolution hV hlam hs hμ ht hx hψ
          (hQ_all μ x ψ hμ hx hψ ht) hint⟩
  exact ⟨hv.symm, hnn, xStar, ψStar, hx0, hψ0, htraj, hi, he.trans hv.symm⟩

/-- **Constrained deterministic ART optimality**: upper bound on all nonnegative open-loop and
feedback controls, `V = monotoneArtValueFunction = monotoneArtOpenLoopValueFunction`, and
attainment by `monotoneHjbOptimalMean`. -/
theorem thm_monotone_equivalence_art_optimal {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {y : H} {φ : ℝ} (hV : IsMonotoneOriginalHJBSolution T f g Shat γ s₀ V) (hs : s ∈ Icc s₀ T)
    (hQ_all : ∀ (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ),
      (∀ t ∈ Icc s T, 0 ≤ θ t) → x s = y → ψ s = φ → IsArtTrajectory T f g Shat s θ x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hex : ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
      IsExploratoryTrajectory T f g Shat (monotoneHjbOptimalMean T f g Shat γ V) s xStar ψStar) :
    (∀ (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), (∀ t ∈ Icc s T, 0 ≤ θ t) →
      x s = y → ψ s = φ → IsArtTrajectory T f g Shat s θ x ψ →
      artObjective T f g Shat γ θ x ψ s ≤ V s y φ) ∧
      (∀ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback θ →
        x s = y → ψ s = φ → IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ →
        artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s ≤ V s y φ) ∧
      V s y φ = monotoneArtValueFunction T f g Shat γ s y φ ∧
      V s y φ = monotoneArtOpenLoopValueFunction T f g Shat γ s y φ ∧
      IsNonnegFeedback (monotoneHjbOptimalMean T f g Shat γ V) ∧
      ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
        IsArtTrajectory T f g Shat s
          (fun t ↦ monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) xStar ψStar ∧
        IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
          monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t) ^ 2 -
          γ * monotoneHjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) volume s T ∧
        artObjective T f g Shat γ (fun t ↦ monotoneHjbOptimalMean T f g Shat γ V t (xStar t)
          (ψStar t)) xStar ψStar s = monotoneArtValueFunction T f g Shat γ s y φ ∧
        artObjective T f g Shat γ (fun t ↦ monotoneHjbOptimalMean T f g Shat γ V t (xStar t)
          (ψStar t)) xStar ψStar s = monotoneArtOpenLoopValueFunction T f g Shat γ s y φ := by
  obtain ⟨xStar, ψStar, hx0, hψ0, htrl⟩ := hex
  have hnn := isNonnegFeedback_monotoneHjbOptimalMean T f g Shat γ V
  have ht_art := isExploratoryTrajectory_iff.mp htrl
  have hQ_s := hQ_all _ xStar ψStar (fun t _ ↦ hnn t (xStar t) (ψStar t)) hx0 hψ0 ht_art
  have hi := intervalIntegrable_monotoneArtCost_optimal hV hs htrl hQ_s
  have he := artObjective_eq_monotoneOptimal hV hs htrl hx0 hψ0 hQ_s
  have hle_ol : ∀ (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), (∀ t ∈ Icc s T, 0 ≤ θ t) →
      x s = y → ψ s = φ → IsArtTrajectory T f g Shat s θ x ψ →
      artObjective T f g Shat γ θ x ψ s ≤ V s y φ := fun θ x ψ hθ hx hψ ht ↦
    artObjective_le_of_isMonotoneOriginalHJBSolution hV hs hθ ht hx hψ (hQ_all θ x ψ hθ hx hψ ht)
  have hle_fb : ∀ (θ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ), IsNonnegFeedback θ →
      x s = y → ψ s = φ → IsArtTrajectory T f g Shat s (fun t ↦ θ t (x t) (ψ t)) x ψ →
      artObjective T f g Shat γ (fun t ↦ θ t (x t) (ψ t)) x ψ s ≤ V s y φ :=
    fun θ x ψ hθ hx hψ ht ↦
      hle_ol (fun t ↦ θ t (x t) (ψ t)) x ψ (fun t _ ↦ hθ t (x t) (ψ t)) hx hψ ht
  have hv_fb : monotoneArtValueFunction T f g Shat γ s y φ = V s y φ :=
    (monotoneArtValueFunction_apply ..).trans <| IsGreatest.csSup_eq
      ⟨⟨_, xStar, ψStar, hnn, hx0, hψ0, ht_art, hi, he.symm⟩,
        fun _ ⟨θ, x, ψ, hθ, hx, hψ, ht, _, h⟩ ↦ h ▸ hle_fb θ x ψ hθ hx hψ ht⟩
  have hv_ol : monotoneArtOpenLoopValueFunction T f g Shat γ s y φ = V s y φ :=
    (monotoneArtOpenLoopValueFunction_apply ..).trans <| IsGreatest.csSup_eq
      ⟨⟨_, xStar, ψStar, fun t _ ↦ hnn t (xStar t) (ψStar t), hx0, hψ0, ht_art, hi, he.symm⟩,
        fun _ ⟨θ, x, ψ, hθ, hx, hψ, ht, _, h⟩ ↦ h ▸ hle_ol θ x ψ hθ hx hψ ht⟩
  exact ⟨hle_ol, hle_fb, hv_fb.symm, hv_ol.symm, hnn, xStar, ψStar, hx0, hψ0, ht_art, hi,
    he.trans hv_fb.symm, he.trans hv_ol.symm⟩

end MonotoneVerification

/-! ### 5. Non-Degenerate and Constraint-Separation Witness (`EuclideanSpace ℝ (Fin 2)`) -/

section Witness

/-- Forward drift coefficient `f(τ) = 0` for the 2D circle-score witness (`T = 1`). -/
@[expose] def monotoneTestF (_ : ℝ) : ℝ := 0
/-- Forward diffusion coefficient `g(τ) = √2` for the 2D circle-score witness (`T = 1`). -/
@[expose] noncomputable def monotoneTestG (_ : ℝ) : ℝ := Real.sqrt 2
/-- Learned 2D score model `Shat(τ, x) = cos(τ) e₀ + sin(τ) e₁` on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def monotoneTestShat (τ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.cos τ • EuclideanSpace.single 0 1 + Real.sin τ • EuclideanSpace.single 1 1
/-- Constant HJB value `V(t, x, ψ) = 2` for the active-constraint regime (`T = 1`, `γ = 2`). -/
@[expose] def monotoneTestV (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : ℝ := 2
/-- Affine HJB value `V(t, x, ψ) = -1 - t` for the interior regime (`T = 1`, `γ = -2`). -/
@[expose] def monotoneTestVPos (t : ℝ) (_ : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : ℝ := -1 - t
/-- Optimal state trajectory starting from `0` under constant rate `1` on `[0, 1]`. -/
@[expose] noncomputable def monotoneTestXPos (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (Real.sin 1 - Real.sin (1 - t)) • EuclideanSpace.single 0 1 +
    (Real.cos (1 - t) - Real.cos 1) • EuclideanSpace.single 1 1
/-- Optimal physical-time trajectory `ψ^*(t) = t` under constant rate `1`. -/
@[expose] def monotoneTestPsiPos (t : ℝ) : ℝ := t

private lemma probFlowField_monotoneTest (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    probFlowField 1 monotoneTestF monotoneTestG monotoneTestShat x ψ =
      Real.cos (1 - ψ) • EuclideanSpace.single 0 1 +
        Real.sin (1 - ψ) • EuclideanSpace.single 1 1 := by
  rw [probFlowField_apply]; dsimp only [monotoneTestF, monotoneTestG, monotoneTestShat]
  rw [Real.sq_sqrt zero_le_two, zero_smul, zero_add, show ((1 / 2 : ℝ) * 2) = 1 by norm_num,
    one_smul]

private lemma norm_eulerErrorCoeff_monotoneTest (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ) :
    ‖eulerErrorCoeff 1 monotoneTestF monotoneTestG monotoneTestShat x ψ‖ = 1 := by
  have hdf : deriv monotoneTestF (1 - ψ) = 0 := deriv_const _ _
  have hdg : deriv monotoneTestG (1 - ψ) = 0 := deriv_const _ _
  have hdfS : fderiv ℝ (monotoneTestShat (1 - ψ)) x = 0 :=
    (hasFDerivAt_const (monotoneTestShat (1 - ψ) x) x).fderiv
  have hdS_t : deriv (fun τ ↦ monotoneTestShat τ x) (1 - ψ) =
      (-Real.sin (1 - ψ)) • EuclideanSpace.single 0 1 +
        Real.cos (1 - ψ) • EuclideanSpace.single 1 1 :=
    (((Real.hasDerivAt_cos (1 - ψ)).smul_const (EuclideanSpace.single 0 (1 : ℝ))).add
      ((Real.hasDerivAt_sin (1 - ψ)).smul_const (EuclideanSpace.single 1 (1 : ℝ)))).deriv
  have hQ : eulerErrorCoeff 1 monotoneTestF monotoneTestG monotoneTestShat x ψ =
      Real.sin (1 - ψ) • EuclideanSpace.single 0 1 +
        (-Real.cos (1 - ψ)) • EuclideanSpace.single 1 1 := by
    rw [eulerErrorCoeff_apply, hdf, hdg, hdfS, hdS_t]
    dsimp only [monotoneTestF, monotoneTestG, monotoneTestShat]
    rw [Real.sq_sqrt zero_le_two, mul_zero, show ((1 / 2 : ℝ) * 2) = 1 by norm_num]
    simp only [zero_smul, smul_zero, add_zero, zero_apply, sub_zero, one_smul, zero_sub]; module
  rw [hQ]
  let v : EuclideanSpace ℝ (Fin 2) := Real.sin (1 - ψ) • EuclideanSpace.single 0 1 +
    (-Real.cos (1 - ψ)) • EuclideanSpace.single 1 1
  have hsq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [v, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      Fin.isValue, smul_eq_mul, zero_ne_one, one_ne_zero, ↓reduceIte, mul_one, mul_zero, add_zero,
      zero_add, neg_sq]
    exact Real.sin_sq_add_cos_sq _
  change ‖v‖ = 1; nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

private lemma gradient_fun_const_2 (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x = 0 := by
  rw [gradient, (hasFDerivAt_const c x).fderiv, map_zero]

private lemma monotoneTestV_isMonotoneOriginalHJB :
    IsMonotoneOriginalHJBSolution 1 monotoneTestF monotoneTestG monotoneTestShat 2 0
      monotoneTestV := by
  refine isMonotoneOriginalHJBSolution_iff.mpr ⟨?_, fun t _ x ψ ↦ ?_, fun _ _ ↦ by
    norm_num [monotoneTestV]⟩
  · rw [isHJBStateTimeC1_iff]
    refine ⟨continuousOn_const, ?_, ?_, ?_, fun _ _ _ _ ↦ differentiableAt_const _⟩
    · simpa only [monotoneTestV, deriv_const] using continuousOn_const
    · simpa only [monotoneTestV, gradient_fun_const_2] using continuousOn_const
    · simpa only [monotoneTestV, deriv_const] using continuousOn_const
  · have hQ_ne : eulerErrorCoeff 1 monotoneTestF monotoneTestG monotoneTestShat x ψ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eulerErrorCoeff_monotoneTest]; exact one_ne_zero)
    rw [show (fun τ ↦ monotoneTestV τ x ψ) = fun _ ↦ (2 : ℝ) from rfl, deriv_const,
      show (fun y ↦ monotoneTestV t y ψ) = fun _ ↦ (2 : ℝ) from rfl, gradient_fun_const_2,
      show (fun ψ' ↦ monotoneTestV t x ψ') = fun _ ↦ (2 : ℝ) from rfl, deriv_const,
      originalHamiltonian_monotoneSup_eq _ _ _ _ _ _ _ _ _ hQ_ne, norm_eulerErrorCoeff_monotoneTest]
    norm_num

private lemma monotoneTestVPos_isMonotoneOriginalHJB :
    IsMonotoneOriginalHJBSolution 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 0
      monotoneTestVPos := by
  refine isMonotoneOriginalHJBSolution_iff.mpr ⟨?_, fun t _ x ψ ↦ ?_, fun _ _ ↦ by
    norm_num [monotoneTestVPos]⟩
  · rw [isHJBStateTimeC1_iff]
    have hdt : ∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ), deriv (fun τ ↦ monotoneTestVPos τ x ψ) t
        = -1 := fun t _ _ ↦ ((hasDerivAt_id' t).const_sub (-1 : ℝ)).deriv
    have hdx : ∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ), gradient (fun y ↦ monotoneTestVPos t y ψ)
        x = 0 := fun t x _ ↦ gradient_fun_const_2 (-1 - t) x
    have hdψ : ∀ t (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ), deriv (fun ψ' ↦ monotoneTestVPos t x ψ')
        ψ = 0 := fun _ _ _ ↦ deriv_const _ _
    refine ⟨(continuous_const.sub continuous_fst).continuousOn, ?_, ?_, ?_,
      fun _ _ _ _ ↦ (differentiableAt_const (-1 : ℝ)).sub differentiableAt_fst⟩
    · simpa only [hdt] using continuousOn_const
    · simpa only [hdx] using continuousOn_const
    · simpa only [hdψ] using continuousOn_const
  · have hQ_ne : eulerErrorCoeff 1 monotoneTestF monotoneTestG monotoneTestShat x ψ ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [norm_eulerErrorCoeff_monotoneTest]; exact one_ne_zero)
    have hdt : deriv (fun τ ↦ monotoneTestVPos τ x ψ) t = -1 :=
      ((hasDerivAt_id' t).const_sub (-1 : ℝ)).deriv
    have hdx : gradient (fun y ↦ monotoneTestVPos t y ψ) x = 0 := gradient_fun_const_2 (-1 - t) x
    have hdψ : deriv (fun ψ' ↦ monotoneTestVPos t x ψ') ψ = 0 := deriv_const _ _
    rw [hdt, hdx, hdψ, originalHamiltonian_monotoneSup_eq _ _ _ _ _ _ _ _ _ hQ_ne,
      norm_eulerErrorCoeff_monotoneTest]; simp only [inner_zero_left, zero_add, sub_neg_eq_add]
    norm_num

private lemma monotoneTestZero_isExploratory (s : ℝ) :
    IsExploratoryTrajectory 1 monotoneTestF monotoneTestG monotoneTestShat
      (monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2 monotoneTestV)
      s (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hmean : monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2
      monotoneTestV = fun _ _ _ ↦ 0 := by
    funext t x ψ; rw [monotoneHjbOptimalMean_apply]
    simp only [monotoneTestV, gradient_fun_const_2, inner_zero_left, deriv_const, add_zero,
      norm_eulerErrorCoeff_monotoneTest]; norm_num
  rw [hmean, isExploratoryTrajectory_iff, isArtTrajectory_iff]; simp only [zero_smul]
  exact ⟨continuousOn_const, continuousOn_const, intervalIntegrable_const,
    intervalIntegrable_const, fun t _ ↦ ⟨hasDerivAt_const t 0, hasDerivAt_const t 0⟩⟩

private lemma monotoneTestPos_isExploratory :
    monotoneTestXPos 0 = 0 ∧ monotoneTestPsiPos 0 = 0 ∧
      IsExploratoryTrajectory 1 monotoneTestF monotoneTestG monotoneTestShat
        (monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
          monotoneTestVPos) 0 monotoneTestXPos monotoneTestPsiPos := by
  have hmean : monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
      monotoneTestVPos = fun _ _ _ ↦ 1 := by
    funext t x ψ; rw [monotoneHjbOptimalMean_apply]
    simp only [monotoneTestVPos, gradient_fun_const_2, inner_zero_left, deriv_const, add_zero,
      norm_eulerErrorCoeff_monotoneTest]; norm_num
  refine ⟨by simp [monotoneTestXPos], rfl, ?_⟩
  rw [hmean, isExploratoryTrajectory_iff, isArtTrajectory_iff]
  have hx_cont : Continuous monotoneTestXPos := by unfold monotoneTestXPos; fun_prop
  have hF_cont : Continuous (fun t ↦ (1 : ℝ) • probFlowField 1 monotoneTestF monotoneTestG
      monotoneTestShat (monotoneTestXPos t) (monotoneTestPsiPos t)) := by
    simp_rw [one_smul, probFlowField_monotoneTest]; unfold monotoneTestPsiPos; fun_prop
  refine ⟨hx_cont.continuousOn, continuous_id.continuousOn, hF_cont.intervalIntegrable 0 1,
    intervalIntegrable_const, fun t _ ↦ ?_⟩
  have harg : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := (hasDerivAt_id' t).const_sub (1 : ℝ)
  have h1 := (((Real.hasDerivAt_sin (1 - t)).comp t harg).const_sub (Real.sin 1)).smul_const
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  have h2 := (((Real.hasDerivAt_cos (1 - t)).comp t harg).sub_const (Real.cos 1)).smul_const
    (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))
  have hx_d : HasDerivAt monotoneTestXPos (Real.cos (1 - t) • EuclideanSpace.single 0 1 +
      Real.sin (1 - t) • EuclideanSpace.single 1 1) t :=
    (h1.fun_add h2).congr_deriv (by simp only [mul_neg, mul_one, neg_neg])
  rw [one_smul, probFlowField_monotoneTest]; exact ⟨hx_d, hasDerivAt_id' t⟩

/-- **Non-degenerate and constraint-separation witness** on `EuclideanSpace ℝ (Fin 2)` (`T = 1`,
`λ = 1`): inhabits both active-constraint (`γ = 2`, `μ_+^* = 0` vs `hjbOptimalMean = -1 < 0`) and
interior (`γ = -2`, `μ_+^* = 1 > 0`) regimes, constrained HJB solutions, value equivalence, and
two-way optimality transfer. -/
theorem exists_monotone_equivalence_witness :
    let H := EuclideanSpace ℝ (Fin 2)
    let μZero := monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2
      monotoneTestV
    let μPos := monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
      monotoneTestVPos
    IsMonotoneOriginalHJBSolution 1 monotoneTestF monotoneTestG monotoneTestShat 2 0
        monotoneTestV ∧
      IsMonotoneAuxiliaryHJBSolution 1 monotoneTestF monotoneTestG monotoneTestShat 2 1 0
        (fun t x ψ ↦ monotoneTestV t x ψ + 1 * t) ∧
      monotoneTestV 0 (0 : H) 0 + 1 * 0 =
        monotoneArtRlValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat 2 1 0 0 0 ∧
      monotoneTestV (1 / 2) (0 : H) 0 + 1 * (1 / 2) = monotoneArtRlValueFunction 1 monotoneTestF
        monotoneTestG monotoneTestShat 2 1 (1 / 2) 0 0 ∧
      monotoneTestV 0 (0 : H) 0 =
        monotoneArtValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat 2 0 0 0 ∧
      IsNonnegFeedback μZero ∧ μZero 0 (0 : H) 0 = 0 ∧
      hjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2 monotoneTestV 0 (0 : H) 0 =
        -1 ∧
      hjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2 monotoneTestV 0 (0 : H) 0 <
        0 ∧
      IsMonotoneOriginalHJBSolution 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 0
        monotoneTestVPos ∧
      IsMonotoneAuxiliaryHJBSolution 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 1 0
        (fun t x ψ ↦ monotoneTestVPos t x ψ + 1 * t) ∧
      monotoneTestVPos 0 (0 : H) 0 + 1 * 0 =
        monotoneArtRlValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 1 0 0 0 ∧
      monotoneTestVPos 0 (0 : H) 0 =
        monotoneArtValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 0 0 0 ∧
      0 < μPos 0 (0 : H) 0 ∧ μPos 0 (0 : H) 0 = 1 ∧
      (artObjective 1 monotoneTestF monotoneTestG monotoneTestShat 2 (fun t ↦ μZero t 0 0)
          (fun _ ↦ 0) (fun _ ↦ 0) 0 =
        monotoneArtValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat 2 0 0 0 ∧
        artRlObjective 1 monotoneTestF monotoneTestG monotoneTestShat 2 1
          μZero (fun _ ↦ 0) (fun _ ↦ 0) 0 =
        monotoneArtRlValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat 2 1 0 0 0) ∧
      (artObjective 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
          (fun t ↦ μPos t (monotoneTestXPos t) (monotoneTestPsiPos t))
          monotoneTestXPos monotoneTestPsiPos 0 =
        monotoneArtValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 0 0 0 ∧
        artRlObjective 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 1
          μPos monotoneTestXPos monotoneTestPsiPos 0 =
        monotoneArtRlValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 1 0 0
          0) := by
  dsimp only
  have hQ_ne : ∀ (x : EuclideanSpace ℝ (Fin 2)) (ψ : ℝ),
      eulerErrorCoeff 1 monotoneTestF monotoneTestG monotoneTestShat x ψ ≠ 0 := fun x ψ ↦
    norm_ne_zero_iff.mp (by rw [norm_eulerErrorCoeff_monotoneTest]; exact one_ne_zero)
  have hV0 := monotoneTestV_isMonotoneOriginalHJB
  have hVpos := monotoneTestVPos_isMonotoneOriginalHJB
  have htraj0 := monotoneTestZero_isExploratory 0
  obtain ⟨hxPos0, hψPos0, htrajPos⟩ := monotoneTestPos_isExploratory
  have h0_rl := thm_monotone_equivalence_artRl_optimal (lam := 1) hV0 zero_le_one
    ⟨le_rfl, zero_le_one⟩ (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _) ⟨_, _, rfl, rfl, htraj0⟩
  have h0_rl_half := thm_monotone_equivalence_artRl_optimal (lam := 1) hV0 zero_le_one
    ⟨by norm_num, by norm_num⟩ (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _)
    ⟨_, _, rfl, rfl, monotoneTestZero_isExploratory (1 / 2)⟩
  have h0_art := thm_monotone_equivalence_art_optimal hV0 ⟨le_rfl, zero_le_one⟩
    (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _) ⟨_, _, rfl, rfl, htraj0⟩
  have hpos_rl := thm_monotone_equivalence_artRl_optimal (lam := 1) hVpos zero_le_one
    ⟨le_rfl, zero_le_one⟩ (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _)
    ⟨_, _, hxPos0, hψPos0, htrajPos⟩
  have hpos_art := thm_monotone_equivalence_art_optimal hVpos ⟨le_rfl, zero_le_one⟩
    (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _) ⟨_, _, hxPos0, hψPos0, htrajPos⟩
  have hμ0_val : monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2
      monotoneTestV 0 0 0 = 0 := by
    rw [monotoneHjbOptimalMean_apply]; simp only [monotoneTestV, gradient_fun_const_2,
      inner_zero_left, deriv_const, add_zero, norm_eulerErrorCoeff_monotoneTest]; norm_num
  have hμ_uncon : hjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2
      monotoneTestV 0 0 0 = -1 := by
    rw [hjbOptimalMean_apply]; simp only [monotoneTestV, gradient_fun_const_2,
      inner_zero_left, deriv_const, add_zero, norm_eulerErrorCoeff_monotoneTest]; norm_num
  have hμpos_val : monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
      monotoneTestVPos 0 0 0 = 1 := by
    rw [monotoneHjbOptimalMean_apply]; simp only [monotoneTestVPos, gradient_fun_const_2,
      inner_zero_left, deriv_const, add_zero, norm_eulerErrorCoeff_monotoneTest]; norm_num
  have h0_nn := h0_rl.2.1; have hfb0 := h0_art.2.1
  have hi0_art := intervalIntegrable_monotoneArtCost_optimal hV0 ⟨le_rfl, zero_le_one⟩ htraj0
    (fun _ _ ↦ hQ_ne _ _)
  have h0_eq_art : artObjective 1 monotoneTestF monotoneTestG monotoneTestShat 2
      (fun t ↦ monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat 2
        monotoneTestV t 0 0) (fun _ ↦ 0) (fun _ ↦ 0) 0 =
      monotoneArtValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat 2 0 0 0 :=
    (artObjective_eq_monotoneOptimal hV0 ⟨le_rfl, zero_le_one⟩ htraj0 rfl rfl
      (fun _ _ ↦ hQ_ne _ _)).trans h0_art.2.2.1
  have h0_tr := (monotoneArt_optimal_iff_artRl_optimal 1 monotoneTestF monotoneTestG
    monotoneTestShat 2 zero_le_one zero_le_one (0 : EuclideanSpace ℝ (Fin 2)) 0 h0_nn rfl rfl
    htraj0 (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _)
    ⟨_, _, (fun _ ↦ 0), (fun _ ↦ 0), h0_nn, rfl, rfl, isExploratoryTrajectory_iff.mp htraj0,
      hi0_art, rfl⟩
    ⟨monotoneTestV 0 0 0, fun _ ⟨θ, x, ψ, hθ, hx, hψ, ht, _, h⟩ ↦
      h ▸ hfb0 θ x ψ hθ hx hψ ht⟩).mp ⟨hi0_art, h0_eq_art⟩
  have hpos_nn := hpos_rl.2.1; have hfbpos := hpos_art.2.1
  have hipos_art := intervalIntegrable_monotoneArtCost_optimal hVpos ⟨le_rfl, zero_le_one⟩
    htrajPos (fun _ _ ↦ hQ_ne _ _)
  have hpos_eq_art : artObjective 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
      (fun t ↦ monotoneHjbOptimalMean 1 monotoneTestF monotoneTestG monotoneTestShat (-2)
        monotoneTestVPos t (monotoneTestXPos t) (monotoneTestPsiPos t))
      monotoneTestXPos monotoneTestPsiPos 0 =
      monotoneArtValueFunction 1 monotoneTestF monotoneTestG monotoneTestShat (-2) 0 0 0 :=
    (artObjective_eq_monotoneOptimal hVpos ⟨le_rfl, zero_le_one⟩ htrajPos hxPos0 hψPos0
      (fun _ _ ↦ hQ_ne _ _)).trans hpos_art.2.2.1
  have hpos_tr := (monotoneArt_optimal_iff_artRl_optimal 1 monotoneTestF monotoneTestG
    monotoneTestShat (-2) zero_le_one zero_le_one (0 : EuclideanSpace ℝ (Fin 2)) 0 hpos_nn hxPos0
    hψPos0 htrajPos (fun _ _ _ _ _ _ _ t _ ↦ hQ_ne _ _)
    ⟨_, _, monotoneTestXPos, monotoneTestPsiPos, hpos_nn, hxPos0, hψPos0,
      isExploratoryTrajectory_iff.mp htrajPos, hipos_art, rfl⟩
    ⟨monotoneTestVPos 0 0 0, fun _ ⟨θ, x, ψ, hθ, hx, hψ, ht, _, h⟩ ↦
      h ▸ hfbpos θ x ψ hθ hx hψ ht⟩).mp ⟨hipos_art, hpos_eq_art⟩
  exact ⟨hV0, monotoneArtRlValue_isMonotoneAuxiliaryHJBSolution (lam := 1) hV0 hQ_ne, h0_rl.1,
    h0_rl_half.1, h0_art.2.2.1, h0_nn, hμ0_val, hμ_uncon, by linarith, hVpos,
    monotoneArtRlValue_isMonotoneAuxiliaryHJBSolution (lam := 1) hVpos hQ_ne, hpos_rl.1,
    hpos_art.2.2.1, by linarith, hμpos_val, ⟨h0_eq_art, h0_tr.2⟩, ⟨hpos_eq_art, hpos_tr.2⟩⟩

end Witness

end Papers.arxiv_2607_02137

end
