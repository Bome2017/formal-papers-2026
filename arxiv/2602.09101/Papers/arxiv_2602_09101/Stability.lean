module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Heredia, "From Adam to Adam-Like
   Lagrangians: Second-Order Nonlocal Dynamics", arXiv:2602.09101 (v1),
   https://arxiv.org/abs/2602.09101. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2602_09101.Defs
public import Papers.arxiv_2602_09101.ErrorBounds
public import Papers.arxiv_2602_09101.Rosenbrock

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.ProjIcc
import Papers.arxiv_2602_09101.AlphaRecovery
import Papers.arxiv_2602_09101.ShiftTracking

/-!
# Stability and Convergence of the Second-Order Nonlocal Adam Flow

Formalizes Section 3 of `arXiv:2602.09101v1` (*From Adam to Adam-Like Lagrangians: Second-Order
Nonlocal Dynamics* by Carlos Heredia): basic Lyapunov dissipation, Polyak–Łojasiewicz (PL), strong
convexity, and Kurdyka–Łojasiewicz (KL) convergence estimates for the inertial nonlocal Adam
integro-differential equation (Theorem 1, Items 1–3), Corollary 1 on averaged near-stationarity,
a nonconvex unimodal PL benchmark on the Section 5 Rosenbrock-type objective (`0 ≤ c < 2`,
`c = 3 / 2`), and a joint end-to-end non-vacuity instantiation on the dynamic `d = 2` IDE solution
from `Rosenbrock.lean`.

## Main declarations

- **Section 3 main theorems**: `robust_inertial_adam_stability` (unified Theorem 1),
  `inertial_adam_basic_dissipation` (Theorem 1 Item 1), `exists_near_stationary_moment_time`
  (Corollary 1), `inertial_adam_pl_convergence` and `inertial_adam_strongConvex_convergence`
  (Theorem 1 Item 2), and `inertial_adam_kl_convergence` (Theorem 1 Item 3).
- **Nonconvex PL & dynamic IDE non-vacuity**: `rosenbrockVec1d`,
  `isPolyakLojasiewiczOn_rosenbrockVec1d_of_lt_two`, `not_convexOn_rosenbrockVec1d_three_halves`,
  `rosenbrockVec1d_three_halves_nonconvex_pl_convergence`,
  `isKurdykaLojasiewiczOn_witnessLoss_three_fourths`, `witness_robust_inertial_adam_nonvacuity`.

## Source correspondence

Read against `iclr_conference.tex` (`arXiv:2602.09101v1`), under
standard Lean axioms:
- Section 3 assumptions (`\label{sec:stability}`, lines 650–695).
- Theorem 1 (`\label{thm:robust-inertial-adam}`, lines 696–1021): Items 1, 2, 3.
- Corollary 1 (`\label{eq:cor-near-stationary-time}`,
  lines 1030–1048).
- Section 5 (`\label{eq:rosenbrock_1d}`, line 1413): mildly nonconvex unimodal PL benchmark
  `c = 3 / 2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_09101

open Filter InnerProductSpace MeasureTheory Optimization Real Set
open scoped RealInnerProductSpace Topology

/-! ### 1. Differential Inequality Comparison Helpers on Compact Intervals -/

private lemma exists_max_norm_gradient_sublevel {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f)
    (hK : IsCompact (sublevelSet f θ₀)) :
    ∃ G₀ ≥ 0, ∀ θ ∈ sublevelSet f θ₀, ‖gradient f θ‖ ≤ G₀ := by
  obtain ⟨G, hG⟩ := hK.exists_bound_of_continuousOn
    (contDiff_gradient_of_contDiff (n := 0) hf).continuous.continuousOn
  exact ⟨max G 0, le_max_right _ _, fun θ hθ ↦ (hG θ hθ).trans (le_max_left _ _)⟩

private lemma derivWithin_Icc_eq_deriv_of_mem_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {δ T α t : ℝ} (hδ : 0 < δ) (hα : 0 < α) (ht : t ∈ Icc δ (T - α))
    (θ : ℝ → E) : derivWithin θ (Icc 0 T) t = deriv θ t :=
  derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))

private lemma hasDerivAt_of_hasDerivWithinAt_Icc {f : ℝ → ℝ} {f' a b t : ℝ}
    (hd : HasDerivWithinAt f f' (Icc a b) t) (ht : t ∈ Ioo a b) : HasDerivAt f f' t :=
  hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private lemma antitoneOn_Icc_of_deriv_nonpos {ψ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn ψ (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, ∃ d, HasDerivAt ψ d s ∧ d ≤ 0) :
    AntitoneOn ψ (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Icc] at hs
    obtain ⟨_, hd, _⟩ := hderiv s hs
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hs
    obtain ⟨d, hd, hd0⟩ := hderiv s hs
    rwa [hd.deriv]

private lemma exp_decay_of_hasDerivWithinAt_le {V : ℝ → ℝ} {δ b ω B : ℝ}
    (hω : 0 < ω) (hB : 0 ≤ B) (hcont : ContinuousOn V (Icc δ b))
    (hderiv : ∀ t ∈ Icc δ b, ∃ v', HasDerivWithinAt V v' (Icc δ b) t ∧ v' ≤ -ω * V t + B)
    {t : ℝ} (ht : t ∈ Icc δ b) :
    V t ≤ V δ * exp (-ω * (t - δ)) + B / ω := by
  let ψ : ℝ → ℝ := fun s ↦ exp (ω * (s - δ)) * (V s - B / ω)
  have hψ_cont : ContinuousOn ψ (Icc δ b) :=
    ((by fun_prop : Continuous fun s : ℝ ↦ exp (ω * (s - δ))).continuousOn).mul
      (hcont.sub continuousOn_const)
  have hψ_deriv : ∀ s ∈ Ioo δ b, ∃ d, HasDerivAt ψ d s ∧ d ≤ 0 := fun s hs ↦ by
    obtain ⟨v', hv', hv'_le⟩ := hderiv s (Ioo_subset_Icc_self hs)
    have hVd : HasDerivAt V v' s := hasDerivAt_of_hasDerivWithinAt_Icc hv' hs
    have hed : HasDerivAt (fun u ↦ exp (ω * (u - δ))) (ω * exp (ω * (s - δ))) s :=
      ((((hasDerivAt_id' s).sub_const δ).const_mul ω).exp).congr_deriv (by ring)
    have hψd : HasDerivAt ψ (exp (ω * (s - δ)) * (ω * (V s - B / ω) + v')) s :=
      (hed.mul (hVd.sub_const (B / ω))).congr_deriv (by ring)
    refine ⟨_, hψd, mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_⟩
    have hcancel : ω * (B / ω) = B := mul_div_cancel₀ B hω.ne'
    nlinarith
  have hanti : AntitoneOn ψ (Icc δ b) := antitoneOn_Icc_of_deriv_nonpos hψ_cont hψ_deriv
  have hle := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  dsimp only [ψ] at hle
  rw [sub_self, mul_zero, exp_zero, one_mul] at hle
  have hle' : exp (ω * (t - δ)) * (V t - B / ω) ≤ V δ := by
    have : 0 ≤ B / ω := div_nonneg hB hω.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hle' (exp_pos (-ω * (t - δ))).le
  have hcancel : exp (-ω * (t - δ)) * (exp (ω * (t - δ)) * (V t - B / ω)) = V t - B / ω := by
    rw [← mul_assoc, ← exp_add, show -ω * (t - δ) + ω * (t - δ) = 0 by ring, exp_zero, one_mul]
  linarith

private lemma kl_unperturbed_decay {Φ : ℝ → ℝ} {δ t σ Φ₀ k₁ : ℝ}
    (hk₁ : 0 < k₁) (ht : δ ≤ t) (hcont : ContinuousOn Φ (Icc δ t))
    (hΦ_pos : ∀ s ∈ Icc δ t, 0 < Φ s) (hΦδ : Φ δ ≤ Φ₀)
    (hhalf : ∀ s ∈ Icc δ t, ∃ v', HasDerivWithinAt Φ v' (Icc δ t) s ∧
      v' ≤ -(k₁ / 2) * Φ s ^ (2 * σ)) :
    Φ t ≤ klDecayRate σ Φ₀ k₁ (t - δ) := by
  have hΦ₀_pos : 0 < Φ₀ := (hΦ_pos δ ⟨le_rfl, ht⟩).trans_le hΦδ
  have hnot0 : ¬ Φ₀ ≤ 0 := not_le.mpr hΦ₀_pos
  by_cases hlt : σ < 1 / 2
  · have hk_eq : klDecayRate σ Φ₀ k₁ (t - δ) =
        (max (Φ₀ ^ (1 - 2 * σ) - (1 - 2 * σ) * (k₁ / 2) * (t - δ)) 0) ^ (1 / (1 - 2 * σ)) := by
      simp only [klDecayRate_def, hnot0, hlt, ↓reduceIte]
    rw [hk_eq]
    have hpos : 0 < 1 - 2 * σ := by linarith
    let ψ : ℝ → ℝ := fun s ↦ Φ s ^ (1 - 2 * σ) + (1 - 2 * σ) * (k₁ / 2) * (s - δ)
    have hψ_cont : ContinuousOn ψ (Icc δ t) :=
      (hcont.rpow_const fun s hs ↦ Or.inl (hΦ_pos s hs).ne').add
        (by fun_prop : Continuous fun s : ℝ ↦ (1 - 2 * σ) * (k₁ / 2) * (s - δ)).continuousOn
    have hψ_deriv : ∀ s ∈ Ioo δ t, ∃ d, HasDerivAt ψ d s ∧ d ≤ 0 := fun s hs ↦ by
      obtain ⟨v', hv', hv'_le⟩ := hhalf s (Ioo_subset_Icc_self hs)
      have hΦd : HasDerivAt Φ v' s := hasDerivAt_of_hasDerivWithinAt_Icc hv' hs
      have hp := (hasDerivAt_rpow_const (p := 1 - 2 * σ)
        (Or.inl (hΦ_pos s (Ioo_subset_Icc_self hs)).ne')).comp s hΦd
      have hlin : HasDerivAt (fun u ↦ (1 - 2 * σ) * (k₁ / 2) * (u - δ))
          ((1 - 2 * σ) * (k₁ / 2)) s := by
        simpa using ((hasDerivAt_id' s).sub_const δ).const_mul ((1 - 2 * σ) * (k₁ / 2))
      refine ⟨_, hp.add hlin, ?_⟩
      have hpow_mul : Φ s ^ (1 - 2 * σ - 1) * Φ s ^ (2 * σ) = 1 := by
        rw [← rpow_add (hΦ_pos s (Ioo_subset_Icc_self hs)),
          show 1 - 2 * σ - 1 + 2 * σ = 0 by ring, rpow_zero]
      have hnn : 0 ≤ (1 - 2 * σ) * Φ s ^ (1 - 2 * σ - 1) :=
        mul_nonneg hpos.le (rpow_nonneg (hΦ_pos s (Ioo_subset_Icc_self hs)).le _)
      have hterm : (1 - 2 * σ) * Φ s ^ (1 - 2 * σ - 1) * v' ≤ -(1 - 2 * σ) * (k₁ / 2) := by
        calc (1 - 2 * σ) * Φ s ^ (1 - 2 * σ - 1) * v'
            ≤ (1 - 2 * σ) * Φ s ^ (1 - 2 * σ - 1) * (-(k₁ / 2) * Φ s ^ (2 * σ)) :=
              mul_le_mul_of_nonneg_left hv'_le hnn
          _ = -(1 - 2 * σ) * (k₁ / 2) * (Φ s ^ (1 - 2 * σ - 1) * Φ s ^ (2 * σ)) := by ring
          _ = -(1 - 2 * σ) * (k₁ / 2) := by rw [hpow_mul, mul_one]
      linarith
    have hanti : AntitoneOn ψ (Icc δ t) := antitoneOn_Icc_of_deriv_nonpos hψ_cont hψ_deriv
    have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [ψ] at hle; rw [sub_self, mul_zero, add_zero] at hle
    have hδ_le : Φ δ ^ (1 - 2 * σ) ≤ Φ₀ ^ (1 - 2 * σ) :=
      rpow_le_rpow (hΦ_pos δ ⟨le_rfl, ht⟩).le hΦδ hpos.le
    have hpow_le : Φ t ^ (1 - 2 * σ) ≤
        max (Φ₀ ^ (1 - 2 * σ) - (1 - 2 * σ) * (k₁ / 2) * (t - δ)) 0 :=
      (by linarith : Φ t ^ (1 - 2 * σ) ≤
        Φ₀ ^ (1 - 2 * σ) - (1 - 2 * σ) * (k₁ / 2) * (t - δ)).trans (le_max_left _ _)
    have hback := rpow_le_rpow (rpow_nonneg (hΦ_pos t ⟨ht, le_rfl⟩).le _) hpow_le
      (one_div_pos.mpr hpos).le
    rwa [← rpow_mul (hΦ_pos t ⟨ht, le_rfl⟩).le, mul_one_div_cancel hpos.ne', rpow_one] at hback
  · by_cases heq : σ = 1 / 2
    · have hk_eq : klDecayRate σ Φ₀ k₁ (t - δ) = Φ₀ * exp (-(k₁ / 2) * (t - δ)) := by
        simp only [klDecayRate_def, hnot0, heq, lt_irrefl, ↓reduceIte]
      rw [hk_eq]
      have hlin : ∀ s ∈ Icc δ t, ∃ v', HasDerivWithinAt Φ v' (Icc δ t) s ∧
          v' ≤ -(k₁ / 2) * Φ s + 0 := fun s hs ↦ by
        obtain ⟨v', hv', hv'_le⟩ := hhalf s hs
        rw [heq, show 2 * (1 / 2 : ℝ) = 1 by norm_num, rpow_one] at hv'_le
        exact ⟨v', hv', by linarith⟩
      have hexp := exp_decay_of_hasDerivWithinAt_le (half_pos hk₁) le_rfl hcont hlin ⟨ht, le_rfl⟩
      rw [zero_div, add_zero] at hexp
      exact hexp.trans (mul_le_mul_of_nonneg_right hΦδ (exp_nonneg _))
    · have hk_eq : klDecayRate σ Φ₀ k₁ (t - δ) =
          (Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * (t - δ)) ^ (-(1 / (2 * σ - 1))) := by
        simp only [klDecayRate_def, hnot0, hlt, heq, ↓reduceIte]
      rw [hk_eq]
      have hgt : 1 / 2 < σ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have h2σm1 : 0 < 2 * σ - 1 := by linarith
      let ψ : ℝ → ℝ := fun s ↦ -Φ s ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * (s - δ)
      have hψ_cont : ContinuousOn ψ (Icc δ t) :=
        (hcont.rpow_const fun s hs ↦ Or.inl (hΦ_pos s hs).ne').neg.add
          (by fun_prop : Continuous fun s : ℝ ↦ (2 * σ - 1) * (k₁ / 2) * (s - δ)).continuousOn
      have hψ_deriv : ∀ s ∈ Ioo δ t, ∃ d, HasDerivAt ψ d s ∧ d ≤ 0 := fun s hs ↦ by
        obtain ⟨v', hv', hv'_le⟩ := hhalf s (Ioo_subset_Icc_self hs)
        have hΦd : HasDerivAt Φ v' s := hasDerivAt_of_hasDerivWithinAt_Icc hv' hs
        have hp := ((hasDerivAt_rpow_const (p := -(2 * σ - 1))
          (Or.inl (hΦ_pos s (Ioo_subset_Icc_self hs)).ne')).comp s hΦd).neg
        have hlin : HasDerivAt (fun u ↦ (2 * σ - 1) * (k₁ / 2) * (u - δ))
            ((2 * σ - 1) * (k₁ / 2)) s := by
          simpa using ((hasDerivAt_id' s).sub_const δ).const_mul ((2 * σ - 1) * (k₁ / 2))
        refine ⟨_, hp.add hlin, ?_⟩
        have hpow_mul : Φ s ^ (-(2 * σ - 1) - 1) * Φ s ^ (2 * σ) = 1 := by
          rw [← rpow_add (hΦ_pos s (Ioo_subset_Icc_self hs)),
            show -(2 * σ - 1) - 1 + 2 * σ = 0 by ring, rpow_zero]
        have hnn : 0 ≤ (2 * σ - 1) * Φ s ^ (-(2 * σ - 1) - 1) :=
          mul_nonneg h2σm1.le (rpow_nonneg (hΦ_pos s (Ioo_subset_Icc_self hs)).le _)
        have hterm : -(-(2 * σ - 1) * Φ s ^ (-(2 * σ - 1) - 1) * v') ≤
            -(2 * σ - 1) * (k₁ / 2) := by
          calc -(-(2 * σ - 1) * Φ s ^ (-(2 * σ - 1) - 1) * v')
              = (2 * σ - 1) * Φ s ^ (-(2 * σ - 1) - 1) * v' := by ring
            _ ≤ (2 * σ - 1) * Φ s ^ (-(2 * σ - 1) - 1) * (-(k₁ / 2) * Φ s ^ (2 * σ)) :=
                mul_le_mul_of_nonneg_left hv'_le hnn
            _ = -(2 * σ - 1) * (k₁ / 2) * (Φ s ^ (-(2 * σ - 1) - 1) * Φ s ^ (2 * σ)) := by ring
            _ = -(2 * σ - 1) * (k₁ / 2) := by rw [hpow_mul, mul_one]
        linarith
      have hanti : AntitoneOn ψ (Icc δ t) := antitoneOn_Icc_of_deriv_nonpos hψ_cont hψ_deriv
      have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      dsimp only [ψ] at hle; rw [sub_self, mul_zero, add_zero] at hle
      have hδ_ge : Φ₀ ^ (-(2 * σ - 1)) ≤ Φ δ ^ (-(2 * σ - 1)) :=
        rpow_le_rpow_of_nonpos (hΦ_pos δ ⟨le_rfl, ht⟩) hΦδ (neg_nonpos.mpr h2σm1.le)
      have hbase_pos : 0 < Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * (t - δ) := by
        have h1 : 0 < Φ₀ ^ (-(2 * σ - 1)) := rpow_pos_of_pos hΦ₀_pos _
        have h2 : 0 ≤ (2 * σ - 1) * (k₁ / 2) * (t - δ) :=
          mul_nonneg (mul_nonneg h2σm1.le (by positivity)) (sub_nonneg.mpr ht)
        linarith
      have hpow_ge : Φ₀ ^ (-(2 * σ - 1)) + (2 * σ - 1) * (k₁ / 2) * (t - δ) ≤
          Φ t ^ (-(2 * σ - 1)) := by linarith
      have hback := rpow_le_rpow_of_nonpos hbase_pos hpow_ge
        (neg_nonpos.mpr (one_div_pos.mpr h2σm1).le)
      rwa [← rpow_mul (hΦ_pos t ⟨ht, le_rfl⟩).le, neg_mul_neg,
        mul_one_div_cancel h2σm1.ne', rpow_one] at hback

private lemma kl_barrier_comparison {Φ : ℝ → ℝ} {δ b σ Φ₀ k₁ k₂ ρ : ℝ}
    (hσ : σ ∈ Ioo 0 1) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hρ : 0 < ρ)
    (hcont : ContinuousOn Φ (Icc δ b))
    (hΦ_bd : ∀ s ∈ Icc δ b, 0 ≤ Φ s ∧ Φ s ≤ Φ₀)
    (hderiv : ∀ s ∈ Icc δ b, ∃ v', HasDerivWithinAt Φ v' (Icc δ b) s ∧
      v' ≤ -k₁ * Φ s ^ (2 * σ) + k₂ * ρ)
    {t : ℝ} (ht : t ∈ Icc δ b) :
    Φ t ≤ klDecayRate σ Φ₀ k₁ (t - δ) + (2 * k₂ / k₁) ^ (1 / (2 * σ)) * ρ ^ (1 / (2 * σ)) := by
  have h2σ_pos : 0 < 2 * σ := by linarith [hσ.1]
  set Λ := (2 * k₂ / k₁) ^ (1 / (2 * σ)) * ρ ^ (1 / (2 * σ))
  have hΛ_pos : 0 < Λ :=
    mul_pos (rpow_pos_of_pos (div_pos (mul_pos two_pos hk₂) hk₁) _) (rpow_pos_of_pos hρ _)
  have hΛ_pow : Λ ^ (2 * σ) = (2 * k₂ * ρ) / k₁ := by
    dsimp only [Λ]
    rw [mul_rpow (rpow_nonneg (by positivity) _) (rpow_nonneg hρ.le _),
      ← rpow_mul (by positivity), ← rpow_mul hρ.le,
      one_div_mul_cancel h2σ_pos.ne', rpow_one, rpow_one]; ring
  by_cases hleΛ : Φ t ≤ Λ
  · linarith [klDecayRate_nonneg (σ := σ) (Φ₀ := Φ₀) hk₁ (sub_nonneg.mpr ht.1)]
  have hgtΛ : Λ < Φ t := not_le.mp hleΛ
  have hstay : ∀ s ∈ Icc δ t, Λ < Φ s := by
    by_contra! hex
    let E : Set ℝ := {s ∈ Icc δ t | Φ s ≤ Λ}
    have hE_ne : E.Nonempty := hex; have hE_bdd : BddAbove E := ⟨t, fun s hs ↦ hs.1.2⟩
    have hE_closed : IsClosed E :=
      (hcont.mono (Icc_subset_Icc le_rfl ht.2)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic
    set sStar := sSup E; have hsStar_mem : sStar ∈ E := hE_closed.csSup_mem hE_ne hE_bdd
    have hsStar_lt : sStar < t := lt_of_le_of_ne hsStar_mem.1.2 fun h ↦ by
      rw [h] at hsStar_mem; linarith [hsStar_mem.2]
    have hgt_right : ∀ u ∈ Ioc sStar t, Λ < Φ u := fun u hu ↦ by
      by_contra! hle
      linarith [le_csSup hE_bdd ⟨⟨hsStar_mem.1.1.trans hu.1.le, hu.2⟩, hle⟩, hu.1]
    have hsStar_ge : Λ ≤ Φ sStar := by
      have hcont_r : ContinuousWithinAt Φ (Ioc sStar t) sStar :=
        (hcont.mono (Icc_subset_Icc le_rfl ht.2) sStar hsStar_mem.1).mono
          (fun u hu ↦ ⟨hsStar_mem.1.1.trans hu.1.le, hu.2⟩)
      have hnhds : Ioc sStar t ∈ 𝓝[>] sStar := Ioc_mem_nhdsGT hsStar_lt
      exact ge_of_tendsto (hcont_r.tendsto.mono_left (nhdsWithin_le_iff.mpr hnhds))
        (eventually_of_mem hnhds fun u hu ↦ (hgt_right u hu).le)
    have hsStar_eq : Φ sStar = Λ := le_antisymm hsStar_mem.2 hsStar_ge
    obtain ⟨v', hv', hv'_le⟩ := hderiv sStar ⟨hsStar_mem.1.1, hsStar_mem.1.2.trans ht.2⟩
    have hv'_neg : v' < 0 := by
      rw [hsStar_eq, hΛ_pow] at hv'_le
      have hcancel : -k₁ * (2 * k₂ * ρ / k₁) = -(2 * k₂ * ρ) := by field_simp [hk₁.ne']
      linarith [mul_pos hk₂ hρ]
    have hnhds : Ioc sStar t ∈ 𝓝[>] sStar := Ioc_mem_nhdsGT hsStar_lt
    have hv'_gt : HasDerivWithinAt Φ v' (Ioi sStar) sStar :=
      hv'.mono_of_mem_nhdsWithin (Filter.mem_of_superset hnhds
        fun u hu ↦ ⟨hsStar_mem.1.1.trans hu.1.le, hu.2.trans ht.2⟩)
    have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hv'_gt
    rw [show Ioi sStar \ {sStar} = Ioi sStar from
      ext fun _ ↦ ⟨fun h ↦ h.1, fun (hu : sStar < _) ↦ ⟨hu, hu.ne'⟩⟩] at hslope
    have hv'_ge0 : 0 ≤ v' := ge_of_tendsto hslope (eventually_of_mem hnhds fun u hu ↦ by
      rw [slope_def_field, hsStar_eq]
      exact div_nonneg (sub_nonneg.mpr (hgt_right u hu).le) (sub_nonneg.mpr hu.1.le))
    linarith
  have hΦ_pos : ∀ s ∈ Icc δ t, 0 < Φ s := fun s hs ↦ hΛ_pos.trans (hstay s hs)
  have hhalf : ∀ s ∈ Icc δ t, ∃ v', HasDerivWithinAt Φ v' (Icc δ t) s ∧
      v' ≤ -(k₁ / 2) * Φ s ^ (2 * σ) := fun s hs ↦ by
    obtain ⟨v', hv', hv'_le⟩ := hderiv s ⟨hs.1, hs.2.trans ht.2⟩
    have hpow_ge : Λ ^ (2 * σ) ≤ Φ s ^ (2 * σ) :=
      rpow_le_rpow hΛ_pos.le (hstay s hs).le h2σ_pos.le
    rw [hΛ_pow] at hpow_ge
    have hk_ge : 2 * k₂ * ρ ≤ k₁ * Φ s ^ (2 * σ) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_ge hk₁.le
      rwa [mul_div_cancel₀ _ hk₁.ne'] at hmul
    exact ⟨v', hv'.mono (Icc_subset_Icc le_rfl ht.2), by linarith⟩
  have hdecay := kl_unperturbed_decay hk₁ ht.1 (hcont.mono (Icc_subset_Icc le_rfl ht.2)) hΦ_pos
    (hΦ_bd δ ⟨le_rfl, ht.1.trans ht.2⟩).2 hhalf
  linarith

/-! ### 2. Section 3 Main Results: Theorem 1 (Items 1, 2, 3) and Corollary 1 -/

private lemma basic_dissipation_at_threshold {d : ℕ} {β₁ β₂ ε δ T G₀ α₀ c₀ C_R α : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀))
    (hG₀_nn : 0 ≤ G₀) (hG₀ : ∀ θ ∈ sublevelSet f θ₀, ‖gradient f θ‖ ≤ G₀)
    (hα₀_mem : α₀ ∈ Ioo 0 (min δ (T - δ))) (hc₀ : 0 < c₀) (hα : α ∈ Ioc 0 α₀)
    (θ : ℝ → EuclideanSpace ℝ (Fin d)) (hθ : ContDiffOn ℝ 3 θ (Icc 0 T))
    (hsub : ∀ t ∈ Icc 0 T, θ t ∈ sublevelSet f θ₀)
    (hstep_θ : let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      δ ≤ T - cfg.lr →
      ContinuousOn (adamLyapunov cfg f (sublevelMin f θ₀) θ) (Icc δ (T - cfg.lr)) ∧
        ∀ t ∈ Icc δ (T - cfg.lr), ∃ v' : ℝ,
          HasDerivWithinAt (adamLyapunov cfg f (sublevelMin f θ₀) θ) v' (Icc δ (T - cfg.lr)) t ∧
            v' ≤ -c₀ * ‖firstOrderMoment1 cfg f θ t‖ ^ 2 +
              ⟪gradient f (θ t), derivWithin θ (Icc 0 T) t - firstOrderDrift cfg f θ t⟫)
    (hres : let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∀ u ∈ Icc δ (T - cfg.lr), ‖deriv θ u - firstOrderDrift cfg f θ u‖ ≤ C_R * adamRho cfg) :
    let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
    let fStar := sublevelMin f θ₀
    let C₀ := G₀ * C_R + 1
    adamLyapunov cfg f fStar θ (T - cfg.lr) - adamLyapunov cfg f fStar θ δ ≤
        -c₀ * (∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2) +
          C₀ * adamRho cfg * (T - cfg.lr - δ) ∧
      (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ≤
        adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg := by
  have hT_pos : 0 < T := hδ.trans hδT
  have hα₀_Ioo : α₀ ∈ Ioo 0 δ := ⟨hα₀_mem.1, hα₀_mem.2.trans_le (min_le_left _ _)⟩
  set cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
  set fStar := sublevelMin f θ₀
  set C₀ := G₀ * C_R + 1
  have hα_pos : 0 < cfg.lr := hα.1
  have hδT_α : δ < T - cfg.lr := by
    have hlt : α < T - δ := hα.2.trans_lt (hα₀_mem.2.trans_le (min_le_right _ _))
    linarith
  have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀_Ioo.2.le
  have hG_path : ∀ s ∈ Icc 0 T, ‖gradient f (θ s)‖ ≤ G₀ := fun s hs ↦ hG₀ (θ s) (hsub s hs)
  have hg2 : ContDiffOn ℝ 2 (fun s ↦ gradient f (θ s)) (Icc 0 T) :=
    (contDiffOn_gradient_comp hf hθ).of_le (by norm_num)
  obtain ⟨hV_cont, hV_deriv⟩ := hstep_θ hδT_α.le
  let J := Icc δ (T - cfg.lr)
  have hM1_cont : ContinuousOn (fun s ↦ ‖firstOrderMoment1 cfg f θ s‖ ^ 2) J :=
    (((contDiffOn_firstOrderMoment1 (cfg := cfg) hT_pos.le hg2.continuousOn).continuousOn.mono
      (Icc_subset_Icc hδ.le (by linarith))).norm).pow 2
  let φ : ℝ → ℝ := fun s ↦
    ‖firstOrderMoment1 cfg f θ (projIcc δ (T - cfg.lr) hδT_α.le s)‖ ^ 2
  have hφ_c : Continuous φ :=
    (continuousOn_iff_continuous_domRestrict.mp hM1_cont).comp continuous_projIcc
  have hI_eq : ∀ u ∈ J, ∫ s in δ..u, ‖firstOrderMoment1 cfg f θ s‖ ^ 2 = ∫ s in δ..u, φ s :=
    fun u hu ↦ intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hu.1] at hs
      simp [φ, projIcc_of_mem hδT_α.le ⟨hs.1, hs.2.trans hu.2⟩]
  let W : ℝ → ℝ := fun u ↦ adamLyapunov cfg f fStar θ u +
    c₀ * (∫ s in δ..u, φ s) - C₀ * adamRho cfg * (u - δ)
  have hprim_d : ∀ u : ℝ, HasDerivAt (fun x ↦ ∫ s in δ..x, φ s) (φ u) u := fun u ↦
    (hφ_c.integral_hasStrictDerivAt δ u).hasDerivAt
  have hW_cont : ContinuousOn W J :=
    (hV_cont.add ((continuous_const.mul
      (Differentiable.continuous fun u ↦ (hprim_d u).differentiableAt)).continuousOn)).sub
      (by fun_prop : Continuous fun u : ℝ ↦ C₀ * adamRho cfg * (u - δ)).continuousOn
  have hW_deriv : ∀ u ∈ Ioo δ (T - cfg.lr), ∃ d, HasDerivAt W d u ∧ d ≤ 0 := fun u hu ↦ by
    have huJ : u ∈ J := Ioo_subset_Icc_self hu
    obtain ⟨v', hv', hv'_le⟩ := hV_deriv u huJ
    have hVd := hasDerivAt_of_hasDerivWithinAt_Icc hv' hu
    have hId : HasDerivAt (fun x ↦ ∫ s in δ..x, φ s) (‖firstOrderMoment1 cfg f θ u‖ ^ 2) u := by
      simpa [φ, projIcc_of_mem hδT_α.le huJ] using hprim_d u
    have hlin : HasDerivAt (fun x ↦ C₀ * adamRho cfg * (x - δ)) (C₀ * adamRho cfg) u := by
      simpa using ((hasDerivAt_id' u).sub_const δ).const_mul (C₀ * adamRho cfg)
    refine ⟨v' + c₀ * ‖firstOrderMoment1 cfg f θ u‖ ^ 2 - C₀ * adamRho cfg,
      (hVd.fun_add (hId.const_mul c₀)).fun_sub hlin, ?_⟩
    rw [derivWithin_Icc_eq_deriv_of_mem_Icc hδ hα_pos huJ] at hv'_le
    have hinner : ⟪gradient f (θ u), deriv θ u - firstOrderDrift cfg f θ u⟫ ≤
        C₀ * adamRho cfg := by
      have hcs := (real_inner_le_norm (gradient f (θ u))
        (deriv θ u - firstOrderDrift cfg f θ u)).trans
        (mul_le_mul (hG_path u ⟨hδ.le.trans huJ.1, by linarith [huJ.2]⟩)
          (hres u huJ) (norm_nonneg _) hG₀_nn)
      have hρ_pos : 0 < adamRho cfg := hα_pos.trans_le (lr_le_adamRho cfg)
      have hC0_eq : C₀ * adamRho cfg = G₀ * (C_R * adamRho cfg) + adamRho cfg := by
        dsimp only [C₀]; ring
      linarith
    linarith
  have hanti : AntitoneOn W J := antitoneOn_Icc_of_deriv_nonpos hW_cont hW_deriv
  have hWle := hanti ⟨le_rfl, hδT_α.le⟩ ⟨hδT_α.le, le_rfl⟩ hδT_α.le
  dsimp only [W] at hWle
  rw [intervalIntegral.integral_same, mul_zero, add_zero, sub_self, mul_zero, sub_zero,
    ← hI_eq (T - cfg.lr) ⟨hδT_α.le, le_rfl⟩] at hWle
  have h1 : adamLyapunov cfg f fStar θ (T - cfg.lr) - adamLyapunov cfg f fStar θ δ ≤
      -c₀ * (∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2) +
        C₀ * adamRho cfg * (T - cfg.lr - δ) := by linarith
  refine ⟨h1, ?_⟩
  have hV_end : 0 ≤ adamLyapunov cfg f fStar θ (T - cfg.lr) :=
    adamLyapunov_nonneg hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hδT_α.le
      (objectiveGap_nonneg_of_mem_sublevelSet hf.continuous hK
        (hsub (T - cfg.lr) ⟨by linarith, by linarith⟩))
  have hlen : 0 < T - cfg.lr - δ := sub_pos.mpr hδT_α
  have hint_le : c₀ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ≤
      adamLyapunov cfg f fStar θ δ + C₀ * adamRho cfg * (T - cfg.lr - δ) := by linarith
  have hdiv := div_le_div_of_nonneg_right hint_le (mul_pos hc₀ hlen).le
  have hlhs : (c₀ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2) /
      (c₀ * (T - cfg.lr - δ)) =
      (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 := by
    field_simp [hc₀.ne', hlen.ne']
  have hrhs : (adamLyapunov cfg f fStar θ δ + C₀ * adamRho cfg * (T - cfg.lr - δ)) /
      (c₀ * (T - cfg.lr - δ)) =
      adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg := by
    field_simp [hc₀.ne', hlen.ne']
  linarith

private lemma pl_convergence_at_threshold {d : ℕ}
    {β₁ β₂ ε δ T G₀ α₀ c₀ μ_PL G₂ C_R α t : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d)) (hf : ContDiff ℝ 4 f)
    (hG₀_nn : 0 ≤ G₀) (hG₀ : ∀ θ ∈ sublevelSet f θ₀, ‖gradient f θ‖ ≤ G₀)
    (hα₀_mem : α₀ ∈ Ioo 0 (min δ (T - δ))) (hc₀ : 0 < c₀) (hCR_pos : 0 < C_R)
    (hpl : IsPolyakLojasiewiczOn (sublevelSet f θ₀) μ_PL (sublevelMin f θ₀) f)
    (hα : α ∈ Ioc 0 α₀) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hθ : ContDiffOn ℝ 3 θ (Icc 0 T)) (hsub : ∀ s ∈ Icc 0 T, θ s ∈ sublevelSet f θ₀)
    (hG₂ : ∀ s ∈ Icc 0 T, ‖iteratedDerivWithin 2 (gradient f ∘ θ) (Icc 0 T) s‖ ≤ G₂)
    (hstep_θ : let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      δ ≤ T - cfg.lr →
      ContinuousOn (adamLyapunov cfg f (sublevelMin f θ₀) θ) (Icc δ (T - cfg.lr)) ∧
        ∀ s ∈ Icc δ (T - cfg.lr), ∃ v' : ℝ,
          HasDerivWithinAt (adamLyapunov cfg f (sublevelMin f θ₀) θ) v' (Icc δ (T - cfg.lr)) s ∧
            v' ≤ -c₀ * ‖firstOrderMoment1 cfg f θ s‖ ^ 2 +
              ⟪gradient f (θ s), derivWithin θ (Icc 0 T) s - firstOrderDrift cfg f θ s⟫)
    (hres : let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∀ s ∈ Icc δ (T - cfg.lr), ‖deriv θ s - firstOrderDrift cfg f θ s‖ ≤ C_R * adamRho cfg)
    (ht : t ∈ Icc δ (T - α)) :
    let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
    let fStar := sublevelMin f θ₀
    let μ_max := (1 - β₁)⁻¹ / (ε * sqrt (1 - β₂))
    let K₁ := 1 / μ_PL + μ_max * α₀ / (2 * (1 - β₁))
    let ω := c₀ / (2 * K₁)
    let C_trρ := (G₀ / δ + (4 * G₀ / T + max G₂ 0 * T / 4)) / (1 - β₁)
    let B_coeff := (c₀ / (2 * K₁ * μ_PL)) * C_trρ ^ 2 + C_R ^ 2 / (2 * c₀) + C_R * C_trρ
    objectiveGap f fStar θ t ≤
      adamLyapunov cfg f fStar θ δ * exp (-ω * (t - δ)) + (B_coeff / ω) * (adamRho cfg) ^ 2 := by
  have hT_pos : 0 < T := hδ.trans hδT
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hα₀_Ioo : α₀ ∈ Ioo 0 δ := ⟨hα₀_mem.1, hα₀_mem.2.trans_le (min_le_left _ _)⟩
  set cfg : AdamParams := ⟨α, β₁, β₂, ε⟩; set fStar := sublevelMin f θ₀
  set μ_max := (1 - β₁)⁻¹ / (ε * sqrt (1 - β₂)); have hμ_max : 0 < μ_max := by positivity
  obtain ⟨hμPL, hpl_ineq⟩ := isPolyakLojasiewiczOn_iff.mp hpl
  let K_V := μ_max * α₀ / (2 * (1 - β₁)); have hKV : 0 < K_V := by have := hα₀_mem.1; positivity
  set K₁ := 1 / μ_PL + K_V; have hK₁ : 0 < K₁ := by positivity
  set ω := c₀ / (2 * K₁); have hω : 0 < ω := by positivity
  let dG := 4 * G₀ / T + max G₂ 0 * T / 4
  have hdG_nn : 0 ≤ dG := by have : 0 ≤ max G₂ 0 := le_max_right _ _; positivity
  let C_tr := G₀ / δ + dG; set C_trρ := C_tr / (1 - β₁)
  have hCtrρ_nn : 0 ≤ C_trρ := by positivity
  set B_coeff := (c₀ / (2 * K₁ * μ_PL)) * C_trρ ^ 2 + C_R ^ 2 / (2 * c₀) + C_R * C_trρ
  have hB_pos : 0 < B_coeff := by positivity
  have hα_pos : 0 < cfg.lr := hα.1; have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀_Ioo.2.le
  have hG_path : ∀ s ∈ Icc 0 T, ‖gradient f (θ s)‖ ≤ G₀ := fun s hs ↦ hG₀ (θ s) (hsub s hs)
  have hg2 : ContDiffOn ℝ 2 (fun s ↦ gradient f (θ s)) (Icc 0 T) :=
    (contDiffOn_gradient_comp hf hθ).of_le (by norm_num)
  have hdG_bd : ∀ s ∈ Icc 0 T, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG :=
    norm_derivWithin_le_of_contDiffOn_two hT_pos hg2 hG_path
      (fun s hs ↦ (hG₂ s hs).trans (le_max_left _ _))
  obtain ⟨hV_cont, hV_deriv⟩ := hstep_θ (ht.1.trans ht.2)
  have hρ_nn : 0 ≤ adamRho cfg := hα_pos.le.trans (lr_le_adamRho cfg)
  have hV_ode : ∀ s ∈ Icc δ (T - cfg.lr), ∃ v',
      HasDerivWithinAt (adamLyapunov cfg f fStar θ) v' (Icc δ (T - cfg.lr)) s ∧
        v' ≤ -ω * adamLyapunov cfg f fStar θ s + B_coeff * (adamRho cfg) ^ 2 := fun s hs ↦ by
    obtain ⟨v', hv', hv'_le⟩ := hV_deriv s hs; refine ⟨v', hv', ?_⟩
    rw [derivWithin_Icc_eq_deriv_of_mem_Icc hδ hα_pos hs] at hv'_le
    have hs0 : s ∈ Icc 0 T := ⟨hδ.le.trans hs.1, by linarith [hs.2]⟩
    set gs := gradient f (θ s); set M₁s := firstOrderMoment1 cfg f θ s
    set es := trackingError cfg f θ s
    have htr : ‖es‖ ≤ C_trρ * adamRho cfg := by
      have h1 := norm_trackingError_le_mul_lr_div (cfg := cfg) hα_pos hβ₁₁ hδ
        (hg2.of_le (by norm_num)) (fun u hu ↦ hdG_bd u ⟨hu.1, hu.2.trans hs0.2⟩) ⟨hs.1, hs0.2⟩
      have h2 : ‖gradient f (θ 0)‖ / δ + dG ≤ C_tr :=
        add_le_add (div_le_div_of_nonneg_right (hG_path 0 ⟨le_rfl, hT_pos.le⟩) hδ.le) le_rfl
      calc ‖es‖ ≤ C_tr * (cfg.lr / (1 - β₁)) :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (div_pos hα_pos h1β₁).le)
        _ = C_trρ * cfg.lr := by dsimp only [C_trρ]; ring
        _ ≤ C_trρ * adamRho cfg := mul_le_mul_of_nonneg_left (lr_le_adamRho cfg) hCtrρ_nn
    have hgs_le : ‖gs‖ ≤ ‖M₁s‖ + ‖es‖ := by
      have : gs = M₁s + es := by dsimp only [gs, M₁s, es]; rw [trackingError_def]; abel
      rw [this]; exact norm_add_le _ _
    have hgs_sq : ‖gs‖ ^ 2 ≤ 2 * ‖M₁s‖ ^ 2 + 2 * ‖es‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg gs) hgs_le 2, sq_nonneg (‖M₁s‖ - ‖es‖)]
    have hgap_le : objectiveGap f fStar θ s ≤ (1 / μ_PL) * ‖M₁s‖ ^ 2 + (1 / μ_PL) * ‖es‖ ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right (hpl_ineq (θ s) (hsub s hs0)) hμPL.le
      rw [objectiveGap_def]; rw [mul_div_cancel_left₀ _ hμPL.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hgs_sq (by positivity : 0 ≤ 1 / (2 * μ_PL))
      have heq1 : 1 / (2 * μ_PL) * ‖gs‖ ^ 2 = (1 / 2 * ‖gs‖ ^ 2) / μ_PL := by
        field_simp [hμPL.ne']
      have heq2 : 1 / (2 * μ_PL) * (2 * ‖M₁s‖ ^ 2 + 2 * ‖es‖ ^ 2) =
          (1 / μ_PL) * ‖M₁s‖ ^ 2 + (1 / μ_PL) * ‖es‖ ^ 2 := by field_simp [hμPL.ne']
      linarith
    have hcoeff_le : effectiveStep cfg f θ s / (2 * momentRate cfg.lr cfg.beta1) ≤ K_V := by
      have hμ_le : effectiveStep cfg f θ s ≤ μ_max :=
        effectiveStep_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hs.1
      rw [show effectiveStep cfg f θ s / (2 * momentRate cfg.lr cfg.beta1) =
        effectiveStep cfg f θ s * cfg.lr / (2 * (1 - β₁)) by
          rw [momentRate_def]; dsimp only [cfg]; field_simp [hα_pos.ne', h1β₁.ne']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hμ_le hα.2 hα_pos.le hμ_max.le) (by positivity)
    have hV_le : adamLyapunov cfg f fStar θ s ≤ K₁ * ‖M₁s‖ ^ 2 + (1 / μ_PL) * ‖es‖ ^ 2 := by
      rw [adamLyapunov_def]
      have hterm := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖M₁s‖)
      dsimp only [K₁, M₁s]; linarith
    have hpert_in : ⟪gs, deriv θ s - firstOrderDrift cfg f θ s⟫ ≤
        (c₀ / 2) * ‖M₁s‖ ^ 2 + (C_R ^ 2 / (2 * c₀) + C_R * C_trρ) * (adamRho cfg) ^ 2 := by
      have hcs := (real_inner_le_norm gs (deriv θ s - firstOrderDrift cfg f θ s)).trans
        (mul_le_mul hgs_le (hres s hs) (norm_nonneg _) (by positivity))
      have hsc : 0 < sqrt c₀ := sqrt_pos.mpr hc₀
      have hyoung : ‖M₁s‖ * (C_R * adamRho cfg) ≤
          (c₀ / 2) * ‖M₁s‖ ^ 2 + (C_R ^ 2 / (2 * c₀)) * (adamRho cfg) ^ 2 := by
        have hsq : 0 ≤ (sqrt c₀ * ‖M₁s‖ - C_R * adamRho cfg / sqrt c₀) ^ 2 := sq_nonneg _
        have hexp : (sqrt c₀ * ‖M₁s‖ - C_R * adamRho cfg / sqrt c₀) ^ 2 =
            2 * ((c₀ / 2) * ‖M₁s‖ ^ 2 + (C_R ^ 2 / (2 * c₀)) * (adamRho cfg) ^ 2 -
              ‖M₁s‖ * (C_R * adamRho cfg)) := by
          rw [sub_sq, mul_pow, div_pow, sq_sqrt hc₀.le]
          have hmid : 2 * (sqrt c₀ * ‖M₁s‖) * (C_R * adamRho cfg / sqrt c₀) =
              2 * ‖M₁s‖ * (C_R * adamRho cfg) := by field_simp [hsc.ne']
          linarith [show (C_R * adamRho cfg) ^ 2 / c₀ =
            2 * ((C_R ^ 2 / (2 * c₀)) * (adamRho cfg) ^ 2) by ring]
        linarith
      have htr_term : ‖es‖ * (C_R * adamRho cfg) ≤ C_R * C_trρ * (adamRho cfg) ^ 2 :=
        (mul_le_mul_of_nonneg_right htr (mul_nonneg hCR_pos.le hρ_nn)).trans_eq (by ring)
      linarith [add_mul ‖M₁s‖ ‖es‖ (C_R * adamRho cfg)]
    have hM1_diss : -(c₀ / 2) * ‖M₁s‖ ^ 2 ≤
        -ω * adamLyapunov cfg f fStar θ s + (c₀ / (2 * K₁ * μ_PL)) * ‖es‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hV_le hω.le
      have heq1 : ω * (K₁ * ‖M₁s‖ ^ 2) = (c₀ / 2) * ‖M₁s‖ ^ 2 := by
        dsimp only [ω]; field_simp [hK₁.ne']
      have heq2 : ω * ((1 / μ_PL) * ‖es‖ ^ 2) = (c₀ / (2 * K₁ * μ_PL)) * ‖es‖ ^ 2 := by
        dsimp only [ω]; field_simp [hK₁.ne', hμPL.ne']
      linarith
    have hes_sq : ‖es‖ ^ 2 ≤ C_trρ ^ 2 * (adamRho cfg) ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg es) htr 2
    have hes_scaled := mul_le_mul_of_nonneg_left hes_sq (by positivity : 0 ≤ c₀ / (2 * K₁ * μ_PL))
    dsimp only [B_coeff]; linarith
  have hV_decay := exp_decay_of_hasDerivWithinAt_le hω
    (mul_nonneg hB_pos.le (sq_nonneg _)) hV_cont hV_ode ht
  exact (adamLyapunov_ge_objectiveGap (f := f) (fStar := fStar) (θ := θ)
    hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ ht.1).trans (hV_decay.trans_eq (by ring))

private lemma strongConvex_param_bound_at_threshold {d : ℕ}
    {β₁ β₂ ε δ T G₀ α₀ μ ω C_PL V_max α t : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T) (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ θStar : EuclideanSpace ℝ (Fin d))
    (hG₀_nn : 0 ≤ G₀) (hG₀ : ∀ θ ∈ sublevelSet f θ₀, ‖gradient f θ‖ ≤ G₀)
    (hα₀_mem : α₀ ∈ Ioo 0 (min δ (T - δ)))
    (hV_max_eq : V_max = (f θ₀ - sublevelMin f θ₀) +
      (((1 - β₁)⁻¹ / (ε * sqrt (1 - β₂))) * α₀ / (2 * (1 - β₁))) * G₀ ^ 2 + 1)
    (hV_max_pos : 0 < V_max) (hC_pos : 0 < C_PL)
    (hα : α ∈ Ioc 0 α₀) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hsub : ∀ s ∈ Icc 0 T, θ s ∈ sublevelSet f θ₀)
    (hq : (μ / 2) * ‖θ t - θStar‖ ^ 2 ≤ f (θ t) - sublevelMin f θ₀)
    (hphi : let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      objectiveGap f (sublevelMin f θ₀) θ t ≤
        adamLyapunov cfg f (sublevelMin f θ₀) θ δ * exp (-ω * (t - δ)) +
          C_PL * (adamRho cfg) ^ 2) :
    let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
    ‖θ t - θStar‖ ≤
      sqrt (2 * V_max / μ) * exp (-ω * (t - δ) / 2) + sqrt (2 * C_PL / μ) * adamRho cfg := by
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  have hα₀_Ioo : α₀ ∈ Ioo 0 δ := ⟨hα₀_mem.1, hα₀_mem.2.trans_le (min_le_left _ _)⟩
  let μ_max := (1 - β₁)⁻¹ / (ε * sqrt (1 - β₂)); have hμ_max : 0 < μ_max := by positivity
  set cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
  have hα_pos : 0 < cfg.lr := hα.1; have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀_Ioo.2.le
  have hVδ_le : adamLyapunov cfg f (sublevelMin f θ₀) θ δ ≤ V_max := by
    rw [adamLyapunov_def, objectiveGap_def, hV_max_eq]
    have hgap_δ : f (θ δ) - sublevelMin f θ₀ ≤ f θ₀ - sublevelMin f θ₀ :=
      sub_le_sub_right ((mem_sublevelSet_iff _ _ _).mp (hsub δ ⟨hδ.le, hδT.le⟩)) _
    have hμ_le : effectiveStep cfg f θ δ ≤ μ_max :=
      effectiveStep_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ le_rfl
    have hcoeff_le : effectiveStep cfg f θ δ / (2 * momentRate cfg.lr cfg.beta1) ≤
        μ_max * α₀ / (2 * (1 - β₁)) := by
      rw [show effectiveStep cfg f θ δ / (2 * momentRate cfg.lr cfg.beta1) =
        effectiveStep cfg f θ δ * cfg.lr / (2 * (1 - β₁)) by
          rw [momentRate_def]; dsimp only [cfg]; field_simp [hα_pos.ne', h1β₁.ne']]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hμ_le hα.2 hα_pos.le hμ_max.le) (by positivity)
    have hM1_le : ‖firstOrderMoment1 cfg f θ δ‖ ≤ G₀ :=
      norm_firstOrderMoment1_le hα_pos hβ₁₁ hδ.le hG₀_nn
        (fun s hs ↦ hG₀ (θ s) (hsub s ⟨hs.1, hs.2.trans hδT.le⟩))
    have hterm_le := mul_le_mul hcoeff_le (pow_le_pow_left₀ (norm_nonneg _) hM1_le 2)
      (sq_nonneg _) (by have := hα₀_mem.1; positivity)
    dsimp only [μ_max] at hterm_le; linarith
  have hnorm_sq : ‖θ t - θStar‖ ^ 2 ≤
      (2 * V_max / μ) * exp (-ω * (t - δ)) + (2 * C_PL / μ) * (adamRho cfg) ^ 2 := by
    have hphi_le : f (θ t) - sublevelMin f θ₀ ≤
        V_max * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2 :=
      hphi.trans (add_le_add (mul_le_mul_of_nonneg_right hVδ_le (exp_nonneg _)) le_rfl)
    have hmul := mul_le_mul_of_nonneg_left (hq.trans hphi_le) (by positivity : 0 ≤ 2 / μ)
    have hlhs : 2 / μ * (μ / 2 * ‖θ t - θStar‖ ^ 2) = ‖θ t - θStar‖ ^ 2 := by field_simp [hμ.ne']
    linarith [show 2 / μ * (V_max * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2) =
      (2 * V_max / μ) * exp (-ω * (t - δ)) + (2 * C_PL / μ) * (adamRho cfg) ^ 2 by ring]
  have hsqrt_subadd : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → sqrt (a + b) ≤ sqrt a + sqrt b :=
    fun {a b} ha hb ↦ by
      rw [← sqrt_sq (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
      refine sqrt_le_sqrt ?_; rw [add_sq, sq_sqrt ha, sq_sqrt hb]
      linarith [mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]
  have hsqrt_le := (sqrt_le_sqrt hnorm_sq).trans (hsqrt_subadd (by positivity) (by positivity))
  rw [sqrt_sq (norm_nonneg _), sqrt_mul (by positivity), sqrt_mul (by positivity),
    sqrt_sq (hα_pos.le.trans (lr_le_adamRho cfg)), ← exp_half] at hsqrt_le
  simpa only [show -ω * (t - δ) / 2 = -(ω * (t - δ)) / 2 by ring] using hsqrt_le

private lemma kl_convergence_at_threshold {d : ℕ}
    {β₁ β₂ ε δ T G₀ α₀ σ C_glob G₂ C_R α t : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀))
    (hG₀_nn : 0 ≤ G₀) (hG₀ : ∀ θ ∈ sublevelSet f θ₀, ‖gradient f θ‖ ≤ G₀)
    (hα₀_Ioo : α₀ ∈ Ioo 0 δ) (hσ : σ ∈ Ioo 0 1) (hCglob : 0 < C_glob)
    (hkl_glob : ∀ θ ∈ sublevelSet f θ₀, C_glob * (f θ - sublevelMin f θ₀) ^ σ ≤ ‖gradient f θ‖)
    (hCR_pos : 0 < C_R) (hα : α ∈ Ioc 0 α₀) (θ : ℝ → EuclideanSpace ℝ (Fin d))
    (hθ : ContDiffOn ℝ 3 θ (Icc 0 T)) (hsub : ∀ s ∈ Icc 0 T, θ s ∈ sublevelSet f θ₀)
    (hG₂ : ∀ s ∈ Icc 0 T, ‖iteratedDerivWithin 2 (gradient f ∘ θ) (Icc 0 T) s‖ ≤ G₂)
    (hres : let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
      ∀ s ∈ Icc δ (T - cfg.lr), ‖deriv θ s - firstOrderDrift cfg f θ s‖ ≤ C_R * adamRho cfg)
    (ht : t ∈ Icc δ (T - α)) :
    let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
    let fStar := sublevelMin f θ₀
    let μ_min := sqrt (1 - β₂) / (G₀ + ε)
    let μ_max := (1 - β₁)⁻¹ / (ε * sqrt (1 - β₂))
    let k₁ := (μ_min / 2) * C_glob ^ 2
    let k₂ := (μ_max / 2) * (G₀ / δ + (4 * G₀ / T + max G₂ 0 * T / 4)) ^ 2 + G₀ * C_R + 1
    objectiveGap f fStar θ t ≤ klDecayRate σ (f θ₀ - fStar) k₁ (t - δ) +
      (2 * k₂ / k₁) ^ (1 / (2 * σ)) * (adamRho cfg) ^ (1 / (2 * σ)) := by
  have hT_pos : 0 < T := hδ.trans hδT
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  set μ_min := sqrt (1 - β₂) / (G₀ + ε)
  have hμ_min : 0 < μ_min := div_pos (sqrt_pos.mpr h1β₂) (by linarith)
  set μ_max := (1 - β₁)⁻¹ / (ε * sqrt (1 - β₂)); have hμ_max : 0 < μ_max := by positivity
  set k₁ := (μ_min / 2) * C_glob ^ 2; have hk₁ : 0 < k₁ := by positivity
  let dG := 4 * G₀ / T + max G₂ 0 * T / 4
  have hdG_nn : 0 ≤ dG := by have : 0 ≤ max G₂ 0 := le_max_right _ _; positivity
  let C_tr := G₀ / δ + dG; set k₂ := (μ_max / 2) * C_tr ^ 2 + G₀ * C_R + 1
  have hk₂ : 0 < k₂ := by positivity
  set cfg : AdamParams := ⟨α, β₁, β₂, ε⟩; set fStar := sublevelMin f θ₀
  have hα_pos : 0 < cfg.lr := hα.1; have hαδ : cfg.lr ≤ δ := hα.2.trans hα₀_Ioo.2.le
  have hρ_pos : 0 < adamRho cfg := hα_pos.trans_le (lr_le_adamRho cfg)
  have hG_path : ∀ s ∈ Icc 0 T, ‖gradient f (θ s)‖ ≤ G₀ := fun s hs ↦ hG₀ (θ s) (hsub s hs)
  have hg2 : ContDiffOn ℝ 2 (fun s ↦ gradient f (θ s)) (Icc 0 T) :=
    (contDiffOn_gradient_comp hf hθ).of_le (by norm_num)
  have hdG_bd : ∀ s ∈ Icc 0 T, ‖derivWithin (fun u ↦ gradient f (θ u)) (Icc 0 T) s‖ ≤ dG :=
    norm_derivWithin_le_of_contDiffOn_two hT_pos hg2 hG_path
      (fun s hs ↦ (hG₂ s hs).trans (le_max_left _ _))
  let J := Icc δ (T - cfg.lr)
  have hJ_sub : J ⊆ Icc 0 T := Icc_subset_Icc hδ.le (by linarith)
  have hΦ_cont : ContinuousOn (objectiveGap f fStar θ) J := by
    rw [funext (objectiveGap_def f fStar θ)]
    exact (hf.continuous.comp_continuousOn (hθ.continuousOn.mono hJ_sub)).sub continuousOn_const
  have hΦ_bd : ∀ s ∈ J, 0 ≤ objectiveGap f fStar θ s ∧
      objectiveGap f fStar θ s ≤ f θ₀ - fStar := fun s hs ↦
    ⟨objectiveGap_nonneg_of_mem_sublevelSet hf.continuous hK (hsub s (hJ_sub hs)),
      sub_le_sub_right ((mem_sublevelSet_iff _ _ _).mp (hsub s (hJ_sub hs))) _⟩
  have hΦ_ode : ∀ s ∈ J, ∃ v', HasDerivWithinAt (objectiveGap f fStar θ) v' J s ∧
      v' ≤ -k₁ * (objectiveGap f fStar θ s) ^ (2 * σ) + k₂ * adamRho cfg := fun s hs ↦ by
    have hs0 : s ∈ Icc 0 T := hJ_sub hs
    have hθd : HasDerivWithinAt θ (deriv θ s) J s := by
      have hd := ((hθ.of_le (by norm_num)).differentiableOn one_ne_zero s hs0).hasDerivWithinAt
      rw [derivWithin_Icc_eq_deriv_of_mem_Icc hδ hα_pos hs] at hd
      exact hd.mono hJ_sub
    have hgapd : HasDerivWithinAt (objectiveGap f fStar θ) ⟪gradient f (θ s), deriv θ s⟫ J s := by
      have hc := (hf.differentiable (by norm_num) (θ s)).hasFDerivAt.comp_hasDerivWithinAt s hθd
      rw [← inner_gradient_left] at hc
      exact (hc.sub_const fStar).congr (fun u _ ↦ (objectiveGap_def f fStar θ u).symm)
        (objectiveGap_def f fStar θ s).symm
    refine ⟨⟪gradient f (θ s), deriv θ s⟫, hgapd, ?_⟩
    set gs := gradient f (θ s); set M₁s := firstOrderMoment1 cfg f θ s
    set es := trackingError cfg f θ s; set μs := effectiveStep cfg f θ s
    have hdecomp : ⟪gs, deriv θ s⟫ =
        -μs * ⟪gs, M₁s⟫ + ⟪gs, deriv θ s - firstOrderDrift cfg f θ s⟫ := by
      have hfd : ⟪gs, firstOrderDrift cfg f θ s⟫ = -μs * ⟪gs, M₁s⟫ := by
        rw [firstOrderDrift_def, inner_neg_right, real_inner_smul_right]; ring
      linarith [inner_sub_right (𝕜 := ℝ) gs (deriv θ s) (firstOrderDrift cfg f θ s)]
    rw [hdecomp]
    have hpolar : ⟪gs, M₁s⟫ ≥ (1 / 2) * ‖gs‖ ^ 2 - (1 / 2) * ‖es‖ ^ 2 := by
      have heq_m : M₁s = gs - es := by dsimp only [gs, M₁s, es]; rw [trackingError_def]; abel
      have hsq : ‖M₁s‖ ^ 2 = ‖gs‖ ^ 2 - 2 * ⟪gs, es⟫ + ‖es‖ ^ 2 := by rw [heq_m, norm_sub_sq_real]
      have hin : ⟪gs, M₁s⟫ = ‖gs‖ ^ 2 - ⟪gs, es⟫ := by
        rw [heq_m, inner_sub_right, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖M₁s‖]
    have hμ_lo : μ_min ≤ μs := effectiveStep_ge hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hs.1 hG₀_nn
      fun u hu ↦ hG_path u ⟨hu.1, hu.2.trans hs0.2⟩
    have hμ_hi : μs ≤ μ_max := effectiveStep_le hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hα_pos hαδ hs.1
    have hfirst : -μs * ⟪gs, M₁s⟫ ≤ -(μ_min / 2) * ‖gs‖ ^ 2 + (μ_max / 2) * ‖es‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hpolar (hμ_min.trans_le hμ_lo).le
      have h2 := mul_le_mul_of_nonneg_right hμ_lo (sq_nonneg ‖gs‖)
      have h3 := mul_le_mul_of_nonneg_right hμ_hi (sq_nonneg ‖es‖)
      linarith [show μs * ((1 / 2) * ‖gs‖ ^ 2 - (1 / 2) * ‖es‖ ^ 2) =
        (μs / 2) * ‖gs‖ ^ 2 - (μs / 2) * ‖es‖ ^ 2 by ring]
    have htr_sq : ‖es‖ ^ 2 ≤ C_tr ^ 2 * adamRho cfg := by
      have h1 := norm_trackingError_le_mul_lr_div (cfg := cfg) hα_pos hβ₁₁ hδ
        (hg2.of_le (by norm_num)) (fun u hu ↦ hdG_bd u ⟨hu.1, hu.2.trans hs0.2⟩) ⟨hs.1, hs0.2⟩
      have h2 : ‖gradient f (θ 0)‖ / δ + dG ≤ C_tr :=
        add_le_add (div_le_div_of_nonneg_right (hG_path 0 ⟨le_rfl, hT_pos.le⟩) hδ.le) le_rfl
      have h3 : ‖es‖ ≤ C_tr * (cfg.lr / (1 - β₁)) :=
        h1.trans (mul_le_mul_of_nonneg_right h2 (div_pos hα_pos h1β₁).le)
      have hsq := pow_le_pow_left₀ (norm_nonneg es) h3 2; rw [mul_pow] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_left (beta1_term_le_adamRho cfg) (sq_nonneg C_tr))
    have hkl_sq : C_glob ^ 2 * (objectiveGap f fStar θ s) ^ (2 * σ) ≤ ‖gs‖ ^ 2 := by
      have hkl_s := hkl_glob (θ s) (hsub s hs0)
      rw [← objectiveGap_def f fStar θ s] at hkl_s
      have hΦ_nn : 0 ≤ objectiveGap f fStar θ s := (hΦ_bd s hs).1
      have hsq := pow_le_pow_left₀ (mul_nonneg hCglob.le (rpow_nonneg hΦ_nn σ)) hkl_s 2
      rwa [mul_pow, ← rpow_natCast ((objectiveGap f fStar θ s) ^ σ) 2, ← rpow_mul hΦ_nn,
        Nat.cast_ofNat, mul_comm σ 2] at hsq
    have hpert_s : ⟪gs, deriv θ s - firstOrderDrift cfg f θ s⟫ ≤ G₀ * C_R * adamRho cfg :=
      ((real_inner_le_norm gs (deriv θ s - firstOrderDrift cfg f θ s)).trans
        (mul_le_mul (hG_path s hs0) (hres s hs) (norm_nonneg _) hG₀_nn)).trans_eq (by ring)
    have h1_bound : -(μ_min / 2) * ‖gs‖ ^ 2 ≤ -k₁ * (objectiveGap f fStar θ s) ^ (2 * σ) := by
      have := mul_le_mul_of_nonneg_left hkl_sq (half_pos hμ_min).le; dsimp only [k₁]; linarith
    have h2_bound := mul_le_mul_of_nonneg_left htr_sq (half_pos hμ_max).le
    have hk2_eq : k₂ * adamRho cfg =
        (μ_max / 2) * C_tr ^ 2 * adamRho cfg + G₀ * C_R * adamRho cfg + adamRho cfg := by
      dsimp only [k₂]; ring
    linarith
  exact kl_barrier_comparison hσ hk₁ hk₂ hρ_pos hΦ_cont hΦ_bd hΦ_ode ht

/-- Unified stability and convergence of the second-order nonlocal Adam flow: under `0 ≤ β₁ < 1`,
`0 ≤ β₂ < 1`, `β₁ ≤ √β₂`, `0 < ε`, `0 < δ < T`, `C^4` objective smoothness, and compactness of
`sublevelSet f θ₀`, there exist a single step-size threshold `α₀ ∈ Ioo 0 (min δ (T - δ))` and
dissipation constant `c₀ > 0` depending only on `(β₁, β₂, ε, δ, T, f, θ₀)` simultaneously yielding:
1. Basic Lyapunov dissipation and averaged squared-moment control on `[δ, T - α]`.
2. Under a sublevel Polyak–Łojasiewicz inequality, exponential decay of the objective gap to an
   `O(ρ^2)` plateau; under `μ`-strong convexity on `sublevelSet f θ₀`, existence and uniqueness of
   `θStar` and exponential decay of `‖θ(t) - θStar‖` to an `O(ρ)` neighborhood.
3. Under a sublevel Kurdyka–Łojasiewicz inequality with exponent `σ ∈ (0, 1)`, decay of the
   objective gap governed by `klDecayRate` up to an `O(ρ^(1 / (2σ)))` plateau. -/
theorem robust_inertial_adam_stability {d : ℕ} {β₁ β₂ ε δ T : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀)) :
    let I₀ := Icc 0 T; let S₀ := sublevelSet f θ₀; let fStar := sublevelMin f θ₀
    ∃ α₀ ∈ Ioo 0 (min δ (T - δ)), ∃ c₀ > 0,
      (∀ (G₂ R₂ C_T : ℝ), ∃ C₀ > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
        let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
        (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
        (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
        (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
        SolvesInertialAdamOn cfg f θ J → adamLyapunov cfg f fStar θ (T - cfg.lr) -
            adamLyapunov cfg f fStar θ δ ≤
              -c₀ * (∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2) +
                C₀ * adamRho cfg * (T - cfg.lr - δ) ∧
          (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ≤
            adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg) ∧
      (∀ {μ_PL : ℝ}, IsPolyakLojasiewiczOn S₀ μ_PL fStar f → ∃ ω > 0,
        ∀ (G₂ R₂ C_T : ℝ), ∃ C_PL > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
          let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
          (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
          (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
          (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
          SolvesInertialAdamOn cfg f θ J → ∀ t ∈ J, objectiveGap f fStar θ t ≤
            adamLyapunov cfg f fStar θ δ * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2) ∧
      (∀ {μ : ℝ}, 0 < μ → StrongConvexOn S₀ μ f →
        ∃ θStar ∈ S₀, IsMinOn f S₀ θStar ∧ (∀ y ∈ S₀, IsMinOn f S₀ y → y = θStar) ∧
          ∃ ω > 0, ∀ (G₂ R₂ C_T : ℝ), ∃ C_PL > 0, ∃ C'' > 0,
            ∃ C' > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
              let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d),
              ContDiffOn ℝ 3 θ I₀ → (∀ t ∈ I₀, θ t ∈ S₀) →
              (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
              (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
              (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
              SolvesInertialAdamOn cfg f θ J → ∀ t ∈ J,
                objectiveGap f fStar θ t ≤
                    adamLyapunov cfg f fStar θ δ * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2 ∧
                  ‖θ t - θStar‖ ≤ C'' * exp (-ω * (t - δ) / 2) + C' * adamRho cfg) ∧
      (∀ {σ : ℝ}, IsKurdykaLojasiewiczOn S₀ σ fStar f → ∃ k₁ > 0,
        ∀ (G₂ R₂ C_T : ℝ), ∃ C_KL > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
          let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
          (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
          (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
          (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
          SolvesInertialAdamOn cfg f θ J → ∀ s ∈ J, objectiveGap f fStar θ s ≤
            klDecayRate σ (f θ₀ - fStar) k₁ (s - δ) + C_KL * (adamRho cfg) ^ (1 / (2 * σ))) := by
  have hT_pos : 0 < T := hδ.trans hδT
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁₁; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂₁
  obtain ⟨G₀, hG₀_nn, hG₀⟩ := exists_max_norm_gradient_sublevel (hf.of_le (by norm_num)) hK
  obtain ⟨α₀_s, hα₀_s, c₀, hc₀, hstep_raw⟩ :=
    exists_lyapunov_dissipation_step (d := d) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hG₀_nn
  let α₀ := min α₀_s ((T - δ) / 2)
  have hα₀_mem : α₀ ∈ Ioo 0 (min δ (T - δ)) :=
    ⟨lt_min hα₀_s.1 (half_pos (sub_pos.mpr hδT)),
      lt_min ((min_le_left _ _).trans_lt hα₀_s.2)
        ((min_le_right _ _).trans_lt (half_lt_self (sub_pos.mpr hδT)))⟩
  have hα₀_Ioo : α₀ ∈ Ioo 0 δ := ⟨hα₀_mem.1, hα₀_mem.2.trans_le (min_le_left _ _)⟩
  let μ_min := sqrt (1 - β₂) / (G₀ + ε)
  have hμ_min : 0 < μ_min := div_pos (sqrt_pos.mpr h1β₂) (by linarith)
  let μ_max := (1 - β₁)⁻¹ / (ε * sqrt (1 - β₂)); have hμ_max : 0 < μ_max := by positivity
  refine ⟨α₀, hα₀_mem, c₀, hc₀, fun G₂ R₂ C_T ↦ ?_, fun {μ_PL} hpl ↦ ?_,
    fun {μ} hμ hsc ↦ ?_, fun {σ} hkl ↦ ?_⟩
  · obtain ⟨C_R, _, hpert⟩ := norm_deriv_sub_firstOrderDrift_le (d := d)
      (G₀ := G₀) (G₂ := G₂) (R₂ := R₂) (C_T := C_T) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT hα₀_Ioo
    refine ⟨G₀ * C_R + 1, by positivity, fun α hα θ hθ hsub hG₂ hR₂ hv2 hddθ hsol ↦
      basic_dissipation_at_threshold hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT f θ₀ hf hK hG₀_nn hG₀
        hα₀_mem hc₀ hα θ hθ hsub
        (fun hle ↦ hstep_raw α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ f (sublevelMin f θ₀) θ
          (hf.of_le (by norm_num)) (hθ.of_le (by norm_num))
          (fun s hs ↦ hG₀ (θ s) (hsub s hs)) hle)
        (hpert α hα f θ ((contDiffOn_gradient_comp hf hθ).of_le (by norm_num))
          ((contDiffOn_norm_gradient_sq_comp hf hθ).of_le (by norm_num))
          (fun s hs ↦ hG₀ (θ s) (hsub s hs)) hG₂ hR₂ hv2 hddθ hsol)⟩
  · have hμPL : 0 < μ_PL := (isPolyakLojasiewiczOn_iff.mp hpl).1
    let K₁ := 1 / μ_PL + μ_max * α₀ / (2 * (1 - β₁))
    have hK₁ : 0 < K₁ := by have := hα₀_mem.1; positivity
    let ω := c₀ / (2 * K₁); have hω : 0 < ω := by positivity
    refine ⟨ω, hω, fun G₂ R₂ C_T ↦ ?_⟩
    obtain ⟨C_R, hCR_pos, hpert⟩ := norm_deriv_sub_firstOrderDrift_le (d := d)
      (G₀ := G₀) (G₂ := G₂) (R₂ := R₂) (C_T := C_T) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT hα₀_Ioo
    let C_trρ := (G₀ / δ + (4 * G₀ / T + max G₂ 0 * T / 4)) / (1 - β₁)
    have hCtrρ_nn : 0 ≤ C_trρ := by have : 0 ≤ max G₂ 0 := le_max_right _ _; positivity
    let B_coeff := (c₀ / (2 * K₁ * μ_PL)) * C_trρ ^ 2 + C_R ^ 2 / (2 * c₀) + C_R * C_trρ
    exact ⟨B_coeff / ω, div_pos (by positivity) hω,
      fun α hα θ hθ hsub hG₂ hR₂ hv2 hddθ hsol t ht ↦
        pl_convergence_at_threshold hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT f θ₀ hf hG₀_nn hG₀ hα₀_mem hc₀
          hCR_pos hpl hα θ hθ hsub hG₂
          (fun hle ↦ hstep_raw α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ f (sublevelMin f θ₀) θ
            (hf.of_le (by norm_num)) (hθ.of_le (by norm_num))
            (fun s hs ↦ hG₀ (θ s) (hsub s hs)) hle)
          (hpert α hα f θ ((contDiffOn_gradient_comp hf hθ).of_le (by norm_num))
            ((contDiffOn_norm_gradient_sq_comp hf hθ).of_le (by norm_num))
            (fun s hs ↦ hG₀ (θ s) (hsub s hs)) hG₂ hR₂ hv2 hddθ hsol) ht⟩
  · obtain ⟨⟨θStar, ⟨hmem, hmin⟩, huniq⟩, hquad, hpl⟩ :=
      existsUnique_min_of_strongConvexOn_sublevelSet (hf.of_le (by norm_num)) hK hμ hsc
    have hμPL : 0 < μ := (isPolyakLojasiewiczOn_iff.mp hpl).1
    let K₁ := 1 / μ + μ_max * α₀ / (2 * (1 - β₁))
    have hK₁ : 0 < K₁ := by have := hα₀_mem.1; positivity
    let ω := c₀ / (2 * K₁); have hω : 0 < ω := by positivity
    let V_max := (f θ₀ - sublevelMin f θ₀) + (μ_max * α₀ / (2 * (1 - β₁))) * G₀ ^ 2 + 1
    have hV_max_pos : 0 < V_max := by
      have hgap0 : 0 ≤ f θ₀ - sublevelMin f θ₀ :=
        sub_nonneg.mpr (sublevelMin_le_of_mem_sublevelSet hf.continuous hK
          (self_mem_sublevelSet f θ₀))
      have := hα₀_mem.1; positivity
    refine ⟨θStar, hmem, hmin, fun y hy hymin ↦ huniq y ⟨hy, hymin⟩, ω, hω, fun G₂ R₂ C_T ↦ ?_⟩
    obtain ⟨C_R, hCR_pos, hpert⟩ := norm_deriv_sub_firstOrderDrift_le (d := d)
      (G₀ := G₀) (G₂ := G₂) (R₂ := R₂) (C_T := C_T) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT hα₀_Ioo
    let C_trρ := (G₀ / δ + (4 * G₀ / T + max G₂ 0 * T / 4)) / (1 - β₁)
    have hCtrρ_nn : 0 ≤ C_trρ := by have : 0 ≤ max G₂ 0 := le_max_right _ _; positivity
    let C_PL := ((c₀ / (2 * K₁ * μ)) * C_trρ ^ 2 + C_R ^ 2 / (2 * c₀) + C_R * C_trρ) / ω
    have hCPL_pos : 0 < C_PL := div_pos (by positivity) hω
    refine ⟨C_PL, hCPL_pos, sqrt (2 * V_max / μ), sqrt_pos.mpr (by positivity),
      sqrt (2 * C_PL / μ), sqrt_pos.mpr (by positivity),
      fun α hα θ hθ hsub hG₂ hR₂ hv2 hddθ hsol t ht ↦ ?_⟩
    have hphi := pl_convergence_at_threshold hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT f θ₀ hf hG₀_nn hG₀
      hα₀_mem hc₀ hCR_pos hpl hα θ hθ hsub hG₂
      (fun hle ↦ hstep_raw α ⟨hα.1, hα.2.trans (min_le_left _ _)⟩ f (sublevelMin f θ₀) θ
        (hf.of_le (by norm_num)) (hθ.of_le (by norm_num))
        (fun s hs ↦ hG₀ (θ s) (hsub s hs)) hle)
      (hpert α hα f θ ((contDiffOn_gradient_comp hf hθ).of_le (by norm_num))
        ((contDiffOn_norm_gradient_sq_comp hf hθ).of_le (by norm_num))
        (fun s hs ↦ hG₀ (θ s) (hsub s hs)) hG₂ hR₂ hv2 hddθ hsol) ht
    exact ⟨hphi, strongConvex_param_bound_at_threshold hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT hμ f θ₀ θStar
      hG₀_nn hG₀ hα₀_mem rfl hV_max_pos hCPL_pos hα θ hsub
      (hquad θStar hmem hmin (θ t) (hsub t ⟨hδ.le.trans ht.1, by linarith [hα.1, ht.2]⟩)) hphi⟩
  · have hσ : σ ∈ Ioo 0 1 := (isKurdykaLojasiewiczOn_iff.mp hkl).1
    obtain ⟨C_glob, hCglob, hkl_glob⟩ := exists_global_kl_on_compact (hf.of_le (by norm_num)) hK
      (fun θ hθ ↦ sublevelMin_le_of_mem_sublevelSet hf.continuous hK hθ) hkl
    let k₁ := (μ_min / 2) * C_glob ^ 2; have hk₁ : 0 < k₁ := by positivity
    refine ⟨k₁, hk₁, fun G₂ R₂ C_T ↦ ?_⟩
    obtain ⟨C_R, hCR_pos, hpert⟩ := norm_deriv_sub_firstOrderDrift_le (d := d)
      (G₀ := G₀) (G₂ := G₂) (R₂ := R₂) (C_T := C_T) hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT hα₀_Ioo
    let dG := 4 * G₀ / T + max G₂ 0 * T / 4
    have hdG_nn : 0 ≤ dG := by have : 0 ≤ max G₂ 0 := le_max_right _ _; positivity
    let k₂ := (μ_max / 2) * (G₀ / δ + dG) ^ 2 + G₀ * C_R + 1
    have hk₂ : 0 < k₂ := by positivity
    exact ⟨(2 * k₂ / k₁) ^ (1 / (2 * σ)), rpow_pos_of_pos (div_pos (mul_pos two_pos hk₂) hk₁) _,
      fun α hα θ hθ hsub hG₂ hR₂ hv2 hddθ hsol s hs ↦
        kl_convergence_at_threshold hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hε hδ hδT f θ₀ hf hK hG₀_nn hG₀ hα₀_Ioo
          hσ hCglob hkl_glob hCR_pos hα θ hθ hsub hG₂
          (hpert α hα f θ ((contDiffOn_gradient_comp hf hθ).of_le (by norm_num))
            ((contDiffOn_norm_gradient_sq_comp hf hθ).of_le (by norm_num))
            (fun u hu ↦ hG₀ (θ u) (hsub u hu)) hG₂ hR₂ hv2 hddθ hsol) hs⟩

/-- Basic Lyapunov dissipation and time-averaged squared first-order moment control on `[δ, T - α]`
for trajectories of the second-order nonlocal Adam flow. -/
theorem inertial_adam_basic_dissipation {d : ℕ} {β₁ β₂ ε δ T : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀)) :
    let I₀ := Icc 0 T; let S₀ := sublevelSet f θ₀; let fStar := sublevelMin f θ₀
    ∃ α₀ ∈ Ioo 0 (min δ (T - δ)), ∃ c₀ > 0,
      ∀ (G₂ R₂ C_T : ℝ), ∃ C₀ > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
        let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
        (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
        (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
        (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
        SolvesInertialAdamOn cfg f θ J → adamLyapunov cfg f fStar θ (T - cfg.lr) -
            adamLyapunov cfg f fStar θ δ ≤
              -c₀ * (∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2) +
                C₀ * adamRho cfg * (T - cfg.lr - δ) ∧
          (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ≤
            adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg := by
  obtain ⟨α₀, hα₀, c₀, hc₀, h1, -, -, -⟩ :=
    robust_inertial_adam_stability hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT f θ₀ hf hK
  exact ⟨α₀, hα₀, c₀, hc₀, h1⟩

/-- Averaged near-stationarity on `[δ, T - α]`: whenever the averaged squared-moment bound holds
with `δ < T - α`, there exists `tStar ∈ [δ, T - α]` attaining both the squared and square-root
near-stationarity bounds. -/
theorem exists_near_stationary_moment_time {d : ℕ} {cfg : AdamParams}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar δ T c₀ C₀ : ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hδ : 0 < δ) (hα : 0 < cfg.lr) (hδT : δ < T - cfg.lr)
    (hg : ContinuousOn (fun s ↦ gradient f (θ s)) (Icc 0 T))
    (havg : (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ≤
      adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg) :
    ∃ tStar ∈ Icc δ (T - cfg.lr),
      ‖firstOrderMoment1 cfg f θ tStar‖ ^ 2 ≤
          (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 ∧
        ‖firstOrderMoment1 cfg f θ tStar‖ ^ 2 ≤
          adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg ∧
        ‖firstOrderMoment1 cfg f θ tStar‖ ≤
          sqrt (adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) +
            (C₀ / c₀) * adamRho cfg) := by
  have hT_pos : 0 < T := by linarith
  have hM1_cont : ContinuousOn (fun t ↦ ‖firstOrderMoment1 cfg f θ t‖ ^ 2) (Icc δ (T - cfg.lr)) :=
    (((contDiffOn_firstOrderMoment1 (cfg := cfg) hT_pos.le hg).continuousOn.mono
      (Icc_subset_Icc hδ.le (by linarith))).norm).pow 2
  obtain ⟨tStar, htStar, hmin⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hδT.le) hM1_cont
  have hlen : 0 < T - cfg.lr - δ := sub_pos.mpr hδT
  have hint_ge : (T - cfg.lr - δ) * ‖firstOrderMoment1 cfg f θ tStar‖ ^ 2 ≤
      ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on hδT.le
      (continuous_const.intervalIntegrable (μ := volume) δ (T - cfg.lr))
      (hM1_cont.intervalIntegrable_of_Icc hδT.le)
      (fun t ht ↦ hmin ht)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  have hsq_avg : ‖firstOrderMoment1 cfg f θ tStar‖ ^ 2 ≤
      (T - cfg.lr - δ)⁻¹ * ∫ t in δ..(T - cfg.lr), ‖firstOrderMoment1 cfg f θ t‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right hint_ge hlen.le
    rw [mul_div_cancel_left₀ _ hlen.ne', div_eq_inv_mul] at hdiv
    exact hdiv
  have hsq_bd := hsq_avg.trans havg
  have hsqrt_bd : ‖firstOrderMoment1 cfg f θ tStar‖ ≤
      sqrt (adamLyapunov cfg f fStar θ δ / (c₀ * (T - cfg.lr - δ)) + (C₀ / c₀) * adamRho cfg) := by
    simpa only [sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt hsq_bd
  exact ⟨tStar, htStar, hsq_avg, hsq_bd, hsqrt_bd⟩

/-- Exponential decay of the objective gap to an `O(ρ^2)` plateau for trajectories of the
second-order nonlocal Adam flow under a sublevel Polyak–Łojasiewicz inequality. -/
theorem inertial_adam_pl_convergence {d : ℕ} {β₁ β₂ ε δ T μ_PL : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀))
    (hpl : IsPolyakLojasiewiczOn (sublevelSet f θ₀) μ_PL (sublevelMin f θ₀) f) :
    let I₀ := Icc 0 T; let S₀ := sublevelSet f θ₀; let fStar := sublevelMin f θ₀
    ∃ α₀ ∈ Ioo 0 (min δ (T - δ)), ∃ ω > 0,
      ∀ (G₂ R₂ C_T : ℝ), ∃ C_PL > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
        let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
        (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
        (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
        (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
        SolvesInertialAdamOn cfg f θ J → ∀ t ∈ J, objectiveGap f fStar θ t ≤
          adamLyapunov cfg f fStar θ δ * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2 := by
  obtain ⟨α₀, hα₀, -, -, -, h2, -, -⟩ :=
    robust_inertial_adam_stability hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT f θ₀ hf hK
  obtain ⟨ω, hω, hconv⟩ := h2 hpl
  exact ⟨α₀, hα₀, ω, hω, hconv⟩

/-- Existence and uniqueness of the sublevel minimizer `θStar` together with exponential
objective-gap and parameter-distance convergence to `O(ρ^2)` and `O(ρ)` neighborhoods under
`μ`-strong convexity on `sublevelSet f θ₀`. -/
theorem inertial_adam_strongConvex_convergence {d : ℕ} {β₁ β₂ ε δ T μ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T) (hμ : 0 < μ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀))
    (hsc : StrongConvexOn (sublevelSet f θ₀) μ f) :
    let I₀ := Icc 0 T; let S₀ := sublevelSet f θ₀; let fStar := sublevelMin f θ₀
    ∃ θStar ∈ S₀, IsMinOn f S₀ θStar ∧ (∀ y ∈ S₀, IsMinOn f S₀ y → y = θStar) ∧
      ∃ α₀ ∈ Ioo 0 (min δ (T - δ)), ∃ ω > 0, ∀ (G₂ R₂ C_T : ℝ), ∃ C_PL > 0, ∃ C'' > 0,
        ∃ C' > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
          let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
          (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
          (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
          (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
          SolvesInertialAdamOn cfg f θ J → ∀ t ∈ J,
            objectiveGap f fStar θ t ≤
                adamLyapunov cfg f fStar θ δ * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2 ∧
              ‖θ t - θStar‖ ≤ C'' * exp (-ω * (t - δ) / 2) + C' * adamRho cfg := by
  obtain ⟨α₀, hα₀, -, -, -, -, hsc_res, -⟩ :=
    robust_inertial_adam_stability hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT f θ₀ hf hK
  obtain ⟨θStar, hmem, hmin, huniq, ω, hω, hconv⟩ := hsc_res hμ hsc
  exact ⟨θStar, hmem, hmin, huniq, α₀, hα₀, ω, hω, hconv⟩

/-- Convergence of the objective gap governed by `klDecayRate` up to an `O(ρ^(1 / (2σ)))` plateau
for trajectories of the second-order nonlocal Adam flow under a sublevel Kurdyka–Łojasiewicz
inequality with exponent `σ ∈ (0, 1)`. -/
theorem inertial_adam_kl_convergence {d : ℕ} {β₁ β₂ ε δ T σ : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ₀ : EuclideanSpace ℝ (Fin d))
    (hf : ContDiff ℝ 4 f) (hK : IsCompact (sublevelSet f θ₀))
    (hkl : IsKurdykaLojasiewiczOn (sublevelSet f θ₀) σ (sublevelMin f θ₀) f) :
    let I₀ := Icc 0 T; let S₀ := sublevelSet f θ₀; let fStar := sublevelMin f θ₀
    ∃ α₀ ∈ Ioo 0 (min δ (T - δ)), ∃ k₁ > 0,
      ∀ (G₂ R₂ C_T : ℝ), ∃ C_KL > 0, ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
        let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin d), ContDiffOn ℝ 3 θ I₀ →
        (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
        (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
        (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
        SolvesInertialAdamOn cfg f θ J → ∀ s ∈ J, objectiveGap f fStar θ s ≤
          klDecayRate σ (f θ₀ - fStar) k₁ (s - δ) + C_KL * (adamRho cfg) ^ (1 / (2 * σ)) := by
  obtain ⟨α₀, hα₀, -, -, -, -, -, h3⟩ :=
    robust_inertial_adam_stability hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT f θ₀ hf hK
  obtain ⟨k₁, hk₁, hconv⟩ := h3 hkl
  exact ⟨α₀, hα₀, k₁, hk₁, hconv⟩

/-! ### 3. Nonconvex 1D Rosenbrock PL Benchmark and Dynamic `d = 2` Non-Vacuity -/

/-- One-dimensional Euclidean lift `θ ↦ rosenbrock1d c (θ.ofLp 0)` of the quartic Rosenbrock-type
objective. -/
def rosenbrockVec1d (c : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  rosenbrock1d c (θ.ofLp 0)

/-- Unfolding equation for `rosenbrockVec1d`. -/
theorem rosenbrockVec1d_def (c : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    rosenbrockVec1d c θ = rosenbrock1d c (θ.ofLp 0) := by rfl

/-- Smoothness (`C^∞`) of `rosenbrockVec1d c`. -/
theorem contDiff_rosenbrockVec1d (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rosenbrockVec1d c) := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have heq : rosenbrockVec1d c = rosenbrock1d c ∘ proj0 :=
    funext fun θ ↦ by simp [rosenbrockVec1d_def, proj0]
  rw [heq]
  exact (contDiff_rosenbrock1d c).comp (proj0.contDiff (n := (⊤ : ℕ∞)))

/-- Compactness of every sublevel set `sublevelSet (rosenbrockVec1d c) θ₀` for `c ≥ 0`. -/
theorem isCompact_sublevelSet_rosenbrockVec1d {c : ℝ} (hc : 0 ≤ c)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    IsCompact (sublevelSet (rosenbrockVec1d c) θ₀) := by
  let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall p₁ (sqrt (rosenbrockVec1d c θ₀)))
    (isClosed_le (contDiff_rosenbrockVec1d c).continuous continuous_const) fun θ hθ ↦ ?_
  rw [mem_sublevelSet_iff, rosenbrockVec1d_def] at hθ
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hnorm_sq : ‖θ - p₁‖ ^ 2 = (θ.ofLp 0 - 1) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
    simp [p₁, Real.norm_eq_abs, sq_abs]
  have hsq : ‖θ - p₁‖ ^ 2 ≤ rosenbrockVec1d c θ₀ := by
    rw [hnorm_sq]
    rw [rosenbrock1d_def] at hθ
    nlinarith [mul_nonneg hc (sq_nonneg ((θ.ofLp 0) ^ 2 - 1))]
  simpa only [sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt hsq

private lemma norm_gradient_rosenbrockVec1d_sq (c : ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient (rosenbrockVec1d c) θ‖ ^ 2 = (deriv (rosenbrock1d c) (θ.ofLp 0)) ^ 2 := by
  let proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ deriv (rosenbrock1d c) (θ.ofLp 0)
  have hg : HasGradientAt (rosenbrockVec1d c) g θ := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hcomp := (hasDerivAt_rosenbrock1d c (θ.ofLp 0)).hasFDerivAt.comp θ proj0.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext v
    simp [g, proj0, PiLp.inner_apply, deriv_rosenbrock1d, mul_comm]
  rw [hg.gradient, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
  simp [g, Real.norm_eq_abs, sq_abs]

/-- Sublevel minimum `sublevelMin (rosenbrockVec1d c) θ₀ = 0` for every `c ≥ 0` and `θ₀`. -/
theorem sublevelMin_rosenbrockVec1d {c : ℝ} (hc : 0 ≤ c) (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    sublevelMin (rosenbrockVec1d c) θ₀ = 0 := by
  let p₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hp₁_val : rosenbrockVec1d c p₁ = 0 := by simp [rosenbrockVec1d_def, p₁]
  have hp₁_mem : p₁ ∈ sublevelSet (rosenbrockVec1d c) θ₀ := by
    rw [mem_sublevelSet_iff, hp₁_val, rosenbrockVec1d_def]
    exact rosenbrock1d_nonneg hc _
  rw [sublevelMin_def]
  refine le_antisymm (csInf_le ⟨0, ?_⟩ ⟨p₁, hp₁_mem, hp₁_val⟩)
    (le_csInf ⟨0, p₁, hp₁_mem, hp₁_val⟩ ?_) <;>
    (rintro _ ⟨θ, -, rfl⟩; exact rosenbrock1d_nonneg hc _)

/-- Throughout the unimodal parameter regime `0 ≤ c < 2`, `rosenbrockVec1d c` satisfies the
sublevel Polyak–Łojasiewicz inequality on `sublevelSet (rosenbrockVec1d c) θ₀` for every
initialization `θ₀`. -/
theorem isPolyakLojasiewiczOn_rosenbrockVec1d_of_lt_two {c : ℝ} (hc0 : 0 ≤ c) (hc2 : c < 2)
    (θ₀ : EuclideanSpace ℝ (Fin 1)) :
    ∃ μ_PL > 0, IsPolyakLojasiewiczOn (sublevelSet (rosenbrockVec1d c) θ₀) μ_PL
      (sublevelMin (rosenbrockVec1d c) θ₀) (rosenbrockVec1d c) := by
  set R := rosenbrockVec1d c θ₀
  have hR_nn : 0 ≤ R := rosenbrock1d_nonneg hc0 _
  set M := 1 + c * (sqrt R + 2) ^ 2
  have hM_pos : 0 < M := by positivity
  have hc_gap : 0 < 1 - c / 2 := by linarith
  set μ_PL := 2 * (1 - c / 2) ^ 2 / M
  have hμ_pos : 0 < μ_PL := by positivity
  refine ⟨μ_PL, hμ_pos, isPolyakLojasiewiczOn_iff.mpr ⟨hμ_pos, fun θ hθ ↦ ?_⟩⟩
  rw [sublevelMin_rosenbrockVec1d hc0, sub_zero, norm_gradient_rosenbrockVec1d_sq,
    rosenbrockVec1d_def, deriv_rosenbrock1d_factored]
  set x := θ.ofLp 0
  have hx_sub : rosenbrock1d c x ≤ R := (mem_sublevelSet_iff _ _ _).mp hθ
  have hxm1_sq : (x - 1) ^ 2 ≤ R := by
    rw [rosenbrock1d_def] at hx_sub
    nlinarith [mul_nonneg hc0 (sq_nonneg (x ^ 2 - 1))]
  have hxm1_abs : |x - 1| ≤ sqrt R := by
    simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt hxm1_sq
  have hxp1_abs : |x + 1| ≤ sqrt R + 2 := by
    calc |x + 1| = |(x - 1) + 2| := by ring_nf
      _ ≤ |x - 1| + |2| := abs_add_le _ _
      _ ≤ sqrt R + 2 := by norm_num at *; linarith
  have hxp1_sq : (x + 1) ^ 2 ≤ (sqrt R + 2) ^ 2 := by
    rw [← sq_abs (x + 1)]
    exact pow_le_pow_left₀ (abs_nonneg _) hxp1_abs 2
  have hf_le : rosenbrock1d c x ≤ M * (x - 1) ^ 2 := by
    have hfact : rosenbrock1d c x = (x - 1) ^ 2 * (1 + c * (x + 1) ^ 2) := by
      rw [rosenbrock1d_def]; ring
    rw [hfact, mul_comm]
    exact mul_le_mul_of_nonneg_right (by dsimp only [M]; nlinarith) (sq_nonneg _)
  have hq_ge : 1 - c / 2 ≤ 2 * c * x ^ 2 + 2 * c * x + 1 := by
    have : 2 * c * x ^ 2 + 2 * c * x + 1 = 2 * c * (x + 1 / 2) ^ 2 + (1 - c / 2) := by ring
    nlinarith [sq_nonneg (x + 1 / 2)]
  have hgrad_ge : 2 * (1 - c / 2) ^ 2 * (x - 1) ^ 2 ≤
      (1 / 2) * (2 * (x - 1) * (2 * c * x ^ 2 + 2 * c * x + 1)) ^ 2 := by
    have hsq_ge : (1 - c / 2) ^ 2 ≤ (2 * c * x ^ 2 + 2 * c * x + 1) ^ 2 :=
      pow_le_pow_left₀ hc_gap.le hq_ge 2
    have hmul := mul_le_mul_of_nonneg_right hsq_ge (mul_nonneg zero_le_two (sq_nonneg (x - 1)))
    linarith [show (1 / 2 : ℝ) * (2 * (x - 1) * (2 * c * x ^ 2 + 2 * c * x + 1)) ^ 2 =
      (2 * c * x ^ 2 + 2 * c * x + 1) ^ 2 * (2 * (x - 1) ^ 2) by ring]
  have hpl_step : μ_PL * rosenbrock1d c x ≤ 2 * (1 - c / 2) ^ 2 * (x - 1) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hf_le hμ_pos.le
    have hcancel : μ_PL * (M * (x - 1) ^ 2) = 2 * (1 - c / 2) ^ 2 * (x - 1) ^ 2 := by
      dsimp only [μ_PL]; field_simp [hM_pos.ne']
    linarith
  exact hpl_step.trans hgrad_ge

/-- At parameter `c = 3 / 2` and initialization `θ₀ = -3 / 2`, `rosenbrockVec1d (3 / 2)` is
strictly nonconvex on its initial sublevel set. -/
theorem not_convexOn_rosenbrockVec1d_three_halves :
    let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-3 / 2 : ℝ)
    ¬ ConvexOn ℝ (sublevelSet (rosenbrockVec1d (3 / 2)) θ₀) (rosenbrockVec1d (3 / 2)) := by
  intro θ₀ hconv
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
  let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hp : p ∈ sublevelSet (rosenbrockVec1d (3 / 2)) θ₀ := by
    simp only [mem_sublevelSet_iff, rosenbrockVec1d_def, rosenbrock1d_def, p, θ₀]; norm_num
  have hq : q ∈ sublevelSet (rosenbrockVec1d (3 / 2)) θ₀ := by
    simp only [mem_sublevelSet_iff, rosenbrockVec1d_def, rosenbrock1d_def, q, θ₀]; norm_num
  have hmid := hconv.2 hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [rosenbrockVec1d_def, rosenbrock1d_def, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, p, q] at hmid
  norm_num at hmid

/-- Nonconvex Polyak–Łojasiewicz instantiation at `c = 3 / 2`: the unimodal objective
`rosenbrockVec1d (3 / 2)` at initialization `θ₀ = -3 / 2` satisfies all objective-level hypotheses
of `inertial_adam_pl_convergence` while violating convexity on `sublevelSet f θ₀`. -/
theorem rosenbrockVec1d_three_halves_nonconvex_pl_convergence {β₁ β₂ ε δ T : ℝ}
    (hβ₁₀ : 0 ≤ β₁) (hβ₁₁ : β₁ < 1) (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ < 1)
    (hβ₁₂ : β₁ ≤ sqrt β₂) (hε : 0 < ε) (hδ : 0 < δ) (hδT : δ < T) :
    let f := rosenbrockVec1d (3 / 2)
    let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-3 / 2 : ℝ)
    let I₀ := Icc 0 T; let S₀ := sublevelSet f θ₀
    ¬ ConvexOn ℝ S₀ f ∧
      ∃ α₀ ∈ Ioo 0 (min δ (T - δ)), ∃ ω > 0, ∀ (G₂ R₂ C_T : ℝ), ∃ C_PL > 0,
        ∀ α ∈ Ioc 0 α₀, let cfg : AdamParams := ⟨α, β₁, β₂, ε⟩
          let J := Icc δ (T - cfg.lr); ∀ θ : ℝ → EuclideanSpace ℝ (Fin 1), ContDiffOn ℝ 3 θ I₀ →
          (∀ t ∈ I₀, θ t ∈ S₀) → (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (gradient f ∘ θ) I₀ t‖ ≤ G₂) →
          (∀ t ∈ I₀, ‖iteratedDerivWithin 2 (fun s ↦ ‖gradient f (θ s)‖ ^ 2) I₀ t‖ ≤ R₂) →
          (∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg f θ t) → (∀ t ∈ J, ‖deriv (deriv θ) t‖ ≤ C_T) →
          SolvesInertialAdamOn cfg f θ J → ∀ t ∈ J, objectiveGap f 0 θ t ≤
            adamLyapunov cfg f 0 θ δ * exp (-ω * (t - δ)) + C_PL * (adamRho cfg) ^ 2 := by
  let f := rosenbrockVec1d (3 / 2)
  let θ₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-3 / 2 : ℝ)
  refine ⟨not_convexOn_rosenbrockVec1d_three_halves, ?_⟩
  obtain ⟨μ_PL, -, hpl⟩ :=
    isPolyakLojasiewiczOn_rosenbrockVec1d_of_lt_two (c := 3 / 2) (by norm_num) (by norm_num) θ₀
  have hconv := inertial_adam_pl_convergence hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ hδT f θ₀
    ((contDiff_rosenbrockVec1d (3 / 2)).of_le (by norm_num))
    (isCompact_sublevelSet_rosenbrockVec1d (by norm_num) θ₀) hpl
  dsimp only at hconv
  rwa [sublevelMin_rosenbrockVec1d (c := 3 / 2) (by norm_num) θ₀] at hconv

/-- Algebraic KL property at exponent `σ = 3 / 4 ∈ (1 / 2, 1)` on the compact initial sublevel
set of `witnessLoss`. -/
theorem isKurdykaLojasiewiczOn_witnessLoss_three_fourths :
    IsKurdykaLojasiewiczOn (sublevelSet witnessLoss witnessInit) (3 / 4)
      (sublevelMin witnessLoss witnessInit) witnessLoss := by
  rw [isKurdykaLojasiewiczOn_iff]
  refine ⟨⟨by norm_num, by norm_num⟩, 1, zero_lt_one, univ, isOpen_univ,
    subset_univ _, fun θ ⟨hθ, _⟩ ↦ ?_⟩
  rw [one_mul, sublevelMin_def, sInf_witnessLoss_sublevelSet, sub_zero, gradient_witnessLoss]
  have hf_le1 : witnessLoss θ ≤ 1 := by
    simpa [mem_sublevelSet_iff] using hθ
  have hf_nn : 0 ≤ witnessLoss θ := by rw [witnessLoss_def]; positivity
  have hrpow : (witnessLoss θ) ^ (3 / 4 : ℝ) ≤ (witnessLoss θ) ^ (1 / 2 : ℝ) := by
    rcases eq_or_lt_of_le hf_nn with h0 | hpos
    · rw [← h0, zero_rpow (by norm_num), zero_rpow (by norm_num)]
    · exact rpow_le_rpow_of_exponent_ge hpos hf_le1 (by norm_num)
  have hhalf : (witnessLoss θ) ^ (1 / 2 : ℝ) ≤ ‖θ‖ := by
    rw [← sqrt_eq_rpow, witnessLoss_def]
    calc sqrt ((1 / 2) * ‖θ‖ ^ 2)
        ≤ sqrt (‖θ‖ ^ 2) := sqrt_le_sqrt (by nlinarith [sq_nonneg ‖θ‖])
      _ = ‖θ‖ := sqrt_sq (norm_nonneg θ)
  exact hrpow.trans hhalf

/-- Joint intended-domain non-vacuity: using canonical Adam defaults
`(β₁, β₂, ε) = (9 / 10, 999 / 1000, 10⁻⁸)`, the genuinely dynamic (`deriv θ ≠ 0`) two-dimensional
solution of `SolvesInertialAdamOn` constructed in `exists_witness_inertialAdam_solution`
simultaneously satisfies every hypothesis and conclusion of `robust_inertial_adam_stability`
(basic dissipation, PL, strong convexity with `θStar = 0`, and non-PL algebraic KL at `σ = 3 / 4`)
and `exists_near_stationary_moment_time`. -/
theorem witness_robust_inertial_adam_nonvacuity :
    ∃ (T δ α : ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin 2)),
      0 < δ ∧ δ < T ∧ 0 < α ∧ δ < T - α ∧
      let cfg : AdamParams := ⟨α, 9 / 10, 999 / 1000, (10 : ℝ) ^ (-8 : ℤ)⟩
      θ 0 = witnessInit ∧
      SolvesInertialAdamOn cfg witnessLoss θ (Icc 0 T) ∧
      (∃ t ∈ Ioo 0 T, deriv θ t ≠ 0) ∧
      (∃ c₀ > 0, ∃ C₀ > 0,
        (adamLyapunov cfg witnessLoss 0 θ (T - α) - adamLyapunov cfg witnessLoss 0 θ δ ≤
          -c₀ * (∫ t in δ..(T - α), ‖firstOrderMoment1 cfg witnessLoss θ t‖ ^ 2) +
            C₀ * adamRho cfg * (T - α - δ)) ∧
        (∃ tStar ∈ Icc δ (T - α),
          ‖firstOrderMoment1 cfg witnessLoss θ tStar‖ ≤
            sqrt (adamLyapunov cfg witnessLoss 0 θ δ / (c₀ * (T - α - δ)) +
              (C₀ / c₀) * adamRho cfg))) ∧
      (∃ ω > 0, ∃ C > 0, ∃ C'' > 0, ∃ C' > 0, ∀ t ∈ Icc δ (T - α),
        objectiveGap witnessLoss 0 θ t ≤
            adamLyapunov cfg witnessLoss 0 θ δ * exp (-ω * (t - δ)) + C * (adamRho cfg) ^ 2 ∧
          ‖θ t - 0‖ ≤ C'' * exp (-ω * (t - δ) / 2) + C' * adamRho cfg) ∧
      (∃ k₁ > 0, ∃ C > 0, ∀ t ∈ Icc δ (T - α),
        objectiveGap witnessLoss 0 θ t ≤
          klDecayRate (3 / 4) 1 k₁ (t - δ) + C * (adamRho cfg) ^ (2 / 3 : ℝ)) := by
  have hβ₁₀ : (0 : ℝ) ≤ 9 / 10 := by norm_num
  have hβ₁₁ : (9 / 10 : ℝ) < 1 := by norm_num
  have hβ₂₀ : (0 : ℝ) ≤ 999 / 1000 := by norm_num
  have hβ₂₁ : (999 / 1000 : ℝ) < 1 := by norm_num
  have hβ₁₂ : (9 / 10 : ℝ) ≤ sqrt (999 / 1000) :=
    (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hε : (0 : ℝ) < (10 : ℝ) ^ (-8 : ℤ) := by positivity
  obtain ⟨T, hT, δ, hδ_mem, hsol_all⟩ := exists_witness_inertialAdam_solution
    (β₁ := 9 / 10) (β₂ := 999 / 1000) (ε := (10 : ℝ) ^ (-8 : ℤ))
    (by norm_num) hβ₁₁ (by norm_num) hβ₂₁ hε
  have hf4 : ContDiff ℝ 4 witnessLoss := contDiff_witnessLoss.of_le (by norm_num)
  obtain ⟨α₀, hα₀, c₀, hc₀, hItem1, -, hItemSC, hItemKL⟩ :=
    robust_inertial_adam_stability hβ₁₀ hβ₁₁ hβ₂₀ hβ₂₁ hβ₁₂ hε hδ_mem.1 hδ_mem.2
      witnessLoss witnessInit hf4 isCompact_sublevelSet_witnessLoss
  let α := α₀ / 2
  have hα_pos : 0 < α := half_pos hα₀.1
  have hα_Ioc : α ∈ Ioc 0 α₀ := ⟨hα_pos, half_le_self hα₀.1.le⟩
  have hα_lt_δ : α < δ := (half_lt_self hα₀.1).trans (hα₀.2.trans_le (min_le_left _ _))
  have hδT_α : δ < T - α := by
    have hlt : α < T - δ := (half_lt_self hα₀.1).trans (hα₀.2.trans_le (min_le_right _ _))
    linarith
  obtain ⟨θ, hθ0, -, hθ3, hsub, hv2, hsol, hdyn⟩ := hsol_all α ⟨hα_pos, hα_lt_δ⟩
  set cfg : AdamParams := ⟨α, 9 / 10, 999 / 1000, (10 : ℝ) ^ (-8 : ℤ)⟩
  have huI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hg3 := contDiffOn_gradient_comp hf4 hθ3
  have hgn3 := contDiffOn_norm_gradient_sq_comp hf4 hθ3
  obtain ⟨G₂, hG₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg3.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) huI)
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hgn3.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) huI)
  obtain ⟨C_T, hCT⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hθ3.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) huI)
  have hddθ : ∀ t ∈ Icc δ (T - cfg.lr), ‖deriv (deriv θ) t‖ ≤ C_T := fun t ht ↦ by
    have ht_oo : t ∈ Ioo 0 T := ⟨by linarith [hδ_mem.1, ht.1], by linarith [hα_pos, ht.2]⟩
    have heq : iteratedDerivWithin 2 θ (Icc 0 T) t = deriv (deriv θ) t := by
      have hnhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hev : derivWithin θ (Icc 0 T) =ᶠ[𝓝 t] deriv θ := by
        filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with s hs
        exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
      rw [derivWithin_of_mem_nhds hnhds, hev.deriv_eq]
    rw [← heq]
    exact hCT t (Ioo_subset_Icc_self ht_oo)
  have hv2_sub : ∀ t ∈ Icc δ T, 0 ≤ adamMoment2 cfg witnessLoss θ t :=
    fun t ht ↦ hv2 t ⟨hδ_mem.1.le.trans ht.1, ht.2⟩
  have hsol_sub : SolvesInertialAdamOn cfg witnessLoss θ (Icc δ (T - cfg.lr)) :=
    fun t ht ↦ hsol t ⟨hδ_mem.1.le.trans ht.1, by linarith [ht.2]⟩
  have hfStar0 : sublevelMin witnessLoss witnessInit = 0 :=
    (sublevelMin_def _ _).trans sInf_witnessLoss_sublevelSet
  obtain ⟨C₀, hC₀, h1_all⟩ := hItem1 G₂ R₂ C_T
  obtain ⟨h1_diss, h1_avg⟩ := h1_all α hα_Ioc θ hθ3 hsub hG₂ hR₂ hv2_sub hddθ hsol_sub
  rw [hfStar0] at h1_diss h1_avg
  obtain ⟨tStar, htStar, -, -, hcor_sqrt⟩ := exists_near_stationary_moment_time
    hδ_mem.1 hα_pos hδT_α hg3.continuousOn h1_avg
  obtain ⟨θStar, hθStar_mem, hθStar_min, hθStar_uniq, ω, hω, hsc_all⟩ :=
    hItemSC zero_lt_one strongConvexOn_witnessLoss
  have hθStar_zero : θStar = 0 := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sublevelSet witnessLoss witnessInit := by
      simp [witnessLoss_def]
    have h0_min : IsMinOn witnessLoss (sublevelSet witnessLoss witnessInit) 0 := fun x _ ↦ by
      change witnessLoss 0 ≤ witnessLoss x
      rw [witnessLoss_def, witnessLoss_def, norm_zero, zero_pow two_ne_zero, mul_zero]
      positivity
    exact (hθStar_uniq 0 h0_mem h0_min).symm
  obtain ⟨C_pl, hC_pl, C'', hC'', C', hC', hsc_run⟩ := hsc_all G₂ R₂ C_T
  have hsc_t := hsc_run α hα_Ioc θ hθ3 hsub hG₂ hR₂ hv2_sub hddθ hsol_sub
  rw [hfStar0, hθStar_zero] at hsc_t
  obtain ⟨k₁, hk₁, hkl_all⟩ := hItemKL isKurdykaLojasiewiczOn_witnessLoss_three_fourths
  obtain ⟨C_kl, hC_kl, hkl_run⟩ := hkl_all G₂ R₂ C_T
  have hkl_t := hkl_run α hα_Ioc θ hθ3 hsub hG₂ hR₂ hv2_sub hddθ hsol_sub
  rw [hfStar0, witnessLoss_witnessInit, sub_zero,
    show (1 : ℝ) / (2 * (3 / 4 : ℝ)) = 2 / 3 by norm_num] at hkl_t
  exact ⟨T, δ, α, θ, hδ_mem.1, hδ_mem.2, hα_pos, hδT_α, hθ0, hsol, hdyn,
    ⟨c₀, hc₀, C₀, hC₀, h1_diss, ⟨tStar, htStar, hcor_sqrt⟩⟩,
    ⟨ω, hω, C_pl, hC_pl, C'', hC'', C', hC', hsc_t⟩,
    ⟨k₁, hk₁, C_kl, hC_kl, hkl_t⟩⟩

end Papers.arxiv_2602_09101
