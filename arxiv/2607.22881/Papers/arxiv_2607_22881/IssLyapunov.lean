module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franthiescolly Vieira de Carvalho, Daniel
   Coutinho, Gustavo de Andrade, Christophe Prieur, Mohamed Maghenem, "H$_1$-ISS Analysis and
   Boundary Control Design for Coupled Linear ODEs and Hyperbolic PDEs", arXiv:2607.22881,
   https://arxiv.org/abs/2607.22881. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22881.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# H₁-ISS Lyapunov Lemma, Sup-Norm Bounds, and Energy Derivatives

This module establishes the Lyapunov characterization of exponential `H₁`-ISS (Lemma 1),
the one-dimensional Agmon-type inequality and spatial supremum-norm bounds, the quadratic
equivalence bounds for `V = V₁ + V₂ + V₃ + V₄` (including a sharpness counterexample for the
unscaled lower-bound constant in proof equation (25)), and the exact time derivatives
`V̇₁, V̇₂, V̇₃, V̇₄` and differentiated boundary condition along classical trajectories.

## Main declarations

- `Papers.arxiv_2607_22881.lyapunov_decay_bound`: integrating-factor differential inequality.
- `Papers.arxiv_2607_22881.iss_of_lyapunov`: Lemma 1 (`lem:iss-lyap`), exponential ISS.
- `Papers.arxiv_2607_22881.lyapunov_sublevel_invariant`,
  `Papers.arxiv_2607_22881.lyapunov_sublevel_attracting`: forward invariance and convergence
  to the Lyapunov ultimate-bound region `ℛ = {V ≤ 1}`.
- `Papers.arxiv_2607_22881.agmon_ineq_unit_interval`,
  `Papers.arxiv_2607_22881.supNorm_sq_le_two_mul_h1Norm_sq`,
  `Papers.arxiv_2607_22881.supNorm_le_of_lyapunov_le`: Agmon inequality and spatial sup-norm
  estimates (Section 3, equations (15)–(20)).
- `Papers.arxiv_2607_22881.posDef_quadForm_bounds`,
  `Papers.arxiv_2607_22881.quadraticLyapunov_bounds`: quadratic lower/upper bounds for `V`.
- `Papers.arxiv_2607_22881.proof_eq25_epsilon1_counterexample`: counterexample showing the
  unscaled constant `ε₁ = min{e^{-μ₁} p₁, e^{-μ₂} p₂, p₃, p₄}` in proof equation (25) needs a
  factor `1 / 4` for the sum norm `‖·‖_X`.
- `Papers.arxiv_2607_22881.continuousOn_quadraticLyapunov`,
  `Papers.arxiv_2607_22881.hasDerivAt_lyapunovV1`,
  `Papers.arxiv_2607_22881.hasDerivAt_lyapunovV2`,
  `Papers.arxiv_2607_22881.hasDerivAt_lyapunovV3`,
  `Papers.arxiv_2607_22881.hasDerivAt_lyapunovV4`,
  `Papers.arxiv_2607_22881.bc_time_deriv`,
  `Papers.arxiv_2607_22881.bc_time_deriv_expanded`: exact time derivatives (Steps (i)–(iv)).

## Source correspondence

Formalizes Section 3 (`lem:iss-lyap`, equations (12)–(20)) and Section 4 (proof equations
(25)–(35)) of `main_-_H1_-_final_-_2column.tex`
(`arXiv:2607.22881`).

## Formalization Notes

Documents and disproves the unscaled lower-bound constant in proof equation (25) (`line 363`),
and establishes the exact differentiated boundary condition including the `- B_u K_2 D_v B_w w`
term omitted in equation (29) (`lines 413–418`).
-/

public section

namespace Papers.arxiv_2607_22881

open MeasureTheory Matrix

private lemma continuousOn_sum_fin {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : Fin k → α → ℝ} {s : Set α} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i : Fin k, f i x) s := by
  classical
  have h : ∀ t : Finset (Fin k), ContinuousOn (fun x ↦ ∑ i ∈ t, f i x) s := by
    intro t
    refine Finset.induction_on t ?_ ?_
    · simpa using continuousOn_const
    · intro a t' ha ih
      exact ((hf a).add ih).congr (fun x _ ↦ by simp [Finset.sum_insert ha])
  exact h Finset.univ

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {k : ℕ}
    {f : Fin k → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : Fin k, f i x) := by
  rw [← continuousOn_univ]
  exact continuousOn_sum_fin (fun i ↦ (hf i).continuousOn)

private lemma continuousOn_dotProduct {α : Type*} [TopologicalSpace α] {n : ℕ}
    {f g : α → Fin n → ℝ} {s : Set α}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x ↦ f x ⬝ᵥ g x) s := by
  have hcomp : ∀ i : Fin n, ContinuousOn (fun x ↦ f x i * g x i) s := fun i ↦
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)
  simpa [dotProduct] using continuousOn_sum_fin hcomp

private lemma continuousOn_mulVec {α : Type*} [TopologicalSpace α] {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) ℝ) {f : α → Fin k → ℝ} {s : Set α}
    (hf : ContinuousOn f s) :
    ContinuousOn (fun x ↦ A *ᵥ f x) s := by
  rw [continuousOn_pi]
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_sum_fin (fun j ↦
    continuousOn_const.mul ((continuous_apply j).comp_continuousOn hf))

/-- Integrating-factor differential inequality: if `f` is continuous on `[0, ∞)` and satisfies
`f'(t) + γ f(t) ≤ c` on `(0, ∞)` with `γ > 0`, then
`f(t) ≤ e^{-γ t} f(0) + (c / γ) (1 - e^{-γ t})` for all `t ≥ 0`. -/
theorem lyapunov_decay_bound {f : ℝ → ℝ} {γ c : ℝ} (hγ : 0 < γ)
    (hcont : ContinuousOn f (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ f', HasDerivAt f f' t ∧ f' + γ * f t ≤ c) :
    ∀ t ≥ 0, f t ≤ Real.exp (-γ * t) * f 0 + (c / γ) * (1 - Real.exp (-γ * t)) := by
  intro t ht
  let g : ℝ → ℝ := fun s ↦ Real.exp (γ * s) * (f s - c / γ)
  have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    · exact (hcont.mono (fun s (hs : s ∈ Set.Icc 0 t) ↦ hs.1)).sub continuousOn_const
  have hg_anti : AntitoneOn g (Set.Icc 0 t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hg_cont
    · intro s hs
      rw [interior_Icc] at hs
      rcases hderiv s hs.1 with ⟨f', hf', _⟩
      have h1 : HasDerivAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * s) * γ) s := by
        simpa [mul_comm] using (hasDerivAt_id s |>.const_mul γ).exp
      have h2 : HasDerivAt (fun u ↦ f u - c / γ) f' s := hf'.sub_const (c / γ)
      exact (h1.mul h2).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rcases hderiv s hs.1 with ⟨f', hf', hle⟩
      have h1 : HasDerivAt (fun u ↦ Real.exp (γ * u)) (Real.exp (γ * s) * γ) s := by
        simpa [mul_comm] using (hasDerivAt_id s |>.const_mul γ).exp
      have h2 : HasDerivAt (fun u ↦ f u - c / γ) f' s := hf'.sub_const (c / γ)
      have hdg : HasDerivAt g (Real.exp (γ * s) * γ * (f s - c / γ) + Real.exp (γ * s) * f') s :=
        h1.mul h2
      rw [hdg.deriv]
      have hfac : Real.exp (γ * s) * γ * (f s - c / γ) + Real.exp (γ * s) * f' =
          Real.exp (γ * s) * (f' + γ * f s - c) := by
        have hγne : γ ≠ 0 := ne_of_gt hγ
        field_simp [hγne]
        ring
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (by linarith)
  have hle : g t ≤ g 0 := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [g, mul_zero, Real.exp_zero, one_mul] at hle
  have hexp_pos : 0 < Real.exp (-γ * t) := Real.exp_pos _
  have hmul : Real.exp (-γ * t) * (Real.exp (γ * t) * (f t - c / γ)) ≤
      Real.exp (-γ * t) * (f 0 - c / γ) :=
    mul_le_mul_of_nonneg_left hle (le_of_lt hexp_pos)
  have hcancel : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [← mul_assoc, hcancel, one_mul] at hmul
  linarith

/-- Explicit Lyapunov value decay along a trajectory satisfying (12)–(13). -/
theorem lyapunov_value_decay {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    {V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {tr : ClassicalTrajectory sys} (hw : tr.w ∈ admissibleDisturbance)
    (hcont : ContinuousOn (fun t ↦ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)) (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ dV,
      HasDerivAt (fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
      dV + (2 * α + β) * V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
        β * (tr.w t ⬝ᵥ tr.w t)) :
    ∀ t ≥ 0,
      V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
        Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) +
        (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * signalInfNorm tr.w ^ 2 := by
  intro t ht
  have hγ : 0 < 2 * α + β := by linarith
  have h := lyapunov_decay_bound (f := fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s))
    (γ := 2 * α + β) (c := β * signalInfNorm tr.w ^ 2) hγ hcont (fun s hs ↦ by
      rcases hderiv s hs with ⟨dV, hdV, hle⟩
      refine ⟨dV, hdV, le_trans hle ?_⟩
      exact mul_le_mul_of_nonneg_left (dotProduct_le_signalInfNorm_sq hw (le_of_lt hs))
        (le_of_lt hβ)) t ht
  calc
    V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)
      ≤ Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) +
          (β * signalInfNorm tr.w ^ 2 / (2 * α + β)) *
            (1 - Real.exp (-(2 * α + β) * t)) := h
    _ = Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) +
          (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) *
            signalInfNorm tr.w ^ 2 := by ring

/-- Lemma 1 (`lem:iss-lyap`, first conclusion): a quadratic-equivalent Lyapunov functional
satisfying the dissipation inequality (13) guarantees exponential `H₁`-ISS with respect to `𝒲`. -/
theorem iss_of_lyapunov {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ)
    {ε₁ ε₂ α β : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hα : 0 < α) (hβ : 0 < β)
    (hlow : ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance → ∀ t ≥ 0,
      ε₁ * tr.normAt t ^ 2 ≤ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t))
    (hupp : ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance → ∀ t ≥ 0,
      V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤ ε₂ * tr.normAt t ^ 2)
    (hcont : ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
      ContinuousOn (fun t ↦ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)) (Set.Ici 0))
    (hderiv : ∀ tr : ClassicalTrajectory sys, tr.w ∈ admissibleDisturbance →
      ∀ t > 0, ∃ dV,
        HasDerivAt (fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
        dV + (2 * α + β) * V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
          β * (tr.w t ⬝ᵥ tr.w t)) :
    IsExpISS sys := by
  rw [isExpISS_iff]
  refine ⟨α, hα, Real.sqrt (ε₂ / ε₁), Real.sqrt_pos.mpr (div_pos hε₂ hε₁),
    Real.sqrt (β / (ε₁ * (2 * α + β))),
    Real.sqrt_pos.mpr (div_pos hβ (mul_pos hε₁ (by linarith))), ?_⟩
  intro tr hw t ht
  have hdec := lyapunov_value_decay hα hβ hw (hcont tr hw) (hderiv tr hw) t ht
  have hγ : 0 < 2 * α + β := by linarith
  have hexp_le : Real.exp (-(2 * α + β) * t) ≤ Real.exp (-2 * α * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h1m : 1 - Real.exp (-(2 * α + β) * t) ≤ 1 := by
    linarith [Real.exp_pos (-(2 * α + β) * t)]
  have hV0_nonneg : 0 ≤ V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) :=
    le_trans (mul_nonneg (le_of_lt hε₁) (sq_nonneg _)) (hlow tr hw 0 le_rfl)
  have hVt : ε₁ * tr.normAt t ^ 2 ≤
      Real.exp (-2 * α * t) * (ε₂ * tr.normAt 0 ^ 2) +
        (β / (2 * α + β)) * signalInfNorm tr.w ^ 2 := by
    calc
      ε₁ * tr.normAt t ^ 2
        ≤ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) := hlow tr hw t ht
      _ ≤ Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) +
          (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) *
            signalInfNorm tr.w ^ 2 := hdec
      _ ≤ Real.exp (-2 * α * t) * (ε₂ * tr.normAt 0 ^ 2) +
          (β / (2 * α + β)) * 1 * signalInfNorm tr.w ^ 2 := by
        apply add_le_add
        · calc
            Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0)
              ≤ Real.exp (-2 * α * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) :=
                mul_le_mul_of_nonneg_right hexp_le hV0_nonneg
            _ ≤ Real.exp (-2 * α * t) * (ε₂ * tr.normAt 0 ^ 2) :=
                mul_le_mul_of_nonneg_left (hupp tr hw 0 le_rfl) (le_of_lt (Real.exp_pos _))
        · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left h1m (le_of_lt (div_pos hβ hγ))
      _ = Real.exp (-2 * α * t) * (ε₂ * tr.normAt 0 ^ 2) +
          (β / (2 * α + β)) * signalInfNorm tr.w ^ 2 := by ring
  have hsq : tr.normAt t ^ 2 ≤
      (Real.sqrt (ε₂ / ε₁) * Real.exp (-α * t) * tr.normAt 0 +
        Real.sqrt (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w) ^ 2 := by
    have hdiv : tr.normAt t ^ 2 ≤
        (ε₂ / ε₁) * Real.exp (-2 * α * t) * tr.normAt 0 ^ 2 +
          (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w ^ 2 := by
      have hε₁ne : ε₁ ≠ 0 := ne_of_gt hε₁
      have hdiv' : tr.normAt t ^ 2 ≤
          (Real.exp (-2 * α * t) * (ε₂ * tr.normAt 0 ^ 2) +
            (β / (2 * α + β)) * signalInfNorm tr.w ^ 2) / ε₁ :=
        (le_div_iff₀' hε₁).mpr hVt
      calc
        tr.normAt t ^ 2
          ≤ (Real.exp (-2 * α * t) * (ε₂ * tr.normAt 0 ^ 2) +
              (β / (2 * α + β)) * signalInfNorm tr.w ^ 2) / ε₁ := hdiv'
        _ = (ε₂ / ε₁) * Real.exp (-2 * α * t) * tr.normAt 0 ^ 2 +
              (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w ^ 2 := by
          field_simp [hε₁ne, ne_of_gt hγ]
    have hA : (Real.sqrt (ε₂ / ε₁) * Real.exp (-α * t) * tr.normAt 0) ^ 2 =
        (ε₂ / ε₁) * Real.exp (-2 * α * t) * tr.normAt 0 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hε₂ hε₁)), ← Real.exp_nat_mul]
      ring_nf
    have hB : (Real.sqrt (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w) ^ 2 =
        (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (div_pos hβ (mul_pos hε₁ hγ)))]
    have hcross : 0 ≤ 2 * (Real.sqrt (ε₂ / ε₁) * Real.exp (-α * t) * tr.normAt 0) *
        (Real.sqrt (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w) := by
      have hnt0 : 0 ≤ tr.normAt 0 := by
        rw [ClassicalTrajectory.normAt_def]
        exact h1Norm_nonneg _ _ _ _
      have hwinf : 0 ≤ signalInfNorm tr.w := signalInfNorm_nonneg _
      positivity
    linarith [add_sq (Real.sqrt (ε₂ / ε₁) * Real.exp (-α * t) * tr.normAt 0)
      (Real.sqrt (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w)]
  have hRHS_nonneg : 0 ≤ Real.sqrt (ε₂ / ε₁) * Real.exp (-α * t) * tr.normAt 0 +
      Real.sqrt (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w := by
    have hnt0 : 0 ≤ tr.normAt 0 := by
      rw [ClassicalTrajectory.normAt_def]
      exact h1Norm_nonneg _ _ _ _
    have hwinf : 0 ≤ signalInfNorm tr.w := signalInfNorm_nonneg _
    positivity
  have hLHS_nonneg : 0 ≤ tr.normAt t := by
    rw [ClassicalTrajectory.normAt_def]
    exact h1Norm_nonneg _ _ _ _
  nlinarith [sq_nonneg (tr.normAt t - (Real.sqrt (ε₂ / ε₁) * Real.exp (-α * t) * tr.normAt 0 +
    Real.sqrt (β / (ε₁ * (2 * α + β))) * signalInfNorm tr.w))]

/-- Lemma 1 (`lem:iss-lyap`, forward invariance of `ℛ` and `ℛ₀`): for any `r ≥ 1`, any trajectory
starting in `{V ≤ r}` under `w ∈ 𝒲` remains in `{V ≤ r}` for all `t ≥ 0`. -/
theorem lyapunov_sublevel_invariant {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    {V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ}
    {α β r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hr : 1 ≤ r)
    {tr : ClassicalTrajectory sys} (hw : tr.w ∈ admissibleDisturbance)
    (hcont : ContinuousOn (fun t ↦ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)) (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ dV,
      HasDerivAt (fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
      dV + (2 * α + β) * V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
        β * (tr.w t ⬝ᵥ tr.w t))
    (h0 : (tr.ξ 0, tr.ξ_z 0, tr.v 0, tr.η 0) ∈ lyapunovSublevel V 0 r) :
    ∀ t ≥ 0, (tr.ξ t, tr.ξ_z t, tr.v t, tr.η t) ∈ lyapunovSublevel V t r := by
  intro t ht
  rw [mem_lyapunovSublevel_iff] at h0 ⊢
  have hdec := lyapunov_value_decay hα hβ hw hcont hderiv t ht
  have hγ : 0 < 2 * α + β := by linarith
  have hratio : β / (2 * α + β) ≤ 1 := (div_le_one hγ).mpr (by linarith)
  have hwsq : signalInfNorm tr.w ^ 2 ≤ 1 := by
    have h1 := signalInfNorm_le_one hw
    have h0' := signalInfNorm_nonneg tr.w
    nlinarith
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-(2 * α + β) * t) := by
    have : Real.exp (-(2 * α + β) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hprod : (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * signalInfNorm tr.w ^ 2 ≤
      (1 - Real.exp (-(2 * α + β) * t)) * r := by
    calc
      (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * signalInfNorm tr.w ^ 2
        ≤ 1 * (1 - Real.exp (-(2 * α + β) * t)) * 1 := by
          have h1 : (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) ≤
              1 * (1 - Real.exp (-(2 * α + β) * t)) :=
            mul_le_mul_of_nonneg_right hratio h1m_nonneg
          have h2 : 0 ≤ (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) :=
            mul_nonneg (le_of_lt (div_pos hβ hγ)) h1m_nonneg
          calc
            (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * signalInfNorm tr.w ^ 2
              ≤ (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * 1 :=
                mul_le_mul_of_nonneg_left hwsq h2
            _ ≤ 1 * (1 - Real.exp (-(2 * α + β) * t)) * 1 :=
                mul_le_mul_of_nonneg_right h1 zero_le_one
      _ = (1 - Real.exp (-(2 * α + β) * t)) * 1 := by ring
      _ ≤ (1 - Real.exp (-(2 * α + β) * t)) * r :=
          mul_le_mul_of_nonneg_left hr h1m_nonneg
  have hterm1 : Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) ≤
      Real.exp (-(2 * α + β) * t) * r :=
    mul_le_mul_of_nonneg_left h0 (le_of_lt (Real.exp_pos _))
  linarith

/-- Lemma 1 (`lem:iss-lyap`, ultimate convergence to `ℛ = {V ≤ 1}`): for every trajectory with
`w ∈ 𝒲`, there exists `T ≥ 0` such that `(ξ(t), ∂_z ξ(t), v(t), η(t)) ∈ ℛ` for all `t ≥ T`. -/
theorem lyapunov_sublevel_attracting {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    {V : ℝ → (ℝ → Fin n → ℝ) → (ℝ → Fin n → ℝ) → (Fin n_v → ℝ) → (Fin n_η → ℝ) → ℝ}
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {tr : ClassicalTrajectory sys} (hw : tr.w ∈ admissibleDisturbance)
    (hcont : ContinuousOn (fun t ↦ V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)) (Set.Ici 0))
    (hderiv : ∀ t > 0, ∃ dV,
      HasDerivAt (fun s ↦ V s (tr.ξ s) (tr.ξ_z s) (tr.v s) (tr.η s)) dV t ∧
      dV + (2 * α + β) * V t (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
        β * (tr.w t ⬝ᵥ tr.w t)) :
    ∃ T ≥ 0, ∀ t ≥ T, (tr.ξ t, tr.ξ_z t, tr.v t, tr.η t) ∈ lyapunovSublevel V t 1 := by
  have hγ : 0 < 2 * α + β := by linarith
  have hgap : 0 < 2 * α / (2 * α + β) := div_pos (by linarith) hγ
  set V0 := max (V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0)) 0
  have hV0_ge : V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) ≤ V0 := le_max_left _ _
  have hV0_nonneg : 0 ≤ V0 := le_max_right _ _
  have hT_exists : ∃ T ≥ 0, Real.exp (-(2 * α + β) * T) * V0 ≤ 2 * α / (2 * α + β) := by
    by_cases hV0z : V0 = 0
    · refine ⟨0, le_rfl, ?_⟩
      simp [hV0z, le_of_lt hgap]
    · have hV0pos : 0 < V0 := lt_of_le_of_ne hV0_nonneg (Ne.symm hV0z)
      set T := max 0 (Real.log (V0 / (2 * α / (2 * α + β))) / (2 * α + β))
      refine ⟨T, le_max_left _ _, ?_⟩
      have hlog : Real.log (V0 / (2 * α / (2 * α + β))) ≤ (2 * α + β) * T := by
        have h1 : Real.log (V0 / (2 * α / (2 * α + β))) / (2 * α + β) ≤ T := le_max_right _ _
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hγ)
        rwa [mul_div_cancel₀ _ (ne_of_gt hγ)] at h2
      have hexp : V0 / (2 * α / (2 * α + β)) ≤ Real.exp ((2 * α + β) * T) := by
        calc
          V0 / (2 * α / (2 * α + β))
            = Real.exp (Real.log (V0 / (2 * α / (2 * α + β)))) :=
              (Real.exp_log (div_pos hV0pos hgap)).symm
          _ ≤ Real.exp ((2 * α + β) * T) := Real.exp_le_exp.mpr hlog
      have hmul := mul_le_mul_of_nonneg_left hexp (le_of_lt (Real.exp_pos (-(2 * α + β) * T)))
      have hcancel : Real.exp (-(2 * α + β) * T) * Real.exp ((2 * α + β) * T) = 1 := by
        rw [← Real.exp_add]
        have hzero : -(2 * α + β) * T + (2 * α + β) * T = 0 := by ring
        rw [hzero, Real.exp_zero]
      rw [hcancel] at hmul
      have hmul2 := mul_le_mul_of_nonneg_right hmul (le_of_lt hgap)
      rw [mul_assoc, div_mul_cancel₀ _ (ne_of_gt hgap), one_mul] at hmul2
      exact hmul2
  rcases hT_exists with ⟨T, hT0, hTbound⟩
  refine ⟨T, hT0, ?_⟩
  intro t ht
  rw [mem_lyapunovSublevel_iff]
  have ht0 : 0 ≤ t := le_trans hT0 ht
  have hdec := lyapunov_value_decay hα hβ hw hcont hderiv t ht0
  have hwsq : signalInfNorm tr.w ^ 2 ≤ 1 := by
    have h1 := signalInfNorm_le_one hw
    have h0' := signalInfNorm_nonneg tr.w
    nlinarith
  have h1m_le : 1 - Real.exp (-(2 * α + β) * t) ≤ 1 := by
    linarith [Real.exp_pos (-(2 * α + β) * t)]
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-(2 * α + β) * t) := by
    have : Real.exp (-(2 * α + β) * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hexp_mono : Real.exp (-(2 * α + β) * t) ≤ Real.exp (-(2 * α + β) * T) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hterm1 : Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0) ≤
      2 * α / (2 * α + β) := by
    calc
      Real.exp (-(2 * α + β) * t) * V 0 (tr.ξ 0) (tr.ξ_z 0) (tr.v 0) (tr.η 0)
        ≤ Real.exp (-(2 * α + β) * t) * V0 :=
          mul_le_mul_of_nonneg_left hV0_ge (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-(2 * α + β) * T) * V0 :=
          mul_le_mul_of_nonneg_right hexp_mono hV0_nonneg
      _ ≤ 2 * α / (2 * α + β) := hTbound
  have hterm2 : (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) *
      signalInfNorm tr.w ^ 2 ≤ β / (2 * α + β) := by
    calc
      (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * signalInfNorm tr.w ^ 2
        ≤ (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) * 1 :=
          mul_le_mul_of_nonneg_left hwsq (mul_nonneg (le_of_lt (div_pos hβ hγ)) h1m_nonneg)
      _ = (β / (2 * α + β)) * (1 - Real.exp (-(2 * α + β) * t)) := mul_one _
      _ ≤ (β / (2 * α + β)) * 1 :=
          mul_le_mul_of_nonneg_left h1m_le (le_of_lt (div_pos hβ hγ))
      _ = β / (2 * α + β) := mul_one _
  have hsum : 2 * α / (2 * α + β) + β / (2 * α + β) = 1 := by
    field_simp [ne_of_gt hγ]
  linarith

/-- One-dimensional Agmon-type inequality on `[0, 1]` (Section 3, equation (17)):
for `f ∈ C¹([0, 1], ℝⁿ)` and all `z ∈ [0, 1]`,
`f(z)ᵀ f(z) ≤ 2 ‖f‖_{L₂}² + ‖f'‖_{L₂}²`. -/
theorem agmon_ineq_unit_interval {n : ℕ} {f f' : ℝ → Fin n → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hf' : ContinuousOn f' (Set.Icc 0 1))
    (hderiv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (f' z) z) :
    ∀ z ∈ Set.Icc (0 : ℝ) 1, f z ⬝ᵥ f z ≤ 2 * l2Norm f ^ 2 + l2Norm f' ^ 2 := by
  intro z hz
  rw [l2Norm_sq, l2Norm_sq]
  have hff_cont : ContinuousOn (fun x ↦ f x ⬝ᵥ f x) (Set.Icc 0 1) :=
    continuousOn_dotProduct hf hf
  have hff'_cont : ContinuousOn (fun x ↦ f' x ⬝ᵥ f' x) (Set.Icc 0 1) :=
    continuousOn_dotProduct hf' hf'
  have hcross_cont : ContinuousOn (fun x ↦ 2 * (f x ⬝ᵥ f' x)) (Set.Icc 0 1) :=
    continuousOn_const.mul (continuousOn_dotProduct hf hf')
  have hsum_cont : ContinuousOn (fun x ↦ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) (Set.Icc 0 1) :=
    hff_cont.add hff'_cont
  have hderiv_sq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun y ↦ f y ⬝ᵥ f y) (2 * (f x ⬝ᵥ f' x)) x := by
    intro x hx
    have hi : ∀ i : Fin n, HasDerivAt (fun y ↦ f y i * f y i) (2 * (f x i * f' x i)) x := by
      intro i
      have hd := (hasDerivAt_pi.mp (hderiv x hx)) i
      convert hd.mul hd using 1
      ring
    convert HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i) using 1
    · ext y; rfl
    · rw [dotProduct, Finset.mul_sum]
  have hamgm : ∀ x : ℝ, |2 * (f x ⬝ᵥ f' x)| ≤ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x := by
    intro x
    have h1 : 2 * (f x ⬝ᵥ f' x) ≤ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x := by
      have hsq : 0 ≤ ∑ i : Fin n, (f x i - f' x i) ^ 2 :=
        Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
      have hexp : ∑ i : Fin n, (f x i - f' x i) ^ 2 =
          f x ⬝ᵥ f x + f' x ⬝ᵥ f' x - 2 * (f x ⬝ᵥ f' x) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        ring
      linarith
    have h2 : -(2 * (f x ⬝ᵥ f' x)) ≤ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x := by
      have hsq : 0 ≤ ∑ i : Fin n, (f x i + f' x i) ^ 2 :=
        Finset.sum_nonneg (fun i _ ↦ sq_nonneg _)
      have hexp : ∑ i : Fin n, (f x i + f' x i) ^ 2 =
          f x ⬝ᵥ f x + f' x ⬝ᵥ f' x + 2 * (f x ⬝ᵥ f' x) := by
        simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        ring
      linarith
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hpt : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      f z ⬝ᵥ f z - f s ⬝ᵥ f s ≤
        ∫ x in (0 : ℝ)..1, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) := by
    intro s hs
    have hbound : ∀ a b : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 → a ≤ b →
        |f b ⬝ᵥ f b - f a ⬝ᵥ f a| ≤
          ∫ x in (0 : ℝ)..1, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) := by
      intro a b ha hb hab
      have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
        ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
      have hsub_oo : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦
        ⟨lt_of_le_of_lt ha.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
      have hint_cross : IntervalIntegrable (fun x ↦ 2 * (f x ⬝ᵥ f' x)) volume a b :=
        (hcross_cont.mono (by rwa [Set.uIcc_of_le hab])).intervalIntegrable
      have hftc : ∫ x in a..b, 2 * (f x ⬝ᵥ f' x) = f b ⬝ᵥ f b - f a ⬝ᵥ f a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
          (hff_cont.mono hsub) (fun x hx ↦ hderiv_sq x (hsub_oo hx)) hint_cross
      rw [← hftc]
      have hsum_int_ab : IntervalIntegrable (fun x ↦ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) volume a b :=
        (hsum_cont.mono (by rwa [Set.uIcc_of_le hab])).intervalIntegrable
      have hsum_int_0a : IntervalIntegrable (fun x ↦ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) volume 0 a :=
        (hsum_cont.mono (by
          rw [Set.uIcc_of_le ha.1]
          exact fun x hx ↦ ⟨hx.1, le_trans hx.2 ha.2⟩)).intervalIntegrable
      have hsum_int_b1 : IntervalIntegrable (fun x ↦ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) volume b 1 :=
        (hsum_cont.mono (by
          rw [Set.uIcc_of_le hb.2]
          exact fun x hx ↦ ⟨le_trans hb.1 hx.1, hx.2⟩)).intervalIntegrable
      have hle_ab : |∫ x in a..b, 2 * (f x ⬝ᵥ f' x)| ≤
          ∫ x in a..b, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) := by
        calc
          |∫ x in a..b, 2 * (f x ⬝ᵥ f' x)|
            ≤ ∫ x in a..b, |2 * (f x ⬝ᵥ f' x)| :=
              intervalIntegral.abs_integral_le_integral_abs hab
          _ ≤ ∫ x in a..b, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) :=
              intervalIntegral.integral_mono_on hab hint_cross.abs hsum_int_ab
                (fun x _ ↦ hamgm x)
      have hnonneg_0a : 0 ≤ ∫ x in (0 : ℝ)..a, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) :=
        intervalIntegral.integral_nonneg ha.1
          (fun x _ ↦ add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _))
      have hnonneg_b1 : 0 ≤ ∫ x in b..1, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) :=
        intervalIntegral.integral_nonneg hb.2
          (fun x _ ↦ add_nonneg (dotProduct_self_nonneg _) (dotProduct_self_nonneg _))
      have hsplit1 : (∫ x in (0 : ℝ)..a, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x)) +
          (∫ x in a..b, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x)) =
          ∫ x in (0 : ℝ)..b, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) :=
        intervalIntegral.integral_add_adjacent_intervals hsum_int_0a hsum_int_ab
      have hsum_int_0b : IntervalIntegrable (fun x ↦ f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) volume 0 b :=
        (hsum_cont.mono (by
          rw [Set.uIcc_of_le hb.1]
          exact fun x hx ↦ ⟨hx.1, le_trans hx.2 hb.2⟩)).intervalIntegrable
      have hsplit2 : (∫ x in (0 : ℝ)..b, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x)) +
          (∫ x in b..1, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x)) =
          ∫ x in (0 : ℝ)..1, (f x ⬝ᵥ f x + f' x ⬝ᵥ f' x) :=
        intervalIntegral.integral_add_adjacent_intervals hsum_int_0b hsum_int_b1
      linarith
    rcases le_total s z with hsz | hzs
    · exact le_trans (le_abs_self _) (hbound s z hs hz hsz)
    · have h := hbound z s hz hs hzs
      rw [abs_sub_comm] at h
      exact le_trans (le_abs_self _) h
  have hff_int : IntervalIntegrable (fun x ↦ f x ⬝ᵥ f x) volume 0 1 :=
    (hff_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hff'_int : IntervalIntegrable (fun x ↦ f' x ⬝ᵥ f' x) volume 0 1 :=
    (hff'_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hint_mono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
    (intervalIntegrable_const.sub hff_int) intervalIntegrable_const hpt
  rw [intervalIntegral.integral_sub intervalIntegrable_const hff_int,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_add hff_int hff'_int] at hint_mono
  simp only [sub_zero, one_smul] at hint_mono
  linarith

/-- Spatial supremum norm bound (Section 3, equation (18)):
`‖ξ(t, ·)‖_{sup}² ≤ 2 ‖(ξ, ∂_z ξ, v, η)(t)‖_X²`. -/
theorem supNorm_sq_le_two_mul_h1Norm_sq {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 ≤ t) :
    supNorm (tr.ξ t) ^ 2 ≤ 2 * tr.normAt t ^ 2 := by
  have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1,
      eucNorm (tr.ξ t z) ≤ Real.sqrt 2 * tr.normAt t := by
    intro z hz
    have hag := agmon_ineq_unit_interval (tr.ξ_cont_z ht) (tr.ξ_z_cont_z ht)
      (tr.hasDerivAt_ξ_z t ht) z hz
    have hsq : eucNorm (tr.ξ t z) ^ 2 ≤ (Real.sqrt 2 * tr.normAt t) ^ 2 := by
      rw [eucNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        ClassicalTrajectory.normAt_def, h1Norm_def]
      have ha : 0 ≤ l2Norm (tr.ξ t) := l2Norm_nonneg _
      have hb : 0 ≤ l2Norm (tr.ξ_z t) := l2Norm_nonneg _
      have hc : 0 ≤ eucNorm (tr.v t) := eucNorm_nonneg _
      have hd : 0 ≤ eucNorm (tr.η t) := eucNorm_nonneg _
      nlinarith
    have hnonneg : 0 ≤ Real.sqrt 2 * tr.normAt t := by
      rw [ClassicalTrajectory.normAt_def]
      exact mul_nonneg (Real.sqrt_nonneg _) (h1Norm_nonneg _ _ _ _)
    nlinarith [eucNorm_nonneg (tr.ξ t z),
      sq_nonneg (eucNorm (tr.ξ t z) - Real.sqrt 2 * tr.normAt t)]
  have hsup_le : supNorm (tr.ξ t) ≤ Real.sqrt 2 * tr.normAt t := by
    rw [supNorm_def]
    apply csSup_le
    · exact ⟨eucNorm (tr.ξ t 0), 0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact hpt z hz
  have hsup_nonneg : 0 ≤ supNorm (tr.ξ t) := by
    rw [supNorm_def]
    have hbdd : BddAbove ((fun z ↦ eucNorm (tr.ξ t z)) '' Set.Icc (0 : ℝ) 1) :=
      ⟨Real.sqrt 2 * tr.normAt t, by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩
    exact le_trans (eucNorm_nonneg (tr.ξ t 0))
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  calc
    supNorm (tr.ξ t) ^ 2
      ≤ (Real.sqrt 2 * tr.normAt t) ^ 2 := sq_le_sq' (by linarith) hsup_le
    _ = 2 * tr.normAt t ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Spatial supremum norm bound from a Lyapunov sublevel bound (Section 3, equations (19)–(20)):
if `ε₁ ‖x(t)‖_X² ≤ V(t) ≤ r`, then `‖ξ(t, ·)‖_{sup} ≤ √(2 r / ε₁)`. -/
theorem supNorm_le_of_lyapunov_le {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t ε₁ r Vval : ℝ} (ht : 0 ≤ t)
    (hε₁ : 0 < ε₁) (hlow : ε₁ * tr.normAt t ^ 2 ≤ Vval) (hupp : Vval ≤ r) :
    supNorm (tr.ξ t) ≤ Real.sqrt (2 * r / ε₁) := by
  have hsq : supNorm (tr.ξ t) ^ 2 ≤ 2 * r / ε₁ := by
    have h1 := supNorm_sq_le_two_mul_h1Norm_sq tr ht
    have h2 : tr.normAt t ^ 2 ≤ r / ε₁ := (le_div_iff₀' hε₁).mpr (le_trans hlow hupp)
    calc
      supNorm (tr.ξ t) ^ 2 ≤ 2 * tr.normAt t ^ 2 := h1
      _ ≤ 2 * (r / ε₁) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 * r / ε₁ := by ring
  have hsup_nonneg : 0 ≤ supNorm (tr.ξ t) := by
    have hpt : ∀ z ∈ Set.Icc (0 : ℝ) 1, eucNorm (tr.ξ t z) ≤ Real.sqrt 2 * tr.normAt t := by
      intro z hz
      have hag := agmon_ineq_unit_interval (tr.ξ_cont_z ht) (tr.ξ_z_cont_z ht)
        (tr.hasDerivAt_ξ_z t ht) z hz
      have hsq' : eucNorm (tr.ξ t z) ^ 2 ≤ (Real.sqrt 2 * tr.normAt t) ^ 2 := by
        rw [eucNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
          ClassicalTrajectory.normAt_def, h1Norm_def]
        have ha : 0 ≤ l2Norm (tr.ξ t) := l2Norm_nonneg _
        have hb : 0 ≤ l2Norm (tr.ξ_z t) := l2Norm_nonneg _
        have hc : 0 ≤ eucNorm (tr.v t) := eucNorm_nonneg _
        have hd : 0 ≤ eucNorm (tr.η t) := eucNorm_nonneg _
        nlinarith
      have hnonneg : 0 ≤ Real.sqrt 2 * tr.normAt t := by
        rw [ClassicalTrajectory.normAt_def]
        exact mul_nonneg (Real.sqrt_nonneg _) (h1Norm_nonneg _ _ _ _)
      nlinarith [eucNorm_nonneg (tr.ξ t z)]
    rw [supNorm_def]
    have hbdd : BddAbove ((fun z ↦ eucNorm (tr.ξ t z)) '' Set.Icc (0 : ℝ) 1) :=
      ⟨Real.sqrt 2 * tr.normAt t, by rintro _ ⟨z, hz, rfl⟩; exact hpt z hz⟩
    exact le_trans (eucNorm_nonneg (tr.ξ t 0))
      (le_csSup hbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
  calc
    supNorm (tr.ξ t) = Real.sqrt (supNorm (tr.ξ t) ^ 2) := (Real.sqrt_sq hsup_nonneg).symm
    _ ≤ Real.sqrt (2 * r / ε₁) := Real.sqrt_le_sqrt hsq

/-- Spectral quadratic-form bounds for a real positive-definite matrix `P`:
there exist `0 < p ≤ q` such that `p (xᵀ x) ≤ xᵀ P x ≤ q (xᵀ x)` for all `x`. -/
theorem posDef_quadForm_bounds {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ} (hP : P.PosDef) :
    ∃ p > 0, ∃ q > 0, ∀ x : Fin k → ℝ,
      p * (x ⬝ᵥ x) ≤ x ⬝ᵥ P *ᵥ x ∧ x ⬝ᵥ P *ᵥ x ≤ q * (x ⬝ᵥ x) := by
  by_cases hk : k = 0
  · subst hk
    refine ⟨1, one_pos, 1, one_pos, fun x ↦ by simp [dotProduct]⟩
  · let S : Set (EuclideanSpace ℝ (Fin k)) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      let e0 : EuclideanSpace ℝ (Fin k) :=
        WithLp.toLp 2 (fun i : Fin k ↦ if i = ⟨0, Nat.pos_of_ne_zero hk⟩ then 1 else 0)
      refine ⟨e0, ?_⟩
      simp [S, e0, EuclideanSpace.norm_eq]
    let qf : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ (WithLp.ofLp u) ⬝ᵥ P *ᵥ (WithLp.ofLp u)
    have hqf_cont : Continuous qf := by
      have hcoord : ∀ i : Fin k, Continuous (fun u : EuclideanSpace ℝ (Fin k) ↦ WithLp.ofLp u i) :=
        fun i ↦ (EuclideanSpace.proj i).continuous
      have hmv : ∀ i : Fin k, Continuous (fun u : EuclideanSpace ℝ (Fin k) ↦
          (P *ᵥ WithLp.ofLp u) i) := fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        exact continuous_sum_fin (fun j ↦ continuous_const.mul (hcoord j))
      simpa [qf, dotProduct] using
        continuous_sum_fin (fun i ↦ (hcoord i).mul (hmv i))
    rcases hS_comp.exists_isMinOn hS_ne hqf_cont.continuousOn with ⟨umin, huminS, hmin⟩
    rcases hS_comp.exists_isMaxOn hS_ne hqf_cont.continuousOn with ⟨umax, humaxS, hmax⟩
    have humin_ne : WithLp.ofLp umin ≠ 0 := by
      intro hzero
      have hnorm : ‖umin‖ = 1 := by simpa [S, Metric.mem_sphere] using huminS
      have h0 : umin = 0 := by
        ext i
        exact congrFun hzero i
      simp [h0] at hnorm
    have hp : 0 < qf umin := by
      have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 humin_ne
      simpa [qf] using hpos
    have hq : 0 < qf umax := lt_of_lt_of_le hp (hmax huminS)
    refine ⟨qf umin, hp, qf umax, hq, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · subst hx
      simp [dotProduct]
    · set r := eucNorm x
      have hr : 0 < r := by
        have hpos : 0 < x ⬝ᵥ x := by
          have : x ⬝ᵥ x ≠ 0 := by
            intro h0
            apply hx
            ext i
            have hsum : ∑ j : Fin k, x j * x j = 0 := h0
            have hge : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ x j * x j :=
              fun j _ ↦ mul_self_nonneg _
            have hi := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum i (Finset.mem_univ i)
            exact mul_self_eq_zero.mp hi
          exact lt_of_le_of_ne (dotProduct_self_nonneg x) (Ne.symm this)
        change 0 < eucNorm x
        rw [eucNorm_eq_sqrt_dotProduct]
        exact Real.sqrt_pos.mpr hpos
      let u : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (r⁻¹ • x)
      have huS : u ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right]
        have hsq : ‖u‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hsum : ∑ i : Fin k, ‖r⁻¹ * x i‖ ^ 2 = r⁻¹ ^ 2 * (x ⬝ᵥ x) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ ↦ ?_)
            rw [Real.norm_eq_abs, sq_abs]
            ring
          have hgoal : ∑ i : Fin k, ‖u i‖ ^ 2 = r⁻¹ ^ 2 * (x ⬝ᵥ x) := by
            simpa [u, Pi.smul_apply, smul_eq_mul] using hsum
          rw [hgoal, ← eucNorm_sq]
          change r⁻¹ ^ 2 * r ^ 2 = 1
          rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (ne_of_gt hr))]
        nlinarith [norm_nonneg u]
      have hscale : x ⬝ᵥ P *ᵥ x = r ^ 2 * qf u := by
        have hx_eq : x = r • WithLp.ofLp u := by
          ext i
          simp [u, mul_inv_cancel_left₀ (ne_of_gt hr)]
        conv_lhs => rw [hx_eq]
        simp only [qf, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      have hxx : x ⬝ᵥ x = r ^ 2 := (eucNorm_sq x).symm
      have hmin' : qf umin ≤ qf u := hmin huS
      have hmax' : qf u ≤ qf umax := hmax huS
      rw [hxx, hscale]
      exact ⟨by nlinarith [sq_nonneg r], by nlinarith [sq_nonneg r]⟩

/-- Quadratic equivalence bounds for `V = V₁ + V₂ + V₃ + V₄` (proof equation (25), repaired with
the factor `1 / 4` on the lower bound for the sum norm `‖·‖_X`). -/
theorem quadraticLyapunov_bounds {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {p₁ p₂ : Fin n → ℝ} (hp₁ : ∀ i, 0 < p₁ i) (hp₂ : ∀ i, 0 < p₂ i)
    {P₃ : Matrix (Fin n_η) (Fin n_η) ℝ} {P₄ : Matrix (Fin n_v) (Fin n_v) ℝ}
    (hP₃ : P₃.PosDef) (hP₄ : P₄.PosDef) :
    ∃ ε₁ > 0, ∃ ε₂ > 0,
      ∀ tr : ClassicalTrajectory sys, ∀ t ≥ 0,
        ε₁ * tr.normAt t ^ 2 ≤
          quadraticLyapunov μ₁ μ₂ p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ∧
        quadraticLyapunov μ₁ μ₂ p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t) ≤
          ε₂ * tr.normAt t ^ 2 := by
  have hD₁ : (Matrix.diagonal p₁).PosDef := (Matrix.posDef_diagonal_iff).mpr hp₁
  have hD₂ : (Matrix.diagonal p₂).PosDef := (Matrix.posDef_diagonal_iff).mpr hp₂
  rcases posDef_quadForm_bounds hD₁ with ⟨a₁, ha₁, b₁, hb₁, h1⟩
  rcases posDef_quadForm_bounds hD₂ with ⟨a₂, ha₂, b₂, hb₂, h2⟩
  rcases posDef_quadForm_bounds hP₃ with ⟨a₃, ha₃, b₃, hb₃, h3⟩
  rcases posDef_quadForm_bounds hP₄ with ⟨a₄, ha₄, b₄, hb₄, h4⟩
  set c := min (min (Real.exp (-μ₁) * a₁) (Real.exp (-μ₂) * a₂)) (min a₃ a₄)
  set d := max (max b₁ b₂) (max b₃ b₄)
  have hc : 0 < c := by
    simp only [c, lt_min_iff]
    exact ⟨⟨mul_pos (Real.exp_pos _) ha₁, mul_pos (Real.exp_pos _) ha₂⟩, ha₃, ha₄⟩
  have hd : 0 < d := by
    simp only [d, lt_max_iff]
    left; left; exact hb₁
  refine ⟨c / 4, by linarith, d, hd, fun tr t ht ↦ ?_⟩
  rw [quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def, lyapunovV3_def, lyapunovV4_def,
    ClassicalTrajectory.normAt_def, h1Norm_def]
  have hξ_int : IntervalIntegrable (fun z ↦ tr.ξ t z ⬝ᵥ tr.ξ t z) volume 0 1 :=
    ((continuousOn_dotProduct (tr.ξ_cont_z ht) (tr.ξ_cont_z ht)).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hξz_int : IntervalIntegrable (fun z ↦ tr.ξ_z t z ⬝ᵥ tr.ξ_z t z) volume 0 1 :=
    ((continuousOn_dotProduct (tr.ξ_z_cont_z ht) (tr.ξ_z_cont_z ht)).mono
      (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hV1_cont : ContinuousOn
      (fun z ↦ Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z))
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    exact continuousOn_dotProduct (tr.ξ_cont_z ht)
      (continuousOn_mulVec (Matrix.diagonal p₁) (tr.ξ_cont_z ht))
  have hV2_cont : ContinuousOn
      (fun z ↦ Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z))
      (Set.Icc 0 1) := by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    exact continuousOn_dotProduct (tr.ξ_z_cont_z ht)
      (continuousOn_mulVec (Matrix.diagonal p₂) (tr.ξ_z_cont_z ht))
  have hV1_int : IntervalIntegrable
      (fun z ↦ Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z)) volume 0 1 :=
    (hV1_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hV2_int : IntervalIntegrable
      (fun z ↦ Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z))
      volume 0 1 :=
    (hV2_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hV1_low : Real.exp (-μ₁) * a₁ * l2Norm (tr.ξ t) ^ 2 ≤
      ∫ z in (0 : ℝ)..1, Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z) := by
    rw [l2Norm_sq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hξ_int.const_mul _) hV1_int
    intro z hz
    have hexp : Real.exp (-μ₁) ≤ Real.exp (-μ₁ * z) := Real.exp_le_exp.mpr (by nlinarith [hz.2])
    have hq := (h1 (tr.ξ t z)).1
    have hq0 : 0 ≤ tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z :=
      le_trans (mul_nonneg (le_of_lt ha₁) (dotProduct_self_nonneg _)) hq
    calc
      Real.exp (-μ₁) * a₁ * (tr.ξ t z ⬝ᵥ tr.ξ t z)
        = Real.exp (-μ₁) * (a₁ * (tr.ξ t z ⬝ᵥ tr.ξ t z)) := by ring
      _ ≤ Real.exp (-μ₁) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z) :=
          mul_le_mul_of_nonneg_left hq (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z) :=
          mul_le_mul_of_nonneg_right hexp hq0
  have hV1_upp : (∫ z in (0 : ℝ)..1,
        Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z)) ≤
      b₁ * l2Norm (tr.ξ t) ^ 2 := by
    rw [l2Norm_sq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hV1_int (hξ_int.const_mul _)
    intro z hz
    have hexp : Real.exp (-μ₁ * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hz.1])
    have hq := (h1 (tr.ξ t z)).2
    have hq0 : 0 ≤ tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z :=
      le_trans (mul_nonneg (le_of_lt ha₁) (dotProduct_self_nonneg _)) (h1 (tr.ξ t z)).1
    calc
      Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z)
        ≤ 1 * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z) :=
          mul_le_mul_of_nonneg_right hexp hq0
      _ = tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z := one_mul _
      _ ≤ b₁ * (tr.ξ t z ⬝ᵥ tr.ξ t z) := hq
  have hV2_low : Real.exp (-μ₂) * a₂ * l2Norm (tr.ξ_z t) ^ 2 ≤
      ∫ z in (0 : ℝ)..1, Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z) := by
    rw [l2Norm_sq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one (hξz_int.const_mul _) hV2_int
    intro z hz
    have hexp : Real.exp (-μ₂) ≤ Real.exp (-μ₂ * z) := Real.exp_le_exp.mpr (by nlinarith [hz.2])
    have hq := (h2 (tr.ξ_z t z)).1
    have hq0 : 0 ≤ tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z :=
      le_trans (mul_nonneg (le_of_lt ha₂) (dotProduct_self_nonneg _)) hq
    calc
      Real.exp (-μ₂) * a₂ * (tr.ξ_z t z ⬝ᵥ tr.ξ_z t z)
        = Real.exp (-μ₂) * (a₂ * (tr.ξ_z t z ⬝ᵥ tr.ξ_z t z)) := by ring
      _ ≤ Real.exp (-μ₂) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z) :=
          mul_le_mul_of_nonneg_left hq (le_of_lt (Real.exp_pos _))
      _ ≤ Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z) :=
          mul_le_mul_of_nonneg_right hexp hq0
  have hV2_upp : (∫ z in (0 : ℝ)..1,
        Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z)) ≤
      b₂ * l2Norm (tr.ξ_z t) ^ 2 := by
    rw [l2Norm_sq, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on zero_le_one hV2_int (hξz_int.const_mul _)
    intro z hz
    have hexp : Real.exp (-μ₂ * z) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hz.1])
    have hq := (h2 (tr.ξ_z t z)).2
    have hq0 : 0 ≤ tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z :=
      le_trans (mul_nonneg (le_of_lt ha₂) (dotProduct_self_nonneg _)) (h2 (tr.ξ_z t z)).1
    calc
      Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z)
        ≤ 1 * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z) :=
          mul_le_mul_of_nonneg_right hexp hq0
      _ = tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z := one_mul _
      _ ≤ b₂ * (tr.ξ_z t z ⬝ᵥ tr.ξ_z t z) := hq
  have hc1 : c * l2Norm (tr.ξ t) ^ 2 ≤ Real.exp (-μ₁) * a₁ * l2Norm (tr.ξ t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (min_le_left _ _)) (sq_nonneg _)
  have hc2 : c * l2Norm (tr.ξ_z t) ^ 2 ≤ Real.exp (-μ₂) * a₂ * l2Norm (tr.ξ_z t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (min_le_left _ _) (min_le_right _ _)) (sq_nonneg _)
  have hc3 : c * eucNorm (tr.η t) ^ 2 ≤ a₃ * eucNorm (tr.η t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (sq_nonneg _)
  have hc4 : c * eucNorm (tr.v t) ^ 2 ≤ a₄ * eucNorm (tr.v t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_right _ _)) (sq_nonneg _)
  have hd1 : b₁ * l2Norm (tr.ξ t) ^ 2 ≤ d * l2Norm (tr.ξ t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_left _ _)) (sq_nonneg _)
  have hd2 : b₂ * l2Norm (tr.ξ_z t) ^ 2 ≤ d * l2Norm (tr.ξ_z t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_left _ _)) (sq_nonneg _)
  have hd3 : b₃ * eucNorm (tr.η t) ^ 2 ≤ d * eucNorm (tr.η t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _)
  have hd4 : b₄ * eucNorm (tr.v t) ^ 2 ≤ d * eucNorm (tr.v t) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _)) (sq_nonneg _)
  have hcs : (l2Norm (tr.ξ t) + l2Norm (tr.ξ_z t) + eucNorm (tr.v t) + eucNorm (tr.η t)) ^ 2 ≤
      4 * (l2Norm (tr.ξ t) ^ 2 + l2Norm (tr.ξ_z t) ^ 2 +
        eucNorm (tr.v t) ^ 2 + eucNorm (tr.η t) ^ 2) := by
    nlinarith [sq_nonneg (l2Norm (tr.ξ t) - l2Norm (tr.ξ_z t)),
      sq_nonneg (l2Norm (tr.ξ t) - eucNorm (tr.v t)),
      sq_nonneg (l2Norm (tr.ξ t) - eucNorm (tr.η t)),
      sq_nonneg (l2Norm (tr.ξ_z t) - eucNorm (tr.v t)),
      sq_nonneg (l2Norm (tr.ξ_z t) - eucNorm (tr.η t)),
      sq_nonneg (eucNorm (tr.v t) - eucNorm (tr.η t))]
  have hsum_le_sq : l2Norm (tr.ξ t) ^ 2 + l2Norm (tr.ξ_z t) ^ 2 +
      eucNorm (tr.v t) ^ 2 + eucNorm (tr.η t) ^ 2 ≤
      (l2Norm (tr.ξ t) + l2Norm (tr.ξ_z t) + eucNorm (tr.v t) + eucNorm (tr.η t)) ^ 2 := by
    nlinarith [l2Norm_nonneg (tr.ξ t), l2Norm_nonneg (tr.ξ_z t),
      eucNorm_nonneg (tr.v t), eucNorm_nonneg (tr.η t)]
  have hv3 := h3 (tr.η t)
  have hv4 := h4 (tr.v t)
  rw [← eucNorm_sq] at hv3 hv4
  constructor
  · have hstep1 : c / 4 *
        (l2Norm (tr.ξ t) + l2Norm (tr.ξ_z t) + eucNorm (tr.v t) + eucNorm (tr.η t)) ^ 2 ≤
        c * (l2Norm (tr.ξ t) ^ 2 + l2Norm (tr.ξ_z t) ^ 2 +
          eucNorm (tr.v t) ^ 2 + eucNorm (tr.η t) ^ 2) := by
      have := mul_le_mul_of_nonneg_left hcs (by linarith : 0 ≤ c / 4)
      linarith
    linarith [hV1_low, hV2_low, hv3.1, hv4.1, hc1, hc2, hc3, hc4]
  · have hstep2 : d * (l2Norm (tr.ξ t) ^ 2 + l2Norm (tr.ξ_z t) ^ 2 +
        eucNorm (tr.v t) ^ 2 + eucNorm (tr.η t) ^ 2) ≤
        d * (l2Norm (tr.ξ t) + l2Norm (tr.ξ_z t) + eucNorm (tr.v t) + eucNorm (tr.η t)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsum_le_sq (le_of_lt hd)
    linarith [hV1_upp, hV2_upp, hv3.2, hv4.2, hd1, hd2, hd3, hd4]

/-- Sharpness counterexample to the unscaled lower-bound constant
`ε₁ = min{e^{-μ₁} p₁, e^{-μ₂} p₂, p₃, p₄}` in proof equation (25) (`line 363`):
taking `μ₁ = μ₂ = 1`, `P₁ = P₂ = e · I₁`, `P₃ = P₄ = I₁`, `ξ = ∂_z ξ = 0`, `v = η = 1` gives
`ε₁ = 1`, `‖(ξ, ∂_z ξ, v, η)‖_X = 2`, and `V = 2 < 4 = ε₁ ‖(ξ, ∂_z ξ, v, η)‖_X²`. -/
theorem proof_eq25_epsilon1_counterexample :
    let μ₁ : ℝ := 1
    let μ₂ : ℝ := 1
    let p₁ : Fin 1 → ℝ := fun _ ↦ Real.exp 1
    let p₂ : Fin 1 → ℝ := fun _ ↦ Real.exp 1
    let P₃ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P₄ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let ε₁Lit : ℝ := min (min (Real.exp (-μ₁) * Real.exp 1) (Real.exp (-μ₂) * Real.exp 1))
      (min 1 1)
    let ξ : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let ξ_z : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let v : Fin 1 → ℝ := fun _ ↦ 1
    let η : Fin 1 → ℝ := fun _ ↦ 1
    (∀ i, 0 < p₁ i) ∧ (∀ i, 0 < p₂ i) ∧ P₃.PosDef ∧ P₄.PosDef ∧
      quadraticLyapunov μ₁ μ₂ p₁ p₂ P₃ P₄ ξ ξ_z v η < ε₁Lit * h1Norm ξ ξ_z v η ^ 2 := by
  refine ⟨fun _ ↦ Real.exp_pos 1, fun _ ↦ Real.exp_pos 1, Matrix.PosDef.one, Matrix.PosDef.one, ?_⟩
  have he : Real.exp (-1) * Real.exp 1 = 1 := by
    rw [← Real.exp_add]
    simp
  have hl2 : l2Norm (fun (_ : ℝ) (_ : Fin 1) ↦ (0 : ℝ)) = 0 := by
    rw [l2Norm_def]
    simp [dotProduct]
  have heuc : eucNorm (fun _ : Fin 1 ↦ (1 : ℝ)) = 1 := by
    rw [eucNorm_eq_sqrt_dotProduct]
    simp [dotProduct]
  rw [quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def, lyapunovV3_def, lyapunovV4_def,
    h1Norm_def, he]
  simp only [min_self, hl2, heuc, Matrix.one_mulVec, dotProduct, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, mul_zero, zero_mul,
    intervalIntegral.integral_zero, add_zero, zero_add]
  norm_num

/-- Continuity of a weighted spatial integral `t ↦ ∫₀¹ e^{-μ z} u(t, z)ᵀ diag(p) u(t, z) dz`
on `[0, ∞)` when `u` is continuous on `[0, ∞) × [0, 1]`. -/
theorem continuousOn_weighted_energy {n : ℕ} (μ : ℝ) (p : Fin n → ℝ)
    {u : ℝ → ℝ → Fin n → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Set.Ici 0 ×ˢ Set.Icc 0 1)) :
    ContinuousOn
      (fun t ↦ ∫ z in (0 : ℝ)..1, Real.exp (-μ * z) * (u t z ⬝ᵥ Matrix.diagonal p *ᵥ u t z))
      (Set.Ici 0) := by
  let F : ℝ × ℝ → ℝ := fun q ↦
    Real.exp (-μ * q.2) * (u q.1 q.2 ⬝ᵥ Matrix.diagonal p *ᵥ u q.1 q.2)
  have hF_cont : ContinuousOn F (Set.Ici 0 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.mul ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn
    · exact continuousOn_dotProduct hu (continuousOn_mulVec (Matrix.diagonal p) hu)
  intro t₀ ht₀
  rw [ContinuousWithinAt]
  have hbox : ContinuousOn F (Set.Icc (max 0 (t₀ - 1)) (t₀ + 1) ×ˢ Set.Icc 0 1) :=
    hF_cont.mono (Set.prod_mono (fun t ht ↦ le_trans (le_max_left _ _) ht.1) Set.Subset.rfl)
  have hcomp : IsCompact (Set.Icc (max 0 (t₀ - 1)) (t₀ + 1) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn hbox with ⟨C, hC⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hct : ContinuousOn (fun z ↦ F (t, z)) (Set.Icc 0 1) :=
      hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz ↦ ⟨ht, hz⟩)
    have hct_uIoc : ContinuousOn (fun z ↦ F (t, z)) (Set.uIoc 0 1) :=
      hct.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
    exact hct_uIoc.aestronglyMeasurable measurableSet_uIoc
  · have hmem : Set.Icc (max 0 (t₀ - 1)) (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ici 0) := by
      have h1 : Set.Ioo (t₀ - 1) (t₀ + 1) ∈ nhds t₀ := Ioo_mem_nhds (by linarith) (by linarith)
      have h2 : Set.Ici 0 ∩ Set.Ioo (t₀ - 1) (t₀ + 1) ∈ nhdsWithin t₀ (Set.Ici 0) :=
        inter_mem_nhdsWithin _ h1
      exact Filter.mem_of_superset h2 (fun t ht ↦ ⟨max_le ht.1 (le_of_lt ht.2.1), le_of_lt ht.2.2⟩)
    filter_upwards [hmem] with t ht
    filter_upwards with z hz
    rw [Set.uIoc_of_le zero_le_one] at hz
    exact hC (t, z) ⟨ht, Set.Ioc_subset_Icc_self hz⟩
  · exact intervalIntegrable_const
  · filter_upwards with z hz
    rw [Set.uIoc_of_le zero_le_one] at hz
    have hct : ContinuousOn (fun t ↦ F (t, z)) (Set.Ici 0) :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht ↦ ⟨ht, Set.Ioc_subset_Icc_self hz⟩)
    exact hct t₀ ht₀

/-- Continuity of `t ↦ quadraticLyapunov μ₁ μ₂ p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t)`
on `[0, ∞)` along any classical trajectory. -/
theorem continuousOn_quadraticLyapunov {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (μ₁ μ₂ : ℝ) (p₁ p₂ : Fin n → ℝ)
    (P₃ : Matrix (Fin n_η) (Fin n_η) ℝ) (P₄ : Matrix (Fin n_v) (Fin n_v) ℝ)
    (tr : ClassicalTrajectory sys) :
    ContinuousOn
      (fun t ↦ quadraticLyapunov μ₁ μ₂ p₁ p₂ P₃ P₄ (tr.ξ t) (tr.ξ_z t) (tr.v t) (tr.η t))
      (Set.Ici 0) := by
  have hV1 := continuousOn_weighted_energy μ₁ p₁ tr.ξ_cont
  have hV2 := continuousOn_weighted_energy μ₂ p₂ tr.ξ_z_cont
  have hV3 : ContinuousOn (fun t ↦ tr.η t ⬝ᵥ P₃ *ᵥ tr.η t) (Set.Ici 0) :=
    continuousOn_dotProduct tr.η_cont (continuousOn_mulVec P₃ tr.η_cont)
  have hV4 : ContinuousOn (fun t ↦ tr.v t ⬝ᵥ P₄ *ᵥ tr.v t) (Set.Ici 0) :=
    continuousOn_dotProduct tr.v_cont (continuousOn_mulVec P₄ tr.v_cont)
  have hsum : ContinuousOn
      (fun t ↦ (∫ z in (0 : ℝ)..1,
          Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ Matrix.diagonal p₁ *ᵥ tr.ξ t z)) +
        (∫ z in (0 : ℝ)..1,
          Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ Matrix.diagonal p₂ *ᵥ tr.ξ_z t z)) +
        (tr.η t ⬝ᵥ P₃ *ᵥ tr.η t) + (tr.v t ⬝ᵥ P₄ *ᵥ tr.v t))
      (Set.Ici 0) := ((hV1.add hV2).add hV3).add hV4
  refine hsum.congr (fun t _ ↦ ?_)
  rw [quadraticLyapunov_def, lyapunovV1_def, lyapunovV2_def, lyapunovV3_def, lyapunovV4_def]

/-- Generic weighted transport energy derivative (unifies Steps (i) and (ii) of Section 4):
for `u, u_z` solving `∂_t u = -Λ u_z` on `(0, ∞) × [0, 1]` with `∂_z u = u_z` on `(0, 1)`,
`d/dt ∫₀¹ e^{-μ z} uᵀ P u dz = -e^{-μ} u(t,1)ᵀ Λ P u(t,1) + u(t,0)ᵀ Λ P u(t,0)
  - μ ∫₀¹ e^{-μ z} uᵀ P Λ u dz`. -/
theorem hasDerivAt_weighted_transport_energy {n : ℕ} (μ : ℝ) (lam p : Fin n → ℝ)
    {u u_z : ℝ → ℝ → Fin n → ℝ}
    (hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Set.Ici 0 ×ˢ Set.Icc 0 1))
    (huz_cont : ContinuousOn (fun q : ℝ × ℝ ↦ u_z q.1 q.2) (Set.Ici 0 ×ˢ Set.Icc 0 1))
    (hdz : ∀ t ≥ 0, ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ u t s) (u_z t z) z)
    (hpde : ∀ t > 0, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ u s z) (-(Matrix.diagonal lam *ᵥ u_z t z)) t)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ ∫ z in (0 : ℝ)..1, Real.exp (-μ * z) * (u s z ⬝ᵥ Matrix.diagonal p *ᵥ u s z))
      (-Real.exp (-μ) * (u t 1 ⬝ᵥ (Matrix.diagonal lam * Matrix.diagonal p) *ᵥ u t 1) +
        (u t 0 ⬝ᵥ (Matrix.diagonal lam * Matrix.diagonal p) *ᵥ u t 0) -
        μ * ∫ z in (0 : ℝ)..1,
          Real.exp (-μ * z) * (u t z ⬝ᵥ (Matrix.diagonal p * Matrix.diagonal lam) *ᵥ u t z))
      t := by
  let P := Matrix.diagonal p
  let Λ := Matrix.diagonal lam
  let F : ℝ → ℝ → ℝ := fun s z ↦ Real.exp (-μ * z) * (u s z ⬝ᵥ P *ᵥ u s z)
  let F' : ℝ → ℝ → ℝ := fun s z ↦ -2 * Real.exp (-μ * z) * (u s z ⬝ᵥ (P * Λ) *ᵥ u_z s z)
  have hF_deriv : ∀ s > 0, ∀ z ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r ↦ F r z) (F' s z) s := by
    intro s hs z hz
    have hcoord : ∀ i : Fin n,
        HasDerivAt (fun r ↦ u r z i * (p i * u r z i))
          (-2 * (u s z i * (p i * (lam i * u_z s z i)))) s := by
      intro i
      have hd := (hasDerivAt_pi.mp (hpde s hs z hz)) i
      simp only [Pi.neg_apply, Matrix.mulVec_diagonal] at hd
      have hmul := hd.mul (hd.const_mul (p i))
      convert hmul using 1
      ring
    have hsum : HasDerivAt (fun r ↦ u r z ⬝ᵥ P *ᵥ u r z)
        (-2 * (u s z ⬝ᵥ (P * Λ) *ᵥ u_z s z)) s := by
      have hs' := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hcoord i)
      convert hs' using 1
      · ext r
        simp [P, dotProduct, Matrix.mulVec_diagonal]
      · simp only [P, Λ, Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal,
          Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        ring
    convert hsum.const_mul (Real.exp (-μ * z)) using 1
    ring
  have hF'_cont : ContinuousOn (fun q : ℝ × ℝ ↦ F' q.1 q.2) (Set.Ici 0 ×ˢ Set.Icc 0 1) := by
    refine ContinuousOn.mul
      (continuousOn_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_snd)).continuousOn) ?_
    exact continuousOn_dotProduct hu_cont (continuousOn_mulVec (P * Λ) huz_cont)
  have hF_cont_z : ∀ s ≥ 0, ContinuousOn (F s) (Set.Icc 0 1) := fun s hs ↦ by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    have hus := hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz ↦ ⟨hs, hz⟩)
    exact continuousOn_dotProduct hus (continuousOn_mulVec P hus)
  have hF'_cont_z : ∀ s ≥ 0, ContinuousOn (F' s) (Set.Icc 0 1) := fun s hs ↦
    hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hz ↦ ⟨hs, hz⟩)
  let δ : ℝ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hIcc_sub : Set.Icc (t - δ) (t + δ) ⊆ Set.Ioi 0 := fun s hs ↦ by
    have : 0 < t - δ := by dsimp [δ]; linarith
    exact lt_of_lt_of_le this hs.1
  have hcomp : IsCompact (Set.Icc (t - δ) (t + δ) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  rcases hcomp.exists_bound_of_continuousOn
      (hF'_cont.mono (Set.prod_mono (fun s hs ↦ le_of_lt (hIcc_sub hs)) Set.Subset.rfl)) with
      ⟨C, hC⟩
  have hleibniz : HasDerivAt (fun s ↦ ∫ z in (0 : ℝ)..1, F s z) (∫ z in (0 : ℝ)..1, F' t z) t := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.Ioo (t - δ) (t + δ)) (bound := fun _ ↦ C)
      (Ioo_mem_nhds (by linarith) (by linarith)) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [Ioo_mem_nhds (a := t - δ) (b := t + δ) (by linarith) (by linarith)] with s hs
      have hcs := hF_cont_z s (le_of_lt (hIcc_sub (Set.Ioo_subset_Icc_self hs)))
      have hcs_u : ContinuousOn (F s) (Set.uIoc 0 1) :=
        hcs.mono (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)
      exact hcs_u.aestronglyMeasurable measurableSet_uIoc
    · exact ((hF_cont_z t (le_of_lt ht)).mono
        (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
    · exact ((hF'_cont_z t (le_of_lt ht)).mono
        (by rw [Set.uIoc_of_le zero_le_one]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards with z hz s hs
      rw [Set.uIoc_of_le zero_le_one] at hz
      exact hC (s, z) ⟨Set.Ioo_subset_Icc_self hs, Set.Ioc_subset_Icc_self hz⟩
    · filter_upwards with z hz s hs
      rw [Set.uIoc_of_le zero_le_one] at hz
      exact hF_deriv s (hIcc_sub (Set.Ioo_subset_Icc_self hs)) z (Set.Ioc_subset_Icc_self hz)
  -- Integration by parts on `[0, 1]`
  let G : ℝ → ℝ := fun z ↦ Real.exp (-μ * z) * (u t z ⬝ᵥ (Λ * P) *ᵥ u t z)
  let G' : ℝ → ℝ := fun z ↦
    -μ * Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u t z) +
      2 * Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u_z t z)
  have hPL : P * Λ = Λ * P := by
    simp only [P, Λ, Matrix.diagonal_mul_diagonal]
    congr 1; ext i; ring
  have hu_t_cont : ContinuousOn (u t) (Set.Icc 0 1) :=
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz ↦ ⟨le_of_lt ht, hz⟩)
  have huz_t_cont : ContinuousOn (u_z t) (Set.Icc 0 1) :=
    huz_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hz ↦ ⟨le_of_lt ht, hz⟩)
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    refine ContinuousOn.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
    exact continuousOn_dotProduct hu_t_cont (continuousOn_mulVec (Λ * P) hu_t_cont)
  have hG'_cont : ContinuousOn G' (Set.Icc 0 1) := by
    refine ContinuousOn.add ?_ ?_
    · refine ContinuousOn.mul
        (continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn) ?_
      exact continuousOn_dotProduct hu_t_cont (continuousOn_mulVec (P * Λ) hu_t_cont)
    · refine ContinuousOn.mul
        (continuousOn_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).continuousOn) ?_
      exact continuousOn_dotProduct hu_t_cont (continuousOn_mulVec (P * Λ) huz_t_cont)
  have hG_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (G' z) z := by
    intro z hz
    have hexp : HasDerivAt (fun x ↦ Real.exp (-μ * x)) (Real.exp (-μ * z) * (-μ)) z := by
      simpa [mul_comm] using (hasDerivAt_id z |>.const_mul (-μ)).exp
    have hq_i : ∀ i : Fin n,
        HasDerivAt (fun x ↦ u t x i * (lam i * p i * u t x i))
          (2 * (u t z i * (p i * lam i * u_z t z i))) z := by
      intro i
      have hd := (hasDerivAt_pi.mp (hdz t (le_of_lt ht) z hz)) i
      have hmul := hd.mul (hd.const_mul (lam i * p i))
      convert hmul using 1
      ring
    have hq : HasDerivAt (fun x ↦ u t x ⬝ᵥ (Λ * P) *ᵥ u t x)
        (2 * (u t z ⬝ᵥ (P * Λ) *ᵥ u_z t z)) z := by
      have hs' := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hq_i i)
      convert hs' using 1
      · ext x
        simp [P, Λ, Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal]
      · simp [P, Λ, Matrix.diagonal_mul_diagonal, dotProduct, Matrix.mulVec_diagonal,
          Finset.mul_sum]
    have hprod := hexp.mul hq
    convert hprod using 1
    simp only [G', hPL]
    ring
  have hftc : ∫ z in (0 : ℝ)..1, G' z = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hG_cont hG_deriv
      ((hG'_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  have hI1 : IntervalIntegrable
      (fun z ↦ Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u t z)) volume 0 1 := by
    have hc : ContinuousOn (fun z ↦ Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u t z))
        (Set.Icc 0 1) := by
      refine ContinuousOn.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn ?_
      exact continuousOn_dotProduct hu_t_cont (continuousOn_mulVec (P * Λ) hu_t_cont)
    exact (hc.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hI2 : IntervalIntegrable (F' t) volume 0 1 :=
    ((hF'_cont_z t (le_of_lt ht)).mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hG'_eq : ∀ z, G' z = -μ * (Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u t z)) - F' t z := by
    intro z
    simp only [G', F']
    ring
  have hsplit : ∫ z in (0 : ℝ)..1, G' z =
      -μ * (∫ z in (0 : ℝ)..1, Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u t z)) -
        ∫ z in (0 : ℝ)..1, F' t z := by
    simp_rw [hG'_eq]
    rw [intervalIntegral.integral_sub (hI1.const_mul _) hI2, intervalIntegral.integral_const_mul]
  have hval : ∫ z in (0 : ℝ)..1, F' t z =
      -Real.exp (-μ) * (u t 1 ⬝ᵥ (Λ * P) *ᵥ u t 1) +
        (u t 0 ⬝ᵥ (Λ * P) *ᵥ u t 0) -
        μ * ∫ z in (0 : ℝ)..1, Real.exp (-μ * z) * (u t z ⬝ᵥ (P * Λ) *ᵥ u t z) := by
    have hG1 : G 1 = Real.exp (-μ) * (u t 1 ⬝ᵥ (Λ * P) *ᵥ u t 1) := by simp [G]
    have hG0 : G 0 = u t 0 ⬝ᵥ (Λ * P) *ᵥ u t 0 := by simp [G]
    linarith
  rwa [hval] at hleibniz

/-- Time derivative of `V₁` along a classical trajectory (Step (i), equation (26)). -/
theorem hasDerivAt_lyapunovV1 {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (μ₁ : ℝ) (p₁ : Fin n → ℝ) (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ lyapunovV1 μ₁ p₁ (tr.ξ s))
      (-Real.exp (-μ₁) * (tr.ξ t 1 ⬝ᵥ (sys.Λ * Matrix.diagonal p₁) *ᵥ tr.ξ t 1) +
        (tr.ξ t 0 ⬝ᵥ (sys.Λ * Matrix.diagonal p₁) *ᵥ tr.ξ t 0) -
        μ₁ * ∫ z in (0 : ℝ)..1,
          Real.exp (-μ₁ * z) * (tr.ξ t z ⬝ᵥ (Matrix.diagonal p₁ * sys.Λ) *ᵥ tr.ξ t z))
      t := by
  simp_rw [lyapunovV1_def, CoupledHyperbolicODE.Λ_def]
  exact hasDerivAt_weighted_transport_energy μ₁ sys.lam p₁ tr.ξ_cont tr.ξ_z_cont
    tr.hasDerivAt_ξ_z (fun s hs z hz ↦ by simpa [CoupledHyperbolicODE.Λ_def] using tr.pde s hs z hz)
    ht

/-- Time derivative of `V₂` along a classical trajectory (Step (ii), equation (28)). -/
theorem hasDerivAt_lyapunovV2 {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (μ₂ : ℝ) (p₂ : Fin n → ℝ) (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ lyapunovV2 μ₂ p₂ (tr.ξ_z s))
      (-Real.exp (-μ₂) * (tr.ξ_z t 1 ⬝ᵥ (sys.Λ * Matrix.diagonal p₂) *ᵥ tr.ξ_z t 1) +
        (tr.ξ_z t 0 ⬝ᵥ (sys.Λ * Matrix.diagonal p₂) *ᵥ tr.ξ_z t 0) -
        μ₂ * ∫ z in (0 : ℝ)..1,
          Real.exp (-μ₂ * z) * (tr.ξ_z t z ⬝ᵥ (Matrix.diagonal p₂ * sys.Λ) *ᵥ tr.ξ_z t z))
      t := by
  simp_rw [lyapunovV2_def, CoupledHyperbolicODE.Λ_def]
  exact hasDerivAt_weighted_transport_energy μ₂ sys.lam p₂ tr.ξ_z_cont tr.ξ_zz_cont
    tr.hasDerivAt_ξ_zz
    (fun s hs z hz ↦ by simpa [CoupledHyperbolicODE.Λ_def] using tr.pde_z s hs z hz) ht

private lemma hasDerivAt_symm_quad {k : ℕ} {P : Matrix (Fin k) (Fin k) ℝ}
    (hP : P.IsHermitian) {x : ℝ → Fin k → ℝ} {x' : Fin k → ℝ} {t : ℝ}
    (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ x s ⬝ᵥ P *ᵥ x s) (2 * (x t ⬝ᵥ P *ᵥ x')) t := by
  have hcoord : ∀ i j : Fin k,
      HasDerivAt (fun s ↦ x s i * (P i j * x s j))
        (x' i * (P i j * x t j) + x t i * (P i j * x' j)) t := by
    intro i j
    have hi := (hasDerivAt_pi.mp hx) i
    have hj := (hasDerivAt_pi.mp hx) j
    exact hi.mul (hj.const_mul (P i j))
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin k, ∑ j : Fin k, x s i * (P i j * x s j))
      (∑ i : Fin k, ∑ j : Fin k, (x' i * (P i j * x t j) + x t i * (P i j * x' j))) t :=
    HasDerivAt.fun_sum (fun i _ ↦ HasDerivAt.fun_sum (fun j _ ↦ hcoord i j))
  convert hsum using 1
  · ext s
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  · have hsym : ∑ i : Fin k, ∑ j : Fin k, x' i * (P i j * x t j) =
        ∑ i : Fin k, ∑ j : Fin k, x t i * (P i j * x' j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ ?_))
      have hij : P j i = P i j := by
        have := congrFun (congrFun hP i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij]
      ring
    symm
    simp_rw [Finset.sum_add_distrib]
    rw [hsym, ← two_mul]
    congr 1
    simp [dotProduct, Matrix.mulVec, Finset.mul_sum]

/-- Time derivative of `V₃ = ηᵀ P₃ η` along a classical trajectory (Step (iii), equation (34)). -/
theorem hasDerivAt_lyapunovV3 {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    {P₃ : Matrix (Fin n_η) (Fin n_η) ℝ} (hP₃ : P₃.IsHermitian)
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ lyapunovV3 P₃ (tr.η s))
      (2 * (tr.η t ⬝ᵥ P₃ *ᵥ (sys.R *ᵥ tr.η t + sys.S *ᵥ (tr.ξ t 1 + sys.D_v *ᵥ tr.v t)))) t := by
  simp_rw [lyapunovV3_def]
  exact hasDerivAt_symm_quad hP₃ (tr.ode_η t ht)

/-- Time derivative of `V₄ = vᵀ P₄ v` along a classical trajectory (Step (iv), equation (35)). -/
theorem hasDerivAt_lyapunovV4 {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    {P₄ : Matrix (Fin n_v) (Fin n_v) ℝ} (hP₄ : P₄.IsHermitian)
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ lyapunovV4 P₄ (tr.v s))
      (2 * (tr.v t ⬝ᵥ P₄ *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t))) t := by
  simp_rw [lyapunovV4_def]
  exact hasDerivAt_symm_quad hP₄ (tr.ode_v t ht)

private lemma hasDerivAt_mulVec_const {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    {x : ℝ → Fin k → ℝ} {x' : Fin k → ℝ} {t : ℝ} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ A *ᵥ x s) (A *ᵥ x') t := by
  rw [hasDerivAt_pi]
  intro i
  have hcoord : ∀ j : Fin k, HasDerivAt (fun s ↦ A i j * x s j) (A i j * x' j) t :=
    fun j ↦ ((hasDerivAt_pi.mp hx) j).const_mul (A i j)
  simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcoord j)

/-- Compact differentiated boundary condition (Section 5, equation (43)) along any classical
trajectory at `t > 0`:
`Λ ∂_z ξ(t, 0) = H Λ ∂_z ξ(t, 1) - B_v M v(t) - B_v B_w w(t) - B_u K_1 η̇(t) - B_u K_2 ẏ(t)`. -/
theorem bc_time_deriv {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    sys.Λ *ᵥ tr.ξ_z t 0 =
      sys.H *ᵥ (sys.Λ *ᵥ tr.ξ_z t 1) -
      sys.B_u *ᵥ (sys.K_1 *ᵥ (sys.R *ᵥ tr.η t + sys.S *ᵥ (tr.ξ t 1 + sys.D_v *ᵥ tr.v t))) -
      sys.B_u *ᵥ (sys.K_2 *ᵥ (-(sys.Λ *ᵥ tr.ξ_z t 1) +
        sys.D_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t))) -
      sys.B_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t) := by
  have hlhs : HasDerivAt (fun s ↦ tr.ξ s 0) (-(sys.Λ *ᵥ tr.ξ_z t 0)) t :=
    tr.pde t ht 0 ⟨le_rfl, zero_le_one⟩
  have hξ1 : HasDerivAt (fun s ↦ tr.ξ s 1) (-(sys.Λ *ᵥ tr.ξ_z t 1)) t :=
    tr.pde t ht 1 ⟨zero_le_one, le_rfl⟩
  have hv := tr.ode_v t ht
  have hη := tr.ode_η t ht
  have hy : HasDerivAt (fun s ↦ tr.ξ s 1 + sys.D_v *ᵥ tr.v s)
      (-(sys.Λ *ᵥ tr.ξ_z t 1) + sys.D_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t)) t :=
    hξ1.add (hasDerivAt_mulVec_const sys.D_v hv)
  have hu : HasDerivAt
      (fun s ↦ sys.K_1 *ᵥ tr.η s + sys.K_2 *ᵥ (tr.ξ s 1 + sys.D_v *ᵥ tr.v s))
      (sys.K_1 *ᵥ (sys.R *ᵥ tr.η t + sys.S *ᵥ (tr.ξ t 1 + sys.D_v *ᵥ tr.v t)) +
        sys.K_2 *ᵥ (-(sys.Λ *ᵥ tr.ξ_z t 1) +
          sys.D_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t))) t :=
    (hasDerivAt_mulVec_const sys.K_1 hη).add (hasDerivAt_mulVec_const sys.K_2 hy)
  have hrhs : HasDerivAt
      (fun s ↦ sys.H *ᵥ tr.ξ s 1 +
        sys.B_u *ᵥ (sys.K_1 *ᵥ tr.η s + sys.K_2 *ᵥ (tr.ξ s 1 + sys.D_v *ᵥ tr.v s)) +
        sys.B_v *ᵥ tr.v s)
      (sys.H *ᵥ (-(sys.Λ *ᵥ tr.ξ_z t 1)) +
        sys.B_u *ᵥ (sys.K_1 *ᵥ (sys.R *ᵥ tr.η t + sys.S *ᵥ (tr.ξ t 1 + sys.D_v *ᵥ tr.v t)) +
          sys.K_2 *ᵥ (-(sys.Λ *ᵥ tr.ξ_z t 1) +
            sys.D_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t))) +
        sys.B_v *ᵥ (sys.M *ᵥ tr.v t + sys.B_w *ᵥ tr.w t)) t :=
    ((hasDerivAt_mulVec_const sys.H hξ1).add (hasDerivAt_mulVec_const sys.B_u hu)).add
      (hasDerivAt_mulVec_const sys.B_v hv)
  have hev : (fun s ↦ tr.ξ s 0) =ᶠ[nhds t]
      (fun s ↦ sys.H *ᵥ tr.ξ s 1 +
        sys.B_u *ᵥ (sys.K_1 *ᵥ tr.η s + sys.K_2 *ᵥ (tr.ξ s 1 + sys.D_v *ᵥ tr.v s)) +
        sys.B_v *ᵥ tr.v s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact tr.bc s (le_of_lt hs)
  have heq := hlhs.unique (hrhs.congr_of_eventuallyEq hev)
  ext i
  have hi := congrFun heq i
  simp only [Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Matrix.mulVec_neg, Matrix.mulVec_add] at hi ⊢
  linarith

/-- Expanded differentiated boundary condition (repaired equation (29) of Section 4, restoring
the `- (B_u K_2 D_v B_w) w(t)` term omitted in `lines 413–418`). -/
theorem bc_time_deriv_expanded {n n_u n_v n_η n_w : ℕ}
    {sys : CoupledHyperbolicODE n n_u n_v n_η n_w}
    (tr : ClassicalTrajectory sys) {t : ℝ} (ht : 0 < t) :
    sys.Λ *ᵥ tr.ξ_z t 0 =
      ((sys.H + sys.B_u * sys.K_2) * sys.Λ) *ᵥ tr.ξ_z t 1 +
      (-(sys.B_u * sys.K_1 * sys.S)) *ᵥ tr.ξ t 1 +
      (-(sys.B_u * sys.K_1 * sys.R)) *ᵥ tr.η t +
      (-(sys.B_v * sys.M + sys.B_u * sys.K_1 * sys.S * sys.D_v +
          sys.B_u * sys.K_2 * sys.D_v * sys.M)) *ᵥ tr.v t +
      (-((sys.B_v + sys.B_u * sys.K_2 * sys.D_v) * sys.B_w)) *ᵥ tr.w t := by
  rw [bc_time_deriv tr ht]
  simp only [Matrix.add_mul, Matrix.neg_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

end Papers.arxiv_2607_22881
