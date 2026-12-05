module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Belgacem, "Logistic Gene Regulatory
   Networks: A Modelling Framework Beyond Hill Functions", arXiv:2606.11028,
   https://arxiv.org/abs/2606.11028. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_11028.LogisticDefs
public import PaperLib.Analysis.ODE.GlobalRay
public import PaperLib.Dynamics.Interval.Schwarzian
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Set.Card

/-!
# Logistic Genetic Toggle Switch (Section 3.2, Proposition 3.2)

This module formalizes the two-gene mutually repressing logistic toggle switch from Section 3.2
(equation (5) and Proposition 3.2) of Ismail Belgacem, *Logistic Gene Regulatory Networks: A
Modelling Framework Beyond Hill Functions* (`arXiv:2606.11028`):

* **Part (i)**: Global existence and uniqueness on `[0, ∞)`, forward invariance and finite-time
  entry into `[0, ρ₁] × [0, ρ₂]`, strict dissipation of the Cohen–Grossberg Lyapunov energy,
  absence of non-constant periodic orbits, convergence `F(x(t)) → 0` via Barbalat's lemma, and
  global asymptotic stability (global attractivity and Lyapunov stability) for a unique
  equilibrium.
* **Part (ii)**: Exact Jacobian matching the Fréchet derivative, negative trace, strictly positive
  discriminant, reality of all complex eigenvalues, and stable node (`det J > 0`) vs. saddle
  (`det J < 0`) classification.
* **Part (iii)**: Reduction of equilibria to fixed points of `toggleMap`, the Jacobian–slope
  identity `det J = γ₁ γ₂ (1 - T'(x₁*))`, negative Schwarzian derivative of `toggleMap`,
  finiteness with `1 ≤ #Fix(T) ≤ 3`, and the hyperbolic monostable / alternating node–saddle–node
  dichotomy.
* **Part (iv)**: Unique symmetric equilibrium `x_s`, sharp bistability threshold
  `ρ λ f⁻(x_s)(1 - f⁻(x_s)) > 1`, and the supercritical pitchfork bifurcation at `ρ λ = 4` when
  `θ = ρ / 2`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_11028

open Real Filter Set MeasureTheory
open scoped Topology Matrix

/-! ### Parameters, Vector Field, and One-Dimensional Reduction Map -/

/-- Parameter structure for the two-gene logistic toggle switch (eq. (5)) with strictly positive
synthesis rates `κ₁, κ₂`, degradation rates `γ₁, γ₂`, steepness `lam`, and thresholds `θ₁, θ₂`. -/
structure ToggleParams where
  /-- Production rate of gene 1. -/
  κ₁ : ℝ
  /-- Production rate of gene 2. -/
  κ₂ : ℝ
  /-- Degradation rate of gene 1. -/
  γ₁ : ℝ
  /-- Degradation rate of gene 2. -/
  γ₂ : ℝ
  /-- Common logistic steepness parameter. -/
  lam : ℝ
  /-- Repression threshold for gene 1 acting on gene 2. -/
  θ₁ : ℝ
  /-- Repression threshold for gene 2 acting on gene 1. -/
  θ₂ : ℝ
  hκ₁ : 0 < κ₁
  hκ₂ : 0 < κ₂
  hγ₁ : 0 < γ₁
  hγ₂ : 0 < γ₂
  hlam : 0 < lam
  hθ₁ : 0 < θ₁
  hθ₂ : 0 < θ₂

/-- Maximum steady-state scale `ρ₁ = κ₁ / γ₁` of gene 1. -/
noncomputable def ToggleParams.ρ₁ (p : ToggleParams) : ℝ := p.κ₁ / p.γ₁

/-- Maximum steady-state scale `ρ₂ = κ₂ / γ₂` of gene 2. -/
noncomputable def ToggleParams.ρ₂ (p : ToggleParams) : ℝ := p.κ₂ / p.γ₂

theorem ToggleParams.ρ₁_def (p : ToggleParams) : p.ρ₁ = p.κ₁ / p.γ₁ := by rfl

theorem ToggleParams.ρ₂_def (p : ToggleParams) : p.ρ₂ = p.κ₂ / p.γ₂ := by rfl

theorem ToggleParams.ρ₁_pos (p : ToggleParams) : 0 < p.ρ₁ := div_pos p.hκ₁ p.hγ₁

theorem ToggleParams.ρ₂_pos (p : ToggleParams) : 0 < p.ρ₂ := div_pos p.hκ₂ p.hγ₂

/-- Symmetric toggle-switch parameters `κ₁ = κ₂ = κ`, `γ₁ = γ₂ = γ`, `θ₁ = θ₂ = θ`. -/
def ToggleParams.symm (κ γ lam θ : ℝ)
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 0 < θ) : ToggleParams :=
  ⟨κ, κ, γ, γ, lam, θ, θ, hκ, hκ, hγ, hγ, hlam, hθ, hθ⟩

/-- Positive slope magnitude `g(x, θ, λ) = λ f⁻(x, θ, λ) (1 - f⁻(x, θ, λ)) = -(f⁻)'(x, θ, λ)`. -/
noncomputable def logisticNegSlope (x θ lam : ℝ) : ℝ :=
  lam * logisticNeg x θ lam * (1 - logisticNeg x θ lam)

theorem logisticNegSlope_def (x θ lam : ℝ) :
    logisticNegSlope x θ lam = lam * logisticNeg x θ lam * (1 - logisticNeg x θ lam) := by rfl

theorem logisticNegSlope_pos {x θ lam : ℝ} (hlam : 0 < lam) :
    0 < logisticNegSlope x θ lam := by
  rw [logisticNegSlope_def]
  exact mul_pos (mul_pos hlam (logisticNeg_pos x θ lam))
    (sub_pos.mpr (logisticNeg_lt_one x θ lam))

private theorem continuous_logisticNegSlope (θ lam : ℝ) :
    Continuous (fun x ↦ logisticNegSlope x θ lam) := by
  have heq : (fun x ↦ logisticNegSlope x θ lam) =
      fun x ↦ lam * logisticNeg x θ lam * (1 - logisticNeg x θ lam) :=
    funext fun x ↦ logisticNegSlope_def x θ lam
  rw [heq]
  have hc := (contDiff_logisticNeg θ lam).continuous
  exact (continuous_const.mul hc).mul (continuous_const.sub hc)

/-- Vector field of the two-gene logistic toggle switch (eq. (5)):
`F(x₁, x₂) = (κ₁ f⁻(x₂, θ₂, λ) - γ₁ x₁, κ₂ f⁻(x₁, θ₁, λ) - γ₂ x₂)`. -/
noncomputable def toggleField (p : ToggleParams) (x : ℝ × ℝ) : ℝ × ℝ :=
  (p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1,
    p.κ₂ * logisticNeg x.1 p.θ₁ p.lam - p.γ₂ * x.2)

theorem toggleField_def (p : ToggleParams) (x : ℝ × ℝ) :
    toggleField p x =
      (p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1,
        p.κ₂ * logisticNeg x.1 p.θ₁ p.lam - p.γ₂ * x.2) := by rfl

@[simp]
theorem toggleField_fst (p : ToggleParams) (x : ℝ × ℝ) :
    (toggleField p x).1 = p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1 := by rfl

@[simp]
theorem toggleField_snd (p : ToggleParams) (x : ℝ × ℝ) :
    (toggleField p x).2 = p.κ₂ * logisticNeg x.1 p.θ₁ p.lam - p.γ₂ * x.2 := by rfl

/-- Scalar reduction map `T(x₁) = ρ₁ f⁻(ρ₂ f⁻(x₁, θ₁, λ), θ₂, λ)` whose fixed points classify all
equilibria of the logistic toggle switch. -/
noncomputable def toggleMap (p : ToggleParams) (x₁ : ℝ) : ℝ :=
  p.ρ₁ * logisticNeg (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam

theorem toggleMap_def (p : ToggleParams) (x₁ : ℝ) :
    toggleMap p x₁ = p.ρ₁ * logisticNeg (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam := by rfl

/-! ### Part (i): Global Well-Posedness, Invariance, Energy Dissipation, and Stability -/

private theorem coord_lipschitz {κ γ lam θ a₁ b₁ a₂ b₂ M : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam)
    (h1 : |a₁ - b₁| ≤ M) (h2 : |a₂ - b₂| ≤ M) :
    |(κ * logisticNeg a₂ θ lam - γ * a₁) - (κ * logisticNeg b₂ θ lam - γ * b₁)| ≤
      (κ * (lam / 4) + γ) * M := by
  have hlip := abs_logisticNeg_sub_le (le_of_lt hlam) a₂ b₂ (θ := θ)
  calc |(κ * logisticNeg a₂ θ lam - γ * a₁) - (κ * logisticNeg b₂ θ lam - γ * b₁)|
      = |κ * (logisticNeg a₂ θ lam - logisticNeg b₂ θ lam) - γ * (a₁ - b₁)| := by ring_nf
    _ ≤ |κ * (logisticNeg a₂ θ lam - logisticNeg b₂ θ lam)| + |γ * (a₁ - b₁)| := abs_sub _ _
    _ = κ * |logisticNeg a₂ θ lam - logisticNeg b₂ θ lam| + γ * |a₁ - b₁| := by
        rw [abs_mul, abs_mul, abs_of_pos hκ, abs_of_pos hγ]
    _ ≤ (κ * (lam / 4) + γ) * M := by
        have h2' : lam / 4 * |a₂ - b₂| ≤ lam / 4 * M :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
        nlinarith

/-- Global Lipschitz estimate for `toggleField p` on `ℝ × ℝ`. -/
theorem toggleField_lipschitz (p : ToggleParams) (u v : ℝ × ℝ) :
    ‖toggleField p u - toggleField p v‖ ≤
      max (p.κ₁ * (p.lam / 4) + p.γ₁) (p.κ₂ * (p.lam / 4) + p.γ₂) * ‖u - v‖ := by
  have hfst : |u.1 - v.1| ≤ ‖u - v‖ := by simpa [Real.norm_eq_abs] using norm_fst_le (u - v)
  have hsnd : |u.2 - v.2| ≤ ‖u - v‖ := by simpa [Real.norm_eq_abs] using norm_snd_le (u - v)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · rw [Prod.fst_sub, toggleField_fst, toggleField_fst, Real.norm_eq_abs]
    exact le_trans (coord_lipschitz p.hκ₁ p.hγ₁ p.hlam hfst hsnd)
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [Prod.snd_sub, toggleField_snd, toggleField_snd, Real.norm_eq_abs]
    exact le_trans (coord_lipschitz p.hκ₂ p.hγ₂ p.hlam hsnd hfst)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

theorem continuous_toggleField (p : ToggleParams) : Continuous (toggleField p) := by
  rw [show toggleField p = fun x ↦ (p.κ₁ * logisticNeg x.2 p.θ₂ p.lam - p.γ₁ * x.1,
    p.κ₂ * logisticNeg x.1 p.θ₁ p.lam - p.γ₂ * x.2) from funext (toggleField_def p)]
  exact ((continuous_const.mul ((contDiff_logisticNeg p.θ₂ p.lam).continuous.comp
      continuous_snd)).sub (continuous_const.mul continuous_fst)).prodMk
    ((continuous_const.mul ((contDiff_logisticNeg p.θ₁ p.lam).continuous.comp
      continuous_fst)).sub (continuous_const.mul continuous_snd))

/-- Global existence and uniqueness of solutions to the toggle-switch ODE on `[0, ∞)`. -/
theorem toggle_existsUnique_global_solution (p : ToggleParams) (x₀ : ℝ × ℝ) :
    ∃ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x ∧
      ∀ y : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ y →
        EqOn y x (Ici 0) :=
  ODE.existsUnique_isGlobalODESolutionIci (f := fun _ ↦ toggleField p)
    (L := fun _ ↦ max (p.κ₁ * (p.lam / 4) + p.γ₁) (p.κ₂ * (p.lam / 4) + p.γ₂))
    continuousOn_const (fun _ ↦ continuousOn_const) (fun _ _ u v ↦ toggleField_lipschitz p u v) x₀

private theorem toggle_coord_derivs {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x) :
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (x s).1)
      (p.κ₁ * logisticNeg (x t).2 p.θ₂ p.lam - p.γ₁ * (x t).1) (Ici 0) t) ∧
    (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s ↦ (x s).2)
      (p.κ₂ * logisticNeg (x t).1 p.θ₁ p.lam - p.γ₂ * (x t).2) (Ici 0) t) :=
  ⟨fun t ht ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt ht),
    fun t ht ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t
      (hx.hasDerivWithinAt ht)⟩

/-- Global uniform trajectory bounds on `[0, ∞)` for every toggle-switch solution. -/
theorem toggle_global_bounds {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x) {t : ℝ} (ht : 0 ≤ t) :
    (x t).1 ∈ Icc (min x₀.1 0) (max x₀.1 p.ρ₁) ∧
    (x t).2 ∈ Icc (min x₀.2 0) (max x₀.2 p.ρ₂) := by
  have hcd := toggle_coord_derivs hx
  have hb1 := scalar_ode_global_bounds_and_invariance p.hκ₁ p.hγ₁
    (((contDiff_logisticNeg p.θ₂ p.lam).continuous.comp continuous_snd).comp_continuousOn
      hx.continuousOn) hcd.1 (fun _ _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩) ht
  have hb2 := scalar_ode_global_bounds_and_invariance p.hκ₂ p.hγ₂
    (((contDiff_logisticNeg p.θ₁ p.lam).continuous.comp continuous_fst).comp_continuousOn
      hx.continuousOn) hcd.2 (fun _ _ ↦ ⟨logisticNeg_nonneg _ _ _, logisticNeg_le_one _ _ _⟩) ht
  rw [hx.apply_zero] at hb1 hb2; exact ⟨hb1, hb2⟩

/-- Forward invariance of the box `[0, ρ₁] × [0, ρ₂]` under the toggle-switch flow. -/
theorem toggle_box_forward_invariant {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x)
    (hx₀ : x₀ ∈ Icc 0 p.ρ₁ ×ˢ Icc 0 p.ρ₂) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ Icc 0 p.ρ₁ ×ˢ Icc 0 p.ρ₂ := by
  have hb := toggle_global_bounds hx ht
  rwa [min_eq_right hx₀.1.1, max_eq_right hx₀.1.2, min_eq_right hx₀.2.1, max_eq_right hx₀.2.2] at hb

/-- Every trajectory of the toggle switch on `ℝ × ℝ` enters `[0, ρ₁] × [0, ρ₂]` in finite time
and remains there thereafter. -/
theorem toggle_finite_time_entry {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x) :
    ∃ T ≥ 0, ∀ t ≥ T, x t ∈ Icc 0 p.ρ₁ ×ˢ Icc 0 p.ρ₂ := by
  have hcd := toggle_coord_derivs hx
  have hanti1 := (logisticNeg_strictAnti p.hlam (θ := p.θ₁)).antitone
  have hanti2 := (logisticNeg_strictAnti p.hlam (θ := p.θ₂)).antitone
  obtain ⟨T₁, hT₁0, hT₁⟩ := scalar_ode_finite_time_entry p.hκ₁ p.hγ₁
    (logisticNeg_pos (max x₀.2 p.ρ₂) p.θ₂ p.lam) (logisticNeg_lt_one (min x₀.2 0) p.θ₂ p.lam)
    (((contDiff_logisticNeg p.θ₂ p.lam).continuous.comp continuous_snd).comp_continuousOn
      hx.continuousOn) hcd.1
    (fun s hs ↦ hanti2 (toggle_global_bounds hx hs).2.2)
    (fun s hs ↦ hanti2 (toggle_global_bounds hx hs).2.1)
  obtain ⟨T₂, _, hT₂⟩ := scalar_ode_finite_time_entry p.hκ₂ p.hγ₂
    (logisticNeg_pos (max x₀.1 p.ρ₁) p.θ₁ p.lam) (logisticNeg_lt_one (min x₀.1 0) p.θ₁ p.lam)
    (((contDiff_logisticNeg p.θ₁ p.lam).continuous.comp continuous_fst).comp_continuousOn
      hx.continuousOn) hcd.2
    (fun s hs ↦ hanti1 (toggle_global_bounds hx hs).1.2)
    (fun s hs ↦ hanti1 (toggle_global_bounds hx hs).1.1)
  exact ⟨max T₁ T₂, le_trans hT₁0 (le_max_left _ _), fun t ht ↦
    ⟨hT₁ t (le_trans (le_max_left _ _) ht), hT₂ t (le_trans (le_max_right _ _) ht)⟩⟩

/-- Scalar antiderivative building block `-(x f⁻(x)) + (x - ∫ f⁺)` for the Cohen–Grossberg
Lyapunov function, whose derivative is `-x (f⁻)'(x)`. -/
noncomputable def cgTerm (x θ lam : ℝ) : ℝ :=
  -(x * logisticNeg x θ lam) + (x - logisticPosAntideriv x θ lam)

theorem cgTerm_def (x θ lam : ℝ) :
    cgTerm x θ lam = -(x * logisticNeg x θ lam) + (x - logisticPosAntideriv x θ lam) := by rfl

theorem hasDerivAt_cgTerm {x θ lam : ℝ} (hlam : lam ≠ 0) :
    HasDerivAt (fun u ↦ cgTerm u θ lam) (x * logisticNegSlope x θ lam) x := by
  rw [show (fun u ↦ cgTerm u θ lam) =
    fun u ↦ -(u * logisticNeg u θ lam) + (u - logisticPosAntideriv u θ lam) from
      funext fun u ↦ cgTerm_def u θ lam]
  have hd := ((hasDerivAt_id x).fun_mul (hasDerivAt_logisticNeg x θ lam)).fun_neg.fun_add
    ((hasDerivAt_id x).fun_sub (hasDerivAt_logisticPosAntideriv (x := x) (θ := θ) hlam))
  dsimp only [id_eq] at hd
  convert hd using 1
  rw [logisticNegSlope_def, ← logisticNeg_eq_one_sub_logisticPos]; ring

/-- Global Cohen–Grossberg Lyapunov energy for the logistic toggle switch:
`E(x₁, x₂) = (γ₁/κ₁) cgTerm(x₁) + (γ₂/κ₂) cgTerm(x₂) + f⁻(x₂) f⁻(x₁)`. -/
noncomputable def toggleEnergy (p : ToggleParams) (x : ℝ × ℝ) : ℝ :=
  (p.γ₁ / p.κ₁) * cgTerm x.1 p.θ₁ p.lam +
    (p.γ₂ / p.κ₂) * cgTerm x.2 p.θ₂ p.lam +
    logisticNeg x.2 p.θ₂ p.lam * logisticNeg x.1 p.θ₁ p.lam

theorem toggleEnergy_def (p : ToggleParams) (x : ℝ × ℝ) :
    toggleEnergy p x =
      (p.γ₁ / p.κ₁) * cgTerm x.1 p.θ₁ p.lam +
        (p.γ₂ / p.κ₂) * cgTerm x.2 p.θ₂ p.lam +
        logisticNeg x.2 p.θ₂ p.lam * logisticNeg x.1 p.θ₁ p.lam := by rfl

theorem continuous_toggleEnergy (p : ToggleParams) : Continuous (toggleEnergy p) := by
  have hcg : ∀ θ, Continuous (fun u ↦ cgTerm u θ p.lam) := fun θ ↦ continuous_iff_continuousAt.mpr
    fun u ↦ (hasDerivAt_cgTerm (ne_of_gt p.hlam) (x := u)).continuousAt
  rw [show toggleEnergy p = fun x ↦ (p.γ₁ / p.κ₁) * cgTerm x.1 p.θ₁ p.lam +
    (p.γ₂ / p.κ₂) * cgTerm x.2 p.θ₂ p.lam +
    logisticNeg x.2 p.θ₂ p.lam * logisticNeg x.1 p.θ₁ p.lam from funext (toggleEnergy_def p)]
  exact ((continuous_const.mul ((hcg p.θ₁).comp continuous_fst)).add
    (continuous_const.mul ((hcg p.θ₂).comp continuous_snd))).add
    (((contDiff_logisticNeg p.θ₂ p.lam).continuous.comp continuous_snd).mul
      ((contDiff_logisticNeg p.θ₁ p.lam).continuous.comp continuous_fst))

private noncomputable def toggleDissipation (p : ToggleParams) (x : ℝ × ℝ) : ℝ :=
  (logisticNegSlope x.1 p.θ₁ p.lam / p.κ₁) * (toggleField p x).1 ^ 2 +
    (logisticNegSlope x.2 p.θ₂ p.lam / p.κ₂) * (toggleField p x).2 ^ 2

private theorem toggleDissipation_nonneg (p : ToggleParams) (x : ℝ × ℝ) :
    0 ≤ toggleDissipation p x :=
  add_nonneg (mul_nonneg (div_nonneg (logisticNegSlope_pos p.hlam).le p.hκ₁.le) (sq_nonneg _))
    (mul_nonneg (div_nonneg (logisticNegSlope_pos p.hlam).le p.hκ₂.le) (sq_nonneg _))

private theorem toggleDissipation_eq_zero_iff (p : ToggleParams) (x : ℝ × ℝ) :
    toggleDissipation p x = 0 ↔ toggleField p x = 0 := by
  unfold toggleDissipation
  have hc1 : 0 < logisticNegSlope x.1 p.θ₁ p.lam / p.κ₁ :=
    div_pos (logisticNegSlope_pos p.hlam) p.hκ₁
  have hc2 : 0 < logisticNegSlope x.2 p.θ₂ p.lam / p.κ₂ :=
    div_pos (logisticNegSlope_pos p.hlam) p.hκ₂
  refine ⟨fun h ↦ Prod.ext ?_ ?_, fun h ↦ by rw [h]; simp⟩
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      nlinarith [sq_nonneg (toggleField p x).1, sq_nonneg (toggleField p x).2])).resolve_left
      (ne_of_gt hc1))
  · exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      nlinarith [sq_nonneg (toggleField p x).1, sq_nonneg (toggleField p x).2])).resolve_left
      (ne_of_gt hc2))

private theorem continuous_toggleDissipation (p : ToggleParams) :
    Continuous (toggleDissipation p) := by
  unfold toggleDissipation
  exact ((((continuous_logisticNegSlope p.θ₁ p.lam).comp continuous_fst).div_const p.κ₁).mul
      ((continuous_fst.comp (continuous_toggleField p)).pow 2)).add
    ((((continuous_logisticNegSlope p.θ₂ p.lam).comp continuous_snd).div_const p.κ₂).mul
      ((continuous_snd.comp (continuous_toggleField p)).pow 2))

private theorem hasDerivWithinAt_logisticNeg_comp {f : ℝ → ℝ} {f' θ lam t : ℝ} {s : Set ℝ}
    (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u ↦ logisticNeg (f u) θ lam)
      (-(logisticNegSlope (f t) θ lam) * f') s t := by
  rw [logisticNegSlope_def]; exact (hasDerivAt_logisticNeg (f t) θ lam).comp_hasDerivWithinAt t hf

/-- Exact dissipation identity along any toggle-switch trajectory:
`d/dt E(x(t)) = -(g₁(x₁)/κ₁) ẋ₁² - (g₂(x₂)/κ₂) ẋ₂² ≤ 0`. -/
theorem hasDerivWithinAt_toggleEnergy {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x)
    {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun s ↦ toggleEnergy p (x s))
      (-((logisticNegSlope (x t).1 p.θ₁ p.lam / p.κ₁) * (toggleField p (x t)).1 ^ 2 +
        (logisticNegSlope (x t).2 p.θ₂ p.lam / p.κ₂) * (toggleField p (x t)).2 ^ 2))
      (Ici 0) t := by
  have hcd := toggle_coord_derivs hx
  have hx1 := hcd.1 t ht; have hx2 := hcd.2 t ht
  have hlam : p.lam ≠ 0 := ne_of_gt p.hlam
  rw [show (fun s ↦ toggleEnergy p (x s)) = fun s ↦ (p.γ₁ / p.κ₁) * cgTerm (x s).1 p.θ₁ p.lam +
    (p.γ₂ / p.κ₂) * cgTerm (x s).2 p.θ₂ p.lam +
    logisticNeg (x s).2 p.θ₂ p.lam * logisticNeg (x s).1 p.θ₁ p.lam from
      funext fun s ↦ toggleEnergy_def p (x s)]
  have hsum := (((hasDerivAt_cgTerm hlam (x := (x t).1) (θ := p.θ₁)).comp_hasDerivWithinAt t
      hx1).const_mul (p.γ₁ / p.κ₁)).fun_add
    (((hasDerivAt_cgTerm hlam (x := (x t).2) (θ := p.θ₂)).comp_hasDerivWithinAt t
      hx2).const_mul (p.γ₂ / p.κ₂)) |>.fun_add
    ((hasDerivWithinAt_logisticNeg_comp (θ := p.θ₂) (lam := p.lam) hx2).fun_mul
      (hasDerivWithinAt_logisticNeg_comp (θ := p.θ₁) (lam := p.lam) hx1))
  dsimp only [Function.comp_def] at hsum
  convert hsum using 1
  rw [toggleField_fst, toggleField_snd]
  field_simp [ne_of_gt p.hκ₁, ne_of_gt p.hκ₂]; ring

private theorem toggleEnergy_sub_eq_integral_dissipation {p : ToggleParams} {x₀ : ℝ × ℝ}
    {x : ℝ → ℝ × ℝ} (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    toggleEnergy p (x t₁) - toggleEnergy p (x t₂) =
      ∫ s in t₁..t₂, toggleDissipation p (x s) := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
    ((continuous_toggleEnergy p).comp_continuousOn
      (hx.continuousOn.mono fun s hs ↦ le_trans ht₁ hs.1))
    (fun s hs ↦ (hasDerivWithinAt_toggleEnergy hx (le_of_lt (lt_of_le_of_lt ht₁ hs.1))).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt ht₁ hs.1)))
    (ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le h12]
      exact (continuous_toggleDissipation p).neg.comp_continuousOn
        (hx.continuousOn.mono fun s hs ↦ le_trans ht₁ hs.1)))
  rw [intervalIntegral.integral_neg] at hftc
  dsimp only [Function.comp_def] at hftc
  change -∫ s in t₁..t₂, toggleDissipation p (x s) =
    toggleEnergy p (x t₂) - toggleEnergy p (x t₁) at hftc
  linarith

/-- The Cohen–Grossberg energy `toggleEnergy p` is non-increasing along every trajectory. -/
theorem toggle_energy_antitone {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (h12 : t₁ ≤ t₂) :
    toggleEnergy p (x t₂) ≤ toggleEnergy p (x t₁) := by
  have hsub := toggleEnergy_sub_eq_integral_dissipation hx ht₁ h12
  have hnn : 0 ≤ ∫ s in t₁..t₂, toggleDissipation p (x s) :=
    intervalIntegral.integral_nonneg h12 fun s _ ↦ toggleDissipation_nonneg p (x s)
  linarith

private theorem integral_pos_of_continuousOn_nonneg_pos {g : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b))
    (hnn : ∀ u ∈ Icc a b, 0 ≤ g u) (hs : s ∈ Icc a b) (hpos : 0 < g s) :
    0 < ∫ u in a..b, g u := by
  have hev : {u | g s / 2 < g u} ∈ 𝓝[Icc a b] s := (hcont s hs) (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhdsWithin_iff] at hev; rcases hev with ⟨δ, hδ, hball⟩
  set l : ℝ := max a (s - δ / 2); set r : ℝ := min b (s + δ / 2)
  have hlr : l < r :=
    lt_min (max_lt hab (by linarith [hs.2])) (max_lt (by linarith [hs.1]) (by linarith))
  have hal : a ≤ l := le_max_left _ _; have hrb : r ≤ b := min_le_left _ _
  have hint : ∀ u v, a ≤ u → u ≤ v → v ≤ b → IntervalIntegrable g volume u v := fun u v hu huv hv ↦
    (hcont.mono (by rw [uIcc_of_le huv]; exact fun z hz ↦ ⟨le_trans hu hz.1, le_trans hz.2 hv⟩)
      ).intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hint a l le_rfl hal (le_trans (le_of_lt hlr) hrb)) (hint l r hal (le_of_lt hlr) hrb)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    ((hint a l le_rfl hal (le_trans (le_of_lt hlr) hrb)).trans (hint l r hal (le_of_lt hlr) hrb))
    (hint r b (le_trans hal (le_of_lt hlr)) hrb le_rfl)
  have hnn1 : 0 ≤ ∫ u in a..l, g u := intervalIntegral.integral_nonneg hal fun u hu ↦
    hnn u ⟨hu.1, le_trans hu.2 (le_trans (le_of_lt hlr) hrb)⟩
  have hnn3 : 0 ≤ ∫ u in r..b, g u := intervalIntegral.integral_nonneg hrb fun u hu ↦
    hnn u ⟨le_trans (le_trans hal (le_of_lt hlr)) hu.1, hu.2⟩
  have hmid : (g s / 2) * (r - l) ≤ ∫ u in l..r, g u := by
    rw [show (g s / 2) * (r - l) = ∫ _ in l..r, (g s / 2) by
      rw [intervalIntegral.integral_const]; simp [smul_eq_mul, mul_comm]]
    refine intervalIntegral.integral_mono_on (le_of_lt hlr) intervalIntegrable_const
      (hint l r hal (le_of_lt hlr) hrb) fun u hu ↦ le_of_lt (hball ⟨?_, le_trans hal hu.1,
        le_trans hu.2 hrb⟩)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right a (s - δ / 2), hu.1],
      by linarith [min_le_right b (s + δ / 2), hu.2]⟩
  linarith [mul_pos (half_pos hpos) (sub_pos.mpr hlr)]

/-- No non-constant periodic orbit exists: every periodic trajectory of the toggle switch is a
constant equilibrium. -/
theorem toggle_no_nonconstant_periodic_orbit {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x)
    {P : ℝ} (hP : 0 < P) (hper : ∀ t ≥ 0, x (t + P) = x t) :
    (∀ t ≥ 0, x t = x 0) ∧ toggleField p (x 0) = 0 := by
  have hint0 : ∫ s in (0 : ℝ)..P, toggleDissipation p (x s) = 0 := by
    have hsub := toggleEnergy_sub_eq_integral_dissipation hx le_rfl (le_of_lt hP)
    rw [show x P = x 0 by simpa using hper 0 le_rfl, sub_self] at hsub; exact hsub.symm
  have hD0 : toggleDissipation p (x 0) = 0 := by
    by_contra hne
    have hpos : 0 < ∫ s in (0 : ℝ)..P, toggleDissipation p (x s) :=
      integral_pos_of_continuousOn_nonneg_pos hP
        ((continuous_toggleDissipation p).comp_continuousOn (hx.continuousOn.mono fun s hs ↦ hs.1))
        (fun u _ ↦ toggleDissipation_nonneg p (x u)) ⟨le_rfl, le_of_lt hP⟩
        (lt_of_le_of_ne (toggleDissipation_nonneg p (x 0)) (Ne.symm hne))
    linarith
  have hF0 : toggleField p (x 0) = 0 := (toggleDissipation_eq_zero_iff p (x 0)).mp hD0
  have hconst_sol : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ (fun _ ↦ x 0) :=
    ODE.isGlobalODESolutionIci_iff.mpr ⟨continuousOn_const, hx.apply_zero, fun t _ ↦ by
      rw [hF0]; exact hasDerivWithinAt_const t (Ici 0) (x 0)⟩
  have heq := (toggle_existsUnique_global_solution p x₀).choose_spec.2
  exact ⟨fun t ht ↦ (heq x hx ht).trans (heq (fun _ ↦ x 0) hconst_sol ht).symm, hF0⟩

private theorem hasDerivWithinAt_dissCoord {u v : ℝ → ℝ} {κ γ lam θ₁ θ₂ t v' : ℝ} {s : Set ℝ}
    (hu : HasDerivWithinAt u (κ * logisticNeg (v t) θ₂ lam - γ * u t) s t)
    (hv : HasDerivWithinAt v v' s t) :
    HasDerivWithinAt
      (fun τ ↦ (logisticNegSlope (u τ) θ₁ lam / κ) * (κ * logisticNeg (v τ) θ₂ lam - γ * u τ) ^ 2)
      (((lam * (-(logisticNegSlope (u t) θ₁ lam) * (1 - logisticNeg (u t) θ₁ lam) +
            logisticNeg (u t) θ₁ lam * logisticNegSlope (u t) θ₁ lam) *
            (κ * logisticNeg (v t) θ₂ lam - γ * u t)) / κ) *
          (κ * logisticNeg (v t) θ₂ lam - γ * u t) ^ 2 +
        (logisticNegSlope (u t) θ₁ lam / κ) *
          (2 * (κ * logisticNeg (v t) θ₂ lam - γ * u t) *
            (κ * (-(logisticNegSlope (v t) θ₂ lam) * v') -
              γ * (κ * logisticNeg (v t) θ₂ lam - γ * u t)))) s t := by
  have hf1 := hasDerivWithinAt_logisticNeg_comp (θ := θ₁) (lam := lam) hu
  have hg1 : HasDerivWithinAt (fun τ ↦ logisticNegSlope (u τ) θ₁ lam)
      (lam * (-(logisticNegSlope (u t) θ₁ lam) * (1 - logisticNeg (u t) θ₁ lam) +
        logisticNeg (u t) θ₁ lam * logisticNegSlope (u t) θ₁ lam) *
        (κ * logisticNeg (v t) θ₂ lam - γ * u t)) s t := by
    rw [show (fun τ ↦ logisticNegSlope (u τ) θ₁ lam) =
      fun τ ↦ lam * (logisticNeg (u τ) θ₁ lam * (1 - logisticNeg (u τ) θ₁ lam)) by
        ext τ; rw [logisticNegSlope_def]; ring]
    convert (hf1.fun_mul (hf1.const_sub 1)).const_mul lam using 1; ring
  have hFsq : HasDerivWithinAt (fun τ ↦ (κ * logisticNeg (v τ) θ₂ lam - γ * u τ) ^ 2)
      (2 * (κ * logisticNeg (v t) θ₂ lam - γ * u t) *
        (κ * (-(logisticNegSlope (v t) θ₂ lam) * v') -
          γ * (κ * logisticNeg (v t) θ₂ lam - γ * u t))) s t := by
    convert (((hasDerivWithinAt_logisticNeg_comp (θ := θ₂) (lam := lam) hv).const_mul κ).fun_sub
      (hu.const_mul γ)).pow 2 using 1; ring
  exact (hg1.div_const κ).fun_mul hFsq

/-- Along any toggle-switch trajectory, the vector field converges to zero: `F(x(t)) → 0` as
`t → ∞` (by energy dissipation and Barbalat's lemma). -/
theorem toggle_field_tendsto_zero {p : ToggleParams} {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hx : ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x) :
    Tendsto (fun t ↦ toggleField p (x t)) atTop (𝓝 0) := by
  set K : Set (ℝ × ℝ) :=
    Icc (min x₀.1 0) (max x₀.1 p.ρ₁) ×ˢ Icc (min x₀.2 0) (max x₀.2 p.ρ₂)
  have hK_c : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_m : ∀ t ≥ 0, x t ∈ K := fun _ ht ↦ toggle_global_bounds hx ht
  have hK_ne : K.Nonempty := ⟨x 0, hK_m 0 le_rfl⟩
  obtain ⟨u_min, _, hu_min⟩ :=
    hK_c.exists_isMinOn hK_ne (continuous_toggleEnergy p).continuousOn
  have hint_bound : ∀ T ≥ 0, ∫ t in (0 : ℝ)..T, toggleDissipation p (x t) ≤
      toggleEnergy p (x 0) - toggleEnergy p u_min := fun T hT ↦ by
    rw [← toggleEnergy_sub_eq_integral_dissipation hx le_rfl hT]
    have hle : toggleEnergy p u_min ≤ toggleEnergy p (x T) := hu_min (hK_m T hT)
    linarith
  have hcd := toggle_coord_derivs hx
  let cTerm : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun κ γ θ₁ θ₂ u₁ u₂ v₁ v₂ ↦
    ((p.lam * (-(logisticNegSlope u₁ θ₁ p.lam) * (1 - logisticNeg u₁ θ₁ p.lam) +
        logisticNeg u₁ θ₁ p.lam * logisticNegSlope u₁ θ₁ p.lam) * v₁) / κ) * v₁ ^ 2 +
    (logisticNegSlope u₁ θ₁ p.lam / κ) *
      (2 * v₁ * (κ * (-(logisticNegSlope u₂ θ₂ p.lam) * v₂) - γ * v₁))
  let ψ : ℝ × ℝ → ℝ := fun u ↦
    cTerm p.κ₁ p.γ₁ p.θ₁ p.θ₂ u.1 u.2 (toggleField p u).1 (toggleField p u).2 +
    cTerm p.κ₂ p.γ₂ p.θ₂ p.θ₁ u.2 u.1 (toggleField p u).2 (toggleField p u).1
  have hψ_cont : Continuous ψ := by
    have hct : ∀ κ γ θ₁ θ₂ (U₁ U₂ V₁ V₂ : ℝ × ℝ → ℝ),
        Continuous U₁ → Continuous U₂ → Continuous V₁ → Continuous V₂ →
        Continuous (fun u ↦ cTerm κ γ θ₁ θ₂ (U₁ u) (U₂ u) (V₁ u) (V₂ u)) :=
      fun κ γ θ₁ θ₂ U₁ U₂ V₁ V₂ hU₁ hU₂ hV₁ hV₂ ↦ by
        have hf1 : Continuous (fun u ↦ logisticNeg (U₁ u) θ₁ p.lam) :=
          (contDiff_logisticNeg θ₁ p.lam).continuous.comp hU₁
        have hg1 : Continuous (fun u ↦ logisticNegSlope (U₁ u) θ₁ p.lam) :=
          (continuous_logisticNegSlope θ₁ p.lam).comp hU₁
        have hg2 : Continuous (fun u ↦ logisticNegSlope (U₂ u) θ₂ p.lam) :=
          (continuous_logisticNegSlope θ₂ p.lam).comp hU₂
        exact (((((continuous_const.mul ((hg1.neg.mul (continuous_const.sub hf1)).add
          (hf1.mul hg1))).mul hV₁).div_const κ).mul (hV₁.pow 2)).add
          ((hg1.div_const κ).mul ((continuous_const.mul hV₁).mul
            ((continuous_const.mul (hg2.neg.mul hV₂)).sub (continuous_const.mul hV₁)))))
    have hF1 := continuous_fst.comp (continuous_toggleField p)
    have hF2 := continuous_snd.comp (continuous_toggleField p)
    exact (hct _ _ _ _ _ _ _ _ continuous_fst continuous_snd hF1 hF2).add
      (hct _ _ _ _ _ _ _ _ continuous_snd continuous_fst hF2 hF1)
  have hψ_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ toggleDissipation p (x s)) (ψ (x t)) (Ici 0) t := fun t ht ↦
    (hasDerivWithinAt_dissCoord (hcd.1 t ht) (hcd.2 t ht)).fun_add
      (hasDerivWithinAt_dissCoord (hcd.2 t ht) (hcd.1 t ht))
  obtain ⟨L₀, hL₀⟩ := hK_c.exists_bound_of_continuousOn hψ_cont.continuousOn
  have hlip : ∀ s ≥ 0, ∀ t ≥ 0,
      |toggleDissipation p (x s) - toggleDissipation p (x t)| ≤ max L₀ 1 * |s - t| :=
    fun s hs t ht ↦ by
      simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun u ↦ toggleDissipation p (x u)) (f' := fun u ↦ ψ (x u))
        (s := Ici (0 : ℝ)) (C := max L₀ 1) hψ_deriv
        (fun u hu ↦ le_trans (hL₀ (x u) (hK_m u hu)) (le_max_left _ _))
        (convex_Ici 0) ht hs
  have hD_zero : Tendsto (fun t ↦ toggleDissipation p (x t)) atTop (𝓝 0) :=
    barbalat_of_lipschitzOn (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (fun t _ ↦ toggleDissipation_nonneg p (x t)) hlip
      ((continuous_toggleDissipation p).comp_continuousOn hx.continuousOn) hint_bound
  let w : ℝ × ℝ → ℝ := fun u ↦
    min (logisticNegSlope u.1 p.θ₁ p.lam / p.κ₁) (logisticNegSlope u.2 p.θ₂ p.lam / p.κ₂)
  obtain ⟨u_w, _, hu_w⟩ := hK_c.exists_isMinOn hK_ne
    ((((continuous_logisticNegSlope p.θ₁ p.lam).comp continuous_fst).div_const _).min
      (((continuous_logisticNegSlope p.θ₂ p.lam).comp continuous_snd).div_const _)).continuousOn
  set c : ℝ := w u_w
  have hc_pos : 0 < c := lt_min
    (div_pos (logisticNegSlope_pos p.hlam) p.hκ₁) (div_pos (logisticNegSlope_pos p.hlam) p.hκ₂)
  rw [Metric.tendsto_atTop] at hD_zero ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hD_zero (c * ε ^ 2) (by positivity)
  refine ⟨max N 0, fun t ht ↦ ?_⟩
  have hDt : toggleDissipation p (x t) < c * ε ^ 2 := by
    have := hN t (le_trans (le_max_left _ _) ht)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (toggleDissipation_nonneg p (x t))] at this
  have hcw : c ≤ w (x t) := hu_w (hK_m t (le_trans (le_max_right _ _) ht))
  have hc1 := le_trans hcw (min_le_left _ _); have hc2 := le_trans hcw (min_le_right _ _)
  have hnn1 : 0 ≤ (logisticNegSlope (x t).1 p.θ₁ p.lam / p.κ₁) * (toggleField p (x t)).1 ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt (logisticNegSlope_pos p.hlam)) (le_of_lt p.hκ₁)) (sq_nonneg _)
  have hnn2 : 0 ≤ (logisticNegSlope (x t).2 p.θ₂ p.lam / p.κ₂) * (toggleField p (x t)).2 ^ 2 :=
    mul_nonneg (div_nonneg (le_of_lt (logisticNegSlope_pos p.hlam)) (le_of_lt p.hκ₂)) (sq_nonneg _)
  have habs : ∀ z : ℝ, c * z ^ 2 < c * ε ^ 2 → |z| < ε := fun z hz ↦ by
    have := lt_of_mul_lt_mul_left hz (le_of_lt hc_pos); nlinarith [sq_abs z, abs_nonneg z]
  unfold toggleDissipation at hDt
  have h1 : |(toggleField p (x t)).1| < ε := habs (toggleField p (x t)).1 (by
    nlinarith [sq_nonneg (toggleField p (x t)).1])
  have h2 : |(toggleField p (x t)).2| < ε := habs (toggleField p (x t)).2 (by
    nlinarith [sq_nonneg (toggleField p (x t)).2])
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_lt h1 h2

/-- Whenever the toggle switch has a unique equilibrium `x*`, it is globally asymptotically
stable on `ℝ × ℝ`: every trajectory converges to `x*` and `x*` is Lyapunov stable. -/
theorem toggle_unique_equilibrium_global_asymptotic_stability {p : ToggleParams} {xstar : ℝ × ℝ}
    (huniq : ∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = xstar) :
    (∀ x₀ : ℝ × ℝ, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
        Tendsto x atTop (𝓝 xstar)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ × ℝ, dist x₀ xstar < δ →
      ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
        ∀ t ≥ 0, dist (x t) xstar < ε) := by
  have hattr : ∀ x₀ : ℝ × ℝ, ∀ x : ℝ → ℝ × ℝ,
      ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
        Tendsto x atTop (𝓝 xstar) := fun x₀ x hx ↦ by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    rcases hnot with ⟨ε, hε, hseq⟩
    choose t ht_ge ht_dist using fun n : ℕ ↦ hseq (n : ℝ)
    obtain ⟨y, _, φ, hφ_mono, hφ_lim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq
      (fun n : ℕ ↦ toggle_global_bounds hx (le_trans (Nat.cast_nonneg n) (ht_ge n)))
    have ht_top : Tendsto (t ∘ φ) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦ by
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact ⟨N, fun n hn ↦
        le_trans hN (le_trans (Nat.cast_le.mpr (le_trans hn (hφ_mono.id_le n))) (ht_ge (φ n)))⟩
    have hy_eq : y = xstar := (huniq y).mp (tendsto_nhds_unique
      (((continuous_toggleField p).tendsto y).comp hφ_lim)
      ((toggle_field_tendsto_zero hx).comp ht_top))
    have hdist_lim : Tendsto (fun n ↦ dist (x (t (φ n))) xstar) atTop (𝓝 0) := by
      rw [hy_eq] at hφ_lim
      exact tendsto_iff_dist_tendsto_zero.mp hφ_lim
    linarith [ge_of_tendsto' hdist_lim fun n ↦ ht_dist (φ n)]
  have hE_strict : ∀ y : ℝ × ℝ, y ≠ xstar → toggleEnergy p xstar < toggleEnergy p y := fun y hy ↦ by
    obtain ⟨x, hx, _⟩ := toggle_existsUnique_global_solution p y
    have hlim_E : Tendsto (fun t ↦ toggleEnergy p (x t)) atTop (𝓝 (toggleEnergy p xstar)) :=
      ((continuous_toggleEnergy p).tendsto xstar).comp (hattr y x hx)
    have hE_ge : ∀ t₀ ≥ 0, toggleEnergy p xstar ≤ toggleEnergy p (x t₀) := fun t₀ ht₀ ↦
      le_of_tendsto hlim_E (Filter.eventually_atTop.mpr
        ⟨t₀, fun t ht ↦ toggle_energy_antitone hx ht₀ ht⟩)
    have hDpos : 0 < toggleDissipation p (x 0) := by
      rw [hx.apply_zero]
      exact lt_of_le_of_ne (toggleDissipation_nonneg p y)
        (Ne.symm (mt (toggleDissipation_eq_zero_iff p y).mp (mt (huniq y).mp hy)))
    have hDint : 0 < ∫ s in (0 : ℝ)..1, toggleDissipation p (x s) :=
      integral_pos_of_continuousOn_nonneg_pos zero_lt_one
        ((continuous_toggleDissipation p).comp_continuousOn (hx.continuousOn.mono fun s hs ↦ hs.1))
        (fun u _ ↦ toggleDissipation_nonneg p (x u)) ⟨le_rfl, zero_le_one⟩ hDpos
    have hsub := toggleEnergy_sub_eq_integral_dissipation hx le_rfl zero_le_one
    rw [hx.apply_zero] at hsub
    linarith [hE_ge 1 zero_le_one]
  refine ⟨hattr, fun ε hε ↦ ?_⟩
  set S : Set (ℝ × ℝ) := {y : ℝ × ℝ | dist y xstar = ε}
  have hS_c : IsCompact S := (isCompact_closedBall xstar ε).of_isClosed_subset
    (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
    (fun y hy ↦ by rw [Metric.mem_closedBall]; exact le_of_eq hy)
  have hS_ne : S.Nonempty := ⟨(xstar.1 + ε, xstar.2), by
    change dist (xstar.1 + ε, xstar.2) xstar = ε
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simp [abs_of_pos hε, le_of_lt hε]⟩
  obtain ⟨u_S, hu_S_mem, hu_S_min⟩ :=
    hS_c.exists_isMinOn hS_ne (continuous_toggleEnergy p).continuousOn
  have hm_gt : toggleEnergy p xstar < toggleEnergy p u_S := hE_strict u_S fun h ↦ by
    have hd : dist u_S xstar = ε := hu_S_mem; rw [h, dist_self] at hd; linarith
  have hev_E := ((continuous_toggleEnergy p).continuousAt (x := xstar)).eventually
    (Iio_mem_nhds hm_gt)
  rw [Metric.eventually_nhds_iff] at hev_E
  rcases hev_E with ⟨δ₀, hδ₀, hδ₀_prop⟩
  refine ⟨min δ₀ ε, lt_min hδ₀ hε, fun x₀ hx₀ x hx t ht ↦ ?_⟩
  by_contra hnot; push Not at hnot
  have hdist0 : dist (x 0) xstar < ε := by
    rw [hx.apply_zero]; exact lt_of_lt_of_le hx₀ (min_le_right _ _)
  obtain ⟨s, hs_mem, hs_eq⟩ := intermediate_value_Icc ht
    ((continuous_id.dist continuous_const).comp_continuousOn
      (hx.continuousOn.mono fun u hu ↦ hu.1)) ⟨le_of_lt hdist0, hnot⟩
  have hE_le : toggleEnergy p (x s) ≤ toggleEnergy p x₀ := by
    rw [← hx.apply_zero]; exact toggle_energy_antitone hx le_rfl hs_mem.1
  have hxs_S : x s ∈ S := by
    change dist (x s) xstar = ε
    simpa only [Function.comp_apply, id_eq] using hs_eq
  have hE_min : toggleEnergy p u_S ≤ toggleEnergy p (x s) := hu_S_min hxs_S
  linarith [hE_min, hδ₀_prop (lt_of_lt_of_le hx₀ (min_le_left _ _))]

/-! ### Part (ii): Jacobian Matrix, Real Eigenvalues, Stable Node vs. Saddle -/

/-- Jacobian matrix of `toggleField p` at `x = (x₁, x₂)`:
`J(x) = [[-γ₁, -κ₁ g₂(x₂)], [-κ₂ g₁(x₁), -γ₂]]`. -/
noncomputable def toggleJacobian (p : ToggleParams) (x : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-p.γ₁, -(p.κ₁ * logisticNegSlope x.2 p.θ₂ p.lam);
    -(p.κ₂ * logisticNegSlope x.1 p.θ₁ p.lam), -p.γ₂]

theorem toggleJacobian_def (p : ToggleParams) (x : ℝ × ℝ) :
    toggleJacobian p x =
      !![-p.γ₁, -(p.κ₁ * logisticNegSlope x.2 p.θ₂ p.lam);
        -(p.κ₂ * logisticNegSlope x.1 p.θ₁ p.lam), -p.γ₂] := by rfl

/-- The Fréchet derivative of `toggleField p` at `x` is given by `toggleJacobian p x`. -/
theorem hasFDerivAt_toggleField (p : ToggleParams) (x : ℝ × ℝ) :
    HasFDerivAt (toggleField p)
      (ContinuousLinearMap.prod
        (((-p.γ₁) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((-(p.κ₁ * logisticNegSlope x.2 p.θ₂ p.lam)) • ContinuousLinearMap.snd ℝ ℝ ℝ))
        (((-(p.κ₂ * logisticNegSlope x.1 p.θ₁ p.lam)) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          ((-p.γ₂) • ContinuousLinearMap.snd ℝ ℝ ℝ))) x := by
  have hcoord : ∀ (κ γ θ : ℝ) (π₁ π₂ : (ℝ × ℝ) →L[ℝ] ℝ),
      HasFDerivAt (fun u : ℝ × ℝ ↦ κ * logisticNeg (π₂ u) θ p.lam - γ * π₁ u)
        (((-γ) • π₁) + ((-(κ * logisticNegSlope (π₂ x) θ p.lam)) • π₂)) x :=
    fun κ γ θ π₁ π₂ ↦ by
      have hsub := (((hasDerivAt_logisticNeg (π₂ x) θ p.lam).hasFDerivAt.comp x
        (π₂.hasFDerivAt (x := x))).const_mul κ).fun_sub ((π₁.hasFDerivAt (x := x)).const_mul γ)
      convert hsub using 1
      · rfl
      · apply ContinuousLinearMap.ext; intro v
        simp [logisticNegSlope_def]; ring
  have h1 := hcoord p.κ₁ p.γ₁ p.θ₂ (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h2 := hcoord p.κ₂ p.γ₂ p.θ₁ (ContinuousLinearMap.snd ℝ ℝ ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  rw [add_comm] at h2
  exact h1.prodMk h2

theorem trace_toggleJacobian (p : ToggleParams) (x : ℝ × ℝ) :
    Matrix.trace (toggleJacobian p x) = -(p.γ₁ + p.γ₂) := by
  rw [toggleJacobian_def, Matrix.trace_fin_two]; simp; ring

theorem trace_toggleJacobian_neg (p : ToggleParams) (x : ℝ × ℝ) :
    Matrix.trace (toggleJacobian p x) < 0 := by
  rw [trace_toggleJacobian]; linarith [p.hγ₁, p.hγ₂]

theorem det_toggleJacobian (p : ToggleParams) (x : ℝ × ℝ) :
    Matrix.det (toggleJacobian p x) =
      p.γ₁ * p.γ₂ - p.κ₁ * p.κ₂ * logisticNegSlope x.1 p.θ₁ p.lam *
        logisticNegSlope x.2 p.θ₂ p.lam := by
  rw [toggleJacobian_def, Matrix.det_fin_two]; simp; ring

theorem toggleJacobian_discriminant_pos (p : ToggleParams) (x : ℝ × ℝ) :
    0 < (Matrix.trace (toggleJacobian p x)) ^ 2 - 4 * Matrix.det (toggleJacobian p x) := by
  rw [trace_toggleJacobian, det_toggleJacobian]
  have hpos : 0 < 4 * p.κ₁ * p.κ₂ * logisticNegSlope x.1 p.θ₁ p.lam *
      logisticNegSlope x.2 p.θ₂ p.lam :=
    mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) p.hκ₁) p.hκ₂)
      (logisticNegSlope_pos p.hlam)) (logisticNegSlope_pos p.hlam)
  nlinarith [sq_nonneg (p.γ₁ - p.γ₂)]

/-- Characteristic polynomial of `toggleJacobian p x`: `X² - (tr J) X + det J`. -/
theorem charpoly_toggleJacobian (p : ToggleParams) (x : ℝ × ℝ) :
    (toggleJacobian p x).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (Matrix.trace (toggleJacobian p x)) * Polynomial.X +
        Polynomial.C (Matrix.det (toggleJacobian p x)) := by
  rw [Matrix.charpoly, Matrix.det_fin_two, trace_toggleJacobian, det_toggleJacobian]
  simp [Matrix.charmatrix, toggleJacobian_def]; ring

/-- Every complex root of the characteristic polynomial of `toggleJacobian p x` is real
(`μ.im = 0`), so no equilibrium can be a focus or exhibit damped oscillations. -/
theorem toggleJacobian_eigenvalues_real (p : ToggleParams) (x : ℝ × ℝ)
    (μ : ℂ) (hμ : Polynomial.aeval μ (toggleJacobian p x).charpoly = 0) :
    μ.im = 0 := by
  set t := Matrix.trace (toggleJacobian p x)
  set d := Matrix.det (toggleJacobian p x)
  set r := Real.sqrt (t ^ 2 - 4 * d)
  have hquad : μ ^ 2 - (t : ℂ) * μ + (d : ℂ) = 0 := by
    rw [charpoly_toggleJacobian] at hμ; simpa [t, d] using hμ
  have hr2 : (r : ℂ) ^ 2 = (t : ℂ) ^ 2 - 4 * (d : ℂ) := by
    have h : r ^ 2 = t ^ 2 - 4 * d :=
      Real.sq_sqrt (le_of_lt (toggleJacobian_discriminant_pos p x))
    exact_mod_cast h
  have hfac : (2 * μ - (t : ℂ) - (r : ℂ)) * (2 * μ - (t : ℂ) + (r : ℂ)) = 0 := by
    linear_combination 4 * hquad - hr2
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [show μ = (((t + r) / 2 : ℝ) : ℂ) by push_cast; linear_combination h1 / 2, Complex.ofReal_im]
  · rw [show μ = (((t - r) / 2 : ℝ) : ℂ) by push_cast; linear_combination h2 / 2, Complex.ofReal_im]

private theorem charpoly_toggleJacobian_root_iff (p : ToggleParams) (x : ℝ × ℝ) (μ : ℝ) :
    Polynomial.aeval μ (toggleJacobian p x).charpoly = 0 ↔
      μ = (Matrix.trace (toggleJacobian p x) -
            Real.sqrt ((Matrix.trace (toggleJacobian p x)) ^ 2 -
              4 * Matrix.det (toggleJacobian p x))) / 2 ∨
      μ = (Matrix.trace (toggleJacobian p x) +
            Real.sqrt ((Matrix.trace (toggleJacobian p x)) ^ 2 -
              4 * Matrix.det (toggleJacobian p x))) / 2 := by
  set t := Matrix.trace (toggleJacobian p x); set d := Matrix.det (toggleJacobian p x)
  set r := Real.sqrt (t ^ 2 - 4 * d)
  have hr2 : r ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt (le_of_lt (toggleJacobian_discriminant_pos p x))
  rw [charpoly_toggleJacobian]
  simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> nlinarith [hr2]⟩
  rcases mul_eq_zero.mp (show (2 * μ - t - r) * (2 * μ - t + r) = 0 by nlinarith [hr2]) with
    h1 | h2
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

/-- Real eigenvalues of `toggleJacobian p x` are both strictly negative (stable node) if and only
if `0 < det J`. -/
theorem toggleJacobian_stable_node_iff (p : ToggleParams) (x : ℝ × ℝ) :
    (∀ μ : ℝ, Polynomial.aeval μ (toggleJacobian p x).charpoly = 0 → μ < 0) ↔
      0 < Matrix.det (toggleJacobian p x) := by
  set t := Matrix.trace (toggleJacobian p x); set d := Matrix.det (toggleJacobian p x)
  set r := Real.sqrt (t ^ 2 - 4 * d)
  have ht := trace_toggleJacobian_neg p x
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (toggleJacobian_discriminant_pos p x)
  have hr2 : r ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt (le_of_lt (toggleJacobian_discriminant_pos p x))
  refine ⟨fun hall ↦ ?_, fun hd μ hμ ↦ ?_⟩
  · have := hall _ ((charpoly_toggleJacobian_root_iff p x _).mpr (Or.inr rfl)); nlinarith
  · rcases (charpoly_toggleJacobian_root_iff p x μ).mp hμ with rfl | rfl <;> nlinarith

/-- `toggleJacobian p x` has one strictly negative and one strictly positive real eigenvalue
(saddle point) if and only if `det J < 0`. -/
theorem toggleJacobian_saddle_iff (p : ToggleParams) (x : ℝ × ℝ) :
    (∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
      Polynomial.aeval μ₁ (toggleJacobian p x).charpoly = 0 ∧
      Polynomial.aeval μ₂ (toggleJacobian p x).charpoly = 0) ↔
      Matrix.det (toggleJacobian p x) < 0 := by
  set t := Matrix.trace (toggleJacobian p x); set d := Matrix.det (toggleJacobian p x)
  set r := Real.sqrt (t ^ 2 - 4 * d)
  have ht := trace_toggleJacobian_neg p x
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (toggleJacobian_discriminant_pos p x)
  have hr2 : r ^ 2 = t ^ 2 - 4 * d := Real.sq_sqrt (le_of_lt (toggleJacobian_discriminant_pos p x))
  constructor
  · rintro ⟨_, μ₂, _, hμ₂_pos, _, hμ₂_root⟩
    rcases (charpoly_toggleJacobian_root_iff p x μ₂).mp hμ₂_root with h1 | h2 <;> nlinarith
  · intro hd
    exact ⟨(t - r) / 2, (t + r) / 2, by linarith, by nlinarith,
      (charpoly_toggleJacobian_root_iff p x _).mpr (Or.inl rfl),
      (charpoly_toggleJacobian_root_iff p x _).mpr (Or.inr rfl)⟩

/-! ### Part (iii): Fixed-Point Reduction, Negative Schwarzian, and Hyperbolic Dichotomy -/

/-- Equilibria of `toggleField p` correspond bijectively to fixed points of `toggleMap p`. -/
theorem toggle_equilibrium_iff_fixedPoint (p : ToggleParams) (x₁ x₂ : ℝ) :
    toggleField p (x₁, x₂) = 0 ↔
      toggleMap p x₁ = x₁ ∧ x₂ = p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam := by
  rw [Prod.ext_iff]
  simp only [toggleField_fst, toggleField_snd, Prod.fst_zero, Prod.snd_zero, sub_eq_zero,
    toggleMap_def, ToggleParams.ρ₁_def, ToggleParams.ρ₂_def]
  have hγ₁ : p.γ₁ ≠ 0 := ne_of_gt p.hγ₁
  have hγ₂ : p.γ₂ ≠ 0 := ne_of_gt p.hγ₂
  constructor
  · rintro ⟨h1, h2⟩
    have hx₂ : x₂ = p.κ₂ / p.γ₂ * logisticNeg x₁ p.θ₁ p.lam := by field_simp [hγ₂]; linarith
    refine ⟨?_, hx₂⟩
    rw [← hx₂]; field_simp [hγ₁]; linarith
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← h2] at h1
      have hmul := congrArg (p.γ₁ * ·) h1
      field_simp [hγ₁] at hmul; linarith
    · have hmul := congrArg (p.γ₂ * ·) h2
      field_simp [hγ₂] at hmul; linarith

theorem toggleMap_strictMono (p : ToggleParams) : StrictMono (toggleMap p) := by
  intro a b hab
  rw [toggleMap_def, toggleMap_def]
  exact mul_lt_mul_of_pos_left
    (logisticNeg_strictAnti p.hlam
      (mul_lt_mul_of_pos_left (logisticNeg_strictAnti p.hlam hab) p.ρ₂_pos))
    p.ρ₁_pos

theorem toggleMap_pos (p : ToggleParams) (x₁ : ℝ) : 0 < toggleMap p x₁ := by
  rw [toggleMap_def]; exact mul_pos p.ρ₁_pos (logisticNeg_pos _ _ _)

theorem toggleMap_lt_ρ₁ (p : ToggleParams) (x₁ : ℝ) : toggleMap p x₁ < p.ρ₁ := by
  rw [toggleMap_def]
  nlinarith [p.ρ₁_pos, logisticNeg_lt_one (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam]

theorem toggleMap_zero_pos (p : ToggleParams) : 0 < toggleMap p 0 := toggleMap_pos p 0

theorem toggleMap_ρ₁_lt (p : ToggleParams) : toggleMap p p.ρ₁ < p.ρ₁ := toggleMap_lt_ρ₁ p p.ρ₁

theorem fixedPoint_toggleMap_mem_Ioo {p : ToggleParams} {x₁ : ℝ}
    (hx : x₁ ∈ Function.fixedPoints (toggleMap p)) : x₁ ∈ Ioo 0 p.ρ₁ := by
  have hfix : toggleMap p x₁ = x₁ := hx
  rw [← hfix]
  exact ⟨toggleMap_pos p x₁, toggleMap_lt_ρ₁ p x₁⟩

theorem hasDerivAt_toggleMap (p : ToggleParams) (x₁ : ℝ) :
    HasDerivAt (toggleMap p)
      (p.ρ₁ * p.ρ₂ * logisticNegSlope x₁ p.θ₁ p.lam *
        logisticNegSlope (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam) x₁ := by
  have hfn : toggleMap p =
      (fun u ↦ p.ρ₁ * logisticNeg u p.θ₂ p.lam) ∘ (fun t ↦ p.ρ₂ * logisticNeg t p.θ₁ p.lam) :=
    funext fun t ↦ toggleMap_def p t
  rw [hfn]
  have h1 : HasDerivAt (fun t ↦ p.ρ₂ * logisticNeg t p.θ₁ p.lam)
      (p.ρ₂ * -(logisticNegSlope x₁ p.θ₁ p.lam)) x₁ := by
    convert (hasDerivAt_logisticNeg x₁ p.θ₁ p.lam).const_mul p.ρ₂ using 1
    rw [logisticNegSlope_def]
  have h2 : HasDerivAt (fun u ↦ p.ρ₁ * logisticNeg u p.θ₂ p.lam)
      (p.ρ₁ * -(logisticNegSlope (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam))
      (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) := by
    convert (hasDerivAt_logisticNeg (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam).const_mul
      p.ρ₁ using 1
    rw [logisticNegSlope_def]
  convert h2.comp x₁ h1 using 1
  ring

theorem deriv_toggleMap (p : ToggleParams) (x₁ : ℝ) :
    deriv (toggleMap p) x₁ =
      p.ρ₁ * p.ρ₂ * logisticNegSlope x₁ p.θ₁ p.lam *
        logisticNegSlope (p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) p.θ₂ p.lam :=
  (hasDerivAt_toggleMap p x₁).deriv

theorem deriv_toggleMap_pos (p : ToggleParams) (x₁ : ℝ) : 0 < deriv (toggleMap p) x₁ := by
  rw [deriv_toggleMap]
  have hρ₁ := p.ρ₁_pos; have hρ₂ := p.ρ₂_pos
  have hg₁ := logisticNegSlope_pos p.hlam (x := x₁) (θ := p.θ₁)
  have hg₂ := logisticNegSlope_pos p.hlam (x := p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) (θ := p.θ₂)
  positivity

/-- Core Jacobian–slope identity (Proposition 3.2(iii)): at every equilibrium `(x₁*, x₂*)`,
`det J(x₁*, x₂*) = γ₁ γ₂ (1 - T'(x₁*))`. -/
theorem det_toggleJacobian_eq_mul_one_sub_deriv {p : ToggleParams} {x₁ x₂ : ℝ}
    (heq : toggleField p (x₁, x₂) = 0) :
    Matrix.det (toggleJacobian p (x₁, x₂)) = p.γ₁ * p.γ₂ * (1 - deriv (toggleMap p) x₁) := by
  have hx₂ : x₂ = p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam :=
    ((toggle_equilibrium_iff_fixedPoint p x₁ x₂).mp heq).2
  rw [det_toggleJacobian, deriv_toggleMap, hx₂, ToggleParams.ρ₁_def, ToggleParams.ρ₂_def]
  field_simp [ne_of_gt p.hγ₁, ne_of_gt p.hγ₂]

/-- `toggleMap p` has strictly negative Schwarzian derivative on all of `ℝ`. -/
theorem hasNegSchwarzianOn_toggleMap (p : ToggleParams) :
    Dynamics.HasNegSchwarzianOn (toggleMap p) Set.univ := by
  have hfn : toggleMap p =
      (fun u ↦ p.ρ₁ * logisticNeg u p.θ₂ p.lam) ∘ (fun t ↦ p.ρ₂ * logisticNeg t p.θ₁ p.lam) :=
    funext fun t ↦ toggleMap_def p t
  rw [hfn]
  exact (hasNegSchwarzianOn_affine_mul_logisticNeg (ne_of_gt p.ρ₁_pos) (ne_of_gt p.hlam)).comp
    (hasNegSchwarzianOn_affine_mul_logisticNeg (ne_of_gt p.ρ₂_pos) (ne_of_gt p.hlam))
    (Set.mapsTo_univ _ _)

/-- `toggleMap p` has finitely many fixed points, at least one and at most three. -/
theorem toggleMap_fixedPoints_finite_and_card_le_three (p : ToggleParams) :
    (Function.fixedPoints (toggleMap p)).Finite ∧
      1 ≤ Set.ncard (Function.fixedPoints (toggleMap p)) ∧
      Set.ncard (Function.fixedPoints (toggleMap p)) ≤ 3 := by
  have hsub : Function.fixedPoints (toggleMap p) =
      Function.fixedPoints (toggleMap p) ∩ Icc 0 p.ρ₁ := by
    ext x
    simp only [mem_inter_iff, iff_self_and]
    intro hx; exact ⟨le_of_lt (fixedPoint_toggleMap_mem_Ioo hx).1,
      le_of_lt (fixedPoint_toggleMap_mem_Ioo hx).2⟩
  have h3 := ((hasNegSchwarzianOn_toggleMap p).mono (subset_univ (Icc 0 p.ρ₁))
    ).ncard_fixedPoints_inter_Icc_le_three fun x _ ↦ deriv_toggleMap_pos p x
  rw [← hsub] at h3
  have hcont : Continuous (fun x ↦ toggleMap p x - x) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_toggleMap p x).continuousAt).sub
      continuous_id
  have h0_mem : (0 : ℝ) ∈ Icc (toggleMap p p.ρ₁ - p.ρ₁) (toggleMap p 0 - 0) :=
    ⟨by linarith [toggleMap_ρ₁_lt p], by linarith [toggleMap_zero_pos p]⟩
  obtain ⟨xstar, _, hxstar⟩ := intermediate_value_Icc' (le_of_lt p.ρ₁_pos) hcont.continuousOn h0_mem
  exact ⟨h3.1, Nat.succ_le_of_lt ((Set.ncard_pos h3.1).mpr ⟨xstar, sub_eq_zero.mp hxstar⟩), h3.2⟩

private theorem hasDerivAt_toggleMap_sub_id (p : ToggleParams) (x : ℝ) :
    HasDerivAt (fun t ↦ toggleMap p t - t) (deriv (toggleMap p) x - 1) x := by
  rw [deriv_toggleMap]
  exact (hasDerivAt_toggleMap p x).fun_sub (hasDerivAt_id x)

private theorem exists_sign_near_zero_pos {f : ℝ → ℝ} {c f' : ℝ}
    (hf : HasDerivAt f f' c) (hfc : f c = 0) (hpos : 0 < f') :
    (∀ a < c, ∃ x ∈ Ioo a c, f x < 0) ∧ (∀ b > c, ∃ x ∈ Ioo c b, 0 < f x) := by
  have hev : {x | 0 < slope f c x} ∈ 𝓝[≠] c :=
    (hasDerivAt_iff_tendsto_slope.mp hf) (Ioi_mem_nhds hpos)
  rw [Metric.mem_nhdsWithin_iff] at hev; rcases hev with ⟨δ, hδ, hball⟩
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · set x := max ((a + c) / 2) (c - δ / 2)
    have hxc : x < c := max_lt (by linarith) (by linarith)
    have hq : 0 < slope f c x := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hxc)]
      linarith [le_max_right ((a + c) / 2) (c - δ / 2)], ne_of_lt hxc⟩
    rw [slope_def_field, hfc, sub_zero] at hq
    have hneg := mul_neg_of_pos_of_neg hq (sub_neg.mpr hxc)
    rw [div_mul_cancel₀ _ (ne_of_lt (sub_neg.mpr hxc))] at hneg
    exact ⟨x, ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), hxc⟩, hneg⟩
  · set x := min ((c + b) / 2) (c + δ / 2)
    have hcx : c < x := lt_min (by linarith) (by linarith)
    have hq : 0 < slope f c x := hball ⟨by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hcx)]
      linarith [min_le_right ((c + b) / 2) (c + δ / 2)], ne_of_gt hcx⟩
    rw [slope_def_field, hfc, sub_zero] at hq
    have hpos' := mul_pos hq (sub_pos.mpr hcx)
    rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hcx))] at hpos'
    exact ⟨x, ⟨hcx, lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩, hpos'⟩

private theorem exists_sign_near_zero_neg {f : ℝ → ℝ} {c f' : ℝ}
    (hf : HasDerivAt f f' c) (hfc : f c = 0) (hneg : f' < 0) :
    (∀ a < c, ∃ x ∈ Ioo a c, 0 < f x) ∧ (∀ b > c, ∃ x ∈ Ioo c b, f x < 0) := by
  have h := exists_sign_near_zero_pos hf.neg (by simp [hfc]) (neg_pos.mpr hneg)
  exact ⟨fun a ha ↦ let ⟨x, hx, hfx⟩ := h.1 a ha; ⟨x, hx, neg_lt_zero.mp hfx⟩,
    fun b hb ↦ let ⟨x, hx, hfx⟩ := h.2 b hb; ⟨x, hx, neg_pos.mp hfx⟩⟩

private theorem neg_on_Ioo_of_no_fixedPoint {p : ToggleParams} {a b x₀ : ℝ}
    (hno : ∀ x ∈ Ioo a b, toggleMap p x ≠ x) (hx₀ : x₀ ∈ Ioo a b)
    (hneg : toggleMap p x₀ - x₀ < 0) : ∀ x ∈ Ioo a b, toggleMap p x - x < 0 := by
  have hcont : Continuous (fun x ↦ toggleMap p x - x) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_toggleMap p x).continuousAt).sub
      continuous_id
  intro x hx; by_contra hge; push Not at hge
  have hgt : 0 < toggleMap p x - x := lt_of_le_of_ne hge (Ne.symm (sub_ne_zero.mpr (hno x hx)))
  rcases le_total x x₀ with hxx₀ | hx₀x
  · obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc' hxx₀ hcont.continuousOn ⟨le_of_lt hneg, le_of_lt hgt⟩
    exact hno c ⟨lt_of_lt_of_le hx.1 hc.1, lt_of_le_of_lt hc.2 hx₀.2⟩ (sub_eq_zero.mp hc0)
  · obtain ⟨c, hc, hc0⟩ :=
      intermediate_value_Icc hx₀x hcont.continuousOn ⟨le_of_lt hneg, le_of_lt hgt⟩
    exact hno c ⟨lt_of_lt_of_le hx₀.1 hc.1, lt_of_le_of_lt hc.2 hx.2⟩ (sub_eq_zero.mp hc0)

/-- Hyperbolic dichotomy (Proposition 3.2(iii)): if every fixed point of `toggleMap p` is
hyperbolic (`T'(x₁*) ≠ 1`), then the toggle switch is either
(a) **monostable** (one equilibrium, a stable node, globally asymptotically stable on `ℝ × ℝ`), or
(b) **bistable** (exactly three equilibria `a < b < c` alternating stable node – saddle – stable
node). -/
theorem toggle_hyperbolic_dichotomy (p : ToggleParams)
    (hHyp : ∀ x₁ ∈ Function.fixedPoints (toggleMap p), deriv (toggleMap p) x₁ ≠ 1) :
    (∃ xstar : ℝ × ℝ,
      (∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = xstar) ∧
      deriv (toggleMap p) xstar.1 < 1 ∧
      0 < Matrix.det (toggleJacobian p xstar) ∧
      (∀ x₀ : ℝ × ℝ, ∀ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x → Tendsto x atTop (𝓝 xstar)) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ × ℝ, dist x₀ xstar < δ →
        ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          ∀ t ≥ 0, dist (x t) xstar < ε)) ∨
    (∃ a b c : ℝ, 0 < a ∧ a < b ∧ b < c ∧ c < p.ρ₁ ∧
      Function.fixedPoints (toggleMap p) = {a, b, c} ∧
      deriv (toggleMap p) a < 1 ∧ 1 < deriv (toggleMap p) b ∧ deriv (toggleMap p) c < 1 ∧
      0 < Matrix.det (toggleJacobian p (a, p.ρ₂ * logisticNeg a p.θ₁ p.lam)) ∧
      Matrix.det (toggleJacobian p (b, p.ρ₂ * logisticNeg b p.θ₁ p.lam)) < 0 ∧
      0 < Matrix.det (toggleJacobian p (c, p.ρ₂ * logisticNeg c p.θ₁ p.lam))) := by
  obtain ⟨hfin, hge1, hle3⟩ := toggleMap_fixedPoints_finite_and_card_le_three p
  set F : Finset ℝ := hfin.toFinset
  have hF_mem : ∀ x, x ∈ F ↔ x ∈ Function.fixedPoints (toggleMap p) := fun _ ↦
    Set.Finite.mem_toFinset hfin
  have hF_card : F.card = Set.ncard (Function.fixedPoints (toggleMap p)) :=
    (Set.ncard_eq_toFinset_card _ hfin).symm
  have hF_ne : F.Nonempty := Finset.card_pos.mp (by omega)
  have hcont : Continuous (fun t ↦ toggleMap p t - t) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_toggleMap p t).continuousAt).sub
      continuous_id
  have hmin_lt : deriv (toggleMap p) (F.min' hF_ne) < 1 := by
    set a := F.min' hF_ne
    have ha_fix : toggleMap p a = a := (hF_mem a).mp (Finset.min'_mem F hF_ne)
    refine lt_of_le_of_ne ?_ (hHyp a ha_fix)
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, hx_neg⟩ := (exists_sign_near_zero_pos (hasDerivAt_toggleMap_sub_id p a)
      (sub_eq_zero.mpr ha_fix) (sub_pos.mpr hgt)).1 0 (fixedPoint_toggleMap_mem_Ioo ha_fix).1
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (le_of_lt hx.1) hcont.continuousOn
      ⟨le_of_lt hx_neg, by linarith [toggleMap_zero_pos p]⟩
    have hz_lt : z < a := lt_of_le_of_lt hz.2 hx.2
    exact not_le_of_gt hz_lt (Finset.min'_le F z ((hF_mem z).mpr (sub_eq_zero.mp hz0)))
  have hmax_lt : deriv (toggleMap p) (F.max' hF_ne) < 1 := by
    set c := F.max' hF_ne
    have hc_fix : toggleMap p c = c := (hF_mem c).mp (Finset.max'_mem F hF_ne)
    refine lt_of_le_of_ne ?_ (hHyp c hc_fix)
    by_contra hgt; push Not at hgt
    obtain ⟨x, hx, hx_pos⟩ := (exists_sign_near_zero_pos (hasDerivAt_toggleMap_sub_id p c)
      (sub_eq_zero.mpr hc_fix) (sub_pos.mpr hgt)).2 p.ρ₁ (fixedPoint_toggleMap_mem_Ioo hc_fix).2
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (le_of_lt hx.2) hcont.continuousOn
      ⟨by linarith [toggleMap_ρ₁_lt p], le_of_lt hx_pos⟩
    have hc_lt : c < z := lt_of_lt_of_le hx.1 hz.1
    exact not_le_of_gt hc_lt (Finset.le_max' F z ((hF_mem z).mpr (sub_eq_zero.mp hz0)))
  have hmin_lt_max : 2 ≤ F.card → F.min' hF_ne < F.max' hF_ne := fun h2 ↦ by
    by_contra hle
    have heq := le_antisymm (Finset.min'_le F _ (Finset.max'_mem F hF_ne)) (not_lt.mp hle)
    have := Finset.card_le_card (show F ⊆ {F.min' hF_ne} from fun x hx ↦ Finset.mem_singleton.mpr
      (le_antisymm (heq ▸ Finset.le_max' F x hx) (Finset.min'_le F x hx)))
    simp at this; omega
  have hdet_pos : ∀ u, toggleMap p u = u → deriv (toggleMap p) u < 1 →
      0 < Matrix.det (toggleJacobian p (u, p.ρ₂ * logisticNeg u p.θ₁ p.lam)) := fun u hu hd ↦ by
    rw [det_toggleJacobian_eq_mul_one_sub_deriv
      ((toggle_equilibrium_iff_fixedPoint p _ _).mpr ⟨hu, rfl⟩)]
    exact mul_pos (mul_pos p.hγ₁ p.hγ₂) (sub_pos.mpr hd)
  rcases (by omega : F.card = 1 ∨ F.card = 2 ∨ F.card = 3) with h1 | h2 | h3
  · left
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp h1
    rw [show F.min' hF_ne = a by simp [ha_eq]] at hmin_lt
    have ha_fix : toggleMap p a = a := (hF_mem a).mp (by simp [ha_eq])
    set xstar : ℝ × ℝ := (a, p.ρ₂ * logisticNeg a p.θ₁ p.lam)
    have huniq : ∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = xstar := fun ⟨y₁, y₂⟩ ↦ by
      rw [toggle_equilibrium_iff_fixedPoint]
      refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun h ↦ by
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        dsimp only [xstar] at h1 h2; rw [h1, h2]; exact ⟨ha_fix, rfl⟩⟩
      have hyF : y₁ = a := by have := (hF_mem y₁).mpr hy₁; rwa [ha_eq, Finset.mem_singleton] at this
      exact Prod.ext hyF (hyF ▸ hy₂)
    obtain ⟨hattr, hstab⟩ := toggle_unique_equilibrium_global_asymptotic_stability huniq
    exact ⟨xstar, huniq, hmin_lt, hdet_pos a ha_fix hmin_lt, hattr, hstab⟩
  · exfalso
    set a := F.min' hF_ne; set c := F.max' hF_ne
    have hac : a < c := hmin_lt_max (by omega)
    have hno : ∀ x ∈ Ioo a c, toggleMap p x ≠ x := fun x hx hfx ↦ by
      have hsub : ({a, x, c} : Finset ℝ) ⊆ F := fun u hu ↦ by
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact Finset.min'_mem F hF_ne
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact (hF_mem u).mpr hfx
          · rw [Finset.mem_singleton.mp hu]; exact Finset.max'_mem F hF_ne
      have hcard3 : ({a, x, c} : Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt hx.2]
        · simp [ne_of_lt hx.1, ne_of_lt hac]
      have := Finset.card_le_card hsub; omega
    obtain ⟨x₁, hx₁, hx₁_neg⟩ := (exists_sign_near_zero_neg (hasDerivAt_toggleMap_sub_id p a)
      (sub_eq_zero.mpr ((hF_mem a).mp (Finset.min'_mem F hF_ne))) (sub_neg.mpr hmin_lt)).2 c hac
    obtain ⟨x₂, hx₂, hx₂_pos⟩ := (exists_sign_near_zero_neg (hasDerivAt_toggleMap_sub_id p c)
      (sub_eq_zero.mpr ((hF_mem c).mp (Finset.max'_mem F hF_ne))) (sub_neg.mpr hmax_lt)).1 a hac
    linarith [neg_on_Ioo_of_no_fixedPoint hno hx₁ hx₁_neg x₂ hx₂]
  · right
    set a := F.min' hF_ne; set c := F.max' hF_ne
    have ha_mem := Finset.min'_mem F hF_ne; have hc_mem := Finset.max'_mem F hF_ne
    have hac : a < c := hmin_lt_max (by omega)
    have hsub_ac : ({a, c} : Finset ℝ) ⊆ F := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl <;> assumption
    obtain ⟨b, hb_sdiff⟩ := Finset.card_pos.mp (show 0 < (F \ {a, c}).card by
      rw [Finset.card_sdiff_of_subset hsub_ac, h3, Finset.card_pair (ne_of_lt hac)]; omega)
    have hb_mem : b ∈ F := (Finset.mem_sdiff.mp hb_sdiff).1
    have hab : a < b := lt_of_le_of_ne (Finset.min'_le F b hb_mem)
      (Ne.symm fun h ↦ (Finset.mem_sdiff.mp hb_sdiff).2 (by simp [h]))
    have hbc : b < c := lt_of_le_of_ne (Finset.le_max' F b hb_mem)
      (fun h ↦ (Finset.mem_sdiff.mp hb_sdiff).2 (by simp [h]))
    have hF_eq : F = {a, b, c} := by
      have hsub : ({a, b, c} : Finset ℝ) ⊆ F := fun u hu ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl <;> assumption
      have hcard3 : ({a, b, c} : Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt hbc]
        · simp [ne_of_lt hab, ne_of_lt hac]
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hset_eq : Function.fixedPoints (toggleMap p) = {a, b, c} := by
      ext x; rw [← hF_mem, hF_eq]; simp
    have hno_ab : ∀ x ∈ Ioo a b, toggleMap p x ≠ x := fun x hx hfx ↦ by
      rcases (hset_eq ▸ hfx : x ∈ ({a, b, c} : Set ℝ)) with rfl | rfl | rfl <;>
        linarith [hx.1, hx.2]
    obtain ⟨x₁, hx₁, hx₁_neg⟩ := (exists_sign_near_zero_neg (hasDerivAt_toggleMap_sub_id p a)
      (sub_eq_zero.mpr ((hF_mem a).mp ha_mem)) (sub_neg.mpr hmin_lt)).2 b hab
    have hneg_ab := neg_on_Ioo_of_no_fixedPoint hno_ab hx₁ hx₁_neg
    have hdb_gt : 1 < deriv (toggleMap p) b := by
      refine lt_of_le_of_ne ?_ (Ne.symm (hHyp b ((hF_mem b).mp hb_mem)))
      by_contra hlt; push Not at hlt
      obtain ⟨x₂, hx₂, hx₂_pos⟩ := (exists_sign_near_zero_neg (hasDerivAt_toggleMap_sub_id p b)
        (sub_eq_zero.mpr ((hF_mem b).mp hb_mem)) (sub_neg.mpr hlt)).1 a hab
      linarith [hneg_ab x₂ hx₂]
    exact ⟨a, b, c, (fixedPoint_toggleMap_mem_Ioo ((hF_mem a).mp ha_mem)).1, hab, hbc,
      (fixedPoint_toggleMap_mem_Ioo ((hF_mem c).mp hc_mem)).2, hset_eq, hmin_lt, hdb_gt, hmax_lt,
      hdet_pos a ((hF_mem a).mp ha_mem) hmin_lt,
      by rw [det_toggleJacobian_eq_mul_one_sub_deriv
          ((toggle_equilibrium_iff_fixedPoint p _ _).mpr ⟨(hF_mem b).mp hb_mem, rfl⟩)]
         exact mul_neg_of_pos_of_neg (mul_pos p.hγ₁ p.hγ₂) (sub_neg.mpr hdb_gt),
      hdet_pos c ((hF_mem c).mp hc_mem) hmax_lt⟩

/-! ### Part (iv): Symmetric Toggle Switch and Supercritical Pitchfork Bifurcation -/

/-- Existence and uniqueness of the symmetric equilibrium `x_s = (κ/γ) f⁻(x_s, θ, λ) ∈ (0, κ/γ)`. -/
theorem existsUnique_symm_equilibrium {κ γ lam θ : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) :
    ∃! x_s : ℝ, x_s = (κ / γ) * logisticNeg x_s θ lam ∧ x_s ∈ Ioo 0 (κ / γ) := by
  set ρ : ℝ := κ / γ
  have hρ : 0 < ρ := div_pos hκ hγ
  let φ : ℝ → ℝ := fun x ↦ ρ * logisticNeg x θ lam - x
  have hφ_anti : StrictAnti φ := fun _ _ hab ↦ by
    dsimp only [φ]
    linarith [mul_lt_mul_of_pos_left (logisticNeg_strictAnti hlam (θ := θ) hab) hρ]
  have h0_mem : (0 : ℝ) ∈ Icc (φ ρ) (φ 0) :=
    ⟨by dsimp only [φ]; nlinarith [logisticNeg_lt_one ρ θ lam],
      by dsimp only [φ]; rw [sub_zero]; exact le_of_lt (mul_pos hρ (logisticNeg_pos _ _ _))⟩
  obtain ⟨x_s, _, hx_zero⟩ := intermediate_value_Icc' (le_of_lt hρ)
    ((continuous_const.mul (contDiff_logisticNeg θ lam).continuous).sub continuous_id).continuousOn
    h0_mem
  have hxs_eq : x_s = ρ * logisticNeg x_s θ lam := by
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hx_zero; linarith
  refine ⟨x_s, ⟨hxs_eq, by rw [hxs_eq]; exact ⟨mul_pos hρ (logisticNeg_pos _ _ _),
    by nlinarith [logisticNeg_lt_one x_s θ lam]⟩⟩, fun y ⟨hy_eq, _⟩ ↦
    hφ_anti.injective (show φ y = φ x_s by dsimp only [φ]; linarith)⟩

/-- At the symmetric equilibrium `x_s`, the derivative of `toggleMap` is the square of the
single-gene slope: `T'(x_s) = (ρ λ f⁻(x_s)(1 - f⁻(x_s)))²`. -/
theorem deriv_toggleMap_symm_at_xs {κ γ lam θ x_s : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 0 < θ)
    (hxs : x_s = (κ / γ) * logisticNeg x_s θ lam) :
    deriv (toggleMap (ToggleParams.symm κ γ lam θ hκ hγ hlam hθ)) x_s =
      ((κ / γ) * lam * logisticNeg x_s θ lam * (1 - logisticNeg x_s θ lam)) ^ 2 := by
  rw [deriv_toggleMap]
  change (κ / γ) * (κ / γ) * logisticNegSlope x_s θ lam *
      logisticNegSlope ((κ / γ) * logisticNeg x_s θ lam) θ lam = _
  rw [← hxs, logisticNegSlope_def]; ring

/-- Sharp bistability criterion for the symmetric logistic toggle switch (Proposition 3.2(iv)):
* When `ρ λ f⁻(x_s)(1 - f⁻(x_s)) > 1`, there exist unique asymmetric fixed points
  `a < x_s < b` with `b = ρ f⁻(a)` such that `fixedPoints T = {a, x_s, b}`, with `a, b` strict
  stable nodes (`T' < 1`) and `x_s` a saddle (`1 < T'`).
* When `ρ λ f⁻(x_s)(1 - f⁻(x_s)) ≤ 1`, `x_s` is the unique fixed point (`fixedPoints T = {x_s}`),
  and `(x_s, x_s)` is globally asymptotically stable on `ℝ × ℝ` (and a strict stable node whenever
  `< 1`). -/
theorem symm_toggle_bistable_iff {κ γ lam θ x_s : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) (hθ : 0 < θ)
    (hxs : x_s = (κ / γ) * logisticNeg x_s θ lam) :
    let p := ToggleParams.symm κ γ lam θ hκ hγ hlam hθ
    let α := (κ / γ) * lam * logisticNeg x_s θ lam * (1 - logisticNeg x_s θ lam)
    (1 < α →
      ∃ a b : ℝ, 0 < a ∧ a < x_s ∧ x_s < b ∧ b < κ / γ ∧
        b = (κ / γ) * logisticNeg a θ lam ∧
        Function.fixedPoints (toggleMap p) = {a, x_s, b} ∧
        deriv (toggleMap p) a < 1 ∧ 1 < deriv (toggleMap p) x_s ∧ deriv (toggleMap p) b < 1) ∧
    (α ≤ 1 →
      Function.fixedPoints (toggleMap p) = {x_s} ∧
      (∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = (x_s, x_s)) ∧
      (∀ x₀ : ℝ × ℝ, ∀ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          Tendsto x atTop (𝓝 (x_s, x_s))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ × ℝ, dist x₀ (x_s, x_s) < δ →
        ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          ∀ t ≥ 0, dist (x t) (x_s, x_s) < ε) ∧
      (α < 1 → deriv (toggleMap p) x_s < 1)) := by
  intro p α
  set ρ : ℝ := κ / γ
  have hρ : 0 < ρ := div_pos hκ hγ
  let g : ℝ → ℝ := fun u ↦ ρ * logisticNeg u θ lam
  have hT_eq : ∀ u, toggleMap p u = g (g u) := fun _ ↦ rfl
  have hg_xs : g x_s = x_s := hxs.symm
  have hxs_fix : toggleMap p x_s = x_s := by rw [hT_eq, hg_xs, hg_xs]
  have hg_anti : StrictAnti g := fun _ _ hab ↦
    mul_lt_mul_of_pos_left (logisticNeg_strictAnti hlam hab) hρ
  have hg_fix : ∀ a, toggleMap p a = a → toggleMap p (g a) = g a := fun a ha ↦ by
    rw [hT_eq] at ha ⊢; rw [ha]
  have hderiv_symm : ∀ a, toggleMap p a = a →
      deriv (toggleMap p) (g a) = deriv (toggleMap p) a := fun a ha ↦ by
    rw [deriv_toggleMap, deriv_toggleMap]
    change ρ * ρ * logisticNegSlope (g a) θ lam * logisticNegSlope (g (g a)) θ lam =
      ρ * ρ * logisticNegSlope a θ lam * logisticNegSlope (g a) θ lam
    rw [show g (g a) = a from ha]; ring
  have hα_pos : 0 < α := by
    have h1 := logisticNegSlope_pos hlam (x := x_s) (θ := θ)
    rw [logisticNegSlope_def] at h1
    have hα_eq : α = ρ * (lam * logisticNeg x_s θ lam * (1 - logisticNeg x_s θ lam)) := by
      dsimp only [α]; ring
    rw [hα_eq]
    exact mul_pos hρ h1
  have hderiv_xs : deriv (toggleMap p) x_s = α ^ 2 :=
    deriv_toggleMap_symm_at_xs hκ hγ hlam hθ hxs
  have hcont : Continuous (fun u ↦ toggleMap p u - u) :=
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_toggleMap p u).continuousAt).sub
      continuous_id
  have hrolle : ∀ u v, u < v → toggleMap p u = u → toggleMap p v = v →
      ∃ c ∈ Ioo u v, deriv (toggleMap p) c = 1 := fun u v huv hu hv ↦ by
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_zero huv hcont.continuousOn
      (by rw [hu, hv, sub_self, sub_self])
    exact ⟨c, hc, by have := (hasDerivAt_toggleMap_sub_id p c).deriv; linarith⟩
  constructor
  · intro hα
    have hdxs : 1 < deriv (toggleMap p) x_s := by rw [hderiv_xs]; nlinarith
    obtain ⟨x₀, hx₀_Ioo, hx₀_neg⟩ := (exists_sign_near_zero_pos (hasDerivAt_toggleMap_sub_id p x_s)
      (sub_eq_zero.mpr hxs_fix) (sub_pos.mpr hdxs)).1 0 (fixedPoint_toggleMap_mem_Ioo hxs_fix).1
    obtain ⟨a, ha_Icc, ha_zero⟩ := intermediate_value_Icc' (le_of_lt hx₀_Ioo.1) hcont.continuousOn
      ⟨le_of_lt hx₀_neg, by linarith [toggleMap_zero_pos p]⟩
    have ha_fix : toggleMap p a = a := sub_eq_zero.mp ha_zero
    have ha_lt_xs : a < x_s := lt_of_le_of_lt ha_Icc.2 hx₀_Ioo.2
    set b : ℝ := g a
    have hb_fix : toggleMap p b = b := hg_fix a ha_fix
    have hxs_lt_b : x_s < b := by rw [← hg_xs]; exact hg_anti ha_lt_xs
    obtain ⟨hfin, _, hle3⟩ := toggleMap_fixedPoints_finite_and_card_le_three p
    have hsub : ({a, x_s, b} : Set ℝ) ⊆ Function.fixedPoints (toggleMap p) := fun u hu ↦ by
      rcases hu with rfl | rfl | rfl <;> assumption
    have hcard3 : Set.ncard ({a, x_s, b} : Set ℝ) = 3 := by
      rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_singleton]
      · simp [ne_of_lt hxs_lt_b]
      · simp [ne_of_lt ha_lt_xs, ne_of_lt (lt_trans ha_lt_xs hxs_lt_b)]
    have hset_eq : Function.fixedPoints (toggleMap p) = {a, x_s, b} :=
      (Set.eq_of_subset_of_ncard_le hsub (by omega) hfin).symm
    have hda_lt : deriv (toggleMap p) a < 1 := by
      by_contra hge; push Not at hge
      obtain ⟨ξ, hξ, hξ1⟩ := hrolle a x_s ha_lt_xs ha_fix hxs_fix
      have hlt := ((hasNegSchwarzianOn_toggleMap p).mono (subset_univ (Icc a b))).min_abs_deriv_lt
        (lt_trans ha_lt_xs hxs_lt_b) (fun u _ ↦ ne_of_gt (deriv_toggleMap_pos p u))
        ξ ⟨hξ.1, lt_trans hξ.2 hxs_lt_b⟩
      rw [abs_of_pos (deriv_toggleMap_pos p a), abs_of_pos (deriv_toggleMap_pos p b),
        abs_of_pos (deriv_toggleMap_pos p ξ), hderiv_symm a ha_fix, min_self, hξ1] at hlt
      linarith
    exact ⟨a, b, (fixedPoint_toggleMap_mem_Ioo ha_fix).1, ha_lt_xs, hxs_lt_b,
      (fixedPoint_toggleMap_mem_Ioo hb_fix).2, rfl, hset_eq, hda_lt, hdxs,
      by rw [hderiv_symm a ha_fix]; exact hda_lt⟩
  · intro hα
    have hdxs_le : deriv (toggleMap p) x_s ≤ 1 := by rw [hderiv_xs]; nlinarith
    have hset_eq : Function.fixedPoints (toggleMap p) = {x_s} := by
      ext u; simp only [Set.mem_singleton_iff]
      refine ⟨fun hu ↦ ?_, fun h ↦ h ▸ hxs_fix⟩
      by_contra hne
      have hpair : ∃ a b : ℝ, a < x_s ∧ x_s < b ∧ toggleMap p a = a ∧ toggleMap p b = b := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨u, g u, hlt, by rw [← hg_xs]; exact hg_anti hlt, hu, hg_fix u hu⟩
        · exact ⟨g u, u, by rw [← hg_xs]; exact hg_anti hgt, hgt, hg_fix u hu, hu⟩
      rcases hpair with ⟨a, b, hab, hbc, ha_fix, hb_fix⟩
      obtain ⟨c₁, hc₁, hTc₁⟩ := hrolle a x_s hab ha_fix hxs_fix
      obtain ⟨c₂, hc₂, hTc₂⟩ := hrolle x_s b hbc hxs_fix hb_fix
      have hmin := ((hasNegSchwarzianOn_toggleMap p).mono (subset_univ (Icc c₁ c₂))
        ).min_abs_deriv_lt (lt_trans hc₁.2 hc₂.1)
        (fun v _ ↦ ne_of_gt (deriv_toggleMap_pos p v)) x_s ⟨hc₁.2, hc₂.1⟩
      rw [hTc₁, hTc₂, abs_of_pos (deriv_toggleMap_pos p x_s)] at hmin
      simp only [abs_one, min_self] at hmin; linarith
    have huniq : ∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = (x_s, x_s) := fun ⟨y₁, y₂⟩ ↦ by
      rw [toggle_equilibrium_iff_fixedPoint]
      refine ⟨fun ⟨hy₁, hy₂⟩ ↦ ?_, fun h ↦ by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [h1, h2, ToggleParams.ρ₂_def]; exact ⟨hxs_fix, hxs⟩⟩
      have hy_eq : y₁ = x_s := by
        have : y₁ ∈ Function.fixedPoints (toggleMap p) := hy₁
        rwa [hset_eq, Set.mem_singleton_iff] at this
      exact Prod.ext hy_eq (by rw [hy_eq] at hy₂; exact hy₂.trans hxs.symm)
    obtain ⟨hattr, hstab⟩ := toggle_unique_equilibrium_global_asymptotic_stability huniq
    exact ⟨hset_eq, huniq, hattr, hstab, fun hlt ↦ by rw [hderiv_xs]; nlinarith⟩

/-- Supercritical pitchfork bifurcation at `ρ λ = 4` for the centered symmetric toggle switch
(`θ = ρ / 2`, where `ρ = κ / γ`) (Proposition 3.2(iv)). -/
theorem symm_toggle_pitchfork {κ γ lam : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hlam : 0 < lam) :
    let ρ := κ / γ
    let p := ToggleParams.symm κ γ lam (ρ / 2) hκ hγ hlam (half_pos (div_pos hκ hγ))
    (ρ * lam < 4 →
      (∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = (ρ / 2, ρ / 2)) ∧
      deriv (toggleMap p) (ρ / 2) < 1 ∧
      0 < Matrix.det (toggleJacobian p (ρ / 2, ρ / 2)) ∧
      (∀ x₀ : ℝ × ℝ, ∀ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          Tendsto x atTop (𝓝 (ρ / 2, ρ / 2))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ × ℝ, dist x₀ (ρ / 2, ρ / 2) < δ →
        ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          ∀ t ≥ 0, dist (x t) (ρ / 2, ρ / 2) < ε)) ∧
    (ρ * lam = 4 →
      (∀ y : ℝ × ℝ, toggleField p y = 0 ↔ y = (ρ / 2, ρ / 2)) ∧
      deriv (toggleMap p) (ρ / 2) = 1 ∧
      Matrix.det (toggleJacobian p (ρ / 2, ρ / 2)) = 0 ∧
      (∀ x₀ : ℝ × ℝ, ∀ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          Tendsto x atTop (𝓝 (ρ / 2, ρ / 2))) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x₀ : ℝ × ℝ, dist x₀ (ρ / 2, ρ / 2) < δ →
        ∀ x : ℝ → ℝ × ℝ, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          ∀ t ≥ 0, dist (x t) (ρ / 2, ρ / 2) < ε)) ∧
    (4 < ρ * lam →
      ∃ a : ℝ, 0 < a ∧ a < ρ / 2 ∧
        Function.fixedPoints (toggleMap p) = {a, ρ / 2, ρ - a} ∧
        {y : ℝ × ℝ | toggleField p y = 0} = {(a, ρ - a), (ρ / 2, ρ / 2), (ρ - a, a)} ∧
        deriv (toggleMap p) a < 1 ∧
        1 < deriv (toggleMap p) (ρ / 2) ∧
        deriv (toggleMap p) (ρ - a) < 1 ∧
        0 < Matrix.det (toggleJacobian p (a, ρ - a)) ∧
        Matrix.det (toggleJacobian p (ρ / 2, ρ / 2)) < 0 ∧
        0 < Matrix.det (toggleJacobian p (ρ - a, a))) := by
  intro ρ p
  have hθ : 0 < ρ / 2 := half_pos (div_pos hκ hγ)
  have hxs : ρ / 2 = ρ * logisticNeg (ρ / 2) (ρ / 2) lam := by rw [logisticNeg_self]; ring
  have hα_val : ρ * lam * logisticNeg (ρ / 2) (ρ / 2) lam *
      (1 - logisticNeg (ρ / 2) (ρ / 2) lam) = ρ * lam / 4 := by rw [logisticNeg_self]; ring
  have hmain := symm_toggle_bistable_iff hκ hγ hlam hθ hxs
  dsimp only at hmain; rw [hα_val] at hmain
  have hderiv_mid : deriv (toggleMap p) (ρ / 2) = (ρ * lam / 4) ^ 2 := by
    have := deriv_toggleMap_symm_at_xs hκ hγ hlam hθ hxs; rwa [hα_val] at this
  refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_, fun hgt ↦ ?_⟩
  · obtain ⟨_, huniq, hattr, hstab, hdlt⟩ := hmain.2 (by linarith)
    have hd := hdlt (by linarith)
    exact ⟨huniq, hd,
      by rw [det_toggleJacobian_eq_mul_one_sub_deriv ((huniq _).mpr rfl)]
         exact mul_pos (mul_pos p.hγ₁ p.hγ₂) (sub_pos.mpr hd), hattr, hstab⟩
  · obtain ⟨_, huniq, hattr, hstab, _⟩ := hmain.2 (by linarith)
    have hd : deriv (toggleMap p) (ρ / 2) = 1 := by rw [hderiv_mid, heq]; norm_num
    exact ⟨huniq, hd,
      by rw [det_toggleJacobian_eq_mul_one_sub_deriv ((huniq _).mpr rfl), hd]; ring, hattr, hstab⟩
  · obtain ⟨a, b, ha0, ha_lt, hmid_lt, _, hb_eq, hfix_eq, hda, hdmid, hdb⟩ := hmain.1 (by linarith)
    have hg_refl : ∀ u, ρ * logisticNeg (ρ - u) (ρ / 2) lam =
        ρ - ρ * logisticNeg u (ρ / 2) lam := fun u ↦ by
      rw [show ρ - u = 2 * (ρ / 2) - u by ring, logisticNeg_reflect]; ring
    have ha_fix : toggleMap p a = a := by
      have : a ∈ Function.fixedPoints (toggleMap p) := by rw [hfix_eq]; simp
      exact this
    have hmid_fix : toggleMap p (ρ / 2) = ρ / 2 := by
      change ρ * logisticNeg (ρ * logisticNeg (ρ / 2) (ρ / 2) lam) (ρ / 2) lam = ρ / 2
      rw [← hxs, ← hxs]
    have hρa_fix : toggleMap p (ρ - a) = ρ - a := by
      change ρ * logisticNeg (ρ * logisticNeg (ρ - a) (ρ / 2) lam) (ρ / 2) lam = ρ - a
      rw [hg_refl, hg_refl]; exact congrArg (ρ - ·) ha_fix
    have hb_eq_sub : b = ρ - a := by
      rcases (hfix_eq ▸ hρa_fix : ρ - a ∈ ({a, ρ / 2, b} : Set ℝ)) with h1 | h2 | h3
      · linarith
      · linarith
      · exact h3.symm
    rw [hb_eq_sub] at hfix_eq hdb hb_eq
    have hga : ρ * logisticNeg a (ρ / 2) lam = ρ - a := hb_eq.symm
    have hgρa : ρ * logisticNeg (ρ - a) (ρ / 2) lam = a := by rw [hg_refl, hga]; ring
    have heq_set : {y : ℝ × ℝ | toggleField p y = 0} =
        {(a, ρ - a), (ρ / 2, ρ / 2), (ρ - a, a)} := by
      ext ⟨y₁, y₂⟩
      simp only [Set.mem_ofPred_eq, toggle_equilibrium_iff_fixedPoint,
        Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
      change (toggleMap p y₁ = y₁ ∧ y₂ = ρ * logisticNeg y₁ (ρ / 2) lam) ↔ _
      constructor
      · rintro ⟨hy₁, hy₂⟩
        rcases (hfix_eq ▸ hy₁ : y₁ ∈ ({a, ρ / 2, ρ - a} : Set ℝ)) with rfl | rfl | rfl
        · left; exact ⟨rfl, hy₂.trans hga⟩
        · right; left; exact ⟨rfl, hy₂.trans hxs.symm⟩
        · right; right; exact ⟨rfl, hy₂.trans hgρa⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨ha_fix, hga.symm⟩
        · exact ⟨hmid_fix, hxs⟩
        · exact ⟨hρa_fix, hgρa.symm⟩
    have hsol : ∀ u v, (u, v) ∈ ({(a, ρ - a), (ρ / 2, ρ / 2), (ρ - a, a)} : Set (ℝ × ℝ)) →
        toggleField p (u, v) = 0 := fun u v h ↦ by rwa [← heq_set] at h
    exact ⟨a, ha0, ha_lt, hfix_eq, heq_set, hda, hdmid, hdb,
      by rw [det_toggleJacobian_eq_mul_one_sub_deriv (hsol _ _ (by simp))]
         exact mul_pos (mul_pos p.hγ₁ p.hγ₂) (sub_pos.mpr hda),
      by rw [det_toggleJacobian_eq_mul_one_sub_deriv (hsol _ _ (by simp))]
         exact mul_neg_of_pos_of_neg (mul_pos p.hγ₁ p.hγ₂) (sub_neg.mpr hdmid),
      by rw [det_toggleJacobian_eq_mul_one_sub_deriv (hsol _ _ (by simp))]
         exact mul_pos (mul_pos p.hγ₁ p.hγ₂) (sub_pos.mpr hdb)⟩

/-- **Proposition 3.2 (Dynamics of the logistic toggle switch)**: consolidated statement combining
parts (i)–(iii) for system (5) (paired with `toggle_hyperbolic_dichotomy`,
`symm_toggle_bistable_iff`, and `symm_toggle_pitchfork` for parts (iii)–(iv)). -/
theorem proposition_toggle (p : ToggleParams) :
    ((∀ x₀ : ℝ × ℝ, ∃ x : ℝ → ℝ × ℝ,
        ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x ∧
          ∀ y, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ y → EqOn y x (Ici 0)) ∧
      (∀ x₀ ∈ Icc 0 p.ρ₁ ×ˢ Icc 0 p.ρ₂, ∀ x,
        ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
          ∀ t ≥ 0, x t ∈ Icc 0 p.ρ₁ ×ˢ Icc 0 p.ρ₂) ∧
      (∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
        ∃ T ≥ 0, ∀ t ≥ T, x t ∈ Icc 0 p.ρ₁ ×ˢ Icc 0 p.ρ₂) ∧
      (∀ x₀ x, ODE.IsGlobalODESolutionIci (fun _ ↦ toggleField p) x₀ x →
        ∀ P > 0, (∀ t ≥ 0, x (t + P) = x t) →
          (∀ t ≥ 0, x t = x 0) ∧ toggleField p (x 0) = 0)) ∧
    (∀ x : ℝ × ℝ,
      Matrix.trace (toggleJacobian p x) = -(p.γ₁ + p.γ₂) ∧
      Matrix.trace (toggleJacobian p x) < 0 ∧
      (∀ μ : ℂ, Polynomial.aeval μ (toggleJacobian p x).charpoly = 0 → μ.im = 0) ∧
      ((∀ μ : ℝ, Polynomial.aeval μ (toggleJacobian p x).charpoly = 0 → μ < 0) ↔
        0 < Matrix.det (toggleJacobian p x)) ∧
      ((∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
        Polynomial.aeval μ₁ (toggleJacobian p x).charpoly = 0 ∧
        Polynomial.aeval μ₂ (toggleJacobian p x).charpoly = 0) ↔
        Matrix.det (toggleJacobian p x) < 0)) ∧
    (StrictMono (toggleMap p) ∧
      (∀ x₁ x₂, toggleField p (x₁, x₂) = 0 ↔
        toggleMap p x₁ = x₁ ∧ x₂ = p.ρ₂ * logisticNeg x₁ p.θ₁ p.lam) ∧
      (∀ x₁ x₂, toggleField p (x₁, x₂) = 0 →
        Matrix.det (toggleJacobian p (x₁, x₂)) =
          p.γ₁ * p.γ₂ * (1 - deriv (toggleMap p) x₁)) ∧
      (Function.fixedPoints (toggleMap p)).Finite ∧
      1 ≤ Set.ncard (Function.fixedPoints (toggleMap p)) ∧
      Set.ncard (Function.fixedPoints (toggleMap p)) ≤ 3) :=
  ⟨⟨toggle_existsUnique_global_solution p,
      fun _ hx₀ _ hx _ ht ↦ toggle_box_forward_invariant hx hx₀ ht,
      fun _ _ hx ↦ toggle_finite_time_entry hx,
      fun _ _ hx _ hP hper ↦ toggle_no_nonconstant_periodic_orbit hx hP hper⟩,
    fun x ↦ ⟨trace_toggleJacobian p x, trace_toggleJacobian_neg p x,
      toggleJacobian_eigenvalues_real p x, toggleJacobian_stable_node_iff p x,
      toggleJacobian_saddle_iff p x⟩,
    ⟨toggleMap_strictMono p, toggle_equilibrium_iff_fixedPoint p,
      fun _ _ h ↦ det_toggleJacobian_eq_mul_one_sub_deriv h,
      toggleMap_fixedPoints_finite_and_card_le_three p⟩⟩

end Papers.arxiv_2606_11028
