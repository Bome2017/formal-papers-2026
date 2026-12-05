module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henk Mulder, "Analytic patch trees: branch
   interface inheritance and fractal dimension fields", arXiv:2606.06400 (v1),
   https://arxiv.org/abs/2606.06400v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06400.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.PDE.FrobeniusSystem.ParametricODE
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Interface-Preserving Patch Tree Evolution

Formalization of Section 4.1 (`\label{sec:uniform}`, interface-preserving evolution) of Henk
Mulder, *Analytic patch trees: branch interface inheritance and fractal dimension fields*
(`arXiv:2606.06400v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `straightBaseInterface`, `hasDerivAt_straightBaseInterface`,
  `analyticOnNhd_straightBaseInterface`, `straightBaseInterface_midpoint`: straight base interface
  segment $\Gamma_0(s_1) = p_0 + s_1 u$ in $\mathbb{R}^2$, its transverse derivative, global
  real-analyticity, and midpoint identity.
- `uniformDirectionVec`, `analyticOnNhd_uniformDirectionVec`, `uniformTranslationVec`:
  $s_1$-independent progression velocity $\rho(t)(\cos \theta(t), \sin \theta(t))^T$ and net
  translation vector $\int_0^L \rho(t)(\cos \theta(t), \sin \theta(t))^T\,dt$.
- `uniformRealisation`, `baseInterface_uniformRealisation`, `uniformTipInterface`,
  `uniformGeneratorSystem`, `isPatchGeneratorSolOn_uniformRealisation`,
  `compatible_uniformGeneratorSystem`: realised uniform patch map, inherited tip interface, and
  Frobenius-compatible generator system.
- `uniformPatchState`, `uniformAnalyticPatchTree`, `uniformAnalyticPatchTree_transparent`:
  recursive $N$-branching `AnalyticPatchTree N 2 2` instance for $s_1$-independent real-analytic
  generator fields $(\rho, \theta)$.
- `uniformRealisation_const`, `uniformTipInterface_const`,
  `uniformAnalyticPatchTree_interfaceEvolution_const`: constant-field specialization giving
  $E(\Gamma_0) = \Gamma_0 + L\rho_0(\cos \theta_0, \sin \theta_0)^T$.
- `counterexample_uniform_nonconstant_translation`: sharp counterexample showing that non-constant
  $s_2$-dependent fields do not satisfy the constant-field translation formula without specializing
  $(\rho, \theta)$ to constants.

## Source correspondence

- `AG2_final.tex` (`arXiv:2606.06400v1`):
  - Section 4.1 and Figure 1:
    `straightBaseInterface`, `uniformDirectionVec`, `uniformTranslationVec`, `uniformRealisation`,
    `uniformTipInterface`, `uniformGeneratorSystem`, `uniformPatchState`,
    `uniformAnalyticPatchTree`, `uniformAnalyticPatchTree_transparent`,
    `uniformRealisation_const`, `uniformTipInterface_const`,
    `uniformAnalyticPatchTree_interfaceEvolution_const`.

## Formalization Notes

- Section 4.1 (`\label{sec:uniform}`, line 446) assumes general $s_1$-independent fields
  $\rho(s_2), \theta(s_2)$, evaluates $\Gamma_1(s_1) = \Gamma_0(s_1) + \int_0^L
  \rho(t)(\cos\theta(t), \sin\theta(t))^T\,dt$, and writes
  $E(\Gamma_0) = \Gamma_0 + L\rho_0(\cos\theta_0, \sin\theta_0)^T$ without specializing to constant
  fields. For $\rho(t) = 1$, $\theta(t) = 2\pi t$, $L = 1$, $\Gamma_0(s_1) = (s_1, 0)^T$, the
  integral vanishes while $L\rho(0)(\cos\theta(0), \sin\theta(0))^T = (1, 0)^T \neq 0$ (and no
  nonzero constant $(\rho_0, \theta_0)$ matches). See
  `counterexample_uniform_nonconstant_translation`.
-/

namespace Papers.arxiv_2606_06400

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Section 1: Analyticity and Coordinate Helpers -/

section Helpers

private lemma vec2_eq_smul_add_smul (a b : ℝ) :
    !₂[a, b] = a • EuclideanSpace.single 0 (1 : ℝ) + b • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

private lemma analyticAt_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {x : E} (h₀ : AnalyticAt ℝ f₀ x) (h₁ : AnalyticAt ℝ f₁ x) :
    AnalyticAt ℝ (fun y ↦ !₂[f₀ y, f₁ y]) x := by
  have hEq : (fun y ↦ !₂[f₀ y, f₁ y]) = fun y ↦
      f₀ y • EuclideanSpace.single 0 (1 : ℝ) + f₁ y • EuclideanSpace.single 1 (1 : ℝ) :=
    funext fun y ↦ vec2_eq_smul_add_smul _ _
  rw [hEq]; exact (h₀.smul analyticAt_const).add (h₁.smul analyticAt_const)

private lemma analyticOnNhd_vec2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₀ f₁ : E → ℝ} {s : Set E} (h₀ : AnalyticOnNhd ℝ f₀ s) (h₁ : AnalyticOnNhd ℝ f₁ s) :
    AnalyticOnNhd ℝ (fun y ↦ !₂[f₀ y, f₁ y]) s := fun x hx ↦ analyticAt_vec2 (h₀ x hx) (h₁ x hx)

private lemma continuous_vec2_cos_sin {f : ℝ → ℝ} {U : Set ℝ} (hf : ContinuousOn f U) :
    ContinuousOn (fun t ↦ !₂[Real.cos (f t), Real.sin (f t)]) U := by
  have hEq : (fun t ↦ !₂[Real.cos (f t), Real.sin (f t)]) = fun t ↦
      Real.cos (f t) • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin (f t) • EuclideanSpace.single 1 (1 : ℝ) :=
    funext fun t ↦ vec2_eq_smul_add_smul _ _
  rw [hEq]
  exact ((Real.continuous_cos.comp_continuousOn hf).smul continuousOn_const).add
    ((Real.continuous_sin.comp_continuousOn hf).smul continuousOn_const)

private lemma norm_cos_sin_vec2 (α : ℝ) : ‖!₂[Real.cos α, Real.sin α]‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp [Real.cos_sq_add_sin_sq]

private lemma analyticOnNhd_intervalIntegral_zero {φ : ℝ → EuclideanSpace ℝ (Fin 2)} {U : Set ℝ}
    (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : ℝ) ∈ U) (hφ : AnalyticOnNhd ℝ φ U) :
    AnalyticOnNhd ℝ (fun t ↦ ∫ u in (0 : ℝ)..t, φ u) U := fun t₀ ht₀ ↦ by
  let toFin := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  let ofFin := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap
  have hf : AnalyticAt ℝ (fun q : (Fin 0 → ℝ) × ℝ × (Fin 2 → ℝ) ↦ toFin (φ q.2.1))
      ((0 : Fin 0 → ℝ), t₀, (0 : Fin 2 → ℝ)) := (toFin.analyticAt _).comp_of_eq
    ((hφ t₀ ht₀).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl) rfl
  obtain ⟨δ, hδ_pos, r, hr_pos, Y, hY_an, hY_init, hY_ode⟩ :=
    PDE.exists_analyticAt_parametric_ode hf analyticAt_const
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  let G : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ofFin (Y (t, 0))
  have hG_an : AnalyticAt ℝ G t₀ := (ofFin.analyticAt _).comp_of_eq
    ((hY_an (t₀, 0) ⟨Metric.mem_ball_self hδ_pos, Metric.mem_ball_self hr_pos⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl) rfl
  have hG_init : G t₀ = 0 := by
    rw [show G t₀ = ofFin (Y (t₀, 0)) from rfl, hY_init 0 (Metric.mem_ball_self hr_pos), map_zero]
  have hEq : (fun t ↦ ∫ u in (0 : ℝ)..t, φ u) =ᶠ[𝓝 t₀]
      fun t ↦ (∫ u in (0 : ℝ)..t₀, φ u) + G t := by
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds t₀ (lt_min hδ_pos hε_pos)) fun t ht ↦ ?_
    have h0t₀ : IntervalIntegrable φ volume 0 t₀ :=
      (hφ.continuousOn.mono (hconv.ordConnected.uIcc_subset h0 ht₀)).intervalIntegrable
    have ht₀t : IntervalIntegrable φ volume t₀ t :=
      (hφ.continuousOn.mono (hconv.ordConnected.uIcc_subset ht₀
        (hε_sub (ht.trans_le (min_le_right δ ε))))).intervalIntegrable
    have huIcc : Set.uIcc t₀ t ⊆ Metric.ball t₀ (min δ ε) :=
      (convex_ball t₀ (min δ ε)).ordConnected.uIcc_subset
        (Metric.mem_ball_self (lt_min hδ_pos hε_pos)) ht
    have hG_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt G (φ τ) τ := fun τ hτ ↦ by
      have hd := ofFin.hasFDerivAt.comp_hasDerivAt τ
        (hY_ode τ ((huIcc hτ).trans_le (min_le_left δ ε)) 0 (Metric.mem_ball_self hr_pos))
      have hval : ofFin (toFin (φ τ)) = φ τ :=
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm_apply_apply (φ τ)
      simpa [G, Function.comp_def, hval] using hd
    have hftc : ∫ u in t₀..t, φ u = G t - G t₀ :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv ht₀t
    dsimp only; rw [← intervalIntegral.integral_add_adjacent_intervals h0t₀ ht₀t,
      hftc, hG_init, sub_zero]
  exact (analyticAt_const.add hG_an).congr hEq.symm

end Helpers

/-! ### Section 2: Interface-Preserving Evolution -/

section UniformEvolution

/-- Straight base interface segment $\Gamma_0(s_1) = p_0 + s_1 u$ in $\mathbb{R}^2$. -/
def straightBaseInterface (p₀ u : EuclideanSpace ℝ (Fin 2)) (s₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) := p₀ + s₁ • u

/-- Definitional unfolding of `straightBaseInterface`. -/
lemma straightBaseInterface_def (p₀ u : EuclideanSpace ℝ (Fin 2)) (s₁ : ℝ) :
    straightBaseInterface p₀ u s₁ = p₀ + s₁ • u := by rfl

/-- Pointwise evaluation of `straightBaseInterface`. -/
@[simp, grind =] lemma straightBaseInterface_apply (p₀ u : EuclideanSpace ℝ (Fin 2)) (s₁ : ℝ) :
    straightBaseInterface p₀ u s₁ = p₀ + s₁ • u := by rfl

/-- Derivative of `straightBaseInterface p₀ u` along $s_1$ equals `u`. -/
theorem hasDerivAt_straightBaseInterface (p₀ u : EuclideanSpace ℝ (Fin 2)) (s₁ : ℝ) :
    HasDerivAt (straightBaseInterface p₀ u) u s₁ :=
  ((((hasDerivAt_id s₁).smul_const u).const_add p₀).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℝ u)

/-- Global real-analyticity of `straightBaseInterface p₀ u`. -/
theorem analyticOnNhd_straightBaseInterface (p₀ u : EuclideanSpace ℝ (Fin 2)) :
    AnalyticOnNhd ℝ (straightBaseInterface p₀ u) Set.univ :=
  analyticOnNhd_const.add (analyticOnNhd_id.smul analyticOnNhd_const)

/-- Midpoint identity for `straightBaseInterface p₀ u` across `[0, W]`. -/
theorem straightBaseInterface_midpoint (p₀ u : EuclideanSpace ℝ (Fin 2)) (W : ℝ) :
    straightBaseInterface p₀ u (W / 2) =
      (1 / 2 : ℝ) • (straightBaseInterface p₀ u 0 + straightBaseInterface p₀ u W) := by
  simp only [straightBaseInterface_apply]; module

/-- Progression velocity vector $\rho(t)(\cos \theta(t), \sin \theta(t))^T$. -/
def uniformDirectionVec (ρ θ : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ρ t • !₂[Real.cos (θ t), Real.sin (θ t)]

/-- Definitional unfolding of `uniformDirectionVec`. -/
lemma uniformDirectionVec_def (ρ θ : ℝ → ℝ) (t : ℝ) :
    uniformDirectionVec ρ θ t = ρ t • !₂[Real.cos (θ t), Real.sin (θ t)] := by rfl

/-- Pointwise evaluation of `uniformDirectionVec`. -/
@[simp, grind =] lemma uniformDirectionVec_apply (ρ θ : ℝ → ℝ) (t : ℝ) :
    uniformDirectionVec ρ θ t = ρ t • !₂[Real.cos (θ t), Real.sin (θ t)] := by rfl

/-- Real-analyticity of `uniformDirectionVec ρ θ` on `U`. -/
theorem analyticOnNhd_uniformDirectionVec {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hρ : AnalyticOnNhd ℝ ρ U) (hθ : AnalyticOnNhd ℝ θ U) :
    AnalyticOnNhd ℝ (uniformDirectionVec ρ θ) U :=
  hρ.smul (analyticOnNhd_vec2 (Real.analyticOnNhd_cos.comp hθ (Set.mapsTo_univ _ _))
    (Real.analyticOnNhd_sin.comp hθ (Set.mapsTo_univ _ _)))

/-- Net translation vector $\int_0^L \rho(t)(\cos\theta(t), \sin\theta(t))^T\,dt$. -/
def uniformTranslationVec (ρ θ : ℝ → ℝ) (L : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ t in (0 : ℝ)..L, uniformDirectionVec ρ θ t

/-- Definitional unfolding of `uniformTranslationVec`. -/
lemma uniformTranslationVec_def (ρ θ : ℝ → ℝ) (L : ℝ) :
    uniformTranslationVec ρ θ L = ∫ t in (0 : ℝ)..L, uniformDirectionVec ρ θ t := by rfl

/-- Pointwise evaluation of `uniformTranslationVec`. -/
@[simp, grind =] lemma uniformTranslationVec_apply (ρ θ : ℝ → ℝ) (L : ℝ) :
    uniformTranslationVec ρ θ L = ∫ t in (0 : ℝ)..L, uniformDirectionVec ρ θ t := by rfl

/-- Uniform patch realisation
$\gamma(s_1, s_2) = \Gamma_0(s_1) + \int_0^{s_2} \rho(t)(\cos\theta(t), \sin\theta(t))^T\,dt$. -/
def uniformRealisation (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (s : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) := Γ₀ s.1 + ∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t

/-- Definitional unfolding of `uniformRealisation`. -/
lemma uniformRealisation_def (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (s : ℝ × ℝ) :
    uniformRealisation Γ₀ ρ θ s =
      Γ₀ s.1 + ∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t := by rfl

/-- Pointwise evaluation of `uniformRealisation`. -/
@[simp, grind =] lemma uniformRealisation_apply (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ρ θ : ℝ → ℝ) (s : ℝ × ℝ) : uniformRealisation Γ₀ ρ θ s =
      Γ₀ s.1 + ∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t := by rfl

/-- Base interface recovery for `uniformRealisation`. -/
theorem baseInterface_uniformRealisation (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ)
    (s₁ : ℝ) : baseInterface (uniformRealisation Γ₀ ρ θ) s₁ = Γ₀ s₁ := by
  simp [baseInterface_apply, uniformRealisation_apply]

/-- Tip interface $\Gamma_1(s_1) = \gamma(s_1, L)$ of a uniform patch realisation. -/
def uniformTipInterface (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (L s₁ : ℝ) :
    EuclideanSpace ℝ (Fin 2) := uniformRealisation Γ₀ ρ θ (s₁, L)

/-- Definitional unfolding of `uniformTipInterface`. -/
lemma uniformTipInterface_def (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (L s₁ : ℝ) :
    uniformTipInterface Γ₀ ρ θ L s₁ = uniformRealisation Γ₀ ρ θ (s₁, L) := by rfl

/-- Pointwise evaluation of `uniformTipInterface`. -/
@[simp, grind =] lemma uniformTipInterface_apply (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ρ θ : ℝ → ℝ) (L s₁ : ℝ) :
    uniformTipInterface Γ₀ ρ θ L s₁ = uniformRealisation Γ₀ ρ θ (s₁, L) := by rfl

/-- Identification of `uniformTipInterface` with `branchInterface` at depth `L`. -/
theorem uniformTipInterface_eq_branchInterface (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ρ θ : ℝ → ℝ) (L : ℝ) :
    uniformTipInterface Γ₀ ρ θ L = branchInterface (uniformRealisation Γ₀ ρ θ) L := by rfl

/-- Integral representation of `uniformTipInterface`. -/
theorem uniformTipInterface_eq_add_integral (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ρ θ : ℝ → ℝ) (L s₁ : ℝ) : uniformTipInterface Γ₀ ρ θ L s₁ =
      Γ₀ s₁ + ∫ t in (0 : ℝ)..L, ρ t • !₂[Real.cos (θ t), Real.sin (θ t)] := by rfl

/-- Translation-vector representation of `uniformTipInterface`. -/
theorem uniformTipInterface_eq_add_translationVec (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    (ρ θ : ℝ → ℝ) (L s₁ : ℝ) :
    uniformTipInterface Γ₀ ρ θ L s₁ = Γ₀ s₁ + uniformTranslationVec ρ θ L := by rfl

/-- Uniform generator system with straight base direction `u` and $s_1$-independent fields. -/
def uniformGeneratorSystem (u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) :
    PatchGeneratorSystem 2 where
  V₁ := fun _ _ ↦ u
  V₂ := fun s _ ↦ uniformDirectionVec ρ θ s.2

/-- Transverse generator field of `uniformGeneratorSystem`. -/
@[simp, grind =] lemma uniformGeneratorSystem_V₁ (u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ)
    (s : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (uniformGeneratorSystem u ρ θ).V₁ s x = u := by rfl

/-- Longitudinal generator field of `uniformGeneratorSystem`. -/
@[simp, grind =] lemma uniformGeneratorSystem_V₂ (u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ)
    (s : ℝ × ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (uniformGeneratorSystem u ρ θ).V₂ s x = uniformDirectionVec ρ θ s.2 := by rfl

/-- Transverse partial derivative $\partial_{s_1} \gamma = u$ of `uniformRealisation`. -/
theorem hasDerivAt_uniformRealisation_fst (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ)
    (s : ℝ × ℝ) :
    HasDerivAt (fun t ↦ uniformRealisation (straightBaseInterface p₀ u) ρ θ (t, s.2)) u s.1 := by
  simpa [uniformRealisation_apply] using
    (hasDerivAt_straightBaseInterface p₀ u s.1).add_const
      (∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t)

/-- Longitudinal partial derivative $\partial_{s_2} \gamma$ of `uniformRealisation`. -/
theorem hasDerivAt_uniformRealisation_snd (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2))
    {ρ θ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : ℝ) ∈ U)
    (hρ : ContinuousOn ρ U) (hθ : ContinuousOn θ U) {s : ℝ × ℝ} (hs : s.2 ∈ U) :
    HasDerivAt (fun t ↦ uniformRealisation Γ₀ ρ θ (s.1, t))
      (ρ s.2 • !₂[Real.cos (θ s.2), Real.sin (θ s.2)]) s.2 := by
  have hcont : ContinuousOn (uniformDirectionVec ρ θ) U := hρ.smul (continuous_vec2_cos_sin hθ)
  have hint : IntervalIntegrable (uniformDirectionVec ρ θ) volume 0 s.2 :=
    (hcont.mono (hconv.ordConnected.uIcc_subset h0 hs)).intervalIntegrable
  simpa [uniformRealisation_apply, uniformDirectionVec_apply] using
    (intervalIntegral.integral_hasDerivAt_right hint (hcont.stronglyMeasurableAtFilter hU s.2 hs)
      (hcont.continuousAt (hU.mem_nhds hs))).const_add (Γ₀ s.1)

/-- Solution property `IsPatchGeneratorSolOn` for `uniformRealisation` on `Set.univ ×ˢ U`. -/
theorem isPatchGeneratorSolOn_uniformRealisation (p₀ u : EuclideanSpace ℝ (Fin 2))
    {ρ θ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hconv : Convex ℝ U) (h0 : (0 : ℝ) ∈ U)
    (hρ : ContinuousOn ρ U) (hθ : ContinuousOn θ U) :
    IsPatchGeneratorSolOn (uniformGeneratorSystem u ρ θ)
      (uniformRealisation (straightBaseInterface p₀ u) ρ θ) (Set.univ ×ˢ U) :=
  fun s hs ↦ ⟨hasDerivAt_uniformRealisation_fst p₀ u ρ θ s,
    hasDerivAt_uniformRealisation_snd (straightBaseInterface p₀ u) hU hconv h0 hρ hθ hs.2⟩

/-- Frobenius commutator compatibility of `uniformGeneratorSystem u ρ θ` on `Ω`. -/
theorem compatible_uniformGeneratorSystem (u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ)
    (Ω : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))) :
    IsFrobeniusCompatible2DOn (uniformGeneratorSystem u ρ θ) Ω := fun p _ ↦ by
  dsimp only [uniformGeneratorSystem]; simp

/-- Patch state across recursive words `w` for a uniform patch tree. -/
def uniformPatchState {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (L : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  straightBaseInterface p₀ u s.1 + (w.length : ℝ) • uniformTranslationVec ρ θ L +
    (w.map b).sum + ∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t

/-- Definitional unfolding of `uniformPatchState`. -/
lemma uniformPatchState_def {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (L : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) (s : ℝ × ℝ) :
    uniformPatchState p₀ u ρ θ L b w s = straightBaseInterface p₀ u s.1 +
      (w.length : ℝ) • uniformTranslationVec ρ θ L + (w.map b).sum +
      ∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t := by rfl

/-- Pointwise evaluation of `uniformPatchState`. -/
@[simp, grind =] lemma uniformPatchState_apply {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2))
    (ρ θ : ℝ → ℝ) (L : ℝ) (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N))
    (s : ℝ × ℝ) : uniformPatchState p₀ u ρ θ L b w s = straightBaseInterface p₀ u s.1 +
      (w.length : ℝ) • uniformTranslationVec ρ θ L + (w.map b).sum +
      ∫ t in (0 : ℝ)..s.2, uniformDirectionVec ρ θ t := by rfl

/-- Root patch of `uniformPatchState` agrees with `uniformRealisation`. -/
theorem uniformPatchState_nil {N : ℕ} (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ θ : ℝ → ℝ) (L : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (s : ℝ × ℝ) :
    uniformPatchState p₀ u ρ θ L b [] s =
      uniformRealisation (straightBaseInterface p₀ u) ρ θ s := by
  simp [uniformPatchState_apply, uniformRealisation_apply]

private lemma sol_uniformPatchState {N : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    IsPatchGeneratorSolOn (uniformGeneratorSystem u ρ θ)
      (uniformPatchState p₀ u ρ θ L b w) (Set.univ ×ˢ U) := fun s hs ↦ by
  refine ⟨((hasDerivAt_uniformRealisation_fst p₀ u ρ θ s).add_const
    ((w.length : ℝ) • uniformTranslationVec ρ θ L + (w.map b).sum)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ by
      simp only [uniformPatchState_apply, uniformRealisation_apply]; abel), ?_⟩
  have h2 := (hasDerivAt_uniformRealisation_snd (straightBaseInterface p₀ u) hU_open hU_conv
    (hU_sub (Set.left_mem_Icc.mpr hL)) hρ_an.continuousOn hθ_an.continuousOn hs.2).add_const
    ((w.length : ℝ) • uniformTranslationVec ρ θ L + (w.map b).sum)
  exact (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    simp only [uniformPatchState_apply, uniformRealisation_apply]; abel)).congr_deriv rfl

/-- Genuine `AnalyticPatchTree N 2 2` instance for $s_1$-independent real-analytic fields
`ρ, θ` on an open convex interval `U` containing `[0, L]`. -/
def uniformAnalyticPatchTree {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) : AnalyticPatchTree N 2 2 where
  W := W; L := L; hW := hW; hL := hL
  sys := fun _ ↦ uniformGeneratorSystem u ρ θ; transport := fun _ k x ↦ x + b k; proj := id
  state := uniformPatchState p₀ u ρ θ L b
  sol_state := fun w ↦
    (sol_uniformPatchState hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b w).mono
      fun _ hs ↦ ⟨Set.mem_univ _, hU_sub (mem_patchDomain_iff.mp hs).2⟩
  inherited_state := fun w k s₁ _ ↦ by
    simp only [uniformPatchState_apply, List.length_append, List.length_singleton, Nat.cast_add,
      Nat.cast_one, add_smul, one_smul, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, intervalIntegral.integral_same, add_zero, uniformTranslationVec_apply]
    abel
  domNbhd := fun _ ↦ Set.univ ×ˢ U; stateNbhd := fun _ ↦ Set.univ
  isOpen_domNbhd := fun _ ↦ isOpen_univ.prod hU_open
  patchDomain_subset := fun _ _ hs ↦ ⟨Set.mem_univ _, hU_sub (mem_patchDomain_iff.mp hs).2⟩
  isOpen_stateNbhd := fun _ ↦ isOpen_univ
  analytic_V₁ := fun _ _ _ ↦ analyticAt_const
  analytic_V₂ := fun _ p hp ↦ ((analyticOnNhd_uniformDirectionVec hρ_an hθ_an p.1.2
    hp.1.2).comp_of_eq (analyticAt_snd.comp analyticAt_fst) rfl)
  compatible := fun _ ↦ compatible_uniformGeneratorSystem u ρ θ _
  analytic_transport := fun _ _ ↦ analyticOnNhd_id.add analyticOnNhd_const
  analytic_state := fun _ s hs ↦ by
    have hint := analyticOnNhd_intervalIntegral_zero hU_open hU_conv
      (hU_sub (Set.left_mem_Icc.mpr hL)) (analyticOnNhd_uniformDirectionVec hρ_an hθ_an)
    have h1 := ((analyticOnNhd_straightBaseInterface p₀ u) s.1
      (Set.mem_univ _)).comp_of_eq analyticAt_fst rfl
    exact ((h1.add analyticAt_const).add analyticAt_const).add
      ((hint s.2 hs.2).comp_of_eq analyticAt_snd rfl)
  sol_state_nbhd := sol_uniformPatchState hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b
  analytic_proj := analyticOnNhd_id

/-- Transverse width field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_W {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).W = W := by
  rfl

/-- Longitudinal depth field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_L {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).L = L := by
  rfl

/-- Generator system field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_sys {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).sys w =
      uniformGeneratorSystem u ρ θ := by rfl

/-- Branch transport field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_transport {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).transport
      w k x = x + b k := by rfl

/-- Realisation projection field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_proj {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).proj = id := by
  rfl

/-- Patch state field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_state {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).state w =
      uniformPatchState p₀ u ρ θ L b w := by rfl

/-- Domain neighborhood field of `uniformAnalyticPatchTree`. -/
@[simp, grind =] lemma uniformAnalyticPatchTree_domNbhd {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) :
    (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an b).domNbhd w =
      Set.univ ×ˢ U := by rfl

/-- Under `b = 0`, every branch of `uniformAnalyticPatchTree` uses `transparentTransport 2`. -/
theorem uniformAnalyticPatchTree_transparent {N : ℕ} (W L : ℝ) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (p₀ u : EuclideanSpace ℝ (Fin 2)) {ρ θ : ℝ → ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hU_sub : Set.Icc 0 L ⊆ U)
    (hρ_an : AnalyticOnNhd ℝ ρ U) (hθ_an : AnalyticOnNhd ℝ θ U) :
    ∀ w k, (uniformAnalyticPatchTree W L hW hL p₀ u hU_open hU_conv hU_sub hρ_an hθ_an
      (fun _ : Fin N ↦ 0)).transport w k = transparentTransport 2 := by
  intro _ _; funext x; simp [transparentTransport_apply]

/-- Constant specialization of `uniformRealisation`. -/
theorem uniformRealisation_const (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ₀ θ₀ : ℝ) (s : ℝ × ℝ) :
    uniformRealisation Γ₀ (fun _ ↦ ρ₀) (fun _ ↦ θ₀) s =
      Γ₀ s.1 + (s.2 * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀] := by
  simp only [uniformRealisation_apply, uniformDirectionVec_apply, intervalIntegral.integral_const,
    sub_zero, smul_smul]

/-- Constant specialization of `uniformTipInterface`. -/
theorem uniformTipInterface_const (Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ₀ θ₀ L s₁ : ℝ) :
    uniformTipInterface Γ₀ (fun _ ↦ ρ₀) (fun _ ↦ θ₀) L s₁ =
      Γ₀ s₁ + (L * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀] :=
  uniformRealisation_const Γ₀ ρ₀ θ₀ (s₁, L)

/-- Interface evolution on `uniformAnalyticPatchTree` for constant fields `(ρ₀, θ₀)`. -/
theorem uniformAnalyticPatchTree_interfaceEvolution_const {N : ℕ} (W L : ℝ) (hW : 0 ≤ W)
    (hL : 0 ≤ L) (p₀ u : EuclideanSpace ℝ (Fin 2)) (ρ₀ θ₀ : ℝ)
    (b : Fin N → EuclideanSpace ℝ (Fin 2)) (w : Dynamics.Word (Fin N)) (s₁ : ℝ) :
    let T := uniformAnalyticPatchTree W L hW hL p₀ u isOpen_univ convex_univ
      (Set.subset_univ _) (analyticOnNhd_const (v := ρ₀)) (analyticOnNhd_const (v := θ₀)) b
    interfaceEvolutionOp T.proj T.L (T.state w) s₁ =
      baseInterface (T.realised w) s₁ + (L * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀] := by
  intro T
  have htr : uniformTranslationVec (fun _ ↦ ρ₀) (fun _ ↦ θ₀) L =
      (L * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀] := by
    simp only [uniformTranslationVec_apply, uniformDirectionVec_apply,
      intervalIntegral.integral_const, sub_zero, smul_smul]
  simp only [T, uniformAnalyticPatchTree_proj, uniformAnalyticPatchTree_L,
    uniformAnalyticPatchTree_state, interfaceEvolutionOp_apply, baseInterface_apply,
    SurfacePatchTree.realised_apply, id_eq, uniformPatchState_apply,
    intervalIntegral.integral_same, add_zero]
  rw [← uniformTranslationVec_apply, htr]

/-- Counterexample for non-constant $s_2$-dependent uniform fields: $\rho(t) = 1$,
$\theta(t) = 2\pi t$, $L = 1$, $\Gamma_0(s_1) = (s_1, 0)^T$ gives zero net translation whereas
$L\rho(0)(\cos\theta(0), \sin\theta(0))^T = (1, 0)^T \neq 0$, and no nonzero constant
$(\rho_0, \theta_0)$ matches `uniformTipInterface`. -/
theorem counterexample_uniform_nonconstant_translation :
    let ρ : ℝ → ℝ := fun _ ↦ 1
    let θ : ℝ → ℝ := fun t ↦ 2 * Real.pi * t
    let Γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := straightBaseInterface 0 !₂[1, 0]
    AnalyticOnNhd ℝ ρ Set.univ ∧ AnalyticOnNhd ℝ θ Set.univ ∧
      uniformTranslationVec ρ θ 1 = 0 ∧
      (∀ s₁ : ℝ, uniformTipInterface Γ₀ ρ θ 1 s₁ = Γ₀ s₁) ∧
      ((1 : ℝ) * ρ 0) • !₂[Real.cos (θ 0), Real.sin (θ 0)] = !₂[1, 0] ∧
      uniformTranslationVec ρ θ 1 ≠ ((1 : ℝ) * ρ 0) • !₂[Real.cos (θ 0), Real.sin (θ 0)] ∧
      (∀ ρ₀ θ₀ : ℝ, ρ₀ ≠ 0 → ∀ s₁ : ℝ, uniformTipInterface Γ₀ ρ θ 1 s₁ ≠
        Γ₀ s₁ + ((1 : ℝ) * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀]) := by
  intro ρ θ Γ₀
  have htwopi : 2 * Real.pi ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have htr : uniformTranslationVec ρ θ 1 = 0 := by
    rw [uniformTranslationVec_apply]
    have hlin : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) t := fun t ↦ by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
    have hcoord0 : ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * t) = 0 := by
      have hp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ Real.sin (2 * Real.pi * x) / (2 * Real.pi))
            (Real.cos (2 * Real.pi * t)) t := fun t _ ↦
        ((hlin t).sin.div_const (2 * Real.pi)).congr_deriv (by field_simp [htwopi])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      simp [Real.sin_two_pi]
    have hcoord1 : ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * t) = 0 := by
      have hp : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ ↦ -Real.cos (2 * Real.pi * x) / (2 * Real.pi))
            (Real.sin (2 * Real.pi * t)) t := fun t _ ↦
        ((hlin t).cos.neg.div_const (2 * Real.pi)).congr_deriv (by field_simp [htwopi])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
      simp [Real.cos_two_pi]
    have hcont : Continuous (uniformDirectionVec ρ θ) := by
      have hEq : uniformDirectionVec ρ θ = fun t ↦ Real.cos (2 * Real.pi * t) •
          EuclideanSpace.single 0 (1 : ℝ) +
          Real.sin (2 * Real.pi * t) • EuclideanSpace.single 1 (1 : ℝ) := by
        ext t i; fin_cases i <;> simp [uniformDirectionVec_apply, ρ, θ]
      rw [hEq]; fun_prop
    ext i
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).intervalIntegral_comp_comm
      (hcont.intervalIntegrable (μ := volume) 0 1)
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ t in (0 : ℝ)..1, uniformDirectionVec ρ θ t) = 0
    rw [← hproj]; fin_cases i
    · simpa [uniformDirectionVec_apply, ρ, θ] using hcoord0
    · simpa [uniformDirectionVec_apply, ρ, θ] using hcoord1
  have htip : ∀ s₁ : ℝ, uniformTipInterface Γ₀ ρ θ 1 s₁ = Γ₀ s₁ := fun s₁ ↦ by
    rw [uniformTipInterface_eq_add_translationVec, htr, add_zero]
  have hval : ((1 : ℝ) * ρ 0) • !₂[Real.cos (θ 0), Real.sin (θ 0)] = !₂[1, 0] := by simp [ρ, θ]
  refine ⟨analyticOnNhd_const, analyticOnNhd_const.mul analyticOnNhd_id, htr, htip, hval, ?_, ?_⟩
  · rw [htr, hval]; intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  · intro ρ₀ θ₀ hρ₀ s₁ heq; rw [htip s₁] at heq
    have hzero : ((1 : ℝ) * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀] = 0 :=
      (add_left_cancel (a := Γ₀ s₁) (by simpa using heq)).symm
    have hnorm : ‖((1 : ℝ) * ρ₀) • !₂[Real.cos θ₀, Real.sin θ₀]‖ = |ρ₀| := by
      rw [norm_smul, one_mul, Real.norm_eq_abs, norm_cos_sin_vec2, mul_one]
    rw [hzero, norm_zero] at hnorm; exact hρ₀ (abs_eq_zero.mp hnorm.symm)

end UniformEvolution

end

end

end Papers.arxiv_2606_06400
