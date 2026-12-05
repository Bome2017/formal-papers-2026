/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Van Phu Cuong Le, Riccardo
   Molinarolo, "On fractional semilinear wave equations in non-cylindrical domains",
   arXiv:2601.18355, https://arxiv.org/abs/2601.18355, DOI:
   https://doi.org/10.1016/j.jmaa.2026.130729. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18355.BochnerCompactness
public import Papers.arxiv_2601_18355.EnergySemicontinuity
public import Papers.arxiv_2601_18355.GalerkinODE
public import Papers.arxiv_2601_18355.WaveEstimates

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Penalized and Cylindrical Fractional Wave Solutions

Existence, uniform sub-domain dual Lipschitz regularity, distributional acceleration, and energy
inequalities for penalized fractional semilinear wave problems on `(a, b) × Ω` (Section 5,
Steps 1, 5, and 6) and undamped cylindrical wave problems (Appendix A, Theorem 9) of
`arXiv:2601.18355v3`, proved under standard Lean axioms.

## Main declarations

* `IsPenalizedWeakSolutionOn`, `IsPenalizedWeakSolution`: weak solution predicates on `[a, b] × Ω`
  and `[0, T] × Ω` with space-time penalty operator `γ * slicePenaltyCLM`.
* `penalizedDualLipschitzBound`, `penalizedWeakSolutionOn_sub_dual_lipschitz`: `γ`- and
  `S_pen`-independent Lipschitz regularity in `H^{-s}(Ω₀)` on any subcylinder `(α, β) × Ω₀`
  disjoint from `S_pen`.
* `exists_penalizedWeakSolutionOn`, `exists_penalizedWeakSolution`: existence of penalized weak
  solutions with wave Grönwall estimates and pointwise energy-damping inequality.
* `cylSecondDeriv`, `memLp_cylSecondDeriv_top`, `hasWeakLineDerivOn_l2ToDual_cylSecondDeriv`,
  `exists_cylWeakSolutionOn`, `exists_cylWeakSolution`: Appendix A Theorem 9 existence of
  cylindrical weak solutions with distributional `L^∞(a, b; H^{-s}(Ω))` second derivative.

## Source correspondence

`Revision_BoLeMo.tex` (`arXiv:2601.18355v3`):

* `\label{eq:peneq}`, `\label{eq: weak u eps penalized}`, `\label{energy epsilon level}`:
  `IsPenalizedWeakSolutionOn`, `IsPenalizedWeakSolution`, `exists_penalizedWeakSolutionOn`,
  `exists_penalizedWeakSolution`.
* `\label{eq: ddot u penalty}`, `\label{ineq estimate for ddot u M eps D1D2D3}`,
  `\label{ineq estimate for ddot u M eps D4}`, `\label{eq: convergence u^n to u in C0 penalty}`:
  `penalizedDualLipschitzBound`, `penalizedWeakSolutionOn_sub_dual_lipschitz`,
  `exists_penalizedWeakSolutionOn`.
* `\label{def:weak}`, `\label{app:thmexistence}`: `cylSecondDeriv`, `memLp_cylSecondDeriv_top`,
  `hasWeakLineDerivOn_l2ToDual_cylSecondDeriv`, `exists_cylWeakSolutionOn`,
  `exists_cylWeakSolution`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_18355

open Bornology Filter FractionalSobolev Function MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Penalized Weak Solution Predicate and Sub-Domain Dual Lipschitz Estimate -/

section PenalizedDefs
variable {d m : ℕ}

section PenOnExplicit
variable (a b s γ : ℝ) (S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
  (hS_pen : MeasurableSet S_pen) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (W : EuclideanSpace ℝ (Fin m) → ℝ)
  (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))

/-- Penalized weak solution `(u, u')` to `ü + (-Δ)^s u + ∇W(u) + γ 𝒫(t) u̇ = f` on `[a, b] × Ω`
with homogeneous exterior condition and initial data `(u₀, v₀)` at `t = a`. -/
def IsPenalizedWeakSolutionOn : Prop :=
  MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ MemLp u' ⊤ (volume.restrict (Ioo a b)) ∧
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) u' 1 ∧
    IsScalarlyContinuousOn u (Icc a b) ∧ IsScalarlyContinuousOn u' (Icc a b) ∧
    ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b) ∧
    ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) (Icc a b) ∧
    u a = u₀ ∧ u' a = v₀ ∧
    ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
      (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
      Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 →
      ContinuousOn φ_cont (Icc a b) →
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) =ᵐ[volume.restrict (Ioo a b)] φ_cont →
      -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) + (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
        γ * (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t),
          VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) =
      ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
        ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ

theorem isPenalizedWeakSolutionOn_def :
    IsPenalizedWeakSolutionOn a b s γ S_pen hS_pen Ω W f u₀ v₀ u u' =
      (MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ MemLp u' ⊤ (volume.restrict (Ioo a b)) ∧
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) u' 1 ∧
        IsScalarlyContinuousOn u (Icc a b) ∧ IsScalarlyContinuousOn u' (Icc a b) ∧
        ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b) ∧
        ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) (Icc a b) ∧
        u a = u₀ ∧ u' a = v₀ ∧
        ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
          (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
          Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
          HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
            (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 →
          ContinuousOn φ_cont (Icc a b) → (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
            =ᵐ[volume.restrict (Ioo a b)] φ_cont →
          -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) +
            (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
            (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
            γ * (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t),
              VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) =
          ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
            ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) := by rfl
end PenOnExplicit

section PenZeroExplicit
variable (T s γ : ℝ) (S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
  (hS_pen : MeasurableSet S_pen) (Ω : Set (EuclideanSpace ℝ (Fin d)))
  (W : EuclideanSpace ℝ (Fin m) → ℝ)
  (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
  (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
  (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))

/-- Penalized weak solution `(u, u')` on `[0, T] × Ω` (`IsPenalizedWeakSolutionOn 0 T ...`). -/
def IsPenalizedWeakSolution : Prop :=
  IsPenalizedWeakSolutionOn 0 T s γ S_pen hS_pen Ω W f u₀ v₀ u u'

theorem isPenalizedWeakSolution_def :
    IsPenalizedWeakSolution T s γ S_pen hS_pen Ω W f u₀ v₀ u u' =
      IsPenalizedWeakSolutionOn 0 T s γ S_pen hS_pen Ω W f u₀ v₀ u u' := by rfl
end PenZeroExplicit

section PenAPI
variable {a b T s γ : ℝ} {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
  {hS_pen : MeasurableSet S_pen} {Ω : Set (EuclideanSpace ℝ (Fin d))}
  {W : EuclideanSpace ℝ (Fin m) → ℝ}
  {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
  {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
  {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
  {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
  {u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}

@[simp, grind =] theorem isPenalizedWeakSolutionOn_iff :
    IsPenalizedWeakSolutionOn a b s γ S_pen hS_pen Ω W f u₀ v₀ u u' ↔
      MemLp u ⊤ (volume.restrict (Ioo a b)) ∧ MemLp u' ⊤ (volume.restrict (Ioo a b)) ∧
        HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
          (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) u' 1 ∧
        IsScalarlyContinuousOn u (Icc a b) ∧ IsScalarlyContinuousOn u' (Icc a b) ∧
        ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b) ∧
        ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) (Icc a b) ∧
        u a = u₀ ∧ u' a = v₀ ∧
        ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
          (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
          Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
          HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
            (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 →
          ContinuousOn φ_cont (Icc a b) → (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
            =ᵐ[volume.restrict (Ioo a b)] φ_cont →
          -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) +
            (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
            (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
            γ * (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t),
              VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) =
          ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
            ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ := by rfl

@[simp, grind =] theorem isPenalizedWeakSolution_iff :
    IsPenalizedWeakSolution T s γ S_pen hS_pen Ω W f u₀ v₀ u u' ↔
      IsPenalizedWeakSolutionOn 0 T s γ S_pen hS_pen Ω W f u₀ v₀ u u' := by rfl
end PenAPI

/-- Explicit `γ`- and `S_pen`-independent dual Lipschitz constant on subcylinders disjoint from
`S_pen`. -/
def penalizedDualLipschitzBound (a b : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ) (K C_u : ℝ)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) : ℝ :=
  max C_u 0 + (max K 0 * max C_u 0 + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal) +
    (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal

theorem penalizedDualLipschitzBound_def (a b : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ) (K C_u : ℝ)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    penalizedDualLipschitzBound a b Ω W K C_u f = max C_u 0 +
      (max K 0 * max C_u 0 + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal) +
      (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal := by rfl

/-- Nonnegativity of `penalizedDualLipschitzBound`. -/
theorem penalizedDualLipschitzBound_nonneg (a b : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (W : EuclideanSpace ℝ (Fin m) → ℝ) (K C_u : ℝ)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    0 ≤ penalizedDualLipschitzBound a b Ω W K C_u f := by
  rw [penalizedDualLipschitzBound_def]; positivity

end PenalizedDefs

section PrivateHelpers

private lemma lp_norm_sq_eq_integral_local {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (g : Lp F 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun x ↦ real_inner_self_eq_norm_sq (g x))

private lemma ae_norm_le_toReal_eLpNorm_top_local {F : Type*} [NormedAddCommGroup F]
    {μ : Measure ℝ} {g : ℝ → F} (hg : MemLp g ⊤ μ) :
    ∀ᵐ t ∂μ, ‖g t‖ ≤ (eLpNorm g ⊤ μ).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with t ht
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (ht.trans eLpNormEssSup_le_eLpNorm_top)

private lemma continuous_nemytskiiGradLp {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) :
    Continuous (nemytskiiGradLp W hK hLip_W hΩ_bdd) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal K) fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal K hK]
    exact norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd x y).continuous

private lemma norm_nemytskiiGradLp_zero_le {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω) :
    ‖nemytskiiGradLp W hK hLip_W hΩ_bdd 0‖ ≤ ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [lp_norm_sq_eq_integral_local, mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
  have hae : (fun x ↦ ‖(nemytskiiGradLp W hK hLip_W hΩ_bdd 0 : _ → _) x‖ ^ 2)
      =ᵐ[volume.restrict Ω] fun _ ↦ ‖gradient W 0‖ ^ 2 := by
    filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd 0,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)] with x hx h0
    rw [hx, h0, Pi.zero_apply]
  rw [integral_congr_ae hae, setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]

private lemma norm_nemytskiiGradLp_toL2Domain_le {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
    (w : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    ‖nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω w)‖ ≤
      K * ‖w‖ + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal := by
  set y := nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω w)
  set z := nemytskiiGradLp W hK hLip_W hΩ_bdd 0
  have h1 : ‖y - z‖ ≤ K * ‖w‖ := by
    refine (norm_nemytskiiGradLp_sub_le W hK hLip_W hΩ_bdd _ 0).trans ?_
    rw [sub_zero]; exact mul_le_mul_of_nonneg_left
      ((VecFracSobolev.norm_toL2DomainCLM_le w).trans (VecFracSobolev.norm_toLp_le w.1)) hK
  calc ‖y‖ = ‖(y - z) + z‖ := by rw [sub_add_cancel]
    _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ K * ‖w‖ + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal :=
        add_le_add h1 (norm_nemytskiiGradLp_zero_le W hK hLip_W hΩ_bdd)

private lemma integral_inner_gradient_eq_nemytskii {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖) (hΩ_bdd : IsBounded Ω)
    (u ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    (∫ x in Ω, ⟪gradient W (u.1.toLp x), ψ.1.toLp x⟫_ℝ) =
      ⟪nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
        VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [nemytskiiGradLp_ae W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω u),
    VecFracSobolev.toL2DomainCLM_ae u, VecFracSobolev.toL2DomainCLM_ae ψ] with x hnem hu hψ
  rw [hnem, hu, hψ]

private lemma integrable_smul_const_Ioo {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a b : ℝ) {c : ℝ → ℝ} (hc : Continuous c) (w : Y) :
    Integrable (fun t ↦ c t • w) (volume.restrict (Ioo a b)) :=
  ((hc.smul (continuous_const (y := w))).integrableOn_Icc (a := a) (b := b)
    (μ := volume)).mono_set Ioo_subset_Icc_self

private lemma hasWeakLineDerivOn_smul_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {a b : ℝ} {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (w : Y) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ η t • w) (fun t ↦ deriv η t • w) 1 := by
  have hc1 : Continuous (fun t ↦ η t • w) := hη.continuous.smul continuous_const
  have hc2 : Continuous (fun t ↦ deriv η t • w) :=
    (hη.continuous_deriv (by simp)).smul continuous_const
  refine hasWeakLineDerivOn_of_hasLineDerivAt (hc1.locallyIntegrable.locallyIntegrableOn _)
    (hc2.locallyIntegrable.locallyIntegrableOn _) fun t _ ↦ ?_
  have hd := (hη.differentiable (by simp) t).hasDerivAt.smul_const w
  simpa using hd.hasFDerivAt.hasLineDerivAt 1

private lemma hasWeakLineDerivOn_toL2Domain_smul {d m : ℕ} {a b s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (η t • ψ))
      (fun t ↦ deriv η t • VecFracSobolev.toL2DomainCLM _ m s Ω ψ) 1 := by
  simpa only [map_smul] using
    hasWeakLineDerivOn_smul_const hη (VecFracSobolev.toL2DomainCLM _ m s Ω ψ)

private lemma integrable_inner_of_bdd_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure ℝ} {w g : ℝ → H} {C : ℝ}
    (hw_meas : AEStronglyMeasurable w μ) (hw_bdd : ∀ᵐ t ∂μ, ‖w t‖ ≤ C) (hg : Integrable g μ) :
    Integrable (fun t ↦ ⟪w t, g t⟫_ℝ) μ := by
  refine (hg.norm.const_mul C).mono' (hw_meas.inner hg.aestronglyMeasurable) ?_
  filter_upwards [hw_bdd] with t ht; rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private lemma abs_integral_inner_le_of_bdd_ae {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b C c : ℝ} (hC : 0 ≤ C) {η : ℝ → ℝ} {w g : ℝ → H}
    (hw_meas : AEStronglyMeasurable w (volume.restrict (Ioo a b)))
    (hw_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖w t‖ ≤ C)
    (hg_int : Integrable g (volume.restrict (Ioo a b)))
    (hg_bdd : ∀ t ∈ Ioo a b, ‖g t‖ ≤ |η t| * c)
    (hη_int : IntegrableOn (fun t ↦ |η t|) (Ioo a b)) :
    |∫ t in Ioo a b, ⟪w t, g t⟫_ℝ| ≤ C * c * ∫ t in Ioo a b, |η t| := by
  have hint := integrable_inner_of_bdd_ae hw_meas hw_bdd hg_int
  refine abs_integral_le_integral_abs.trans <|
    (integral_mono_ae hint.abs (hη_int.const_mul (C * c)) ?_).trans_eq (integral_const_mul _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hw_bdd] with t ht hwt
  calc |⟪w t, g t⟫_ℝ| ≤ ‖w t‖ * ‖g t‖ := abs_real_inner_le_norm _ _
    _ ≤ C * (|η t| * c) := mul_le_mul hwt (hg_bdd t ht) (norm_nonneg _) hC
    _ = C * c * |η t| := by ring

private lemma integrable_dirichlet_of_bdd_ae {d m : ℕ} {a b s C : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C)
    {ψ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hψ_int : Integrable ψ (volume.restrict (Ioo a b))) :
    Integrable (fun t ↦ (u t).1.fracDirichletForm (ψ t).1) (volume.restrict (Ioo a b)) := by
  have hD := (VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω
    ).continuous.comp_aestronglyMeasurable hu_meas
  refine (hψ_int.norm.const_mul C).mono'
    (((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hD.prodMk hψ_int.aestronglyMeasurable)).congr (.of_forall fun _ ↦
        VecFracSobolev.zeroOutsideDirichletFormCLM_apply _ _)) ?_
  filter_upwards [hu_bdd] with t ht
  rw [Real.norm_eq_abs, ← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
  exact (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

private lemma abs_integral_common_terms_le {d m : ℕ} {a b s K C_u : ℝ} (hK : 0 ≤ K)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Ioo a b)))
    (hu_bdd : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ C_u)
    {η : ℝ → ℝ} (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {cψ : ℝ} (hcψ : 0 ≤ cψ) (hφ_bound : ∀ t ∈ Ioo a b, ‖φ t‖ ≤ |η t| * cψ)
    (hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo a b))) :
    |-(∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) -
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
        ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ| ≤
      penalizedDualLipschitzBound a b Ω W K C_u f * cψ * ∫ t in Ioo a b, |η t| := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  have hη_abs_int : IntegrableOn (fun t ↦ |η t|) (Ioo a b) :=
    (hη.continuous.abs.integrableOn_Icc (a := a) (b := b) (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hφ_int : Integrable φ (volume.restrict (Ioo a b)) := by
    obtain ⟨Bη, hBη⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hη.continuous.continuousOn (s := Icc a b))
    exact (memLp_top_of_bound hφ_meas (max Bη 0 * cψ) <| by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (hφ_bound t ht).trans (mul_le_mul_of_nonneg_right
        ((hBη t (Ioo_subset_Icc_self ht)).trans (le_max_left Bη 0)) hcψ)).integrable le_top
  have hJφ_int := (VecFracSobolev.toL2DomainCLM _ m s Ω).integrable_comp hφ_int
  have hJφ_bdd : ∀ t ∈ Ioo a b,
      ‖VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)‖ ≤ |η t| * cψ := fun t ht ↦
    ((VecFracSobolev.norm_toL2DomainCLM_le _).trans (VecFracSobolev.norm_toLp_le _)).trans
      (hφ_bound t ht)
  have hu_bdd' : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u t‖ ≤ max C_u 0 :=
    hu_bdd.mono fun _ ht ↦ ht.trans (le_max_left C_u 0)
  have h_dir : |∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1| ≤
      max C_u 0 * cψ * ∫ t in Ioo a b, |η t| := by
    have hint_dir := integrable_dirichlet_of_bdd_ae hu_meas hu_bdd' hφ_int
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono_ae hint_dir.abs (hη_abs_int.const_mul (max C_u 0 * cψ)) ?_).trans_eq
        (integral_const_mul _ _)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hu_bdd'] with t ht hut
    rw [← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
    refine (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans ?_
    calc ‖u t‖ * ‖φ t‖ ≤ max C_u 0 * (|η t| * cψ) :=
          mul_le_mul hut (hφ_bound t ht) (norm_nonneg _) (le_max_right C_u 0)
      _ = max C_u 0 * cψ * |η t| := by ring
  have h_nem : |∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ| ≤
      (max K 0 * max C_u 0 + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal) * cψ *
        ∫ t in Ioo a b, |η t| := by
    simp_rw [integral_inner_gradient_eq_nemytskii hK hLip_W hΩ_bdd]
    have hnem_meas := ((continuous_nemytskiiGradLp W hK hLip_W hΩ_bdd).comp
      (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous).comp_aestronglyMeasurable hu_meas
    refine abs_integral_inner_le_of_bdd_ae (by positivity) hnem_meas ?_ hJφ_int hJφ_bdd hη_abs_int
    filter_upwards [hu_bdd'] with t hut
    refine (norm_nemytskiiGradLp_toL2Domain_le W hK hLip_W hΩ_bdd _).trans ?_
    exact add_le_add (mul_le_mul (le_max_left K 0) hut (norm_nonneg _) (le_max_right K 0)) le_rfl
  have h_f : |∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ| ≤
      (eLpNorm f ⊤ (volume.restrict (Ioo a b))).toReal * cψ * ∫ t in Ioo a b, |η t| :=
    abs_integral_inner_le_of_bdd_ae ENNReal.toReal_nonneg hf.aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top_local hf) hJφ_int hJφ_bdd hη_abs_int
  set I₁ := ∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1
  set I₂ := ∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ
  set I₃ := ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ
  have htri : |-I₁ - I₂ + I₃| ≤ |I₁| + |I₂| + |I₃| :=
    (abs_add_le _ _).trans (by gcongr; exact (abs_sub _ _).trans_eq (by rw [abs_neg]))
  rw [penalizedDualLipschitzBound_def]; linarith [htri, h_dir, h_nem, h_f]

private lemma inner_restrictL2CLM_toL2DomainCLM_eq {d m : ℕ} {s : ℝ}
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hsub : Ω₀ ⊆ Ω)
    (v : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω₀) :
    ⟪FractionalSobolev.restrictL2CLM _ m hsub v, VecFracSobolev.toL2DomainCLM _ m s Ω₀ ψ⟫_ℝ =
      ⟪v, VecFracSobolev.toL2DomainCLM _ m s Ω
        (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ)⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]
  have h1 : (fun x ↦ ⟪FractionalSobolev.restrictL2CLM _ m hsub v x,
        VecFracSobolev.toL2DomainCLM _ m s Ω₀ ψ x⟫_ℝ) =ᵐ[volume.restrict Ω₀]
      fun x ↦ ⟪v x, ψ.1.toLp x⟫_ℝ := by
    filter_upwards [FractionalSobolev.restrictL2CLM_ae hsub v, VecFracSobolev.toL2DomainCLM_ae ψ]
      with x hv hψ; rw [hv, hψ]
  have h2 : (fun x ↦ ⟪v x, VecFracSobolev.toL2DomainCLM _ m s Ω
        (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ) x⟫_ℝ) =ᵐ[volume.restrict Ω]
      fun x ↦ ⟪v x, ψ.1.toLp x⟫_ℝ := by
    filter_upwards [VecFracSobolev.toL2DomainCLM_ae
      (VecFracSobolev.zeroOutsideInclusionCLM hsub ψ)] with x hψ
    rw [hψ, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]
  rw [integral_congr_ae h1, integral_congr_ae h2, ← Measure.restrict_restrict_of_subset hsub]
  refine setIntegral_eq_integral_of_ae_compl_eq_zero ?_
  filter_upwards [ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp ψ.2)]
    with x hx hnot; rw [hx hnot, inner_zero_right]

end PrivateHelpers

section SubDualLipschitz

/-- **Uniform `H^{-s}(Ω₀)` dual Lipschitz estimate on subcylinders disjoint from `S_pen`**,
with explicit Lipschitz constant `penalizedDualLipschitzBound a b Ω W K C_u f` independent of
`γ`, `S_pen`, and `Ω₀`. -/
theorem penalizedWeakSolutionOn_sub_dual_lipschitz {d m : ℕ} {a b α β s γ : ℝ} (hαβ : α < β)
    (hsub_Ioo : Ioo α β ⊆ Ioo a b)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {Ω Ω₀ : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω) (hsub : Ω₀ ⊆ Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hsol : IsPenalizedWeakSolutionOn a b s γ S_pen hS_pen Ω W f u₀ v₀ u u')
    {C_u : ℝ} (hu_bdd : ∀ t ∈ Icc a b, ‖u t‖ ≤ C_u)
    (hdisj : ∀ᵐ t ∂volume.restrict (Ioo α β), Disjoint Ω₀ (penaltySlice S_pen t)) :
    LipschitzOnWith (Real.toNNReal (penalizedDualLipschitzBound a b Ω W K C_u f))
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω₀
        (FractionalSobolev.restrictL2CLM _ m hsub (u' t))) (Icc α β) := by
  obtain ⟨haα, hβb⟩ := (Ioo_subset_Ioo_iff hαβ).mp hsub_Ioo
  rcases hsol with ⟨hu_top, -, -, -, -, -, hu'_cont, -, -, hweak⟩
  let W_dual : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule
      (EuclideanSpace ℝ (Fin d)) m s Ω₀) :=
    fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω₀ (FractionalSobolev.restrictL2CLM _ m hsub (u' t))
  have hW_eq : W_dual =
      (ContinuousLinearMap.precomp ℝ (VecFracSobolev.zeroOutsideInclusionCLM hsub)) ∘
        fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t) := by
    funext t; ext ψ
    dsimp only [W_dual]; simp only [Function.comp_apply, ContinuousLinearMap.precomp_apply,
      ContinuousLinearMap.comp_apply, VecFracSobolev.l2ToDualCLM_apply]
    exact inner_restrictL2CLM_toL2DomainCLM_eq hsub (u' t) ψ
  have hW_cont : ContinuousOn W_dual (Icc α β) := by
    rw [hW_eq]
    exact (ContinuousLinearMap.precomp ℝ (VecFracSobolev.zeroOutsideInclusionCLM hsub)
      ).continuous.comp_continuousOn (hu'_cont.mono (Icc_subset_Icc haα hβb))
  refine lipschitzOnWith_of_continuousOn_of_deriv_test_bound hαβ
    (penalizedDualLipschitzBound_nonneg a b Ω W K C_u f) hW_cont
    ((hW_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) ?_
  intro η hη _ hη_sub ψ
  let ψ_ext := VecFracSobolev.zeroOutsideInclusionCLM hsub ψ
  let w₀ := VecFracSobolev.toL2DomainCLM _ m s Ω ψ_ext
  let φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
    fun t ↦ η t • ψ_ext
  let φ_cont : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) := fun t ↦ η t • w₀
  let φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) := fun t ↦ deriv η t • w₀
  have hη_zero : ∀ t, t ∉ Ioo α β → η t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_sub hm)
  have hdη_zero : ∀ t, t ∉ Ioo α β → deriv η t = 0 := fun t ht ↦
    notMem_support.mp fun hm ↦ ht (hη_sub (support_deriv_subset hm))
  have hφ_int := integrable_smul_const_Ioo a b hη.continuous ψ_ext
  have heq_w : ∀ t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t) = φ_cont t := fun t ↦ by
    dsimp only [φ, φ_cont, w₀]; rw [map_smul]
  have hid := hweak φ φ_cont φ' hφ_int
    (integrable_smul_const_Ioo a b (hη.continuous_deriv (by simp)) w₀)
    (hasWeakLineDerivOn_toL2Domain_smul hη ψ_ext)
    (show ContinuousOn φ_cont (Icc a b) from
      (hη.continuous.smul (continuous_const (y := w₀))).continuousOn)
    (Eventually.of_forall heq_w)
  have ha_zero : φ_cont a = 0 := by
    dsimp only [φ_cont]; rw [hη_zero a fun h ↦ (hsub_Ioo h).1.ne rfl, zero_smul]
  have hb_zero : φ_cont b = 0 := by
    dsimp only [φ_cont]; rw [hη_zero b fun h ↦ (hsub_Ioo h).2.ne rfl, zero_smul]
  have hpen_zero : ∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t),
      VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ = 0 := by
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hdisj] with t ht _
    by_cases ht_sub : t ∈ Ioo α β
    · have hw₀_zero : ∀ᵐ x ∂volume.restrict Ω, x ∉ Ω₀ → w₀ x = 0 := by
        filter_upwards [VecFracSobolev.toL2DomainCLM_ae ψ_ext,
          ae_restrict_of_ae (VecFracSobolev.mem_zeroOutsideSubmodule_iff.mp ψ.2)]
          with x hx1 hx2 hnot
        rw [hx1, VecFracSobolev.zeroOutsideInclusionCLM_apply_coe]; exact hx2 hnot
      rw [heq_w t]; dsimp only [φ_cont]
      rw [inner_smul_right, inner_slicePenaltyCLM_symm, slicePenaltyCLM_eq_zero_of_disjoint
          hS_pen (ht ht_sub) hw₀_zero, inner_zero_right, mul_zero]
    · dsimp only [φ]; rw [hη_zero t ht_sub, zero_smul, map_zero, inner_zero_right]
  rw [ha_zero, hb_zero, inner_zero_right, inner_zero_right, sub_zero, zero_add, hpen_zero,
    mul_zero, add_zero] at hid
  have hlhs_eq : ∫ t in Ioo α β, deriv η t * (W_dual t ψ) =
      ∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ := by
    have hfn : (fun t ↦ deriv η t * (W_dual t ψ)) = fun t ↦ ⟪u' t, φ' t⟫_ℝ := funext fun t ↦ by
      dsimp only [W_dual, φ', w₀]
      rw [VecFracSobolev.l2ToDualCLM_apply, inner_restrictL2CLM_toL2DomainCLM_eq,
        inner_smul_right, mul_comm]
    rw [hfn]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_Ioo
      fun t ht ↦ ?_).symm
    dsimp only [φ']; rw [hdη_zero t ht.2, zero_smul, inner_zero_right]
  have hneg : -(∫ t in Ioo α β, deriv η t * (W_dual t ψ)) =
      -(∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) -
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
        ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ := by
    rw [hlhs_eq]; linarith
  have hη_int_eq : ∫ t in Ioo a b, |η t| = ∫ t in Ioo α β, |η t| :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo hsub_Ioo fun t ht ↦ by
      rw [hη_zero t ht.2, abs_zero]
  rw [← abs_neg (∫ t in Ioo α β, deriv η t * (W_dual t ψ)), hneg, ← hη_int_eq]
  exact abs_integral_common_terms_le hK hΩ_bdd hLip_W hf hu_top.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦
      hu_bdd t (Ioo_subset_Icc_self ht)))
    hη (norm_nonneg ψ) (fun t _ ↦ by
      dsimp only [φ]
      rw [norm_smul, Real.norm_eq_abs, VecFracSobolev.norm_zeroOutsideInclusionCLM_apply])
    hφ_int.aestronglyMeasurable

end SubDualLipschitz

/-! ### Section 2: Existence of Penalized Weak Solutions (Section 5, Steps 1--6) -/

section ExistenceHelpers

private lemma nontrivial_euclideanSpace {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h.symm⟩

private lemma restrictL2CLM_rfl {d m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    FractionalSobolev.restrictL2CLM (EuclideanSpace ℝ (Fin d)) m Subset.rfl g = g :=
  Lp.ext (FractionalSobolev.restrictL2CLM_ae Subset.rfl g)

section PenaltyBochner

private lemma memLp_bochnerPointwise {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (P : ℝ → H →L[ℝ] H) (hP_norm : ∀ t (x : H), ‖P t x‖ ≤ ‖x‖)
    (hP_meas : ∀ w : ℝ → H, Integrable w (volume.restrict (Ioo a b)) →
      AEStronglyMeasurable (fun t ↦ P t (w t)) (volume.restrict (Ioo a b)))
    (w : Lp H 2 (volume.restrict (Ioo a b))) :
    MemLp (fun t ↦ P t (w t)) 2 (volume.restrict (Ioo a b)) :=
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  (Lp.memLp w).norm.mono' (hP_meas w ((Lp.memLp w).integrable one_le_two))
    (.of_forall fun t ↦ hP_norm t (w t))

private def bochnerPointwiseCLM {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (P : ℝ → H →L[ℝ] H) (hP_norm : ∀ t (x : H), ‖P t x‖ ≤ ‖x‖)
    (hP_meas : ∀ w : ℝ → H, Integrable w (volume.restrict (Ioo a b)) →
      AEStronglyMeasurable (fun t ↦ P t (w t)) (volume.restrict (Ioo a b))) :
    Lp H 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp H 2 (volume.restrict (Ioo a b)) :=
  let F (w : Lp H 2 (volume.restrict (Ioo a b))) : Lp H 2 (volume.restrict (Ioo a b)) :=
    (memLp_bochnerPointwise P hP_norm hP_meas w).toLp (fun t ↦ P t (w t))
  LinearMap.mkContinuous
    ({ toFun := F
       map_add' := fun w₁ w₂ ↦ by
         have hm₁ := memLp_bochnerPointwise P hP_norm hP_meas w₁
         have hm₂ := memLp_bochnerPointwise P hP_norm hP_meas w₂
         refine (MemLp.toLp_congr (memLp_bochnerPointwise P hP_norm hP_meas (w₁ + w₂))
           (hm₁.add hm₂) ?_).trans (MemLp.toLp_add hm₁ hm₂)
         filter_upwards [Lp.coeFn_add w₁ w₂] with t ht
         dsimp only [Pi.add_apply]; rw [ht, Pi.add_apply, map_add]
       map_smul' := fun c w ↦ by
         have hm := memLp_bochnerPointwise P hP_norm hP_meas w
         refine (MemLp.toLp_congr (memLp_bochnerPointwise P hP_norm hP_meas (c • w))
           (hm.const_smul c) ?_).trans (MemLp.toLp_const_smul c hm)
         filter_upwards [Lp.coeFn_smul c w] with t ht
         dsimp only [Pi.smul_apply]; rw [ht, Pi.smul_apply, map_smul] } :
      Lp H 2 (volume.restrict (Ioo a b)) →ₗ[ℝ] Lp H 2 (volume.restrict (Ioo a b)))
    1 fun w ↦ by
      change ‖F w‖ ≤ 1 * ‖w‖
      rw [one_mul, Lp.norm_def, Lp.norm_def,
        eLpNorm_congr_ae (memLp_bochnerPointwise P hP_norm hP_meas w).coeFn_toLp]
      exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top w).ne
        (eLpNorm_mono (memLp_bochnerPointwise P hP_norm hP_meas w).aestronglyMeasurable
          fun t ↦ hP_norm t (w t))

private lemma bochnerPointwiseCLM_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b : ℝ} (P : ℝ → H →L[ℝ] H) (hP_norm : ∀ t (x : H), ‖P t x‖ ≤ ‖x‖)
    (hP_meas : ∀ w : ℝ → H, Integrable w (volume.restrict (Ioo a b)) →
      AEStronglyMeasurable (fun t ↦ P t (w t)) (volume.restrict (Ioo a b)))
    (w : ℝ → H) (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
    (bochnerPointwiseCLM P hP_norm hP_meas (hw.toLp w) : ℝ → H)
      =ᵐ[volume.restrict (Ioo a b)] fun τ ↦ P τ (w τ) := by
  have happ : bochnerPointwiseCLM P hP_norm hP_meas (hw.toLp w) =
      (memLp_bochnerPointwise P hP_norm hP_meas (hw.toLp w)).toLp (fun t ↦ P t (hw.toLp w t)) := by
    dsimp only [bochnerPointwiseCLM]; rw [LinearMap.mkContinuous_apply]; rfl
  filter_upwards [(memLp_bochnerPointwise P hP_norm hP_meas (hw.toLp w)).coeFn_toLp,
    hw.coeFn_toLp] with τ h1 h2
  rw [happ, h1, h2]

private def slicePenaltyBochnerCLM {d m : ℕ} {s a b : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen) :
    Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b)) →L[ℝ]
      Lp (Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) 2 (volume.restrict (Ioo a b)) :=
  bochnerPointwiseCLM (slicePenaltyCLM m S_pen hS_pen Ω)
    (norm_slicePenaltyCLM_apply_le hS_pen Ω)
    fun _ hw ↦ (integrable_slicePenaltyCLM_comp eb hS_pen hw).aestronglyMeasurable

private lemma slicePenaltyBochnerCLM_ae {d m : ℕ} {s a b : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    (w : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (hw : MemLp w 2 (volume.restrict (Ioo a b))) :
    (slicePenaltyBochnerCLM eb hS_pen (hw.toLp w) : ℝ → _) =ᵐ[volume.restrict (Ioo a b)]
      fun τ ↦ slicePenaltyCLM m S_pen hS_pen Ω τ (w τ) :=
  bochnerPointwiseCLM_ae _ _ _ w hw

end PenaltyBochner

private lemma tendsto_integral_norm_proj_sub {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {μ : Measure ℝ} {P_seq : ℕ → H →L[ℝ] H}
    (hP_norm : ∀ k (x : H), ‖P_seq k x‖ ≤ ‖x‖)
    (hP_lim : ∀ x : H, Tendsto (fun k ↦ P_seq k x) atTop (𝓝 x))
    {g : ℝ → H} (hg : Integrable g μ) :
    Tendsto (fun k ↦ ∫ t, ‖P_seq k (g t) - g t‖ ∂μ) atTop (𝓝 0) := by
  have htd := tendsto_integral_of_dominated_convergence (F := fun k t ↦ ‖P_seq k (g t) - g t‖)
    (fun t ↦ 2 * ‖g t‖)
    (fun k ↦ (((P_seq k).continuous.comp_aestronglyMeasurable hg.aestronglyMeasurable).sub
      hg.aestronglyMeasurable).norm)
    (hg.norm.const_mul 2)
    (fun k ↦ .of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans (by linarith [hP_norm k (g t)]))
    (.of_forall fun t ↦ by
      have h0 : Tendsto (fun k ↦ P_seq k (g t) - g t) atTop (𝓝 (g t - g t)) :=
        (hP_lim (g t)).sub tendsto_const_nhds
      rw [sub_self] at h0; simpa only [norm_zero] using h0.norm)
  simpa only [integral_zero] using htd

private lemma tendsto_integral_inner_proj {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {μ : Measure ℝ} {w_seq : ℕ → ℝ → H} {C_w L : ℝ}
    (hw_meas : ∀ k, AEStronglyMeasurable (w_seq k) μ)
    (hw_bdd : ∀ k, ∀ᵐ t ∂μ, ‖w_seq k t‖ ≤ C_w)
    {P_seq : ℕ → H →L[ℝ] H} (hP_norm : ∀ k (x : H), ‖P_seq k x‖ ≤ ‖x‖)
    (hP_lim : ∀ x : H, Tendsto (fun k ↦ P_seq k x) atTop (𝓝 x))
    {g : ℝ → H} (hg : Integrable g μ)
    (hmain : Tendsto (fun k ↦ ∫ t, ⟪w_seq k t, g t⟫_ℝ ∂μ) atTop (𝓝 L)) :
    Tendsto (fun k ↦ ∫ t, ⟪w_seq k t, P_seq k (g t)⟫_ℝ ∂μ) atTop (𝓝 L) := by
  have hdiff (k : ℕ) : Integrable (fun t ↦ P_seq k (g t) - g t) μ :=
    ((P_seq k).integrable_comp hg).sub hg
  have herr : Tendsto (fun k ↦ ∫ t, ⟪w_seq k t, P_seq k (g t) - g t⟫_ℝ ∂μ) atTop (𝓝 0) := by
    have h_l1 := (tendsto_integral_norm_proj_sub hP_norm hP_lim hg).const_mul C_w
    rw [mul_zero] at h_l1
    refine squeeze_zero_norm' (.of_forall fun k ↦ ?_) h_l1
    have hint_in := integrable_inner_of_bdd_ae (hw_meas k) (hw_bdd k) (hdiff k)
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae hint_in.norm ((hdiff k).norm.const_mul C_w) ?_).trans_eq
        (integral_const_mul _ _)
    filter_upwards [hw_bdd k] with t ht; rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have htot := hmain.add herr; rw [add_zero] at htot
  refine htot.congr fun k ↦ ?_
  rw [← integral_add (integrable_inner_of_bdd_ae (hw_meas k) (hw_bdd k) hg)
    (integrable_inner_of_bdd_ae (hw_meas k) (hw_bdd k) (hdiff k))]
  exact integral_congr_ae (.of_forall fun t ↦ by simp only [inner_sub_right]; ring)

private lemma tendsto_inner_endpoint_of_l2ToDual {d m : ℕ} {s : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω)
    {v_seq : ℕ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {v_lim : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)} {C_v : ℝ}
    (hv_seq_bdd : ∀ k, ‖v_seq k‖ ≤ C_v) (hv_lim_bdd : ‖v_lim‖ ≤ C_v)
    (hdual : Tendsto (fun k ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (v_seq k)) atTop
      (𝓝 (VecFracSobolev.l2ToDualCLM _ m s Ω v_lim)))
    (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    Tendsto (fun k ↦ ⟪v_seq k, g⟫_ℝ) atTop (𝓝 ⟪v_lim, g⟫_ℝ) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  set B : ℝ := max C_v 0 + 1; have hB : 0 < B := by positivity
  obtain ⟨_, ⟨ψ, rfl⟩, hψ⟩ := Metric.mem_closure_iff.mp
    ((VecFracSobolev.denseRange_toL2DomainCLM (E := EuclideanSpace ℝ (Fin d)) (m := m) (s := s)
      hΩ_open).closure_eq.symm ▸ mem_univ g) (ε / (3 * B)) (by positivity)
  have hψ_dist : ‖g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ‖ < ε / (3 * B) := by
    simpa [dist_eq_norm] using hψ
  have h_err {u : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)} (hu : ‖u‖ ≤ C_v) :
      |⟪u, g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ| < ε / 3 := by
    calc |⟪u, g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ|
        ≤ ‖u‖ * ‖g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ‖ := abs_real_inner_le_norm _ _
      _ ≤ B * ‖g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ‖ :=
          mul_le_mul_of_nonneg_right
            (hu.trans (by dsimp [B]; linarith [le_max_left C_v 0])) (norm_nonneg _)
      _ < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hψ_dist hB
      _ = ε / 3 := by field_simp
  have heval := ((ContinuousLinearMap.apply ℝ ℝ ψ).continuous.tendsto _).comp hdual
  filter_upwards [Metric.tendsto_nhds.mp heval (ε / 3) (by positivity)] with k hk
  rw [Real.dist_eq] at hk ⊢
  have hsplit : ⟪v_seq k, g⟫_ℝ - ⟪v_lim, g⟫_ℝ =
      ⟪v_seq k, g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ +
      ((VecFracSobolev.l2ToDualCLM _ m s Ω (v_seq k)) ψ -
        (VecFracSobolev.l2ToDualCLM _ m s Ω v_lim) ψ) -
      ⟪v_lim, g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ := by
    simp only [VecFracSobolev.l2ToDualCLM_apply, inner_sub_right]; ring
  rw [hsplit]
  set t₁ := ⟪v_seq k, g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ
  set t₂ := (VecFracSobolev.l2ToDualCLM _ m s Ω (v_seq k)) ψ -
    (VecFracSobolev.l2ToDualCLM _ m s Ω v_lim) ψ
  set t₃ := ⟪v_lim, g - VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ
  have htri : |t₁ + t₂ - t₃| ≤ |t₁| + |t₂| + |t₃| :=
    (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
  linarith [htri, h_err (hv_seq_bdd k), show |t₂| < ε / 3 from hk, h_err hv_lim_bdd]

private lemma galerkinApprox_dual_lipschitz {d m : ℕ} {s a b γ K C_u C_v : ℝ}
    (hab : a < b) (hγ : 0 ≤ γ) (hK : 0 ≤ K) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded Ω)
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    (M : ℕ) {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (hCv : 0 ≤ C_v)
    (hu_bdd : ∀ t ∈ Icc a b,
      ‖galerkinApprox eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀ t‖ ≤ C_u)
    (hv_bdd : ∀ t ∈ Icc a b,
      ‖VecFracSobolev.toL2DomainCLM _ m s Ω
        (galerkinApproxDeriv eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀ t)‖ ≤ C_v) :
    LipschitzOnWith (Real.toNNReal (penalizedDualLipschitzBound a b Ω W K C_u f + γ * C_v))
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (FractionalSobolev.restrictL2CLM _ m Subset.rfl
        (VecFracSobolev.toL2DomainCLM _ m s Ω
          (galerkinApproxDeriv eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀ t)))) (Icc a b) := by
  simp_rw [restrictL2CLM_rfl]
  let u_M := galerkinApprox eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀
  let v_M (t : ℝ) := VecFracSobolev.toL2DomainCLM _ m s Ω
    (galerkinApproxDeriv eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀ t)
  have hu_cont : ContinuousOn u_M (Icc a b) :=
    continuousOn_galerkinApprox eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀
  have hv_cont : ContinuousOn v_M (Icc a b) :=
    (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous.comp_continuousOn
      (continuousOn_galerkinApproxDeriv eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀)
  have hdual_cont : ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (v_M t)) (Icc a b) :=
    (VecFracSobolev.l2ToDualCLM _ m s Ω).continuous.comp_continuousOn hv_cont
  refine lipschitzOnWith_of_continuousOn_of_deriv_test_bound hab
    (add_nonneg (penalizedDualLipschitzBound_nonneg a b Ω W K C_u f) (mul_nonneg hγ hCv))
    hdual_cont ((hdual_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self) ?_
  intro η hη _ hη_sub ψ
  let φ_M : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
    fun t ↦ η t • eb.galerkinProj M ψ
  let w_M := VecFracSobolev.toL2DomainCLM _ m s Ω (eb.galerkinProj M ψ)
  let φ'_M : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) := fun t ↦ deriv η t • w_M
  let φ_cont_M : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) := fun t ↦ η t • w_M
  have hφ_int := integrable_smul_const_Ioo a b hη.continuous (eb.galerkinProj M ψ)
  have heq_M : ∀ t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ_M t) = φ_cont_M t := fun t ↦ by
    dsimp only [φ_M, φ_cont_M, w_M]; rw [map_smul]
  have hid := galerkinApprox_weakIdentity eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀
    (.of_forall fun t ↦ Submodule.smul_mem _ _ (eb.galerkinProj_mem_galerkinSubmodule M ψ))
    hφ_int (integrable_smul_const_Ioo a b (hη.continuous_deriv (by simp)) w_M)
    (hasWeakLineDerivOn_toL2Domain_smul hη (eb.galerkinProj M ψ))
    (show ContinuousOn φ_cont_M (Icc a b) from
      (hη.continuous.smul (continuous_const (y := w_M))).continuousOn)
    (Eventually.of_forall heq_M)
  have hη_zero : ∀ t, t ∉ Ioo a b → η t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_sub hm)
  have ha0 : φ_cont_M a = 0 := by dsimp only [φ_cont_M]; rw [hη_zero a left_notMem_Ioo, zero_smul]
  have hb0 : φ_cont_M b = 0 := by dsimp only [φ_cont_M]; rw [hη_zero b right_notMem_Ioo, zero_smul]
  rw [ha0, hb0, inner_zero_right, inner_zero_right, sub_zero, zero_add] at hid
  have hinner_eq : ∀ t, deriv η t * (VecFracSobolev.l2ToDualCLM _ m s Ω (v_M t) ψ) =
      ⟪v_M t, φ'_M t⟫_ℝ := fun t ↦ by
    have horth := eb.inner_galerkinL2Proj_sub_eq_zero M (VecFracSobolev.toL2DomainCLM _ m s Ω ψ)
      (galerkinApproxDeriv_mem_galerkinSubmodule eb M hab.le hK hLip hΩ_bdd γ hS_pen hf u₀ v₀ t)
    rw [← eb.toL2DomainCLM_galerkinProj M ψ, inner_sub_left, sub_eq_zero] at horth
    dsimp only [φ'_M, v_M, w_M]; rw [VecFracSobolev.l2ToDualCLM_apply, inner_smul_right]
    exact congrArg (deriv η t * ·)
      ((real_inner_comm _ _).trans (horth.symm.trans (real_inner_comm _ _)))
  have hrearr : -(∫ t in Ioo a b, deriv η t * (VecFracSobolev.l2ToDualCLM _ m s Ω (v_M t) ψ)) =
      (-(∫ t in Ioo a b, (u_M t).1.fracDirichletForm (φ_M t).1) -
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u_M t).1.toLp x), (φ_M t).1.toLp x⟫_ℝ) +
        ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ_M t)⟫_ℝ) -
      γ * ∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (v_M t),
        VecFracSobolev.toL2DomainCLM _ m s Ω (φ_M t)⟫_ℝ := by
    simp_rw [hinner_eq]; dsimp only [v_M, u_M, φ_M, φ'_M] at hid ⊢; linarith
  have hφ_bound : ∀ t ∈ Ioo a b, ‖φ_M t‖ ≤ |η t| * ‖ψ‖ := fun t _ ↦ by
    dsimp only [φ_M]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (eb.norm_galerkinProj_le M ψ) (abs_nonneg _)
  have hcomm := abs_integral_common_terms_le hK hΩ_bdd hLip hf
    ((hu_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (.of_forall fun t ht ↦
      hu_bdd t (Ioo_subset_Icc_self ht)))
    hη (norm_nonneg ψ) hφ_bound hφ_int.aestronglyMeasurable
  have hη_abs_int : IntegrableOn (fun t ↦ |η t|) (Ioo a b) :=
    (hη.continuous.abs.integrableOn_Icc (a := a) (b := b) (μ := volume)).mono_set
      Ioo_subset_Icc_self
  have hpen_le : |γ * ∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (v_M t),
      VecFracSobolev.toL2DomainCLM _ m s Ω (φ_M t)⟫_ℝ| ≤
      γ * C_v * ‖ψ‖ * ∫ t in Ioo a b, |η t| := by
    rw [abs_mul, abs_of_nonneg hγ]
    have hint_abs := abs_integral_inner_le_of_bdd_ae hCv
      (integrable_slicePenaltyCLM_comp eb hS_pen
        ((hv_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)
        ).aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact (norm_slicePenaltyCLM_apply_le hS_pen Ω t _).trans
            (hv_bdd t (Ioo_subset_Icc_self ht)))
      ((VecFracSobolev.toL2DomainCLM _ m s Ω).integrable_comp hφ_int)
      (fun t ht ↦ ((VecFracSobolev.norm_toL2DomainCLM_le _).trans
        (VecFracSobolev.norm_toLp_le _)).trans (hφ_bound t ht))
      hη_abs_int
    calc γ * |∫ t in Ioo a b, _| ≤ γ * (C_v * ‖ψ‖ * ∫ t in Ioo a b, |η t|) :=
          mul_le_mul_of_nonneg_left hint_abs hγ
      _ = γ * C_v * ‖ψ‖ * ∫ t in Ioo a b, |η t| := by ring
  change |∫ t in Ioo a b, deriv η t * (VecFracSobolev.l2ToDualCLM _ m s Ω (v_M t) ψ)| ≤ _
  rw [← abs_neg (∫ t in Ioo a b, deriv η t * (VecFracSobolev.l2ToDualCLM _ m s Ω (v_M t) ψ)),
    hrearr]
  calc |(_ : ℝ) - _| ≤ |(_ : ℝ)| + |γ * ∫ t in Ioo a b, _| := abs_sub _ _
    _ ≤ penalizedDualLipschitzBound a b Ω W K C_u f * ‖ψ‖ * (∫ t in Ioo a b, |η t|) +
          γ * C_v * ‖ψ‖ * ∫ t in Ioo a b, |η t| := add_le_add hcomm hpen_le
    _ = (penalizedDualLipschitzBound a b Ω W K C_u f + γ * C_v) * ‖ψ‖ *
          ∫ t in Ioo a b, |η t| := by ring

private lemma tendsto_galerkin_dirichlet_limit {d m : ℕ} [Nontrivial (EuclideanSpace ℝ (Fin d))]
    {s a b C_u : ℝ} (hs : 0 < s) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu_meas : ∀ k, AEStronglyMeasurable (u_seq k) (volume.restrict (Ioo a b)))
    (hu_bdd : ∀ k, ∀ t ∈ Icc a b, ‖u_seq k t‖ ≤ C_u)
    (hu_dir : ∀ φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω,
      Integrable φ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, (u_seq k t).1.fracDirichletForm (φ t).1) atTop
        (𝓝 (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1)))
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hφ_int : Integrable φ (volume.restrict (Ioo a b))) :
    Tendsto (fun k ↦ ∫ t in Ioo a b,
        (u_seq k t).1.fracDirichletForm (eb.galerkinProj (M k) (φ t)).1) atTop
      (𝓝 (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1)) := by
  have hP_lim : ∀ x : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω,
      Tendsto (fun k ↦ eb.galerkinProj (M k) x) atTop (𝓝 x) := fun x ↦
    (eb.tendsto_galerkinProj hs hΩ_bdd x).comp hM
  have hu_ae (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖u_seq k t‖ ≤ C_u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using
      hu_bdd k t (Ioo_subset_Icc_self ht)
  have hdiff (k : ℕ) : Integrable (fun t ↦ eb.galerkinProj (M k) (φ t) - φ t)
      (volume.restrict (Ioo a b)) :=
    ((eb.galerkinProj (M k)).integrable_comp hφ_int).sub hφ_int
  have herr_l1 := (tendsto_integral_norm_proj_sub (fun k ↦ eb.norm_galerkinProj_le (M k))
    hP_lim hφ_int).const_mul C_u
  rw [mul_zero] at herr_l1
  have herr : Tendsto (fun k ↦ ∫ t in Ioo a b,
      (u_seq k t).1.fracDirichletForm (eb.galerkinProj (M k) (φ t) - φ t).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (.of_forall fun k ↦ ?_) herr_l1
    have hint_d := integrable_dirichlet_of_bdd_ae (hu_meas k) (hu_ae k) (hdiff k)
    refine (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae hint_d.norm ((hdiff k).norm.const_mul C_u) ?_).trans_eq
        (integral_const_mul _ _)
    filter_upwards [hu_ae k] with t ht
    rw [Real.norm_eq_abs, ← VecFracSobolev.zeroOutsideDirichletFormCLM_apply]
    exact (VecFracSobolev.abs_zeroOutsideDirichletFormCLM_le _ _).trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have htot := (hu_dir φ hφ_int).add herr; rw [add_zero] at htot
  refine htot.congr fun k ↦ ?_
  rw [← integral_add (integrable_dirichlet_of_bdd_ae (hu_meas k) (hu_ae k) hφ_int)
    (integrable_dirichlet_of_bdd_ae (hu_meas k) (hu_ae k) (hdiff k))]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [Submodule.coe_sub, sub_eq_add_neg,
    show -(φ t).1 = (-1 : ℝ) • (φ t).1 from (neg_one_smul ℝ _).symm,
    VecFracSobolev.fracDirichletForm_add_right, VecFracSobolev.fracDirichletForm_smul_right]
  ring

private lemma tendsto_galerkin_nemytskii_limit {d m : ℕ} {s a b K C_u : ℝ} (hK : 0 ≤ K)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {u_seq : ℕ → ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu_L2_cont : ∀ k, ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t))
      (Icc a b))
    (hu_bdd : ∀ k, ∀ t ∈ Icc a b, ‖u_seq k t‖ ≤ C_u)
    (hu_unif : TendstoUniformlyOn
      (fun k t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t))
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) atTop (Icc a b))
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hφ_int : Integrable φ (volume.restrict (Ioo a b))) :
    Tendsto (fun k ↦ ∫ t in Ioo a b, ∫ x in Ω,
        ⟪gradient W ((u_seq k t).1.toLp x), (eb.galerkinProj (M k) (φ t)).1.toLp x⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ)) := by
  simp_rw [integral_inner_gradient_eq_nemytskii hK hLip hΩ_bdd]
  let J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
  have hJφ_int : Integrable (fun t ↦ J (φ t)) (volume.restrict (Ioo a b)) :=
    J.integrable_comp hφ_int
  let G_seq (k : ℕ) (t : ℝ) := nemytskiiGradLp W hK hLip hΩ_bdd (J (u_seq k t))
  set C_G : ℝ := K * C_u + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal
  have hnem_cont := continuous_nemytskiiGradLp W hK hLip hΩ_bdd
  have hG_meas : ∀ k, AEStronglyMeasurable (G_seq k) (volume.restrict (Ioo a b)) := fun k ↦
    ((hnem_cont.comp_continuousOn (hu_L2_cont k)).aestronglyMeasurable measurableSet_Icc).mono_set
      Ioo_subset_Icc_self
  have hG_bdd : ∀ k, ∀ᵐ t ∂volume.restrict (Ioo a b), ‖G_seq k t‖ ≤ C_G := fun k ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (norm_nemytskiiGradLp_toL2Domain_le W hK hLip hΩ_bdd _).trans <| by
      dsimp only [C_G]; gcongr; exact hu_bdd k t (Ioo_subset_Icc_self ht)
  have hG_main : Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪G_seq k t, J (φ t)⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo a b, ⟪nemytskiiGradLp W hK hLip hΩ_bdd (J (u t)), J (φ t)⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence (fun t ↦ C_G * ‖J (φ t)‖)
      (fun k ↦ (hG_meas k).inner hJφ_int.aestronglyMeasurable) (hJφ_int.norm.const_mul C_G)
      (fun k ↦ ?_) ?_
    · filter_upwards [hG_bdd k] with t ht; rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact ((hnem_cont.continuousAt.tendsto).comp
        (hu_unif.tendsto_at (Ioo_subset_Icc_self ht))).inner tendsto_const_nhds
  simpa only [eb.toL2DomainCLM_galerkinProj] using tendsto_integral_inner_proj hG_meas hG_bdd
    (fun k ↦ eb.norm_galerkinL2Proj_le (M k)) (fun g ↦ (eb.tendsto_galerkinL2Proj g).comp hM)
    hJφ_int hG_main

private lemma tendsto_galerkin_penalty_limit {d m : ℕ} {s a b C_v : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (eb : VecFracSobolev.DirichletEigenbasis (EuclideanSpace ℝ (Fin d)) m s Ω)
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {v_seq : ℕ → ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hv_cont : ∀ k, ContinuousOn (v_seq k) (Icc a b))
    (hv_bdd : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v)
    (hv_ws : ∀ ψ : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω),
      Integrable ψ (volume.restrict (Ioo a b)) →
      Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪v_seq k t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪u' t, ψ t⟫_ℝ)))
    {φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hφ_int : Integrable φ (volume.restrict (Ioo a b))) :
    Tendsto (fun k ↦ ∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (v_seq k t),
        VecFracSobolev.toL2DomainCLM _ m s Ω (eb.galerkinProj (M k) (φ t))⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t),
        VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ)) := by
  let J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
  have hJφ_int : Integrable (fun t ↦ J (φ t)) (volume.restrict (Ioo a b)) :=
    J.integrable_comp hφ_int
  have hmain : Tendsto (fun k ↦ ∫ t in Ioo a b,
        ⟪slicePenaltyCLM m S_pen hS_pen Ω t (v_seq k t), J (φ t)⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t), J (φ t)⟫_ℝ)) := by
    simp_rw [inner_slicePenaltyCLM_symm]
    exact hv_ws _ (integrable_slicePenaltyCLM_comp eb hS_pen hJφ_int)
  simpa only [eb.toL2DomainCLM_galerkinProj] using tendsto_integral_inner_proj
    (fun k ↦ (integrable_slicePenaltyCLM_comp eb hS_pen
      ((hv_cont k).integrableOn_Icc.mono_set Ioo_subset_Icc_self)).aestronglyMeasurable)
    (fun k ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (norm_slicePenaltyCLM_apply_le hS_pen Ω t _).trans
        (hv_bdd k t (Ioo_subset_Icc_self ht)))
    (fun k ↦ eb.norm_galerkinL2Proj_le (M k)) (fun g ↦ (eb.tendsto_galerkinL2Proj g).comp hM)
    hJφ_int hmain

end ExistenceHelpers

section PenalizedExistence

/-- **Existence of penalized fractional wave solutions** (Section 5, Steps 1--6): for any
`γ ≥ 0`, measurable penalty set `S_pen`, open nonempty bounded `Ω ⊆ ℝ^d`, `C¹` nonnegative
potential `W` with Lipschitz gradient, `f ∈ L^∞(a, b; L²(Ω))`, and `(u₀, v₀) ∈ H̃^s(Ω) × L²(Ω)`,
there exists `(u, u')` solving `IsPenalizedWeakSolutionOn` and satisfying the wave Grönwall bound
and pointwise energy-damping inequality. -/
theorem exists_penalizedWeakSolutionOn {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s a b γ : ℝ}
    (hs : 0 < s) (hab : a < b) (hγ : 0 ≤ γ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ∃ u u', IsPenalizedWeakSolutionOn a b s γ S_pen hS_pen Ω W f u₀ v₀ u u' ∧
      (∀ t ∈ Icc a b, ‖u' t‖ ^ 2 + (u t).1.fracSeminormSq ≤
        waveGronwallBound a b (cylEnergy Ω W u₀ v₀) f) ∧
      ∀ t ∈ Icc a b,
        cylEnergy Ω W (u t) (u' t) +
          γ * (∫ τ in Ioo a t, ‖slicePenaltyCLM m S_pen hS_pen Ω τ (u' τ)‖ ^ 2) ≤
        cylEnergy Ω W u₀ v₀ + ∫ τ in Ioo a t, ⟪f τ, u' τ⟫_ℝ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let eb := VecFracSobolev.dirichletEigenbasis hm hs hΩ_open hΩ_ne hΩ_bdd
  obtain ⟨K, hK_pos, hLip⟩ := hLip_W
  obtain ⟨M_star, hM_star⟩ :=
    exists_cylEnergy_galerkinProj_le_two_mul hd hs hΩ_bdd hW ⟨K, hK_pos, hLip⟩ eb u₀ v₀
  let u_seq (k : ℕ) : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
    galerkinApprox eb (k + M_star) hab.le hK_pos.le hLip hΩ_bdd γ hS_pen hf u₀ v₀
  let u'_seq (k : ℕ) : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
    galerkinApproxDeriv eb (k + M_star) hab.le hK_pos.le hLip hΩ_bdd γ hS_pen hf u₀ v₀
  let v_seq (k : ℕ) (t : ℝ) : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) :=
    VecFracSobolev.toL2DomainCLM _ m s Ω (u'_seq k t)
  have hu_cont : ∀ k, ContinuousOn (u_seq k) (Icc a b) := fun k ↦
    continuousOn_galerkinApprox eb (k + M_star) hab.le hK_pos.le hLip hΩ_bdd γ hS_pen hf u₀ v₀
  have hv_cont : ∀ k, ContinuousOn (v_seq k) (Icc a b) := fun k ↦
    (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous.comp_continuousOn
      (continuousOn_galerkinApproxDeriv eb (k + M_star) hab.le hK_pos.le hLip hΩ_bdd γ hS_pen
        hf u₀ v₀)
  have hu_seq_L2_cont : ∀ k, ContinuousOn
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t)) (Icc a b) := fun k ↦
    (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous.comp_continuousOn (hu_cont k)
  have hderiv_seq : ∀ k, HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u_seq k t)) (v_seq k) 1 := fun k ↦
    hasWeakLineDerivOn_galerkinApprox eb (k + M_star) hab.le hK_pos.le hLip hΩ_bdd γ hS_pen
      hf u₀ v₀
  set E₀ : ℝ := cylEnergy Ω W u₀ v₀
  have hE₀_nn : 0 ≤ E₀ := by
    rw [show E₀ = cylEnergy Ω W u₀ v₀ from rfl, cylEnergy_of_nonneg Ω hW_nonneg]
    exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
      (mul_nonneg (by positivity) (VecFracSobolev.fracSeminormSq_nonneg _)))
      (setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ hW_nonneg _)
  have hv_top_seq : ∀ k, MemLp (v_seq k) ⊤ (volume.restrict (Ioo a b)) := fun k ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hv_cont k)
    exact memLp_top_of_bound
      (((hv_cont k).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self) B
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hB t (Ioo_subset_Icc_self ht))
  have hgron_seq : ∀ k, ∀ t ∈ Icc a b,
      ‖v_seq k t‖ ^ 2 + (u_seq k t).1.fracSeminormSq ≤ waveGronwallBound a b (2 * E₀) f := by
    intro k t ht
    refine (wave_gronwall_bound_of_memLp_top hab.le (by linarith) hf (hv_top_seq k)
      (semSq := fun r ↦ (u_seq k r).1.fracSeminormSq)
      (fun _ _ ↦ VecFracSobolev.fracSeminormSq_nonneg _) (fun τ hτ ↦ ?_) t ht).2
    have he := cylEnergy_galerkinApprox_le eb (k + M_star) hab.le hW hW_nonneg hK_pos.le hLip
      hΩ_bdd hγ hS_pen hf u₀ v₀ hτ
    have hinit := hM_star (k + M_star) (Nat.le_add_left M_star k)
    have hpot_nn : 0 ≤ ∫ x in Ω, W ((u_seq k τ).1.toLp x) :=
      setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ hW_nonneg _
    change cylEnergy Ω W (u_seq k τ) (v_seq k τ) ≤ _ at he
    rw [cylEnergy_of_nonneg Ω hW_nonneg] at he; linarith
  obtain ⟨C_P, hC_P_pos, hPoincare⟩ :=
    VecFracSobolev.exists_norm_sq_le_fracSeminormSq_on_zeroOutside
      (E := EuclideanSpace ℝ (Fin d)) hs hΩ_bdd m
  set B_gron : ℝ := waveGronwallBound a b (2 * E₀) f
  have hB_gron_nn : 0 ≤ B_gron := waveGronwallBound_nonneg hab.le (by linarith) f
  set C_v : ℝ := Real.sqrt B_gron
  set C_u : ℝ := Real.sqrt (C_P * B_gron)
  have hCv_nn : 0 ≤ C_v := Real.sqrt_nonneg _
  have hv_bound : ∀ k, ∀ t ∈ Icc a b, ‖v_seq k t‖ ≤ C_v := fun k t ht ↦
    Real.le_sqrt_of_sq_le ((hgron_seq k t ht).trans' (le_add_of_nonneg_right
      (VecFracSobolev.fracSeminormSq_nonneg _)))
  have hu_bound : ∀ k, ∀ t ∈ Icc a b, ‖u_seq k t‖ ≤ C_u := fun k t ht ↦
    Real.le_sqrt_of_sq_le <| (hPoincare (u_seq k t).1 (u_seq k t).2).trans <|
      mul_le_mul_of_nonneg_left ((hgron_seq k t ht).trans' (le_add_of_nonneg_left (sq_nonneg _)))
        hC_P_pos.le
  have hv_lip : ∀ k, LipschitzOnWith
      (Real.toNNReal (penalizedDualLipschitzBound a b Ω W K C_u f + γ * C_v))
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω
        (FractionalSobolev.restrictL2CLM _ m Subset.rfl (v_seq k t))) (Icc a b) := fun k ↦
    galerkinApprox_dual_lipschitz hab hγ hK_pos.le hΩ_bdd eb (k + M_star) hLip hS_pen hf u₀ v₀
      hCv_nn (hu_bound k) (hv_bound k)
  obtain ⟨σ, u, u', hσ, ⟨hu_top, _⟩, ⟨hu'_top, _, hu'_Icc_bdd⟩,
      ⟨hu_sc, hu'_sc⟩, ⟨hu_L2_cont, hu_L2_unif⟩, ⟨hu'_dual_cont, hu'_dual_unif⟩, hu_wderiv,
      ⟨hu_seq_2, hu_2, hu_wL2⟩, _, hu_dir, ⟨hv_seq_2, hv_2, hv_wL2⟩, hv_ws⟩ :=
    exists_subseq_bochner_wave_limit hs hab Subset.rfl hΩ_open hΩ_open hΩ_bdd
      (fun k ↦ ((hu_cont k).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
      hu_bound
      (fun k ↦ ((hv_cont k).aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self)
      hv_bound hu_seq_L2_cont hderiv_seq hv_lip
  simp_rw [restrictL2CLM_rfl] at hu'_Icc_bdd hu'_sc hu'_dual_cont hu'_dual_unif
  have hM_atTop : Tendsto (fun k ↦ σ k + M_star) atTop atTop :=
    (tendsto_add_atTop_nat M_star).comp hσ.tendsto_atTop
  have hu_init : u a = u₀ := VecFracSobolev.injective_toL2DomainCLM hΩ_open.measurableSet <|
    tendsto_nhds_unique (hu_L2_unif.tendsto_at (left_mem_Icc.mpr hab.le))
      ((((VecFracSobolev.toL2DomainCLM _ m s Ω).continuous.tendsto u₀).comp
        ((eb.tendsto_galerkinProj hs hΩ_bdd u₀).comp hM_atTop)).congr fun k ↦ by
          dsimp only [Function.comp_apply, u_seq]; rw [galerkinApprox_initial])
  have hu'_init : u' a = v₀ := VecFracSobolev.injective_l2ToDualCLM hΩ_open <|
    tendsto_nhds_unique (hu'_dual_unif.tendsto_at (left_mem_Icc.mpr hab.le))
      ((((VecFracSobolev.l2ToDualCLM _ m s Ω).continuous.tendsto v₀).comp
        ((eb.tendsto_galerkinL2Proj v₀).comp hM_atTop)).congr fun k ↦ by
          dsimp only [Function.comp_apply, v_seq, u'_seq]
          rw [toL2DomainCLM_galerkinApproxDeriv_initial])
  have hweak : ∀ (φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
      (φ_cont φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)),
      Integrable φ (volume.restrict (Ioo a b)) → Integrable φ' (volume.restrict (Ioo a b)) →
      HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
        (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)) φ' 1 →
      ContinuousOn φ_cont (Icc a b) →
      (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (φ t))
        =ᵐ[volume.restrict (Ioo a b)] φ_cont →
      -(∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ) +
        (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) +
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) +
        γ * (∫ t in Ioo a b, ⟪slicePenaltyCLM m S_pen hS_pen Ω t (u' t),
          VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) =
      ⟪u' a, φ_cont a⟫_ℝ - ⟪u' b, φ_cont b⟫_ℝ +
        ∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ := by
    intro φ φ_cont φ' hφ_int hφ'_int hφ_deriv hφ_cont hφ_ae
    let M (k : ℕ) := σ k + M_star
    let J := VecFracSobolev.toL2DomainCLM (EuclideanSpace ℝ (Fin d)) m s Ω
    have hJφ_int : Integrable (fun t ↦ J (φ t)) (volume.restrict (Ioo a b)) :=
      J.integrable_comp hφ_int
    have hP_l2_lim : ∀ g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω),
        Tendsto (fun k ↦ eb.galerkinL2Proj (M k) g) atTop (𝓝 g) := fun g ↦
      (eb.tendsto_galerkinL2Proj g).comp hM_atTop
    have hv_ae_bdd (k : ℕ) : ∀ᵐ t ∂volume.restrict (Ioo a b), ‖v_seq (σ k) t‖ ≤ C_v :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
        hv_bound (σ k) t (Ioo_subset_Icc_self ht)
    have hlim_1 := tendsto_integral_inner_proj
      (fun k ↦ ((hv_cont (σ k)).aestronglyMeasurable measurableSet_Icc).mono_set
        Ioo_subset_Icc_self)
      hv_ae_bdd (fun k ↦ eb.norm_galerkinL2Proj_le (M k)) hP_l2_lim hφ'_int (hv_ws φ' hφ'_int)
    have hlim_2 := tendsto_galerkin_dirichlet_limit hs hΩ_bdd eb hM_atTop
      (fun k ↦ ((hu_cont (σ k)).aestronglyMeasurable measurableSet_Icc).mono_set
        Ioo_subset_Icc_self)
      (fun k ↦ hu_bound (σ k)) hu_dir hφ_int
    have hlim_3 := tendsto_galerkin_nemytskii_limit hK_pos.le hΩ_bdd eb hM_atTop hLip
      (fun k ↦ hu_seq_L2_cont (σ k)) (fun k ↦ hu_bound (σ k)) hu_L2_unif hφ_int
    have hlim_4 := tendsto_galerkin_penalty_limit eb hM_atTop hS_pen (fun k ↦ hv_cont (σ k))
      (fun k ↦ hv_bound (σ k)) hv_ws hφ_int
    have hlim_bdy {t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
        (g : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
        Tendsto (fun k ↦ ⟪v_seq (σ k) t₀, eb.galerkinL2Proj (M k) g⟫_ℝ) atTop
          (𝓝 ⟪u' t₀, g⟫_ℝ) := by
      have hm := tendsto_inner_endpoint_of_l2ToDual hΩ_open (fun k ↦ hv_bound (σ k) t₀ ht₀)
        (hu'_Icc_bdd t₀ ht₀) (hu'_dual_unif.tendsto_at ht₀) g
      have he : Tendsto (fun k ↦ ⟪v_seq (σ k) t₀, eb.galerkinL2Proj (M k) g - g⟫_ℝ) atTop
          (𝓝 0) :=
        squeeze_zero_norm (fun k ↦ (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hv_bound (σ k) t₀ ht₀) (norm_nonneg _)))
          (by simpa only [mul_zero] using
            (tendsto_iff_norm_sub_tendsto_zero.mp (hP_l2_lim g)).const_mul C_v)
      simpa only [inner_sub_right, add_sub_cancel, add_zero] using hm.add he
    have hlim_f : Tendsto (fun k ↦ ∫ t in Ioo a b,
          ⟪f t, J (eb.galerkinProj (M k) (φ t))⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo a b, ⟪f t, J (φ t)⟫_ℝ)) := by
      dsimp only [J]; simpa only [eb.toL2DomainCLM_galerkinProj] using tendsto_integral_inner_proj
        (fun _ ↦ hf.aestronglyMeasurable) (fun _ ↦ ae_norm_le_toReal_eLpNorm_top_local hf)
        (fun k ↦ eb.norm_galerkinL2Proj_le (M k)) hP_l2_lim hJφ_int tendsto_const_nhds
    have hlhs_lim := ((hlim_1.neg.add hlim_2).add hlim_3).add (hlim_4.const_mul γ)
    have hrhs_lim := ((hlim_bdy (left_mem_Icc.mpr hab.le) (φ_cont a)).sub
      (hlim_bdy (right_mem_Icc.mpr hab.le) (φ_cont b))).add hlim_f
    have hid_k (k : ℕ) := galerkinApprox_weakIdentity eb (M k) hab.le hK_pos.le hLip hΩ_bdd γ
      hS_pen hf u₀ v₀ (.of_forall fun t ↦ eb.galerkinProj_mem_galerkinSubmodule (M k) (φ t))
      ((eb.galerkinProj (M k)).integrable_comp hφ_int)
      ((eb.galerkinL2Proj (M k)).integrable_comp hφ'_int)
      (by simpa only [eb.toL2DomainCLM_galerkinProj] using
        hφ_deriv.clm_comp (eb.galerkinL2Proj (M k)))
      ((eb.galerkinL2Proj (M k)).continuous.comp_continuousOn hφ_cont)
      (hφ_ae.mono fun t ht ↦ by
        simpa only [Function.comp_apply, eb.toL2DomainCLM_galerkinProj] using
          congrArg (eb.galerkinL2Proj (M k)) ht)
    exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun k ↦ (hid_k k).symm)
  have henergy : ∀ t ∈ Icc a b,
      cylEnergy Ω W (u t) (u' t) +
        γ * (∫ τ in Ioo a t, ‖slicePenaltyCLM m S_pen hS_pen Ω τ (u' τ)‖ ^ 2) ≤
      cylEnergy Ω W u₀ v₀ + ∫ τ in Ioo a t, ⟪f τ, u' τ⟫_ℝ :=
    cylindrical_energy_ineq_everywhere (P_bochner := slicePenaltyBochnerCLM eb hS_pen)
      hab hγ hΩ_bdd hW ⟨K, hK_pos, hLip⟩
      (fun k ↦ hu_seq_2 (σ k)) hu_2 hu_wL2 (fun k ↦ hv_seq_2 (σ k)) hv_2 hv_wL2 hv_ws
      (fun k ↦ hu_bound (σ k)) (fun k ↦ hv_bound (σ k)) hu_L2_cont hu_L2_unif hu_sc hu'_sc
      (slicePenaltyBochnerCLM_ae eb hS_pen)
      ((tendsto_cylEnergy_galerkinProj hd hs hΩ_bdd hW ⟨K, hK_pos, hLip⟩ eb u₀ v₀).comp hM_atTop)
      hf fun k t ht ↦
        (cylEnergy_galerkinApprox_eq eb (σ k + M_star) hab.le hW hW_nonneg hK_pos.le hLip hΩ_bdd γ
          hS_pen hf u₀ v₀ ht).le
  have hgron : ∀ t ∈ Icc a b,
      ‖u' t‖ ^ 2 + (u t).1.fracSeminormSq ≤ waveGronwallBound a b (cylEnergy Ω W u₀ v₀) f :=
    fun t ht ↦ (wave_gronwall_bound_of_memLp_top hab.le hE₀_nn hf hu'_top
      (semSq := fun r ↦ (u r).1.fracSeminormSq)
      (fun _ _ ↦ VecFracSobolev.fracSeminormSq_nonneg _) (fun τ hτ ↦ by
        have he := henergy τ hτ
        have hpen_nn : 0 ≤ γ * ∫ s in Ioo a τ,
            ‖slicePenaltyCLM m S_pen hS_pen Ω s (u' s)‖ ^ 2 :=
          mul_nonneg hγ (integral_nonneg fun _ ↦ sq_nonneg _)
        have hpot_nn : 0 ≤ ∫ x in Ω, W ((u τ).1.toLp x) :=
          setIntegral_nonneg hΩ_open.measurableSet fun _ _ ↦ hW_nonneg _
        rw [cylEnergy_of_nonneg Ω hW_nonneg] at he; linarith) t ht).2
  exact ⟨u, u', ⟨hu_top, hu'_top, hu_wderiv, hu_sc, hu'_sc, hu_L2_cont, hu'_dual_cont, hu_init,
    hu'_init, hweak⟩, hgron, henergy⟩

/-- Specialization of `exists_penalizedWeakSolutionOn` to `[0, T]`. -/
theorem exists_penalizedWeakSolution {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s T γ : ℝ}
    (hs : 0 < s) (hT : 0 < T) (hγ : 0 ≤ γ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W) (hW_nonneg : ∀ y, 0 ≤ W y)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ∃ u u', IsPenalizedWeakSolution T s γ S_pen hS_pen Ω W f u₀ v₀ u u' ∧
      (∀ t ∈ Icc 0 T, ‖u' t‖ ^ 2 + (u t).1.fracSeminormSq ≤
        waveGronwallBound 0 T (cylEnergy Ω W u₀ v₀) f) ∧
      ∀ t ∈ Icc 0 T,
        cylEnergy Ω W (u t) (u' t) +
          γ * (∫ τ in Ioo 0 t, ‖slicePenaltyCLM m S_pen hS_pen Ω τ (u' τ)‖ ^ 2) ≤
        cylEnergy Ω W u₀ v₀ + ∫ τ in Ioo 0 t, ⟪f τ, u' τ⟫_ℝ :=
  exists_penalizedWeakSolutionOn hd hm hs hT hγ hΩ_open hΩ_ne hΩ_bdd hW hW_nonneg hLip_W hS_pen
    hf u₀ v₀

end PenalizedExistence

/-! ### Section 3: Distributional Acceleration and Appendix A Theorem 9 -/

section CylindricalAppendix

/-- Explicit distributional second derivative `ü(t) = f(t) - (-Δ)^s u(t) - ∇W(u(t))` in
`H^{-s}(Ω) = StrongDual ℝ (zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)`. -/
def cylSecondDeriv {d m : ℕ} (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded Ω) (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) (t : ℝ) :
    StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :=
  VecFracSobolev.l2ToDualCLM _ m s Ω (f t) -
    VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω (u t) -
    VecFracSobolev.l2ToDualCLM _ m s Ω (nemytskiiGradLp W hK hLip_W hΩ_bdd
      (VecFracSobolev.toL2DomainCLM _ m s Ω (u t)))

theorem cylSecondDeriv_def {d m : ℕ} (s : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ_bdd : IsBounded Ω) (W : EuclideanSpace ℝ (Fin m) → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) (t : ℝ) :
    cylSecondDeriv s hΩ_bdd W hK hLip_W f u t =
      VecFracSobolev.l2ToDualCLM _ m s Ω (f t) -
        VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω (u t) -
        VecFracSobolev.l2ToDualCLM _ m s Ω (nemytskiiGradLp W hK hLip_W hΩ_bdd
          (VecFracSobolev.toL2DomainCLM _ m s Ω (u t))) := by rfl

@[simp, grind =] theorem cylSecondDeriv_apply {d m : ℕ} (s : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω) (W : EuclideanSpace ℝ (Fin m) → ℝ)
    {K : ℝ} (hK : 0 ≤ K) (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    (f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
    (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) (t : ℝ)
    (ψ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω) :
    cylSecondDeriv s hΩ_bdd W hK hLip_W f u t ψ =
      ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω ψ⟫_ℝ - (u t).1.fracDirichletForm ψ.1 -
        ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), ψ.1.toLp x⟫_ℝ := by
  rw [cylSecondDeriv_def, sub_apply, sub_apply,
    VecFracSobolev.l2ToDualCLM_apply, VecFracSobolev.zeroOutsideDirichletFormCLM_apply,
    VecFracSobolev.l2ToDualCLM_apply, integral_inner_gradient_eq_nemytskii hK hLip_W hΩ_bdd]

/-- `L^∞(a, b; H^{-s}(Ω))` regularity of `cylSecondDeriv`. -/
theorem memLp_cylSecondDeriv_top {d m : ℕ} {a b s K : ℝ} (hK : 0 ≤ K)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    (hu : MemLp u ⊤ (volume.restrict (Ioo a b))) :
    MemLp (cylSecondDeriv s hΩ_bdd W hK hLip_W f u) ⊤ (volume.restrict (Ioo a b)) := by
  have h1 := (VecFracSobolev.l2ToDualCLM _ m s Ω).comp_memLp' hf
  have h2 := (VecFracSobolev.zeroOutsideDirichletFormCLM _ m s Ω).comp_memLp' hu
  have hmeas := ((VecFracSobolev.l2ToDualCLM _ m s Ω).continuous.comp
    ((continuous_nemytskiiGradLp W hK hLip_W hΩ_bdd).comp
      (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous)).comp_aestronglyMeasurable
    hu.aestronglyMeasurable
  set C_u : ℝ := (eLpNorm u ⊤ (volume.restrict (Ioo a b))).toReal
  have h3 : MemLp (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω
      (nemytskiiGradLp W hK hLip_W hΩ_bdd (VecFracSobolev.toL2DomainCLM _ m s Ω (u t)))) ⊤
      (volume.restrict (Ioo a b)) := by
    refine memLp_top_of_bound hmeas (K * C_u + ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal) ?_
    filter_upwards [ae_norm_le_toReal_eLpNorm_top_local hu] with t ht
    exact (VecFracSobolev.norm_l2ToDualCLM_le _).trans <|
      (norm_nemytskiiGradLp_toL2Domain_le W hK hLip_W hΩ_bdd (u t)).trans (by gcongr)
  exact (h1.sub h2).sub h3

private lemma integrable_smul_of_memLp_top_of_tsupport_Ioo {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {a b : ℝ} {c : ℝ → ℝ} (hc_cont : Continuous c)
    (hc_zero : ∀ t, t ∉ Ioo a b → c t = 0) {g : ℝ → Y}
    (hg : MemLp g ⊤ (volume.restrict (Ioo a b))) :
    Integrable (fun t ↦ c t • g t) volume := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc_cont.continuousOn (s := Icc a b))
  have hint_on : IntegrableOn (fun t ↦ c t • g t) (Ioo a b) := by
    refine ((hg.integrable le_top).norm.const_mul B).mono'
      (hc_cont.aestronglyMeasurable.mono_measure Measure.restrict_le_self |>.smul
        hg.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hB t (Ioo_subset_Icc_self ht)) (norm_nonneg _)
  rw [show (fun t ↦ c t • g t) = (Ioo a b).indicator (fun t ↦ c t • g t) from funext fun t ↦ by
    by_cases ht : t ∈ Ioo a b <;> simp [ht, hc_zero]]
  exact (integrable_indicator_iff measurableSet_Ioo).mpr hint_on

/-- Any `γ = 0` penalized weak solution `(u, u')` has weak second derivative `cylSecondDeriv`
in `L^∞(a, b; H^{-s}(Ω))`. -/
theorem hasWeakLineDerivOn_l2ToDual_cylSecondDeriv {d m : ℕ} {a b s K : ℝ} (hK : 0 ≤ K)
    {S_pen : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))} (hS_pen : MeasurableSet S_pen)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_bdd : IsBounded Ω)
    {W : EuclideanSpace ℝ (Fin m) → ℝ}
    (hLip_W : ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    {u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    {u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω}
    {u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hsol : IsPenalizedWeakSolutionOn a b s 0 S_pen hS_pen Ω W f u₀ v₀ u u') :
    HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t))
      (cylSecondDeriv s hΩ_bdd W hK hLip_W f u) 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  rcases hsol with ⟨hu_top, hu'_top, -, -, -, -, -, -, -, hweak⟩
  have h1_top : MemLp (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) ⊤
      (volume.restrict (Ioo a b)) := (VecFracSobolev.l2ToDualCLM _ m s Ω).comp_memLp' hu'_top
  have h2_top := memLp_cylSecondDeriv_top hK hΩ_bdd hLip_W hf hu_top
  have h1_int : IntegrableOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t))
      (Ioo a b) volume := h1_top.integrable le_top
  have h2_int : IntegrableOn (cylSecondDeriv s hΩ_bdd W hK hLip_W f u) (Ioo a b) volume :=
    h2_top.integrable le_top
  refine (hasWeakLineDerivOn_iff h1_int.locallyIntegrableOn h2_int.locallyIntegrableOn).mpr ?_
  intro η hη _ hη_sub
  simp_rw [TauCeti.lineDeriv_one]
  have hη_zero : ∀ t, t ∉ Ioo a b → η t = 0 := fun t ht ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hη_sub hm)
  have hdη_zero : ∀ t, t ∉ Ioo a b → deriv η t = 0 := fun t ht ↦
    notMem_support.mp fun hm ↦ ht (hη_sub (support_deriv_subset hm))
  have hint_lhs := integrable_smul_of_memLp_top_of_tsupport_Ioo (hη.continuous_deriv (by simp))
    hdη_zero h1_top
  have hint_rhs := integrable_smul_of_memLp_top_of_tsupport_Ioo hη.continuous hη_zero h2_top
  ext ψ
  let evalΨ : StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule
      (EuclideanSpace ℝ (Fin d)) m s Ω) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ ψ
  change evalΨ _ = evalΨ (- _)
  rw [← evalΨ.integral_comp_comm hint_lhs, map_neg, ← evalΨ.integral_comp_comm hint_rhs]
  let w := VecFracSobolev.toL2DomainCLM _ m s Ω ψ
  let φ : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω :=
    fun t ↦ η t • ψ
  let φ_cont : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) := fun t ↦ η t • w
  let φ' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω) := fun t ↦ deriv η t • w
  have hφ_int := integrable_smul_const_Ioo a b hη.continuous ψ
  have heq_w : ∀ t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t) = φ_cont t := fun t ↦ by
    dsimp only [φ, φ_cont, w]; rw [map_smul]
  have hid := hweak φ φ_cont φ' hφ_int
    (integrable_smul_const_Ioo a b (hη.continuous_deriv (by simp)) w)
    (hasWeakLineDerivOn_toL2Domain_smul hη ψ)
    ((hη.continuous.smul (continuous_const (y := w))).continuousOn) (Eventually.of_forall heq_w)
  have ha0 : φ_cont a = 0 := by dsimp only [φ_cont]; rw [hη_zero a left_notMem_Ioo, zero_smul]
  have hb0 : φ_cont b = 0 := by dsimp only [φ_cont]; rw [hη_zero b right_notMem_Ioo, zero_smul]
  rw [ha0, hb0, inner_zero_right, inner_zero_right, sub_zero, zero_add, zero_mul, add_zero] at hid
  have hlhs_eq : (∫ t, evalΨ (deriv η t • VecFracSobolev.l2ToDualCLM _ m s Ω (u' t))) =
      ∫ t in Ioo a b, ⟪u' t, φ' t⟫_ℝ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      dsimp only [evalΨ]; rw [hdη_zero t ht, zero_smul, map_zero]]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [evalΨ, φ', w]; rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul,
      VecFracSobolev.l2ToDualCLM_apply, inner_smul_right]
  have hrhs_eq : (∫ t, evalΨ (η t • cylSecondDeriv s hΩ_bdd W hK hLip_W f u t)) =
      (∫ t in Ioo a b, ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ) -
        (∫ t in Ioo a b, (u t).1.fracDirichletForm (φ t).1) -
        (∫ t in Ioo a b, ∫ x in Ω, ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
      dsimp only [evalΨ]; rw [hη_zero t ht, zero_smul, map_zero]]
    have hJ := (VecFracSobolev.toL2DomainCLM _ m s Ω).integrable_comp hφ_int
    have h_f := integrable_inner_of_bdd_ae hf.aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top_local hf) hJ
    have h_dir := integrable_dirichlet_of_bdd_ae hu_top.aestronglyMeasurable
      (ae_norm_le_toReal_eLpNorm_top_local hu_top) hφ_int
    have h_nem : IntegrableOn (fun t ↦ ∫ x in Ω,
        ⟪gradient W ((u t).1.toLp x), (φ t).1.toLp x⟫_ℝ) (Ioo a b) := by
      simp_rw [integral_inner_gradient_eq_nemytskii hK hLip_W hΩ_bdd]
      refine integrable_inner_of_bdd_ae
        (C := K * (eLpNorm u ⊤ (volume.restrict (Ioo a b))).toReal +
          ‖gradient W 0‖ * Real.sqrt (volume Ω).toReal)
        (((continuous_nemytskiiGradLp W hK hLip_W hΩ_bdd).comp
          (VecFracSobolev.toL2DomainCLM _ m s Ω).continuous).comp_aestronglyMeasurable
            hu_top.aestronglyMeasurable) ?_ hJ
      filter_upwards [ae_norm_le_toReal_eLpNorm_top_local hu_top] with t ht
      exact (norm_nemytskiiGradLp_toL2Domain_le W hK hLip_W hΩ_bdd (u t)).trans (by gcongr)
    have h_fdir : IntegrableOn (fun t ↦
        ⟪f t, VecFracSobolev.toL2DomainCLM _ m s Ω (φ t)⟫_ℝ -
          (u t).1.fracDirichletForm (φ t).1) (Ioo a b) := h_f.sub h_dir
    rw [← integral_sub h_f h_dir, ← integral_sub h_fdir h_nem]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    dsimp only [evalΨ, φ, w, Pi.sub_apply]
    rw [ContinuousLinearMap.apply_apply, smul_apply, smul_eq_mul, cylSecondDeriv_apply,
      integral_inner_gradient_eq_nemytskii hK hLip_W hΩ_bdd (u t) (η t • ψ),
      integral_inner_gradient_eq_nemytskii hK hLip_W hΩ_bdd (u t) ψ,
      map_smul, inner_smul_right, inner_smul_right, Submodule.coe_smul_of_tower,
      VecFracSobolev.fracDirichletForm_smul_right]
    ring
  rw [hlhs_eq, hrhs_eq]; linarith

/-- **Appendix A Theorem 9 (Cylindrical existence on `[a, b] × Ω`)**: existence of a cylindrical
weak solution `(u, u', u'')` with `u ∈ C([a, b]; L²(Ω)) ∩ C^0_{\mathrm{sc}}([a, b]; H̃^s(Ω))`,
`u' ∈ C([a, b]; H^{-s}(Ω)) ∩ C^0_{\mathrm{sc}}([a, b]; L²(Ω))`, and pointwise energy
inequality. -/
theorem exists_cylWeakSolutionOn {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s a b : ℝ} (hs : 0 < s)
    (hab : a < b) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : IsBounded Ω) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_nonneg : ∀ y, 0 ≤ W y)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo a b)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ∃ (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (u'' : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule
        (EuclideanSpace ℝ (Fin d)) m s Ω)),
      IsCylWeakSolutionOn a b s Ω W f u₀ v₀ u u' u'' ∧
        ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc a b) ∧
        IsScalarlyContinuousOn u (Icc a b) ∧
        ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) (Icc a b) ∧
        IsScalarlyContinuousOn u' (Icc a b) ∧
        ∀ t ∈ Icc a b,
          cylEnergy Ω W (u t) (u' t) ≤ cylEnergy Ω W u₀ v₀ + ∫ τ in Ioo a t, ⟪f τ, u' τ⟫_ℝ := by
  obtain ⟨K, hK_pos, hLip⟩ := hLip_W
  obtain ⟨u, u', hpen, -, henergy⟩ := exists_penalizedWeakSolutionOn hd hm hs hab le_rfl hΩ_open
    hΩ_ne hΩ_bdd hW hW_nonneg ⟨K, hK_pos, hLip⟩ MeasurableSet.empty hf u₀ v₀
  let u'' := cylSecondDeriv s hΩ_bdd W hK_pos.le hLip f u
  have hu''_top := memLp_cylSecondDeriv_top hK_pos.le hΩ_bdd hLip hf hpen.1
  have hu''_deriv :=
    hasWeakLineDerivOn_l2ToDual_cylSecondDeriv hK_pos.le MeasurableSet.empty hΩ_bdd hLip hf hpen
  rcases hpen with
    ⟨hu_top, hu'_top, hu_deriv, hu_sc, hu'_sc, hu_cont, hu'_cont, hu_a, hu'_a, hweak⟩
  refine ⟨u, u', u'', ?_, hu_cont, hu_sc, hu'_cont, hu'_sc, fun t ht ↦ ?_⟩
  · rw [isCylWeakSolutionOn_iff]
    refine ⟨hu_top, hu'_top, hu''_top, hu_deriv, hu''_deriv, hu_a, hu'_a, ?_⟩
    intro φ φ_cont φ' hφ hφ' hφ_d hφ_c hφ_ae
    simpa only [zero_mul, add_zero] using hweak φ φ_cont φ' hφ hφ' hφ_d hφ_c hφ_ae
  · simpa only [zero_mul, add_zero] using henergy t ht

/-- **Appendix A Theorem 9 (`[0, T] × Ω`)**: specialization of `exists_cylWeakSolutionOn` to
`a = 0, b = T`. -/
theorem exists_cylWeakSolution {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {s T : ℝ} (hs : 0 < s)
    (hT : 0 < T) {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : IsBounded Ω) {W : EuclideanSpace ℝ (Fin m) → ℝ} (hW : ContDiff ℝ 1 W)
    (hW_nonneg : ∀ y, 0 ≤ W y)
    (hLip_W : ∃ K > 0, ∀ x y, ‖gradient W x - gradient W y‖ ≤ K * ‖x - y‖)
    {f : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)}
    (hf : MemLp f ⊤ (volume.restrict (Ioo 0 T)))
    (u₀ : VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
    (v₀ : Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω)) :
    ∃ (u : ℝ → VecFracSobolev.zeroOutsideSubmodule (EuclideanSpace ℝ (Fin d)) m s Ω)
      (u' : ℝ → Lp (EuclideanSpace ℝ (Fin m)) 2 (volume.restrict Ω))
      (u'' : ℝ → StrongDual ℝ (VecFracSobolev.zeroOutsideSubmodule
        (EuclideanSpace ℝ (Fin d)) m s Ω)),
      IsCylWeakSolution T s Ω W f u₀ v₀ u u' u'' ∧
        ContinuousOn (fun t ↦ VecFracSobolev.toL2DomainCLM _ m s Ω (u t)) (Icc 0 T) ∧
        IsScalarlyContinuousOn u (Icc 0 T) ∧
        ContinuousOn (fun t ↦ VecFracSobolev.l2ToDualCLM _ m s Ω (u' t)) (Icc 0 T) ∧
        IsScalarlyContinuousOn u' (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          cylEnergy Ω W (u t) (u' t) ≤ cylEnergy Ω W u₀ v₀ + ∫ τ in Ioo 0 t, ⟪f τ, u' τ⟫_ℝ := by
  simpa only [isCylWeakSolution_iff] using
    exists_cylWeakSolutionOn hd hm hs hT hΩ_open hΩ_ne hΩ_bdd hW hW_nonneg hLip_W hf u₀ v₀

end CylindricalAppendix

end Papers.arxiv_2601_18355
