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

public import PaperLib.Optimization.Control.HJBVerification
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Papers.arxiv_2607_02137.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# HJB Verification and Equivalence Between ART and ART-RL

Formalization of Section 4.2 (Eqs. (15)–(16), Theorem 1 at Eqs. (17)–(18))
of `main.tex` (`arXiv:2607.02137v5`): quadratic HJB supremum,
value shift `V^{(λ)}(t, x, ψ) = V(t, x, ψ) + λ t`, bridge to `Dynamics.IsClassicalHJBSolution`
and `Dynamics.hjb_verification_le_bolzaCost` on `WithLp 2 (H × ℝ)`, and optimality of
`hjbOptimalMean`.
-/

public section
open Filter MeasureTheory Set
namespace Papers.arxiv_2607_02137

/-! ### 1. Hamiltonians, Optimal Mean, and Augmented Control System -/

section Hamiltonians
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)

/-- Original ART Hamiltonian `(⟨px, F(x, ψ)⟩ + pψ - γ) θ - ‖Q(x, ψ)‖ θ^2`. -/
@[expose] noncomputable def originalHamiltonian
    (γ : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ θ : ℝ) : ℝ :=
  (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) * θ -
    ‖eulerErrorCoeff T f g Shat x ψ‖ * θ ^ 2
lemma originalHamiltonian_def (γ : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ : ℝ) :
    originalHamiltonian T f g Shat γ x ψ px pψ = fun θ ↦ (inner ℝ px (probFlowField T f g Shat
      x ψ) + pψ - γ) * θ - ‖eulerErrorCoeff T f g Shat x ψ‖ * θ ^ 2 := rfl
lemma originalHamiltonian_apply (γ : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ θ : ℝ) :
    originalHamiltonian T f g Shat γ x ψ px pψ θ = (inner ℝ px (probFlowField T f g Shat x ψ) +
      pψ - γ) * θ - ‖eulerErrorCoeff T f g Shat x ψ‖ * θ ^ 2 := rfl

/-- Auxiliary ART-RL Hamiltonian `(⟨px, F(x, ψ)⟩ + pψ - γ) μ - ‖Q(x, ψ)‖ (μ^2 + λ/‖Q‖)`. -/
@[expose] noncomputable def auxiliaryHamiltonian
    (γ lam : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ μ : ℝ) : ℝ :=
  (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) * μ -
    ‖eulerErrorCoeff T f g Shat x ψ‖ * (μ ^ 2 + lam / ‖eulerErrorCoeff T f g Shat x ψ‖)
lemma auxiliaryHamiltonian_def (γ lam : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ : ℝ) :
    auxiliaryHamiltonian T f g Shat γ lam x ψ px pψ = fun μ ↦ (inner ℝ px (probFlowField T f g
      Shat x ψ) + pψ - γ) * μ - ‖eulerErrorCoeff T f g Shat x ψ‖ *
      (μ ^ 2 + lam / ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl
lemma auxiliaryHamiltonian_apply (γ lam : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ μ : ℝ) :
    auxiliaryHamiltonian T f g Shat γ lam x ψ px pψ μ = (inner ℝ px (probFlowField T f g Shat x ψ) +
      pψ - γ) * μ - ‖eulerErrorCoeff T f g Shat x ψ‖ *
      (μ ^ 2 + lam / ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl

/-- Augmented vector field on `WithLp 2 (H × ℝ)` for `(x', ψ') = (θ • F(x, ψ), θ)`. -/
@[expose] noncomputable def artAugmentedField : ℝ → WithLp 2 (H × ℝ) → ℝ → WithLp 2 (H × ℝ) :=
  fun _ p θ ↦ WithLp.toLp 2 (θ • probFlowField T f g Shat p.fst p.snd, θ)
lemma artAugmentedField_def : artAugmentedField T f g Shat =
    fun _ p θ ↦ WithLp.toLp 2 (θ • probFlowField T f g Shat p.fst p.snd, θ) := rfl
@[simp, grind =] lemma artAugmentedField_apply (t : ℝ) (p : WithLp 2 (H × ℝ)) (θ : ℝ) :
    artAugmentedField T f g Shat t p θ =
      WithLp.toLp 2 (θ • probFlowField T f g Shat p.fst p.snd, θ) := rfl

/-- Running cost `‖Q(x, ψ)‖ θ^2 + γ θ` on `WithLp 2 (H × ℝ)` matching `-artObjective`. -/
@[expose] noncomputable def artRunningCost (γ : ℝ) : ℝ → WithLp 2 (H × ℝ) → ℝ → ℝ :=
  fun _ p θ ↦ ‖eulerErrorCoeff T f g Shat p.fst p.snd‖ * θ ^ 2 + γ * θ
lemma artRunningCost_def (γ : ℝ) : artRunningCost T f g Shat γ =
    fun _ p θ ↦ ‖eulerErrorCoeff T f g Shat p.fst p.snd‖ * θ ^ 2 + γ * θ := rfl
@[simp, grind =] lemma artRunningCost_apply (γ t : ℝ) (p : WithLp 2 (H × ℝ)) (θ : ℝ) :
    artRunningCost T f g Shat γ t p θ =
      ‖eulerErrorCoeff T f g Shat p.fst p.snd‖ * θ ^ 2 + γ * θ := rfl
end Hamiltonians

section OptimalMeanAndPredicates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- HJB optimal policy mean `(⟨∇ₓ V, F(x, ψ)⟩ + ∂_ψ V - γ) / (2 ‖Q(x, ψ)‖)`. -/
@[expose] noncomputable def hjbOptimalMean (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ : ℝ) (V : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) : ℝ :=
  (inner ℝ (gradient (fun y ↦ V t y ψ) x) (probFlowField T f g Shat x ψ) +
    deriv (fun ψ' ↦ V t x ψ') ψ - γ) / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖)
lemma hjbOptimalMean_def (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ) (V : ℝ → H → ℝ → ℝ) :
    hjbOptimalMean T f g Shat γ V = fun t x ψ ↦ (inner ℝ (gradient (fun y ↦ V t y ψ) x)
      (probFlowField T f g Shat x ψ) + deriv (fun ψ' ↦ V t x ψ') ψ - γ) /
      (2 * ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl
lemma hjbOptimalMean_apply (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)
    (V : ℝ → H → ℝ → ℝ) (t : ℝ) (x : H) (ψ : ℝ) : hjbOptimalMean T f g Shat γ V t x ψ =
    (inner ℝ (gradient (fun y ↦ V t y ψ) x) (probFlowField T f g Shat x ψ) +
      deriv (fun ψ' ↦ V t x ψ') ψ - γ) / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖) := rfl

/-- Classical `C¹` regularity on `[s₀, T] × H × ℝ` for HJB value functions. -/
@[expose] def IsHJBStateTimeC1 (s₀ T : ℝ) (V : ℝ → H → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × H × ℝ ↦ V p.1 p.2.1 p.2.2) (Icc s₀ T ×ˢ univ ×ˢ univ) ∧
  ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv (fun τ ↦ V τ p.2.1 p.2.2) p.1)
    (Icc s₀ T ×ˢ univ ×ˢ univ) ∧ ContinuousOn (fun p : ℝ × H × ℝ ↦ gradient (fun y ↦ V p.1 y p.2.2)
    p.2.1) (Icc s₀ T ×ˢ univ ×ˢ univ) ∧ ContinuousOn (fun p : ℝ × H × ℝ ↦
    deriv (fun ψ' ↦ V p.1 p.2.1 ψ') p.2.2) (Icc s₀ T ×ˢ univ ×ˢ univ) ∧ (∀ t ∈ Icc s₀ T, ∀ x ψ,
    DifferentiableAt ℝ (fun p : ℝ × H × ℝ ↦ V p.1 p.2.1 p.2.2) (t, x, ψ))
lemma isHJBStateTimeC1_iff {s₀ T : ℝ} {V : ℝ → H → ℝ → ℝ} : IsHJBStateTimeC1 s₀ T V ↔
    ContinuousOn (fun p : ℝ × H × ℝ ↦ V p.1 p.2.1 p.2.2) (Icc s₀ T ×ˢ univ ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv (fun τ ↦ V τ p.2.1 p.2.2) p.1)
      (Icc s₀ T ×ˢ univ ×ˢ univ) ∧ ContinuousOn (fun p : ℝ × H × ℝ ↦ gradient (fun y ↦ V p.1 y
      p.2.2) p.2.1) (Icc s₀ T ×ˢ univ ×ˢ univ) ∧ ContinuousOn (fun p : ℝ × H × ℝ ↦ deriv
      (fun ψ' ↦ V p.1 p.2.1 ψ') p.2.2) (Icc s₀ T ×ˢ univ ×ˢ univ) ∧ (∀ t ∈ Icc s₀ T, ∀ x ψ,
      DifferentiableAt ℝ (fun p : ℝ × H × ℝ ↦ V p.1 p.2.1 p.2.2) (t, x, ψ)) := Iff.rfl

/-- Classical `C¹` solution to the unregularized ART HJB equation on `[s₀, T] × H × ℝ` with
terminal condition `V(T, x, ψ) = γ * T`. -/
@[expose] def IsOriginalHJBSolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ s₀ : ℝ) (V : ℝ → H → ℝ → ℝ) : Prop :=
  IsHJBStateTimeC1 s₀ T V ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ V τ x ψ) t + sSup (Set.range
    (originalHamiltonian T f g Shat γ x ψ (gradient (fun y ↦ V t y ψ) x)
      (deriv (fun ψ' ↦ V t x ψ') ψ))) = 0) ∧ (∀ x ψ, V T x ψ = γ * T)
@[simp, grind =] lemma isOriginalHJBSolution_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ s₀ : ℝ} {V : ℝ → H → ℝ → ℝ} : IsOriginalHJBSolution T f g Shat γ s₀ V ↔
    IsHJBStateTimeC1 s₀ T V ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ V τ x ψ) t + sSup (Set.range
      (originalHamiltonian T f g Shat γ x ψ (gradient (fun y ↦ V t y ψ) x)
        (deriv (fun ψ' ↦ V t x ψ') ψ))) = 0) ∧ (∀ x ψ, V T x ψ = γ * T) := Iff.rfl

/-- Classical `C¹` solution to the entropy-regularized exploratory ART-RL HJB equation on
`[s₀, T] × H × ℝ` with terminal condition `Vlam(T, x, ψ) = (γ + lam) * T`. -/
@[expose] def IsAuxiliaryHJBSolution (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ lam s₀ : ℝ) (Vlam : ℝ → H → ℝ → ℝ) : Prop :=
  IsHJBStateTimeC1 s₀ T Vlam ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ Vlam τ x ψ) t + sSup
    (Set.range (auxiliaryHamiltonian T f g Shat γ lam x ψ (gradient (fun y ↦ Vlam t y ψ) x)
      (deriv (fun ψ' ↦ Vlam t x ψ') ψ))) = 0) ∧ (∀ x ψ, Vlam T x ψ = (γ + lam) * T)
@[simp, grind =] lemma isAuxiliaryHJBSolution_iff {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ lam s₀ : ℝ} {Vlam : ℝ → H → ℝ → ℝ} : IsAuxiliaryHJBSolution T f g Shat γ lam s₀ Vlam ↔
    IsHJBStateTimeC1 s₀ T Vlam ∧ (∀ t ∈ Ioo s₀ T, ∀ x ψ, deriv (fun τ ↦ Vlam τ x ψ) t + sSup
      (Set.range (auxiliaryHamiltonian T f g Shat γ lam x ψ (gradient (fun y ↦ Vlam t y ψ) x)
        (deriv (fun ψ' ↦ Vlam t x ψ') ψ))) = 0) ∧ (∀ x ψ, Vlam T x ψ = (γ + lam) * T) := Iff.rfl
end OptimalMeanAndPredicates

/-! ### 2. Quadratic Supremum and HJB Equivalence -/

section QuadraticSupremum
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H) (γ : ℝ)

/-- Exact quadratic gap of `originalHamiltonian` below its unique maximizer when `Q(x, ψ) ≠ 0`. -/
theorem originalHamiltonian_sub_optimal (x : H) (ψ : ℝ) (px : H) (pψ θ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    let μStar := (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) /
      (2 * ‖eulerErrorCoeff T f g Shat x ψ‖)
    originalHamiltonian T f g Shat γ x ψ px pψ μStar -
        originalHamiltonian T f g Shat γ x ψ px pψ θ =
      ‖eulerErrorCoeff T f g Shat x ψ‖ * (θ - μStar) ^ 2 := by
  intro μStar; dsimp only [μStar]; rw [originalHamiltonian_apply, originalHamiltonian_apply]
  field_simp [(norm_pos_iff.mpr hQ).ne']; ring

/-- Global quadratic optimality bound for `originalHamiltonian` when `Q(x, ψ) ≠ 0`. -/
theorem originalHamiltonian_le_optimal (x : H) (ψ : ℝ) (px : H) (pψ θ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    let μStar := (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) /
      (2 * ‖eulerErrorCoeff T f g Shat x ψ‖)
    originalHamiltonian T f g Shat γ x ψ px pψ θ ≤
        originalHamiltonian T f g Shat γ x ψ px pψ μStar ∧
      (originalHamiltonian T f g Shat γ x ψ px pψ θ =
        originalHamiltonian T f g Shat γ x ψ px pψ μStar ↔ θ = μStar) := by
  intro μStar; have hQp := norm_pos_iff.mpr hQ
  have hgap := originalHamiltonian_sub_optimal T f g Shat γ x ψ px pψ θ hQ
  refine ⟨by linarith [mul_nonneg hQp.le (sq_nonneg (θ - μStar))], ⟨fun heq ↦ sub_eq_zero.mp <|
    sq_eq_zero_iff.mp <| (mul_eq_zero.mp (by linarith)).resolve_left hQp.ne', fun heq ↦ heq ▸ rfl⟩⟩

private lemma originalHamiltonian_isGreatest (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    IsGreatest (Set.range (originalHamiltonian T f g Shat γ x ψ px pψ))
      (originalHamiltonian T f g Shat γ x ψ px pψ ((inner ℝ px (probFlowField T f g Shat x ψ) +
        pψ - γ) / (2 * ‖eulerErrorCoeff T f g Shat x ψ‖))) :=
  ⟨⟨_, rfl⟩, by
    rintro _ ⟨θ, rfl⟩; exact (originalHamiltonian_le_optimal T f g Shat γ x ψ px pψ θ hQ).1⟩

/-- Boundedness above of the range of `originalHamiltonian` when `Q(x, ψ) ≠ 0`. -/
theorem originalHamiltonian_bddAbove (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    BddAbove (Set.range (originalHamiltonian T f g Shat γ x ψ px pψ)) :=
  (originalHamiltonian_isGreatest T f g Shat γ x ψ px pψ hQ).bddAbove

/-- Explicit quadratic supremum of `originalHamiltonian` when `Q(x, ψ) ≠ 0`. -/
theorem originalHamiltonian_sup_eq (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) : sSup (Set.range (originalHamiltonian T f g Shat γ
      x ψ px pψ)) = (inner ℝ px (probFlowField T f g Shat x ψ) + pψ - γ) ^ 2 /
      (4 * ‖eulerErrorCoeff T f g Shat x ψ‖) := by
  rw [(originalHamiltonian_isGreatest T f g Shat γ x ψ px pψ hQ).csSup_eq,
    originalHamiltonian_apply]; field_simp [(norm_pos_iff.mpr hQ).ne']; ring

private lemma originalHamiltonian_sup_nonneg (x : H) (ψ : ℝ) (px : H) (pψ : ℝ) :
    0 ≤ sSup (Set.range (originalHamiltonian T f g Shat γ x ψ px pψ)) := by
  by_cases hbdd : BddAbove (Set.range (originalHamiltonian T f g Shat γ x ψ px pψ))
  · exact (by simp [originalHamiltonian_apply] :
      originalHamiltonian T f g Shat γ x ψ px pψ 0 = 0) ▸ le_csSup hbdd ⟨0, rfl⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- When `Q(x, ψ) ≠ 0`, `auxiliaryHamiltonian` equals `originalHamiltonian - lam`. -/
theorem auxiliaryHamiltonian_eq_original_sub_lam (lam : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ μ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) : auxiliaryHamiltonian T f g Shat γ lam x ψ px pψ
      μ = originalHamiltonian T f g Shat γ x ψ px pψ μ - lam := by
  rw [auxiliaryHamiltonian_apply, originalHamiltonian_apply]
  field_simp [norm_ne_zero_iff.mpr hQ]; ring

/-- When `Q(x, ψ) ≠ 0`, `sSup (Set.range (auxiliaryHamiltonian ...))` equals `sSup ... - lam`. -/
theorem auxiliaryHamiltonian_sup_eq (lam : ℝ) (x : H) (ψ : ℝ) (px : H) (pψ : ℝ)
    (hQ : eulerErrorCoeff T f g Shat x ψ ≠ 0) : sSup (Set.range (auxiliaryHamiltonian T f g Shat γ
      lam x ψ px pψ)) = sSup (Set.range (originalHamiltonian T f g Shat γ x ψ px pψ)) - lam := by
  have hgr_o := originalHamiltonian_isGreatest T f g Shat γ x ψ px pψ hQ
  have heq := auxiliaryHamiltonian_eq_original_sub_lam T f g Shat γ lam x ψ px pψ
  exact IsGreatest.csSup_eq ⟨⟨_, (heq _ hQ).trans (congrArg (· - lam) hgr_o.csSup_eq.symm)⟩,
    Set.forall_mem_range.mpr fun μ ↦ (heq μ hQ).symm ▸
      sub_le_sub_right (le_csSup hgr_o.bddAbove ⟨μ, rfl⟩) lam⟩
end QuadraticSupremum

/-! ### 3. Time Shift Equivalence and `HJBVerification` Bridge -/

section Lp2Helpers
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def toLp2L : (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ) :=
  ⟨⟨⟨WithLp.toLp 2, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WithLp.prod_continuous_toLp 2 H ℝ⟩
private noncomputable def ofLp2L : WithLp 2 (H × ℝ) →L[ℝ] H × ℝ :=
  ⟨⟨⟨fun p ↦ (p.fst, p.snd), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, WithLp.prod_continuous_ofLp 2 H ℝ⟩

private lemma hasDerivAt_toLp2 {x : ℝ → H} {ψ : ℝ → ℝ} {vx : H} {vψ t : ℝ} (hx : HasDerivAt x vx t)
    (hψ : HasDerivAt ψ vψ t) :
    HasDerivAt (fun τ ↦ WithLp.toLp 2 (x τ, ψ τ)) (WithLp.toLp 2 (vx, vψ)) t := by
  have h := (toLp2L (H := H)).hasFDerivAt.comp_hasDerivAt t (hx.prodMk hψ)
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at h ⊢; exact h

private lemma isArtTrajectory_piecewise {T s : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} {θ : ℝ → ℝ}
    {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ} {L : ℝ → WithLp 2 (H × ℝ) → ℝ → ℝ}
    (htraj : IsArtTrajectory T f g Shat s θ x ψ) (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hL_int : IntervalIntegrable (fun t ↦ L t (WithLp.toLp 2 (x t, ψ t)) (θ t)) volume s T) :
    Dynamics.IsPiecewiseAdmissibleProcess (artAugmentedField T f g Shat) L Set.univ s T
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
    (htraj.1.prodMk htraj.2.1), fun _ _ ↦ trivial, hF_int, hL_int, ∅, fun t ht ↦ by
    simpa only [artAugmentedField_apply, WithLp.toLp_fst, WithLp.toLp_snd] using
      hasDerivAt_toLp2 (htraj.2.2.2.2 t ht.1).1 (htraj.2.2.2.2 t ht.1).2⟩

private lemma artRunningCost_toLp2 {T γ : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H} (x : ℝ → H)
    (ψ θ : ℝ → ℝ) : (fun t ↦ artRunningCost T f g Shat γ t (WithLp.toLp 2 (x t, ψ t)) (θ t)) =
    fun t ↦ -(-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) := by
  funext t; simp only [artRunningCost_apply, WithLp.toLp_fst, WithLp.toLp_snd]; ring

/-- Every `IsArtTrajectory` with integrable running cost gives a
`Dynamics.IsPiecewiseAdmissibleProcess` on `WithLp 2 (H × ℝ)`. -/
theorem IsArtTrajectory.to_isPiecewiseAdmissibleProcess {T γ s : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {θ : ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ}
    (htraj : IsArtTrajectory T f g Shat s θ x ψ) (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hint : IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) volume s T) :
    Dynamics.IsPiecewiseAdmissibleProcess (artAugmentedField T f g Shat)
      (artRunningCost T f g Shat γ) Set.univ s T (WithLp.toLp 2 (y, φ))
      (fun t ↦ WithLp.toLp 2 (x t, ψ t)) θ :=
  isArtTrajectory_piecewise htraj hx0 hψ0 (artRunningCost_toLp2 x ψ θ ▸ hint.neg)

/-- Exact identity between `Dynamics.bolzaCost` and `-artObjective`. -/
theorem bolzaCost_artAugmented_eq_neg_artObjective (T : ℝ) (f g : ℝ → ℝ) (Shat : ℝ → H → H)
    (γ s : ℝ) (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ) :
    Dynamics.bolzaCost (artRunningCost T f g Shat γ) (fun _ ↦ -(γ * T)) s T
        (fun t ↦ WithLp.toLp 2 (x t, ψ t)) θ = -artObjective T f g Shat γ θ x ψ s := by
  rw [Dynamics.bolzaCost_apply, artObjective_apply, artRunningCost_toLp2,
    intervalIntegral.integral_neg]; ring

private lemma stateTime_differentiableAt_fst {V : ℝ → H → ℝ → ℝ} {t : ℝ} {x : H} {ψ : ℝ}
    (h : DifferentiableAt ℝ (fun q : ℝ × H × ℝ ↦ V q.1 q.2.1 q.2.2) (t, x, ψ)) :
    DifferentiableAt ℝ (fun τ ↦ V τ x ψ) t := by
  simpa only [Function.comp_def, id_eq] using (h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t
    ).prodMk ((hasDerivAt_const t x).prodMk (hasDerivAt_const t ψ)))).differentiableAt
end Lp2Helpers

section TimeShiftAndBridge
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Shifted HJB solution correspondence**: if `V` is a classical solution of the
unregularized ART HJB equation on `[s₀, T]` and `Q(x, ψ) ≠ 0`, then `V(t, x, ψ) + lam * t`
solves the auxiliary entropy-regularized ART-RL HJB equation. -/
theorem artRlValue_isAuxiliaryHJBSolution {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {γ lam s₀ : ℝ} {V : ℝ → H → ℝ → ℝ} (hV : IsOriginalHJBSolution T f g Shat γ s₀ V)
    (hQ : ∀ (x : H) (ψ : ℝ), eulerErrorCoeff T f g Shat x ψ ≠ 0) :
    IsAuxiliaryHJBSolution T f g Shat γ lam s₀ (fun t x ψ ↦ V t x ψ + lam * t) := by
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
    auxiliaryHamiltonian_sup_eq T f g Shat γ lam x ψ _ _ (hQ x ψ)]; linarith [hV.2.1 t ht x ψ]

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

private lemma hjbSolution_to_isClassical {T s₀ c : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}
    {V : ℝ → H → ℝ → ℝ} {L : ℝ → WithLp 2 (H × ℝ) → ℝ → ℝ} {Hpt : H → ℝ → H → ℝ → ℝ → ℝ}
    (hreg : IsHJBStateTimeC1 s₀ T V) (hpde : ∀ t ∈ Ioo s₀ T, ∀ (x : H) (ψ : ℝ),
      deriv (fun τ ↦ V τ x ψ) t + sSup (Set.range (Hpt x ψ (gradient (fun y ↦ V t y ψ) x)
        (deriv (fun ψ' ↦ V t x ψ') ψ))) = 0) (hterm : ∀ (x : H) (ψ : ℝ), V T x ψ = c)
    (hham : ∀ (t : ℝ) (p : WithLp 2 (H × ℝ)) (px : H) (pψ θ : ℝ),
      -inner ℝ (WithLp.toLp 2 (-px, -pψ)) (artAugmentedField T f g Shat t p θ) - L t p θ =
        Hpt p.fst p.snd px pψ θ) :
    Dynamics.IsClassicalHJBSolution (Dynamics.hjbHamiltonian (artAugmentedField T f g Shat)
      L Set.univ) (fun _ ↦ -c) s₀ T (fun t p ↦ -V t p.fst p.snd) := by
  let m3 : ℝ × WithLp 2 (H × ℝ) → ℝ × H × ℝ := fun q ↦ (q.1, q.2.fst, q.2.snd)
  have hm3 : ContinuousOn m3 (Icc s₀ T ×ˢ univ) :=
    (continuous_fst.prodMk ((ofLp2L (H := H)).continuous.comp continuous_snd)).continuousOn
  have hm3s : MapsTo m3 (Icc s₀ T ×ˢ univ) (Icc s₀ T ×ˢ univ ×ˢ univ) := fun _ hq ↦ ⟨hq.1, ⟨⟩, ⟨⟩⟩
  have hg_eq : ∀ q ∈ Icc s₀ T ×ˢ (univ : Set (WithLp 2 (H × ℝ))), gradient (fun p : WithLp 2
      (H × ℝ) ↦ -V q.1 p.fst p.snd) q.2 = WithLp.toLp 2 (-gradient (fun y ↦ V q.1 y q.2.snd)
      q.2.fst, -deriv (fun ψ' ↦ V q.1 q.2.fst ψ') q.2.snd) :=
    fun q hq ↦ (neg_stateTime_hasGradientAt hq.1 hreg.2.2.2.2 q.2).gradient
  refine ⟨(hreg.1.comp hm3 hm3s).neg, ((hreg.2.1.comp hm3 hm3s).neg).congr (fun _ _ ↦ deriv.neg),
    ((toLp2L (H := H)).continuous.comp_continuousOn ((hreg.2.2.1.comp hm3 hm3s).neg.prodMk
      (hreg.2.2.2.1.comp hm3 hm3s).neg)).congr hg_eq, fun t ht p ↦ ((hreg.2.2.2.2 t
    (Ioo_subset_Icc_self ht) p.fst p.snd).comp (t, p) (differentiableAt_fst.prodMk ((ofLp2L
      (H := H)).hasFDerivAt.differentiableAt.comp (t, p) differentiableAt_snd))).neg,
    fun t ht p ↦ ?_, fun p ↦ by dsimp only; rw [hterm]⟩
  rw [Dynamics.hjbResidual_apply, Dynamics.hjbHamiltonian_apply, Set.image_univ,
    show deriv (fun τ ↦ -V τ p.fst p.snd) t = -deriv (fun τ ↦ V τ p.fst p.snd) t from deriv.neg,
    neg_neg]; simp_rw [hg_eq (t, p) ⟨Ioo_subset_Icc_self ht, ⟨⟩⟩, hham]
  exact hpde t ht p.fst p.snd

/-- **Bridge to `HJBVerification`**: `-V` solves `Dynamics.IsClassicalHJBSolution`. -/
theorem IsOriginalHJBSolution.to_isClassicalHJBSolution {T : ℝ} {f g : ℝ → ℝ}
    {Shat : ℝ → H → H} {γ s₀ : ℝ} {V : ℝ → H → ℝ → ℝ}
    (hV : IsOriginalHJBSolution T f g Shat γ s₀ V) :
    Dynamics.IsClassicalHJBSolution (Dynamics.hjbHamiltonian (artAugmentedField T f g Shat)
      (artRunningCost T f g Shat γ) Set.univ) (fun _ ↦ -(γ * T)) s₀ T
      (fun t p ↦ -V t p.fst p.snd) := by
  refine hjbSolution_to_isClassical hV.1 hV.2.1 hV.2.2 fun t p px pψ θ ↦ ?_
  rw [artAugmentedField_apply, artRunningCost_apply, originalHamiltonian_apply,
    WithLp.prod_inner_apply]; simp only [inner_neg_left, inner_smul_right, Real.inner_apply]; ring
end TimeShiftAndBridge

/-! ### 4. Verification, Optimal Feedback, and Theorem 1 (`thm_relationship`) -/

section VerificationAndTheorem1
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {T : ℝ} {f g : ℝ → ℝ} {Shat : ℝ → H → H}

private lemma neg_inner_artAugmented_sub_artRunningCost {γ s₀ t : ℝ} {V : ℝ → H → ℝ → ℝ}
    (ht : t ∈ Icc s₀ T) (hdiff : ∀ τ ∈ Icc s₀ T, ∀ x ψ,
      DifferentiableAt ℝ (fun q : ℝ × H × ℝ ↦ V q.1 q.2.1 q.2.2) (τ, x, ψ)) (x : H) (ψ v : ℝ) :
    -inner ℝ (gradient (fun q : WithLp 2 (H × ℝ) ↦ -V t q.fst q.snd) (WithLp.toLp 2 (x, ψ)))
        (artAugmentedField T f g Shat t (WithLp.toLp 2 (x, ψ)) v) -
      artRunningCost T f g Shat γ t (WithLp.toLp 2 (x, ψ)) v = originalHamiltonian T f g Shat γ
        x ψ (gradient (fun z ↦ V t z ψ) x) (deriv (fun φ' ↦ V t x φ') ψ) v := by
  rw [(neg_stateTime_hasGradientAt ht hdiff (WithLp.toLp 2 (x, ψ))).gradient,
    artAugmentedField_apply, artRunningCost_apply, originalHamiltonian_apply,
    WithLp.prod_inner_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_neg_left,
    inner_smul_right, Real.inner_apply]; ring

/-- **ART-RL HJB Verification Upper Bound** via `Dynamics.hjb_verification_le_bolzaCost`. -/
theorem hjb_verification_artRl_le {γ lam s₀ s : ℝ} {Vlam : ℝ → H → ℝ → ℝ}
    {μ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ}
    (hVlam : IsAuxiliaryHJBSolution T f g Shat γ lam s₀ Vlam) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ) (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hint : IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
      (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
        ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T) :
    artRlObjective T f g Shat γ lam μ x ψ s ≤ Vlam s y φ := by
  let L : ℝ → WithLp 2 (H × ℝ) → ℝ → ℝ := fun _ p m ↦ ‖eulerErrorCoeff T f g Shat p.fst p.snd‖
    * (m ^ 2 + lam / ‖eulerErrorCoeff T f g Shat p.fst p.snd‖) + γ * m
  have hham : ∀ t p (px : H) pψ m, -inner ℝ (WithLp.toLp 2 (-px, -pψ)) (artAugmentedField T f g
      Shat t p m) - L t p m = auxiliaryHamiltonian T f g Shat γ lam p.fst p.snd px pψ m := by
    intro t p px pψ m; simp only [L, artAugmentedField_apply, auxiliaryHamiltonian_apply,
      WithLp.prod_inner_apply, inner_neg_left, inner_smul_right, Real.inner_apply]; ring
  have hL : ∀ t ∈ Icc s T, L t (WithLp.toLp 2 (x t, ψ t)) (μ t (x t) (ψ t)) = -(∫ θ : ℝ,
      (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
        ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) := fun t ht ↦ by
    rw [gaussianPolicy_cost_integral T f g Shat γ μ hlam t (x t) (ψ t) (hQ t ht)]
    simp only [L, WithLp.toLp_fst, WithLp.toLp_snd]; field_simp [norm_ne_zero_iff.mpr (hQ t ht)]
    ring
  have hle := Dynamics.hjb_verification_le_bolzaCost hs.2 ((hjbSolution_to_isClassical hVlam.1
    hVlam.2.1 hVlam.2.2 hham).mono_left hs.1) (isArtTrajectory_piecewise
    (isExploratoryTrajectory_iff.mp htraj) hx0 hψ0 <| hint.neg.congr fun t ht ↦
      (hL t (Ioc_subset_Icc_self (uIoc_of_le hs.2 ▸ ht))).symm) fun t ht ↦ by
      have hQt := hQ t (Ioo_subset_Icc_self ht)
      have hg := (neg_stateTime_hasGradientAt (Icc_subset_Icc_left hs.1 (Ioo_subset_Icc_self ht))
        hVlam.1.2.2.2.2 (WithLp.toLp 2 (x t, ψ t))).gradient
      rw [Set.image_univ]; simp_rw [hg, hham, WithLp.toLp_fst, WithLp.toLp_snd]
      obtain ⟨M, hM⟩ := originalHamiltonian_bddAbove T f g Shat γ (x t) (ψ t) _ _ hQt
      exact ⟨M - lam, Set.forall_mem_range.mpr fun m ↦ (auxiliaryHamiltonian_eq_original_sub_lam
        T f g Shat γ lam (x t) (ψ t) _ _ m hQt).symm ▸ sub_le_sub_right (hM ⟨m, rfl⟩) lam⟩
  rw [Dynamics.bolzaCost_apply, intervalIntegral.integral_congr fun t ht ↦
    hL t ((uIcc_of_le hs.2).symm ▸ ht), intervalIntegral.integral_neg] at hle
  rw [artRlObjective_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd] at hle; linarith

/-- **Deterministic ART HJB Verification Upper Bound**. -/
theorem artObjective_le_of_isOriginalHJBSolution {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {θ : ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsOriginalHJBSolution T f g Shat γ s₀ V) (hs : s ∈ Icc s₀ T)
    (htraj : IsArtTrajectory T f g Shat s θ x ψ) (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0) :
    artObjective T f g Shat γ θ x ψ s ≤ V s y φ := by
  by_cases hint : IntervalIntegrable
      (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ t ^ 2 - γ * θ t) volume s T
  · have hle := Dynamics.hjb_verification_le_bolzaCost hs.2 ((hV.to_isClassicalHJBSolution
      ).mono_left hs.1) (htraj.to_isPiecewiseAdmissibleProcess hx0 hψ0 hint) fun t ht ↦ by
        rw [Set.image_univ]; simp_rw [neg_inner_artAugmented_sub_artRunningCost
          (Icc_subset_Icc_left hs.1 (Ioo_subset_Icc_self ht)) hV.1.2.2.2.2 (x t) (ψ t)]
        exact originalHamiltonian_bddAbove T f g Shat γ (x t) (ψ t) _ _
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
        linarith [hV.2.1 t ⟨lt_of_le_of_lt hs.1 ht.1, ht.2⟩ y φ, originalHamiltonian_sup_nonneg
          T f g Shat γ y φ (gradient (fun z ↦ V t z φ) y) (deriv (fun φ' ↦ V t y φ') φ)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2
      (hV.1.1.comp (continuousOn_id.prodMk continuousOn_const) hm) (fun t ht ↦
        (stateTime_differentiableAt_fst (hV.1.2.2.2.2 t (Icc_subset_Icc_left hs.1
          (Ioo_subset_Icc_self ht)) y φ)).hasDerivAt) hdt_i
    dsimp only [Function.comp_def, id_eq] at hftc
    rw [intervalIntegral.integral_zero, hftc, hV.2.2] at hnp; linarith

/-- **ART-RL HJB Verification Upper Bound** from `IsOriginalHJBSolution`. -/
theorem artRlObjective_le_of_isOriginalHJBSolution {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {μ : ℝ → H → ℝ → ℝ} {x : ℝ → H} {ψ : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat μ s x ψ) (hx0 : x s = y) (hψ0 : ψ s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hint : IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
      (-‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ * θ ^ 2 - γ * θ)
        ∂(gaussianPolicy T f g Shat μ lam t (x t) (ψ t))) volume s T) :
    artRlObjective T f g Shat γ lam μ x ψ s ≤ V s y φ + lam * s := by
  have hm : IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (x t) (ψ t)‖ *
      μ t (x t) (ψ t) ^ 2 - γ * μ t (x t) (ψ t)) volume s T := by
    simpa only [sub_add_cancel] using (hint.congr fun t ht ↦ gaussianPolicy_cost_integral T f g Shat
      γ μ hlam t (x t) (ψ t) (hQ t (Ioc_subset_Icc_self (uIoc_of_le hs.2 ▸ ht)))).add
      (intervalIntegrable_const (c := lam))
  rw [artRlObjective_eq_mean_form T f g Shat γ hlam μ x ψ hs.2 hQ, intervalIntegral.integral_sub
    hm intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have hle := artObjective_le_of_isOriginalHJBSolution hV hs
    (isExploratoryTrajectory_iff.mp htraj) hx0 hψ0 hQ
  rw [artObjective_apply] at hle; linarith

/-- Automatic interval integrability of the running cost along an optimal trajectory. -/
theorem intervalIntegrable_artCost_optimal {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ} (hV : IsOriginalHJBSolution T f g Shat γ s₀ V)
    (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
        hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t) ^ 2 -
      γ * hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) volume s T := by
  let μStar := hjbOptimalMean T f g Shat γ V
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
  rw [originalHamiltonian_sup_eq _ _ _ _ _ _ _ _ _ hQt] at hpe
  dsimp only [μStar, Function.comp_def, id_eq]
  rw [Pi.neg_apply, inner_smul_right, eq_neg_of_add_eq_zero_left hpe, hjbOptimalMean_apply]
  field_simp [norm_ne_zero_iff.mpr hQt]; ring

/-- Automatic interval integrability of the ART-RL expected running cost along an optimal path. -/
theorem intervalIntegrable_artRlCost_optimal {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ} (hV : IsOriginalHJBSolution T f g Shat γ s₀ V)
    (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
      (-‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ * θ ^ 2 - γ * θ)
        ∂(gaussianPolicy T f g Shat (hjbOptimalMean T f g Shat γ V) lam t
          (xStar t) (ψStar t))) volume s T :=
  ((intervalIntegrable_artCost_optimal hV hs htraj hQ).sub
    (intervalIntegrable_const (c := lam))).congr fun t ht ↦
    (gaussianPolicy_cost_integral T f g Shat γ (hjbOptimalMean T f g Shat γ V) hlam t (xStar t)
      (ψStar t) (hQ t (Ioc_subset_Icc_self (uIoc_of_le hs.2 ▸ ht)))).symm

/-- **Exact value attainment for deterministic ART**. -/
theorem artObjective_eq_optimal {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ} {xStar : ℝ → H}
    {ψStar : ℝ → ℝ} {y : H} {φ : ℝ} (hV : IsOriginalHJBSolution T f g Shat γ s₀ V)
    (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    artObjective T f g Shat γ (fun t ↦ hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t))
        xStar ψStar s = V s y φ := by
  have heq := Dynamics.hjb_verification_eq_bolzaCost hs.2 ((hV.to_isClassicalHJBSolution).mono_left
    hs.1) ((isExploratoryTrajectory_iff.mp htraj).to_isPiecewiseAdmissibleProcess hx0 hψ0
      (intervalIntegrable_artCost_optimal hV hs htraj hQ)) (F_m := ∅) fun t ht ↦ by
      refine ⟨mem_univ _, fun θ _ ↦ ?_⟩; change -inner ℝ _ _ - _ ≤ -inner ℝ _ _ - _
      simp_rw [neg_inner_artAugmented_sub_artRunningCost
        (Icc_subset_Icc_left hs.1 (Ioo_subset_Icc_self ht.1)) hV.1.2.2.2.2 (xStar t) (ψStar t)]
      rw [hjbOptimalMean_apply]
      exact (originalHamiltonian_le_optimal T f g Shat γ (xStar t) (ψStar t) _ _ θ
        (hQ t (Ioo_subset_Icc_self ht.1))).1
  rw [bolzaCost_artAugmented_eq_neg_artObjective] at heq
  simpa only [WithLp.toLp_fst, WithLp.toLp_snd, neg_inj] using heq

/-- **Exact value attainment for ART-RL** at `μ^* = hjbOptimalMean T f g Shat γ V`. -/
theorem hjb_verification_artRl_eq_optimal {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ}
    {xStar : ℝ → H} {ψStar : ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (htraj : IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar)
    (hx0 : xStar s = y) (hψ0 : ψStar s = φ)
    (hQ : ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (xStar t) (ψStar t) ≠ 0) :
    artRlObjective T f g Shat γ lam (hjbOptimalMean T f g Shat γ V) xStar ψStar s =
      V s y φ + lam * s := by
  rw [artRlObjective_eq_mean_form T f g Shat γ hlam _ xStar ψStar hs.2 hQ,
    intervalIntegral.integral_sub (intervalIntegrable_artCost_optimal hV hs htraj hQ)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]
  have heq := artObjective_eq_optimal hV hs htraj hx0 hψ0 hQ
  rw [artObjective_apply] at heq; linarith

/-- **Optimal ART-RL value equivalence and policy attainment**: `V(s, y, φ) + lam * s` equals
`artRlValueFunction T f g Shat γ lam s y φ`, and `μ^* = hjbOptimalMean T f g Shat γ V` achieves
`artRlValueFunction`. -/
theorem thm_relationship_artRl_optimal {γ lam s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsOriginalHJBSolution T f g Shat γ s₀ V) (hlam : 0 ≤ lam) (hs : s ∈ Icc s₀ T)
    (hQ_all : ∀ (μ : ℝ → H → ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ),
      x s = y → ψ s = φ → IsExploratoryTrajectory T f g Shat μ s x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hex : ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
      IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar) :
    V s y φ + lam * s = artRlValueFunction T f g Shat γ lam s y φ ∧
      ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
        IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar ∧
        IntervalIntegrable (fun t ↦ ∫ θ : ℝ,
          (-‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ * θ ^ 2 - γ * θ)
            ∂(gaussianPolicy T f g Shat (hjbOptimalMean T f g Shat γ V) lam t
              (xStar t) (ψStar t))) volume s T ∧
        artRlObjective T f g Shat γ lam (hjbOptimalMean T f g Shat γ V) xStar ψStar s =
          artRlValueFunction T f g Shat γ lam s y φ := by
  obtain ⟨xStar, ψStar, hx0, hψ0, htraj⟩ := hex; have hQ_s := hQ_all _ xStar ψStar hx0 hψ0 htraj
  have hi := intervalIntegrable_artRlCost_optimal hV hlam hs htraj hQ_s
  have he := hjb_verification_artRl_eq_optimal hV hlam hs htraj hx0 hψ0 hQ_s
  have hv : artRlValueFunction T f g Shat γ lam s y φ = V s y φ + lam * s := by
    rw [artRlValueFunction_apply]
    exact IsGreatest.csSup_eq ⟨⟨_, xStar, ψStar, hx0, hψ0, htraj, hi, he.symm⟩,
      fun _ ⟨μ, x, ψ, hx, hψ, ht, hint, h⟩ ↦ h ▸ artRlObjective_le_of_isOriginalHJBSolution
        hV hlam hs ht hx hψ (hQ_all μ x ψ hx hψ ht) hint⟩
  exact ⟨hv.symm, xStar, ψStar, hx0, hψ0, htraj, hi, he.trans hv.symm⟩

/-- **Original ART optimality via HJB verification**: every admissible ART trajectory satisfies
`artObjective ≤ V`, and `μ^* = hjbOptimalMean` achieves `artValueFunction`. -/
theorem thm_relationship_art_optimal {γ s₀ s : ℝ} {V : ℝ → H → ℝ → ℝ} {y : H} {φ : ℝ}
    (hV : IsOriginalHJBSolution T f g Shat γ s₀ V) (hs : s ∈ Icc s₀ T)
    (hQ_all : ∀ (θ : ℝ → ℝ) (x : ℝ → H) (ψ : ℝ → ℝ),
      x s = y → ψ s = φ → IsArtTrajectory T f g Shat s θ x ψ →
      ∀ t ∈ Icc s T, eulerErrorCoeff T f g Shat (x t) (ψ t) ≠ 0)
    (hex : ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
      IsExploratoryTrajectory T f g Shat (hjbOptimalMean T f g Shat γ V) s xStar ψStar) :
    (∀ θ x ψ, x s = y → ψ s = φ → IsArtTrajectory T f g Shat s θ x ψ →
      artObjective T f g Shat γ θ x ψ s ≤ V s y φ) ∧
      V s y φ = artValueFunction T f g Shat γ s y φ ∧
      ∃ xStar ψStar, xStar s = y ∧ ψStar s = φ ∧
        IsArtTrajectory T f g Shat s
          (fun t ↦ hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) xStar ψStar ∧
        IntervalIntegrable (fun t ↦ -‖eulerErrorCoeff T f g Shat (xStar t) (ψStar t)‖ *
          hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t) ^ 2 -
          γ * hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) volume s T ∧
        artObjective T f g Shat γ
          (fun t ↦ hjbOptimalMean T f g Shat γ V t (xStar t) (ψStar t)) xStar ψStar s =
          artValueFunction T f g Shat γ s y φ := by
  obtain ⟨xStar, ψStar, hx0, hψ0, htrl⟩ := hex
  have ht_art := isExploratoryTrajectory_iff.mp htrl
  have hi := intervalIntegrable_artCost_optimal hV hs htrl (hQ_all _ xStar ψStar hx0 hψ0 ht_art)
  have he := artObjective_eq_optimal hV hs htrl hx0 hψ0 (hQ_all _ xStar ψStar hx0 hψ0 ht_art)
  have hle θ x ψ (hx : x s = y) (hψ : ψ s = φ) (ht : IsArtTrajectory T f g Shat s θ x ψ) :=
    artObjective_le_of_isOriginalHJBSolution hV hs ht hx hψ (hQ_all θ x ψ hx hψ ht)
  have hv : artValueFunction T f g Shat γ s y φ = V s y φ := (artValueFunction_apply ..).trans <|
    IsGreatest.csSup_eq ⟨⟨_, xStar, ψStar, hx0, hψ0, ht_art, hi, he.symm⟩,
      fun _ ⟨θ, x, ψ, hx, hψ, ht, _, h⟩ ↦ h ▸ hle θ x ψ hx hψ ht⟩
  exact ⟨hle, hv.symm, xStar, ψStar, hx0, hψ0, ht_art, hi, he.trans hv.symm⟩

end VerificationAndTheorem1
end Papers.arxiv_2607_02137
end
