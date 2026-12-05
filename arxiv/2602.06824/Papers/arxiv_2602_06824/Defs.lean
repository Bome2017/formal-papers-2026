/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Mohamad Fakhouri, "RanSOM:
   Second-Order Momentum with Randomized Scaling for Constrained and Unconstrained
   Optimization", arXiv:2602.06824 (v3), https://arxiv.org/abs/2602.06824v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Adapted
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions, Norms, LMOs, Assumptions, and RanSOM Trajectories

Geometry norms, dual and operator norms, Linear Minimization Oracles (LMOs) for norm balls and
compact convex sets, regularity and affine heavy-tailed noise assumptions, derived distribution
constants, and stochastic trajectory specifications for **RanSOM-E** (Algorithm 1) and
**RanSOM-B** (Algorithm 2).

## Main declarations

- **Geometry & LMOs**: `dualNorm`, `geomOpNorm`, `IsBallLmo`, `l2BallLmo`, `linfBallLmo`,
  `IsSetLmo`, `frankWolfeGapGrad`.
- **Assumptions**: `IsWellDefinedObjective`, `HasGlobalHessianBound`,
  `HasPointwiseL0L1HessianBound`, `HasLocalL0L1HessianBound`, `HasStepQuadraticBound`,
  `HasNormCompatibility`, `HasAffineHeavyTailedNoise`, `RanSomeOracleIntegrable`.
- **Derived constants**: `descentConst`, `correctionConst`, `effectiveHessSigma`,
  `effectiveHessSigmaSplit`, `effectiveHessAlpha`, `effectiveHessH`, `steinTildeCB`,
  `steinTildeCA`, `steinCDeltaRpow`, `pathSigma`, `pathAlpha`, `hessNoiseSigmaRpow`,
  `hessNoiseAlphaRpow`, `convESigmaG`, `convESigmaH`, `convELambdaG`, `convELambdaH`,
  `betaMwHat`, `betaMwsHat`, `convBSigmaG`, `convBSigmaH`.
- **Post-step filtration**: `postStepFiltration`, `postStepFiltrationSeq`.
- **Algorithm trajectories**: `RanSomeTrajectory`, `RanSombTrajectory`.

## Source correspondence

Formalizes Sections 3.3, 3.4, 4.1, and Appendix C.2 (`app:assumptions`), C.4 (`app:constants`),
C.5 (`app:hessian-noise`), C.8 (`app:error-recursion`), C.10 (`app:conv-e`), and C.11
(`app:conv-b`) of `preprint.tex` and `appendix_body.tex`
(`arXiv:2602.06824v3`):
- Algorithm 1: `IsBallLmo`, `l2BallLmo`, `linfBallLmo`,
  `RanSomeTrajectory`.
- Algorithm 2: `IsSetLmo`, `RanSombTrajectory`.
- Section 4.1: `dualNorm`, `geomOpNorm`.
- Assumption 4.1: `IsWellDefinedObjective`.
- Assumption 4.2:
  `HasPointwiseL0L1HessianBound`, `HasGlobalHessianBound` (`L₁ = 0`).
- Assumption 4.3:
  `HasNormCompatibility`.
- Assumption 4.4: `HasAffineHeavyTailedNoise`.
- Appendix C.4 & C.5–C.11: `steinTildeCB`, `steinTildeCA`,
  `steinCDeltaRpow`, `pathSigma`, `pathAlpha`, `convESigmaG`, `convESigmaH`, `convELambdaG`,
  `convELambdaH`, `betaMwHat`, `betaMwsHat`, `convBSigmaG`, `convBSigmaH`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_06824

open Filter MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Topology

/-! ### Primal, dual, and operator norms -/

section Norms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The dual norm `‖g‖_* = sup {⟪g, x⟫ : N x ≤ 1}` induced by a primal geometry seminorm `N`
on a real inner product space `E`. -/
def dualNorm (N : Seminorm ℝ E) (g : E) : ℝ :=
  sSup {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x}

/-- Definitional unfolding of `dualNorm`. -/
theorem dualNorm_def (N : Seminorm ℝ E) (g : E) :
    dualNorm N g = sSup {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x} := rfl

/-- Zero always lies in the dual-norm defining set. -/
theorem zero_mem_dualNormSet (N : Seminorm ℝ E) (g : E) :
    (0 : ℝ) ∈ {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x} :=
  ⟨0, by simp, by simp⟩

/-- The dual-norm defining set is nonempty. -/
theorem nonempty_dualNormSet (N : Seminorm ℝ E) (g : E) :
    {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x}.Nonempty :=
  ⟨0, zero_mem_dualNormSet N g⟩

/-- If `⟪g, x⟫ ≤ C` whenever `N x ≤ 1`, then `dualNorm N g ≤ C`. -/
theorem dualNorm_le_of_forall {N : Seminorm ℝ E} {g : E} {C : ℝ}
    (h : ∀ x : E, N x ≤ 1 → inner ℝ g x ≤ C) : dualNorm N g ≤ C := by
  refine csSup_le (nonempty_dualNormSet N g) ?_
  rintro r ⟨x, hx, rfl⟩
  exact h x hx

/-- The dual norm is nonnegative when the defining set is bounded above. -/
theorem dualNorm_nonneg {N : Seminorm ℝ E} {g : E}
    (hbdd : BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x}) :
    0 ≤ dualNorm N g :=
  le_csSup hbdd (zero_mem_dualNormSet N g)

/-- Fundamental duality pairing bound `⟪g, x⟫ ≤ dualNorm N g * N x` for a non-degenerate norm
`N` when the dual-norm set is bounded above. -/
theorem inner_le_dualNorm_mul {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {g x : E} (hbdd : BddAbove {r : ℝ | ∃ y : E, N y ≤ 1 ∧ r = inner ℝ g y}) :
    inner ℝ g x ≤ dualNorm N g * N x := by
  by_cases hx : N x = 0
  · rw [hN x hx, inner_zero_right]; simp
  · have hxpos : 0 < N x := lt_of_le_of_ne (apply_nonneg N x) (Ne.symm hx)
    have hunit : N ((N x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hxpos.le), inv_mul_cancel₀ hx]
    have hle : inner ℝ g ((N x)⁻¹ • x) ≤ dualNorm N g :=
      le_csSup hbdd ⟨(N x)⁻¹ • x, hunit, rfl⟩
    rw [inner_smul_right] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hxpos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hx, one_mul, mul_comm] at hmul

/-- Two-sided duality pairing bound `|⟪g, x⟫| ≤ dualNorm N g * N x`. -/
theorem abs_inner_le_dualNorm_mul {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {g x : E} (hbdd : BddAbove {r : ℝ | ∃ y : E, N y ≤ 1 ∧ r = inner ℝ g y}) :
    |inner ℝ g x| ≤ dualNorm N g * N x := by
  rw [abs_le]
  refine ⟨?_, inner_le_dualNorm_mul hN hbdd⟩
  have hneg : inner ℝ g (-x) ≤ dualNorm N g * N (-x) := inner_le_dualNorm_mul hN hbdd
  rw [inner_neg_right, map_neg_eq_map] at hneg
  linarith

/-- Triangle inequality for `dualNorm`. -/
theorem dualNorm_add_le {N : Seminorm ℝ E} {g₁ g₂ : E}
    (hbdd₁ : BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g₁ x})
    (hbdd₂ : BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g₂ x}) :
    dualNorm N (g₁ + g₂) ≤ dualNorm N g₁ + dualNorm N g₂ := by
  refine dualNorm_le_of_forall ?_
  intro x hx
  rw [inner_add_left]
  exact add_le_add (le_csSup hbdd₁ ⟨x, hx, rfl⟩) (le_csSup hbdd₂ ⟨x, hx, rfl⟩)

/-- Negation invariance of `dualNorm`. -/
theorem dualNorm_neg (N : Seminorm ℝ E) (g : E) :
    dualNorm N (-g) = dualNorm N g := by
  simp only [dualNorm_def]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, by simpa using hx, ?_⟩
    simp
  · rintro ⟨x, hx, rfl⟩
    refine ⟨-x, by simpa using hx, ?_⟩
    simp

/-- Reverse triangle inequality `dualNorm N g₁ - dualNorm N g₂ ≤ dualNorm N (g₁ - g₂)`. -/
theorem sub_dualNorm_le {N : Seminorm ℝ E} {g₁ g₂ : E}
    (hbdd₂ : BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g₂ x})
    (hbdd₁₂ : BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ (g₁ - g₂) x}) :
    dualNorm N g₁ - dualNorm N g₂ ≤ dualNorm N (g₁ - g₂) := by
  have h := dualNorm_add_le hbdd₁₂ hbdd₂
  rw [sub_add_cancel] at h
  linarith

/-- Norm compatibility `κ⁻¹ ‖u‖_2 ≤ ‖u‖_* ≤ κ ‖u‖_2` (equivalently `‖u‖_* ≤ κ ‖u‖_2` and
`N(x) ≤ κ ‖x‖_2`) with `1 ≤ κ` and bounded dual-norm defining sets (Assumption 4.3, labeled
"Assumption 4.4" in Appendix A.2; strengthened to two-sided compatibility). -/
def HasNormCompatibility (N : Seminorm ℝ E) (κ : ℝ) : Prop :=
  1 ≤ κ ∧
    (∀ g : E, BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x}) ∧
    (∀ u : E, dualNorm N u ≤ κ * ‖u‖) ∧
    (∀ x : E, N x ≤ κ * ‖x‖)

/-- Projection of `HasNormCompatibility` to `1 ≤ κ`. -/
theorem HasNormCompatibility.one_le {N : Seminorm ℝ E} {κ : ℝ}
    (hκ : HasNormCompatibility N κ) : 1 ≤ κ := hκ.1

/-- Projection of `HasNormCompatibility` to boundedness of dual-norm defining sets. -/
theorem HasNormCompatibility.bddAbove {N : Seminorm ℝ E} {κ : ℝ}
    (hκ : HasNormCompatibility N κ) (g : E) :
    BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ g x} := hκ.2.1 g

/-- Projection of `HasNormCompatibility` to `dualNorm N u ≤ κ * ‖u‖`. -/
theorem HasNormCompatibility.dualNorm_le {N : Seminorm ℝ E} {κ : ℝ}
    (hκ : HasNormCompatibility N κ) (u : E) : dualNorm N u ≤ κ * ‖u‖ := hκ.2.2.1 u

/-- Projection of `HasNormCompatibility` to `N x ≤ κ * ‖x‖`. -/
theorem HasNormCompatibility.apply_le_mul {N : Seminorm ℝ E} {κ : ℝ}
    (hκ : HasNormCompatibility N κ) (x : E) : N x ≤ κ * ‖x‖ := hκ.2.2.2 x

/-- Primal norm coercivity `‖x‖ ≤ κ * N x` deduced from dual norm compatibility. -/
theorem HasNormCompatibility.norm_le_mul {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {κ : ℝ} (hκ : HasNormCompatibility N κ) (x : E) : ‖x‖ ≤ κ * N x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hsq : ‖x‖ ^ 2 ≤ (κ * N x) * ‖x‖ := by
      calc
        ‖x‖ ^ 2 = inner ℝ x x := by rw [real_inner_self_eq_norm_sq]
        _ ≤ dualNorm N x * N x := inner_le_dualNorm_mul hN (hκ.bddAbove x)
        _ ≤ (κ * ‖x‖) * N x :=
          mul_le_mul_of_nonneg_right (hκ.dualNorm_le x) (apply_nonneg N x)
        _ = (κ * N x) * ‖x‖ := by ring
    nlinarith

/-- Dual norm coercivity `‖v‖ ≤ κ * dualNorm N v` deduced from `N x ≤ κ * ‖x‖`. -/
theorem HasNormCompatibility.norm_le_mul_dualNorm {N : Seminorm ℝ E} {κ : ℝ}
    (hκ : HasNormCompatibility N κ) (v : E) : ‖v‖ ≤ κ * dualNorm N v := by
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ.one_le
  by_cases hv : v = 0
  · subst hv
    simpa using mul_nonneg hκ0 (dualNorm_nonneg (hκ.bddAbove 0))
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hκpos : 0 < κ := zero_lt_one.trans_le hκ.one_le
    set c : ℝ := κ * ‖v‖
    have hcpos : 0 < c := mul_pos hκpos hvpos
    have hunit : N (c⁻¹ • v) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hcpos.le)]
      calc
        c⁻¹ * N v ≤ c⁻¹ * (κ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (hκ.apply_le_mul v) (inv_nonneg.2 hcpos.le)
        _ = 1 := inv_mul_cancel₀ hcpos.ne'
    have hle : inner ℝ v (c⁻¹ • v) ≤ dualNorm N v :=
      le_csSup (hκ.bddAbove v) ⟨c⁻¹ • v, hunit, rfl⟩
    rw [inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hcpos.le
    have hlhs : c * (c⁻¹ * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
    rw [hlhs] at hmul
    have hrhs : c * dualNorm N v = (κ * dualNorm N v) * ‖v‖ := by
      dsimp [c]; ring
    rw [hrhs] at hmul
    nlinarith

/-- For the Hilbert norm `normSeminorm ℝ E`, `dualNorm` equals `‖g‖`. -/
theorem dualNorm_normSeminorm (g : E) :
    dualNorm (normSeminorm ℝ E) g = ‖g‖ := by
  refine le_antisymm (dualNorm_le_of_forall fun x hx ↦ ?_) ?_
  · calc
      inner ℝ g x ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg g)
      _ = ‖g‖ := mul_one _
  · by_cases hg : g = 0
    · subst hg
      simpa using dualNorm_nonneg (⟨0, by rintro r ⟨x, _, rfl⟩; simp⟩)
    · have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
      have hbdd : BddAbove {r : ℝ | ∃ x : E, normSeminorm ℝ E x ≤ 1 ∧ r = inner ℝ g x} := by
        refine ⟨‖g‖, ?_⟩
        rintro r ⟨x, hx, rfl⟩
        calc
          inner ℝ g x ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
          _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg g)
          _ = ‖g‖ := mul_one _
      have hunit : normSeminorm ℝ E ((‖g‖)⁻¹ • g) ≤ 1 := by
        simp [norm_smul, inv_mul_cancel₀ hgpos.ne']
      have hle : inner ℝ g ((‖g‖)⁻¹ • g) ≤ dualNorm (normSeminorm ℝ E) g :=
        le_csSup hbdd ⟨(‖g‖)⁻¹ • g, hunit, rfl⟩
      rw [inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hgpos.ne', one_mul] at hle
      exact hle

/-- The Hilbert norm satisfies `HasNormCompatibility` with constant `κ = 1`. -/
theorem hasNormCompatibility_normSeminorm :
    HasNormCompatibility (normSeminorm ℝ E) 1 := by
  refine ⟨le_rfl, fun g ↦ ⟨‖g‖, ?_⟩, fun u ↦ ?_, fun x ↦ ?_⟩
  · rintro r ⟨x, hx, rfl⟩
    calc
      inner ℝ g x ≤ ‖g‖ * ‖x‖ := real_inner_le_norm g x
      _ ≤ ‖g‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg g)
      _ = ‖g‖ := mul_one _
  · rw [dualNorm_normSeminorm, one_mul]
  · simp

/-- The operator norm `‖H‖_{op} = sup {⟪H u, v⟫ : N u ≤ 1, N v ≤ 1}` induced by `N`
(Section 4.1). -/
def geomOpNorm (N : Seminorm ℝ E) (H : E →L[ℝ] E) : ℝ :=
  sSup {r : ℝ | ∃ u v : E, N u ≤ 1 ∧ N v ≤ 1 ∧ r = inner ℝ (H u) v}

/-- Definitional unfolding of `geomOpNorm`. -/
theorem geomOpNorm_def (N : Seminorm ℝ E) (H : E →L[ℝ] E) :
    geomOpNorm N H = sSup {r : ℝ | ∃ u v : E, N u ≤ 1 ∧ N v ≤ 1 ∧ r = inner ℝ (H u) v} := rfl

/-- Boundedness of the operator-norm defining set under `HasNormCompatibility`. -/
theorem HasNormCompatibility.bddAbove_geomOpNormSet {N : Seminorm ℝ E}
    (hN : ∀ x : E, N x = 0 → x = 0) {κ : ℝ} (hκ : HasNormCompatibility N κ)
    (H : E →L[ℝ] E) :
    BddAbove {r : ℝ | ∃ u v : E, N u ≤ 1 ∧ N v ≤ 1 ∧ r = inner ℝ (H u) v} := by
  refine ⟨‖H‖ * κ ^ 2, ?_⟩
  rintro r ⟨u, v, hu, hv, rfl⟩
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ.1
  have hu' : ‖u‖ ≤ κ :=
    (hκ.norm_le_mul hN u).trans (by simpa using mul_le_mul_of_nonneg_left hu hκ0)
  have hv' : ‖v‖ ≤ κ :=
    (hκ.norm_le_mul hN v).trans (by simpa using mul_le_mul_of_nonneg_left hv hκ0)
  calc
    inner ℝ (H u) v ≤ ‖H u‖ * ‖v‖ := real_inner_le_norm (H u) v
    _ ≤ (‖H‖ * ‖u‖) * ‖v‖ := mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg v)
    _ ≤ (‖H‖ * κ) * κ := mul_le_mul (mul_le_mul_of_nonneg_left hu' (norm_nonneg H)) hv'
      (norm_nonneg v) (mul_nonneg (norm_nonneg H) hκ0)
    _ = ‖H‖ * κ ^ 2 := by ring

/-- Dual-norm operator bound `dualNorm N (H u) ≤ geomOpNorm N H * N u`. -/
theorem dualNorm_apply_le_geomOpNorm {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {κ : ℝ} (hκ : HasNormCompatibility N κ) (H : E →L[ℝ] E) (u : E) :
    dualNorm N (H u) ≤ geomOpNorm N H * N u := by
  have hbddH := hκ.bddAbove_geomOpNormSet hN H
  have hHnonneg : 0 ≤ geomOpNorm N H := le_csSup hbddH ⟨0, 0, by simp, by simp, by simp⟩
  by_cases hu : N u = 0
  · rw [hN u hu, map_zero, map_zero, mul_zero]
    exact dualNorm_le_of_forall fun _ _ ↦ by simp
  · have hupos : 0 < N u := lt_of_le_of_ne (apply_nonneg N u) (Ne.symm hu)
    have hunit : N ((N u)⁻¹ • u) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hupos.le), inv_mul_cancel₀ hu]
    refine dualNorm_le_of_forall fun v hv ↦ ?_
    have hle : inner ℝ (H ((N u)⁻¹ • u)) v ≤ geomOpNorm N H :=
      le_csSup hbddH ⟨(N u)⁻¹ • u, v, hunit, hv, rfl⟩
    rw [map_smul, inner_smul_left, RCLike.conj_to_real] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hupos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hu, one_mul, mul_comm] at hmul

/-- Supremum-of-dual-norm characterization of the geometric operator norm:
`geomOpNorm N H = sup {dualNorm N (H u) : N u ≤ 1}` (Section 4.1, eq. 319). -/
theorem geomOpNorm_eq_sSup_dualNorm {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {κ : ℝ} (hκ : HasNormCompatibility N κ) (H : E →L[ℝ] E) :
    geomOpNorm N H = sSup {r : ℝ | ∃ u : E, N u ≤ 1 ∧ r = dualNorm N (H u)} := by
  have hbddH := hκ.bddAbove_geomOpNormSet hN H
  have hne : {r : ℝ | ∃ u : E, N u ≤ 1 ∧ r = dualNorm N (H u)}.Nonempty :=
    ⟨dualNorm N (H 0), 0, by simp, rfl⟩
  have hbddD : BddAbove {r : ℝ | ∃ u : E, N u ≤ 1 ∧ r = dualNorm N (H u)} := by
    refine ⟨geomOpNorm N H, ?_⟩
    rintro r ⟨u, hu, rfl⟩
    calc
      dualNorm N (H u) ≤ geomOpNorm N H * N u := dualNorm_apply_le_geomOpNorm hN hκ H u
      _ ≤ geomOpNorm N H * 1 :=
        mul_le_mul_of_nonneg_left hu (le_csSup hbddH ⟨0, 0, by simp, by simp, by simp⟩)
      _ = geomOpNorm N H := mul_one _
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine csSup_le ⟨0, 0, 0, by simp, by simp, by simp⟩ ?_
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact (le_csSup (hκ.bddAbove (H u)) ⟨v, hv, rfl⟩).trans
      (le_csSup hbddD ⟨u, hu, rfl⟩)
  · rintro r ⟨u, hu, rfl⟩
    calc
      dualNorm N (H u) ≤ geomOpNorm N H * N u := dualNorm_apply_le_geomOpNorm hN hκ H u
      _ ≤ geomOpNorm N H * 1 :=
        mul_le_mul_of_nonneg_left hu (le_csSup hbddH ⟨0, 0, by simp, by simp, by simp⟩)
      _ = geomOpNorm N H := mul_one _

end Norms

/-! ### Linear Minimization Oracles (LMOs) -/

section LMOs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unconstrained norm-ball LMO optimality condition (Algorithm 1, line 5):
`N d ≤ ρ` and `⟪m, d⟫ = -ρ * dualNorm N m`. -/
def IsBallLmo (N : Seminorm ℝ E) (ρ : ℝ) (m d : E) : Prop :=
  N d ≤ ρ ∧ inner ℝ m d = -ρ * dualNorm N m

/-- Equivalence between `IsBallLmo N ρ m d` and `argmin_{N v ≤ ρ} ⟪m, v⟫`
(Algorithm 1, line 5) for a non-degenerate norm `N` with bounded dual-norm set and `0 ≤ ρ`. -/
theorem isBallLmo_iff_argmin {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {m d : E}
    (hbdd : BddAbove {r : ℝ | ∃ x : E, N x ≤ 1 ∧ r = inner ℝ m x}) :
    IsBallLmo N ρ m d ↔ N d ≤ ρ ∧ ∀ v : E, N v ≤ ρ → inner ℝ m d ≤ inner ℝ m v := by
  constructor
  · rintro ⟨hd, hinner⟩
    refine ⟨hd, fun v hv ↦ ?_⟩
    have hle : inner ℝ m (-v) ≤ dualNorm N m * N (-v) := inner_le_dualNorm_mul hN hbdd
    rw [inner_neg_right, map_neg_eq_map] at hle
    have hmul : dualNorm N m * N v ≤ dualNorm N m * ρ :=
      mul_le_mul_of_nonneg_left hv (dualNorm_nonneg hbdd)
    linarith
  · rintro ⟨hd, hmin⟩
    refine ⟨hd, le_antisymm ?_ ?_⟩
    · by_cases hρ0 : ρ = 0
      · subst hρ0
        have hd0 : d = 0 := hN d (le_antisymm hd (apply_nonneg N d))
        simp [hd0]
      · have hρpos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
        have hdual_le : dualNorm N m ≤ -(inner ℝ m d) / ρ := by
          refine dualNorm_le_of_forall fun x hx ↦ ?_
          have hnx : N (-(ρ • x)) ≤ ρ := by
            rw [map_neg_eq_map, map_smul_eq_mul, Real.norm_of_nonneg hρ]
            simpa using mul_le_mul_of_nonneg_left hx hρ
          have hm := hmin (-(ρ • x)) hnx
          rw [inner_neg_right, inner_smul_right] at hm
          rw [le_div_iff₀ hρpos]
          linarith
        have hmul := mul_le_mul_of_nonneg_left hdual_le hρ
        rw [mul_div_cancel₀ _ hρpos.ne'] at hmul
        linarith
    · have hle : inner ℝ m (-d) ≤ dualNorm N m * N (-d) := inner_le_dualNorm_mul hN hbdd
      rw [inner_neg_right, map_neg_eq_map] at hle
      have hmul : dualNorm N m * N d ≤ dualNorm N m * ρ :=
        mul_le_mul_of_nonneg_left hd (dualNorm_nonneg hbdd)
      linarith

/-- Key descent alignment lemma for ball LMOs (proof of Lemma C.1, line 784):
if `d` solves the `N`-ball LMO for `m = g + e`, then
`⟪g, d⟫ ≤ -ρ * dualNorm N g + 2 * ρ * dualNorm N e`. -/
theorem IsBallLmo.inner_true_grad_le {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {κ : ℝ} (hκ : HasNormCompatibility N κ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {g e m d : E} (hm : m = g + e) (hlmo : IsBallLmo N ρ m d) :
    inner ℝ g d ≤ -ρ * dualNorm N g + 2 * ρ * dualNorm N e := by
  have he : inner ℝ (-e) d ≤ dualNorm N (-e) * N d :=
    inner_le_dualNorm_mul hN (hκ.bddAbove (-e))
  rw [inner_neg_left, dualNorm_neg] at he
  have hsub : dualNorm N g - dualNorm N e ≤ dualNorm N m := by
    have h := sub_dualNorm_le (g₁ := g) (g₂ := -e) (hκ.bddAbove (-e))
      (by simpa [sub_neg_eq_add, ← hm] using hκ.bddAbove m)
    simpa [dualNorm_neg, sub_neg_eq_add, ← hm] using h
  have h1 : inner ℝ g d = inner ℝ m d - inner ℝ e d := by
    rw [hm, inner_add_left]; ring
  have h2 : ρ * (dualNorm N g - dualNorm N e) ≤ ρ * dualNorm N m :=
    mul_le_mul_of_nonneg_left hsub hρ
  have h3 : dualNorm N e * N d ≤ dualNorm N e * ρ :=
    mul_le_mul_of_nonneg_left hlmo.1 (dualNorm_nonneg (hκ.bddAbove e))
  linarith [hlmo.2]

/-- Explicit `L₂`-ball LMO direction `d = -(ρ / ‖m‖) • m` (Algorithm 1, line 6: Normalized SGD). -/
def l2BallLmo (ρ : ℝ) (m : E) : E := by
  classical
  exact if m = 0 then 0 else -(ρ / ‖m‖) • m

/-- Definitional unfolding of `l2BallLmo`. -/
theorem l2BallLmo_def (ρ : ℝ) (m : E) :
    l2BallLmo ρ m =
      @ite E (m = 0) (Classical.propDecidable (m = 0)) 0 (-(ρ / ‖m‖) • m) := rfl

/-- Evaluation of `l2BallLmo ρ m` at a nonzero vector `m`. -/
@[simp]
theorem l2BallLmo_of_ne_zero {ρ : ℝ} {m : E} (hm : m ≠ 0) :
    l2BallLmo ρ m = -(ρ / ‖m‖) • m := by
  classical
  exact ite_eq_right hm

/-- Verification that `l2BallLmo ρ m` solves the Euclidean ball LMO for `0 ≤ ρ`. -/
theorem isBallLmo_l2BallLmo {ρ : ℝ} (hρ : 0 ≤ ρ) (m : E) :
    IsBallLmo (normSeminorm ℝ E) ρ m (l2BallLmo ρ m) := by
  unfold IsBallLmo l2BallLmo
  rw [dualNorm_normSeminorm]
  split_ifs with hm
  · subst hm; simp [hρ]
  · have hmpos : 0 < ‖m‖ := norm_pos_iff.2 hm
    refine ⟨?_, ?_⟩
    · change ‖-(ρ / ‖m‖) • m‖ ≤ ρ
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hρ hmpos.le),
        div_mul_cancel₀ ρ hmpos.ne']
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, sq]
      field_simp [hmpos.ne']

/-- Explicit `L∞`-ball LMO direction `d_i = -ρ * sign(m_i)` on `EuclideanSpace ℝ (Fin d)`
(Algorithm 1, line 7: SignSGD). -/
def linfBallLmo {n : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if 0 ≤ m.ofLp i then -ρ else ρ

/-- Coordinatewise evaluation of `linfBallLmo`. -/
@[simp]
theorem linfBallLmo_apply {n : ℕ} (ρ : ℝ) (m : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (linfBallLmo ρ m).ofLp i = if 0 ≤ m.ofLp i then -ρ else ρ := rfl

/-- Constrained set LMO optimality condition (Algorithm 2, line 5):
`v ∈ C` and `⟪m, v⟫ ≤ ⟪m, z⟫` for all `z ∈ C`. -/
def IsSetLmo (C : Set E) (m v : E) : Prop :=
  v ∈ C ∧ ∀ z ∈ C, inner ℝ m v ≤ inner ℝ m z

/-- Frank–Wolfe gap of `gradient f` over `C` at `x` via `TauCeti.frankWolfeGap`
(Section 4.4 / Appendix D.2). -/
def frankWolfeGapGrad [CompleteSpace E] (C : Set E) (f : E → ℝ) (x : E) : ℝ :=
  TauCeti.frankWolfeGap C (fun z ↦ (innerSL ℝ (gradient f z)).toLinearMap) x

/-- Definitional unfolding of `frankWolfeGapGrad`. -/
theorem frankWolfeGapGrad_def [CompleteSpace E] (C : Set E) (f : E → ℝ) (x : E) :
    frankWolfeGapGrad C f x =
      sSup ((fun s : E ↦ inner ℝ (gradient f x) (x - s)) '' C) := by
  simp [frankWolfeGapGrad, TauCeti.frankWolfeGap_def]

/-- Boundedness of the Frank–Wolfe gap defining image on a set `C` of bounded `N`-diameter. -/
theorem bddAbove_frankWolfeGapGrad_image [CompleteSpace E] {N : Seminorm ℝ E}
    (hN : ∀ x : E, N x = 0 → x = 0) {κ D : ℝ} (hκ : HasNormCompatibility N κ)
    {C : Set E} (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D) (f : E → ℝ) {x : E} (hx : x ∈ C) :
    BddAbove ((fun s : E ↦ (innerSL ℝ (gradient f x)).toLinearMap (x - s)) '' C) := by
  refine ⟨dualNorm N (gradient f x) * D, ?_⟩
  rintro r ⟨s, hs, rfl⟩
  change inner ℝ (gradient f x) (x - s) ≤ dualNorm N (gradient f x) * D
  exact (inner_le_dualNorm_mul hN (hκ.bddAbove (gradient f x))).trans
    (mul_le_mul_of_nonneg_left (hdiam x hx s hs) (dualNorm_nonneg (hκ.bddAbove _)))

/-- Nonnegativity of `frankWolfeGapGrad C f x` when `x ∈ C` and `C` has bounded `N`-diameter. -/
theorem frankWolfeGapGrad_nonneg [CompleteSpace E] {N : Seminorm ℝ E}
    (hN : ∀ x : E, N x = 0 → x = 0) {κ D : ℝ} (hκ : HasNormCompatibility N κ)
    {C : Set E} (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D) (f : E → ℝ) {x : E} (hx : x ∈ C) :
    0 ≤ frankWolfeGapGrad C f x :=
  TauCeti.frankWolfeGap_nonneg hx (bddAbove_frankWolfeGapGrad_image hN hκ hdiam f hx)

/-- Key descent alignment lemma for constrained set LMOs (proof of Lemma D.3, lines 1008–1015):
if `v` solves the LMO over `C` for `m = g + e`, `x ∈ C`, and `vStar ∈ C`, then
`⟪g, v - x⟫ ≤ -⟪g, x - vStar⟫ + dualNorm N e * N (vStar - v)`. -/
theorem IsSetLmo.inner_true_grad_sub_le {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {κ : ℝ} (hκ : HasNormCompatibility N κ) {C : Set E} {g e m x v vStar : E}
    (hm : m = g + e) (hlmo : IsSetLmo C m v) (hvStar : vStar ∈ C) :
    inner ℝ g (v - x) ≤ -inner ℝ g (x - vStar) + dualNorm N e * N (vStar - v) := by
  have he : inner ℝ e (vStar - v) ≤ dualNorm N e * N (vStar - v) :=
    inner_le_dualNorm_mul hN (hκ.bddAbove e)
  have hm_le : inner ℝ m v ≤ inner ℝ m vStar := hlmo.2 vStar hvStar
  have h1 : inner ℝ g (v - x) =
      inner ℝ g (vStar - x) + (inner ℝ m v - inner ℝ m vStar) + inner ℝ e (vStar - v) := by
    rw [hm, inner_add_left, inner_add_left, inner_sub_right, inner_sub_right, inner_sub_right]
    ring
  have h2 : inner ℝ g (vStar - x) = -inner ℝ g (x - vStar) := by
    rw [inner_sub_right, inner_sub_right]; ring
  linarith

/-- Constrained LMO descent alignment directly in terms of the canonical `frankWolfeGapGrad`
(Lemma 4.8 / D.3, lines 1008–1015):
if `v` solves the LMO over `C` for `m`, `x ∈ C`, and `C` has `N`-diameter `≤ D`, then
`⟪∇f(x), v - x⟫ ≤ -frankWolfeGapGrad C f x + dualNorm N (m - ∇f(x)) * D`. -/
theorem IsSetLmo.inner_true_grad_sub_le_frankWolfeGapGrad [CompleteSpace E]
    {N : Seminorm ℝ E} (hN : ∀ x : E, N x = 0 → x = 0)
    {κ D : ℝ} (hκ : HasNormCompatibility N κ) {C : Set E}
    (hdiam : ∀ y ∈ C, ∀ z ∈ C, N (y - z) ≤ D) {f : E → ℝ} {m x v : E}
    (hx : x ∈ C) (hlmo : IsSetLmo C m v) :
    inner ℝ (gradient f x) (v - x) ≤
      -frankWolfeGapGrad C f x + dualNorm N (m - gradient f x) * D := by
  have hbdd := bddAbove_frankWolfeGapGrad_image hN hκ hdiam f hx
  have hgap_le : frankWolfeGapGrad C f x ≤
      -inner ℝ (gradient f x) (v - x) + dualNorm N (m - gradient f x) * D := by
    rw [frankWolfeGapGrad, TauCeti.frankWolfeGap_le_iff ⟨x, hx⟩ hbdd]
    intro vStar hvStar
    have hstep := hlmo.inner_true_grad_sub_le hN hκ (x := x)
      (show m = gradient f x + (m - gradient f x) by abel) hvStar
    have hdiam_le : dualNorm N (m - gradient f x) * N (vStar - v) ≤
        dualNorm N (m - gradient f x) * D :=
      mul_le_mul_of_nonneg_left (hdiam vStar hvStar v hlmo.1) (dualNorm_nonneg (hκ.bddAbove _))
    change inner ℝ (gradient f x) (x - vStar) ≤ _
    linarith
  linarith

end LMOs

/-! ### Objective regularity, noise assumptions, and derived constants -/

section AssumptionsAndConstants

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Assumption 4.1: `f` is bounded below by `fStar`. -/
def IsWellDefinedObjective (f : E → ℝ) (fStar : ℝ) : Prop :=
  ∀ x : E, fStar ≤ f x

/-- Global `L₀`-smoothness of the Hessian operator norm (main-paper setting `L₁ = 0`). -/
def HasGlobalHessianBound [CompleteSpace E] (N : Seminorm ℝ E) (L₀ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ ContDiff ℝ 2 f ∧ ∀ x : E, geomOpNorm N (fderiv ℝ (gradient f) x) ≤ L₀

/-- Pointwise `(L₀, L₁)` geometric smoothness of the Hessian operator norm (Assumption 4.2, and
Appendix C.2 Assumption `\label{ass:app:smooth}`). -/
def HasPointwiseL0L1HessianBound [CompleteSpace E] (N : Seminorm ℝ E) (L₀ L₁ : ℝ)
    (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContDiff ℝ 2 f ∧
    ∀ x : E, geomOpNorm N (fderiv ℝ (gradient f) x) ≤ L₀ + L₁ * dualNorm N (gradient f x)

/-- Projection of `HasPointwiseL0L1HessianBound` to `0 ≤ L₀`. -/
theorem HasPointwiseL0L1HessianBound.L0_nonneg [CompleteSpace E] {N : Seminorm ℝ E}
    {L₀ L₁ : ℝ} {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) : 0 ≤ L₀ :=
  hf.1

/-- Projection of `HasPointwiseL0L1HessianBound` to `0 ≤ L₁`. -/
theorem HasPointwiseL0L1HessianBound.L1_nonneg [CompleteSpace E] {N : Seminorm ℝ E}
    {L₀ L₁ : ℝ} {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) : 0 ≤ L₁ :=
  hf.2.1

/-- Projection of `HasPointwiseL0L1HessianBound` to `ContDiff ℝ 2 f`. -/
theorem HasPointwiseL0L1HessianBound.contDiff [CompleteSpace E] {N : Seminorm ℝ E}
    {L₀ L₁ : ℝ} {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) : ContDiff ℝ 2 f :=
  hf.2.2.1

/-- Projection of `HasPointwiseL0L1HessianBound` to the pointwise operator-norm bound. -/
theorem HasPointwiseL0L1HessianBound.hessian_le [CompleteSpace E] {N : Seminorm ℝ E}
    {L₀ L₁ : ℝ} {f : E → ℝ} (hf : HasPointwiseL0L1HessianBound N L₀ L₁ f) (x : E) :
    geomOpNorm N (fderiv ℝ (gradient f) x) ≤ L₀ + L₁ * dualNorm N (gradient f x) :=
  hf.2.2.2 x

/-- Equivalence between `HasGlobalHessianBound N L₀ f` and `HasPointwiseL0L1HessianBound N L₀ 0 f`
(Section 4.1, `L₁ = 0`). -/
theorem hasGlobalHessianBound_iff_pointwise [CompleteSpace E] (N : Seminorm ℝ E) (L₀ : ℝ)
    (f : E → ℝ) :
    HasGlobalHessianBound N L₀ f ↔ HasPointwiseL0L1HessianBound N L₀ 0 f := by
  simp [HasGlobalHessianBound, HasPointwiseL0L1HessianBound]

/-- Local `(L₀, L₁)` geometric smoothness of the Hessian operator norm (stronger neighborhood
variant). -/
def HasLocalL0L1HessianBound [CompleteSpace E] (N : Seminorm ℝ E) (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContDiff ℝ 2 f ∧
    ∀ x y : E, L₁ * N (x - y) ≤ 1 →
      geomOpNorm N (fderiv ℝ (gradient f) y) ≤ L₀ + L₁ * dualNorm N (gradient f x)

/-- Quadratic descent upper bound along step `y - x` with local modulus `L₀ + L₁ ‖∇f(x)‖_*`. -/
def HasStepQuadraticBound [CompleteSpace E] (N : Seminorm ℝ E) (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧
    ∀ x y : E,
      f y ≤ f x + inner ℝ (gradient f x) (y - x) +
        (L₀ + L₁ * dualNorm N (gradient f x)) / 2 * N (y - x) ^ 2

/-- Post-step σ-algebra `ℋ_t = ℱ_t ⊔ σ(s_t)` generated by the history up to step `t` together with
the randomized step size `s_t` (Appendix C.1). -/
abbrev postStepFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (s : ℕ → Ω → ℝ) (t : ℕ) : MeasurableSpace Ω :=
  ℱ t ⊔ MeasurableSpace.comap (s t) inferInstance

/-- `ℱ t` is contained in `postStepFiltration ℱ s t`. -/
theorem le_postStepFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (s : ℕ → Ω → ℝ) (t : ℕ) :
    ℱ t ≤ postStepFiltration ℱ s t :=
  le_sup_left

/-- `postStepFiltration ℱ s t ≤ ℱ (t + 1)` whenever `s t` is `ℱ (t + 1)`-measurable. -/
theorem postStepFiltration_le_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (s : ℕ → Ω → ℝ) (t : ℕ)
    (hs : Measurable[ℱ (t + 1)] (s t)) :
    postStepFiltration ℱ s t ≤ ℱ (t + 1) :=
  sup_le (ℱ.mono (Nat.le_succ t)) hs.comap_le

/-- `postStepFiltration ℱ s t ≤ mΩ` whenever `s t` is `ℱ (t + 1)`-measurable. -/
theorem postStepFiltration_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (s : ℕ → Ω → ℝ) (t : ℕ)
    (hs : Measurable[ℱ (t + 1)] (s t)) :
    postStepFiltration ℱ s t ≤ mΩ :=
  (postStepFiltration_le_succ ℱ s t hs).trans (ℱ.le (t + 1))

/-- Post-step filtration `t ↦ ℱ t ⊔ σ(s t)` viewed as a `Filtration ℕ mΩ` when `s t` is
`ℱ (t + 1)`-measurable. -/
def postStepFiltrationSeq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (s : ℕ → Ω → ℝ) (hs : ∀ t, Measurable[ℱ (t + 1)] (s t)) :
    Filtration ℕ mΩ where
  seq := postStepFiltration ℱ s
  mono' i j hij := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact (postStepFiltration_le_succ ℱ s i (hs i)).trans
        ((ℱ.mono (Nat.succ_le_of_lt hlt)).trans (le_postStepFiltration ℱ s j))
  le' t := postStepFiltration_le ℱ s t (hs t)

/-- Definitional unfolding lemma for `postStepFiltrationSeq`. -/
@[simp]
theorem postStepFiltrationSeq_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (s : ℕ → Ω → ℝ) (hs : ∀ t, Measurable[ℱ (t + 1)] (s t))
    (t : ℕ) :
    postStepFiltrationSeq ℱ s hs t = postStepFiltration ℱ s t := rfl

/-- Assumption 4.4 (`\label{ass:noise}`, Appendix `\label{ass:app:noise}`): unbiased mini-batch
(`B ≥ 1`) stochastic gradient and HVP oracles conditioned on the intermediate σ-algebra
`ℋ_t = ℱ_t ⊔ σ(s_t)` (equivalently conditioned on `(ℱ_t, x_{t+1}, d_t)`), with affine
`(p, q)`-th central moment bounds (`1 < p ≤ 2`, `1 < q ≤ 2`) and `N(d_t)^q` HVP scaling. -/
structure HasAffineHeavyTailedNoise [CompleteSpace E]
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (N : Seminorm ℝ E) (f : E → ℝ)
    (p q σg αg σh αh : ℝ) (B : ℕ) (s : ℕ → Ω → ℝ)
    (x : ℕ → Ω → E) (d : ℕ → Ω → E)
    (gBar : ℕ → Ω → E) (hBar : ℕ → Ω → E) : Prop where
  batch_pos : 1 ≤ B
  p_gt_one : 1 < p
  p_le_two : p ≤ 2
  q_gt_one : 1 < q
  q_le_two : q ≤ 2
  σg_nonneg : 0 ≤ σg
  αg_nonneg : 0 ≤ αg
  σh_nonneg : 0 ≤ σh
  αh_nonneg : 0 ≤ αh
  grad_unbiased : ∀ t : ℕ,
    P[fun ω ↦ gBar (t + 1) ω - gradient f (x (t + 1) ω) | postStepFiltration ℱ s t] =ᵐ[P] 0
  hess_unbiased : ∀ t : ℕ,
    P[fun ω ↦ hBar (t + 1) ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω) |
      postStepFiltration ℱ s t] =ᵐ[P] 0
  grad_moment : ∀ t : ℕ,
    P[fun ω ↦ ‖gBar (t + 1) ω - gradient f (x (t + 1) ω)‖ ^ p | postStepFiltration ℱ s t] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ (2 - p) / (B : ℝ) ^ (p - 1) *
        (σg ^ p + αg ^ p * dualNorm N (gradient f (x (t + 1) ω)) ^ p)
  hess_moment : ∀ t : ℕ,
    P[fun ω ↦ ‖hBar (t + 1) ω - fderiv ℝ (gradient f) (x (t + 1) ω) (d t ω)‖ ^ q |
      postStepFiltration ℱ s t] ≤ᵐ[P]
      fun ω ↦ (2 : ℝ) ^ (2 - q) / (B : ℝ) ^ (q - 1) *
        (σh ^ q + αh ^ q * dualNorm N (gradient f (x (t + 1) ω)) ^ q) * N (d t ω) ^ q

/-- Descent second-moment ratio `C_s = E[s²] / η²` (Appendix C.4). -/
def descentConst (sSqMean η : ℝ) : ℝ :=
  sSqMean / η ^ 2

/-- Definitional unfolding lemma for `descentConst`. -/
theorem descentConst_def (sSqMean η : ℝ) : descentConst sSqMean η = sSqMean / η ^ 2 := rfl

/-- Aggregate Stein correction constant `C_δ = 2 * 2^(1 - 1/q) * max (M_w^(1/q)) (M_{ws}^(1/q))`. -/
def correctionConst (q Mw Mws : ℝ) : ℝ :=
  2 * (2 : ℝ) ^ (1 - 1 / q) * max (Mw ^ (1 / q)) (Mws ^ (1 / q))

/-- Definitional unfolding lemma for `correctionConst`. -/
theorem correctionConst_def (q Mw Mws : ℝ) :
    correctionConst q Mw Mws = 2 * (2 : ℝ) ^ (1 - 1 / q) * max (Mw ^ (1 / q)) (Mws ^ (1 / q)) := rfl

/-- Main-text effective correction noise scale `h = σ_h + κ L₀` (Section 4.1). -/
def effectiveHessH (κ L₀ σh : ℝ) : ℝ :=
  σh + κ * L₀

/-- Definitional unfolding lemma for `effectiveHessH`. -/
theorem effectiveHessH_def (κ L₀ σh : ℝ) :
    effectiveHessH κ L₀ σh = σh + κ * L₀ := rfl

/-- Effective additive Hessian noise constant `σ̄_h = κ * ρ * (σ_h + L₀)`. -/
def effectiveHessSigma (κ ρ σh L₀ : ℝ) : ℝ :=
  κ * ρ * (σh + L₀)

/-- Definitional unfolding lemma for `effectiveHessSigma`. -/
theorem effectiveHessSigma_def (κ ρ σh L₀ : ℝ) :
    effectiveHessSigma κ ρ σh L₀ = κ * ρ * (σh + L₀) := rfl

/-- Batch-resolved additive Hessian correction scale separating the `B`-averaged HVP oracle noise
`σ_h / B^((q-1)/q)` from the single-step Stein path residual `κ * L₀` (Appendix C.8–C.10). -/
def effectiveHessSigmaSplit (κ ρ σh L₀ q : ℝ) (B : ℕ) : ℝ :=
  ρ * (σh / (B : ℝ) ^ ((q - 1) / q) + κ * L₀)

/-- Definitional unfolding lemma for `effectiveHessSigmaSplit`. -/
theorem effectiveHessSigmaSplit_def (κ ρ σh L₀ q : ℝ) (B : ℕ) :
    effectiveHessSigmaSplit κ ρ σh L₀ q B = ρ * (σh / (B : ℝ) ^ ((q - 1) / q) + κ * L₀) := rfl

/-- Effective multiplicative Hessian noise constant `ᾱ_h = κ * ρ * (α_h + L₁)`. -/
def effectiveHessAlpha (κ ρ αh L₁ : ℝ) : ℝ :=
  κ * ρ * (αh + L₁)

/-- Definitional unfolding lemma for `effectiveHessAlpha`. -/
theorem effectiveHessAlpha_def (κ ρ αh L₁ : ℝ) :
    effectiveHessAlpha κ ρ αh L₁ = κ * ρ * (αh + L₁) := rfl

/-- Exponential-moment constant `\widetilde C_{B,q}` (Appendix C.4). -/
def steinTildeCB (q u : ℝ) : ℝ :=
  (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) / (1 - q * u) ^ (q + 1)

/-- Definitional unfolding lemma for `steinTildeCB`. -/
theorem steinTildeCB_def (q u : ℝ) :
    steinTildeCB q u =
      (2 : ℝ) ^ (q - 1) * (1 + Real.Gamma (q + 1)) / (1 - q * u) ^ (q + 1) := rfl

/-- Exponential-moment constant `\widetilde C_{A,q}` (Appendix C.4). -/
def steinTildeCA (q u Mws : ℝ) : ℝ :=
  (2 : ℝ) ^ (q - 1) *
    (Mws + u ^ q * ((2 : ℝ) ^ (q - 1) * (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) /
      (1 - q * u) ^ (2 * q + 1)))

/-- Definitional unfolding lemma for `steinTildeCA`. -/
theorem steinTildeCA_def (q u Mws : ℝ) :
    steinTildeCA q u Mws =
      (2 : ℝ) ^ (q - 1) *
        (Mws + u ^ q * ((2 : ℝ) ^ (q - 1) * (Real.Gamma (q + 1) + Real.Gamma (2 * q + 1)) /
          (1 - q * u) ^ (2 * q + 1))) := rfl

/-- Appendix Stein correction constant power `C_δ^q = 2^{2(q-1)} max(M_w, M_{ws} 2^{q-1})`
(Appendix C.5, eq. `\label{eq:app:C-delta}`). -/
def steinCDeltaRpow (q Mw Mws : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * (q - 1)) * max Mw (Mws * (2 : ℝ) ^ (q - 1))

/-- Definitional unfolding lemma for `steinCDeltaRpow`. -/
theorem steinCDeltaRpow_def (q Mw Mws : ℝ) :
    steinCDeltaRpow q Mw Mws = (2 : ℝ) ^ (2 * (q - 1)) * max Mw (Mws * (2 : ℝ) ^ (q - 1)) := rfl

/-- Path-residual constant `\bar\sigma_{\mathrm{path}}` (Appendix C.8). -/
def pathSigma (κ ρ L₀ q u Mws : ℝ) : ℝ :=
  κ * ρ * L₀ * (2 : ℝ) ^ ((q - 1) / q) * (steinTildeCA q u Mws) ^ (1 / q)

/-- Definitional unfolding lemma for `pathSigma`. -/
theorem pathSigma_def (κ ρ L₀ q u Mws : ℝ) :
    pathSigma κ ρ L₀ q u Mws =
      κ * ρ * L₀ * (2 : ℝ) ^ ((q - 1) / q) * (steinTildeCA q u Mws) ^ (1 / q) := rfl

/-- Path-residual affine constant `\bar\alpha_{\mathrm{path}}` (Appendix C.8). -/
def pathAlpha (κ ρ L₁ q u : ℝ) : ℝ :=
  κ * ρ * L₁ * (2 : ℝ) ^ ((q - 1) / q) * (steinTildeCB q u) ^ (1 / q)

/-- Definitional unfolding lemma for `pathAlpha`. -/
theorem pathAlpha_def (κ ρ L₁ q u : ℝ) :
    pathAlpha κ ρ L₁ q u =
      κ * ρ * L₁ * (2 : ℝ) ^ ((q - 1) / q) * (steinTildeCB q u) ^ (1 / q) := rfl

/-- Unconstrained Hessian-noise baseline power `\bar\sigma_h^q` (Appendix C.5). -/
def hessNoiseSigmaRpow (ρ σh κ L₀ αh ηBar q u Mws : ℝ) : ℝ :=
  ρ ^ q * (σh ^ q + κ ^ q * L₀ ^ q * steinTildeCA q u Mws +
    αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
      ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1)))

/-- Definitional unfolding lemma for `hessNoiseSigmaRpow`. -/
theorem hessNoiseSigmaRpow_def (ρ σh κ L₀ αh ηBar q u Mws : ℝ) :
    hessNoiseSigmaRpow ρ σh κ L₀ αh ηBar q u Mws =
      ρ ^ q * (σh ^ q + κ ^ q * L₀ ^ q * steinTildeCA q u Mws +
        αh ^ q * L₀ ^ q * ρ ^ q * ηBar ^ q *
          ((2 : ℝ) ^ (q - 1) * Real.Gamma (q + 1) / (1 - q * u) ^ (q + 1))) := rfl

/-- Unconstrained Hessian-noise affine power `\bar\alpha_h^q` (Appendix C.5). -/
def hessNoiseAlphaRpow (ρ αh κ L₁ q u : ℝ) : ℝ :=
  ρ ^ q * ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u) + κ ^ q * L₁ ^ q * steinTildeCB q u)

/-- Definitional unfolding lemma for `hessNoiseAlphaRpow`. -/
theorem hessNoiseAlphaRpow_def (ρ αh κ L₁ q u : ℝ) :
    hessNoiseAlphaRpow ρ αh κ L₁ q u =
      ρ ^ q * ((2 : ℝ) ^ (q - 1) * αh ^ q / (1 - q * u) + κ ^ q * L₁ ^ q * steinTildeCB q u) :=
  rfl

/-- Unconstrained gradient noise scale `\Sigma_g` (Appendix C.10). -/
def convESigmaG (p σg : ℝ) (B : ℕ) : ℝ :=
  8 * σg / (p ^ (1 / p) * (B : ℝ) ^ ((p - 1) / p))

/-- Definitional unfolding lemma for `convESigmaG`. -/
theorem convESigmaG_def (p σg : ℝ) (B : ℕ) :
    convESigmaG p σg B = 8 * σg / (p ^ (1 / p) * (B : ℝ) ^ ((p - 1) / p)) := rfl

/-- Unconstrained correction noise scale `\Sigma_h` (Appendix C.10). -/
def convESigmaH (κ ρ L₀ σh q u Mws : ℝ) (B : ℕ) : ℝ :=
  (8 / q ^ (1 / q)) * (ρ * σh / (B : ℝ) ^ ((q - 1) / q) + pathSigma κ ρ L₀ q u Mws)

/-- Definitional unfolding lemma for `convESigmaH`. -/
theorem convESigmaH_def (κ ρ L₀ σh q u Mws : ℝ) (B : ℕ) :
    convESigmaH κ ρ L₀ σh q u Mws B =
      (8 / q ^ (1 / q)) * (ρ * σh / (B : ℝ) ^ ((q - 1) / q) + pathSigma κ ρ L₀ q u Mws) := rfl

/-- Unconstrained affine gradient scale `\Lambda_g` (Appendix C.10). -/
def convELambdaG (p αg : ℝ) (B : ℕ) : ℝ :=
  2 * αg / (B : ℝ) ^ ((p - 1) / p)

/-- Definitional unfolding lemma for `convELambdaG`. -/
theorem convELambdaG_def (p αg : ℝ) (B : ℕ) :
    convELambdaG p αg B = 2 * αg / (B : ℝ) ^ ((p - 1) / p) := rfl

/-- Unconstrained affine correction scale `\Lambda_h` (Appendix C.10). -/
def convELambdaH (κ ρ L₁ αh q u : ℝ) (B : ℕ) : ℝ :=
  2 * ρ * αh / (B : ℝ) ^ ((q - 1) / q) + pathAlpha κ ρ L₁ q u

/-- Definitional unfolding lemma for `convELambdaH`. -/
theorem convELambdaH_def (κ ρ L₁ αh q u : ℝ) (B : ℕ) :
    convELambdaH κ ρ L₁ αh q u B =
      2 * ρ * αh / (B : ℝ) ^ ((q - 1) / q) + pathAlpha κ ρ L₁ q u := rfl

/-- Uniform Beta Stein-weight moment envelope `\hat M_w = 2^q` for `η ≤ 1/2` (Appendix C.4). -/
def betaMwHat (q : ℝ) : ℝ :=
  (2 : ℝ) ^ q

/-- Definitional unfolding lemma for `betaMwHat`. -/
theorem betaMwHat_def (q : ℝ) : betaMwHat q = (2 : ℝ) ^ q := rfl

/-- Uniform Beta combined-moment envelope `\hat M_{ws} = 2^{q-1}(2^q + 2^{q/2})` for `η ≤ 1/2`
(Appendix C.4). -/
def betaMwsHat (q : ℝ) : ℝ :=
  (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2))

/-- Definitional unfolding lemma for `betaMwsHat`. -/
theorem betaMwsHat_def (q : ℝ) :
    betaMwsHat q = (2 : ℝ) ^ (q - 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ (q / 2)) := rfl

/-- Constrained effective gradient noise scale `\Sigma_g^{\mathcal C}` (Appendix C.11). -/
def convBSigmaG (p σg αg Gc : ℝ) (B : ℕ) : ℝ :=
  8 * (σg ^ p + αg ^ p * Gc ^ p) ^ (1 / p) / (p ^ (1 / p) * (B : ℝ) ^ ((p - 1) / p))

/-- Definitional unfolding lemma for `convBSigmaG`. -/
theorem convBSigmaG_def (p σg αg Gc : ℝ) (B : ℕ) :
    convBSigmaG p σg αg Gc B =
      8 * (σg ^ p + αg ^ p * Gc ^ p) ^ (1 / p) / (p ^ (1 / p) * (B : ℝ) ^ ((p - 1) / p)) := rfl

/-- Constrained effective correction noise scale `\Sigma_h^{\mathcal C}` (Appendix C.11). -/
def convBSigmaH (κ D L₀ L₁ σh αh Gc q : ℝ) (B : ℕ) : ℝ :=
  (8 / q ^ (1 / q)) *
    (D * (σh ^ q + αh ^ q * Gc ^ q) ^ (1 / q) * (betaMwHat q) ^ (1 / q) /
      (B : ℝ) ^ ((q - 1) / q) +
      κ * D * (L₀ + L₁ * Gc) * (betaMwsHat q) ^ (1 / q))

/-- Definitional unfolding lemma for `convBSigmaH`. -/
theorem convBSigmaH_def (κ D L₀ L₁ σh αh Gc q : ℝ) (B : ℕ) :
    convBSigmaH κ D L₀ L₁ σh αh Gc q B =
      (8 / q ^ (1 / q)) *
        (D * (σh ^ q + αh ^ q * Gc ^ q) ^ (1 / q) * (betaMwHat q) ^ (1 / q) /
          (B : ℝ) ^ ((q - 1) / q) +
          κ * D * (L₀ + L₁ * Gc) * (betaMwsHat q) ^ (1 / q)) := rfl

end AssumptionsAndConstants

/-! ### Algorithm 1 (RanSOM-E) and Algorithm 2 (RanSOM-B) trajectory structures -/

section Algorithms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Stochastic trajectory of **RanSOM-E** (Algorithm 1) on `(Ω, ℱ, P)`. -/
structure RanSomeTrajectory {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (N : Seminorm ℝ E) (ρ : ℝ) (η : ℕ → ℝ) (β : ℝ) where
  /-- Iterate sequence `x_t`. -/
  x : ℕ → Ω → E
  /-- Momentum state sequence `m_t`. -/
  m : ℕ → Ω → E
  /-- Ball-LMO search direction sequence `d_t`. -/
  d : ℕ → Ω → E
  /-- Randomized step-size sequence `s_t ~ Exp(1 / η_t)`. -/
  s : ℕ → Ω → ℝ
  /-- Mini-batch stochastic gradient sequence `ḡ_{t+1}`. -/
  gBar : ℕ → Ω → E
  /-- Mini-batch stochastic Hessian-vector product sequence `h̄_{t+1}`. -/
  hBar : ℕ → Ω → E
  x_adapted : StronglyAdapted ℱ x
  m_adapted : StronglyAdapted ℱ m
  d_adapted : StronglyAdapted ℱ d
  s_adapted : ∀ t, Measurable[ℱ (t + 1)] (s t)
  gBar_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (gBar (t + 1))
  hBar_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (hBar (t + 1))
  lmo_spec : ∀ t ω, IsBallLmo N ρ (m t ω) (d t ω)
  step_law : ∀ t, HasLaw (s t) (ProbabilityTheory.expMeasure (1 / η t)) P
  step_indep : ∀ t, Indep (MeasurableSpace.comap (s t) inferInstance) (ℱ t) P
  x_step : ∀ t ω, x (t + 1) ω = x t ω + s t ω • d t ω
  m_step : ∀ t ω,
    m (t + 1) ω = (1 - β) • (m t ω + η t • hBar (t + 1) ω) + β • gBar (t + 1) ω

/-- Any `ℱ t`-measurable random variable `Y` is independent of the fresh step size `s t` in
`RanSomeTrajectory`. -/
theorem RanSomeTrajectory.step_indepFun_of_measurable {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {N : Seminorm ℝ E}
    {ρ : ℝ} {η : ℕ → ℝ} {β : ℝ} (traj : RanSomeTrajectory P ℱ N ρ η β)
    {t : ℕ} {Y : Ω → α} (hY : Measurable[ℱ t] Y) :
    IndepFun (traj.s t) Y P :=
  ProbabilityTheory.indep_of_indep_of_le_right (traj.step_indep t) hY.comap_le

/-- Initial state and `(p, q)`-th oracle moment integrability conditions for a
`RanSomeTrajectory`. -/
structure RanSomeOracleIntegrable [CompleteSpace E] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (N : Seminorm ℝ E) (ρ : ℝ) (η : ℕ → ℝ) (β : ℝ)
    (traj : RanSomeTrajectory P ℱ N ρ η β) (f : E → ℝ) (p q : ℝ) : Prop where
  /-- Initial objective value `f(x_0)` is `P`-integrable. -/
  f0_int : Integrable (fun ω ↦ f (traj.x 0 ω)) P
  /-- Initial momentum norm `‖m_0‖` is `P`-integrable. -/
  m0_int : Integrable (fun ω ↦ ‖traj.m 0 ω‖) P
  /-- Initial dual gradient norm `‖∇f(x_0)‖_*` is `P`-integrable. -/
  grad0_int : Integrable (fun ω ↦ dualNorm N (gradient f (traj.x 0 ω))) P
  /-- Batch gradient noise `‖ḡ_{t+1} - ∇f(x_{t+1})‖^p` is `P`-integrable for all `t`. -/
  gBar_int : ∀ t : ℕ,
    Integrable (fun ω ↦ ‖traj.gBar (t + 1) ω - gradient f (traj.x (t + 1) ω)‖ ^ p) P
  /-- Batch HVP noise `‖h̄_{t+1} - ∇²f(x_{t+1}) d_t‖^q` is `P`-integrable for all `t`. -/
  hBar_int : ∀ t : ℕ, Integrable (fun ω ↦
    ‖traj.hBar (t + 1) ω - fderiv ℝ (gradient f) (traj.x (t + 1) ω) (traj.d t ω)‖ ^ q) P

/-- Stochastic trajectory of **RanSOM-B** (Algorithm 2) over a constraint set
`C ⊆ E` on `(Ω, ℱ, P)`. -/
structure RanSombTrajectory {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (C : Set E) (η : ℕ → ℝ) (β : ℝ) where
  /-- Iterate sequence `x_t ∈ C`. -/
  x : ℕ → Ω → E
  /-- Momentum state sequence `m_t`. -/
  m : ℕ → Ω → E
  /-- Constrained-LMO extreme-point sequence `v_t ∈ C`. -/
  v : ℕ → Ω → E
  /-- Randomized step-size sequence `s_t ~ Beta(1, 1 / η_t - 1)`. -/
  s : ℕ → Ω → ℝ
  /-- Mini-batch stochastic gradient sequence `ḡ_{t+1}`. -/
  gBar : ℕ → Ω → E
  /-- Mini-batch stochastic Hessian-vector product sequence `h̄_{t+1}`. -/
  hBar : ℕ → Ω → E
  x_init : ∀ ω, x 0 ω ∈ C
  x_adapted : StronglyAdapted ℱ x
  m_adapted : StronglyAdapted ℱ m
  v_adapted : StronglyAdapted ℱ v
  s_adapted : ∀ t, Measurable[ℱ (t + 1)] (s t)
  gBar_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (gBar (t + 1))
  hBar_adapted : ∀ t, StronglyMeasurable[ℱ (t + 1)] (hBar (t + 1))
  lmo_spec : ∀ t ω, IsSetLmo C (m t ω) (v t ω)
  step_law : ∀ t, HasLaw (s t) (ProbabilityTheory.betaMeasure 1 (1 / η t - 1)) P
  step_indep : ∀ t, Indep (MeasurableSpace.comap (s t) inferInstance) (ℱ t) P
  x_step : ∀ t ω, x (t + 1) ω = x t ω + s t ω • (v t ω - x t ω)
  m_step : ∀ t ω,
    m (t + 1) ω =
      (1 - β) • (m t ω + ((1 - s t ω) / (1 / η t - 1)) • hBar (t + 1) ω) + β • gBar (t + 1) ω

/-- Any `ℱ t`-measurable random variable `Y` is independent of the fresh Beta step size `s t` in
`RanSombTrajectory`. -/
theorem RanSombTrajectory.step_indepFun_of_measurable {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {C : Set E}
    {η : ℕ → ℝ} {β : ℝ} (traj : RanSombTrajectory P ℱ C η β)
    {t : ℕ} {Y : Ω → α} (hY : Measurable[ℱ t] Y) :
    IndepFun (traj.s t) Y P :=
  ProbabilityTheory.indep_of_indep_of_le_right (traj.step_indep t) hY.comap_le

end Algorithms

end Papers.arxiv_2602_06824
