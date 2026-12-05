module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_36212.InverseOptimalMargins

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Design Examples via Penalty Selection (Section IV)

Section IV of `3D_IOC_ACC_V2.tex`:

1. **Example 1 — Near Classical Direct Optimal Control** (`ex:quad`, Eqs. (41)–(45)):
   - `quadPenalty`: `μ(s) = s² / 2` satisfies `IsAdmissiblePenalty ⊤ quadPenalty`, with
     `invDerivPenalty ⊤ quadPenalty s = s` for `s ≥ 0` and
     `legendreFenchel ⊤ quadPenalty s = s² / 2` for `s ≥ 0`.
   - `optimalFeedback_quadPenalty`: `(v*, q*, r*) = (-ρ ε₁² ν₁, -ε₂² ν₂, -cos(θ) ε₃² ν₃)`.
   - `quadRunningCost` and `quadLimitEps`: `εᵢ(Θ) = √(2(⟨Θ, Q Θ⟩ + ε̂) / (ν₁² + ν₂² + ν₃² + ε̂))`
     satisfies `IsPositiveContinuousGain (quadLimitEps ...)` for `Q ≥ 0` and `ε̂ > 0`, and
     `runningCost_quadLimitEps_tendsto`: as `ε̂ → 0⁺`, `l(Θ) → ⟨Θ, Q Θ⟩` whenever `ν(Θ) ≠ 0`
     (in particular everywhere on `domainSigma \ {0}`).
   - `quadLimit_isGASOnD_and_optimal`: full Theorem 1 specialization for Example 1.
2. **Example 2 — User-Defined Input-Constrained Stabilization** (`ex:lncos`, Eqs. (46)–(49)):
   - `lncosPenalty`: `μ(s) = -c log (cos s)` (`c > 0`) satisfies
     `IsAdmissiblePenalty (↑(π / 2)) (lncosPenalty c)`, with
     `invDerivPenalty (↑(π / 2)) (lncosPenalty c) s = arctan (s / c)` for `s ≥ 0` and
     `legendreFenchel (↑(π / 2)) (lncosPenalty c) s = s * arctan(s/c) + c * log(cos(arctan(s/c)))`.
   - `optimalFeedback_lncosPenalty`:
     `(v*, q*, r*) = (-ρ ε₁ arctan(ε₁ ν₁ / c₁), -ε₂ arctan(ε₂ ν₂ / c₂),`
     `-cos θ ε₃ arctan(ε₃ ν₃ / c₃))`.
   - `lncosSurgeGain vMax Θ = (vMax / (0.01 + ρ)) * (2 / π)` satisfies
     `IsPositiveContinuousGain (lncosSurgeGain vMax)` for `vMax > 0`.
   - `lncosExample_input_bounds`: **all physical inputs stay uniformly bounded** on `domainD`
     (`|v*| < vMax`, `|q*| < π/2`, `|r̃*| < π/2`, `|r*| < π/2`), and when
     `vMax = 2`, `|v*| ≤ 2`, `|q*| ≤ π/2`, `|r*| ≤ π/2`.
   - `lncos_isGASOnD_and_optimal`: full Theorem 1 specialization for Example 2.
   - `lncosExample_small_nu_tendsto` and `lncosExample_small_c_tendsto`: linear `L_g V`-damping
     asymptotic for `|νᵢ| ≪ cᵢ / εᵢ` and bang-bang saturated signum limit as `cᵢ → 0⁺`.

## Source correspondence

- `3D_IOC_ACC_V2.tex`, Section IV:
  Examples 1 (`\label{ex:quad}`, Eqs. (41)–(45)) and 2 (`\label{ex:lncos}`, Eqs. (46)–(49)).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology Real
open scoped NNReal

namespace Papers.arxiv_2609_36212

/-! ## 1. Example 1: Near Classical Direct Optimal Control (`μ(s) = s² / 2`) -/

section ExampleQuad

/-- Quadratic input penalty `μ(s) = s² / 2` on `[0, ∞)` (Eq. (41)). -/
noncomputable def quadPenalty (s : ℝ) : ℝ := s ^ 2 / 2

theorem quadPenalty_def (s : ℝ) : quadPenalty s = s ^ 2 / 2 := rfl

@[simp, grind =] theorem quadPenalty_apply (s : ℝ) : quadPenalty s = s ^ 2 / 2 := rfl

theorem derivWithin_quadPenalty :
    derivWithin quadPenalty (penaltyDom ⊤) = fun x : ℝ ↦ if 0 ≤ x then x else 0 := by
  ext x
  rw [penaltyDom_top]
  by_cases hx : 0 ≤ x
  · have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) x := uniqueDiffOn_Ici 0 x hx
    have hder : HasDerivAt quadPenalty x x := by
      have h := ((hasDerivAt_id x).pow 2).div_const 2
      have h' : HasDerivAt quadPenalty ((↑2 * x ^ (2 - 1) * 1) / 2) x := h
      convert h' using 1; ring
    split_ifs
    exact (hder.hasDerivWithinAt).derivWithin hu
  · have hx' : x ∉ closure (Ici (0 : ℝ)) := by simpa [closure_Ici] using hx
    split_ifs
    exact derivWithin_zero_of_notMem_closure hx'

/-- `quadPenalty` (`s ↦ s² / 2`) is an admissible inverse-optimal penalty on `[0, ∞)`. -/
theorem isAdmissiblePenalty_quadPenalty : IsAdmissiblePenalty ⊤ quadPenalty := by
  have hk_top : IsClassKInfOn ⊤ quadPenalty := by
    refine ⟨EReal.zero_lt_top, ?_, by simp [quadPenalty], ?_, ?_⟩
    · rw [penaltyDom_top]
      exact ((continuous_id.pow 2).div_const 2).continuousOn
    · intro x hx y hy hxy
      rw [penaltyDom_top, mem_Ici] at hx hy
      dsimp only [quadPenalty]
      have hsq : x ^ 2 < y ^ 2 := by nlinarith
      linarith
    · rw [forall_exists_penaltyDom_ge_top_iff, Filter.tendsto_atTop_atTop]
      intro M
      refine ⟨max (2 * M) 1, fun τ hτ ↦ ?_⟩
      dsimp only [quadPenalty]
      have h1 : 1 ≤ τ := (le_max_right _ _).trans hτ
      have h2 : 2 * M ≤ τ := (le_max_left _ _).trans hτ
      have h3 : τ ≤ τ ^ 2 := by nlinarith
      linarith
  have hder_eq : EqOn id (derivWithin quadPenalty (penaltyDom ⊤)) (penaltyDom ⊤) := by
    intro x hx
    rw [derivWithin_quadPenalty]
    dsimp only
    split_ifs with h0
    · rfl
    · exact absurd (by simpa [penaltyDom_top] using hx) h0
  have hk_id : IsClassKInfOn ⊤ id := by
    refine ⟨EReal.zero_lt_top, continuousOn_id, rfl, fun _ _ _ _ hxy ↦ hxy, ?_⟩
    rw [forall_exists_penaltyDom_ge_top_iff]
    exact tendsto_id
  refine ⟨hk_top, hk_id.congr hder_eq, fun s hs ↦ ?_⟩
  rw [← hder_eq hs]
  have hder : HasDerivAt quadPenalty s s := by
    have h := ((hasDerivAt_id s).pow 2).div_const 2
    have h' : HasDerivAt quadPenalty ((↑2 * s ^ (2 - 1) * 1) / 2) s := h
    convert h' using 1; ring
  exact hder.hasDerivWithinAt

/-- For `s ≥ 0`, `(μ')⁻¹(s) = s` when `μ(s) = s² / 2`. -/
@[simp, grind =] theorem invDerivPenalty_quadPenalty {s : ℝ} (hs : 0 ≤ s) :
    invDerivPenalty ⊤ quadPenalty s = s := by
  have hid := isAdmissiblePenalty_quadPenalty.derivWithin_invDerivPenalty hs
  have hmem := isAdmissiblePenalty_quadPenalty.invDerivPenalty_mem_penaltyDom s
  rw [derivWithin_quadPenalty] at hid
  dsimp only at hid
  split_ifs at hid with h0
  · exact hid
  · exact absurd (by simpa [penaltyDom_top] using hmem) h0

/-- For all `s : ℝ`, `optimalGain ⊤ quadPenalty s = s`. -/
theorem optimalGain_quadPenalty (s : ℝ) :
    optimalGain ⊤ quadPenalty s = s := by
  rw [optimalGain_def, invDerivPenalty_quadPenalty (abs_nonneg s)]
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]

/-- Legendre–Fenchel transform of `s² / 2`: `ℓμ(s) = s² / 2` for `s ≥ 0`. -/
@[simp, grind =] theorem legendreFenchel_quadPenalty {s : ℝ} (hs : 0 ≤ s) :
    legendreFenchel ⊤ quadPenalty s = s ^ 2 / 2 := by
  have hconj := mul_invDerivPenalty_eq_legendreFenchel_add isAdmissiblePenalty_quadPenalty hs
  rw [invDerivPenalty_quadPenalty hs] at hconj
  dsimp only [quadPenalty] at hconj
  linarith

/-- **Eq. (42) Closed-form Quadratic Optimal Feedback**:
`v*(Θ) = -ρ ε₁(Θ)² ν₁(Θ)`, `q*(Θ) = -ε₂(Θ)² ν₂(Θ)`, `r*(Θ) = -cos(θ) ε₃(Θ)² ν₃(Θ)`. -/
theorem optimalFeedback_quadPenalty (k₁ k₂ k₃ k₄ k₅ : ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε₁ Θ =
      -(Θ 0) * (ε₁ Θ) ^ 2 * nu1 k₁ k₂ k₃ k₄ k₅ Θ ∧
    optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε₂ Θ =
      -(ε₂ Θ) ^ 2 * nu2 k₁ k₂ k₃ k₄ k₅ Θ ∧
    optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε₃ Θ =
      -(ε₃ Θ) ^ 2 * nu3 k₁ k₂ k₃ k₄ k₅ Θ ∧
    optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε₃ Θ =
      -Real.cos (Θ 4) * (ε₃ Θ) ^ 2 * nu3 k₁ k₂ k₃ k₄ k₅ Θ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [optimalSurgeLaw_def, optimalGain_quadPenalty]; ring
  · rw [optimalPitchRateLaw_def, optimalGain_quadPenalty]; ring
  · rw [optimalRegYawRateLaw_def, optimalGain_quadPenalty]; ring
  · rw [optimalYawRateLaw_def, optimalRegYawRateLaw_def, optimalGain_quadPenalty]; ring

/-- **Eq. (43) Quadratic Running Cost**:
`l(Θ) = (1 / 2) * (ε₁(Θ)² ν₁(Θ)² + ε₂(Θ)² ν₂(Θ)² + ε₃(Θ)² ν₃(Θ)²)`. -/
theorem runningCost_quadPenalty (k₁ k₂ k₃ k₄ k₅ : ℝ)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 ≤ ε₃) (Θ : EuclideanSpace ℝ (Fin 5)) :
    runningCost k₁ k₂ k₃ k₄ k₅ ⊤ ⊤ ⊤ quadPenalty quadPenalty quadPenalty ε₁ ε₂ ε₃ Θ =
      ((ε₁ Θ) ^ 2 * (nu1 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + (ε₂ Θ) ^ 2 * (nu2 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 +
        (ε₃ Θ) ^ 2 * (nu3 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2) / 2 := by
  rw [runningCost_def,
    legendreFenchel_quadPenalty (mul_nonneg (hε₁ Θ) (abs_nonneg _)),
    legendreFenchel_quadPenalty (mul_nonneg (hε₂ Θ) (abs_nonneg _)),
    legendreFenchel_quadPenalty (mul_nonneg (hε₃ Θ) (abs_nonneg _)),
    mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
  ring

/-- Regularized quadratic state gain `ε_Q(Θ) = √(2 (⟨Θ, Q Θ⟩ + ε̂) / (ν₁² + ν₂² + ν₃² + ε̂))`
from Eq. (44) of Example 1 (`Q : Matrix (Fin 5) (Fin 5) ℝ`, `ε̂ > 0`). -/
noncomputable def quadLimitEps (k₁ k₂ k₃ k₄ k₅ : ℝ) (Q : Matrix (Fin 5) (Fin 5) ℝ)
    (epsHat : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  Real.sqrt (2 * ((∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i) + epsHat) /
    ((nu1 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + (nu2 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 +
      (nu3 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + epsHat))

/-- For any positive semidefinite matrix `Q` (`xᵀ Q x ≥ 0` for all `x`) and `ε̂ > 0`, the gain
function `quadLimitEps` is continuous and strictly positive on `domainSigma`. -/
theorem isPositiveContinuousGain_quadLimitEps
    {k₁ k₂ k₃ k₄ k₅ epsHat : ℝ} (heps : 0 < epsHat)
    {Q : Matrix (Fin 5) (Fin 5) ℝ}
    (hQ : ∀ x : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, x i * (Q.mulVec x) i) :
    IsPositiveContinuousGain (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat) := by
  have hnum_pos : ∀ Θ : EuclideanSpace ℝ (Fin 5),
      0 < 2 * ((∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i) + epsHat) := fun Θ ↦ by
    have hq := hQ Θ.ofLp
    linarith
  have hden_pos : ∀ Θ : EuclideanSpace ℝ (Fin 5),
      0 < (nu1 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + (nu2 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 +
        (nu3 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + epsHat := fun Θ ↦ by
    have h1 : 0 ≤ (nu1 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (nu2 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (nu3 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 := sq_nonneg _
    linarith
  refine ⟨?_, fun Θ _ ↦ Real.sqrt_pos.mpr (div_pos (hnum_pos Θ) (hden_pos Θ))⟩
  have hsub := domainSigma_subset_openCylinderOmega
  have hnu1 := (continuousOn_nu1 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hnu2 := (continuousOn_nu2 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hnu3 := (continuousOn_nu3 k₁ k₂ k₃ k₄ k₅).mono hsub
  have hcoord : ∀ i : Fin 5, ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ i) domainSigma :=
    fun i ↦ (PiLp.continuous_apply 2 _ i).continuousOn
  have hQ_cont : ContinuousOn
      (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ ∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i) domainSigma := by
    have hcomp : ∀ i : Fin 5, ContinuousOn
        (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Θ i * (Q.mulVec Θ.ofLp) i) domainSigma := by
      intro i
      refine (hcoord i).mul ?_
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      exact ((((continuousOn_const.mul (hcoord 0)).add
        (continuousOn_const.mul (hcoord 1))).add
        (continuousOn_const.mul (hcoord 2))).add
        (continuousOn_const.mul (hcoord 3))).add
        (continuousOn_const.mul (hcoord 4))
    have hsum : (fun Θ : EuclideanSpace ℝ (Fin 5) ↦
        ∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i) = fun Θ ↦
        Θ 0 * (Q.mulVec Θ.ofLp) 0 + Θ 1 * (Q.mulVec Θ.ofLp) 1 +
          Θ 2 * (Q.mulVec Θ.ofLp) 2 + Θ 3 * (Q.mulVec Θ.ofLp) 3 +
          Θ 4 * (Q.mulVec Θ.ofLp) 4 := by
      ext Θ; exact Fin.sum_univ_five _
    rw [hsum]
    exact ((((hcomp 0).add (hcomp 1)).add (hcomp 2)).add (hcomp 3)).add (hcomp 4)
  have hnum_cont : ContinuousOn
      (fun Θ : EuclideanSpace ℝ (Fin 5) ↦
        2 * ((∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i) + epsHat)) domainSigma :=
    continuousOn_const.mul (hQ_cont.add continuousOn_const)
  have hden_cont : ContinuousOn
      (fun Θ : EuclideanSpace ℝ (Fin 5) ↦
        (nu1 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + (nu2 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 +
          (nu3 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + epsHat) domainSigma :=
    (((hnu1.pow 2).add (hnu2.pow 2)).add (hnu3.pow 2)).add continuousOn_const
  exact Real.continuous_sqrt.comp_continuousOn
    (hnum_cont.div hden_cont fun Θ _ ↦ (hden_pos Θ).ne')

/-- **Eq. (45) Limit Recovery**: at every `Θ ∈ domainSigma \ {0}` (or wherever `ν(Θ) ≠ 0`),
as `ε̂ → 0⁺`, the running cost `l(Θ)` induced by `quadLimitEps` converges to the classical
quadratic state cost `Θᵀ Q Θ`. -/
theorem runningCost_quadLimitEps_tendsto
    {k₁ k₂ k₃ k₄ k₅ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) {Q : Matrix (Fin 5) (Fin 5) ℝ}
    (hQ : ∀ x : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, x i * (Q.mulVec x) i)
    {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ domainSigma) (hΘ_ne : Θ ≠ 0) :
    Tendsto (fun epsHat : ℝ ↦
      runningCost k₁ k₂ k₃ k₄ k₅ ⊤ ⊤ ⊤ quadPenalty quadPenalty quadPenalty
        (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat)
        (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat)
        (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat) Θ)
      (𝓝[>] 0) (𝓝 (∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i)) := by
  let Sν : ℝ := (nu1 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 + (nu2 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2 +
    (nu3 k₁ k₂ k₃ k₄ k₅ Θ) ^ 2
  have hSν_pos : 0 < Sν := by
    have hnu_ne : nu1 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨ nu2 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 ∨
        nu3 k₁ k₂ k₃ k₄ k₅ Θ ≠ 0 := by
      by_contra hzero; push Not at hzero
      exact hΘ_ne ((nu_eq_zero_iff hk₁ hk₂ hk₃ hk₄ hk₅ hΘ).mp hzero)
    rcases hnu_ne with h1 | h2 | h3
    · have := sq_pos_of_ne_zero h1
      linarith [sq_nonneg (nu2 k₁ k₂ k₃ k₄ k₅ Θ), sq_nonneg (nu3 k₁ k₂ k₃ k₄ k₅ Θ)]
    · have := sq_pos_of_ne_zero h2
      linarith [sq_nonneg (nu1 k₁ k₂ k₃ k₄ k₅ Θ), sq_nonneg (nu3 k₁ k₂ k₃ k₄ k₅ Θ)]
    · have := sq_pos_of_ne_zero h3
      linarith [sq_nonneg (nu1 k₁ k₂ k₃ k₄ k₅ Θ), sq_nonneg (nu2 k₁ k₂ k₃ k₄ k₅ Θ)]
  let qVal : ℝ := ∑ i : Fin 5, Θ i * (Q.mulVec Θ.ofLp) i
  have hqVal_nn : 0 ≤ qVal := hQ Θ.ofLp
  have hev : (fun epsHat : ℝ ↦
      runningCost k₁ k₂ k₃ k₄ k₅ ⊤ ⊤ ⊤ quadPenalty quadPenalty quadPenalty
        (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat)
        (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat)
        (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat) Θ) =ᶠ[𝓝[>] 0]
      fun epsHat : ℝ ↦ (qVal + epsHat) * (Sν / (Sν + epsHat)) := by
    filter_upwards [self_mem_nhdsWithin] with epsHat heps
    have heps_pos : 0 < epsHat := heps
    have hεnn : (0 : EuclideanSpace ℝ (Fin 5) → ℝ) ≤ quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat :=
      fun _ ↦ Real.sqrt_nonneg _
    rw [runningCost_quadPenalty _ _ _ _ _ _ _ _ hεnn hεnn hεnn]
    have hsq : (quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat Θ) ^ 2 =
        2 * (qVal + epsHat) / (Sν + epsHat) := by
      rw [quadLimitEps]
      refine Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    rw [hsq]
    dsimp [Sν]
    field_simp [(by linarith : Sν + epsHat ≠ 0)]
  refine Tendsto.congr' hev.symm ?_
  have hlim : Tendsto (fun epsHat : ℝ ↦ (qVal + epsHat) * (Sν / (Sν + epsHat)))
      (𝓝 0) (𝓝 ((qVal + 0) * (Sν / (Sν + 0)))) := by
    have h1 : Tendsto (fun epsHat : ℝ ↦ qVal + epsHat) (𝓝 0) (𝓝 (qVal + 0)) :=
      tendsto_const_nhds.add tendsto_id
    have h2 : Tendsto (fun epsHat : ℝ ↦ Sν / (Sν + epsHat)) (𝓝 0) (𝓝 (Sν / (Sν + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add tendsto_id) (by linarith)
    exact h1.mul h2
  have hsimp : (qVal + 0) * (Sν / (Sν + 0)) = qVal := by
    rw [add_zero, add_zero, div_self hSν_pos.ne', mul_one]
  rw [hsimp] at hlim
  exact hlim.mono_left nhdsWithin_le_nhds

/-- **Example 1 GAS & Inverse-Optimality Certificate**: for any positive gains `k₁..k₅ > 0`,
`Q ⪰ 0`, and `ε̂ > 0`, the closed-loop controller with `quadPenalty` and `quadLimitEps` renders
the origin `IsGASOnD` and minimizes the quadratic cost functional `J`. -/
theorem quadLimit_isGASOnD_and_optimal
    {k₁ k₂ k₃ k₄ k₅ epsHat : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃) (hk₄ : 0 < k₄)
    (hk₅ : 0 < k₅) (heps : 0 < epsHat) {Q : Matrix (Fin 5) (Fin 5) ℝ}
    (hQ : ∀ x : Fin 5 → ℝ, 0 ≤ ∑ i : Fin 5, x i * (Q.mulVec x) i) :
    let ε := quadLimitEps k₁ k₂ k₃ k₄ k₅ Q epsHat
    IsGASOnD (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε)
      (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε)
      (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε) ∧
    ∀ {t₀ : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsClosedLoopTrajectoryFrom (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε)
        (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε)
        (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε) t₀ Θ →
      HasTotalCost k₁ k₂ k₃ k₄ k₅ ⊤ ⊤ ⊤ quadPenalty quadPenalty quadPenalty ε ε ε t₀ Θ
        (fun t ↦ optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε (Θ t))
        (fun t ↦ optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε (Θ t))
        (fun t ↦ optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ ⊤ quadPenalty ε (Θ t))
        (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀)) := by
  intro ε
  have hε := isPositiveContinuousGain_quadLimitEps (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
    (k₄ := k₄) (k₅ := k₅) heps hQ
  have hμ := isAdmissiblePenalty_quadPenalty
  refine ⟨isGASOnD_optimalFeedback hk₁ hk₂ hk₃ hk₄ hk₅ hμ hμ hμ hε hε hε, fun hΘ ↦ ?_⟩
  exact (hasTotalCost_optimalFeedback hk₁ hk₂ hk₃ hk₄ hk₅ hμ hμ hμ hε hε hε hΘ).2

end ExampleQuad

/-! ## 2. Example 2: User-Defined Input-Constrained Stabilization (`μ(s) = -c log(cos s)`) -/

section ExampleLnCos

/-- Logarithmic-cosine input penalty `μ(s) = -c * log (cos s)` on `[0, π / 2)` (`c > 0`,
Eq. (46)). -/
noncomputable def lncosPenalty (c s : ℝ) : ℝ := -c * Real.log (Real.cos s)

theorem lncosPenalty_def (c s : ℝ) : lncosPenalty c s = -c * Real.log (Real.cos s) := rfl

@[simp, grind =] theorem lncosPenalty_apply (c s : ℝ) :
    lncosPenalty c s = -c * Real.log (Real.cos s) := rfl

private lemma hasDerivAt_lncosPenalty (c : ℝ) {s : ℝ} (hs : s ∈ Set.Ioo (-(π / 2)) (π / 2)) :
    HasDerivAt (lncosPenalty c) (c * Real.tan s) s := by
  have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo hs
  have hlog := (Real.hasDerivAt_cos s).log hcos_pos.ne'
  have hmul := hlog.const_mul (-c)
  have heq : -c * (-Real.sin s / Real.cos s) = c * Real.tan s := by
    rw [Real.tan_eq_sin_div_cos]; ring
  have h' : HasDerivAt (fun y ↦ -c * Real.log (Real.cos y)) (c * Real.tan s) s := by
    convert hmul using 1; exact heq.symm
  exact h'

theorem derivWithin_lncosPenalty (c : ℝ) {s : ℝ} (hs : s ∈ penaltyDom (↑(π / 2) : EReal)) :
    derivWithin (lncosPenalty c) (penaltyDom (↑(π / 2) : EReal)) s = c * Real.tan s := by
  rw [penaltyDom_coe] at hs
  have hu : UniqueDiffWithinAt ℝ (Ico 0 (π / 2)) s :=
    uniqueDiffOn_Ico 0 (π / 2) s hs
  have hs_oo : s ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
  rw [penaltyDom_coe]
  exact (hasDerivAt_lncosPenalty c hs_oo).hasDerivWithinAt.derivWithin hu

/-- For every `c > 0`, `lncosPenalty c` (`s ↦ -c log (cos s)`) is an admissible inverse-optimal
penalty on `[0, π / 2)`. -/
theorem isAdmissiblePenalty_lncosPenalty {c : ℝ} (hc : 0 < c) :
    IsAdmissiblePenalty (↑(π / 2) : EReal) (lncosPenalty c) := by
  have hpi2 : 0 < π / 2 := by positivity
  have hcos_pos_on : ∀ s ∈ Ico 0 (π / 2), 0 < Real.cos s := fun s hs ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have hcos_lim : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc_at : Tendsto Real.cos (𝓝 (π / 2)) (𝓝 (Real.cos (π / 2))) :=
        Real.continuous_cos.continuousAt.tendsto
      rw [Real.cos_pi_div_two] at hc_at
      exact hc_at.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hpi2] with s hs
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have hk_mu : IsClassKInfOn (↑(π / 2) : EReal) (lncosPenalty c) := by
    rw [isClassKInfOn_coe_iff]
    refine ⟨hpi2, ?_, by simp [lncosPenalty], ?_, ?_⟩
    · refine continuousOn_const.mul ?_
      exact ContinuousOn.log Real.continuous_cos.continuousOn fun s hs ↦ (hcos_pos_on s hs).ne'
    · intro x hx y hy hxy
      dsimp only [lncosPenalty]
      have hcos_lt : Real.cos y < Real.cos x :=
        Real.strictAntiOn_cos ⟨hx.1, hx.2.le.trans (by linarith [Real.pi_pos])⟩
          ⟨hy.1, hy.2.le.trans (by linarith [Real.pi_pos])⟩ hxy
      have hlog_lt : Real.log (Real.cos y) < Real.log (Real.cos x) :=
        Real.log_lt_log (hcos_pos_on y hy) hcos_lt
      nlinarith
    · have hlog_lim : Tendsto (fun s ↦ -Real.log (Real.cos s)) (𝓝[<] (π / 2)) atTop := by
        have ht : Tendsto (fun x : ℝ ↦ -Real.log x) (𝓝[>] 0) atTop :=
          tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
        exact ht.comp hcos_lim
      have heq : lncosPenalty c = fun s ↦ c * (-Real.log (Real.cos s)) := by
        ext s; dsimp [lncosPenalty]; ring
      rw [heq]
      exact hlog_lim.const_mul_atTop hc
  have hder_eq : EqOn (fun s ↦ c * Real.tan s)
      (derivWithin (lncosPenalty c) (penaltyDom (↑(π / 2) : EReal)))
      (penaltyDom (↑(π / 2) : EReal)) := fun s hs ↦
    (derivWithin_lncosPenalty c hs).symm
  have hk_tan : IsClassKInfOn (↑(π / 2) : EReal) (fun s ↦ c * Real.tan s) := by
    rw [isClassKInfOn_coe_iff]
    refine ⟨hpi2, ?_, by simp, ?_, ?_⟩
    · refine continuousOn_const.mul ?_
      have heq_tan : EqOn Real.tan (fun s ↦ Real.sin s / Real.cos s) (Ico 0 (π / 2)) :=
        fun s _ ↦ Real.tan_eq_sin_div_cos s
      exact (ContinuousOn.div Real.continuous_sin.continuousOn Real.continuous_cos.continuousOn
        fun s hs ↦ (hcos_pos_on s hs).ne').congr heq_tan
    · intro x hx y hy hxy
      have htan_lt : Real.tan x < Real.tan y :=
        Real.strictMonoOn_tan ⟨by linarith [hx.1], hx.2⟩ ⟨by linarith [hy.1], hy.2⟩ hxy
      exact mul_lt_mul_of_pos_left htan_lt hc
    · have hsin_lim : Tendsto Real.sin (𝓝[<] (π / 2)) (𝓝 1) := by
        have hs_at : Tendsto Real.sin (𝓝 (π / 2)) (𝓝 (Real.sin (π / 2))) :=
          Real.continuous_sin.continuousAt.tendsto
        rw [Real.sin_pi_div_two] at hs_at
        exact hs_at.mono_left nhdsWithin_le_nhds
      have hinv_lim : Tendsto (fun s ↦ (Real.cos s)⁻¹) (𝓝[<] (π / 2)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hcos_lim
      have htan_lim : Tendsto Real.tan (𝓝[<] (π / 2)) atTop := by
        have heq : Real.tan = fun s ↦ Real.sin s * (Real.cos s)⁻¹ := by
          ext s; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
        rw [heq]
        exact Tendsto.pos_mul_atTop zero_lt_one hsin_lim hinv_lim
      exact htan_lim.const_mul_atTop hc
  refine ⟨hk_mu, hk_tan.congr hder_eq, fun s hs ↦ ?_⟩
  rw [← hder_eq hs]
  rw [penaltyDom_coe] at hs
  exact (hasDerivAt_lncosPenalty c ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩).hasDerivWithinAt

/-- For `c > 0` and `s ≥ 0`, `(μ')⁻¹(s) = arctan (s / c)` when `μ(s) = -c log (cos s)`. -/
@[simp, grind =] theorem invDerivPenalty_lncosPenalty {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    invDerivPenalty (↑(π / 2) : EReal) (lncosPenalty c) s = Real.arctan (s / c) := by
  have hμ := isAdmissiblePenalty_lncosPenalty hc
  have harc_mem : Real.arctan (s / c) ∈ penaltyDom (↑(π / 2) : EReal) := by
    rw [penaltyDom_coe, mem_Ico]
    exact ⟨Real.arctan_nonneg.mpr (div_nonneg hs hc.le), Real.arctan_lt_pi_div_two _⟩
  have happ : derivWithin (lncosPenalty c) (penaltyDom (↑(π / 2) : EReal))
      (Real.arctan (s / c)) = s := by
    rw [derivWithin_lncosPenalty c harc_mem, Real.tan_arctan, mul_div_cancel₀ _ hc.ne']
  have hinv := invClassKInfOn_apply hμ.isClassKInfOn_derivWithin harc_mem
  rw [happ, ← invDerivPenalty_def] at hinv
  exact hinv

/-- For `c > 0` and all `s : ℝ`, `optimalGain (↑(π / 2)) (lncosPenalty c) s = arctan (s / c)`. -/
theorem optimalGain_lncosPenalty {c : ℝ} (hc : 0 < c) (s : ℝ) :
    optimalGain (↑(π / 2) : EReal) (lncosPenalty c) s = Real.arctan (s / c) := by
  rw [optimalGain_def, invDerivPenalty_lncosPenalty hc (abs_nonneg s)]
  rcases lt_trichotomy s 0 with hlt | rfl | hgt
  · rw [Real.sign_of_neg hlt, abs_of_neg hlt, neg_div, Real.arctan_neg]; ring
  · simp
  · rw [Real.sign_of_pos hgt, abs_of_pos hgt, mul_one]

/-- Legendre–Fenchel transform of `lncosPenalty c` for `s ≥ 0`:
`ℓμ(s) = s * arctan (s / c) + c * log (cos (arctan (s / c)))`
`= c * ((s / c) * arctan (s / c) - (1 / 2) * log (1 + (s / c)²))`. -/
theorem legendreFenchel_lncosPenalty {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s) :
    legendreFenchel (↑(π / 2) : EReal) (lncosPenalty c) s =
      s * Real.arctan (s / c) + c * Real.log (Real.cos (Real.arctan (s / c))) := by
  have hconj := mul_invDerivPenalty_eq_legendreFenchel_add (isAdmissiblePenalty_lncosPenalty hc) hs
  rw [invDerivPenalty_lncosPenalty hc hs] at hconj
  dsimp only [lncosPenalty] at hconj
  linarith

/-- **Eq. (47) Closed-form Input-Constrained Optimal Feedback**:
`v*(Θ) = -ρ ε₁(Θ) arctan(ε₁(Θ) ν₁(Θ) / c₁)`, `q*(Θ) = -ε₂(Θ) arctan(ε₂(Θ) ν₂(Θ) / c₂)`,
`r*(Θ) = -cos(θ) ε₃(Θ) arctan(ε₃(Θ) ν₃(Θ) / c₃)`. -/
theorem optimalFeedback_lncosPenalty (k₁ k₂ k₃ k₄ k₅ : ℝ) {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (ε₁ ε₂ ε₃ : EuclideanSpace ℝ (Fin 5) → ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₁) ε₁ Θ =
      -(Θ 0) * ε₁ Θ * Real.arctan (ε₁ Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ / c₁) ∧
    optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₂) ε₂ Θ =
      -ε₂ Θ * Real.arctan (ε₂ Θ * nu2 k₁ k₂ k₃ k₄ k₅ Θ / c₂) ∧
    optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₃) ε₃ Θ =
      -ε₃ Θ * Real.arctan (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ / c₃) ∧
    optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₃) ε₃ Θ =
      -Real.cos (Θ 4) * ε₃ Θ * Real.arctan (ε₃ Θ * nu3 k₁ k₂ k₃ k₄ k₅ Θ / c₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [optimalSurgeLaw_def, optimalGain_lncosPenalty hc₁]
  · rw [optimalPitchRateLaw_def, optimalGain_lncosPenalty hc₂]
  · rw [optimalRegYawRateLaw_def, optimalGain_lncosPenalty hc₃]
  · rw [optimalYawRateLaw_def, optimalRegYawRateLaw_def, optimalGain_lncosPenalty hc₃]; ring

/-- Surge scaling function `ε₁(Θ) = (v_max / (0.01 + ρ)) * (2 / π)` from Eq. (48) of Example 2. -/
noncomputable def lncosSurgeGain (vMax : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (vMax / (1 / 100 + Θ 0)) * (2 / π)

theorem lncosSurgeGain_def (vMax : ℝ) (Θ : EuclideanSpace ℝ (Fin 5)) :
    lncosSurgeGain vMax Θ = (vMax / (1 / 100 + Θ 0)) * (2 / π) := rfl

/-- For every `v_max > 0`, `lncosSurgeGain v_max` is continuous and strictly positive on
`domainSigma` (since `ρ ≥ 0` on `domainSigma`, so `0.01 + ρ ≥ 0.01 > 0`). -/
theorem isPositiveContinuousGain_lncosSurgeGain {vMax : ℝ} (hv : 0 < vMax) :
    IsPositiveContinuousGain (lncosSurgeGain vMax) := by
  refine ⟨?_, fun Θ hΘ ↦ ?_⟩
  · have hden : ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ 1 / 100 + Θ 0) domainSigma :=
      continuousOn_const.add (PiLp.continuous_apply 2 _ (0 : Fin 5)).continuousOn
    refine (ContinuousOn.div continuousOn_const hden fun Θ hΘ ↦ ?_).mul continuousOn_const
    linarith [hΘ.1]
  · dsimp [lncosSurgeGain]
    have h1 : 0 < 1 / 100 + Θ 0 := by linarith [hΘ.1]
    positivity

/-- Constant unit gain `ε(Θ) = 1` satisfies `IsPositiveContinuousGain`. -/
theorem isPositiveContinuousGain_const_one :
    IsPositiveContinuousGain (fun _ : EuclideanSpace ℝ (Fin 5) ↦ (1 : ℝ)) :=
  ⟨continuousOn_const, fun _ _ ↦ zero_lt_one⟩

/-- **Example 2 Uniform Input Saturation Bounds**: with `μᵢ = lncosPenalty cᵢ`,
`ε₁ = lncosSurgeGain vMax` (`vMax > 0`), and `ε₂ = ε₃ = 1`, for every `Θ ∈ domainSigma`:
`|v*(Θ)| < vMax`, `|q*(Θ)| < π / 2`, `|r̃*(Θ)| < π / 2`, and `|r*(Θ)| < π / 2`.
In particular, at `vMax = 2`, `|v*| ≤ 2`, `|q*| ≤ π / 2`, and `|r*| ≤ π / 2` globally. -/
theorem lncosExample_input_bounds (k₁ k₂ k₃ k₄ k₅ : ℝ) {c₁ c₂ c₃ vMax : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) (hv : 0 < vMax)
    {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ domainSigma) :
    |optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₁)
        (lncosSurgeGain vMax) Θ| < vMax ∧
    |optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₂)
        (fun _ ↦ 1) Θ| < π / 2 ∧
    |optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₃)
        (fun _ ↦ 1) Θ| < π / 2 ∧
    |optimalYawRateLaw k₁ k₂ k₃ k₄ k₅ (↑(π / 2) : EReal) (lncosPenalty c₃)
        (fun _ ↦ 1) Θ| < π / 2 := by
  have hfb := optimalFeedback_lncosPenalty k₁ k₂ k₃ k₄ k₅ hc₁ hc₂ hc₃
    (lncosSurgeGain vMax) (fun _ ↦ 1) (fun _ ↦ 1) Θ
  have harc_bd : ∀ x : ℝ, |Real.arctan x| < π / 2 := fun x ↦ by
    rw [abs_lt]
    exact ⟨Real.neg_pi_div_two_lt_arctan x, Real.arctan_lt_pi_div_two x⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hfb.1]
    have hρ : 0 ≤ Θ 0 := hΘ.1
    have hden : 0 < 1 / 100 + Θ 0 := by linarith
    have hratio : Θ 0 / (1 / 100 + Θ 0) < 1 := (div_lt_one hden).mpr (by linarith)
    have hε₁_pos : 0 < lncosSurgeGain vMax Θ :=
      (isPositiveContinuousGain_lncosSurgeGain hv).2 Θ hΘ
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hρ, abs_of_pos hε₁_pos]
    have heq : Θ 0 * lncosSurgeGain vMax Θ =
        vMax * (Θ 0 / (1 / 100 + Θ 0)) * (2 / π) := by
      rw [lncosSurgeGain_def]; ring
    rw [heq]
    rcases eq_or_lt_of_le hρ with h0 | hpos
    · rw [← h0, zero_div, mul_zero, zero_mul, zero_mul]
      exact hv
    · have hcoeff_pos : 0 < vMax * (Θ 0 / (1 / 100 + Θ 0)) * (2 / π) := by positivity
      have h1 : vMax * (Θ 0 / (1 / 100 + Θ 0)) * (2 / π) *
          |Real.arctan (lncosSurgeGain vMax Θ * nu1 k₁ k₂ k₃ k₄ k₅ Θ / c₁)| <
          vMax * (Θ 0 / (1 / 100 + Θ 0)) * (2 / π) * (π / 2) :=
        mul_lt_mul_of_pos_left (harc_bd _) hcoeff_pos
      have h2 : vMax * (Θ 0 / (1 / 100 + Θ 0)) * (2 / π) * (π / 2) =
          vMax * (Θ 0 / (1 / 100 + Θ 0)) := by
        field_simp [Real.pi_pos.ne']
      have h3 : vMax * (Θ 0 / (1 / 100 + Θ 0)) < vMax := by
        simpa using mul_lt_mul_of_pos_left hratio hv
      exact (h1.trans_eq h2).trans h3
  · rw [hfb.2.1]; simpa using harc_bd _
  · rw [hfb.2.2.1]; simpa using harc_bd _
  · rw [hfb.2.2.2]
    rw [abs_mul, abs_mul, abs_neg, abs_one, mul_one]
    calc |Real.cos (Θ 4)| * |Real.arctan (1 * nu3 k₁ k₂ k₃ k₄ k₅ Θ / c₃)|
        ≤ 1 * |Real.arctan (1 * nu3 k₁ k₂ k₃ k₄ k₅ Θ / c₃)| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.arctan (1 * nu3 k₁ k₂ k₃ k₄ k₅ Θ / c₃)| := one_mul _
      _ < π / 2 := harc_bd _

/-- **Example 2 GAS & Inverse-Optimality Certificate**: for any `k₁..k₅ > 0`, `c₁, c₂, c₃ > 0`,
and `vMax > 0`, the input-constrained feedback renders the origin `IsGASOnD` and minimizes the
cost functional `J` with `lncosPenalty`. -/
theorem lncos_isGASOnD_and_optimal
    {k₁ k₂ k₃ k₄ k₅ c₁ c₂ c₃ vMax : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hk₃ : 0 < k₃)
    (hk₄ : 0 < k₄) (hk₅ : 0 < k₅) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hv : 0 < vMax) :
    let ε₁ := lncosSurgeGain vMax
    let ε₂ : EuclideanSpace ℝ (Fin 5) → ℝ := fun _ ↦ 1
    let w := (↑(π / 2) : EReal)
    IsGASOnD (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₁) ε₁)
      (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₂) ε₂)
      (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₃) ε₂) ∧
    ∀ {t₀ : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 5)},
      IsClosedLoopTrajectoryFrom (optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₁) ε₁)
        (optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₂) ε₂)
        (optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₃) ε₂) t₀ Θ →
      HasTotalCost k₁ k₂ k₃ k₄ k₅ w w w
        (lncosPenalty c₁) (lncosPenalty c₂) (lncosPenalty c₃) ε₁ ε₂ ε₂ t₀ Θ
        (fun t ↦ optimalSurgeLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₁) ε₁ (Θ t))
        (fun t ↦ optimalPitchRateLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₂) ε₂ (Θ t))
        (fun t ↦ optimalRegYawRateLaw k₁ k₂ k₃ k₄ k₅ w (lncosPenalty c₃) ε₂ (Θ t))
        (sphericalCLF k₁ k₂ k₃ k₄ k₅ (Θ t₀)) := by
  intro ε₁ ε₂ w
  have hε₁ := isPositiveContinuousGain_lncosSurgeGain hv
  have hε₂ := isPositiveContinuousGain_const_one
  have hμ₁ := isAdmissiblePenalty_lncosPenalty hc₁
  have hμ₂ := isAdmissiblePenalty_lncosPenalty hc₂
  have hμ₃ := isAdmissiblePenalty_lncosPenalty hc₃
  refine ⟨isGASOnD_optimalFeedback hk₁ hk₂ hk₃ hk₄ hk₅ hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₂, fun hΘ ↦ ?_⟩
  exact (hasTotalCost_optimalFeedback hk₁ hk₂ hk₃ hk₄ hk₅ hμ₁ hμ₂ hμ₃ hε₁ hε₂ hε₂ hΘ).2

/-- **Example 2 Asymptotics (linear `L_g V`-damping regime `|νᵢ| ≪ cᵢ / εᵢ`)**:
the ratio `-(ε arctan (ε ν / c)) / (-(ε² / c) ν)` tends to `1` as `ν → 0` for fixed
`ε > 0, c > 0`. -/
theorem lncosExample_small_nu_tendsto {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    Tendsto (fun ν : ℝ ↦ (-ε * Real.arctan (ε * ν / c)) / (-(ε ^ 2 / c) * ν))
      (𝓝[≠] 0) (𝓝 1) := by
  have harc_deriv : HasDerivAt (fun ν : ℝ ↦ Real.arctan (ε * ν / c)) (ε / c) 0 := by
    have hlin : HasDerivAt (fun ν : ℝ ↦ (ε / c) * ν) (ε / c) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (ε / c)
    have h1 := (Real.hasDerivAt_arctan ((ε / c) * 0)).comp 0 hlin
    have h0 : 1 / (1 + ((ε / c) * 0) ^ 2) * (ε / c) = ε / c := by simp
    rw [h0] at h1
    have heq : (fun ν : ℝ ↦ Real.arctan (ε * ν / c)) =
        fun ν ↦ Real.arctan ((ε / c) * ν) := by
      ext ν; ring_nf
    rw [heq]
    exact h1
  have hslope := hasDerivAt_iff_tendsto_slope.mp harc_deriv
  have hlim : Tendsto (fun ν : ℝ ↦ Real.arctan (ε * ν / c) / ν) (𝓝[≠] 0) (𝓝 (ε / c)) := by
    refine hslope.congr ?_
    intro ν
    simp [slope_def_field, Real.arctan_zero]
  have hmul : Tendsto (fun ν : ℝ ↦ (c / ε) * (Real.arctan (ε * ν / c) / ν))
      (𝓝[≠] 0) (𝓝 ((c / ε) * (ε / c))) := tendsto_const_nhds.mul hlim
  rw [show (c / ε) * (ε / c) = 1 by field_simp [hε.ne', hc.ne']] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  have hν_ne : ν ≠ 0 := hν
  field_simp [hε.ne', hc.ne', hν_ne]

/-- **Example 2 Asymptotics (bang-bang limit as `c → 0⁺`)**: for fixed `ε > 0` and `ν ≠ 0`,
`-ε * arctan (ε * ν / c) → -(π / 2) * ε * sign ν` as `c → 0⁺`. -/
theorem lncosExample_small_c_tendsto {ε ν : ℝ} (hε : 0 < ε) (hν : ν ≠ 0) :
    Tendsto (fun c : ℝ ↦ -ε * Real.arctan (ε * ν / c))
      (𝓝[>] 0) (𝓝 (-(π / 2) * ε * Real.sign ν)) := by
  rcases lt_or_gt_of_ne hν with hlt | hgt
  · have hsign : Real.sign ν = -1 := Real.sign_of_neg hlt
    rw [hsign]
    have hlim : Tendsto (fun c : ℝ ↦ ε * ν / c) (𝓝[>] 0) atBot := by
      have hmul : ε * ν < 0 := mul_neg_of_pos_of_neg hε hlt
      simpa only [div_eq_mul_inv] using
        Tendsto.neg_mul_atTop hmul tendsto_const_nhds tendsto_inv_nhdsGT_zero
    have harc : Tendsto (fun c : ℝ ↦ Real.arctan (ε * ν / c)) (𝓝[>] 0) (𝓝 (-(π / 2))) :=
      (Real.tendsto_arctan_atBot.comp hlim).mono_right nhdsWithin_le_nhds
    have hres := (tendsto_const_nhds (x := -ε)).mul harc
    convert hres using 2; ring
  · have hsign : Real.sign ν = 1 := Real.sign_of_pos hgt
    rw [hsign]
    have hlim : Tendsto (fun c : ℝ ↦ ε * ν / c) (𝓝[>] 0) atTop := by
      have hmul : 0 < ε * ν := mul_pos hε hgt
      simpa only [div_eq_mul_inv] using
        Tendsto.pos_mul_atTop hmul tendsto_const_nhds tendsto_inv_nhdsGT_zero
    have harc : Tendsto (fun c : ℝ ↦ Real.arctan (ε * ν / c)) (𝓝[>] 0) (𝓝 (π / 2)) :=
      (Real.tendsto_arctan_atTop.comp hlim).mono_right nhdsWithin_le_nhds
    have hres := (tendsto_const_nhds (x := -ε)).mul harc
    convert hres using 2; ring

end ExampleLnCos

end Papers.arxiv_2609_36212
