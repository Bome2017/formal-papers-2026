module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, David J. B. Lloyd,
   Daniel J. Ratliff, Patrick Sprenger, "Heteroclinic connections between finite-amplitude
   periodic orbits emerging from a codimension two singularity", arXiv:2602.05680,
   https://arxiv.org/abs/2602.05680. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2602_05680.ActionDerivatives
public import Papers.arxiv_2602_05680.FloquetJordan
public import Papers.arxiv_2602_05680.PeriodicOrbits
public import Papers.arxiv_2602_05680.PrimaryODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlinear Normal Form, Two-Scale Reduction, and Steady Cahn–Hilliard Equation

Formalizes the core normal-form definitions and equations from Section 4,
Section 7 (`(7.1)`), and Appendix B (`(B-1)`–`(B-4)`) of `arXiv:2602.05680`:
1. The two-scale modulation derivative `multiscaleDeriv`, `twoScaleDerivOp`, and
   physical-coordinate equivalence `fourthOrderResidual_comp_phaseMod` for
   `u(x) = f(k₀ x + φ(ε x), ε x)`.
2. The normal-form vectors `xi4Forcing`, `normalFormUpsilon` (`Υ`, `(B-3)`/`(C-1)`),
   `normalFormDispersionVec` (`𝒯`, `(B-4)`), `solvQ1Sq`, `solvQQ2`, `normalFormSolv` (`Solv`),
   `multiscaleAnsatz`, `kappaCoeff`, and `scriptKCoeff`.
3. Identification of `scriptKCoeff` (`𝒦`) with `floquetTerminationCoeff` (`(3.16)`), including
   gauge invariance over arbitrary length-4 Jordan chains starting at `û_z`.
4. The codimension-two normal form `(4.1)`, unfolded normal form `(4.4)`, steady Cahn–Hilliard
   reduction `(7.1)`, averaged-Lagrangian Newton law `(1.12)`, and a non-vacuous smooth witness.
5. The Section 3 (`L1050`) `k A(k) = H(k)` exact criterion and Case-1 counterexample.

All results are verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_05680

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Two-Scale Modulation Derivative and Physical-Coordinate Equivalence -/

section MultiscaleOperator

/-- Two-scale spatial derivative `(k₀ + ε q) ∂_Z f(Z, X) + ε ∂_X f(Z, X)`. -/
noncomputable def multiscaleDeriv (k₀ q ε : ℝ) (f : ℝ × ℝ → ℝ) (Z X : ℝ) : ℝ :=
  (k₀ + ε * q) * partialFst f (Z, X) + ε * partialSnd f (Z, X)

theorem multiscaleDeriv_def (k₀ q ε : ℝ) (f : ℝ × ℝ → ℝ) (Z X : ℝ) :
    multiscaleDeriv k₀ q ε f Z X =
      (k₀ + ε * q) * partialFst f (Z, X) + ε * partialSnd f (Z, X) := by rfl

@[simp] theorem multiscaleDeriv_apply (k₀ q ε : ℝ) (f : ℝ × ℝ → ℝ) (Z X : ℝ) :
    multiscaleDeriv k₀ q ε f Z X =
      (k₀ + ε * q) * partialFst f (Z, X) + ε * partialSnd f (Z, X) := by rfl

/-- Two-scale differential operator `D_x = (k₀ + ε q(X)) ∂_Z + ε ∂_X` on planar functions. -/
noncomputable def twoScaleDerivOp (k₀ ε : ℝ) (q : ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p ↦ multiscaleDeriv k₀ (q p.2) ε f p.1 p.2

theorem twoScaleDerivOp_def (k₀ ε : ℝ) (q : ℝ → ℝ) (f : ℝ × ℝ → ℝ) :
    twoScaleDerivOp k₀ ε q f = fun p ↦ multiscaleDeriv k₀ (q p.2) ε f p.1 p.2 := by rfl

@[simp] theorem twoScaleDerivOp_apply (k₀ ε : ℝ) (q : ℝ → ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    twoScaleDerivOp k₀ ε q f p =
      (k₀ + ε * q p.2) * partialFst f p + ε * partialSnd f p := by rfl

/-- Two-scale fourth-order ODE residual `(D_x^4 + σ D_x^2) f + V'(f)` on `ℝ × ℝ`. -/
noncomputable def twoScaleFourthOrderResidual (σ : ℝ) (V' : ℝ → ℝ) (k₀ ε : ℝ) (q : ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (Z X : ℝ) : ℝ :=
  (twoScaleDerivOp k₀ ε q)^[4] f (Z, X) + σ * (twoScaleDerivOp k₀ ε q)^[2] f (Z, X) +
    V' (f (Z, X))

theorem twoScaleFourthOrderResidual_def (σ : ℝ) (V' : ℝ → ℝ) (k₀ ε : ℝ) (q : ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (Z X : ℝ) :
    twoScaleFourthOrderResidual σ V' k₀ ε q f Z X =
      (twoScaleDerivOp k₀ ε q)^[4] f (Z, X) + σ * (twoScaleDerivOp k₀ ε q)^[2] f (Z, X) +
        V' (f (Z, X)) := by rfl

@[simp] theorem twoScaleFourthOrderResidual_apply (σ : ℝ) (V' : ℝ → ℝ) (k₀ ε : ℝ) (q : ℝ → ℝ)
    (f : ℝ × ℝ → ℝ) (Z X : ℝ) :
    twoScaleFourthOrderResidual σ V' k₀ ε q f Z X =
      (twoScaleDerivOp k₀ ε q)^[4] f (Z, X) + σ * (twoScaleDerivOp k₀ ε q)^[2] f (Z, X) +
        V' (f (Z, X)) := by rfl

/-- Chain rule for `x ↦ f (k₀ * x + φ (ε * x), ε * x)` when `HasDerivAt φ q₀ (ε * x)`. -/
theorem hasDerivAt_comp_phaseMod {k₀ q₀ ε x : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hxJ : ε * x ∈ J) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ J))
    {φ : ℝ → ℝ} (hφ : HasDerivAt φ q₀ (ε * x)) :
    HasDerivAt (fun t ↦ f (k₀ * t + φ (ε * t), ε * t))
      (multiscaleDeriv k₀ q₀ ε f (k₀ * x + φ (ε * x)) (ε * x)) x := by
  have hX : HasDerivAt (fun t ↦ ε * t) ε x := by
    simpa using (hasDerivAt_id x).const_mul ε
  have hφcomp : HasDerivAt (fun t ↦ φ (ε * t)) (q₀ * ε) x := hφ.comp x hX
  have hZ : HasDerivAt (fun t ↦ k₀ * t + φ (ε * t)) (k₀ + ε * q₀) x := by
    have hk : HasDerivAt (fun t ↦ k₀ * t) k₀ x := by
      simpa using (hasDerivAt_id x).const_mul k₀
    refine (hk.add hφcomp).congr_deriv ?_; ring
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ J) := isOpen_univ.prod hJ
  simpa [multiscaleDeriv_def, smul_eq_mul] using
    hasDerivAt_comp_curve hΩ hf ⟨Set.mem_univ _, hxJ⟩ hZ hX

/-- First derivative of `x ↦ f (k₀ * x + φ (ε * x), ε * x)` equals `multiscaleDeriv`. -/
theorem deriv_comp_phaseMod {k₀ q₀ ε x : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hxJ : ε * x ∈ J) {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.univ ×ˢ J))
    {φ : ℝ → ℝ} (hφ : DifferentiableAt ℝ φ (ε * x)) (hq : deriv φ (ε * x) = q₀) :
    deriv (fun t ↦ f (k₀ * t + φ (ε * t), ε * t)) x =
      multiscaleDeriv k₀ q₀ ε f (k₀ * x + φ (ε * x)) (ε * x) :=
  (hasDerivAt_comp_phaseMod hJ hxJ hf (hq ▸ hφ.hasDerivAt)).deriv

theorem contDiffOn_twoScaleDerivOp {k₀ ε : ℝ} {q : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hq : ContDiffOn ℝ ∞ q J) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ J)) :
    ContDiffOn ℝ ∞ (twoScaleDerivOp k₀ ε q f) (Set.univ ×ˢ J) := by
  have hΩ : IsOpen ((Set.univ : Set ℝ) ×ˢ J) := isOpen_univ.prod hJ
  have hfst : ContDiffOn ℝ ∞ (partialFst f) (Set.univ ×ˢ J) := by
    refine contDiffOn_infty.2 fun n ↦ ?_
    exact contDiffOn_partialFst
      (hf.of_le (by simp) : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f _) hΩ
  have hsnd : ContDiffOn ℝ ∞ (partialSnd f) (Set.univ ×ˢ J) := by
    refine contDiffOn_infty.2 fun n ↦ ?_
    exact contDiffOn_partialSnd
      (hf.of_le (by simp) : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f _) hΩ
  have hqSnd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ q p.2) (Set.univ ×ˢ J) :=
    hq.comp contDiffOn_snd fun _ hp ↦ hp.2
  exact ((contDiffOn_const.add (contDiffOn_const.mul hqSnd)).mul hfst).add
    (contDiffOn_const.mul hsnd)

/-- Iterated derivative `iteratedDeriv n` of `x ↦ f (k₀ * x + φ (ε * x), ε * x)` matches
`(twoScaleDerivOp k₀ ε q)^[n] f`. -/
theorem iteratedDeriv_comp_phaseMod {k₀ ε : ℝ} {J : Set ℝ} (hJ : IsOpen J)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q J) {φ : ℝ → ℝ}
    (hφ : ∀ y ∈ J, HasDerivAt φ (q y) y) :
    ∀ (n : ℕ), ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ ∞ f (Set.univ ×ˢ J) →
      ∀ {x : ℝ}, ε * x ∈ J →
        iteratedDeriv n (fun t ↦ f (k₀ * t + φ (ε * t), ε * t)) x =
          (twoScaleDerivOp k₀ ε q)^[n] f (k₀ * x + φ (ε * x), ε * x)
  | 0, _, _, _, _ => by simp
  | n + 1, f, hf, x, hxJ => by
    have hcont : Continuous fun t : ℝ ↦ ε * t := continuous_const.mul continuous_id
    have hev : (fun t ↦ iteratedDeriv n (fun s ↦ f (k₀ * s + φ (ε * s), ε * s)) t) =ᶠ[𝓝 x]
        fun t ↦ (twoScaleDerivOp k₀ ε q)^[n] f (k₀ * t + φ (ε * t), ε * t) := by
      filter_upwards [hcont.continuousAt.preimage_mem_nhds (hJ.mem_nhds hxJ)] with t ht
      exact iteratedDeriv_comp_phaseMod hJ hq hφ n hf ht
    have hfn : ContDiffOn ℝ ∞ ((twoScaleDerivOp k₀ ε q)^[n] f) (Set.univ ×ˢ J) := by
      clear hev hxJ x
      induction n with
      | zero => simpa using hf
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact contDiffOn_twoScaleDerivOp hJ hq ih
    have hd := hasDerivAt_comp_phaseMod (k₀ := k₀) (q₀ := q (ε * x)) hJ hxJ
      (hfn.of_le (by simp)) (hφ (ε * x) hxJ)
    rw [iteratedDeriv_succ, hev.deriv_eq, Function.iterate_succ_apply']
    exact hd.deriv

/-- Physical-coordinate fourth-order residual of `u(x) = f (k₀ x + φ(ε x), ε x)` equals
`twoScaleFourthOrderResidual`. -/
theorem fourthOrderResidual_comp_phaseMod {σ k₀ ε x : ℝ} {V' : ℝ → ℝ} {J : Set ℝ} (hJ : IsOpen J)
    (hxJ : ε * x ∈ J) {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q J) {φ : ℝ → ℝ}
    (hφ : ∀ y ∈ J, HasDerivAt φ (q y) y) {f : ℝ × ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Set.univ ×ˢ J)) :
    fourthOrderResidual σ V' (fun t ↦ f (k₀ * t + φ (ε * t), ε * t)) x =
      twoScaleFourthOrderResidual σ V' k₀ ε q f (k₀ * x + φ (ε * x)) (ε * x) := by
  rw [fourthOrderResidual_def,
    iteratedDeriv_comp_phaseMod hJ hq hφ 4 hf hxJ,
    iteratedDeriv_comp_phaseMod hJ hq hφ 2 hf hxJ,
    twoScaleFourthOrderResidual_def]

end MultiscaleOperator

/-! ### 2. `ε`-Taylor Jet Vectors and Normal-Form Coefficients (`O(ε⁰)`–`O(ε⁴)`) -/

section MultiscaleTaylorJet

/-- Right-hand forcing `rhs_{ξ₄} = -(M₁ ξ₃ + M₂ û_k + M₃ û_z)` of the `O(ε³)` / `ξ₄` equation. -/
noncomputable def xi4Forcing (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ : ℝ → ℝ) (z : ℝ) : ℝ :=
  -(4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃ z + 2 * σ * k₀ * deriv ξ₃ z +
    6 * k₀ ^ 2 * familyMixedDeriv û 1 2 k₀ z + σ * familyMixedDeriv û 1 0 k₀ z +
    4 * k₀ * familyMixedDeriv û 0 2 k₀ z)

theorem xi4Forcing_def (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ : ℝ → ℝ) :
    xi4Forcing σ k₀ û ξ₃ = fun z ↦
      -(4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃ z + 2 * σ * k₀ * deriv ξ₃ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 1 2 k₀ z + σ * familyMixedDeriv û 1 0 k₀ z +
        4 * k₀ * familyMixedDeriv û 0 2 k₀ z) := by rfl

@[simp] theorem xi4Forcing_apply (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ : ℝ → ℝ) (z : ℝ) :
    xi4Forcing σ k₀ û ξ₃ z =
      -(4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃ z + 2 * σ * k₀ * deriv ξ₃ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 1 2 k₀ z + σ * familyMixedDeriv û 1 0 k₀ z +
        4 * k₀ * familyMixedDeriv û 0 2 k₀ z) := by rfl

/-- Normal-form cubic coefficient vector `Υ` from `(B-3)` / `(C-1)` (with `(5/2) σ û_{zkk}`). -/
noncomputable def normalFormUpsilon (σ k₀ : ℝ) (V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) (z : ℝ) : ℝ :=
  2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z + 15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z +
    24 * k₀ * familyMixedDeriv û 1 3 k₀ z + 6 * familyMixedDeriv û 0 3 k₀ z +
    4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃k z + 6 * k₀ ^ 2 * iteratedDeriv 4 ξ₃ z +
    2 * σ * k₀ * iteratedDeriv 2 ξ₃k z + σ * iteratedDeriv 2 ξ₃ z +
    σ * k₀ * familyMixedDeriv û 3 1 k₀ z + (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z +
    (1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃ z +
    (1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃ z +
    V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k z

theorem normalFormUpsilon_def (σ k₀ : ℝ) (V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) :
    normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k = fun z ↦
      2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z + 15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z +
        24 * k₀ * familyMixedDeriv û 1 3 k₀ z + 6 * familyMixedDeriv û 0 3 k₀ z +
        4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃k z + 6 * k₀ ^ 2 * iteratedDeriv 4 ξ₃ z +
        2 * σ * k₀ * iteratedDeriv 2 ξ₃k z + σ * iteratedDeriv 2 ξ₃ z +
        σ * k₀ * familyMixedDeriv û 3 1 k₀ z + (5 / 2 : ℝ) * σ * familyMixedDeriv û 2 1 k₀ z +
        (1 / 2 : ℝ) * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃ z +
        (1 / 2 : ℝ) * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k z := by rfl

@[simp] theorem normalFormUpsilon_apply (σ k₀ : ℝ) (V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) (z : ℝ) :
    normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k z =
      2 * k₀ ^ 3 * familyMixedDeriv û 3 3 k₀ z + 15 * k₀ ^ 2 * familyMixedDeriv û 2 3 k₀ z +
        24 * k₀ * familyMixedDeriv û 1 3 k₀ z + 6 * familyMixedDeriv û 0 3 k₀ z +
        4 * k₀ ^ 3 * iteratedDeriv 4 ξ₃k z + 6 * k₀ ^ 2 * iteratedDeriv 4 ξ₃ z +
        2 * σ * k₀ * iteratedDeriv 2 ξ₃k z + σ * iteratedDeriv 2 ξ₃ z +
        σ * k₀ * familyMixedDeriv û 3 1 k₀ z + 5 / 2 * σ * familyMixedDeriv û 2 1 k₀ z +
        2⁻¹ * V'''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z ^ 2 * ξ₃ z +
        2⁻¹ * V''' (û k₀ z) * familyMixedDeriv û 2 0 k₀ z * ξ₃ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₃k z := by
  rw [normalFormUpsilon_def]; simp only [one_div]

/-- Normal-form dispersion vector `𝒯` from `(B-4)`. -/
noncomputable def normalFormDispersionVec (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₄ : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * k₀ ^ 3 * iteratedDeriv 3 ξ₄ z + 2 * σ * k₀ * deriv ξ₄ z +
    6 * k₀ ^ 2 * iteratedDeriv 2 ξ₃ z + σ * ξ₃ z +
    4 * k₀ * familyMixedDeriv û 1 1 k₀ z + familyMixedDeriv û 0 1 k₀ z

theorem normalFormDispersionVec_def (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ ξ₄ : ℝ → ℝ) :
    normalFormDispersionVec σ k₀ û ξ₃ ξ₄ = fun z ↦
      4 * k₀ ^ 3 * iteratedDeriv 3 ξ₄ z + 2 * σ * k₀ * deriv ξ₄ z +
        6 * k₀ ^ 2 * iteratedDeriv 2 ξ₃ z + σ * ξ₃ z +
        4 * k₀ * familyMixedDeriv û 1 1 k₀ z + familyMixedDeriv û 0 1 k₀ z := by rfl

@[simp] theorem normalFormDispersionVec_apply (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₄ : ℝ → ℝ) (z : ℝ) :
    normalFormDispersionVec σ k₀ û ξ₃ ξ₄ z =
      4 * k₀ ^ 3 * iteratedDeriv 3 ξ₄ z + 2 * σ * k₀ * deriv ξ₄ z +
        6 * k₀ ^ 2 * iteratedDeriv 2 ξ₃ z + σ * ξ₃ z +
        4 * k₀ * familyMixedDeriv û 1 1 k₀ z + familyMixedDeriv û 0 1 k₀ z := by rfl

/-- `q_X^2` component of `Solv` at `O(ε⁴)`. -/
noncomputable def solvQ1Sq (σ k₀ : ℝ) (V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k z + 2 * σ * k₀ * deriv ξ₃k z +
    6 * k₀ ^ 2 * iteratedDeriv 3 ξ₃ z + σ * deriv ξ₃ z +
    6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
    12 * k₀ * familyMixedDeriv û 1 2 k₀ z + 3 * familyMixedDeriv û 0 2 k₀ z +
    (1 / 2 : ℝ) * V''' (û k₀ z) * ξ₃ z ^ 2

theorem solvQ1Sq_def (σ k₀ : ℝ) (V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ ξ₃k : ℝ → ℝ) :
    solvQ1Sq σ k₀ V''' û ξ₃ ξ₃k = fun z ↦
      4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k z + 2 * σ * k₀ * deriv ξ₃k z +
        6 * k₀ ^ 2 * iteratedDeriv 3 ξ₃ z + σ * deriv ξ₃ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
        12 * k₀ * familyMixedDeriv û 1 2 k₀ z + 3 * familyMixedDeriv û 0 2 k₀ z +
        (1 / 2 : ℝ) * V''' (û k₀ z) * ξ₃ z ^ 2 := by rfl

@[simp] theorem solvQ1Sq_apply (σ k₀ : ℝ) (V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) (z : ℝ) :
    solvQ1Sq σ k₀ V''' û ξ₃ ξ₃k z =
      4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k z + 2 * σ * k₀ * deriv ξ₃k z +
        6 * k₀ ^ 2 * iteratedDeriv 3 ξ₃ z + σ * deriv ξ₃ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
        12 * k₀ * familyMixedDeriv û 1 2 k₀ z + 3 * familyMixedDeriv û 0 2 k₀ z +
        2⁻¹ * V''' (û k₀ z) * ξ₃ z ^ 2 := by
  rw [solvQ1Sq_def]; simp only [one_div]

/-- `q q_{XX}` component of `Solv` at `O(ε⁴)`. -/
noncomputable def solvQQ2 (σ k₀ : ℝ) (V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k ξ₄ : ℝ → ℝ) (z : ℝ) : ℝ :=
  4 * k₀ ^ 3 * iteratedDeriv 4 ξ₄ z + 2 * σ * k₀ * iteratedDeriv 2 ξ₄ z +
    4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k z + 2 * σ * k₀ * deriv ξ₃k z +
    12 * k₀ ^ 2 * iteratedDeriv 3 ξ₃ z + 2 * σ * deriv ξ₃ z +
    6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
    16 * k₀ * familyMixedDeriv û 1 2 k₀ z + 4 * familyMixedDeriv û 0 2 k₀ z +
    V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄ z

theorem solvQQ2_def (σ k₀ : ℝ) (V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ ξ₃k ξ₄ : ℝ → ℝ) :
    solvQQ2 σ k₀ V''' û ξ₃ ξ₃k ξ₄ = fun z ↦
      4 * k₀ ^ 3 * iteratedDeriv 4 ξ₄ z + 2 * σ * k₀ * iteratedDeriv 2 ξ₄ z +
        4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k z + 2 * σ * k₀ * deriv ξ₃k z +
        12 * k₀ ^ 2 * iteratedDeriv 3 ξ₃ z + 2 * σ * deriv ξ₃ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
        16 * k₀ * familyMixedDeriv û 1 2 k₀ z + 4 * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄ z := by rfl

@[simp] theorem solvQQ2_apply (σ k₀ : ℝ) (V''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k ξ₄ : ℝ → ℝ) (z : ℝ) :
    solvQQ2 σ k₀ V''' û ξ₃ ξ₃k ξ₄ z =
      4 * k₀ ^ 3 * iteratedDeriv 4 ξ₄ z + 2 * σ * k₀ * iteratedDeriv 2 ξ₄ z +
        4 * k₀ ^ 3 * iteratedDeriv 3 ξ₃k z + 2 * σ * k₀ * deriv ξ₃k z +
        12 * k₀ ^ 2 * iteratedDeriv 3 ξ₃ z + 2 * σ * deriv ξ₃ z +
        6 * k₀ ^ 2 * familyMixedDeriv û 2 2 k₀ z + σ * familyMixedDeriv û 2 0 k₀ z +
        16 * k₀ * familyMixedDeriv û 1 2 k₀ z + 4 * familyMixedDeriv û 0 2 k₀ z +
        V''' (û k₀ z) * familyMixedDeriv û 1 0 k₀ z * ξ₄ z := by rfl

/-- Total `Solv` remainder at `O(ε⁴)` consisting of the `q^4`, `q_X^2`, and `q q_{XX}` terms. -/
noncomputable def normalFormSolv (σ k₀ : ℝ) (V'' V''' V'''' V''''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (q ξ₃ ξ₃k ξ₄ : ℝ → ℝ) (X z : ℝ) : ℝ :=
  q X ^ 4 * ((1 / 24 : ℝ) * pdeParamDeriv4 σ k₀ V'' V''' V'''' V''''' û z) +
    deriv q X ^ 2 * solvQ1Sq σ k₀ V''' û ξ₃ ξ₃k z +
    (q X * iteratedDeriv 2 q X) * solvQQ2 σ k₀ V''' û ξ₃ ξ₃k ξ₄ z

theorem normalFormSolv_def (σ k₀ : ℝ) (V'' V''' V'''' V''''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (q ξ₃ ξ₃k ξ₄ : ℝ → ℝ) (X : ℝ) :
    normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃ ξ₃k ξ₄ X = fun z ↦
      q X ^ 4 * ((1 / 24 : ℝ) * pdeParamDeriv4 σ k₀ V'' V''' V'''' V''''' û z) +
        deriv q X ^ 2 * solvQ1Sq σ k₀ V''' û ξ₃ ξ₃k z +
        (q X * iteratedDeriv 2 q X) * solvQQ2 σ k₀ V''' û ξ₃ ξ₃k ξ₄ z := by rfl

@[simp] theorem normalFormSolv_apply (σ k₀ : ℝ) (V'' V''' V'''' V''''' : ℝ → ℝ)
    (û : ℝ → ℝ → ℝ) (q ξ₃ ξ₃k ξ₄ : ℝ → ℝ) (X z : ℝ) :
    normalFormSolv σ k₀ V'' V''' V'''' V''''' û q ξ₃ ξ₃k ξ₄ X z =
      q X ^ 4 * (24⁻¹ * pdeParamDeriv4 σ k₀ V'' V''' V'''' V''''' û z) +
        deriv q X ^ 2 * solvQ1Sq σ k₀ V''' û ξ₃ ξ₃k z +
        q X * iteratedDeriv 2 q X * solvQQ2 σ k₀ V''' û ξ₃ ξ₃k ξ₄ z := by
  rw [normalFormSolv_def]; simp only [one_div]

/-- Multiscale ansatz `û(k₀ + ε q(X), Z) + ε² (w₂(Z, X) + ε w₃(Z, X) + ε² w₄(Z, X))`. -/
noncomputable def multiscaleAnsatz (k₀ : ℝ) (û : ℝ → ℝ → ℝ) (q : ℝ → ℝ)
    (w₂ w₃ w₄ : ℝ → ℝ → ℝ) (ε Z X : ℝ) : ℝ :=
  û (k₀ + ε * q X) Z + ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X)

theorem multiscaleAnsatz_def (k₀ : ℝ) (û : ℝ → ℝ → ℝ) (q : ℝ → ℝ) (w₂ w₃ w₄ : ℝ → ℝ → ℝ)
    (ε Z X : ℝ) :
    multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X =
      û (k₀ + ε * q X) Z + ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X) := by rfl

@[simp] theorem multiscaleAnsatz_apply (k₀ : ℝ) (û : ℝ → ℝ → ℝ) (q : ℝ → ℝ)
    (w₂ w₃ w₄ : ℝ → ℝ → ℝ) (ε Z X : ℝ) :
    multiscaleAnsatz k₀ û q w₂ w₃ w₄ ε Z X =
      û (k₀ + ε * q X) Z + ε ^ 2 * (w₂ Z X + ε * w₃ Z X + ε ^ 2 * w₄ Z X) := by rfl

/-- Scalar cubic normal-form coefficient `κ = ⟪û_z, Υ⟫` (`(B-4)` / `(C-1)`). -/
noncomputable def kappaCoeff (σ k₀ : ℝ) (V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) : ℝ :=
  periodicInnerProd (deriv (û k₀)) (normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k)

theorem kappaCoeff_def (σ k₀ : ℝ) (V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) :
    kappaCoeff σ k₀ V''' V'''' û ξ₃ ξ₃k =
      periodicInnerProd (deriv (û k₀)) (normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k) := by rfl

@[simp] theorem kappaCoeff_apply (σ k₀ : ℝ) (V''' V'''' : ℝ → ℝ) (û : ℝ → ℝ → ℝ)
    (ξ₃ ξ₃k : ℝ → ℝ) :
    kappaCoeff σ k₀ V''' V'''' û ξ₃ ξ₃k =
      periodicInnerProd (deriv (û k₀)) (normalFormUpsilon σ k₀ V''' V'''' û ξ₃ ξ₃k) := by rfl

/-- Scalar third-order dispersion coefficient `𝒦 = ⟪û_z, 𝒯⟫` (`(B-4)`). -/
noncomputable def scriptKCoeff (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ ξ₄ : ℝ → ℝ) : ℝ :=
  periodicInnerProd (deriv (û k₀)) (normalFormDispersionVec σ k₀ û ξ₃ ξ₄)

theorem scriptKCoeff_def (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ ξ₄ : ℝ → ℝ) :
    scriptKCoeff σ k₀ û ξ₃ ξ₄ =
      periodicInnerProd (deriv (û k₀)) (normalFormDispersionVec σ k₀ û ξ₃ ξ₄) := by rfl

@[simp] theorem scriptKCoeff_apply (σ k₀ : ℝ) (û : ℝ → ℝ → ℝ) (ξ₃ ξ₄ : ℝ → ℝ) :
    scriptKCoeff σ k₀ û ξ₃ ξ₄ =
      periodicInnerProd (deriv (û k₀)) (normalFormDispersionVec σ k₀ û ξ₃ ξ₄) := by rfl

end MultiscaleTaylorJet

/-! ### 3. Identification of `𝒦` (`scriptKCoeff`) with `floquetTerminationCoeff` -/

section ScriptKAndTermination

private lemma deriv_iteratedDeriv_eq (f : ℝ → ℝ) (m : ℕ) :
    iteratedDeriv m (deriv f) = iteratedDeriv (m + 1) f :=
  funext fun z ↦ congrFun (iteratedDeriv_succ' (n := m) (f := f)).symm z

private lemma familyMixedDeriv_deriv_iteratedDeriv_nf {n m r : ℕ} (û : ℝ → ℝ → ℝ) (k z : ℝ) :
    iteratedDeriv r (familyMixedDeriv û n m k) z = familyMixedDeriv û n (m + r) k z := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ',
      show deriv (familyMixedDeriv û n m k) = familyMixedDeriv û n (m + 1) k from
        funext fun w ↦ (familyMixedDeriv_succ_snd û n m k w).symm,
      ih, show m + 1 + r = m + (r + 1) by omega]

/-- **Normal-form dispersion coefficient `𝒦` equals `floquetTerminationCoeff`**:
the vector `normalFormDispersionVec` (`𝒯`, `(B-4)`) matches
`M₁ ξ₄ + M₂ ξ₃ + M₃ û_k + M₄ û_z`, so `scriptKCoeff = floquetTerminationCoeff` (`(3.16)`). -/
theorem scriptKCoeff_eq_floquetTerminationCoeff {σ k₀ : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (ξ₃ ξ₄ : SmoothPeriodic) :
    scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
      floquetTerminationCoeff σ k₀ (periodicDerivOp (smoothPeriodicSlice hk hu hper))
        (smoothPeriodicParamDeriv hI hk hu hper) ξ₃ ξ₄ := by
  let us := smoothPeriodicSlice hk hu hper
  let uk := smoothPeriodicParamDeriv hI hk hu hper
  have hus : us.1 = û k₀ := funext (smoothPeriodicSlice_apply hk hu hper)
  have h1 : (periodicDerivOp us).1 = deriv (û k₀) := funext fun z ↦ by
    rw [periodicDerivOp_apply, hus]
  have huk : uk.1 = familyMixedDeriv û 1 0 k₀ := funext fun w ↦ by
    rw [smoothPeriodicParamDeriv_apply, familyMixedDeriv_one_zero]
  have h2 : deriv uk.1 = familyMixedDeriv û 1 1 k₀ := funext fun z ↦ by
    rw [huk, ← familyMixedDeriv_succ_snd û 1 0 k₀ z]
  have hvec : (floquetPencilCoeff σ k₀ 0 1 ξ₄ + floquetPencilCoeff σ k₀ 0 2 ξ₃ +
      floquetPencilCoeff σ k₀ 0 3 uk + floquetPencilCoeff σ k₀ 0 4 (periodicDerivOp us)).1 =
      normalFormDispersionVec σ k₀ û ξ₃.1 ξ₄.1 := funext fun z ↦ by
    simp only [Submodule.coe_add, Pi.add_apply, floquetPencilCoeff_one_apply,
      floquetPencilCoeff_two_apply, floquetPencilCoeff_three_apply,
      floquetPencilCoeff_four_apply, normalFormDispersionVec_apply, h2, h1,
      familyMixedDeriv_zero_one]
    ring
  rw [scriptKCoeff_apply, floquetTerminationCoeff_apply, periodicBilinForm_apply, hvec, h1]

/-- **Integration-by-parts formula `(3.16)`** for `scriptKCoeff`. -/
theorem scriptKCoeff_eq_ibp {σ k₀ : ℝ} {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I)
    {û : ℝ → ℝ → ℝ} (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (ξ₃ ξ₄ : SmoothPeriodic) :
    scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
      -4 * k₀ ^ 3 * periodicInnerProd (iteratedDeriv 4 (û k₀)) ξ₄.1 -
      2 * σ * k₀ * periodicInnerProd (iteratedDeriv 2 (û k₀)) ξ₄.1 +
      6 * k₀ ^ 2 * periodicInnerProd (iteratedDeriv 3 (û k₀)) ξ₃.1 +
      σ * periodicInnerProd (deriv (û k₀)) ξ₃.1 -
      4 * k₀ * periodicInnerProd (iteratedDeriv 2 (û k₀))
        (smoothPeriodicParamDeriv hI hk hu hper).1 +
      periodicInnerProd (deriv (û k₀)) (deriv (û k₀)) := by
  have hus : (smoothPeriodicSlice hk hu hper).1 = û k₀ :=
    funext (smoothPeriodicSlice_apply hk hu hper)
  rw [scriptKCoeff_eq_floquetTerminationCoeff hI hk hu hper ξ₃ ξ₄,
    floquetTerminationCoeff_eq_ibp, hus]

/-- **Gauge invariance of `scriptKCoeff`**: under simple kernel `ker L(0) = ℝ ∙ û_z`,
`scriptKCoeff` equals `floquetTerminationCoeff` on any length-4 Jordan chain starting at `û_z`. -/
theorem scriptKCoeff_eq_floquetTerminationCoeff_of_chain {σ k₀ : ℝ} {V' V'' : ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hk : k₀ ∈ I) {û : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ ∞ (Function.uncurry û) (I ×ˢ Set.univ))
    (hV' : ∀ y, HasDerivAt V' (V'' y) y)
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {Vpp : SmoothPeriodic} (hVpp : ∀ z, Vpp.1 z = V'' (û k₀ z))
    (hker : LinearMap.ker (floquetPencilCoeff σ k₀ Vpp 0) =
      Submodule.span ℝ {periodicDerivOp (smoothPeriodicSlice hk hu hper)})
    {ξ₃ ξ₄ ξ₂' ξ₃' ξ₄' : SmoothPeriodic}
    (h3 : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₃.1 z = xi3Forcing σ k₀ û z)
    (h4 : ∀ z, rescaledLinOp σ k₀ V'' (û k₀) ξ₄.1 z = xi4Forcing σ k₀ û ξ₃.1 z)
    (h2' : floquetPencilCoeff σ k₀ Vpp 0 ξ₂' =
      -floquetPencilCoeff σ k₀ Vpp 1 (periodicDerivOp (smoothPeriodicSlice hk hu hper)))
    (h3' : floquetPencilCoeff σ k₀ Vpp 0 ξ₃' =
      -floquetPencilCoeff σ k₀ Vpp 1 ξ₂' -
        floquetPencilCoeff σ k₀ Vpp 2 (periodicDerivOp (smoothPeriodicSlice hk hu hper)))
    (h4' : floquetPencilCoeff σ k₀ Vpp 0 ξ₄' =
      -floquetPencilCoeff σ k₀ Vpp 1 ξ₃' - floquetPencilCoeff σ k₀ Vpp 2 ξ₂' -
        floquetPencilCoeff σ k₀ Vpp 3 (periodicDerivOp (smoothPeriodicSlice hk hu hper))) :
    scriptKCoeff σ k₀ û ξ₃.1 ξ₄.1 =
      floquetTerminationCoeff σ k₀ (periodicDerivOp (smoothPeriodicSlice hk hu hper))
        ξ₂' ξ₃' ξ₄' := by
  let us := smoothPeriodicSlice hk hu hper
  let uk := smoothPeriodicParamDeriv hI hk hu hper
  let ξ₁ := periodicDerivOp us
  have hus : us.1 = û k₀ := funext (smoothPeriodicSlice_apply hk hu hper)
  have hξ₁_fn : ξ₁.1 = deriv (û k₀) := funext fun w ↦ by rw [periodicDerivOp_apply, hus]
  have huk_fn : uk.1 = familyMixedDeriv û 1 0 k₀ := funext fun w ↦ by
    rw [smoothPeriodicParamDeriv_apply, familyMixedDeriv_one_zero]
  have h2 : floquetPencilCoeff σ k₀ Vpp 0 uk = -floquetPencilCoeff σ k₀ Vpp 1 ξ₁ :=
    floquet_paramDeriv_solves_xi2 hI hk hu hV' hper hres hVpp
  have h3_p : floquetPencilCoeff σ k₀ Vpp 0 ξ₃ =
      -floquetPencilCoeff σ k₀ Vpp 1 uk - floquetPencilCoeff σ k₀ Vpp 2 ξ₁ := by
    ext z
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, h3 z, Submodule.coe_sub,
      Submodule.coe_neg, Pi.sub_apply, Pi.neg_apply, floquetPencilCoeff_one_apply,
      floquetPencilCoeff_two_apply, xi3Forcing_apply]
    have hd1 : deriv uk.1 z = familyMixedDeriv û 1 1 k₀ z := by
      rw [huk_fn, ← familyMixedDeriv_succ_snd û 1 0 k₀ z]
    have hd3 : iteratedDeriv 3 uk.1 z = familyMixedDeriv û 1 3 k₀ z := by
      rw [huk_fn, familyMixedDeriv_deriv_iteratedDeriv_nf (n := 1) (m := 0) (r := 3) û k₀ z]
    have hξ₁_0 : ξ₁.1 z = familyMixedDeriv û 0 1 k₀ z := by
      rw [hξ₁_fn, familyMixedDeriv_zero_one]
    have hξ₁_2 : iteratedDeriv 2 ξ₁.1 z = familyMixedDeriv û 0 3 k₀ z := by
      rw [hξ₁_fn, deriv_iteratedDeriv_eq, ← familyMixedDeriv_zero_fst û 3 k₀ z]
    rw [hd1, hd3, hξ₁_0, hξ₁_2]; ring
  have h4_p : floquetPencilCoeff σ k₀ Vpp 0 ξ₄ =
      -floquetPencilCoeff σ k₀ Vpp 1 ξ₃ - floquetPencilCoeff σ k₀ Vpp 2 uk -
        floquetPencilCoeff σ k₀ Vpp 3 ξ₁ := by
    ext z
    rw [← rescaledLinOp_eq_floquetPencilCoeff hVpp z, h4 z, Submodule.coe_sub,
      Submodule.coe_sub, Submodule.coe_neg, Pi.sub_apply, Pi.sub_apply, Pi.neg_apply,
      floquetPencilCoeff_one_apply, floquetPencilCoeff_two_apply, floquetPencilCoeff_three_apply,
      xi4Forcing_apply]
    have hξ₁_1 : deriv ξ₁.1 z = familyMixedDeriv û 0 2 k₀ z := by
      rw [hξ₁_fn, ← iteratedDeriv_one (f := û k₀), ← iteratedDeriv_succ,
        ← familyMixedDeriv_zero_fst û 2 k₀ z]
    have huk0 : uk.1 z = familyMixedDeriv û 1 0 k₀ z := by rw [huk_fn]
    have huk2 : iteratedDeriv 2 uk.1 z = familyMixedDeriv û 1 2 k₀ z := by
      rw [huk_fn, familyMixedDeriv_deriv_iteratedDeriv_nf (n := 1) (m := 0) (r := 2) û k₀ z]
    rw [hξ₁_1, huk0, huk2]; ring
  rw [scriptKCoeff_eq_floquetTerminationCoeff hI hk hu hper ξ₃ ξ₄,
    floquetTerminationCoeff_gauge_invariant hker h2' h3' h4' h2 h3_p h4_p]

end ScriptKAndTermination

/-! ### 4. Codimension-2 Normal Forms `(4.1)`, `(4.4)`, Steady Cahn–Hilliard `(7.1)` & `(1.12)` -/

section NormalFormEquations

/-- Codimension-two normal-form residual `(4.1)`:
`(1/2) A_{kkk}(k₀) q² q_X + 𝒦 q_{XXX}`. -/
noncomputable def codim2NormalFormResidual (𝒦 Akkk : ℝ) (q : ℝ → ℝ) (X : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Akkk * q X ^ 2 * deriv q X + 𝒦 * iteratedDeriv 3 q X

theorem codim2NormalFormResidual_def (𝒦 Akkk : ℝ) (q : ℝ → ℝ) :
    codim2NormalFormResidual 𝒦 Akkk q = fun X ↦
      (1 / 2 : ℝ) * Akkk * q X ^ 2 * deriv q X + 𝒦 * iteratedDeriv 3 q X := by rfl

@[simp] theorem codim2NormalFormResidual_apply (𝒦 Akkk : ℝ) (q : ℝ → ℝ) (X : ℝ) :
    codim2NormalFormResidual 𝒦 Akkk q X =
      2⁻¹ * Akkk * q X ^ 2 * deriv q X + 𝒦 * iteratedDeriv 3 q X := by
  rw [codim2NormalFormResidual_def, one_div]

/-- Unfolded codimension-two normal-form residual `(4.4)`:
`(1/2) A_{kkk}(k₀) q² q_X + α q_X + β q q_X + 𝒦 q_{XXX}`. -/
noncomputable def unfoldedCodim2NormalFormResidual (𝒦 Akkk α β : ℝ) (q : ℝ → ℝ) (X : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Akkk * q X ^ 2 * deriv q X + α * deriv q X + β * q X * deriv q X +
    𝒦 * iteratedDeriv 3 q X

theorem unfoldedCodim2NormalFormResidual_def (𝒦 Akkk α β : ℝ) (q : ℝ → ℝ) :
    unfoldedCodim2NormalFormResidual 𝒦 Akkk α β q = fun X ↦
      (1 / 2 : ℝ) * Akkk * q X ^ 2 * deriv q X + α * deriv q X + β * q X * deriv q X +
        𝒦 * iteratedDeriv 3 q X := by rfl

@[simp] theorem unfoldedCodim2NormalFormResidual_apply (𝒦 Akkk α β : ℝ) (q : ℝ → ℝ)
    (X : ℝ) :
    unfoldedCodim2NormalFormResidual 𝒦 Akkk α β q X =
      2⁻¹ * Akkk * q X ^ 2 * deriv q X + α * deriv q X + β * q X * deriv q X +
        𝒦 * iteratedDeriv 3 q X := by
  rw [unfoldedCodim2NormalFormResidual_def, one_div]

/-- Codimension-two normal form `(4.1)` is the `α = β = 0` specialization of `(4.4)`. -/
theorem codim2NormalFormResidual_eq_unfolded_zero (𝒦 Akkk : ℝ) (q : ℝ → ℝ) (X : ℝ) :
    codim2NormalFormResidual 𝒦 Akkk q X =
      unfoldedCodim2NormalFormResidual 𝒦 Akkk 0 0 q X := by
  simp

/-- Time-dependent Cahn–Hilliard space-time modulation residual `(7.1)`:
`q_T - (𝒦 q_{XX} + (1/6) A_{kkk} q^3)_{XX}`. -/
noncomputable def cahnHilliardResidual (𝒦 Akkk : ℝ) (q : ℝ → ℝ → ℝ) (X T : ℝ) : ℝ :=
  deriv (fun t ↦ q X t) T -
    iteratedDeriv 2 (fun x ↦ 𝒦 * iteratedDeriv 2 (fun y ↦ q y T) x +
      (1 / 6 : ℝ) * Akkk * q x T ^ 3) X

theorem cahnHilliardResidual_def (𝒦 Akkk : ℝ) (q : ℝ → ℝ → ℝ) :
    cahnHilliardResidual 𝒦 Akkk q = fun X T ↦
      deriv (fun t ↦ q X t) T -
        iteratedDeriv 2 (fun x ↦ 𝒦 * iteratedDeriv 2 (fun y ↦ q y T) x +
          (1 / 6 : ℝ) * Akkk * q x T ^ 3) X := by rfl

@[simp] theorem cahnHilliardResidual_apply (𝒦 Akkk : ℝ) (q : ℝ → ℝ → ℝ) (X T : ℝ) :
    cahnHilliardResidual 𝒦 Akkk q X T =
      deriv (fun t ↦ q X t) T -
        iteratedDeriv 2 (fun x ↦ 𝒦 * iteratedDeriv 2 (fun y ↦ q y T) x +
          6⁻¹ * Akkk * q x T ^ 3) X := by
  rw [cahnHilliardResidual_def, one_div]

/-- A time-independent profile `q₀(X)` solves Cahn–Hilliard `(7.1)` iff
`(𝒦 q₀'' + (1/6) A_{kkk} q₀³)'' = 0`. -/
theorem cahnHilliardResidual_steady_iff (𝒦 Akkk : ℝ) (q₀ : ℝ → ℝ) (X T : ℝ) :
    cahnHilliardResidual 𝒦 Akkk (fun x _ ↦ q₀ x) X T = 0 ↔
      iteratedDeriv 2 (fun x ↦ 𝒦 * iteratedDeriv 2 q₀ x +
        (1 / 6 : ℝ) * Akkk * q₀ x ^ 3) X = 0 := by
  rw [cahnHilliardResidual_def]
  simp only [deriv_const', zero_sub, neg_eq_zero]

/-- Any `C³` profile solving the integrated steady normal form `𝒦 q₀'' + (1/6) A_{kkk} q₀³ + I = 0`
simultaneously solves steady Cahn–Hilliard `(7.1)` and the codimension-two normal form `(4.1)`. -/
theorem cahnHilliardResidual_steady_of_integrated_ode (𝒦 Akkk I : ℝ) {q₀ : ℝ → ℝ}
    (hq0 : ∀ x, DifferentiableAt ℝ q₀ x ∧ DifferentiableAt ℝ (iteratedDeriv 2 q₀) x)
    (hode : ∀ x, 𝒦 * iteratedDeriv 2 q₀ x + (1 / 6 : ℝ) * Akkk * q₀ x ^ 3 + I = 0)
    (X T : ℝ) :
    cahnHilliardResidual 𝒦 Akkk (fun x _ ↦ q₀ x) X T = 0 ∧
      codim2NormalFormResidual 𝒦 Akkk q₀ X = 0 := by
  have hconst : (fun x ↦ 𝒦 * iteratedDeriv 2 q₀ x + (1 / 6 : ℝ) * Akkk * q₀ x ^ 3) =
      fun _ ↦ -I := funext fun x ↦ by linarith [hode x]
  refine ⟨(cahnHilliardResidual_steady_iff 𝒦 Akkk q₀ X T).mpr ?_, ?_⟩
  · rw [hconst, iteratedDeriv_const]; simp
  · have hd : HasDerivAt (fun x ↦ 𝒦 * iteratedDeriv 2 q₀ x + (1 / 6 : ℝ) * Akkk * q₀ x ^ 3 + I)
        (codim2NormalFormResidual 𝒦 Akkk q₀ X) X := by
      have hd0 := (hq0 X).1.hasDerivAt
      have hd2 : HasDerivAt (iteratedDeriv 2 q₀) (iteratedDeriv 3 q₀ X) X := by
        rw [iteratedDeriv_succ (n := 2)]; exact (hq0 X).2.hasDerivAt
      have hterm := hd2.const_mul 𝒦 |>.fun_add
        ((hd0.fun_pow 3).const_mul ((1 / 6 : ℝ) * Akkk)) |>.fun_add (hasDerivAt_const X I)
      refine hterm.congr_deriv ?_; rw [codim2NormalFormResidual_def]; ring
    have h0 : deriv (fun x ↦ 𝒦 * iteratedDeriv 2 q₀ x + (1 / 6 : ℝ) * Akkk * q₀ x ^ 3 + I) X =
        0 := by
      rw [show (fun x ↦ 𝒦 * iteratedDeriv 2 q₀ x + (1 / 6 : ℝ) * Akkk * q₀ x ^ 3 + I) =
          fun _ ↦ 0 from funext hode, deriv_const]
    exact hd.deriv.symm.trans h0

/-- **Newton's-law / averaged-Lagrangian relation (`L389–393`)**: defining
`F(q) = L̄(k₀ + ε^ρ q)`, we have `F'(q) = ε^ρ * A(k₀ + ε^ρ q)` along any smooth periodic branch
solving `(3.2)`, so `ε^{2ν + 2ρ} 𝒦 q_{XX} = -F'(q)` matches
`ε^ρ (ε^{2ν + ρ} 𝒦 q_{XX} + A(k₀ + ε^ρ q)) = 0`. -/
theorem action_newton_law_eq {σ : ℝ} {V V' : ℝ → ℝ} {û : ℝ → ℝ → ℝ}
    {I : Set ℝ} (hI : IsOpen I) (hu : ContDiffOn ℝ 4 (Function.uncurry û) (I ×ˢ Set.univ))
    (hV : ∀ y, HasDerivAt V (V' y) y) (hVc : Continuous V')
    (hper : ∀ k' ∈ I, Function.Periodic (û k') (2 * Real.pi))
    (hres : ∀ k' ∈ I, ∀ z, rescaledFourthOrderResidual σ V' k' (û k') z = 0)
    {k₀ ε q 𝒦 qXX : ℝ} {ρ ν : ℕ} (hkq : k₀ + ε ^ ρ * q ∈ I) :
    HasDerivAt (fun r ↦ avgPeriodicLagrangian σ V (k₀ + ε ^ ρ * r) (û (k₀ + ε ^ ρ * r)))
        (ε ^ ρ * periodicAction σ (k₀ + ε ^ ρ * q) (û (k₀ + ε ^ ρ * q))) q ∧
      (ε ^ (2 * ν + 2 * ρ) * 𝒦 * qXX =
        -(ε ^ ρ * periodicAction σ (k₀ + ε ^ ρ * q) (û (k₀ + ε ^ ρ * q))) ↔
        ε ^ ρ * (ε ^ (2 * ν + ρ) * 𝒦 * qXX +
          periodicAction σ (k₀ + ε ^ ρ * q) (û (k₀ + ε ^ ρ * q))) = 0) := by
  have hdL := hasDerivAt_avgPeriodicLagrangian_eq_periodicAction hI hkq hu hV hVc hper (hres _ hkq)
  have haff : HasDerivAt (fun r : ℝ ↦ k₀ + ε ^ ρ * r) (ε ^ ρ) q := by
    refine ((hasDerivAt_const q k₀).fun_add
      ((hasDerivAt_id' q).const_mul (ε ^ ρ))).congr_deriv ?_
    ring
  have hc0 := (hdL.comp q haff).congr_deriv (mul_comm _ _)
  have hc : HasDerivAt
      (fun r ↦ avgPeriodicLagrangian σ V (k₀ + ε ^ ρ * r) (û (k₀ + ε ^ ρ * r)))
      (ε ^ ρ * periodicAction σ (k₀ + ε ^ ρ * q) (û (k₀ + ε ^ ρ * q))) q := by
    simpa only [Function.comp_def] using hc0
  refine ⟨hc, ?_⟩
  have heq : ε ^ (2 * ν + 2 * ρ) * 𝒦 * qXX +
      ε ^ ρ * periodicAction σ (k₀ + ε ^ ρ * q) (û (k₀ + ε ^ ρ * q)) =
      ε ^ ρ * (ε ^ (2 * ν + ρ) * 𝒦 * qXX +
        periodicAction σ (k₀ + ε ^ ρ * q) (û (k₀ + ε ^ ρ * q))) := by
    rw [show 2 * ν + 2 * ρ = ρ + (2 * ν + ρ) by omega, pow_add]; ring
  constructor <;> intro h <;> linarith

/-- **Concrete elementary non-vacuous witness for `(4.1)` and steady `(7.1)`**: on `X ∈ (-2, ∞)`,
`q₀(X) = (X + 2)⁻¹` satisfies `codim2NormalFormResidual 1 (-12) q₀ X = 0` and
`cahnHilliardResidual 1 (-12) (fun x _ ↦ q₀ x) X T = 0`, with `q₀ 0 = 1/2 ≠ 0` and
`deriv q₀ 0 = -1/4 ≠ 0`. -/
theorem codim2_and_cahnHilliard_nonvacuous_witness :
    let q₀ : ℝ → ℝ := fun X ↦ (X + 2)⁻¹
    q₀ 0 = 1 / 2 ∧ deriv q₀ 0 = -(1 / 4) ∧
    ∀ X T : ℝ, -2 < X →
      cahnHilliardResidual 1 (-12) (fun x _ ↦ q₀ x) X T = 0 ∧
      codim2NormalFormResidual 1 (-12) q₀ X = 0 := by
  intro q₀
  have hd1 : ∀ x : ℝ, -2 < x → HasDerivAt q₀ (-((x + 2) ^ 2)⁻¹) x := fun x hx ↦ by
    have hne : x + 2 ≠ 0 := by linarith
    have hadd : HasDerivAt (fun y : ℝ ↦ y + 2) 1 x := by
      simpa using (hasDerivAt_id x).add_const 2
    refine (hadd.inv hne).congr_deriv ?_; ring
  have hd2 : ∀ x : ℝ, -2 < x → HasDerivAt (deriv q₀) (2 * ((x + 2) ^ 3)⁻¹) x := fun x hx ↦ by
    have hne : x + 2 ≠ 0 := by linarith
    have hev : deriv q₀ =ᶠ[𝓝 x] fun y ↦ -((y + 2) ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy; exact (hd1 y hy).deriv
    have hpow : HasDerivAt (fun y : ℝ ↦ (y + 2) ^ 2) (2 * (x + 2)) x := by
      have hadd : HasDerivAt (fun y : ℝ ↦ y + 2) 1 x := by
        simpa using (hasDerivAt_id x).add_const 2
      simpa using hadd.fun_pow 2
    have hinv := (hasDerivAt_inv (pow_ne_zero 2 hne)).comp x hpow |>.neg
    refine hinv.congr_of_eventuallyEq hev |>.congr_deriv ?_
    field_simp
  have hd3 : ∀ x : ℝ, -2 < x → HasDerivAt (iteratedDeriv 2 q₀) (-6 * ((x + 2) ^ 4)⁻¹) x :=
    fun x hx ↦ by
      have hne : x + 2 ≠ 0 := by linarith
      have hev : iteratedDeriv 2 q₀ =ᶠ[𝓝 x] fun y ↦ 2 * ((y + 2) ^ 3)⁻¹ := by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2 y hy).deriv
      have hpow : HasDerivAt (fun y : ℝ ↦ (y + 2) ^ 3) (3 * (x + 2) ^ 2) x := by
        have hadd : HasDerivAt (fun y : ℝ ↦ y + 2) 1 x := by
          simpa using (hasDerivAt_id x).add_const 2
        simpa using hadd.fun_pow 3
      have hinv := ((hasDerivAt_inv (pow_ne_zero 3 hne)).comp x hpow).const_mul 2
      refine hinv.congr_of_eventuallyEq hev |>.congr_deriv ?_
      field_simp; ring
  have h10 : deriv q₀ 0 = -(1 / 4) := by rw [(hd1 0 (by norm_num)).deriv]; norm_num
  refine ⟨by dsimp [q₀]; norm_num, h10, fun X T hX ↦ ?_⟩
  have hne : X + 2 ≠ 0 := by linarith
  have h2val : iteratedDeriv 2 q₀ X = 2 * ((X + 2) ^ 3)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2 X hX).deriv
  have h3val : iteratedDeriv 3 q₀ X = -6 * ((X + 2) ^ 4)⁻¹ := by
    rw [iteratedDeriv_succ (n := 2)]; exact (hd3 X hX).deriv
  have hev_z : (fun x ↦ (1 : ℝ) * iteratedDeriv 2 q₀ x + (1 / 6 : ℝ) * (-12) * q₀ x ^ 3) =ᶠ[𝓝 X]
      fun _ ↦ 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hX] with x hx
    have h2x : iteratedDeriv 2 q₀ x = 2 * ((x + 2) ^ 3)⁻¹ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hd2 x hx).deriv
    have hxne : x + 2 ≠ 0 := by linarith [Set.mem_Ioi.mp hx]
    rw [h2x]; dsimp [q₀]; field_simp; ring
  refine ⟨(cahnHilliardResidual_steady_iff 1 (-12) q₀ X T).mpr ?_, ?_⟩
  · rw [hev_z.iteratedDeriv_eq, iteratedDeriv_const]; simp
  · rw [codim2NormalFormResidual_apply, (hd1 X hX).deriv, h3val]; dsimp [q₀]; field_simp; ring

end NormalFormEquations

/-! ### 5. Section 3 (`L1050`) `k A(k) = H(k)` Discrepancy -/

section Lemma31EnergyDiscrepancy

/-- **Exact relation for `L1050` (`Heteroclinics_BLRS_2025.tex:1049–1050`)**: along any
`2π`-periodic `C⁴` solution `û` of `(3.2)`, `k * A = H` holds iff the averaged Lagrangian
`L̄` vanishes (`H + L̄ = k * A`). -/
theorem mul_periodicAction_eq_periodicHamiltonian_iff {σ : ℝ} {V V' : ℝ → ℝ} {k : ℝ}
    {û : ℝ → ℝ} (hper : Function.Periodic û (2 * Real.pi)) (hû : ContDiff ℝ 4 û)
    (hV : ∀ y, HasDerivAt V (V' y) y)
    (hres : ∀ z, rescaledFourthOrderResidual σ V' k û z = 0) (z₀ : ℝ) :
    k * periodicAction σ k û = periodicHamiltonian σ V k û z₀ ↔
      avgPeriodicLagrangian σ V k û = 0 := by
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun y ↦ (hV y).continuousAt
  have h1 := avgPeriodicHamiltonian_add_avgPeriodicLagrangian (σ := σ) (k := k) hper
    (hû.of_le (by norm_num)) (hVc.comp hû.continuous)
  have h2 := avgPeriodicHamiltonian_eq_periodicHamiltonian (σ := σ) (k := k) hper hû hV hres z₀
  rw [← h2]
  constructor <;> intro h <;> linarith

/-- **Concrete Case-1 counterexample to `k A(k) = H(k)` (`Heteroclinics_BLRS_2025.tex:1050`)**:
with `û(z) = cos z`, `σ = 1`, `k = 1 ≠ 0`, and constant potential `V(u) = 1` (`V'(u) = 0`),
`û` solves `(3.2)` everywhere, yet `k * A = -1/2 ≠ 1/2 = H`. -/
theorem mul_periodicAction_cos_ne_periodicHamiltonian (z₀ : ℝ) :
    let V : ℝ → ℝ := fun _ ↦ 1
    let V' : ℝ → ℝ := fun _ ↦ 0
    (∀ y, HasDerivAt V (V' y) y) ∧ Function.Periodic Real.cos (2 * Real.pi) ∧
      (1 : ℝ) ≠ 0 ∧ (∀ z, rescaledFourthOrderResidual 1 V' 1 Real.cos z = 0) ∧
      (1 : ℝ) * periodicAction 1 1 Real.cos = -(1 / 2) ∧
      periodicHamiltonian 1 V 1 Real.cos z₀ = 1 / 2 ∧
      (1 : ℝ) * periodicAction 1 1 Real.cos ≠ periodicHamiltonian 1 V 1 Real.cos z₀ ∧
      (1 : ℝ) * periodicAction 1 1 Real.cos ≠ avgPeriodicHamiltonian 1 V 1 Real.cos := by
  intro V V'
  have hdcos : deriv Real.cos = fun z ↦ -Real.sin z := funext fun _ ↦ Real.deriv_cos
  have hc2 : iteratedDeriv 2 Real.cos = fun z ↦ -Real.cos z := funext fun z ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hdcos]; exact (Real.hasDerivAt_sin z).neg.deriv
  have hc3 : iteratedDeriv 3 Real.cos = Real.sin := funext fun z ↦ by
    rw [iteratedDeriv_succ, hc2]
    exact (Real.hasDerivAt_cos z).neg.congr_deriv (by ring) |>.deriv
  have hc4 : iteratedDeriv 4 Real.cos = Real.cos := funext fun z ↦ by
    rw [iteratedDeriv_succ, hc3]; exact (Real.hasDerivAt_sin z).deriv
  have hres : ∀ z, rescaledFourthOrderResidual 1 V' 1 Real.cos z = 0 := fun z ↦ by
    simp only [rescaledFourthOrderResidual_apply, hc4, hc2, V']; ring
  have hA : (1 : ℝ) * periodicAction 1 1 Real.cos = -(1 / 2) := by
    rw [one_mul, periodicAction_apply, hdcos, hc2]
    have hsq : ∀ z, 1 * 1 * (-Real.sin z) ^ 2 - 2 * 1 ^ 3 * (-Real.cos z) ^ 2 =
        Real.sin z ^ 2 - 2 * Real.cos z ^ 2 := fun z ↦ by ring
    simp_rw [hsq]
    have hsin2 : IntervalIntegrable (fun z ↦ Real.sin z ^ 2) volume 0 (2 * Real.pi) :=
      (Continuous.pow Real.continuous_sin 2 :
        Continuous fun z ↦ Real.sin z ^ 2).intervalIntegrable _ _
    have hcos2 : IntervalIntegrable (fun z ↦ 2 * Real.cos z ^ 2) volume 0 (2 * Real.pi) :=
      (continuous_const.mul (Continuous.pow Real.continuous_cos 2 :
        Continuous fun z ↦ Real.cos z ^ 2)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hsin2 hcos2,
      intervalIntegral.integral_const_mul, integral_sin_sq, integral_cos_sq,
      Real.sin_zero, Real.sin_two_pi]
    field_simp [Real.pi_ne_zero]; ring
  have hH : periodicHamiltonian 1 V 1 Real.cos z₀ = 1 / 2 := by
    simp only [periodicHamiltonian_apply, hdcos, hc2, hc3, V]
    have hs := Real.sin_sq_add_cos_sq z₀
    linarith
  have hHavg : avgPeriodicHamiltonian 1 V 1 Real.cos = 1 / 2 := by
    rw [avgPeriodicHamiltonian_eq_periodicHamiltonian Real.cos_periodic Real.contDiff_cos
      (fun y ↦ hasDerivAt_const y 1) hres z₀, hH]
  exact ⟨fun y ↦ hasDerivAt_const y 1, Real.cos_periodic, one_ne_zero, hres, hA, hH,
    by rw [hA, hH]; norm_num, by rw [hA, hHavg]; norm_num⟩

end Lemma31EnergyDiscrepancy

end Papers.arxiv_2602_05680
